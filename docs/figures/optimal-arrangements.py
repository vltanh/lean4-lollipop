"""Draw the C++ generator's example arrangements with their actual coordinates."""

import argparse
from dataclasses import dataclass
from fractions import Fraction
import json
from math import acos, asin, ceil, cos, hypot, inf, pi, sin, sqrt, tau
from pathlib import Path
import subprocess

import cairo

HERE = Path(__file__).resolve().parent
CPP = HERE.parent.parent / "cpp"
EXAMPLES = CPP / "examples"
COLORS = ("#235E8D", "#843C79", "#287756", "#AD5A20")
GALLERY_SIZES = range(1, 21)


@dataclass
class Lollipop:
    cluster: int
    x: float
    y: float
    radius: float
    dx: float
    dy: float


@dataclass
class View:
    x: float
    y: float
    span: float
    left: float
    top: float
    side: float

    @property
    def bounds(self):
        half = self.span / 2
        return self.x - half, self.x + half, self.y - half, self.y + half

    def project(self, x, y):
        scale = self.side / self.span
        return (self.left + self.side / 2 + (x - self.x) * scale,
                self.top + self.side / 2 - (y - self.y) * scale)


def arrangement(data):
    def real(s):
        return float(Fraction(s))

    return [
        Lollipop(row["cluster"], *map(real, row["center"]), real(row["radius"]),
                 *map(real, row["direction"]))
        for row in data["lollipops"]
    ]


def read_example(filename):
    return json.loads((EXAMPLES / filename).read_text())


def color(ctx, hex_color):
    ctx.set_source_rgb(*(int(hex_color[i:i + 2], 16) / 255 for i in (1, 3, 5)))


def canvas(width, height):
    surface = cairo.ImageSurface(cairo.FORMAT_RGB24, 2 * width, 2 * height)
    ctx = cairo.Context(surface)
    ctx.scale(2, 2)
    color(ctx, "#FFFFFF")
    ctx.paint()
    ctx.set_line_cap(cairo.LINE_CAP_ROUND)
    ctx.set_line_join(cairo.LINE_JOIN_ROUND)
    return surface, ctx


def text(ctx, string, x, y, size=15, bold=False):
    weight = cairo.FONT_WEIGHT_BOLD if bold else cairo.FONT_WEIGHT_NORMAL
    ctx.select_font_face("DejaVu Sans", cairo.FONT_SLANT_NORMAL, weight)
    ctx.set_font_size(size)
    color(ctx, "#273947")
    ctx.move_to(x, y)
    ctx.show_text(string)


def dot(ctx, x, y, radius, fill):
    color(ctx, fill)
    ctx.arc(x, y, radius, 0, tau)
    ctx.fill()


def draw_circle(ctx, lollipop, view):
    x, y, r = lollipop.x, lollipop.y, lollipop.radius
    xmin, xmax, ymin, ymax = view.bounds
    # Split the circle where it meets the view edges. Only visible arcs need sampling.
    angles = [0, tau]
    for edge in (xmin, xmax):
        z = (edge - x) / r
        if -1 < z < 1:
            a = acos(z)
            angles.extend((a, tau - a))
    for edge in (ymin, ymax):
        z = (edge - y) / r
        if -1 < z < 1:
            a = asin(z)
            angles.extend((a % tau, (pi - a) % tau))
    angles.sort()
    for start, end in zip(angles, angles[1:]):
        middle = (start + end) / 2
        if not (xmin <= x + r * cos(middle) <= xmax and ymin <= y + r * sin(middle) <= ymax):
            continue
        ctx.move_to(*view.project(x + r * cos(start), y + r * sin(start)))
        steps = max(1, ceil((end - start) * r * view.side / view.span / 4))
        for i in range(1, steps + 1):
            angle = start + (end - start) * i / steps
            ctx.line_to(*view.project(x + r * cos(angle), y + r * sin(angle)))
    ctx.stroke()


def draw_stem(ctx, lollipop, view):
    x, y, r = lollipop.x, lollipop.y, lollipop.radius
    dx, dy = lollipop.dx, lollipop.dy
    xmin, xmax, ymin, ymax = view.bounds
    start, end = r, inf
    for center, direction, low, high in ((x, dx, xmin, xmax), (y, dy, ymin, ymax)):
        if direction == 0:
            if not low <= center <= high:
                return
            continue
        params = sorted(((low - center) / direction, (high - center) / direction))
        start, end = max(start, params[0]), min(end, params[1])
    if start >= end:
        return
    ctx.move_to(*view.project(x + dx * start, y + dy * start))
    tip_x, tip_y = view.project(x + dx * end, y + dy * end)
    ctx.line_to(tip_x, tip_y)
    ctx.stroke()
    # Move the arrowhead a few pixels in from the clip edge.
    tip_x, tip_y = tip_x - 5 * dx, tip_y + 5 * dy
    ctx.move_to(tip_x, tip_y)
    ctx.line_to(tip_x - 8 * dx + 3 * dy, tip_y + 8 * dy + 3 * dx)
    ctx.line_to(tip_x - 8 * dx - 3 * dy, tip_y + 8 * dy - 3 * dx)
    ctx.close_path()
    ctx.fill()
    if start == r:
        dot(ctx, *view.project(x + r * dx, y + r * dy), 2.4, COLORS[lollipop.cluster])


def draw_panel(ctx, arrangement, view, width):
    ctx.save()
    ctx.rectangle(view.left, view.top, view.side, view.side)
    ctx.clip()
    ctx.set_line_width(width)
    for lollipop in arrangement:
        color(ctx, COLORS[lollipop.cluster])
        draw_circle(ctx, lollipop, view)
    for lollipop in arrangement:
        color(ctx, COLORS[lollipop.cluster])
        draw_stem(ctx, lollipop, view)
    ctx.restore()
    ctx.rectangle(view.left, view.top, view.side, view.side)
    color(ctx, "#DCE4EB")
    ctx.set_line_width(1)
    ctx.stroke()


def legend(ctx, x, y):
    for cluster, ink in enumerate(COLORS):
        dot(ctx, x + 98 * cluster, y - 5, 4, ink)
        text(ctx, f"Cluster {cluster}", x + 98 * cluster + 10, y, size=13)


def lower_intersection(a, b):
    dx, dy = b.x - a.x, b.y - a.y
    distance = hypot(dx, dy)
    along = (distance ** 2 + a.radius ** 2 - b.radius ** 2) / (2 * distance)
    across = sqrt(a.radius ** 2 - along ** 2)
    return min(
        ((a.x + (along * dx - sign * across * dy) / distance,
          a.y + (along * dy + sign * across * dx) / distance) for sign in (-1, 1)),
        key=lambda p: p[1],
    )


def crossing_view(lollipops, left, top, side):
    blue = [a for a in lollipops if a.cluster == 0]
    green = [a for a in lollipops if a.cluster == 2]
    xs, ys = zip(*(lower_intersection(a, b) for a in blue for b in green))
    x, y = (min(xs) + max(xs)) / 2, (min(ys) + max(ys)) / 2
    span = 1.65 * max(max(xs) - min(xs), max(ys) - min(ys))
    return View(x, y, span, left, top, side)


def mark_detail(ctx, overview, detail, radius):
    ctx.arc(*overview.project(detail.x, detail.y), radius, 0, tau)
    color(ctx, "#FFFFFF")
    ctx.set_line_width(2)
    ctx.stroke_preserve()
    color(ctx, "#273947")
    ctx.set_line_width(0.9)
    ctx.stroke()


def draw_four():
    lollipops = arrangement(read_example("four.json"))
    surface, ctx = canvas(492, 475)
    draw_panel(ctx, lollipops, View(-1.8, 0.35, 43, 33, 16, 426), 1.65)
    legend(ctx, 56, 464)
    surface.write_to_png(str(HERE / "optimal-four.png"))


def draw_twenty():
    lollipops = arrangement(read_example("twenty.json"))
    surface, ctx = canvas(922, 497)
    overview = View(-1.8, 0.35, 43, 20, 40, 420)
    text(ctx, "Full arrangement", 20, 26, bold=True)
    draw_panel(ctx, lollipops, overview, 1.1)
    detail = crossing_view(lollipops, 482, 40, 420)
    text(ctx, "Circle crossings (detail)", 482, 26, bold=True)
    draw_panel(ctx, lollipops, detail, 1.55)
    mark_detail(ctx, overview, detail, 3.4)
    legend(ctx, 173, 483)
    text(ctx, f"Detail width {detail.span:.5f}", 735, 483, size=13)
    surface.write_to_png(str(HERE / "optimal-twenty.png"))


def cluster_view(copies, left, top, side):
    seed = copies[0]
    vx, vy = -seed.dy, seed.dx
    hits = []
    for copy in copies:
        dx, dy = copy.x - seed.x, copy.y - seed.y
        projection = dx * vx + dy * vy
        hits.append(projection + sqrt(copy.radius ** 2 - (dx * vy - dy * vx) ** 2))
    middle = (max(hits) + min(hits)) / 2
    span = 1.65 * (max(hits) - min(hits)) or seed.radius / 4
    return View(seed.x + middle * vx, seed.y + middle * vy, span, left, top, side)


def draw_all_copies(data, output):
    lollipops = arrangement(data)
    surface, ctx = canvas(960, 543)
    text(ctx, f"Full arrangement · {data['regions']:,} regions", 20, 28, bold=True)
    overview = View(-1.8, 0.35, 43, 20, 44, 460)
    draw_panel(ctx, lollipops, overview, 1.2)
    legend(ctx, 54, 528)
    for cluster in range(len(COLORS)):
        copies = [a for a in lollipops if a.cluster == cluster]
        if not copies:
            continue
        x = 516 + (cluster % 2) * 222
        y = 44 + (cluster // 2) * 242
        detail = cluster_view(copies, x, y, 202)
        dot(ctx, x + 5, y - 16, 4, COLORS[cluster])
        label = "copy" if len(copies) == 1 else "copies"
        text(ctx, f"Cluster {cluster} · {len(copies)} {label}", x + 15, y - 11, size=13)
        draw_panel(ctx, lollipops, detail, 1.2)
    surface.write_to_png(str(output))


def draw_gallery(examples, sizes):
    side, margin, gap = 210, 20, 16
    width = 2 * margin + len(sizes) * side + (len(sizes) - 1) * gap
    show_detail = sizes.start >= 5
    height = 58 + side + (side + 32 if show_detail else 0) + 43
    surface, ctx = canvas(width, height)
    for column, n in enumerate(sizes):
        data = examples[str(n)]
        lollipops = arrangement(data)
        x = margin + column * (side + gap)
        text(ctx, f"n = {n}", x, 24, bold=True)
        text(ctx, f"{data['regions']:,} regions", x, 43, size=13)
        overview = View(-1.8, 0.35, 43, x, 58, side)
        draw_panel(ctx, lollipops, overview, 1.1)
        if show_detail:
            detail = crossing_view(lollipops, x, overview.top + side + 32, side)
            text(ctx, "Circle crossings", x, detail.top - 10, size=13)
            draw_panel(ctx, lollipops, detail, 1.1)
            mark_detail(ctx, overview, detail, 1.65)
    legend(ctx, margin + 3, height - 15)
    surface.write_to_png(str(HERE / f"gallery-{sizes.start:02d}-{sizes.stop - 1:02d}.png"))


def refresh_examples():
    outputs = {
        str(n): subprocess.check_output([CPP / "optimal_configuration", str(n)], text=True)
        for n in GALLERY_SIZES
    }
    for n, filename in ((4, "four.json"), (20, "twenty.json")):
        (EXAMPLES / filename).write_text(outputs[str(n)], encoding="utf-8")
    data = {n: json.loads(output) for n, output in outputs.items()}
    (EXAMPLES / "gallery.json").write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--refresh-examples", action="store_true", help="run the C++ generator")
    parser.add_argument("--input", type=Path, help="read a JSON arrangement")
    parser.add_argument("--output", type=Path, help="write a PNG of the supplied arrangement")
    args = parser.parse_args()
    if (args.input is None) != (args.output is None):
        parser.error("--input and --output must be used together")
    if args.input is not None:
        draw_all_copies(json.loads(args.input.read_text()), args.output)
        raise SystemExit(0)
    if args.refresh_examples:
        refresh_examples()
    draw_four()
    draw_twenty()
    draw_all_copies(read_example("twenty.json"), HERE / "optimal-twenty-clusters.png")
    examples = read_example("gallery.json")
    for start in range(GALLERY_SIZES.start, GALLERY_SIZES.stop, 4):
        draw_gallery(examples, range(start, min(start + 4, GALLERY_SIZES.stop)))
