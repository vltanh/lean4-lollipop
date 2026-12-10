"""Draw the C++ generator's example arrangements with their actual coordinates."""

from dataclasses import dataclass
from fractions import Fraction
import json
from math import acos, asin, ceil, cos, hypot, inf, pi, sin, sqrt, tau
from pathlib import Path

import cairo

HERE = Path(__file__).resolve().parent
EXAMPLES = HERE.parent.parent / "cpp" / "examples"
COLORS = ("#235E8D", "#843C79", "#287756", "#AD5A20")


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


def read_arrangement(filename):
    def real(s):
        return float(Fraction(s))

    data = json.loads((EXAMPLES / filename).read_text())
    return [
        Lollipop(row["cluster"], *map(real, row["center"]), real(row["radius"]),
                 *map(real, row["direction"]))
        for row in data["lollipops"]
    ]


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


def upper_intersection(a, b):
    dx, dy = b.x - a.x, b.y - a.y
    distance = hypot(dx, dy)
    along = (distance ** 2 + a.radius ** 2 - b.radius ** 2) / (2 * distance)
    across = sqrt(a.radius ** 2 - along ** 2)
    return max(
        ((a.x + (along * dx - sign * across * dy) / distance,
          a.y + (along * dy + sign * across * dx) / distance) for sign in (-1, 1)),
        key=lambda p: p[1],
    )


def draw_four():
    arrangement = read_arrangement("four.json")
    surface, ctx = canvas(492, 475)
    draw_panel(ctx, arrangement, View(-1.8, 0.35, 43, 33, 16, 426), 1.65)
    legend(ctx, 56, 464)
    surface.write_to_png(str(HERE / "optimal-four.png"))


def draw_twenty():
    arrangement = read_arrangement("twenty.json")
    surface, ctx = canvas(922, 497)
    overview = View(-1.8, 0.35, 43, 20, 40, 420)
    text(ctx, "Full arrangement", 20, 26, bold=True)
    draw_panel(ctx, arrangement, overview, 1.1)

    blue = [a for a in arrangement if a.cluster == 0]
    green = [a for a in arrangement if a.cluster == 2]
    xs, ys = zip(*(upper_intersection(a, b) for a in blue for b in green))
    x, y = (min(xs) + max(xs)) / 2, (min(ys) + max(ys)) / 2
    span = 1.65 * max(max(xs) - min(xs), max(ys) - min(ys))
    text(ctx, "Circle crossings (detail)", 482, 26, bold=True)
    draw_panel(ctx, arrangement, View(x, y, span, 482, 40, 420), 1.55)

    ctx.arc(*overview.project(x, y), 9, 0, tau)
    color(ctx, "#FFFFFF")
    ctx.set_line_width(4)
    ctx.stroke_preserve()
    color(ctx, "#273947")
    ctx.set_line_width(1.5)
    ctx.stroke()
    legend(ctx, 173, 483)
    text(ctx, f"Detail width {span:.5f}", 735, 483, size=13)
    surface.write_to_png(str(HERE / "optimal-twenty.png"))


if __name__ == "__main__":
    draw_four()
    draw_twenty()
