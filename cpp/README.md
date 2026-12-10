# C++ lollipop arrangement generator

Give the generator a nonnegative integer `N` that fits in `std::size_t`.
It returns an arrangement of `N` lollipops that attains the maximum number
of complementary regions.

## Build and run

Use a C++17 compiler, Make, and the GMP development library with its C++
bindings. Run the commands from the repository root. The executable runs
independently of Lean.

```sh
make -C cpp
cpp/optimal_configuration 4
cpp/optimal_configuration 20 > arrangement.json
```

A successful run writes JSON to standard output and exits with status `0`.
An invalid input or construction error is reported on standard error with
exit status `1`. [C++ source](optimal_configuration.cpp)

## Reading the output

| Field | Meaning |
| --- | --- |
| `regions` | The maximum number of connected components of the complement |
| `cluster_sizes` | The sizes of clusters 0 through 3, in order |
| `lollipops` | The carriers in the arrangement, grouped by cluster |

Each lollipop record gives its `cluster`, `center`, `radius`, and unit
`direction`. A cluster consists of copies of one base lollipop, each
rotated by a slightly different angle about a common pivot. Colors identify
clusters in the figures. The center and direction are pairs of exact
rational strings, and the radius is an exact rational string. A value such as
`"-31/4"` denotes a fraction. With center $c$, radius $r$, and direction
$u$, draw the circle of radius $r$ about $c$ and the ray $c+tu$ for
$t\ge r$. The ray begins at $c+ru$. [Geometric construction](../docs/GEOMETRIC_CONSTRUCTION.md)

## Correctness in Lean

`rational_generator_correct` proves termination and optimality for the
generator's exact rational algorithm. `RationalRun.correct` states that
every completed run with the prescribed cluster sizes yields a finite
region count equal to the reported maximum. The Palomar statement uses the
same rational execution model. [Correctness theorems](../Lollipop/GeneratorExecution.lean) · [Challenge](../Palomar/Challenge.lean)

| Part of the algorithm | What Lean checks |
| --- | --- |
| Rational rotations and geometric tests | The rotations give the stated Euclidean copies. The radical sign, carrier membership, and strict crossing tests agree with their real interpretations. [Arithmetic](../Lollipop/GeneratorArithmetic.lean) |
| Cached intersections | Each pair contributes all its intersection points once. Checking a candidate against the cache detects triple points. Appending the new pair records preserves the cache up to order. [Intersections](../Lollipop/GeneratorIntersections.lean) · [Cache](../Lollipop/GeneratorExecution.lean) |
| Placement loop | Both guards hold for all sufficiently large denominators. The doubling and increment branches therefore reach an accepted copy. [Search](../Lollipop/GeneratorSearch.lean) · [Placement proof](../Lollipop/GeneratorCorrectness.lean) |

The placement proof applies to any order of copies with the prescribed
sizes, including the C++ generator's cluster-by-cluster order. The model
uses mathematical integers and rationals. Running the C++ executable relies
on the compiler and GMP for those operations and on the runtime for input,
allocation, and output.

## Four lollipops

There is one lollipop per cluster. The purple stem misses the blue
circle, so that pair meets at five points. Every other pair meets at
seven points. Euler's formula gives 45 regions.

![Four circles with outward rays. The purple ray misses the blue circle.](../docs/figures/optimal-four.png)

```sh
cpp/optimal_configuration 4
```

[Exact JSON output](examples/four.json)

## Twenty lollipops

The generator uses cluster sizes $(4,4,6,6)$. In the full view, copies within a
cluster are almost coincident at the scale of the page. The right panel
magnifies the marked intersection of the blue and green circles. Each
blue arc crosses each green arc in the detail. This arrangement gives
1,193 regions.

![The full twenty-lollipop arrangement and an enlargement of the four blue arcs crossing the six green arcs.](../docs/figures/optimal-twenty.png)

```sh
cpp/optimal_configuration 20
```

[Exact JSON output](examples/twenty.json)

### See every copy

The full arrangement draws each of the twenty carriers at its specified
coordinates. In the detail panels, each curve is the circular boundary of a
different lollipop in the labeled cluster. Each detail has its own scale.

![The full twenty-lollipop arrangement with enlarged strips of the blue, purple, green, and orange clusters. Each strip separates the outlines of its copies.](../docs/figures/optimal-twenty-clusters.png)

To draw the solver output for another size, use the renderer with Pycairo.

```sh
cpp/optimal_configuration 12 > arrangement.json
python3 docs/figures/optimal-arrangements.py --input arrangement.json --output arrangement.png
```

## Gallery for sizes 1 through 20

Each panel gives the region count for the arrangement shown. From $n=5$
onward, the lower row magnifies the marked crossing between the blue and
green circles.
The exact data are indexed by the input size. [Gallery JSON](examples/gallery.json)

![Optimal arrangements for n = 1, 2, 3, and 4, with region counts.](../docs/figures/gallery-01-04.png)

![Optimal arrangements for n = 5, 6, 7, and 8, with magnified circle crossings.](../docs/figures/gallery-05-08.png)

![Optimal arrangements for n = 9, 10, 11, and 12, with magnified circle crossings.](../docs/figures/gallery-09-12.png)

![Optimal arrangements for n = 13, 14, 15, and 16, with magnified circle crossings.](../docs/figures/gallery-13-16.png)

![Optimal arrangements for n = 17, 18, 19, and 20, with magnified circle crossings.](../docs/figures/gallery-17-20.png)

## Regenerate the illustrations

Use Python with Pycairo. Pass `--refresh-examples` to run the generator
and render its output. The figure script also accepts the stored data.

```sh
make -C cpp
python3 docs/figures/optimal-arrangements.py --refresh-examples
```

[Figure source](../docs/figures/optimal-arrangements.py)
