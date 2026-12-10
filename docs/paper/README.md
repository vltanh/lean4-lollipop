# Manuscript

[Read the paper](main.pdf), *The maximum number of regions cut by lollipops*.

The paper gives the unrestricted two-graph inequality, the integer maximum,
the region bound for overlapping carriers, and the attaining four-cluster
arrangement. Its verification section identifies the corresponding Lean
declarations.

From this directory, run `make` with Latexmk and pdfLaTeX, or
`make TECTONIC=tectonic` with Tectonic. Run `make check` with the same
compiler to rebuild the PDF and check references and overflowing lines.
Run `make figure` with the same compiler and Poppler to render the
arrangement shown in the repository README.

[main.tex](main.tex) orders the [sections](sections/).
The bibliography is in [references.tex](references.tex).
