SOURCES := main.tex references.tex base-arrangement.tex $(wildcard sections/*.tex)
TECTONIC ?=

.PHONY: pdf check figure

pdf: main.pdf

main.pdf: $(SOURCES)
ifneq ($(strip $(TECTONIC)),)
	$(TECTONIC) --keep-logs main.tex
else
	latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex
endif

check:
	$(MAKE) -B main.pdf
	@rg -ni 'undefined|multiply defined|Overfull|LaTeX Error' main.log; test $$? -eq 1

figure: figure.pdf
	pdftoppm -r 220 -png -singlefile figure.pdf ../figures/base-arrangement

figure.pdf: figure.tex base-arrangement.tex
ifneq ($(strip $(TECTONIC)),)
	$(TECTONIC) figure.tex
else
	latexmk -pdf -interaction=nonstopmode -halt-on-error figure.tex
endif
