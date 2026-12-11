# Build the companion document into build/main.pdf.
#   make             the whole document
#   make chapter CH=causal-abstraction   one chapter, into build/chapter-causal-abstraction.pdf
LATEXMK = latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=build/aux

all: build/main.pdf

build/main.pdf: main.tex notation.tex chapters/*.tex
	mkdir -p build/aux/chapters
	$(LATEXMK) main.tex
	cp build/aux/main.pdf build/main.pdf

chapter:
	$(LATEXMK) -jobname=chapter-$(CH) -usepretex='\def\chapterfile{$(CH)}' standalone.tex
	cp build/aux/chapter-$(CH).pdf build/chapter-$(CH).pdf

clean:
	rm -rf build/aux

.PHONY: all chapter clean
