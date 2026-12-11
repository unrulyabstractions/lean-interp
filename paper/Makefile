# Build the companion document into build/main.pdf.
#   make                                 the whole document
#   make chapter CH=causal-abstraction   one chapter, into build/chapter-causal-abstraction.pdf
# Each run uses its own auxiliary folder, so concurrent builds cannot corrupt each other.
# The log of the last run is copied to build/main.log or build/chapter-<name>.log.
LATEXMK = latexmk -pdf -interaction=nonstopmode -halt-on-error

all: build/main.pdf

build/main.pdf: main.tex notation.tex chapters/*.tex
	@d=$$(mktemp -d build/run.XXXXXX); mkdir -p $$d/chapters; \
	$(LATEXMK) -outdir=$$d main.tex; rc=$$?; \
	cp $$d/main.log build/main.log 2>/dev/null; \
	if [ $$rc -eq 0 ]; then cp $$d/main.pdf build/main.pdf; fi; \
	rm -rf $$d; exit $$rc

chapter:
	@d=$$(mktemp -d build/run.XXXXXX); \
	$(LATEXMK) -outdir=$$d -jobname=chapter-$(CH) -usepretex='\def\chapterfile{$(CH)}' standalone.tex; rc=$$?; \
	cp $$d/chapter-$(CH).log build/chapter-$(CH).log 2>/dev/null; \
	if [ $$rc -eq 0 ]; then cp $$d/chapter-$(CH).pdf build/chapter-$(CH).pdf; fi; \
	rm -rf $$d; exit $$rc

clean:
	rm -rf build/aux build/run.* build/*.log build/chapter-*.pdf

# build/main.pdf is phony: the PDF is committed, so after a checkout or rebase it can look newer
# than the chapters and make would skip a real change. Every run builds in a fresh folder anyway.
.PHONY: all chapter clean build/main.pdf
