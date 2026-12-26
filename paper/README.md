# Uniqueness of the complex SIC in dimension four

Xuan Li · Preprint (2026) · [PDF](sic4.pdf) · [LaTeX](sic4.tex) · [DOI 10.5281/zenodo.25644914](https://doi.org/10.5281/zenodo.25644914)

Theorem 1.1 classifies sixteen distinct equiangular complex lines in dimension four. Corollary 1.2 derives Weyl–Heisenberg covariance. The [fixed proof archive](https://doi.org/10.5281/zenodo.25517547) contains the Lean sources and certificate data used in the paper.

## Reading the proof

| Paper | Question | Supporting material |
| --- | --- | --- |
| §§2–4 | Why are the two completions of a positive quartet unitarily equivalent? | [Quartet matching](../lean/Sic4/ThirdClassification.lean) and [edge weights](../proofs/edge-energy.md) |
| §§5–6 and Appendix A.1 | How do averages over triples give an identity on each triangle? | [Transfer argument](../proofs/unrestricted.md#4-going-once-around-a-triangle) and [row selections](../lean/Sic4/AnchorData.lean) |
| §7, Appendices A.2–A.3 and B | Why does the same parameter vector work in all twelve blocks? | [Graph reductions](../proofs/graph-replay.md) and [common span](../lean/Sic4/ReplaySpan.lean) |
| §8 and Appendices A.4–A.5 | How do 637 measurements force all 539 parameters to vanish? | [Diagonal estimates](../proofs/diagonal-certificate.md) |
| §9 | What does the formal theorem assert? | [Statement](../lean/FullClassification.lean#L32), [axiom audit](../lean/Audit.lean) and [build record](../lean/REPRODUCTION.md) |

For a short example, compare the entry $(20,3)$ in equation (7.2) with Appendix A.2. For a determinant calculation, follow entry $(78,2)$ of block 1 in Appendix B.4, pages 19–20. Its selector gives query 2686. Subtracting the first minor row eliminates local position 542, leaving $\sqrt{5}(200w_0-w_{10})$. Table 4 lists the nonzero determinant terms.

## Which files check which claims?

The [Lean build](../lean/README.md) checks the full proof, including the integer row identities in Appendix B.3. It uses 6,645 selected minors. Equation (A.1) gives an alternative rational rank criterion for checking the common span. The archived derivation exhibits the common coordinates directly.

Two [external checks](../checks/README.md) have different scopes.

* [`diagonal.py`](../checks/anchors/diagonal.py) checks all 343,343 rounding inequalities in (8.6) using the packed data in the Lean files.
* [`separation.py --integer`](../checks/anchors/separation.py) implements a [second separation argument](../proofs/anchor-certificate.md) using 11,158 independent relations and all 75,165 entries of the compressed matrices. The two counts of graph relations refer to different eliminations.

## Building the paper

Download [`sic4.tex`](sic4.tex) into an empty directory. With pdfLaTeX and the packages in the preamble, including the newtx fonts, run this command three times to resolve the references and bookmarks.

```sh
pdflatex -file-line-error -halt-on-error -interaction=nonstopmode sic4.tex
```

The source includes the bibliography. The 21-page PDF was built with TeX Live 2023. Typesetting the paper requires no Lean installation or certificate data.

© 2026 Xuan Li. The paper and its LaTeX source are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
