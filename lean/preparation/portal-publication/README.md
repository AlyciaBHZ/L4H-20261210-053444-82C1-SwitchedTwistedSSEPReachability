# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Full support under alternating twists in the symmetric simple exclusion process

## Original statement

    For fixed $L,N,f,g$, let $R$ mean that for every initial sector of either model and every target configuration, the target has positive probability after some finite number of alternating switches from that sector. Let $U$ mean that the union of the two configuration graphs is connected. Write $H=\langle f,g\rangle$, $D=[H,H]$, and $K=\langle(f,f^{-1}),(g,g^{-1})\rangle\le H\times H$. For $a\in X$, let $H_a$ be the stabilizer of $a$ in $H$.
    
    Define the condition $Q_L$ by ring size.
    
    - If $L\ge 3$, $Q_L$ means that $D$ acts transitively on $X$.
    - If $L=2$, $Q_L$ means that $|K|=N^2\,|K\cap(H_a\times H_a)|$ for every $a\in X$.
    
    Prove that $R\iff(U\land Q_L)$ and $U\iff Q_L$ for every such ring size, label set and pair of twists.

## Source or original work

    Mathieu Dabrowski, Loïc Poulain d’Andecy and Eric Ragoucy, Twisted symmetric exclusion processes and set-theoretical R-matrices, arXiv:2602.18204v2 (11 June 2026). J. Phys. A: Math. Theor. 59, 245203 (2026), DOI 10.1088/1751-8121/ae751a. §7 “Outlook”, second paragraph, printed and PDF p. 22, the question beginning “On the mathematical side, given two twisted SSEP”.

## Definitions and assumptions

    Let $N\ge 1$, $L\ge 2$ and $X=\{0,\ldots,N-1\}$. A configuration assigns a label in $X$ to each of the $L$ sites of a ring. Fix two permutations $f,g\in\operatorname{Sym}(X)$, used as twists on the same bond between the last and first sites. For either twist $s\in\{f,g\}$, the configuration graph has the $L-1$ ordinary adjacent swaps and the twisted boundary move. In the order (last site, first site), this move sends $(a,b)$ to $(s(b),s^{-1}(a))$. A sector is a connected component of that graph.
    
    Start from the uniform equilibrium law on a sector of either model. Alternate the two twists, allowing the system to reach sector equilibrium after each switch. By Proposition 5.2 the branching probability from a current sector $C$ to a sector $D$ of the new model is $|C\cap D|/|C|$. The support after each switch is the union of all new sectors that intersect at least one currently supported sector.
