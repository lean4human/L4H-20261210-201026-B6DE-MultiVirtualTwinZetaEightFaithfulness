# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Universal faithfulness of the eighth multi-virtual twin group representation

## Original statement

    For every pair of integers $k\ge 1$ and $n\ge 3$, take $a\in\mathbb C\setminus\{0,1,-1\}$ and $b,y_0,\ldots,y_{k-1}\in\mathbb C^\times$. Is the eighth complex homogeneous $2$-local representation $\zeta_8\colon M_kVT_n\to\mathrm{GL}_n(\mathbb C)$ faithful for every such choice? The affirmative proposition says that for every allowed tuple the prescribed generator images extend to a group homomorphism and every homomorphism with these images is injective.

## Source or original work

    Vaibhav Keshari, Taher I. Mayassi, Madeti Prabhakar, and Mohamad N. Nasser. “Presentations and Representations of the Multi-Virtual Twin Group and Associated Subgroups.” arXiv:2605.13090v1 (13 May 2026). §4, Question 4.3, printed and PDF page 17.

## Definitions and assumptions

    The group $M_kVT_n$ has generators $s_i$ and $\rho_i^\alpha$ for $1\le i\le n-1$ and $0\le\alpha\le k-1$. Its defining relations are the nine families (11)–(19) from Section 3, displayed below. All strand and color indices range over the generator indices, with $1\le i\le n-2$ in the four families containing $i+1$.
    
    $$
    \begin{aligned}
    s_i^2&=1,\\
    s_i s_j&=s_j s_i,\qquad (|i-j|\ge 2),\\
    (\rho_i^\alpha)^2&=1,\\
    \rho_i^\alpha\rho_j^\beta&=\rho_j^\beta\rho_i^\alpha,\qquad (|i-j|\ge 2),\\
    \rho_i^\alpha s_j&=s_j\rho_i^\alpha,\qquad (|i-j|\ge 2),\\
    \rho_i^\alpha\rho_{i+1}^\alpha\rho_i^\alpha
     &=\rho_{i+1}^\alpha\rho_i^\alpha\rho_{i+1}^\alpha,\\
    \rho_i^\alpha\rho_{i+1}^\beta\rho_i^\beta
     &=\rho_{i+1}^\beta\rho_i^\beta\rho_{i+1}^\alpha,\qquad (\alpha<\beta),\\
    \rho_i^\alpha\rho_{i+1}^\alpha\rho_i^\beta
     &=\rho_{i+1}^\beta\rho_i^\alpha\rho_{i+1}^\alpha,\qquad (\alpha<\beta),\\
    \rho_i^\alpha\rho_{i+1}^\alpha s_i
     &=s_{i+1}\rho_i^\alpha\rho_{i+1}^\alpha .
    \end{aligned}
    $$
    Theorem 4.1(8) prescribes the generator images using the following blocks on coordinates $i,i+1$. Here $I_m$ is the $m\times m$ identity, with the block omitted when $m=0$.
    
    $$
    S(a,b)=\begin{pmatrix}-a&-(a^2-1)/b\\ b&a\end{pmatrix},
    \qquad R(y_\alpha)=\begin{pmatrix}0&1/y_\alpha\\ y_\alpha&0\end{pmatrix}.
    $$
    
    $$
    \begin{aligned}
    \zeta_8(s_i)&=\operatorname{diag}(I_{i-1},S(a,b),I_{n-i-1}),\\
    \zeta_8(\rho_i^\alpha)&=\operatorname{diag}(I_{i-1},R(y_\alpha),I_{n-i-1}).
    \end{aligned}
    $$
