# The sharp iid Berry–Esseen inequality by Fourier inversion

Bartosz Kołodziejek and Kacper Rodziewicz

This is the Lean proof of Theorem 1.1. For a centered law $P$ of variance one
with $\rho(P)=\mathbb E|X|^3<\infty$, let $\Delta_n(P)$ be the Kolmogorov
distance from the standardized sum of $n$ independent copies to the standard
normal law. Write $C_n=\sup_P\sqrt n\,\Delta_n(P)/\rho(P)$. Then

$$
C_n<C_E=\frac{3+\sqrt{10}}{6\sqrt{2\pi}}\quad(n\ge1),
\qquad \lim_{n\to\infty}C_n=\sup_{n\ge1}C_n=C_E.
$$

The [upper bound](Zolotarev/Book/Strict.lean) and
[sharpness](Zolotarev/Book/Sharpness.lean) use the same Fourier integral.
The proof does not require identification of the extremizers for fixed $n$.

[Statement](Challenge.lean) · [Proof](Solution.lean) · [Provenance](formalization.yaml)

```sh
lake exe cache get
lake build
lake comparator --config comparator.json
```

The single `sorry` in the isolated challenge marks the statement to compare.
The solution proves `FourierIID.zolotarev` independently of that file.
