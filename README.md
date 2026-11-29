# Norms of powers of a contraction with given spectrum: an explicit bound

Author: Stephanie Alexander

Kernel-checked, in Lean 4 + Mathlib: let `T` be an `n × n` complex matrix with operator norm
`‖T‖ ≤ 1` on `ℂⁿ` (Euclidean norm), and let `λ₁, …, λₙ` be its eigenvalues counted with algebraic
multiplicity. Then

```
‖Tⁿ‖² ≤ 1 − ∏_{i,j} (1 − λ̄ᵢ λⱼ),        and        ∏_{i,j} (1 − λ̄ᵢ λⱼ) = det(1 − T̄ ⊗ T),
```

where `T̄` is the entrywise conjugate and `⊗` the Kronecker product. There is no
diagonalizability or distinct-eigenvalue hypothesis. For every `n ≥ 2` and every `a` with
`|a| ≤ 1` the bound is attained on the spectrum `{a, 0, …, 0}` by an explicit weighted shift, with
`‖T‖ = 1` and `‖Tⁿ‖ = |a|`. A corollary, which also follows from Pták–Young (1980): if every eigenvalue
has modulus at most `r`, then `‖Tⁿ‖ ≤ n · r`.

## What is new, and what is credited

**New, to our knowledge:** the explicit bound `‖Aⁿ‖² ≤ 1 − ∏_{i,j}(1 − λ̄ᵢλⱼ)` (eigenvalues with
algebraic multiplicity). It is not stated in Pták (1979), Young (1979), Pták–Young (1980) or
Badea–Renard (2024).

**How it compares with the bounds stated there.**

- *Bounds in terms of all the eigenvalues.* It is never larger than `‖Aⁿ‖ ≤ Σⱼ|λⱼ|` (Pták–Young
  1980, Corollary to Theorem 3, stated there for the trace norm) or than their Theorem 5 at
  `m = n`, because `1 − ∏_{i,j}(1 − λ̄ᵢλⱼ) ≤ (Σⱼ|λⱼ|)²`. That inequality is elementary
  (`∏_{i,j}(1 − λ̄ᵢλⱼ) ≥ ∏_{i,j}(1 − |λᵢ||λⱼ|) ≥ 1 − (Σⱼ|λⱼ|)²`) and is not formalized here. It
  was strictly smaller than Young (1979), Theorem 4 (which is Pták–Young 1980, Theorem 8), and
  than Pták–Young (1980), Theorem 6, on every random and equal-eigenvalue spectrum we sampled
  (sampled, not proved). On the spectra `{a, 0, …, 0}`, where it is attained, Young's Theorem 4
  and the `Σⱼ|λⱼ|` bound are also exact.
- *Bounds in terms of the spectral radius `r` only.* Near the unit circle the bound here behaves
  like `1 − (1 − r²)^(n²)`, while the sharp order is `1 − Θ((1 − r)^(2n−1))` (Young 1979,
  Theorem 2). Bounds of that order, Young (1979), Theorem 3, (7) (quoted there from Young 1978),
  and Pták–Young (1980), Theorem 7, can be smaller there. For `n = 4` with all eigenvalues `0.7`,
  Young's (7) gives `‖A⁴‖² ≤ 0.999975` against `0.999979` here. For `n = 2` with both eigenvalues
  `0.95`, Pták–Young's Theorem 7 gives `0.999897` against `0.999910` here.

**Credit:** the bound can also be derived from Young (1979), equations (21), (22), (25) and (28),
via `σ_min(W) ≥ |det W|` for a contraction `W`. Our proof is independent of that route: the Cauchy
determinant, a Gramian Löwner bound, the Schur product theorem, then perturbation and continuity
for repeated eigenvalues.

The corollary `‖Tⁿ‖ ≤ n · r` follows at once from Pták–Young (1980), Corollary to Theorem 3
(p. 373), since `‖Aⁿ‖ ≤ |Aⁿ|₁ ≤ Σⱼ|λⱼ| ≤ n · r`. Young (1979), Corollary to Theorem 1, shows that
the constant `n` is sharp as `r → 0`. No novelty is claimed for it. The Cauchy determinant
(statement 7) is classical and is included as a supporting result.

No search for earlier formalizations of the power bound in other proof libraries was performed. The
Cauchy determinant in the form `det[1/(1 − aᵢbⱼ)]` was not found in Mathlib at the pinned commit and
is proved here.

## The compared statements (namespace `ContractionPowerBound`)

| # | Lean name | Statement |
|---|---|---|
| 1 | `norm_pow_sq_le_det_kron` | `‖T‖ ≤ 1 → ‖Tⁿ‖² ≤ 1 − Re det(1 − T̄ ⊗ T)`, for every `n × n` complex `T` |
| 2 | `norm_pow_sq_le_eigenvalues` | `‖T‖ ≤ 1 → ‖Tⁿ‖² ≤ 1 − Re ∏_{i,j}(1 − conj(μ i) · μ j)` for every enumeration `μ` of the eigenvalues with multiplicity |
| 3 | `det_kron_eq_prod_eigenvalues` | `det(1 − T̄ ⊗ T) = ∏_{i,j}(1 − conj(μ i) · μ j)` for every such enumeration |
| 4 | `exists_eigenvalue_enumeration` | such an enumeration exists |
| 5 | `weightedShift_sharp` | for `n ≥ 2`, `|a| ≤ 1`: the weighted shift has `‖T‖ = 1`, characteristic polynomial `X^(n−1)(X − a)`, `‖Tⁿ‖ = |a|`, and equality in (2) for every enumeration of its eigenvalues |
| 6 | `norm_pow_le_mul_of_roots` | `‖T‖ ≤ 1` and every eigenvalue of modulus `≤ r` imply `‖Tⁿ‖ ≤ n · r` |
| 7 | `det_cauchy` | over any field, `1 − aᵢbⱼ ≠ 0` for all `i, j` implies `det[1/(1 − aᵢbⱼ)] = ∏_{i<j}(aⱼ − aᵢ)(bⱼ − bᵢ) / ∏_{i,j}(1 − aᵢbⱼ)` |

Conventions, in the Lean statements:

- `‖T‖` is `‖Matrix.toEuclideanCLM T‖`, the operator norm on `EuclideanSpace ℂ (Fin n)`.
- "Eigenvalues with algebraic multiplicity" is the multiset `T.charpoly.roots`. An enumeration is a
  map `μ : Fin n → ℂ` with `Multiset.map μ univ.val = T.charpoly.roots`. The product over `(i, j)`
  does not depend on the enumeration.
- The determinant and the product are complex numbers in Lean, so the bound is written with their
  real part. The product is real, because the `(i, j)` and `(j, i)` factors are complex conjugates,
  so nothing is lost.
- `T̄ ⊗ T` is `Matrix.kroneckerMap (fun x y => x * y) (T.map star) T`.
- The weighted shift `weightedShift n a` is defined in the Challenge, 0-indexed:
  `e_k ↦ e_{k+1}` for `k + 2 < n`, `e_{n−2} ↦ √(1 − |a|²) e_{n−1}`, `e_{n−1} ↦ a e_{n−1}`.
- In (6), `r` is any real upper bound for the moduli of the roots of `T.charpoly`. It is not linked
  to Mathlib's `spectralRadius`.
- Statements (1)–(4) and (6) hold for every `n`, including `n = 0` and `n = 1`.

## The proof

1. **Cauchy determinant** (`ContractionPowers.det_cauchy`). Let `K` be the coefficient matrix of
   the polynomials `∏_{k≠j}(X − b_k)`. Then `V(b) · K` is diagonal and the reversed Vandermonde
   matrix of `a` times `K` is `[∏_{k≠j}(1 − aᵢb_k)]`. Cancel `det V(b)`.
2. **A Löwner lemma** (`posSemidef_sub_detRatio_smul`). If `G ≻ 0`, `W ≻ 0` and `G − W ⪰ 0`, then
   `c = det W / det G` is real, `0 < c ≤ 1`, and `W − c · G ⪰ 0`. The reason: the eigenvalues of
   `G^{−1/2} W G^{−1/2}` lie in `(0, 1]`, so the least of them is at least their product.
3. **Two Gramians** (`theoremA`). Take distinct `λⱼ` in the open disk. Let `W_ij = Σ_{s<n}(λ̄ᵢλⱼ)^s`
   (the Vandermonde Gramian, `W = V*V`) and `G_ij = 1/(1 − λ̄ᵢλⱼ)` (the Szegő-kernel Gramian).
   - `x*Gx = Σ_{s≥0} |Σⱼ λⱼ^s xⱼ|²` is a geometric series, so `G ⪰ W ≻ 0`.
   - `det W = P · det G`, with `P = ∏_{i,j}(1 − λ̄ᵢλⱼ)`, by step 1.
   - Step 2 then gives `W − P · G ⪰ 0`.
4. **Distinct eigenvalues** (`corollaryB`). Write `T = S Λ S⁻¹`, `Γ = S*S`. Contractivity gives
   `Δ = Γ − Λ*ΓΛ ⪰ 0`. Entrywise, `Δ ∘ (W − P · G) = (1 − P)Γ − (Λⁿ)*ΓΛⁿ`. The Schur product theorem
   (Mathlib's `PosSemidef.hadamard`) makes the left side `⪰ 0`, and this is `‖Tⁿ‖² ≤ 1 − P`. If
   some eigenvalue lies on the unit circle, then `P = 0` and the bound is trivial.
5. **Every contraction** (`corollaryB_general`).
   - Let `E = diag(0, 1, …, n − 1)`. The resultant of `charpoly(E + sT)` with its derivative is a
     polynomial in `s`, and it is nonzero at `s = 0`. So `E + sT` has distinct eigenvalues for all
     large `|s|`.
   - Hence `T_t = (1 + t‖E‖)⁻¹ (T + tE)` is, for small `t > 0`, a contraction with distinct
     eigenvalues, and `T_t → T`.
   - The Kronecker determinant of a diagonalizable matrix is `P` of its eigenvalues. Step 4
     therefore applies to `T_t`. Both sides of the inequality are continuous in the matrix.
6. **Eigenvalue form** (`det_kron_eq_prod_eigenvalues`).
   - Silvester's block-determinant theorem (Mathlib's `Matrix.det_det`) gives
     `det(1 − A ⊗ B) = det(charpolyRev(A) evaluated at B)`.
   - `charpolyRev(A) = ∏(1 − αX)` over the roots of `A.charpoly`. No triangularization is needed.
7. **Sharpness.** The weighted shift is lower triangular with diagonal `(0, …, 0, a)`. `Tⁿ` maps
   every vector to a multiple of `e_{n−1}`, with row vector of norm `|a|`, and the vector
   `√(1 − |a|²) e_{n−2} + ā e_{n−1}` shows `‖T‖ = 1`. At this spectrum `P = 1 − |a|²`.
8. **`‖Tⁿ‖ ≤ n · r`.** For eigenvalues of modulus at most `r ≤ 1`, `P` is a nonnegative real with
   `P ≥ (1 − r²)^(n²)`. Bernoulli's inequality finishes the proof. For `r > 1` the bound is trivial.

## Sources

- V. Pták, "A maximum problem for matrices", *Linear Algebra and its Applications* **28** (1979),
  193–204. doi:10.1016/0024-3795(79)90132-0.
- N. J. Young, "Norms of powers of matrices with constrained spectra", *Linear Algebra and its
  Applications* **23** (1979), 227–244. doi:10.1016/0024-3795(79)90105-8.
- V. Pták and N. J. Young, "Functions of operators and the spectral radius", *Linear Algebra and
  its Applications* **29** (1980), 357–392. doi:10.1016/0024-3795(80)90250-5.
- C. Badea and A. Renard, "Schwarz-Pick type inequalities from an operator theoretical point of
  view", preprint (2024), HAL hal-04502803 (v2), arXiv:2405.01357.

The comparisons with the stated bounds of Young (1979) and Pták–Young (1980) are numerical, except
the elementary inequality against `Σⱼ|λⱼ|` above. Coverage: against Young's Theorem 4, 900 random
spectra (`n = 2, 3, 4`), a further 1,990 adversarial spectra (`n = 2, …, 6`), and equal-eigenvalue
spectra; against Pták–Young's Theorem 6, 1,200 random spectra (`n = 2, …, 5`) and equal-eigenvalue
spectra; against the spectral-radius bounds (Young (6), (7), (8); Pták–Young Theorem 7), equal
spectra on a grid `n = 2, …, 6`, `r = 0.01, …, 0.95`; and the spectra `{a, 0, …, 0}`. Against
`Σⱼ|λⱼ|`, a numerical check on 20,000 random spectra (`n = 1, …, 7`) confirms the inequality. These
are observations, not theorems, and are not part of the compared statements.

## Modules

- `ContractionPowers`: the Cauchy determinant, the Löwner lemma, the two Gramians, the
  distinct-eigenvalue bound, and the equality examples (`ex2_*` for `n = 2`, `exN_*` for every
  `n = m + 2`, with `exN_charpoly : (exN m a).charpoly = X^(m+1) * (X − C a)`).
- `ContractionPowersGeneral`: the perturbation and continuity argument, the Kronecker determinant
  in eigenvalue form, the `n · r` corollary, and equality for every enumeration of the
  weighted shift's eigenvalues.
- `Challenge`: the seven statements, importing Mathlib only.
- `Solution`: their proofs, from the two modules. For `n = m + 2`, `weightedShift n a` is shown
  entrywise equal to `exN m a`.

## Development and review

The proofs were developed with Anthropic Claude through Claude Code, under the author's direction.
They were first written against Lean 4.31.0 and Mathlib `fabf563a`, then ported to the pin below.
The port changed only renamed or deprecated library lemma names; no statement changed. The source
attributions above rest on an AI-assisted reading of the four papers. This is not independent human
peer review or a Palomar endorsement.

## Building

```
lake build
```

- Lean `leanprover/lean4:v4.35.0-rc2`, Mathlib `065356127b1dc0016f66b7283ce0ce2c4055aa55`
  (git-form require in `lakefile.toml`).
- Every compared statement depends only on `propext`, `Classical.choice` and `Quot.sound`. The build
  record and file hashes are in `BUILD.txt`.

## License

MIT (see `LICENSE`).
