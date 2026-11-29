module
public import Mathlib

@[expose] public section
/-
# Norms of powers of a contraction with given spectrum: an explicit bound

Let `T` be an `n × n` complex matrix with operator norm `‖T‖ ≤ 1` on `ℂⁿ` (Euclidean norm),
and let `λ₁, …, λₙ` be its eigenvalues counted with algebraic multiplicity. Then

  `‖Tⁿ‖² ≤ 1 − ∏_{i,j} (1 − conj(λᵢ) λⱼ)`,

and the product is `det(1 − T̄ ⊗ T)` (Kronecker product, `T̄` the entrywise conjugate). The bound
is attained, for every `n ≥ 2`, on every spectrum `{a, 0, …, 0}` with `|a| ≤ 1`, by a weighted
shift. A corollary is the bound `‖Tⁿ‖ ≤ n · r` when every eigenvalue has modulus at most `r`.

Background: V. Pták, "A maximum problem for matrices", Linear Algebra Appl. 28 (1979) 193–204;
N. J. Young, "Norms of powers of matrices with constrained spectra", Linear Algebra Appl. 23
(1979) 227–244; V. Pták and N. J. Young, "Functions of operators and the spectral radius",
Linear Algebra Appl. 29 (1980) 357–392. The bound is not stated in these papers; it can also be
derived from Young (1979), equations (21), (22) and (28), via `σ_min(W) ≥ |det W|` for a
contraction `W`. The proof here takes a different route (see the README).

## The compared statements (seven)

1. `norm_pow_sq_le_det_kron` — the bound in determinant form, for every contraction.
2. `norm_pow_sq_le_eigenvalues` — the bound in eigenvalue form, for every enumeration of the
   eigenvalues with algebraic multiplicity.
3. `det_kron_eq_prod_eigenvalues` — `det(1 − T̄ ⊗ T) = ∏_{i,j} (1 − conj(λᵢ) λⱼ)`.
4. `exists_eigenvalue_enumeration` — such an enumeration exists.
5. `weightedShift_sharp` — for every `n ≥ 2` and `|a| ≤ 1`, the weighted shift has norm `1`,
   characteristic polynomial `X^(n−1) (X − a)`, `‖Tⁿ‖ = |a|`, and equality in the bound.
6. `norm_pow_le_mul_of_roots` — `‖Tⁿ‖ ≤ n · r` when every eigenvalue has modulus `≤ r`.
7. `det_cauchy` — the Cauchy determinant `det[1/(1 − aᵢ bⱼ)]`, over any field.

Notation. `Matrix.toEuclideanCLM` regards a matrix as an operator on `EuclideanSpace ℂ (Fin n)`,
so `‖toEuclideanCLM T‖` is the operator norm induced by the Euclidean norm. "Eigenvalues with
algebraic multiplicity" means the multiset `T.charpoly.roots`; an enumeration is a map
`μ : Fin n → ℂ` with `Multiset.map μ univ.val = T.charpoly.roots`.
-/

namespace ContractionPowerBound

open Matrix Polynomial Finset

/-- The weighted shift on `ℂⁿ` (`n ≥ 2`, basis `e₀, …, e_{n−1}`):
`e_k ↦ e_{k+1}` for `k + 2 < n`, `e_{n−2} ↦ √(1 − |a|²) · e_{n−1}`, `e_{n−1} ↦ a · e_{n−1}`. -/
noncomputable def weightedShift (n : ℕ) (a : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j =>
    if (i : ℕ) = (j : ℕ) + 1 ∧ (j : ℕ) + 2 < n then 1
    else if (i : ℕ) = n - 1 ∧ (j : ℕ) + 2 = n then ((Real.sqrt (1 - ‖a‖ ^ 2) : ℝ) : ℂ)
    else if (i : ℕ) = n - 1 ∧ (j : ℕ) = n - 1 then a
    else 0

/-- **(1) The bound, determinant form.** For every `n × n` complex matrix `T` with `‖T‖ ≤ 1`,
`‖Tⁿ‖² ≤ 1 − Re det(1 − T̄ ⊗ T)`. -/
theorem norm_pow_sq_le_det_kron {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ)
    (hT : ‖toEuclideanCLM (n := Fin n) (𝕜 := ℂ) T‖ ≤ 1) :
    ‖toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (T ^ n)‖ ^ 2
      ≤ 1 - (det (1 - kroneckerMap (fun x y => x * y) (T.map star) T)).re := by
  sorry

/-- **(2) The bound, eigenvalue form.** For every `n × n` complex matrix `T` with `‖T‖ ≤ 1` and
every enumeration `μ` of its eigenvalues with algebraic multiplicity,
`‖Tⁿ‖² ≤ 1 − Re ∏_{i,j} (1 − conj(μ i) · μ j)`. -/
theorem norm_pow_sq_le_eigenvalues {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ)
    (hT : ‖toEuclideanCLM (n := Fin n) (𝕜 := ℂ) T‖ ≤ 1)
    (μ : Fin n → ℂ) (hμ : Multiset.map μ univ.val = T.charpoly.roots) :
    ‖toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (T ^ n)‖ ^ 2
      ≤ 1 - (∏ i : Fin n, ∏ j : Fin n, (1 - star (μ i) * μ j)).re := by
  sorry

/-- **(3) The Kronecker determinant in eigenvalue form.** For every `n × n` complex matrix `T` and
every enumeration `μ` of its eigenvalues with algebraic multiplicity,
`det(1 − T̄ ⊗ T) = ∏_{i,j} (1 − conj(μ i) · μ j)`. -/
theorem det_kron_eq_prod_eigenvalues {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ)
    (μ : Fin n → ℂ) (hμ : Multiset.map μ univ.val = T.charpoly.roots) :
    det (1 - kroneckerMap (fun x y => x * y) (T.map star) T)
      = ∏ i : Fin n, ∏ j : Fin n, (1 - star (μ i) * μ j) := by
  sorry

/-- **(4)** Every `n × n` complex matrix has an enumeration of its eigenvalues with algebraic
multiplicity. -/
theorem exists_eigenvalue_enumeration {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ) :
    ∃ μ : Fin n → ℂ, Multiset.map μ univ.val = T.charpoly.roots := by
  sorry

/-- **(5) Sharpness, for every `n ≥ 2`.** For `|a| ≤ 1` the weighted shift `T = weightedShift n a`
has `‖T‖ = 1`, characteristic polynomial `X^(n−1) · (X − a)` (spectrum `{a, 0, …, 0}`),
`‖Tⁿ‖ = |a|`, and equality `‖Tⁿ‖² = 1 − Re ∏_{i,j} (1 − conj(μ i) · μ j)` for every enumeration
`μ` of its eigenvalues with algebraic multiplicity. -/
theorem weightedShift_sharp {n : ℕ} (hn : 2 ≤ n) {a : ℂ} (ha : ‖a‖ ≤ 1) :
    ‖toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (weightedShift n a)‖ = 1 ∧
      (weightedShift n a).charpoly = X ^ (n - 1) * (X - C a) ∧
      ‖toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (weightedShift n a ^ n)‖ = ‖a‖ ∧
      ∀ μ : Fin n → ℂ, Multiset.map μ univ.val = (weightedShift n a).charpoly.roots →
        ‖toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (weightedShift n a ^ n)‖ ^ 2
          = 1 - (∏ i : Fin n, ∏ j : Fin n, (1 - star (μ i) * μ j)).re := by
  sorry

/-- **(6) A Pták-type corollary.** If `‖T‖ ≤ 1` on `ℂⁿ` and every eigenvalue of `T` has modulus
at most `r`, then `‖Tⁿ‖ ≤ n · r`. -/
theorem norm_pow_le_mul_of_roots {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ)
    (hT : ‖toEuclideanCLM (n := Fin n) (𝕜 := ℂ) T‖ ≤ 1)
    (r : ℝ) (hr : ∀ x ∈ T.charpoly.roots, ‖x‖ ≤ r) :
    ‖toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (T ^ n)‖ ≤ n * r := by
  sorry

/-- **(7) The Cauchy determinant**, over any field: if `1 − aᵢ bⱼ ≠ 0` for all `i, j`, then
`det[1/(1 − aᵢ bⱼ)] = ∏_{i<j} (aⱼ − aᵢ)(bⱼ − bᵢ) / ∏_{i,j} (1 − aᵢ bⱼ)`. -/
theorem det_cauchy {K : Type*} [hK : Field K] {n : ℕ} (a b : Fin n → K)
    (h : ∀ i j, 1 - a i * b j ≠ 0) :
    (Matrix.of fun i j => (1 - a i * b j)⁻¹).det
      = (∏ i : Fin n, ∏ j ∈ Ioi i, (a j - a i) * (b j - b i)) /
          ∏ i : Fin n, ∏ j : Fin n, (1 - a i * b j) := by
  sorry

end ContractionPowerBound
