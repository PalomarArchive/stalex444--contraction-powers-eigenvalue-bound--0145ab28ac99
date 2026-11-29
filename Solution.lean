module
public import Mathlib
public import ContractionPowers
public import ContractionPowersGeneral

@[expose] public section
/-
Solution: proofs of the seven Challenge statements, transferred from the proof modules.

* `ContractionPowers` — the Cauchy determinant over a field (`det_cauchy`); the abstract Löwner
  lemma `0 ≺ W ⪯ G ⇒ W ⪰ (det W / det G) · G`; the Vandermonde Gramian `W` against the Cauchy
  (Szegő-kernel) Gramian `G`, `W − P · G ⪰ 0` for distinct nodes in the open disk (`theoremA`);
  the bound for diagonalizable contractions with distinct eigenvalues via the Schur product
  theorem (`corollaryB`); the weighted shift `exN` attaining it, with its characteristic
  polynomial.
* `ContractionPowersGeneral` — removal of the distinct-eigenvalue hypothesis by perturbation and
  continuity (`corollaryB_general`); the Kronecker determinant in eigenvalue form via
  Silvester's block-determinant theorem `Matrix.det_det`; the corollary `‖Tⁿ‖ ≤ n · r`.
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

/-- For `n = m + 2`, `weightedShift n a` is the matrix `exN m a` of the proof module. -/
private theorem weightedShift_eq_exN (m : ℕ) (a : ℂ) :
    weightedShift (m + 2) a = ContractionPowers.exN m a := by
  ext ⟨i, hi⟩ ⟨j, hj⟩
  simp only [weightedShift, ContractionPowers.exN, ContractionPowers.shiftOp,
    ContractionPowers.sig, of_apply, Pi.single_apply, Fin.ext_iff, Fin.val_last]
  split_ifs <;> first | rfl | (exfalso; omega) | ring

/-- **(1) The bound, determinant form.** For every `n × n` complex matrix `T` with `‖T‖ ≤ 1`,
`‖Tⁿ‖² ≤ 1 − Re det(1 − T̄ ⊗ T)`. -/
theorem norm_pow_sq_le_det_kron {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ)
    (hT : ‖toEuclideanCLM (n := Fin n) (𝕜 := ℂ) T‖ ≤ 1) :
    ‖toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (T ^ n)‖ ^ 2
      ≤ 1 - (det (1 - kroneckerMap (fun x y => x * y) (T.map star) T)).re := by
  exact ContractionPowers.corollaryB_general T hT

/-- **(2) The bound, eigenvalue form.** For every `n × n` complex matrix `T` with `‖T‖ ≤ 1` and
every enumeration `μ` of its eigenvalues with algebraic multiplicity,
`‖Tⁿ‖² ≤ 1 − Re ∏_{i,j} (1 − conj(μ i) · μ j)`. -/
theorem norm_pow_sq_le_eigenvalues {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ)
    (hT : ‖toEuclideanCLM (n := Fin n) (𝕜 := ℂ) T‖ ≤ 1)
    (μ : Fin n → ℂ) (hμ : Multiset.map μ univ.val = T.charpoly.roots) :
    ‖toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (T ^ n)‖ ^ 2
      ≤ 1 - (∏ i : Fin n, ∏ j : Fin n, (1 - star (μ i) * μ j)).re := by
  exact ContractionPowers.corollaryB_general_prodP T hT μ hμ

/-- **(3) The Kronecker determinant in eigenvalue form.** For every `n × n` complex matrix `T` and
every enumeration `μ` of its eigenvalues with algebraic multiplicity,
`det(1 − T̄ ⊗ T) = ∏_{i,j} (1 − conj(μ i) · μ j)`. -/
theorem det_kron_eq_prod_eigenvalues {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ)
    (μ : Fin n → ℂ) (hμ : Multiset.map μ univ.val = T.charpoly.roots) :
    det (1 - kroneckerMap (fun x y => x * y) (T.map star) T)
      = ∏ i : Fin n, ∏ j : Fin n, (1 - star (μ i) * μ j) := by
  rw [ContractionPowers.det_kron_eq_prod_eigenvalues, ← hμ, ← ContractionPowers.prodP_eq_multiset]
  rfl

/-- **(4)** Every `n × n` complex matrix has an enumeration of its eigenvalues with algebraic
multiplicity. -/
theorem exists_eigenvalue_enumeration {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ) :
    ∃ μ : Fin n → ℂ, Multiset.map μ univ.val = T.charpoly.roots := by
  exact ContractionPowers.exists_enum_roots T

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
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [weightedShift_eq_exN]
  refine ⟨ContractionPowers.exN_norm ha, ?_, ContractionPowers.exN_pow_norm ha, ?_⟩
  · rw [ContractionPowers.exN_charpoly]
    rfl
  · intro μ hμ
    exact ContractionPowers.exN_equality_enum ha μ hμ

/-- **(6) A Pták-type corollary.** If `‖T‖ ≤ 1` on `ℂⁿ` and every eigenvalue of `T` has modulus
at most `r`, then `‖Tⁿ‖ ≤ n · r`. -/
theorem norm_pow_le_mul_of_roots {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ)
    (hT : ‖toEuclideanCLM (n := Fin n) (𝕜 := ℂ) T‖ ≤ 1)
    (r : ℝ) (hr : ∀ x ∈ T.charpoly.roots, ‖x‖ ≤ r) :
    ‖toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (T ^ n)‖ ≤ n * r := by
  exact ContractionPowers.pow_norm_le_mul_eigenBound T hT r hr

/-- **(7) The Cauchy determinant**, over any field: if `1 − aᵢ bⱼ ≠ 0` for all `i, j`, then
`det[1/(1 − aᵢ bⱼ)] = ∏_{i<j} (aⱼ − aᵢ)(bⱼ − bᵢ) / ∏_{i,j} (1 − aᵢ bⱼ)`. -/
theorem det_cauchy {K : Type*} [hK : Field K] {n : ℕ} (a b : Fin n → K)
    (h : ∀ i j, 1 - a i * b j ≠ 0) :
    (Matrix.of fun i j => (1 - a i * b j)⁻¹).det
      = (∏ i : Fin n, ∏ j ∈ Ioi i, (a j - a i) * (b j - b i)) /
          ∏ i : Fin n, ∏ j : Fin n, (1 - a i * b j) := by
  exact ContractionPowers.det_cauchy a b h

end ContractionPowerBound
