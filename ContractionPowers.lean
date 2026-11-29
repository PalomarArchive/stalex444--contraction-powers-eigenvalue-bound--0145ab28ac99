module
public import Mathlib

@[expose] public section

/-!
# ContractionPowers — Cauchy determinant, Vandermonde Gramian, power bound for contractions

* `det_cauchy` — the Cauchy determinant `det[1/(1 - a_i b_j)]`, over any field.
* `posSemidef_sub_detRatio_smul` — `0 ≺ W ⪯ G` forces `W ⪰ (det W / det G) · G`.
* `theoremA` — the Vandermonde Gramian `W` against the Cauchy (Szegő-kernel) Gramian `G`:
  `W - P · G ⪰ 0`, `P = ∏_{i,j}(1 - conj λ_i λ_j)`, for distinct nodes in the open disk.
* `corollaryB` — `‖Tⁿ‖² ≤ 1 - Re P` for a diagonalizable contraction with distinct eigenvalues
  (Schur product theorem applied to `Δ ⊙ (W - P · G)`).
* `ex2_*`, `exN_*` — the weighted shift attaining the bound on the spectrum `(0, …, 0, a)`.
-/

open Matrix Polynomial Finset

namespace ContractionPowers

/-! ## 1. The Cauchy determinant, `1/(1 - a_i b_j)` form, over any field -/

section Cauchy

variable {K : Type*} [Field K] {n : ℕ}

/-- `∏_{k ≠ j} (X - b k)`. -/
noncomputable def nodalErase (b : Fin n → K) (j : Fin n) : K[X] :=
  ∏ k ∈ univ.erase j, (X - C (b k))

lemma nodalErase_monic (b : Fin n → K) (j : Fin n) : (nodalErase b j).Monic :=
  monic_prod_of_monic _ _ fun k _ => monic_X_sub_C (b k)

lemma nodalErase_natDegree (b : Fin n → K) (j : Fin n) :
    (nodalErase b j).natDegree = n - 1 := by
  unfold nodalErase
  rw [natDegree_finsetProd_X_sub_C_eq_card, card_erase_of_mem (mem_univ _), card_univ,
    Fintype.card_fin]

lemma eval_nodalErase_sum (b : Fin n → K) (j : Fin n) (x : K) :
    (nodalErase b j).eval x = ∑ m : Fin n, (nodalErase b j).coeff m * x ^ (m : ℕ) := by
  have hlt : (nodalErase b j).natDegree < n := by
    rw [nodalErase_natDegree]; have := j.pos; omega
  rw [eval_eq_sum_range' hlt,
    ← Fin.sum_univ_eq_sum_range (fun m => (nodalErase b j).coeff m * x ^ m)]

/-- The coefficient matrix of the polynomials `nodalErase b j`. -/
noncomputable def coeffMat (b : Fin n → K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun m j => (nodalErase b j).coeff m

lemma vandermonde_mul_coeffMat (b : Fin n → K) :
    vandermonde b * coeffMat b = diagonal fun j => ∏ k ∈ univ.erase j, (b j - b k) := by
  ext i j
  rw [mul_apply]
  simp only [vandermonde_apply, coeffMat, of_apply]
  have h1 : ∑ m : Fin n, b i ^ (m : ℕ) * (nodalErase b j).coeff m
      = (nodalErase b j).eval (b i) := by
    rw [eval_nodalErase_sum]; exact sum_congr rfl fun _ _ => mul_comm _ _
  rw [h1]
  simp only [nodalErase, eval_prod, eval_sub, eval_X, eval_C, diagonal_apply]
  split_ifs with h
  · subst h; rfl
  · exact prod_eq_zero (mem_erase.2 ⟨h, mem_univ _⟩) (sub_self _)

/-- Reversed evaluation: `∑_m a^{n-1-m} coeff_m = ∏_{k≠j} (1 - a b_k)`. -/
lemma rev_eval_nodalErase (b : Fin n → K) (j : Fin n) (a : K) :
    ∑ m : Fin n, a ^ (m.rev : ℕ) * (nodalErase b j).coeff m
      = ∏ k ∈ univ.erase j, (1 - a * b k) := by
  have hcard : (univ.erase j).card = n - 1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  by_cases ha : a = 0
  · subst ha
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by have := j.pos; omega⟩
    rw [sum_eq_single (Fin.last n')]
    · have hc := (nodalErase_monic b j).coeff_natDegree
      rw [nodalErase_natDegree] at hc
      simpa using hc
    · intro m _ hm
      have : (m.rev : ℕ) ≠ 0 := by
        intro h0
        apply hm
        ext; simp [Fin.val_rev] at h0 ⊢; omega
      rw [zero_pow this, zero_mul]
    · simp
  · have hsum : ∀ m : Fin n, a ^ (m.rev : ℕ) * (nodalErase b j).coeff m
        = a ^ (n - 1) * ((nodalErase b j).coeff m * a⁻¹ ^ (m : ℕ)) := by
      intro m
      have hm : (m : ℕ) ≤ n - 1 := by omega
      rw [Fin.val_rev, show n - (m + 1) = n - 1 - m by omega, pow_sub₀ _ ha hm, inv_pow]
      ring
    rw [sum_congr rfl fun m _ => hsum m, ← mul_sum, ← eval_nodalErase_sum]
    simp only [nodalErase, eval_prod, eval_sub, eval_X, eval_C]
    rw [← hcard, ← prod_const, ← prod_mul_distrib]
    refine prod_congr rfl fun k _ => ?_
    field_simp

/-- The numerator matrix `M_ij = ∏_{k≠j}(1 - a_i b_k)`. -/
lemma cauchyNum_eq (a b : Fin n → K) :
    (Matrix.of fun i j => ∏ k ∈ univ.erase j, (1 - a i * b k))
      = projVandermonde (fun _ => 1) a * coeffMat b := by
  ext i j
  rw [mul_apply]
  simp only [of_apply, projVandermonde_apply, one_pow, one_mul, coeffMat]
  rw [rev_eval_nodalErase]

lemma det_coeffMat (b : Fin n → K) (hb : Function.Injective b) :
    (coeffMat b).det = ∏ i : Fin n, ∏ j ∈ Ioi i, (b i - b j) := by
  have h := congrArg Matrix.det (vandermonde_mul_coeffMat b)
  rw [det_mul, det_diagonal, det_vandermonde] at h
  have hV : (∏ i : Fin n, ∏ j ∈ Ioi i, (b j - b i)) ≠ 0 := by
    rw [← det_vandermonde]; exact det_vandermonde_ne_zero_iff.mpr hb
  have hprod : (∏ j : Fin n, ∏ k ∈ univ.erase j, (b j - b k))
      = (∏ i : Fin n, ∏ j ∈ Ioi i, (b j - b i)) * ∏ i : Fin n, ∏ j ∈ Ioi i, (b i - b j) := by
    have hoff := prod_prod_Ioi_mul_eq_prod_prod_off_diag (fun x y : Fin n => b y - b x)
    rw [← prod_mul_distrib]
    simp_rw [← prod_mul_distrib]
    calc (∏ j : Fin n, ∏ k ∈ univ.erase j, (b j - b k))
        = ∏ i : Fin n, ∏ j ∈ {i}ᶜ, (b i - b j) :=
          prod_congr rfl fun j _ => prod_congr (by ext; simp) fun _ _ => rfl
      _ = ∏ i : Fin n, ∏ j ∈ Ioi i, (b i - b j) * (b j - b i) := hoff.symm
      _ = _ := prod_congr rfl fun i _ => prod_congr rfl fun j _ => mul_comm _ _
  rw [hprod] at h
  exact mul_left_cancel₀ hV h

/-- **Cauchy determinant** (`1/(1 - a_i b_j)` form), over any field. -/
theorem det_cauchy (a b : Fin n → K) (h : ∀ i j, 1 - a i * b j ≠ 0) :
    (Matrix.of fun i j => (1 - a i * b j)⁻¹).det
      = (∏ i : Fin n, ∏ j ∈ Ioi i, (a j - a i) * (b j - b i)) /
          ∏ i : Fin n, ∏ j : Fin n, (1 - a i * b j) := by
  have hF : ∀ i, (∏ j : Fin n, (1 - a i * b j)) ≠ 0 := fun i =>
    prod_ne_zero_iff.mpr fun j _ => h i j
  rw [eq_div_iff (prod_ne_zero_iff.mpr fun i _ => hF i)]
  by_cases hb : Function.Injective b
  · have hM : diagonal (fun i => ∏ j : Fin n, (1 - a i * b j)) *
        (Matrix.of fun i j => (1 - a i * b j)⁻¹)
        = Matrix.of fun i j => ∏ k ∈ univ.erase j, (1 - a i * b k) := by
      ext i j
      rw [diagonal_mul, of_apply, of_apply, ← mul_prod_erase univ _ (mem_univ j)]
      field_simp [h i j]
    have hd := congrArg Matrix.det hM
    rw [det_mul, det_diagonal, cauchyNum_eq, det_mul, det_projVandermonde,
      det_coeffMat b hb] at hd
    rw [mul_comm, hd]
    simp only [one_mul, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
    ring
  · obtain ⟨i₀, j₀, hij, hne⟩ : ∃ i₀ j₀, b i₀ = b j₀ ∧ i₀ ≠ j₀ := by
      by_contra hcon
      push Not at hcon
      exact hb fun x y hxy => hcon x y hxy
    rw [det_zero_of_column_eq hne (fun k => by simp [hij]), zero_mul]
    symm
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact prod_eq_zero (mem_univ i₀) (prod_eq_zero (mem_Ioi.mpr hlt) (by simp [hij]))
    · exact prod_eq_zero (mem_univ j₀) (prod_eq_zero (mem_Ioi.mpr hlt) (by simp [hij]))

end Cauchy

/-! ## 2. An abstract Loewner lemma: `0 ≺ W ⪯ G` forces `W ⪰ (det W / det G) · G` -/

section Loewner

open scoped ComplexOrder

/-- If `G ≻ 0`, `W ≻ 0` and `G - W ⪰ 0`, then `c := det W / det G` is real, `0 < c ≤ 1`, and
`W - c • G ⪰ 0`.  (Eigenvalues of `G^{-1/2} W G^{-1/2}` lie in `(0,1]`, so the least one
dominates their product.) -/
theorem posSemidef_sub_detRatio_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G W : Matrix ι ι ℂ} (hG : G.PosDef) (hW : W.PosDef) (hGW : (G - W).PosSemidef) :
    ∃ c : ℝ, W.det / G.det = c ∧ 0 < c ∧ c ≤ 1 ∧ (W - (c : ℂ) • G).PosSemidef := by
  set U := hG.1.eigenvectorUnitary with hU
  set μ := hG.1.eigenvalues with hμ
  have hμpos : ∀ k, 0 < μ k := hG.eigenvalues_pos
  have hspec : G = (U : Matrix ι ι ℂ) * diagonal (fun k => (μ k : ℂ)) * star (U : Matrix ι ι ℂ) := by
    have := hG.1.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  set D : Matrix ι ι ℂ := diagonal (fun k => (((Real.sqrt (μ k))⁻¹ : ℝ) : ℂ)) with hD
  set C : Matrix ι ι ℂ := (U : Matrix ι ι ℂ) * D with hC
  have hDstar : star D = D := by
    rw [hD, star_eq_conjTranspose, diagonal_conjTranspose]
    congr 1; funext k; simp
  have hCstar : star C = D * star (U : Matrix ι ι ℂ) := by
    rw [hC, star_mul, hDstar]
  have hCGC : star C * G * C = 1 := by
    rw [hCstar, hspec]
    have h1 : star (U : Matrix ι ι ℂ) * U = 1 := Unitary.coe_star_mul_self U
    calc D * star (U : Matrix ι ι ℂ) * ((U : Matrix ι ι ℂ) * diagonal (fun k => (μ k : ℂ)) *
          star (U : Matrix ι ι ℂ)) * ((U : Matrix ι ι ℂ) * D)
        = D * (star (U : Matrix ι ι ℂ) * U) * diagonal (fun k => (μ k : ℂ)) *
            (star (U : Matrix ι ι ℂ) * U) * D := by simp only [mul_assoc]
      _ = 1 := by
          rw [h1, mul_one, mul_one, hD, diagonal_mul_diagonal, diagonal_mul_diagonal,
            ← diagonal_one]
          congr 1; funext k
          have hs0 : Real.sqrt (μ k) ≠ 0 := (Real.sqrt_pos.2 (hμpos k)).ne'
          have hs : Real.sqrt (μ k) ^ 2 = μ k := Real.sq_sqrt (hμpos k).le
          have : (Real.sqrt (μ k))⁻¹ * μ k * (Real.sqrt (μ k))⁻¹ = 1 := by
            calc (Real.sqrt (μ k))⁻¹ * μ k * (Real.sqrt (μ k))⁻¹ = μ k / Real.sqrt (μ k) ^ 2 := by
                  ring
              _ = 1 := by rw [hs, div_self (hμpos k).ne']
          exact_mod_cast this
  have hdet1 : (star C).det * G.det * C.det = 1 := by
    rw [← det_mul, ← det_mul, hCGC, det_one]
  have hCunit : IsUnit C := (isUnit_iff_isUnit_det C).mpr
    (isUnit_iff_ne_zero.mpr fun h => by rw [h, mul_zero] at hdet1; exact zero_ne_one hdet1)
  set A : Matrix ι ι ℂ := star C * W * C with hAdef
  have hA : A.PosDef := by
    have := hW.conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.mpr hCunit)
    rwa [← star_eq_conjTranspose] at this
  have hIA : (1 - A).PosSemidef := by
    have := hGW.conjTranspose_mul_mul_same C
    rwa [← star_eq_conjTranspose, mul_sub, sub_mul, hCGC] at this
  have hdetA : A.det * G.det = W.det := by
    rw [hAdef, det_mul, det_mul]; linear_combination W.det * hdet1
  set ν := hA.1.eigenvalues with hν
  have hνpos : ∀ k, 0 < ν k := hA.eigenvalues_pos
  have hνle : ∀ k, ν k ≤ 1 := by
    intro k
    set e := hA.1.eigenvectorBasis k
    have h1 := hA.1.eigenvalues_eq k
    have h2 := hIA.re_dotProduct_nonneg (WithLp.ofLp e)
    rw [sub_mulVec, one_mulVec, dotProduct_sub, map_sub] at h2
    have h3 : star (WithLp.ofLp e) ⬝ᵥ WithLp.ofLp e = 1 := by
      have := EuclideanSpace.inner_eq_star_dotProduct e e
      rw [dotProduct_comm, inner_self_eq_norm_sq_to_K,
        (hA.1.eigenvectorBasis.orthonormal.1 k)] at this
      rw [← this]; simp
    rw [h3] at h2
    have h4 : ν k = RCLike.re (star (WithLp.ofLp e) ⬝ᵥ A *ᵥ WithLp.ofLp e) := h1
    rw [h4]; rw [show RCLike.re (1 : ℂ) = 1 from rfl] at h2; linarith
  set c : ℝ := ∏ k, ν k with hc
  have hdetAc : A.det = (c : ℂ) := by
    rw [hA.1.det_eq_prod_eigenvalues, hc, Complex.ofReal_prod]; rfl
  have hGdet : G.det ≠ 0 := hG.det_pos.ne'
  have hcle : ∀ k, c ≤ ν k := by
    intro k
    rw [hc, ← mul_prod_erase univ ν (mem_univ k)]
    exact mul_le_of_le_one_right (hνpos k).le
      (prod_le_one₀ (fun j _ => (hνpos j).le) (fun j _ => hνle j))
  refine ⟨c, ?_, prod_pos fun k _ => hνpos k,
    prod_le_one₀ (fun j _ => (hνpos j).le) (fun j _ => hνle j), ?_⟩
  · rw [div_eq_iff hGdet, ← hdetA, hdetAc]
  · set V := hA.1.eigenvectorUnitary with hV
    have hspecA : A = (V : Matrix ι ι ℂ) * diagonal (fun k => (ν k : ℂ)) *
        star (V : Matrix ι ι ℂ) := by
      have := hA.1.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at this
      exact this
    have hAc : A - (c : ℂ) • 1 = (V : Matrix ι ι ℂ) * diagonal (fun k => ((ν k - c : ℝ) : ℂ)) *
        star (V : Matrix ι ι ℂ) := by
      have hc1 : (c : ℂ) • (1 : Matrix ι ι ℂ)
          = (V : Matrix ι ι ℂ) * diagonal (fun _ => (c : ℂ)) * star (V : Matrix ι ι ℂ) := by
        rw [← smul_one_eq_diagonal, mul_smul_comm, mul_one, smul_mul_assoc,
          Unitary.mul_star_self_of_mem V.2]
      rw [hc1]
      nth_rewrite 1 [hspecA]
      rw [← sub_mul, ← mul_sub, diagonal_sub]
      congr 3; funext k; simp
    have hPSD : (A - (c : ℂ) • 1).PosSemidef := by
      rw [hAc]
      exact (Unitary.isUnit_coe.posSemidef_star_right_conjugate_iff).mpr
        (PosSemidef.diagonal fun k => Complex.zero_le_real.mpr (sub_nonneg.mpr (hcle k)))
    refine hCunit.posSemidef_star_left_conjugate_iff.mp ?_
    rwa [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, hCGC]

end Loewner

/-! ## 3. Theorem A: the Vandermonde Gramian against the Cauchy (Szegő-kernel) Gramian -/

section TheoremA

open scoped ComplexOrder

variable {n : ℕ} (lam : Fin n → ℂ)

/-- The Vandermonde matrix `V_{sj} = λ_j^s` (`s < n`). -/
noncomputable def vdm : Matrix (Fin n) (Fin n) ℂ := (vandermonde lam)ᵀ

/-- `W_ij = ∑_{s<n} (conj λ_i · λ_j)^s`. -/
noncomputable def gramW : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => ∑ s ∈ range n, (star (lam i) * lam j) ^ s

/-- `G_ij = 1/(1 - conj λ_i · λ_j)`. -/
noncomputable def cauchyG : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => (1 - star (lam i) * lam j)⁻¹

/-- `P = ∏_{i,j} (1 - conj λ_i · λ_j)`. -/
noncomputable def prodP : ℂ := ∏ i, ∏ j, (1 - star (lam i) * lam j)

/-- The moments `m_s(x) = ∑_j λ_j^s x_j`. -/
noncomputable def mom (x : Fin n → ℂ) (s : ℕ) : ℂ := ∑ j, lam j ^ s * x j

variable {lam}

lemma norm_star_mul_lt (hl : ∀ i, ‖lam i‖ < 1) (i j : Fin n) :
    ‖star (lam i) * lam j‖ < 1 := by
  rw [norm_mul, norm_star]
  exact (mul_le_of_le_one_right (norm_nonneg _) (hl j).le).trans_lt (hl i)

lemma one_sub_ne_zero (hl : ∀ i, ‖lam i‖ < 1) (i j : Fin n) :
    1 - star (lam i) * lam j ≠ 0 := by
  intro h
  have := norm_star_mul_lt hl i j
  rw [← sub_eq_zero.mp h, norm_one] at this
  exact lt_irrefl _ this

lemma gramW_eq : gramW lam = (vdm lam)ᴴ * vdm lam := by
  ext i j
  simp only [gramW, vdm, of_apply, mul_apply, conjTranspose_apply, transpose_apply,
    vandermonde_apply]
  rw [← Fin.sum_univ_eq_sum_range (fun s => (star (lam i) * lam j) ^ s)]
  refine sum_congr rfl fun s _ => ?_
  rw [star_pow, mul_pow]

lemma det_vdm_ne_zero (hinj : Function.Injective lam) : (vdm lam).det ≠ 0 := by
  rw [vdm, det_transpose]; exact det_vandermonde_ne_zero_iff.mpr hinj

lemma gramW_isHermitian : (gramW lam).IsHermitian := by
  rw [gramW_eq]; exact isHermitian_conjTranspose_mul_self _

/-- **Theorem A (i)**: `W = V*V ≻ 0` for distinct nodes. -/
theorem gramW_posDef (hinj : Function.Injective lam) : (gramW lam).PosDef := by
  rw [gramW_eq]
  apply PosDef.conjTranspose_mul_self
  rw [mulVec_injective_iff_isUnit, isUnit_iff_isUnit_det]
  exact (det_vdm_ne_zero hinj).isUnit

lemma prodP_ne_zero (hl : ∀ i, ‖lam i‖ < 1) : prodP lam ≠ 0 :=
  prod_ne_zero_iff.mpr fun i _ => prod_ne_zero_iff.mpr fun j _ => one_sub_ne_zero hl i j

/-- **Theorem A (ii)**: `det W = P · det G` (Cauchy determinant against `|det V|²`). -/
theorem det_gramW (hl : ∀ i, ‖lam i‖ < 1) :
    (gramW lam).det = prodP lam * (cauchyG lam).det := by
  have hc := det_cauchy (fun i => star (lam i)) lam (fun i j => one_sub_ne_zero hl i j)
  have hP := prodP_ne_zero hl
  rw [cauchyG, hc, gramW_eq, det_mul, det_conjTranspose, vdm, det_transpose, det_vandermonde]
  have : ∀ X : ℂ, prodP lam * (X / prodP lam) = X := fun X => by field_simp
  rw [prodP] at this ⊢
  rw [this]
  simp only [star_prod, star_sub, ← prod_mul_distrib]

lemma term_eq (x : Fin n → ℂ) (s : ℕ) :
    ∑ i, ∑ j, star (x i) * ((star (lam i) * lam j) ^ s * x j)
      = ((‖mom lam x s‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.ofReal_pow, ← Complex.conj_mul', mom, map_sum, sum_mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [map_mul, map_pow, Complex.star_def]
  ring

lemma quad_gramW (x : Fin n → ℂ) :
    star x ⬝ᵥ (gramW lam *ᵥ x) = ((∑ s ∈ range n, ‖mom lam x s‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.ofReal_sum]
  simp only [← term_eq]
  simp only [dotProduct, mulVec, gramW, of_apply, Pi.star_apply, sum_mul, mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]

lemma hasSum_quad_cauchyG (hl : ∀ i, ‖lam i‖ < 1) (x : Fin n → ℂ) :
    HasSum (fun s => ((‖mom lam x s‖ ^ 2 : ℝ) : ℂ)) (star x ⬝ᵥ (cauchyG lam *ᵥ x)) := by
  have h : ∀ i j, HasSum (fun s => star (x i) * ((star (lam i) * lam j) ^ s * x j))
      (star (x i) * (cauchyG lam i j * x j)) := fun i j =>
    ((hasSum_geometric_of_norm_lt_one (norm_star_mul_lt hl i j)).mul_right (x j)).mul_left
      (star (x i))
  have h2 := hasSum_sum (fun i (_ : i ∈ (univ : Finset (Fin n))) =>
    hasSum_sum (fun j (_ : j ∈ (univ : Finset (Fin n))) => h i j))
  simp only [← term_eq]
  convert h2 using 1
  simp only [dotProduct, mulVec, Pi.star_apply, mul_sum]

lemma quad_cauchyG_real (hl : ∀ i, ‖lam i‖ < 1) (x : Fin n → ℂ) :
    HasSum (fun s => ‖mom lam x s‖ ^ 2) (star x ⬝ᵥ (cauchyG lam *ᵥ x)).re ∧
      (star x ⬝ᵥ (cauchyG lam *ᵥ x)).im = 0 := by
  obtain ⟨h1, h2⟩ := (Complex.hasSum_iff _ _).mp (hasSum_quad_cauchyG hl x)
  simp only [Complex.ofReal_re, Complex.ofReal_im] at h1 h2
  exact ⟨h1, (hasSum_zero.unique h2).symm⟩

lemma cauchyG_isHermitian : (cauchyG lam).IsHermitian := by
  ext i j
  simp [cauchyG, conjTranspose_apply, mul_comm]

/-- `G ≻ 0`. -/
theorem cauchyG_posDef (hl : ∀ i, ‖lam i‖ < 1) (hinj : Function.Injective lam) :
    (cauchyG lam).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos cauchyG_isHermitian fun x hx => ?_
  obtain ⟨hr, hi⟩ := quad_cauchyG_real hl x
  have hW := (gramW_posDef hinj).re_dotProduct_pos hx
  rw [quad_gramW] at hW
  have hW' : 0 < ∑ s ∈ range n, ‖mom lam x s‖ ^ 2 := by
    simp only [RCLike.re_to_complex, Complex.ofReal_re] at hW; exact hW
  have hle := sum_le_hasSum (range n) (fun _ _ => sq_nonneg _) hr
  rw [Complex.lt_def]
  exact ⟨by simp only [Complex.zero_re]; linarith, by simp [hi]⟩

/-- `G - W ⪰ 0`. -/
theorem cauchyG_sub_gramW_posSemidef (hl : ∀ i, ‖lam i‖ < 1) :
    (cauchyG lam - gramW lam).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (cauchyG_isHermitian.sub gramW_isHermitian) fun x => ?_
  obtain ⟨hr, hi⟩ := quad_cauchyG_real hl x
  have hle := sum_le_hasSum (range n) (fun _ _ => sq_nonneg _) hr
  rw [sub_mulVec, dotProduct_sub, quad_gramW, Complex.le_def]
  refine ⟨?_, ?_⟩
  · simp only [Complex.zero_re, Complex.sub_re, Complex.ofReal_re]; linarith
  · rw [Complex.sub_im, Complex.ofReal_im, hi, Complex.zero_im, sub_zero]

/-- **Theorem A** (distinct nodes in the open unit disk): `W = V*V ≻ 0`, `det W = P · det G`,
`P` is real with `0 < P ≤ 1`, and `W - P • G ⪰ 0`. -/
theorem theoremA (hl : ∀ i, ‖lam i‖ < 1) (hinj : Function.Injective lam) :
    gramW lam = (vdm lam)ᴴ * vdm lam ∧ (gramW lam).PosDef ∧
      (gramW lam).det = prodP lam * (cauchyG lam).det ∧
      (∃ p : ℝ, prodP lam = p ∧ 0 < p ∧ p ≤ 1) ∧
      (gramW lam - prodP lam • cauchyG lam).PosSemidef := by
  obtain ⟨c, hc, hc0, hc1, hpsd⟩ := posSemidef_sub_detRatio_smul (cauchyG_posDef hl hinj)
    (gramW_posDef hinj) (cauchyG_sub_gramW_posSemidef hl)
  have hGdet : (cauchyG lam).det ≠ 0 := (cauchyG_posDef hl hinj).det_pos.ne'
  have hPc : prodP lam = c := by
    rw [← hc, det_gramW hl, mul_div_cancel_right₀ _ hGdet]
  refine ⟨gramW_eq, gramW_posDef hinj, det_gramW hl, ⟨c, hPc, hc0, hc1⟩, ?_⟩
  rwa [hPc]

end TheoremA

/-! ## 4. Corollary B: `‖Tⁿ‖² ≤ 1 - P` for diagonalizable contractions with distinct eigenvalues

Route (finite-dimensional, no von Neumann / Sarason): with `Γ = S*S` the Gramian of the
eigenvectors and `Δ = Γ - Λ*ΓΛ ⪰ 0` (contractivity), one has the entrywise identity
`Δ ⊙ (W - P·G) = (1 - P)·Γ - (Λⁿ)*ΓΛⁿ`; the Schur product theorem and Theorem A give `⪰ 0`. -/

section CorollaryB

open scoped ComplexOrder

variable {n : ℕ}

lemma quad_mul (A : Matrix (Fin n) (Fin n) ℂ) (c : Fin n → ℂ) :
    star (A *ᵥ c) ⬝ᵥ (A *ᵥ c) = star c ⬝ᵥ ((Aᴴ * A) *ᵥ c) := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]

lemma pow_mul_eq (T S : Matrix (Fin n) (Fin n) ℂ) (lam : Fin n → ℂ)
    (hTS : T * S = S * diagonal lam) (k : ℕ) :
    T ^ k * S = S * diagonal (fun i => lam i ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, ih, ← mul_assoc, hTS, mul_assoc, diagonal_mul_diagonal]
    congr 2; funext i; rw [pow_succ']

/-- **Corollary B, quadratic-form version.** -/
theorem corollaryB_quad (T S : Matrix (Fin n) (Fin n) ℂ) (lam : Fin n → ℂ)
    (hS : IsUnit S) (hTS : T * S = S * diagonal lam)
    (hl : ∀ i, ‖lam i‖ < 1) (hinj : Function.Injective lam)
    (hcontr : ∀ y, star (T *ᵥ y) ⬝ᵥ (T *ᵥ y) ≤ star y ⬝ᵥ y) (y : Fin n → ℂ) :
    star ((T ^ n) *ᵥ y) ⬝ᵥ ((T ^ n) *ᵥ y) ≤ (1 - prodP lam) * (star y ⬝ᵥ y) := by
  set Γ : Matrix (Fin n) (Fin n) ℂ := Sᴴ * S with hΓ
  set L : Matrix (Fin n) (Fin n) ℂ := diagonal lam with hL
  set Ln : Matrix (Fin n) (Fin n) ℂ := diagonal (fun i => lam i ^ n) with hLn
  set Δ : Matrix (Fin n) (Fin n) ℂ := Γ - Lᴴ * Γ * L with hΔ
  have hΓherm : Γ.IsHermitian := isHermitian_conjTranspose_mul_self S
  have hΔpsd : Δ.PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun c => ?_
    · exact hΓherm.sub (isHermitian_conjTranspose_mul_mul L hΓherm)
    · have h1 := quad_mul S c
      have h2 := quad_mul (S * L) c
      have hSL : (S * L)ᴴ * (S * L) = Lᴴ * Γ * L := by
        rw [conjTranspose_mul, hΓ]; simp only [mul_assoc]
      rw [hSL] at h2
      have hT : (S * L) *ᵥ c = T *ᵥ (S *ᵥ c) := by rw [mulVec_mulVec, hTS]
      rw [hT] at h2
      rw [hΔ, sub_mulVec, dotProduct_sub, ← h1, ← h2, sub_nonneg]
      exact hcontr _
  obtain ⟨-, -, -, -, hA⟩ := theoremA hl hinj
  have hH := hΔpsd.hadamard hA
  have hid : Δ ⊙ (gramW lam - prodP lam • cauchyG lam) = (1 - prodP lam) • Γ - Lnᴴ * Γ * Ln := by
    ext i j
    have hW : (1 - star (lam i) * lam j) * gramW lam i j = 1 - (star (lam i) * lam j) ^ n := by
      simp only [gramW, of_apply]; exact mul_neg_geom_sum _ _
    have hG : (1 - star (lam i) * lam j) * cauchyG lam i j = 1 := by
      simp only [cauchyG, of_apply]; exact mul_inv_cancel₀ (one_sub_ne_zero hl i j)
    simp only [hΔ, hLn, hL, hadamard_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      diagonal_conjTranspose, diagonal_mul, mul_diagonal, Pi.star_apply]
    rw [star_pow, mul_pow] at *
    linear_combination (Γ i j) * hW - prodP lam * Γ i j * hG
  rw [hid] at hH
  have hq := hH.dotProduct_mulVec_nonneg (S⁻¹ *ᵥ y)
  have hSy : S *ᵥ (S⁻¹ *ᵥ y) = y := by
    rw [mulVec_mulVec, mul_nonsing_inv S ((isUnit_iff_isUnit_det S).mp hS), one_mulVec]
  have e1 := quad_mul S (S⁻¹ *ᵥ y)
  have e2 := quad_mul (S * Ln) (S⁻¹ *ᵥ y)
  have hSL : (S * Ln)ᴴ * (S * Ln) = Lnᴴ * Γ * Ln := by
    rw [conjTranspose_mul, hΓ]; simp only [mul_assoc]
  rw [hSL] at e2
  have hT : (S * Ln) *ᵥ (S⁻¹ *ᵥ y) = (T ^ n) *ᵥ y := by
    rw [hLn, ← pow_mul_eq T S lam hTS n, ← mulVec_mulVec, hSy]
  rw [hT] at e2
  rw [hSy] at e1
  rw [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul, ← e1,
    ← e2, sub_nonneg] at hq
  exact hq

lemma dot_self_eq (v : Fin n → ℂ) :
    star v ⬝ᵥ v = ((‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Fin n))‖ ^ 2 : ℝ) : ℂ) := by
  have := EuclideanSpace.inner_eq_star_dotProduct (WithLp.toLp 2 v) (WithLp.toLp 2 v)
  rw [dotProduct_comm, inner_self_eq_norm_sq_to_K] at this
  rw [Complex.ofReal_pow]
  exact this.symm

/-- **Corollary B** (operator norm on `EuclideanSpace ℂ (Fin n)`): if `T = S Λ S⁻¹` with
`Λ = diag(λ)`, the `λ_i` distinct, and `‖T‖ ≤ 1`, then `‖Tⁿ‖² ≤ 1 - P`,
`P = ∏_{i,j}(1 - conj λ_i λ_j)` (real; its real part is taken). -/
theorem corollaryB (T S : Matrix (Fin n) (Fin n) ℂ) (lam : Fin n → ℂ)
    (hS : IsUnit S) (hT : T = S * diagonal lam * S⁻¹) (hinj : Function.Injective lam)
    (hT1 : ‖toEuclideanCLM (n := Fin n) (𝕜 := ℂ) T‖ ≤ 1) :
    ‖toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (T ^ n)‖ ^ 2 ≤ 1 - (prodP lam).re := by
  have hSdet : IsUnit S.det := (isUnit_iff_isUnit_det S).mp hS
  have hTS : T * S = S * diagonal lam := by
    rw [hT, mul_assoc, nonsing_inv_mul S hSdet, mul_one]
  have hnorm : ∀ y : Fin n → ℂ, ‖(WithLp.toLp 2 (T *ᵥ y) : EuclideanSpace ℂ (Fin n))‖ ≤
      ‖(WithLp.toLp 2 y : EuclideanSpace ℂ (Fin n))‖ := by
    intro y
    have := (toEuclideanCLM (n := Fin n) (𝕜 := ℂ) T).le_of_opNorm_le hT1 (WithLp.toLp 2 y)
    rwa [toEuclideanCLM_toLp, one_mul] at this
  have hcontr : ∀ y, star (T *ᵥ y) ⬝ᵥ (T *ᵥ y) ≤ star y ⬝ᵥ y := by
    intro y
    rw [dot_self_eq, dot_self_eq]
    exact Complex.real_le_real.mpr (pow_le_pow_left₀ (norm_nonneg _) (hnorm y) 2)
  by_cases hl : ∀ i, ‖lam i‖ < 1
  · obtain ⟨-, -, -, ⟨p, hp, -, hp1⟩, -⟩ := theoremA hl hinj
    have hq := corollaryB_quad T S lam hS hTS hl hinj hcontr
    rw [hp, Complex.ofReal_re]
    have hbound : ∀ x : EuclideanSpace ℂ (Fin n),
        ‖toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (T ^ n) x‖ ≤ Real.sqrt (1 - p) * ‖x‖ := by
      intro x
      have hx : x = WithLp.toLp 2 (WithLp.ofLp x) := rfl
      have h := hq (WithLp.ofLp x)
      rw [dot_self_eq, dot_self_eq, hp, ← hx, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        ← Complex.ofReal_mul, Complex.real_le_real] at h
      rw [hx, toEuclideanCLM_toLp, ← hx]
      rw [← Real.sqrt_sq (norm_nonneg (WithLp.toLp 2 ((T ^ n) *ᵥ WithLp.ofLp x) :
          EuclideanSpace ℂ (Fin n))), ← Real.sqrt_sq (norm_nonneg x), ← Real.sqrt_mul
          (sub_nonneg.mpr hp1)]
      exact Real.sqrt_le_sqrt h
    have hop := ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) hbound
    calc ‖toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (T ^ n)‖ ^ 2 ≤ Real.sqrt (1 - p) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hop 2
      _ = 1 - p := Real.sq_sqrt (sub_nonneg.mpr hp1)
  · push Not at hl
    obtain ⟨i₀, hi₀⟩ := hl
    -- the eigenvalue `λ_{i₀}` has modulus `≤ 1` by contractivity, hence `= 1`, hence `P = 0`
    have hev : T *ᵥ (S *ᵥ Pi.single i₀ 1) = lam i₀ • (S *ᵥ Pi.single i₀ 1) := by
      rw [mulVec_mulVec, hTS, ← mulVec_mulVec, diagonal_mulVec_single, mul_one, ← mulVec_smul]
      congr 1
      ext k
      by_cases hk : k = i₀
      · subst hk; simp
      · simp [hk]
    have hv0 : (WithLp.toLp 2 (S *ᵥ Pi.single i₀ 1) : EuclideanSpace ℂ (Fin n)) ≠ 0 := by
      intro h
      have h' : S *ᵥ Pi.single i₀ (1 : ℂ) = 0 := by
        simpa using congrArg WithLp.ofLp h
      have := eq_zero_of_mulVec_eq_zero (hSdet.ne_zero) h'
      have := congrFun this i₀
      simp at this
    have hle := hnorm (S *ᵥ Pi.single i₀ 1)
    rw [hev, WithLp.toLp_smul, norm_smul] at hle
    have hle1 : ‖lam i₀‖ ≤ 1 := by
      have hpos := norm_pos_iff.mpr hv0
      nlinarith
    have heq : ‖lam i₀‖ = 1 := le_antisymm hle1 hi₀
    have hP : prodP lam = 0 := by
      refine prod_eq_zero (mem_univ i₀) (prod_eq_zero (mem_univ i₀) ?_)
      rw [Complex.star_def, Complex.conj_mul', heq]; simp
    rw [hP, Complex.zero_re, sub_zero]
    have hn : 0 < n := Fin.pos i₀
    have h1 : ‖toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (T ^ n)‖ ≤ 1 := by
      rw [map_pow]
      exact (norm_pow_le' _ hn).trans (pow_le_one₀ (norm_nonneg _) hT1)
    exact pow_le_one₀ (norm_nonneg _) h1

end CorollaryB

/-! ## 5. The equality example, `n = 2`

`T e₀ = √(1-|a|²) e₁`, `T e₁ = a e₁` (spectrum `{0, a}`): `‖T‖ = 1`, `‖T²‖ = |a|`, and
`‖T²‖² = 1 - P(0, a)`, so Corollary B is attained. -/

section Example2

/-- `σ(a) = √(1 - |a|²)`. -/
noncomputable def sig (a : ℂ) : ℝ := Real.sqrt (1 - ‖a‖ ^ 2)

lemma sig_sq {a : ℂ} (ha : ‖a‖ ≤ 1) : sig a ^ 2 = 1 - ‖a‖ ^ 2 :=
  Real.sq_sqrt (by nlinarith [norm_nonneg a])

lemma sig_nonneg (a : ℂ) : 0 ≤ sig a := Real.sqrt_nonneg _

/-- The extremal `2 × 2` weighted shift. -/
noncomputable def ex2 (a : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 0; (sig a : ℂ), a]

lemma ex2_mulVec (a : ℂ) (y : Fin 2 → ℂ) :
    ex2 a *ᵥ y = ![0, (sig a : ℂ) * y 0 + a * y 1] := by
  ext i; fin_cases i; all_goals simp [ex2, mulVec, dotProduct, Fin.sum_univ_two]

lemma ex2_sq_mulVec (a : ℂ) (y : Fin 2 → ℂ) :
    (ex2 a ^ 2) *ᵥ y = ![0, a * ((sig a : ℂ) * y 0 + a * y 1)] := by
  rw [pow_two, ← mulVec_mulVec, ex2_mulVec, ex2_mulVec]
  simp

lemma ex2_eigen (a : ℂ) :
    ex2 a *ᵥ ![a, -(sig a : ℂ)] = 0 ∧ ex2 a *ᵥ ![0, 1] = a • ![0, 1] := by
  refine ⟨?_, ?_⟩ <;> rw [ex2_mulVec] <;> ext i <;> fin_cases i <;> simp
  ring

lemma norm_sq_fin2 (v : Fin 2 → ℂ) :
    ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Fin 2))‖ ^ 2 = ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]

lemma key_ineq {a : ℂ} (ha : ‖a‖ ≤ 1) (u v : ℂ) :
    ‖(sig a : ℂ) * u + a * v‖ ^ 2 ≤ ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  have h1 : ‖(sig a : ℂ) * u + a * v‖ ≤ sig a * ‖u‖ + ‖a‖ * ‖v‖ := by
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sig_nonneg a)]
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hs := sig_sq ha
  nlinarith [sq_nonneg (sig a * ‖v‖ - ‖a‖ * ‖u‖), norm_nonneg u, norm_nonneg v]

/-- The test vector `y* = (σ, conj a)`. -/
noncomputable def ystar (a : ℂ) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![(sig a : ℂ), star a]

lemma norm_ystar {a : ℂ} (ha : ‖a‖ ≤ 1) : ‖ystar a‖ = 1 := by
  have h : ‖ystar a‖ ^ 2 = 1 := by
    rw [ystar, norm_sq_fin2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.norm_real, norm_star,
      Real.norm_of_nonneg (sig_nonneg a), sig_sq ha]
    ring
  have := norm_nonneg (ystar a)
  nlinarith

lemma ex2_ystar {a : ℂ} (ha : ‖a‖ ≤ 1) :
    (sig a : ℂ) * (sig a : ℂ) + a * star a = 1 := by
  rw [← Complex.ofReal_mul, Complex.star_def, Complex.mul_conj', ← sq, ← Complex.ofReal_pow,
    sig_sq ha]
  push_cast; ring

/-- `‖T‖ = 1`. -/
theorem ex2_norm {a : ℂ} (ha : ‖a‖ ≤ 1) :
    ‖toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (ex2 a)‖ = 1 := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    have hx : x = WithLp.toLp 2 (WithLp.ofLp x) := rfl
    rw [hx, toEuclideanCLM_toLp, ex2_mulVec, one_mul]
    have h := key_ineq ha (WithLp.ofLp x 0) (WithLp.ofLp x 1)
    have h' : ‖(WithLp.toLp 2 ![0, (sig a : ℂ) * WithLp.ofLp x 0 + a * WithLp.ofLp x 1] :
        EuclideanSpace ℂ (Fin 2))‖ ^ 2 ≤ ‖(WithLp.toLp 2 (WithLp.ofLp x) :
        EuclideanSpace ℂ (Fin 2))‖ ^ 2 := by
      rw [norm_sq_fin2, norm_sq_fin2]; simpa using h
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h'
  · have h := (toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (ex2 a)).le_opNorm (ystar a)
    rw [norm_ystar ha, mul_one, ystar, toEuclideanCLM_toLp, ex2_mulVec] at h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
    rw [ex2_ystar ha] at h
    have h1 : ‖(WithLp.toLp 2 ![(0 : ℂ), 1] : EuclideanSpace ℂ (Fin 2))‖ = 1 := by
      have hh : ‖(WithLp.toLp 2 ![(0 : ℂ), 1] : EuclideanSpace ℂ (Fin 2))‖ ^ 2 = 1 := by
        rw [norm_sq_fin2]; simp
      have := norm_nonneg (WithLp.toLp 2 ![(0 : ℂ), 1] : EuclideanSpace ℂ (Fin 2))
      nlinarith
    rwa [h1] at h

/-- `‖T²‖ = |a|`. -/
theorem ex2_sq_norm {a : ℂ} (ha : ‖a‖ ≤ 1) :
    ‖toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (ex2 a ^ 2)‖ = ‖a‖ := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) fun x => ?_
    have hx : x = WithLp.toLp 2 (WithLp.ofLp x) := rfl
    rw [hx, toEuclideanCLM_toLp, ex2_sq_mulVec]
    have h := key_ineq ha (WithLp.ofLp x 0) (WithLp.ofLp x 1)
    have h' : ‖(WithLp.toLp 2 ![0, a * ((sig a : ℂ) * WithLp.ofLp x 0 + a * WithLp.ofLp x 1)] :
        EuclideanSpace ℂ (Fin 2))‖ ^ 2 ≤ (‖a‖ * ‖(WithLp.toLp 2 (WithLp.ofLp x) :
        EuclideanSpace ℂ (Fin 2))‖) ^ 2 := by
      rw [mul_pow, norm_sq_fin2, norm_sq_fin2]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, norm_zero, norm_mul, mul_pow]
      have := sq_nonneg ‖a‖
      have h0 : (0 : ℝ) ^ 2 = 0 := by norm_num
      rw [h0, zero_add]
      exact mul_le_mul_of_nonneg_left h this
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h'
  · have h := (toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (ex2 a ^ 2)).le_opNorm (ystar a)
    rw [norm_ystar ha, mul_one, ystar, toEuclideanCLM_toLp, ex2_sq_mulVec] at h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
    rw [ex2_ystar ha, mul_one] at h
    have h1 : ‖(WithLp.toLp 2 ![(0 : ℂ), a] : EuclideanSpace ℂ (Fin 2))‖ = ‖a‖ := by
      have hh : ‖(WithLp.toLp 2 ![(0 : ℂ), a] : EuclideanSpace ℂ (Fin 2))‖ ^ 2 = ‖a‖ ^ 2 := by
        rw [norm_sq_fin2]; simp
      have := norm_nonneg (WithLp.toLp 2 ![(0 : ℂ), a] : EuclideanSpace ℂ (Fin 2))
      exact (pow_left_inj₀ this (norm_nonneg a) two_ne_zero).mp hh
    rwa [h1] at h

lemma prodP_zero_a (a : ℂ) : prodP ![0, a] = 1 - ((‖a‖ ^ 2 : ℝ) : ℂ) := by
  simp [prodP, Fin.prod_univ_two, Complex.conj_mul']

/-- **Equality in Corollary B at `n = 2`**: `‖T²‖² = 1 - P(0, a)`. -/
theorem ex2_equality {a : ℂ} (ha : ‖a‖ ≤ 1) :
    ‖toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (ex2 a ^ 2)‖ ^ 2 = 1 - (prodP ![0, a]).re := by
  rw [ex2_sq_norm ha, prodP_zero_a, Complex.sub_re, Complex.one_re, Complex.ofReal_re]
  ring

end Example2

/-! ## 6. The equality example for every `n = m + 2`

`T e_k = e_{k+1}` (`k < m`), `T e_m = σ e_{m+1}`, `T e_{m+1} = a e_{m+1}` on `ℂ^{m+2}`
(0-indexed; `σ = √(1-|a|²)`).  Then `‖T‖ = 1` and `‖T^{m+2}‖ = |a|`; at the spectrum
`(0,…,0,a)` (with multiplicity) `P = 1 - |a|²`, so `‖Tⁿ‖² = 1 - P`. -/

section ExampleN

variable (m : ℕ) (a : ℂ)

/-- The action of the weighted shift. -/
noncomputable def shiftOp (y : Fin (m + 2) → ℂ) : Fin (m + 2) → ℂ := fun i =>
  if (i : ℕ) = 0 then 0
  else if h : (i : ℕ) ≤ m then y ⟨(i : ℕ) - 1, by omega⟩
  else (sig a : ℂ) * y ⟨m, by omega⟩ + a * y (Fin.last (m + 1))

/-- Its matrix. -/
noncomputable def exN : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ :=
  Matrix.of fun i j => shiftOp m a (Pi.single j 1) i

/-- `ℕ`-indexed basis vectors. -/
def eps (k : ℕ) : Fin (m + 2) → ℂ := fun i => if (i : ℕ) = k then 1 else 0

variable {m a}

lemma exN_mulVec (y : Fin (m + 2) → ℂ) : exN m a *ᵥ y = shiftOp m a y := by
  ext i
  simp only [mulVec, dotProduct, exN, of_apply, shiftOp]
  split_ifs with h0 h1
  · simp
  · simp [Pi.single_apply]
  · simp [Pi.single_apply, add_mul, sum_add_distrib]

lemma exN_pow_mulVec (k : ℕ) (y : Fin (m + 2) → ℂ) :
    (exN m a ^ k) *ᵥ y = (shiftOp m a)^[k] y := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← mulVec_mulVec, ih, exN_mulVec, Function.iterate_succ_apply']

lemma shiftOp_smul (c : ℂ) (y : Fin (m + 2) → ℂ) :
    shiftOp m a (c • y) = c • shiftOp m a y := by
  funext i
  simp only [shiftOp, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

lemma shiftOp_add (y z : Fin (m + 2) → ℂ) :
    shiftOp m a (y + z) = shiftOp m a y + shiftOp m a z := by
  funext i
  simp only [shiftOp, Pi.add_apply]
  split_ifs <;> ring

lemma shiftOp_eps_lt {k : ℕ} (hk : k < m) : shiftOp m a (eps m k) = eps m (k + 1) := by
  funext ⟨i, hi⟩
  simp only [shiftOp, eps, Fin.val_last]
  split_ifs <;> first | rfl | (exfalso; omega) | simp

lemma shiftOp_eps_m : shiftOp m a (eps m m) = (sig a : ℂ) • eps m (m + 1) := by
  funext ⟨i, hi⟩
  simp only [shiftOp, eps, Pi.smul_apply, smul_eq_mul, Fin.val_last]
  split_ifs <;> first | rfl | (exfalso; omega) | simp

lemma shiftOp_eps_last : shiftOp m a (eps m (m + 1)) = a • eps m (m + 1) := by
  funext ⟨i, hi⟩
  simp only [shiftOp, eps, Pi.smul_apply, smul_eq_mul, Fin.val_last]
  split_ifs <;> first | rfl | (exfalso; omega) | simp

lemma iterate_eps {k : ℕ} (hk : k ≤ m) (j : ℕ) :
    (shiftOp m a)^[j] (eps m k) = if k + j ≤ m then eps m (k + j)
      else ((sig a : ℂ) * a ^ (k + j - (m + 1))) • eps m (m + 1) := by
  induction j with
  | zero => rw [Function.iterate_zero, id_eq, add_zero, ite_eq_left hk]
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih]
    by_cases h1 : k + (j + 1) ≤ m
    · have h2 : k + j ≤ m := by omega
      rw [ite_eq_left h2, ite_eq_left h1, shiftOp_eps_lt (by omega)]
      rfl
    · rw [ite_eq_right h1]
      by_cases h2 : k + j ≤ m
      · have h3 : k + j = m := by omega
        rw [ite_eq_left h2, h3, shiftOp_eps_m, show k + (j + 1) - (m + 1) = 0 by omega, pow_zero,
          mul_one]
      · rw [ite_eq_right h2, shiftOp_smul, shiftOp_eps_last, smul_smul,
          show k + (j + 1) - (m + 1) = k + j - (m + 1) + 1 by omega, pow_succ, mul_assoc]

lemma iterate_eps_last (j : ℕ) :
    (shiftOp m a)^[j] (eps m (m + 1)) = a ^ j • eps m (m + 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, shiftOp_smul, shiftOp_eps_last, smul_smul, pow_succ]

/-- The row vector of `T^{m+2} = e_{m+1} ⊗ w`. -/
noncomputable def wvec (m : ℕ) (a : ℂ) : Fin (m + 2) → ℂ := fun k =>
  if (k : ℕ) ≤ m then (sig a : ℂ) * a ^ ((k : ℕ) + 1) else a ^ (m + 2)

lemma eps_eq_single (k : Fin (m + 2)) : eps m k = Pi.single k 1 := by
  funext i
  simp only [eps, Pi.single_apply, Fin.ext_iff]

lemma exN_pow_eps (k : Fin (m + 2)) :
    (exN m a ^ (m + 2)) *ᵥ eps m k = wvec m a k • eps m (m + 1) := by
  rw [exN_pow_mulVec, wvec]
  by_cases hk : (k : ℕ) ≤ m
  · rw [iterate_eps hk, ite_eq_right (by omega), ite_eq_left hk,
      show (k : ℕ) + (m + 2) - (m + 1) = k + 1 by omega]
  · have hk' : (k : ℕ) = m + 1 := by omega
    rw [hk', iterate_eps_last, ite_eq_right (by omega)]

lemma exN_pow_mulVec_eq (y : Fin (m + 2) → ℂ) :
    (exN m a ^ (m + 2)) *ᵥ y = (∑ k, y k * wvec m a k) • eps m (m + 1) := by
  have hy : y = ∑ k, y k • eps m k := by
    funext i
    simp [eps_eq_single, Pi.single_apply]
  conv_lhs => rw [hy]
  rw [mulVec_sum, sum_smul]
  refine sum_congr rfl fun k _ => ?_
  rw [mulVec_smul, exN_pow_eps, smul_smul]

lemma norm_toLp_smul_eps_last (c : ℂ) :
    ‖(WithLp.toLp 2 (c • eps m (m + 1)) : EuclideanSpace ℂ (Fin (m + 2)))‖ = ‖c‖ := by
  have h : ‖(WithLp.toLp 2 (c • eps m (m + 1)) : EuclideanSpace ℂ (Fin (m + 2)))‖ ^ 2
      = ‖c‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    rw [sum_eq_single (Fin.last (m + 1))]
    · simp [eps]
    · intro i _ hi
      have : (i : ℕ) ≠ m + 1 := fun h => hi (Fin.ext (by simpa using h))
      simp [eps, this]
    · simp
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

lemma norm_sq_wvec {a : ℂ} (ha : ‖a‖ ≤ 1) :
    ‖(WithLp.toLp 2 (wvec m a) : EuclideanSpace ℂ (Fin (m + 2)))‖ ^ 2 = ‖a‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
  have hlast : ‖WithLp.ofLp (WithLp.toLp 2 (wvec m a)) (Fin.last (m + 1))‖ ^ 2
      = (‖a‖ ^ 2) ^ (m + 2) := by
    simp [wvec, norm_pow, ← pow_mul, mul_comm]
  have hcast : ∀ k : Fin (m + 1),
      ‖WithLp.ofLp (WithLp.toLp 2 (wvec m a)) (Fin.castSucc k)‖ ^ 2
        = (1 - ‖a‖ ^ 2) * (‖a‖ ^ 2) ^ ((k : ℕ) + 1) := by
    intro k
    have hk : (k : ℕ) ≤ m := by have := k.isLt; omega
    simp only [wvec, Fin.val_castSucc, ite_eq_left hk, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (sig_nonneg a), norm_pow, mul_pow, sig_sq ha, ← pow_mul]
    ring
  rw [hlast, sum_congr rfl fun k _ => hcast k,
    Fin.sum_univ_eq_sum_range (fun k => (1 - ‖a‖ ^ 2) * (‖a‖ ^ 2) ^ (k + 1)) (m + 1)]
  have hg := mul_neg_geom_sum (‖a‖ ^ 2) (m + 1)
  have : ∑ k ∈ range (m + 1), (1 - ‖a‖ ^ 2) * (‖a‖ ^ 2) ^ (k + 1)
      = ‖a‖ ^ 2 * ((1 - ‖a‖ ^ 2) * ∑ k ∈ range (m + 1), (‖a‖ ^ 2) ^ k) := by
    rw [mul_sum, mul_sum]; refine sum_congr rfl fun k _ => ?_; ring
  rw [this, hg]; ring

lemma sum_mul_wvec_eq_inner (y : Fin (m + 2) → ℂ) :
    ∑ k, y k * wvec m a k = inner ℂ (WithLp.toLp 2 (star (wvec m a)) :
      EuclideanSpace ℂ (Fin (m + 2))) (WithLp.toLp 2 y) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct]

lemma norm_toLp_star (v : Fin (m + 2) → ℂ) :
    ‖(WithLp.toLp 2 (star v) : EuclideanSpace ℂ (Fin (m + 2)))‖ =
      ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Fin (m + 2)))‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  simp

/-- `‖T^{m+2}‖ = |a|`. -/
theorem exN_pow_norm {a : ℂ} (ha : ‖a‖ ≤ 1) :
    ‖toEuclideanCLM (n := Fin (m + 2)) (𝕜 := ℂ) (exN m a ^ (m + 2))‖ = ‖a‖ := by
  have hw : ‖(WithLp.toLp 2 (wvec m a) : EuclideanSpace ℂ (Fin (m + 2)))‖ = ‖a‖ :=
    (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp (norm_sq_wvec ha)
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) fun x => ?_
    have hx : x = WithLp.toLp 2 (WithLp.ofLp x) := rfl
    rw [hx, toEuclideanCLM_toLp, exN_pow_mulVec_eq, norm_toLp_smul_eps_last,
      sum_mul_wvec_eq_inner, ← hx]
    refine (norm_inner_le_norm _ _).trans (le_of_eq ?_)
    rw [norm_toLp_star, hw]
  · set y : EuclideanSpace ℂ (Fin (m + 2)) := WithLp.toLp 2 (star (wvec m a)) with hy
    have h := (toEuclideanCLM (n := Fin (m + 2)) (𝕜 := ℂ) (exN m a ^ (m + 2))).le_opNorm y
    rw [hy, toEuclideanCLM_toLp, exN_pow_mulVec_eq, norm_toLp_smul_eps_last, norm_toLp_star,
      hw] at h
    have hs : ∑ k, star (wvec m a) k * wvec m a k = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
      rw [← norm_sq_wvec ha, EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
      refine sum_congr rfl fun k _ => ?_
      simp [Complex.conj_mul']
    rw [hs, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] at h
    rcases (norm_nonneg a).eq_or_lt with h0 | h0
    · rw [← h0]; exact norm_nonneg _
    · nlinarith

/-- `‖T‖ = 1`. -/
theorem exN_norm {a : ℂ} (ha : ‖a‖ ≤ 1) :
    ‖toEuclideanCLM (n := Fin (m + 2)) (𝕜 := ℂ) (exN m a)‖ = 1 := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    have hx : x = WithLp.toLp 2 (WithLp.ofLp x) := rfl
    rw [hx, toEuclideanCLM_toLp, exN_mulVec, one_mul, ← hx]
    set y := WithLp.ofLp x
    have h : ‖(WithLp.toLp 2 (shiftOp m a y) : EuclideanSpace ℂ (Fin (m + 2)))‖ ^ 2 ≤
        ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ,
        Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      have h0 : shiftOp m a y 0 = 0 := by simp [shiftOp]
      have hmid : ∀ k : Fin m, shiftOp m a y (Fin.succ (Fin.castSucc k))
          = WithLp.ofLp x (Fin.castSucc (Fin.castSucc k)) := by
        intro k
        simp only [shiftOp, Fin.val_succ, Fin.val_castSucc]
        rw [ite_eq_right (by omega), dite_eq_left (by omega)]
        congr 1
      have hl : shiftOp m a y (Fin.succ (Fin.last m)) = (sig a : ℂ) * y ⟨m, by omega⟩ +
          a * y (Fin.last (m + 1)) := by
        simp only [shiftOp, Fin.val_succ, Fin.val_last]
        rw [ite_eq_right (by omega), dite_eq_right (by omega)]
      simp only [h0, hmid, hl, norm_zero]
      have hk := key_ineq ha (y ⟨m, by omega⟩) (y (Fin.last (m + 1)))
      have hm : (Fin.castSucc (Fin.last m) : Fin (m + 2)) = ⟨m, by omega⟩ := by ext; simp
      rw [hm]
      have : (0 : ℝ) ^ 2 = 0 := by norm_num
      rw [this, zero_add]
      linarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h
  · set y : Fin (m + 2) → ℂ := (sig a : ℂ) • eps m m + star a • eps m (m + 1) with hy
    have hTy : shiftOp m a y = eps m (m + 1) := by
      rw [hy, shiftOp_add, shiftOp_smul, shiftOp_smul, shiftOp_eps_m, shiftOp_eps_last,
        smul_smul, smul_smul, ← add_smul, mul_comm (star a) a, ex2_ystar ha, one_smul]
    have hny : ‖(WithLp.toLp 2 y : EuclideanSpace ℂ (Fin (m + 2)))‖ = 1 := by
      have h : ‖(WithLp.toLp 2 y : EuclideanSpace ℂ (Fin (m + 2)))‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
        have hz : ∀ k : Fin m, y (Fin.castSucc (Fin.castSucc k)) = 0 := by
          intro k
          have := k.isLt
          simp only [hy, eps, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.val_castSucc]
          rw [ite_eq_right (by omega), ite_eq_right (by omega)]
          simp
        simp only [hz, norm_zero]
        have h1 : y (Fin.castSucc (Fin.last m)) = (sig a : ℂ) := by simp [hy, eps]
        have h2 : y (Fin.last (m + 1)) = star a := by simp [hy, eps]
        rw [h1, h2, Complex.norm_real, Real.norm_of_nonneg (sig_nonneg a), norm_star,
          sig_sq ha]
        simp
      have := norm_nonneg (WithLp.toLp 2 y : EuclideanSpace ℂ (Fin (m + 2)))
      nlinarith
    have h := (toEuclideanCLM (n := Fin (m + 2)) (𝕜 := ℂ) (exN m a)).le_opNorm
      (WithLp.toLp 2 y)
    rw [toEuclideanCLM_toLp, exN_mulVec, hTy, hny, mul_one] at h
    have he : ‖(WithLp.toLp 2 (eps m (m + 1)) : EuclideanSpace ℂ (Fin (m + 2)))‖ = 1 := by
      have := norm_toLp_smul_eps_last (m := m) (1 : ℂ)
      rwa [one_smul, norm_one] at this
    rwa [he] at h

/-- The spectrum `(0, …, 0, a)` (with multiplicity), and its product `P = 1 - |a|²`. -/
noncomputable def specN (m : ℕ) (a : ℂ) : Fin (m + 2) → ℂ := fun i =>
  if i = Fin.last (m + 1) then a else 0

lemma prodP_specN : prodP (specN m a) = 1 - ((‖a‖ ^ 2 : ℝ) : ℂ) := by
  rw [prodP, prod_eq_single (Fin.last (m + 1))]
  · rw [prod_eq_single (Fin.last (m + 1))]
    · simp [specN, Complex.conj_mul']
    · intro j _ hj; simp [specN, hj]
    · simp
  · intro i _ hi
    exact prod_eq_one fun j _ => by simp [specN, hi]
  · simp

/-- **Sharpness for every `n = m + 2`**: `‖T‖ = 1` and `‖Tⁿ‖² = 1 - P` at the spectrum
`(0, …, 0, a)` counted with multiplicity. -/
theorem exN_equality {a : ℂ} (ha : ‖a‖ ≤ 1) :
    ‖toEuclideanCLM (n := Fin (m + 2)) (𝕜 := ℂ) (exN m a)‖ = 1 ∧
      ‖toEuclideanCLM (n := Fin (m + 2)) (𝕜 := ℂ) (exN m a ^ (m + 2))‖ ^ 2
        = 1 - (prodP (specN m a)).re := by
  refine ⟨exN_norm ha, ?_⟩
  rw [exN_pow_norm ha, prodP_specN, Complex.sub_re, Complex.one_re, Complex.ofReal_re]
  ring

/-! ### The spectrum of the weighted shift: `charpoly (exN m a) = X^(m+1) · (X - a)` -/

/-- `exN` is lower triangular. -/
theorem exN_isLowerTriangular : (exN m a).IsLowerTriangular := by
  intro i j hij
  have hij' : (i : ℕ) < j := hij
  simp only [exN, of_apply, shiftOp]
  split_ifs with h0 h1
  · rfl
  · rw [Pi.single_apply, ite_eq_right]
    intro h; rw [← h] at hij'; simp at hij'; omega
  · exfalso; have := j.isLt; omega

/-- The diagonal of `exN` is the spectrum `(0, …, 0, a)`. -/
theorem exN_diag (i : Fin (m + 2)) : exN m a i i = specN m a i := by
  obtain ⟨i, hi⟩ := i
  simp only [exN, of_apply, shiftOp, specN, Fin.ext_iff, Fin.val_last, Pi.single_apply]
  split_ifs <;> first | rfl | (exfalso; omega) | ring

theorem exN_charpoly_eq_prod :
    (exN m a).charpoly = ∏ i : Fin (m + 2), (X - C (specN m a i)) := by
  rw [Matrix.charpoly, det_of_isLowerTriangular _ exN_isLowerTriangular.charmatrix]
  refine prod_congr rfl fun i _ => ?_
  rw [charmatrix_apply_eq, exN_diag]

/-- **The spectrum of the weighted shift**: `charpoly (exN m a) = X^(m+1) · (X - a)`. -/
theorem exN_charpoly : (exN m a).charpoly = X ^ (m + 1) * (X - C a) := by
  rw [exN_charpoly_eq_prod, Fin.prod_univ_castSucc]
  congr 1
  · have : ∀ i : Fin (m + 1), specN m a (Fin.castSucc i) = 0 := by
      intro i
      simp only [specN]
      rw [ite_eq_right]
      intro h; have := congrArg Fin.val h; simp at this; omega
    simp only [this, map_zero, sub_zero, prod_const, card_univ, Fintype.card_fin]
  · simp [specN]

/-- The roots of `charpoly (exN m a)`, with multiplicity, are `(0, …, 0, a)`. -/
theorem exN_charpoly_roots : (exN m a).charpoly.roots = univ.val.map (specN m a) := by
  have h := roots_multiset_prod_X_sub_C (univ.val.map (specN m a))
  rw [Multiset.map_map] at h
  rw [exN_charpoly_eq_prod, Finset.prod_eq_multiset_prod]
  exact h

end ExampleN

end ContractionPowers
