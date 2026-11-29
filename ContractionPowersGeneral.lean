module
public import Mathlib
public import ContractionPowers

@[expose] public section

/-!
# ContractionPowersGeneral — Corollary B without the distinct-eigenvalue hypothesis

`ContractionPowers.corollaryB` proves `‖Tⁿ‖² ≤ 1 - Re P` for `T = S·diag(λ)·S⁻¹`
with `λ` injective.  This file removes that hypothesis: the bound holds for EVERY contraction
`T` on `ℂⁿ` (any multiplicities, any Jordan structure).

* `corollaryB_general` — basis-free form: `‖Tⁿ‖² ≤ 1 - Re det(1 - T̄ ⊗ T)`.
* `det_kron_eq_prod_eigenvalues` — `det(1 - T̄ ⊗ T) = ∏_{x}∏_{y}(1 - x̄ y)` over the roots of
  `charpoly T` with algebraic multiplicity (via Silvester's block-determinant theorem
  `Matrix.det_det`; no triangularization needed).
* `corollaryB_general_eigen`, `corollaryB_general_prodP` — the eigenvalue forms.
* `pow_norm_le_mul_eigenBound` — a Pták-type corollary: `‖Tⁿ‖ ≤ n·r` whenever every eigenvalue
  has modulus `≤ r`.

Route for `corollaryB_general`: perturbation + continuity.  With `E = diag(0,…,n-1)`, the
resultant `Res(χ, χ')` of the characteristic polynomial of the pencil `E + s·T` is a nonzero
polynomial in `s` (it is nonzero at `s = 0`), so for all `|s|` large `E + s·T` has a separable
characteristic polynomial, hence is diagonalizable with distinct eigenvalues.  Then
`T_t = (1 + t‖E‖)⁻¹ (T + tE)` is such a matrix for small `t > 0`, is a contraction, and tends to
`T`; both sides of the inequality are continuous in the matrix.
-/

open Matrix Polynomial Finset

namespace ContractionPowers

variable {n : ℕ}

/-! ## 1. Diagonalizable case: the Kronecker determinant is `prodP` -/

/-- The Kronecker determinant of a diagonalizable matrix is `prodP` of its eigenvalues. -/
theorem det_kron_eq_prodP (T S : Matrix (Fin n) (Fin n) ℂ) (lam : Fin n → ℂ)
    (hS : IsUnit S) (hTS : T * S = S * diagonal lam) :
    det (1 - kroneckerMap (· * ·) (T.map star) T) = prodP lam := by
  set X := kroneckerMap (· * ·) (S.map star) S with hX
  set D : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ :=
    diagonal (fun p => star (lam p.1) * lam p.2) with hD
  have hbar : T.map star * S.map star = S.map star * diagonal (fun i => star (lam i)) := by
    have := congrArg (fun M => M.map (starRingEnd ℂ)) hTS
    simp only [Matrix.map_mul, diagonal_map (map_zero _)] at this
    exact this
  have hKX : kroneckerMap (· * ·) (T.map star) T * X = X * D := by
    rw [hX, ← mul_kronecker_mul, hbar, hTS, mul_kronecker_mul, hD,
      diagonal_kronecker_diagonal]
  have hXdet : X.det ≠ 0 := by
    rw [hX, det_kronecker]
    have h1 : S.det ≠ 0 := ((isUnit_iff_isUnit_det S).mp hS).ne_zero
    have h2 : (S.map star).det ≠ 0 := by
      have : (S.map star).det = star S.det := by
        have h := RingHom.map_det (starRingEnd ℂ) S
        rw [RingHom.mapMatrix_apply] at h
        exact h.symm
      rw [this]; exact star_ne_zero.mpr h1
    exact mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h1)
  have hmul : (1 - kroneckerMap (· * ·) (T.map star) T) * X = X * (1 - D) := by
    rw [sub_mul, hKX, mul_sub, one_mul, mul_one]
  have hd := congrArg det hmul
  rw [det_mul, det_mul, mul_comm] at hd
  rw [mul_left_cancel₀ hXdet hd, hD, ← diagonal_one, diagonal_sub, det_diagonal,
    Fintype.prod_prod_type]
  rfl

/-- Separable characteristic polynomial ⇒ diagonalizable with distinct eigenvalues. -/
theorem exists_diag_of_separable (M : Matrix (Fin n) (Fin n) ℂ) (h : M.charpoly.Separable) :
    ∃ (S : Matrix (Fin n) (Fin n) ℂ) (lam : Fin n → ℂ),
      IsUnit S ∧ Function.Injective lam ∧ M * S = S * diagonal lam := by
  classical
  set s := M.charpoly.roots.toFinset with hs
  have hcard : s.card = n := by
    rw [hs, Multiset.toFinset_card_of_nodup (nodup_roots h), IsAlgClosed.card_roots_eq_natDegree,
      charpoly_natDegree_eq_dim, Fintype.card_fin]
  let e := s.equivFin
  let lam : Fin n → ℂ := fun i => (e.symm (Fin.cast hcard.symm i) : ℂ)
  have hlam : Function.Injective lam := by
    intro i j hij
    have := Subtype.val_injective hij
    have := e.symm.injective this
    exact Fin.cast_injective _ this
  have hroot : ∀ i, Module.End.HasEigenvalue (toLin' M) (lam i) := by
    intro i
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin']
    have hmem : lam i ∈ s := (e.symm (Fin.cast hcard.symm i)).2
    rw [hs, Multiset.mem_toFinset, mem_roots (M.charpoly_monic.ne_zero)] at hmem
    exact hmem
  choose v hv using fun i => (hroot i).exists_hasEigenvector
  have hli : LinearIndependent ℂ v :=
    Module.End.eigenvectors_linearIndependent' (toLin' M) lam hlam v hv
  have hA : IsUnit (Matrix.of v) := linearIndependent_rows_iff_isUnit.mp hli
  refine ⟨(Matrix.of v)ᵀ, lam, (isUnit_transpose _).mpr hA, hlam, ?_⟩
  ext r c
  have hc := Module.End.mem_eigenspace_iff.mp (hv c).1
  rw [toLin'_apply] at hc
  have := congrFun hc r
  simp only [Pi.smul_apply, smul_eq_mul] at this
  rw [mul_diagonal, transpose_apply, of_apply, mul_comm, ← this]
  simp [mul_apply, mulVec, dotProduct]

/-! ## 2. The discriminant pencil `E + s • T` -/

/-- The pencil `E + X • T` over `ℂ[X]`. -/
noncomputable def pencil (E T : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ[X] :=
  E.map C + (X : ℂ[X]) • T.map C

lemma pencil_eval (E T : Matrix (Fin n) (Fin n) ℂ) (s : ℂ) :
    (pencil E T).map (evalRingHom s) = E + s • T := by
  ext i j
  simp [pencil]
  ring

/-- `Res(χ, χ')` of the pencil's characteristic polynomial, a polynomial in the pencil parameter. -/
noncomputable def discPoly (E T : Matrix (Fin n) (Fin n) ℂ) : ℂ[X] :=
  resultant (pencil E T).charpoly (derivative (pencil E T).charpoly)

lemma eval_discPoly (E T : Matrix (Fin n) (Fin n) ℂ) (s : ℂ) :
    (discPoly E T).eval s
      = resultant (E + s • T).charpoly (derivative (E + s • T).charpoly) := by
  have h1 : (E + s • T).charpoly = (pencil E T).charpoly.map (evalRingHom s) := by
    rw [← pencil_eval, charpoly_map]
  have h2 : derivative (E + s • T).charpoly
      = (derivative (pencil E T).charpoly).map (evalRingHom s) := by
    rw [h1, derivative_map]
  have hd1 : (E + s • T).charpoly.natDegree = (pencil E T).charpoly.natDegree := by simp
  have hd2 : (derivative (E + s • T).charpoly).natDegree
      = (derivative (pencil E T).charpoly).natDegree := by
    rw [natDegree_derivative, natDegree_derivative, hd1]
  rw [discPoly, ← coe_evalRingHom, ← resultant_map_map, ← h1, ← h2, hd1, hd2]

lemma separable_of_eval_discPoly (E T : Matrix (Fin n) (Fin n) ℂ) (s : ℂ)
    (h : (discPoly E T).eval s ≠ 0) : (E + s • T).charpoly.Separable := by
  rw [eval_discPoly] at h
  rw [separable_def]
  by_contra hc
  exact h (resultant_eq_zero_iff.mpr ⟨Or.inl (charpoly_monic _).ne_zero, hc⟩)

/-- The reference matrix `diag(0, 1, …, n-1)`. -/
noncomputable def refDiag : Matrix (Fin n) (Fin n) ℂ := diagonal fun i => ((i : ℕ) : ℂ)

lemma discPoly_ne_zero (T : Matrix (Fin n) (Fin n) ℂ) : discPoly (refDiag (n := n)) T ≠ 0 := by
  intro h0
  have h := congrArg (eval 0) h0
  rw [eval_discPoly, zero_smul, add_zero, eval_zero, refDiag, charpoly_diagonal] at h
  have hsep : (∏ i : Fin n, (X - C (((i : ℕ) : ℂ)))).Separable :=
    separable_prod_X_sub_C_iff.mpr fun i j hij => Fin.ext (by exact_mod_cast hij)
  exact resultant_ne_zero _ _ (separable_def _ |>.mp hsep) h

lemma exists_bound_eval_ne (p : ℂ[X]) (hp : p ≠ 0) :
    ∃ R : ℝ, 0 < R ∧ ∀ s : ℂ, R < ‖s‖ → p.eval s ≠ 0 := by
  classical
  refine ⟨∑ z ∈ p.roots.toFinset, ‖z‖ + 1, by positivity, fun s hs h0 => ?_⟩
  have hmem : s ∈ p.roots.toFinset := Multiset.mem_toFinset.mpr ((mem_roots hp).mpr h0)
  have := Finset.single_le_sum (f := fun z : ℂ => ‖z‖) (fun z _ => norm_nonneg z) hmem
  linarith

/-! ## 3. Continuity of the two sides -/

lemma continuous_toEuclideanCLM :
    Continuous fun M : Matrix (Fin n) (Fin n) ℂ => toEuclideanCLM (n := Fin n) (𝕜 := ℂ) M :=
  LinearMap.continuous_of_finiteDimensional
    (toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).toAlgEquiv.toLinearMap

lemma continuous_lhs :
    Continuous fun M : Matrix (Fin n) (Fin n) ℂ =>
      ‖toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (M ^ n)‖ ^ 2 :=
  ((continuous_toEuclideanCLM.comp (continuous_pow n)).norm).pow 2

lemma continuous_kron :
    Continuous fun M : Matrix (Fin n) (Fin n) ℂ => kroneckerMap (· * ·) (M.map star) M := by
  refine continuous_pi fun p => continuous_pi fun q => ?_
  simp only [kroneckerMap_apply, map_apply]
  exact ((continuous_id.matrix_elem _ _).star).mul (continuous_id.matrix_elem _ _)

lemma continuous_rhs :
    Continuous fun M : Matrix (Fin n) (Fin n) ℂ =>
      (det (1 - kroneckerMap (· * ·) (M.map star) M)).re :=
  Complex.continuous_re.comp (continuous_const.sub continuous_kron).matrix_det

/-! ## 4. The general theorem -/

/-- **Corollary B, general form** (no diagonalizability or distinct-eigenvalue hypothesis):
for every contraction `T` on `ℂⁿ`, `‖Tⁿ‖² ≤ 1 - Re det(1 - T̄ ⊗ T)`. -/
theorem corollaryB_general (T : Matrix (Fin n) (Fin n) ℂ)
    (hT1 : ‖toEuclideanCLM (n := Fin n) (𝕜 := ℂ) T‖ ≤ 1) :
    ‖toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (T ^ n)‖ ^ 2
      ≤ 1 - (det (1 - kroneckerMap (· * ·) (T.map star) T)).re := by
  set E : Matrix (Fin n) (Fin n) ℂ := refDiag with hE
  obtain ⟨R, hR0, hR⟩ := exists_bound_eval_ne _ (discPoly_ne_zero (n := n) T)
  set K := ‖toEuclideanCLM (n := Fin n) (𝕜 := ℂ) E‖ with hK
  have hK0 : 0 ≤ K := norm_nonneg _
  let f : ℝ → Matrix (Fin n) (Fin n) ℂ := fun t =>
    (((1 + t * K)⁻¹ : ℝ) : ℂ) • (T + (t : ℂ) • E)
  have hkey : ∀ t : ℝ, 0 < t → t < R⁻¹ →
      ‖toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (f t ^ n)‖ ^ 2
        ≤ 1 - (det (1 - kroneckerMap (· * ·) ((f t).map star) (f t))).re := by
    intro t ht htR
    have hpos : 0 < 1 + t * K := by positivity
    set s : ℂ := ((t⁻¹ : ℝ) : ℂ) with hs
    have hsR : R < ‖s‖ := by
      rw [hs, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
      exact (lt_inv_comm₀ ht hR0).mp htR
    obtain ⟨S, lam, hS, hinj, hMS⟩ :=
      exists_diag_of_separable _ (separable_of_eval_discPoly E T s (hR s hsR))
    set a : ℂ := (((1 + t * K)⁻¹ * t : ℝ) : ℂ) with ha
    have ha0 : a ≠ 0 := by
      rw [ha, Complex.ofReal_ne_zero]; positivity
    have hft : f t = a • (E + s • T) := by
      have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
      simp only [f, ha, hs, smul_add, smul_smul]
      rw [add_comm]
      congr 2 <;> push_cast <;> field_simp
    have hTS : f t * S = S * diagonal (a • lam) := by
      rw [hft, smul_mul, hMS, diagonal_smul, mul_smul_comm]
    have hinj' : Function.Injective (a • lam) := by
      intro i j hij
      exact hinj (mul_left_cancel₀ ha0 hij)
    have hSdet : IsUnit S.det := (isUnit_iff_isUnit_det S).mp hS
    have hT' : f t = S * diagonal (a • lam) * S⁻¹ := by
      rw [← hTS, mul_assoc, mul_nonsing_inv S hSdet, mul_one]
    have hcontr : ‖toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (f t)‖ ≤ 1 := by
      simp only [f, map_smul, map_add]
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
      have h1 : ‖toEuclideanCLM (n := Fin n) (𝕜 := ℂ) T + (t : ℂ) •
          toEuclideanCLM (n := Fin n) (𝕜 := ℂ) E‖ ≤ 1 + t * K := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.le, ← hK]
        linarith
      calc (1 + t * K)⁻¹ * ‖toEuclideanCLM (n := Fin n) (𝕜 := ℂ) T + (t : ℂ) •
            toEuclideanCLM (n := Fin n) (𝕜 := ℂ) E‖ ≤ (1 + t * K)⁻¹ * (1 + t * K) :=
            mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hpos.le)
        _ = 1 := inv_mul_cancel₀ hpos.ne'
    have hB := corollaryB (f t) S (a • lam) hS hT' hinj' hcontr
    rwa [det_kron_eq_prodP (f t) S (a • lam) hS hTS]
  have hf : Filter.Tendsto f (nhdsWithin 0 (Set.Ioi 0)) (nhds T) := by
    have hc : ContinuousAt f 0 := by
      simp only [f]
      fun_prop (disch := norm_num)
    have : f 0 = T := by simp [f]
    rw [← this]
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ‖toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (f t ^ n)‖ ^ 2
        ≤ 1 - (det (1 - kroneckerMap (· * ·) ((f t).map star) (f t))).re := by
    filter_upwards [Ioo_mem_nhdsGT (inv_pos.mpr hR0)] with t ht
    exact hkey t ht.1 ht.2
  exact le_of_tendsto_of_tendsto ((continuous_lhs.tendsto T).comp hf)
    (tendsto_const_nhds.sub ((continuous_rhs.tendsto T).comp hf)) hev

/-! ## 5. The eigenvalue form of the Kronecker determinant -/

lemma reverse_X_sub_C' (b : ℂ) : (X - C b : ℂ[X]).reverse = 1 - C b * X := by
  rw [sub_eq_add_neg, ← C_neg, reverse_add_C, natDegree_X, pow_one]
  have h1 : (1 : ℂ[X]).reverse = 1 := by simpa using reverse_C (1 : ℂ)
  have : (X : ℂ[X]).reverse = 1 := by simpa [h1] using reverse_X_mul (1 : ℂ[X])
  rw [this, C_neg, neg_mul, ← sub_eq_add_neg]

lemma reverse_multiset_prod (s : Multiset ℂ[X]) :
    (s.prod).reverse = (s.map reverse).prod := by
  induction s using Multiset.induction_on with
  | empty => simpa using reverse_C (1 : ℂ)
  | cons a s ih => rw [Multiset.prod_cons, reverse_mul_of_domain, ih, Multiset.map_cons,
      Multiset.prod_cons]

/-- `det(1 - X·B) = ∏_β (1 - β X)` over the eigenvalues of `B`, with multiplicity. -/
lemma charpolyRev_eq_prod (B : Matrix (Fin n) (Fin n) ℂ) :
    B.charpolyRev = (B.charpoly.roots.map fun b => 1 - C b * X).prod := by
  have h := prod_multiset_X_sub_C_of_monic_of_roots_card_eq B.charpoly_monic
    IsAlgClosed.card_roots_eq_natDegree
  rw [← reverse_charpoly]
  conv_lhs => rw [← h]
  rw [reverse_multiset_prod, Multiset.map_map]
  congr 1
  exact Multiset.map_congr rfl fun b _ => reverse_X_sub_C' b

lemma det_one_sub_smul_eq_prod (B : Matrix (Fin n) (Fin n) ℂ) (a : ℂ) :
    det (1 - a • B) = (B.charpoly.roots.map fun b => 1 - a * b).prod := by
  have h := congrArg (eval a) (charpolyRev_eq_prod B)
  rw [eval_multiset_prod, Multiset.map_map] at h
  have h2 : eval a B.charpolyRev = det (1 - a • B) := by
    rw [charpolyRev, ← coe_evalRingHom, RingHom.map_det, RingHom.mapMatrix_apply]
    congr 1
    ext i j
    simp [Matrix.one_apply]
    split_ifs <;> simp only [eval_one, eval_zero] <;> ring
  rw [← h2, h]
  congr 1
  exact Multiset.map_congr rfl fun b _ => by
    simp only [Function.comp, eval_sub, eval_one, eval_mul, eval_C, eval_X]; ring

/-- Silvester: `det(1 - A ⊗ B) = det(charpolyRev A evaluated at B)`. -/
lemma det_one_sub_kron (A B : Matrix (Fin n) (Fin n) ℂ) :
    det (1 - kroneckerMap (· * ·) A B) = det (aeval B A.charpolyRev) := by
  have h := Matrix.det_det (M := (1 - (X : ℂ[X]) • A.map C))
    (aeval B : ℂ[X] →ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ).toRingHom
  rw [charpolyRev]
  rw [show ((aeval B : ℂ[X] →ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ).toRingHom
      (det (1 - (X : ℂ[X]) • A.map C))) = aeval B (det (1 - (X : ℂ[X]) • A.map C)) from rfl] at h
  rw [h]
  congr 1
  ext ⟨i, k⟩ ⟨j, l⟩
  simp [Matrix.one_apply, Matrix.sub_apply, kroneckerMap_apply]
  rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, Matrix.smul_apply, smul_eq_mul]
  by_cases hij : i = j <;> by_cases hkl : k = l <;> simp [hij, hkl, Matrix.one_apply]

/-- `det(1 - A ⊗ B) = ∏_{α} ∏_{β} (1 - αβ)` over the eigenvalues of `A` and of `B`, each with
algebraic multiplicity (roots of the characteristic polynomials). -/
theorem det_one_sub_kron_eq_prod_roots (A B : Matrix (Fin n) (Fin n) ℂ) :
    det (1 - kroneckerMap (· * ·) A B)
      = (A.charpoly.roots.map fun a => (B.charpoly.roots.map fun b => 1 - a * b).prod).prod := by
  have hdet : ∀ s : Multiset ℂ[X], det (aeval B s.prod) = (s.map fun p => det (aeval B p)).prod :=
    fun s => by
      have := map_multiset_prod ((detMonoidHom (n := Fin n) (R := ℂ)).comp
        (aeval B : ℂ[X] →ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ).toRingHom.toMonoidHom) s
      simpa using this
  rw [det_one_sub_kron, charpolyRev_eq_prod A, hdet, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun a _ => ?_
  simp only [Function.comp, map_sub, map_one, map_mul, aeval_C, aeval_X]
  rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, det_one_sub_smul_eq_prod]

lemma roots_charpoly_map_star (T : Matrix (Fin n) (Fin n) ℂ) :
    (T.map star).charpoly.roots = T.charpoly.roots.map star := by
  rw [show T.map star = T.map (starRingEnd ℂ) from rfl, charpoly_map]
  exact (roots_map_of_injective_of_card_eq_natDegree (starRingEnd ℂ).injective
    IsAlgClosed.card_roots_eq_natDegree).symm

/-- The Kronecker determinant in eigenvalue form: with `μ` the eigenvalues of `T` counted with
algebraic multiplicity, `det(1 - T̄ ⊗ T) = ∏_i ∏_j (1 - conj μ_i · μ_j)`. -/
theorem det_kron_eq_prod_eigenvalues (T : Matrix (Fin n) (Fin n) ℂ) :
    det (1 - kroneckerMap (· * ·) (T.map star) T)
      = (T.charpoly.roots.map fun x =>
          (T.charpoly.roots.map fun y => 1 - star x * y).prod).prod := by
  rw [det_one_sub_kron_eq_prod_roots, roots_charpoly_map_star, Multiset.map_map]
  rfl

/-! ## 6. Eigenvalue forms of the general bound -/

lemma exists_enum_roots (T : Matrix (Fin n) (Fin n) ℂ) :
    ∃ μ : Fin n → ℂ, (univ.val.map μ) = T.charpoly.roots := by
  have hl : T.charpoly.roots.toList.length = n := by
    rw [Multiset.length_toList, IsAlgClosed.card_roots_eq_natDegree, charpoly_natDegree_eq_dim,
      Fintype.card_fin]
  refine ⟨fun i => T.charpoly.roots.toList.get (Fin.cast hl.symm i), ?_⟩
  rw [Fin.univ_val_map]
  conv_rhs => rw [← Multiset.coe_toList T.charpoly.roots]
  congr 1
  apply List.ext_get (by simp [hl])
  intro k h1 h2
  simp

lemma prodP_eq_multiset (μ : Fin n → ℂ) :
    prodP μ = ((univ.val.map μ).map fun x =>
      ((univ.val.map μ).map fun y => 1 - star x * y).prod).prod := by
  simp only [prodP, Finset.prod_eq_multiset_prod, Multiset.map_map, Function.comp]

/-- **Corollary B, general, eigenvalue (multiset) form**: for every contraction `T`,
`‖Tⁿ‖² ≤ 1 - Re ∏_{x}∏_{y}(1 - x̄ y)`, the products over the eigenvalues of `T` with algebraic
multiplicity. -/
theorem corollaryB_general_eigen (T : Matrix (Fin n) (Fin n) ℂ)
    (hT1 : ‖toEuclideanCLM (n := Fin n) (𝕜 := ℂ) T‖ ≤ 1) :
    ‖toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (T ^ n)‖ ^ 2
      ≤ 1 - ((T.charpoly.roots.map fun x =>
          (T.charpoly.roots.map fun y => 1 - star x * y).prod).prod).re := by
  rw [← det_kron_eq_prod_eigenvalues]
  exact corollaryB_general T hT1

/-- **Corollary B, general, `prodP` form**: for every contraction `T` and every enumeration
`μ : Fin n → ℂ` of its eigenvalues with algebraic multiplicity (such an enumeration exists,
`exists_enum_roots`), `‖Tⁿ‖² ≤ 1 - Re P(μ)`.  This is `corollaryB` with the
diagonalizability and injectivity hypotheses removed. -/
theorem corollaryB_general_prodP (T : Matrix (Fin n) (Fin n) ℂ)
    (hT1 : ‖toEuclideanCLM (n := Fin n) (𝕜 := ℂ) T‖ ≤ 1)
    (μ : Fin n → ℂ) (hμ : univ.val.map μ = T.charpoly.roots) :
    ‖toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (T ^ n)‖ ^ 2 ≤ 1 - (prodP μ).re := by
  rw [prodP_eq_multiset, hμ]
  exact corollaryB_general_eigen T hT1

/-! ## 7. A Pták-type corollary: `‖Tⁿ‖ ≤ n · r` -/

open scoped ComplexOrder in
lemma prodP_nonneg (μ : Fin n → ℂ) (hμ : ∀ i, ‖μ i‖ ≤ 1) : 0 ≤ prodP μ := by
  set z : Fin n → Fin n → ℂ := fun i j => 1 - star (μ i) * μ j with hz
  have hP : prodP μ = (∏ i, z i i) * ∏ i, ∏ j ∈ Ioi i, (z i j * z j i) := by
    have hoff : ∏ i, ∏ j ∈ Ioi i, (z i j * z j i) = ∏ i, ∏ j ∈ {i}ᶜ, z i j :=
      prod_prod_Ioi_mul_eq_prod_prod_off_diag (fun a b => z b a)
    rw [hoff, ← prod_mul_distrib, prodP]
    refine prod_congr rfl fun i _ => ?_
    rw [← Finset.mul_prod_erase univ (z i) (mem_univ i)]
    congr 1
    exact prod_congr (by ext; simp) fun _ _ => rfl
  rw [hP]
  refine mul_nonneg (prod_nonneg fun i _ => ?_) (prod_nonneg fun i _ => prod_nonneg fun j _ => ?_)
  · rw [hz]
    simp only
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_one,
      ← Complex.ofReal_sub, Complex.zero_le_real, sub_nonneg]
    exact pow_le_one₀ (norm_nonneg _) (hμ i)
  · have hzz : z j i = star (z i j) := by
      simp only [hz, star_sub, star_one, star_mul, star_star]
    rw [hzz, Complex.star_def, Complex.mul_conj]
    exact Complex.zero_le_real.mpr (Complex.normSq_nonneg _)

lemma norm_prodP_ge (μ : Fin n → ℂ) (r : ℝ) (hr1 : r ≤ 1) (hμ : ∀ i, ‖μ i‖ ≤ r) :
    (1 - r ^ 2) ^ (n * n) ≤ ‖prodP μ‖ := by
  have hr0 : ∀ i, 0 ≤ r := fun i => (norm_nonneg _).trans (hμ i)
  have hfac : ∀ i j, 1 - r ^ 2 ≤ ‖1 - star (μ i) * μ j‖ := by
    intro i j
    have h1 : ‖star (μ i) * μ j‖ ≤ r ^ 2 := by
      rw [norm_mul, norm_star, sq]
      exact mul_le_mul (hμ i) (hμ j) (norm_nonneg _) (hr0 i)
    have h2 := norm_sub_norm_le (1 : ℂ) (star (μ i) * μ j)
    rw [norm_one] at h2
    linarith
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [prodP]
  have hr : 0 ≤ r := hr0 ⟨0, hn⟩
  have hb : 0 ≤ 1 - r ^ 2 := by nlinarith
  rw [prodP, norm_prod]
  simp_rw [norm_prod]
  calc (1 - r ^ 2) ^ (n * n) = ∏ _i : Fin n, ∏ _j : Fin n, (1 - r ^ 2) := by
        simp [prod_const, card_univ, Fintype.card_fin, ← pow_mul]
    _ ≤ _ := prod_le_prod₀ (fun _ _ => prod_nonneg fun _ _ => hb)
        fun i _ => prod_le_prod₀ (fun _ _ => hb) fun j _ => hfac i j

open scoped ComplexOrder in
lemma re_eq_norm_of_nonneg {z : ℂ} (hz : 0 ≤ z) : z.re = ‖z‖ := by
  obtain ⟨h1, h2⟩ := Complex.le_def.mp hz
  simp only [Complex.zero_re, Complex.zero_im] at h1 h2
  rw [Complex.norm_def, Complex.normSq_apply, ← h2, mul_zero, add_zero,
    Real.sqrt_mul_self h1]

/-- **Pták-type bound**: if `‖T‖ ≤ 1` on `ℂⁿ` and every eigenvalue of `T` has modulus `≤ r`
(e.g. `r` the spectral radius), then `‖Tⁿ‖ ≤ n · r`.  (From `corollaryB_general_prodP`:
`P ≥ (1 - r²)^{n²}` and Bernoulli.) -/
theorem pow_norm_le_mul_eigenBound (T : Matrix (Fin n) (Fin n) ℂ)
    (hT1 : ‖toEuclideanCLM (n := Fin n) (𝕜 := ℂ) T‖ ≤ 1)
    (r : ℝ) (hr : ∀ x ∈ T.charpoly.roots, ‖x‖ ≤ r) :
    ‖toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (T ^ n)‖ ≤ n * r := by
  obtain ⟨μ, hμ⟩ := exists_enum_roots T
  have hμr : ∀ i, ‖μ i‖ ≤ r := fun i =>
    hr _ (hμ ▸ Multiset.mem_map_of_mem _ (mem_univ_val i))
  have hB := corollaryB_general_prodP T hT1 μ hμ
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h1 : prodP μ = 1 := by simp [prodP]
    rw [h1, Complex.one_re, sub_self] at hB
    have := norm_nonneg (toEuclideanCLM (n := Fin 0) (𝕜 := ℂ) (T ^ 0))
    simp only [CharP.cast_eq_zero, zero_mul]
    nlinarith
  have hr0 : 0 ≤ r := (norm_nonneg _).trans (hμr ⟨0, hn⟩)
  rcases le_or_gt r 1 with hr1 | hr1
  · rw [re_eq_norm_of_nonneg (prodP_nonneg μ fun i => (hμr i).trans hr1)] at hB
    have h2 := norm_prodP_ge μ r hr1 hμr
    have h3 := one_add_mul_le_pow (a := -r ^ 2) (by nlinarith) (n * n)
    have h4 : ‖toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (T ^ n)‖ ^ 2 ≤ ((n : ℝ) * r) ^ 2 := by
      push_cast at h3
      rw [← sub_eq_add_neg] at h3
      nlinarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h4
  · have h1 : ‖toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (T ^ n)‖ ≤ 1 := by
      rw [map_pow]
      exact (norm_pow_le' _ hn).trans (pow_le_one₀ (norm_nonneg _) hT1)
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith

/-! ## 8. Sharpness for every `n = m + 2`, for every enumeration of the spectrum -/

/-- `prodP` depends only on the multiset of its arguments. -/
lemma prodP_eq_of_map_eq {μ ν : Fin n → ℂ} (h : univ.val.map μ = univ.val.map ν) :
    prodP μ = prodP ν := by
  rw [prodP_eq_multiset, prodP_eq_multiset, h]

/-- **Equality for the weighted shift**, for every enumeration `μ` of the roots of its
characteristic polynomial `X^(m+1) · (X - a)` with multiplicity. -/
theorem exN_equality_enum {m : ℕ} {a : ℂ} (ha : ‖a‖ ≤ 1) (μ : Fin (m + 2) → ℂ)
    (hμ : univ.val.map μ = (exN m a).charpoly.roots) :
    ‖toEuclideanCLM (n := Fin (m + 2)) (𝕜 := ℂ) (exN m a ^ (m + 2))‖ ^ 2
      = 1 - (prodP μ).re := by
  rw [prodP_eq_of_map_eq (hμ.trans exN_charpoly_roots)]
  exact (exN_equality ha).2

end ContractionPowers
