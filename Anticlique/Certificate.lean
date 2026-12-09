module

public import Anticlique.Basic

/-!
# Stage B: the quaternionic second-order certificate

Given traceless Hermitian `K j` and `R j` with `∑ R j K j = 0` (the first-order condition at a
critical point) and `m ≤ p`, there is `w ≠ 0` such that along the four directions `w * qu a`
the first-order constraint term vanishes and the `P`-terms of the second variation cancel.
-/

@[expose] public section

open Matrix Complex Module

namespace Anticlique

variable {p : ℕ}

/-- The real Frobenius inner product `⟨X, Y⟩ = Re tr(X† Y)`. -/
noncomputable def rip (X Y : Matrix (Fin p) (Fin 2) ℂ) : ℝ := (trace (Xᴴ * Y)).re

theorem rip_add_right (X Y Z : Matrix (Fin p) (Fin 2) ℂ) : rip X (Y + Z) = rip X Y + rip X Z := by
  simp [rip, Matrix.mul_add, Matrix.trace_add]

theorem rip_neg_right (X Y : Matrix (Fin p) (Fin 2) ℂ) : rip X (-Y) = - rip X Y := by
  simp [rip, Matrix.mul_neg, Matrix.trace_neg]

theorem rip_smul_right (X Y : Matrix (Fin p) (Fin 2) ℂ) (c : ℝ) :
    rip X ((c : ℂ) • Y) = c * rip X Y := by
  simp [rip, Matrix.mul_smul, Matrix.trace_smul]

theorem rip_sum_right {ι : Type*} (s : Finset ι) (X : Matrix (Fin p) (Fin 2) ℂ)
    (Y : ι → Matrix (Fin p) (Fin 2) ℂ) : rip X (∑ i ∈ s, Y i) = ∑ i ∈ s, rip X (Y i) := by
  simp [rip, Matrix.mul_sum, Matrix.trace_sum]

/-- Right multiplication moves across the inner product as its adjoint. -/
theorem rip_mul_right (X Y : Matrix (Fin p) (Fin 2) ℂ) (u : Matrix (Fin 2) (Fin 2) ℂ) :
    rip (X * u) Y = rip X (Y * uᴴ) := by
  unfold rip
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]

/-- `rip · Y` as a real-linear functional. -/
noncomputable def ripLeft (Y : Matrix (Fin p) (Fin 2) ℂ) : Matrix (Fin p) (Fin 2) ℂ →ₗ[ℝ] ℝ where
  toFun X := rip X Y
  map_add' X X' := by simp [rip, Matrix.conjTranspose_add, Matrix.add_mul, Matrix.trace_add]
  map_smul' c X := by simp [rip, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.trace_smul]

/-- Real coordinates for `p × 2` complex matrices. -/
noncomputable def coordMat : (Fin p × Fin 2 × Fin 2 → ℝ) →ₗ[ℝ] Matrix (Fin p) (Fin 2) ℂ where
  toFun x := Matrix.of fun i k => (x (i, k, 0) : ℂ) + (x (i, k, 1) : ℂ) * I
  map_add' x y := by ext i k; simp; ring
  map_smul' c x := by ext i k; simp; ring

theorem coordMat_ne_zero {x : Fin p × Fin 2 × Fin 2 → ℝ} (hx : x ≠ 0) : coordMat x ≠ 0 := by
  intro h
  apply hx
  funext ⟨i, k, b⟩
  have e := congrFun (congrFun h i) k
  simp [coordMat, Complex.ext_iff] at e
  fin_cases b
  · simpa using e.1
  · simpa using e.2

/-- Real coefficients of a quaternion in the basis `qu`. -/
noncomputable def quCoeff (h : Matrix (Fin 2) (Fin 2) ℂ) : Fin 4 → ℝ :=
  ![(h 0 0).re, (h 0 1).im, (h 0 1).re, (h 0 0).im]

theorem IsQuat.eq_sum {h : Matrix (Fin 2) (Fin 2) ℂ} (hh : IsQuat h) :
    h = ∑ a, ((quCoeff h a : ℝ) : ℂ) • qu a := by
  obtain ⟨h1, h2⟩ := hh
  ext i k
  fin_cases i <;> fin_cases k <;>
    simp [Fin.sum_univ_four, quCoeff, qu, Matrix.sum_apply, h1, h2] <;>
    apply Complex.ext <;> simp

theorem rip_of_units {R w : Matrix (Fin p) (Fin 2) ℂ} (hw : ∀ a, rip w (R * qu a) = 0)
    {h : Matrix (Fin 2) (Fin 2) ℂ} (hh : IsQuat h) : rip w (R * h) = 0 := by
  rw [hh.eq_sum, Matrix.mul_sum, rip_sum_right]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [Matrix.mul_smul, rip_smul_right, hw a, mul_zero]

theorem IsQuat.mul_conjTranspose_self {h : Matrix (Fin 2) (Fin 2) ℂ} (hh : IsQuat h) :
    h * hᴴ = ((Complex.normSq (h 0 0) + Complex.normSq (h 0 1) : ℝ) : ℂ) •
      (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  obtain ⟨h1, h2⟩ := hh
  ext i k
  fin_cases i <;> fin_cases k <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, h1, h2,
      Complex.mul_conj] <;> ring_nf

theorem IsQuat.normSq_pos {h : Matrix (Fin 2) (Fin 2) ℂ} (hh : IsQuat h) (h0 : h ≠ 0) :
    Complex.normSq (h 0 0) + Complex.normSq (h 0 1) ≠ 0 := by
  intro hc
  apply h0
  have a0 : Complex.normSq (h 0 0) = 0 := by
    linarith [Complex.normSq_nonneg (h 0 0), Complex.normSq_nonneg (h 0 1)]
  have b0 : Complex.normSq (h 0 1) = 0 := by
    linarith [Complex.normSq_nonneg (h 0 0), Complex.normSq_nonneg (h 0 1)]
  rw [Complex.normSq_eq_zero] at a0 b0
  obtain ⟨h1, h2⟩ := hh
  ext i k
  fin_cases i <;> fin_cases k <;> simp [h1, h2, a0, b0]

/-- The excluded index `j0` is handled by the relation `∑ r j κ j = 0`. -/
theorem rip_r_j0 {m : ℕ} (r : Fin m → Matrix (Fin p) (Fin 2) ℂ)
    (κ : Fin m → Matrix (Fin 2) (Fin 2) ℂ) (hκ : ∀ j, IsQuat (κ j))
    (hrel : ∑ j, r j * κ j = 0) (j0 : Fin m) (hj0 : κ j0 ≠ 0)
    (w : Matrix (Fin p) (Fin 2) ℂ)
    (hw : ∀ j, j ≠ j0 → ∀ h, IsQuat h → rip w (r j * h) = 0)
    (h : Matrix (Fin 2) (Fin 2) ℂ) (hh : IsQuat h) : rip w (r j0 * h) = 0 := by
  classical
  set cR := Complex.normSq (κ j0 0 0) + Complex.normSq (κ j0 0 1) with hcR_def
  have hcR : cR ≠ 0 := (hκ j0).normSq_pos hj0
  have hc := (hκ j0).mul_conjTranspose_self
  have key : r j0 * h = ((cR⁻¹ : ℝ) : ℂ) • ((r j0 * κ j0) * ((κ j0)ᴴ * h)) := by
    have e : (r j0 * κ j0) * ((κ j0)ᴴ * h) = r j0 * (κ j0 * (κ j0)ᴴ) * h := by
      simp only [Matrix.mul_assoc]
    rw [e, hc, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, smul_smul]
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ hcR, Complex.ofReal_one, one_smul]
  have hrel' : r j0 * κ j0 = - ∑ j ∈ Finset.univ.erase j0, r j * κ j := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0)] at hrel
    exact eq_neg_of_add_eq_zero_left hrel
  rw [key, rip_smul_right, hrel', Matrix.neg_mul, rip_neg_right, Matrix.sum_mul, rip_sum_right]
  have : ∑ j ∈ Finset.univ.erase j0, rip w (r j * κ j * ((κ j0)ᴴ * h)) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Matrix.mul_assoc]
    exact hw j (Finset.ne_of_mem_erase hj) _ ((hκ j).mul ((hκ j0).conjTranspose.mul hh))
  rw [this, neg_zero, mul_zero]

/-- **Step 2.** A nonzero `w` orthogonal to the whole quaternionic span of the `r j`. -/
theorem exists_quat_orth {m : ℕ} (r : Fin m → Matrix (Fin p) (Fin 2) ℂ)
    (κ : Fin m → Matrix (Fin 2) (Fin 2) ℂ) (hκ : ∀ j, IsQuat (κ j))
    (hrel : ∑ j, r j * κ j = 0) (j0 : Fin m) (hj0 : κ j0 ≠ 0) (hmp : m ≤ p) :
    ∃ w : Matrix (Fin p) (Fin 2) ℂ, w ≠ 0 ∧ ∀ j h, IsQuat h → rip w (r j * h) = 0 := by
  classical
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) j0.isLt
  let S := Finset.univ.erase j0
  let Φ : (Fin p × Fin 2 × Fin 2 → ℝ) →ₗ[ℝ] (↥S × Fin 4 → ℝ) :=
    LinearMap.pi (fun ja => (ripLeft (r ja.1.1 * qu ja.2)).comp coordMat)
  have hdim : finrank ℝ (↥S × Fin 4 → ℝ) < finrank ℝ (Fin p × Fin 2 × Fin 2 → ℝ) := by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card]
    simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, S,
      Finset.card_erase_of_mem (Finset.mem_univ j0), Finset.card_univ]
    omega
  obtain ⟨x, hx, hx0⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt (f := Φ) hdim)
  refine ⟨coordMat x, coordMat_ne_zero hx0, ?_⟩
  have hw : ∀ j, j ≠ j0 → ∀ a, rip (coordMat x) (r j * qu a) = 0 := by
    intro j hj a
    have e := congrFun (LinearMap.mem_ker.mp hx) (⟨j, by simp [S, hj]⟩, a)
    simpa [Φ, ripLeft] using e
  have hw' : ∀ j, j ≠ j0 → ∀ h, IsQuat h → rip (coordMat x) (r j * h) = 0 :=
    fun j hj h hh => rip_of_units (hw j hj) hh
  intro j h hh
  by_cases hj : j = j0
  · subst hj
    exact rip_r_j0 r κ hκ hrel j hj0 _ hw' h hh
  · exact hw' j hj h hh

/-- **Step 3.** Orthogonality to `R σ_k` for the three Pauli matrices makes `Y†R + R†Y` scalar. -/
theorem constraint_scalar {R Y : Matrix (Fin p) (Fin 2) ℂ}
    (h1 : rip Y (R * ((-I) • qu 1)) = 0) (h2 : rip Y (R * ((-I) • qu 2)) = 0)
    (h3 : rip Y (R * ((-I) • qu 3)) = 0) :
    (Yᴴ * R + Rᴴ * Y) 0 1 = 0 ∧ (Yᴴ * R + Rᴴ * Y) 1 0 = 0 ∧
      (Yᴴ * R + Rᴴ * Y) 0 0 = (Yᴴ * R + Rᴴ * Y) 1 1 := by
  have hM : Yᴴ * R + Rᴴ * Y = Yᴴ * R + (Yᴴ * R)ᴴ := by
    simp [Matrix.conjTranspose_mul]
  have e : ∀ S, rip Y (R * S) = (trace ((Yᴴ * R) * S)).re := by
    intro S; simp [rip, Matrix.mul_assoc]
  rw [e] at h1 h2 h3
  rw [hM]
  generalize Yᴴ * R = N at h1 h2 h3 ⊢
  simp [qu, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] at h1 h2 h3
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [Matrix.conjTranspose_apply] <;> apply Complex.ext <;> simp <;> linarith

theorem qu_mul_conjTranspose (a : Fin 4) : qu a * (qu a)ᴴ = 1 := by
  ext i k
  fin_cases a <;> fin_cases i <;> fin_cases k <;>
    simp [qu, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]

/-- **Step 4.** The `P`-terms average to zero over the four quaternion directions. -/
theorem avg_term_zero (w : Matrix (Fin p) (Fin 2) ℂ) (P : Matrix (Fin p) (Fin p) ℂ)
    (K : Matrix (Fin 2) (Fin 2) ℂ) (hK : K.trace = 0) :
    ∑ a, trace (K * (w * qu a)ᴴ * P * (w * qu a)) = 0 := by
  have hcyc : ∀ u : Matrix (Fin 2) (Fin 2) ℂ,
      trace (K * (w * u)ᴴ * P * (w * u)) = trace ((u * K * uᴴ) * (wᴴ * P * w)) := by
    intro u
    rw [Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm u]
    simp only [Matrix.mul_assoc]
  simp_rw [hcyc]
  rw [← Matrix.trace_sum, ← Finset.sum_mul, qu_average, hK]
  simp

/-- **Steps 2–4 combined (the second-order certificate).** -/
theorem second_order_certificate {m : ℕ}
    (K : Fin m → Matrix (Fin 2) (Fin 2) ℂ) (R : Fin m → Matrix (Fin p) (Fin 2) ℂ)
    (P : Fin m → Matrix (Fin p) (Fin p) ℂ)
    (hKh : ∀ j, (K j)ᴴ = K j) (hKt : ∀ j, (K j).trace = 0)
    (hrel : ∑ j, R j * K j = 0) (hne : ∃ j, K j ≠ 0) (hmp : m ≤ p) :
    ∃ w : Matrix (Fin p) (Fin 2) ℂ, w ≠ 0 ∧
      (∀ a j, ((w * qu a)ᴴ * R j + (R j)ᴴ * (w * qu a)) 0 1 = 0 ∧
              ((w * qu a)ᴴ * R j + (R j)ᴴ * (w * qu a)) 1 0 = 0 ∧
              ((w * qu a)ᴴ * R j + (R j)ᴴ * (w * qu a)) 0 0 =
                ((w * qu a)ᴴ * R j + (R j)ᴴ * (w * qu a)) 1 1) ∧
      (∀ a, rip (w * qu a) (w * qu a) = rip w w) ∧
      ∑ a, ∑ j, (trace (K j * (w * qu a)ᴴ * P j * (w * qu a))).re = 0 := by
  classical
  obtain ⟨j0, hj0⟩ := hne
  let r : Fin m → Matrix (Fin p) (Fin 2) ℂ := fun j => (-I) • R j
  let κ : Fin m → Matrix (Fin 2) (Fin 2) ℂ := fun j => I • K j
  have hκ : ∀ j, IsQuat (κ j) := fun j => isQuat_I_smul (hKh j) (hKt j)
  have hrel' : ∑ j, r j * κ j = 0 := by
    have e : ∀ j, r j * κ j = R j * K j := by
      intro j
      simp only [r, κ, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      rw [show I * -I = (1 : ℂ) by rw [mul_neg, Complex.I_mul_I, neg_neg], one_smul]
    simp only [e, hrel]
  have hκ0 : κ j0 ≠ 0 := by
    simp only [κ, ne_eq, smul_eq_zero, Complex.I_ne_zero, false_or]; exact hj0
  obtain ⟨w, hw0, hw⟩ := exists_quat_orth r κ hκ hrel' j0 hκ0 hmp
  refine ⟨w, hw0, ?_, ?_, ?_⟩
  · intro a j
    have hk : ∀ k : Fin 4, rip (w * qu a) (R j * ((-I) • qu k)) = 0 := by
      intro k
      rw [rip_mul_right]
      have e : R j * ((-I) • qu k) * (qu a)ᴴ = r j * (qu k * (qu a)ᴴ) := by
        simp only [r, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
      rw [e]
      exact hw j _ ((isQuat_qu k).mul (isQuat_qu a).conjTranspose)
    exact constraint_scalar (hk 1) (hk 2) (hk 3)
  · intro a
    rw [rip_mul_right, Matrix.mul_assoc, qu_mul_conjTranspose, Matrix.mul_one]
  · rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← Complex.re_sum, avg_term_zero w (P j) (K j) (hKt j), Complex.zero_re]

end Anticlique
