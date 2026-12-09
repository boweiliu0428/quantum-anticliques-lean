module

public import Mathlib
public import Anticlique.Certificate

/-!
# Stage C: square-root-free second-order expansion

`Φc G M = Nc (adj G * M) / det G ^ 2` is the objective written without square roots; it is
invariant under `G ↦ T† G T`, `M ↦ T† M T`, so it only depends on the plane spanned by a frame.
Along a curve the objective is a ratio of polynomials in `t`; `coeffs_of_nonneg` turns
"this never drops below its value at `t = 0`" into conditions on the first two coefficients.
-/

@[expose] public section

open Matrix Complex

namespace Anticlique

/-- `tr(X²) - (tr X)²/2`; for Hermitian `X` this is `‖X - (tr X / 2)·1‖²`. -/
noncomputable def Nc (X : Matrix (Fin 2) (Fin 2) ℂ) : ℂ := trace (X * X) - trace X * trace X / 2

/-- The polarisation of `Nc`. -/
noncomputable def Bc (X Y : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  trace (X * Y) - trace X * trace Y / 2

/-- The objective in square-root-free form. -/
noncomputable def Φc (G M : Matrix (Fin 2) (Fin 2) ℂ) : ℂ := Nc (adjugate G * M) / (det G) ^ 2

theorem Nc_expand (X0 X1 V : Matrix (Fin 2) (Fin 2) ℂ) (t : ℂ) :
    Nc (X0 + t • X1 + t ^ 2 • V) = Nc X0 + 2 * t * Bc X0 X1 + t ^ 2 * (Nc X1 + 2 * Bc X0 V)
      + t ^ 3 * (2 * Bc X1 V) + t ^ 4 * Nc V := by
  simp only [Nc, Bc, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul]
  ring

theorem Bc_add_smul_right (X Y Z : Matrix (Fin 2) (Fin 2) ℂ) (t : ℂ) :
    Bc X (Y + t • Z) = Bc X Y + t * Bc X Z := by
  simp only [Bc, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul]
  ring

theorem Nc_smul (c : ℂ) (X : Matrix (Fin 2) (Fin 2) ℂ) : Nc (c • X) = c ^ 2 * Nc X := by
  simp only [Nc, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply,
    smul_eq_mul]
  ring

theorem Nc_conj (T X : Matrix (Fin 2) (Fin 2) ℂ) :
    Nc (adjugate T * X * T) = (det T) ^ 2 * Nc X := by
  rw [Matrix.adjugate_fin_two, Matrix.det_fin_two]
  simp only [Nc, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_fin_const]
  ring

/-- `Φc` only depends on the plane: invariance under a change of frame `T`. -/
theorem Φc_conj (G M T : Matrix (Fin 2) (Fin 2) ℂ) (hT : det T ≠ 0) :
    Φc (Tᴴ * G * T) (Tᴴ * M * T) = Φc G M := by
  have hTs : det Tᴴ ≠ 0 := by rw [Matrix.det_conjTranspose]; exact star_ne_zero.mpr hT
  have hadj : adjugate (Tᴴ * G * T) * (Tᴴ * M * T) =
      det Tᴴ • (adjugate T * (adjugate G * M) * T) := by
    rw [Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib]
    calc adjugate T * (adjugate G * adjugate Tᴴ) * (Tᴴ * M * T)
        = adjugate T * adjugate G * (adjugate Tᴴ * Tᴴ) * M * T := by
          simp only [Matrix.mul_assoc]
      _ = det Tᴴ • (adjugate T * (adjugate G * M) * T) := by
          rw [Matrix.adjugate_mul]
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_assoc]
  unfold Φc
  rw [hadj, Nc_smul, Nc_conj, Matrix.det_mul, Matrix.det_mul]
  by_cases hG : det G = 0
  · simp [hG]
  · field_simp

theorem Φc_one (M : Matrix (Fin 2) (Fin 2) ℂ) : Φc 1 M = Nc M := by
  simp [Φc]

theorem adjugate_one_add (c : ℂ) (W : Matrix (Fin 2) (Fin 2) ℂ) :
    adjugate (1 + c • W) = 1 + c • adjugate W := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two, Matrix.one_fin_two]

theorem det_one_add (c : ℂ) (W : Matrix (Fin 2) (Fin 2) ℂ) :
    det (1 + c • W) = 1 + c * trace W + c ^ 2 * det W := by
  simp [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.one_fin_two]
  ring

theorem X_curve (Γ M0 M1 M2 : Matrix (Fin 2) (Fin 2) ℂ) (t : ℂ) :
    (1 + t ^ 2 • Γ) * (M0 + t • M1 + t ^ 2 • M2) =
      M0 + t • M1 + t ^ 2 • (M2 + Γ * M0 + t • (Γ * M1) + t ^ 2 • (Γ * M2)) := by
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul,
    smul_add, smul_smul]
  module

/-- The second-order coefficient rewritten in terms of the traceless part `K` of `M0`. -/
theorem e2_identity (M0 M2 W : Matrix (Fin 2) (Fin 2) ℂ) :
    2 * Bc M0 (M2 + adjugate W * M0) =
      2 * trace ((M0 - (trace M0 / 2) • 1) * (M2 - (trace M0 / 2) • W)) + Nc M0 * trace W := by
  rw [Matrix.adjugate_fin_two]
  simp only [Bc, Nc, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply,
    Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, Matrix.one_apply_ne,
    ne_eq, Fin.zero_eq_one_iff, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, one_ne_zero, zero_ne_one,
    not_false_eq_true, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_fin_const]
  ring

/-- Explicit 2×2 Gram–Schmidt: a positive definite Hermitian `G` is `T⁻†T⁻¹` for some `T`. -/
theorem exists_gs (G : Matrix (Fin 2) (Fin 2) ℂ) (hG : Gᴴ = G) (ha : 0 < (G 0 0).re)
    (hd : 0 < (det G).re) : ∃ T : Matrix (Fin 2) (Fin 2) ℂ, det T ≠ 0 ∧ Tᴴ * G * T = 1 := by
  have e00 : star (G 0 0) = G 0 0 := by
    have := congrFun (congrFun hG 0) 0; simpa [Matrix.conjTranspose_apply] using this
  have e11 : star (G 1 1) = G 1 1 := by
    have := congrFun (congrFun hG 1) 1; simpa [Matrix.conjTranspose_apply] using this
  have e10 : G 1 0 = star (G 0 1) := by
    have := congrFun (congrFun hG 1) 0; simpa [Matrix.conjTranspose_apply] using this.symm
  have h00 : G 0 0 = ((G 0 0).re : ℂ) := by
    apply Complex.ext <;> simp
    have := congrArg Complex.im e00; simp at this; linarith
  have h11 : G 1 1 = ((G 1 1).re : ℂ) := by
    apply Complex.ext <;> simp
    have := congrArg Complex.im e11; simp at this; linarith
  set a := (G 0 0).re with ha_def
  set g := (G 1 1).re with hg_def
  set b := G 0 1 with hb_def
  have hbb : b * star b = (Complex.normSq b : ℂ) := by
    rw [show star b = (starRingEnd ℂ) b from rfl, Complex.mul_conj]
  have hdet : det G = ((a * g - Complex.normSq b : ℝ) : ℂ) := by
    rw [Matrix.det_fin_two, e10, h00, h11, ← hb_def, hbb]
    push_cast
    ring
  set δ := a * g - Complex.normSq b with hδ_def
  have hδ : 0 < δ := by
    have := hd; rw [hdet] at this; simpa using this
  set α : ℝ := (Real.sqrt a)⁻¹ with hα_def
  set γ : ℝ := Real.sqrt (a / δ) with hγ_def
  have hα : α ^ 2 * a = 1 := by
    rw [hα_def, inv_pow, Real.sq_sqrt ha.le]; field_simp
  have hγ : γ ^ 2 * δ = a := by
    rw [hγ_def, Real.sq_sqrt (div_nonneg ha.le hδ.le)]; field_simp
  have hα0 : α ≠ 0 := by
    rw [hα_def]; exact inv_ne_zero (Real.sqrt_ne_zero'.mpr ha)
  have hγ0 : γ ≠ 0 := by
    rw [hγ_def]; exact Real.sqrt_ne_zero'.mpr (div_pos ha hδ)
  have hαC : (α : ℂ) ^ 2 * (a : ℂ) = 1 := by exact_mod_cast hα
  have hγC : (γ : ℂ) ^ 2 * (δ : ℂ) = (a : ℂ) := by exact_mod_cast hγ
  have hδC : (δ : ℂ) = (a : ℂ) * (g : ℂ) - b * star b := by
    rw [hbb, hδ_def]; push_cast; ring
  have hG' : G = !![(a : ℂ), b; star b, (g : ℂ)] := by
    rw [Matrix.eta_fin_two G, h00, h11, e10, ← hb_def]
  refine ⟨!![(α : ℂ), -(b * (γ : ℂ) * (α : ℂ) ^ 2); 0, (γ : ℂ)], ?_, ?_⟩
  · rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_fin_const]
    simp [hα0, hγ0]
  · have hδC' : (δ : ℂ) = (a : ℂ) * (g : ℂ) - b * (starRingEnd ℂ) b := hδC
    rw [hG', Matrix.one_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
        Matrix.one_apply_ne, ne_eq, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons, Matrix.empty_val', Matrix.cons_val_fin_one,
        Matrix.head_fin_const, Fin.mk_zero, Fin.mk_one, Fin.isValue, Fin.zero_eta,
        Complex.star_def, map_neg, map_mul, map_pow, Complex.conj_ofReal,
        map_zero, map_one, zero_mul, mul_zero, add_zero, zero_add]
    · linear_combination hαC
    · linear_combination (-((α : ℂ) * b * (γ : ℂ))) * hαC
    · linear_combination (-((γ : ℂ) * (starRingEnd ℂ) b * (α : ℂ))) * hαC
    · linear_combination ((b * (starRingEnd ℂ) b * (γ : ℂ) ^ 2 * (α : ℂ) ^ 2 - (γ : ℂ) ^ 2 * (g : ℂ) + 1)) * hαC
        + (α : ℂ) ^ 2 * hγC - (γ : ℂ) ^ 2 * (α : ℂ) ^ 2 * hδC'

/-- If `t e₁ + t² e₂ + t³ ρ(t) ≥ 0` for all `t`, with `ρ` continuous at `0`, then `e₁ = 0` and
`e₂ ≥ 0`. -/
theorem coeffs_of_nonneg {e1 e2 : ℝ} {ρ : ℝ → ℝ} (hρ : ContinuousAt ρ 0)
    (h : ∀ t : ℝ, 0 ≤ t * e1 + t ^ 2 * e2 + t ^ 3 * ρ t) : e1 = 0 ∧ 0 ≤ e2 := by
  have hφ : ContinuousAt (fun t : ℝ => e1 + t * e2 + t ^ 2 * ρ t) 0 :=
    (continuousAt_const.add (continuousAt_id.mul continuousAt_const)).add
      ((continuousAt_id.pow 2).mul hρ)
  have hψ : ContinuousAt (fun t : ℝ => e2 + t * ρ t) 0 :=
    continuousAt_const.add (continuousAt_id.mul hρ)
  have hpos : ∀ t : ℝ, 0 < t → 0 ≤ e1 + t * e2 + t ^ 2 * ρ t := by
    intro t ht
    have h1 := h t
    have e : t * e1 + t ^ 2 * e2 + t ^ 3 * ρ t = t * (e1 + t * e2 + t ^ 2 * ρ t) := by ring
    rw [e] at h1
    by_contra hx
    push Not at hx
    linarith [mul_neg_of_pos_of_neg ht hx]
  have hneg : ∀ t : ℝ, t < 0 → e1 + t * e2 + t ^ 2 * ρ t ≤ 0 := by
    intro t ht
    have h1 := h t
    have e : t * e1 + t ^ 2 * e2 + t ^ 3 * ρ t = t * (e1 + t * e2 + t ^ 2 * ρ t) := by ring
    rw [e] at h1
    by_contra hx
    push Not at hx
    linarith [mul_neg_of_neg_of_pos ht hx]
  have l1 : 0 ≤ e1 := by
    have hl := hφ.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    have := ge_of_tendsto hl (eventually_nhdsWithin_of_forall fun t ht => hpos t ht)
    simpa using this
  have l2 : e1 ≤ 0 := by
    have hl := hφ.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio (0 : ℝ)))
    have := le_of_tendsto hl (eventually_nhdsWithin_of_forall fun t ht => hneg t ht)
    simpa using this
  have he1 : e1 = 0 := le_antisymm l2 l1
  refine ⟨he1, ?_⟩
  have hpos2 : ∀ t : ℝ, 0 < t → 0 ≤ e2 + t * ρ t := by
    intro t ht
    have h1 := h t
    have e : t * e1 + t ^ 2 * e2 + t ^ 3 * ρ t = t ^ 2 * (e2 + t * ρ t) := by rw [he1]; ring
    rw [e] at h1
    by_contra hx
    push Not at hx
    linarith [mul_neg_of_pos_of_neg (pow_pos ht 2) hx]
  have hl := hψ.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have := ge_of_tendsto hl (eventually_nhdsWithin_of_forall fun t ht => hpos2 t ht)
  simpa using this

end Anticlique
