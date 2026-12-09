module

public import Mathlib
public import Anticlique.Certificate
public import Anticlique.Expansion

/-!
# Stage D: the main theorem

Any `m` Hermitian `n × n` matrices with `m + 2 ≤ n` have a common rank-2 compression that is
scalar: there is `Q` with `Q† Q = 1` and `Q† A_j Q ∈ ℂ · 1` for every `j`.
-/

@[expose] public section

open Matrix Complex
open scoped ComplexOrder

namespace Anticlique

variable {n m : ℕ}

/-! ### Elementary facts -/

theorem re_star_mul_self (z : ℂ) : (star z * z).re = Complex.normSq z := by
  rw [Complex.normSq_apply]; simp [Complex.mul_re]

theorem im_star_mul_self (z : ℂ) : (star z * z).im = 0 := by
  simp [Complex.mul_im]; ring

theorem rip_self_eq {p : ℕ} (X : Matrix (Fin p) (Fin 2) ℂ) :
    rip X X = ∑ i, ∑ k, Complex.normSq (X i k) := by
  unfold rip
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum,
    re_star_mul_self]
  rw [Finset.sum_comm]

theorem rip_self_nonneg {p : ℕ} (X : Matrix (Fin p) (Fin 2) ℂ) : 0 ≤ rip X X := by
  rw [rip_self_eq]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => Complex.normSq_nonneg _

theorem eq_zero_of_rip_self {p : ℕ} {X : Matrix (Fin p) (Fin 2) ℂ} (h : rip X X = 0) : X = 0 := by
  rw [rip_self_eq] at h
  ext i k
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg fun k _ =>
    Complex.normSq_nonneg _)).mp h i (Finset.mem_univ _)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => Complex.normSq_nonneg _)).mp h1 k
    (Finset.mem_univ _)
  simpa using h2

theorem rip_self_pos {p : ℕ} {X : Matrix (Fin p) (Fin 2) ℂ} (hX : X ≠ 0) : 0 < rip X X :=
  lt_of_le_of_ne (rip_self_nonneg X) fun h => hX (eq_zero_of_rip_self h.symm)

theorem rip_sub_right {p : ℕ} (X Y Z : Matrix (Fin p) (Fin 2) ℂ) :
    rip X (Y - Z) = rip X Y - rip X Z := by
  rw [sub_eq_add_neg, rip_add_right, rip_neg_right]; ring

theorem IsQuat.neg {h : Matrix (Fin 2) (Fin 2) ℂ} (hh : IsQuat h) : IsQuat (-h) := by
  obtain ⟨h1, h2⟩ := hh
  refine ⟨?_, ?_⟩ <;> simp [h1, h2]

/-- Quaternionic "real part" of a 2×2 matrix. -/
noncomputable def quatRe (N : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(N 0 0 + star (N 1 1)) / 2, (N 0 1 - star (N 1 0)) / 2;
     -star ((N 0 1 - star (N 1 0)) / 2), star ((N 0 0 + star (N 1 1)) / 2)]

/-- Quaternionic "imaginary part" of a 2×2 matrix. -/
noncomputable def quatIm (N : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![-(I / 2) * (N 0 0 - star (N 1 1)), -(I / 2) * (N 0 1 + star (N 1 0));
     -star (-(I / 2) * (N 0 1 + star (N 1 0))), star (-(I / 2) * (N 0 0 - star (N 1 1)))]

theorem isQuat_quatRe (N : Matrix (Fin 2) (Fin 2) ℂ) : IsQuat (quatRe N) := by
  simp [IsQuat, quatRe]

theorem isQuat_quatIm (N : Matrix (Fin 2) (Fin 2) ℂ) : IsQuat (quatIm N) := by
  simp [IsQuat, quatIm]

/-- Every 2×2 complex matrix is `h₁ + i h₂` with quaternions `h₁, h₂`. -/
theorem quat_decomp (N : Matrix (Fin 2) (Fin 2) ℂ) : N = quatRe N + I • quatIm N := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quatRe, quatIm, Complex.star_def, map_sub, map_add, map_mul, map_neg, map_div₀,
      Complex.conj_I, Complex.conj_conj] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring_nf

theorem Nc_add_smul_one (X : Matrix (Fin 2) (Fin 2) ℂ) (c : ℂ) : Nc (X + c • 1) = Nc X := by
  rw [Matrix.one_fin_two]
  simp only [Nc, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Matrix.empty_val', Matrix.cons_val_fin_one,
    Matrix.head_fin_const]
  ring

theorem Bc_add_smul_one_left (X Y : Matrix (Fin 2) (Fin 2) ℂ) (c : ℂ) :
    Bc (X + c • 1) Y = Bc X Y := by
  rw [Matrix.one_fin_two]
  simp only [Bc, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Matrix.empty_val', Matrix.cons_val_fin_one,
    Matrix.head_fin_const]
  ring

theorem Nc_eq_zero_of_scalar (M : Matrix (Fin 2) (Fin 2) ℂ) (h01 : M 0 1 = 0) (h10 : M 1 0 = 0)
    (h : M 0 0 = M 1 1) : Nc M = 0 := by
  simp only [Nc, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, h01, h10, h]
  ring

theorem Nc_re_of_herm {K : Matrix (Fin 2) (Fin 2) ℂ} (hK : Kᴴ = K) (ht : trace K = 0) :
    (Nc K).re = 2 * (Complex.normSq (K 0 0) + Complex.normSq (K 0 1)) := by
  have e10 : K 1 0 = star (K 0 1) := by
    have := congrFun (congrFun hK 1) 0; simpa [Matrix.conjTranspose_apply] using this.symm
  have e11 : K 1 1 = - K 0 0 := by
    rw [Matrix.trace_fin_two] at ht; linear_combination ht
  have e00 : (K 0 0).im = 0 := by
    have := congrFun (congrFun hK 0) 0
    simp [Matrix.conjTranspose_apply] at this
    have h2 := congrArg Complex.im this
    simp at h2; linarith
  simp only [Nc, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, e10, e11]
  simp [Complex.normSq_apply, Complex.mul_re, e00]
  ring

theorem Nc_re_nonneg {K : Matrix (Fin 2) (Fin 2) ℂ} (hK : Kᴴ = K) (ht : trace K = 0) :
    0 ≤ (Nc K).re := by
  rw [Nc_re_of_herm hK ht]
  linarith [Complex.normSq_nonneg (K 0 0), Complex.normSq_nonneg (K 0 1)]

theorem Nc_re_pos {K : Matrix (Fin 2) (Fin 2) ℂ} (hK : Kᴴ = K) (ht : trace K = 0) (h0 : K ≠ 0) :
    0 < (Nc K).re := by
  rw [Nc_re_of_herm hK ht]
  have hpos : 0 < Complex.normSq (K 0 0) + Complex.normSq (K 0 1) := by
    by_contra hle
    push Not at hle
    have a0 : Complex.normSq (K 0 0) = 0 := by
      linarith [Complex.normSq_nonneg (K 0 0), Complex.normSq_nonneg (K 0 1)]
    have b0 : Complex.normSq (K 0 1) = 0 := by
      linarith [Complex.normSq_nonneg (K 0 0), Complex.normSq_nonneg (K 0 1)]
    rw [Complex.normSq_eq_zero] at a0 b0
    have e10 : K 1 0 = star (K 0 1) := by
      have := congrFun (congrFun hK 1) 0; simpa [Matrix.conjTranspose_apply] using this.symm
    have e11 : K 1 1 = - K 0 0 := by
      rw [Matrix.trace_fin_two] at ht; linear_combination ht
    apply h0
    ext i k
    fin_cases i <;> fin_cases k <;> simp [a0, b0, e10, e11]
  linarith

/-! ### Frames -/

theorem frame_entry_le {Q : Matrix (Fin n) (Fin 2) ℂ} (hQ : Qᴴ * Q = 1) (i : Fin n) (k : Fin 2) :
    ‖Q i k‖ ≤ 1 := by
  have hkk := congrFun (congrFun hQ k) k
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hkk
  have hre : ∑ x, Complex.normSq (Q x k) = 1 := by
    have := congrArg Complex.re hkk
    rw [Complex.re_sum] at this
    simpa only [re_star_mul_self, Complex.one_re] using this
  have hle : Complex.normSq (Q i k) ≤ 1 := by
    rw [← hre]
    exact Finset.single_le_sum (fun x _ => Complex.normSq_nonneg (Q x k)) (Finset.mem_univ i)
  rw [Complex.normSq_eq_norm_sq] at hle
  nlinarith [norm_nonneg (Q i k)]

theorem isCompact_frames : IsCompact {Q : Matrix (Fin n) (Fin 2) ℂ | Qᴴ * Q = 1} := by
  have hclosed : IsClosed {Q : Matrix (Fin n) (Fin 2) ℂ | Qᴴ * Q = 1} :=
    isClosed_eq ((continuous_id.matrix_conjTranspose).matrix_mul continuous_id) continuous_const
  have hcpt : IsCompact (Set.univ.pi fun _ : Fin n =>
      Set.univ.pi fun _ : Fin 2 => Metric.closedBall (0 : ℂ) 1 : Set (Matrix (Fin n) (Fin 2) ℂ)) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  refine hcpt.of_isClosed_subset hclosed ?_
  intro Q hQ
  simp only [Set.mem_univ_pi, Metric.mem_closedBall, dist_zero_right]
  exact fun i k => frame_entry_le hQ i k

theorem frames_nonempty (hn : 2 ≤ n) : {Q : Matrix (Fin n) (Fin 2) ℂ | Qᴴ * Q = 1}.Nonempty := by
  refine ⟨Matrix.of fun i k => if i = Fin.castLE hn k then 1 else 0, ?_⟩
  show _ = _
  ext k l
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
  simp [apply_ite star, Finset.sum_ite_eq', Fin.castLE_inj]
  rcases eq_or_ne k l with h | h
  · simp [h]
  · simp [h, h.symm]

theorem continuous_objective (A : Fin m → Matrix (Fin n) (Fin n) ℂ) :
    Continuous fun Q : Matrix (Fin n) (Fin 2) ℂ => ∑ j, (Nc (Qᴴ * A j * Q)).re := by
  apply continuous_finsetSum
  intro j _
  apply Complex.continuous_re.comp
  have hM : Continuous fun Q : Matrix (Fin n) (Fin 2) ℂ => Qᴴ * A j * Q :=
    ((continuous_id.matrix_conjTranspose).matrix_mul continuous_const).matrix_mul continuous_id
  unfold Nc
  exact ((hM.matrix_mul hM).matrix_trace).sub
    ((hM.matrix_trace.mul hM.matrix_trace).div_const 2)

/-! ### The curve `Q + t Y` -/

theorem conjT_mul_zero {Q Y : Matrix (Fin n) (Fin 2) ℂ} (hQY : Qᴴ * Y = 0) : Yᴴ * Q = 0 := by
  have := congrArg Matrix.conjTranspose hQY
  simpa [Matrix.conjTranspose_mul] using this

theorem gram_curve (Q Y : Matrix (Fin n) (Fin 2) ℂ) (hQ : Qᴴ * Q = 1) (hQY : Qᴴ * Y = 0) (t : ℝ) :
    (Q + (t : ℂ) • Y)ᴴ * (Q + (t : ℂ) • Y) = 1 + ((t : ℂ) ^ 2) • (Yᴴ * Y) := by
  have hYQ := conjT_mul_zero hQY
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.add_mul, Matrix.mul_add,
    Matrix.smul_mul, Matrix.mul_smul, hQ, hQY, hYQ, smul_zero, add_zero, zero_add,
    Complex.star_def, Complex.conj_ofReal, smul_smul]
  module

theorem comp_curve (Q Y : Matrix (Fin n) (Fin 2) ℂ) (A : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) :
    (Q + (t : ℂ) • Y)ᴴ * A * (Q + (t : ℂ) • Y) =
      Qᴴ * A * Q + (t : ℂ) • (Yᴴ * A * Q + Qᴴ * A * Y) + ((t : ℂ) ^ 2) • (Yᴴ * A * Y) := by
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.add_mul, Matrix.mul_add,
    Matrix.smul_mul, Matrix.mul_smul, Complex.star_def, Complex.conj_ofReal, smul_smul, smul_add]
  module

theorem gram_trace (Y : Matrix (Fin n) (Fin 2) ℂ) :
    (trace (Yᴴ * Y)).im = 0 ∧ (trace (Yᴴ * Y)).re = rip Y Y := by
  refine ⟨?_, rfl⟩
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.im_sum, im_star_mul_self, Finset.sum_const_zero]

theorem gram_det (Y : Matrix (Fin n) (Fin 2) ℂ) :
    (det (Yᴴ * Y)).im = 0 ∧ 0 ≤ (det (Yᴴ * Y)).re := by
  have h := (Matrix.posSemidef_conjTranspose_mul_self Y).det_nonneg
  rw [Complex.nonneg_iff] at h
  exact ⟨by linarith [h.2], h.1⟩

theorem gram_diag (Y : Matrix (Fin n) (Fin 2) ℂ) : 0 ≤ ((Yᴴ * Y) 0 0).re := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum, re_star_mul_self]
  exact Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

/-- Gram matrix along the curve. -/
noncomputable def Gt (Y : Matrix (Fin n) (Fin 2) ℂ) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  1 + ((t : ℂ) ^ 2) • (Yᴴ * Y)

/-- Real form of `det (Gt Y t)`. -/
noncomputable def rt (Y : Matrix (Fin n) (Fin 2) ℂ) (t : ℝ) : ℝ :=
  1 + t ^ 2 * (trace (Yᴴ * Y)).re + t ^ 4 * (det (Yᴴ * Y)).re

theorem det_Gt (Y : Matrix (Fin n) (Fin 2) ℂ) (t : ℝ) : det (Gt Y t) = (rt Y t : ℂ) := by
  unfold Gt rt
  rw [det_one_add]
  obtain ⟨h1, -⟩ := gram_trace Y
  obtain ⟨h2, -⟩ := gram_det Y
  have ht : trace (Yᴴ * Y) = ((trace (Yᴴ * Y)).re : ℂ) := Complex.ext (by simp) (by simp [h1])
  have hd : det (Yᴴ * Y) = ((det (Yᴴ * Y)).re : ℂ) := Complex.ext (by simp) (by simp [h2])
  conv_lhs => rw [ht, hd]
  push_cast
  ring

theorem rt_pos (Y : Matrix (Fin n) (Fin 2) ℂ) (t : ℝ) : 0 < rt Y t := by
  unfold rt
  have h1 : 0 ≤ (trace (Yᴴ * Y)).re := by rw [(gram_trace Y).2]; exact rip_self_nonneg Y
  have h2 := (gram_det Y).2
  positivity

/-- The minimality of `Q` along the curve `Q + t Y`, in square-root-free form. -/
theorem curve_ineq (A : Fin m → Matrix (Fin n) (Fin n) ℂ) (Q Y : Matrix (Fin n) (Fin 2) ℂ)
    (hQ : Qᴴ * Q = 1) (hQY : Qᴴ * Y = 0)
    (hmin : ∀ Q' : Matrix (Fin n) (Fin 2) ℂ, Q'ᴴ * Q' = 1 →
      (∑ j, (Nc (Qᴴ * A j * Q)).re) ≤ ∑ j, (Nc (Q'ᴴ * A j * Q')).re) (t : ℝ) :
    (∑ j, (Nc (Qᴴ * A j * Q)).re) * (rt Y t) ^ 2 ≤
      ∑ j, (Nc (adjugate (Gt Y t) * ((Q + (t : ℂ) • Y)ᴴ * A j * (Q + (t : ℂ) • Y)))).re := by
  set Z := Q + (t : ℂ) • Y with hZ
  have hG : Zᴴ * Z = Gt Y t := gram_curve Q Y hQ hQY t
  have hGh : (Gt Y t)ᴴ = Gt Y t := by
    rw [← hG]; simp [Matrix.conjTranspose_mul]
  have hG00 : 0 < ((Gt Y t) 0 0).re := by
    unfold Gt
    have := gram_diag Y
    simp [Matrix.one_apply_eq, ← Complex.ofReal_pow]
    positivity
  have hGd : 0 < (det (Gt Y t)).re := by rw [det_Gt]; simpa using rt_pos Y t
  obtain ⟨T, hT, hTG⟩ := exists_gs (Gt Y t) hGh hG00 hGd
  have hQ' : (Z * T)ᴴ * (Z * T) = 1 := by
    rw [Matrix.conjTranspose_mul, show Tᴴ * Zᴴ * (Z * T) = Tᴴ * (Zᴴ * Z) * T by
      simp only [Matrix.mul_assoc], hG, hTG]
  have key := hmin (Z * T) hQ'
  have e : ∀ j, Nc ((Z * T)ᴴ * A j * (Z * T)) = Φc (Gt Y t) (Zᴴ * A j * Z) := by
    intro j
    rw [← Φc_conj (Gt Y t) (Zᴴ * A j * Z) T hT, hTG, Φc_one]
    congr 1
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  simp only [e, Φc, det_Gt] at key
  have hr := rt_pos Y t
  have hsum : ∑ j, (Nc (adjugate (Gt Y t) * (Zᴴ * A j * Z)) / (rt Y t : ℂ) ^ 2).re =
      (∑ j, (Nc (adjugate (Gt Y t) * (Zᴴ * A j * Z))).re) / (rt Y t) ^ 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Complex.ofReal_pow, Complex.div_ofReal_re]
  rw [hsum, le_div_iff₀ (by positivity)] at key
  exact key

/-! ### The expansion in `t` -/

section Expansion

variable (A : Fin m → Matrix (Fin n) (Fin n) ℂ) (Q Y : Matrix (Fin n) (Fin 2) ℂ)

noncomputable def cM0 (j : Fin m) : Matrix (Fin 2) (Fin 2) ℂ := Qᴴ * A j * Q
noncomputable def cM1 (j : Fin m) : Matrix (Fin 2) (Fin 2) ℂ := Yᴴ * A j * Q + Qᴴ * A j * Y
noncomputable def cM2 (j : Fin m) : Matrix (Fin 2) (Fin 2) ℂ := Yᴴ * A j * Y
noncomputable def cV0 (j : Fin m) : Matrix (Fin 2) (Fin 2) ℂ :=
  cM2 A Y j + adjugate (Yᴴ * Y) * cM0 A Q j
noncomputable def cV1 (j : Fin m) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  adjugate (Yᴴ * Y) * cM1 A Q Y j + (t : ℂ) • (adjugate (Yᴴ * Y) * cM2 A Y j)
noncomputable def cV (j : Fin m) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  cV0 A Q Y j + (t : ℂ) • cV1 A Q Y j t

noncomputable def f0 : ℝ := ∑ j, (Nc (cM0 A Q j)).re

noncomputable def e1 : ℝ := ∑ j, (2 * Bc (cM0 A Q j) (cM1 A Q Y j)).re

noncomputable def e2 : ℝ :=
  ∑ j, (Nc (cM1 A Q Y j) + 2 * Bc (cM0 A Q j) (cV0 A Q Y j)).re
    - 2 * (trace (Yᴴ * Y)).re * f0 A Q

noncomputable def ρ (t : ℝ) : ℝ :=
  ∑ j, (2 * Bc (cM0 A Q j) (cV1 A Q Y j t) + 2 * Bc (cM1 A Q Y j) (cV A Q Y j t)
      + (t : ℂ) * Nc (cV A Q Y j t)).re
    - f0 A Q * (t * ((trace (Yᴴ * Y)).re ^ 2 + 2 * (det (Yᴴ * Y)).re)
      + 2 * (trace (Yᴴ * Y)).re * (det (Yᴴ * Y)).re * t ^ 3 + (det (Yᴴ * Y)).re ^ 2 * t ^ 5)

theorem expansion (t : ℝ) :
    ∑ j, (Nc (adjugate (Gt Y t) * ((Q + (t : ℂ) • Y)ᴴ * A j * (Q + (t : ℂ) • Y)))).re
      - f0 A Q * (rt Y t) ^ 2 = t * e1 A Q Y + t ^ 2 * e2 A Q Y + t ^ 3 * ρ A Q Y t := by
  have hX : ∀ j, Nc (adjugate (Gt Y t) * ((Q + (t : ℂ) • Y)ᴴ * A j * (Q + (t : ℂ) • Y))) =
      Nc (cM0 A Q j) + (t : ℂ) * (2 * Bc (cM0 A Q j) (cM1 A Q Y j))
        + (t : ℂ) ^ 2 * (Nc (cM1 A Q Y j) + 2 * Bc (cM0 A Q j) (cV0 A Q Y j))
        + (t : ℂ) ^ 3 * (2 * Bc (cM0 A Q j) (cV1 A Q Y j t) + 2 * Bc (cM1 A Q Y j) (cV A Q Y j t)
          + (t : ℂ) * Nc (cV A Q Y j t)) := by
    intro j
    have hV : cM2 A Y j + adjugate (Yᴴ * Y) * cM0 A Q j + (t : ℂ) • (adjugate (Yᴴ * Y) * cM1 A Q Y j)
        + (t : ℂ) ^ 2 • (adjugate (Yᴴ * Y) * cM2 A Y j) = cV A Q Y j t := by
      simp only [cV, cV0, cV1, smul_add, smul_smul]
      module
    unfold Gt
    rw [adjugate_one_add, comp_curve, show Qᴴ * A j * Q = cM0 A Q j from rfl,
      show Yᴴ * A j * Q + Qᴴ * A j * Y = cM1 A Q Y j from rfl,
      show Yᴴ * A j * Y = cM2 A Y j from rfl, X_curve, hV, Nc_expand]
    rw [show cV A Q Y j t = cV0 A Q Y j + (t : ℂ) • cV1 A Q Y j t from rfl, Bc_add_smul_right]
    ring
  have key : ∀ j, (Nc (adjugate (Gt Y t) * ((Q + (t : ℂ) • Y)ᴴ * A j * (Q + (t : ℂ) • Y)))).re =
      (Nc (cM0 A Q j)).re + t * (2 * Bc (cM0 A Q j) (cM1 A Q Y j)).re
        + t ^ 2 * (Nc (cM1 A Q Y j) + 2 * Bc (cM0 A Q j) (cV0 A Q Y j)).re
        + t ^ 3 * (2 * Bc (cM0 A Q j) (cV1 A Q Y j t) + 2 * Bc (cM1 A Q Y j) (cV A Q Y j t)
          + (t : ℂ) * Nc (cV A Q Y j t)).re := by
    intro j
    rw [hX j]
    simp only [Complex.add_re, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  simp only [key, Finset.sum_add_distrib, ← Finset.mul_sum]
  unfold e1 e2 ρ f0 rt
  ring

theorem continuous_ρ : Continuous (ρ A Q Y) := by
  have hV1 : ∀ j, Continuous fun t : ℝ => cV1 A Q Y j t := fun j =>
    continuous_const.add (Complex.continuous_ofReal.smul continuous_const)
  have hV : ∀ j, Continuous fun t : ℝ => cV A Q Y j t := fun j =>
    continuous_const.add (Complex.continuous_ofReal.smul (hV1 j))
  have hBc : ∀ (X : Matrix (Fin 2) (Fin 2) ℂ) (f : ℝ → Matrix (Fin 2) (Fin 2) ℂ), Continuous f →
      Continuous fun t => Bc X (f t) := fun X f hf =>
    (continuous_const.matrix_mul hf).matrix_trace.sub
      ((continuous_const.mul hf.matrix_trace).div_const 2)
  have hNc : ∀ f : ℝ → Matrix (Fin 2) (Fin 2) ℂ, Continuous f → Continuous fun t => Nc (f t) :=
    fun f hf => (hf.matrix_mul hf).matrix_trace.sub ((hf.matrix_trace.mul hf.matrix_trace).div_const 2)
  unfold ρ
  refine Continuous.sub (continuous_finsetSum _ fun j _ => Complex.continuous_re.comp ?_) ?_
  · exact ((continuous_const.mul (hBc _ _ (hV1 j))).add (continuous_const.mul (hBc _ _ (hV j)))).add
      (Complex.continuous_ofReal.mul (hNc _ (hV j)))
  · fun_prop

end Expansion

/-! ### The main theorem -/

/-- **Main theorem.** `m` Hermitian `n × n` matrices with `m + 2 ≤ n` have a common rank-2
compression that is scalar. Equivalently, every operator system of dimension `≤ n - 1` in `M_n`
has a quantum 2-anticlique. -/
theorem exists_scalar_rank_two_compression (A : Fin m → Matrix (Fin n) (Fin n) ℂ)
    (hA : ∀ j, (A j)ᴴ = A j) (hnm : m + 2 ≤ n) :
    ∃ Q : Matrix (Fin n) (Fin 2) ℂ, Qᴴ * Q = 1 ∧ ∀ j, ∃ c : ℂ, Qᴴ * A j * Q = c • 1 := by
  classical
  obtain ⟨Q, hQS, hmin⟩ := (isCompact_frames (n := n)).exists_isMinOn
    (frames_nonempty (by omega)) (continuous_objective A).continuousOn
  have hQ : Qᴴ * Q = 1 := hQS
  have hmin' : ∀ Q' : Matrix (Fin n) (Fin 2) ℂ, Q'ᴴ * Q' = 1 →
      (∑ j, (Nc (Qᴴ * A j * Q)).re) ≤ ∑ j, (Nc (Q'ᴴ * A j * Q')).re :=
    fun Q' hQ' => isMinOn_iff.mp hmin Q' hQ'
  refine ⟨Q, hQ, ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨j0, hj0⟩ := hcon
  -- the traceless parts
  let M0 : Fin m → Matrix (Fin 2) (Fin 2) ℂ := fun j => Qᴴ * A j * Q
  let K : Fin m → Matrix (Fin 2) (Fin 2) ℂ := fun j => M0 j - (trace (M0 j) / 2) • 1
  have hM0h : ∀ j, (M0 j)ᴴ = M0 j := fun j => by
    simp [M0, Matrix.conjTranspose_mul, hA j, Matrix.mul_assoc]
  have htr : ∀ j, star (trace (M0 j)) = trace (M0 j) := fun j => by
    rw [← Matrix.trace_conjTranspose, hM0h j]
  have hKh : ∀ j, (K j)ᴴ = K j := fun j => by
    simp only [K, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hM0h j,
      star_div₀, htr j, star_ofNat]
  have hKt : ∀ j, trace (K j) = 0 := fun j => by
    simp only [K, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
      smul_eq_mul]
    push_cast; ring
  have hM0K : ∀ j, M0 j = K j + (trace (M0 j) / 2) • 1 := fun j => by simp [K]
  have hNcK : ∀ j, Nc (M0 j) = Nc (K j) := fun j => by rw [hM0K j, Nc_add_smul_one]
  have hBcK : ∀ j X, Bc (M0 j) X = trace (K j * X) := fun j X => by
    rw [hM0K j, Bc_add_smul_one_left]; simp [Bc, hKt j]
  have hK0 : K j0 ≠ 0 := by
    intro h
    apply hj0 (trace (M0 j0) / 2)
    have := hM0K j0
    rw [h, zero_add] at this
    exact this
  have hf0 : 0 < f0 A Q := by
    have hnn : ∀ j, 0 ≤ (Nc (M0 j)).re := fun j => by rw [hNcK]; exact Nc_re_nonneg (hKh j) (hKt j)
    calc 0 < (Nc (M0 j0)).re := by rw [hNcK]; exact Nc_re_pos (hKh j0) (hKt j0) hK0
      _ ≤ ∑ j, (Nc (M0 j)).re := Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ j0)
  -- first and second order conditions along every direction orthogonal to `Q`
  have hcoef : ∀ Y : Matrix (Fin n) (Fin 2) ℂ, Qᴴ * Y = 0 → e1 A Q Y = 0 ∧ 0 ≤ e2 A Q Y := by
    intro Y hY
    refine coeffs_of_nonneg (continuous_ρ A Q Y).continuousAt fun t => ?_
    have h1 := curve_ineq A Q Y hQ hY hmin' t
    have h2 := expansion A Q Y t
    unfold f0 cM0 at h2
    linarith
  -- the first-order relation: `∑ A_j Q K_j = Q N`
  let V : Matrix (Fin n) (Fin 2) ℂ := ∑ j, A j * Q * K j
  have he1 : ∀ Y : Matrix (Fin n) (Fin 2) ℂ, e1 A Q Y = 4 * rip Y V := by
    intro Y
    unfold e1
    have hterm : ∀ j, (2 * Bc (cM0 A Q j) (cM1 A Q Y j)).re = 4 * rip Y (A j * Q * K j) := by
      intro j
      rw [show cM0 A Q j = M0 j from rfl, hBcK j]
      unfold cM1 rip
      have hc : (trace (K j * (Qᴴ * A j * Y))).re = (trace (Yᴴ * (A j * Q * K j))).re := by
        have h1 : trace (K j * (Qᴴ * A j * Y)) = star (trace (Yᴴ * (A j * Q * K j))) := by
          rw [← Matrix.trace_conjTranspose]
          congr 1
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hA j, hKh j,
            Matrix.mul_assoc]
        rw [h1]
        exact Complex.conj_re _
      rw [Matrix.mul_add, Matrix.trace_add, Complex.mul_re, Complex.add_re, hc]
      simp only [Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
      rw [Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
      ring
    rw [Finset.sum_congr rfl fun j _ => hterm j, ← Finset.mul_sum, ← rip_sum_right]
  have hrelV : V = Q * (Qᴴ * V) := by
    set Y := V - Q * (Qᴴ * V) with hYdef
    have hQY : Qᴴ * Y = 0 := by
      rw [hYdef, Matrix.mul_sub, ← Matrix.mul_assoc, hQ, Matrix.one_mul, sub_self]
    have h0 : rip Y V = 0 := by
      have := (hcoef Y hQY).1; rw [he1] at this; linarith
    have h1 : rip Y (Q * (Qᴴ * V)) = 0 := by
      unfold rip
      rw [← Matrix.mul_assoc, conjT_mul_zero hQY, Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re]
    have hYY : rip Y Y = 0 := by
      rw [hYdef, rip_sub_right]
      rw [← hYdef, h0, h1, sub_zero]
    have := eq_zero_of_rip_self hYY
    rw [hYdef, sub_eq_zero] at this
    exact this
  set N := Qᴴ * V with hN
  -- the extended family and the quaternionic orthogonal vector
  let r' : Fin (m + 2) → Matrix (Fin n) (Fin 2) ℂ :=
    Fin.snoc (α := fun _ => Matrix (Fin n) (Fin 2) ℂ)
      (Fin.snoc (α := fun _ => Matrix (Fin n) (Fin 2) ℂ) (fun j => (-I) • (A j * Q)) Q) (I • Q)
  let κ' : Fin (m + 2) → Matrix (Fin 2) (Fin 2) ℂ :=
    Fin.snoc (α := fun _ => Matrix (Fin 2) (Fin 2) ℂ)
      (Fin.snoc (α := fun _ => Matrix (Fin 2) (Fin 2) ℂ) (fun j => I • K j) (-quatRe N)) (-quatIm N)
  have hκ' : ∀ i, IsQuat (κ' i) := by
    intro i
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl
    · rcases Fin.eq_castSucc_or_eq_last i' with ⟨j, rfl⟩ | rfl
      · simp only [κ', Fin.snoc_castSucc]; exact isQuat_I_smul (hKh j) (hKt j)
      · simp only [κ', Fin.snoc_castSucc, Fin.snoc_last]; exact (isQuat_quatRe N).neg
    · simp only [κ', Fin.snoc_last]; exact (isQuat_quatIm N).neg
  have hrel' : ∑ i, r' i * κ' i = 0 := by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [r', κ', Fin.snoc_castSucc, Fin.snoc_last]
    have hterm : ∀ j, (-I) • (A j * Q) * (I • K j) = A j * Q * K j := by
      intro j
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        show -I * I = (1 : ℂ) by rw [neg_mul, Complex.I_mul_I, neg_neg], one_smul]
    simp only [hterm]
    have hN' := quat_decomp N
    have : Q * -quatRe N + I • Q * -quatIm N = -(Q * N) := by
      rw [hN', Matrix.mul_add, Matrix.mul_smul]
      simp only [Matrix.mul_neg, Matrix.smul_mul, neg_add]
      rw [← hN']
    rw [add_assoc, this, ← hrelV]
    simp [V]
  have hκ0 : κ' (Fin.castSucc (Fin.castSucc j0)) ≠ 0 := by
    simp only [κ', Fin.snoc_castSucc, ne_eq, smul_eq_zero, Complex.I_ne_zero, false_or]
    exact hK0
  obtain ⟨w, hw0, hw⟩ := exists_quat_orth r' κ' hκ' hrel' _ hκ0 hnm
  have hwA : ∀ j h, IsQuat h → rip w ((-I) • (A j * Q) * h) = 0 := by
    intro j h hh
    have := hw (Fin.castSucc (Fin.castSucc j)) h hh
    simpa [r', Fin.snoc_castSucc] using this
  have hwQ : ∀ h, IsQuat h → rip w (Q * h) = 0 := by
    intro h hh
    have := hw (Fin.castSucc (Fin.last m)) h hh
    simpa [r', Fin.snoc_castSucc, Fin.snoc_last] using this
  have hwIQ : ∀ h, IsQuat h → rip w ((I • Q) * h) = 0 := by
    intro h hh
    have := hw (Fin.last (m + 1)) h hh
    simpa [r', Fin.snoc_last] using this
  -- `w` is orthogonal to `Q`
  have hQw : Qᴴ * w = 0 := by
    have hall : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, rip w (Q * M) = 0 := by
      intro M
      rw [quat_decomp M, Matrix.mul_add, Matrix.mul_smul, ← Matrix.smul_mul, rip_add_right,
        hwQ _ (isQuat_quatRe M), hwIQ _ (isQuat_quatIm M), add_zero]
    have h := hall (Qᴴ * w)
    have e : rip w (Q * (Qᴴ * w)) = rip (Qᴴ * w) (Qᴴ * w) := by
      unfold rip
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      simp only [Matrix.mul_assoc]
    rw [e] at h
    exact eq_zero_of_rip_self h
  -- the four directions
  have hY : ∀ a, Qᴴ * (w * qu a) = 0 := fun a => by rw [← Matrix.mul_assoc, hQw, Matrix.zero_mul]
  have hnorm : ∀ a, (trace ((w * qu a)ᴴ * (w * qu a))).re = rip w w := fun a => by
    rw [(gram_trace _).2, rip_mul_right, Matrix.mul_assoc, qu_mul_conjTranspose, Matrix.mul_one]
  have hNc1 : ∀ a j, Nc (cM1 A Q (w * qu a) j) = 0 := by
    intro a j
    have hk : ∀ k : Fin 4, rip (w * qu a) ((A j * Q) * ((-I) • qu k)) = 0 := by
      intro k
      rw [rip_mul_right]
      have e : A j * Q * ((-I) • qu k) * (qu a)ᴴ = (-I) • (A j * Q) * (qu k * (qu a)ᴴ) := by
        simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
      rw [e]
      exact hwA j _ ((isQuat_qu k).mul (isQuat_qu a).conjTranspose)
    obtain ⟨h01, h10, h00⟩ := constraint_scalar (hk 1) (hk 2) (hk 3)
    have e : cM1 A Q (w * qu a) j = (w * qu a)ᴴ * (A j * Q) + (A j * Q)ᴴ * (w * qu a) := by
      unfold cM1
      simp only [Matrix.conjTranspose_mul, hA j, Matrix.mul_assoc]
    rw [e]
    exact Nc_eq_zero_of_scalar _ h01 h10 h00
  have he2 : ∀ a, e2 A Q (w * qu a) =
      2 * ∑ j, (trace (K j * ((w * qu a)ᴴ * (A j - (trace (M0 j) / 2) • 1) * (w * qu a)))).re
        - rip w w * f0 A Q := by
    intro a
    unfold e2
    have hterm : ∀ j, (Nc (cM1 A Q (w * qu a) j) + 2 * Bc (cM0 A Q j) (cV0 A Q (w * qu a) j)).re =
        2 * (trace (K j * ((w * qu a)ᴴ * (A j - (trace (M0 j) / 2) • 1) * (w * qu a)))).re
          + (Nc (M0 j)).re * rip w w := by
      intro j
      rw [hNc1, zero_add]
      unfold cV0
      rw [e2_identity]
      have hm : cM2 A (w * qu a) j - (trace (cM0 A Q j) / 2) • ((w * qu a)ᴴ * (w * qu a)) =
          (w * qu a)ᴴ * (A j - (trace (M0 j) / 2) • 1) * (w * qu a) := by
        unfold cM2
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
        rfl
      rw [hm]
      have him := (gram_trace (w * qu a)).1
      rw [Complex.add_re, Complex.mul_re, Complex.mul_re, him, hnorm a]
      simp only [Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero, mul_zero]
      rfl
    rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, hnorm a, show (∑ i, (Nc (M0 i)).re) = f0 A Q from rfl]
    ring
  have hsum : ∑ a, e2 A Q (w * qu a) = -(4 * rip w w * f0 A Q) := by
    simp only [he2]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_comm]
    have hz : ∀ j, ∑ a, (trace (K j * ((w * qu a)ᴴ * (A j - (trace (M0 j) / 2) • 1) * (w * qu a)))).re
        = 0 := by
      intro j
      rw [← Complex.re_sum]
      have := avg_term_zero w (A j - (trace (M0 j) / 2) • 1) (K j) (hKt j)
      simp only [Matrix.mul_assoc] at this ⊢
      rw [this, Complex.zero_re]
    rw [Finset.sum_congr rfl fun j _ => hz j]
    simp
    ring
  have hge : 0 ≤ ∑ a, e2 A Q (w * qu a) :=
    Finset.sum_nonneg fun a _ => (hcoef _ (hY a)).2
  have hwpos := rip_self_pos hw0
  rw [hsum] at hge
  nlinarith [mul_pos hwpos hf0]

end Anticlique
