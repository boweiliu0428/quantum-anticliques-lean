module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# A 2-anticlique theorem: quaternion facts (stage A)

Formalisation of the quaternionic second-order argument showing that any `m` Hermitian `n × n`
matrices with `n ≥ m + 2` have a common rank-2 projection on which all of them compress to
scalars. This file: the quaternion subspace `ℍ ⊂ M₂(ℂ)` and the averaging identity (Lemma 2).
See `Anticlique/PLAN.md`.
-/

@[expose] public section

open Matrix Complex

namespace Anticlique

/-- `h` has the quaternion form `[[α, β], [-β̄, ᾱ]]`. -/
def IsQuat (h : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  h 1 1 = star (h 0 0) ∧ h 1 0 = - star (h 0 1)

/-- The four quaternion units `1, iσ₁, iσ₂, iσ₃`. -/
noncomputable def qu : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![1, 0; 0, 1], !![0, I; I, 0], !![0, 1; -1, 0], !![I, 0; 0, -I]]

theorem star_I' : (star I : ℂ) = -I := by
  rw [show (star I : ℂ) = (starRingEnd ℂ) I from rfl, Complex.conj_I]

/-- **Lemma 2.** `Σ_u u K u† = 2 tr(K) I` over the four quaternion units. -/
theorem qu_average (K : Matrix (Fin 2) (Fin 2) ℂ) :
    ∑ a, qu a * K * (qu a)ᴴ = (2 * K.trace) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qu, Fin.sum_univ_four, Matrix.sum_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, Matrix.trace_fin_two] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring_nf

theorem isQuat_qu (a : Fin 4) : IsQuat (qu a) := by
  fin_cases a <;> simp [IsQuat, qu, star_I']

theorem IsQuat.mul {h g : Matrix (Fin 2) (Fin 2) ℂ} (hh : IsQuat h) (hg : IsQuat g) :
    IsQuat (h * g) := by
  obtain ⟨h1, h2⟩ := hh
  obtain ⟨g1, g2⟩ := hg
  refine ⟨?_, ?_⟩ <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, h1, h2, g1, g2, star_add, star_mul', star_neg,
      star_star] <;> ring

theorem IsQuat.conjTranspose {h : Matrix (Fin 2) (Fin 2) ℂ} (hh : IsQuat h) : IsQuat hᴴ := by
  obtain ⟨h1, h2⟩ := hh
  refine ⟨?_, ?_⟩ <;> simp [Matrix.conjTranspose_apply, h1, h2]

/-- `i K` is a quaternion for traceless Hermitian `K`. -/
theorem isQuat_I_smul {K : Matrix (Fin 2) (Fin 2) ℂ} (hK : Kᴴ = K) (ht : K.trace = 0) :
    IsQuat (I • K) := by
  have e00 : star (K 0 0) = K 0 0 := by
    have := congrFun (congrFun hK 0) 0; simpa [Matrix.conjTranspose_apply] using this
  have e10 : star (K 0 1) = K 1 0 := by
    have := congrFun (congrFun hK 1) 0; simpa [Matrix.conjTranspose_apply] using this
  have e11 : K 1 1 = - K 0 0 := by
    rw [Matrix.trace_fin_two] at ht; linear_combination ht
  refine ⟨?_, ?_⟩
  · rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, star_mul', star_I', e11, e00]
    ring
  · rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, star_mul', star_I', e10]
    ring

/-- A quaternion times its adjoint is a real scalar. -/
theorem IsQuat.conjTranspose_mul_self {h : Matrix (Fin 2) (Fin 2) ℂ} (hh : IsQuat h) :
    hᴴ * h = (star (h 0 0) * h 0 0 + star (h 0 1) * h 0 1) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  obtain ⟨h1, h2⟩ := hh
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, h1, h2] <;> ring

end Anticlique
