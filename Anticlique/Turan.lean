module

public import Mathlib
public import Anticlique.Main

/-!
# Stage E: operator systems, quantum 2-anticliques and `T↓(n,1) = n`

This file turns the matrix theorem `exists_scalar_rank_two_compression` into the statements
of the paper:

* `exists_real_scalar_rank_two_projection`: Hermitian `A₁, …, Aₘ` with `m + 2 ≤ n` have a
  rank-two orthogonal projection `P` and real `λⱼ` with `P Aⱼ P = λⱼ P` (equivalently, the joint
  rank-two numerical range is nonempty).
* `exists_anticlique`: every operator system `V ⊆ Mₙ(ℂ)` with `dim V ≤ n - 1` has a quantum
  2-anticlique.
* `not_anticlique_diagSys`, `finrank_diagSys`: the diagonal operator system `Dₙ` has dimension
  `n` and no quantum 2-anticlique (sharpness).
* `lowerTuran_eq`: Weaver's lower quantum Turán number satisfies `T↓(n,1) = n` for every `n`.
-/

@[expose] public section

open Matrix Complex
open scoped ComplexOrder

namespace Anticlique

/-! ### Definitions -/

/-- `P` is an orthogonal projection of rank `k`. -/
def IsRankProj {n : ℕ} (k : ℕ) (P : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  Pᴴ = P ∧ P * P = P ∧ P.rank = k

/-- An operator system in `Mₙ(ℂ)`: a complex subspace containing `1` and closed under `ᴴ`. -/
structure IsOperatorSystem {n : ℕ} (V : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)) : Prop where
  one_mem : (1 : Matrix (Fin n) (Fin n) ℂ) ∈ V
  conjTranspose_mem : ∀ X ∈ V, Xᴴ ∈ V

/-- A quantum 2-anticlique of `V`: a rank-two orthogonal projection `P` with `P V P ⊆ ℂ · P`. -/
def IsAnticlique2 {n : ℕ} (V : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ))
    (P : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  IsRankProj 2 P ∧ ∀ X ∈ V, ∃ c : ℂ, P * X * P = c • P

/-- The set of dimensions of operator systems in `Mₙ(ℂ)` with no quantum 2-anticlique. -/
def noAnticliqueDims (n : ℕ) : Set ℕ :=
  {d | ∃ V : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ), IsOperatorSystem V ∧
    Module.finrank ℂ V = d ∧ ∀ P, ¬ IsAnticlique2 V P}

/-- Weaver's lower quantum Turán number `T↓(n,1)`: the least dimension of an operator system in
`Mₙ(ℂ)` with no quantum 2-anticlique. -/
noncomputable def lowerTuran (n : ℕ) : ℕ :=
  sInf (noAnticliqueDims n)

/-! ### Frames give rank-two projections -/

theorem isRankProj_frame {n : ℕ} {Q : Matrix (Fin n) (Fin 2) ℂ} (hQ : Qᴴ * Q = 1) :
    IsRankProj 2 (Q * Qᴴ) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc Qᴴ, hQ, Matrix.one_mul]
  · apply le_antisymm
    · calc (Q * Qᴴ).rank ≤ Q.rank := Matrix.rank_mul_le_left _ _
        _ ≤ 2 := by simpa using Matrix.rank_le_width Q
    · have h1 : Qᴴ * (Q * Qᴴ) * Q = 1 := by
        rw [← Matrix.mul_assoc, hQ, Matrix.one_mul, hQ]
      calc 2 = (1 : Matrix (Fin 2) (Fin 2) ℂ).rank := by simp [Matrix.rank_one]
        _ = (Qᴴ * (Q * Qᴴ) * Q).rank := by rw [h1]
        _ ≤ (Qᴴ * (Q * Qᴴ)).rank := Matrix.rank_mul_le_left _ _
        _ ≤ (Q * Qᴴ).rank := Matrix.rank_mul_le_right _ _

theorem frame_compress {n : ℕ} {Q : Matrix (Fin n) (Fin 2) ℂ} {X : Matrix (Fin n) (Fin n) ℂ}
    {c : ℂ} (h : Qᴴ * X * Q = c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) :
    (Q * Qᴴ) * X * (Q * Qᴴ) = c • (Q * Qᴴ) := by
  calc (Q * Qᴴ) * X * (Q * Qᴴ) = Q * (Qᴴ * X * Q) * Qᴴ := by simp only [Matrix.mul_assoc]
    _ = c • (Q * Qᴴ) := by rw [h, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]

/-- The scalar of a Hermitian compression is real. -/
theorem scalar_real {n : ℕ} {Q : Matrix (Fin n) (Fin 2) ℂ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : Aᴴ = A) {c : ℂ} (h : Qᴴ * A * Q = c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) :
    c = ((c.re : ℝ) : ℂ) := by
  have hH : (Qᴴ * A * Q)ᴴ = Qᴴ * A * Q := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hA, Matrix.mul_assoc]
  rw [h, Matrix.conjTranspose_smul, Matrix.conjTranspose_one] at hH
  have h00 : star c = c := by
    have := congrFun (congrFun hH 0) 0
    simpa [Matrix.smul_apply] using this
  apply Complex.ext
  · simp
  · have him := congrArg Complex.im h00
    simp at him ⊢
    linarith

/-- **The paper's theorem.** Hermitian `A₁, …, Aₘ` with `m + 2 ≤ n` have a rank-two orthogonal
projection `P` and real numbers `λⱼ` with `P Aⱼ P = λⱼ P` for every `j`. Equivalently, the joint
rank-two numerical range `Λ₂(A₁, …, Aₘ)` is nonempty. -/
theorem exists_real_scalar_rank_two_projection {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℂ)
    (hA : ∀ j, (A j)ᴴ = A j) (hnm : m + 2 ≤ n) :
    ∃ (P : Matrix (Fin n) (Fin n) ℂ) (c : Fin m → ℝ),
      IsRankProj 2 P ∧ ∀ j, P * A j * P = ((c j : ℝ) : ℂ) • P := by
  obtain ⟨Q, hQ, hc⟩ := exists_scalar_rank_two_compression A hA hnm
  choose c hc using hc
  refine ⟨Q * Qᴴ, fun j => (c j).re, isRankProj_frame hQ, fun j => ?_⟩
  rw [← scalar_real (hA j) (hc j)]
  exact frame_compress (hc j)

/-! ### Matrices with scalar compression form a subspace -/

/-- Matrices whose compression by `Q` is a scalar. -/
def scalarSub {n : ℕ} (Q : Matrix (Fin n) (Fin 2) ℂ) :
    Submodule ℂ (Matrix (Fin n) (Fin n) ℂ) where
  carrier := {Y | ∃ c : ℂ, Qᴴ * Y * Q = c • (1 : Matrix (Fin 2) (Fin 2) ℂ)}
  add_mem' := by
    intro X Y hX hY
    simp only [Set.mem_ofPred_eq] at hX hY ⊢
    obtain ⟨a, ha⟩ := hX
    obtain ⟨b, hb⟩ := hY
    exact ⟨a + b, by rw [Matrix.mul_add, Matrix.add_mul, ha, hb, add_smul]⟩
  zero_mem' := by
    simp only [Set.mem_ofPred_eq]
    exact ⟨0, by simp⟩
  smul_mem' := by
    intro c X hX
    simp only [Set.mem_ofPred_eq] at hX ⊢
    obtain ⟨a, ha⟩ := hX
    exact ⟨c * a, by rw [Matrix.mul_smul, Matrix.smul_mul, ha, smul_smul]⟩

theorem mem_scalarSub {n : ℕ} {Q : Matrix (Fin n) (Fin 2) ℂ} {Y : Matrix (Fin n) (Fin n) ℂ} :
    Y ∈ scalarSub Q ↔ ∃ c : ℂ, Qᴴ * Y * Q = c • (1 : Matrix (Fin 2) (Fin 2) ℂ) := Iff.rfl

/-! ### A Hermitian spanning family of the traceless part -/

/-- The traceless part of `V`. -/
def tracelessPart {n : ℕ} (V : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)) :
    Submodule ℂ (Matrix (Fin n) (Fin n) ℂ) :=
  V ⊓ LinearMap.ker (Matrix.traceLinearMap (Fin n) ℂ ℂ)

theorem mem_tracelessPart {n : ℕ} {V : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)}
    {X : Matrix (Fin n) (Fin n) ℂ} : X ∈ tracelessPart V ↔ X ∈ V ∧ X.trace = 0 := by
  simp [tracelessPart, Submodule.mem_inf, LinearMap.mem_ker]

/-- The Hermitian elements of the traceless part span it. -/
theorem span_herm_eq {n : ℕ} {V : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)}
    (hV : IsOperatorSystem V) :
    Submodule.span ℂ {X | X ∈ tracelessPart V ∧ Xᴴ = X} = tracelessPart V := by
  apply le_antisymm
  · rw [Submodule.span_le]
    intro X hX
    exact hX.1
  · intro X hX
    obtain ⟨hXV, hXt⟩ := mem_tracelessPart.mp hX
    have hXs : Xᴴ ∈ tracelessPart V := by
      refine mem_tracelessPart.mpr ⟨hV.conjTranspose_mem X hXV, ?_⟩
      rw [Matrix.trace_conjTranspose, hXt, star_zero]
    have h1 : (1 / 2 : ℂ) • (X + Xᴴ) ∈ {X | X ∈ tracelessPart V ∧ Xᴴ = X} := by
      refine ⟨Submodule.smul_mem _ _ (Submodule.add_mem _ hX hXs), ?_⟩
      ext i j
      simp [Matrix.conjTranspose_apply]
      ring
    have h2 : (-I / 2 : ℂ) • (X - Xᴴ) ∈ {X | X ∈ tracelessPart V ∧ Xᴴ = X} := by
      refine ⟨Submodule.smul_mem _ _ (Submodule.sub_mem _ hX hXs), ?_⟩
      ext i j
      simp [Matrix.conjTranspose_apply]
      ring
    have hI : I * (-I / 2) = (1 / 2 : ℂ) := by
      linear_combination (-1 / 2 : ℂ) * Complex.I_sq
    have e : X = (1 / 2 : ℂ) • (X + Xᴴ) + I • ((-I / 2 : ℂ) • (X - Xᴴ)) := by
      rw [smul_smul, hI, ← smul_add,
        show X + Xᴴ + (X - Xᴴ) = (2 : ℂ) • X by rw [two_smul]; abel, smul_smul]
      norm_num
    rw [e]
    exact Submodule.add_mem _ (Submodule.subset_span h1)
      (Submodule.smul_mem _ _ (Submodule.subset_span h2))

/-- An operator system has Hermitian `A₁, …, Aₘ` spanning its traceless part, with
`m = dim (traceless part)`. -/
theorem exists_herm_family {n : ℕ} {V : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)}
    (hV : IsOperatorSystem V) :
    ∃ (m : ℕ) (A : Fin m → Matrix (Fin n) (Fin n) ℂ), (∀ j, (A j)ᴴ = A j) ∧
      m = Module.finrank ℂ (tracelessPart V) ∧
      Submodule.span ℂ (Set.range A) = tracelessPart V := by
  obtain ⟨b, hbS, hspan, hli⟩ :=
    exists_linearIndependent ℂ {X : Matrix (Fin n) (Fin n) ℂ | X ∈ tracelessPart V ∧ Xᴴ = X}
  have : Finite b := hli.finite
  letI : Fintype b := Fintype.ofFinite b
  let e : Fin (Fintype.card b) ≃ b := (Fintype.equivFin b).symm
  have hr : Set.range (Subtype.val ∘ e) = b := by
    ext x
    constructor
    · rintro ⟨j, rfl⟩
      exact (e j).2
    · intro hx
      exact ⟨e.symm ⟨x, hx⟩, by simp⟩
  have hspanb : Submodule.span ℂ b = tracelessPart V := by
    rw [hspan, span_herm_eq hV]
  refine ⟨Fintype.card b, Subtype.val ∘ e, ?_, ?_, ?_⟩
  · intro j
    exact (hbS (e j).2).2
  · have h := finrank_span_eq_card hli
    rw [Subtype.range_coe, hspanb] at h
    exact h.symm
  · rw [hr, hspanb]

/-! ### Every operator system of dimension at most `n - 1` has a 2-anticlique -/

/-- **Lower bound.** Every operator system `V ⊆ Mₙ(ℂ)` with `dim V ≤ n - 1` has a quantum
2-anticlique. -/
theorem exists_anticlique {n : ℕ} {V : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)}
    (hV : IsOperatorSystem V) (hd : Module.finrank ℂ V + 1 ≤ n) :
    ∃ P, IsAnticlique2 V P := by
  obtain ⟨m, A, hA, hm, hspan⟩ := exists_herm_family hV
  have hn : 0 < n := by omega
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have htr1 : (1 : Matrix (Fin n) (Fin n) ℂ).trace ≠ 0 := by
    rw [Matrix.trace_one, Fintype.card_fin]
    exact hn'
  have hlt : tracelessPart V < V := by
    refine lt_of_le_of_ne inf_le_left ?_
    intro h
    have h1 : (1 : Matrix (Fin n) (Fin n) ℂ) ∈ tracelessPart V := by
      rw [h]
      exact hV.one_mem
    exact htr1 (mem_tracelessPart.mp h1).2
  have hfin := Submodule.finrank_lt_finrank_of_lt hlt
  have hnm : m + 2 ≤ n := by omega
  obtain ⟨Q, hQ, hc⟩ := exists_scalar_rank_two_compression A hA hnm
  have hsub : V ≤ scalarSub Q := by
    intro X hX
    have hsplit : X = (X.trace / n) • (1 : Matrix (Fin n) (Fin n) ℂ)
        + (X - (X.trace / n) • (1 : Matrix (Fin n) (Fin n) ℂ)) := by abel
    rw [hsplit]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) ?_
    · exact mem_scalarSub.mpr ⟨1, by simp [hQ]⟩
    · have hY : X - (X.trace / n) • (1 : Matrix (Fin n) (Fin n) ℂ) ∈ tracelessPart V := by
        refine mem_tracelessPart.mpr ⟨V.sub_mem hX (V.smul_mem _ hV.one_mem), ?_⟩
        rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul,
          div_mul_cancel₀ _ hn', sub_self]
      rw [← hspan] at hY
      refine (Submodule.span_le.mpr ?_) hY
      rintro _ ⟨j, rfl⟩
      exact mem_scalarSub.mpr (hc j)
  refine ⟨Q * Qᴴ, isRankProj_frame hQ, ?_⟩
  intro X hX
  obtain ⟨c, hc'⟩ := mem_scalarSub.mp (hsub hX)
  exact ⟨c, frame_compress hc'⟩

/-! ### Sharpness: the diagonal operator system -/

/-- The diagonal operator system `Dₙ ⊆ Mₙ(ℂ)`. -/
noncomputable def diagSys (n : ℕ) : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ) :=
  LinearMap.range (Matrix.diagonalLinearMap (Fin n) ℂ ℂ)

theorem mem_diagSys {n : ℕ} {X : Matrix (Fin n) (Fin n) ℂ} :
    X ∈ diagSys n ↔ ∃ d, Matrix.diagonal d = X := by
  simp [diagSys, LinearMap.mem_range]

theorem isOperatorSystem_diagSys (n : ℕ) : IsOperatorSystem (diagSys n) where
  one_mem := mem_diagSys.mpr ⟨1, Matrix.diagonal_one⟩
  conjTranspose_mem := by
    intro X hX
    obtain ⟨d, rfl⟩ := mem_diagSys.mp hX
    exact mem_diagSys.mpr ⟨star d, (Matrix.diagonal_conjTranspose d).symm⟩

theorem finrank_diagSys (n : ℕ) : Module.finrank ℂ (diagSys n) = n := by
  rw [diagSys, LinearMap.finrank_range_of_inj]
  · simp
  · intro a b h
    exact Matrix.diagonal_injective (by simpa using h)

/-- The standard basis column `eᵢ`. -/
def ecol {n : ℕ} (i : Fin n) : Matrix (Fin n) (Fin 1) ℂ := fun k _ => if k = i then 1 else 0

theorem ecol_mul_mem {n : ℕ} (i : Fin n) : ecol i * (ecol i)ᴴ ∈ diagSys n := by
  refine mem_diagSys.mpr ⟨Pi.single i 1, ?_⟩
  ext k l
  simp only [Matrix.diagonal_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, ecol,
    Fin.sum_univ_one, Pi.single_apply]
  by_cases hk : k = i <;> by_cases hl : l = i <;> by_cases hkl : k = l <;> simp_all

theorem rank_ecol_mul_le {n : ℕ} (i : Fin n) : (ecol i * (ecol i)ᴴ).rank ≤ 1 := by
  calc (ecol i * (ecol i)ᴴ).rank ≤ (ecol i).rank := Matrix.rank_mul_le_left _ _
    _ ≤ 1 := by simpa using Matrix.rank_le_width (ecol i)

/-- **Sharpness.** `Dₙ` has no quantum 2-anticlique. -/
theorem not_anticlique_diagSys {n : ℕ} (P : Matrix (Fin n) (Fin n) ℂ) :
    ¬ IsAnticlique2 (diagSys n) P := by
  rintro ⟨⟨hPh, -, hrank⟩, hP⟩
  have hzero : ∀ i : Fin n, P * ecol i = (0 : Matrix (Fin n) (Fin 1) ℂ) := by
    intro i
    obtain ⟨c, hc⟩ := hP _ (ecol_mul_mem i)
    have hc0 : c = 0 := by
      by_contra hc0
      have hPe : P = c⁻¹ • (P * (ecol i * (ecol i)ᴴ) * P) := by
        rw [hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
      have hle : P.rank ≤ 1 := by
        calc P.rank = (c⁻¹ • (P * (ecol i * (ecol i)ᴴ) * P)).rank := by rw [← hPe]
          _ = ((c⁻¹ • (1 : Matrix (Fin n) (Fin n) ℂ)) * (P * (ecol i * (ecol i)ᴴ) * P)).rank := by
              rw [Matrix.smul_mul, Matrix.one_mul]
          _ ≤ (P * (ecol i * (ecol i)ᴴ) * P).rank := Matrix.rank_mul_le_right _ _
          _ ≤ (P * (ecol i * (ecol i)ᴴ)).rank := Matrix.rank_mul_le_left _ _
          _ ≤ (ecol i * (ecol i)ᴴ).rank := Matrix.rank_mul_le_right _ _
          _ ≤ 1 := rank_ecol_mul_le i
      omega
    rw [hc0, zero_smul] at hc
    have h2 : (P * ecol i) * (P * ecol i)ᴴ = 0 := by
      calc (P * ecol i) * (P * ecol i)ᴴ = P * (ecol i * (ecol i)ᴴ) * P := by
            rw [Matrix.conjTranspose_mul, hPh]
            simp only [Matrix.mul_assoc]
        _ = 0 := hc
    exact Matrix.self_mul_conjTranspose_eq_zero.mp h2
  have hP0 : P = 0 := by
    ext k i
    have := congrFun (congrFun (hzero i) k) 0
    simpa [Matrix.mul_apply, ecol] using this
  rw [hP0, Matrix.rank_zero] at hrank
  omega

/-! ### `T↓(n,1) = n` -/

/-- **Weaver's conjecture for `k = 1`.** The lower quantum Turán number is `T↓(n,1) = n`. -/
theorem lowerTuran_eq (n : ℕ) : lowerTuran n = n := by
  have hmem : n ∈ noAnticliqueDims n :=
    ⟨diagSys n, isOperatorSystem_diagSys n, finrank_diagSys n, not_anticlique_diagSys⟩
  unfold lowerTuran
  apply le_antisymm (Nat.sInf_le hmem)
  apply le_csInf ⟨n, hmem⟩
  rintro d ⟨V, hV, rfl, hno⟩
  by_contra hlt
  obtain ⟨P, hP⟩ := exists_anticlique hV (by omega)
  exact hno P hP

end Anticlique
