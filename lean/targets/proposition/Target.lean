import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.RealSqrt

open scoped BigOperators Matrix
open Matrix

noncomputable def BytskoConjecture3.digit {n N : ℕ} (x : Fin ((n + 1) ^ N)) (k : Fin N) : Fin (n + 1) :=
  ⟨x.val / (n + 1) ^ (N - 1 - k.val) % (n + 1), by
    exact Nat.mod_lt _ (by omega)⟩

noncomputable def BytskoConjecture3.qnum (γ t : ℝ) : ℝ := Real.sin (γ * t) / Real.sin γ

noncomputable def BytskoConjecture3.q (γ : ℝ) : ℂ := (Real.cos γ : ℂ) + Complex.I * (Real.sin γ : ℂ)

noncomputable def BytskoConjecture3.weight (n : ℕ) (i : Fin (n + 1)) : ℝ := (i.val : ℝ) - (n : ℝ) / 2

noncomputable def BytskoConjecture3.E (n : ℕ) (γ : ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  fun i j => if i.val = j.val + 1 then
    (Real.sqrt (BytskoConjecture3.qnum γ ((n - j.val : ℕ) : ℝ) * BytskoConjecture3.qnum γ ((j.val + 1 : ℕ) : ℝ)) : ℂ)
    else 0

noncomputable def BytskoConjecture3.F (n : ℕ) (γ : ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  fun i j => if j.val = i.val + 1 then
    (Real.sqrt (BytskoConjecture3.qnum γ ((j.val : ℝ)) * BytskoConjecture3.qnum γ ((n - j.val + 1 : ℕ) : ℝ)) : ℂ)
    else 0

noncomputable def BytskoConjecture3.K (n : ℕ) (γ : ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.diagonal (fun i => BytskoConjecture3.q (γ * BytskoConjecture3.weight n i))

noncomputable def BytskoConjecture3.Kinv (n : ℕ) (γ : ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.diagonal (fun i => BytskoConjecture3.q (-(γ * BytskoConjecture3.weight n i)))

/-- The tensor Casimir from Bytsko's (17), (56), and the defining equality in (57). -/
noncomputable def BytskoConjecture3.tensorCasimir (n : ℕ) (γ : ℝ) :
    Matrix (Fin (n + 1) × Fin (n + 1)) (Fin (n + 1) × Fin (n + 1)) ℂ :=
  let de := Matrix.kroneckerMap (· * ·) (BytskoConjecture3.E n γ) (BytskoConjecture3.Kinv n γ) +
    Matrix.kroneckerMap (· * ·) (BytskoConjecture3.K n γ) (BytskoConjecture3.E n γ)
  let df := Matrix.kroneckerMap (· * ·) (BytskoConjecture3.F n γ) (BytskoConjecture3.Kinv n γ) +
    Matrix.kroneckerMap (· * ·) (BytskoConjecture3.K n γ) (BytskoConjecture3.F n γ)
  let dk := Matrix.kroneckerMap (· * ·) (BytskoConjecture3.K n γ) (BytskoConjecture3.K n γ)
  let dki := Matrix.kroneckerMap (· * ·) (BytskoConjecture3.Kinv n γ) (BytskoConjecture3.Kinv n γ)
  (1 / 2 : ℂ) • (de * df + df * de) -
    ((Real.cos γ / (4 * Real.sin γ ^ 2) : ℝ) : ℂ) • ((dk - dki) * (dk - dki))

noncomputable def BytskoConjecture3.casimirValue (γ : ℝ) (l : ℕ) : ℝ := BytskoConjecture3.qnum γ (l : ℝ) * BytskoConjecture3.qnum γ ((l + 1 : ℕ) : ℝ)

noncomputable def BytskoConjecture3.orderedProduct {α : Type} [Monoid α] (f : ℕ → α) : ℕ → α
  | 0 => 1
  | k + 1 => BytskoConjecture3.orderedProduct f k * f k

/-- The spin-s projector from Bytsko's (60), with n = 2S. -/
noncomputable def BytskoConjecture3.projector (n s : ℕ) (γ : ℝ) :
    Matrix (Fin (n + 1) × Fin (n + 1)) (Fin (n + 1) × Fin (n + 1)) ℂ :=
  BytskoConjecture3.orderedProduct (fun l =>
    if l ≠ s then
      ((BytskoConjecture3.qnum γ ((s : ℝ) - l) * BytskoConjecture3.qnum γ ((s + l + 1 : ℕ) : ℝ))⁻¹ : ℂ) •
        (BytskoConjecture3.tensorCasimir n γ - (BytskoConjecture3.casimirValue γ l : ℂ) • 1)
    else 1) (n + 1)

noncomputable def BytskoConjecture3.siteOperator {R : Type} [Zero R] {n N : ℕ} (m : Fin (N - 1))
    (P : Matrix (Fin (n + 1) × Fin (n + 1)) (Fin (n + 1) × Fin (n + 1)) R) :
    Matrix (Fin ((n + 1) ^ N)) (Fin ((n + 1) ^ N)) R :=
  fun x y =>
    if (∀ k : Fin N, k ≠ ⟨m.val, by omega⟩ → k ≠ ⟨m.val + 1, by omega⟩ →
        BytskoConjecture3.digit x k = BytskoConjecture3.digit y k) then
      P (BytskoConjecture3.digit x ⟨m.val, by omega⟩, BytskoConjecture3.digit x ⟨m.val + 1, by omega⟩)
        (BytskoConjecture3.digit y ⟨m.val, by omega⟩, BytskoConjecture3.digit y ⟨m.val + 1, by omega⟩)
    else 0

/-- The open-chain Hamiltonian in Bytsko's (22). -/
noncomputable def BytskoConjecture3.hamiltonian (n s N : ℕ) (γ : ℝ) (a : Fin (N - 1) → ℝ) :
    Matrix (Fin ((n + 1) ^ N)) (Fin ((n + 1) ^ N)) ℂ :=
  ∑ m, (a m : ℂ) • BytskoConjecture3.siteOperator m (BytskoConjecture3.projector n s γ)

/-- Bytsko's Conjecture 3 on the domain of the trigonometric projector formula. -/
noncomputable def wishpool_target_prop : Prop :=
  ∀ (n s N : ℕ) (γ : ℝ),
    1 ≤ n → s ≤ n → 2 ≤ N → 0 < |γ| → n * |γ| < Real.pi →
    (∀ l : ℕ, l ≤ n → l ≠ s →
      BytskoConjecture3.qnum γ ((s : ℝ) - l) * BytskoConjecture3.qnum γ ((s + l + 1 : ℕ) : ℝ) ≠ 0) →
    ∀ (a : Fin (N - 1) → ℝ), (∀ m, 0 < a m) →
    ∀ (v : Fin ((n + 1) ^ N) → ℂ) (z : ℂ), v ≠ 0 →
      BytskoConjecture3.hamiltonian n s N γ a *ᵥ v = z • v → z.im = 0
