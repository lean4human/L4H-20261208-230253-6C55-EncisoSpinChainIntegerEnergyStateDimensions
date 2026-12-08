import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
Enciso, Finkel, González-López and Rodríguez, arXiv:0704.3046v1,
Conjecture 1 on p. 24. The three equalities refer to the constructed states.
-/

open scoped BigOperators

abbrev EncisoSpinChain.SpinWord (N n : ℕ) := Fin N → Fin n

open EncisoSpinChain

abbrev EncisoSpinChain.SpinState (N n : ℕ) := SpinWord N n → ℂ

def EncisoSpinChain.nextSite {N : ℕ} (i : Fin N) : Fin N :=
  ⟨(i.val + 1) % N, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

def EncisoSpinChain.prevSite {N : ℕ} (i : Fin N) : Fin N :=
  ⟨(i.val + N - 1) % N, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

/-- The ordered chain sites of (6) and (10). -/
def EncisoSpinChain.Sites {N : ℕ} (ξ : Fin N → ℝ) : Prop :=
  StrictMono ξ ∧ ∀ i, ξ i = (ξ i - ξ (prevSite i))⁻¹ + (ξ i - ξ (nextSite i))⁻¹

/-- Every basis word in the support has the prescribed multiplicities. -/
def EncisoSpinChain.HasContent {N n : ℕ} (ν : Fin n → ℕ) (v : SpinState N n) : Prop :=
  ∀ t, v t ≠ 0 → ∀ a, (Finset.univ.filter fun i => t i = a).card = ν a

/-- Total symmetrization of a scalar function of the first two coordinates
times a spin state. In the summand, `σ` sends old sites to new sites. -/
noncomputable def EncisoSpinChain.symmetrize {N n : ℕ} (first second : Fin N)
    (weight : Fin N → Fin N → ℂ) (v : SpinState N n) : SpinState N n := by
  classical
  exact fun t => (N.factorial : ℂ)⁻¹ *
    ∑ σ : Equiv.Perm (Fin N), weight (σ first) (σ second) * v (t ∘ σ)

/-- The test for Σ′ in (35). The cyclic edge sum of the coefficients of
`x i * x j` is obtained by keeping exactly the cyclic neighboring pairs. -/
noncomputable def EncisoSpinChain.edgeCoefficientSum {N n : ℕ} (first second : Fin N)
    (v : SpinState N n) : SpinState N n :=
  symmetrize first second
    (fun i j => if nextSite i = j ∨ nextSite j = i then 1 else 0) v

def EncisoSpinChain.Symmetric {N n : ℕ} (v : SpinState N n) : Prop :=
  ∀ (σ : Equiv.Perm (Fin N)) t, v (t ∘ σ) = v t

/-- The span of the outputs for one input content and the given input conditions. -/
noncomputable def EncisoSpinChain.stateSpan {N n : ℕ} (first second : Fin N) (ν : Fin n → ℕ)
    (admissible : SpinState N n → Prop) (weight : Fin N → Fin N → ℂ) :
    Submodule ℂ (SpinState N n) :=
  Submodule.span ℂ {w | ∃ v, HasContent ν v ∧ admissible v ∧
    w = symmetrize first second weight v}

/-- Equality in all three bounds (52) for every spin content. -/
def wishpool_target_prop : Prop :=
  ∀ (N n : ℕ) (hN : 5 ≤ N), 2 ≤ n → ∀ (ξ : Fin N → ℝ), Sites ξ →
    ∀ (ν : Fin n → ℕ), (∑ a, ν a) = N →
      let first : Fin N := ⟨0, by omega⟩
      let second : Fin N := ⟨1, by omega⟩
      let swap := Equiv.swap first second
      let p := (Finset.univ.filter fun a => ν a ≠ 0).card
      let z : Fin N → ℂ := fun i => ξ i
      let states1 := stateSpan first second ν (fun _ => True) (fun i _ => z i)
      let states2 := stateSpan first second ν
        (fun v => (∀ t, v (t ∘ swap) = v t) ∧ Symmetric (edgeCoefficientSum first second v))
        (fun i j => z i ^ 2 + (N - 1 : ℕ) * z i * z j)
      let states3 := stateSpan first second ν
        (fun v => 3 ≤ p ∧ ∀ t, v (t ∘ swap) = -v t)
        (fun i j => z i * z j * (z i - z j) + 2 * z i)
      Module.finrank ℂ states1 = p - 1 ∧
      Module.finrank ℂ states2 = p - 1 ∧
      Module.finrank ℂ states3 = (p - 1).choose 2
