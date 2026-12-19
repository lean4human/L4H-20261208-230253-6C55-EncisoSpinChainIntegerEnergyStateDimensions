import EncisoPairInputs

open scoped BigOperators

namespace EncisoSpinChain

variable {N n : ℕ}

abbrev ActiveColor (ν : Fin n → ℕ) := {a : Fin n // ν a ≠ 0}

theorem card_activeColor (ν : Fin n → ℕ) :
    Fintype.card (ActiveColor ν) = (Finset.univ.filter (fun a => ν a ≠ 0)).card := by
  simp [Fintype.card_subtype]

def activeWord {ν : Fin n → ℕ} (t : SpinWord N n) (ht : wordContent t = ν)
    (i : Fin N) : ActiveColor ν :=
  ⟨t i, by
    rw [← ht]
    exact Finset.card_ne_zero.mpr ⟨i, by simp⟩⟩

theorem activeWord_surjective {ν : Fin n → ℕ} (t : SpinWord N n) (ht : wordContent t = ν) :
    Function.Surjective (activeWord t ht) := by
  intro a
  have ha := a.property
  rw [← congrFun ht a.val] at ha
  obtain ⟨i, hi⟩ := Finset.card_ne_zero.mp ha
  refine ⟨i, Subtype.ext ?_⟩
  exact (Finset.mem_filter.mp hi).2

theorem activeWord_comp {ν : Fin n → ℕ} (t : SpinWord N n) (ht : wordContent t = ν)
    (σ : Equiv.Perm (Fin N)) :
    activeWord (t ∘ σ) ((wordContent_permute t σ).trans ht) = activeWord t ht ∘ σ := by
  funext i
  rfl

noncomputable def restrictActive {ν : Fin n → ℕ} (g : ActiveColor ν → ℂ) (a : Fin n) : ℂ := by
  classical
  exact if h : ν a ≠ 0 then g ⟨a,h⟩ else 0

@[simp] theorem restrictActive_apply {ν : Fin n → ℕ} (g : ActiveColor ν → ℂ) (a : ActiveColor ν) :
    restrictActive g a.val = g a := by simp [restrictActive, a.property]

noncomputable def weightedContent {ν : Fin n → ℕ} (w : Fin N → ℂ) :
    (ActiveColor ν → ℂ) →ₗ[ℂ] SpinState N n := by
  classical
  exact {
    toFun := fun g t => if ht : wordContent t = ν then
      ∑ i, w i * g (activeWord t ht i) else 0
    map_add' := by
      intro g h
      funext t
      by_cases ht : wordContent t = ν
      · simp [ht, mul_add, Finset.sum_add_distrib]
      · simp [ht]
    map_smul' := by
      intro c g
      funext t
      by_cases ht : wordContent t = ν
      · simp only [dite_eq_left ht, RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      · simp [ht] }

theorem weightedContent_apply {ν : Fin n → ℕ} (w : Fin N → ℂ) (g : ActiveColor ν → ℂ)
    (t : SpinWord N n) (ht : wordContent t = ν) :
    weightedContent w g t = ∑ i, w i * g (activeWord t ht i) := by
  classical
  simp [weightedContent, ht]

theorem weightedContent_off {ν : Fin n → ℕ} (w : Fin N → ℂ) (g : ActiveColor ν → ℂ)
    (t : SpinWord N n) (ht : wordContent t ≠ ν) : weightedContent w g t = 0 := by
  classical
  simp [weightedContent, ht]

end EncisoSpinChain
