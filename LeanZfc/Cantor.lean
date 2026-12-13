import LeanZfc.Functions

namespace LeanZfc

noncomputable section

/-
# Cantor's Theorem
-/

/-
## Diagonal Set Construction
-/

-- diagonal set `D = {x ∈ A | x ∉ f(x)}` carved out of `A` using separation
def cantorDiag (f A : Set) : Set :=
  sep A (fun x => x ∉ app f x)

-- diagonal set is a subset of `A`
theorem cantorDiag_subset (f A : Set) : cantorDiag f A ⊆ A := by
  intro x hx
  change x ∈ sep A _ at hx
  rw [mem_sep_iff] at hx
  cases hx with
  | intro hxA _ =>
    exact hxA

-- since `cantorDiag f A ⊆ A`, it is an element of the power set `𝒫 A`
theorem cantorDiag_mem_powerset (f A : Set) : cantorDiag f A ∈ 𝒫 A := by
  rw [mem_powerset_iff]
  exact cantorDiag_subset f A

-- membership rule for the diagonal set: `x ∈ cantorDiag f A` iff `x ∈ A` and `x ∉ app f x`
theorem mem_cantorDiag_iff (f A x : Set) : x ∈ cantorDiag f A ↔ x ∈ A ∧ x ∉ app f x := by
  change x ∈ sep A _ ↔ _
  rw [mem_sep_iff]

/-
## Cantor's Theorem (No Surjection from A onto 𝒫 A)
-/

theorem cantors_theorem (A : Set) : ¬ ∃ f, Surjective f A (𝒫 A) := by
  intro h
  cases h with
  | intro f hf =>
    cases hf with
    | intro _ honto =>
      have hD : cantorDiag f A ∈ 𝒫 A := cantorDiag_mem_powerset f A
      cases honto (cantorDiag f A) hD with
      | intro a ha =>
        cases ha with
        | intro haA hfa =>
          cases Classical.em (a ∈ cantorDiag f A) with
          | inl haD =>
            have hnot : a ∉ app f a := by
              rw [mem_cantorDiag_iff] at haD
              cases haD with
              | intro _ h =>
                exact h
            rw [hfa] at hnot
            exact hnot haD
          | inr haD =>
            apply haD
            rw [mem_cantorDiag_iff, hfa]
            exact And.intro haA haD

end

end LeanZfc
