import LeanZfc.Axioms

namespace LeanZfc

noncomputable section

/-
# Basic Set Operations
-/

/-
## Subset Properties
-/

-- reflexivity of `⊆`
theorem subset_refl (A : Set) : A ⊆ A := by
  intro x hx
  exact hx

-- transitivity of `⊆`
theorem subset_trans {A B C : Set} (hAB : A ⊆ B) (hBC : B ⊆ C) : A ⊆ C := by
  intro x hx
  exact hBC x (hAB x hx)

-- antisymmetry of `⊆`
theorem subset_antisymm {A B : Set} (hAB : A ⊆ B) (hBA : B ⊆ A) : A = B := by
  apply extensionality
  intro x
  apply Iff.intro
  exact hAB x
  exact hBA x

-- empty set is a subset of every set
theorem empty_subset (A : Set) : ∅ ⊆ A := by
  intro x hx
  exact False.elim (no_mem_empty x hx)

/-
## Binary Union (A ∪ B)
-/

def union (A B : Set) : Set :=
  ⋃ (pair A B) -- construct with pairing and union axiom

instance : Union Set where
  union := union

-- membership rule for binary union: `x ∈ A ∪ B` iff `x ∈ A` or `x ∈ B`
@[simp]
theorem mem_union_iff (A B x : Set) : x ∈ A ∪ B ↔ x ∈ A ∨ x ∈ B := by
  apply Iff.intro
  intro hx
  change x ∈ ⋃ (pair A B) at hx
  rw [mem_setunion_iff] at hx
  cases hx with
  | intro Y h =>
    cases h with
    | intro hY hxY =>
      rw [mem_pair_iff] at hY
      cases hY with
      | inl hYA =>
        rw [hYA] at hxY
        exact Or.inl hxY
      | inr hYB =>
        rw [hYB] at hxY
        exact Or.inr hxY
  intro hx
  change x ∈ ⋃ (pair A B)
  rw [mem_setunion_iff]
  cases hx with
  | inl hxA =>
    apply Exists.intro A
    apply And.intro
    rw [mem_pair_iff]
    exact Or.inl rfl
    exact hxA
  | inr hxB =>
    apply Exists.intro B
    apply And.intro
    rw [mem_pair_iff]
    exact Or.inr rfl
    exact hxB

-- commutativity of Union
theorem union_comm (A B : Set) : A ∪ B = B ∪ A := by
  apply extensionality
  intro x
  rw [mem_union_iff, mem_union_iff]
  apply Iff.intro
  intro h
  cases h with
  | inl hxA => exact Or.inr hxA
  | inr hxB => exact Or.inl hxB
  intro h
  cases h with
  | inl hxB => exact Or.inr hxB
  | inr hxA => exact Or.inl hxA

-- `A` is a subset of `A ∪ B`.
theorem subset_union_left (A B : Set) : A ⊆ A ∪ B := by
  intro x hx
  rw [mem_union_iff]
  exact Or.inl hx

-- `B` is a subset of `A ∪ B`.
theorem subset_union_right (A B : Set) : B ⊆ A ∪ B := by
  intro x hx
  rw [mem_union_iff]
  exact Or.inr hx

/-
## Binary Intersection (A ∩ B)
-/

def inter (A B : Set) : Set :=
  sep A (fun x => x ∈ B) -- construct using separation

instance : Inter Set where
  inter := inter

-- membership rule for binary intersection: `x ∈ A ∩ B` iff `x ∈ A` and `x ∈ B`
@[simp]
theorem mem_inter_iff (A B x : Set) : x ∈ A ∩ B ↔ x ∈ A ∧ x ∈ B :=
  mem_sep_iff A (fun z => z ∈ B) x

-- commutativity of intersection
theorem inter_comm (A B : Set) : A ∩ B = B ∩ A := by
  apply extensionality
  intro x
  rw [mem_inter_iff, mem_inter_iff]
  apply Iff.intro
  intro h
  cases h with
  | intro hxA hxB => exact And.intro hxB hxA
  intro h
  cases h with
  | intro hxB hxA => exact And.intro hxA hxB

-- `A ∩ B` is a subset of `A`
theorem inter_subset_left (A B : Set) : A ∩ B ⊆ A := by
  intro x hx
  rw [mem_inter_iff] at hx
  cases hx with
  | intro hxA _ => exact hxA

-- `A ∩ B` is a subset of `B`
theorem inter_subset_right (A B : Set) : A ∩ B ⊆ B := by
  intro x hx
  rw [mem_inter_iff] at hx
  cases hx with
  | intro _ hxB => exact hxB

/-
## Set Difference (A \ B)
-/

def sdiff (A B : Set) : Set :=
  sep A (fun x => x ∉ B) -- construct using separation

instance : SDiff Set where
  sdiff := sdiff

-- membership rule for set difference: `x ∈ A \ B` iff `x ∈ A` and `x ∉ B`
@[simp]
theorem mem_sdiff_iff (A B x : Set) : x ∈ A \ B ↔ x ∈ A ∧ x ∉ B :=
  mem_sep_iff A (fun z => z ∉ B) x

-- `A \ B` is a subset of `A`
theorem sdiff_subset (A B : Set) : A \ B ⊆ A := by
  intro x hx
  rw [mem_sdiff_iff] at hx
  cases hx with
  | intro hxA _ => exact hxA

-- `A \ B` and `B` are disjoint
theorem sdiff_inter_empty (A B : Set) : (A \ B) ∩ B = ∅ := by
  apply extensionality
  intro x
  apply Iff.intro
  intro hx
  rw [mem_inter_iff, mem_sdiff_iff] at hx
  cases hx with
  | intro hdiff hxB =>
    cases hdiff with
    | intro _ hnotB =>
      exact False.elim (hnotB hxB)
  intro hx
  exact False.elim (no_mem_empty x hx)

-- if `B ⊆ A`, then `B` and `A \ B` partition `A`
theorem union_sdiff_of_subset {A B : Set} (h : B ⊆ A) : B ∪ (A \ B) = A := by
  apply extensionality
  intro x
  apply Iff.intro
  intro hx
  rw [mem_union_iff] at hx
  cases hx with
  | inl hxB =>
    exact h x hxB
  | inr hxDiff =>
    rw [mem_sdiff_iff] at hxDiff
    cases hxDiff with
    | intro hxA _ => exact hxA
  intro hxA
  rw [mem_union_iff]
  cases Classical.em (x ∈ B) with
  | inl hxB =>
    exact Or.inl hxB
  | inr hxnotB =>
    apply Or.inr
    rw [mem_sdiff_iff]
    exact And.intro hxA hxnotB

end

end LeanZfc
