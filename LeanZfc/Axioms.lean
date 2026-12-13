namespace LeanZfc

/-
# ZFC Primitives and Axioms
-/

/-
# Sets
-/

axiom Set : Type

/-
# Membership relation
-/

axiom mem : Set -> Set -> Prop
  -- mem A x means x ∈ A

instance : Membership Set Set where
  mem := mem
  -- hooking into Lean's built in ∈, ∉, ∀x ∈ A, ∃x ∈ A

/-
# Subset relation
-/

def Subset (A B : Set) : Prop :=
  ∀ x, x ∈ A → x ∈ B -- a set A is a subset of B if every element of A is also in B

infix:50 " ⊆ " => Subset -- map notation

/-
# Axioms
-/

/-
# 1. Extensionality

Two sets are equal iff they contain the exact same elements
-/

@[ext] -- have lean extensionality use our definition
axiom extensionality {A B : Set} : (∀ x, x ∈ A ↔ x ∈ B) → A = B

/-
## 2. Empty Set

There exists a set that contains no elements
-/

axiom empty_yes : ∃ E : Set, ∀ x, x ∉ E -- it exists

noncomputable def empty : Set :=
  Classical.choose empty_yes -- pick a witness and name it empty

noncomputable instance : EmptyCollection Set where
  emptyCollection := empty -- hook

@[simp]
theorem no_mem_empty (x : Set) : x ∉ (∅ : Set) :=
  Classical.choose_spec empty_yes x -- extract the property

/-
## 3. Pairing

For any two sets a and b, there exists a set {a, b} whose only elements are a and b
-/

axiom pairing_yes (a b : Set) : ∃ P : Set, ∀ x, x ∈ P ↔ x = a ∨ x = b
-- it exists

noncomputable def pair (a b : Set) : Set :=
  Classical.choose (pairing_yes a b) -- witness, call it pair

@[simp]
theorem mem_pair_iff (a b x : Set) : x ∈ pair a b ↔ x = a ∨ x = b :=
  Classical.choose_spec (pairing_yes a b) x -- membership rule for pairs

/-
## 4. Union

For any set A (a collection of sets), there exists a set ⋃ A which consists of just the elements of the elements of A.
-/

axiom union_yes (A : Set) : ∃ U : Set, ∀ x, x ∈ U ↔ ∃ Y ∈ A, x ∈ Y -- it exists

noncomputable def setunion (A : Set) : Set :=
  Classical.choose (union_yes A) -- witness

prefix:110 "⋃ " => setunion -- map notation

@[simp]
theorem mem_setunion_iff (A x : Set) : x ∈ ⋃ A ↔ ∃ Y ∈ A, x ∈ Y :=
  Classical.choose_spec (union_yes A) x -- membership rule for union

/-
## 5. Power Set

For any set A, there exists a set 𝒫 A whose elements are all subsets of A.
-/

axiom powerset_yes (A : Set) : ∃ P : Set, ∀ Y, Y ∈ P ↔ Y ⊆ A -- it exists

noncomputable def powerset (A : Set) : Set :=
  Classical.choose (powerset_yes A) -- witness

prefix:110 "𝒫 " => powerset -- map notation

@[simp]
theorem mem_powerset_iff (A Y : Set) : Y ∈ 𝒫 A ↔ Y ⊆ A :=
  Classical.choose_spec (powerset_yes A) Y -- membership rule for power set

/-
## 6. Separation

Given a set A and a property P, there exists a subset {x ∈ A | P x}
containing exactly the elements of A that satisfy P.
-/

axiom separation_yes (A : Set) (P : Set → Prop) :
  ∃ S : Set, ∀ x, x ∈ S ↔ x ∈ A ∧ P x -- it exists

noncomputable def sep (A : Set) (P : Set → Prop) : Set :=
  Classical.choose (separation_yes A P) -- witness

@[simp]
theorem mem_sep_iff (A : Set) (P : Set → Prop) (x : Set) :
  x ∈ sep A P ↔ x ∈ A ∧ P x :=
  Classical.choose_spec (separation_yes A P) x -- membership rule for separation

/-
## Check: Uniqueness of the Empty Set

Any set E with no elements must equal ∅
-/

theorem empty_unique (E : Set) (hE : ∀ x, x ∉ E) : E = ∅ := by
  apply extensionality
  intro x
  apply Iff.intro
  intro hx
  exact False.elim (hE x hx)
  intro hx
  exact False.elim (no_mem_empty x hx)

end LeanZfc
