# ZFC Set Theory in Lean
### Approach, Core Definitions, and Cantor’s Theorem

---

## 1. Approach: Shallow Embedding of ZFC

**Challenge:** Lean is built on dependent type theory, ZFC is a totally untyped theory (every object is a set).
* **Strategy:**
  * **Shallow Embedding:** Declare a single abstract type `Set` with a primitive membership relation `∈`, then axiomatize ZFC directly (Extensionality, Empty Set, Pairing, Union, Power Set, and Separation).
  * **No Mathlib:** Everything is built purely from our axioms.

* Example ZFC Axiom: The Axiom of Separation is in place in ZFC to avoid Russell's Paradox and the universal set, only lettings us carve subsets out of an existing parent set $A$ using a rule $P$:

```lean
axiom separation_yes (A : Set) (P : Set → Prop) :
  ∃ S : Set, ∀ x, x ∈ S ↔ x ∈ A ∧ P x -- x is in S iff x is in parent set A and satisfies P

noncomputable def sep (A : Set) (P : Set → Prop) : Set :=
  Classical.choose (separation_yes A P) -- Extracts that guaranteed subset S so we can write {x ∈ A | P x} as sep A P
```

---

## 2. Key Definition: Ordered Pairs & Products
We construct ordered pairs using Kuratowski's definition so equality is provable from set extensionality:
* **Kuratowski Ordered Pairs:** $`(a, b) = \{\{a\}, \{a, b\}\}`$

```lean
def singleton (a : Set) : Set :=
  pair a a -- 'pair' definition coming from the Axiom of Pairing

def opair (a b : Set) : Set :=
  pair (singleton a) (pair a b)
```

* **Key Theorem** (`opair_inj`):
  * The constructor `opair` is injective. For two ordered pairs to be equal, their first and second elements must be the same.
  ```lean
  theorem opair_inj (a b c d : Set) : opair a b = opair c d ↔ a = c ∧ b = d
  ```
  * Proving equality of the second coordinate (`opair_snd_eq`) requires handling the case where $`a = b`$. Here, our ordered pair would collapse: ```{a, b} = {a}```. With this result, we can represent functions as sets of ordered pairs.

---

## 3. Key Definition: Functions as Sets
We denote functions in Lean as an arrow: `A → B`. In ZFC, a function $`f : A \to B`$ is a subset of $`A \times B`$. This is a set of ordered pairs where every $`a \in A`$ is paired with a unique $`b \in B`$:

```lean
def func (f A B : Set) : Prop := -- f is a function from A to B if
  f ⊆ A ×ˢ B ∧ -- f is a subset of A x B, set product defined beforehand
  (∀ a ∈ A, ∃ b ∈ B, opair a b ∈ f) ∧ -- and every element in A maps to something in B, i.e., the ordered pair (a, b) is in f
  (∀ a ∈ A, ∀ b₁ ∈ B, ∀ b₂ ∈ B, opair a b₁ ∈ f → opair a b₂ ∈ f → b₁ = b₂) -- and well-defined
```

* **Two Connections Between Lean and ZFC:**
  1. **Safe Total Evaluation (`app`):** Lean functions must return a value for any input. We use classical choice with an `∅` fallback if the input is not in the domain.
     ```lean
     def app (f a : Set) : Set :=
       open Classical in
       if h : ∃ b, opair a b ∈ f then Classical.choose h else ∅
     ```
  2. **Function Builder (`makefunc`):** Turns any Lean rule `g : Set → Set` into a ZFC set of pairs. We can define functions by rules and guarantee it exists in ZFC using separation.
     ```lean
     def makefunc (A B : Set) (g : Set → Set) : Set :=
       sep (A ×ˢ B) (fun p => ∃ a ∈ A, p = opair a (g a)) -- filters A × B to keep only pairs (a, g a)
     ```
* **Injectivity, Surjectivity, Bijectivity**
```lean
def Injective (f A B : Set) : Prop :=
  func f A B ∧ ∀ a₁ ∈ A, ∀ a₂ ∈ A, app f a₁ = app f a₂ → a₁ = a₂

def Surjective (f A B : Set) : Prop :=
  func f A B ∧ ∀ b ∈ B, ∃ a ∈ A, app f a = b

def Bijective (f A B : Set) : Prop :=
  Injective f A B ∧ Surjective f A B
```
---

## 4. Goal 1: Cantor’s Theorem
**Theorem:** No surjection exists from $A$ onto its power set $\mathcal{P}(A)$.

```lean
def cantorDiag (f A : Set) : Set :=
  sep A (fun x => x ∉ app f x)

theorem cantors_theorem (A : Set) : ¬ ∃ f, Surjective f A (𝒫 A) := by
  intro ⟨f, _, honto⟩ -- Assume for the sake of contradiction that surjection f exists, extract `honto`
  have hD : cantorDiag f A ∈ 𝒫 A := cantorDiag_mem_powerset f A -- Since D = {x ∈ A | x ∉ f(x)} is a subset of A, D is in the power set 𝒫(A)
  cases honto (cantorDiag f A) hD with
  | intro a ha => -- f is onto, get a witness `a` with `ha : a ∈ A ∧ app f a = D`
    cases Classical.em (a ∈ cantorDiag f A) with -- Split into two cases using law of excluded middle, either `a ∈ D` or `a ∉ D`
    | inl haD => -- Assume `a ∈ D`
      have hnot : a ∉ app f a := by
        rw [mem_cantorDiag_iff] at haD
        exact haD.2
      rw [ha.2] at hnot
      exact hnot haD
    | inr haD => -- Assume `a ∉ D`
      apply haD
      rw [mem_cantorDiag_iff, ha.2]
      exact ⟨ha.1, haD⟩
```

* **Summary:**
  1. Use Axiom of Separation to construct the diagonal set $`D = \{ x \in A \mid x \notin f(x) \}`$.
  2. Axiom of Power Set guarantees $`D \in \mathcal{P}(A)`$ since $`D \subseteq A`$.
  3. Contradiction: Assume $`f`$ is surjective. Because $`f`$ is a function, Some $`a \in A`$ satisfies $`f(a) = D`$. Asking whether $`a \in D`$ forces a contradiction $`a \in D \iff a \notin f(a) \iff a \notin D`$, and asking whether $`a \notin D`$ also yields a contradiction by definition of $`D`$.
---

## 5. Goal 2 (WIP): Cantor–Schröder–Bernstein
**Theorem:** If we have an injection from $`A`$ to $`B`$ and an injection from $`B`$ to $`A`$, then there exists a bijection between $`A`$ and $`B`$

This is important for cardinality and transfinite sets, letting us compare the sizes of sets rigorously. We can prove that two sets have the same cardinality by showing two one-way injections rather than constructing a bijection.

* **Approach:**
  1. Define $`f^{-1}`$ and $`g^{-1}`$ as reversed Kuratowski ordered pairs restricted to each function's image.
  2. Classify elements of $`A`$ by tracing alternating $`(f^{-1} \circ g^{-1})`$ chains.
  3. Construct a bijection $h : A \leftrightarrow B$ by defining $h(x) = g^{-1}(x)$ on elements whose chains originate in $B \setminus f[A]$, and $h(x) = f(x)$ on all other elements.
