# ZFC Set Theory in Lean 4
### Approach, Core Definitions, and Cantor’s Theorem

---

## 1. Approach: Shallow Embedding of ZFC

**Challenge:** Lean is built on dependent type theory, ZFC is a totally untyped theory (every object is a set).
* **Strategy:**
  * **Shallow Embedding:** Declare a single abstract type `Set` with a primitive membership relation `∈`, then axiomatize ZFC directly (Extensionality, Empty Set, Pairing, Union, Power Set, and Separation).
  * **No Mathlib:** Everything is built purely from our axioms.

---

## 2. Key Definition: Ordered Pairs & Products
We construct ordered pairs using Kuratowski's definition so equality is provable from set extensionality:
* **Kuratowski Ordered Pairs:** $`(a, b) = {{a}, {a, b}}`$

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
  2. **Function Builder (`makefunc`):** Turns any Lean rule `g : Set → Set` into a ZFC set of pairs. We can define functions by rules and guarantee it exists in ZFC using separation. Bye bye Russell.
     ```lean
     def makefunc (A B : Set) (g : Set → Set) : Set :=
     sep (A ×ˢ B) (fun p => ∃ a ∈ A, p = opair a (g a)) -- 
     ```

---

## 4. Goal 1: Cantor’s Theorem
**Theorem:** No surjection exists from $A$ onto its power set $\mathcal{P}(A)$.

```lean
def cantorDiag (f A : Set) : Set :=
  sep A (fun x => x ∉ app f x)

theorem cantors_theorem (A : Set) : ¬ ∃ f, Surjective f A (𝒫 A) := by
  intro hex
  rcases hex with ⟨f, hsurj⟩
  rcases hsurj with ⟨_, honto⟩
  have hD : cantorDiag f A ∈ 𝒫 A := cantorDiag_mem_powerset f A
  rcases honto (cantorDiag f A) hD with ⟨a, haA, hfa⟩
  by_cases haD : a ∈ cantorDiag f A
  have hnot : a ∉ app f a := by
    rw [mem_cantorDiag_iff] at haD
    rcases haD with ⟨_, hnot⟩
    exact hnot
  rw [hfa] at hnot
  exact hnot haD
  have hin : a ∈ cantorDiag f A := by
    rw [mem_cantorDiag_iff]
    apply And.intro haA
    rw [hfa]
    exact haD
  exact haD hin
```

* **How the Proof Works:**
  1. Use Axiom of Separation to construct the diagonal set $`D = \{ x \in A \mid x \notin f(x) \}`$.
  2. Axiom of Power Set guarantees $`D \in \mathcal{P}(A)`$ since $`D \subseteq A`$, $`D \subseteq A`$.
  3. Contradiction: Assume $`f`$ is surjective. Because $`f`$ is a function, Some $`a \in A`$ satisfies $`f(a) = D`$. Asking whether $`a \in D`$ gives $`a \in D \iff a \notin f(a) \iff a \notin D`$.
---

## 5. Goal 2 (WIP): Cantor–Schröder–Bernstein
