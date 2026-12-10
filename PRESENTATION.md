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
* **Kuratowski Ordered Pairs:** ```(a, b) = {{a}, {a, b}}```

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
  * Proving the second coordinate (`opair_snd_eq`) matches requires handling the case where $a = b$. Our ordered pair would collapse to ```{a, b} = {a}```. With this result, we can represent functions as sets of ordered pairs.

---
