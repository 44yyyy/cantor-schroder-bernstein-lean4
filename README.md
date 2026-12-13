# ZFC Set Theory in Lean 4

Final project for CSCI 1715: Formal Proof and Verification @ Brown University

GitHub Repository: https://github.com/44yyyy/cantor-schroder-bernstein-lean4

This project formalizes foundational ZFC set theory from scratch in pure Lean 4 (no external dependencies, no `Mathlib`), building up from the primitive axioms to formal proofs of Cantor's Theorem and the Cantor–Schröder–Bernstein Theorem.

---

## Main Theorems

1. Cantor's Theorem (`LeanZfc/Cantor.lean`)  
   There is no surjective function from any set $A$ onto its power set $\mathcal{P}(A)$:
   ```lean
   theorem cantors_theorem (A : Set) : ¬ ∃ f, Surjective f A (𝒫 A)
   ```

2. Cantor–Schröder–Bernstein Theorem (`LeanZfc/SchroderBernstein.lean`)  
   For sets $A$ and $B$, if there exist injections $f : A \to B$ and $g : B \to A$, then there exists a bijection $h : A \to B$:
   ```lean
   theorem cantor_schroder_bernstein {f g A B : Set}
       (hf : Injective f A B) (hg : Injective g B A) :
       ∃ h, Bijective h A B
   ```

---

## Project Structure

| File | Contents |
| :--- | :--- |
| `LeanZfc/Axioms.lean` | Primitive type for sets, membership relation, subset relation, and ZFC axioms (Extensionality, Empty Set, Pairing, Union, Power Set, Separation). |
| `LeanZfc/Basic.lean` | Set operations constructed from the axioms and their properties. |
| `LeanZfc/Pairs.lean` | Singletons, Kuratowski ordered pairs `(a, b) = {{a}, {a, b}}`, pair injectivity, and Cartesian products. |
| `LeanZfc/Functions.lean` | Functions as sets of ordered pairs, function application, function construction from rules, and definitions of injectivity, surjectivity, and bijectivity. |
| `LeanZfc/Cantor.lean` | Construction of the diagonal set and the proof of Cantor's theorem. |
| `LeanZfc/SchroderBernstein.lean` | Inverse function application, backwards chains, construction of the piecewise bijection, and the proof of Cantor-Schröder-Bernstein theorem |

---

## Modeling Choices

### 1. Pure Lean (No `mathlib`)
Starting from the roots. `Mathlib` already provides set theory and cardinality built on Lean's native dependent type theory, abstracting away the underlying set-theoretic axioms.

### 2. Axiomatic Embedding of ZFC
`Set` is declared as an abstract type with a primitive membership relation `mem : Set → Set → Prop` satisfying the ZFC axioms. The axioms (Empty Set, Pairing, Union, Power Set, Separation) are turned into set operations using `Classical.choose` and `Classical.choose_spec`.

### 3. Functions as Sets of Kuratowski Ordered Pairs
Instead of using Lean's built-in functions (`Set → Set`), every function `f : A → B` is built as a set of ordered pairs $(a, b) = \{\{a\}, \{a, b\}\}$ inside $A \times B$. This makes functions actual sets in our ZFC universe, so statements quantify over them. To make them easier to work with, `makefunc` converts a Lean rule into a ZFC function, and `app` evaluates it at a given input.

### 4. Comparing Sizes Without Cardinal Numbers
I chose to perform set size comparisons directly through injections, surjections, and bijections rather than defining cardinal numbers. Mostly because I didn't want to deal with Von Neumann ordinals.

### 5. Inductive Closure for Cantor–Schröder–Bernstein
To avoid formalizing the natural numbers ($\omega$) and recursion in ZFC, I defined the chain set `csbSet` as the intersection of all subsets of $A$ that contain $A \setminus g[B]$ and are closed under $g \circ f$. This gives us the piecewise bijection `csbFunc` using only the separation and power set axioms without needing $\mathbb{N}$ or the Axiom of Choice

### 6. Basic, Explicit Tactics
I focused on keeping the tactics in my proofs as elementary as possible to preserve the transparency and readability of logical steps.
