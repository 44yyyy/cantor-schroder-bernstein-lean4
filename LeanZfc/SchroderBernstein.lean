import LeanZfc.Functions

namespace LeanZfc

noncomputable section

/-
# Cantor–Schröder–Bernstein Theorem
-/

/-
## Inverse Application
-/

-- picks a preimage `b ∈ B` such that `g(b) = a` (`∅` if none exists)
def inv (g B a : Set) : Set :=
  open Classical in
  if h : ∃ b ∈ B, app g b = a then Classical.choose h else ∅

-- if `a` has a preimage under `g` in `B`, then `inv g B a` is in `B` and maps to `a`
theorem inv_spec {g B a : Set} (h : ∃ b ∈ B, app g b = a) :
    inv g B a ∈ B ∧ app g (inv g B a) = a := by
  open Classical in
  change (if h' : ∃ b ∈ B, app g b = a then Classical.choose h' else ∅) ∈ B ∧
    app g (if h' : ∃ b ∈ B, app g b = a then Classical.choose h' else ∅) = a
  rw [dif_pos h]
  exact Classical.choose_spec h

/-
## Inductive Closure Set (Backwards Chains)
-/

-- a subset `X ⊆ A` is closed if it contains every `a ∈ A` with no `g`-preimage and is closed under `g ∘ f`
def isClosed (f g A B X : Set) : Prop :=
  X ⊆ A ∧
  (∀ a ∈ A, (¬ ∃ b ∈ B, app g b = a) → a ∈ X) ∧
  (∀ x ∈ X, app g (app f x) ∈ X)

-- smallest closed subset of `A`: intersection of all closed subsets in `𝒫 A`
def csbSet (f g A B : Set) : Set :=
  sep A (fun a => ∀ X ∈ 𝒫 A, isClosed f g A B X → a ∈ X)

-- membership rule for `csbSet`
theorem mem_csbSet_iff (f g A B a : Set) :
    a ∈ csbSet f g A B ↔ a ∈ A ∧ ∀ X ∈ 𝒫 A, isClosed f g A B X → a ∈ X := by
  change a ∈ sep A _ ↔ _
  rw [mem_sep_iff]

-- `csbSet` is a subset of `A`
theorem csbSet_subset (f g A B : Set) : csbSet f g A B ⊆ A := by
  intro a ha
  rw [mem_csbSet_iff] at ha
  cases ha with
  | intro haA _ =>
    exact haA

-- every `a ∈ A` with no preimage under `g` belongs to `csbSet`
theorem no_preimage_mem_csbSet {f g A B a : Set}
    (ha : a ∈ A) (hnot : ¬ ∃ b ∈ B, app g b = a) : a ∈ csbSet f g A B := by
  rw [mem_csbSet_iff]
  apply And.intro ha
  intro X _ hX
  cases hX with
  | intro _ hrest =>
    cases hrest with
    | intro hbase _ =>
      exact hbase a ha hnot

-- `csbSet` is closed under `g ∘ f`
theorem csbSet_closed_step {f g A B x : Set}
    (hf : func f A B) (hg : func g B A) (hx : x ∈ csbSet f g A B) :
    app g (app f x) ∈ csbSet f g A B := by
  have hxA : x ∈ A := csbSet_subset f g A B x hx
  have hfxB : app f x ∈ B := app_mem_codomain hf hxA
  have hgfxA : app g (app f x) ∈ A := app_mem_codomain hg hfxB
  rw [mem_csbSet_iff]
  apply And.intro hgfxA
  intro X hXP hX
  rw [mem_csbSet_iff] at hx
  cases hx with
  | intro _ hall =>
    have hxX : x ∈ X := hall X hXP hX
    cases hX with
    | intro _ hrest =>
      cases hrest with
      | intro _ hstep =>
        exact hstep x hxX

-- every element of `csbSet` either has no `g`-preimage or is `g(f(x))` for some `x ∈ csbSet`
theorem mem_csbSet_cases {f g A B a : Set}
    (hf : func f A B) (hg : func g B A) (ha : a ∈ csbSet f g A B) :
    (¬ ∃ b ∈ B, app g b = a) ∨ ∃ x ∈ csbSet f g A B, app g (app f x) = a := by
  let Y := sep A (fun z => (¬ ∃ b ∈ B, app g b = z) ∨ ∃ x ∈ csbSet f g A B, app g (app f x) = z)
  have hYsub : Y ⊆ A := by
    intro z hz
    rw [mem_sep_iff] at hz
    cases hz with
    | intro hzA _ =>
      exact hzA
  have hYpow : Y ∈ 𝒫 A := by
    rw [mem_powerset_iff]
    exact hYsub
  have hYsubC : Y ⊆ csbSet f g A B := by
    intro z hz
    rw [mem_sep_iff] at hz
    cases hz with
    | intro hzA hdisj =>
      cases hdisj with
      | inl hnot =>
        exact no_preimage_mem_csbSet hzA hnot
      | inr hex =>
        cases hex with
        | intro x hx =>
          cases hx with
          | intro hxC heq =>
            rw [← heq]
            exact csbSet_closed_step hf hg hxC
  have hYclosed : isClosed f g A B Y := by
    apply And.intro hYsub
    apply And.intro
    intro z hzA hnot
    rw [mem_sep_iff]
    exact And.intro hzA (Or.inl hnot)
    intro y hyY
    have hyC : y ∈ csbSet f g A B := hYsubC y hyY
    have hyA : y ∈ A := csbSet_subset f g A B y hyC
    have hfyB : app f y ∈ B := app_mem_codomain hf hyA
    have hgfyA : app g (app f y) ∈ A := app_mem_codomain hg hfyB
    rw [mem_sep_iff]
    apply And.intro hgfyA
    apply Or.inr
    apply Exists.intro y
    exact And.intro hyC rfl
  rw [mem_csbSet_iff] at ha
  cases ha with
  | intro _ hall =>
    have haY : a ∈ Y := hall Y hYpow hYclosed
    rw [mem_sep_iff] at haY
    cases haY with
    | intro _ hdisj =>
      exact hdisj

-- any `a ∈ A` outside `csbSet` must have a preimage under `g`
theorem not_mem_csbSet_preimage {f g A B a : Set}
    (ha : a ∈ A) (hnot : a ∉ csbSet f g A B) :
    ∃ b ∈ B, app g b = a := by
  cases Classical.em (∃ b ∈ B, app g b = a) with
  | inl hpre =>
    exact hpre
  | inr hnotpre =>
    exact False.elim (hnot (no_preimage_mem_csbSet ha hnotpre))

/-
## Piecewise Bijection Construction
-/

-- `f(a)` on `csbSet`, `g⁻¹(a)` outside `csbSet`
def csbRule (f g A B a : Set) : Set :=
  open Classical in
  if a ∈ csbSet f g A B then app f a else inv g B a

def csbFunc (f g A B : Set) : Set :=
  makefunc A B (csbRule f g A B) -- build from csbRule

-- `csbRule` maps every `a ∈ A` into `B`
theorem csbRule_mem_codomain {f g A B : Set}
    (hf : func f A B) : ∀ a ∈ A, csbRule f g A B a ∈ B := by
  intro a ha
  open Classical in
  change (if a ∈ csbSet f g A B then app f a else inv g B a) ∈ B
  cases Classical.em (a ∈ csbSet f g A B) with
  | inl haC =>
    rw [if_pos haC]
    exact app_mem_codomain hf ha
  | inr haNotC =>
    rw [if_neg haNotC]
    have hpre : ∃ b ∈ B, app g b = a := not_mem_csbSet_preimage ha haNotC
    cases inv_spec hpre with
    | intro hbB _ =>
      exact hbB

-- evaluating `csbFunc` on an element of `csbSet` returns `app f a`
theorem app_csbFunc_pos {f g A B a : Set}
    (hf : func f A B) (haC : a ∈ csbSet f g A B) :
    app (csbFunc f g A B) a = app f a := by
  have haA : a ∈ A := csbSet_subset f g A B a haC
  change app (makefunc A B (csbRule f g A B)) a = app f a
  rw [app_makefunc (csbRule_mem_codomain hf) haA]
  open Classical in
  change (if a ∈ csbSet f g A B then app f a else inv g B a) = app f a
  rw [if_pos haC]

-- evaluating `csbFunc` on an element of `A` outside `csbSet` returns `inv g B a`
theorem app_csbFunc_neg {f g A B a : Set}
    (hf : func f A B) (haA : a ∈ A) (haNotC : a ∉ csbSet f g A B) :
    app (csbFunc f g A B) a = inv g B a := by
  change app (makefunc A B (csbRule f g A B)) a = inv g B a
  rw [app_makefunc (csbRule_mem_codomain hf) haA]
  open Classical in
  change (if a ∈ csbSet f g A B then app f a else inv g B a) = inv g B a
  rw [if_neg haNotC]

-- an element in `csbSet` and an element outside `csbSet` cannot have equal `csbFunc` outputs
theorem csb_mixed {f g A B a₁ a₂ : Set}
    (hf : func f A B) (hg : func g B A)
    (h1 : a₁ ∈ csbSet f g A B) (ha₂ : a₂ ∈ A) (h2 : a₂ ∉ csbSet f g A B)
    (heq : app f a₁ = inv g B a₂) : False := by
  have hpre₂ : ∃ b ∈ B, app g b = a₂ := not_mem_csbSet_preimage ha₂ h2
  cases inv_spec hpre₂ with
  | intro _ hg_inv₂ =>
    have hgfx : app g (app f a₁) = a₂ := by
      rw [heq]
      exact hg_inv₂
    have ha₂C : a₂ ∈ csbSet f g A B := by
      rw [← hgfx]
      exact csbSet_closed_step hf hg h1
    exact h2 ha₂C

-- `csbFunc` is injective
theorem csbFunc_injective {f g A B : Set}
    (hf : Injective f A B) (hg : Injective g B A) :
    Injective (csbFunc f g A B) A B := by
  cases hf with
  | intro hfunc_f hinj_f =>
    cases hg with
    | intro hfunc_g _ =>
      apply And.intro (makefunc_func (csbRule_mem_codomain hfunc_f))
      intro a₁ ha₁ a₂ ha₂ heq
      cases Classical.em (a₁ ∈ csbSet f g A B) with
      | inl h1 =>
        cases Classical.em (a₂ ∈ csbSet f g A B) with
        | inl h2 =>
          rw [app_csbFunc_pos hfunc_f h1, app_csbFunc_pos hfunc_f h2] at heq
          exact hinj_f a₁ ha₁ a₂ ha₂ heq
        | inr h2 =>
          rw [app_csbFunc_pos hfunc_f h1, app_csbFunc_neg hfunc_f ha₂ h2] at heq
          exact False.elim (csb_mixed hfunc_f hfunc_g h1 ha₂ h2 heq)
      | inr h1 =>
        cases Classical.em (a₂ ∈ csbSet f g A B) with
        | inl h2 =>
          rw [app_csbFunc_neg hfunc_f ha₁ h1, app_csbFunc_pos hfunc_f h2] at heq
          exact False.elim (csb_mixed hfunc_f hfunc_g h2 ha₁ h1 (Eq.symm heq))
        | inr h2 =>
          rw [app_csbFunc_neg hfunc_f ha₁ h1, app_csbFunc_neg hfunc_f ha₂ h2] at heq
          have hpre₁ : ∃ b ∈ B, app g b = a₁ := not_mem_csbSet_preimage ha₁ h1
          have hpre₂ : ∃ b ∈ B, app g b = a₂ := not_mem_csbSet_preimage ha₂ h2
          cases inv_spec hpre₁ with
          | intro _ hg_inv₁ =>
            cases inv_spec hpre₂ with
            | intro _ hg_inv₂ =>
              rw [← hg_inv₁, heq, hg_inv₂]

-- `csbFunc` is surjective
theorem csbFunc_surjective {f g A B : Set}
    (hf : Injective f A B) (hg : Injective g B A) :
    Surjective (csbFunc f g A B) A B := by
  cases hf with
  | intro hfunc_f _ =>
    cases hg with
    | intro hfunc_g hinj_g =>
      apply And.intro (makefunc_func (csbRule_mem_codomain hfunc_f))
      intro b hb
      have hgbA : app g b ∈ A := app_mem_codomain hfunc_g hb
      cases Classical.em (app g b ∈ csbSet f g A B) with
      | inl hgbC =>
        cases mem_csbSet_cases hfunc_f hfunc_g hgbC with
        | inl hnotpre =>
          have hpre : ∃ b' ∈ B, app g b' = app g b := by
            apply Exists.intro b
            exact And.intro hb rfl
          exact False.elim (hnotpre hpre)
        | inr hex =>
          cases hex with
          | intro x hx =>
            cases hx with
            | intro hxC hgfx =>
              have hxA : x ∈ A := csbSet_subset f g A B x hxC
              have hfxB : app f x ∈ B := app_mem_codomain hfunc_f hxA
              have hfxb : app f x = b := hinj_g (app f x) hfxB b hb hgfx
              apply Exists.intro x
              apply And.intro hxA
              rw [app_csbFunc_pos hfunc_f hxC]
              exact hfxb
      | inr hgbNotC =>
        apply Exists.intro (app g b)
        apply And.intro hgbA
        rw [app_csbFunc_neg hfunc_f hgbA hgbNotC]
        have hpre : ∃ b' ∈ B, app g b' = app g b := by
          apply Exists.intro b
          exact And.intro hb rfl
        cases inv_spec hpre with
        | intro hinvB hginv =>
          exact hinj_g (inv g B (app g b)) hinvB b hb hginv

/-
## Cantor–Schröder–Bernstein Theorem

For sets A and B, if there are injections `f : A → B` from A to B and `g : B → A` from B to A, then there exists a bijection `h : A → B` between them.
-/

theorem cantor_schroder_bernstein {f g A B : Set}
    (hf : Injective f A B) (hg : Injective g B A) :
    ∃ h, Bijective h A B := by
  apply Exists.intro (csbFunc f g A B)
  exact And.intro (csbFunc_injective hf hg) (csbFunc_surjective hf hg)

end

end LeanZfc
