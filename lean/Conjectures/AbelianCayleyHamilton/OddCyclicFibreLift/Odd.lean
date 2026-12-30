import Conjectures.AbelianCayleyHamilton.OddCyclicFibreLift.Stitch

open Equiv Finset
namespace Fibre
variable {A Q : Type} [AddCommGroup A] [DecidableEq A] {a : A}
    {p : Perm A} {M : Finset A} {π : A → Q} {q : Q}

private def unitAt (x z : A) : ℤ := if z = x then 1 else 0

private lemma defect (nz : a ≠ 0) (hj : joined a p M) (x : A) (hx : ¬ joined a p (insert x M)) :
    ∃ f : A → ℤ, hems a p M f ∧
      ∀ z, z ∉ M → z-a ∉ M →
       f z - f (p z) = unitAt x z + unitAt (x+a) z := by
  unfold joined at hx
  push Not at hx
  obtain ⟨f,hk,he,y,z,hf⟩ := hx
  have ha := he x (mem_insert_self ..)
  have hb : hems a p M f := fun w hw => he w (mem_insert_of_mem hw)
  have bad : f x ≠ f (p x) := by
    intro ex
    refine hf (hj f ?_ hb y z)
    intro w h₁ h₂
    by_cases e : w=x
    · rwa [e]
    by_cases t : w-a=x
    · rw [sub_eq_iff_eq_add.mp t,←ha.1,←ha.2,ex]
    exact hk w (by simp [e,h₁]) (by simp [t,h₂])
  have n : x+a ≠ x := fun e => nz (add_left_cancel (e.trans (add_zero _).symm))
  let F := fun w => if f w = f x then (1:ℤ) else 0
  refine ⟨F,?_,?_⟩
  · intro w hw
    simp only [F,(hb w hw).1,(hb w hw).2,and_self]
  intro w h₁ h₂
  by_cases e : w=x
  · subst w
    simp [unitAt,F,Ne.symm n,Ne.symm bad]
  by_cases t : w=x+a
  · subst w
    simp [unitAt,F,n,←ha.1,←ha.2,Ne.symm bad]
  have hv : w-a ≠ x := mt sub_eq_iff_eq_add.mp t
  simp [unitAt,F,e,t,hk w (by simp [e,h₁]) (by simp [hv,h₂])]

private lemma weave (nz : a ≠ 0) (hp : ∀ x, π (x+a) = π x) (hj : joined a p M)
    (hbad : ∀ x, π x = q → ¬ joined a p (insert x M))
    (x : A) (hx : π x = q) (n : ℕ) :
    ∃ f : A → ℤ, hems a p M f ∧ ∀ z, z ∉ M → z-a ∉ M →
      f z - f (p z) = unitAt x z - (-1:ℤ)^n * unitAt (x+n • a) z := by
  induction n generalizing x with
  | zero =>
    exact ⟨fun _ => 0,fun _ _ => ⟨rfl,rfl⟩, by simp⟩
  | succ n ih =>
    obtain ⟨f,hf,ef⟩ := defect nz hj x (hbad x hx)
    obtain ⟨g,hg,eg⟩ := ih (x+a) ((hp x).trans hx)
    refine ⟨fun w => f w - g w,?_,?_⟩
    · intro w hw
      simp only [(hf w hw).1,(hf w hw).2,(hg w hw).1,(hg w hw).2,and_self]
    intro w h₁ h₂
    rw [show x+(n+1) • a = x+a+n • a by rw [succ_nsmul]; abel, pow_succ]
    linear_combination ef w h₁ h₂ - eg w h₁ h₂

theorem spare [Fintype A] {m : ℕ} (nz : a ≠ 0) (odd : Odd m) (per : m • a = 0)
    (hp : ∀ x, π (x+a) = π x) (hs : single M a) (hj : joined a p M)
    (hq : ∃ x, π x = q) (hm : ∀ z ∈ M, π z ≠ q) :
    ∃ x, π x = q ∧ joined a p (insert x M) := by
  by_contra! bad
  obtain ⟨x,hx⟩ := hq
  obtain ⟨f,hf,ef⟩ := weave nz hp hj bad x hx m
  simp only [per,add_zero,odd.neg_one_pow,neg_mul,one_mul,sub_neg_eq_add] at ef
  have h₁ : x ∉ M := fun h => hm x h hx
  have h₂ : x-a ∉ M := fun h => hm _ h (by rw [←hp,sub_add_cancel,hx])
  have hc := no_break hs f hf x h₁ h₂ fun z s t u => by
    apply sub_eq_zero.mp
    simpa [unitAt,u] using ef z s t
  have := ef x h₁ h₂
  simp [unitAt,hc] at this
