import Mathlib

open Equiv Finset
namespace Fibre

variable {A : Type} [AddCommGroup A] [DecidableEq A] {a : A} {p : Perm A} {M : Finset A}

def hems (a : A) (p : Perm A) (M : Finset A) (f : A → ℤ) : Prop :=
  ∀ x ∈ M, f x = f (x+a) ∧ f (p x) = f (p (x+a))

def joined (a : A) (p : Perm A) (M : Finset A) : Prop :=
  ∀ f : A → ℤ, (∀ x, x ∉ M → x-a ∉ M → f x = f (p x)) → hems a p M f →
    ∀ x y, f x = f y

def single (M : Finset A) (a : A) := ∀ x ∈ M, x+a ∉ M

private def δ (x : A) : A → ℤ := fun z => if z = x then 1 else 0

variable [Fintype A]
lemma no_break (hs : single M a) (f : A → ℤ) (h : hems a p M f)
    (x : A) (h₁ : x ∉ M) (h₂ : x-a ∉ M)
    (he : ∀ z, z ∉ M → z-a ∉ M → z ≠ x → f z = f (p z)) :
    f x = f (p x) := by
  by_contra e
  let φ := fun z => if f z = f x then (1:ℤ) else 0
  let d := fun z => φ z - φ (p z)
  have step (z) (hz : z ∈ M) : d (z+a) = d z := by
    simp only [d,φ,←(h z hz).1,←(h z hz).2]
  have eq (z : A) : d z = δ x z + (if z ∈ M then d z else 0) +
      (if z-a ∈ M then d (z-a) else 0) := by
    by_cases zz : z=x
    · subst z
      simp [δ,d,φ,h₁,h₂,Ne.symm e]
    by_cases hz : z ∈ M
    · have h' : z-a ∉ M := fun k => hs _ k (by simpa using hz)
      simp [δ,zz,hz,h']
    by_cases ha : z-a ∈ M
    · have k := step (z-a) ha
      rw [sub_add_cancel] at k
      simp [δ,zz,hz,ha,k]
    · simp [δ,zz,hz,ha,d,φ,he z hz ha zz]
  have sumD : ∑ z, d z = 0 := by
    rw [show d = _ from (rfl : d = fun z => φ z - φ (p z)), sum_sub_distrib,
      Equiv.sum_comp p φ, sub_self]
  have hh := sum_congr (s₁ := univ) rfl (fun z _ => eq z)
  have s := Equiv.sum_comp (Equiv.subRight a) (fun z => if z ∈ M then d z else 0)
  have du : ∑ z, δ x z = 1 := by simp [δ]
  rw [sum_add_distrib,sum_add_distrib,sumD,du] at hh
  change (∑ z, if z-a ∈ M then d (z-a) else 0) = _ at s
  rw [s] at hh
  omega
