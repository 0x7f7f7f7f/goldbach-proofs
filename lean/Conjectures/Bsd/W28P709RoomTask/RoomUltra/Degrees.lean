import Conjectures.Bsd.W28P709RoomTask.RoomUltra.Pass

/- SPDX-License-Identifier: Apache-2.0
Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2.
-/

noncomputable section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness
open Conjectures.Bsd.RadcomC09C10
open Conjectures.Bsd.RadcomC06Faithful (Monster)
open Filter Topology
open scoped Classical


namespace Conjectures.Bsd.RadcomC09C10
open Deg Set

variable {ι : Type*} {L : ι → Type*} {X : Type*} {l : Filter ι}
  {rep : (∀ i, L i) → X → Prop} {d : ∀ i, Deg (L i) ℝ} {D : Deg X ℝ}
  {xs : ∀ i, L i} {x : X}

section Ultra
variable {u : Ultrafilter ι}
variable {M : ι → Type*} {Y : Type*}
  {rep' : (∀ i, M i) → Y → Prop}
  {d' : ∀ i, Deg (M i) ℝ} {E : Deg Y ℝ}
  {ys : ∀ i, M i} {y : Y}

/-- The sum of two degree terms dominates any limit of lower bounds at
representatives. In case of equality both representatives recover.
Useful for supermodularity, separation in biproducts, etc. -/
lemma DegRelax.lower_two (h : DegRelax u rep d D) (h' : DegRelax u rep' d' E)
    (hx : rep xs x) (hy : rep' ys y)
    (ev : ∀ᶠ i in u, (d i).Reg (xs i)) (ev' : ∀ᶠ i in u, (d' i).Reg (ys i))
    {f : ι → ℝ} {s : ℝ} (lim : Tendsto f u (𝓝 s))
    (le : ∀ᶠ i in u, f i ≤ (d i).deg (xs i) + (d' i).deg (ys i)) :
    D.Reg x ∧ E.Reg y ∧ s ≤ D.deg x + E.deg y ∧
    (D.deg x + E.deg y ≤ s → DegRecover u rep d D xs x ∧ DegRecover u rep' d' E ys y) := by
  obtain ⟨C, hc⟩ := h'.bdd
  obtain ⟨t, -, ht⟩ := h.finite_limit ev (lim.sub_const C) (by
    filter_upwards [le, hc, ev'] with i hle hb hr
    exact sub_le_iff_le_add.mpr (hle.trans (add_le_add le_rfl (hb hr))))
  obtain ⟨t', hst, ht'⟩ := h'.finite_limit ev' (lim.sub ht) (by
    filter_upwards [le] with i hle
    exact sub_le_iff_le_add'.mpr hle)
  have hs := sub_le_iff_le_add'.mp hst
  obtain ⟨hxD, htx⟩ := h.lower hx ev ht
  obtain ⟨hyE, hty⟩ := h'.lower hy ev' ht'
  refine ⟨hxD, hyE, hs.trans (add_le_add htx hty), fun he => ?_⟩
  have e : t = D.deg x := htx.eq_of_not_lt fun hl =>
    (he.trans hs).not_gt (add_lt_add_of_lt_of_le hl hty)
  have e' : t' = E.deg y := hty.eq_of_not_lt fun hl =>
    (he.trans hs).not_gt (add_lt_add_of_le_of_lt htx hl)
  rw [e] at ht
  rw [e'] at ht'
  exact ⟨⟨hx, hxD, ev, ht⟩, ⟨hy, hyE, ev', ht'⟩⟩

end Ultra

section Lattice

variable [∀ i, Lattice (L i)] [Lattice X]

structure RepLat (rep : (∀ i, L i) → X → Prop) : Prop where
  sup {xs ys x y} : rep xs x → rep ys y → rep (xs ⊔ ys) (x ⊔ y)
  inf {xs ys x y} : rep xs x → rep ys y → rep (xs ⊓ ys) (x ⊓ y)

variable [∀ i, Bot (L i)] {u : Ultrafilter ι}

variable (h : DegRelax u rep d D) (hl : RepLat rep)
  (hlaw : ∀ᶠ i in u, (d i).Law)
include h hl hlaw

lemma DegRelax.supermod {ys : ∀ i, L i} {y : X}
    (hx : DegRecover u rep d D xs x) (hy : DegRecover u rep d D ys y) :
    D.Reg (x ⊓ y) ∧ D.Reg (x ⊔ y) ∧ D.deg x + D.deg y ≤ D.deg (x ⊓ y) + D.deg (x ⊔ y) ∧
    (D.deg (x ⊓ y) + D.deg (x ⊔ y) ≤ D.deg x + D.deg y →
      DegRecover u rep d D (xs ⊓ ys) (x ⊓ y) ∧ DegRecover u rep d D (xs ⊔ ys) (x ⊔ y)) := by
  have hev := hlaw.and (hx.ev.and hy.ev)
  exact h.lower_two h (hl.inf hx.rep hy.rep) (hl.sup hx.rep hy.rep)
    (hev.mono fun _ hi => hi.1.inf hi.2.1 hi.2.2)
    (hev.mono fun _ hi => hi.1.sup hi.2.1 hi.2.2)
    (hx.lim.add hy.lim)
    (hev.mono fun _ hi => hi.1.supermod hi.2.1 hi.2.2)

lemma DegRelax.supermod' {y : X} (hx : D.Reg x) (hy : D.Reg y) :
    D.Reg (x ⊓ y) ∧ D.Reg (x ⊔ y) ∧ D.deg x + D.deg y ≤ D.deg (x ⊓ y) + D.deg (x ⊔ y) := by
  obtain ⟨_, hx'⟩ := h.upper hx
  obtain ⟨_, hy'⟩ := h.upper hy
  obtain ⟨hr, hs, hd, -⟩ := h.supermod hl hlaw hx' hy'
  exact ⟨hr, hs, hd⟩

lemma DegRelax.law [Bot X] (hb : DegRecover u rep d D ⊥ ⊥) : D.Law where
  bot := hb.reg
  deg_bot := tendsto_nhds_unique hb.lim (tendsto_const_nhds.congr'
    (hlaw.mono fun _ hi => hi.deg_bot.symm))
  sup hx hy := (h.supermod' hl hlaw hx hy).2.1
  inf hx hy := (h.supermod' hl hlaw hx hy).1
  supermod hx hy := (h.supermod' hl hlaw hx hy).2.2

lemma DegRelax.recover_inf_sup {ys : ∀ i, L i} {y : X}
    (hx : DegRecover u rep d D xs x) (hy : DegRecover u rep d D ys y) (le : x ≤ y) :
    DegRecover u rep d D (xs ⊓ ys) x ∧ DegRecover u rep d D (xs ⊔ ys) y := by
  have hh := (h.supermod hl hlaw hx hy).2.2.2
  rw [inf_of_le_left le, sup_of_le_right le] at hh
  exact hh le_rfl

lemma DegRelax.recover_between {al bs : ∀ i, L i} {a b : X}
    (ha : DegRecover u rep d D al a) (hb : DegRecover u rep d D bs b)
    (hx : D.Reg x) (lo : a ≤ x) (hi : x ≤ b) :
    ∃ xs, DegRecover u rep d D xs x ∧ ∀ i, al i ≤ bs i → xs i ∈ Icc (al i) (bs i) := by
  obtain ⟨xs, hx'⟩ := h.upper hx
  have h₁ := (h.recover_inf_sup hl hlaw ha hx' lo).2
  have h₂ := (h.recover_inf_sup hl hlaw h₁ hb hi).1
  exact ⟨_, h₂, fun i le => ⟨le_inf le_sup_left le, inf_le_right⟩⟩

end Lattice


end Conjectures.Bsd.RadcomC09C10
end