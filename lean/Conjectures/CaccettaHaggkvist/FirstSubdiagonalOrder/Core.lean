import Mathlib

namespace FirstSubdiagonalOrderPort

open Finset
open scoped BigOperators Classical

structure Digraph (V : Type*) where
  /-- Directed adjacency relation (`adj u v` means `u → v`). -/
  adj : V → V → Prop
  /-- No self-loops. -/
  loopless : ∀ v : V, ¬ adj v v

namespace Digraph

def op {V : Type*} (D : Digraph V) : Digraph V where
  adj u v := D.adj v u
  loopless v := D.loopless v

def induce {V : Type*} (D : Digraph V) (W : Finset V) : Digraph {v : V // v ∈ W} where
  adj u v := D.adj u.1 v.1
  loopless v := D.loopless v.1

section CovFin
variable {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)

noncomputable def inN (X : Finset V) : Finset V :=
  Finset.univ.filter fun u => ∃ x ∈ X, D.adj u x

noncomputable def outN (X : Finset V) : Finset V :=
  Finset.univ.filter fun u => ∃ x ∈ X, D.adj x u

def SinkFree : Prop :=
  ∀ v : V, ∃ u : V, D.adj v u

lemma mem_inN {X : Finset V} {u : V} : u ∈ D.inN X ↔ ∃ x ∈ X, D.adj u x := by
  simp [inN]

omit [DecidableEq V] in

lemma mem_outN {X : Finset V} {u : V} : u ∈ D.outN X ↔ ∃ x ∈ X, D.adj x u := by
  simp [outN]

end CovFin
end Digraph

section GR1
variable {V : Type*}

def Subdigraph (G H : Digraph V) : Prop :=
  ∀ u v : V, G.adj u v → H.adj u v

end GR1

section GR2
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def closedOut (G : Digraph V) (X : Finset V) : Finset V :=
  X ∪ G.outN X

noncomputable def outBoundary (G : Digraph V) (X : Finset V) : Finset V :=
  closedOut G X \ X

lemma mem_closedOut {G : Digraph V} {X : Finset V} {y : V} :
    y ∈ closedOut G X ↔ y ∈ X ∨ ∃ x ∈ X, G.adj x y := by
  simp [closedOut, Digraph.mem_outN]

lemma mem_outBoundary {G : Digraph V} {X : Finset V} {y : V} :
    y ∈ outBoundary G X ↔ y ∉ X ∧ ∃ x ∈ X, G.adj x y := by
  simp only [outBoundary, Finset.mem_sdiff, mem_closedOut]
  tauto

end GR2

section GR3
variable {V : Type*}

def ReachIn (G : Digraph V) : ℕ → V → V → Prop
  | 0, u, v => u = v
  | k + 1, u, v => ∃ w : V, G.adj u w ∧ ReachIn G k w v

def ReachLe (G : Digraph V) (k : ℕ) (u v : V) : Prop :=
  ∃ m ≤ k, ReachIn G m u v

def HasCycleOfLen (G : Digraph V) (m : ℕ) : Prop :=
  ∃ v : V, ReachIn G m v v

def QFree (G : Digraph V) (q : ℕ) : Prop :=
  ∀ m : ℕ, 1 ≤ m → m ≤ q → ¬ HasCycleOfLen G m

lemma reachIn_trans {G : Digraph V} {k₁ k₂ : ℕ} {u v w : V}
    (h1 : ReachIn G k₁ u v) (h2 : ReachIn G k₂ v w) :
    ReachIn G (k₁ + k₂) u w := by
  induction k₁ generalizing u with
  | zero =>
    subst h1
    simpa using h2
  | succ k ih =>
    rcases h1 with ⟨z, huz, hzv⟩
    rw [Nat.succ_add]
    exact ⟨z, huz, ih hzv⟩

lemma reachIn_mono {G H : Digraph V} (hsub : Subdigraph G H) {k : ℕ} {u v : V}
    (h : ReachIn G k u v) : ReachIn H k u v := by
  induction k generalizing u with
  | zero => exact h
  | succ k ih =>
    rcases h with ⟨w, huw, hwv⟩
    exact ⟨w, hsub u w huw, ih hwv⟩

lemma reachLe_refl (G : Digraph V) (k : ℕ) (v : V) : ReachLe G k v v :=
  ⟨0, Nat.zero_le k, rfl⟩

lemma reachLe_of_adj {G : Digraph V} {k : ℕ} (hk : 1 ≤ k) {u v : V} (h : G.adj u v) :
    ReachLe G k u v :=
  ⟨1, hk, ⟨v, h, rfl⟩⟩

lemma reachLe_mono {G H : Digraph V} (hsub : Subdigraph G H) {k : ℕ} {u v : V}
    (h : ReachLe G k u v) : ReachLe H k u v := by
  rcases h with ⟨m, hm, hwalk⟩
  exact ⟨m, hm, reachIn_mono hsub hwalk⟩

lemma reachLe_one_iff {G : Digraph V} {u v : V} :
    ReachLe G 1 u v ↔ u = v ∨ G.adj u v := by
  constructor
  · rintro ⟨m, hm, hwalk⟩
    cases m with
    | zero => exact Or.inl hwalk
    | succ m' =>
      have hm0 : m' = 0 := by omega
      subst hm0
      rcases hwalk with ⟨w, huw, hwv⟩
      exact Or.inr (hwv ▸ huw)
  · rintro (rfl | huv)
    · exact reachLe_refl G 1 u
    · exact reachLe_of_adj (le_refl 1) huv

lemma qFree_mono {G H : Digraph V} (hsub : Subdigraph G H) {q : ℕ} (hH : QFree H q) :
    QFree G q := by
  intro m hm1 hmq ⟨v, hcyc⟩
  exact hH m hm1 hmq ⟨v, reachIn_mono hsub hcyc⟩

end GR3

section GR4
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def reachBall (G : Digraph V) (k : ℕ) (X : Finset V) : Finset V :=
  Finset.univ.filter fun y => ∃ x ∈ X, ReachLe G k x y

omit [DecidableEq V] in

lemma mem_reachBall {G : Digraph V} {k : ℕ} {X : Finset V} {y : V} :
    y ∈ reachBall G k X ↔ ∃ x ∈ X, ReachLe G k x y := by
  simp [reachBall]

omit [DecidableEq V] in

lemma reachBall_mono (G : Digraph V) (k : ℕ) {X Y : Finset V} (h : X ⊆ Y) :
    reachBall G k X ⊆ reachBall G k Y := by
  intro y hy
  rcases mem_reachBall.1 hy with ⟨x, hx, hr⟩
  exact mem_reachBall.2 ⟨x, h hx, hr⟩

lemma qFree_induce {G : Digraph V} {q : ℕ} (hG : QFree G q) (S : Finset V) :
    QFree (G.induce S) q := by
  have hlift : ∀ k : ℕ, ∀ u v : {x : V // x ∈ S}, ReachIn (G.induce S) k u v → ReachIn G k u.1 v.1 := by
    intro k
    induction k with
    | zero => intro u v h; exact congrArg Subtype.val h
    | succ k ih => rintro u v ⟨w, huw, hwv⟩; exact ⟨w.1, huw, ih w v hwv⟩
  intro m hm1 hmq ⟨v, hcyc⟩
  exact hG m hm1 hmq ⟨v.1, hlift m v v hcyc⟩

end GR4

section GR5
variable {V : Type*}

def ReachInOn (G : Digraph V) (S : Finset V) : ℕ → V → V → Prop
  | 0, u, v => u ∈ S ∧ u = v
  | k + 1, u, v => u ∈ S ∧ ∃ w : V, G.adj u w ∧ ReachInOn G S k w v

end GR5

section LG1
variable {V : Type*} (G : Digraph V)

abbrev HasDirWalk (u v : V) (k : ℕ) : Prop := ReachIn G k u v

noncomputable def dirDist (u v : V) : ℕ∞ :=
  if h : ∃ k : ℕ, HasDirWalk G u v k then (Nat.find h : ℕ∞) else ⊤

lemma hasDirWalk_succ_iff (u v : V) (k : ℕ) :
    HasDirWalk G u v (k + 1) ↔ ∃ w, G.adj u w ∧ HasDirWalk G w v k := Iff.rfl

lemma hasDirWalk_one_iff (u v : V) : HasDirWalk G u v 1 ↔ G.adj u v := by
  constructor
  · rintro ⟨w, huw, hwv⟩
    change w = v at hwv
    exact hwv ▸ huw
  · intro huv
    exact ⟨v, huv, rfl⟩

lemma hasDirWalk_trans {k₁ k₂ : ℕ} {u v w : V}
    (h₁ : HasDirWalk G u v k₁) (h₂ : HasDirWalk G v w k₂) :
    HasDirWalk G u w (k₁ + k₂) :=
  reachIn_trans h₁ h₂

lemma hasDirWalk_snoc {k : ℕ} {u v w : V}
    (h₁ : HasDirWalk G u v k) (h₂ : G.adj v w) :
    HasDirWalk G u w (k + 1) :=
  hasDirWalk_trans G h₁ ((hasDirWalk_one_iff G v w).2 h₂)

lemma hasDirWalk_succ_iff_snoc (u v : V) (k : ℕ) :
    HasDirWalk G u v (k + 1) ↔ ∃ w, HasDirWalk G u w k ∧ G.adj w v := by
  induction k generalizing u with
  | zero =>
    constructor
    · intro h
      exact ⟨u, rfl, (hasDirWalk_one_iff G u v).1 h⟩
    · rintro ⟨w, huw, hwv⟩
      change u = w at huw
      exact (hasDirWalk_one_iff G u v).2 (huw ▸ hwv)
  | succ k ih =>
    constructor
    · rintro ⟨x, hux, hxv⟩
      rcases (ih x).1 hxv with ⟨w, hxw, hwv⟩
      exact ⟨w, ⟨x, hux, hxw⟩, hwv⟩
    · rintro ⟨w, ⟨x, hux, hxw⟩, hwv⟩
      exact ⟨x, hux, (ih x).2 ⟨w, hxw, hwv⟩⟩

lemma hasDirWalk_op_iff (u v : V) (k : ℕ) :
    HasDirWalk G.op u v k ↔ HasDirWalk G v u k := by
  induction k generalizing u v with
  | zero =>
    exact eq_comm
  | succ k ih =>
    rw [hasDirWalk_succ_iff, hasDirWalk_succ_iff_snoc]
    constructor
    · rintro ⟨w, huw, hwv⟩
      exact ⟨w, (ih w v).1 hwv, huw⟩
    · rintro ⟨w, hvw, hwu⟩
      exact ⟨w, hwu, (ih w v).2 hvw⟩

lemma hasCycleOfLen_op_iff (m : ℕ) :
    HasCycleOfLen G.op m ↔ HasCycleOfLen G m := by
  unfold HasCycleOfLen
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨v, (hasDirWalk_op_iff G v v m).1 hv⟩
  · rintro ⟨v, hv⟩
    exact ⟨v, (hasDirWalk_op_iff G v v m).2 hv⟩

lemma qFree_op_iff (q : ℕ) : QFree G.op q ↔ QFree G q := by
  unfold QFree
  constructor <;> intro h m hm hmq hcyc
  · exact h m hm hmq ((hasCycleOfLen_op_iff G m).2 hcyc)
  · exact h m hm hmq ((hasCycleOfLen_op_iff G m).1 hcyc)

lemma dirDist_le_of_hasDirWalk {u v : V} {k : ℕ} (h : HasDirWalk G u v k) :
    dirDist G u v ≤ (k : ℕ∞) := by
  unfold dirDist
  have hex : ∃ n : ℕ, HasDirWalk G u v n := ⟨k, h⟩
  rw [dite_eq_left hex]
  exact_mod_cast Nat.find_min' hex h

lemma dirDist_le_coe_iff {u v : V} {k : ℕ} :
    dirDist G u v ≤ (k : ℕ∞) ↔ ReachLe G k u v := by
  constructor
  · intro h
    unfold dirDist at h
    by_cases hex : ∃ n : ℕ, HasDirWalk G u v n
    · rw [dite_eq_left hex] at h
      have hle : Nat.find hex ≤ k := by exact_mod_cast h
      exact ⟨Nat.find hex, hle, Nat.find_spec hex⟩
    · rw [dite_eq_right hex] at h
      exact absurd h (by simp)
  · rintro ⟨m, hmk, hm⟩
    exact le_trans (dirDist_le_of_hasDirWalk G hm) (by exact_mod_cast hmk)

lemma dirDist_eq_coe_iff {u v : V} {k : ℕ} :
    dirDist G u v = (k : ℕ∞) ↔
      HasDirWalk G u v k ∧ ∀ m < k, ¬ HasDirWalk G u v m := by
  unfold dirDist
  constructor
  · intro h
    by_cases hex : ∃ n : ℕ, HasDirWalk G u v n
    · rw [dite_eq_left hex] at h
      have hEq : Nat.find hex = k := by exact_mod_cast h
      refine ⟨hEq ▸ Nat.find_spec hex, ?_⟩
      intro m hm
      exact Nat.find_min hex (hEq.symm ▸ hm)
    · rw [dite_eq_right hex] at h
      exact absurd h (by simp)
  · rintro ⟨hk, hmin⟩
    have hex : ∃ n : ℕ, HasDirWalk G u v n := ⟨k, hk⟩
    rw [dite_eq_left hex]
    have hEq : Nat.find hex = k := by
      apply le_antisymm
      · exact Nat.find_min' hex hk
      · by_contra hlt
        push Not at hlt
        exact hmin (Nat.find hex) hlt (Nat.find_spec hex)
    exact congrArg (Nat.cast : ℕ → ℕ∞) hEq

lemma dirDist_self (u : V) : dirDist G u u = 0 := by
  rw [show (0 : ℕ∞) = ((0 : ℕ) : ℕ∞) from rfl, dirDist_eq_coe_iff]
  exact ⟨rfl, fun m hm => absurd hm (Nat.not_lt_zero m)⟩

lemma dirDist_eq_zero_iff (u v : V) : dirDist G u v = 0 ↔ u = v := by
  rw [show (0 : ℕ∞) = ((0 : ℕ) : ℕ∞) from rfl, dirDist_eq_coe_iff]
  constructor
  · rintro ⟨h, _⟩
    exact h
  · intro h
    exact ⟨h, fun m hm => absurd hm (Nat.not_lt_zero m)⟩

end LG1

section LG2
variable {V : Type*} [Fintype V] (G : Digraph V)

noncomputable def outBall (u : V) (m : ℕ) : Finset V :=
  Finset.univ.filter (fun v => dirDist G u v ≤ (m : ℕ∞))

noncomputable def inBall (u : V) (m : ℕ) : Finset V :=
  Finset.univ.filter (fun v => dirDist G v u ≤ (m : ℕ∞))

noncomputable def outDeg (v : V) : ℕ := (G.outN {v}).card

def wSet (w : V → ℝ) (S : Finset V) : ℝ := ∑ v ∈ S, w v

noncomputable def wOutDeg (w : V → ℝ) (v : V) : ℝ := wSet w (G.outN {v})

def totalWeight (w : V → ℝ) : ℝ := wSet w Finset.univ

lemma mem_outBall {u v : V} {m : ℕ} :
    v ∈ outBall G u m ↔ dirDist G u v ≤ (m : ℕ∞) := by
  simp [outBall]

lemma mem_inBall {u v : V} {m : ℕ} :
    v ∈ inBall G u m ↔ dirDist G v u ≤ (m : ℕ∞) := by
  simp [inBall]

lemma outBall_zero (u : V) : outBall G u 0 = {u} := by
  ext v
  rw [mem_outBall, Finset.mem_singleton, Nat.cast_zero, le_zero_iff]
  simpa [eq_comm] using dirDist_eq_zero_iff G u v

lemma self_mem_outBall (u : V) (m : ℕ) : u ∈ outBall G u m := by
  rw [mem_outBall, dirDist_self]
  exact zero_le

lemma self_mem_inBall (u : V) (m : ℕ) : u ∈ inBall G u m := by
  rw [mem_inBall, dirDist_self]
  exact zero_le

theorem outBall_inter_inBall_eq_singleton {q a b : ℕ} (hQ : QFree G q) (hab : a + b ≤ q)
    (u : V) :
    outBall G u a ∩ inBall G u b = {u} := by
  ext v
  simp only [Finset.mem_inter, mem_outBall, mem_inBall, Finset.mem_singleton]
  constructor
  · rintro ⟨huv, hvu⟩
    by_contra hne
    cases hd1 : dirDist G u v with
    | top =>
      rw [hd1] at huv
      simp at huv
    | coe d1 =>
      cases hd2 : dirDist G v u with
      | top =>
        rw [hd2] at hvu
        simp at hvu
      | coe d2 =>
        rw [hd1] at huv
        rw [hd2] at hvu
        have hd1a : d1 ≤ a := by exact_mod_cast huv
        have hd2b : d2 ≤ b := by exact_mod_cast hvu
        have hpos : 1 ≤ d1 + d2 := by
          by_contra h0
          have hd10 : d1 = 0 := by omega
          subst hd10
          exact hne ((dirDist_eq_zero_iff G u v).1 hd1).symm
        have hw1 : HasDirWalk G u v d1 := ((dirDist_eq_coe_iff G).1 hd1).1
        have hw2 : HasDirWalk G v u d2 := ((dirDist_eq_coe_iff G).1 hd2).1
        exact hQ (d1 + d2) hpos (by omega) ⟨u, hasDirWalk_trans G hw1 hw2⟩
  · rintro rfl
    exact ⟨by rw [dirDist_self]; exact zero_le, by rw [dirDist_self]; exact zero_le⟩

lemma disjoint_outBall_sdiff_inBall_sdiff {q a b : ℕ} (hQ : QFree G q) (hab : a + b ≤ q)
    (u : V) :
    Disjoint (outBall G u a \ {u}) (inBall G u b \ {u}) := by
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  rw [Finset.mem_sdiff, Finset.mem_singleton] at hv1 hv2
  have hmem : v ∈ outBall G u a ∩ inBall G u b := Finset.mem_inter.2 ⟨hv1.1, hv2.1⟩
  rw [outBall_inter_inBall_eq_singleton G hQ hab u, Finset.mem_singleton] at hmem
  exact hv1.2 hmem

theorem weighted_outBall_inBall_duality (w : V → ℝ) (k : ℕ) :
    ∑ u : V, w u * wSet w (outBall G u k) = ∑ v : V, w v * wSet w (inBall G v k) := by
  unfold wSet outBall inBall
  simp_rw [Finset.mul_sum, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
  by_cases h : dirDist G u v ≤ (k : ℕ∞) <;> simp [h, mul_comm]

theorem weighted_punctured_outBall_inBall_duality (w : V → ℝ) (k : ℕ) :
    ∑ u : V, w u * wSet w (outBall G u k \ {u}) =
      ∑ v : V, w v * wSet w (inBall G v k \ {v}) := by
  have h1 : ∀ u : V, wSet w (outBall G u k \ {u}) = wSet w (outBall G u k) - w u := by
    intro u
    unfold wSet
    have hu : u ∈ outBall G u k := self_mem_outBall G u k
    rw [Finset.sum_sdiff_eq_sub (Finset.singleton_subset_iff.2 hu), Finset.sum_singleton]
  have h2 : ∀ v : V, wSet w (inBall G v k \ {v}) = wSet w (inBall G v k) - w v := by
    intro v
    unfold wSet
    have hv : v ∈ inBall G v k := self_mem_inBall G v k
    rw [Finset.sum_sdiff_eq_sub (Finset.singleton_subset_iff.2 hv), Finset.sum_singleton]
  simp_rw [h1, h2, mul_sub, Finset.sum_sub_distrib, weighted_outBall_inBall_duality]

end LG2

section LG3
variable {V : Type*} [Fintype V]

theorem exists_cycle_le_card_of_sinkFree [Nonempty V] (G : Digraph V) (hSF : G.SinkFree) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ Fintype.card V ∧ HasCycleOfLen G m := by
  let v₀ : V := Classical.arbitrary V
  let step : V → V := fun v => Classical.choose (hSF v)
  have hstep : ∀ v : V, G.adj v (step v) := fun v => Classical.choose_spec (hSF v)
  let seq : ℕ → V := fun k => step^[k] v₀
  have hwalk : ∀ a d : ℕ, HasDirWalk G (seq a) (seq (a + d)) d := by
    intro a d
    induction d generalizing a with
    | zero =>
      simp [seq, HasDirWalk, ReachIn]
    | succ d ih =>
      have hadj : G.adj (seq a) (seq (a + 1)) := by
        simpa [seq, Function.iterate_succ_apply'] using hstep (seq a)
      have hrest : HasDirWalk G (seq (a + 1)) (seq (a + (d + 1))) d := by
        simpa [show a + 1 + d = a + (d + 1) by omega] using ih (a + 1)
      exact ⟨seq (a + 1), hadj, hrest⟩
  have hlt : Fintype.card V < Fintype.card (Fin (Fintype.card V + 1)) := by
    simp
  rcases Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (Fintype.card V + 1) => seq i.val) hlt
    with ⟨i, j, hij, heq⟩
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt' | hgt'
  · refine ⟨j.val - i.val, by omega, by omega, seq i.val, ?_⟩
    have hw := hwalk i.val (j.val - i.val)
    have hadd : i.val + (j.val - i.val) = j.val := by omega
    rw [hadd, ← heq] at hw
    exact hw
  · refine ⟨i.val - j.val, by omega, by omega, seq j.val, ?_⟩
    have hw := hwalk j.val (i.val - j.val)
    have hadd : j.val + (i.val - j.val) = i.val := by omega
    rw [hadd, heq] at hw
    exact hw

theorem qFree_lt_card_of_sinkFree [Nonempty V] (G : Digraph V) (hSF : G.SinkFree)
    {q : ℕ} (hQ : QFree G q) : q < Fintype.card V := by
  by_contra hge
  push Not at hge
  rcases exists_cycle_le_card_of_sinkFree G hSF with ⟨m, hm1, hmle, hcyc⟩
  exact hQ m hm1 (le_trans hmle hge) hcyc

lemma wSet_nonneg {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (S : Finset V) : 0 ≤ wSet w S :=
  Finset.sum_nonneg fun v _ => hw v

omit [Fintype V] in

lemma wSet_mono {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) {S T : Finset V} (hST : S ⊆ T) :
    wSet w S ≤ wSet w T :=
  Finset.sum_le_sum_of_subset_of_nonneg hST fun v _ _ => hw v

lemma wSet_mono_dp {w : V → ℝ} {S T : Finset V} (hST : S ⊆ T) (hw : ∀ v ∈ T, 0 ≤ w v) :
    wSet w S ≤ wSet w T :=
  Finset.sum_le_sum_of_subset_of_nonneg hST fun v hv _ => hw v hv

end LG3

section DP1
variable {V : Type*}

noncomputable def puncturedOutBall [Fintype V] (G : Digraph V) (u : V) (m : ℕ) : Finset V :=
  outBall G u m \ {u}

lemma mem_puncturedOutBall [Fintype V] {G : Digraph V} {u v : V} {m : ℕ} :
    v ∈ puncturedOutBall G u m ↔ v ∈ outBall G u m ∧ v ≠ u := by
  simp [puncturedOutBall]

lemma notMem_puncturedOutBall_self [Fintype V] (G : Digraph V) (u : V) (m : ℕ) :
    u ∉ puncturedOutBall G u m := by
  simp [puncturedOutBall]

lemma puncturedOutBall_zero [Fintype V] (G : Digraph V) (u : V) :
    puncturedOutBall G u 0 = ∅ := by
  simp [puncturedOutBall, outBall_zero]

lemma puncturedOutBall_one [Fintype V] (G : Digraph V) (u : V) :
    puncturedOutBall G u 1 = G.outN {u} := by
  ext v
  simp only [puncturedOutBall, Finset.mem_sdiff, mem_outBall, Finset.mem_singleton,
    Digraph.mem_outN, exists_eq_left]
  rw [dirDist_le_coe_iff, reachLe_one_iff]
  constructor
  · rintro ⟨rfl | huv, hne⟩
    · exact absurd rfl hne
    · exact huv
  · intro huv
    exact ⟨Or.inr huv, fun h => G.loopless u (h ▸ huv)⟩

lemma card_le_wSet_of_one_le {w : V → ℝ} {S : Finset V} (hw : ∀ v ∈ S, (1 : ℝ) ≤ w v) :
    (S.card : ℝ) ≤ wSet w S := by
  unfold wSet
  calc
    (S.card : ℝ) = ∑ _v ∈ S, (1 : ℝ) := by simp
    _ ≤ ∑ v ∈ S, w v := Finset.sum_le_sum hw

end DP1

section DP2
variable {V : Type*} [Fintype V]

theorem realWeighted_order_secondMoment_of_halfRadius [Nonempty V] (G : Digraph V)
    {q : ℕ} (hq : 1 ≤ q) (hQ : QFree G q)
    {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (hW_pos : 0 < totalWeight w)
    {δ : ℝ}
    (hball : ∀ o : V, ∀ j : ℕ, 1 ≤ j → j ≤ (q + 1) / 2 →
      (j : ℝ) * δ ≤ wSet w (puncturedOutBall G o j)) :
    (q : ℝ) * δ + (∑ v : V, (w v) ^ 2) / totalWeight w ≤ totalWeight w := by
  let k₁ : ℕ := (q + 1) / 2
  let k₂ : ℕ := q / 2
  have hk_sum : k₁ + k₂ = q := by omega
  have hk₁_ge : 1 ≤ k₁ := by omega
  have hk₁_le : k₁ ≤ (q + 1) / 2 := le_rfl
  have hk₂_le : k₂ ≤ (q + 1) / 2 := by omega
  have hpt : ∀ x : V,
      wSet w (puncturedOutBall G x k₁) + wSet w (inBall G x k₂ \ {x}) + w x ≤ totalWeight w := by
    intro x
    have hdisj1 : Disjoint (puncturedOutBall G x k₁) (inBall G x k₂ \ {x}) :=
      disjoint_outBall_sdiff_inBall_sdiff G hQ (by omega) x
    have hdisj2 : Disjoint (puncturedOutBall G x k₁ ∪ (inBall G x k₂ \ {x})) {x} := by
      rw [Finset.disjoint_singleton_right]
      simp [puncturedOutBall]
    unfold totalWeight wSet
    have hunion : ∑ v ∈ (puncturedOutBall G x k₁ ∪ (inBall G x k₂ \ {x})) ∪ {x}, w v ≤
        ∑ v ∈ Finset.univ, w v := Finset.sum_le_univ_sum_of_nonneg hw
    rw [Finset.sum_union hdisj2, Finset.sum_union hdisj1, Finset.sum_singleton] at hunion
    exact hunion
  have hsum_le :
      ∑ x : V, w x * (wSet w (puncturedOutBall G x k₁) + wSet w (inBall G x k₂ \ {x}) + w x) ≤
        totalWeight w * totalWeight w := by
    calc
      ∑ x : V, w x * (wSet w (puncturedOutBall G x k₁) + wSet w (inBall G x k₂ \ {x}) + w x)
          ≤ ∑ x : V, w x * totalWeight w :=
            Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpt x) (hw x)
      _ = totalWeight w * totalWeight w := by
            rw [← Finset.sum_mul]; rfl
  have hsum_eq :
      ∑ x : V, w x * (wSet w (puncturedOutBall G x k₁) + wSet w (inBall G x k₂ \ {x}) + w x) =
        ∑ x : V, w x * (wSet w (puncturedOutBall G x k₁) + wSet w (puncturedOutBall G x k₂)) +
          ∑ x : V, (w x) ^ 2 := by
    have h1 : ∀ x : V,
        w x * (wSet w (puncturedOutBall G x k₁) + wSet w (inBall G x k₂ \ {x}) + w x) =
          w x * wSet w (puncturedOutBall G x k₁) + w x * wSet w (inBall G x k₂ \ {x}) + (w x) ^ 2 := by
      intro x; ring
    have h2 : ∀ x : V,
        w x * (wSet w (puncturedOutBall G x k₁) + wSet w (puncturedOutBall G x k₂)) =
          w x * wSet w (puncturedOutBall G x k₁) + w x * wSet w (puncturedOutBall G x k₂) := by
      intro x; ring
    simp_rw [h1, h2, Finset.sum_add_distrib]
    have hdual := weighted_punctured_outBall_inBall_duality G w k₂
    change ∑ u : V, w u * wSet w (puncturedOutBall G u k₂) =
      ∑ v : V, w v * wSet w (inBall G v k₂ \ {v}) at hdual
    linarith
  have hball_sum : ∀ x : V,
      (q : ℝ) * δ ≤ wSet w (puncturedOutBall G x k₁) + wSet w (puncturedOutBall G x k₂) := by
    intro x
    have h1 : (k₁ : ℝ) * δ ≤ wSet w (puncturedOutBall G x k₁) := hball x k₁ hk₁_ge hk₁_le
    have h2 : (k₂ : ℝ) * δ ≤ wSet w (puncturedOutBall G x k₂) := by
      rcases Nat.eq_zero_or_pos k₂ with hk20 | hk2pos
      · simp [hk20, puncturedOutBall_zero, wSet]
      · exact hball x k₂ hk2pos hk₂_le
    have hq_cast : (q : ℝ) = (k₁ : ℝ) + (k₂ : ℝ) := by exact_mod_cast hk_sum.symm
    rw [hq_cast, add_mul]
    linarith
  have hlower :
      (q : ℝ) * δ * totalWeight w + ∑ x : V, (w x) ^ 2 ≤ totalWeight w * totalWeight w := by
    have hmul_sum :
        (q : ℝ) * δ * totalWeight w ≤
          ∑ x : V, w x * (wSet w (puncturedOutBall G x k₁) + wSet w (puncturedOutBall G x k₂)) := by
      calc
        (q : ℝ) * δ * totalWeight w = ∑ x : V, w x * ((q : ℝ) * δ) := by
          unfold totalWeight wSet
          rw [← Finset.sum_mul, mul_comm]
        _ ≤ ∑ x : V, w x * (wSet w (puncturedOutBall G x k₁) + wSet w (puncturedOutBall G x k₂)) :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hball_sum x) (hw x)
    linarith
  have hdiv :
      ((q : ℝ) * δ * totalWeight w + ∑ x : V, (w x) ^ 2) / totalWeight w ≤
        (totalWeight w * totalWeight w) / totalWeight w :=
    div_le_div_of_nonneg_right hlower (le_of_lt hW_pos)
  have hW_ne : totalWeight w ≠ 0 := ne_of_gt hW_pos
  have hlhs : ((q : ℝ) * δ * totalWeight w + ∑ x : V, (w x) ^ 2) / totalWeight w =
      (q : ℝ) * δ + (∑ x : V, (w x) ^ 2) / totalWeight w := by
    rw [add_div, mul_div_cancel_right₀ _ hW_ne]
  have hrhs : (totalWeight w * totalWeight w) / totalWeight w = totalWeight w :=
    mul_div_cancel_right₀ _ hW_ne
  linarith

lemma realWeighted_order_add_one_of_secondMoment [Nonempty V] {w : V → ℝ}
    (hw : ∀ v, (1 : ℝ) ≤ w v) {q : ℕ} {δ : ℝ}
    (hsm : (q : ℝ) * δ + (∑ v : V, (w v) ^ 2) / totalWeight w ≤ totalWeight w) :
    (q : ℝ) * δ + 1 ≤ totalWeight w := by
  have hW_pos : 0 < totalWeight w := by
    have hcard : (Fintype.card V : ℝ) ≤ totalWeight w := by
      simpa [totalWeight] using card_le_wSet_of_one_le (S := Finset.univ) (fun v _ => hw v)
    have hc : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos (α := V)
    linarith
  have hsq : totalWeight w ≤ ∑ v : V, (w v) ^ 2 := by
    unfold totalWeight wSet
    refine Finset.sum_le_sum fun v _ => ?_
    have hv := hw v
    nlinarith
  have hone : 1 ≤ (∑ v : V, (w v) ^ 2) / totalWeight w := by
    rw [le_div_iff₀ hW_pos, one_mul]
    exact hsq
  linarith

end DP2

section BS1
variable {V : Type*}

def restrictOut (G : Digraph V) (S : Finset V) : Digraph V where
  adj u v := u ∈ S ∧ G.adj u v
  loopless u h := G.loopless u h.2

lemma restrictOut_subdigraph (G : Digraph V) (S : Finset V) :
    Subdigraph (restrictOut G S) G :=
  fun _ _ h => h.2

lemma qFree_restrictOut {G : Digraph V} {q : ℕ} (hQ : QFree G q) (S : Finset V) :
    QFree (restrictOut G S) q :=
  qFree_mono (restrictOut_subdigraph G S) hQ

lemma restrictOut_outN_of_mem [Fintype V] (G : Digraph V) (S : Finset V) {u : V} (hu : u ∈ S) :
    (restrictOut G S).outN {u} = G.outN {u} := by
  ext y
  simp [Digraph.mem_outN, restrictOut, hu]

lemma restrictOut_wOutDeg_of_mem [Fintype V] (G : Digraph V) (S : Finset V) (w : V → ℝ)
    {u : V} (hu : u ∈ S) :
    wOutDeg (restrictOut G S) w u = wOutDeg G w u := by
  unfold wOutDeg
  rw [restrictOut_outN_of_mem G S hu]

noncomputable def seedBall [Fintype V] (G : Digraph V) (R : Finset V) : ℕ → Finset V
  | 0 => ∅
  | k + 1 => reachBall G k R

lemma seedBall_zero [Fintype V] (G : Digraph V) (R : Finset V) :
    seedBall G R 0 = ∅ := rfl

lemma mem_seedBall_succ [Fintype V] {G : Digraph V} {R : Finset V} {k : ℕ} {y : V} :
    y ∈ seedBall G R (k + 1) ↔ ∃ x ∈ R, ReachLe G k x y := by
  simp [seedBall, mem_reachBall]

lemma seedBall_one [Fintype V] (G : Digraph V) (R : Finset V) :
    seedBall G R 1 = R := by
  ext y
  simp only [seedBall, mem_reachBall, ReachLe]
  constructor
  · rintro ⟨x, hx, m, hm, hwalk⟩
    have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
    subst hm0
    change x = y at hwalk
    exact hwalk ▸ hx
  · intro hy
    exact ⟨y, hy, 0, le_rfl, rfl⟩

lemma seedBall_mono_radius [Fintype V] (G : Digraph V) (R : Finset V) {a b : ℕ} (hab : a ≤ b) :
    seedBall G R a ⊆ seedBall G R b := by
  cases a with
  | zero => exact Finset.empty_subset _
  | succ a' =>
    cases b with
    | zero => omega
    | succ b' =>
      intro y hy
      rcases mem_seedBall_succ.1 hy with ⟨x, hx, m, hm, hwalk⟩
      exact mem_seedBall_succ.2 ⟨x, hx, m, le_trans hm (by omega), hwalk⟩

lemma seedBall_mono_seed [Fintype V] (G : Digraph V) {R₁ R₂ : Finset V} (h : R₁ ⊆ R₂) (k : ℕ) :
    seedBall G R₁ k ⊆ seedBall G R₂ k := by
  cases k with
  | zero => exact Subset.rfl
  | succ k' => exact reachBall_mono G k' h

lemma seedBall_mono_graph [Fintype V] {G₁ G₂ : Digraph V} (h : Subdigraph G₁ G₂)
    (R : Finset V) (k : ℕ) :
    seedBall G₁ R k ⊆ seedBall G₂ R k := by
  cases k with
  | zero => exact Subset.rfl
  | succ k' =>
    intro y hy
    rcases mem_seedBall_succ.1 hy with ⟨x, hx, hrl⟩
    exact mem_seedBall_succ.2 ⟨x, hx, reachLe_mono h hrl⟩

lemma subset_seedBall_of_pos [Fintype V] (G : Digraph V) (R : Finset V) {k : ℕ} (hk : 1 ≤ k) :
    R ⊆ seedBall G R k := by
  simpa [seedBall_one] using seedBall_mono_radius G R hk

lemma seedBall_succ_succ [Fintype V] (G : Digraph V) (R : Finset V) (k : ℕ) :
    seedBall G R (k + 2) = seedBall G R (k + 1) ∪ G.outN (seedBall G R (k + 1)) := by
  ext y
  simp only [Finset.mem_union, Digraph.mem_outN, mem_seedBall_succ, ReachLe]
  constructor
  · rintro ⟨x, hx, m, hm, hwalk⟩
    by_cases hmk : m ≤ k
    · exact Or.inl ⟨x, hx, m, hmk, hwalk⟩
    · have hmeq : m = k + 1 := by omega
      subst hmeq
      rcases (hasDirWalk_succ_iff_snoc G x y k).1 hwalk with ⟨z, hxz, hzy⟩
      exact Or.inr ⟨z, ⟨x, hx, k, le_rfl, hxz⟩, hzy⟩
  · rintro (⟨x, hx, m, hm, hwalk⟩ | ⟨z, ⟨x, hx, m, hm, hxz⟩, hzy⟩)
    · exact ⟨x, hx, m, le_trans hm (Nat.le_succ k), hwalk⟩
    · exact ⟨x, hx, m + 1, Nat.succ_le_succ hm, hasDirWalk_snoc G hxz hzy⟩

lemma outN_subset_seedBall_succ [Fintype V] (G : Digraph V) (R : Finset V) {k : ℕ} (hk : 1 ≤ k)
    {x : V} (hx : x ∈ seedBall G R k) :
    G.outN {x} ⊆ seedBall G R (k + 1) := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [seedBall_succ_succ]
  intro y hy
  rcases G.mem_outN.1 hy with ⟨z, hz, hzy⟩
  rw [Finset.mem_singleton] at hz
  subst hz
  exact Finset.mem_union_right _ (G.mem_outN.2 ⟨z, hx, hzy⟩)

lemma seedBall_outN_subset_seedBall_succ [Fintype V] (G : Digraph V) (R : Finset V) (k : ℕ) :
    seedBall G (G.outN R) k ⊆ seedBall G R (k + 1) := by
  cases k with
  | zero => exact Finset.empty_subset _
  | succ k' =>
    intro y hy
    rcases mem_seedBall_succ.1 hy with ⟨z, hz, m, hm, hzy⟩
    rcases G.mem_outN.1 hz with ⟨x, hxR, hxz⟩
    exact mem_seedBall_succ.2 ⟨x, hxR, m + 1, Nat.succ_le_succ hm, ⟨z, hxz, hzy⟩⟩

lemma seedBall_outN_pt_subset [Fintype V] (G : Digraph V) {R : Finset V} {c : V} (hc : c ∈ R)
    (k : ℕ) :
    seedBall G (G.outN {c}) k ⊆ seedBall G R (k + 1) := by
  refine Subset.trans (seedBall_mono_seed G ?_ k) (seedBall_outN_subset_seedBall_succ G R k)
  intro y hy
  rcases G.mem_outN.1 hy with ⟨z, hz, hzy⟩
  rw [Finset.mem_singleton] at hz
  exact G.mem_outN.2 ⟨c, hc, hz ▸ hzy⟩

lemma seedBall_outN_eq_puncturedOutBall [Fintype V] {G : Digraph V} {q : ℕ}
    (hQ : QFree G q) (c : V) {k : ℕ} (hkq : k ≤ q) :
    seedBall G (G.outN {c}) k = puncturedOutBall G c k := by
  cases k with
  | zero =>
    rw [seedBall_zero, puncturedOutBall_zero]
  | succ k' =>
    ext y
    rw [mem_seedBall_succ, mem_puncturedOutBall, mem_outBall, dirDist_le_coe_iff]
    constructor
    · rintro ⟨z, hz, m, hm, hzy⟩
      rcases G.mem_outN.1 hz with ⟨u, hu, huz⟩
      rw [Finset.mem_singleton] at hu
      have hcz : G.adj c z := hu ▸ huz
      have hwalk : ReachIn G (m + 1) c y := ⟨z, hcz, hzy⟩
      refine ⟨⟨m + 1, Nat.succ_le_succ hm, hwalk⟩, ?_⟩
      rintro rfl
      exact hQ (m + 1) (by omega) (by omega) ⟨y, hwalk⟩
    · rintro ⟨⟨r, hr, hwalk⟩, hne⟩
      cases r with
      | zero => exact absurd hwalk.symm hne
      | succ r' =>
        rcases hwalk with ⟨z, hcz, hzy⟩
        exact ⟨z, G.mem_outN.2 ⟨c, Finset.mem_singleton_self c, hcz⟩, r', by omega, hzy⟩

lemma seedBall_restrictOut_eq [Fintype V] (G : Digraph V) (R S : Finset V) {k : ℕ}
    (hS : seedBall G R k ⊆ S) :
    ∀ r : ℕ, r ≤ k + 1 → seedBall (restrictOut G S) R r = seedBall G R r := by
  intro r
  induction r with
  | zero => intro _; rfl
  | succ r' ih =>
    intro hr
    cases r' with
    | zero => simp [seedBall_one]
    | succ r'' =>
      have hprev := ih (by omega)
      rw [seedBall_succ_succ, seedBall_succ_succ, hprev]
      congr 1
      ext y
      simp only [Digraph.mem_outN, restrictOut]
      constructor
      · rintro ⟨x, hx, _, hxy⟩
        exact ⟨x, hx, hxy⟩
      · rintro ⟨x, hx, hxy⟩
        have hxS : x ∈ S := hS (seedBall_mono_radius G R (by omega) hx)
        exact ⟨x, hx, hxS, hxy⟩

lemma exists_parent_in_seedBall_of_notMem [Fintype V] {G : Digraph V} {R : Finset V} {k : ℕ}
    {v : V} (hv : v ∈ seedBall G R k) (hvR : v ∉ R) :
    ∃ p ∈ seedBall G R k, G.adj p v := by
  cases k with
  | zero => exact absurd hv (Finset.notMem_empty v)
  | succ k' =>
    rcases mem_seedBall_succ.1 hv with ⟨x, hxR, m, hm, hwalk⟩
    cases m with
    | zero =>
      change x = v at hwalk
      exact absurd (hwalk ▸ hxR) hvR
    | succ m' =>
      rcases (hasDirWalk_succ_iff_snoc G x v m').1 hwalk with ⟨p, hxp, hpv⟩
      exact ⟨p, mem_seedBall_succ.2 ⟨x, hxR, m', by omega, hxp⟩, hpv⟩

end BS1

section BS2
variable {V : Type*} [Fintype V]

lemma exists_source_of_card_le_q {G : Digraph V} {q : ℕ} (hQ : QFree G q)
    {S : Finset V} (hne : S.Nonempty) (hcard : S.card ≤ q) :
    ∃ y ∈ S, ∀ x ∈ S, ¬ G.adj x y := by
  by_contra hno
  push Not at hno
  have : Nonempty {v : V // v ∈ S} := hne.to_subtype
  have hSF : (G.induce S).op.SinkFree := by
    intro ⟨y, hy⟩
    rcases hno y hy with ⟨x, hx, hxy⟩
    exact ⟨⟨x, hx⟩, hxy⟩
  have hQop : QFree (G.induce S).op q := (qFree_op_iff (G.induce S) q).2 (qFree_induce hQ S)
  have hlt := qFree_lt_card_of_sinkFree (G.induce S).op hSF hQop
  rw [Fintype.card_coe] at hlt
  omega

noncomputable def backBall (G : Digraph V) (X : Finset V) (c : V) : ℕ → Finset V
  | 0 => if c ∈ X then {c} else ∅
  | h + 1 => backBall G X c h ∪ (G.inN (backBall G X c h) ∩ X)

noncomputable def backLayer (G : Digraph V) (X : Finset V) (c : V) : ℕ → Finset V
  | 0 => backBall G X c 0
  | h + 1 => backBall G X c (h + 1) \ backBall G X c h

lemma backBall_subset (G : Digraph V) (X : Finset V) (c : V) (h : ℕ) :
    backBall G X c h ⊆ X := by
  induction h with
  | zero =>
    unfold backBall
    split_ifs with hc
    · exact Finset.singleton_subset_iff.2 hc
    · exact Finset.empty_subset _
  | succ h ih =>
    unfold backBall
    exact Finset.union_subset ih Finset.inter_subset_right

lemma backBall_mono (G : Digraph V) (X : Finset V) (c : V) {a b : ℕ} (hab : a ≤ b) :
    backBall G X c a ⊆ backBall G X c b := by
  induction b with
  | zero =>
    have ha : a = 0 := Nat.eq_zero_of_le_zero hab
    subst ha; exact Subset.rfl
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · exact Subset.rfl
    · exact Subset.trans (ih (Nat.lt_succ_iff.1 hlt)) Finset.subset_union_left

lemma mem_backBall_zero {G : Digraph V} {X : Finset V} {c x : V} :
    x ∈ backBall G X c 0 ↔ c ∈ X ∧ x = c := by
  unfold backBall
  split_ifs with hc
  · simp [hc]
  · simp [hc]

lemma mem_backBall_of_mem_X {G : Digraph V} {X : Finset V} {c : V} (hc : c ∈ X) (h : ℕ) :
    c ∈ backBall G X c h :=
  backBall_mono G X c (Nat.zero_le h) (mem_backBall_zero.2 ⟨hc, rfl⟩)

lemma mem_backBall_succ_of_adj {G : Digraph V} {X : Finset V} {c x y : V} {h : ℕ}
    (hx : x ∈ X) (hy : y ∈ backBall G X c h) (hxy : G.adj x y) :
    x ∈ backBall G X c (h + 1) := by
  unfold backBall
  exact Finset.mem_union_right _ (Finset.mem_inter.2 ⟨G.mem_inN.2 ⟨y, hy, hxy⟩, hx⟩)

omit [Fintype V] in

lemma reachInOn_to_reachIn {G : Digraph V} {X : Finset V} {r : ℕ} {x y : V}
    (h : ReachInOn G X r x y) : ReachIn G r x y := by
  induction r generalizing x with
  | zero => exact h.2
  | succ r ih =>
    rcases h with ⟨_, w, hxw, hwy⟩
    exact ⟨w, hxw, ih hwy⟩

lemma backBall_mem_iff_reachInOn {G : Digraph V} {X : Finset V} {c x : V} {h : ℕ} :
    x ∈ backBall G X c h ↔ ∃ r ≤ h, ReachInOn G X r x c := by
  induction h generalizing x with
  | zero =>
    rw [mem_backBall_zero]
    constructor
    · rintro ⟨hc, rfl⟩
      exact ⟨0, le_rfl, hc, rfl⟩
    · rintro ⟨r, hr, hwalk⟩
      have hr0 : r = 0 := Nat.eq_zero_of_le_zero hr
      subst hr0
      rcases hwalk with ⟨hx, rfl⟩
      exact ⟨hx, rfl⟩
  | succ h ih =>
    unfold backBall
    rw [Finset.mem_union, Finset.mem_inter, G.mem_inN]
    constructor
    · rintro (hprev | ⟨⟨y, hy, hxy⟩, hx⟩)
      · rcases (ih (x := x)).1 hprev with ⟨r, hr, hwalk⟩
        exact ⟨r, le_trans hr (Nat.le_succ h), hwalk⟩
      · rcases (ih (x := y)).1 hy with ⟨r, hr, hwalk⟩
        exact ⟨r + 1, Nat.succ_le_succ hr, hx, y, hxy, hwalk⟩
    · rintro ⟨r, hr, hwalk⟩
      cases r with
      | zero =>
        exact Or.inl ((ih (x := x)).2 ⟨0, Nat.zero_le h, hwalk⟩)
      | succ r' =>
        rcases hwalk with ⟨hx, y, hxy, hyc⟩
        exact Or.inr ⟨⟨y, (ih (x := y)).2 ⟨r', by omega, hyc⟩, hxy⟩, hx⟩

lemma backBall_succ_eq_union_backLayer (G : Digraph V) (X : Finset V) (c : V) (h : ℕ) :
    backBall G X c (h + 1) = backBall G X c h ∪ backLayer G X c (h + 1) := by
  unfold backLayer
  exact (Finset.union_sdiff_of_subset (backBall_mono G X c (Nat.le_succ h))).symm

lemma disjoint_backBall_backLayer_succ (G : Digraph V) (X : Finset V) (c : V) (h : ℕ) :
    Disjoint (backBall G X c h) (backLayer G X c (h + 1)) := by
  unfold backLayer
  exact disjoint_sdiff_self_right

lemma card_backBall_succ (G : Digraph V) (X : Finset V) (c : V) (h : ℕ) :
    (backBall G X c (h + 1)).card =
      (backBall G X c h).card + (backLayer G X c (h + 1)).card := by
  rw [backBall_succ_eq_union_backLayer,
    Finset.card_union_of_disjoint (disjoint_backBall_backLayer_succ G X c h)]

lemma backLayer_succ_nonempty {G : Digraph V} {q : ℕ} (hQ : QFree G q)
    {X : Finset V} {c : V} (hc : c ∈ X)
    (hpred : ∀ v ∈ X, ∃ u ∈ X, G.adj u v)
    {h : ℕ} (hcard : (backBall G X c h).card ≤ q) :
    (backLayer G X c (h + 1)).Nonempty := by
  have hne : (backBall G X c h).Nonempty := ⟨c, mem_backBall_of_mem_X hc h⟩
  rcases exists_source_of_card_le_q hQ hne hcard with ⟨v, hvB, hvsrc⟩
  rcases hpred v (backBall_subset G X c h hvB) with ⟨u, huX, huv⟩
  refine ⟨u, Finset.mem_sdiff.2 ⟨mem_backBall_succ_of_adj huX hvB huv, ?_⟩⟩
  intro huB
  exact hvsrc u huB huv

lemma disjoint_backBall_puncturedOutBall {G : Digraph V} {q : ℕ} (hQ : QFree G q)
    {X : Finset V} {c : V} {h k : ℕ} (hhk : h + k ≤ q) :
    Disjoint (backBall G X c h) (puncturedOutBall G c k) := by
  rw [Finset.disjoint_left]
  intro x hxB hxH
  rcases backBall_mem_iff_reachInOn.1 hxB with ⟨r₁, hr₁, hxc⟩
  rcases mem_puncturedOutBall.1 hxH with ⟨hxball, hne⟩
  rw [mem_outBall, dirDist_le_coe_iff] at hxball
  rcases hxball with ⟨r₂, hr₂, hcx⟩
  cases r₂ with
  | zero =>
    change c = x at hcx
    exact hne hcx.symm
  | succ r₂' =>
    have hcyc : ReachIn G (r₂' + 1 + r₁) c c :=
      reachIn_trans hcx (reachInOn_to_reachIn hxc)
    exact hQ (r₂' + 1 + r₁) (by omega) (by omega) ⟨c, hcyc⟩

end BS2

section BS3
variable {V : Type*}

def transferGraph (G : Digraph V) (u z : V) : Digraph V where
  adj a b := a ≠ u ∧ b ≠ u ∧ (G.adj a b ∨ (b = z ∧ a ≠ z ∧ G.adj a u))
  loopless a h := by
    rcases h with ⟨_, _, hadj | ⟨rfl, hne, _⟩⟩
    · exact G.loopless a hadj
    · exact hne rfl

noncomputable def transferWeight (w : V → ℝ) (u z : V) (x : V) : ℝ :=
  if x = z then w z + w u else if x = u then 1 else w x

lemma one_le_transferWeight {w : V → ℝ} (hw : ∀ v, (1 : ℝ) ≤ w v) (u z x : V) :
    (1 : ℝ) ≤ transferWeight w u z x := by
  unfold transferWeight
  split_ifs
  · linarith [hw z, hw u]
  · exact le_rfl
  · exact hw x

lemma transferWeight_ge_of_ne {w : V → ℝ} (hw : ∀ v, (0 : ℝ) ≤ w v) {u z x : V} (hx : x ≠ u) :
    w x ≤ transferWeight w u z x := by
  by_cases hxz : x = z
  · subst hxz
    simp only [transferWeight, ↓reduceIte]
    linarith [hw u]
  · simp [transferWeight, hxz, hx]

lemma transferGraph_no_in {G : Digraph V} {u z a : V} :
    ¬ (transferGraph G u z).adj a u :=
  fun h => h.2.1 rfl

lemma transferGraph_adj_iff_of_ne {G : Digraph V} {u z a b : V}
    (hzu : ¬ G.adj z u) (ha : a ≠ u) (hb : b ≠ u) :
    (transferGraph G u z).adj a b ↔ G.adj a b ∨ (b = z ∧ G.adj a u) := by
  simp only [transferGraph, ha, hb, ne_eq, not_false_eq_true, true_and]
  constructor
  · rintro (h | ⟨rfl, _, hau⟩)
    · exact Or.inl h
    · exact Or.inr ⟨rfl, hau⟩
  · rintro (h | ⟨rfl, hau⟩)
    · exact Or.inl h
    · refine Or.inr ⟨rfl, ?_, hau⟩
      rintro rfl
      exact hzu hau

lemma transferGraph_subdigraph_of_parents {G : Digraph V} {u z : V}
    (hpar : ∀ a : V, G.adj a u → G.adj a z) :
    Subdigraph (transferGraph G u z) G := by
  intro a b hab
  rcases hab with ⟨_, _, h | ⟨rfl, _, hau⟩⟩
  · exact h
  · exact hpar a hau

lemma wOutDeg_transfer_cases [Fintype V] (G : Digraph V) (w : V → ℝ) {u z x : V}
    (huz : u ≠ z) (hzu : ¬ G.adj z u) (hx : x ≠ u) :
    wOutDeg (transferGraph G u z) (transferWeight w u z) x =
      wOutDeg G w x +
        (if G.adj x u ∧ ¬ G.adj x z then w z else 0) +
        (if ¬ G.adj x u ∧ G.adj x z then w u else 0) := by
  let f₁ : V → ℝ := fun y =>
    if (transferGraph G u z).adj x y then transferWeight w u z y else 0
  let f₀ : V → ℝ := fun y => if G.adj x y then w y else 0
  have h1 : wOutDeg (transferGraph G u z) (transferWeight w u z) x = ∑ y : V, f₁ y := by
    unfold wOutDeg wSet
    rw [← Finset.sum_filter]
    congr 1
    ext y
    simp [Digraph.mem_outN]
  have h0 : wOutDeg G w x = ∑ y : V, f₀ y := by
    unfold wOutDeg wSet
    rw [← Finset.sum_filter]
    congr 1
    ext y
    simp [Digraph.mem_outN]
  rw [h1, h0]
  have hu_mem : u ∈ (Finset.univ : Finset V) := Finset.mem_univ u
  have hz_mem : z ∈ (Finset.univ : Finset V).erase u :=
    Finset.mem_erase.2 ⟨huz.symm, Finset.mem_univ z⟩
  have hsum1 : ∑ y : V, f₁ y = f₁ u + f₁ z + ∑ y ∈ ((Finset.univ : Finset V).erase u).erase z, f₁ y := by
    rw [← Finset.add_sum_erase _ _ hu_mem, ← Finset.add_sum_erase _ _ hz_mem]; ring_nf
  have hsum0 : ∑ y : V, f₀ y = f₀ u + f₀ z + ∑ y ∈ ((Finset.univ : Finset V).erase u).erase z, f₀ y := by
    rw [← Finset.add_sum_erase _ _ hu_mem, ← Finset.add_sum_erase _ _ hz_mem]; ring_nf
  have hrest :
      ∑ y ∈ ((Finset.univ : Finset V).erase u).erase z, f₁ y =
        ∑ y ∈ ((Finset.univ : Finset V).erase u).erase z, f₀ y := by
    refine Finset.sum_congr rfl fun y hy => ?_
    have hyz : y ≠ z := (Finset.mem_erase.1 hy).1
    have hyu : y ≠ u := (Finset.mem_erase.1 (Finset.mem_erase.1 hy).2).1
    dsimp only [f₁, f₀, transferWeight]
    rw [transferGraph_adj_iff_of_ne hzu hx hyu]
    simp [hyz, hyu]
  rw [hsum1, hsum0, hrest]
  have hf1u : f₁ u = 0 := by simp [f₁, transferGraph_no_in]
  have hf1z : f₁ z = if G.adj x z ∨ G.adj x u then w z + w u else 0 := by
    dsimp only [f₁, transferWeight]
    rw [transferGraph_adj_iff_of_ne hzu hx huz.symm]
    simp
  rw [hf1u, hf1z]
  dsimp only [f₀]
  by_cases hxu : G.adj x u <;> by_cases hxz : G.adj x z <;> simp [hxu, hxz] <;> ring

lemma wOutDeg_le_transfer [Fintype V] (G : Digraph V) {w : V → ℝ}
    (hw : ∀ v, (0 : ℝ) ≤ w v) {u z x : V}
    (huz : u ≠ z) (hzu : ¬ G.adj z u) (hx : x ≠ u) :
    wOutDeg G w x ≤ wOutDeg (transferGraph G u z) (transferWeight w u z) x := by
  rw [wOutDeg_transfer_cases G w huz hzu hx]
  have h1 : 0 ≤ if G.adj x u ∧ ¬ G.adj x z then w z else 0 := by
    split_ifs
    · exact hw z
    · exact le_rfl
  have h2 : 0 ≤ if ¬ G.adj x u ∧ G.adj x z then w u else 0 := by
    split_ifs
    · exact hw u
    · exact le_rfl
  linarith

lemma wSet_transfer_erase_eq [Fintype V] (w : V → ℝ) {Y : Finset V} {u z : V}
    (hu : u ∈ Y) (hz : z ∈ Y) (huz : u ≠ z) :
    wSet (transferWeight w u z) (Y.erase u) = wSet w Y := by
  unfold wSet
  have hz' : z ∈ Y.erase u := Finset.mem_erase.2 ⟨huz.symm, hz⟩
  rw [← Finset.add_sum_erase _ _ hz']
  have hrest :
      ∑ y ∈ (Y.erase u).erase z, transferWeight w u z y =
        ∑ y ∈ (Y.erase u).erase z, w y := by
    refine Finset.sum_congr rfl fun y hy => ?_
    have hyz : y ≠ z := (Finset.mem_erase.1 hy).1
    have hyu : y ≠ u := (Finset.mem_erase.1 (Finset.mem_erase.1 hy).2).1
    simp [transferWeight, hyz, hyu]
  rw [hrest]
  have hwz : transferWeight w u z z = w z + w u := by simp [transferWeight]
  rw [hwz]
  have hY : ∑ y ∈ Y, w y = w u + (w z + ∑ y ∈ (Y.erase u).erase z, w y) := by
    rw [← Finset.add_sum_erase _ _ hu, ← Finset.add_sum_erase _ _ hz']
  linarith

lemma notMem_seedBall_transfer [Fintype V] (G : Digraph V) {R : Finset V} {u z : V}
    (huR : u ∉ R) (k : ℕ) :
    u ∉ seedBall (transferGraph G u z) R k := by
  induction k with
  | zero => exact Finset.notMem_empty u
  | succ k ih =>
    cases k with
    | zero => simpa [seedBall_one] using huR
    | succ k' =>
      rw [seedBall_succ_succ, Finset.mem_union]
      rintro (hprev | hout)
      · exact ih hprev
      · rcases (transferGraph G u z).mem_outN.1 hout with ⟨a, _, hau⟩
        exact transferGraph_no_in hau

lemma seedBall_transfer_subset [Fintype V] (G : Digraph V) {R : Finset V} {u z : V}
    (hz2 : z ∈ seedBall G R 2) (k : ℕ) :
    seedBall (transferGraph G u z) R k ⊆ seedBall G R k := by
  induction k with
  | zero => exact Subset.rfl
  | succ k ih =>
    cases k with
    | zero => simp [seedBall_one]
    | succ k' =>
      rw [seedBall_succ_succ]
      refine Finset.union_subset
        (Subset.trans ih (seedBall_mono_radius G R (Nat.le_succ (k' + 1)))) ?_
      intro b hb
      rcases (transferGraph G u z).mem_outN.1 hb with ⟨a, ha, hab⟩
      have ha_old : a ∈ seedBall G R (k' + 1) := ih ha
      rcases hab with ⟨_, _, hadj | ⟨rfl, _, _⟩⟩
      · exact outN_subset_seedBall_succ G R (by omega) ha_old
          (G.mem_outN.2 ⟨a, Finset.mem_singleton_self a, hadj⟩)
      · exact seedBall_mono_radius G R (by omega) hz2

lemma reachIn_exists_new_arc {G G' : Digraph V} {k : ℕ} {u v : V}
    (hwalk : ReachIn G' k u v) (hnot : ¬ ReachIn G k u v) :
    ∃ (r : ℕ) (a b : V), r + 1 ≤ k ∧
      ReachIn G' r u a ∧ G'.adj a b ∧ ¬ G.adj a b ∧ ReachIn G' (k - r - 1) b v := by
  induction k generalizing u with
  | zero =>
    exact absurd hwalk hnot
  | succ k ih =>
    rcases hwalk with ⟨w, huw, hwv⟩
    by_cases hold : G.adj u w
    · have hnot' : ¬ ReachIn G k w v := fun h => hnot ⟨w, hold, h⟩
      rcases ih hwv hnot' with ⟨r, a, b, hr, hwa, hab, hnab, hbv⟩
      refine ⟨r + 1, a, b, by omega, ⟨w, huw, hwa⟩, hab, hnab, ?_⟩
      simpa [show k + 1 - (r + 1) - 1 = k - r - 1 by omega] using hbv
    · exact ⟨0, u, w, by omega, rfl, huw, hold, by simpa using hwv⟩

lemma reachIn_first_entry {G : Digraph V} {B : Finset V} {k : ℕ} {z a : V}
    (hz : z ∉ B) (ha : a ∈ B) (hwalk : ReachIn G k z a) :
    ∃ (r : ℕ) (x y : V), r + 1 ≤ k ∧ x ∉ B ∧ y ∈ B ∧ ReachIn G r z x ∧ G.adj x y := by
  induction k generalizing z with
  | zero =>
    change z = a at hwalk
    exact absurd (hwalk ▸ ha) hz
  | succ k ih =>
    rcases hwalk with ⟨w, hzw, hwa⟩
    by_cases hwB : w ∈ B
    · exact ⟨0, z, w, by omega, hz, hwB, rfl, hzw⟩
    · rcases ih hwB hwa with ⟨r, x, y, hr, hxB, hyB, hwx, hxy⟩
      exact ⟨r + 1, x, y, by omega, hxB, hyB, ⟨w, hzw, hwx⟩, hxy⟩

theorem qFree_transfer_of_single_entry {G : Digraph V} {q : ℕ} (hQ : QFree G q)
    {B : Finset V} {u z p : V}
    (hzB : z ∉ B)
    (hu_in : ∀ a : V, G.adj a u → a ∈ B)
    (hB_entry : ∀ x y : V, x ∉ B → y ∈ B → G.adj x y → x = p)
    (hpz : ReachIn G 2 p z) :
    QFree (transferGraph G u z) q := by
  let G' := transferGraph G u z
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm1 hmq ⟨v₀, hcyc⟩
    by_cases hold : ReachIn G m v₀ v₀
    · exact hQ m hm1 hmq ⟨v₀, hold⟩
    · rcases reachIn_exists_new_arc hcyc hold with ⟨r, a, b, hr, hv₀a, hab, hnab, hbv₀⟩
      have hb_eq_z : b = z := by
        rcases hab with ⟨_, _, h | ⟨hbz, _, _⟩⟩
        · exact absurd h hnab
        · exact hbz
      have haB : a ∈ B := by
        rcases hab with ⟨_, _, h | ⟨_, _, hau⟩⟩
        · exact absurd h hnab
        · exact hu_in a hau
      rcases hb_eq_z with rfl
      have hza' : ReachIn G' (m - 1) b a := by
        have hcat := reachIn_trans hbv₀ hv₀a
        rwa [show m - r - 1 + r = m - 1 by omega] at hcat
      have hza_old : ReachIn G (m - 1) b a := by
        by_contra hnot_old
        rcases reachIn_exists_new_arc hza' hnot_old with ⟨r₁, x, y, hr₁, hzx, hxy, hnxy, _⟩
        have hy_eq_z : y = b := by
          rcases hxy with ⟨_, _, h | ⟨hyz, _, _⟩⟩
          · exact absurd h hnxy
          · exact hyz
        have hxz : G'.adj x b := hy_eq_z ▸ hxy
        have hshort : ReachIn G' (r₁ + 1) b b := hasDirWalk_snoc G' hzx hxz
        exact ih (r₁ + 1) (by omega) (by omega) (by omega) ⟨b, hshort⟩
      rcases reachIn_first_entry hzB haB hza_old with ⟨r₂, x, y, hr₂, hxB, hyB, hzx, hxy⟩
      have hxp : x = p := hB_entry x y hxB hyB hxy
      have hzp : ReachIn G r₂ b p := hxp ▸ hzx
      have hclosed : ReachIn G (r₂ + 2) b b := reachIn_trans hzp hpz
      have hm2 : 2 ≤ m := by
        by_contra hlt
        have hm_eq : m = 1 := by omega
        rw [hm_eq] at hr₂
        omega
      exact hQ (r₂ + 2) (by omega) (by omega) ⟨b, hclosed⟩

end BS3

section BS4
variable {V : Type*} [Fintype V]

theorem realWeighted_local_seedBall_diagonal_allQ
    {q : ℕ} (_hq : 1 ≤ q) {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ (q : ℝ))
    (j : ℕ) (hj1 : 1 ≤ j) (hjq : j ≤ q) (h2 : j = 1 ∨ δ ≤ 2 * ((q - j + 2 : ℕ) : ℝ)) :
    ∀ (G : Digraph V), QFree G q →
      ∀ (w : V → ℝ), (∀ v, (1 : ℝ) ≤ w v) →
      ∀ (R : Finset V) (s : ℝ), 0 < s → s ≤ δ → s ≤ wSet w R →
      (∀ u ∈ seedBall G R (j - 1), δ ≤ wOutDeg G w u) →
      ((j - 1 : ℕ) : ℝ) * δ + min s (2 * ((q - j + 1 : ℕ) : ℝ)) ≤
        wSet w (seedBall G R j) := by
  induction j with
  | zero => omega
  | succ j' ih_j =>
    cases j' with
    | zero =>
      intro G _ w _ R s _ _ hsR _
      simp only [Nat.sub_self, Nat.cast_zero, zero_mul, zero_add, seedBall_one]
      linarith [le_trans (min_le_left s (2 * ((q - 1 + 1 : ℕ) : ℝ))) hsR]
    | succ j'' =>
      let j : ℕ := j'' + 2
      have hj2 : 2 ≤ j := by omega
      have hj_pos : 1 ≤ j - 1 := by omega
      have hδ_prev : δ ≤ 2 * ((q - j + 2 : ℕ) : ℝ) := by
        rcases h2 with h | h
        · omega
        · exact h
      have ih_prev :
          ∀ (G : Digraph V), QFree G q →
            ∀ (w : V → ℝ), (∀ v, (1 : ℝ) ≤ w v) →
            ∀ (R : Finset V) (s : ℝ), 0 < s → s ≤ δ → s ≤ wSet w R →
            (∀ u ∈ seedBall G R (j - 2), δ ≤ wOutDeg G w u) →
            ((j - 2 : ℕ) : ℝ) * δ + min s (2 * ((q - j + 2 : ℕ) : ℝ)) ≤
              wSet w (seedBall G R (j - 1)) := by
        have h2_prev : j'' + 1 = 1 ∨ δ ≤ 2 * ((q - (j'' + 1) + 2 : ℕ) : ℝ) := by
          right
          have hle : q - j + 2 ≤ q - (j'' + 1) + 2 := by omega
          have hcast : ((q - j + 2 : ℕ) : ℝ) ≤ ((q - (j'' + 1) + 2 : ℕ) : ℝ) := by exact_mod_cast hle
          linarith
        have hstep := ih_j (by omega) (by omega) h2_prev
        intro G hQ w hw R s hs_pos hs_δ hs_R hdeg
        simpa [j, show q - (j'' + 1) + 1 = q - j + 2 by omega] using
          hstep G hQ w hw R s hs_pos hs_δ hs_R (by simpa [j] using hdeg)
      -- Strong induction on `m = (seedBall G R (j - 1)).card`
      suffices hstrong : ∀ m : ℕ,
          ∀ (G : Digraph V), QFree G q →
            ∀ (w : V → ℝ), (∀ v, (1 : ℝ) ≤ w v) →
            ∀ (R : Finset V) (s : ℝ), 0 < s → s ≤ δ → s ≤ wSet w R →
            (∀ u ∈ seedBall G R (j - 1), δ ≤ wOutDeg G w u) →
            (seedBall G R (j - 1)).card = m →
            ((j - 1 : ℕ) : ℝ) * δ + min s (2 * ((q - j + 1 : ℕ) : ℝ)) ≤
              wSet w (seedBall G R j) by
        intro G hQ w hw R s hs_pos hs_δ hs_R hdeg
        exact hstrong (seedBall G R (j - 1)).card G hQ w hw R s hs_pos hs_δ hs_R hdeg rfl
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih_m =>
        intro G₀ hQ₀ w hw R₀ s hs_pos hs_δ hs_R₀ hdeg₀ hcard₀
        by_contra hfail
        push Not at hfail
        -- Step 1: Trim `R₀` to an inclusion-minimal subset `R ⊆ R₀` with `s ≤ wSet w R`.
        let cand : Finset (Finset V) := R₀.powerset.filter (fun R' => s ≤ wSet w R')
        have hcand_ne : cand.Nonempty := ⟨R₀, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 Subset.rfl, hs_R₀⟩⟩
        rcases Finset.exists_min_image cand Finset.card hcand_ne with ⟨R, hRcand, hRmin⟩
        have hRsub : R ⊆ R₀ := Finset.mem_powerset.1 (Finset.mem_filter.1 hRcand).1
        have hs_R : s ≤ wSet w R := (Finset.mem_filter.1 hRcand).2
        have hXsub : seedBall G₀ R (j - 1) ⊆ seedBall G₀ R₀ (j - 1) :=
          seedBall_mono_seed G₀ hRsub (j - 1)
        have hYsub : seedBall G₀ R j ⊆ seedBall G₀ R₀ j :=
          seedBall_mono_seed G₀ hRsub j
        have hdegR : ∀ u ∈ seedBall G₀ R (j - 1), δ ≤ wOutDeg G₀ w u :=
          fun u hu => hdeg₀ u (hXsub hu)
        have hY_le : wSet w (seedBall G₀ R j) ≤ wSet w (seedBall G₀ R₀ j) :=
          wSet_mono_dp hYsub fun v _ => le_trans zero_le_one (hw v)
        have hfailR : wSet w (seedBall G₀ R j) <
            ((j - 1 : ℕ) : ℝ) * δ + min s (2 * ((q - j + 1 : ℕ) : ℝ)) :=
          lt_of_le_of_lt hY_le hfail
        have hXcard_le : (seedBall G₀ R (j - 1)).card ≤ m := hcard₀ ▸ Finset.card_le_card hXsub
        have hXcard_eq : (seedBall G₀ R (j - 1)).card = m := by
          rcases Nat.eq_or_lt_of_le hXcard_le with heq | hlt
          · exact heq
          · exact absurd (ih_m _ hlt G₀ hQ₀ w hw R s hs_pos hs_δ hs_R hdegR rfl) (not_le_of_gt hfailR)
        -- Minimality of `R` implies `R.Nonempty` and `R.card ≤ q`.
        have hR_ne : R.Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          rw [hemp] at hs_R
          simp only [wSet, Finset.sum_empty] at hs_R
          linarith
        have hR_card_le : R.card ≤ q := by
          by_contra hgt
          rcases hR_ne with ⟨x, hxR⟩
          have herase_card : q ≤ (R.erase x).card := by
            rw [Finset.card_erase_of_mem hxR]; omega
          have herase_w : s ≤ wSet w (R.erase x) := by
            have h1 : ((R.erase x).card : ℝ) ≤ wSet w (R.erase x) :=
              card_le_wSet_of_one_le fun v _ => hw v
            have h2 : (q : ℝ) ≤ ((R.erase x).card : ℝ) := by exact_mod_cast herase_card
            linarith
          have herase_cand : R.erase x ∈ cand :=
            Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Subset.trans (Finset.erase_subset _ _) hRsub), herase_w⟩
          have hle := hRmin (R.erase x) herase_cand
          rw [Finset.card_erase_of_mem hxR] at hle
          omega
        -- Step 2: Row restriction `G := restrictOut G₀ X`.
        let X : Finset V := seedBall G₀ R (j - 1)
        let Y : Finset V := seedBall G₀ R j
        let G : Digraph V := restrictOut G₀ X
        have hQ : QFree G q := qFree_restrictOut hQ₀ X
        have hseed_eq : ∀ r : ℕ, r ≤ j → seedBall G R r = seedBall G₀ R r := fun r hr =>
          seedBall_restrictOut_eq G₀ R X Subset.rfl r (by omega)
        have hX_eq : seedBall G R (j - 1) = X := hseed_eq (j - 1) (by omega)
        have hY_eq : seedBall G R j = Y := hseed_eq j le_rfl
        have hRX : R ⊆ X := subset_seedBall_of_pos G₀ R hj_pos
        have hXY : X ⊆ Y := seedBall_mono_radius G₀ R (by omega)
        have hdeg : ∀ u ∈ X, δ ≤ wOutDeg G w u := fun u hu => by
          rw [restrictOut_wOutDeg_of_mem G₀ X w hu]
          exact hdegR u hu
        have hno_out : ∀ u v : V, G.adj u v → u ∈ X := fun _ _ h => h.1
        have hfailG : wSet w Y < ((j - 1 : ℕ) : ℝ) * δ + min s (2 * ((q - j + 1 : ℕ) : ℝ)) := hfailR
        -- Reusable outer IH application at any root `c ∈ R`.
        have hroot_ball : ∀ c ∈ R,
            ((j - 1 : ℕ) : ℝ) * δ ≤ wSet w (puncturedOutBall G c (j - 1)) := by
          intro c hcR
          have hcX : c ∈ X := hRX hcR
          have hsub_prev : seedBall G (G.outN {c}) (j - 2) ⊆ X := by
            rw [← hX_eq]
            simpa [show j - 2 + 1 = j - 1 by omega] using seedBall_outN_pt_subset G hcR (j - 2)
          have hdeg_c : ∀ u ∈ seedBall G (G.outN {c}) (j - 2), δ ≤ wOutDeg G w u :=
            fun u hu => hdeg u (hsub_prev hu)
          have hih := ih_prev G hQ w hw (G.outN {c}) δ hδ_pos le_rfl (hdeg c hcX) hdeg_c
          rw [seedBall_outN_eq_puncturedOutBall hQ c (by omega), min_eq_left hδ_prev] at hih
          have hj_cast : ((j - 1 : ℕ) : ℝ) = ((j - 2 : ℕ) : ℝ) + 1 := by
            have : j - 1 = (j - 2) + 1 := by omega
            exact_mod_cast this
          rw [hj_cast, add_mul, one_mul]
          linarith
        -- Step 3: `2 ≤ R.card` (a singleton seed `{c}` contradicts `hroot_ball`).
        have hR_card_ge2 : 2 ≤ R.card := by
          by_contra hlt
          have hR1 : R.card = 1 := by
            have := Finset.card_pos.2 hR_ne
            omega
          rcases Finset.card_eq_one.1 hR1 with ⟨c, hReq⟩
          have hcR : c ∈ R := hReq ▸ Finset.mem_singleton_self c
          have hwc : s ≤ w c := by
            rw [hReq] at hs_R
            simpa [wSet] using hs_R
          have hH_sub : puncturedOutBall G c (j - 1) ⊆ Y := by
            rw [← hY_eq, ← seedBall_outN_eq_puncturedOutBall hQ c (by omega)]
            simpa [show j - 1 + 1 = j by omega] using seedBall_outN_pt_subset G hcR (j - 1)
          have hdisj : Disjoint ({c} : Finset V) (puncturedOutBall G c (j - 1)) := by
            rw [Finset.disjoint_singleton_left]
            exact notMem_puncturedOutBall_self G c (j - 1)
          have hunion_sub : {c} ∪ puncturedOutBall G c (j - 1) ⊆ Y :=
            Finset.union_subset (Finset.singleton_subset_iff.2 (hXY (hRX hcR))) hH_sub
          have hsum_le : w c + wSet w (puncturedOutBall G c (j - 1)) ≤ wSet w Y := by
            have h1 := wSet_mono_dp hunion_sub (fun v _ => le_trans zero_le_one (hw v))
            unfold wSet at h1 ⊢
            rw [Finset.sum_union hdisj, Finset.sum_singleton] at h1
            exact h1
          have hball := hroot_ball c hcR
          have hmin : min s (2 * ((q - j + 1 : ℕ) : ℝ)) ≤ s := min_le_left _ _
          linarith
        -- Step 4: Every `v ∈ X` has a parent in `X`.
        have hpred : ∀ v ∈ X, ∃ p ∈ X, G.adj p v := by
          intro v hvX
          by_cases hvR : v ∈ R
          · by_contra hno_p
            push Not at hno_p
            have hno_in : ∀ a : V, ¬ G.adj a v := fun a hav => hno_p a (hno_out a v hav) hav
            have hne_other : (R.erase v).Nonempty := by
              rw [← Finset.card_pos, Finset.card_erase_of_mem hvR]; omega
            rcases hne_other with ⟨z, hz_er⟩
            have hzv : z ≠ v := (Finset.mem_erase.1 hz_er).1
            have hzR : z ∈ R := (Finset.mem_erase.1 hz_er).2
            let G' := transferGraph G v z
            let w' := transferWeight w v z
            let R' := R.erase v
            have hsubG' : Subdigraph G' G :=
              transferGraph_subdigraph_of_parents fun a hav => absurd hav (hno_in a)
            have hQ' : QFree G' q := qFree_mono hsubG' hQ
            have hw' : ∀ x, (1 : ℝ) ≤ w' x := one_le_transferWeight hw v z
            have hs_R' : s ≤ wSet w' R' := by
              rwa [wSet_transfer_erase_eq w hvR hzR hzv.symm]
            have hX'_sub : seedBall G' R' (j - 1) ⊆ X.erase v := by
              intro x hx
              have hxX : x ∈ X := hX_eq ▸ seedBall_mono_graph hsubG' R (j - 1)
                (seedBall_mono_seed G' (Finset.erase_subset v R) (j - 1) hx)
              have hxv : x ≠ v := fun heq =>
                notMem_seedBall_transfer G (Finset.notMem_erase v R) (j - 1) (heq ▸ hx)
              exact Finset.mem_erase.2 ⟨hxv, hxX⟩
            have hY'_sub : seedBall G' R' j ⊆ Y.erase v := by
              intro x hx
              have hxY : x ∈ Y := hY_eq ▸ seedBall_mono_graph hsubG' R j
                (seedBall_mono_seed G' (Finset.erase_subset v R) j hx)
              have hxv : x ≠ v := fun heq =>
                notMem_seedBall_transfer G (Finset.notMem_erase v R) j (heq ▸ hx)
              exact Finset.mem_erase.2 ⟨hxv, hxY⟩
            have hdeg' : ∀ x ∈ seedBall G' R' (j - 1), δ ≤ wOutDeg G' w' x := by
              intro x hx
              have hx_er := hX'_sub hx
              exact le_trans (hdeg x (Finset.mem_erase.1 hx_er).2)
                (wOutDeg_le_transfer G (fun y => le_trans zero_le_one (hw y))
                  hzv.symm (hno_in z) (Finset.mem_erase.1 hx_er).1)
            have hcard_lt : (seedBall G' R' (j - 1)).card < m := by
              rw [← hXcard_eq]
              exact lt_of_le_of_lt (Finset.card_le_card hX'_sub) (Finset.card_erase_lt_of_mem hvX)
            have hIH := ih_m _ hcard_lt G' hQ' w' hw' R' s hs_pos hs_δ hs_R' hdeg' rfl
            have hY'_le : wSet w' (seedBall G' R' j) ≤ wSet w Y := by
              calc
                wSet w' (seedBall G' R' j) ≤ wSet w' (Y.erase v) :=
                  wSet_mono_dp hY'_sub fun y _ => le_trans zero_le_one (hw' y)
                _ = wSet w Y := wSet_transfer_erase_eq w (hXY hvX) (hXY (hRX hzR)) hzv.symm
            linarith
          · rcases exists_parent_in_seedBall_of_notMem (hX_eq.symm ▸ hvX) hvR with ⟨p, hp, hpv⟩
            exact ⟨p, hX_eq ▸ hp, hpv⟩
        -- Step 5: No nonseed `v ∈ X \ R` of weight `< δ` has a unique parent in `X`.
        have hno_uniq : ∀ v ∈ X, v ∉ R → w v < δ →
            ∀ p ∈ X, (∀ a ∈ X, G.adj a v → a = p) → False := by
          intro v hvX hvR hwv p hpX huniq
          have hdeg_p : δ ≤ wSet w (G.outN {p}) := hdeg p hpX
          have hex_z : ∃ z ∈ G.outN {p}, z ≠ v := by
            by_contra hall
            push Not at hall
            have hsub_v : G.outN {p} ⊆ {v} := fun z hz => Finset.mem_singleton.2 (hall z hz)
            have hle : wSet w (G.outN {p}) ≤ w v := by
              have h1 := wSet_mono_dp hsub_v (fun y _ => le_trans zero_le_one (hw y))
              simpa [wSet] using h1
            linarith
          rcases hex_z with ⟨z, hzO, hzv⟩
          have hpz : G.adj p z := by
            rcases G.mem_outN.1 hzO with ⟨x, hx, hxz⟩
            rw [Finset.mem_singleton] at hx
            exact hx ▸ hxz
          have hzY : z ∈ Y := by
            rw [← hY_eq]
            exact outN_subset_seedBall_succ G R hj_pos (hX_eq.symm ▸ hpX) hzO
          have hzv_nadj : ¬ G.adj z v := fun h => by
            have hzp : z = p := huniq z (hno_out z v h) h
            exact G.loopless p (hzp ▸ hpz)
          let G' := transferGraph G v z
          let w' := transferWeight w v z
          have hsubG' : Subdigraph G' G :=
            transferGraph_subdigraph_of_parents fun a hav => by
              have hap : a = p := huniq a (hno_out a v hav) hav
              exact hap ▸ hpz
          have hQ' : QFree G' q := qFree_mono hsubG' hQ
          have hw' : ∀ x, (1 : ℝ) ≤ w' x := one_le_transferWeight hw v z
          have hs_R' : s ≤ wSet w' R := by
            refine le_trans hs_R (Finset.sum_le_sum fun x hxR => ?_)
            exact transferWeight_ge_of_ne (fun y => le_trans zero_le_one (hw y))
              (fun heq => hvR (heq ▸ hxR))
          have hX'_sub : seedBall G' R (j - 1) ⊆ X.erase v := by
            intro x hx
            have hxX : x ∈ X := hX_eq ▸ seedBall_mono_graph hsubG' R (j - 1) hx
            have hxv : x ≠ v := fun heq => notMem_seedBall_transfer G hvR (j - 1) (heq ▸ hx)
            exact Finset.mem_erase.2 ⟨hxv, hxX⟩
          have hY'_sub : seedBall G' R j ⊆ Y.erase v := by
            intro x hx
            have hxY : x ∈ Y := hY_eq ▸ seedBall_mono_graph hsubG' R j hx
            have hxv : x ≠ v := fun heq => notMem_seedBall_transfer G hvR j (heq ▸ hx)
            exact Finset.mem_erase.2 ⟨hxv, hxY⟩
          have hdeg' : ∀ x ∈ seedBall G' R (j - 1), δ ≤ wOutDeg G' w' x := by
            intro x hx
            have hx_er := hX'_sub hx
            exact le_trans (hdeg x (Finset.mem_erase.1 hx_er).2)
              (wOutDeg_le_transfer G (fun y => le_trans zero_le_one (hw y))
                hzv.symm hzv_nadj (Finset.mem_erase.1 hx_er).1)
          have hcard_lt : (seedBall G' R (j - 1)).card < m := by
            rw [← hXcard_eq]
            exact lt_of_le_of_lt (Finset.card_le_card hX'_sub) (Finset.card_erase_lt_of_mem hvX)
          have hIH := ih_m _ hcard_lt G' hQ' w' hw' R s hs_pos hs_δ hs_R' hdeg' rfl
          have hY'_le : wSet w' (seedBall G' R j) ≤ wSet w Y := by
            calc
              wSet w' (seedBall G' R j) ≤ wSet w' (Y.erase v) :=
                wSet_mono_dp hY'_sub fun y _ => le_trans zero_le_one (hw' y)
              _ = wSet w Y := wSet_transfer_erase_eq w (hXY hvX) hzY hzv.symm
          linarith
        -- Step 6: Anchor `c ∈ R` as a source of `G[R]`.
        rcases exists_source_of_card_le_q hQ hR_ne hR_card_le with ⟨c, hcR, hc_src⟩
        have hcX : c ∈ X := hRX hcR
        -- Step 7: Backward ball `B_γ` (`γ = q - j + 1`) and weight ceiling `w(B_γ) < min s (2γ)`.
        let γ : ℕ := q - j + 1
        have hγ1 : 1 ≤ γ := by omega
        let B : ℕ → Finset V := backBall G X c
        let W : ℕ → Finset V := backLayer G X c
        have hBγ_sub_Y : B γ ⊆ Y := Subset.trans (backBall_subset G X c γ) hXY
        have hH_sub_Y : puncturedOutBall G c (j - 1) ⊆ Y := by
          rw [← hY_eq, ← seedBall_outN_eq_puncturedOutBall hQ c (by omega)]
          simpa [show j - 1 + 1 = j by omega] using seedBall_outN_pt_subset G hcR (j - 1)
        have hdisj_BH : Disjoint (B γ) (puncturedOutBall G c (j - 1)) :=
          disjoint_backBall_puncturedOutBall hQ (by omega)
        have hBH_sum : wSet w (B γ) + wSet w (puncturedOutBall G c (j - 1)) ≤ wSet w Y := by
          have h1 := wSet_mono_dp (Finset.union_subset hBγ_sub_Y hH_sub_Y)
            (fun v _ => le_trans zero_le_one (hw v))
          unfold wSet at h1 ⊢
          rw [Finset.sum_union hdisj_BH] at h1
          exact h1
        have hBγ_lt : wSet w (B γ) < min s (2 * (γ : ℝ)) := by
          have hball := hroot_ball c hcR
          linarith
        have hBγ_lt_δ : wSet w (B γ) < δ := lt_of_lt_of_le (lt_of_lt_of_le hBγ_lt (min_le_left _ _)) hs_δ
        have hBγ_lt_2γ : wSet w (B γ) < 2 * (γ : ℝ) := lt_of_lt_of_le hBγ_lt (min_le_right _ _)
        have hBγ_card_le_q : (B γ).card ≤ q := by
          have h1 : ((B γ).card : ℝ) ≤ wSet w (B γ) := card_le_wSet_of_one_le fun v _ => hw v
          have h2 : ((B γ).card : ℝ) < (q : ℝ) := lt_of_le_of_lt h1 (lt_of_lt_of_le hBγ_lt_δ hδ_le)
          have h3 : (B γ).card < q := by exact_mod_cast h2
          omega
        -- `W 1` is nonempty and disjoint from `R`.
        have hW1_ne : (W 1).Nonempty :=
          backLayer_succ_nonempty hQ hcX hpred
            (le_trans (Finset.card_le_card (backBall_mono G X c (Nat.zero_le γ))) hBγ_card_le_q)
        have hW1_disj_R : ∀ u ∈ W 1, u ∉ R := by
          intro u huW1 huR
          rcases Finset.mem_sdiff.1 huW1 with ⟨huB1, huB0⟩
          have huB1' : u ∈ B 0 ∪ (G.inN (B 0) ∩ X) := huB1
          rcases Finset.mem_union.1 huB1' with hu0 | hu_in
          · exact huB0 hu0
          · rcases G.mem_inN.1 (Finset.mem_inter.1 hu_in).1 with ⟨v, hv0, huv⟩
            have hvc : v = c := (mem_backBall_zero.1 hv0).2
            exact hc_src u huR (hvc ▸ huv)
        -- Step 8: Every `W h` for `2 ≤ h ≤ γ` has cardinality at least `2`.
        have hWh_ge2 : ∀ h : ℕ, 2 ≤ h → h ≤ γ → 2 ≤ (W h).card := by
          intro h hh2 hhγ
          obtain ⟨h', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
          have hBh1_card : (B h').card ≤ q :=
            le_trans (Finset.card_le_card (backBall_mono G X c (by omega))) hBγ_card_le_q
          have hWh_ne : (W (h' + 1)).Nonempty :=
            backLayer_succ_nonempty hQ hcX hpred hBh1_card
          by_contra hlt2
          change ¬ 2 ≤ (W (h' + 1)).card at hlt2
          have hWh1 : (W (h' + 1)).card = 1 := by
            have := Finset.card_pos.2 hWh_ne
            omega
          rcases Finset.card_eq_one.1 hWh1 with ⟨p, hWh_eq⟩
          have hpW : p ∈ W (h' + 1) := hWh_eq ▸ Finset.mem_singleton_self p
          have hpB_succ : p ∈ B (h' + 1) := (Finset.mem_sdiff.1 hpW).1
          have hp_not_prev : p ∉ B h' := (Finset.mem_sdiff.1 hpW).2
          have hpX : p ∈ X := backBall_subset G X c (h' + 1) hpB_succ
          have hBh1_ne : (B h').Nonempty := ⟨c, mem_backBall_of_mem_X hcX h'⟩
          rcases exists_source_of_card_le_q hQ hBh1_ne hBh1_card with ⟨y, hyB, hy_src⟩
          have hyX : y ∈ X := backBall_subset G X c h' hyB
          have hy_uniq : ∀ a ∈ X, G.adj a y → a = p := by
            intro a haX hay
            have ha_notB : a ∉ B h' := fun haB => hy_src a haB hay
            have haB_h : a ∈ B (h' + 1) := mem_backBall_succ_of_adj haX hyB hay
            have haW : a ∈ W (h' + 1) := Finset.mem_sdiff.2 ⟨haB_h, ha_notB⟩
            rw [hWh_eq] at haW
            exact Finset.mem_singleton.1 haW
          rcases hpred y hyX with ⟨a₀, ha₀X, ha₀y⟩
          have hpy : G.adj p y := hy_uniq a₀ ha₀X ha₀y ▸ ha₀y
          have hwy : w y < δ := by
            have hyγ : y ∈ B γ := backBall_mono G X c (by omega) hyB
            have hle : w y ≤ wSet w (B γ) :=
              Finset.single_le_sum (fun v _ => le_trans zero_le_one (hw v)) hyγ
            linarith
          have hyR : y ∈ R := by
            by_contra hy_notR
            exact hno_uniq y hyX hy_notR hwy p hpX hy_uniq
          -- `y ∉ B (h' - 1)` because `p → y` and `p ∉ B h'`.
          have hy_not_prev : y ∉ B (h' - 1) := by
            intro hy2
            have hp_in : p ∈ B h' := by
              have h1 : h' = (h' - 1) + 1 := by omega
              rw [h1]
              exact mem_backBall_succ_of_adj hpX hy2 hpy
            exact hp_not_prev hp_in
          -- Exclude `h' = 1` (`h = 2`): otherwise `y ∈ W 1 ∩ R`, impossible.
          by_cases hh1_eq : h' = 1
          · subst hh1_eq
            have hyW1 : y ∈ W 1 := Finset.mem_sdiff.2 ⟨hyB, hy_not_prev⟩
            exact hW1_disj_R y hyW1 hyR
          · have hh'2 : 2 ≤ h' := by omega
            -- Pick `z ∈ O(y) \ B h'`.
            have hdeg_y : δ ≤ wSet w (G.outN {y}) := hdeg y hyX
            have hBh1_lt_δ : wSet w (B h') < δ :=
              lt_of_le_of_lt (wSet_mono_dp (backBall_mono G X c (by omega))
                (fun v _ => le_trans zero_le_one (hw v))) hBγ_lt_δ
            have hex_z : ∃ z ∈ G.outN {y}, z ∉ B h' := by
              by_contra hall
              push Not at hall
              have hsub : G.outN {y} ⊆ B h' := hall
              have hle := wSet_mono_dp hsub (fun v _ => le_trans zero_le_one (hw v))
              linarith
            rcases hex_z with ⟨z, hzOy, hz_notB⟩
            have hyz : G.adj y z := by
              rcases G.mem_outN.1 hzOy with ⟨v, hv, hvz⟩
              rw [Finset.mem_singleton] at hv
              exact hv ▸ hvz
            have hz2 : z ∈ seedBall G R 2 := by
              rw [seedBall_succ_succ, seedBall_one]
              exact Finset.mem_union_right _ (G.mem_outN.2 ⟨y, hyR, hyz⟩)
            have hzY : z ∈ Y := hY_eq ▸ seedBall_mono_radius G R hj2 hz2
            rcases hW1_ne with ⟨u, huW1⟩
            have huR : u ∉ R := hW1_disj_R u huW1
            have huB1 : u ∈ B 1 := (Finset.mem_sdiff.1 huW1).1
            have huB : u ∈ B h' := backBall_mono G X c (by omega) huB1
            have huX : u ∈ X := backBall_subset G X c 1 huB1
            have huz : u ≠ z := fun heq => hz_notB (heq ▸ huB)
            have hu_in : ∀ a : V, G.adj a u → a ∈ B h' := fun a hau =>
              backBall_mono G X c (by omega) (mem_backBall_succ_of_adj (hno_out a u hau) huB1 hau)
            have hzu : ¬ G.adj z u := fun h => hz_notB (hu_in z h)
            have hB_entry : ∀ a b : V, a ∉ B h' → b ∈ B h' → G.adj a b → a = p := by
              intro a b ha_notB hbB hab
              have haB_h : a ∈ B (h' + 1) := mem_backBall_succ_of_adj (hno_out a b hab) hbB hab
              have haW : a ∈ W (h' + 1) := Finset.mem_sdiff.2 ⟨haB_h, ha_notB⟩
              rw [hWh_eq] at haW
              exact Finset.mem_singleton.1 haW
            have hpz2 : ReachIn G 2 p z := ⟨y, hpy, ⟨z, hyz, rfl⟩⟩
            let G' := transferGraph G u z
            let w' := transferWeight w u z
            have hQ' : QFree G' q :=
              qFree_transfer_of_single_entry hQ hz_notB hu_in hB_entry hpz2
            have hw' : ∀ v, (1 : ℝ) ≤ w' v := one_le_transferWeight hw u z
            have hs_R' : s ≤ wSet w' R := by
              refine le_trans hs_R (Finset.sum_le_sum fun x hxR => ?_)
              exact transferWeight_ge_of_ne (fun v => le_trans zero_le_one (hw v))
                (fun heq => huR (heq ▸ hxR))
            have hX'_sub : seedBall G' R (j - 1) ⊆ X.erase u := by
              intro x hx
              have hxX : x ∈ X := hX_eq ▸ seedBall_transfer_subset G hz2 (j - 1) hx
              have hxu : x ≠ u := fun heq => notMem_seedBall_transfer G huR (j - 1) (heq ▸ hx)
              exact Finset.mem_erase.2 ⟨hxu, hxX⟩
            have hY'_sub : seedBall G' R j ⊆ Y.erase u := by
              intro x hx
              have hxY : x ∈ Y := hY_eq ▸ seedBall_transfer_subset G hz2 j hx
              have hxu : x ≠ u := fun heq => notMem_seedBall_transfer G huR j (heq ▸ hx)
              exact Finset.mem_erase.2 ⟨hxu, hxY⟩
            have hdeg' : ∀ x ∈ seedBall G' R (j - 1), δ ≤ wOutDeg G' w' x := by
              intro x hx
              have hx_er := hX'_sub hx
              exact le_trans (hdeg x (Finset.mem_erase.1 hx_er).2)
                (wOutDeg_le_transfer G (fun v => le_trans zero_le_one (hw v))
                  huz hzu (Finset.mem_erase.1 hx_er).1)
            have hcard_lt : (seedBall G' R (j - 1)).card < m := by
              rw [← hXcard_eq]
              exact lt_of_le_of_lt (Finset.card_le_card hX'_sub) (Finset.card_erase_lt_of_mem huX)
            have hIH := ih_m _ hcard_lt G' hQ' w' hw' R s hs_pos hs_δ hs_R' hdeg' rfl
            have hY'_le : wSet w' (seedBall G' R j) ≤ wSet w Y := by
              calc
                wSet w' (seedBall G' R j) ≤ wSet w' (Y.erase u) :=
                  wSet_mono_dp hY'_sub fun v _ => le_trans zero_le_one (hw' v)
                _ = wSet w Y := wSet_transfer_erase_eq w (hXY huX) hzY huz
            linarith
        -- Step 9: Cardinality count `|B_γ| ≥ 2γ` contradicts `w(B_γ) < 2γ`.
        have hBγ_card_ge : 2 * γ ≤ (B γ).card := by
          have hcard_ind : ∀ k : ℕ, 1 ≤ k → k ≤ γ → 2 * k ≤ (B k).card := by
            intro k
            induction k with
            | zero => omega
            | succ k' ih_k =>
              intro _ hkγ
              cases k' with
              | zero =>
                have hB0 : (B 0).card = 1 := by simp [B, backBall, hcX]
                have hW1 : 1 ≤ (W 1).card := Finset.card_pos.2 hW1_ne
                have h1 : (B 1).card = (B 0).card + (W 1).card := card_backBall_succ G X c 0
                change 2 * 1 ≤ (B 1).card
                omega
              | succ k'' =>
                have hprev := ih_k (by omega) (by omega)
                have hW := hWh_ge2 (k'' + 2) (by omega) hkγ
                have h1 : (B (k'' + 2)).card = (B (k'' + 1)).card + (W (k'' + 2)).card :=
                  card_backBall_succ G X c (k'' + 1)
                change 2 * (k'' + 2) ≤ (B (k'' + 2)).card
                omega
          exact hcard_ind γ hγ1 le_rfl
        have hBγ_w_ge : 2 * (γ : ℝ) ≤ wSet w (B γ) := by
          have h1 : ((B γ).card : ℝ) ≤ wSet w (B γ) := card_le_wSet_of_one_le fun v _ => hw v
          have h2 : 2 * (γ : ℝ) ≤ ((B γ).card : ℝ) := by exact_mod_cast hBγ_card_ge
          linarith
        linarith

theorem realWeighted_diagonal_ball_growth_allQ (G : Digraph V) {q : ℕ}
    (hq : 1 ≤ q) (hQ : QFree G q) {w : V → ℝ} (hw : ∀ v, (1 : ℝ) ≤ w v) {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ (q : ℝ)) (hdeg : ∀ v, δ ≤ wOutDeg G w v) :
    ∀ o : V, ∀ j : ℕ, 1 ≤ j → j ≤ q → δ ≤ 2 * ((q - j + 1 : ℕ) : ℝ) →
      (j : ℝ) * δ ≤ wSet w (puncturedOutBall G o j) := by
  intro o j hj1 hjq h2j
  have h2 : j = 1 ∨ δ ≤ 2 * ((q - j + 2 : ℕ) : ℝ) := by
    right
    have hle : ((q - j + 1 : ℕ) : ℝ) ≤ ((q - j + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
    linarith
  have hloc := realWeighted_local_seedBall_diagonal_allQ hq hδ_pos hδ_le j hj1 hjq h2
    G hQ w hw (G.outN {o}) δ hδ_pos le_rfl (hdeg o) (fun u _ => hdeg u)
  rw [seedBall_outN_eq_puncturedOutBall hQ o hjq, min_eq_left h2j] at hloc
  have hj_cast : (j : ℝ) = ((j - 1 : ℕ) : ℝ) + 1 := by
    have : j = (j - 1) + 1 := by omega
    exact_mod_cast this
  rw [hj_cast, add_mul, one_mul]
  linarith

theorem realWeighted_diagonal_order_secondMoment_allQ [Nonempty V] (G : Digraph V) {q : ℕ}
    (hq : 1 ≤ q) (hQ : QFree G q) {w : V → ℝ} (hw : ∀ v, (1 : ℝ) ≤ w v) {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ (q : ℝ)) (hdeg : ∀ v, δ ≤ wOutDeg G w v) :
    (q : ℝ) * δ + (∑ v : V, (w v) ^ 2) / totalWeight w ≤ totalWeight w := by
  have hW_pos : 0 < totalWeight w := by
    have hcard : (Fintype.card V : ℝ) ≤ totalWeight w := by
      simpa [totalWeight] using card_le_wSet_of_one_le (S := Finset.univ) (fun v _ => hw v)
    have hc : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos (α := V)
    linarith
  refine realWeighted_order_secondMoment_of_halfRadius G hq hQ
    (fun v => le_trans zero_le_one (hw v)) hW_pos fun o j hj1 hjl => ?_
  have hjq : j ≤ q := by omega
  have h2j : δ ≤ 2 * ((q - j + 1 : ℕ) : ℝ) := by
    have hnat : q ≤ 2 * (q - j + 1) := by omega
    have hcast : (q : ℝ) ≤ 2 * ((q - j + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  exact realWeighted_diagonal_ball_growth_allQ G hq hQ hw hδ_pos hδ_le hdeg o j hj1 hjq h2j

theorem realWeighted_diagonal_order_add_one_allQ [Nonempty V] (G : Digraph V) {q : ℕ}
    (hq : 1 ≤ q) (hQ : QFree G q) {w : V → ℝ} (hw : ∀ v, (1 : ℝ) ≤ w v) {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ (q : ℝ)) (hdeg : ∀ v, δ ≤ wOutDeg G w v) :
    (q : ℝ) * δ + 1 ≤ totalWeight w :=
  realWeighted_order_add_one_of_secondMoment hw
    (realWeighted_diagonal_order_secondMoment_allQ G hq hQ hw hδ_pos hδ_le hdeg)

end BS4

section LCC
variable {V : Type*} [Fintype V]

lemma nat_add_mod_left_inj {m a b c : ℕ} (hb : b < m) (hc : c < m)
    (h : (a + b) % m = (a + c) % m) : b = c := by
  have hm : 0 < m := by omega
  let a' : ℕ := a % m
  have ha : a' < m := Nat.mod_lt a hm
  have h1 : (a' + b) % m = (a' + c) % m := by
    dsimp only [a']
    simpa [Nat.add_mod, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hc] using h
  by_cases h1lt : a' + b < m <;> by_cases h2lt : a' + c < m
  · rw [Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt h2lt] at h1; omega
  · rw [Nat.mod_eq_of_lt h1lt,
      show a' + c = (a' + c - m) + m by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h1; omega
  · rw [Nat.mod_eq_of_lt h2lt,
      show a' + b = (a' + b - m) + m by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h1; omega
  · rw [show a' + b = (a' + b - m) + m by omega,
      show a' + c = (a' + c - m) + m by omega,
      Nat.add_mod_right, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega

def IsDirCycleSet (G : Digraph V) (m : ℕ) (T : Finset V) : Prop :=
  1 ≤ m ∧ T.card = m ∧
    ∃ f : Fin m → V, Function.Injective f ∧ (∀ i : Fin m, f i ∈ T) ∧
      ∀ i : Fin m, G.adj (f i) (f ⟨(i.1 + 1) % m, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le i.1) i.2)⟩)

omit [Fintype V] in

lemma isDirCycleSet_image_eq {m : ℕ} {T : Finset V} {f : Fin m → V}
    (hcard : T.card = m) (hinj : Function.Injective f) (hmem : ∀ i : Fin m, f i ∈ T) :
    Finset.univ.image f = T := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    rcases Finset.mem_image.1 hx with ⟨i, _, rfl⟩
    exact hmem i
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_fin, hcard]

omit [Fintype V] in

lemma isDirCycleSet_surj {m : ℕ} {T : Finset V} {f : Fin m → V}
    (hcard : T.card = m) (hinj : Function.Injective f) (hmem : ∀ i : Fin m, f i ∈ T)
    {x : V} (hx : x ∈ T) :
    ∃ i : Fin m, f i = x := by
  have hx' : x ∈ Finset.univ.image f := (isDirCycleSet_image_eq hcard hinj hmem).symm ▸ hx
  rcases Finset.mem_image.1 hx' with ⟨i, _, hi⟩
  exact ⟨i, hi⟩

omit [Fintype V] in

lemma isDirCycleSet_walk_along {G : Digraph V} {m : ℕ} (hm : 1 ≤ m) {f : Fin m → V}
    (hadj : ∀ i : Fin m, G.adj (f i) (f ⟨(i.1 + 1) % m, Nat.mod_lt _ hm⟩)) :
    ∀ (d : ℕ) (i : Fin m),
      ReachIn G d (f i) (f ⟨(i.1 + d) % m, Nat.mod_lt _ hm⟩) := by
  intro d
  induction d with
  | zero =>
    intro i
    change f i = f ⟨(i.1 + 0) % m, _⟩
    congr 1
    apply Fin.ext
    simp [Nat.mod_eq_of_lt i.2]
  | succ d ih =>
    intro i
    let nxt : Fin m := ⟨(i.1 + 1) % m, Nat.mod_lt _ hm⟩
    have hstep : G.adj (f i) (f nxt) := hadj i
    have hrest := ih nxt
    have heq : (⟨(nxt.1 + d) % m, Nat.mod_lt _ hm⟩ : Fin m) =
        ⟨(i.1 + (d + 1)) % m, Nat.mod_lt _ hm⟩ := by
      apply Fin.ext
      dsimp only [nxt]
      rw [Nat.mod_add_mod, show i.1 + 1 + d = i.1 + (d + 1) by omega]
    rw [heq] at hrest
    exact ⟨f nxt, hstep, hrest⟩

omit [Fintype V] in

lemma isDirCycleSet_chordless {G : Digraph V} {q : ℕ} (hQ : QFree G q)
    {f : Fin (q + 1) → V}
    (hadj : ∀ i : Fin (q + 1),
      G.adj (f i) (f ⟨(i.1 + 1) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩))
    {i j : Fin (q + 1)} (hij : G.adj (f i) (f j)) :
    j.1 = (i.1 + 1) % (q + 1) := by
  let r : ℕ := (i.1 + (q + 1) - j.1) % (q + 1)
  have hr_lt : r < q + 1 := Nat.mod_lt _ (Nat.succ_pos q)
  have hwalk := isDirCycleSet_walk_along (Nat.succ_pos q) hadj r j
  have hmod : (j.1 + r) % (q + 1) = i.1 := by
    dsimp only [r]
    rw [Nat.add_mod_mod]
    have hsum : j.1 + (i.1 + (q + 1) - j.1) = i.1 + (q + 1) := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
  have hend : (⟨(j.1 + r) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩ : Fin (q + 1)) = i :=
    Fin.ext hmod
  rw [hend] at hwalk
  have hcyc : ReachIn G (r + 1) (f i) (f i) := ⟨f j, hij, hwalk⟩
  have hr_ge : q ≤ r := by
    by_contra hlt
    exact hQ (r + 1) (by omega) (by omega) ⟨f i, hcyc⟩
  have hr_eq : r = q := by omega
  dsimp only [r] at hr_eq
  by_cases hji : j.1 ≤ i.1
  · have h1 : (i.1 + (q + 1) - j.1) = (i.1 - j.1) + (q + 1) := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hr_eq
    have hi : i.1 = q := by omega
    have hj : j.1 = 0 := by omega
    simp [hi, hj]
  · have h1 : i.1 + (q + 1) - j.1 < q + 1 := by omega
    rw [Nat.mod_eq_of_lt h1] at hr_eq
    have hj : j.1 = i.1 + 1 := by omega
    rw [hj, Nat.mod_eq_of_lt (by omega)]

omit [Fintype V] in

lemma reachIn_closed_to_fun {G : Digraph V} {m : ℕ} (hm : 1 ≤ m) {v₀ : V}
    (h : ReachIn G m v₀ v₀) :
    ∃ f : Fin m → V, ∀ i : Fin m, G.adj (f i) (f ⟨(i.1 + 1) % m, Nat.mod_lt _ hm⟩) := by
  have hseq : ∀ k : ℕ, ∀ u w : V, ReachIn G k u w →
      ∃ g : ℕ → V, g 0 = u ∧ g k = w ∧ ∀ j < k, G.adj (g j) (g (j + 1)) := by
    intro k
    induction k with
    | zero =>
      intro u w h0
      exact ⟨fun _ => u, rfl, h0, fun _ hj => by omega⟩
    | succ k ih =>
      intro u w ⟨z, huz, hzw⟩
      rcases ih z w hzw with ⟨g', hg0, hgk, hstep⟩
      refine ⟨fun j => if j = 0 then u else g' (j - 1), by simp, by simp [hgk], ?_⟩
      intro j hj
      cases j with
      | zero => simpa [hg0] using huz
      | succ j' =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        exact hstep j' (by omega)
  rcases hseq m v₀ v₀ h with ⟨g, hg0, hgm, hstep⟩
  refine ⟨fun i => g i.1, fun i => ?_⟩
  by_cases hlast : i.1 + 1 = m
  · have hmod : (i.1 + 1) % m = 0 := by rw [hlast, Nat.mod_self]
    have hgi := hstep i.1 i.2
    rw [hlast, hgm, ← hg0] at hgi
    simpa [hmod] using hgi
  · have hlt : i.1 + 1 < m := by omega
    have hmod : (i.1 + 1) % m = i.1 + 1 := Nat.mod_eq_of_lt hlt
    simpa [hmod] using hstep i.1 i.2

lemma isDirCycleSet_of_no_source_card_le_succ {G : Digraph V} {q : ℕ} (hQ : QFree G q)
    {R : Finset V} (hne : R.Nonempty) (hcard : R.card ≤ q + 1)
    (hnosrc : ∀ x ∈ R, ∃ y ∈ R, G.adj y x) :
    R.card = q + 1 ∧ IsDirCycleSet G (q + 1) R := by
  have : Nonempty {v : V // v ∈ R} := hne.to_subtype
  have hSF : (G.induce R).op.SinkFree := by
    intro ⟨x, hx⟩
    rcases hnosrc x hx with ⟨y, hy, hyx⟩
    exact ⟨⟨y, hy⟩, hyx⟩
  have hQind : QFree (G.induce R) q := qFree_induce hQ R
  have hQop : QFree (G.induce R).op q := (qFree_op_iff (G.induce R) q).2 hQind
  have hgt : q < R.card := by
    have h := qFree_lt_card_of_sinkFree (G.induce R).op hSF hQop
    rwa [Fintype.card_coe] at h
  have hRcard : R.card = q + 1 := by omega
  rcases exists_cycle_le_card_of_sinkFree (G.induce R).op hSF with ⟨m, hm1, hmle, hcyc_op⟩
  rw [Fintype.card_coe, hRcard] at hmle
  have hcyc : HasCycleOfLen (G.induce R) m := (hasCycleOfLen_op_iff (G.induce R) m).1 hcyc_op
  have hm_eq : m = q + 1 := by
    by_contra hne_m
    exact hQind m hm1 (by omega) hcyc
  subst hm_eq
  rcases hcyc with ⟨v₀, hv₀⟩
  rcases reachIn_closed_to_fun (Nat.succ_pos q) hv₀ with ⟨f₀, hf₀⟩
  let f : Fin (q + 1) → V := fun i => (f₀ i).1
  have hmem : ∀ i : Fin (q + 1), f i ∈ R := fun i => (f₀ i).2
  have hadj : ∀ i : Fin (q + 1),
      G.adj (f i) (f ⟨(i.1 + 1) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩) := fun i => hf₀ i
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne_ij
    have hval : i.1 ≠ j.1 := fun h => hne_ij (Fin.ext h)
    rcases lt_or_gt_of_ne hval with hlt | hgt
    · let d : ℕ := j.1 - i.1
      have hwalk := isDirCycleSet_walk_along (Nat.succ_pos q) hadj d i
      have hmod : (⟨(i.1 + d) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩ : Fin (q + 1)) = j := by
        apply Fin.ext
        change (i.1 + d) % (q + 1) = j.1
        rw [show i.1 + d = j.1 by omega, Nat.mod_eq_of_lt j.2]
      rw [hmod, ← hij] at hwalk
      exact hQ d (by omega) (by omega) ⟨f i, hwalk⟩
    · let d : ℕ := i.1 - j.1
      have hwalk := isDirCycleSet_walk_along (Nat.succ_pos q) hadj d j
      have hmod : (⟨(j.1 + d) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩ : Fin (q + 1)) = i := by
        apply Fin.ext
        change (j.1 + d) % (q + 1) = i.1
        rw [show j.1 + d = i.1 by omega, Nat.mod_eq_of_lt i.2]
      rw [hmod, hij] at hwalk
      exact hQ d (by omega) (by omega) ⟨f j, hwalk⟩
  exact ⟨hRcard, Nat.succ_pos q, hRcard, f, hinj, hmem, hadj⟩

noncomputable def cycleCharge (G : Digraph V) (w : V → ℝ) (δ : ℝ) (T : Finset V) : ℝ :=
  2 * δ - wSet w T - wSet w (outBoundary G T)

def IsLightCycle (G : Digraph V) (w : V → ℝ) (q : ℕ) (δ : ℝ) (T : Finset V) : Prop :=
  IsDirCycleSet G (q + 1) T ∧ (∀ x ∈ T, δ ≤ wOutDeg G w x) ∧ 0 < cycleCharge G w δ T

lemma isDirCycleSet_outN_subset {G : Digraph V} {q : ℕ} (hQ : QFree G q)
    {T : Finset V} {f : Fin (q + 1) → V}
    (hcard : T.card = q + 1) (hinj : Function.Injective f) (hmem : ∀ i, f i ∈ T)
    (hadj : ∀ i : Fin (q + 1),
      G.adj (f i) (f ⟨(i.1 + 1) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩))
    (i : Fin (q + 1)) :
    G.outN {f i} ⊆ insert (f ⟨(i.1 + 1) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩) (outBoundary G T) := by
  intro y hy
  rcases G.mem_outN.1 hy with ⟨u, hu, huy⟩
  rw [Finset.mem_singleton] at hu
  have hiy : G.adj (f i) y := hu ▸ huy
  by_cases hyT : y ∈ T
  · rcases isDirCycleSet_surj hcard hinj hmem hyT with ⟨j, rfl⟩
    have hj := isDirCycleSet_chordless hQ hadj hiy
    have hjeq : j = ⟨(i.1 + 1) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩ := Fin.ext hj
    rw [hjeq]
    exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (mem_outBoundary.2 ⟨hyT, f i, hmem i, hiy⟩)

lemma isLightCycle_wSet_ge {G : Digraph V} {w : V → ℝ} {q : ℕ} {δ : ℝ} {T : Finset V}
    (hw : ∀ v, (1 : ℝ) ≤ w v) (hL : IsLightCycle G w q δ T) :
    ((q + 1 : ℕ) : ℝ) ≤ wSet w T := by
  have h1 : (T.card : ℝ) ≤ wSet w T := card_le_wSet_of_one_le fun v _ => hw v
  rw [hL.1.2.1] at h1
  exact h1

lemma isLightCycle_mem_weight_ge {G : Digraph V} {w : V → ℝ} {q : ℕ} {δ : ℝ} {T : Finset V}
    (hQ : QFree G q) (hw : ∀ v, (1 : ℝ) ≤ w v) (hL : IsLightCycle G w q δ T) :
    ∀ x ∈ T, δ - wSet w (outBoundary G T) ≤ w x := by
  rcases hL with ⟨⟨_, hcard, f, hinj, hmem, hadj⟩, hdeg, _⟩
  intro x hxT
  rcases isDirCycleSet_surj hcard hinj hmem hxT with ⟨j, rfl⟩
  let i : Fin (q + 1) := ⟨(j.1 + q) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩
  have hsucc : (⟨(i.1 + 1) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩ : Fin (q + 1)) = j := by
    apply Fin.ext
    dsimp only [i]
    rw [Nat.mod_add_mod, show j.1 + q + 1 = j.1 + (q + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
  have hsub := isDirCycleSet_outN_subset hQ hcard hinj hmem hadj i
  rw [hsucc] at hsub
  have hnotB : f j ∉ outBoundary G T := fun h => (mem_outBoundary.1 h).1 (hmem j)
  have hle : wOutDeg G w (f i) ≤ w (f j) + wSet w (outBoundary G T) := by
    have h1 := wSet_mono_dp hsub (fun v _ => le_trans zero_le_one (hw v))
    unfold wOutDeg
    unfold wSet at h1 ⊢
    rwa [Finset.sum_insert hnotB] at h1
  linarith [hdeg (f i) (hmem i)]

lemma isLightCycle_v_le_avg {G : Digraph V} {w : V → ℝ} {q : ℕ} {δ : ℝ} {T : Finset V}
    (hQ : QFree G q) (hw : ∀ v, (1 : ℝ) ≤ w v) (hL : IsLightCycle G w q δ T) :
    ((q + 1 : ℕ) : ℝ) * (δ - wSet w (outBoundary G T)) ≤ wSet w T := by
  have hpt := isLightCycle_mem_weight_ge hQ hw hL
  have hsum : ∑ _x ∈ T, (δ - wSet w (outBoundary G T)) ≤ ∑ x ∈ T, w x :=
    Finset.sum_le_sum hpt
  rw [Finset.sum_const, nsmul_eq_mul, hL.1.2.1] at hsum
  exact hsum

omit [Fintype V] in

lemma isLightCycle_mem_weight_le_sub_q {w : V → ℝ} {q : ℕ} {T : Finset V}
    (hw : ∀ v, (1 : ℝ) ≤ w v) (hcard : T.card = q + 1) {x : V} (hx : x ∈ T) :
    w x ≤ wSet w T - (q : ℝ) := by
  have her : (T.erase x).card = q := by rw [Finset.card_erase_of_mem hx, hcard]; omega
  have h1 : (q : ℝ) ≤ wSet w (T.erase x) := by
    have := card_le_wSet_of_one_le (w := w) (S := T.erase x) (fun v _ => hw v)
    rwa [her] at this
  have h2 : wSet w T = w x + wSet w (T.erase x) := by
    unfold wSet
    exact (Finset.add_sum_erase T w hx).symm
  linarith

lemma isLightCycle_common_exits {G : Digraph V} {w : V → ℝ} {q : ℕ} {δ : ℝ} {T : Finset V}
    (hQ : QFree G q) (hw : ∀ v, (1 : ℝ) ≤ w v) (hδ_le : δ ≤ ((q + 1 : ℕ) : ℝ))
    (hL : IsLightCycle G w q δ T) :
    ∀ x ∈ T, outBoundary G T ⊆ G.outN {x} := by
  rcases hL with ⟨⟨_, hcard, f, hinj, hmem, hadj⟩, hdeg, hpos⟩
  unfold cycleCharge at hpos
  intro x hxT y hyB
  by_contra hny
  rcases isDirCycleSet_surj hcard hinj hmem hxT with ⟨i, rfl⟩
  let s : V := f ⟨(i.1 + 1) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩
  have hsT : s ∈ T := hmem _
  have hsub : G.outN {f i} ⊆ insert s ((outBoundary G T).erase y) := by
    intro z hz
    have hz1 := isDirCycleSet_outN_subset hQ hcard hinj hmem hadj i hz
    rcases Finset.mem_insert.1 hz1 with rfl | hzB
    · exact Finset.mem_insert_self _ _
    · refine Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨?_, hzB⟩)
      rintro rfl
      exact hny hz
  have hs_not_er : s ∉ (outBoundary G T).erase y := fun h =>
    (mem_outBoundary.1 (Finset.mem_erase.1 h).2).1 hsT
  have hle : wOutDeg G w (f i) ≤ w s + wSet w ((outBoundary G T).erase y) := by
    have h1 := wSet_mono_dp hsub (fun v _ => le_trans zero_le_one (hw v))
    unfold wOutDeg
    unfold wSet at h1 ⊢
    rwa [Finset.sum_insert hs_not_er] at h1
  have her_eq : wSet w (outBoundary G T) = w y + wSet w ((outBoundary G T).erase y) := by
    unfold wSet
    exact (Finset.add_sum_erase _ w hyB).symm
  have hws : w s ≤ wSet w T - (q : ℝ) := isLightCycle_mem_weight_le_sub_q hw hcard hsT
  have hwy : (1 : ℝ) ≤ w y := hw y
  have hq1 : ((q + 1 : ℕ) : ℝ) = (q : ℝ) + 1 := by push_cast; ring
  linarith [hdeg (f i) (hmem i)]

lemma isLightCycle_strict_slack {G : Digraph V} {w : V → ℝ} {q : ℕ} {δ : ℝ} {T : Finset V}
    (hQ : QFree G q) (hw : ∀ v, (1 : ℝ) ≤ w v) (hδ_le : δ ≤ ((q + 1 : ℕ) : ℝ))
    (hL : IsLightCycle G w q δ T) :
    ∀ x ∈ T, wOutDeg G w x < δ + 1 := by
  rcases hL with ⟨⟨_, hcard, f, hinj, hmem, hadj⟩, _, hpos⟩
  unfold cycleCharge at hpos
  intro x hxT
  rcases isDirCycleSet_surj hcard hinj hmem hxT with ⟨i, rfl⟩
  let s : V := f ⟨(i.1 + 1) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩
  have hsub := isDirCycleSet_outN_subset hQ hcard hinj hmem hadj i
  have hs_notB : s ∉ outBoundary G T := fun h => (mem_outBoundary.1 h).1 (hmem _)
  have hle : wOutDeg G w (f i) ≤ w s + wSet w (outBoundary G T) := by
    have h1 := wSet_mono_dp hsub (fun v _ => le_trans zero_le_one (hw v))
    unfold wOutDeg
    unfold wSet at h1 ⊢
    rwa [Finset.sum_insert hs_notB] at h1
  have hws : w s ≤ wSet w T - (q : ℝ) := isLightCycle_mem_weight_le_sub_q hw hcard (hmem _)
  have hq1 : ((q + 1 : ℕ) : ℝ) = (q : ℝ) + 1 := by push_cast; ring
  linarith

lemma isLightCycle_mem_weight_lt_two {G : Digraph V} {w : V → ℝ} {q : ℕ} {δ : ℝ} {T : Finset V}
    (hq : 1 ≤ q) (hQ : QFree G q) (hw : ∀ v, (1 : ℝ) ≤ w v) (hδ_le : δ ≤ ((q + 1 : ℕ) : ℝ))
    (hL : IsLightCycle G w q δ T) :
    ∀ x ∈ T, w x < 2 := by
  intro x hxT
  let b := wSet w (outBoundary G T)
  let v := δ - b
  have hpos : 0 < 2 * δ - wSet w T - b := hL.2.2
  have hq1 : ((q + 1 : ℕ) : ℝ) = (q : ℝ) + 1 := by push_cast; ring
  have hcard : T.card = q + 1 := hL.1.2.1
  by_cases hv1 : 1 ≤ v
  · have hge := isLightCycle_mem_weight_ge hQ hw hL
    have her : (T.erase x).card = q := by rw [Finset.card_erase_of_mem hxT, hcard]; omega
    have hsum : (q : ℝ) * v ≤ wSet w (T.erase x) := by
      have h1 : ∑ _y ∈ T.erase x, v ≤ ∑ y ∈ T.erase x, w y :=
        Finset.sum_le_sum fun y hy => hge y (Finset.mem_erase.1 hy).2
      rw [Finset.sum_const, nsmul_eq_mul, her] at h1
      exact h1
    have hT : wSet w T = w x + wSet w (T.erase x) := by
      unfold wSet; exact (Finset.add_sum_erase T w hxT).symm
    have hq_ge : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    nlinarith
  · have hws : w x ≤ wSet w T - (q : ℝ) := isLightCycle_mem_weight_le_sub_q hw hcard hxT
    linarith

lemma isLightCycle_charge_le {G : Digraph V} {w : V → ℝ} {q : ℕ} {δ : ℝ} {T : Finset V}
    (hQ : QFree G q) (hw : ∀ v, (1 : ℝ) ≤ w v) (hL : IsLightCycle G w q δ T) :
    cycleCharge G w δ T ≤ δ - (q : ℝ) := by
  have hTne : T.Nonempty := Finset.card_pos.1 (by rw [hL.1.2.1]; omega)
  rcases hTne with ⟨x, hxT⟩
  have hvx : δ - wSet w (outBoundary G T) ≤ w x := isLightCycle_mem_weight_ge hQ hw hL x hxT
  have hwx : w x ≤ wSet w T - (q : ℝ) := isLightCycle_mem_weight_le_sub_q hw hL.1.2.1 hxT
  unfold cycleCharge
  linarith

lemma isLightCycle_charge_le_one {G : Digraph V} {w : V → ℝ} {q : ℕ} {δ : ℝ} {T : Finset V}
    (hQ : QFree G q) (hw : ∀ v, (1 : ℝ) ≤ w v) (hδ_le : δ ≤ ((q + 1 : ℕ) : ℝ))
    (hL : IsLightCycle G w q δ T) :
    cycleCharge G w δ T ≤ 1 := by
  have h := isLightCycle_charge_le hQ hw hL
  have hq1 : ((q + 1 : ℕ) : ℝ) = (q : ℝ) + 1 := by push_cast; ring
  linarith

lemma isLightCycle_boundary_pos {G : Digraph V} {w : V → ℝ} {q : ℕ} {δ : ℝ} {T : Finset V}
    (hq : 1 ≤ q) (hQ : QFree G q) (hw : ∀ v, (1 : ℝ) ≤ w v) (hδ_pos : 0 < δ)
    (hL : IsLightCycle G w q δ T) :
    0 < wSet w (outBoundary G T) := by
  by_contra hle
  push Not at hle
  have hnn : 0 ≤ wSet w (outBoundary G T) := wSet_nonneg (fun v => le_trans zero_le_one (hw v)) (outBoundary G T)
  have hb0 : wSet w (outBoundary G T) = 0 := le_antisymm hle hnn
  have havg := isLightCycle_v_le_avg hQ hw hL
  rw [hb0, sub_zero] at havg
  have hpos : 0 < 2 * δ - wSet w T - wSet w (outBoundary G T) := hL.2.2
  rw [hb0, sub_zero] at hpos
  have hq2 : (2 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by
    have : 2 ≤ q + 1 := by omega
    exact_mod_cast this
  nlinarith

lemma isLightCycle_boundary_lt_delta {G : Digraph V} {w : V → ℝ} {q : ℕ} {δ : ℝ} {T : Finset V}
    (hw : ∀ v, (1 : ℝ) ≤ w v) (hδ_le : δ ≤ ((q + 1 : ℕ) : ℝ))
    (hL : IsLightCycle G w q δ T) :
    wSet w (outBoundary G T) < δ := by
  have ht := isLightCycle_wSet_ge hw hL
  have hpos : 0 < 2 * δ - wSet w T - wSet w (outBoundary G T) := hL.2.2
  linarith

theorem lightCycle_disjoint {G : Digraph V} {w : V → ℝ} {q : ℕ} {δ : ℝ} {T₁ T₂ : Finset V}
    (hq : 2 ≤ q) (hQ : QFree G q) (hw : ∀ v, (1 : ℝ) ≤ w v) (hδ_le : δ ≤ ((q + 1 : ℕ) : ℝ))
    (hL₁ : IsLightCycle G w q δ T₁) (hL₂ : IsLightCycle G w q δ T₂) (hne : T₁ ≠ T₂) :
    Disjoint T₁ T₂ := by
  rw [Finset.disjoint_left]
  intro v₀ hv₀1 hv₀2
  rcases hL₁.1 with ⟨_, hcard1, f₁, hinj1, hmem1, hadj1⟩
  rcases hL₂.1 with ⟨_, hcard2, f₂, hinj2, hmem2, hadj2⟩
  have hnot_sub : ¬ T₁ ⊆ T₂ := fun hsub =>
    hne (Finset.eq_of_subset_of_card_le hsub (by rw [hcard1, hcard2]))
  rcases isDirCycleSet_surj hcard1 hinj1 hmem1 hv₀1 with ⟨i₀, hi₀⟩
  -- Find a shared vertex `x = f₁ idx ∈ T₁ ∩ T₂` whose `T₁`-successor `y₁` lies outside `T₂`.
  have hex_out : ∃ r : ℕ, f₁ ⟨(i₀.1 + r) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩ ∉ T₂ := by
    by_contra hall
    push Not at hall
    apply hnot_sub
    intro z hz1
    rcases isDirCycleSet_surj hcard1 hinj1 hmem1 hz1 with ⟨k, rfl⟩
    let r : ℕ := (k.1 + (q + 1) - i₀.1) % (q + 1)
    have hmod : (⟨(i₀.1 + r) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩ : Fin (q + 1)) = k := by
      apply Fin.ext
      dsimp only [r]
      rw [Nat.add_mod_mod]
      have : i₀.1 + (k.1 + (q + 1) - i₀.1) = k.1 + (q + 1) := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt k.2]
    simpa [hmod] using hall r
  let r₀ := Nat.find hex_out
  have hr₀_not : f₁ ⟨(i₀.1 + r₀) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩ ∉ T₂ :=
    Nat.find_spec hex_out
  have hr₀_pos : 1 ≤ r₀ := by
    by_contra h0
    have hr0 : r₀ = 0 := by omega
    have hmod : (⟨(i₀.1 + r₀) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩ : Fin (q + 1)) = i₀ := by
      apply Fin.ext; simp [hr0, Nat.mod_eq_of_lt i₀.2]
    rw [hmod, hi₀] at hr₀_not
    exact hr₀_not hv₀2
  let idx : Fin (q + 1) := ⟨(i₀.1 + (r₀ - 1)) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩
  have hidx_in2 : f₁ idx ∈ T₂ := by
    by_contra hnot
    exact Nat.find_min hex_out (by omega : r₀ - 1 < r₀) hnot
  let idx1 : Fin (q + 1) := ⟨(idx.1 + 1) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩
  have hidx1_eq : idx1 = ⟨(i₀.1 + r₀) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩ := by
    apply Fin.ext
    dsimp only [idx1, idx]
    rw [Nat.mod_add_mod, show i₀.1 + (r₀ - 1) + 1 = i₀.1 + r₀ by omega]
  have hy1_not2 : f₁ idx1 ∉ T₂ := hidx1_eq.symm ▸ hr₀_not
  have hx_y1 : G.adj (f₁ idx) (f₁ idx1) := hadj1 idx
  have hy1_B2 : f₁ idx1 ∈ outBoundary G T₂ :=
    mem_outBoundary.2 ⟨hy1_not2, f₁ idx, hidx_in2, hx_y1⟩
  -- Every vertex in `T₂` sees `y₁ = f₁ idx1`.
  have hall_T2_y1 : ∀ u ∈ T₂, G.adj u (f₁ idx1) := fun u hu2 => by
    have huO := isLightCycle_common_exits hQ hw hδ_le hL₂ u hu2 hy1_B2
    rcases G.mem_outN.1 huO with ⟨z, hz, hzy⟩
    rw [Finset.mem_singleton] at hz
    exact hz ▸ hzy
  -- Hence `f₁ idx` is the ONLY shared vertex of `T₁` and `T₂`.
  have huniq_shared : ∀ u ∈ T₁, u ∈ T₂ → u = f₁ idx := by
    intro u hu1 hu2
    rcases isDirCycleSet_surj hcard1 hinj1 hmem1 hu1 with ⟨k, rfl⟩
    have hky1 : G.adj (f₁ k) (f₁ idx1) := hall_T2_y1 (f₁ k) hu2
    have hch := isDirCycleSet_chordless hQ hadj1 hky1
    dsimp only [idx1] at hch
    have hmod_eq : (1 + k.1) % (q + 1) = (1 + idx.1) % (q + 1) := by
      rw [show 1 + k.1 = k.1 + 1 by omega, show 1 + idx.1 = idx.1 + 1 by omega]
      exact hch.symm
    have hk_eq : k.1 = idx.1 := nat_add_mod_left_inj k.2 idx.2 hmod_eq
    exact congrArg f₁ (Fin.ext hk_eq)
  -- Take the `T₂`-successor `y₂` of `f₁ idx`.
  rcases isDirCycleSet_surj hcard2 hinj2 hmem2 hidx_in2 with ⟨j₂, hj₂⟩
  let y₂ : V := f₂ ⟨(j₂.1 + 1) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩
  have hy2_T2 : y₂ ∈ T₂ := hmem2 _
  have hx_y2 : G.adj (f₁ idx) y₂ := hj₂ ▸ hadj2 j₂
  have hy2_ne : y₂ ≠ f₁ idx := fun heq => G.loopless (f₁ idx) (heq ▸ hx_y2)
  have hy2_not1 : y₂ ∉ T₁ := fun hy2_1 => hy2_ne (huniq_shared y₂ hy2_1 hy2_T2)
  have hy2_B1 : y₂ ∈ outBoundary G T₁ :=
    mem_outBoundary.2 ⟨hy2_not1, f₁ idx, hmem1 idx, hx_y2⟩
  have hy1_y2 : G.adj (f₁ idx1) y₂ := by
    have hO := isLightCycle_common_exits hQ hw hδ_le hL₁ (f₁ idx1) (hmem1 idx1) hy2_B1
    rcases G.mem_outN.1 hO with ⟨z, hz, hzy⟩
    rw [Finset.mem_singleton] at hz
    exact hz ▸ hzy
  have hy2_y1 : G.adj y₂ (f₁ idx1) := hall_T2_y1 y₂ hy2_T2
  exact hQ 2 (by omega) hq ⟨f₁ idx1, ⟨y₂, hy1_y2, ⟨f₁ idx1, hy2_y1, rfl⟩⟩⟩

noncomputable def lightCharge (G : Digraph V) (w : V → ℝ) (q : ℕ) (δ : ℝ) (S : Finset V) : ℝ :=
  ∑ T ∈ S.powerset.filter (fun T => IsLightCycle G w q δ T), cycleCharge G w δ T

lemma lightCharge_nonneg (G : Digraph V) (w : V → ℝ) (q : ℕ) (δ : ℝ) (S : Finset V) :
    0 ≤ lightCharge G w q δ S :=
  Finset.sum_nonneg fun _ hT => le_of_lt (Finset.mem_filter.1 hT).2.2.2

lemma lightCharge_empty (G : Digraph V) (w : V → ℝ) (q : ℕ) (δ : ℝ) :
    lightCharge G w q δ ∅ = 0 := by
  unfold lightCharge
  have hfilt : (∅ : Finset V).powerset.filter (fun T => IsLightCycle G w q δ T) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro T hT
    rcases Finset.mem_filter.1 hT with ⟨hsub, hL⟩
    rw [Finset.mem_powerset, Finset.subset_empty] at hsub
    subst hsub
    have hcard := hL.1.2.1
    simp at hcard
  rw [hfilt, Finset.sum_empty]

lemma lightCharge_mono (G : Digraph V) (w : V → ℝ) (q : ℕ) (δ : ℝ) {S₁ S₂ : Finset V}
    (h : S₁ ⊆ S₂) :
    lightCharge G w q δ S₁ ≤ lightCharge G w q δ S₂ := by
  unfold lightCharge
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ hT _ =>
    le_of_lt (Finset.mem_filter.1 hT).2.2.2
  intro T hT
  rcases Finset.mem_filter.1 hT with ⟨hsub, hL⟩
  exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Subset.trans (Finset.mem_powerset.1 hsub) h), hL⟩

lemma lightCharge_eq_zero_of_no_lightCycle (G : Digraph V) (w : V → ℝ) (q : ℕ) (δ : ℝ)
    (hno : ∀ T : Finset V, ¬ IsLightCycle G w q δ T) (S : Finset V) :
    lightCharge G w q δ S = 0 := by
  unfold lightCharge
  refine Finset.sum_eq_zero fun T hT => absurd (Finset.mem_filter.1 hT).2 (hno T)

lemma lightCharge_restrictOut (G : Digraph V) (w : V → ℝ) (q : ℕ) (δ : ℝ)
    {X S : Finset V} (hSX : S ⊆ X) :
    lightCharge (restrictOut G X) w q δ S = lightCharge G w q δ S := by
  have hT_eq : ∀ T : Finset V, T ⊆ S →
      (outBoundary (restrictOut G X) T = outBoundary G T) ∧
      (cycleCharge (restrictOut G X) w δ T = cycleCharge G w δ T) ∧
      (IsLightCycle (restrictOut G X) w q δ T ↔ IsLightCycle G w q δ T) := by
    intro T hTS
    have hTX : T ⊆ X := Subset.trans hTS hSX
    have hB : outBoundary (restrictOut G X) T = outBoundary G T := by
      ext y
      simp only [mem_outBoundary, restrictOut]
      constructor
      · rintro ⟨hyT, x, hxT, _, hxy⟩
        exact ⟨hyT, x, hxT, hxy⟩
      · rintro ⟨hyT, x, hxT, hxy⟩
        exact ⟨hyT, x, hxT, hTX hxT, hxy⟩
    have hch : cycleCharge (restrictOut G X) w δ T = cycleCharge G w δ T := by
      unfold cycleCharge; rw [hB]
    have hdeg_iff : (∀ x ∈ T, δ ≤ wOutDeg (restrictOut G X) w x) ↔ ∀ x ∈ T, δ ≤ wOutDeg G w x := by
      constructor <;> intro h x hx
      · rw [← restrictOut_wOutDeg_of_mem G X w (hTX hx)]; exact h x hx
      · rw [restrictOut_wOutDeg_of_mem G X w (hTX hx)]; exact h x hx
    have hcyc_iff : IsDirCycleSet (restrictOut G X) (q + 1) T ↔ IsDirCycleSet G (q + 1) T := by
      unfold IsDirCycleSet
      refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
      constructor <;> rintro ⟨f, hinj, hmem, hadj⟩ <;> refine ⟨f, hinj, hmem, fun i => ?_⟩
      · exact (hadj i).2
      · exact ⟨hTX (hmem i), hadj i⟩
    refine ⟨hB, hch, ?_⟩
    unfold IsLightCycle
    rw [hcyc_iff, hdeg_iff, hch]
  unfold lightCharge
  have hfilt :
      S.powerset.filter (fun T => IsLightCycle (restrictOut G X) w q δ T) =
        S.powerset.filter (fun T => IsLightCycle G w q δ T) := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_powerset]
    constructor <;> rintro ⟨hTS, hL⟩
    · exact ⟨hTS, (hT_eq T hTS).2.2.1 hL⟩
    · exact ⟨hTS, (hT_eq T hTS).2.2.2 hL⟩
  rw [hfilt]
  refine Finset.sum_congr rfl fun T hT => ?_
  exact (hT_eq T (Finset.mem_powerset.1 (Finset.mem_filter.1 hT).1)).2.1

theorem lightCharge_transfer_le {G : Digraph V} {w : V → ℝ} {q : ℕ} {δ : ℝ} {u z : V}
    (hq : 1 ≤ q) (hQ' : QFree (transferGraph G u z) q)
    (hw : ∀ v, (1 : ℝ) ≤ w v) (hδ_le : δ ≤ ((q + 1 : ℕ) : ℝ))
    (huz : u ≠ z) (hzu : ¬ G.adj z u)
    {S : Finset V} (huS : u ∉ S) (hdegS : ∀ x ∈ S, δ ≤ wOutDeg G w x) :
    lightCharge (transferGraph G u z) (transferWeight w u z) q δ S ≤
      lightCharge G w q δ S := by
  let G' := transferGraph G u z
  let w' := transferWeight w u z
  have hw' : ∀ v, (1 : ℝ) ≤ w' v := one_le_transferWeight hw u z
  have hlift : ∀ T ∈ S.powerset.filter (fun T => IsLightCycle G' w' q δ T),
      IsLightCycle G w q δ T ∧ cycleCharge G' w' δ T = cycleCharge G w δ T := by
    intro T hT
    rcases Finset.mem_filter.1 hT with ⟨hTS_pow, hL'⟩
    have hTS : T ⊆ S := Finset.mem_powerset.1 hTS_pow
    have huT : u ∉ T := fun h => huS (hTS h)
    have hzT : z ∉ T := by
      intro hz
      have hlt2 := isLightCycle_mem_weight_lt_two hq hQ' hw' hδ_le hL' z hz
      have hge2 : (2 : ℝ) ≤ w' z := by
        simp only [w', transferWeight, ↓reduceIte]
        linarith [hw z, hw u]
      linarith
    have hwT_eq : wSet w' T = wSet w T := by
      unfold wSet
      refine Finset.sum_congr rfl fun x hx => ?_
      have hxz : x ≠ z := fun heq => hzT (heq ▸ hx)
      have hxu : x ≠ u := fun heq => huT (heq ▸ hx)
      simp [w', transferWeight, hxz, hxu]
    have hcyc_old : IsDirCycleSet G (q + 1) T := by
      rcases hL'.1 with ⟨h1, hcard, f, hinj, hmem, hadj⟩
      refine ⟨h1, hcard, f, hinj, hmem, fun i => ?_⟩
      have h := hadj i
      have hne_z : f ⟨(i.1 + 1) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩ ≠ z :=
        fun heq => hzT (heq ▸ hmem _)
      rcases h with ⟨_, _, hold | ⟨heq, _, _⟩⟩
      · exact hold
      · exact absurd heq hne_z
    have hdeg_old : ∀ x ∈ T, δ ≤ wOutDeg G w x := fun x hx => hdegS x (hTS hx)
    have hB_eq : wSet w' (outBoundary G' T) = wSet w (outBoundary G T) := by
      by_cases hzB' : z ∈ outBoundary G' T
      · have hall_both : ∀ x ∈ T, G.adj x u ∧ G.adj x z := by
          intro x hx
          have hxu : x ≠ u := fun heq => huT (heq ▸ hx)
          have hxO' := isLightCycle_common_exits hQ' hw' hδ_le hL' x hx hzB'
          have hxz' : G'.adj x z := by
            rcases G'.mem_outN.1 hxO' with ⟨v, hv, hvz⟩
            rw [Finset.mem_singleton] at hv
            exact hv ▸ hvz
          have hor : G.adj x z ∨ G.adj x u := by
            simpa using (transferGraph_adj_iff_of_ne hzu hxu huz.symm).1 hxz'
          by_contra hnot_both
          have hcases := wOutDeg_transfer_cases G w huz hzu hxu
          have hslack := isLightCycle_strict_slack hQ' hw' hδ_le hL' x hx
          have hd_old := hdeg_old x hx
          rcases hor with hxz_old | hxu_old
          · have hnu : ¬ G.adj x u := fun hu_o => hnot_both ⟨hu_o, hxz_old⟩
            simp [hnu, hxz_old] at hcases
            linarith [hw u]
          · have hnz : ¬ G.adj x z := fun hz_o => hnot_both ⟨hxu_old, hz_o⟩
            simp [hxu_old, hnz] at hcases
            linarith [hw z]
        have hTne : T.Nonempty := Finset.card_pos.1 (by rw [hL'.1.2.1]; omega)
        rcases hTne with ⟨x₀, hx₀⟩
        have huB_old : u ∈ outBoundary G T :=
          mem_outBoundary.2 ⟨huT, x₀, hx₀, (hall_both x₀ hx₀).1⟩
        have hzB_old : z ∈ outBoundary G T :=
          mem_outBoundary.2 ⟨hzT, x₀, hx₀, (hall_both x₀ hx₀).2⟩
        have hset_eq : outBoundary G' T = (outBoundary G T).erase u := by
          ext y
          rw [Finset.mem_erase, mem_outBoundary, mem_outBoundary]
          by_cases hyu : y = u
          · subst hyu
            simp only [ne_eq, not_true_eq_false, false_and, iff_false, not_and, not_exists]
            intro _ x _ hxu'
            exact transferGraph_no_in hxu'
          · by_cases hyz : y = z
            · subst hyz
              constructor
              · intro _
                exact ⟨huz.symm, hzT, x₀, hx₀, (hall_both x₀ hx₀).2⟩
              · intro _
                exact ⟨hzT, x₀, hx₀, (transferGraph_adj_iff_of_ne hzu
                  (fun heq => huT (heq ▸ hx₀)) huz.symm).2 (Or.inl (hall_both x₀ hx₀).2)⟩
            · constructor
              · rintro ⟨hyT, x, hx, hxy'⟩
                have hxu : x ≠ u := fun heq => huT (heq ▸ hx)
                have hxy : G.adj x y := by
                  rcases (transferGraph_adj_iff_of_ne hzu hxu hyu).1 hxy' with h | ⟨heq, _⟩
                  · exact h
                  · exact absurd heq hyz
                exact ⟨hyu, hyT, x, hx, hxy⟩
              · rintro ⟨_, hyT, x, hx, hxy⟩
                have hxu : x ≠ u := fun heq => huT (heq ▸ hx)
                exact ⟨hyT, x, hx, (transferGraph_adj_iff_of_ne hzu hxu hyu).2 (Or.inl hxy)⟩
        rw [hset_eq]
        exact wSet_transfer_erase_eq w huB_old hzB_old huz
      · have hno_uz : ∀ x ∈ T, ¬ G.adj x z ∧ ¬ G.adj x u := by
          intro x hx
          have hxu : x ≠ u := fun heq => huT (heq ▸ hx)
          constructor <;> intro h <;> apply hzB' <;> refine mem_outBoundary.2 ⟨hzT, x, hx, ?_⟩
          · exact (transferGraph_adj_iff_of_ne hzu hxu huz.symm).2 (Or.inl h)
          · exact (transferGraph_adj_iff_of_ne hzu hxu huz.symm).2 (Or.inr ⟨rfl, h⟩)
        have hset_eq : outBoundary G' T = outBoundary G T := by
          ext y
          rw [mem_outBoundary, mem_outBoundary]
          by_cases hyu : y = u
          · subst hyu
            constructor
            · rintro ⟨_, x, _, h⟩; exact absurd h transferGraph_no_in
            · rintro ⟨_, x, hx, h⟩; exact absurd h (hno_uz x hx).2
          · by_cases hyz : y = z
            · subst hyz
              constructor
              · intro h; exact absurd (mem_outBoundary.2 h) hzB'
              · rintro ⟨_, x, hx, h⟩; exact absurd h (hno_uz x hx).1
            · constructor
              · rintro ⟨hyT, x, hx, hxy'⟩
                have hxu : x ≠ u := fun heq => huT (heq ▸ hx)
                have hxy : G.adj x y := by
                  rcases (transferGraph_adj_iff_of_ne hzu hxu hyu).1 hxy' with h | ⟨heq, _⟩
                  · exact h
                  · exact absurd heq hyz
                exact ⟨hyT, x, hx, hxy⟩
              · rintro ⟨hyT, x, hx, hxy⟩
                have hxu : x ≠ u := fun heq => huT (heq ▸ hx)
                exact ⟨hyT, x, hx, (transferGraph_adj_iff_of_ne hzu hxu hyu).2 (Or.inl hxy)⟩
        rw [hset_eq]
        unfold wSet
        refine Finset.sum_congr rfl fun y hyB => ?_
        have hyu : y ≠ u := fun heq => by
          rcases (mem_outBoundary.1 (heq ▸ hyB)).2 with ⟨x, hx, hxu⟩
          exact (hno_uz x hx).2 hxu
        have hyz : y ≠ z := fun heq => by
          rcases (mem_outBoundary.1 (heq ▸ hyB)).2 with ⟨x, hx, hxz⟩
          exact (hno_uz x hx).1 hxz
        simp [w', transferWeight, hyz, hyu]
    have hch_eq : cycleCharge G' w' δ T = cycleCharge G w δ T := by
      unfold cycleCharge
      rw [hwT_eq, hB_eq]
    have hpos_old : 0 < cycleCharge G w δ T := hch_eq ▸ hL'.2.2
    exact ⟨⟨hcyc_old, hdeg_old, hpos_old⟩, hch_eq⟩
  unfold lightCharge
  calc
    ∑ T ∈ S.powerset.filter (fun T => IsLightCycle G' w' q δ T), cycleCharge G' w' δ T
        = ∑ T ∈ S.powerset.filter (fun T => IsLightCycle G' w' q δ T), cycleCharge G w δ T :=
          Finset.sum_congr rfl fun T hT => (hlift T hT).2
    _ ≤ ∑ T ∈ S.powerset.filter (fun T => IsLightCycle G w q δ T), cycleCharge G w δ T := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ hT _ =>
            le_of_lt (Finset.mem_filter.1 hT).2.2.2
          intro T hT
          exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hT).1, (hlift T hT).1⟩

end LCC
end FirstSubdiagonalOrderPort
