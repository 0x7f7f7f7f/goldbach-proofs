import Conjectures.Bsd.ClosureExportRadcomMegaC14C15

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
   RADCOM/C14/Detect/{Final,Resonance,ResonanceProof}. The merged
   marker convention requires separate ranges for markers and lanes. -/

noncomputable section
namespace Conjectures.Bsd.RankLowerIndependentRational.MixStage.Detect
open Filter
open Conjectures.Bsd.SeedC03 (Coh)
open Conjectures.Bsd.SeedC03.Sheet (Cut)
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.MegaC14C15
open Conjectures.Bsd.MegaC14C15.Sheet (Back)
open Conjectures.Bsd.MegaC14C15.Mix
open Conjectures.Bsd.MegaC14C15.LitMult

variable {a d : ℕ}

/-- A fresh family avoids every axis of an arbitrary finite frame. -/
theorem freshPosts (i : Fin a) (s : Finset ℕ) (d : ℕ) :
    ∃ k : Fin d → Post a, Translation.PostsOK k i ∧
      ∀ j, Disjoint s (k j).fr.axes := by
  let n := s.sup id + 1
  let ix (j : Fin d) := n + j.val
  let addr (j : Fin d) := a * (n + d + j.val) + i.val
  let k (j : Fin d) : Post a := ⟨ix j, i, n + d + j.val⟩
  have bounds (j : Fin d) : n ≤ ix j ∧ ix j < n+d ∧ n+d ≤ addr j := by
    have b := Nat.le_mul_of_pos_left (n+d+j.val) i.pos
    unfold ix addr
    omega
  have cells (j : Fin d) {x : ℕ} (hx : x ∈ (k j).fr.axes) :
      x = 8 * ix j ∨ (8 * addr j < x ∧ x ≤ 8 * addr j + 8) := by
    simp only [k, Post.fr, Frame.axes, Frame.unary, Frame.aux, muSupp, Finset.mem_union,
      Finset.mem_singleton, Finset.mem_biUnion, Finset.mem_image] at hx
    rcases hx with hx | ⟨l, hl, z, _, hz⟩
    · exact Or.inl hx
    · subst l
      change 8 * addr j + 2 * z.val + 2 = x at hz
      right
      omega
  refine ⟨k, ⟨?_, fun _ => rfl⟩, ?_⟩
  · intro j l ne
    refine ⟨Finset.disjoint_left.mpr ?_⟩
    intro x hx hy
    have hi : ix j ≠ ix l := fun h => ne (Fin.ext (Nat.add_left_cancel h))
    have ha : addr j ≠ addr l := fun h =>
      ne (Fin.ext (Nat.add_left_cancel (Nat.mul_left_cancel i.pos (Nat.add_right_cancel h))))
    have bj := bounds j
    have bl := bounds l
    rcases cells j hx with e | e <;> rcases cells l hy with f | f <;> omega
  · intro j
    refine Finset.disjoint_left.mpr ?_
    intro x hx hy
    have h : x < n := Nat.lt_succ_of_le (Finset.le_sup (f := id) hx)
    have bj := bounds j
    rcases cells j hy with e | e <;> omega

theorem crews (last : Post a) (d : ℕ) :
    ∃ k : Fin d → Post a, Translation.PostsOK k last.lane.1 ∧
      ∀ j, last.Apart (k j) := by
  obtain ⟨k,h,disj⟩ := freshPosts last.lane.1 last.fr.axes d
  exact ⟨k,h,fun j => ⟨disj j⟩⟩

theorem surrogate {x y : Post a} (xy : x.Twin y) :
    ∃ z, x.Twin z ∧ y.Twin z := by
  obtain ⟨k, h, avoid⟩ := freshPosts x.lane.1 (x.fr.axes ∪ y.fr.axes) 1
  obtain ⟨hx,hy⟩ := Finset.disjoint_union_left.mp (avoid 0)
  exact ⟨k 0, ⟨⟨hx⟩, (h.dir 0).symm⟩, ⟨⟨hy⟩, xy.axis.symm.trans (h.dir 0).symm⟩⟩

def Edge (e : Fin d → ℤ) : Prop := (∀ j, |e j| ≤ 1) ∧ e ≠ 0

def tune (m : ℤ) (e : Fin d → ℤ) (t : Fin d → ℚ) : ℚ :=
  m * ∑ i, (e i : ℚ) * t i

theorem binary (e : Fin d → ℤ) (digit : ∀ j, |e j| ≤ 1)
    (van : ∑ j : Fin d, e j * 2 ^ j.val = 0) : e = 0 := by
  induction d with
  | zero => ext j; exact Fin.elim0 j
  | succ d ih =>
    rw [Fin.sum_univ_succ] at van
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ,
      ← mul_assoc, ← Finset.sum_mul] at van
    have z : e 0 = 0 := by
      have := abs_le.mp (digit 0)
      omega
    have q : (fun j : Fin d => e j.succ) = 0 :=
      ih _ (fun j => digit _) (by rw [z, zero_add] at van; exact (mul_eq_zero.mp van).resolve_right (by decide))
    ext j
    refine Fin.cases z ?_ j
    exact fun i => congrFun q i

theorem far (m : ℤ) (hm : 0 < m) (d : ℕ) (D : ℝ) :
    ∃ t : Fin d → ℚ, ∀ e : Fin d → ℤ, Edge e →
      ∃ c : ℤ, tune m e t = c ∧ D < (c : ℝ)^2 := by
  obtain ⟨N,hN⟩ := exists_nat_gt (max D 1)
  refine ⟨fun j => 2 ^ j.val * N, fun e he => ?_⟩
  let k : ℤ := m * ∑ j : Fin d, e j * 2 ^ j.val
  refine ⟨k * N, ?_, ?_⟩
  · simp only [tune, k, Int.cast_mul, Int.cast_sum, Int.cast_pow, Int.cast_ofNat,
      Int.cast_natCast, ← mul_assoc, ← Finset.sum_mul]
  · have hk : 1 ≤ |k| := Int.one_le_abs (mul_ne_zero hm.ne'
      (fun h => he.2 (binary _ he.1 h)))
    have hp : (N : ℝ) ≤ |((k * N : ℤ) : ℝ)| := by
      rw [Int.cast_mul, Int.cast_natCast, abs_mul, abs_of_nonneg (show 0 ≤ (N : ℝ) by positivity)]
      exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast hk)
    rw [← sq_abs]
    obtain ⟨h,h'⟩ := max_lt_iff.mp hN
    exact (h.trans_le hp).trans_le (le_self_pow₀ (h'.le.trans hp) (by decide))

variable {T : Tower} {W : Coh} {gs : GaugeSpec T.E} {M : Mix T W a}
  {v : W.Place} {time : ℝ} {ω : ℚ} {p : Post a} {c : ℚ}

/-- Output of the final echo cancellation at the origin packet. -/
def Output (gs : GaugeSpec T.E) (M : Mix T W a) (v : W.Place)
    (time : ℝ) (ω : ℚ) (p : Post a) (c : ℚ) : Prop :=
  ∃ X : (Back W.G).Cut, Coh.Regular W (M.host c p ω) X ∧ 0 < len X ∧
    let fee := Coh.cost W (M.host c p ω) X
    let gap := M.breach gs v c p ω time (returnPrecision * ω) X
    0 ≤ fee ∧ 0 ≤ gap ∧ fee + gap < returnPrecision * time * len X

set_option maxRecDepth 4096 in
theorem read_return (hω : 0 < ω) (echo : Output gs M v time ω p c) :
    M.Returns gs v (time / ω) c p := by
  obtain ⟨X,hX,hpos,fee,gap,bill⟩ := echo
  have eq : time / (ω : ℝ) * ω = time := div_mul_cancel₀ _ (by positivity)
  refine ⟨ω,X,hX,hω,?_,?_,?_⟩
  · intro e
    rw [e,Cut.len_bot] at hpos
    exact lt_irrefl _ hpos
  · rw [eq]
    exact (le_add_of_nonneg_right gap).trans bill.le
  · rw [eq,← mul_assoc]
    exact (le_add_of_nonneg_left fee).trans bill.le

def dummyCost (gs : GaugeSpec T.E) (M : Mix T W a) (ω : ℚ) (p : Post a) : ℝ :=
  Coh.cost W (M.host 0 p (4*ω)) (M.origin gs 0 p (4*ω) 1)

/-- The common outer parameter is fixed before choosing either posts or digits. -/
def SignedSupply (gs : GaugeSpec T.E) (M : Mix T W a) (v : W.Place) : Prop :=
  ∃ (ω : ℚ) (m : ℤ), 0 < ω ∧ 0 < m ∧
    ∀ D : ℝ, ∃ time > D, ∃ d : ℕ, 0 < d ∧
      ∀ (last : Post a) (k : Fin d → Post a), Translation.PostsOK k last.lane.1 →
        (∀ j, last.Apart (k j)) → dummyCost gs M ω last < (returnPrecision/2) * time →
        ∀ t : Fin d → ℚ, ∃ e, Edge e ∧ Output gs M v time ω last (tune m e t)

set_option maxRecDepth 4096 in
theorem simultaneous (supply : SignedSupply gs M v) (C : ℝ)
    (post : Fin a → Post a) :
    ∃ R > C, ∃ c : Fin a → ℤ, ∀ i,
      C * R < (c i : ℝ)^2 ∧ M.Returns gs v R (c i) (post i) := by
  obtain ⟨ω,m,hω,hm,supply⟩ := supply
  have ep : 0 < returnPrecision / 2 := by unfold returnPrecision; positivity
  have larges : ∀ᶠ t : ℝ in atTop, ∀ i,
      dummyCost gs M ω (post i) < (returnPrecision / 2) * t :=
    eventually_all.mpr fun i =>
      (eventually_gt_atTop (dummyCost gs M ω (post i) / (returnPrecision / 2))).mono
        (fun _ h => (div_lt_iff₀' ep).mp h)
  obtain ⟨D,hD⟩ := eventually_atTop.1 larges
  obtain ⟨time,ht,d,_,get⟩ := supply (max D (C * ω))
  obtain ⟨dle,high⟩ := max_lt_iff.mp ht
  refine ⟨time / ω, (lt_div_iff₀ (by positivity : 0 < (ω:ℝ))).mpr high, ?_⟩
  obtain ⟨t,growth⟩ := far m hm d (C * (time / ω))
  have per (i : Fin a) : ∃ z : ℤ,
      C * (time / ω) < (z : ℝ)^2 ∧ M.Returns gs v (time / ω) z (post i) := by
    obtain ⟨k,ok,apart⟩ := crews (post i) d
    obtain ⟨e,edge,out⟩ := get (post i) k ok apart (hD time dle.le i) t
    obtain ⟨z,eq,big⟩ := growth e edge
    rw [eq] at out
    exact ⟨z,big,read_return hω out⟩
  exact ⟨fun i => (per i).choose,fun i => (per i).choose_spec⟩

end Conjectures.Bsd.RankLowerIndependentRational.MixStage.Detect
end
