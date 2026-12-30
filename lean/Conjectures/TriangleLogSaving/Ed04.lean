import Mathlib
import Conjectures.TriangleLogSaving.Dg03

open scoped Classical
open Finset Filter

namespace Ed04

noncomputable section

/-- The rough-window set J of the statement. -/
def JJ (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (N - 1)).filter fun x =>
    N ≤ 3 * x ∧ 3 * x ≤ 2 * N ∧ Dg03.rough N x ∧ Dg03.rough N (N - x)

/-- Residue class size `m_p(a)` from the statement. -/
def MM (N p a : ℕ) : ℕ := ((JJ N).filter fun y => y % p = a % p).card

/-- Doubleton set `B_p`. -/
def BB (N p : ℕ) : Finset ℕ := (JJ N).filter fun x => MM N p x = 2

/-- Ordered pairs of distinct doubletons in the same residue class. -/
def PPairs (N p : ℕ) : Finset (ℕ × ℕ) :=
  (BB N p ×ˢ BB N p).filter fun z => z.1 ≠ z.2 ∧ z.1 % p = z.2 % p

def Us (N p : ℕ) : Finset (ℕ × ℕ) :=
  (PPairs N p).filter fun z => Nat.Prime z.1

def Vs (N p : ℕ) : Finset (ℕ × ℕ) :=
  (PPairs N p).filter fun z => Nat.Prime (N - z.2)

def dlt (n : ℕ) : ℝ := if n = 1 then 1 else 0

def Err (N p : ℕ) : ℝ :=
  if (BB N p).card = 0 then 0
  else |((Us N p ∩ Vs N p).card : ℝ) - (Us N p).card * (Vs N p).card / ((BB N p).card : ℝ)|

def Qv (N p : ℕ) (b : ℕ → ℝ) : ℝ :=
  ∑ x ∈ JJ N, b x * (∑ y ∈ Dg03.U (JJ N) p x, b (N - y)) * dlt (Dg03.U (JJ N) p x).card

def SBv (N p : ℕ) (b : ℕ → ℝ) : ℝ :=
  ∑ x ∈ JJ N, b x * dlt (Dg03.U (JJ N) p x).card

lemma mem_JJ_iff {N x : ℕ} :
    x ∈ JJ N ↔ 1 ≤ x ∧ x ≤ N - 1 ∧ N ≤ 3 * x ∧ 3 * x ≤ 2 * N ∧
      Dg03.rough N x ∧ Dg03.rough N (N - x) := by
  simp only [JJ, Finset.mem_filter, Finset.mem_Icc]
  tauto

lemma JJ_symm {N x : ℕ} (hN : 2 ≤ N) : x ∈ JJ N ↔ N - x ∈ JJ N := by
  rw [mem_JJ_iff, mem_JJ_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨by omega, by omega, by omega, by omega, h6, ?_⟩
    have e : N - (N - x) = x := by omega
    rwa [e]
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨by omega, by omega, by omega, by omega, ?_, h5⟩
    have e : N - (N - x) = x := by omega
    rwa [e] at h6

lemma mod_sub_helper {N p a b : ℕ} (ha : a ≤ N) (hb : b ≤ N) (h : a % p = b % p) :
    (N - a) % p = (N - b) % p := by
  have h1 : ((a : ℕ) : ZMod p) = ((b : ℕ) : ZMod p) :=
    (ZMod.natCast_eq_natCast_iff' a b p).mpr h
  have h2 : ((N - a : ℕ) : ZMod p) = (N : ZMod p) - (a : ZMod p) := by
    rw [Nat.cast_sub ha]
  have h3 : ((N - b : ℕ) : ZMod p) = (N : ZMod p) - (b : ZMod p) := by
    rw [Nat.cast_sub hb]
  rw [← ZMod.natCast_eq_natCast_iff']
  rw [h2, h3, h1]

lemma MM_symm {N p x : ℕ} (hN : 2 ≤ N) (hx : x ∈ JJ N) :
    MM N p (N - x) = MM N p x := by
  have hx1 : 1 ≤ x := (mem_JJ_iff.mp hx).1
  have hx2 : x ≤ N - 1 := (mem_JJ_iff.mp hx).2.1
  unfold MM
  refine Finset.card_bij (fun y _ => N - y) ?_ ?_ ?_
  · intro y hy
    rw [Finset.mem_filter] at hy ⊢
    obtain ⟨hyJ, hymod⟩ := hy
    have hyN : y ≤ N := by
      have := (mem_JJ_iff.mp hyJ).2.1
      omega
    refine ⟨(JJ_symm hN).mp hyJ, ?_⟩
    have hNx : N - x ≤ N := by omega
    have e : N - (N - x) = x := by omega
    have h := mod_sub_helper hyN hNx hymod
    rwa [e] at h
  · intro y hy z hz h
    have hyN : y ≤ N := by
      have := (mem_JJ_iff.mp (Finset.mem_filter.mp hy).1).2.1
      omega
    have hzN : z ≤ N := by
      have := (mem_JJ_iff.mp (Finset.mem_filter.mp hz).1).2.1
      omega
    omega
  · intro z hz
    rw [Finset.mem_filter] at hz
    obtain ⟨hzJ, hzmod⟩ := hz
    have hzN : z ≤ N := by
      have := (mem_JJ_iff.mp hzJ).2.1
      omega
    refine ⟨N - z, ?_, by omega⟩
    rw [Finset.mem_filter]
    refine ⟨(JJ_symm hN).mp hzJ, ?_⟩
    exact mod_sub_helper hzN (by omega : x ≤ N) hzmod

lemma U_card_one {N p x : ℕ} (hx : x ∈ BB N p) :
    (Dg03.U (JJ N) p x).card = 1 := by
  have hxJ : x ∈ JJ N := (Finset.mem_filter.mp hx).1
  have hm : Dg03.m (JJ N) p x = 2 := (Finset.mem_filter.mp hx).2
  have h := Dg03.U_card hxJ p
  omega

lemma U_sub_BB {N p x y : ℕ} (hx : x ∈ BB N p) (hy : y ∈ Dg03.U (JJ N) p x) :
    y ∈ BB N p := by
  obtain ⟨hxJ, hmx⟩ := Finset.mem_filter.mp hx
  rw [Dg03.Umem] at hy
  obtain ⟨hne, hyJ, hmod⟩ := hy
  refine Finset.mem_filter.mpr ⟨hyJ, ?_⟩
  have hH : Dg03.H (JJ N) p y = Dg03.H (JJ N) p x := by
    unfold Dg03.H
    congr 1
    funext w
    rw [hmod]
  show Dg03.m (JJ N) p y = 2
  unfold Dg03.m
  rw [hH]
  exact hmx

lemma mem_U_swap {N p x y : ℕ} (hx : x ∈ JJ N) (hy : y ∈ JJ N) :
    y ∈ Dg03.U (JJ N) p x ↔ x ∈ Dg03.U (JJ N) p y := by
  rw [Dg03.Umem, Dg03.Umem]
  constructor
  · rintro ⟨hne, _, hmod⟩; exact ⟨hne.symm, hx, hmod.symm⟩
  · rintro ⟨hne, _, hmod⟩; exact ⟨hne.symm, hy, hmod.symm⟩

lemma mem_pairs_iff {N p x y : ℕ} :
    (x, y) ∈ PPairs N p ↔ x ∈ BB N p ∧ y ∈ Dg03.U (JJ N) p x := by
  simp only [PPairs, Finset.mem_filter, Finset.mem_product]
  constructor
  · rintro ⟨⟨hx, hy⟩, hne, hmod⟩
    refine ⟨hx, ?_⟩
    rw [Dg03.Umem]
    exact ⟨hne.symm, (Finset.mem_filter.mp hy).1, hmod.symm⟩
  · rintro ⟨hx, hy⟩
    have hyB := U_sub_BB hx hy
    rw [Dg03.Umem] at hy
    obtain ⟨hne, hyJ, hmod⟩ := hy
    exact ⟨⟨hx, hyB⟩, hne.symm, hmod.symm⟩

set_option maxHeartbeats 1000000 in
lemma pairsF_eq_biUnion (N p : ℕ) :
    PPairs N p = (BB N p).biUnion (fun x => (Dg03.U (JJ N) p x).image (fun y => (x, y))) := by
  ext z
  rcases z with ⟨x, y⟩
  rw [mem_pairs_iff]
  simp only [Finset.mem_biUnion, Finset.mem_image]
  constructor
  · intro h; exact ⟨x, h.1, y, h.2, rfl⟩
  · rintro ⟨a, ha, b, hb, h⟩
    have h1 : a = x := (Prod.mk.inj h).1
    have h2 : b = y := (Prod.mk.inj h).2
    subst h1; subst h2; exact ⟨ha, hb⟩

set_option maxHeartbeats 1000000 in
lemma sum_pairsF {N p : ℕ} (g : ℕ × ℕ → ℝ) :
    ∑ z ∈ PPairs N p, g z
      = ∑ x ∈ BB N p, ∑ y ∈ Dg03.U (JJ N) p x, g (x, y) := by
  have hdisj : Set.PairwiseDisjoint (↑(BB N p))
      (fun x => (Dg03.U (JJ N) p x).image (fun y => (x, y))) := by
    intro x hx x' hx' hne
    rw [Function.onFun]
    rw [Finset.disjoint_left]
    intro z hz hz'
    simp only [Finset.mem_image] at hz hz'
    obtain ⟨y, _, rfl⟩ := hz
    obtain ⟨y', _, hy⟩ := hz'
    exact hne (Prod.mk.inj hy).1.symm
  rw [pairsF_eq_biUnion, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_image]
  intro y _ z _ h
  exact (Prod.mk.inj h).2

set_option maxHeartbeats 1000000 in
lemma card_PPairs {N p : ℕ} : (PPairs N p).card = (BB N p).card := by
  rw [pairsF_eq_biUnion]
  have hdisj : Set.PairwiseDisjoint (↑(BB N p))
      (fun x => (Dg03.U (JJ N) p x).image (fun y => (x, y))) := by
    intro x hx x' hx' hne
    rw [Function.onFun]
    rw [Finset.disjoint_left]
    intro z hz hz'
    simp only [Finset.mem_image] at hz hz'
    obtain ⟨y, _, rfl⟩ := hz
    obtain ⟨y', _, hy⟩ := hz'
    exact hne (Prod.mk.inj hy).1.symm
  rw [Finset.card_biUnion hdisj]
  have h1 : ∀ x ∈ BB N p, ((Dg03.U (JJ N) p x).image (fun y => (x, y))).card = 1 := by
    intro x hx
    rw [Finset.card_image_of_injOn]
    · exact U_card_one hx
    · intro y _ z _ h
      exact (Prod.mk.inj h).2
  rw [Finset.sum_congr rfl h1]
  simp

set_option maxHeartbeats 1000000 in
lemma sum_pairsF_snd {N p : ℕ} (f : ℕ → ℝ) :
    ∑ z ∈ PPairs N p, f z.2 = ∑ y ∈ BB N p, f y := by
  refine Finset.sum_bij (fun z (_ : z ∈ PPairs N p) => z.2) ?_ ?_ ?_ ?_
  · intro z hz
    exact U_sub_BB (mem_pairs_iff.mp hz).1 (mem_pairs_iff.mp hz).2
  · intro z1 hz1 z2 hz2 heq
    rcases z1 with ⟨x1, y1⟩
    rcases z2 with ⟨x2, y2⟩
    simp only at heq
    subst heq
    have h1 := mem_pairs_iff.mp hz1
    have h2 := mem_pairs_iff.mp hz2
    have hyB : y1 ∈ BB N p := U_sub_BB h1.1 h1.2
    have hyJ : y1 ∈ JJ N := (Finset.mem_filter.mp hyB).1
    have hx1J : x1 ∈ JJ N := (Finset.mem_filter.mp h1.1).1
    have hx2J : x2 ∈ JJ N := (Finset.mem_filter.mp h2.1).1
    have hx1U : x1 ∈ Dg03.U (JJ N) p y1 := (mem_U_swap hx1J hyJ).mp h1.2
    have hx2U : x2 ∈ Dg03.U (JJ N) p y1 := (mem_U_swap hx2J hyJ).mp h2.2
    have hc : (Dg03.U (JJ N) p y1).card = 1 := U_card_one hyB
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc
    have h1a : x1 = a := by rw [ha] at hx1U; simpa using hx1U
    have h2a : x2 = a := by rw [ha] at hx2U; simpa using hx2U
    rw [h1a, h2a]
  · intro y hy
    have hc : (Dg03.U (JJ N) p y).card = 1 := U_card_one hy
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (Dg03.U (JJ N) p y).card)
    have hx' := Dg03.Umem.mp hx
    obtain ⟨hne, hxJ, hmod⟩ := hx'
    have hyJ : y ∈ JJ N := (Finset.mem_filter.mp hy).1
    have hy_in_Ux : y ∈ Dg03.U (JJ N) p x := (mem_U_swap (p := p) hyJ hxJ).mp hx
    refine ⟨(x, y), ?_, rfl⟩
    rw [mem_pairs_iff]
    exact ⟨U_sub_BB hy hx, hy_in_Ux⟩
  · intro z _; rfl

lemma dlt_BB_iff {N p x : ℕ} (hx : x ∈ JJ N) :
    dlt (Dg03.U (JJ N) p x).card = (if MM N p x = 2 then (1:ℝ) else 0) := by
  have h := Dg03.U_card hx p
  have hm : MM N p x = (Dg03.U (JJ N) p x).card + 1 := h
  unfold dlt
  rw [hm]
  by_cases hc : (Dg03.U (JJ N) p x).card = 1
  · simp [hc]
  · have hne : (Dg03.U (JJ N) p x).card + 1 ≠ 2 := by omega
    simp [hc, hne]

lemma sum_dlt_eq_sum_BB {N p : ℕ} (f : ℕ → ℝ) :
    ∑ x ∈ JJ N, f x * dlt (Dg03.U (JJ N) p x).card = ∑ x ∈ BB N p, f x := by
  have h : ∀ x ∈ JJ N, f x * dlt (Dg03.U (JJ N) p x).card
      = if MM N p x = 2 then f x else 0 := by
    intro x hx
    rw [dlt_BB_iff hx]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl h, ← Finset.sum_filter]
  rfl

set_option maxHeartbeats 1000000 in
lemma count_Us (N p : ℕ) :
    ((Us N p).card : ℝ) = ∑ x ∈ BB N p, (if Nat.Prime x then (1:ℝ) else 0) := by
  have h1 : ((Us N p).card : ℝ)
      = ∑ z ∈ PPairs N p, (if Nat.Prime z.1 then (1:ℝ) else 0) := by
    rw [show Us N p = (PPairs N p).filter (fun z : ℕ × ℕ => Nat.Prime z.1) from rfl]
    exact (Finset.sum_boole (R := ℝ) (fun z : ℕ × ℕ => Nat.Prime z.1) (PPairs N p)).symm
  rw [h1, sum_pairsF]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hc : (Dg03.U (JJ N) p x).card = 1 := U_card_one hx
  have hcongr : ∀ y ∈ Dg03.U (JJ N) p x,
      (if Nat.Prime (x, y).1 then (1:ℝ) else 0) = (if Nat.Prime x then (1:ℝ) else 0) := by
    intro y _; rw [Prod.fst]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, hc, one_nsmul]

set_option maxHeartbeats 1000000 in
lemma count_Vs {N p : ℕ} (hN : 2 ≤ N) :
    ((Vs N p).card : ℝ) = ∑ x ∈ BB N p, (if Nat.Prime x then (1:ℝ) else 0) := by
  have h1 : ((Vs N p).card : ℝ)
      = ∑ z ∈ PPairs N p, (if Nat.Prime (N - z.2) then (1:ℝ) else 0) := by
    rw [show Vs N p = (PPairs N p).filter (fun z : ℕ × ℕ => Nat.Prime (N - z.2)) from rfl]
    exact (Finset.sum_boole (R := ℝ) (fun z : ℕ × ℕ => Nat.Prime (N - z.2)) (PPairs N p)).symm
  rw [h1]
  rw [show (∑ z ∈ PPairs N p, (if Nat.Prime (N - z.2) then (1:ℝ) else 0))
      = ∑ y ∈ BB N p, (if Nat.Prime (N - y) then (1:ℝ) else 0) from
      sum_pairsF_snd (fun y => if Nat.Prime (N - y) then (1:ℝ) else 0)]
  refine Finset.sum_bij (fun y (_ : y ∈ BB N p) => N - y) ?_ ?_ ?_ ?_
  · intro y hy
    obtain ⟨hyJ, hyM⟩ := Finset.mem_filter.mp hy
    refine Finset.mem_filter.mpr ⟨(JJ_symm hN).mp hyJ, ?_⟩
    rw [MM_symm hN hyJ]
    exact hyM
  · intro y1 hy1 y2 hy2 heq
    have h1 : y1 ≤ N := by
      have := (mem_JJ_iff.mp (Finset.mem_filter.mp hy1).1).2.1
      omega
    have h2 : y2 ≤ N := by
      have := (mem_JJ_iff.mp (Finset.mem_filter.mp hy2).1).2.1
      omega
    omega
  · intro x hx
    obtain ⟨hxJ, hxM⟩ := Finset.mem_filter.mp hx
    have hxN : x ≤ N := by
      have := (mem_JJ_iff.mp hxJ).2.1
      omega
    refine ⟨N - x, ?_, by omega⟩
    refine Finset.mem_filter.mpr ⟨(JJ_symm hN).mp hxJ, ?_⟩
    rw [MM_symm hN hxJ]
    exact hxM
  · intro y _
    rfl

set_option maxHeartbeats 1000000 in
lemma count_UV (N p : ℕ) :
    ((Us N p ∩ Vs N p).card : ℝ)
      = ∑ z ∈ PPairs N p,
          (if Nat.Prime z.1 then (1:ℝ) else 0) * (if Nat.Prime (N - z.2) then 1 else 0) := by
  have h : Us N p ∩ Vs N p
      = (PPairs N p).filter (fun z : ℕ × ℕ => Nat.Prime z.1 ∧ Nat.Prime (N - z.2)) := by
    ext z
    simp only [Us, Vs, Finset.mem_inter, Finset.mem_filter]
    tauto
  rw [h]
  rw [← Finset.sum_boole (R := ℝ)
    (fun z : ℕ × ℕ => Nat.Prime z.1 ∧ Nat.Prime (N - z.2)) (PPairs N p)]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases h1 : Nat.Prime z.1 <;> by_cases h2 : Nat.Prime (N - z.2) <;> simp [h1, h2]

set_option maxHeartbeats 2000000 in
lemma Err_le_of {N p : ℕ} (hN : 2 ≤ N) {b : ℕ → ℝ} {c : ℝ}
    (hbc : ∀ x ∈ JJ N, (if Nat.Prime x then (1:ℝ) else 0) = b x + c)
    (hb1 : ∀ x ∈ JJ N, |b x| ≤ 1) :
    Err N p ≤ |Qv N p b| + |SBv N p b| := by
  classical
  by_cases hd : (BB N p).card = 0
  · rw [Err, if_pos hd]
    positivity
  · rw [Err, if_neg hd]
    set d : ℝ := ((BB N p).card : ℝ) with hd_def
    have hdpos : 0 < d := by
      rw [hd_def]
      exact_mod_cast Nat.pos_of_ne_zero hd
    -- helpful facts
    have hmemJ : ∀ z ∈ PPairs N p, z.2 ∈ JJ N := by
      intro z hz
      have h2 := (mem_pairs_iff.mp hz).2
      exact (Dg03.Umem.mp h2).2.1
    have hP : ∀ x ∈ BB N p, (if Nat.Prime x then (1:ℝ) else 0) = b x + c := by
      intro x hx
      exact hbc x (Finset.mem_filter.mp hx).1
    -- w written with b and c
    have hw : ((Us N p ∩ Vs N p).card : ℝ)
        = ∑ z ∈ PPairs N p, (b z.1 + c) * (b (N - z.2) + c) := by
      rw [count_UV]
      refine Finset.sum_congr rfl fun z hz => ?_
      rw [hP z.1 (mem_pairs_iff.mp hz).1,
        hbc (N - z.2) ((JJ_symm hN).mp (hmemJ z hz))]
    have hw2 : ∑ z ∈ PPairs N p, (b z.1 + c) * (b (N - z.2) + c)
        = (∑ z ∈ PPairs N p, b z.1 * b (N - z.2))
          + c * (∑ z ∈ PPairs N p, b z.1)
          + c * (∑ z ∈ PPairs N p, b (N - z.2))
          + c ^ 2 * ((PPairs N p).card : ℝ) := by
      have hstep : ∀ z ∈ PPairs N p, (b z.1 + c) * (b (N - z.2) + c)
          = b z.1 * b (N - z.2) + c * b z.1 + c * b (N - z.2) + c ^ 2 := by
        intro z _; ring
      rw [Finset.sum_congr rfl hstep]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        nsmul_eq_mul]
      ring
    have hS1 : ∑ z ∈ PPairs N p, b z.1 * b (N - z.2) = Qv N p b := by
      rw [sum_pairsF]
      simp only [Prod.fst, Prod.snd]
      simp only [Qv]
      rw [sum_dlt_eq_sum_BB (N := N) (p := p)
        (f := fun x => b x * ∑ y ∈ Dg03.U (JJ N) p x, b (N - y))]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
    have hS2 : ∑ z ∈ PPairs N p, b z.1 = SBv N p b := by
      rw [sum_pairsF]
      have hL : ∀ x ∈ BB N p, ∑ _y ∈ Dg03.U (JJ N) p x, b x = b x := by
        intro x hx
        rw [Finset.sum_const, U_card_one hx, one_nsmul]
      rw [Finset.sum_congr rfl hL]
      rw [SBv]
      exact (sum_dlt_eq_sum_BB (N := N) (p := p) (f := b)).symm
    have hsumBB : ∀ f : ℕ → ℝ, ∑ y ∈ BB N p, f (N - y) = ∑ y ∈ BB N p, f y := by
      intro f
      refine Finset.sum_bij (fun y (_ : y ∈ BB N p) => N - y) ?_ ?_ ?_ ?_
      · intro y hy
        obtain ⟨hyJ, hyM⟩ := Finset.mem_filter.mp hy
        refine Finset.mem_filter.mpr ⟨(JJ_symm hN).mp hyJ, ?_⟩
        rw [MM_symm hN hyJ]
        exact hyM
      · intro y1 hy1 y2 hy2 heq
        have h1 : y1 ≤ N := by
          have := (mem_JJ_iff.mp (Finset.mem_filter.mp hy1).1).2.1
          omega
        have h2 : y2 ≤ N := by
          have := (mem_JJ_iff.mp (Finset.mem_filter.mp hy2).1).2.1
          omega
        omega
      · intro x hx
        obtain ⟨hxJ, hxM⟩ := Finset.mem_filter.mp hx
        have hxN : x ≤ N := by
          have := (mem_JJ_iff.mp hxJ).2.1
          omega
        refine ⟨N - x, ?_, by omega⟩
        refine Finset.mem_filter.mpr ⟨(JJ_symm hN).mp hxJ, ?_⟩
        rw [MM_symm hN hxJ]
        exact hxM
      · intro y _
        rfl
    have hS3 : ∑ z ∈ PPairs N p, b (N - z.2) = SBv N p b := by
      rw [sum_pairsF_snd (fun y => b (N - y)), hsumBB b]
      simp only [SBv]
      exact (sum_dlt_eq_sum_BB (N := N) (p := p) (f := b)).symm
    have hS4 : ((PPairs N p).card : ℝ) = d := by
      rw [hd_def]
      exact_mod_cast card_PPairs (N := N) (p := p)
    have hu : ((Us N p).card : ℝ) = SBv N p b + c * d := by
      rw [count_Us]
      rw [Finset.sum_congr rfl (fun x hx => hP x hx), Finset.sum_add_distrib]
      rw [Finset.sum_const, nsmul_eq_mul]
      have hsb : (∑ x ∈ BB N p, b x) = SBv N p b := by
        rw [SBv]
        exact (sum_dlt_eq_sum_BB (N := N) (p := p) (f := b)).symm
      rw [hsb, hd_def]
      ring
    have hv : ((Vs N p).card : ℝ) = SBv N p b + c * d := by
      rw [count_Vs hN]
      rw [Finset.sum_congr rfl (fun x hx => hP x hx), Finset.sum_add_distrib]
      rw [Finset.sum_const, nsmul_eq_mul]
      have hsb : (∑ x ∈ BB N p, b x) = SBv N p b := by
        rw [SBv]
        exact (sum_dlt_eq_sum_BB (N := N) (p := p) (f := b)).symm
      rw [hsb, hd_def]
      ring
    have hident : ((Us N p ∩ Vs N p).card : ℝ)
          - (Us N p).card * (Vs N p).card / ((BB N p).card : ℝ)
        = Qv N p b - (SBv N p b) ^ 2 / d := by
      rw [hw, hw2, hS1, hS2, hS3, hS4, hu, hv, hd_def]
      field_simp
      ring
    rw [hident]
    have hsb_le : |SBv N p b| ≤ d := by
      have h1 : SBv N p b = ∑ x ∈ BB N p, b x := by
        rw [SBv]
        exact (sum_dlt_eq_sum_BB (N := N) (p := p) (f := b))
      rw [h1, hd_def]
      calc |∑ x ∈ BB N p, b x| ≤ ∑ x ∈ BB N p, |b x| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _x ∈ BB N p, (1:ℝ) := by
          refine Finset.sum_le_sum fun x hx => ?_
          exact hb1 x (Finset.mem_filter.mp hx).1
        _ = ((BB N p).card : ℝ) := by simp
    have hquad : (SBv N p b) ^ 2 / d ≤ |SBv N p b| := by
      rw [div_le_iff₀ hdpos]
      nlinarith [abs_nonneg (SBv N p b), sq_abs (SBv N p b), hsb_le]
    calc |Qv N p b - (SBv N p b) ^ 2 / d|
        ≤ |Qv N p b| + |(SBv N p b) ^ 2 / d| := abs_sub _ _
      _ = |Qv N p b| + (SBv N p b) ^ 2 / d := by
        rw [abs_of_nonneg (div_nonneg (sq_nonneg _) hdpos.le)]
      _ ≤ |Qv N p b| + |SBv N p b| := by linarith

lemma D_eq (j n : ℕ) : Dg03.D j n = (j.factorial : ℝ) * (n.choose j : ℝ) := by
  have h1 : Dg03.D j n = ((n.descFactorial j : ℕ) : ℝ) := by
    induction j with
    | zero => simp [Dg03.D]
    | succ k ih =>
      rw [Dg03.D, Fin.prod_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [show (∏ i : Fin k, ((n : ℝ) - (i.val : ℝ))) = Dg03.D k n from rfl, ih]
      rw [Nat.descFactorial_succ, Nat.cast_mul]
      by_cases hk : k ≤ n
      · rw [Nat.cast_sub hk, mul_comm]
      · have hz : n.descFactorial k = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
        rw [hz]
        simp
  rw [h1, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]

lemma alt_choose_real {N r : ℕ} (hN : 1 ≤ N) (hr : 1 ≤ r) :
    (∑ k ∈ Finset.range r, ((-1:ℝ) ^ k) * (N.choose k : ℝ))
      = (-1:ℝ) ^ (r - 1) * ((N - 1).choose (r - 1) : ℝ) := by
  have h := Int.alternating_sum_range_choose_eq_choose (n := N - 1) (m := r - 1)
  have eN : N - 1 + 1 = N := by omega
  have er : r - 1 + 1 = r := by omega
  rw [eN, er] at h
  have h' : ((∑ k ∈ Finset.range r, ((-1:ℤ) ^ k) * (N.choose k : ℤ) : ℤ) : ℝ)
      = ((-1:ℤ) ^ (r - 1) * ((N - 1).choose (r - 1) : ℤ) : ℝ) := by
    exact_mod_cast h
  push_cast at h'
  simpa using h'

set_option maxHeartbeats 1000000 in
lemma sum_alt_choose {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) :
    (∑ j ∈ Finset.Icc 1 m, ((-1:ℝ) ^ (j - 1)) * (j : ℝ) * (n.choose j : ℝ))
      = (-1:ℝ) ^ (m - 1) * (n : ℝ) * ((n - 2).choose (m - 1) : ℝ) := by
  have hIcc : Finset.Icc 1 m = (Finset.range m).image (fun k => k + 1) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · intro ⟨h1, h2⟩; exact ⟨x - 1, by omega, by omega⟩
    · rintro ⟨k, _, rfl⟩; omega
  rw [hIcc, Finset.sum_image]
  swap
  · intro a _ b _ h
    simp only [] at h
    omega
  have hstep : ∀ k ∈ Finset.range m,
      ((-1:ℝ) ^ ((k + 1) - 1)) * ((k + 1 : ℕ) : ℝ) * (n.choose (k + 1) : ℝ)
        = ((-1:ℝ) ^ k) * ((n : ℝ) * ((n - 1).choose k : ℝ)) := by
    intro k _
    have e1 : k + 1 - 1 = k := by omega
    rw [e1]
    have hch : ((n : ℝ) * ((n - 1).choose k : ℝ))
        = ((n.choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ)) := by
      have h := Nat.add_one_mul_choose_eq (n - 1) k
      have hn1 : n - 1 + 1 = n := by omega
      rw [hn1] at h
      exact_mod_cast h
    rw [hch]
    ring
  rw [Finset.sum_congr rfl hstep]
  have hfac : (∑ k ∈ Finset.range m, ((-1:ℝ) ^ k) * ((n : ℝ) * ((n - 1).choose k : ℝ)))
      = (n : ℝ) * ∑ k ∈ Finset.range m, ((-1:ℝ) ^ k) * ((n - 1).choose k : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hfac, alt_choose_real (N := n - 1) (r := m) (by omega) hm]
  have e : n - 1 - 1 = n - 2 := by omega
  rw [e]
  ring

lemma D_succ_eq (j n : ℕ) : Dg03.D (j + 1) n = Dg03.D j n * ((n : ℝ) - j) := by
  rw [Dg03.D, Dg03.D, Fin.prod_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last]

lemma P_succ' (j n : ℕ) : Dg03.P (j + 1) n = Dg03.P j n * ((n : ℝ) - (j + 1)) := by
  rw [Dg03.P, Dg03.P, Fin.prod_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last]

lemma P_succ'' (j n : ℕ) (hj : 1 ≤ j) :
    Dg03.P j n = Dg03.P (j - 1) n * ((n : ℝ) - j) := by
  obtain ⟨t, rfl⟩ : ∃ t, j = t + 1 := ⟨j - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  simpa using P_succ' t n

lemma D_split (j n : ℕ) :
    Dg03.D j n = Dg03.P j n + (j : ℝ) * Dg03.P (j - 1) n := by
  induction j generalizing n with
  | zero => simp [Dg03.D, Dg03.P]
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · subst hk0
      simp [Dg03.D, Dg03.P]
    · have hk : k + 1 - 1 = k := by omega
      rw [hk, D_succ_eq k n, ih n, P_succ' k n, P_succ'' k n hkpos]
      push_cast
      ring

lemma D_step (j n : ℕ) : (n : ℝ) * Dg03.D j n = Dg03.D (j + 1) n + (j : ℝ) * Dg03.D j n := by
  rw [D_succ_eq]
  ring

lemma choose_tail_le {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) :
    n * (n - 2).choose (m - 1) ≤ m * n.choose m := by
  by_cases hmn : m ≤ n - 1
  · have h1 := Nat.choose_mul_factorial_mul_factorial (n := n - 2) (k := m - 1)
      (by omega : m - 1 ≤ n - 2)
    have h2 := Nat.choose_mul_factorial_mul_factorial (n := n) (k := m)
      (by omega : m ≤ n)
    have e1 : n - 2 - (m - 1) = n - m - 1 := by omega
    rw [e1] at h1
    have hfac1 : (n - m).factorial = (n - m) * (n - m - 1).factorial := by
      have h : n - m - 1 + 1 = n - m := by omega
      rw [← h, Nat.factorial_succ, h]
    have hfac2 : m.factorial = m * (m - 1).factorial := by
      have h : m - 1 + 1 = m := by omega
      rw [← h, Nat.factorial_succ, h]
    have hna : n.factorial = n * (n - 1) * (n - 2).factorial := by
      have a : n.factorial = n * (n - 1).factorial := by
        have h : n - 1 + 1 = n := by omega
        rw [← h, Nat.factorial_succ, h]
      have b : (n - 1).factorial = (n - 1) * (n - 2).factorial := by
        have h : n - 2 + 1 = n - 1 := by omega
        rw [← h, Nat.factorial_succ, h]
      rw [a, b]; ring
    set A := (n - 2).choose (m - 1) with hA
    set B := n.choose m with hB
    set K := (m - 1).factorial * (n - m - 1).factorial with hKdef
    have hK : 0 < K := Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
    have h1' : A * K = (n - 2).factorial := by
      rw [hA, hKdef]
      rw [← h1]
      ring
    have h2' : B * (m * (m - 1).factorial) * ((n - m) * (n - m - 1).factorial) = n.factorial := by
      have hh := h2
      rw [hfac1, hfac2] at hh
      exact hh
    have hcancel : (n * (n - 1) * A) * K = (m * B * (n - m)) * K := by
      calc (n * (n - 1) * A) * K = n * (n - 1) * (A * K) := by ring
      _ = n * (n - 1) * (n - 2).factorial := by rw [h1']
      _ = n.factorial := by rw [hna]
      _ = B * (m * (m - 1).factorial) * ((n - m) * (n - m - 1).factorial) := h2'.symm
      _ = (m * B * (n - m)) * K := by rw [hKdef]; ring
    have heq : n * (n - 1) * A = m * B * (n - m) := Nat.mul_right_cancel hK hcancel
    have hle : (n * A) * (n - 1) ≤ (m * B) * (n - 1) := by
      have h1 : n * A * (n - 1) = n * (n - 1) * A := by ring
      rw [h1]
      calc n * (n - 1) * A = m * B * (n - m) := heq
      _ ≤ m * B * (n - 1) := by
        apply Nat.mul_le_mul_left
        omega
    exact Nat.le_of_mul_le_mul_right hle (by omega)
  · have hz : (n - 2).choose (m - 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [hz, Nat.mul_zero]
    exact Nat.zero_le _

lemma D_zero_eq_zero {j : ℕ} (hj : 1 ≤ j) : Dg03.D j 0 = 0 := by
  rw [Dg03.D]
  refine Finset.prod_eq_zero (Finset.mem_univ (⟨0, hj⟩ : Fin j)) ?_
  simp

lemma D_one_eq_zero {j : ℕ} (hj : 2 ≤ j) : Dg03.D j 1 = 0 := by
  rw [D_eq, Nat.choose_eq_zero_of_lt (by omega : 1 < j), Nat.cast_zero, mul_zero]

lemma D_one_one : Dg03.D 1 1 = 1 := by
  simp [Dg03.D]

lemma D_fac_succ (m : ℕ) (hm : 1 ≤ m) :
    (m.factorial : ℝ) = (m : ℝ) * ((m - 1).factorial : ℝ) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  rw [Nat.factorial_succ]
  push_cast
  ring

set_option maxHeartbeats 1000000 in
lemma SD_eq (n m : ℕ) (hm : 1 ≤ m) :
    (∑ j ∈ Finset.Icc 1 m, ((-1:ℝ) ^ (j - 1) / ((j - 1).factorial : ℝ)) * Dg03.D j n)
      = ∑ j ∈ Finset.Icc 1 m, ((-1:ℝ) ^ (j - 1)) * (j : ℝ) * (n.choose j : ℝ) := by
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  rw [D_eq]
  have hfac : (j.factorial : ℝ) = (j : ℝ) * ((j - 1).factorial : ℝ) := D_fac_succ j hj1
  rw [hfac]
  have hpos : ((j - 1).factorial : ℝ) ≠ 0 := by positivity
  field_simp

set_option maxHeartbeats 1000000 in
lemma delta_expand (n m : ℕ) (hm : 1 ≤ m) :
    |(if n = 1 then (1:ℝ) else 0) -
      ∑ j ∈ Finset.Icc 1 m, ((-1:ℝ) ^ (j - 1) / ((j - 1).factorial : ℝ)) * Dg03.D j n|
      ≤ Dg03.D m n / ((m - 1).factorial : ℝ) := by
  by_cases hn0 : n = 0
  · subst hn0
    have hsum : (∑ j ∈ Finset.Icc 1 m, ((-1:ℝ) ^ (j - 1) / ((j - 1).factorial : ℝ)) * Dg03.D j 0) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [D_zero_eq_zero (Finset.mem_Icc.mp hj).1, mul_zero]
    rw [hsum, if_neg (by norm_num : (0:ℕ) ≠ 1), sub_zero, abs_zero]
    apply div_nonneg
    · rw [D_eq]; positivity
    · positivity
  · by_cases hn1 : n = 1
    · subst hn1
      have hsum : (∑ j ∈ Finset.Icc 1 m, ((-1:ℝ) ^ (j - 1) / ((j - 1).factorial : ℝ)) * Dg03.D j 1) = 1 := by
        rw [Finset.sum_eq_single 1]
        · simp [D_one_one]
        · intro j hj hne
          have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
          have hj2 : 2 ≤ j := by omega
          rw [D_one_eq_zero hj2, mul_zero]
        · intro h
          exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, hm⟩) h
      rw [hsum, if_pos rfl, sub_self, abs_zero]
      apply div_nonneg
      · rw [D_eq]; positivity
      · positivity
    · have hn2 : 2 ≤ n := by omega
      have hSD := SD_eq n m hm
      rw [hSD, sum_alt_choose hn2 hm]
      have eabs : |((-1:ℝ) ^ (m - 1)) * (n : ℝ) * ((n - 2).choose (m - 1) : ℝ)|
          = (n : ℝ) * ((n - 2).choose (m - 1) : ℝ) := by
        rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_nonneg (Nat.cast_nonneg n), abs_of_nonneg (Nat.cast_nonneg _)]
      rw [if_neg hn1, zero_sub, abs_neg, eabs]
      have hRHS : Dg03.D m n / ((m - 1).factorial : ℝ) = (m : ℝ) * (n.choose m : ℝ) := by
        rw [D_eq, D_fac_succ m hm]
        have hp : ((m - 1).factorial : ℝ) ≠ 0 := by positivity
        field_simp
      rw [hRHS]
      exact_mod_cast choose_tail_le hn2 hm

lemma D_eq_n_mul_P (j n : ℕ) : Dg03.D (j + 1) n = (n : ℝ) * Dg03.P j n := by
  rw [Dg03.D, Dg03.P, Fin.prod_univ_succ]
  simp [Fin.val_succ]

set_option maxHeartbeats 2000000 in
lemma zero_one_expand (n m : ℕ) (hm : 1 ≤ m) :
    dlt n = (∑ j ∈ Finset.Icc 1 m,
      ((-1:ℝ) ^ (j - 1) / ((j - 1).factorial : ℝ)) * Dg03.D j n)
      + (dlt n - ∑ j ∈ Finset.Icc 1 m,
          ((-1:ℝ) ^ (j - 1) / ((j - 1).factorial : ℝ)) * Dg03.D j n) := by
  ring

set_option maxHeartbeats 2000000 in
lemma Qv_abs_le (N p m : ℕ) (hm : 1 ≤ m)
    {b : ℕ → ℝ} (hb : Dg03.bounded (JJ N) b)
    (ha : Dg03.bounded (JJ N) (fun y => b (N - y))) :
    |Qv N p b| ≤
      (∑ j ∈ Finset.Icc 1 m,
        (1 / ((j - 1).factorial : ℝ)) *
          (|Dg03.corr (JJ N) b (fun y => b (N - y)) j p|
           + (j : ℝ) * |Dg03.corr (JJ N) b (fun y => b (N - y)) (j - 1) p|))
      + (1 / ((m - 1).factorial : ℝ)) *
          ∑ x ∈ JJ N, ((Dg03.U (JJ N) p x).card : ℝ) *
            Dg03.D m (Dg03.U (JJ N) p x).card := by
  classical
  let a : ℕ → ℝ := fun y => b (N - y)
  have hdelta : ∀ x : ℕ,
      dlt (Dg03.U (JJ N) p x).card
        = (∑ j ∈ Finset.Icc 1 m,
            ((-1:ℝ) ^ (j - 1) / ((j - 1).factorial : ℝ)) *
              Dg03.D j (Dg03.U (JJ N) p x).card)
          + (dlt (Dg03.U (JJ N) p x).card
            - ∑ j ∈ Finset.Icc 1 m,
                ((-1:ℝ) ^ (j - 1) / ((j - 1).factorial : ℝ)) *
                  Dg03.D j (Dg03.U (JJ N) p x).card) := fun x => by ring
  have hTbound : ∀ x : ℕ,
      |dlt (Dg03.U (JJ N) p x).card
        - ∑ j ∈ Finset.Icc 1 m,
            ((-1:ℝ) ^ (j - 1) / ((j - 1).factorial : ℝ)) *
              Dg03.D j (Dg03.U (JJ N) p x).card|
        ≤ Dg03.D m (Dg03.U (JJ N) p x).card / ((m - 1).factorial : ℝ) :=
    fun x => delta_expand (Dg03.U (JJ N) p x).card m hm
  have hcorr : ∀ j : ℕ, 1 ≤ j →
      (∑ x ∈ JJ N, b x * (∑ y ∈ Dg03.U (JJ N) p x, a y) *
          Dg03.D j (Dg03.U (JJ N) p x).card)
        = Dg03.corr (JJ N) b a j p + (j : ℝ) * Dg03.corr (JJ N) b a (j - 1) p := by
    intro j hj
    have hsplit : ∀ x ∈ JJ N,
        b x * (∑ y ∈ Dg03.U (JJ N) p x, a y) * Dg03.D j (Dg03.U (JJ N) p x).card
          = b x * (∑ y ∈ Dg03.U (JJ N) p x, a y) * Dg03.P j (Dg03.U (JJ N) p x).card
            + (j : ℝ) * (b x * (∑ y ∈ Dg03.U (JJ N) p x, a y) *
                Dg03.P (j - 1) (Dg03.U (JJ N) p x).card) := by
      intro x _
      rw [D_split j (Dg03.U (JJ N) p x).card]
      ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    · rw [Dg03.corr]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Dg03.row, Dg03.wt]
      ring
    · rw [Dg03.corr]
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Dg03.row, Dg03.wt]
      ring
  have hexpand : Qv N p b
      = (∑ j ∈ Finset.Icc 1 m,
          ((-1:ℝ) ^ (j - 1) / ((j - 1).factorial : ℝ)) *
            (Dg03.corr (JJ N) b a j p + (j : ℝ) * Dg03.corr (JJ N) b a (j - 1) p))
        + ∑ x ∈ JJ N, b x * (∑ y ∈ Dg03.U (JJ N) p x, a y) *
            (dlt (Dg03.U (JJ N) p x).card
              - ∑ j ∈ Finset.Icc 1 m,
                  ((-1:ℝ) ^ (j - 1) / ((j - 1).factorial : ℝ)) *
                    Dg03.D j (Dg03.U (JJ N) p x).card) := by
    rw [Qv]
    have hstep : ∀ x ∈ JJ N,
        b x * (∑ y ∈ Dg03.U (JJ N) p x, a y) * dlt (Dg03.U (JJ N) p x).card
          = (∑ j ∈ Finset.Icc 1 m,
              ((-1:ℝ) ^ (j - 1) / ((j - 1).factorial : ℝ)) *
                (b x * (∑ y ∈ Dg03.U (JJ N) p x, a y) *
                  Dg03.D j (Dg03.U (JJ N) p x).card))
            + b x * (∑ y ∈ Dg03.U (JJ N) p x, a y) *
                (dlt (Dg03.U (JJ N) p x).card
                  - ∑ j ∈ Finset.Icc 1 m,
                      ((-1:ℝ) ^ (j - 1) / ((j - 1).factorial : ℝ)) *
                        Dg03.D j (Dg03.U (JJ N) p x).card) := by
      intro x _
      nth_rewrite 1 [hdelta x]
      rw [mul_add, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← Finset.mul_sum, hcorr j (Finset.mem_Icc.mp hj).1]
  rw [hexpand]
  calc |(∑ j ∈ Finset.Icc 1 m,
          ((-1:ℝ) ^ (j - 1) / ((j - 1).factorial : ℝ)) *
            (Dg03.corr (JJ N) b a j p + (j : ℝ) * Dg03.corr (JJ N) b a (j - 1) p))
        + ∑ x ∈ JJ N, b x * (∑ y ∈ Dg03.U (JJ N) p x, a y) * _|
      ≤ |∑ j ∈ Finset.Icc 1 m,
          ((-1:ℝ) ^ (j - 1) / ((j - 1).factorial : ℝ)) *
            (Dg03.corr (JJ N) b a j p + (j : ℝ) * Dg03.corr (JJ N) b a (j - 1) p)|
        + |∑ x ∈ JJ N, b x * (∑ y ∈ Dg03.U (JJ N) p x, a y) *
            (dlt (Dg03.U (JJ N) p x).card
              - ∑ j ∈ Finset.Icc 1 m,
                  ((-1:ℝ) ^ (j - 1) / ((j - 1).factorial : ℝ)) *
                    Dg03.D j (Dg03.U (JJ N) p x).card)| := abs_add_le _ _
    _ ≤ (∑ j ∈ Finset.Icc 1 m,
          (1 / ((j - 1).factorial : ℝ)) *
            (|Dg03.corr (JJ N) b a j p| + (j : ℝ) * |Dg03.corr (JJ N) b a (j - 1) p|))
        + (1 / ((m - 1).factorial : ℝ)) *
            ∑ x ∈ JJ N, ((Dg03.U (JJ N) p x).card : ℝ) *
              Dg03.D m (Dg03.U (JJ N) p x).card := by
      apply add_le_add
      · calc |∑ j ∈ Finset.Icc 1 m, _|
            ≤ ∑ j ∈ Finset.Icc 1 m,
                |((-1:ℝ) ^ (j - 1) / ((j - 1).factorial : ℝ)) *
                  (Dg03.corr (JJ N) b a j p + (j : ℝ) * Dg03.corr (JJ N) b a (j - 1) p)| :=
                Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j ∈ Finset.Icc 1 m,
                (1 / ((j - 1).factorial : ℝ)) *
                  (|Dg03.corr (JJ N) b a j p| + (j : ℝ) * |Dg03.corr (JJ N) b a (j - 1) p|) := by
            refine Finset.sum_le_sum fun j hj => ?_
            rw [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
              abs_of_pos (by positivity : (0:ℝ) < ((j - 1).factorial : ℝ))]
            have h1 : |Dg03.corr (JJ N) b a j p + (j : ℝ) * Dg03.corr (JJ N) b a (j - 1) p|
                ≤ |Dg03.corr (JJ N) b a j p| + (j : ℝ) * |Dg03.corr (JJ N) b a (j - 1) p| := by
              calc |Dg03.corr (JJ N) b a j p + (j : ℝ) * Dg03.corr (JJ N) b a (j - 1) p|
                  ≤ |Dg03.corr (JJ N) b a j p| + |(j : ℝ) * Dg03.corr (JJ N) b a (j - 1) p| := abs_add_le _ _
                _ = |Dg03.corr (JJ N) b a j p| + (j : ℝ) * |Dg03.corr (JJ N) b a (j - 1) p| := by
                    rw [abs_mul]
                    have hj0 : |(j : ℝ)| = (j : ℝ) := abs_of_nonneg (Nat.cast_nonneg j)
                    rw [hj0]
            exact mul_le_mul_of_nonneg_left h1 (by positivity)
      · calc |∑ x ∈ JJ N, b x * (∑ y ∈ Dg03.U (JJ N) p x, a y) * _|
            ≤ ∑ x ∈ JJ N, |b x * (∑ y ∈ Dg03.U (JJ N) p x, a y) * _| :=
                Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ x ∈ JJ N, ((Dg03.U (JJ N) p x).card : ℝ) *
                Dg03.D m (Dg03.U (JJ N) p x).card / ((m - 1).factorial : ℝ) := by
            refine Finset.sum_le_sum fun x hx => ?_
            have hbx : |b x| ≤ 1 := hb x hx
            have hA : |∑ y ∈ Dg03.U (JJ N) p x, a y| ≤ ((Dg03.U (JJ N) p x).card : ℝ) := by
              calc |∑ y ∈ Dg03.U (JJ N) p x, a y|
                  ≤ ∑ y ∈ Dg03.U (JJ N) p x, |a y| := Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ _y ∈ Dg03.U (JJ N) p x, (1:ℝ) := by
                    refine Finset.sum_le_sum fun y hy => ?_
                    exact ha y (Dg03.Usub (JJ N) p x hy)
                _ = ((Dg03.U (JJ N) p x).card : ℝ) := by
                    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
            have hTx := hTbound x
            set T := dlt (Dg03.U (JJ N) p x).card
              - ∑ j ∈ Finset.Icc 1 m,
                  ((-1:ℝ) ^ (j - 1) / ((j - 1).factorial : ℝ)) *
                    Dg03.D j (Dg03.U (JJ N) p x).card with hTdef
            have h1 : |b x * (∑ y ∈ Dg03.U (JJ N) p x, a y) * T|
                = |b x| * |∑ y ∈ Dg03.U (JJ N) p x, a y| * |T| := by
              rw [mul_assoc, abs_mul, abs_mul]
              ring
            rw [h1]
            have hprod : |b x| * |∑ y ∈ Dg03.U (JJ N) p x, a y| * |T|
                ≤ 1 * ((Dg03.U (JJ N) p x).card : ℝ) *
                    (Dg03.D m (Dg03.U (JJ N) p x).card / ((m - 1).factorial : ℝ)) := by
              apply mul_le_mul
              · exact mul_le_mul hbx hA (abs_nonneg _) (by norm_num)
              · exact hTx
              · exact abs_nonneg _
              · exact mul_nonneg zero_le_one (Nat.cast_nonneg _)
            calc |b x| * |∑ y ∈ Dg03.U (JJ N) p x, a y| * |T|
                ≤ 1 * ((Dg03.U (JJ N) p x).card : ℝ) *
                    (Dg03.D m (Dg03.U (JJ N) p x).card / ((m - 1).factorial : ℝ)) := hprod
              _ = ((Dg03.U (JJ N) p x).card : ℝ) *
                    Dg03.D m (Dg03.U (JJ N) p x).card / ((m - 1).factorial : ℝ) := by ring
          _ = (1 / ((m - 1).factorial : ℝ)) *
                ∑ x ∈ JJ N, ((Dg03.U (JJ N) p x).card : ℝ) *
                  Dg03.D m (Dg03.U (JJ N) p x).card := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => by ring

set_option maxHeartbeats 2000000 in
lemma Qv_sum_abs_le (N m : ℕ) (hm : 1 ≤ m)
    {b : ℕ → ℝ} (hb : Dg03.bounded (JJ N) b)
    (ha : Dg03.bounded (JJ N) (fun y => b (N - y))) :
    ∑ p ∈ Dg03.primes (JJ N).card, |Qv N p b|
      ≤ (∑ j ∈ Finset.Icc 1 m,
          (1 / ((j - 1).factorial : ℝ)) *
            ((∑ p ∈ Dg03.primes (JJ N).card,
                |Dg03.corr (JJ N) b (fun y => b (N - y)) j p|)
             + (j : ℝ) * (∑ p ∈ Dg03.primes (JJ N).card,
                |Dg03.corr (JJ N) b (fun y => b (N - y)) (j - 1) p|)))
        + (1 / ((m - 1).factorial : ℝ)) *
            (Dg03.mass (JJ N) (m + 1) + (m : ℝ) * Dg03.mass (JJ N) m) := by
  calc ∑ p ∈ Dg03.primes (JJ N).card, |Qv N p b|
      ≤ ∑ p ∈ Dg03.primes (JJ N).card,
          ((∑ j ∈ Finset.Icc 1 m,
              (1 / ((j - 1).factorial : ℝ)) *
                (|Dg03.corr (JJ N) b (fun y => b (N - y)) j p|
                 + (j : ℝ) * |Dg03.corr (JJ N) b (fun y => b (N - y)) (j - 1) p|))
            + (1 / ((m - 1).factorial : ℝ)) *
                ∑ x ∈ JJ N, ((Dg03.U (JJ N) p x).card : ℝ) *
                  Dg03.D m (Dg03.U (JJ N) p x).card) :=
        Finset.sum_le_sum fun p _ => Qv_abs_le N p m hm hb ha
    _ = _ := by
        rw [Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.mul_sum]
          congr 1
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        · rw [← Finset.mul_sum]
          congr 1
          rw [Dg03.mass, Dg03.mass, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [D_step m (Dg03.U (JJ N) p x).card]

set_option maxHeartbeats 2000000 in
lemma corr_one_eq (N p j : ℕ) (hj : 1 ≤ j) (b : ℕ → ℝ) :
    Dg03.corr (JJ N) b (fun _ => 1) (j - 1) p
      = ∑ x ∈ JJ N, b x * Dg03.D j (Dg03.U (JJ N) p x).card := by
  rw [Dg03.corr]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Dg03.row, Dg03.wt]
  have h1 : (∑ y ∈ Dg03.U (JJ N) p x, (1:ℝ)) = ((Dg03.U (JJ N) p x).card : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [h1]
  have h2 := D_eq_n_mul_P (j - 1) (Dg03.U (JJ N) p x).card
  have e : j - 1 + 1 = j := by omega
  rw [e] at h2
  rw [h2]

set_option maxHeartbeats 2000000 in
lemma SBv_abs_le (N p m : ℕ) (hm : 1 ≤ m)
    {b : ℕ → ℝ} (hb : Dg03.bounded (JJ N) b) :
    |SBv N p b| ≤
      (∑ j ∈ Finset.Icc 1 m,
        (1 / ((j - 1).factorial : ℝ)) * |Dg03.corr (JJ N) b (fun _ => 1) (j - 1) p|)
      + (1 / ((m - 1).factorial : ℝ)) *
          ∑ x ∈ JJ N, Dg03.D m (Dg03.U (JJ N) p x).card := by
  classical
  let Tf : ℕ → ℝ := fun x => dlt (Dg03.U (JJ N) p x).card
      - ∑ j ∈ Finset.Icc 1 m,
          ((-1:ℝ) ^ (j - 1) / ((j - 1).factorial : ℝ)) *
            Dg03.D j (Dg03.U (JJ N) p x).card
  have hTb : ∀ x, |Tf x| ≤ Dg03.D m (Dg03.U (JJ N) p x).card / ((m - 1).factorial : ℝ) :=
    fun x => delta_expand (Dg03.U (JJ N) p x).card m hm
  have hexp : SBv N p b
      = (∑ j ∈ Finset.Icc 1 m,
          ((-1:ℝ) ^ (j - 1) / ((j - 1).factorial : ℝ)) *
            Dg03.corr (JJ N) b (fun _ => 1) (j - 1) p)
        + ∑ x ∈ JJ N, b x * Tf x := by
    rw [SBv]
    have hstep : ∀ x ∈ JJ N, b x * dlt (Dg03.U (JJ N) p x).card
        = (∑ j ∈ Finset.Icc 1 m,
            ((-1:ℝ) ^ (j - 1) / ((j - 1).factorial : ℝ)) *
              (b x * Dg03.D j (Dg03.U (JJ N) p x).card)) + b x * Tf x := by
      intro x _
      have hd : dlt (Dg03.U (JJ N) p x).card
          = (∑ j ∈ Finset.Icc 1 m,
              ((-1:ℝ) ^ (j - 1) / ((j - 1).factorial : ℝ)) *
                Dg03.D j (Dg03.U (JJ N) p x).card) + Tf x := by
        simp only [Tf]; ring
      rw [hd, mul_add, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← Finset.mul_sum, corr_one_eq N p j (Finset.mem_Icc.mp hj).1 b]
  rw [hexp]
  calc |(∑ j ∈ Finset.Icc 1 m,
          ((-1:ℝ) ^ (j - 1) / ((j - 1).factorial : ℝ)) *
            Dg03.corr (JJ N) b (fun _ => 1) (j - 1) p)
        + ∑ x ∈ JJ N, b x * Tf x|
      ≤ |∑ j ∈ Finset.Icc 1 m,
          ((-1:ℝ) ^ (j - 1) / ((j - 1).factorial : ℝ)) *
            Dg03.corr (JJ N) b (fun _ => 1) (j - 1) p|
        + |∑ x ∈ JJ N, b x * Tf x| := abs_add_le _ _
    _ ≤ (∑ j ∈ Finset.Icc 1 m,
          (1 / ((j - 1).factorial : ℝ)) * |Dg03.corr (JJ N) b (fun _ => 1) (j - 1) p|)
        + (1 / ((m - 1).factorial : ℝ)) *
            ∑ x ∈ JJ N, Dg03.D m (Dg03.U (JJ N) p x).card := by
      apply add_le_add
      · calc |∑ j ∈ Finset.Icc 1 m, _|
            ≤ ∑ j ∈ Finset.Icc 1 m,
                |((-1:ℝ) ^ (j - 1) / ((j - 1).factorial : ℝ)) *
                  Dg03.corr (JJ N) b (fun _ => 1) (j - 1) p| :=
                Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j ∈ Finset.Icc 1 m,
                (1 / ((j - 1).factorial : ℝ)) *
                  |Dg03.corr (JJ N) b (fun _ => 1) (j - 1) p| := by
            refine Finset.sum_le_sum fun j hj => ?_
            rw [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
              abs_of_pos (by positivity : (0:ℝ) < ((j - 1).factorial : ℝ))]
      · calc |∑ x ∈ JJ N, b x * Tf x|
            ≤ ∑ x ∈ JJ N, |b x * Tf x| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ x ∈ JJ N, |Tf x| := by
              refine Finset.sum_le_sum fun x hx => ?_
              rw [abs_mul]
              exact mul_le_of_le_one_left (abs_nonneg _) (hb x hx)
          _ ≤ ∑ x ∈ JJ N, Dg03.D m (Dg03.U (JJ N) p x).card / ((m - 1).factorial : ℝ) :=
              Finset.sum_le_sum fun x _ => hTb x
          _ = (1 / ((m - 1).factorial : ℝ)) *
                ∑ x ∈ JJ N, Dg03.D m (Dg03.U (JJ N) p x).card := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun x _ => by ring

set_option maxHeartbeats 2000000 in
lemma SBv_sum_abs_le (N m : ℕ) (hm : 1 ≤ m)
    {b : ℕ → ℝ} (hb : Dg03.bounded (JJ N) b) :
    ∑ p ∈ Dg03.primes (JJ N).card, |SBv N p b|
      ≤ (∑ j ∈ Finset.Icc 1 m,
          (1 / ((j - 1).factorial : ℝ)) *
            (∑ p ∈ Dg03.primes (JJ N).card,
              |Dg03.corr (JJ N) b (fun _ => 1) (j - 1) p|))
        + (1 / ((m - 1).factorial : ℝ)) * Dg03.mass (JJ N) m := by
  calc ∑ p ∈ Dg03.primes (JJ N).card, |SBv N p b|
      ≤ ∑ p ∈ Dg03.primes (JJ N).card,
          ((∑ j ∈ Finset.Icc 1 m,
              (1 / ((j - 1).factorial : ℝ)) *
                |Dg03.corr (JJ N) b (fun _ => 1) (j - 1) p|)
            + (1 / ((m - 1).factorial : ℝ)) *
                ∑ x ∈ JJ N, Dg03.D m (Dg03.U (JJ N) p x).card) :=
        Finset.sum_le_sum fun p _ => SBv_abs_le N p m hm hb
    _ = _ := by
        rw [Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.mul_sum]
        · rw [← Finset.mul_sum, Dg03.mass]


lemma Err_le_card (N p : ℕ) : Err N p ≤ ((BB N p).card : ℝ) := by
  rw [Err]
  split_ifs with h
  · positivity
  · have hd : 0 < ((BB N p).card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
    have hu : ((Us N p).card : ℝ) ≤ ((BB N p).card : ℝ) := by
      apply Nat.cast_le.mpr
      rw [← card_PPairs]
      exact Finset.card_le_card (Finset.filter_subset _ _)
    have hv : ((Vs N p).card : ℝ) ≤ ((BB N p).card : ℝ) := by
      apply Nat.cast_le.mpr
      rw [← card_PPairs]
      exact Finset.card_le_card (Finset.filter_subset _ _)
    have hw : ((Us N p ∩ Vs N p).card : ℝ) ≤ ((BB N p).card : ℝ) := by
      apply Nat.cast_le.mpr
      rw [← card_PPairs]
      have hsub : Us N p ∩ Vs N p ⊆ PPairs N p :=
        (Finset.inter_subset_left).trans (Finset.filter_subset _ _)
      exact Finset.card_le_card hsub
    have hx0 : 0 ≤ ((Us N p).card : ℝ) * (Vs N p).card / ((BB N p).card : ℝ) :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hd.le
    have hxle : ((Us N p).card : ℝ) * (Vs N p).card / ((BB N p).card : ℝ)
        ≤ ((BB N p).card : ℝ) := by
      rw [div_le_iff₀ hd]
      nlinarith [hu, hv, hd]
    rw [abs_le]
    constructor <;> linarith

lemma totient_ratio_ge_one {N : ℕ} (hN : 1 ≤ N) :
    (1:ℝ) ≤ (N:ℝ) / (Nat.totient N : ℝ) := by
  have hpos : (0:ℝ) < (Nat.totient N : ℝ) := by
    exact_mod_cast (Nat.totient_pos.mpr (by omega : 0 < N))
  rw [le_div_iff₀ hpos, one_mul]
  exact_mod_cast Nat.totient_le N

lemma log_sq_le (N : ℕ) (hL : 1 ≤ Dg03.L N) :
    (Real.log N)^2 ≤ 4 * ((Dg03.L N : ℝ))^2 := by
  have hlog := Dg03.log_le N hL
  have h0 : 0 ≤ Real.log N := Real.log_nonneg (by
    have hL1 : 1 ≤ Dg03.L N := hL
    have h2 := Dg03.lN N
    have h1N : (1:ℝ) ≤ (N:ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    exact h1N)
  nlinarith [hlog, h0]

end

end Ed04

open Ed04

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem Conjectures.TriangleLogSaving.Ed04 : (open scoped Classical in
let rough := fun n x : ℕ => ∀ p ∈ Finset.Icc 2 n, Nat.Prime p → p^3 ≤ n → ¬ p ∣ x
∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, 8 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → Even N →
 let T := (N:ℝ)/(Real.log N)^2
 let R := (N:ℝ)/Nat.totient N
 let J := (Finset.Icc 1 (N-1)).filter fun x =>
   N ≤ 3*x ∧ 3*x ≤ 2*N ∧ rough N x ∧ rough N (N-x)
 let S := (Finset.Ico J.card (2*J.card)).filter Nat.Prime
 let m := fun p a : ℕ => (J.filter fun y => y % p = a % p).card
 let err := fun p : ℕ =>
  let B := J.filter fun x => m p x = 2
  let pairs := (B ×ˢ B).filter fun z => z.1 ≠ z.2 ∧ z.1 % p = z.2 % p
  let U := pairs.filter fun z => Nat.Prime z.1
  let V := pairs.filter fun z => Nat.Prime (N-z.2)
  if B.card = 0 then (0:ℝ) else |((U ∩ V).card:ℝ) - (U.card:ℝ)*V.card/B.card|
 (∑ p ∈ S, err p) ≤ ε*S.card*T*R) := by
  classical
  intro rough ε hε
  obtain ⟨n₁, h₁⟩ := Dg03.brun
  obtain ⟨n₂, h₂⟩ := Dg03.mix
  obtain ⟨m₀, hp⟩ := Dg03.prime_mass
  obtain ⟨r₀, hr₀⟩ := exists_nat_gt (max (1:ℝ) (64 / ε))
  obtain ⟨T₀, ht⟩ := eventually_atTop.mp Dg03.large_eventually
  obtain ⟨V₀, hv⟩ := eventually_atTop.mp
    (Dg03.R_top.eventually (eventually_ge_atTop (max r₀ 10)))
  obtain ⟨K₀, hK⟩ := eventually_atTop.mp (Dg03.K_top.eventually (eventually_ge_atTop 3))
  refine ⟨max (max (max (max 8 n₁) n₂) (m₀^2)) (max (max T₀ V₀) K₀), by omega, ?_⟩
  intro N hN hEven
  have hrough : rough = Dg03.rough := rfl
  dsimp only
  simp only [hrough]
  change (∑ p ∈ Dg03.primes (JJ N).card, Err N p) ≤
    ε * (Dg03.primes (JJ N).card).card * ((N:ℝ)/(Real.log N)^2) * ((N:ℝ)/Nat.totient N)
  have hN8 : 8 ≤ N := by omega
  have hN2 : 2 ≤ N := by omega
  have hlarge : Dg03.Large N := ht N (by omega)
  have hRge : max r₀ 10 ≤ Dg03.R N := hv N (by omega)
  have hK3 : 3 ≤ Dg03.K N := hK N (by omega)
  have hK2 : 2 ≤ Dg03.K N := by omega
  have hR64 : 64 ≤ ε * (Dg03.R N : ℝ) := by
    have h1 : (r₀ : ℝ) ≤ (Dg03.R N : ℝ) := by
      exact_mod_cast (le_trans (le_max_left _ _) hRge)
    have h2 : (r₀ : ℝ) > 64 / ε := lt_of_le_of_lt (le_max_right _ _) hr₀
    calc (64:ℝ) = (64 / ε) * ε := by field_simp
      _ ≤ (r₀ : ℝ) * ε := by gcongr
      _ ≤ (Dg03.R N : ℝ) * ε := by gcongr
      _ = ε * (Dg03.R N : ℝ) := by ring
  have hR1 : (1:ℝ) ≤ (Dg03.R N : ℝ) := by
    have h10 : (10:ℕ) ≤ Dg03.R N := le_trans (le_max_right _ _) hRge
    exact_mod_cast (by omega : 1 ≤ Dg03.R N)
  have hTot : (1:ℝ) ≤ (N:ℝ) / (Nat.totient N : ℝ) := totient_ratio_ge_one (by omega)
  have hTnonneg : 0 ≤ (N:ℝ)/(Real.log N)^2 := by
    apply div_nonneg (Nat.cast_nonneg _)
    have h1N : (1:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 1 < N)
    have : (0:ℝ) < Real.log N := Real.log_pos h1N
    positivity
  by_cases hcase : N ≤ (JJ N).card * Dg03.W N
  · obtain ⟨ν, hFlat, hl⟩ := h₁ N (by omega)
    have hMix : Dg03.Mixing N ν := h₂ N (by omega) ν hFlat
    have hJsub : JJ N ⊆ Dg03.X N := by
      intro x hx
      rw [mem_JJ_iff] at hx
      simp only [Dg03.X, Finset.mem_Icc]
      omega
    have hdens : ∀ x ∈ JJ N, 1 ≤ Dg03.dens N * ν x := by
      intro x hx
      have hx' := mem_JJ_iff.mp hx
      have hmem : x ∈ Finset.Icc 1 (N - 1) := by
        simp only [Finset.mem_Icc]; omega
      have h₀ := hl x hmem hx'.2.2.2.2.1 hx'.2.2.2.2.2
      have hr' : (0:ℝ) < (Dg03.R N : ℝ) := hlarge.rp
      have hl' : (0:ℝ) < (Dg03.L N : ℝ) := hlarge.lp
      rw [Dg03.dens, div_mul_eq_mul_div, le_div_iff₀ (by positivity), one_mul]
      exact (div_le_iff₀ (by positivity)).mp h₀ |>.trans (mul_comm _ _).le
    have hpm : ((JJ N).card : ℝ) ≤ 4 * ∑ p ∈ Dg03.primes (JJ N).card, Real.log p :=
      hp (JJ N).card (hlarge.sqrt_le hcase (by omega))
    have s : Dg03.Setup N (JJ N) ν :=
      Dg03.Setup_of_pool hlarge hFlat hJsub hdens hcase hpm
    have hsM : 0 < (JJ N).card := by
      have := s.M2; omega
    have hMpos : (0:ℝ) < ((JJ N).card : ℝ) := by exact_mod_cast hsM
    have hCNpos : 0 < Dg03.C N := s.cp
    have hscpos : 0 < Dg03.scale (JJ N) := s.scale_pos
    let P0 : ℕ → ℝ := fun x => if Nat.Prime x then 1 else 0
    let c : ℝ := (∑ z ∈ JJ N, P0 z) / ((JJ N).card : ℝ)
    let b : ℕ → ℝ := fun x => P0 x - c
    have hP0le : ∀ x, P0 x ≤ 1 := fun x => by
      simp only [P0]; split_ifs <;> norm_num
    have hP0nn : ∀ x, 0 ≤ P0 x := fun x => by
      simp only [P0]; split_ifs <;> norm_num
    have hcnn : 0 ≤ c := div_nonneg (Finset.sum_nonneg fun z _ => hP0nn z) hMpos.le
    have hcle : c ≤ 1 := by
      have hsum : (∑ z ∈ JJ N, P0 z) ≤ ((JJ N).card : ℝ) := by
        calc (∑ z ∈ JJ N, P0 z) ≤ ∑ _z ∈ JJ N, (1:ℝ) :=
              Finset.sum_le_sum fun z _ => hP0le z
          _ = ((JJ N).card : ℝ) := by simp
      rw [show c = (∑ z ∈ JJ N, P0 z) / ((JJ N).card : ℝ) from rfl]
      exact (div_le_one hMpos).mpr hsum
    have hb : Dg03.bounded (JJ N) b := by
      intro x _
      have h1 := hP0nn x
      have h2 := hP0le x
      rw [abs_le]
      constructor <;> simp only [b] <;> linarith
    have hz : ∑ x ∈ JJ N, b x = 0 := by
      have hsumc : (∑ z ∈ JJ N, P0 z) = c * ((JJ N).card : ℝ) := by
        simp only [c]
        field_simp
      simp only [b, Finset.sum_sub_distrib, hsumc]
      rw [Finset.sum_const, nsmul_eq_mul]
      ring
    have ha : Dg03.bounded (JJ N) (fun y => b (N - y)) := by
      intro y hy
      have hyJ : N - y ∈ JJ N := (JJ_symm hN2).mp hy
      exact hb _ hyJ
    have hbc : ∀ x ∈ JJ N, (if Nat.Prime x then (1:ℝ) else 0) = b x + c := by
      intro x _
      simp only [b, P0]
      ring
    have hsum_err : ∑ p ∈ Dg03.primes (JJ N).card, Err N p
        ≤ ∑ p ∈ Dg03.primes (JJ N).card, |Qv N p b|
          + ∑ p ∈ Dg03.primes (JJ N).card, |SBv N p b| := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun p _ => Err_le_of hN2 (b := b) (c := c) hbc hb
    set m := Dg03.K N - 1 with hm_def
    have hm1 : 1 ≤ m := by omega
    have hmK : m + 1 ≤ Dg03.K N := by omega
    have hmK' : m ≤ Dg03.K N := by omega
    have hQ := Qv_sum_abs_le (N := N) (m := m) hm1 hb ha
    have hS := SBv_sum_abs_le (N := N) (m := m) hm1 hb
    have hcorrA : ∀ j, j + 1 ≤ Dg03.K N →
        (∑ p ∈ Dg03.primes (JJ N).card,
          |Dg03.corr (JJ N) b (fun y => b (N - y)) j p|)
          ≤ Dg03.scale (JJ N) / Dg03.C N := fun j hj =>
      Dg03.corr_bound s hMix hj hb hz ha
    have hcorrB : ∀ j, j + 1 ≤ Dg03.K N →
        (∑ p ∈ Dg03.primes (JJ N).card,
          |Dg03.corr (JJ N) b (fun _ => 1) j p|)
          ≤ Dg03.scale (JJ N) / Dg03.C N := fun j hj =>
      Dg03.corr_bound s hMix hj hb hz (by intro y _; norm_num)
    have hmass1 : Dg03.mass (JJ N) (m + 1) ≤ (3:ℝ)^(m + 1) * Dg03.scale (JJ N) :=
      Dg03.mass_bound s hMix hmK
    have hmass0 : Dg03.mass (JJ N) m ≤ (3:ℝ)^m * Dg03.scale (JJ N) :=
      Dg03.mass_bound s hMix hmK'
    set sc := Dg03.scale (JJ N) with hsc_def
    set CN := Dg03.C N with hCN_def
    set RN := (Dg03.R N : ℝ) with hRN_def
    set KK := (Dg03.K N : ℝ) with hKK_def
    have hKKge : (2:ℝ) ≤ KK := by rw [hKK_def]; exact_mod_cast hK2
    have hRNpos : 0 < RN := by rw [hRN_def]; exact_mod_cast (by omega : 0 < Dg03.R N)
    have hscnn : 0 ≤ sc := hscpos.le
    have hdivnn : 0 ≤ sc / CN := div_nonneg hscnn hCNpos.le
    have hterm1 : (∑ j ∈ Finset.Icc 1 m,
          (1 / ((j - 1).factorial : ℝ)) *
            ((∑ p ∈ Dg03.primes (JJ N).card,
                |Dg03.corr (JJ N) b (fun y => b (N - y)) j p|)
             + (j : ℝ) * (∑ p ∈ Dg03.primes (JJ N).card,
                |Dg03.corr (JJ N) b (fun y => b (N - y)) (j - 1) p|)))
        ≤ (KK + 1)^2 * (sc / CN) := by
      have h1 : ∀ j ∈ Finset.Icc 1 m,
          (1 / ((j - 1).factorial : ℝ)) *
            ((∑ p ∈ Dg03.primes (JJ N).card,
                |Dg03.corr (JJ N) b (fun y => b (N - y)) j p|)
             + (j : ℝ) * (∑ p ∈ Dg03.primes (JJ N).card,
                |Dg03.corr (JJ N) b (fun y => b (N - y)) (j - 1) p|))
          ≤ (1 + (j : ℝ)) * (sc / CN) := by
        intro j hj
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        have hjm : j ≤ m := (Finset.mem_Icc.mp hj).2
        have hA1 := hcorrA j (by omega)
        have hA0 := hcorrA (j - 1) (by omega)
        have hf1 : (1:ℝ) / ((j - 1).factorial : ℝ) ≤ 1 := by
          rw [div_le_one (by positivity)]
          exact_mod_cast Nat.factorial_pos (j - 1)
        calc (1 / ((j - 1).factorial : ℝ)) *
              ((∑ p ∈ Dg03.primes (JJ N).card, _) + (j : ℝ) * (∑ p ∈ Dg03.primes (JJ N).card, _))
            ≤ 1 * ((sc / CN) + (j : ℝ) * (sc / CN)) := by
              apply mul_le_mul hf1 _ (by positivity) (by norm_num)
              exact add_le_add hA1 (mul_le_mul_of_nonneg_left hA0 (Nat.cast_nonneg j))
          _ = (1 + (j : ℝ)) * (sc / CN) := by ring
      calc (∑ j ∈ Finset.Icc 1 m, _)
          ≤ ∑ j ∈ Finset.Icc 1 m, (1 + (j : ℝ)) * (sc / CN) :=
            Finset.sum_le_sum h1
        _ = (∑ j ∈ Finset.Icc 1 m, (1 + (j : ℝ))) * (sc / CN) := by
            rw [Finset.sum_mul]
        _ ≤ (KK + 1)^2 * (sc / CN) := by
            apply mul_le_mul_of_nonneg_right _ hdivnn
            have hsum : (∑ j ∈ Finset.Icc 1 m, (1 + (j : ℝ)))
                ≤ ∑ _j ∈ Finset.Icc 1 m, (KK + 1) := by
              refine Finset.sum_le_sum fun j hj => ?_
              have : (j : ℝ) ≤ ((m : ℕ) : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).2
              have hmK2 : ((m : ℕ) : ℝ) + 1 = KK := by
                rw [hm_def, hKK_def]
                have : m + 1 = Dg03.K N := by omega
                exact_mod_cast this
              linarith
            calc (∑ j ∈ Finset.Icc 1 m, (1 + (j : ℝ)))
                ≤ ∑ _j ∈ Finset.Icc 1 m, (KK + 1) := hsum
              _ = ((m : ℕ) : ℝ) * (KK + 1) := by
                  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
                  simp
              _ ≤ (KK + 1)^2 := by
                  have hmK2 : ((m : ℕ) : ℝ) + 1 = KK := by
                    rw [hm_def, hKK_def]
                    have : m + 1 = Dg03.K N := by omega
                    exact_mod_cast this
                  have hmn : (0:ℝ) ≤ (m : ℕ) := Nat.cast_nonneg m
                  have hKK1 : (0:ℝ) ≤ KK + 1 := by linarith
                  nlinarith
    have hfacK : ((Dg03.K N).factorial : ℝ)
        = (Dg03.K N : ℝ) * ((Dg03.K N : ℝ) - 1) * ((Dg03.K N - 2).factorial : ℝ) := by
      have h1 : (Dg03.K N).factorial
          = Dg03.K N * (Dg03.K N - 1) * (Dg03.K N - 2).factorial := by
        have a : (Dg03.K N).factorial = Dg03.K N * (Dg03.K N - 1).factorial := by
          have h : Dg03.K N - 1 + 1 = Dg03.K N := by omega
          rw [← h, Nat.factorial_succ, h]
        have b : (Dg03.K N - 1).factorial
            = (Dg03.K N - 1) * (Dg03.K N - 2).factorial := by
          have h : Dg03.K N - 2 + 1 = Dg03.K N - 1 := by omega
          rw [← h, Nat.factorial_succ, h]
        rw [a, b]; ring
      rw [h1, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ Dg03.K N)]
      try ring
    have hinvfac : (1:ℝ) / ((m - 1).factorial : ℝ)
        = ((Dg03.K N : ℝ) * ((Dg03.K N : ℝ) - 1)) / ((Dg03.K N).factorial : ℝ) := by
      have hm1e : m - 1 = Dg03.K N - 2 := by omega
      rw [hm1e, hfacK]
      have h1 : (Dg03.K N : ℝ) ≠ 0 := by positivity
      have h2 : ((Dg03.K N : ℝ) - 1) ≠ 0 := by
        have : (2:ℝ) ≤ (Dg03.K N : ℝ) := hKKge
        linarith
      have h3 : ((Dg03.K N - 2).factorial : ℝ) ≠ 0 := by positivity
      field_simp
    have hpow_bound : (3:ℝ)^(Dg03.K N) / ((Dg03.K N).factorial : ℝ) ≤ 1 / RN^110 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      rw [hRN_def]
      linarith [hlarge.fac]
    have hterm2 : (1 / ((m - 1).factorial : ℝ)) *
          (Dg03.mass (JJ N) (m + 1) + (m : ℝ) * Dg03.mass (JJ N) m)
        ≤ (2 * KK^3) * (sc / RN^110) := by
      have hstep : (1 / ((m - 1).factorial : ℝ)) *
            (Dg03.mass (JJ N) (m + 1) + (m : ℝ) * Dg03.mass (JJ N) m)
          ≤ (1 / ((m - 1).factorial : ℝ)) *
              ((3:ℝ)^(Dg03.K N) * sc + (Dg03.K N : ℝ) * ((3:ℝ)^(Dg03.K N - 1) * sc)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply add_le_add
        · have e : m + 1 = Dg03.K N := by omega
          simpa [e] using hmass1
        · have hpow : (3:ℝ)^m = (3:ℝ)^(Dg03.K N - 1) := by rw [hm_def]
          have hmle : (m : ℝ) ≤ (Dg03.K N : ℝ) := by
            exact_mod_cast (by omega : m ≤ Dg03.K N)
          calc (m : ℝ) * Dg03.mass (JJ N) m
              ≤ (m : ℝ) * ((3:ℝ)^m * sc) := mul_le_mul_of_nonneg_left hmass0 (Nat.cast_nonneg m)
            _ = (m : ℝ) * ((3:ℝ)^(Dg03.K N - 1) * sc) := by rw [hpow]
            _ ≤ (Dg03.K N : ℝ) * ((3:ℝ)^(Dg03.K N - 1) * sc) := by
                apply mul_le_mul_of_nonneg_right hmle
                positivity
      have hrearr : (1 / ((m - 1).factorial : ℝ)) *
            ((3:ℝ)^(Dg03.K N) * sc + (Dg03.K N : ℝ) * ((3:ℝ)^(Dg03.K N - 1) * sc))
          = (3:ℝ)^(Dg03.K N) / ((Dg03.K N).factorial : ℝ) *
              (((Dg03.K N : ℝ) * ((Dg03.K N : ℝ) - 1)) *
                (3 + (Dg03.K N : ℝ)) * sc / 3) := by
        rw [hinvfac]
        have hpow3 : (3:ℝ)^(Dg03.K N) = 3 * (3:ℝ)^(Dg03.K N - 1) := by
          rw [← pow_succ']
          congr 1
          omega
        have hfacnz : ((Dg03.K N).factorial : ℝ) ≠ 0 := by positivity
        rw [hpow3]
        field_simp
      refine le_trans hstep ?_
      rw [hrearr]
      have hA : (0:ℝ) ≤ (Dg03.K N : ℝ) * ((Dg03.K N : ℝ) - 1) := by
        have h3 : (2:ℝ) ≤ (Dg03.K N : ℝ) := hKKge
        exact mul_nonneg (by linarith) (by linarith)
      have hX : (0:ℝ) ≤ ((Dg03.K N : ℝ) * ((Dg03.K N : ℝ) - 1)) *
              (3 + (Dg03.K N : ℝ)) * sc / 3 := by
        apply div_nonneg
        · exact mul_nonneg (mul_nonneg hA (by linarith [hKKge])) hscnn
        · norm_num
      have hcoef : ((Dg03.K N : ℝ) * ((Dg03.K N : ℝ) - 1)) *
            (3 + (Dg03.K N : ℝ)) * sc / 3 ≤ 2 * KK^3 * sc := by
        have hbase : ((Dg03.K N : ℝ) * ((Dg03.K N : ℝ) - 1)) *
              (3 + (Dg03.K N : ℝ)) / 3 ≤ 2 * KK^3 := by
          rw [hKK_def]
          have h3 : (2:ℝ) ≤ (Dg03.K N : ℝ) := hKKge
          rw [div_le_iff₀ (by norm_num : (0:ℝ) < 3)]
          nlinarith [sq_nonneg ((Dg03.K N : ℝ) - 2), h3]
        have := mul_le_mul_of_nonneg_right hbase hscnn
        calc ((Dg03.K N : ℝ) * ((Dg03.K N : ℝ) - 1)) *
              (3 + (Dg03.K N : ℝ)) * sc / 3
            = (((Dg03.K N : ℝ) * ((Dg03.K N : ℝ) - 1)) *
              (3 + (Dg03.K N : ℝ)) / 3) * sc := by ring
          _ ≤ (2 * KK^3) * sc := this
          _ = 2 * KK^3 * sc := by ring
      calc (3:ℝ)^(Dg03.K N) / ((Dg03.K N).factorial : ℝ) *
              (((Dg03.K N : ℝ) * ((Dg03.K N : ℝ) - 1)) *
                (3 + (Dg03.K N : ℝ)) * sc / 3)
          ≤ (1 / RN^110) * (2 * KK^3 * sc) := by
            apply mul_le_mul hpow_bound hcoef hX (by positivity)
        _ = (2 * KK^3) * (sc / RN^110) := by ring
    have hSterm1 : (∑ j ∈ Finset.Icc 1 m,
          (1 / ((j - 1).factorial : ℝ)) *
            (∑ p ∈ Dg03.primes (JJ N).card,
              |Dg03.corr (JJ N) b (fun _ => 1) (j - 1) p|))
        ≤ KK * (sc / CN) := by
      have h1 : ∀ j ∈ Finset.Icc 1 m,
          (1 / ((j - 1).factorial : ℝ)) *
            (∑ p ∈ Dg03.primes (JJ N).card,
              |Dg03.corr (JJ N) b (fun _ => 1) (j - 1) p|)
          ≤ sc / CN := by
        intro j hj
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        have hjm : j ≤ m := (Finset.mem_Icc.mp hj).2
        have hB := hcorrB (j - 1) (by omega)
        have hf1 : (1:ℝ) / ((j - 1).factorial : ℝ) ≤ 1 := by
          rw [div_le_one (by positivity)]
          exact_mod_cast Nat.factorial_pos (j - 1)
        calc (1 / ((j - 1).factorial : ℝ)) * (∑ p ∈ Dg03.primes (JJ N).card, _)
            ≤ 1 * (sc / CN) := mul_le_mul hf1 hB (by positivity) (by norm_num)
          _ = sc / CN := one_mul _
      calc (∑ j ∈ Finset.Icc 1 m, _)
          ≤ ∑ _j ∈ Finset.Icc 1 m, (sc / CN) := Finset.sum_le_sum h1
        _ = (m : ℝ) * (sc / CN) := by
            rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
        _ ≤ KK * (sc / CN) := by
            apply mul_le_mul_of_nonneg_right _ hdivnn
            rw [hKK_def]
            exact_mod_cast (by omega : m ≤ Dg03.K N)
    have hSterm2 : (1 / ((m - 1).factorial : ℝ)) * Dg03.mass (JJ N) m
        ≤ (KK^2) * (sc / RN^110) := by
      have hmass_bound : Dg03.mass (JJ N) m ≤ (3:ℝ)^(Dg03.K N - 1) * sc := by
        have e : m = Dg03.K N - 1 := hm_def
        simpa [e] using hmass0
      calc (1 / ((m - 1).factorial : ℝ)) * Dg03.mass (JJ N) m
          ≤ (1 / ((m - 1).factorial : ℝ)) * ((3:ℝ)^(Dg03.K N - 1) * sc) := by
            apply mul_le_mul_of_nonneg_left hmass_bound (by positivity)
        _ = (((Dg03.K N : ℝ) * ((Dg03.K N : ℝ) - 1)) / ((Dg03.K N).factorial : ℝ)) *
              ((3:ℝ)^(Dg03.K N - 1) * sc) := by rw [hinvfac]
        _ = ((Dg03.K N : ℝ) * ((Dg03.K N : ℝ) - 1)) *
              ((3:ℝ)^(Dg03.K N) / ((Dg03.K N).factorial : ℝ)) * sc / 3 := by
            have hpow3 : (3:ℝ)^(Dg03.K N) = 3 * (3:ℝ)^(Dg03.K N - 1) := by
              rw [← pow_succ']
              congr 1
              omega
            rw [hpow3]
            ring
        _ ≤ ((Dg03.K N : ℝ) * ((Dg03.K N : ℝ) - 1)) * (1 / RN^110) * sc / 3 := by
            have hA : (0:ℝ) ≤ (Dg03.K N : ℝ) * ((Dg03.K N : ℝ) - 1) := by
              have h3 : (2:ℝ) ≤ (Dg03.K N : ℝ) := hKKge
              exact mul_nonneg (by linarith) (by linarith)
            have h1 : ((Dg03.K N : ℝ) * ((Dg03.K N : ℝ) - 1)) *
                  ((3:ℝ)^(Dg03.K N) / ((Dg03.K N).factorial : ℝ)) * sc
                ≤ ((Dg03.K N : ℝ) * ((Dg03.K N : ℝ) - 1)) * (1 / RN^110) * sc := by
              have hm := mul_le_mul_of_nonneg_left hpow_bound hA
              exact mul_le_mul_of_nonneg_right hm hscnn
            exact div_le_div_of_nonneg_right h1 (by norm_num)
        _ ≤ KK^2 * (sc / RN^110) := by
            rw [hKK_def]
            have h3 : (2:ℝ) ≤ (Dg03.K N : ℝ) := hKKge
            have hcoef : ((Dg03.K N : ℝ) * ((Dg03.K N : ℝ) - 1)) / 3 ≤ (Dg03.K N : ℝ)^2 := by
              rw [div_le_iff₀ (by norm_num : (0:ℝ) < 3)]
              nlinarith [sq_nonneg ((Dg03.K N : ℝ)), h3]
            have h2 : (0:ℝ) ≤ (1 / RN^110) * sc := by
              apply mul_nonneg (by positivity) hscnn
            calc ((Dg03.K N : ℝ) * ((Dg03.K N : ℝ) - 1)) * (1 / RN^110) * sc / 3
                = (((Dg03.K N : ℝ) * ((Dg03.K N : ℝ) - 1)) / 3) * ((1 / RN^110) * sc) := by ring
              _ ≤ (Dg03.K N : ℝ)^2 * ((1 / RN^110) * sc) :=
                  mul_le_mul_of_nonneg_right hcoef h2
              _ = (Dg03.K N : ℝ)^2 * (sc / RN^110) := by ring
    have hCNge : RN^110 ≤ CN := by
      have hK1 : 1 ≤ Dg03.K N := hlarge.k1
      rw [hCN_def]
      change RN^110 ≤ (Dg03.R N : ℝ) ^ (1000 * Dg03.K N)
      rw [hRN_def]
      apply pow_le_pow_right₀ hR1
      omega
    have hQ_bound : ∑ p ∈ Dg03.primes (JJ N).card, |Qv N p b|
        ≤ (2 * KK^3 + (KK + 1)^2) * (sc / RN^110) := by
      have h1 := hQ.trans (add_le_add hterm1 hterm2)
      have h2 : (KK + 1)^2 * (sc / CN) ≤ (KK + 1)^2 * (sc / RN^110) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        exact div_le_div_of_nonneg_left hscnn (by positivity) hCNge
      linarith
    have hS_bound : ∑ p ∈ Dg03.primes (JJ N).card, |SBv N p b|
        ≤ (KK + KK^2) * (sc / RN^110) := by
      have h1 := hS.trans (add_le_add hSterm1 hSterm2)
      have h2 : KK * (sc / CN) ≤ KK * (sc / RN^110) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith [hKKge])
        exact div_le_div_of_nonneg_left hscnn (by positivity) hCNge
      linarith
    have htot : ∑ p ∈ Dg03.primes (JJ N).card, Err N p
        ≤ (2 * KK^3 + (KK + 1)^2 + KK^2 + KK) * (sc / RN^110) := by
      have hnn : 0 ≤ sc / RN^110 := by
        apply div_nonneg hscnn; positivity
      have := mul_le_mul_of_nonneg_right (add_le_add hQ_bound hS_bound) hnn
      rw [add_mul] at this
      linarith [hsum_err]
    have hcoef : (2 * KK^3 + (KK + 1)^2 + KK^2 + KK) ≤ 8 * KK^3 := by
      have h1 : (KK + 1)^2 ≤ 2 * KK^3 := by
        have h1a : (KK + 1)^2 ≤ (2*KK)^2 := by nlinarith [hKKge, sq_nonneg KK]
        have h1b : (2*KK)^2 = 4 * KK^2 := by ring
        have h1c : 4 * KK^2 ≤ 2 * KK^3 := by nlinarith [hKKge, sq_nonneg KK]
        linarith
      have h2 : KK^2 ≤ KK^3 := by nlinarith [hKKge, sq_nonneg KK]
      have h3 : KK ≤ KK^3 := by nlinarith [hKKge, sq_nonneg KK]
      linarith
    have hstep_coef : (2 * KK^3 + (KK+1)^2 + KK^2 + KK) * (sc / RN^110) ≤
        8 * KK^3 * (sc / RN^110) := by
      apply mul_le_mul_of_nonneg_right hcoef
      apply div_nonneg hscnn; positivity
    have htot2 : ∑ p ∈ Dg03.primes (JJ N).card, Err N p ≤ 8 * KK^3 * (sc / RN^110) := by
      linarith [htot, hstep_coef]
    have hlogpos : 0 < (Real.log N)^2 := by
      have h1N : (1:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 1 < N)
      have : (0:ℝ) < Real.log N := Real.log_pos h1N
      positivity
    have hLnat : 1 ≤ Dg03.L N := by
      have : (10:ℝ) ≤ (Dg03.L N : ℝ) := hlarge.l
      exact_mod_cast (by linarith : (1:ℝ) ≤ (Dg03.L N : ℝ))
    have hlogsq := log_sq_le N hLnat
    have hMbound : ((JJ N).card : ℝ) * ((Dg03.L N : ℝ))^2
        ≤ 2 * (N:ℝ) * RN^100 := by
      have h := s.Mbound
      have h' : ((JJ N).card : ℝ) * ((Dg03.L N : ℝ))^2 ≤
          2 * (N:ℝ) * (Dg03.R N : ℝ)^100 := h
      rwa [hRN_def]
    have hMT : ((JJ N).card : ℝ) ≤ 8 * RN^100 * ((N:ℝ)/(Real.log N)^2) := by
      have h1 : ((JJ N).card : ℝ) * (Real.log N)^2 ≤ 8 * (N:ℝ) * RN^100 := by
        calc ((JJ N).card : ℝ) * (Real.log N)^2
            ≤ ((JJ N).card : ℝ) * (4 * ((Dg03.L N : ℝ))^2) := by
              apply mul_le_mul_of_nonneg_left hlogsq hMpos.le
          _ = 4 * (((JJ N).card : ℝ) * ((Dg03.L N : ℝ))^2) := by ring
          _ ≤ 4 * (2 * (N:ℝ) * RN^100) := by gcongr
          _ = 8 * (N:ℝ) * RN^100 := by ring
      calc ((JJ N).card : ℝ) ≤ (8 * (N:ℝ) * RN^100) / (Real.log N)^2 := by
            rw [le_div_iff₀ hlogpos]; linarith [h1]
        _ = 8 * RN^100 * ((N:ℝ)/(Real.log N)^2) := by ring
    have hsc_eq : sc = ((JJ N).card : ℝ) * ((Dg03.primes (JJ N).card).card : ℝ) := rfl
    have hRK : KK ≤ RN := by
      rw [hKK_def, hRN_def]
      exact_mod_cast Dg03.kR N
    have hfinal : 64 * KK^3 ≤ ε * RN^10 := by
      have ha : KK^3 ≤ RN^3 := by gcongr
      calc 64 * KK^3 ≤ 64 * RN^3 := by gcongr
        _ ≤ (ε * RN) * RN^3 := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            rw [hRN_def] at hR64
            exact hR64
        _ = ε * RN^4 := by ring
        _ ≤ ε * RN^10 := by
            apply mul_le_mul_of_nonneg_left _ hε.le
            apply pow_le_pow_right₀ hR1 (by norm_num)
    calc ∑ p ∈ Dg03.primes (JJ N).card, Err N p
        ≤ 8 * KK^3 * (sc / RN^110) := htot2
      _ = 8 * KK^3 * (((JJ N).card : ℝ) * ((Dg03.primes (JJ N).card).card : ℝ)) / RN^110 := by
            rw [hsc_eq]; ring
      _ ≤ 8 * KK^3 * ((8 * RN^100 * ((N:ℝ)/(Real.log N)^2)) *
            ((Dg03.primes (JJ N).card).card : ℝ)) / RN^110 := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul_of_nonneg_right hMT (Nat.cast_nonneg _)
      _ = 64 * KK^3 * ((Dg03.primes (JJ N).card).card : ℝ) * ((N:ℝ)/(Real.log N)^2) / RN^10 := by
            have hRN110 : RN^110 = RN^10 * RN^100 := by
              rw [← pow_add]
            rw [hRN110]
            have h1 : RN^10 ≠ 0 := by positivity
            have h2 : RN^100 ≠ 0 := by positivity
            field_simp
            ring
      _ ≤ ε * ((Dg03.primes (JJ N).card).card : ℝ) * ((N:ℝ)/(Real.log N)^2) *
            ((N:ℝ)/Nat.totient N) := by
            have hScnn : (0:ℝ) ≤ ((Dg03.primes (JJ N).card).card : ℝ) := Nat.cast_nonneg _
            have hquot : 64 * KK^3 / RN^10 ≤ ε * ((N:ℝ)/Nat.totient N) := by
              rw [div_le_iff₀ (by positivity)]
              calc 64 * KK^3 ≤ ε * RN^10 := hfinal
                _ ≤ ε * RN^10 * ((N:ℝ)/Nat.totient N) := by
                    have h := mul_le_mul_of_nonneg_left hTot
                      (by positivity : (0:ℝ) ≤ ε * RN^10)
                    calc ε * RN^10 = ε * RN^10 * 1 := by ring
                      _ ≤ ε * RN^10 * ((N:ℝ)/Nat.totient N) := h
                _ = ε * ((N:ℝ)/Nat.totient N) * RN^10 := by ring
            calc 64 * KK^3 * ((Dg03.primes (JJ N).card).card : ℝ) * ((N:ℝ)/(Real.log N)^2) / RN^10
                = (64 * KK^3 / RN^10) * ((Dg03.primes (JJ N).card).card : ℝ) *
                    ((N:ℝ)/(Real.log N)^2) := by ring
              _ ≤ (ε * ((N:ℝ)/Nat.totient N)) * ((Dg03.primes (JJ N).card).card : ℝ) *
                    ((N:ℝ)/(Real.log N)^2) := by
                  apply mul_le_mul_of_nonneg_right _ hTnonneg
                  exact mul_le_mul_of_nonneg_right hquot hScnn
              _ = ε * ((Dg03.primes (JJ N).card).card : ℝ) * ((N:ℝ)/(Real.log N)^2) *
                    ((N:ℝ)/Nat.totient N) := by ring
  · have hle : (JJ N).card * Dg03.W N ≤ N := by
      have h1 : ¬ (N:ℝ) ≤ ((JJ N).card : ℝ) * (Dg03.W N : ℝ) := by
        intro hh
        exact hcase (by exact_mod_cast hh)
      have h2 : ((JJ N).card : ℝ) * (Dg03.W N : ℝ) ≤ (N:ℝ) := le_of_not_ge h1
      exact_mod_cast h2
    have hRpos : 0 < Dg03.R N := by have := hlarge.r10; omega
    have hLpos : 0 < Dg03.L N := by
      have h := hlarge.lp
      exact_mod_cast (by linarith : (0:ℝ) < (Dg03.L N : ℝ))
    have hWpos : (0:ℝ) < (Dg03.W N : ℝ) := by
      rw [Dg03.W]; push_cast
      exact mul_pos (by exact_mod_cast hRpos) (pow_pos (by exact_mod_cast hLpos) 2)
    have hMle : ((JJ N).card : ℝ) ≤ (N:ℝ) / (Dg03.W N : ℝ) := by
      rw [le_div_iff₀ hWpos]
      exact_mod_cast hle
    have hlogfin := Dg03.log_finish hlarge hε hR64
    have hNW : (N:ℝ) / (Dg03.W N : ℝ) ≤ ε * ((N:ℝ) / (Real.log N)^2) / 16 := by
      have h2 : (16:ℝ) * ((N:ℝ)/(Dg03.W N : ℝ)) ≤ ε * ((N:ℝ)/(Real.log N)^2) := by
        have hl := hlogfin
        have e1 : (4:ℝ) * (4 * (N:ℝ) / (Dg03.W N : ℝ)) = 16 * ((N:ℝ)/(Dg03.W N : ℝ)) := by ring
        have e2 : ε * (N:ℝ) / (Real.log N)^2 = ε * ((N:ℝ)/(Real.log N)^2) := by ring
        rw [e1, e2] at hl
        exact hl
      linarith
    calc ∑ p ∈ Dg03.primes (JJ N).card, Err N p
        ≤ ∑ _p ∈ Dg03.primes (JJ N).card, ((JJ N).card : ℝ) :=
          Finset.sum_le_sum fun p _ => (Err_le_card N p).trans (by
            exact_mod_cast Finset.card_le_card
              (Finset.filter_subset (fun x => MM N p x = 2) (JJ N)))
      _ = ((Dg03.primes (JJ N).card).card : ℝ) * ((JJ N).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((Dg03.primes (JJ N).card).card : ℝ) *
            (ε * ((N:ℝ)/(Real.log N)^2) / 16) := by
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          exact hMle.trans hNW
      _ ≤ ε * ((Dg03.primes (JJ N).card).card : ℝ) * ((N:ℝ)/(Real.log N)^2) *
            ((N:ℝ)/Nat.totient N) := by
          have hTnn : 0 ≤ (N:ℝ)/(Real.log N)^2 := hTnonneg
          have hScnn : (0:ℝ) ≤ ((Dg03.primes (JJ N).card).card : ℝ) := Nat.cast_nonneg _
          have h1 : ε * ((N:ℝ)/(Real.log N)^2) / 16 ≤
              ε * ((N:ℝ)/(Real.log N)^2) * ((N:ℝ)/Nat.totient N) := by
            have hET : 0 ≤ ε * ((N:ℝ)/(Real.log N)^2) := by positivity
            nlinarith [hTot, hET]
          calc ((Dg03.primes (JJ N).card).card : ℝ) * (ε * ((N:ℝ)/(Real.log N)^2) / 16)
              ≤ ((Dg03.primes (JJ N).card).card : ℝ) *
                  (ε * ((N:ℝ)/(Real.log N)^2) * ((N:ℝ)/Nat.totient N)) := by
                apply mul_le_mul_of_nonneg_left h1 hScnn
            _ = ε * ((Dg03.primes (JJ N).card).card : ℝ) * ((N:ℝ)/(Real.log N)^2) *
                  ((N:ℝ)/Nat.totient N) := by ring
