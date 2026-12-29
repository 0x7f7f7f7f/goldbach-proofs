import Conjectures.LanglandsBridges.HighestRootCommonFibres.StepBasic
import Conjectures.LanglandsBridges.HighestRootCommonFibres.CompactOps

noncomputable section
open scoped Classical
namespace HRC.Step
open EIC (L I Rt Op x ip weyl ht e sign)
open ERL (F O Intg inc tau Level Exact)

variable {k : Type} [Field k] {a b : L} {z u v : F k} {g f : Op (F k)}
    {l : List I}

open EIC (rootWords nRep normalizer lower)

theorem cx_rep (i : I) (t : k) : nRep cx i t = rep (e i) (lift k t) := by
  simp only [nRep, rep, cx, map_inv₀]

private theorem cx_mem (ha : Rt a) (t : k) : cx a t ∈ rootWords (cx (k := k)) :=
  Submonoid.subset_closure ⟨a, ha, t, rfl⟩

private theorem rep_mem (i : I) (t : k) : nRep cx i t ∈ rootWords (cx (k := k)) := by
  have ha := EIC.rt_e i
  exact (rootWords _).mul_mem ((rootWords _).mul_mem (cx_mem ha t)
    (cx_mem (EIC.rt_neg ha) t⁻¹)) (cx_mem ha t)

private theorem cx_rep_inv (i : I) (t : k) : nRep cx i t * nRep cx i (-t) = 1 := by
  rw [cx_rep, cx_rep, map_neg, rep_inverse (EIC.rt_e _)]

private theorem lift_sign (a b : L) : lift k (sign k a b) = sign (F k) a b := by
  unfold sign
  split <;> simp

variable [NeZero (2 : F k)]

private theorem cx_comm (ha : Rt a) (hb : Rt b) (hn : b ≠ -a) (z u : k) :
    cx a z * cx b u = cx b u * cx a z ∨
    (Rt (a + b) ∧ ∃ v, cx a z * cx b u = cx b u * cx (a + b) v * cx a z) := by
  rcases x_comm ha hb hn (lift k z) (lift k u) with he | ⟨hr, he⟩
  · exact Or.inl he
  · refine Or.inr ⟨hr, u * (z * sign k a b), ?_⟩
    rw [cx, cx, cx, map_mul, map_mul, lift_sign]
    exact he

private theorem cx_transport (i : I) {t : k} (ht : t ≠ 0) (ha : Rt a) (z : k) :
    ∃ u : k, nRep cx i t * cx a z = cx (EIC.refl (e i) a) u * nRep cx i t := by
  obtain ⟨s, hs, he⟩ := rep_x (EIC.rt_e i) (lift_exact ht).ne ha (lift k z)
  obtain ⟨v, hv⟩ : ∃ v : k, lift k v = s := by
    rcases hs with rfl | rfl
    · exact ⟨1, map_one _⟩
    · exact ⟨-1, by rw [map_neg, map_one]⟩
  refine ⟨z * (v * t ^ (-ip (e i) a)), ?_⟩
  rw [cx_rep, cx, cx, map_mul, map_mul, map_zpow₀, hv]
  exact he

private theorem cx_transport_right (i : I) {t : k} (ht : t ≠ 0) (ha : Rt a) (z : k) :
    ∃ u : k, cx a z * nRep cx i t = nRep cx i t * cx (EIC.refl (e i) a) u := by
  obtain ⟨u, he⟩ := cx_transport i (neg_ne_zero.mpr ht) ha z
  have hj := cx_rep_inv i (-t)
  rw [neg_neg] at hj
  refine ⟨u, ?_⟩
  calc
    _ = nRep cx i t * (nRep cx i (-t) * cx a z) * nRep cx i t := by
      rw [← mul_assoc, cx_rep_inv, one_mul]
    _ = _ := by rw [he, mul_assoc, mul_assoc, hj, mul_one]

private theorem lower_split (hg : g ∈ rootWords (cx (k := k))) :
    ∃ b ∈ lower (cx (k := k)), ∃ n ∈ normalizer (cx (k := k)),
      ∃ c ∈ lower (cx (k := k)), g = b * n * c := by
  apply EIC.bruhat EIC.bruhatRoots (cx (k := k)) _ _ _ _ g hg
  · intro a _
    rw [cx, map_zero, EIC.x_zero]
  · intro a ha s t
    rw [cx, cx, cx, map_add, EIC.x_add _ ha]
  · intro a b ha hb _ hn
    exact cx_comm ha hb hn
  · intro i t ht a ha
    exact cx_transport i ht ha

/-- Right multiplication by the chamber representative sends lower root
factors to the negative roots of the selected chamber. -/
private theorem chamber (k : Type) [Field k] [NeZero (2 : F k)] (l : List I) :
    ∃ p ∈ rootWords (cx (k := k)), ∃ q ∈ normalizer (cx (k := k)),
      p * q = 1 ∧ ∀ a, Rt a → ∀ z : k, ∃ t : k,
        cx a z * q = q * cx (weyl l.reverse a) t := by
  induction l with
  | nil =>
    refine ⟨1, (rootWords _).one_mem, 1, (normalizer _).one_mem, mul_one _, ?_⟩
    intro a _ z
    exact ⟨z, by rw [mul_one, one_mul]; rfl⟩
  | cons i l ih =>
    obtain ⟨p, hp, q, hq, he, hq'⟩ := ih
    have hm : nRep cx i (1 : k) ∈ normalizer (cx (k := k)) :=
      Submonoid.subset_closure ⟨i, 1, one_ne_zero, rfl⟩
    refine ⟨_, (rootWords _).mul_mem hp (rep_mem i (-1)), _,
      (normalizer _).mul_mem hm hq, ?_, ?_⟩
    · have h1 := cx_rep_inv i (-1 : k)
      rw [neg_neg] at h1
      rw [← mul_assoc, mul_assoc p, h1, mul_one, he]
    · intro a ha z
      obtain ⟨u, hu⟩ := cx_transport_right i (one_ne_zero : (1:k) ≠ 0) ha z
      obtain ⟨v, hv⟩ := hq' _ (EIC.rt_refl (EIC.rt_e i) ha) u
      refine ⟨v, ?_⟩
      rw [List.reverse_cons, EIC.weyl_append, ← mul_assoc, hu, mul_assoc, hv, mul_assoc]
      rfl

omit [NeZero (2 : F k)] in
private theorem chamber_lower {q : Op (F k)}
    (hq : ∀ a, Rt a → ∀ z : k, ∃ t : k, cx a z * q = q * cx (weyl l.reverse a) t)
    (hg : g ∈ lower (cx (k := k))) :
    ∃ u ∈ upper k l, g * q = q * u := by
  unfold lower at hg
  induction hg using Submonoid.closure_induction with
  | mem g hg =>
    obtain ⟨a, ha, hh, z, rfl⟩ := hg
    obtain ⟨t, ht'⟩ := hq _ ha z
    have hu : ht (weyl l (weyl l.reverse a)) < 0 := by rw [EIC.weyl_right_inv]; exact hh
    exact ⟨_, upper_x (EIC.weyl_rt _ ha) hu (lift_intg t), ht'⟩
  | one => exact ⟨1, (upper k l).one_mem, by rw [one_mul, mul_one]⟩
  | mul g f _ _ hg hf =>
    obtain ⟨p, hp, he⟩ := hg
    obtain ⟨t, ht', hf⟩ := hf
    exact ⟨p*t, (upper k l).mul_mem hp ht', by rw [mul_assoc, hf, ← mul_assoc, he, mul_assoc]⟩

/-- Finite Bruhat decomposition with different chambers on the two sides. -/
theorem finite_split (l : List I) (hg : g ∈ rootWords (cx (k := k))) :
    ∃ b ∈ lower (cx (k := k)), ∃ n ∈ normalizer (cx (k := k)),
      ∃ c ∈ upper k l, g = b * n * c := by
  obtain ⟨p, hp, q, hq, he, hq'⟩ := chamber k l
  obtain ⟨b, hb, n, hn, c, hc, hf⟩ := lower_split ((rootWords _).mul_mem hg hp)
  obtain ⟨u, hu, hj⟩ := chamber_lower hq' hc
  refine ⟨b, hb, n*q, (normalizer _).mul_mem hn hq, u, hu, ?_⟩
  calc
    g = g * p * q := by rw [mul_assoc, he, mul_one]
    _ = b * (n * q) * u := by rw [hf, mul_assoc (b*n), hj]; simp only [mul_assoc]

private theorem through_rep (ha : Rt a) (hz : Level 1 z) (hb : Rt b) (hu : Exact 0 u) :
    ∃ v, Level 1 v ∧ x a z * rep b u = rep b u * x (EIC.refl b a) v := by
  obtain ⟨s, hs, he⟩ := rep_x hb hu.neg.ne ha z
  have hs' : Intg s := by
    rcases hs with rfl | rfl
    · exact ERL.intg_one
    · exact ERL.intg_one.neg
  have ht : Intg ((-u) ^ (-ip b a)) := (hu.neg.zpow _).intg_iff.mpr (by simp)
  have h1 := rep_inverse hb (-u)
  rw [neg_neg] at h1
  refine ⟨_, hz.mul_intg (hs'.mul ht), ?_⟩
  calc
    _ = rep b u * (rep b (-u) * x a z) * rep b u := by
      rw [← mul_assoc, rep_inverse hb, one_mul]
    _ = _ := by rw [he, mul_assoc, mul_assoc, h1, mul_one]

theorem through_normal (ha : Rt a) (hz : Level 1 z) (hg : g ∈ normalizer (cx (k := k))) :
    g ∈ Kgrp k ∧ ∃ b, Rt b ∧ ∃ u, Level 1 u ∧ scale k a * x a z * g = g * (scale k b * x b u) := by
  unfold normalizer at hg
  induction hg using Submonoid.closure_induction_right with
  | one => exact ⟨(Kgrp k).one_mem, a, ha, z, hz, by rw [one_mul, mul_one]⟩
  | mul_right g _ f hf ih =>
    obtain ⟨i, t, ht', rfl⟩ := hf
    obtain ⟨hg, b, hb, u, hu, he⟩ := ih
    have hv := lift_exact ht'
    have hr := EIC.rt_e i
    obtain ⟨v, hv', hq⟩ := through_rep hb hu hr hv
    rw [cx_rep]
    refine ⟨(Kgrp k).mul_mem hg (rep_mem_Kgrp hr hv), _, EIC.rt_refl hr hb, v, hv', ?_⟩
    rw [← mul_assoc, he, mul_assoc g, mul_assoc (scale k b), hq, ← mul_assoc (scale k b),
      scale_rep _ hr hv.ne]
    simp only [mul_assoc]

end HRC.Step
