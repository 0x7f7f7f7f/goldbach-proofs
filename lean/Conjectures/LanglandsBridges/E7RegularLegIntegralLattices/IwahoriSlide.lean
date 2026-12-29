import Conjectures.LanglandsBridges.E7RegularLegIntegralLattices.Valuation
import Conjectures.LanglandsBridges.E7RegularLegIntegralLattices.Simple
import Conjectures.LanglandsBridges.E7RegularLegIntegralLattices.TorusRep
import Conjectures.LanglandsBridges.E7RegularLegIntegralLattices.RankOne

noncomputable section
open scoped Classical
namespace ERL

variable {k : Type} [Field k] {a b : L} {d n : ℤ}
    {z u w : F k} {g h : Op (F k)}

-- Factors which can pass to the right of the affine simple representative.
private def Across (a : L) (z : F k) (g : Op (F k)) : Prop :=
  ∃ v ∈ iw k, g * rep a z = rep a z * v

private theorem Across.one (a : L) (z : F k) : Across a z 1 :=
  ⟨1, (iw k).one_mem, by rw [one_mul, mul_one]⟩

private theorem Across.mul (hg : Across a z g) (hh : Across a z h) :
    Across a z (g * h) := by
  obtain ⟨v, hv, he⟩ := hg
  obtain ⟨t, ht, hf⟩ := hh
  exact ⟨v * t, (iw k).mul_mem hv ht, by rw [mul_assoc, hf, ← mul_assoc, he, mul_assoc]⟩

variable [CharP k 3]

private theorem across_tor (ha : iwStep a d) (hz : Exact d z)
    (b : L) (hw : Exact 0 w) : Across a z (tor b w) := by
  refine ⟨tor (ERL.refl a b) w, ?_, tor_rep b hw.ne ha.basic.1.1 hz.ne⟩
  exact Submonoid.subset_closure (Or.inr ⟨_, _, hw, rfl⟩)

private theorem across_x (ha : iwStep a d) (hz : Exact d z)
    (hb : levi b) (hn : deg b ≤ n) (hw : Level n w)
    (hne : b = a → d < n) : Across a z (x b w) := by
  obtain ⟨s, hs, he⟩ := rep_x ha.basic.1.1 hz.neg.ne hb.1 w
  have hs0 : Exact 0 s := by
    rcases hs with rfl | rfl
    · exact exact_one
    · exact exact_one.neg
  have hv := hw.mul (hs0.mul (hz.neg.zpow (-ip a b))).level
  rw [zero_add, mul_neg, ← sub_eq_add_neg] at hv
  have hl := hv.mono (iw_stable ha hb hn hne)
  refine ⟨x (ERL.refl a b) (w * (s * (-z) ^ (-ip a b))), ?_, ?_⟩
  · exact Submonoid.subset_closure (Or.inl ⟨_, levi_refl ha.basic.1 hb, _, hl, rfl⟩)
  · have hback : rep a (-z) * rep a z = 1 := by
      simpa only [neg_neg] using rep_inverse ha.basic.1.1 (-z)
    calc
      x b w * rep a z = rep a z * (rep a (-z) * x b w * rep a z) := by
        rw [← mul_assoc, ← mul_assoc, rep_inverse ha.basic.1.1, one_mul]
      _ = _ := by rw [he, mul_assoc _ (rep a (-z)), hback, mul_one]

-- A commutator contributes the sum of two positive affine degrees.
private theorem across_sum (ha : iwStep a d) (hz : Exact d z) (hu : Level d u)
    (hb : levi b) (hw : Level (deg b) w) (hba : Rt (b + a)) :
    Across a z (x (b + a) (u * (w * sign (F k) b a))) := by
  have hc : levi (b + a) := ⟨hba, by rw [Pi.add_apply, hb.2, ha.basic.1.2, zero_add]⟩
  have hn : deg (b + a) ≤ d + deg b := by
    rw [deg_iff hc, ht_add]
    have h1 := ha.basic.2.1
    have h2 := (deg_iff hb (deg b)).mp le_rfl
    omega
  have hs : Intg (sign (F k) b a) := by
    unfold sign
    split
    · exact intg_one
    · exact intg_one.neg
  exact across_x ha hz hc hn (hu.mul (hw.mul_intg hs)) fun he =>
    False.elim (rt_ne_zero hb.1 (add_right_cancel (he.trans (zero_add a).symm)))

-- The denominator in the rank one Gauss relation is congruent to one.
private theorem across_opp (ha : iwStep a d) (hz : Exact d z) (hu : Level d u)
    (hb : levi (-a)) (hw : Level (deg (-a)) w) :
    ∃ (t : F k) (r : Op (F k)), Level d t ∧ Across a z r ∧
      x (-a) w * x a u = x a t * r := by
  have h1 := ha.basic.2.1
  have h2 := (deg_iff hb (deg (-a))).mp le_rfl
  rw [ht_neg] at h2
  have hden : Exact 0 (1 - w * u) :=
    exact_one.sub_high ((hw.mul hu).mono (by omega))
  have hi : Intg (1 - w * u)⁻¹ := hden.inv.intg_iff.mpr (by omega)
  have he : -a ≠ a := by
    intro he
    have hh := congrArg ht he
    rw [ht_neg] at hh
    omega
  refine ⟨u / (1 - w * u), tor a (1 - w * u)⁻¹ * x (-a) (w / (1 - w * u)), ?_, ?_, ?_⟩
  · rw [div_eq_mul_inv]
    exact hu.mul_intg hi
  · apply Across.mul (across_tor ha hz a (by simpa only [neg_zero] using hden.inv))
    rw [div_eq_mul_inv]
    exact across_x ha hz hb le_rfl (hw.mul_intg hi) (fun h => False.elim (he h))
  · rw [gauss ha.basic.1.1 w u hden.ne, mul_assoc]

private theorem iw_gen_slide (ha : iwStep a d) (hz : Exact d z)
    (hg : g ∈ iwGen k) (hu : Level d u) :
    ∃ (t : F k) (r : Op (F k)), Level d t ∧ Across a z r ∧
      g * x a u = x a t * r := by
  rcases hg with ⟨b, hb, w, hw, rfl⟩ | ⟨b, w, hw, rfl⟩
  · by_cases he : b = a
    · subst b
      rw [ha.basic.2.2] at hw
      exact ⟨w + u, 1, hw.add hu, Across.one _ _, by rw [x_add a ha.basic.1.1, mul_one]⟩
    by_cases hn : b = -a
    · subst b
      exact across_opp ha hz hu hb hw
    have hx := across_x ha hz hb le_rfl hw (fun h => False.elim (he h))
    have hn' : a ≠ -b := by
      intro h
      apply hn
      rw [h, neg_neg]
    rcases x_comm hb.1 ha.basic.1.1 hn' w u with h | ⟨hba, h⟩
    · exact ⟨u, x b w, hu, hx, h⟩
    · exact ⟨u, _, hu, (across_sum ha hz hu hb hw hba).mul hx, h.trans (mul_assoc _ _ _)⟩
  · have hi : Intg (w ^ ip b a) := (hw.zpow (ip b a)).intg_iff.mpr (by simp)
    exact ⟨_, _, hi.mul_level hu, across_tor ha hz b hw, tor_x b hw.ne ha.basic.1.1 u⟩

private theorem iw_level_slide (ha : iwStep a d) (hz : Exact d z) (hg : g ∈ iw k) :
    ∃ (u : F k) (v : Op (F k)), Level d u ∧ v ∈ iw k ∧
      g * rep a z = x a u * rep a z * v := by
  unfold iw at hg
  induction hg using Submonoid.closure_induction_left with
  | one =>
    exact ⟨0, 1, level_zero _, (iw k).one_mem, by rw [x_zero, mul_one]⟩
  | mul_left g hg q _ ih =>
    obtain ⟨u, v, hu, hv, he⟩ := ih
    obtain ⟨t, r, ht, hr, hgr⟩ := iw_gen_slide ha hz hg hu
    obtain ⟨s, hs, hrs⟩ := hr
    refine ⟨t, s * v, ht, (iw k).mul_mem hs hv, ?_⟩
    rw [mul_assoc, he, ← mul_assoc, ← mul_assoc, hgr, mul_assoc _ r, hrs,
      ← mul_assoc (x a t), mul_assoc (x a t * rep a z)]

-- Retain a nonzero parameter only if it has precisely the active affine degree.
theorem iw_slide {k : Type} [Field k] [CharP k 3] {a : L} {g : Op (F k)}
    {d : ℤ} (ha : iwStep a d) {z : F k} (hz : Exact d z) (hg : g ∈ iw k) :
    ∃ (u : F k) (v : Op (F k)), (u = 0 ∨ Exact d u) ∧ v ∈ iw k ∧
      g * rep a z = x a u * rep a z * v := by
  obtain ⟨u, v, hu, hv, he⟩ := iw_level_slide ha hz hg
  by_cases hh : Level (d + 1) u
  · have hd := ha.basic.2.2
    obtain ⟨s, hs, h⟩ := across_x ha hz ha.basic.1 (by omega) hh (by omega)
    refine ⟨0, s * v, Or.inl rfl, (iw k).mul_mem hs hv, ?_⟩
    rw [he, h, x_zero, one_mul, mul_assoc]
  · exact ⟨u, v, Or.inr ⟨hu, hh⟩, hv, he⟩

end ERL
