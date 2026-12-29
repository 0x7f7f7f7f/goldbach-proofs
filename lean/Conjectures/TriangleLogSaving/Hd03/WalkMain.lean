import Conjectures.TriangleLogSaving.Hd03.WalkRank

-- WalkZero
section
open Finset Filter
open scoped Classical
noncomputable section
namespace HD03.Walk

namespace Frame

variable {Y X : ℕ} {P : Frame Y X → Prop}

private theorem count_keys (hd : DivSmall Y X) (x : Frame Y X)
    (h : ∀ z, P z → z.anchor = x.anchor ∧ z.wings = x.wings ∧ z.k = 0 ∧ z.a ≠ z.c) :
    Few P Frame.f Y := by
  let m := x.d*x.a*(x.b*x.c)
  have hm : m ≤ (4*X)^4 :=
    (Nat.mul_le_mul (Nat.mul_le_mul x.hd.hi x.ha.hi) (Nat.mul_le_mul x.hb.hi x.hc.hi)).trans_eq
      (by ring)
  have hm0 : 0 < m := Nat.mul_pos (Nat.mul_pos x.hd.pos x.ha.pos) (Nat.mul_pos x.hb.pos x.hc.pos)
  have hv : Few P key Y := by
    refine ⟨m.divisors, hd m hm, fun z hz => Nat.mem_divisors.mpr ⟨?_,hm0.ne'⟩⟩
    obtain ⟨ha,hb,hk,_⟩ := h z hz
    simp only [anchor, wings, Prod.mk.injEq] at ha hb
    rw [show m = z.d*z.a*(z.b*z.c) by rw [hb.2.1, ha.2.1, hb.1.1, ha.2.2]]
    exact key_dvd hk
  refine hv.determines ?_
  intro z hz u hu he
  obtain ⟨ha,hb,hk,hne⟩ := h z hz
  obtain ⟨ha',hb',hk',_⟩ := h u hu
  have hh := ha.trans ha'.symm
  have hj := hb.trans hb'.symm
  simp only [anchor, wings, Prod.mk.injEq] at hh hj
  exact key_inj hk hk' hne hh.2.1 hj.1.1 hh.2.2 he

private theorem last_vertex (hx : 0 < X) (hd : DivSmall Y X) (x : Frame Y X)
    (h : ∀ z, P z → z.anchor = x.anchor ∧ z.wings = x.wings ∧ z.f = x.f) :
    Few P out Y := by
  have hp (z : Frame Y X) (hz : P z) : z.e*z.r = x.e*x.r := by
    obtain ⟨ha,hb,hf⟩ := h z hz
    simp only [anchor, wings, Prod.mk.injEq] at ha hb
    have ht := z.ef
    rw [ha.1.1,hb.1.2,hf,← x.ef] at ht
    exact Nat.add_right_cancel ht
  have hf := factor_pairs hd Frame.e Frame.r (fun z _ => z.he.pos) _
    (Nat.mul_pos x.he.pos x.hr.prime.pos)
    ((Nat.le_add_right _ _).trans (x.ef.le.trans (x.nlimit hx))) hp
  refine hf.determines ?_
  intro z hz u hu he
  have ha := (h z hz).1.trans (h u hu).1.symm
  have hb := (h z hz).2.1.trans (h u hu).2.1.symm
  simp only [anchor, wings, Prod.mk.injEq] at ha hb he
  rw [out,out,ha.1.1,ha.1.2,hb.1.2,hb.2.2,he.2]

theorem count_zero (hx : 0 < X) (hd : DivSmall Y X) :
    Few (fun z : Frame Y X => z.k = 0 ∧ z.a ≠ z.c) out
      (baseCost Y X * ((Y*Y)*(Y*Y))) := by
  refine (paths Frame.p Frame.a Frame.c (fun z => z.hp) (fun z => z.ha) (fun z => z.hc)).bind ?_
  intro x _
  refine (count_wings hx hd x (fun _ h => h.2)).bind ?_
  intro y hy
  refine (count_keys hd y (fun _ h =>
    ⟨Eq.trans h.1.2 hy.2.symm, h.2, h.1.1⟩)).bind ?_
  intro u hu
  exact last_vertex hx hd u (fun _ h =>
    ⟨Eq.trans h.1.1.2 hu.1.2.symm, h.1.2.trans hu.2.symm, h.2⟩)

def budget (Y X : ℕ) :=
  baseCost Y X * ((Y*Y)*Y) + baseCost Y X * ((Y*Y)*(Y*Y)) +
  192*X * (Y * (64*X^3*(Y*Y)*(4*Y^20))^2)

theorem count (hx : 0 < X) (hy : 0 < Y) (hd : DivSmall Y X) :
    Few (fun _ : Frame Y X => True) out (budget Y X) := by
  refine (((count_repeat hx hd).union (count_zero hx hd)).union
    (count_positive hx hy hd)).restrict ?_
  intro z _
  rcases Nat.eq_zero_or_pos z.k with hk | hk
  · exact Or.inl (or_iff_not_imp_left.mpr fun h => ⟨hk,h⟩)
  · exact Or.inr hk

end Frame

end HD03.Walk
end
end

-- WalkCount
section
open Finset Filter
open scoped Classical
noncomputable section
namespace HD03.Walk

variable {Y X n p q : ℕ}

private theorem fields (hx : 0 < X) (h : Valid Y X n p q) :
    Large Y X p ∧ Large Y X q ∧ p ≠ q ∧
      ∃ a b, Small Y X a ∧ Small Y X b ∧ a*p+b*q = n := by
  obtain ⟨hp,hq,pl,ql,pu,qu,hne,a,b,al,bl,au,bu,he⟩ := h
  have hpos {t : ℕ} (ht : X ≤ Y^7*t) : 0 < t :=
    Nat.pos_of_ne_zero fun hz => hx.not_ge (by simpa [hz] using ht)
  exact ⟨⟨hp,pl,pu⟩,⟨hq,ql,qu⟩,hne,a,b,⟨hpos al,al,au⟩,⟨hpos bl,bl,bu⟩,he⟩

def flip (u : ℕ × Quad) : ℕ × Quad :=
  (u.1,(u.2.1.1,u.2.2.2),(u.2.2.1,u.2.1.2))

/-- Each walk is counted by its ordered frame or its column reversal.
No uniqueness of the original edge coefficients is assumed. -/
theorem to_frame (hx : 0 < X) (hn : n ∈ Icc (2*X^3) (16*X^3)) {w : Quad}
    (hw : Rectangle Y X n w) :
    ∃ z : Frame Y X, (n,w) = z.out ∨ (n,w) = flip z.out := by
  obtain ⟨⟨p,q⟩,r,s⟩ := w
  obtain ⟨h1,h2,h3,h4⟩ := hw
  obtain ⟨hp,hq,hpq,a,b,ha,hb,hab⟩ := fields hx h1
  obtain ⟨_,hs,hps,c,d,hc,hd,hcd⟩ := fields hx h2
  obtain ⟨hr,_,_,e,f,he,hf,hef⟩ := fields hx h3
  obtain ⟨_,_,_,g,h,hg,hh,hgh⟩ := fields hx h4
  have hn' : 0 < n ∧ n ≤ 16*X^3 :=
    ⟨lt_of_lt_of_le (by positivity) (mem_Icc.mp hn).1, (mem_Icc.mp hn).2⟩
  rcases le_total e g with heg | hge
  · exact ⟨⟨n,p,q,r,s,a,b,c,d,e,f,g,h,hn',hp,hq,hr,hs,hpq,
      ha,hb,hc,hd,he,hf,hg,hh,heg,hab,hcd,hef,hgh⟩, Or.inl rfl⟩
  · exact ⟨⟨n,p,s,r,q,c,d,a,b,g,h,e,f,hn',hp,hs,hr,hq,hps,
      hc,hd,ha,hb,hg,hh,he,hf,hge,hcd,hab,hgh,hef⟩, Or.inr rfl⟩

theorem cost (X : ℕ) (hy : 2 ≤ Y) : 2 * Frame.budget Y X ≤ X^7*Y^200 := by
  have hp : 0 < Y := by omega
  have h9 : Y^9 ≤ Y^45 := Nat.pow_le_pow_right hp (by decide)
  have h10 : Y^10 ≤ Y^45 := Nat.pow_le_pow_right hp (by decide)
  have hconst : 25166848 ≤ Y^155 := calc
    _ ≤ (2 : ℕ)^25 := by decide
    _ ≤ Y^25 := Nat.pow_le_pow_left hy _
    _ ≤ Y^155 := Nat.pow_le_pow_right hp (by decide)
  calc
    _ = X^7 * (512*Y^9 + 512*Y^10 + 25165824*Y^45) := by unfold Frame.budget baseCost; ring
    _ ≤ X^7 * (25166848 * Y^45) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ X^7 * (Y^155 * Y^45) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hconst)
    _ = _ := by rw [← pow_add]

theorem finite_bound (hx : 0 < X) (hy : 2 ≤ Y) (hd : DivSmall Y X) (W : ℕ → Finset Quad)
    (hw : ∀ n ∈ Icc (2*X^3) (16*X^3), ∀ w ∈ W n, Rectangle Y X n w) :
    ∑ n ∈ Icc (2*X^3) (16*X^3), (W n).card ≤ X^7*Y^200 := by
  obtain ⟨S,hs,hcover⟩ := Frame.count hx (show 0 < Y by omega) hd
  let I := Icc (2*X^3) (16*X^3)
  let U (n : ℕ) := (W n).image (fun w => (n,w))
  have dis : (I : Set ℕ).PairwiseDisjoint U := by
    intro i _ j _ hne
    refine disjoint_left.mpr ?_
    intro x h1 h2
    obtain ⟨w,_,rfl⟩ := mem_image.mp h1
    obtain ⟨w',_,he⟩ := mem_image.mp h2
    exact hne (Prod.mk.inj he).1.symm
  have hcard : (I.biUnion U).card = ∑ n ∈ I, (W n).card := by
    rw [card_biUnion dis]
    exact sum_congr rfl fun _ _ => card_image_of_injective _
      (fun _ _ he => (Prod.mk.inj he).2)
  have hsub : I.biUnion U ⊆ S ∪ S.image flip := by
    intro x hx'
    obtain ⟨n,hn,hu⟩ := mem_biUnion.mp hx'
    obtain ⟨w,hw',rfl⟩ := mem_image.mp hu
    obtain ⟨z,hz | hz⟩ := to_frame hx hn (hw n hn w hw')
    · exact mem_union_left _ (hz.symm ▸ hcover z trivial)
    · exact mem_union_right _ (mem_image.mpr ⟨z.out,hcover z trivial,hz.symm⟩)
  rw [← hcard]
  exact (card_le_card hsub).trans ((card_union_le _ _).trans
    ((Nat.add_le_add hs (card_image_le.trans hs)).trans
      (by rw [← two_mul]; exact cost X hy)))

end HD03.Walk
end
end

-- WalkMain
section
open Finset Filter
open scoped Classical
noncomputable section
namespace HD03.Walk

/-- The aggregate bound allows all backtracking walks. -/
theorem bound : ∀ᶠ Y : ℕ in atTop,
    let X := Y^1000000000
    ∀ W : ℕ → Finset ((ℕ × ℕ) × (ℕ × ℕ)),
      (∀ n ∈ Icc (2*X^3) (16*X^3), ∀ w ∈ W n,
        Valid Y X n w.1.1 w.1.2 ∧ Valid Y X n w.1.1 w.2.2 ∧
        Valid Y X n w.2.1 w.1.2 ∧ Valid Y X n w.2.1 w.2.2) →
      ∑ n ∈ Icc (2*X^3) (16*X^3), (W n).card ≤ X^7*Y^200 := by
  filter_upwards [eventually_ge_atTop 2, div_small 1000000000] with Y hy hd
  intro X W hw
  exact finite_bound (X := X) (by unfold X; positivity) hy hd W hw

end HD03.Walk
end
end
