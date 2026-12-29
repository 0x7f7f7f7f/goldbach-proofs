import Conjectures.LanglandsBridges.AffineOppositionShiftObstruction.EightColumns

noncomputable section
namespace Shift.Eight
open EIC

abbrev Dual (F : Type) [Field F] := Space F →ₗ[F] F

variable {k : Type} [Field k] {d e : ℤ}

structure Initial (d : ℤ) (y : Dual (K k)) (u : Dual k) : Prop where
  gr : ∀ {q : ℤ} {v : Space (K k)} {b : Space k},
    VG q v b → Gr 30 (d + q) (y v) (u b)
  nz : ∀ a : L, Rt a → Simple d a → u (rv k a) ≠ 0

theorem ad_pair (k : Type) [Field k] {a : L} (ha : Rt a) :
    ad (rv k a) (ad (rv k a) (rv k (-a))) = (2:k) • rv k a := by
  rw [ad_rv k ha,← mul_apply_eq_comp,rootOp_sq k ha,LinearMap.smul_apply]
  change (2:k) • (coord (rv k (-a)) (-a) • rv k a) = _
  rw [coord_rv _ _ (rt_neg ha),ite_eq_left rfl,one_smul]

variable [CharP k 5] {g h : Op (K k)} {y z : Dual (K k)} {u w : Dual k}

theorem noRaise (hh : Heights) (hx : Auto g h)
    (hy : Initial d y u) (hz : Initial e z w)
    (hd : d % 30 = 1 ∨ d % 30 = 29)
    (heq : ∀ v, y (g v) = z v) : e ≤ d := by
  by_contra! hde
  obtain ⟨r,A,B,hg,hn,j,hj,a,ha,c,hc,ha'⟩ := leading hh hx
  have hv := hg j hj
  rw [ha'] at hv
  have hv' := vg_rv k j
  have hbr (v : Space (K k)) :
      y (ad (g (rv (K k) j)) v) = z (ad (rv (K k) j) (h v)) := by
    rw [← heq,hx.br,hx.inv]
  by_cases hs : Simple d a
  · have hna := hy.nz a ha hs
    rcases le_total r 0 with hr | hr
    · have hm := hy.gr hv
      rw [heq,map_smul] at hm
      have := hm.notHigher (mul_ne_zero hc hna) (hz.gr hv')
      omega
    · have hm := hy.gr (hv.bracket ((vg_rv k a).bracket (vg_rv k (-a))))
      rw [hbr,hx.symm.br,ad_smul,LinearMap.smul_apply,ad_pair k ha,map_smul,map_smul] at hm
      have h₂ : (2 : k) ≠ 0 := by
        rw [Ne,← Nat.cast_ofNat,CharP.cast_eq_zero_iff k 5]
        decide
      have := hm.notHigher (mul_ne_zero hc (mul_ne_zero h₂ hna))
        (hz.gr (hv'.bracket ((hn a ha).bracket (hn (-a) (rt_neg ha)))))
      rw [ht_neg] at this
      omega
  · obtain ⟨s,hs',hsd,hb⟩ := simple_above ha hd hs
    have hna := hy.nz s hs' hsd
    have hm := hy.gr (hv.bracket (vg_rv k (s-a)))
    have he : s-a ≠ -a := by
      intro ht
      exact rt_ne_zero hs' (by rw [← sub_add_cancel s a,ht,neg_add_cancel])
    rw [hbr,ad_smul,LinearMap.smul_apply,ad_rv k ha,rootOp_rv k ha hb,ite_eq_right he,
      show a + (s-a) = s by abel,ite_eq_left hs',map_smul,map_smul] at hm
    have hsne : sign k a (s-a) ≠ 0 := by unfold sign; split <;> simp
    have := hm.notHigher (mul_ne_zero hc (mul_ne_zero hsne hna))
      (hz.gr (hv'.bracket (hn (s-a) hb)))
    omega

theorem obstruction (hh : Heights) (hx : Auto g h)
    (hy : Initial d y u) (hz : Initial e z w)
    (hd : d % 30 = 1) (he : e % 30 = 29)
    (heq : ∀ v, y (g v) = z v) : False := by
  have h₁ := noRaise hh hx hy hz (Or.inl hd) heq
  have h₂ := noRaise hh hx.symm hz hy (Or.inr he) (fun v => by rw [← heq,hx.inv])
  omega

end Shift.Eight
