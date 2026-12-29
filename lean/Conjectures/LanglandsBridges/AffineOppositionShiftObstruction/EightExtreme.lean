import Conjectures.LanglandsBridges.AffineOppositionShiftObstruction.EightGrade

/-!
For a root column of an adjoint automorphism the square of the adjoint
operator has rank one. Passing to the lowest Laurent terms retains this
identity. A homogeneous nonzero vector satisfying it is a single root vector.
-/
noncomputable section
namespace Shift.Eight
open EIC
variable {k : Type} [Field k] {d : ℤ} {v : Space (K k)} {b : Space k}

theorem rootless (hn : ∀ a : L, Rt a → coord b a = 0) : b = cart b.1 :=
  space_ext (fun _ => rfl) (fun a ha => (hn a ha).trans (coord_cart _ _).symm)

def Extreme (b : Space k) (c : L → k) :=
  ∀ a : L, Rt a → ad b (ad b (rv k (-a))) = (2 * c a) • b

theorem extreme_root {c : L → k} (he : Extreme b c) (hn : b ≠ 0) :
    ∃ a : L, Rt a ∧ coord b a ≠ 0 := by
  by_contra! h
  have hb := rootless h
  have hh : b.1 ≠ 0 := by
    intro hz
    apply hn
    rw [hb,hz]
    rfl
  obtain ⟨a,ha,hq⟩ := charge_nonzero _ hh
  have h₀ := he (-a) (rt_neg ha)
  rw [neg_neg,hb,ad_cart,torOp_rv,map_smul,torOp_rv] at h₀
  have h₁ := congrArg (fun z => coord z a) h₀
  simp [coord_rv k _ ha,hq] at h₁

theorem VG.noCartan (hh : Heights) (hv : VG d v b) {a : L} (ha : Rt a)
    (hn : coord b a ≠ 0) : b.1 = 0 := by
  funext i
  by_contra hi
  obtain ⟨m,hm⟩ := (hv.h i).supp hi
  obtain ⟨n,hn'⟩ := (hv.r a ha).supp hn
  have := hh _ ha
  omega

theorem VG.noHigher (hh : Heights) (hv : VG d v b) {a : L} (ha : Rt a)
    (hn : coord b a ≠ 0) {u : L} (hu : Rt u) : coord b (u - -a) = 0 := by
  by_contra hi
  have hr : Rt (u - -a) := by
    by_contra h
    exact hi (coord_not _ h)
  obtain ⟨m,hm⟩ := (hv.r _ hr).supp hi
  obtain ⟨n,hn'⟩ := (hv.r a ha).supp hn
  rw [ht_sub,ht_neg] at hm
  have := hh _ hu
  omega

theorem VG.opp (hh : Heights) (hv : VG d v b) {a : L} (ha : Rt a)
    (hn : coord b a ≠ 0) : ad b (rv k (-a)) = -(coord b a • cor k a) := by
  rw [ad_rv_right b (rt_neg ha)]
  congr 1
  refine space_ext (fun i => ?_) (fun u hu => ?_)
  · change -(coord b (- -a) * ((-a) i : k)) = coord b a * (a i : k)
    rw [neg_neg,Pi.neg_apply,Int.cast_neg,mul_neg,neg_neg]
  · rw [coord_rootOp _ _ hu,hv.noHigher hh ha hn hu,hv.noCartan hh ha hn,
      charge_zero,neg_zero,ite_self,mul_zero,add_zero,coord_smul,cor,coord_cart,mul_zero]

theorem VG.scalar (hh : Heights) (hv : VG d v b) {a : L} (ha : Rt a)
    (hn : coord b a ≠ 0) {c : L → k} (he : Extreme b c)
    {l : L} (hl : Rt l) (hnl : coord b l ≠ 0) :
    coord b a * (ip l a : k) = 2 * c a := by
  have h := he a ha
  rw [hv.opp hh ha hn,map_neg,map_smul,cor,ad_cart_right,smul_neg,neg_neg] at h
  have H := congrArg (fun z => coord z l) h
  simp only [coord_rt _ hl] at H
  have ho : coord b a * (charge l (cor k a).1 * b.2 ⟨l,hl⟩) = 2 * c a * b.2 ⟨l,hl⟩ := by

    exact H
  rw [charge_cor,← mul_assoc] at ho
  rw [coord_rt _ hl] at hnl
  exact mul_right_cancel₀ hnl ho

theorem VG.extreme [CharP k 5] (hh : Heights) (hv : VG d v b)
    {c : L → k} (he : Extreme b c) (hn : b ≠ 0) :
    ∃ a : L, Rt a ∧ c a ≠ 0 ∧ b = c a • rv k a := by
  obtain ⟨a,ha,hna⟩ := extreme_root he hn
  have h := hv.scalar hh ha hna he ha hna
  rw [ip_self ha,Int.cast_ofNat,mul_comm] at h
  have h₂ : (2 : k) ≠ 0 := by
    rw [Ne,← Nat.cast_ofNat,CharP.cast_eq_zero_iff k 5]
    decide
  have hc := mul_left_cancel₀ h₂ h
  refine ⟨a,ha,by rw [← hc]; exact hna,space_ext ?_ ?_⟩
  · intro i
    rw [hv.noCartan hh ha hna]
    simp [rv]
  intro l hl
  rw [coord_smul,coord_rv k _ hl]
  by_cases hla : l = a
  · subst l
    simpa using hc
  rw [ite_eq_right hla,mul_zero]
  by_contra hnl
  have h' := hv.scalar hh ha hna he hl hnl
  rw [← hc,mul_comm (2:k)] at h'
  have hq : (ip l a : k) = 2 := mul_left_cancel₀ hna h'
  have hz : (5:ℤ) ∣ ip l a - 2 :=
    (CharP.intCast_eq_zero_iff k 5 _).mp (by rw [Int.cast_sub,Int.cast_ofNat,hq,sub_self])
  rw [ip_comm] at hz
  by_cases he' : l = -a
  · rw [he',ip_neg_right,ip_self ha] at hz
    omega
  have := ip_bound ha hl hla he'
  omega

end Shift.Eight
