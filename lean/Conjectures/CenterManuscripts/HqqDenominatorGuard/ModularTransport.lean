import Mathlib
import Conjectures.CenterManuscripts.HqqDenominatorGuard.Differentials
import Conjectures.CenterManuscripts.HqqDenominatorGuard.HalfPeriods
import Conjectures.CenterManuscripts.HqqDenominatorGuard.OrientedPaths

section
/- Modular interpretation of the oriented path. The mod-2 level
determines its direction. The mod-p determinant determines its colour. -/

namespace HqqTwin.CM
noncomputable section
open Matrix UpperHalfPlane Modular Modular.HqqCM
open scoped MatrixGroups

variable {p q d : ℕ} {X Y : IM} {z w : ℍ} {g : ℂ ≃+* ℂ} {U : MatMod 2}

lemma iso_of_move {u : ℂ} (h : Move X z w u) (hu : u ≠ 0) :
    IsIsogeny X z w := by
  rw [isIsogeny_iff_div_eq, rowValue, rowValue, h.top, h.bot, mul_div_cancel_left₀ _ hu]

lemma move_of_iso (h : IsIsogeny X z w) : Move X z w (rowValue X 1 z) := by
  refine ⟨?_,rfl⟩
  exact ((div_eq_iff (denom_ne_zero_of_det_pos h.1 z)).mp
    (isIsogeny_iff_div_eq.mp h)).trans (mul_comm _ _)

lemma map_next (h : IsGaloisMatrix g z w (1 : MatMod 2)) :
    g (jInvariant (twice z)) = jInvariant (twice w) := by
  obtain ⟨f,hf,he⟩ := exists_apply_eq_moebiusAct (m := 2) (N := 2)
    jFunction_mem_arithmeticForms double_det dvd_rfl
  have ht (v : ℍ) : moebiusAct double v = twice v :=
    (iso_of_move (double_move v) one_ne_zero).2
  simpa only [he,ht,coe_jFunction] using h f hf

lemma map_ratio (h : IsGaloisMatrix g z w U) (hz : Regular z) :
    g (cross z) =
    (torsionValue 2 (U *ᵥ ![1,1]) w - torsionValue 2 (U *ᵥ ![1,0]) w) /
    (torsionValue 2 (U *ᵥ ![0,1]) w - torsionValue 2 (U *ᵥ ![1,0]) w) := by
  let F (v : vec 2) := torsionForm v - torsionForm ![1,0]
  have form (v : vec 2) : IsArithmeticForm 2 (F v) :=
    (arithmeticForms 2 2).sub_mem (torsionForm_mem_arithmeticForms v)
      (torsionForm_mem_arithmeticForms ![1,0])
  have e (v : vec 2) (A : MatMod 2) (τ : ℍ) :
      F v A τ = (6*(↑(2 : ℕ) : ℂ))^2 *
        (torsionValue 2 (A *ᵥ v) τ - torsionValue 2 (A *ᵥ ![1,0]) τ) := by
    rw [mul_sub]
    rfl
  have hn : (6*(↑(2 : ℕ) : ℂ))^2 ≠ 0 := by norm_num
  rw [cross_as_ratio]
  simpa only [e,one_mulVec,mul_div_mul_left _ _ hn] using
    weight_two_ratio h hz (form ![1,1]) (form ![0,1])

lemma map_both (h : IsGaloisMatrix g z w (1 : MatMod 2)) (hz : Regular z) :
    g (jInvariant (twice z)) = jInvariant (twice w) ∧ g (cross z) = cross w := by
  refine ⟨map_next h,?_⟩
  simpa only [one_mulVec,cross_as_ratio w] using map_ratio h hz

lemma sl_matrix (γ : SL(2,ℤ)) (z : ℍ) :
    IsGaloisMatrix (.refl ℂ) z (γ • z) (red 2 γ) := by
  have h : IsGaloisMatrix (.refl ℂ) z z (1 : MatMod 2) := fun _ _ => rfl
  have hs := h.smul γ
  rw [mul_one] at hs
  exact hs

private lemma ratio_flip {a b c : ℂ} (h : a ≠ b) :
    (c-a)/(b-a) = 1-(c-b)/(a-b) := by
  have hab := sub_ne_zero.mpr h
  rw [← neg_sub a b,div_neg]
  field_simp
  ring

lemma rotated (hz : Regular z) : cross (Rot • z) = 1 - cross z := by
  have hm := sl_matrix Rot z
  rw [red_rot] at hm
  have swap (a b : ZMod 2) : E *ᵥ ![a,b] = ![b,a] := by
    funext i
    fin_cases i <;> simp [E, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have e := map_ratio hm hz
  simp only [RingEquiv.refl_apply,swap] at e
  have h₁ : (![0,1] : vec 2) ≠ 0 := fun f => by simpa using congrFun f 1
  have h₂ : (![1,0] : vec 2) ≠ 0 := fun f => by simpa using congrFun f 0
  have hn : torsionValue 2 ![0,1] (Rot • z) ≠ torsionValue 2 ![1,0] (Rot • z) := by
    intro he
    rcases (torsionValue_eq_iff h₁ h₂).mp he with f | f <;> simpa using congrFun f 1
  rw [ratio_flip hn] at e
  rw [cross_as_ratio (Rot • z),e,sub_sub_cancel]

theorem charts (h : Pair p q) : Charts (p*q) jInvariant cross where
  orbit := jInvariant_eq_iff
  same γ z X hx he := by
    have hm := sl_matrix γ z
    rw [he] at hm
    have hb := map_both hm (regular_at h hx)
    exact ⟨hb.1.symm,hb.2.symm⟩
  flip _ _ hx := rotated (regular_at h hx)
  good z _ hx := cross_good z (mul_ne_zero_iff.mp (regular_at h hx)).2
  link z := cross_link (twice_coe z)

lemma target_sign {N : ℕ} [NeZero N] {M : MatMod N} (hm : IsGaloisMatrix g z w M)
    (hz : Regular z) (hx : Mark d z X) (hd : 0 < d)
    (dvd : X.det.natAbs ∣ N) :
    ∃ Y : IM, Move Y w w (g (alpha d)) ∧
      (M * red N X = red N Y * M ∨ M * red N X = red N (-Y) * M) := by
  have hX := iso_of_move hx (alpha_ne hd)
  obtain ⟨Y,hY,he,hc⟩ := galois_end hm hz hX
  have hs := multiplier_sq hm hz hX hY hc he dvd
  have eb : rowValue X 1 z = alpha d := hx.bot
  rw [eb] at hs
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with hr|hr
  · exact ⟨Y,hr.symm ▸ move_of_iso hY,Or.inl hc⟩
  · exact ⟨-Y,hr.symm ▸ negate_move (move_of_iso hY),Or.inr (by rw [neg_neg,hc])⟩

theorem transport [Fact p.Prime] (h : Pair p q) :
    Transport p q jInvariant cross := by
  constructor
  intro g z w X hx hj
  let N := 2 * p * X.det.natAbs
  have hm : 0 < X.det.natAbs :=
    Int.natAbs_pos.mpr (iso_of_move hx (alpha_ne (prod_pos h))).1.ne'
  have : NeZero N := ⟨(Nat.mul_pos (Nat.mul_pos (by decide) h.pp.pos) hm).ne'⟩
  have d₂ : 2 ∣ N := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have dp : p ∣ N := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have dm : X.det.natAbs ∣ N := dvd_mul_left _ _
  obtain ⟨M,hM⟩ := exists_isGaloisMatrix hj N
  have hz := regular_at h hx
  obtain ⟨Y,hy,he⟩ := target_sign hM hz hx (prod_pos h) dm
  have hU := lower_galois hM d₂
  have hV := lower_galois hM dp
  refine ⟨Y,lower d₂ M,lower dp M,hy,hU.isUnit,?_,?_,?_,?_,?_,?_⟩
  · rcases he with he|he
    · exact lower_comm d₂ he
    · simpa only [level_two_neg] using lower_comm d₂ he
  · exact ((lower dp M).isUnit_iff_isUnit_det.mp hV.isUnit).ne_zero
  · rcases he with he|he
    · exact Or.inl (lower_comm dp he)
    · exact Or.inr (drop_sign (lower_comm dp he))
  · intro v
    rw [hV.det_eq,map_stdAddChar]
  · intro hu
    rw [hu] at hU
    exact map_both hU hz
  · intro hu
    have hs := hU.smul Rot
    change IsGaloisMatrix g z (Rot • w) (red 2 Rot * lower d₂ M) at hs
    rw [red_rot,hu] at hs
    exact map_both hs hz

end
end HqqTwin.CM

namespace HqqTwin

theorem trace_of_pair {p q : ℕ} (h : Pair p q) : Trace p q := by
  let : Fact p.Prime := ⟨h.pp⟩
  exact (CM.charts h).trace_from_transport h Modular.HqqCM.jInvariant_surjective (CM.transport h)

end HqqTwin
end
