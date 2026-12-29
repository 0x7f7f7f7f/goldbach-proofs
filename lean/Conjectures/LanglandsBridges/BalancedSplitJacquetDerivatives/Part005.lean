import Mathlib
import Conjectures.LanglandsBridges.CosetCoinvariantModulus
import Conjectures.LanglandsBridges.BalancedSplitJacquetDerivatives.Part004

section
noncomputable section
namespace Jac65.PS
open MeasureTheory Filter Topology ValuativeRel

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] {γ F G : K → ℂ} {a b : K}

def TailFn (γ F : K → ℂ) : Prop :=
  IsLocallyConstant F ∧ ∃ c : ℂ, ∀ᶠ x in cocompact K, F x = c * γ x

structure RegChar (γ : K → ℂ) : Prop where
  mul : ∀ a b : K, a ≠ 0 → b ≠ 0 → γ (a*b) = γ a * γ b
  lc : ∀ᶠ x in 𝓝 (1 : K), γ x = 1

theorem tail_inv_zero (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] : Tendsto (fun x : K => x⁻¹) (cocompact K) (𝓝 0) := by
  apply (IsValuativeTopology.hasBasis_nhds_zero K).tendsto_right_iff.mpr
  intro r _
  have ht := IsNonarchimedeanLocalField.isCompact_closedBall K (r.val)⁻¹
  filter_upwards [ht.compl_mem_cocompact] with x hx
  have hx' : (r.val)⁻¹ < valuation K x := lt_of_not_ge hx
  change valuation K x⁻¹ < r.val
  rw [map_inv₀]
  exact (inv_lt_comm₀ (lt_trans (inv_pos.mpr (Units.zero_lt r)) hx') (Units.zero_lt r)).mpr hx'

theorem tail_ne_zero (K : Type) [Field K] [TopologicalSpace K] :
    ∀ᶠ x in cocompact K, x ≠ 0 :=
  (isCompact_singleton (x := (0 : K))).compl_mem_cocompact

theorem tail_mul (ha : a ≠ 0) : Tendsto (fun x => a*x) (cocompact K) (cocompact K) :=
  (ContinuousAddEquiv.mulLeft (Units.mk0 a ha)).toHomeomorph.isClosedEmbedding.tendsto_cocompact

theorem RegChar.shift (hγ : RegChar γ) (t : K) :
    ∀ᶠ x in cocompact K, γ (x+t) = γ x := by
  have h : Tendsto (fun x : K => 1 + t*x⁻¹) (cocompact K) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : K))).add
      ((tendsto_const_nhds (x := t)).mul (tail_inv_zero K))
  filter_upwards [h.eventually hγ.lc, h.eventually (eventually_ne_nhds one_ne_zero),
      tail_ne_zero K] with x he hn hx
  rw [show x+t = (1+t*x⁻¹)*x by rw [add_mul,one_mul,mul_assoc,inv_mul_cancel₀ hx,mul_one],
    hγ.mul _ _ hn hx,he,one_mul]

omit [Field K] [ValuativeRel K] [IsNonarchimedeanLocalField K] in
theorem TailFn.add (hf : TailFn γ F) (hg : TailFn γ G) : TailFn γ (fun x => F x + G x) := by
  obtain ⟨hf,c,hc⟩ := hf
  obtain ⟨hg,d,hd⟩ := hg
  refine ⟨hf.add hg,c+d,?_⟩
  filter_upwards [hc,hd] with x hx hy
  rw [hx,hy,add_mul]

omit [Field K] [ValuativeRel K] [IsNonarchimedeanLocalField K] in
theorem TailFn.smul (hf : TailFn γ F) (c : ℂ) : TailFn γ (fun x => c * F x) := by
  obtain ⟨hf,d,hd⟩ := hf
  refine ⟨hf.comp (c * ·),c*d,?_⟩
  filter_upwards [hd] with x hx
  rw [hx,mul_assoc]

theorem TailFn.scale (hf : TailFn γ F) (hγ : RegChar γ) (hb : b ≠ 0) :
    TailFn γ (fun x => F (b*x)) := by
  obtain ⟨hf,d,hd⟩ := hf
  refine ⟨hf.comp_continuous (continuous_const.mul continuous_id),d*γ b,?_⟩
  filter_upwards [(tail_mul hb).eventually hd,tail_ne_zero K] with x hx hn
  rw [hx,hγ.mul b x hb hn,mul_assoc]

theorem TailFn.shift_eq (hf : TailFn γ F) (hγ : RegChar γ) (t : K) :
    ∀ᶠ x in cocompact K, F (x+t) = F x := by
  obtain ⟨_,d,hd⟩ := hf
  have h : Tendsto (fun x => x+t) (cocompact K) (cocompact K) :=
    (Homeomorph.addRight t).isClosedEmbedding.tendsto_cocompact
  filter_upwards [hd,h.eventually hd,hγ.shift t] with x hx hx' hγ'
  rw [hx',hx,hγ']

theorem TailFn.shift (hf : TailFn γ F) (hγ : RegChar γ) (t : K) :
    TailFn γ (fun x => F (x+t)) := by
  obtain ⟨c,hc⟩ := hf.2
  refine ⟨hf.1.comp_continuous (continuous_id.add continuous_const),c,?_⟩
  filter_upwards [hc,hf.shift_eq hγ t] with x hx he
  rw [he,hx]

theorem tail_compact (hf : IsLocallyConstant F) (hc : HasCompactSupport F) : TailFn γ F := by
  refine ⟨hf,0,?_⟩
  rw [hasCompactSupport_iff_eventuallyEq,coclosedCompact_eq_cocompact] at hc
  filter_upwards [hc] with x hx
  exact hx.trans (zero_mul _).symm

theorem TailFn.compact (hf : TailFn γ F) (hγ : RegChar γ) (ha : a ≠ 0) :
    HasCompactSupport (fun x => F (a*x) - γ a * F x) := by
  obtain ⟨_,d,hd⟩ := hf
  rw [hasCompactSupport_iff_eventuallyEq,coclosedCompact_eq_cocompact]
  filter_upwards [(tail_mul ha).eventually hd,hd,tail_ne_zero K] with x hx hx' hn
  change F (a*x) - γ a * F x = 0
  rw [hx,hx',hγ.mul a x ha hn,mul_left_comm,sub_self]

variable [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]

def reg (μ : Measure K) (r : K → ℝ) (γ : K → ℂ) (a : K) (F : K → ℂ) : ℂ :=
  (∫ x, F (a*x) - γ a * F x ∂μ) / ((r a : ℂ)⁻¹ - γ a)

variable (μ : Measure K) [μ.IsAddHaarMeasure] {r : K → ℝ}

omit [SecondCountableTopology K] in
theorem TailFn.integrable (hf : TailFn γ F) (hγ : RegChar γ) (ha : a ≠ 0) :
    Integrable (fun x => F (a*x) - γ a * F x) μ :=
  (((hf.scale hγ ha).1.sub (hf.smul (γ a)).1).continuous).integrable_of_hasCompactSupport
    (hf.compact hγ ha)

omit [SecondCountableTopology K] in
theorem reg_add (hγ : RegChar γ) (ha : a ≠ 0) (hf : TailFn γ F) (hg : TailFn γ G) :
    reg μ r γ a (fun x => F x + G x) = reg μ r γ a F + reg μ r γ a G := by
  unfold reg
  rw [← add_div,← integral_add (hf.integrable μ hγ ha) (hg.integrable μ hγ ha)]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  ring

omit [ValuativeRel K] [IsNonarchimedeanLocalField K] [SecondCountableTopology K] [BorelSpace K] [μ.IsAddHaarMeasure] in
theorem reg_smul (_hγ : RegChar γ) (_ha : a ≠ 0) (_hf : TailFn γ F) (c : ℂ) :
    reg μ r γ a (fun x => c * F x) = c * reg μ r γ a F := by
  unfold reg
  rw [← mul_div_assoc,← integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  ring

variable (U : Set K) (hu : IsOpen U) (huc : IsCompact U) (hun : U.Nonempty)
include hu huc hun

theorem haar_scale (hb : b ≠ 0) (F : K → ℂ) :
    (∫ x, F (b*x) ∂μ) = (absK μ U b : ℂ)⁻¹ * ∫ x, F x ∂μ := by
  let e := ContinuousAddEquiv.mulLeft (Units.mk0 b hb)
  let E := e.symm.toHomeomorph.toMeasurableEquiv
  have hm : μ.map E.symm = addEquivAddHaarChar e.symm • μ := by
    rw [MeasurableEquiv.map_symm,addEquivAddHaarChar_smul_eq_comap]
    rfl
  have he : absK μ U b = (addEquivAddHaarChar e : ℝ) :=
    (Osc61.absK_eq μ U hu huc hun hb).trans (congrArg _ (Osc61.nScale_eq hb))
  change (∫ x, F (E.symm x) ∂μ) = _
  rw [← integral_map_equiv E.symm,hm,integral_smul_nnreal_measure,addEquivAddHaarChar_symm,he]
  rw [NNReal.smul_def]
  rw [NNReal.coe_inv,Complex.real_smul,Complex.ofReal_inv]

theorem reg_compact (ha : a ≠ 0) (hne : γ a ≠ (absK μ U a : ℂ)⁻¹)
    (hf : IsLocallyConstant F) (hc : HasCompactSupport F) :
    reg μ (absK μ U) γ a F = ∫ x, F x ∂μ := by
  have hi := hf.continuous.integrable_of_hasCompactSupport hc (μ := μ)
  have hc' : HasCompactSupport (fun x => F (a*x)) := by
    rw [hasCompactSupport_iff_eventuallyEq,coclosedCompact_eq_cocompact] at hc ⊢
    exact hc.comp_tendsto (tail_mul ha)
  have hi' : Integrable (fun x => F (a*x)) μ := (hf.comp_continuous (continuous_const.mul continuous_id)).continuous.integrable_of_hasCompactSupport hc' (μ := μ)
  unfold reg
  rw [integral_sub hi' (hi.const_mul _),haar_scale μ U hu huc hun ha,integral_const_mul,
    ← sub_mul,mul_div_cancel_left₀ _ (sub_ne_zero.mpr hne.symm)]

theorem reg_scale (_hγ : RegChar γ) (_ha : a ≠ 0) (_hf : TailFn γ F) (hb : b ≠ 0) :
    reg μ (absK μ U) γ a (fun x => F (b*x)) =
      (absK μ U b : ℂ)⁻¹ * reg μ (absK μ U) γ a F := by
  unfold reg
  rw [← mul_div_assoc,← haar_scale μ U hu huc hun hb]
  simp only [mul_left_comm b a]

open scoped Pointwise in
omit hu huc hun in
theorem shift_integral_zero (hγ : RegChar γ) (hf : TailFn γ F) (t : K) :
    (∫ x, F (x+t) - F x ∂μ) = 0 := by
  have hs := hf.shift_eq hγ t
  obtain ⟨S,hS,he⟩ := mem_cocompact.mp hs
  let H := (valuation K).leAddSubgroup (valuation K t)
  have ht : t ∈ H := show valuation K t ≤ valuation K t from le_rfl
  have hc : IsCompact (H : Set K) := IsNonarchimedeanLocalField.isCompact_closedBall K _
  let C := S + (H : Set K)
  have hC : IsCompact C := hS.add hc
  have hm (x : K) : x+t ∈ C ↔ x ∈ C := by
    constructor
    · rintro ⟨y,hy,z,hz,h⟩
      exact ⟨y,hy,z-t,H.sub_mem hz ht,by dsimp only at h ⊢; rw [← add_sub_assoc,h,add_sub_cancel_right]⟩
    rintro ⟨y,hy,z,hz,rfl⟩
    exact ⟨y,hy,z+t,H.add_mem hz ht,(add_assoc y z t).symm⟩
  have hD (x : K) (hx : x ∉ C) : F (x+t) - F x = 0 := by
    have hnx : x ∉ S := fun h => hx ⟨x,h,0,H.zero_mem,add_zero _⟩
    exact sub_eq_zero.mpr (he hnx)
  have hI : (∫ x in C, F (x+t) ∂μ) = ∫ x in C, F x ∂μ := by
    rw [← integral_indicator hC.measurableSet,← integral_indicator hC.measurableSet,
      ← integral_add_right_eq_self (μ := μ) (C.indicator F) t]
    congr 1
    funext x
    by_cases hx : x ∈ C
    · rw [Set.indicator_of_mem hx,Set.indicator_of_mem ((hm x).mpr hx)]
    rw [Set.indicator_of_notMem hx,Set.indicator_of_notMem (mt (hm x).mp hx)]
  have h1 : IntegrableOn (fun x => F (x+t)) C μ :=
    (hf.shift hγ t).1.continuous.continuousOn.integrableOn_compact hC
  have h2 : IntegrableOn F C μ := hf.1.continuous.continuousOn.integrableOn_compact hC
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hD,integral_sub h1 h2,hI,sub_self]

theorem reg_shift (hγ : RegChar γ) (ha : a ≠ 0) (hne : γ a ≠ (absK μ U a : ℂ)⁻¹)
    (hf : TailFn γ F) (t : K) :
    reg μ (absK μ U) γ a (fun x => F (x+t)) = reg μ (absK μ U) γ a F := by
  let D := fun x => F (x+t) - F x
  have hd : IsLocallyConstant D := (hf.shift hγ t).1.sub hf.1
  have hc : HasCompactSupport D := by
    rw [hasCompactSupport_iff_eventuallyEq,coclosedCompact_eq_cocompact]
    filter_upwards [hf.shift_eq hγ t] with x hx
    exact sub_eq_zero.mpr hx
  have he : (fun x => F (x+t)) = (fun x => F x + D x) := by
    funext x
    simp [D]
  rw [he,reg_add μ hγ ha hf (tail_compact hd hc),reg_compact μ U hu huc hun ha hne hd hc]
  exact add_eq_left.mpr (shift_integral_zero μ hγ hf t)

end Jac65.PS
end
end


section
noncomputable section
namespace Jac65.PS
open MeasureTheory Filter
open scoped Classical Topology
variable {K : Type} [Field K] {n N : ℕ}


variable {j k : Fin (n+1)}

def edgeDiag (j k : Fin (n+1)) (s : K) (i : Fin (n+1)) :=
  if i = j then -s⁻¹ else if i = k then s else 1

def edge (j k : Fin (n+1)) (s : K) :=
  Matrix.diagonal (edgeDiag j k s) +
    Matrix.of (fun u v => if u = j ∧ v = k then 1 else 0)

lemma edge_par (h : j.val+1=k.val) (s : K) (hs : s ≠ 0) :
    IsPar 1 (edge j k s) ∧ (∀ i, edge j k s i i = edgeDiag j k s i) := by
  have he (i) : edge j k s i i = edgeDiag j k s i := by
    simp [edge,show ¬(i = j ∧ i = k) by omega]
  have ht : (edge j k s).IsUpperTriangular := by
    intro i l hl
    change l < i at hl
    simp [edge,Matrix.diagonal_apply_ne _ hl.ne',show ¬(i = j ∧ l = k) by omega]
  refine ⟨⟨?_,fun i k hk => ht (show k < i from by simpa using hk)⟩,he⟩
  rw [Matrix.det_of_isUpperTriangular ht]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  rw [he]
  unfold edgeDiag
  split_ifs <;> simp [hs]

lemma edge_apply (h : j.val+1=k.val) (s : K) (hs : s ≠ 0)
    (g : Mat K (n+1)) (i l : Fin (n+1)) :
    (edge j k s * (shear k j s⁻¹ * g)) i l =
      if i = j then g k l else if i = k then g j l + s * g k l else g i l := by
  have hj : j ≠ k := by omega
  have hv (u v : Fin (n+1)) : (shear k j s⁻¹ * g) u v = g u v +
      if u = k then s⁻¹ * g j v else 0 := by
    rw [shear,add_mul,one_mul,Matrix.add_apply,Matrix.mul_apply]
    by_cases hu : u = k <;> simp [hu,ite_mul]
  rw [edge,add_mul,Matrix.add_apply,Matrix.diagonal_mul,hv,Matrix.mul_apply]
  by_cases hi : i = j
  · subst i
    simp [edgeDiag,hj,ite_mul,hv]
  by_cases he : i = k
  · subst i
    simp [edgeDiag,hj.symm,mul_add,hs,add_comm]
  simp [hi,he,edgeDiag]

lemma edge_transform (h : j.val+1=k.val) (H : Mat K n) (s : K) (hs : s ≠ 0) (t : Fiber K k) :
    cell j H (join h s t) = edge j k s * (shear k j s⁻¹ * cell k H t) := by
  ext i l
  rw [edge_apply h s hs]
  have hj : j ≠ k := by omega
  have h1 : k.succAbove (pivot h) = j := by
    rw [Fin.succAbove_of_castSucc_lt k (pivot h) (show j.val < k.val by omega)]
    exact Fin.ext rfl
  have h2 : j.succAbove (pivot h) = k := by
    rw [Fin.succAbove_of_le_castSucc j (pivot h) (show j.val ≤ j.val from le_rfl)]
    exact Fin.ext h
  by_cases hi : i = j
  · subst i; simp [cell_hit]
  by_cases he : i = k
  · subst i
    rw [ite_eq_right hj.symm,ite_eq_left rfl]
    have hm' := cell_miss k H t (pivot h)
    rw [h1] at hm'
    have hm := cell_miss j H (join h s t) (pivot h)
    have hv : j.val ≤ (pivot h).val := le_rfl
    rw [h2,dite_eq_left hv] at hm
    change cell j H (join h s t) k = Fin.snoc (H (pivot h)) (join h s t (first h)) at hm
    rw [join_first] at hm
    rw [hm,hm',dite_eq_right (show ¬ k.val ≤ (pivot h).val by dsimp [pivot]; omega),cell_hit]
    cases l using Fin.lastCases <;> simp
  rw [ite_eq_right hi,ite_eq_right he]
  induction i using Fin.succAboveCases j with
  | x => contradiction
  | p i =>
    rw [cell_miss]
    by_cases hi' : i.val < j.val
    · have e : j.succAbove i = k.succAbove i := by
        rw [Fin.succAbove_of_castSucc_lt _ _ hi',Fin.succAbove_of_castSucc_lt _ _
          (show i.val < k.val by omega)]
      rw [e,cell_miss,dite_eq_right (by omega),dite_eq_right (by omega)]
    have hk : k.val ≤ i.val := by
      by_contra hne
      have eq : i = pivot h := Fin.ext (show i.val = j.val by omega)
      exact he (eq ▸ h2)
    have e : j.succAbove i = k.succAbove i := by
      rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt hi'),Fin.succAbove_of_le_castSucc _ _ hk]
    rw [e,cell_miss,dite_eq_left (le_of_not_gt hi'),dite_eq_left hk]
    rw [show join h s t ⟨i,le_of_not_gt hi'⟩ = t ⟨i,hk⟩ from join_rest h s t ⟨i,hk⟩]


variable [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]
variable (μ : Measure K) [μ.IsAddHaarMeasure] (U : Set K)
  (hu : IsOpen U) (hc : IsCompact U) (hn : U.Nonempty)
include hu hc hn

lemma img_neg_inv (s : K) (hs : s ≠ 0) :
    sqR (absK μ U) (-s⁻¹) = (sqR (absK μ U) s)⁻¹ := by
  have he : absK μ U (-1) * absK μ U (-1) = 1 := by
    rw [← show absK μ U ((-1)*(-1)) = absK μ U (-1) * absK μ U (-1) from
      (Osc61.absK_mul μ U hu hc hn (neg_ne_zero.mpr one_ne_zero) (neg_ne_zero.mpr one_ne_zero))]
    simpa using (show absK μ U 1 = 1 from Osc61.absK_one μ U hu hc hn)
  have hp : 0 < absK μ U (-1) := Osc61.absK_pos μ U hu hc hn (neg_ne_zero.mpr one_ne_zero)
  have hh : absK μ U (-1) = 1 := (sq_eq_one_iff.mp (by rwa [sq])).resolve_right
    (ne_of_gt (neg_one_lt_zero.trans hp))
  apply eq_inv_of_mul_eq_one_left
  rw [←img_mul μ U hu hc hn (neg_ne_zero.mpr (inv_ne_zero hs)) hs,neg_mul,inv_mul_cancel₀ hs]
  simp [sqR,hh]

lemma edge_value (χ : Fin (n+1) → K → ℂ) (hχ : Chars χ)
    (h : j.val+1=k.val) (he : ∀ a, a ≠ 0 → χ j a = χ k a) (s : K) (hs : s ≠ 0) :
    imgM (absK μ U) χ (edgeDiag j k s) = χ j (-1) * (absK μ U s : ℂ)⁻¹ := by
  have hj : j ≠ k := by omega
  unfold imgM
  rw [←Finset.mul_prod_erase _ _ (Finset.mem_univ j), Finset.prod_eq_single_of_mem k
    (Finset.mem_erase.mpr ⟨hj.symm,Finset.mem_univ _⟩)]
  · simp only [edgeDiag,↓reduceIte,ite_eq_right hj.symm]
    rw [mul_mul_mul_comm,← he s hs,← (hχ j).2.2.1 _ _ (neg_ne_zero.mpr (inv_ne_zero hs)) hs,
      neg_mul,inv_mul_cancel₀ hs,img_neg_inv μ U hu hc hn s hs,inv_zpow,← zpow_neg,
      ← zpow_add₀ (img_ne μ U hu hc hn hs)]
    rw [show -((↑(n+1 : ℕ):ℤ) - 1 - 2*↑j.val) + (↑(n+1 : ℕ) - 1 - 2*↑k.val) = -2 by omega,
      zpow_neg,img_sq μ U hu hc hn hs]
    rfl
  · intro i hi hi'
    simp [edgeDiag,(Finset.mem_erase.mp hi).1,hi',(hχ i).1,img_one μ U hu hc hn]

end Jac65.PS
end
end


section
noncomputable section
namespace Jac65.PS
variable {K : Type} [Field K] {n : ℕ}

theorem cell_unip (j : Fin (n+1)) (H : Mat K n) (t : Fiber K j) (v : Vec K n) :
    ∃ b : Mat K (n+1), IsPar 1 b ∧ (∀ i, b i i = 1) ∧
      cell j H t * unip v = b * cell j H (fun i => t i + H.mulVec v i.val) := by
  let d (i : Fin n) := if j.val ≤ i.val then 0 else H.mulVec v i
  obtain ⟨hp,hd⟩ := aug_par j 1 d
    ⟨by simp,fun i k h => by rw [Matrix.one_apply,ite_eq_right (by omega)]⟩
    (fun i hi => by simp [d,hi])
  refine ⟨_,hp,?_,?_⟩
  · intro i
    induction i using Fin.succAboveCases j <;> simp [hd]
  ext i k
  rw [Matrix.mul_apply,Fin.sum_univ_castSucc,Matrix.mul_apply,Fin.sum_univ_succAbove _ j]
  induction i using Fin.succAboveCases j with
  | x => cases k using Fin.lastCases <;> simp [cell_hit,unip,aug]
  | p i =>
    cases k using Fin.lastCases with
    | cast k => simp [cell_hit,cell_miss,unip,aug,Matrix.one_apply,mul_ite,ite_mul]
    | last =>
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
        (f := fun k => aug j 1 d (j.succAbove i) (j.succAbove k) * cell j H (fun l => t l + H.mulVec v l.val) (j.succAbove k) (Fin.last n))
        (fun k _ hk => by simp [aug,Ne.symm hk])]
      by_cases hi : j.val ≤ i.val <;>
        simp [cell_hit,cell_miss,unip,aug,d,hi,Matrix.mulVec,dotProduct, add_comm]

theorem orbit (g : Mat K (n+1)) (hg : g.det ≠ 0) :
    ∃ (j : Fin (n+1)) (H : Mat K n) (t : Fiber K j) (b : Mat K (n+1)),
      H.det ≠ 0 ∧ IsPar 1 b ∧ g = b * cell j H t ∧
      (∀ i : Fin (n+1), i < j → g⁻¹ (Fin.last n) i = 0) ∧ g⁻¹ (Fin.last n) j ≠ 0 := by
  classical
  have hinv (k : Fin (n+1)) : (∑ l, g⁻¹ (Fin.last n) l * g l k) =
      if Fin.last n = k then 1 else 0 := by
    rw [← Matrix.mul_apply, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hg),Matrix.one_apply]
  let S := Finset.univ.filter (fun i => g⁻¹ (Fin.last n) i ≠ 0)
  have hS : S.Nonempty := by
    by_contra hem
    have hz (i : Fin (n+1)) : g⁻¹ (Fin.last n) i = 0 :=
      by_contra fun hi => hem ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
    simpa [hz] using hinv (Fin.last n)
  let j := S.min' hS
  have hnj : g⁻¹ (Fin.last n) j ≠ 0 := (Finset.mem_filter.mp (S.min'_mem hS)).2
  have hz (i : Fin (n+1)) (hi : i < j) : g⁻¹ (Fin.last n) i = 0 := by
    by_contra hn
    exact hi.not_ge (S.min'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩))
  let H := g.submatrix j.succAbove Fin.castSucc
  let t : Fiber K j := fun i => g (j.succAbove i.val) (Fin.last n)
  let d (i : Fin (n+1)) := if i < j then g i (Fin.last n) else 0
  let p : Mat K (n+1) := Matrix.of fun i k =>
    if i = j then g⁻¹ (Fin.last n) k else
      (if i=k then 1 else 0) - d i * g⁻¹ (Fin.last n) k
  have ht : p.IsUpperTriangular := by
    intro i k h
    change k < i at h
    by_cases hi : i = j
    · subst i; simp [p,hz k h]
    by_cases hi' : i < j
    · simp [p,hi,h.ne',hz k (lt_trans h hi')]
    simp [p,hi,h.ne',d,hi']
  have hp : IsPar 1 p := by
    refine ⟨?_,fun i k h => ht (show k < i from by simpa using h)⟩
    rw [Matrix.det_of_isUpperTriangular ht,Finset.prod_ne_zero_iff]
    intro i _
    by_cases hi : i = j
    · subst i; simp [p,hnj]
    by_cases hi' : i < j
    · simp [p,hi,hz i hi']
    simp [p,hi,d,hi']
  have he : p * g = cell j H t := by
    ext i k
    rw [Matrix.mul_apply]
    induction i using Fin.succAboveCases j with
    | x =>
      simp only [p,Matrix.of_apply,ite_true,hinv,cell_hit]
      cases k using Fin.lastCases <;> simp [ne_of_gt (Fin.castSucc_lt_last _)]
    | p i =>
      simp only [p,Matrix.of_apply,Fin.succAbove_ne,ite_false,sub_mul,ite_mul,one_mul,zero_mul,
        Finset.sum_sub_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true,mul_assoc,
        ← Finset.mul_sum,hinv,cell_miss]
      cases k using Fin.lastCases with
      | cast k => simp [ne_of_gt (Fin.castSucc_lt_last _),H]
      | last =>
        by_cases hi : j.val ≤ i.val
        · have hv : ¬ j.succAbove i < j := by rw [Fin.succAbove_lt_iff]; exact hi.not_gt
          simp [d,hv,hi,t]
        · have hv : j.succAbove i < j := by rw [Fin.succAbove_lt_iff]; exact lt_of_not_ge hi
          simp [d,hv,hi]
  refine ⟨j,H,t,p⁻¹,?_,hp.inv,?_,hz,hnj⟩
  · rw [← cell_det j H t,← he,Matrix.det_mul]
    exact mul_ne_zero hp.1 hg
  rw [← he,← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hp.1),Matrix.one_mul]

end Jac65.PS
end
end


section
noncomputable section
namespace Jac65.PS
open MeasureTheory Filter
open scoped Classical Topology
variable {K : Type} [Field K] {n N : ℕ}

variable [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]
variable (μ : Measure K) [μ.IsAddHaarMeasure] (U : Set K)
  (hu : IsOpen U) (hc : IsCompact U) (hn : U.Nonempty)
  {χ : Fin (n+1) → K → ℂ} (hχ : Chars χ)
  {j k : Fin (n+1)} {f g : F K (n+1)}

omit [SecondCountableTopology K] [BorelSpace K] [μ.IsAddHaarMeasure] in
lemma slice_bound (h : j.val+1=k.val) (hf : f ∈ stage (absK μ U) χ (k.val+1))
    (H : Mat K n) : ∃ C : Set (Fiber K k), IsCompact C ∧
    ∀ t ∉ C, f (cell k H t) = 0 ∧ ∀ s, f (cell j H (join h s t)) = 0 := by
  obtain ⟨C,hc,hh⟩ := uniform_vanish orbit hf _ (isCompact_singleton (x := H))
  refine ⟨_,isCompact_univ_pi (fun _ : Tail k => hc),?_⟩
  intro t ht
  simp only [Set.mem_pi,Set.mem_univ,true_implies] at ht
  push Not at ht
  obtain ⟨i,hi⟩ := ht
  have hv : k.val+1 ≤ i.val.val+1 := Nat.succ_le_succ i.property
  refine ⟨hh H rfl k t i hv hi,fun s => hh H rfl j _ (rest h i) hv ?_⟩
  rwa [join_rest]

lemma slice_int (h : j.val+1=k.val) (hf : f ∈ stage (absK μ U) χ (k.val+1))
    (H : Mat K n) (s : K) : Integrable (fun t => f (cell j H (join h s t)))
      (Measure.pi (fun _ => μ)) := by
  obtain ⟨C,hc,hh⟩ := slice_bound μ U h hf H
  apply Continuous.integrable_of_hasCompactSupport
  · exact (cell_lc hf.1 j H).continuous.comp
      ((join_cont h).comp (continuous_const.prodMk continuous_id))
  exact HasCompactSupport.intro hc (fun t ht => (hh t ht).2 s)

omit [SecondCountableTopology K] [BorelSpace K] [μ.IsAddHaarMeasure] in
lemma slice_lc (h : j.val+1=k.val) (hf : f ∈ stage (absK μ U) χ (k.val+1))
    (H : Mat K n) : IsLocallyConstant (sliced μ h f H) := by
  obtain ⟨C,hc,hh⟩ := slice_bound μ U h hf H
  have hl := (cell_lc hf.1 j H).comp_continuous (join_cont h)
  rw [IsLocallyConstant.iff_eventually_eq] at hl ⊢
  intro s
  have he : ∀ᶠ a in 𝓝 s, ∀ t ∈ C, f (cell j H (join h a t)) = f (cell j H (join h s t)) := by
    apply hc.eventually_forall_of_forall_eventually
    intro t _
    have hm : Tendsto (fun p : K × Fiber K k => (s,p.2)) (𝓝 (s,t)) (𝓝 (s,t)) :=
      (continuous_const.prodMk continuous_snd).tendsto _
    filter_upwards [hl (s,t),hm.eventually (hl (s,t))] with p hp hq
    exact hp.trans hq.symm
  filter_upwards [he] with a ha
  unfold sliced
  apply integral_congr_ae
  apply Eventually.of_forall
  intro t
  by_cases ht : t ∈ C
  · exact ha t ht
  exact ((hh t ht).2 a).trans ((hh t ht).2 s).symm

omit [SecondCountableTopology K] [BorelSpace K] [μ.IsAddHaarMeasure] in
lemma shear_stable (hf : f ∈ space (absK μ U) χ) (H : Mat K n) (hd : H.det ≠ 0)
    (j k : Fin (n+1)) {C : Set (Fiber K k)} (hc : IsCompact C) :
    ∀ᶠ a in 𝓝 (0:K), ∀ t ∈ C, f (shear k j a * cell k H t) = f (cell k H t) := by
  have he : Continuous (fun a => shear k j a : K → Mat K (n+1)) := by
    unfold shear
    apply continuous_const.add
    apply continuous_matrix
    intro x y
    simp only [Matrix.of_apply]
    split_ifs <;> first | exact continuous_const | exact continuous_id
  apply hc.eventually_forall_of_forall_eventually
  intro t _
  have ht : Tendsto (fun p : K × Fiber K k => shear k j p.1 * cell k H p.2) (𝓝 (0,t))
      (𝓝 (cell k H t)) := by
    have hz : shear k j (0:K) = 1 := by ext x y; simp [shear]
    simpa only [Pi.mul_apply,Function.comp_apply,hz,one_mul] using!
      ((he.comp continuous_fst).mul ((cell_cont k H).comp continuous_snd)).tendsto (0,t)
  have hx := (show induced (absK μ U) χ 1 f from hf).near _ ((cell_det k H t).mpr hd)
  filter_upwards [ht.eventually hx,((cell_cont k H).comp continuous_snd).tendsto (0,t) |>.eventually hx]
    with p hp hm
  exact hp.trans hm.symm

include hu hc hn hχ in
lemma slice_tail (h : j.val+1=k.val) (he : ∀ a, a ≠ 0 → χ j a = χ k a)
    (hf : f ∈ stage (absK μ U) χ (k.val+1)) (H : Mat K n) (hd : H.det ≠ 0) :
    ∀ᶠ s in cocompact K, sliced μ h f H s =
      (χ j (-1) * ∫ t, f (cell k H t) ∂Measure.pi (fun _ => μ)) * (absK μ U s : ℂ)⁻¹ := by
  obtain ⟨C,hC,hh⟩ := slice_bound μ U h hf H
  filter_upwards [(tail_inv_zero K).eventually (shear_stable μ U hf.1 H hd j k hC),tail_ne_zero K]
    with s hst hs
  rw [mul_right_comm,←integral_const_mul,sliced]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro t
  dsimp only
  by_cases ht : t ∈ C
  · obtain ⟨hp,hdg⟩ := edge_par h s hs
    rw [edge_transform h H s hs t,img_par hf.1 _ hp,hst t ht,funext hdg,
      edge_value μ U hu hc hn χ hχ h he s hs]
  rw [(hh t ht).1, (hh t ht).2, mul_zero]


end Jac65.PS
end
end


section
noncomputable section
namespace Jac65.PS
open MeasureTheory Filter
open scoped NNReal Topology

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [SecondCountableTopology K]
  [MeasurableSpace K] [BorelSpace K] {n : ℕ}

variable (μ : Measure K) [μ.IsAddHaarMeasure] (U : Set K)
  (hu : IsOpen U) (hc : IsCompact U) (hn : U.Nonempty)
include hu hc hn

theorem img_smul {ι : Type} [Fintype ι] (f : (ι → K) → ℂ) (a : K) (ha : a ≠ 0) :
    (∫ t, f (a • t) ∂Measure.pi (fun _ => μ)) =
      (sqR (absK μ U) a ^ (Fintype.card ι))⁻¹ ^ 2 *
        ∫ t, f t ∂Measure.pi (fun _ => μ) := by
  classical
  let d := Matrix.diagonal (fun _ : ι => a)
  have hd : d.det ≠ 0 := by simp [d,Matrix.det_diagonal,ha]
  have h := img_subst μ U hu hc hn d hd f
  have hm (t) : d.mulVec t = a • t := funext fun i => Matrix.mulVec_diagonal _ _ _
  rw [img_sq μ U hu hc hn hd,show d.det = ∏ _ : ι, a from Matrix.det_diagonal,
    img_prod μ U hu hc hn _ (fun _ => ha),Finset.prod_const,Finset.card_univ,← inv_pow] at h
  simpa only [hm] using h

omit hu hc hn in
theorem img_card (j : Fin (n+1)) : Fintype.card (Tail j) = n-j.val := by
  let e : Tail j ≃ Fin (n-j.val) :=
    { toFun := fun i => ⟨i.val.val - j.val, by have := i.property; omega⟩
      invFun := fun k => ⟨⟨k.val+j.val,by omega⟩,by simp⟩
      left_inv := by intro i; have := i.property; ext; simp; omega
      right_inv := by intro i; ext; simp }
  exact (Fintype.card_congr e).trans (Fintype.card_fin _)

theorem img_tor (χ : Fin (n+1) → K → ℂ) (hχ : Chars χ) (j : Fin (n+1))
    (a : K) (ha : a ≠ 0) :
    imgM (absK μ U) χ (fun i => if i = j then a else 1) *
      (sqR (absK μ U) a ^ (Fintype.card (Tail j)))⁻¹ ^ 2 =
        wt (absK μ U) n (χ j) a := by
  unfold imgM
  rw [Finset.prod_eq_single_of_mem j (Finset.mem_univ _), img_card, mul_assoc]
  · have hx := img_ne μ U hu hc hn ha
    simp only [↓reduceIte]
    rw [inv_pow,← pow_mul,← zpow_natCast,← zpow_neg,← zpow_add₀ hx,
      show (↑(n+1 : ℕ):ℤ) - 1 - 2*↑j.val + -↑((n-j.val)*2) = -(n:ℤ) by omega]
    rfl
  · intro i _ hi
    simp only [ite_eq_right hi,(hχ i).1,img_one μ U hu hc hn,one_zpow,one_mul]

theorem layer_scale (χ : Fin (n+1) → K → ℂ) (hχ : Chars χ)
    (j : Fin (n+1)) (f : F K (n+1)) (hf : f ∈ stage (absK μ U) χ (j.val+1))
    (_hcs : ∀ H, HasCompactSupport (fun t => f (cell j H t))) (a : K) (ha : a ≠ 0) :
    integral μ (absK μ U) j (rt (tor n a) f) =
      wt (absK μ U) n (χ j) a • integral μ (absK μ U) j f := by
  let d := fun i => if i = j then a else 1
  have hd : IsPar 1 (Matrix.diagonal d) := by
    constructor
    · rw [Matrix.det_diagonal]
      apply Finset.prod_ne_zero_iff.mpr
      intro i _
      by_cases hi : i = j <;> simp [d,hi,ha]
    · intro i k hk
      exact Matrix.diagonal_apply_ne _ (by intro h; subst i; omega)
  funext H
  let g := fun t => f (cell j H t)
  have he (t) : rt (tor n a) f (cell j H t) = imgM (absK μ U) χ d * g (a • t) := by
    change f (cell j H t * tor n a) = _
    rw [cell_tor,img_par hf.1 _ hd]
    simp only [Matrix.diagonal_apply_eq,g]
  simp only [integral,he,Pi.smul_apply,smul_eq_mul]
  rw [integral_const_mul,img_smul μ U hu hc hn g a ha,← mul_assoc (imgM _ _ d),
    img_tor μ U hu hc hn χ hχ j a ha]
  exact mul_left_comm _ _ _

end Jac65.PS
end
end


section
noncomputable section
namespace Jac65.PS
open MeasureTheory Filter
open scoped NNReal Topology

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [SecondCountableTopology K]
  [MeasurableSpace K] [BorelSpace K] {n : ℕ}

variable (μ : Measure K) [μ.IsAddHaarMeasure] (U : Set K)
  (hu : IsOpen U) (hc : IsCompact U) (hn : U.Nonempty)
include hu hc hn

theorem img_left (χ : Fin (n+1) → K → ℂ) (hχ : Chars χ)
    (j : Fin (n+1)) (f : F K (n+1)) (hf : f ∈ space (absK μ U) χ)
    (p : Mat K n) (hp : IsPar 1 p) (H : Mat K n) :
    (∫ t, f (cell j (p*H) t) ∂Measure.pi (fun _ => μ)) =
      sqR (absK μ U) p.det * imgM (absK μ U) (χ ∘ j.succAbove) (fun i => p i i) *
      ∫ t, f (cell j H t) ∂Measure.pi (fun _ => μ) := by
  let T := imgTail j p
  have ht : T.det ≠ 0 := (img_tri j p hp).2.2.2
  have ha : (absK μ U T.det : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Osc61.absK_pos μ U hu hc hn ht).ne'
  have h := img_subst μ U hu hc hn T ht (fun t => f (cell j (p*H) t))
  let d : Fin (n+1) → K := j.insertNth 1 (fun i => p i i)
  have he (t) : f (cell j (p*H) (T.mulVec t)) =
      imgM (absK μ U) χ d * f (cell j H t) := by
    obtain ⟨b,hb,hd,he⟩ := cell_left j p hp H t
    change f (cell j (p*H) ((p.submatrix (fun i : Tail j => i.val) (fun i => i.val)).mulVec t)) = _
    rw [he,img_par hf b hb,show (fun i => b i i) = d from funext hd]
  simp only [he,integral_const_mul] at h
  rw [← img_mult μ U hu hc hn χ hχ j p hp,mul_comm _ (absK μ U _ : ℂ),mul_assoc]
  rw [h,mul_inv_cancel_left₀ ha]

theorem layer_im (χ : Fin (n+1) → K → ℂ) (hχ : Chars χ)
    (j : Fin (n+1)) (f : F K (n+1)) (hf : f ∈ stage (absK μ U) χ (j.val+1))
    (_hcs : ∀ H, HasCompactSupport (fun t => f (cell j H t))) :
    integral μ (absK μ U) j f ∈ space (absK μ U) (χ ∘ j.succAbove) := by
  have hz (H : Mat K n) (hH : H.det = 0) : integral μ (absK μ U) j f H = 0 := by
    have he (t) := hf.1.1 (cell j H t)
      (by_contra fun h => (cell_det j H t).mp h hH)
    simp [integral,he]
  refine ⟨hz,?_,?_⟩
  · have hl : Continuous (fun g : Mat K n => lift 1 g) := by
      apply continuous_matrix
      intro i k
      simp only [lift,Matrix.of_apply]
      split_ifs <;> first | exact continuous_const | exact continuous_id.matrix_elem _ _
    have ht : Tendsto (fun g : Mat K n => lift 1 g) (𝓝 1) (𝓝 1) := by
      simpa only [lift_one] using hl.tendsto 1
    have hd : Tendsto (fun g : Mat K n => g.det) (𝓝 1) (𝓝 1) := by
      simpa using continuous_id.matrix_det.tendsto (1 : Mat K n)
    filter_upwards [ht.eventually hf.1.2.1,hd.eventually (Osc64.abs_fix μ U hu hc hn),
      hd.eventually (eventually_ne_nhds one_ne_zero)] with g hg hga hg'
    intro H
    by_cases hH : H.det = 0
    · rw [hz H hH,hz _ (by rw [Matrix.det_mul,hH,zero_mul])]
    have he : absK μ U (H.det*g.det) = absK μ U H.det := by
      rw [show absK μ U (H.det*g.det) = absK μ U H.det * absK μ U g.det from
        Osc61.absK_mul μ U hu hc hn hH hg',show absK μ U g.det = 1 from hga,mul_one]
    simp only [integral,Matrix.det_mul,he,cell_right,hg]
  · intro p H hp ht
    have h : IsPar 1 p := ⟨hp,ht⟩
    by_cases hH : H.det = 0
    · rw [hz H hH,hz _ (by rw [Matrix.det_mul,hH,mul_zero]),mul_zero]
    have he : integral μ (absK μ U) j f (p*H) =
        imgM (absK μ U) (χ ∘ j.succAbove) (fun i => p i i) * integral μ (absK μ U) j f H := by
      unfold integral
      rw [img_left μ U hu hc hn χ hχ j f hf.1 p h H,Matrix.det_mul]
      change (sqR (absK μ U) (p.det*H.det))⁻¹ * _ = _
      rw [img_mul μ U hu hc hn hp hH,mul_inv_rev,mul_assoc, mul_assoc,
        inv_mul_cancel_left₀ (img_ne μ U hu hc hn hp)]
      exact mul_left_comm _ _ _
    simpa only [imgM,sqR,one_mul,mul_one,ite_true,↓reduceDIte,Fin.isLt,Nat.cast_one] using he

end Jac65.PS
end
end


section
noncomputable section
namespace Jac65.PS
open MeasureTheory Filter
open scoped Topology
variable {K : Type} [Field K] {n : ℕ}

def KerMoves (L : AddSubgroup (Vec K n)) (f : F K (n+1)) :=
  Submodule.span ℂ {p : F K (n+1) × ℂ | ∃ v ∈ L, p = (rt (unip v) f,1)}

theorem ker_unip_zero : unip (0 : Vec K n) = 1 := by
  ext i j
  cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
    simp [unip,Matrix.one_apply,ne_of_gt (Fin.castSucc_lt_last _)]

theorem ker_unip_add (v w : Vec K n) : unip (v+w) = unip v * unip w := by
  ext i j
  cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
    simp [unip,Matrix.mul_apply,Fin.sum_univ_castSucc,Matrix.one_apply,add_comm]

variable [TopologicalSpace K] [IsTopologicalRing K]

omit [IsTopologicalRing K] in
theorem ker_cont : Continuous (fun v : Vec K n => unip v) := by
  apply continuous_matrix
  intro i j
  cases i using Fin.lastCases <;> cases j using Fin.lastCases <;> simp [unip]
  all_goals first | exact continuous_const | exact continuous_apply (A := fun _ : Fin n => K) _

theorem ker_avg (L : AddSubgroup (Vec K n)) (hl : Osc61.lat L) (f : F K (n+1))
    (hf : ∀ᶠ u in 𝓝 (1 : Mat K (n+1)), ∀ g, f (g*u) = f g) :
    ∃ g : F K (n+1), (∀ v ∈ L, rt (unip v) g = g) ∧ (g,(1:ℂ)) ∈ KerMoves L f := by
  let S : Submonoid (Module.End ℂ (F K (n+1))) :=
    { carrier := {s | ∃ v ∈ L, s = rt (unip v)}
      one_mem' := by
        refine ⟨0,L.zero_mem,?_⟩
        rw [ker_unip_zero]
        ext g x
        change g x = g (x * 1)
        rw [mul_one]
      mul_mem' := by
        rintro _ _ ⟨v,hv,rfl⟩ ⟨w,hw,rfl⟩
        refine ⟨v+w,L.add_mem hv hw,?_⟩
        ext g x
        change g (x * unip v * unip w) = g (x * unip (v+w))
        rw [ker_unip_add,mul_assoc] }
  have hinj : ∀ s ∈ S,Function.Injective s := by
    rintro _ ⟨v,hv,rfl⟩ g h he
    funext x
    have h' := congrFun he (x * (unip v)⁻¹)
    change g (x * (unip v)⁻¹ * unip v) = h (x * (unip v)⁻¹ * unip v) at h'
    rwa [Matrix.nonsing_inv_mul_cancel_right _ _ (by rw [unip_det]; exact isUnit_one)] at h'
  have : CompactSpace L := isCompact_iff_compactSpace.mp hl.1
  have hfin : (Set.range (fun v : L => rt (unip v.val) f)).Finite := by
    apply IsLocallyConstant.range_finite
    rw [IsLocallyConstant.iff_eventually_eq]
    intro v
    have hc : Continuous (fun w : L => unip (w.val-v.val)) :=
      ker_cont.comp (continuous_subtype_val.sub continuous_const)
    have ht : Tendsto (fun w : L => unip (w.val-v.val)) (𝓝 v) (𝓝 1) := by
      simpa only [sub_self,ker_unip_zero] using hc.tendsto v
    filter_upwards [ht.eventually hf] with w hw
    funext x
    specialize hw (x * unip v.val)
    rw [mul_assoc,← ker_unip_add,add_sub_cancel] at hw
    exact hw
  have hfin' : (Exact.orb S f).Finite := by
    apply hfin.subset
    rintro _ ⟨⟨s,v,hv,he⟩,rfl⟩
    exact ⟨⟨v,hv⟩,congrArg (fun a : Module.End ℂ (F K (n+1)) => a f) he.symm⟩
  obtain ⟨T,ht,hm,_⟩ := Exact.avg S hinj _ hfin' (Exact.stab_orb S f)
  refine ⟨T f,fun v hv => (ht _ ⟨v,hv,rfl⟩ f (Exact.mem_orb S f)).2,?_⟩
  refine Submodule.span_mono ?_ (hm f)
  rintro _ ⟨s,⟨v,hv,rfl⟩,rfl⟩
  exact ⟨v,hv,rfl⟩

end Jac65.PS
end
end


section
noncomputable section
namespace Jac65.PS
open MeasureTheory Filter ValuativeRel
open scoped Topology
variable {K : Type} [Field K] {n : ℕ}

def kerPush (j : Fin (n+1)) (H : Mat K n) (v : Vec K n) : Fiber K j :=
  fun i => H.mulVec v i.val

theorem kerPush_sub (j : Fin (n+1)) (H : Mat K n) (v w : Vec K n) :
    kerPush j H (v-w) = kerPush j H v - kerPush j H w := by
  funext i
  exact congrFun (Matrix.mulVec_sub H v w) i.val

variable [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

theorem ker_big (S : Set (Vec K n)) (hc : IsCompact S) :
    ∃ L : AddSubgroup (Vec K n), Osc61.lat L ∧ S ⊆ L := by
  let v := valuation K
  let B := fun r : ValueGroupWithZero K => v.leAddSubgroup (1 ⊔ r)
  let T := fun r => AddSubgroup.pi Set.univ (fun _ : Fin n => B r)
  have hb (r) : Osc61.lat (T r) := by
    have ho : IsOpen (B r : Set K) := by
      refine (B r).isOpen_of_mem_nhds ((IsValuativeTopology.hasBasis_nhds_zero' K).mem_iff.mpr
        ⟨1,one_ne_zero,fun y hy => ?_⟩)
      exact (show v y < 1 from hy).le.trans le_sup_left
    have hk : IsCompact (B r : Set K) :=
      IsNonarchimedeanLocalField.isCompact_closedBall K (1 ⊔ r)
    unfold Osc61.lat T
    rw [AddSubgroup.coe_pi]
    exact ⟨isCompact_univ_pi (fun _ => hk),isOpen_set_pi Set.finite_univ (fun _ _ => ho)⟩
  have hle {r s : ValueGroupWithZero K} (hrs : r ≤ s) : (T r : Set (Vec K n)) ⊆ T s := by
    intro x hx i hi
    exact (show v (x i) ≤ 1 ⊔ r from hx i hi).trans (sup_le_sup_left hrs 1)
  have hcover : S ⊆ ⋃ r, (T r : Set (Vec K n)) := by
    intro x _
    refine Set.mem_iUnion.mpr ⟨Finset.univ.sup (fun i => v (x i)), fun i _ => ?_⟩
    exact (Finset.le_sup (f := fun k => v (x k)) (Finset.mem_univ i)).trans le_sup_right
  obtain ⟨r,hr⟩ := hc.elim_directed_cover (fun r => (T r : Set (Vec K n)))
    (fun r => (hb r).2) hcover (fun r s => ⟨r ⊔ s,hle le_sup_left,hle le_sup_right⟩)
  exact ⟨T r,hb r,hr⟩

theorem ker_cover (j : Fin (n+1)) (D : Set (Mat K n)) (hc : IsCompact D)
    (hd : ∀ H ∈ D,H.det ≠ 0) (C : Set (Fiber K j)) (hc' : IsCompact C) :
    ∃ L : AddSubgroup (Vec K n), Osc61.lat L ∧
      ∀ H ∈ D, ∀ t ∈ C, ∃ v ∈ L, kerPush j H v = t := by
  have hi : IsCompact (Inv.inv '' D) := by
    apply hc.image_of_continuousOn
    intro H hH
    apply ContinuousAt.continuousWithinAt
    apply continuousAt_matrix_inv
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (hd H hH)
  let E : Fiber K j → Vec K n := fun t i => if hi : j.val ≤ i.val then t ⟨i,hi⟩ else 0
  have he : Continuous E := by
    apply continuous_pi
    intro i
    by_cases h : j.val ≤ i.val
    · simpa only [E,dite_eq_left h] using continuous_apply (A := fun _ : Tail j => K) ⟨i,h⟩
    · simp only [E,dite_eq_right h]
      exact continuous_const
  let G := fun p : Mat K n × Fiber K j => p.1.mulVec (E p.2)
  have hg : Continuous G := continuous_fst.matrix_mulVec (he.comp continuous_snd)
  obtain ⟨L,hL,hs⟩ := ker_big _ ((hi.prod hc').image hg)
  refine ⟨L,hL,fun H hH t ht => ⟨G (H⁻¹,t),hs ⟨_,⟨⟨H,hH,rfl⟩,ht⟩,rfl⟩,?_⟩⟩
  funext i
  simp only [kerPush,G,Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv H
    (isUnit_iff_ne_zero.mpr (hd H hH)), Matrix.one_mulVec,E,dite_eq_left i.property]

end Jac65.PS
end
end


section
noncomputable section
namespace Jac65.PS
open MeasureTheory Filter
open scoped Classical Topology
variable {K : Type} [Field K] {n N : ℕ}


lemma rt_mul (g h : Mat K n) (f : F K n) : rt (g*h) f = rt g (rt h f) := by
  ext x
  simp [rt,mul_assoc]

variable [TopologicalSpace K] [IsTopologicalRing K] {r : K → ℝ}
  {χ χ' : Fin (n+1) → K → ℂ} {A : Submodule ℂ (F K (n+1))}

lemma rt_mem {ψ : Fin N → K → ℂ} (g : Mat K N) (hg : g.det ≠ 0)
    {f : F K N} (hf : f ∈ space r ψ) : rt g f ∈ space r ψ :=
  ind_right r ψ 1 N g hg f hf

lemma udiff_le (r : K → ℝ) (χ : Fin (n+1) → K → ℂ) : udiff r χ ≤ space r χ := by
  apply Submodule.span_le.mpr
  rintro _ ⟨v,f,hf,rfl⟩
  exact Submodule.sub_mem _ (rt_mem _ (by rw [unip_det]; exact one_ne_zero) hf) hf

lemma tdiff_le (r : K → ℝ) (χ : Fin (n+1) → K → ℂ) (η : K → ℂ) :
    tdiff r χ η ≤ space r χ := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a,ha,f,hf,rfl⟩
  exact Submodule.sub_mem _ (rt_mem _ (by rwa [tor_det]) hf) (Submodule.smul_mem _ _ hf)

def torInv (A : Submodule ℂ (F K (n+1))) :=
  ∀ a : K, a ≠ 0 → ∀ f ∈ A, rt (tor n a) f ∈ A

lemma inv_sup (hA : Rinv A) (r : K → ℝ) (χ : Fin (n+1) → K → ℂ) :
    torInv (A ⊔ udiff r χ) := by
  intro a ha f hf
  have ht : (tor n a).det ≠ 0 := by rwa [tor_det]
  suffices A ⊔ udiff r χ ≤ (A ⊔ udiff r χ).comap (rt (tor n a)) from this hf
  apply sup_le
  · intro g hg
    exact (le_sup_left : A ≤ A ⊔ udiff r χ) (hA _ ht g hg)
  apply Submodule.span_le.mpr
  rintro _ ⟨v,g,hg,rfl⟩
  change rt (tor n a) (rt (unip v) g - g) ∈ A ⊔ udiff r χ
  rw [map_sub,←rt_mul,tor_unip a ha,rt_mul]
  exact (le_sup_right : udiff r χ ≤ A ⊔ udiff r χ)
    (Submodule.subset_span ⟨a⁻¹ • v,rt (tor n a) g,rt_mem _ ht hg,rfl⟩)

lemma remove_tdiff [MeasurableSpace K] {μ : Measure K} (HL : Layers μ r χ)
    (hA : Rinv A) (h : ∀ j, space r χ ≤ A ⊔ udiff r χ ⊔ tdiff r χ (χ j)) :
    space r χ ≤ A ⊔ udiff r χ := by
  suffices ∀ (m : ℕ), m ≤ n+1 → ∀ B : Submodule ℂ (F K (n+1)), torInv B →
      A ⊔ udiff r χ ≤ B → stage r χ m ≤ B → space r χ ≤ B by
    exact this 0 (Nat.zero_le _) _ (inv_sup hA r χ) le_rfl (by rw [HL.zero]; exact bot_le)
  intro m hm
  induction hm using Nat.decreasingInduction with
  | self =>
    intro B _ _ hs
    rwa [stage_top] at hs
  | of_succ m hm ih =>
    intro B hb hu hs
    let j : Fin (n+1) := ⟨m,hm⟩
    let L (a : K) := rt (tor n a) - wt r n (χ j) a • LinearMap.id
    let C := ⨅ (a : K) (_ : a ≠ 0), B.comap (L a)
    have hc (f : F K (n+1)) : f ∈ C ↔ ∀ a, a ≠ 0 → rt (tor n a) f - wt r n (χ j) a • f ∈ B := by
      simp [C,Submodule.mem_iInf,L]
    have hi : torInv C := by
      intro a ha f hf
      apply (hc _).mpr
      intro b hbb
      have hh := hb a ha _ ((hc f).mp hf b hbb)
      rwa [map_sub,map_smul,← rt_mul,tor_mul,mul_comm a,←tor_mul,rt_mul] at hh
    have hu' : B ≤ C := fun f hf => (hc _).mpr fun a ha =>
      B.sub_mem (hb a ha _ hf) (B.smul_mem _ hf)
    have hs' : stage r χ (m+1) ≤ C := fun f hf => (hc _).mpr fun a ha =>
      (sup_le hs (le_sup_right.trans hu)) (HL.move j f hf a ha)
    have hsc := ih C hi (hu.trans hu') hs'
    refine (h j).trans (sup_le hu ?_)
    apply Submodule.span_le.mpr
    rintro _ ⟨a,ha,f,hf,rfl⟩
    exact (hc f).mp (hsc hf) _ ha

lemma swap_pull (hA : A ≠ ⊥) (ha : A ≤ space r χ) (hi : Rinv A)
    (hs : Swap r χ χ') (η : K → ℂ)
    (hh : ∀ B : Submodule ℂ (F K (n+1)), B ≠ ⊥ → B ≤ space r χ' → Rinv B →
      space r χ' ≤ B ⊔ udiff r χ' ⊔ tdiff r χ' η) :
    space r χ ≤ A ⊔ udiff r χ ⊔ tdiff r χ η := by
  obtain ⟨T,he,hin,ht⟩ := hs
  have hA' : A.map T ≠ ⊥ := by
    intro h
    apply hA
    apply eq_bot_iff.mpr
    intro f hf
    have htf : T f ∈ A.map T := ⟨f,hf,rfl⟩
    rw [h,Submodule.mem_bot] at htf
    rw [Submodule.mem_bot]
    exact (hin (ha hf) (Submodule.zero_mem _) (htf.trans (map_zero T).symm))
  have ht' : Rinv (A.map T) := by
    rintro g hg _ ⟨f,hf,rfl⟩
    exact ⟨rt g f,hi g hg f hf,ht g hg f (ha hf)⟩
  have hu : udiff r χ' ≤ (udiff r χ).map T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v,f,hf,rfl⟩
    rw [←he] at hf
    obtain ⟨g,hg,rfl⟩ := hf
    exact ⟨_,Submodule.subset_span ⟨v,g,hg,rfl⟩,by
      rw [map_sub,ht _ (by rw [unip_det]; exact one_ne_zero) g hg]⟩
  have hz : tdiff r χ' η ≤ (tdiff r χ η).map T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,ha,f,hf,rfl⟩
    rw [←he] at hf
    obtain ⟨g,hg,rfl⟩ := hf
    exact ⟨_,Submodule.subset_span ⟨a,ha,g,hg,rfl⟩,by
      rw [map_sub,map_smul,ht _ (by rwa [tor_det]) g hg]⟩
  have hw : space r χ' ≤ (A ⊔ udiff r χ ⊔ tdiff r χ η).map T := by
    rw [Submodule.map_sup,Submodule.map_sup]
    exact (hh _ hA' (he ▸ Submodule.map_mono ha) ht').trans
      (sup_le_sup (sup_le_sup le_rfl hu) hz)
  have hsub := sup_le (sup_le ha (udiff_le r χ)) (tdiff_le r χ η)
  intro f hf
  have htF : T f ∈ space r χ' := he ▸ (show T f ∈ (space r χ).map T from ⟨f,hf,rfl⟩)
  obtain ⟨g,hg,he'⟩ := hw htF
  exact (hin (hsub hg) hf he') ▸ hg

def TailSwap (r : K → ℝ) (χ : Fin (n+1) → K → ℂ) := ∀ i,
  ∃ χ' : Fin (n+1) → K → ℂ, Chars χ' ∧ irr r χ' ∧ Swap r χ χ' ∧
    (∀ a, a ≠ 0 → χ' (Fin.last n) a = χ i a) ∧
    ∀ j k : Fin (n+1), j ≤ k → (∀ a, a ≠ 0 → χ' j a = χ i a) → ∀ a, a ≠ 0 → χ' k a = χ i a

theorem recover [MeasurableSpace K] (μ : Measure K) (hr : ∀ a, a ≠ 0 → 0 < r a)
    (hA : A ≠ ⊥) (ha : A ≤ space r χ) (hi : Rinv A)
    (hχ : Chars χ) (hs : TailSwap r χ)
    (hl : ∀ ψ : Fin (n+1) → K → ℂ, Chars ψ → Layers μ r ψ)
    (hc : ∀ ψ : Fin (n+1) → K → ℂ, Chars ψ → irr r ψ →
      ∀ B : Submodule ℂ (F K (n+1)), B ≠ ⊥ → B ≤ space r ψ → Rinv B → ClosedSurj μ r ψ B) :
    space r χ ≤ A ⊔ udiff r χ := by
  apply remove_tdiff (hl χ hχ) hi
  intro j
  obtain ⟨ψ,hψ,hrψ,hT,_,hψ'⟩ := hs j
  apply swap_pull hA ha hi hT
  intro B hB hb hbi
  exact tail_full (hl ψ hψ) hr hb (hc ψ hψ hrψ B hB hb hbi) (χ j) hψ'

end Jac65.PS
end
end


section
noncomputable section
namespace Jac65.PS
open MeasureTheory Filter
open scoped Topology
variable {K : Type} [Field K] {n : ℕ}

theorem ker_ind {L : AddSubgroup (Vec K n)} {f g : F K (n+1)}
    (hg : (g,(1:ℂ)) ∈ KerMoves L f)
    (P : F K (n+1) → ℂ → Prop)
    (mem : ∀ v ∈ L,P (rt (unip v) f) 1) (zero : P 0 0)
    (add : ∀ g h a b,P g a → P h b → P (g+h) (a+b))
    (smul : ∀ (c : ℂ) g a,P g a → P (c • g) (c*a)) :
    P g 1 := by
  suffices ∀ p ∈ KerMoves L f,P p.1 p.2 from this _ hg
  intro p hp
  unfold KerMoves at hp
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨v,hv,rfl⟩ := hp
    exact mem _ hv
  | zero => exact zero
  | add p q _ _ h k => exact add _ _ _ _ h k
  | smul c p _ h => exact smul _ _ _ h

theorem ker_span {L : AddSubgroup (Vec K n)} {f g : F K (n+1)}
    (hg : (g,(1:ℂ)) ∈ KerMoves L f) (M : Submodule ℂ (F K (n+1)))
    (hm : ∀ v ∈ L, rt (unip v) f ∈ M) : g ∈ M :=
  ker_ind hg (fun x _ => x ∈ M) hm M.zero_mem
    (fun _ _ _ _ => M.add_mem) (fun c _ _ => M.smul_mem c)

theorem ker_eval {L : AddSubgroup (Vec K n)} {f g : F K (n+1)}
    (hg : (g,(1:ℂ)) ∈ KerMoves L f) (x : Mat K (n+1)) (a : ℂ)
    (ha : ∀ v ∈ L,f (x * unip v) = a) : g x = a := by
  simpa using ker_ind hg (fun y c => y x = c*a) (fun v hv => by
    rw [one_mul]; exact ha v hv) (by simp)
    (fun p q c d hp hq => by simp [hp,hq,add_mul])
    (fun t p c hp => by simp [hp,mul_assoc])

variable [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [SecondCountableTopology K]
  [MeasurableSpace K] [BorelSpace K]
variable (μ : Measure K) [μ.IsAddHaarMeasure] (U : Set K)
  (hu : IsOpen U) (hc : IsCompact U) (hn : U.Nonempty)
  (χ : Fin (n+1) → K → ℂ) (hχ : Chars χ)
include hu hc hn hχ

theorem ker_cell (j : Fin (n+1)) (f : F K (n+1)) (hf : f ∈ space (absK μ U) χ)
    (H : Mat K n) (t : Fiber K j) (v : Vec K n) :
    f (cell j H t * unip v) = f (cell j H (t + kerPush j H v)) := by
  obtain ⟨b,hb,h1,he⟩ := cell_unip j H t v
  rw [he,img_par hf _ hb]
  have hz : imgM (absK μ U) χ (fun i => b i i) = 1 := by
    apply Finset.prod_eq_one
    intro i _
    simp [h1,(hχ i).1,img_one μ U hu hc hn]
  rw [hz,one_mul]
  rfl

theorem ker_stage {m : ℕ} (f : F K (n+1)) (hf : f ∈ stage (absK μ U) χ m) (v : Vec K n) :
    rt (unip v) f ∈ stage (absK μ U) χ m := by
  refine ⟨rt_mem _ (by rw [unip_det]; exact one_ne_zero) hf.1,?_⟩
  intro j hj H hH t
  exact (ker_cell μ U hu hc hn χ hχ j f hf.1 H t v).trans (hf.2 j hj H hH _)

omit hu hc hn hχ [ValuativeRel K] [IsNonarchimedeanLocalField K]
    [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K] in
theorem ker_lc [IsTopologicalRing K] {r : K → ℝ} (j : Fin (n+1))
    {f : F K (n+1)} (hf : f ∈ space r χ) (H : Mat K n) (hH : H.det ≠ 0) :
    IsLocallyConstant (fun t => f (cell j H t)) := by
  have he : Continuous (cell j H) := by
    apply continuous_matrix
    intro i k
    induction i using Fin.succAboveCases j with
    | x => simp only [cell_hit]; exact continuous_const
    | p i =>
      cases k using Fin.lastCases <;> simp only [cell_miss,Fin.snoc_castSucc,Fin.snoc_last]
      · by_cases hi : j.val ≤ i.val
        · simp only [dite_eq_left hi]; exact continuous_apply (A := fun _ : Tail j => K) _
        · simp only [dite_eq_right hi]; exact continuous_const
      · exact continuous_const
  rw [IsLocallyConstant.iff_eventually_eq]
  intro t
  exact (he.tendsto t).eventually ((show induced r χ 1 f from hf).near _
    ((cell_det j H t).mpr hH))

theorem ker_shift (j : Fin (n+1)) (f : F K (n+1)) (hf : f ∈ space (absK μ U) χ)
    (H : Mat K n) (hH : H.det ≠ 0) (hcs : HasCompactSupport (fun t => f (cell j H t)))
    (L : AddSubgroup (Vec K n)) (g : F K (n+1)) (hg : (g,(1:ℂ)) ∈ KerMoves L f) :
    (∫ t, g (cell j H t) ∂Measure.pi (fun _ => μ)) =
      ∫ t, f (cell j H t) ∂Measure.pi (fun _ => μ) := by
  let m : Measure (Fiber K j) := Measure.pi (fun _ => μ)
  have : m.IsAddHaarMeasure := by unfold m; infer_instance
  let F' := fun t => f (cell j H t)
  have hI : Integrable F' m := (ker_lc χ j hf H hH).continuous.integrable_of_hasCompactSupport hcs
  let P := fun (y : F K (n+1)) (a : ℂ) => Integrable (fun t => y (cell j H t)) m ∧
    (∫ t, y (cell j H t) ∂m) = a * (∫ t, F' t ∂m)
  suffices hh : P g 1 by simpa only [one_mul] using hh.2
  refine ker_ind hg P ?_ ?_ ?_ ?_
  · intro v _
    have hv : (fun t => rt (unip v) f (cell j H t)) = fun t => F' (t + kerPush j H v) :=
      funext fun t => ker_cell μ U hu hc hn χ hχ j f hf H t v
    unfold P
    rw [hv,one_mul]
    exact ⟨(measurePreserving_add_right m (kerPush j H v)).integrable_comp_of_integrable hI,
      integral_add_right_eq_self F' _⟩
  · simp [P]
  · intro u v a b hu hv
    refine ⟨hu.1.add hv.1,?_⟩
    simp only [Pi.add_apply,integral_add hu.1 hv.1,hu.2,hv.2,add_mul]
  · intro c u a hu
    refine ⟨hu.1.const_mul c,?_⟩
    simp only [Pi.smul_apply,smul_eq_mul,integral_const_mul,hu.2,mul_assoc]

end Jac65.PS
end
end


section
noncomputable section
namespace Jac65.PS
open MeasureTheory Filter
open scoped Topology

theorem ker_constant_zero {X : Type} [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] (m : Measure X) [m.IsAddHaarMeasure]
    (G : X → ℂ) (hG : Continuous G) (hi : (∫ t, G t ∂m) = 0) (S : Set X)
    (hc : IsCompact S) (hz : ∀ x ∈ S,G x = G 0) (hh : ∀ x ∉ S,G x = 0) :
    ∀ x,G x = 0 := by
  by_cases h : G 0 = 0
  · intro x; by_cases hx : x ∈ S
    · exact (hz x hx).trans h
    · exact hh x hx
  have hne : S ∈ 𝓝 (0:X) := by
    filter_upwards [hG.continuousAt.eventually_ne h] with t ht
    exact by_contra fun hx => ht (hh t hx)
  have hpos : 0 < m.real S :=
    ENNReal.toReal_pos (m.measure_pos_of_mem_nhds hne).ne' hc.measure_lt_top.ne
  have he : G = S.indicator (fun _ => G 0) := by
    funext x
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]; exact hz x hx
    · rw [Set.indicator_of_notMem hx]; exact hh x hx
  rw [he,integral_indicator hc.measurableSet,setIntegral_const,Complex.real_smul] at hi
  exact ((mul_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne') h) hi).elim

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [SecondCountableTopology K]
  [MeasurableSpace K] [BorelSpace K] {n : ℕ}
variable (μ : Measure K) [μ.IsAddHaarMeasure] (U : Set K)
  (hu : IsOpen U) (hc : IsCompact U) (hn : U.Nonempty)
  (χ : Fin (n+1) → K → ℂ) (hχ : Chars χ)
include hu hc hn hχ

theorem ker_vanish (j : Fin (n+1)) (f : F K (n+1)) (hf : f ∈ space (absK μ U) χ)
    (hi : integral μ (absK μ U) j f = 0)
    (H : Mat K n) (hH : H.det ≠ 0) (L : AddSubgroup (Vec K n)) (hl : Osc61.lat L)
    (hb : ∀ t ∉ kerPush j H '' (L : Set _), f (cell j H t) = 0)
    (g : F K (n+1)) (hg : g ∈ space (absK μ U) χ)
    (hfix : ∀ v ∈ L, rt (unip v) g = g) (hm : (g,(1:ℂ)) ∈ KerMoves L f) :
    ∀ t,g (cell j H t) = 0 := by
  let m : Measure (Fiber K j) := Measure.pi (fun _ => μ)
  have : m.IsAddHaarMeasure := by unfold m; infer_instance
  let S := kerPush j H '' (L : Set _)
  have hs : IsCompact S := by
    apply hl.1.image
    apply continuous_pi
    intro i
    exact (continuous_apply i.val).comp (continuous_const.matrix_mulVec continuous_id)
  have hI : (∫ t, g (cell j H t) ∂m) = 0 := by
    have hh := congrFun hi H
    unfold integral at hh
    exact (ker_shift μ U hu hc hn χ hχ j f hf H hH (HasCompactSupport.intro hs hb) L g hm).trans
      ((mul_eq_zero.mp hh).resolve_left (inv_ne_zero (img_ne μ U hu hc hn hH)))
  refine ker_constant_zero m _ (ker_lc χ j hg H hH).continuous hI S hs ?_ ?_
  · rintro _ ⟨v,hv,rfl⟩
    have he := ker_cell μ U hu hc hn χ hχ j g hg H 0 v
    rw [zero_add] at he
    exact he.symm.trans (congrFun (hfix v hv) (cell j H 0))
  · intro t ht
    apply ker_eval hm
    intro v hv
    rw [ker_cell μ U hu hc hn χ hχ j f hf]
    apply hb
    rintro ⟨w,hw,he⟩
    exact ht ⟨w-v,L.sub_mem hw hv,by rw [kerPush_sub,he,add_sub_cancel_right]⟩

theorem layer_ker_strong (j : Fin (n+1)) (f : F K (n+1))
    (hf : f ∈ stage (absK μ U) χ (j.val+1))
    (hb : ∀ D : Set (Mat K n), IsCompact D → ∃ C : Set (Fiber K j), IsCompact C ∧
      ∀ H ∈ D, ∀ t ∉ C, f (cell j H t) = 0)
    (hi : integral μ (absK μ U) j f = 0) :
    ∃ g ∈ stage (absK μ U) χ j.val, ∃ L : AddSubgroup (Vec K n),
      (g,(1:ℂ)) ∈ KerMoves L f := by
  obtain ⟨D,hD,hdet,hcov⟩ := flag_compact K n
  obtain ⟨C,hC,hzero⟩ := hb D hD
  obtain ⟨L,hl,he⟩ := ker_cover j D hD hdet C hC
  obtain ⟨g,hfix,hm⟩ := ker_avg L hl f hf.1.2.1
  have hg : g ∈ stage (absK μ U) χ (j.val+1) :=
    ker_span hm _ (fun v _ => ker_stage μ U hu hc hn χ hχ f hf v)
  have hv (H) (hH : H ∈ D) : ∀ t,g (cell j H t) = 0 := by
    refine ker_vanish μ U hu hc hn χ hχ j f hf.1 hi H (hdet _ hH) L hl ?_ g hg.1 hfix hm
    exact fun t ht => hzero H hH _ (fun h => ht (he H hH t h))
  refine ⟨g,⟨hg.1,?_⟩,L,hm⟩
  intro i hi' H hH t
  rcases eq_or_lt_of_le hi' with hi'|hi'
  · obtain rfl : j = i := Fin.ext hi'
    obtain ⟨p,hp,hD'⟩ := hcov H hH
    obtain ⟨b,hb,_,he⟩ := cell_left j p hp H t
    have hz := hv _ hD' ((imgTail j p).mulVec t)
    unfold imgTail at hz
    rw [he,(show induced (absK μ U) χ 1 g from hg.1).mult _ _ hb] at hz
    exact (mul_eq_zero.mp hz).resolve_left (mult_ne μ U hu hc hn χ hχ (.inl ⟨rfl,rfl⟩) hb)
  · exact hg.2 i hi' H hH t

theorem layer_ker (j : Fin (n+1)) (f : F K (n+1))
    (hf : f ∈ stage (absK μ U) χ (j.val+1))
    (hb : ∀ D : Set (Mat K n), IsCompact D → ∃ C : Set (Fiber K j), IsCompact C ∧
      ∀ H ∈ D, ∀ t ∉ C, f (cell j H t) = 0)
    (hi : integral μ (absK μ U) j f = 0) :
    f ∈ stage (absK μ U) χ j.val ⊔ udiff (absK μ U) χ := by
  obtain ⟨g,hg,L,hm⟩ := layer_ker_strong μ U hu hc hn χ hχ j f hf hb hi
  let M := udiff (absK μ U) χ
  have he : g - (1:ℂ) • f ∈ M := by
    refine ker_ind hm (fun y c => y - c • f ∈ M) ?_ ?_ ?_ ?_
    · intro v _
      rw [one_smul]
      exact Submodule.subset_span ⟨v,f,hf.1,rfl⟩
    · simp
    · intro y z a b hy hz
      rw [add_smul,add_sub_add_comm]
      exact M.add_mem hy hz
    · intro c y a hy
      rw [mul_smul,← smul_sub]
      exact M.smul_mem c hy
  rw [one_smul] at he
  exact Submodule.mem_sup.mpr ⟨g,hg,-(g-f),M.neg_mem he,by simp⟩

end Jac65.PS
end
end


section
noncomputable section
namespace Jac65.PS
open MeasureTheory Filter
open scoped Classical Topology
variable {K : Type} [Field K] {n N : ℕ}

variable [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]
variable (μ : Measure K) [μ.IsAddHaarMeasure] (U : Set K)
  (hu : IsOpen U) (hc : IsCompact U) (hn : U.Nonempty)
  {χ : Fin (n+1) → K → ℂ} (hχ : Chars χ)
  {j k : Fin (n+1)} {f g : F K (n+1)}

lemma slice_sub (h : j.val+1=k.val) (hf : f ∈ stage (absK μ U) χ (k.val+1))
    (hg : g ∈ stage (absK μ U) χ (k.val+1)) (H : Mat K n) (s : K) :
    sliced μ h (f-g) H s = sliced μ h f H s - sliced μ h g H s :=
  integral_sub (slice_int μ U h hf H s) (slice_int μ U h hg H s)

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [SecondCountableTopology K] [BorelSpace K] [μ.IsAddHaarMeasure] in
lemma slice_smul (h : j.val+1=k.val) (c : ℂ) (f : F K (n+1)) (H : Mat K n) (s : K) :
    sliced μ h (c • f) H s = c * sliced μ h f H s := integral_const_mul _ _

include hu hc hn hχ

lemma slice_shift (h : j.val+1=k.val) (hf : f ∈ stage (absK μ U) χ (k.val+1))
    (H : Mat K n) (v : Vec K n) (s : K) :
    sliced μ h (rt (unip v) f) H s = sliced μ h f H (s + kerPush j H v (first h)) := by
  unfold sliced
  have he : (fun t => rt (unip v) f (cell j H (join h s t))) =
      fun t => f (cell j H (join h (s + kerPush j H v (first h)) (t + kerPush j H v ∘ rest h))) := by
    funext t
    exact (ker_cell μ U hu hc hn χ hχ j f hf.1 H _ v).trans
      (congrArg (fun w => f (cell j H w)) (join_add h s t _))
  rw [he]
  exact integral_add_right_eq_self
    (fun t => f (cell j H (join h (s + kerPush j H v (first h)) t))) _

lemma slice_avg (h : j.val+1=k.val) (hf : f ∈ stage (absK μ U) χ (k.val+1))
    (H : Mat K n) (hi : Integrable (sliced μ h f H) μ) {L : AddSubgroup (Vec K n)}
    (hg : (g,(1:ℂ)) ∈ KerMoves L f) :
    (∫ s, sliced μ h g H s ∂μ) = ∫ s, sliced μ h f H s ∂μ := by
  let P := fun (y : F K (n+1)) (a : ℂ) =>
    y ∈ stage (absK μ U) χ (k.val+1) ∧ Integrable (sliced μ h y H) μ ∧
    (∫ s, sliced μ h y H s ∂μ) = a * (∫ s, sliced μ h f H s ∂μ)
  suffices hh : P g 1 by simpa only [one_mul] using hh.2.2
  refine ker_ind hg P ?_ ?_ ?_ ?_
  · intro v _
    refine ⟨ker_stage μ U hu hc hn χ hχ f hf v,?_⟩
    rw [funext (slice_shift μ U hu hc hn hχ h hf H v),one_mul]
    exact ⟨(measurePreserving_add_right μ (kerPush j H v (first h))).integrable_comp_of_integrable hi,
      integral_add_right_eq_self _ _⟩
  · have hz : sliced μ h (0 : F K (n+1)) H = 0 := by funext s; simp [sliced]
    simp [P,hz]
  · intro u v a b hu hv
    have he : sliced μ h (u+v) H = fun s => sliced μ h u H s + sliced μ h v H s :=
      funext fun s => integral_add (slice_int μ U h hu.1 H s) (slice_int μ U h hv.1 H s)
    refine ⟨Submodule.add_mem _ hu.1 hv.1,?_⟩
    rw [he,integral_add hu.2.1 hv.2.1,hu.2.2,hv.2.2,add_mul]
    exact ⟨hu.2.1.add hv.2.1,rfl⟩
  · intro c u a hu
    refine ⟨Submodule.smul_mem _ _ hu.1,?_⟩
    rw [funext (slice_smul μ h c u H),integral_const_mul,hu.2.2,mul_assoc]
    exact ⟨hu.2.1.const_mul _,rfl⟩

omit hu hc hn hχ [ValuativeRel K] [IsNonarchimedeanLocalField K]
    [SecondCountableTopology K] [BorelSpace K] [MeasurableSpace K] in
lemma tor_cell {r : K → ℝ} (hf : f ∈ space r χ) (j : Fin (n+1))
    (a : K) (ha : a ≠ 0) (H : Mat K n) (t : Fiber K j) :
    rt (tor n a) f (cell j H t) =
      imgM r χ (fun i => if i = j then a else 1) * f (cell j H (a • t)) := by
  let d := fun i => if i = j then a else 1
  have hd : IsPar 1 (Matrix.diagonal d) := by
    constructor
    · rw [Matrix.det_diagonal]
      apply Finset.prod_ne_zero_iff.mpr
      intro i _
      by_cases hi : i = j <;> simp [d,hi,ha]
    · intro i k hk
      exact Matrix.diagonal_apply_ne _ (by intro h; subst i; omega)
  change f (cell j H t * tor n a) = _
  rw [cell_tor,img_par hf _ hd]
  simp only [Matrix.diagonal_apply_eq,d]

omit hu hc hn hχ [ValuativeRel K] [IsNonarchimedeanLocalField K]
    [SecondCountableTopology K] [BorelSpace K] [MeasurableSpace K] in
lemma tor_stage [IsTopologicalRing K] {r : K → ℝ} {m : ℕ} (hf : f ∈ stage r χ m)
    (a : K) (ha : a ≠ 0) : rt (tor n a) f ∈ stage r χ m := by
  refine ⟨rt_mem _ (by rwa [tor_det]) hf.1,?_⟩
  intro j hj H hH t
  rw [tor_cell hf.1 j a ha,hf.2 j hj H hH _,mul_zero]

lemma slice_scale (h : j.val+1=k.val) (hf : f ∈ stage (absK μ U) χ (k.val+1))
    (H : Mat K n) (a : K) (ha : a ≠ 0) (s : K) :
    sliced μ h (rt (tor n a) f) H s =
      wt (absK μ U) n (χ j) a * ((absK μ U a : ℂ) * sliced μ h f H (a*s)) := by
  simp only [sliced,tor_cell hf.1 j a ha,join_smul]
  rw [integral_const_mul,img_smul μ U hu hc hn (fun t => f (cell j H (join h (a*s) t))) a ha,
    ← img_tor μ U hu hc hn χ hχ j a ha,img_sq μ U hu hc hn ha]
  have hcard : Fintype.card (Tail j) = Fintype.card (Tail k) + 1 := by
    rw [img_card,img_card]; omega
  have hn' := img_ne μ U hu hc hn ha
  rw [hcard]
  exact (show ∀ (u v z : ℂ) (m : ℕ), z ≠ 0 → u*((z^m)⁻¹^2 * v) =
      u * (z^(m+1))⁻¹^2 * (z^2*v) by
    intro u v z m hz
    rw [pow_succ z m,mul_inv,mul_pow,inv_pow z 2,mul_assoc,mul_assoc,
      inv_mul_cancel_left₀ (pow_ne_zero 2 hz)]) _ _ _ _ hn'

end Jac65.PS
end
end


section
noncomputable section
namespace Jac65.PS
open MeasureTheory Filter Topology ValuativeRel

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [SecondCountableTopology K]
    [MeasurableSpace K] [BorelSpace K]

variable (μ : Measure K) [μ.IsAddHaarMeasure] (U : Set K)
    (hu : IsOpen U) (hc : IsCompact U) (hn : U.Nonempty)

private def resFun (x : K) : ℝ :=
  if valuation K x ≤ 1 then 0 else (absK μ U x)⁻¹

include hu hc hn

private theorem residue_val {x y : K} (hx : x ≠ 0) (hy : valuation K y = valuation K x) :
    absK μ U y = absK μ U x := by
  let S := {r : K | valuation K r ≤ 1}
  have hs : IsOpen S := (valuation K).isOpen_integer
  have hs' : IsCompact S := IsNonarchimedeanLocalField.isCompact_closedBall K _
  have hS : S.Nonempty := ⟨0,by simp [S]⟩
  have him (t : K) (ht : t ≠ 0) :
      (fun b => t*b) '' S = {r : K | valuation K r ≤ valuation K t} := by
    ext r
    constructor
    · rintro ⟨b,hb,rfl⟩
      change valuation K (t*b) ≤ valuation K t
      rw [map_mul]
      exact mul_le_of_le_one_right zero_le hb
    · intro hr
      refine ⟨r/t,?_,mul_div_cancel₀ _ ht⟩
      change valuation K (r/t) ≤ 1
      rw [map_div₀,div_le_one₀ (by simp [zero_lt_iff,ht])]
      exact hr
  have he (t : K) (ht : t ≠ 0) : absK μ U t = absK μ S t :=
    (Osc61.absK_eq μ U hu hc hn ht).trans (Osc61.absK_eq μ S hs hs' hS ht).symm
  have hy' : y ≠ 0 := by intro hy0; apply hx; simpa [hy0] using hy.symm
  rw [he y hy',he x hx]
  unfold absK
  rw [him y hy',him x hx,hy]

private theorem residue_cont : Continuous (resFun μ U) := by
  rw [continuous_iff_continuousAt]
  intro x
  apply tendsto_const_nhds.congr'
  by_cases hx : valuation K x ≤ 1
  · have hopen : IsOpen {r : K | valuation K r ≤ 1} := (valuation K).isOpen_integer
    filter_upwards [hopen.mem_nhds hx] with y hy
    change valuation K y ≤ 1 at hy
    simp [resFun,hx,hy]
  · have hx' : x ≠ 0 := by intro h; simp [h] at hx
    have hopen := (valuation K).isOpen_sphere (r := (valuation K).restrict x)
      (by simp [hx'])
    filter_upwards [hopen.mem_nhds (show x ∈ _ from rfl)] with y hy
    change (valuation K).restrict y = (valuation K).restrict x at hy
    have he : valuation K y = valuation K x :=
      le_antisymm ((valuation K).restrict_le_iff.mp hy.le) ((valuation K).restrict_le_iff.mp hy.ge)
    simp [resFun,he,residue_val μ U hu hc hn hx' he]




private theorem residue_shell {a : K} (ha : a ≠ 0) (hgt : 1 < valuation K a) :
    let D := fun s => absK μ U a * resFun μ U (a*s) - resFun μ U s
    Continuous D ∧ HasCompactSupport D ∧ 0 < ∫ s, D s ∂μ := by
  intro D
  have hcont := residue_cont μ U hu hc hn
  have hD : Continuous D :=
    (continuous_const.mul (hcont.comp (continuous_const.mul continuous_id))).sub hcont
  have ha' : 0 < absK μ U a := Osc61.absK_pos μ U hu hc hn ha
  have hzero (s : K) (hs : 1 < valuation K s) : D s = 0 := by
    have hs' : s ≠ 0 := by intro h; simp [h] at hs
    have has : 1 < valuation K (a*s) := by rw [map_mul]; exact hgt.trans_le (le_mul_of_one_le_right zero_le hs.le)
    have hm : absK μ U (a*s) = absK μ U a * absK μ U s :=
      Osc61.absK_mul μ U hu hc hn ha hs'
    simp only [D,resFun,ite_eq_right (not_le.mpr hs),ite_eq_right (not_le.mpr has),hm,
      mul_inv,← mul_assoc,mul_inv_cancel₀ ha'.ne',one_mul,sub_self]
  have hcomp : HasCompactSupport D := by
    rw [hasCompactSupport_iff_eventuallyEq,coclosedCompact_eq_cocompact]
    filter_upwards [(IsNonarchimedeanLocalField.isCompact_closedBall K 1).compl_mem_cocompact]
      with s hs
    exact hzero s (lt_of_not_ge hs)
  have hpos : 0 ≤ D := by
    intro s
    change 0 ≤ D s
    rcases le_or_gt (valuation K s) 1 with hs|hs
    · have hnonneg : 0 ≤ resFun μ U (a*s) := by
        unfold resFun
        split
        · exact le_rfl
        next h =>
          have hn' : a*s ≠ 0 := by intro he; simp [he] at h
          exact inv_nonneg.mpr (show 0 < absK μ U (a*s) from
            Osc61.absK_pos μ U hu hc hn hn').le
      unfold D
      rw [show resFun μ U s = 0 by simp [resFun,hs],sub_zero]
      exact mul_nonneg ha'.le hnonneg
    · exact (hzero s hs).ge
  have hne : D 1 ≠ 0 := by
    simp [D,resFun,not_le.mpr hgt,ha'.ne']
  exact ⟨hD,hcomp,hD.integral_pos_of_hasCompactSupport_nonneg_ne_zero hcomp hpos hne⟩




theorem residue : ∃ a : K, a ≠ 0 ∧ ∃ c : ℂ, c ≠ 0 ∧ ∀ (f : K → ℂ) (d : ℂ),
    IsLocallyConstant f → (∀ᶠ s in cocompact K, f s = d * (absK μ U s : ℂ)⁻¹) →
    HasCompactSupport (fun s => (absK μ U a : ℂ) * f (a*s) - f s) ∧
    (∫ s, (absK μ U a : ℂ) * f (a*s) - f s ∂μ) = c*d := by
  obtain ⟨a,ha⟩ := Valuation.IsNontrivial.exists_one_lt (v := valuation K)
  have ha' : a ≠ 0 := by intro he; simp [he] at ha
  have hane : (absK μ U a : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Osc61.absK_pos μ U hu hc hn ha').ne'
  let D (s : K) := absK μ U a * resFun μ U (a*s) - resFun μ U s
  obtain ⟨hD,hcomp,hpos⟩ := residue_shell μ U hu hc hn ha' ha
  refine ⟨a,ha',↑(∫ s, D s ∂μ),Complex.ofReal_ne_zero.mpr hpos.ne',?_⟩
  intro f d hf he
  let g (s : K) := f s - d * (resFun μ U s : ℂ)
  have hg : Continuous g := hf.continuous.sub (continuous_const.mul
    (Complex.continuous_ofReal.comp (residue_cont μ U hu hc hn)))
  have hgc : HasCompactSupport g := by
    rw [hasCompactSupport_iff_eventuallyEq,coclosedCompact_eq_cocompact]
    filter_upwards [he,(IsNonarchimedeanLocalField.isCompact_closedBall K 1).compl_mem_cocompact]
      with s hs h
    change ¬ valuation K s ≤ 1 at h
    change g s = 0
    simp [g,resFun,h,hs]
  have hgc' : HasCompactSupport (fun s => g (a*s)) := by
    rw [hasCompactSupport_iff_eventuallyEq,coclosedCompact_eq_cocompact] at hgc ⊢
    exact hgc.comp_tendsto (tail_mul ha')
  have hi := hg.integrable_of_hasCompactSupport hgc (μ := μ)
  have hi' : Integrable (fun s => g (a*s)) μ :=
    (hg.comp (continuous_const.mul continuous_id)).integrable_of_hasCompactSupport hgc'
  let E (s : K) := (D s : ℂ) * d
  have hEc : HasCompactSupport E := by
    rw [hasCompactSupport_iff_eventuallyEq,coclosedCompact_eq_cocompact] at hcomp ⊢
    filter_upwards [hcomp] with s hs
    change D s = 0 at hs
    change E s = 0
    simp [E,hs]
  have hEi : Integrable E μ :=
    ((Complex.continuous_ofReal.comp hD).mul continuous_const).integrable_of_hasCompactSupport hEc
  have eq : (fun s => (absK μ U a : ℂ) * f (a*s) - f s) =
      (fun s => (absK μ U a : ℂ) * g (a*s) - g s + E s) := by
    funext s
    simp only [g,E,D,Complex.ofReal_sub,Complex.ofReal_mul]
    ring
  rw [eq]
  constructor
  · exact ((hgc'.mul_left (f := fun _ => (absK μ U a : ℂ))).sub hgc).add hEc
  · have hsub : Integrable (fun s => (absK μ U a : ℂ) * g (a*s) - g s) μ :=
      (hi'.const_mul (absK μ U a : ℂ)).sub hi
    rw [integral_add hsub hEi,integral_sub (hi'.const_mul (absK μ U a : ℂ)) hi,
      integral_const_mul,haar_scale μ U hu hc hn ha',← mul_assoc,mul_inv_cancel₀ hane,
      one_mul,sub_self,zero_add]
    unfold E
    rw [integral_mul_const,integral_complex_ofReal]

end Jac65.PS
end
end


section
noncomputable section
namespace Jac65.PS
open MeasureTheory Filter
open scoped Classical Topology
variable {K : Type} [Field K] {n N : ℕ}

variable [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]
variable (μ : Measure K) [μ.IsAddHaarMeasure] (U : Set K)
  (hu : IsOpen U) (hc : IsCompact U) (hn : U.Nonempty)
  {χ : Fin (n+1) → K → ℂ} (hχ : Chars χ)
  {j k : Fin (n+1)} {f g : F K (n+1)}

omit [SecondCountableTopology K] [BorelSpace K] [μ.IsAddHaarMeasure] in
lemma layer_box (hf : f ∈ stage (absK μ U) χ (j.val+1))
    (D : Set (Mat K n)) (hc : IsCompact D) :
    ∃ C : Set (Fiber K j), IsCompact C ∧ ∀ H ∈ D, ∀ t ∉ C, f (cell j H t) = 0 := by
  obtain ⟨C,hc,hh⟩ := uniform_vanish orbit hf _ hc
  refine ⟨_,isCompact_univ_pi (fun _ : Tail j => hc),?_⟩
  intro H hH t ht
  simp only [Set.mem_pi,Set.mem_univ,true_implies] at ht
  push Not at ht
  obtain ⟨i,hi⟩ := ht
  exact hh H hH j t i (Nat.succ_le_succ i.property) hi

lemma layer_int (hf : f ∈ stage (absK μ U) χ (j.val+1)) (H : Mat K n) :
    Integrable (fun t => f (cell j H t)) (Measure.pi (fun _ => μ)) :=
  (cell_lc hf.1 j H).continuous.integrable_of_hasCompactSupport (layer_support orbit j hf H)

lemma integral_sub_eq (hf : f ∈ stage (absK μ U) χ (j.val+1))
    (hg : g ∈ stage (absK μ U) χ (j.val+1)) :
    integral μ (absK μ U) j (f-g) = integral μ (absK μ U) j f - integral μ (absK μ U) j g := by
  funext H
  simp only [integral,Pi.sub_apply,integral_sub (layer_int μ U hf H) (layer_int μ U hg H),mul_sub]

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [SecondCountableTopology K] [BorelSpace K] [μ.IsAddHaarMeasure] in
lemma integral_smul_eq (r : K → ℝ) (j : Fin (n+1)) (c : ℂ) (f : F K (n+1)) :
    integral μ r j (c • f) = c • integral μ r j f := by
  funext H
  simp only [integral,Pi.smul_apply,smul_eq_mul,integral_const_mul,mul_left_comm c]

omit [ValuativeRel K] [IsNonarchimedeanLocalField K] [SecondCountableTopology K]
  [BorelSpace K] [μ.IsAddHaarMeasure] in
lemma ker_moves_sup (hf : f ∈ space (absK μ U) χ) (η : K → ℂ)
    (hd : f ∈ tdiff (absK μ U) χ η) {L : AddSubgroup (Vec K n)}
    (hg : (g,(1:ℂ)) ∈ KerMoves L f) : g ∈ udiff (absK μ U) χ ⊔ tdiff (absK μ U) χ η := by
  apply ker_span hg
  intro v _
  exact Submodule.mem_sup.mpr
    ⟨_,Submodule.subset_span ⟨v,f,hf,rfl⟩,f,hd,sub_add_cancel _ _⟩

include hu hc hn hχ

lemma layer_dif (hf : f ∈ stage (absK μ U) χ (j.val+1)) (a : K) (ha : a ≠ 0) :
    let w := rt (tor n a) f - wt (absK μ U) n (χ j) a • f
    w ∈ stage (absK μ U) χ (j.val+1) ∧ integral μ (absK μ U) j w = 0 := by
  intro w
  have h1 := tor_stage hf a ha
  have h2 := Submodule.smul_mem _ (wt (absK μ U) n (χ j) a) hf
  refine ⟨Submodule.sub_mem _ h1 h2,?_⟩
  unfold w
  rw [integral_sub_eq μ U h1 h2,integral_smul_eq,layer_scale μ U hu hc hn χ hχ j f hf
    (layer_support orbit j hf) a ha,sub_self]

lemma layer_next (h : j.val+1=k.val) (he : ∀ a, a ≠ 0 → χ j a = χ k a) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ (f : F K (n+1)), f ∈ stage (absK μ U) χ (k.val+1) →
      ∃ g ∈ stage (absK μ U) χ (j.val+1),
        g ∈ udiff (absK μ U) χ ⊔ tdiff (absK μ U) χ (χ j) ∧
        integral μ (absK μ U) j g = c • integral μ (absK μ U) k f := by
  obtain ⟨a,ha,c,hc',hr⟩ := residue μ U hu hc hn
  let wj := wt (absK μ U) n (χ j) a
  have hwj : wj ≠ 0 := mul_ne_zero ((hχ j).2.1 _ ha)
    (zpow_ne_zero _ (img_ne μ U hu hc hn ha))
  refine ⟨wj * c * χ j (-1),mul_ne_zero (mul_ne_zero hwj hc')
    ((hχ j).2.1 _ (neg_ne_zero.mpr one_ne_zero)),?_⟩
  intro f hf
  let w := rt (tor n a) f - wj • f
  have hw : w ∈ stage (absK μ U) χ (k.val+1) ∧ integral μ (absK μ U) k w = 0 := by
    unfold w wj wt
    rw [he a ha]
    exact layer_dif μ U hu hc hn hχ hf a ha
  obtain ⟨g,hg,L,hm⟩ := layer_ker_strong μ U hu hc hn χ hχ k w hw.1
    (layer_box μ U hw.1) hw.2
  rw [← h] at hg
  refine ⟨g,hg,ker_moves_sup μ U hw.1.1 (χ j)
    (Submodule.subset_span ⟨a,ha,f,hf.1,rfl⟩) hm,?_⟩
  funext H
  by_cases hd : H.det ≠ 0
  · have hl := slice_lc μ U h hf H
    obtain ⟨hs,hr'⟩ := hr _ _ hl (slice_tail μ U hu hc hn hχ h he hf H hd)
    have hx : sliced μ h w H = fun s =>
        wj * ((absK μ U a : ℂ) * sliced μ h f H (a*s) - sliced μ h f H s) := by
      funext s
      unfold w
      rw [slice_sub μ U h (tor_stage hf a ha) (Submodule.smul_mem _ _ hf),
        slice_scale μ U hu hc hn hχ h hf H a ha,slice_smul,mul_sub]
    have hi : Integrable (sliced μ h w H) μ := by
      rw [hx]
      exact (Continuous.integrable_of_hasCompactSupport
        ((continuous_const.mul (hl.continuous.comp (continuous_const.mul continuous_id))).sub
          hl.continuous) hs).const_mul _
    rw [integral_sliced μ _ h _ H (layer_int μ U hg H),slice_avg μ U hu hc hn hχ h hw.1 H hi hm,
      hx,integral_const_mul,hr',Pi.smul_apply,smul_eq_mul,integral]
    ring
  have hz (l : Fin (n+1)) (y : F K (n+1)) (hy : y ∈ space (absK μ U) χ) :
      integral μ (absK μ U) l y H = 0 := by
    have hz (t) := hy.1 _ (not_ne_iff.mp (fun hn => hd ((cell_det l H t).mp hn)))
    simp [integral,hz]
  rw [hz _ _ hg.1,Pi.smul_apply,hz _ _ hf.1,smul_zero]

theorem build_layers : Layers μ (absK μ U) χ where
  zero := by
    apply eq_bot_iff.mpr
    intro f hf
    rw [Submodule.mem_bot]
    funext g
    by_cases hg : g.det = 0
    · exact hf.1.1 g hg
    obtain ⟨j,H,t,b,hH,hb,rfl,-⟩ := orbit g hg
    rw [(show induced (absK μ U) χ 1 f from hf.1).mult _ _ hb,hf.2 j (Nat.zero_le _) H hH t]
    exact mul_zero _
  move := by
    intro j f hf a ha
    obtain ⟨hw,hd⟩ := layer_dif μ U hu hc hn hχ hf a ha
    exact layer_ker μ U hu hc hn χ hχ j _ hw (layer_box μ U hw) hd
  ker := by
    intro j f g hf hg he
    have hw := Submodule.sub_mem _ hf hg
    apply layer_ker μ U hu hc hn χ hχ j _ hw (layer_box μ U hw)
    rw [integral_sub_eq μ U hf hg,he,sub_self]
  im := fun j f hf => layer_im μ U hu hc hn χ hχ j f hf (layer_support orbit j hf)
  next := fun _ _ => layer_next μ U hu hc hn hχ


end Jac65.PS
end
end


section
noncomputable section
namespace Jac65.PS
open scoped Classical
variable {K : Type} [Field K] [TopologicalSpace K] {N n : ℕ}

lemma Swap.refl (r : K → ℝ) (χ : Fin N → K → ℂ) : Swap r χ χ :=
  ⟨LinearMap.id,Submodule.map_id _,fun _ _ _ _ e => e,fun _ _ _ _ => rfl⟩

lemma Swap.trans {r : K → ℝ} {χ χ' χ'' : Fin N → K → ℂ}
    (h : Swap r χ χ') (h' : Swap r χ' χ'') : Swap r χ χ'' := by
  obtain ⟨T,e,hT,hg⟩ := h
  obtain ⟨U,d,hU,hu⟩ := h'
  have mem {f} (hf : f ∈ space r χ) : T f ∈ space r χ' :=
    e ▸ Submodule.mem_map_of_mem hf
  refine ⟨U.comp T,?_,fun _ hf _ hf' h => hT hf hf' (hU (mem hf) (mem hf') h),?_⟩
  · rw [Submodule.map_comp,e,d]
  · intro g hdet f hf
    rw [LinearMap.comp_apply,hg g hdet f hf,hu g hdet _ (mem hf),LinearMap.comp_apply]

theorem to_tail (r : K → ℝ) (hs : Swaps r (n+1))
    (χ : Fin (n+1) → K → ℂ) (hχ : Chars χ) (hirr : irr r χ) (i : Fin (n+1)) :
    ∃ χ' : Fin (n+1) → K → ℂ, Chars χ' ∧ irr r χ' ∧ Swap r χ χ' ∧
      (∀ a, a ≠ 0 → χ' (Fin.last n) a = χ i a) ∧
      ∀ j k : Fin (n+1), j ≤ k → (∀ a, a ≠ 0 → χ' j a = χ i a) →
        ∀ a, a ≠ 0 → χ' k a = χ i a := by
  let S := Finset.univ.filter fun σ : Equiv.Perm (Fin (n+1)) => Swap r χ (χ ∘ σ)
  have hne : S.Nonempty := ⟨Equiv.refl _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Swap.refl _ _⟩⟩
  let ok := fun j : Fin (n+1) => ∀ a, a ≠ 0 → χ j a = χ i a
  let wt₁ := fun (σ : Equiv.Perm (Fin (n+1))) (j : Fin (n+1)) => if ok (σ j) then j.val else 0
  obtain ⟨σ,hσ,hmax⟩ := Finset.exists_max_image S (fun σ => ∑ j, wt₁ σ j) hne
  have he := (Finset.mem_filter.mp hσ).2
  have hc : Chars (χ ∘ σ) := fun j => hχ (σ j)
  have hi : irr r (χ ∘ σ) := fun j k => hirr (σ j) (σ k)
  have step (j k : Fin (n+1)) (hjk : j.val + 1 = k.val) (ho : ok (σ j)) : ok (σ k) := by
    by_contra hn
    rcases hs _ hc hi j k hjk with heq|hsw
    · exact hn fun a ha => (heq a ha).symm.trans (ho a ha)
    let τ := (Equiv.swap j k).trans σ
    have ht : τ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.trans hsw⟩
    have hm := hmax τ ht
    have hkj : k ≠ j := by omega
    have hk : k ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hkj,Finset.mem_univ _⟩
    have hh : ∑ l ∈ (Finset.univ.erase j).erase k, wt₁ τ l =
        ∑ l ∈ (Finset.univ.erase j).erase k, wt₁ σ l := by
      refine Finset.sum_congr rfl fun l hl => ?_
      have h1 := Finset.ne_of_mem_erase hl
      have h2 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl)
      simp only [wt₁,τ,Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne h2 h1]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j),← Finset.sum_erase_add _ _ hk,
        ← Finset.sum_erase_add _ (wt₁ σ) (Finset.mem_univ j),← Finset.sum_erase_add _ (wt₁ σ) hk,hh] at hm
    simp only [wt₁,τ,Equiv.trans_apply,Equiv.swap_apply_left,Equiv.swap_apply_right,ho,hn,
      ite_true,ite_false] at hm
    omega
  have up (j k : Fin (n+1)) (hle : j ≤ k) (ho : ok (σ j)) : ok (σ k) := by
    induction k using Fin.induction with
    | zero =>
      have : j = 0 := le_antisymm hle (Fin.zero_le _)
      exact this ▸ ho
    | succ k ih =>
      by_cases h : j = k.succ
      · exact h ▸ ho
      · exact step k.castSucc k.succ rfl (ih (by change j.val ≤ k.val; have hlt : j.val < k.val+1 := lt_of_le_of_ne hle (fun e => h (Fin.ext e)); omega))
  refine ⟨χ ∘ σ,hc,hi,he,?_,up⟩
  apply up (σ.symm i) _ (Fin.le_last _)
  rw [Equiv.apply_symm_apply]
  exact fun _ _ => rfl
end Jac65.PS
end
end


section
noncomputable section
namespace Jac65.PS
open MeasureTheory Filter
open scoped Classical Topology
variable {K : Type} [Field K] [TopologicalSpace K] {n : ℕ}

theorem simple_zero (r : K → ℝ) (χ : Fin 0 → K → ℂ) : Simple r χ := by
  intro A hA _ _ g _
  obtain ⟨f,hf,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hA
  have hn' : f 1 ≠ 0 := by
    intro h
    apply hn
    funext x
    rw [Subsingleton.elim x 1]
    exact h
  have he : (g 1 / f 1) • f = g := by
    funext x
    rw [Subsingleton.elim x 1,Pi.smul_apply,smul_eq_mul,div_mul_cancel₀ _ hn']
  exact he ▸ A.smul_mem (g 1 / f 1) hf

variable [ValuativeRel K] [IsNonarchimedeanLocalField K] [SecondCountableTopology K]
    [MeasurableSpace K] [BorelSpace K]

omit [TopologicalSpace K] [ValuativeRel K] [IsNonarchimedeanLocalField K]
    [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K] in
private theorem last_cell_one : cell (Fin.last n) (1 : Mat K n) 0 = 1 := by
  ext i k
  induction i using Fin.succAboveCases (Fin.last n) with
  | x => cases k using Fin.lastCases <;> simp [cell_hit,ne_of_gt (Fin.castSucc_lt_last _)]
  | p i => rw [cell_miss]; cases k using Fin.lastCases <;> simp [Matrix.one_apply]

omit [TopologicalSpace K] [ValuativeRel K] [IsNonarchimedeanLocalField K]
    [SecondCountableTopology K] [BorelSpace K] in
theorem integral_last (μ : Measure K) (r : K → ℝ) (f : F K (n+1)) (H : Mat K n) :
    integral μ r (Fin.last n) f H = (sqR r H.det)⁻¹ * f (lift 1 H) := by
  have : IsEmpty (Tail (Fin.last n)) :=
    ⟨fun i => (not_lt.mpr (show n ≤ i.val.val from i.property)) i.val.isLt⟩
  have he : cell (Fin.last n) H 0 = lift 1 H := by
    simpa only [last_cell_one,Matrix.one_mul] using cell_right (Fin.last n) 1 H 0
  rw [integral,Measure.pi_of_empty _ 0,integral_dirac,he]
  rfl

theorem closed_surj (μ : Measure K) [μ.IsAddHaarMeasure] (U : Set K) (hu : IsOpen U)
    (hc : IsCompact U) (hn : U.Nonempty) (χ : Fin (n+1) → K → ℂ) (_hχ : Chars χ)
    (hl : Layers μ (absK μ U) χ) (hs : Simple (absK μ U) (χ ∘ (Fin.last n).succAbove))
    (A : Submodule ℂ (F K (n+1))) (hA : A ≠ ⊥) (ha : A ≤ space (absK μ U) χ)
    (hi : Rinv A) : ClosedSurj μ (absK μ U) χ A := by
  let L : F K (n+1) →ₗ[ℂ] F K n :=
    { toFun := integral μ (absK μ U) (Fin.last n)
      map_add' := by intro f g; funext H; simp only [integral_last,Pi.add_apply,mul_add]
      map_smul' := by
        intro c f
        funext H
        simp only [integral_last,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_left_comm] }
  have hd : A.map L ≤ space (absK μ U) (χ ∘ (Fin.last n).succAbove) := by
    rintro _ ⟨f,hf,rfl⟩
    exact hl.im (Fin.last n) f (by simpa only [Fin.val_last,stage_top] using ha hf)
  have hne : A.map L ≠ ⊥ := by
    obtain ⟨f,hf,hf'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hA
    obtain ⟨g,hg⟩ := Function.ne_iff.mp hf'
    change f g ≠ 0 at hg
    have hg' : g.det ≠ 0 := fun h => hg ((ha hf).1 g h)
    intro hb
    have h : L (fun x => f (x*g)) ∈ A.map L :=
      ⟨_,hi g hg' f hf,rfl⟩
    rw [hb,Submodule.mem_bot] at h
    apply hg
    have h1 := congrFun h 1
    change integral μ (absK μ U) (Fin.last n) (fun x => f (x*g)) 1 = 0 at h1
    simpa [integral_last,Matrix.det_one,img_one μ U hu hc hn,lift_one] using h1
  have hr : Rinv (A.map L) := by
    rintro g hg _ ⟨f,hf,rfl⟩
    let c := (sqR (absK μ U) g.det)⁻¹
    refine ⟨_,A.smul_mem c (hi (lift 1 g) (lift_det _ hg) f hf),?_⟩
    funext H
    change integral μ (absK μ U) (Fin.last n) (c • (fun x => f (x * lift 1 g))) H =
      integral μ (absK μ U) (Fin.last n) f (H*g)
    rw [integral_last,integral_last,lift_mul,Pi.smul_apply,smul_eq_mul]
    by_cases hH : H.det = 0
    · have hz : f (lift 1 H * lift 1 g) = 0 := by
        rw [← lift_mul]
        have he : cell (Fin.last n) (H*g) 0 = lift 1 (H*g) := by
          simpa only [last_cell_one,Matrix.one_mul] using cell_right (Fin.last n) 1 (H*g) 0
        rw [← he]
        exact (ha hf).1 _ (by_contra fun h => (cell_det _ _ _).mp h (by rw [Matrix.det_mul,hH,zero_mul]))
      simp [hz]
    rw [Matrix.det_mul,img_mul μ U hu hc hn hH hg,mul_inv_rev,mul_assoc]
    exact mul_left_comm _ _ _
  exact hs _ hne hr hd

end Jac65.PS
end
end


section
noncomputable section
namespace Jac65.PS
open MeasureTheory Filter
open scoped Classical Topology
variable {K : Type} [Field K] {n N : ℕ}

variable [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]
variable (μ : Measure K) [μ.IsAddHaarMeasure] (U : Set K)
  (hu : IsOpen U) (hc : IsCompact U) (hn : U.Nonempty)

include hu hc hn

theorem simple_ind (hs : ∀ N, Swaps (absK μ U) N)
    (hopen : ∀ {n : ℕ} (χ : Fin (n+1) → K → ℂ), Chars χ →
      ∀ A : Submodule ℂ (F K (n+1)), Rinv A → A ≤ space (absK μ U) χ →
      space (absK μ U) χ ≤ A ⊔ udiff (absK μ U) χ → space (absK μ U) χ ≤ A)
    (N : ℕ) (χ : Fin N → K → ℂ) (hχ : Chars χ) (hirr : irr (absK μ U) χ) :
    Simple (absK μ U) χ := by
  induction N with
  | zero => exact simple_zero _ χ
  | succ n ih =>
    intro A hA hi ha
    apply hopen χ hχ A hi ha
    refine recover μ (fun a he => Osc61.absK_pos μ U hu hc hn he)
      hA ha hi hχ (to_tail _ (hs _) χ hχ hirr)
      (fun _ h => build_layers μ U hu hc hn h) ?_
    intro ψ hψ hirψ
    have hi' : Simple (absK μ U) (ψ ∘ (Fin.last n).succAbove) :=
      ih _ (fun i => hψ _) (fun i j => hirψ _ _)
    exact closed_surj μ U hu hc hn ψ hψ (build_layers μ U hu hc hn hψ) hi'


end Jac65.PS
end
end


section
noncomputable section
namespace Jac65.PS
open MeasureTheory Filter ValuativeRel
open scoped Topology
variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [SecondCountableTopology K]
  [MeasurableSpace K] [BorelSpace K] {n : ℕ}
  {r : K → ℝ} {χ : Fin (n+1) → K → ℂ}
  (μ : Measure K) [μ.IsAddHaarMeasure]

def opAvg (L : AddSubgroup (Vec K n)) (f : F K (n+1)) : F K (n+1) :=
  fun x => ∫ v in (L : Set (Vec K n)), f (x * unip v) ∂Measure.pi (fun _ => μ)

omit [ValuativeRel K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K] in
theorem op_vec_cont [IsTopologicalRing K] {f : F K (n+1)}
    (hf : f ∈ space r χ) (x : Mat K (n+1)) :
    Continuous (fun v => f (x * unip v)) := by
  apply IsLocallyConstant.continuous
  rw [IsLocallyConstant.iff_eventually_eq]
  intro v
  have ht : Tendsto (fun w => unip (w-v)) (𝓝 v) (𝓝 1) := by
    simpa only [Function.comp_def,sub_self,ker_unip_zero] using
      (ker_cont.comp (continuous_id.sub continuous_const) :
        Continuous (fun w => unip (w-v))).tendsto v
  filter_upwards [ht.eventually hf.2.1] with w hw
  specialize hw (x * unip v)
  rwa [mul_assoc,← ker_unip_add,add_sub_cancel] at hw

theorem opAvg_add (L : AddSubgroup (Vec K n)) (hl : Osc61.lat L)
    {f g : F K (n+1)} (hf : f ∈ space r χ) (hg : g ∈ space r χ) :
    opAvg μ L (f+g) = opAvg μ L f + opAvg μ L g := by
  funext x
  exact integral_add ((op_vec_cont hf x).continuousOn.integrableOn_compact hl.1)
    ((op_vec_cont hg x).continuousOn.integrableOn_compact hl.1)

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [SecondCountableTopology K] [BorelSpace K] [μ.IsAddHaarMeasure] in
theorem opAvg_smul (L : AddSubgroup (Vec K n)) (c : ℂ) (f : F K (n+1)) :
    opAvg μ L (c • f) = c • opAvg μ L f := by
  funext x
  exact integral_smul c _

theorem opAvg_tr (L : AddSubgroup (Vec K n)) (hl : Osc61.lat L)
    (f : F K (n+1)) (v : Vec K n) (hv : v ∈ L) :
    opAvg μ L (rt (unip v) f) = opAvg μ L f := by
  funext x
  have hh := hl.shift (Measure.pi fun _ => μ) (fun u => f (x * unip u)) hv
  simp only [ker_unip_add,← mul_assoc] at hh
  exact hh

theorem opAvg_mem (L : AddSubgroup (Vec K n)) (hl : Osc61.lat L)
    (A : Submodule ℂ (F K (n+1))) (hi : Rinv A) {f : F K (n+1)}
    (hf : f ∈ space r χ) (ha : f ∈ A) : opAvg μ L f ∈ A := by
  obtain ⟨g,hg,hm⟩ := ker_avg L hl f hf.2.1
  have hgA := ker_span hm A (fun v _ => hi _ (by rw [unip_det]; exact one_ne_zero) f ha)
  have h' : g ∈ space r χ ∧ opAvg μ L g = (1:ℂ) • opAvg μ L f := by
    refine ker_ind hm (fun y a => y ∈ space r χ ∧ opAvg μ L y = a • opAvg μ L f) ?_ ?_ ?_ ?_
    · intro v hv
      exact ⟨rt_mem _ (by rw [unip_det]; exact one_ne_zero) hf,
        (opAvg_tr μ L hl f v hv).trans (one_smul _ _).symm⟩
    · exact ⟨Submodule.zero_mem _,by ext x; simp [opAvg]⟩
    · intro a b c d ha hb
      exact ⟨Submodule.add_mem _ ha.1 hb.1,by rw [opAvg_add μ L hl ha.1 hb.1,ha.2,hb.2,add_smul]⟩
    · intro a b c hb
      exact ⟨Submodule.smul_mem _ _ hb.1,by rw [opAvg_smul,hb.2,mul_smul]⟩
  let m : Measure (Vec K n) := Measure.pi (fun _ => μ)
  have : m.IsAddHaarMeasure := by unfold m; infer_instance
  have he : opAvg μ L g = Osc61.vol m L • g := by
    funext x
    refine Eq.trans ?_ (hl.int_const m (g x))
    exact setIntegral_congr_fun hl.2.measurableSet (fun v hv => congrFun (hg v hv) x)
  rw [← one_smul ℂ (opAvg μ L f),← h'.2,he]
  exact A.smul_mem _ hgA

omit [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] in
theorem op_ball (v : Vec K n) : ∃ s : (ValueGroupWithZero K)ˣ, v ∈ Boxes.ball n s := by
  let q := valuation K
  let b := 1 ⊔ Finset.univ.sup (fun i => q (v i))
  have hb : 0 < b := zero_lt_one.trans_le le_sup_left
  obtain ⟨a,ha⟩ := Valuation.IsNontrivial.exists_one_lt (v := valuation K)
  have ha' : 0 < q a := zero_lt_one.trans ha
  refine ⟨Units.mk0 (b * q a) (mul_pos hb ha').ne',fun i _ => ?_⟩
  have hle : q (v i) ≤ b :=
    (Finset.le_sup (f := fun l => q (v l)) (Finset.mem_univ i)).trans le_sup_right
  exact lt_of_le_of_lt hle (lt_mul_of_one_lt_right hb ha)

theorem opAvg_kill {f : F K (n+1)} (hf : f ∈ udiff r χ) :
    ∃ s : (ValueGroupWithZero K)ˣ, ∀ t, s ≤ t → opAvg μ (Boxes.ball n t) f = 0 := by
  unfold udiff at hf
  induction hf using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨v,f,hf,rfl⟩ := hy
    obtain ⟨s,hs⟩ := op_ball v
    refine ⟨s,fun t ht => ?_⟩
    have hl : Osc61.lat (Boxes.ball n t) := Boxes.ball_top _ _
    have hv := Boxes.ball_mono ht hs
    have he := opAvg_add μ _ hl (rt_mem (unip v) (by rw [unip_det]; exact one_ne_zero) hf)
      (Submodule.neg_mem _ hf)
    rw [sub_eq_add_neg,he,opAvg_tr μ _ hl f v hv]
    have hn : opAvg μ (Boxes.ball n t) (-f) = -opAvg μ (Boxes.ball n t) f := by
      simpa using opAvg_smul μ (Boxes.ball n t) (-1) f
    rw [hn,add_neg_cancel]
  | zero => exact ⟨1,fun t _ => by ext x; simp [opAvg]⟩
  | add a b ha hb ia ib =>
    obtain ⟨s,hs⟩ := ia
    obtain ⟨t,ht⟩ := ib
    refine ⟨s ⊔ t, fun u hu => ?_⟩
    rw [opAvg_add μ _ (Boxes.ball_top _ _) (udiff_le r χ ha) (udiff_le r χ hb),
      hs _ (le_trans le_sup_left hu),ht _ (le_trans le_sup_right hu),zero_add]
  | smul c f _ ih =>
    obtain ⟨s,hs⟩ := ih
    exact ⟨s,fun t ht => by rw [opAvg_smul,hs t ht,smul_zero]⟩

end Jac65.PS
end
end


section
noncomputable section
namespace Jac65.PS
open MeasureTheory Filter Topology ValuativeRel
open scoped Classical

variable {K : Type} [Field K] {n : ℕ}

def opCell (H : Mat K n) (y : Vec K n) :=
  cell (0 : Fin (n+1)) H (fun i => H.mulVec y i.val)

end Jac65.PS
end
end


section
noncomputable section
namespace Jac65.PS
open MeasureTheory Filter ValuativeRel
open scoped Topology Classical
variable {K : Type} [Field K] {n : ℕ}

theorem op_ext [TopologicalSpace K] {r : K → ℝ} {χ : Fin (n+1) → K → ℂ}
    {f g : F K (n+1)} (hf : f ∈ stage r χ 1) (hg : g ∈ stage r χ 1)
    (h : ∀ H : Mat K n,H.det ≠ 0 → ∀ y, f (opCell H y) = g (opCell H y)) :
    f = g := by
  funext x
  by_cases hx : x.det = 0
  · exact (hf.1.1 x hx).trans (hg.1.1 x hx).symm
  obtain ⟨j,H,t,p,hH,hp,hx',_,_⟩ := orbit x hx
  rw [hx',img_par hf.1 p hp,img_par hg.1 p hp]
  by_cases hj : 1 ≤ j.val
  · rw [hf.2 j hj H hH t,hg.2 j hj H hH t]
  obtain rfl : j = 0 := Fin.ext (show j.val = 0 from by omega)
  let w : Vec K n := fun i => t ⟨i,Nat.zero_le _⟩
  let y := H⁻¹.mulVec w
  have he : opCell H y = cell 0 H t := by
    unfold opCell y
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hH),Matrix.one_mulVec]
  rw [← he,h H hH y]

variable [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] [SecondCountableTopology K]
    [MeasurableSpace K] [BorelSpace K] in
theorem op_scale_ball (s t : (ValueGroupWithZero K)ˣ) :
    ∃ a : K, a ≠ 0 ∧ ∀ y : Vec K n, a • y ∈ Boxes.ball n t ↔ y ∈ Boxes.ball n s := by
  obtain ⟨a,ha⟩ := ValuativeRel.valuation_surjective (t.val / s.val)
  have hne : a ≠ 0 := by
    intro h
    rw [h,map_zero] at ha
    exact (div_ne_zero t.ne_zero s.ne_zero) ha.symm
  refine ⟨a,hne,fun y => ?_⟩
  have hh (i : Fin n) : valuation K ((a • y) i) < t.val ↔ valuation K (y i) < s.val := by
    rw [Pi.smul_apply,smul_eq_mul,map_mul,ha,div_mul_eq_mul_div,div_lt_iff₀ (Units.zero_lt s)]
    exact mul_lt_mul_iff_of_pos_left (Units.zero_lt t)
  exact ⟨fun h i hi => (hh i).mp (h i hi),fun h i hi => (hh i).mpr (h i hi)⟩

variable (μ : Measure K) [μ.IsAddHaarMeasure]

theorem op_avg_box (L B : AddSubgroup (Vec K n)) (hL : Osc61.lat L) (hB : Osc61.lat B)
    (hle : B ≤ L) (v : Vec K n) (hv : v ∈ L) (y : Vec K n) (z : ℂ) :
    (∫ u in (L : Set (Vec K n)), (if y+u-v ∈ B then z else 0)
        ∂Measure.pi (fun _ => μ)) =
      if y ∈ L then Osc61.vol (Measure.pi (fun _ => μ)) B * z else 0 := by
  let m : Measure (Vec K n) := Measure.pi fun _ => μ
  have : m.IsAddHaarMeasure := by unfold m; infer_instance
  by_cases hy : y ∈ L
  · rw [ite_eq_left hy]
    let F := (B : Set (Vec K n)).indicator (fun _ => z)
    have he (u : Vec K n) : (if y+u-v ∈ B then z else 0) = F (u+(y-v)) := by
      rw [← add_sub_assoc,add_comm y u]; rfl
    simp only [he]
    change (∫ u in (L : Set (Vec K n)), F (u+(y-v)) ∂m) = _
    rw [hL.shift m F (L.sub_mem hy hv)]
    unfold F
    rw [setIntegral_indicator hB.2.measurableSet,Set.inter_eq_right.mpr (show
      (B : Set (Vec K n)) ⊆ L from hle)]
    exact hB.int_const m z
  · rw [ite_eq_right hy]
    refine Eq.trans ?_ (show (∫ _ in (L : Set (Vec K n)), (0:ℂ) ∂m) = 0 by simp)
    refine setIntegral_congr_fun hL.2.measurableSet fun u hu => ?_
    exact ite_eq_right (fun h => hy ((L.add_mem_cancel_right hu).mp
      (by simpa only [sub_add_cancel] using L.add_mem (hle h) hv)))

variable (U : Set K) (hu : IsOpen U) (hc : IsCompact U) (hn : U.Nonempty)
    (χ : Fin (n+1) → K → ℂ) (hχ : Chars χ)
include hu hc hn hχ

theorem op_trans {f : F K (n+1)} (hf : f ∈ space (absK μ U) χ)
    (H : Mat K n) (y v : Vec K n) :
    f (opCell H y * unip v) = f (opCell H (y+v)) := by
  unfold opCell
  rw [ker_cell μ U hu hc hn χ hχ _ f hf,Matrix.mulVec_add]
  rfl

theorem op_avg_eventual (A : Submodule ℂ (F K (n+1))) (hi : Rinv A)
    (ha : A ≤ space (absK μ U) χ)
    (h : space (absK μ U) χ ≤ A ⊔ udiff (absK μ U) χ)
    (f : F K (n+1)) (hf : f ∈ stage (absK μ U) χ 1) :
    ∃ s : (ValueGroupWithZero K)ˣ, ∀ t, s ≤ t →
      opAvg μ (Boxes.ball n t) f ∈ A ⊓ stage (absK μ U) χ 1 := by
  obtain ⟨g,hg,b,hb,he⟩ := Submodule.mem_sup.mp (h hf.1)
  obtain ⟨s,hs⟩ := opAvg_kill μ hb
  refine ⟨s,fun t ht => ?_⟩
  have hl : Osc61.lat (Boxes.ball n t) := Boxes.ball_top _ _
  have hA : opAvg μ (Boxes.ball n t) f ∈ A := by
    rw [← he,opAvg_add μ _ hl (ha hg) (udiff_le _ _ hb),hs t ht,add_zero]
    exact opAvg_mem μ _ hl A hi (ha hg) hg
  refine ⟨hA,ha hA,?_⟩
  intro j hj H hH u
  have hz (v) : f (cell j H u * unip v) = 0 :=
    (ker_stage μ U hu hc hn χ hχ f hf v).2 j hj H hH u
  simp only [opAvg,hz,integral_zero]

end Jac65.PS
end
end


section
noncomputable section
namespace Jac65.PS
open MeasureTheory Filter ValuativeRel
open scoped Topology Classical

variable {K : Type} [Field K] {n : ℕ}

theorem op_tor [TopologicalSpace K] {r : K → ℝ} {χ : Fin (n+1) → K → ℂ}
    {f : F K (n+1)} (hf : f ∈ space r χ) (a : K) (ha : a ≠ 0) (H : Mat K n)
    (y : Vec K n) :
    rt (tor n a) f (opCell H y) =
      imgM r χ (fun i => if i = 0 then a else 1) * f (opCell H (a • y)) := by
  unfold opCell
  rw [tor_cell hf _ _ ha, Matrix.mulVec_smul]
  rfl

variable [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]
  (μ : Measure K) [μ.IsAddHaarMeasure] (U : Set K)
  (hu : IsOpen U) (hc : IsCompact U) (hn : U.Nonempty)
  (χ : Fin (n+1) → K → ℂ) (hχ : Chars χ)
include hu hc hn hχ

theorem op_piece (A : Submodule ℂ (F K (n+1))) (hi : Rinv A) (ha : A ≤ space (absK μ U) χ)
    (h : space (absK μ U) χ ≤ A ⊔ udiff (absK μ U) χ)
    (f : F K (n+1)) (hf : f ∈ stage (absK μ U) χ 1)
    (v : Vec K n) (r : (ValueGroupWithZero K)ˣ)
    (he : ∀ H : Mat K n, H.det ≠ 0 → ∀ y : Vec K n, f (opCell H y) =
      if y-v ∈ Boxes.ball n r then f (opCell H v) else 0) : f ∈ A := by
  obtain ⟨s,hs⟩ := op_avg_eventual μ U hu hc hn χ hχ A hi ha h f hf
  obtain ⟨w,hw⟩ := op_ball v
  let t := s ⊔ (r ⊔ w)
  let B := Boxes.ball n r
  let L := Boxes.ball n t
  let g := opAvg μ L f
  have hg : g ∈ A ⊓ stage (absK μ U) χ 1 := hs t le_sup_left
  have hL : Osc61.lat L := Boxes.ball_top n t
  have hB : Osc61.lat B := Boxes.ball_top n r
  have hle : B ≤ L := Boxes.ball_mono (le_trans le_sup_left le_sup_right)
  have hv : v ∈ L := Boxes.ball_mono (le_trans le_sup_right le_sup_right) hw
  let m : Measure (Vec K n) := Measure.pi fun _ => μ
  have : m.IsAddHaarMeasure := by unfold m; infer_instance
  let c := Osc61.vol m B
  have hc' : c ≠ 0 := hB.nz m
  have hge (H : Mat K n) (hH : H.det ≠ 0) (y : Vec K n) :
      g (opCell H y) = if y ∈ L then c * f (opCell H v) else 0 := by
    refine Eq.trans ?_ (op_avg_box μ L B hL hB hle v hv y (f (opCell H v)))
    unfold g opAvg
    apply setIntegral_congr_fun hL.2.measurableSet
    intro u _
    exact (op_trans μ U hu hc hn χ hχ hf.1 H y u).trans (he H hH (y+u))
  obtain ⟨a,ha',hsc⟩ := op_scale_ball (K := K) (n := n) r t
  let d := imgM (absK μ U) χ (fun i => if i = 0 then a else 1)
  have hd : d ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    have hn' : (if i = 0 then a else 1) ≠ 0 := by by_cases hi : i = 0 <;> simp [hi,ha']
    exact mul_ne_zero ((hχ i).2.1 _ hn') (zpow_ne_zero _ (img_ne μ U hu hc hn hn'))
  let q := rt (tor n a) g
  have hq : q ∈ stage (absK μ U) χ 1 := tor_stage hg.2 a ha'
  have eq : rt (unip (-v)) q = (d*c) • f := by
    refine op_ext (ker_stage μ U hu hc hn χ hχ q hq _) (Submodule.smul_mem _ _ hf) ?_
    intro H hH y
    change q (opCell H y * unip (-v)) = d*c * f (opCell H y)
    rw [op_trans μ U hu hc hn χ hχ hq.1]
    unfold q
    rw [op_tor hg.2.1 _ ha',hge H hH,← sub_eq_add_neg, he H hH y]
    change d * (if a • (y-v) ∈ Boxes.ball n t then c * f (opCell H v) else 0) = _
    rw [hsc]
    split <;> simp [mul_assoc]
  have he' : rt (unip (-v)) q ∈ A :=
    hi _ (by rw [unip_det]; exact one_ne_zero) q (hi _ (by rwa [tor_det]) g hg.1)
  rw [eq] at he'
  have h' := A.smul_mem (d*c)⁻¹ he'
  rwa [smul_smul,inv_mul_cancel₀ (mul_ne_zero hd hc'),one_smul] at h'

end Jac65.PS
end
end
