import Conjectures.CenterManuscripts.HqqPairedTwists.Twists.Deformation1
import Conjectures.CenterManuscripts.HqqPairedTwists.Twists.Cover2
import Conjectures.CenterManuscripts.HqqPairedTwists.Twists.Deformation2

-- Twists.Pic.LocalOrder
section

/-! Comparing orders and jets using bounds on a punctured neighbourhood.
All divisions by a coordinate are divisions of holomorphic functions. -/

namespace HqqPT.Pic
open Modular UpperHalfPlane Curve Filter Topology
open scoped Manifold

noncomputable section

variable {f g : ℍ → ℂ} {x z : ℍ} {n : ℕ} {C : ℝ}

def gap (z : ℍ) : ℍ → ℂ := fun w => (w:ℂ) - (z:ℂ)

theorem gap_md (z : ℍ) : MDiff (gap z) :=
  UpperHalfPlane.mdifferentiable_coe.sub mdifferentiable_const

theorem gap_ne (h : x ≠ z) : gap z x ≠ 0 :=
  sub_ne_zero.mpr fun e => h (UpperHalfPlane.ext e)

theorem gap_simple (z : ℍ) : orderAt (gap z) z = 1 := by
  rw [order_eq]
  have eq : (fun w => gap z (ofComplex w)) =ᶠ[𝓝 (z:ℂ)] (fun w => w - (z:ℂ)) := by
    filter_upwards [(Complex.continuous_im.continuousAt (x := (z:ℂ))).preimage_mem_nhds
      (Ioi_mem_nhds z.im_pos)] with w hw
    change 0 < w.im at hw
    rw [gap,ofComplex_apply_of_im_pos hw]
  rw [analyticOrderAt_congr eq]
  exact analyticOrderAt_id_sub_const_self

theorem gap_power (z : ℍ) (n : ℕ) : orderAt (gap z ^ n) z = n := by
  have he : orderAt (gap z ^ n) z = n • orderAt (gap z) z :=
    analyticOrderAt_pow ((gap_md z).contMDiff z).analyticAt_comp_symm n
  rw [he,gap_simple,nsmul_eq_mul,mul_one]

theorem Vanishes.factor (h : Vanishes z n f) (hf : MDiff f) :
    ∃ F : ℍ → ℂ, MDiff F ∧ f = F * (gap z ^ n) := by
  have he (w : ℍ) : orderAt (gap z ^ n) w ≤ orderAt f w := by
    by_cases hw : w = z
    · rw [hw,gap_power]
      exact h
    have hn : (gap z ^ n) w ≠ 0 := pow_ne_zero n (gap_ne hw)
    rw [orderAt_of_ne_zero hn]
    exact zero_le
  obtain ⟨F,hF,e⟩ := exists_eq_mul_of_orderAt_le hf ((gap_md z).pow n) he
  exact ⟨F,hF,e.trans (mul_comm ..)⟩

theorem bound_cancel {F G : ℍ → ℂ} (hF : MDiff F) (hG : MDiff G)
    (ef : f = F * (gap z ^ n)) (eg : g = G * (gap z ^ n))
    (h : ∀ᶠ w in 𝓝[≠] z, ‖f w‖ ≤ C * ‖g w‖) : ‖F z‖ ≤ C * ‖G z‖ := by
  have lim : Tendsto F (𝓝[≠] z) (𝓝 (F z)) := hF.continuous.continuousAt.continuousWithinAt
  apply le_of_tendsto_of_tendsto lim.norm
    (tendsto_const_nhds.mul (hG.continuous.continuousAt.continuousWithinAt.tendsto.norm))
  filter_upwards [h,self_mem_nhdsWithin] with w hw hn
  have hn' : (gap z ^ n) w ≠ 0 := pow_ne_zero _ (gap_ne hn)
  rw [ef,eg,Pi.mul_apply,Pi.mul_apply,norm_mul,norm_mul,← mul_assoc] at hw
  exact le_of_mul_le_mul_right hw (norm_pos_iff.mpr hn')

theorem jet_bound (hz : multiplier z ≠ 0) (hf : MDiff f) (hg : MDiff g)
    (vf : Vanishes z n f) (vg : Vanishes z n g)
    (h : ∀ᶠ w in 𝓝[≠] z, ‖f w‖ ≤ C * ‖g w‖) :
    ‖jet n f z‖ ≤ C * ‖jet n g z‖ := by
  obtain ⟨F,hF,ef⟩ := vf.factor hf
  obtain ⟨G,hG,eg⟩ := vg.factor hg
  have hv : Vanishes z n (gap z ^ n) := le_of_eq (gap_power z n).symm
  rw [ef,eg,jet_leading hz hF ((gap_md z).pow n) hv,
    jet_leading hz hG ((gap_md z).pow n) hv,norm_mul,norm_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (bound_cancel hF hG ef eg h) (norm_nonneg _)

theorem order_of_bound (hf : MDiff f) (hg : MDiff g)
    (h : ∀ᶠ w in 𝓝[≠] z, ‖f w‖ ≤ C * ‖g w‖) :
    orderAt g z ≤ orderAt f z := by
  by_contra! hlt
  let n := (orderAt f z).toNat
  have he : (n:ℕ∞) = orderAt f z := ENat.natCast_toNat hlt.ne_top
  have vf : Vanishes z n f := he.le
  have vg : Vanishes z n g := he.le.trans hlt.le
  obtain ⟨F,hF,ef⟩ := vf.factor hf
  obtain ⟨G,hG,eg⟩ := vg.factor hg
  have hs : G z = 0 := by
    by_contra hn
    rw [eg,order_mul hG ((gap_md z).pow n),gap_power,orderAt_of_ne_zero hn,zero_add,he] at hlt
    exact lt_irrefl _ hlt
  have hb := bound_cancel hF hG ef eg h
  rw [hs,norm_zero,mul_zero] at hb
  have heF : F z = 0 := norm_eq_zero.mp (le_antisymm hb (norm_nonneg _))
  have hp : orderAt F z ≠ 0 :=
    fun hzero => ((hF.contMDiff z).orderAt_eq_zero_iff.mp hzero) heF
  have e : orderAt F z + (n:ℕ∞) = 0 + n := by
    rw [zero_add]
    have h' := he.symm
    rw [ef,order_mul hF ((gap_md z).pow n),gap_power] at h'
    exact h'
  rw [add_comm _ (n:ℕ∞),add_comm 0] at e
  exact hp ((ENat.addLECancellable_iff_ne_top.mpr (ENat.natCast_ne_top n)).inj.mp e)

theorem jet_detect (hz : multiplier z ≠ 0) (hf : MDiff f)
    (h : orderAt f z = n) : jet n f z ≠ 0 := by
  intro e
  have hn := vanish_extend hz hf (show Vanishes z n f from h.ge) e
  rw [Vanishes,h] at hn
  exact Nat.not_succ_le_self _ (Nat.cast_le.mp hn)

end
end HqqPT.Pic

end

-- Twists.Pic.Loci
section

/-! Local equations for an orbit on a principal congruence curve.
A fixed neighbourhood at the central parameter works for all nearby
parameters by proper discontinuity. -/
namespace HqqPT.Pic
open UpperHalfPlane Modular Modular.HqqCM Curve Filter Topology Set
open scoped MatrixGroups Manifold Classical

noncomputable section
variable {N : ℕ} {x y z : ℍ} {p : ℍ → ℍ}

def SimpleGraph (N : ℕ) (p : ℍ → ℍ) : Prop :=
  ∀ (z : ℍ) (γ : SL(2,ℤ)), HqqTwin.CM.red N γ = 1 → γ • p z = z →
    orderAt (fun x => gap (γ • p x) x) z = 1

theorem simple_const (N : ℕ) (w : ℍ) : SimpleGraph N (fun _ => w) := by
  intro z γ _ he
  change γ • w = z at he
  rw [← he]
  exact gap_simple _

def Free (N : ℕ) : Prop :=
  ∀ (γ : SL(2,ℤ)), HqqTwin.CM.red N γ = 1 → ∀ w : ℍ, γ • w = w → γ = 1

theorem same_refl (N : ℕ) (x : ℍ) : SameLevel N x x :=
  ⟨1,map_one _,one_smul _ _⟩

theorem same_symm (h : SameLevel N x y) : SameLevel N y x := by
  obtain ⟨γ,hγ,rfl⟩ := h
  refine ⟨γ⁻¹,(red_eq _).mpr ?_,inv_smul_smul _ _⟩
  rw [sl_inv_mod,(red_eq γ).mp hγ,inv_one]

theorem same_trans (h : SameLevel N x y) (k : SameLevel N y z) : SameLevel N x z := by
  obtain ⟨γ,hγ,rfl⟩ := h
  obtain ⟨δ,hδ,rfl⟩ := k
  refine ⟨δ*γ,(red_eq _).mpr ?_,mul_smul _ _ _⟩
  rw [sl_mul_mod,(red_eq γ).mp hγ,(red_eq δ).mp hδ,one_mul]

theorem same_of_mod {γ δ : SL(2,ℤ)} (h : (γ : Sheets N) = (δ : Sheets N)) (z : ℍ) :
    SameLevel N (γ • z) (δ • z) := by
  refine ⟨δ*γ⁻¹,(red_eq _).mpr ?_,?_⟩
  · rw [sl_mul_mod,sl_inv_mod,h,mul_inv_cancel]
  rw [mul_smul,inv_smul_smul]

theorem same_unique (h : Free N) {g k : SL(2,ℤ)}
    (hg : HqqTwin.CM.red N g = 1) (hk : HqqTwin.CM.red N k = 1)
    (he : g • x = k • x) : g = k := by
  have hm : HqqTwin.CM.red N (k⁻¹*g : SL(2,ℤ)) = 1 :=
    (red_eq _).mpr (by rw [sl_mul_mod,sl_inv_mod,(red_eq _).mp hk,(red_eq _).mp hg,
      inv_one,one_mul])
  exact (inv_mul_eq_one.mp (h _ hm x (by rw [mul_smul,he,inv_smul_smul]))).symm

theorem nearby_lifts (x y : ℍ) :
    ∀ᶠ q : ℍ × ℍ in 𝓝 (x,y), ∀ γ : SL(2,ℤ), γ • q.1 = q.2 → γ • x = y := by
  obtain ⟨K,hK,hx⟩ := exists_compact_mem_nhds x
  obtain ⟨D,hD,hy⟩ := exists_compact_mem_nhds y
  let S := {g : 𝒮ℒ | ((fun w : ℍ => g • w) '' K ∩ D).Nonempty}
  have hS : S.Finite := finite_disjoint_inter_image hK hD
  have e : ∀ᶠ q : ℍ × ℍ in 𝓝 (x,y),
      ∀ g ∈ S, g • q.1 = q.2 → g • x = y := by
    rw [eventually_all_finite hS]
    intro g _
    by_cases h : g • x = y
    · exact Eventually.of_forall fun _ _ => h
    have hc : Continuous (fun q : ℍ × ℍ => (g • q.1,q.2)) :=
      (continuous_const_smul g).comp continuous_fst |>.prodMk continuous_snd
    have hv : (g • x,y) ∈ (Set.diagonal ℍ)ᶜ := h
    filter_upwards [hc.continuousAt (x := (x,y)) (isClosed_diagonal.isOpen_compl.mem_nhds hv)]
      with q hq
    exact fun eq => False.elim (hq eq)
  filter_upwards [e,continuous_fst.continuousAt (x := (x,y)) hx,
    continuous_snd.continuousAt (x := (x,y)) hy]
    with q he hq hr
  intro γ hγ
  let g : 𝒮ℒ := ⟨(γ : GL (Fin 2) ℝ),γ,rfl⟩
  exact he g ⟨q.2,⟨q.1,hq,hγ⟩,hr⟩ hγ

def localLift (N : ℕ) (p : ℍ → ℍ) (z : ℍ) : SL(2,ℤ) :=
  if h : SameLevel N (p z) z then h.choose else 1

theorem localLift_spec (h : SameLevel N (p z) z) :
    HqqTwin.CM.red N (localLift N p z) = 1 ∧ localLift N p z • p z = z := by
  rw [localLift,dif_pos h]
  exact h.choose_spec

def localFactor (N : ℕ) (p : ℍ → ℍ) (z x : ℍ) : ℍ → ℂ :=
  if SameLevel N (p z) z then gap (localLift N p z • p x) else 1

theorem localFactor_md (N : ℕ) (p : ℍ → ℍ) (z x : ℍ) :
    MDiff (localFactor N p z x) := by
  unfold localFactor
  split
  · exact gap_md _
  exact mdifferentiable_const

theorem localFactor_continuous (N : ℕ) (hp : Continuous p) (z : ℍ) :
    Continuous (Function.uncurry (localFactor N p z)) := by
  unfold localFactor
  by_cases h : SameLevel N (p z) z
  · simp only [if_pos h,Function.uncurry,gap]
    exact (UpperHalfPlane.mdifferentiable_coe.continuous.comp continuous_snd).sub
      (UpperHalfPlane.mdifferentiable_coe.continuous.comp
        ((mdifferentiable_smul (g := localLift N p z) (by simp)).continuous.comp
          (hp.comp continuous_fst)))
  simp only [if_neg h,Function.uncurry,Pi.one_apply]
  exact continuous_const

theorem localFactor_order (hn : Free N) (hp : Continuous p) (z : ℍ) :
    ∀ᶠ q : ℍ × ℍ in 𝓝 (z,z), orderAt (localFactor N p z q.1) q.2 =
      if SameLevel N (p q.1) q.2 then 1 else 0 := by
  have hc : Continuous (fun q : ℍ × ℍ => (p q.1,q.2)) :=
    (hp.comp continuous_fst).prodMk continuous_snd
  filter_upwards [hc.continuousAt (x := (z,z)) (nearby_lifts (p z) z)] with q hq
  change ∀ γ : SL(2,ℤ), γ • p q.1 = q.2 → γ • p z = z at hq
  by_cases h : SameLevel N (p q.1) q.2
  · rw [if_pos h]
    obtain ⟨g,hg,e⟩ := h
    have he : SameLevel N (p z) z := ⟨g,hg,hq _ e⟩
    have ha := localLift_spec he
    rw [localFactor,if_pos he,same_unique hn ha.1 hg (ha.2.trans (hq _ e).symm),e]
    exact gap_simple _
  rw [if_neg h]
  apply orderAt_of_ne_zero
  unfold localFactor
  split
  · rename_i he
    exact gap_ne fun e => h ⟨_,(localLift_spec he).1,e.symm⟩
  simp

theorem localFactor_ne (N : ℕ) (p : ℍ → ℍ) (z x : ℍ) : localFactor N p z x ≠ 0 := by
  unfold localFactor
  split
  · intro h
    have he := gap_simple (localLift N p z • p x)
    rw [h,orderAt_eq_top.mpr (by rfl)] at he
    exact (by simp : (⊤:ℕ∞) ≠ 1) he
  exact one_ne_zero

end
end HqqPT.Pic

end

-- Twists.Pic.Counts
section

/-! Equality in the prescribed interpolation orders, obtained from
the product identity for complementary normalized sections. -/

namespace HqqPT.Pic
open UpperHalfPlane Modular Modular.HqqCM Curve Filter Topology Finset
open scoped MatrixGroups Manifold Classical

noncomputable section
variable {κ ι β : Type} [Fintype κ] [Fintype ι] [Fintype β] {N L : ℕ}
variable {m m' : ι × β → ℕ} {w x y : ℍ} {d : ℕ}

def hits (N : ℕ) (p : κ → ℍ) (m : κ → ℕ) (y : ℍ) : ℕ :=
  ∑ r, if SameLevel N (p r) y then m r else 0

theorem hits_add (N : ℕ) (p : κ → ℍ) (m m' : κ → ℕ) (y : ℍ) :
    hits N p m y + hits N p m' y = hits N p (fun r => m r + m' r) y := by
  rw [hits,hits,hits,← sum_add_distrib]
  apply sum_congr rfl
  intro r _
  split <;> simp

theorem hits_zero {p : κ → ℍ} (m : κ → ℕ) (h : ¬∃ r, SameLevel N (p r) y) :
    hits N p m y = 0 :=
  sum_eq_zero fun r _ => if_neg (fun he => h ⟨r,he⟩)

variable {p : ι × β → ℍ} {v : ι → ℂ}

theorem Chart.hits_value (h : Chart N p v) (m : ι × β → ℕ) {r}
    (he : SameLevel N (p r) y) : hits N p m y = m r := by
  rw [hits,sum_eq_single r,if_pos he]
  · intro t _ ht
    exact if_neg fun e => ht (h.distinct t r (same_trans e (same_symm he)))
  simp

variable [NeZero N] [NeZero L]

theorem Chart.hits_avoid (h : Chart N p v) (m : ι × β → ℕ)
    (hn : polynomial v univ y ≠ 0) : hits N p m y = 0 := by
  apply hits_zero
  rintro ⟨r,he⟩
  exact hn ((value_invariant (polynomial_monic N v univ).weak he).trans (h.zero r))

theorem Chart.hits_le (h : Chart N p v) {f : ℍ → ℂ} (hf : f ∈ functions N)
    (hv : ∀ r, Vanishes (p r) (m r) f) (y : ℍ) :
    (hits N p m y : ℕ∞) ≤ orderAt f y := by
  by_cases he : ∃ r, SameLevel N (p r) y
  · obtain ⟨r,hr⟩ := he
    rw [h.hits_value _ hr,order_invariant hf hr]
    exact hv r
  rw [hits_zero _ he,Nat.cast_zero]
  exact zero_le

theorem Chart.hits_constant (h : Chart N p v) (d : ℕ) (y : ℍ) :
    orderAt (polynomial v univ ^ d) y = (hits N p (fun _ => d) y : ℕ∞) := by
  by_cases he : polynomial v univ y = 0
  · obtain ⟨r,hr⟩ := h.roots y he
    rw [h.hits_value _ hr,order_invariant (pow_mem (polynomial_monic N v univ).weak d) hr]
    have heq : orderAt (polynomial v univ ^ d) (p r) =
        d • orderAt (polynomial v univ) (p r) :=
      analyticOrderAt_pow ((polynomial_md v univ).contMDiff _).analyticAt_comp_symm d
    rw [heq,h.simple,nsmul_eq_mul,mul_one]
  rw [orderAt_of_ne_zero (by rw [Pi.pow_apply]; exact pow_ne_zero _ he),
      h.hits_avoid _ he,Nat.cast_zero]

variable {M : Motion N L ι β} {s t : ℍ → Space N ι d}

theorem Interpolates.hits_le (hs : Interpolates M d m m' w s)
    (hw : Chart N (M.p w) (M.v w)) (hx : Chart N (M.p x) (M.v x))
    (hu : unrelated (M.v x) (M.v w)) (y : ℍ) :
    ((hits N (M.p x) m y + hits N (M.p w) m' y : ℕ) : ℕ∞) ≤ orderAt (s x).val y := by
  have hc := hs.conditions hw hx
  by_cases h : polynomial (M.v x) univ y = 0
  · have hn : polynomial (M.v w) univ y ≠ 0 := by
      obtain ⟨i,-,hi⟩ := polynomial_zero.mp h
      rw [ne_eq,polynomial_zero]
      rintro ⟨j,-,hj⟩
      exact hu i j (hi.symm.trans hj)
    rw [hw.hits_avoid m' hn,add_zero]
    exact hx.hits_le (s x).prop.1 hc.1 _
  rw [hx.hits_avoid m h,zero_add]
  exact hw.hits_le (s x).prop.1 hc.2 _

theorem forced_order {a b : ℕ} {f g : ℕ∞} (ha : (a:ℕ∞) ≤ f) (hb : (b:ℕ∞) ≤ g)
    (h : f+g = ((a+b : ℕ) : ℕ∞)) : f = (a:ℕ∞) := by
  apply le_antisymm _ ha
  by_contra! bad
  have he := (ENat.add_lt_add_iff_right (ENat.natCast_ne_top b)).mpr bad
  rw [Nat.cast_add] at h
  exact (lt_irrefl _ (he.trans_le ((add_le_add_right hb _).trans h.le)))

theorem Partners.orders_exact (h : Partners M m m' d w s t)
    (hx : Chart N (M.p x) (M.v x)) (hu : unrelated (M.v x) (M.v w)) (y : ℍ) :
    orderAt (s x).val y = ((hits N (M.p x) m y + hits N (M.p w) m' y : ℕ) : ℕ∞) := by
  apply forced_order (h.left.hits_le h.chart hx hu y) (h.right.hits_le h.chart hx hu y)
  rw [← order_mul (mem_functions.mp (s x).prop.1).mdifferentiable
      (mem_functions.mp (t x).prop.1).mdifferentiable,h.factor,
      order_mul (mem_functions.mp (initial_monic M x d).weak).mdifferentiable
        (mem_functions.mp (initial_monic M w d).weak).mdifferentiable,
      initialPower,initialPower,hx.hits_constant,h.chart.hits_constant, add_add_add_comm, hits_add,hits_add,← Nat.cast_add]
  simp only [h.balanced,h.swap.balanced]

theorem Partners.nonzero (h : Partners M m m' d w s t) (x : ℍ) : (s x).val ≠ 0 := by
  intro he
  have hz : s x = 0 := Subtype.ext he
  have hn := h.normalized x
  rw [leading,hz,map_zero] at hn
  exact zero_ne_one hn

end
end HqqPT.Pic

end

-- Twists.Pic.Equations
section

/-! Local products encoding both orders on nearby fibres and intersection
multiplicities on the diagonal. -/
namespace HqqPT.Pic
open UpperHalfPlane Modular Modular.HqqCM Curve Filter Topology Finset
open scoped MatrixGroups Manifold Classical

noncomputable section
variable {N : ℕ} {z : ℍ} {p : ℍ → ℍ}
variable {F G : ℍ → ℍ → ℂ} {c d : ℍ → ℍ → ℕ}

def restrictDiagonal {E : Type} (F : ℍ → ℍ → E) (x : ℍ) := F x x

structure LocalEquation (z : ℍ) (F : ℍ → ℍ → ℂ) (c : ℍ → ℍ → ℕ) : Prop where
  continuous : Continuous (Function.uncurry F)
  vertical : ∀ x, MDiff (F x)
  diagonal : MDiff (restrictDiagonal F)
  orders : ∀ᶠ q : ℍ × ℍ in 𝓝 (z,z), orderAt (F q.1) q.2 = c q.1 q.2
  value : orderAt (restrictDiagonal F) z = c z z

theorem LocalEquation.nonzero (h : LocalEquation z F c) : F z ≠ 0 := by
  have he : orderAt (F z) z = c z z := h.orders.self_of_nhds
  intro hz
  rw [hz,orderAt_eq_top.mpr (by rfl)] at he
  exact ENat.natCast_ne_top _ he.symm

theorem LocalEquation.diag_nonzero (h : LocalEquation z F c) : restrictDiagonal F ≠ 0 := by
  have he := h.value
  intro hz
  rw [hz,orderAt_eq_top.mpr (by rfl)] at he
  exact ENat.natCast_ne_top _ he.symm

theorem LocalEquation.diag_ord (h : LocalEquation z F c) : ord (restrictDiagonal F) z = c z z := by
  rw [ord,h.value,ENat.toNat_coe]

theorem LocalEquation.mul (h : LocalEquation z F c) (k : LocalEquation z G d) :
    LocalEquation z (F*G) (c+d) := by
  refine ⟨h.continuous.mul k.continuous,fun x => (h.vertical x).mul (k.vertical x),
    h.diagonal.mul k.diagonal,?_,?_⟩
  · filter_upwards [h.orders,k.orders] with q hf hg
    rw [Pi.mul_apply,order_mul (h.vertical _) (k.vertical _),hf,hg,
      Pi.add_apply,Pi.add_apply,Nat.cast_add]
  change orderAt (restrictDiagonal F * restrictDiagonal G) z = _
  rw [order_mul h.diagonal k.diagonal,h.value,k.value,Pi.add_apply,Pi.add_apply,Nat.cast_add]

theorem local_unit (z : ℍ) : LocalEquation z 1 0 := by
  have ho (x : ℍ) : orderAt (1 : ℍ → ℂ) x = (↑(0:ℕ) : ℕ∞) := by
    rw [Nat.cast_zero,orderAt_of_ne_zero (by simp)]
  exact ⟨continuous_const,fun _ => mdifferentiable_const,mdifferentiable_const,
    Eventually.of_forall fun q => ho q.2,ho z⟩

theorem LocalEquation.pow (h : LocalEquation z F c) (n : ℕ) :
    LocalEquation z (F ^ n) (n • c) := by
  induction n with
  | zero =>
    rw [pow_zero,zero_smul]
    exact local_unit _
  | succ n ih =>
    rw [pow_succ,succ_nsmul]
    exact ih.mul h

theorem local_linear (hn : Free N) (hp : MDiff p) (hz : SimpleGraph N p) (z : ℍ) :
    LocalEquation z (localFactor N p z)
      (fun x y => if SameLevel N (p x) y then 1 else 0) := by
  refine ⟨localFactor_continuous N hp.continuous z,localFactor_md N p z,?_,?_,?_⟩
  · unfold restrictDiagonal
    by_cases h : SameLevel N (p z) z
    · simp only [localFactor,if_pos h,gap]
      exact UpperHalfPlane.mdifferentiable_coe.sub (UpperHalfPlane.mdifferentiable_coe.comp
        ((mdifferentiable_smul (g := localLift N p z) (by simp)).comp hp))
    simp only [localFactor,if_neg h,Pi.one_apply]
    exact mdifferentiable_const
  · filter_upwards [localFactor_order hn hp.continuous z] with q hq
    rw [hq]
    split <;> simp
  unfold restrictDiagonal
  by_cases h : SameLevel N (p z) z
  · simp only [localFactor,if_pos h,Nat.cast_one]
    exact hz _ _ (localLift_spec h).1 (localLift_spec h).2
  simp only [localFactor,if_neg h,Pi.one_apply,Nat.cast_zero]
  exact orderAt_of_ne_zero one_ne_zero

variable {κ : Type} [Fintype κ]

theorem LocalEquation.prod (s : Finset κ) {f : κ → ℍ → ℍ → ℂ} {a : κ → ℍ → ℍ → ℕ}
    (h : ∀ i, LocalEquation z (f i) (a i)) :
    LocalEquation z (∏ i ∈ s, f i) (∑ i ∈ s, a i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty,sum_empty]
    exact local_unit _
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi]
    exact (h i).mul ih

theorem local_equation (hn : Free N) {p : ℍ → κ → ℍ} (m : κ → ℕ)
    (hp : ∀ r, MDiff (fun x => p x r))
    (hs : ∀ r, m r ≠ 0 → SimpleGraph N (fun x => p x r)) (z : ℍ) :
    ∃ F, LocalEquation z F (fun x y => hits N (p x) m y) := by
  let a := fun r x y => if SameLevel N (p x r) y then m r else 0
  have h (r : κ) : ∃ f, LocalEquation z f (a r) := by
    by_cases hr : m r = 0
    · have e : a r = 0 := by ext; simp [a,hr]
      rw [e]
      exact ⟨_,local_unit _⟩
    let b := fun x y => if SameLevel N (p x r) y then 1 else (0:ℕ)
    have e : a r = m r • b := by
      funext x y
      simp only [a,b,Pi.smul_apply,smul_eq_mul]
      split <;> simp
    rw [e]
    exact ⟨_,(local_linear hn (hp r) (hs r hr) z).pow _⟩
  choose f hf using h
  have e : (fun x y => hits N (p x) m y) = ∑ r, a r := by
    funext x y
    simp only [Finset.sum_apply,hits,a]
  rw [e]
  exact ⟨_,LocalEquation.prod _ hf⟩

end
end HqqPT.Pic

end

-- Twists.Pic.Pull
section

/-! Pullback of an arbitrary weak function by a positive integral matrix.
All the transformations will be considered on a common deeper level. -/
namespace HqqPT.Pic
open Modular Modular.HqqCM UpperHalfPlane LaurentSeries Matrix Function.Periodic Curve
open scoped LaurentSeries MatrixGroups Manifold

noncomputable section

variable {N L : ℕ} {A : MatInt} {f : ℍ → ℂ}

theorem change_level (hA : 0 < A.det) (hL : N * A.det.natAbs ∣ L)
    (γ : SL(2,ℤ)) (hγ : HqqTwin.CM.red L γ = 1) :
    ∃ η : SL(2,ℤ), HqqTwin.CM.red N η = 1 ∧ A * γ.val = η.val * A := by
  have hm : reduce L (γ.val - 1) = 0 := by
    rw [map_sub,map_one,sub_eq_zero]
    exact hγ
  obtain ⟨V,hV⟩ := reduce_eq_zero_iff.mp hm
  obtain ⟨k,hk⟩ := hL
  let U := (k:ℤ) • (A * V * A.adjugate)
  let B := (N:ℤ) • U + (1:MatInt)
  have he : A * γ.val = B * A := by
    have hγ' : γ.val = (L:ℤ) • V + (1:MatInt) := sub_eq_iff_eq_add.mp hV
    have hl : (L:ℤ) = (N:ℤ)*A.det*k := by
      rw [hk]
      push_cast
      rw [abs_of_pos hA]
    rw [hγ',mul_add,mul_one,mul_smul_comm,hl]
    simp only [B,U,add_mul,one_mul,smul_mul_assoc,mul_assoc,adjugate_mul,
      mul_smul_comm,mul_one,smul_smul]
    rw [mul_comm A.det (k:ℤ)]
  have hb : B.det = 1 := by
    have h := congrArg Matrix.det he
    rw [det_mul,det_mul,γ.det_coe,mul_one] at h
    exact mul_right_cancel₀ hA.ne' (h.symm.trans (one_mul _).symm)
  refine ⟨⟨B,hb⟩,?_,he⟩
  change reduce N B = 1
  rw [show B = (N:ℤ) • U + (1:MatInt) from rfl,map_add,
    (reduce_eq_zero_iff.mpr ⟨U,rfl⟩),map_one,zero_add]

theorem level_action (hA : 0 < A.det) (hL : N * A.det.natAbs ∣ L)
    (γ : SL(2,ℤ)) (hγ : HqqTwin.CM.red L γ = 1) (z : ℍ) :
    SameLevel N (moebiusAct A z) (moebiusAct A (γ • z)) := by
  obtain ⟨η,hη,e⟩ := change_level hA hL γ hγ
  refine ⟨η,hη,?_⟩
  rw [← moebiusAct_coe_mul η hA,← e,moebiusAct_mul _ (by rw [γ.det_coe]; decide),
    moebiusAct_coe]

variable [NeZero N] [NeZero L]

theorem triangle_series {m : ℕ} (hZ : A ∈ heckeReps m) (hL : N*m ∣ L)
    (F : QSeriesFunction N) :
    ∃ G : QSeriesFunction L, ∀ z, F (moebiusAct A z) = G z := by
  obtain ⟨a,b,d,ha,hb,rfl,rfl⟩ := mem_heckeReps.mp hZ
  obtain ⟨k,hk⟩ := hL
  let e := a*k
  have he : N*(e*d) = L := by rw [hk]; unfold e; ring
  have hp : 0 < e := by
    have h := NeZero.pos L
    rw [← he] at h
    exact Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_left h)
  letI : NeZero (e*a) := ⟨(Nat.mul_pos hp ha).ne'⟩
  let c := ZMod.stdAddChar.val_isUnit (e * (b:ℤ) : ZMod L)
  let s := LaurentSeries.rescale c.unit F.series
  let Z : MatInt := !![(a:ℤ),(b:ℤ);0,(d:ℤ)]
  have h : HasQExpansion L (fun z => F (moebiusAct Z z)) (substXPow (e*a) s) := by
    intro z
    rw [hasSum_substXPow_iff]
    refine (F.hasQExpansion (moebiusAct Z z)).congr_fun fun j => ?_
    rw [show Z = _ from rfl,qParam_moebiusAct_upperTriangular ha he,mul_zpow]
    symm
    change F.series.coeff j * ((c.unit.val) ^ j * _) =
      (↑(c.unit ^ j) * F.series.coeff j) * _
    rw [Units.val_zpow_eq_zpow_val]
    ring
  exact ⟨h.toQSeriesFunction,fun _ => rfl⟩

theorem pull_mem (hf : f ∈ functions N) (hA : 0 < A.det)
    (hL : N * A.det.natAbs ∣ L) : f ∘ moebiusAct A ∈ functions L := by
  have h := mem_functions.mp hf
  apply weak_zero
  · intro γ hγ z
    obtain ⟨η,hη,e⟩ := level_action hA hL γ hγ z
    simp only [Function.comp_apply,← e,h.invariant η hη,zpow_zero,one_mul]
  intro γ
  have hd : (A*γ.val).det = A.det := by rw [det_mul,γ.det_coe,mul_one]
  obtain ⟨Z,hZ,η,e⟩ : ∃ Z ∈ heckeReps A.det.natAbs, ∃ η : SL(2,ℤ),
      A * γ.val = η.val * Z := exists_eq_mul_heckeReps (by omega) (by omega)
  obtain ⟨F,hF⟩ := h.expansion η
  obtain ⟨G,hG⟩ := triangle_series hZ hL F
  refine ⟨G,fun z => ?_⟩
  rw [Function.comp_apply,← moebiusAct_coe γ,← moebiusAct_mul _
    (by rw [γ.det_coe];decide),e,moebiusAct_coe_mul η (det_pos_of_mem_heckeReps hZ),
    hF,zpow_zero,one_mul,hG]

theorem functions_raise (hf : f ∈ functions N) (h : N ∣ L) : f ∈ functions L := by
  have hi : moebiusAct (1:MatInt) = id := funext fun z => (IsIsogeny.refl z).2
  simpa only [hi,Function.comp_id] using
    pull_mem (A := 1) (L := L) hf (by simp) (by simpa using h)

end
end HqqPT.Pic

end

-- Twists.Pic.Maximum
section

/-! A comparison principle for a family on the upper half-plane.
It is applied where several simple moving sheets can coincide at
the central parameter. The comparison of interior orders is required
only off that central parameter. -/
namespace HqqPT.Pic
open Modular UpperHalfPlane Curve Filter Topology Metric Set
open scoped Manifold ContDiff

noncomputable section

variable {f g : ℍ → ℂ} {z : ℍ} {r C : ℝ}

theorem in_halfplane {a : ℂ} (hr : r < z.im) (ha : dist a (z:ℂ) ≤ r) : 0 < a.im := by
  have h := (le_abs_self _).trans (Complex.abs_im_le_norm ((z:ℂ)-a))
  rw [← dist_eq_norm,dist_comm,Complex.sub_im] at h
  have hx : z.im - a.im < z.im := lt_of_le_of_lt (h.trans ha) hr
  linarith

theorem ball_comparison (hf : MDiff f) (hg : MDiff g) (hr : 0 < r) (hi : r < z.im)
    (ho : ∀ w : ℍ, dist (w:ℂ) z ≤ r → orderAt g w ≤ orderAt f w)
    (hb : ∀ w : ℍ, dist (w:ℂ) z = r → g w ≠ 0 ∧ ‖f w / g w‖ ≤ C)
    (w : ℍ) (hw : dist (w:ℂ) z < r) : ‖f w‖ ≤ C * ‖g w‖ := by
  let K := {w : ℍ | dist (w:ℂ) z ≤ r}
  obtain ⟨u,hu⟩ := exists_forall_eq_mul_of_orderAt_le (K := K)
    (fun w _ => hf.contMDiff w) (fun w _ => hg.contMDiff w) ho
  have hd : DifferentiableOn ℂ (u ∘ ofComplex) (closedBall (z:ℂ) r) := by
    intro y hy
    have h := in_halfplane hi (mem_closedBall.mp hy)
    have e : (ofComplex y : ℂ) = y := by rw [ofComplex_apply_of_im_pos h]
    have hm : ofComplex y ∈ K := by
      change dist (ofComplex y : ℂ) (z:ℂ) ≤ r
      rwa [e]
    have ht := UpperHalfPlane.mdifferentiableAt_iff.mp
      ((hu _ hm).1.mdifferentiableAt (by simp))
    rw [e] at ht
    exact ht.differentiableWithinAt
  have hn (y : ℂ) (hy : y ∈ frontier (ball (z:ℂ) r)) : ‖(u ∘ ofComplex) y‖ ≤ C := by
    have h := mem_sphere.mp (frontier_ball_subset_sphere hy)
    have e : (ofComplex y : ℂ) = y := by
      rw [ofComplex_apply_of_im_pos (in_halfplane hi h.le)]
    have hev : dist (ofComplex y : ℂ) z = r := by rw [e,h]
    obtain ⟨hne,hb'⟩ := hb _ hev
    rw [(hu _ hev.le).2,mul_comm, mul_div_cancel_right₀ _ hne] at hb'
    exact hb'
  have he := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    (hd.diffContOnCl_ball subset_rfl) hn (subset_closure (mem_ball.mpr hw))
  rw [Function.comp_apply,ofComplex_apply] at he
  rw [(hu w hw.le).2,norm_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right he (norm_nonneg _)

variable {F G : ℍ → ℍ → ℂ}

theorem uniform_boundary (hF : Continuous (Function.uncurry F))
    (hG : Continuous (Function.uncurry G)) (hi : r < z.im)
    (hn : ∀ w : ℍ, dist (w:ℂ) z = r → G z w ≠ 0) :
    ∃ C : ℝ, ∀ᶠ x in 𝓝 z, ∀ w : ℍ, dist (w:ℂ) z = r →
      G x w ≠ 0 ∧ ‖F x w / G x w‖ ≤ C := by
  let S := sphere (z:ℂ) r
  let f := fun q : ℍ × ℂ => F q.1 (ofComplex q.2)
  let g := fun q : ℍ × ℂ => G q.1 (ofComplex q.2)
  have hc : IsCompact S := isCompact_sphere _ _
  have h (y : ℂ) (hy : y ∈ S) :
      ContinuousAt (f / g) (z,y) ∧ ContinuousAt g (z,y) ∧ g (z,y) ≠ 0 := by
    have hpos := in_halfplane hi (mem_sphere.mp hy).le
    have he : g (z,y) ≠ 0 := hn _ (by
      rw [ofComplex_apply_of_im_pos hpos]
      exact mem_sphere.mp hy)
    have hmap : ContinuousAt (fun q : ℍ × ℂ => (q.1, ofComplex q.2)) (z,y) :=
      continuousAt_fst.prodMk
        ((mdifferentiableAt_ofComplex hpos).continuousAt.comp continuousAt_snd)
    have hf : ContinuousAt f (z,y) := hF.continuousAt.comp hmap
    have hg : ContinuousAt g (z,y) := hG.continuousAt.comp hmap
    exact ⟨hf.div hg he,hg,he⟩
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn
    (show ContinuousOn (fun y => (f / g) (z,y)) S from
      fun y hy => ((h y hy).1.comp (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt)
  have he : ∀ᶠ x in 𝓝 z, ∀ y ∈ S,
      g (x,y) ≠ 0 ∧ ‖(f / g) (x,y)‖ ≤ C+1 := by
    apply hc.eventually_forall_of_forall_eventually
    intro y hy
    obtain ⟨hfg,hg,hgn⟩ := h _ hy
    have lt : ‖(f / g) (z,y)‖ < C+1 :=
      lt_of_le_of_lt (hC _ hy) (lt_add_one _)
    exact (hg.eventually_ne hgn).and ((hfg.norm.eventually (Iio_mem_nhds lt)).mono
      fun _ h => le_of_lt h)
  refine ⟨C+1,he.mono fun x hx w hw => ?_⟩
  have h' := hx w (mem_sphere.mpr hw)
  simpa only [Pi.div_apply,f,g,ofComplex_apply] using h'

theorem small_sphere (hg : MDiff g) (hn : g ≠ 0)
    {U : Set ℍ} (hu : U ∈ 𝓝 z) :
    ∃ r : ℝ, 0 < r ∧ r < z.im ∧
      (∀ y : ℍ, dist (y:ℂ) z ≤ r → y ∈ U) ∧
      ∀ y : ℍ, dist (y:ℂ) z = r → g y ≠ 0 := by
  have h0 := (typical_ne hg hn).filter_mono (nhdsNE_le_codiscrete z)
  rw [eventually_nhdsWithin_iff] at h0
  have h : ∀ᶠ y in 𝓝 (z:ℂ), ofComplex y ∈ U ∧
      (ofComplex y ≠ z → g (ofComplex y) ≠ 0) := by
    rw [← isOpenEmbedding_coe.map_nhds_eq,eventually_map]
    simpa only [ofComplex_apply,mem_compl_iff,mem_singleton_iff] using
      (show ∀ᶠ y in 𝓝 z, y ∈ U ∧ (y ∈ ({z} : Set ℍ)ᶜ → g y ≠ 0) from
        (eventually_mem_set.mpr hu).and h0)
  obtain ⟨r,hr,e⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h
  let d := min r (z.im/2)
  have hd : 0 < d := lt_min hr (half_pos z.im_pos)
  have h' (y : ℍ) (hy : dist (y:ℂ) z ≤ d) : y ∈ U ∧ (y ≠ z → g y ≠ 0) := by
    have hy' : (y:ℂ) ∈ closedBall (z:ℂ) r := mem_closedBall.mpr (hy.trans (min_le_left _ _))
    simpa only [Set.mem_setOf_eq,ofComplex_apply] using e hy'
  refine ⟨d,hd,lt_of_le_of_lt (min_le_right ..) (half_lt_self z.im_pos),
      fun y hy => (h' _ hy).1,fun y hy => (h' _ hy.le).2 ?_⟩
  rintro rfl
  exact hd.ne (by simpa using hy)

theorem family_bound {n : ℕ}
    (hf : Continuous (Function.uncurry F)) (hg : Continuous (Function.uncurry G))
    (hF : ∀ x, MDiff (F x)) (hG : ∀ x, MDiff (G x)) (hn : G z ≠ 0)
    (ho : ∃ U ∈ 𝓝 z, ∀ᶠ x in 𝓝[≠] z, ∀ y ∈ U, orderAt (G x) y ≤ orderAt (F x) y)
    (hv : ∀ᶠ x in 𝓝[≠] z, Vanishes x n (F x) ∧ Vanishes x n (G x)) :
    ∃ C : ℝ, ∀ᶠ x in 𝓝[≠] z, ‖jet n (F x) x‖ ≤ C * ‖jet n (G x) x‖ := by
  obtain ⟨U,hU,he⟩ := ho
  obtain ⟨r,hr,hi,hu,hs⟩ := small_sphere (hG z) hn hU
  obtain ⟨C,hC⟩ := uniform_boundary hf hg hi hs
  have hm : ∀ᶠ x : ℍ in 𝓝 z, dist (x:ℂ) z < r :=
    UpperHalfPlane.mdifferentiable_coe.continuous.continuousAt
      (ball_mem_nhds (z:ℂ) hr)
  refine ⟨C,?_⟩
  filter_upwards [he,hv,hC.filter_mono nhdsWithin_le_nhds,hm.filter_mono nhdsWithin_le_nhds,
    typical_dj.filter_mono (nhdsNE_le_codiscrete z)] with x hx h' hb hin hd
  apply jet_bound (ordinary hd) (hF x) (hG x) h'.1 h'.2
  have hw : ∀ᶠ y : ℍ in 𝓝 x, dist (y:ℂ) z < r :=
    (UpperHalfPlane.mdifferentiable_coe.continuous.dist continuous_const).continuousAt
      (Iio_mem_nhds hin)
  exact (hw.filter_mono nhdsWithin_le_nhds).mono fun y hy =>
    ball_comparison (hF x) (hG x) hr hi (fun w h => hx w (hu w h)) hb y hy

end
end HqqPT.Pic

end

-- Twists.Pic.Restriction
section

/-! The first nonzero derivative in the direction normal to the diagonal.
Its coefficient varies as a weak modular function of the parameter. -/
namespace HqqPT.Pic
open UpperHalfPlane Modular Modular.HqqCM Curve Filter Topology Finset Module
open scoped MatrixGroups Manifold Classical

noncomputable section
variable {N L : ℕ} [NeZero N] [NeZero L] {a : ℤ} {s t : ℍ → Window N a}
variable {k : ℕ} {z : ℍ}

def evaluateFamily (s : ℍ → Window N a) (x : ℍ) : ℍ → ℂ := (s x).val

def normalJet (s : ℍ → Window N a) (k : ℕ) (x : ℍ) : ℂ := jet k (s x).val x

theorem evaluateFamily_md (s : ℍ → Window N a) (x : ℍ) :
    MDiff (evaluateFamily s x) := (mem_functions.mp (s x).prop.1).mdifferentiable

theorem evaluateFamily_cont (hs : SectionOver (functions L) s) :
    Continuous (Function.uncurry (evaluateFamily s)) := by
  let b := finBasis ℂ (Window N a)
  have eq : Function.uncurry (evaluateFamily s) =
      fun q : ℍ × ℍ => ∑ i, b.coord i (s q.1) * (b i).val q.2 := by
    funext q
    change (jetAt N a 0 q.2) (s q.1) = ∑ i, b.coord i (s q.1) • jetAt N a 0 q.2 (b i)
    simp only [← map_smul,← map_sum,Basis.coord_apply,b.sum_repr]
  rw [eq]
  refine continuous_finsetSum _ fun i _ => ?_
  exact ((mem_functions.mp (hs (b.coord i))).mdifferentiable.continuous.comp continuous_fst).mul
    ((mem_functions.mp (b i).prop.1).mdifferentiable.continuous.comp continuous_snd)

theorem normalJet_mem (hn : N ∣ L) (hs : SectionOver (functions L) s) (k : ℕ) :
    normalJet s k ∈ functions L := by
  have h : Operates (functions L) (jetAt N a k) := by
    apply operates_of_constant
    intro f
    exact section_scalar.mpr (functions_raise (jet_mem f.prop.1 k) hn)
  exact section_scalar.mp (h hs)

theorem normalJet_md (hn : N ∣ L) (hs : SectionOver (functions L) s) (k : ℕ) :
    MDiff (normalJet s k) := (mem_functions.mp (normalJet_mem hn hs k)).mdifferentiable

theorem some_jet (h : ∀ x, (s x).val ≠ 0) :
    ∃ k, normalJet s k ≠ 0 := by
  obtain ⟨z,hz⟩ := typical_exists typical_dj
  have he : orderAt (s z).val z = (ord (s z).val z : ℕ∞) :=
    (ENat.natCast_toNat (order_finite (evaluateFamily_md s z) (h z) z)).symm
  exact ⟨_,fun e => jet_detect (ordinary hz) (evaluateFamily_md s z) he (congrFun e z)⟩

theorem first_jet (hn : N ∣ L) (hs : SectionOver (functions L) s)
    (h : ∀ x, (s x).val ≠ 0) :
    ∃ k : ℕ, normalJet s k ≠ 0 ∧ ∀ᶠ x in codiscrete ℍ, orderAt (s x).val x = k := by
  let k := Nat.find (some_jet h)
  have hk : normalJet s k ≠ 0 := Nat.find_spec (some_jet h)
  refine ⟨k,hk,?_⟩
  filter_upwards [typical_dj,typical_ne (normalJet_md hn hs k) hk] with x hx he
  have hf : MDiff (s x).val := evaluateFamily_md s x
  have hv : Vanishes x k (s x).val := by
    rw [vanish_jets (ordinary hx) hf]
    intro i hi
    have hi' : normalJet s i = 0 := by
      by_contra hi'
      exact (not_le_of_gt hi) (Nat.find_min' (some_jet h) hi')
    exact congrFun hi' x
  refine le_antisymm ?_ hv
  have hn' : ¬ Vanishes x (k+1) (s x).val :=
    fun h' => he ((vanish_jets (ordinary hx) hf).mp h' k (Nat.lt_succ_self k))
  have ht := lt_of_not_ge (show ¬ (↑(k+1:ℕ) : ℕ∞) ≤ orderAt (s x).val x from hn')
  have e := ENat.natCast_toNat ht.ne_top
  rw [← e] at ht ⊢
  exact Nat.cast_le.mpr (Nat.le_of_lt_succ (Nat.cast_lt.mp ht))

variable {F G : ℍ → ℍ → ℂ} {c d : ℍ → ℍ → ℕ}

def Nearby (F G : ℍ → ℍ → ℂ) (z : ℍ) : Prop :=
  ∃ U ∈ 𝓝 z, ∀ᶠ x in 𝓝[≠] z, ∀ y ∈ U, orderAt (F x) y = orderAt (G x) y

theorem Nearby.symm (h : Nearby F G z) : Nearby G F z := by
  obtain ⟨U,hU,he⟩ := h
  exact ⟨U,hU,he.mono fun x hx y hy => (hx y hy).symm⟩

theorem Nearby.diagonal (h : Nearby F G z) :
    ∀ᶠ x in 𝓝[≠] z, orderAt (F x) x = orderAt (G x) x := by
  obtain ⟨U,hU,he⟩ := h
  filter_upwards [he,mem_nhdsWithin_of_mem_nhds hU] with x hx hu
  exact hx x hu

theorem Nearby.uncorrected (h : Nearby (F * evaluateFamily s) (G * evaluateFamily t) z)
    (hf : LocalEquation z F c) (hg : LocalEquation z G d) :
    ∀ᶠ x in 𝓝[≠] z, orderAt (s x).val x = orderAt (t x).val x := by
  filter_upwards [h.diagonal,
    (typical_ne hf.diagonal hf.diag_nonzero).filter_mono (nhdsNE_le_codiscrete z),
    (typical_ne hg.diagonal hg.diag_nonzero).filter_mono (nhdsNE_le_codiscrete z)]
    with x he h₁ h₂
  rw [Pi.mul_apply,Pi.mul_apply,order_mul (hf.vertical _) (evaluateFamily_md s _),
    order_mul (hg.vertical _) (evaluateFamily_md t _),
    orderAt_of_ne_zero (show F x x ≠ 0 from h₁),
    orderAt_of_ne_zero (show G x x ≠ 0 from h₂),zero_add,zero_add] at he
  exact he

theorem LocalEquation.product_ne (hf : LocalEquation z F c) (hs : (s z).val ≠ 0) :
    (F * evaluateFamily s) z ≠ 0 := by
  obtain ⟨x,hx,hy⟩ := typical_exists ((typical_ne (hf.vertical z) hf.nonzero).and
    (typical_ne (evaluateFamily_md s z) hs))
  exact fun eq => mul_ne_zero hx hy (congrFun eq x)

theorem Nearby.inequality (hn : N ∣ L)
    (hs : SectionOver (functions L) s) (ht : SectionOver (functions L) t)
    (h : Nearby (F * evaluateFamily s) (G * evaluateFamily t) z)
    (hf : LocalEquation z F c) (hg : LocalEquation z G d) (ht' : (t z).val ≠ 0)
    (hv : ∀ᶠ x in 𝓝[≠] z, Vanishes x k (s x).val ∧ Vanishes x k (t x).val) :
    orderAt (restrictDiagonal G * normalJet t k) z ≤
      orderAt (restrictDiagonal F * normalJet s k) z := by
  obtain ⟨U,hU,he⟩ := h
  have hc : Continuous (Function.uncurry (F * evaluateFamily s)) :=
    hf.continuous.mul (evaluateFamily_cont hs)
  have hd : Continuous (Function.uncurry (G * evaluateFamily t)) :=
    hg.continuous.mul (evaluateFamily_cont ht)
  obtain ⟨C,hC⟩ := family_bound (n := k) hc hd
    (fun x => (hf.vertical x).mul (evaluateFamily_md s x))
    (fun x => (hg.vertical x).mul (evaluateFamily_md t x))
    (hg.product_ne ht')
    ⟨U,hU,he.mono fun x hx y hy => (hx y hy).ge⟩
    (hv.mono fun x hx => ⟨hx.1.scale (evaluateFamily_md s x) (hf.vertical x),
      hx.2.scale (evaluateFamily_md t x) (hg.vertical x)⟩)
  refine order_of_bound (hf.diagonal.mul (normalJet_md hn hs k))
    (hg.diagonal.mul (normalJet_md hn ht k)) (C := C) ?_
  filter_upwards [hv,hC,typical_dj.filter_mono (nhdsNE_le_codiscrete z)] with x hx hbound hx'
  rw [Pi.mul_apply,Pi.mul_apply,
    jet_leading (ordinary hx') (hf.vertical _) (evaluateFamily_md s _) hx.1,
    jet_leading (ordinary hx') (hg.vertical _) (evaluateFamily_md t _) hx.2] at hbound
  exact hbound

end
end HqqPT.Pic

end

-- Twists.Pic.Specialize
section

/-! Specialization of the interpolating family to the diagonal.
The signed intersection formula holds at the ramified fibres as well. -/

namespace HqqPT.Pic
open UpperHalfPlane Modular Modular.HqqCM Curve Filter Topology Finset
open scoped MatrixGroups Manifold Classical

noncomputable section
variable {ι β : Type} [Fintype ι] [Fintype β] {N L : ℕ} [NeZero N] [NeZero L]
variable {M : Motion N L ι β} {m m' : ι × β → ℕ} {w z : ℍ} {d k : ℕ}
variable {s t : ℍ → Space N ι d}

def effect (M : Motion N L ι β) (m m' : ι × β → ℕ) (w x y : ℍ) : ℕ :=
  hits N (M.p x) m y + hits N (M.p w) m' y

def orderCorrection (M : Motion N L ι β) (m m' : ι × β → ℕ) (w : ℍ) :=
  effect M (m' - m) (m - m') w

theorem effect_balance (M : Motion N L ι β) (m m' : ι × β → ℕ) (w x y : ℍ) :
    orderCorrection M m m' w x y + effect M m m' w x y =
    orderCorrection M m' m w x y + effect M m' m w x y := by
  have e : (fun r => (m'-m) r + m r) = fun r => (m-m') r + m' r := by
    funext r
    rw [Pi.sub_apply,Pi.sub_apply]
    omega
  unfold orderCorrection effect
  rw [add_add_add_comm,add_add_add_comm (hits N (M.p x) (m-m') y),
    hits_add,hits_add,hits_add,hits_add,e]

def Transverse (M : Motion N L ι β) (m m' : ι × β → ℕ) : Prop :=
  ∀ r, m r ≠ m' r → SimpleGraph N (fun x => M.p x r)

theorem Transverse.swap (h : Transverse M m m') : Transverse M m' m :=
  fun r he => h r he.symm

theorem Transverse.equation (h : Transverse M m m') (hN : Free N) (w z : ℍ) :
    ∃ F, LocalEquation z F (orderCorrection M m m' w) := by
  obtain ⟨F,hF⟩ := local_equation hN (p := M.p) (m'-m) M.md (fun r hr =>
    h r fun e => hr (by rw [Pi.sub_apply,e,tsub_self])) z
  obtain ⟨G,hG⟩ := local_equation hN (p := fun _ => M.p w) (m-m')
    (fun _ => mdifferentiable_const) (fun r _ => simple_const N (M.p w r)) z
  exact ⟨_,hF.mul hG⟩

variable {F G : ℍ → ℍ → ℂ}

theorem Partners.nearby (h : Partners M m m' d w s t)
    (hf : LocalEquation z F (orderCorrection M m m' w))
    (hg : LocalEquation z G (orderCorrection M m' m w)) :
    Nearby (F * evaluateFamily s) (G * evaluateFamily t) z := by
  have he := hf.orders.and hg.orders
  rw [nhds_prod_eq] at he
  obtain ⟨U,hU,V,hV,hUV⟩ := Filter.mem_prod_iff.mp he
  refine ⟨V,hV,?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds hU,
    (M.away w).filter_mono (nhdsNE_le_codiscrete z)] with x hx he
  intro y hy
  have hxy := hUV (show (x,y) ∈ U ×ˢ V from ⟨hx,hy⟩)
  have a : orderAt (F x) y = orderCorrection M m m' w x y := hxy.1
  have b : orderAt (G x) y = orderCorrection M m' m w x y := hxy.2
  have e : orderAt (evaluateFamily s x) y = effect M m m' w x y := h.orders_exact he.1 he.2 y
  have e' : orderAt (evaluateFamily t x) y = effect M m' m w x y := h.swap.orders_exact he.1 he.2 y
  rw [Pi.mul_apply,Pi.mul_apply,order_mul (hf.vertical _) (evaluateFamily_md s _),
    order_mul (hg.vertical _) (evaluateFamily_md t _),a,b,e,e',← Nat.cast_add,← Nat.cast_add,
    effect_balance]

theorem Partners.diagonal (h : Partners M m m' d w s t) (hN : Free N)
    (ht : Transverse M m m') :
    ∀ᶠ x in codiscrete ℍ, orderAt (s x).val x = orderAt (t x).val x := by
  rw [eventually_codiscrete_iff_forall_eventually_nhdsNE]
  intro z
  obtain ⟨F,hf⟩ := ht.equation hN w z
  obtain ⟨G,hg⟩ := ht.swap.equation hN w z
  exact (h.nearby hf hg).uncorrected hf hg

theorem Partners.signed_jet (h : Partners M m m' d w s t) (hL : N ∣ L)
    (hN : Free N) (ht : Transverse M m m') (hs : normalJet s k ≠ 0)
    (hu : normalJet t k ≠ 0)
    (hv : ∀ᶠ x in codiscrete ℍ, Vanishes x k (s x).val ∧ Vanishes x k (t x).val) (z : ℍ) :
    signedOrder (normalJet s k) (normalJet t k) z =
      (effect M m m' w z z : ℤ) - effect M m' m w z z := by
  obtain ⟨F,hf⟩ := ht.equation hN w z
  obtain ⟨G,hg⟩ := ht.swap.equation hN w z
  have he := h.nearby hf hg
  have hz := hv.filter_mono (nhdsNE_le_codiscrete z)
  have ha := he.inequality hL h.left.1.1 h.right.1.1 hf hg (h.swap.nonzero z) hz
  have hb := he.symm.inequality hL h.right.1.1 h.left.1.1 hg hf (h.nonzero z)
    (hz.mono fun _ hx => hx.symm)
  have e : ord (restrictDiagonal F * normalJet s k) z = ord (restrictDiagonal G * normalJet t k) z :=
    congrArg ENat.toNat (le_antisymm hb ha)
  rw [ord_mul hf.diagonal (normalJet_md hL h.left.1.1 k) hf.diag_nonzero hs,
    ord_mul hg.diagonal (normalJet_md hL h.right.1.1 k) hg.diag_nonzero hu,
    hf.diag_ord,hg.diag_ord] at e
  have eb := effect_balance M m m' w z z
  unfold signedOrder
  omega

def Represents (L : ℕ) (a : ℍ → ℤ) : Prop :=
  ∃ f ∈ functions L, ∃ g ∈ functions L, f ≠ 0 ∧ g ≠ 0 ∧ signedOrder f g = a

theorem Partners.restrict (h : Partners M m m' d w s t) (hL : N ∣ L)
    (hN : Free N) (ht : Transverse M m m') :
    Represents L (fun z => (effect M m m' w z z : ℤ) - effect M m' m w z z) := by
  obtain ⟨k,hs,he⟩ := first_jet hL h.left.1.1 h.nonzero
  have eq := h.diagonal hN ht
  have hv : ∀ᶠ x in codiscrete ℍ, Vanishes x k (s x).val ∧ Vanishes x k (t x).val := by
    filter_upwards [he,eq] with x hx heq
    exact ⟨hx.ge,(heq.symm.trans hx).ge⟩
  have hu : normalJet t k ≠ 0 := by
    obtain ⟨x,hx,hg,hd⟩ := typical_exists (he.and (eq.and typical_dj))
    exact fun e => jet_detect (ordinary hd) (evaluateFamily_md t x)
      (hg.symm.trans hx) (congrFun e x)
  exact ⟨_,normalJet_mem hL h.left.1.1 k,_,normalJet_mem hL h.right.1.1 k,hs,hu,
    funext (h.signed_jet hL hN ht hs hu hv)⟩

theorem specialization (hL : N ∣ L) (hN : Free N) (ht : Transverse M m m')
    (hm : ∀ r, m r + m' r = d) (h : M.ObstructionFree m) (h' : M.ObstructionFree m') :
    ∀ᶠ w in codiscrete ℍ,
      Represents L (fun z => (effect M m m' w z z : ℤ) - effect M m' m w z z) := by
  filter_upwards [partners_exist hm h h'] with w hw
  obtain ⟨s,t,hst⟩ := hw
  exact hst.restrict hL hN ht

end
end HqqPT.Pic

end
