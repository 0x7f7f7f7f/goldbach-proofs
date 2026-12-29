import Mathlib
import Conjectures.TriangleLogSaving.Uh03

/-!
For any proposed set of radii we seek a probability table annihilating the
first few radial derivatives and many moments of the logarithmic frequency.
A separating functional would give a family of polynomials in the frequency
whose signs on the lattice alternate with the row number.

Every linear projection of the family has few sign changes. Averaging over
directions gives a long block of rows with nearly identical normalized
polynomials in a weighted L² norm. A derivative estimate transfers this
closeness to a sampling inequality. The lattice supplies samples of both
parities in every interval, contradicting normalization on the block.

For arbitrarily large table sizes a short orbit approximates the required
phases. Binomial and exponential tails then bound the reading uniformly in
the real parameter, with any prescribed polynomial saving.
-/

/- Sign changes of exponential polynomials with positive bases -/

noncomputable section
namespace Conjectures.TriangleLogSaving.RadialCut
open Finset
open scoped Classical
variable {n k m : ℕ} {f g : ℕ → ℝ} {r : ℝ}


def changes (f : ℕ → ℝ) (n : ℕ) :=
  ((range n).filter (fun i => f i * f (i+1) < 0)).card

def Zig (f : ℕ → ℝ) (k : ℕ) :=
  ∃ x : ℕ → ℕ, ∀ i < k, x i < x (i+1) ∧ f (x i) * f (x (i+1)) < 0

def Ends (f : ℕ → ℝ) (k n : ℕ) :=
  ∃ x : ℕ → ℕ, (∀ i < k, x i < x (i+1) ∧ f (x i) * f (x (i+1)) < 0) ∧
    x k ≤ n ∧ f (x k) ≠ 0

lemma Ends.extend (h : Ends f k n) (he : f n * f (n+1)<0) :
    Ends f (k+1) (n+1) := by
  obtain ⟨x,hx,hn,hne⟩ := h
  have hh : ∃ t, x k < t ∧ t ≤ n+1 ∧ f (x k) * f t < 0 := by
    by_cases ht : f (x k) * f (n+1)<0
    · exact ⟨n+1,by omega,le_rfl,ht⟩
    have hl : f (x k)*f n < 0 := by
      rcases mul_neg_iff.mp he with ⟨h1,h2⟩|⟨h1,h2⟩ <;>
        rcases lt_or_gt_of_ne hne with hh|hh
      · exact mul_neg_of_neg_of_pos hh h1
      · exact (ht (mul_neg_of_pos_of_neg hh h2)).elim
      · exact (ht (mul_neg_of_neg_of_pos hh h2)).elim
      · exact mul_neg_of_pos_of_neg hh h1
    have hne' : x k ≠ n := by
      intro heq
      rw [heq] at hl
      exact (mul_self_nonneg _).not_gt hl
    exact ⟨n,by omega,by omega,hl⟩
  obtain ⟨t,ht,ht',ht''⟩ := hh
  refine ⟨fun i => if i ≤ k then x i else t,?_,by simpa using ht',?_⟩
  · intro i hi
    by_cases h : i=k
    · subst i
      simpa using And.intro ht ht''
    simp only [ite_eq_left (show i ≤ k by omega),ite_eq_left (show i+1 ≤ k by omega)]
    exact hx i (by omega)
  · simp only [show ¬ k+1 ≤ k by omega,ite_false]
    intro heq
    rw [heq,mul_zero] at ht''
    exact lt_irrefl _ ht''

lemma zig_changes (f : ℕ → ℝ) (n : ℕ) : Zig f (changes f n) := by
  have step (m : ℕ) : changes f m = 0 ∨ Ends f (changes f m) m := by
    induction m with
    | zero => left;simp [changes]
    | succ m ih =>
      by_cases he : f m * f (m+1)<0
      · have hb : changes f (m+1)=changes f m + 1 := by
          simp [changes,range_add_one,filter_insert,he]
        rw [hb]
        right
        apply Ends.extend _ he
        rcases ih with hv|hv
        · rw [hv]
          exact ⟨fun _ => m,by simp,le_rfl,left_ne_zero_of_mul (ne_of_lt he)⟩
        · exact hv
      · have hb : changes f (m+1)=changes f m := by
          simp [changes,range_add_one,filter_insert,he]
        rw [hb]
        exact ih.imp_right fun ⟨x,hx,h1,h2⟩ => ⟨x,hx,h1.trans (Nat.le_succ _),h2⟩
  rcases step n with hv|⟨x,hx,_⟩
  · rw [hv]; exact ⟨id,by simp⟩
  · exact ⟨x,hx⟩


end Conjectures.TriangleLogSaving.RadialCut
end

noncomputable section
namespace Conjectures.TriangleLogSaving.RadialCut
open Finset
open scoped Classical
variable {n k m : ℕ} {f g : ℕ → ℝ} {r : ℝ}

def diff (r : ℝ) : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ) where
  toFun f n := f (n+1)-r*f n
  map_add' f g := by ext i; simp only [Pi.add_apply]; ring
  map_smul' c f := by ext i; simp; ring

lemma diff_at (r : ℝ) (f : ℕ → ℝ) (i : ℕ) : diff r f i = f (i+1)-r*f i := rfl

lemma crossed (hr : 0<r) {i j : ℕ} (h : i<j) (hs : f i * f j < 0) :
    ∃ t, i ≤ t ∧ t < j ∧ 0 < diff r f t * f j := by
  by_contra! hbad
  have hh (t : ℕ) (hl : i ≤ t) (hu : t ≤ j) : f t * f j < 0 := by
    induction t, hl using Nat.le_induction with
    | base => exact hs
    | succ t ht ih =>
      have he := hbad t ht hu
      rw [diff_at] at he
      nlinarith only [he,mul_neg_of_pos_of_neg hr (ih (by omega))]
  exact (mul_self_nonneg _).not_gt (hh j h.le le_rfl)

lemma Zig.diff (hr : 0<r) (h : Zig f (k+1)) : Zig (RadialCut.diff r f) k := by
  obtain ⟨x,hx⟩ := h
  have hh (i : ℕ) (hi : i<k+1) := crossed hr (hx i hi).1 (hx i hi).2
  choose! t ht hl hs using hh
  refine ⟨t,?_⟩
  intro i hi
  refine ⟨(hl i (by omega)).trans_le (ht (i+1) (by omega)),?_⟩
  have hu := mul_pos (hs i (by omega)) (hs (i+1) (by omega))
  have hv := (hx (i+1) (by omega)).2
  by_contra! hbad
  exact (mul_nonpos_of_nonneg_of_nonpos hbad hv.le).not_gt (by convert hu using 1;ring)


end Conjectures.TriangleLogSaving.RadialCut
end

noncomputable section
namespace Conjectures.TriangleLogSaving.RadialCut
open Finset
open scoped Classical
variable {n k m : ℕ} {f g : ℕ → ℝ} {r : ℝ}

abbrev Op := Module.End ℝ (ℕ → ℝ)
def productD : List ℝ → Op
  | [] => 1
  | r :: L => productD L * diff r

lemma commuteD (a b : ℝ) : Commute (diff a) (diff b) := by
  show diff a * diff b = diff b * diff a
  apply LinearMap.ext
  intro f
  funext n
  simp only [mul_apply_eq_comp,diff_at]
  ring

lemma commuteProd (r : ℝ) (L : List ℝ) : Commute (diff r) (productD L) := by
  induction L with
  | nil => exact Commute.one_right _
  | cons a L ih => exact ih.mul_right (commuteD _ _)

lemma productD_add (L J : List ℝ) : productD (L++J) = productD J * productD L := by
  induction L with
  | nil => simp [productD]
  | cons r L ih => rw [List.cons_append,productD,ih,productD,mul_assoc]

lemma productD_rep (k : ℕ) (r : ℝ) : productD (List.replicate k r) = (diff r)^k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ,productD,ih,pow_succ]

lemma Zig.truncate (h : Zig f n) (hk : k ≤ n) : Zig f k := by
  obtain ⟨x,hx⟩ := h
  exact ⟨x,fun i hi => hx i (hi.trans_le hk)⟩

lemma productD_bound {L : List ℝ} (h : ∀ a ∈ L, 0<a)
    (hz : productD L f=0) (n : ℕ) : changes f n ≤ L.length := by
  have hh (J : List ℝ) (g : ℕ → ℝ) (hp : ∀ a ∈ J, 0<a)
      (hg : productD J g=0) (he : Zig g (J.length+1)) : False := by
    induction J generalizing g with
    | nil =>
      change g=0 at hg
      obtain ⟨x,hx⟩ := he
      have := (hx 0 (by simp)).2
      simp [hg] at this
    | cons a J ih =>
      rw [List.length_cons] at he
      exact ih (diff a g) (fun b hb => hp b (List.mem_cons_of_mem _ hb)) hg
        (he.diff (hp a (by simp)))
  by_contra! hbad
  exact hh L f h hz ((zig_changes f n).truncate hbad)

def mode (r : ℝ) (k : ℕ) (i : ℕ) : ℝ := r^i * i.choose k

lemma mode_step (r : ℝ) (k : ℕ) :
    diff r (mode r (k+1)) = r • mode r k := by
  funext i
  simp only [diff_at,mode,Pi.smul_apply,smul_eq_mul,Nat.choose_succ_succ,Nat.cast_add,pow_succ]
  ring

lemma mode_dies (r : ℝ) (k : ℕ) : ((diff r)^(k+1)) (mode r k) = 0 := by
  induction k with
  | zero =>
    funext i
    simp [diff_at,mode,pow_succ,mul_comm]
  | succ k ih =>
    rw [pow_succ,mul_apply_eq_comp,mode_step,map_smul,ih,smul_zero]

lemma mode_dies_of_lt (r : ℝ) (hk : k < m) : ((diff r)^m) (mode r k)=0 := by
  obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le hk
  rw [hl,add_comm,pow_add,mul_apply_eq_comp,mode_dies,map_zero]



end Conjectures.TriangleLogSaving.RadialCut
end

noncomputable section
namespace Conjectures.TriangleLogSaving.RadialCut
open Finset
open scoped Classical
variable {n k m : ℕ} {f g : ℕ → ℝ} {r : ℝ}

def roots (m : ℕ) (L : List ℝ) : List ℝ := L.flatMap (fun x => List.replicate m x)

lemma roots_size (m : ℕ) (L : List ℝ) : (roots m L).length = L.length * m := by
  induction L with
  | nil => simp [roots]
  | cons a L ih =>
    simp only [roots,List.flatMap_cons,List.length_append,List.length_replicate,List.length_cons]
    unfold roots at ih
    rw [ih,add_mul,one_mul,add_comm]

lemma roots_pos {L : List ℝ} (h : ∀ a ∈ L, 0<a) (m : ℕ) : ∀ a ∈ roots m L, 0<a := by
  intro a ha
  obtain ⟨b,hb,h'⟩ := List.mem_flatMap.mp ha
  have he := (List.mem_replicate.mp h').2
  exact he.symm ▸ h b hb

lemma roots_kill {L : List ℝ} (hk : k < m) (hr : r ∈ L) :
    productD (roots m L) (mode r k) = 0 := by
  induction L with
  | nil => simp at hr
  | cons a L ih =>
    rw [show roots m (a::L) = List.replicate m a ++ roots m L by simp [roots],
      productD_add,productD_rep]
    rcases List.mem_cons.mp hr with h|h
    · subst a
      rw [mul_apply_eq_comp,mode_dies_of_lt r hk,map_zero]
    · rw [← ((commuteProd a (roots m L)).pow_left m).eq,mul_apply_eq_comp,ih h,map_zero]

theorem variation {P : Finset ℝ} (hp : ∀ a ∈ P, 0<a)
    (c : ℝ → ℕ → ℝ)
    (hf : ∀ i, f i = ∑ r ∈ P, ∑ k ∈ range m, c r k * mode r k i)
    (n : ℕ) : changes f n ≤ P.card*m := by
  have hh : f = ∑ r ∈ P, ∑ k ∈ range m, c r k • mode r k := by
    funext i
    rw [hf i,Finset.sum_apply]
    apply sum_congr rfl
    intro a _
    rw [Finset.sum_apply]
    rfl
  have hz : productD (roots m P.toList) f=0 := by
    rw [hh,map_sum]
    refine sum_eq_zero fun r hr => ?_
    rw [map_sum]
    refine sum_eq_zero fun k hk => ?_
    rw [map_smul,roots_kill (mem_range.mp hk) (mem_toList.mpr hr),smul_zero]
  have hv := productD_bound (roots_pos (fun a ha => hp a (mem_toList.mp ha)) m) hz n
  simpa only [roots_size,length_toList] using hv


end Conjectures.TriangleLogSaving.RadialCut
end

/- Integrating the effect of a reflection over the unit ball -/

noncomputable section
namespace Conjectures.TriangleLogSaving.RadialCut
open Finset MeasureTheory Metric
open scoped Classical RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {v w : E} {δ : ℝ} {m n : ℕ}


lemma ratios {f : ℕ → ℝ} {c : ℝ} (hm : 2 ≤ m*δ) (hc : 2*c ≤ 2-δ)
    (hr : ∀ i, f (i+2) = 2*c*f (i+1)-f i)
    (hn : ∀ i, f i≠0) : ∃ i ∈ range (m+2), f i * f (i+1)<0 := by
  by_contra! h
  let r (i : ℕ) := f (i+1)/f i
  have hp (i : ℕ) (hi : i < m+2) : 0 < r i := by
    have hu := lt_of_le_of_ne (h i (mem_range.mpr hi)) (mul_ne_zero (hn i) (hn (i+1))).symm
    rw [mul_comm] at hu
    exact (div_pos_iff.mpr (mul_pos_iff.mp hu))
  have hs (i : ℕ) : r (i+1)=2*c-(r i)⁻¹ := by
    unfold r
    rw [hr i,sub_div,inv_div,mul_div_cancel_right₀ _ (hn _)]
  have he (i : ℕ) (hi : i ≤ m) : r (i+1) ≤ 2-i*δ := by
    induction i with
    | zero =>
      rw [hs,Nat.cast_zero,zero_mul,sub_zero]
      have hd : 0 < δ := pos_of_mul_pos_right (by linarith : 0 < (m:ℝ)*δ) (by positivity)
      linarith [inv_pos.mpr (hp 0 (by omega))]
    | succ i ih =>
      have ha := hp (i+1) (by omega)
      have hb : 2 ≤ r (i+1)+(r (i+1))⁻¹ := by
        rw [← sub_le_iff_le_add',← one_div,le_div_iff₀ ha]
        nlinarith [sq_nonneg (r (i+1)-1)]
      rw [hs (i+1),Nat.cast_succ]
      nlinarith [ih (by omega)]
  linarith [he m le_rfl,hp (m+1) (by omega)]

lemma rotation (hv : ‖v‖=1) (hw : ‖w‖=1) :
    ∃ T : E ≃ₗᵢ[ℝ] E, T v=w ∧ T w=(2*⟪v,w⟫) • w - v := by
  let S := (ℝ ∙ (v-w))ᗮ.reflection
  let R := (ℝ ∙ w).reflection
  have hs : S v=w := Submodule.reflection_sub (hv.trans hw.symm)
  have ht : S w=v := by
    rw [← hs]
    exact Submodule.reflection_reflection _ _
  refine ⟨S.trans R,?_,?_⟩
  · rw [LinearIsometryEquiv.trans_apply,hs]
    exact Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self w)
  · rw [LinearIsometryEquiv.trans_apply,ht]
    unfold R
    rw [Submodule.reflection_singleton_apply,hw,real_inner_comm w v]
    simp
    module



end Conjectures.TriangleLogSaving.RadialCut
end

noncomputable section
namespace Conjectures.TriangleLogSaving.RadialCut
open Finset MeasureTheory Metric
open scoped Classical RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {v w : E} {δ : ℝ} {m n : ℕ}

def spin (T : E ≃ₗᵢ[ℝ] E) : ℕ → E ≃ₗᵢ[ℝ] E
  | 0 => LinearIsometryEquiv.refl ℝ E
  | i+1 => T.trans (spin T i)

def cross (v w : E) := {y : E | ⟪v,y⟫ * ⟪w,y⟫ < 0}

lemma spin_cover (hv : ‖v‖=1) (hw : ‖w‖=1) (hd : δ ≤ ‖v-w‖^2)
    (hm : 2 ≤ m*δ) :
    ∃ B : ℕ → E ≃ₗᵢ[ℝ] E, ∀ y : E, (∀ i, ⟪v,B i y⟫ ≠ 0) →
      y ∈ ⋃ i ∈ range (m+2), B i ⁻¹' cross v w := by
  obtain ⟨T,ht,hu⟩ := rotation hv hw
  refine ⟨fun i => (spin T i).symm,?_⟩
  intro y hy
  let f (i : ℕ) := ⟪spin T i v,y⟫
  have he (i : ℕ) : f (i+1) = ⟪spin T i w,y⟫ := by
    change ⟪spin T i (T v),y⟫ = _
    rw [ht]
  have hr (i : ℕ) : f (i+2) = 2*⟪v,w⟫*f (i+1)-f i := by
    rw [he (i+1),he i]
    change ⟪spin T i (T w),y⟫ = _
    rw [hu,map_sub,map_smul,inner_sub_left,real_inner_smul_left]
  have hn (i : ℕ) : f i ≠ 0 := by
    unfold f
    rw [LinearIsometryEquiv.inner_map_eq_flip]
    exact hy i
  have hc : 2*⟪v,w⟫ ≤ 2-δ := by
    rw [norm_sub_sq_real,hv,hw] at hd
    linarith
  obtain ⟨i,hi,hx⟩ := ratios hm hc hr hn
  rw [he i] at hx
  unfold f at hx
  rw [LinearIsometryEquiv.inner_map_eq_flip,LinearIsometryEquiv.inner_map_eq_flip] at hx
  exact Set.mem_iUnion₂.mpr ⟨i,hi,hx⟩

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

lemma ae_inner (hv : ‖v‖=1) :
    ∀ᵐ y : E ∂volume, ⟪v,y⟫ ≠ 0 := by
  let V := LinearMap.ker (innerₗ E v)
  have hn : V ≠ ⊤ := by
    intro h
    have hh : v ∈ V := h.symm ▸ (Submodule.mem_top : v ∈ (⊤ : Submodule ℝ E))
    change ⟪v,v⟫=0 at hh
    rw [real_inner_self_eq_norm_sq,hv] at hh
    norm_num at hh
  rw [ae_iff]
  simpa only [not_not] using (show volume {y : E | ⟪v,y⟫=0}=0 from
    Measure.addHaar_submodule volume V hn)

omit [FiniteDimensional ℝ E] in
lemma cross_measurable (v w : E) : MeasurableSet (cross v w) := by
  exact (isOpen_lt (by fun_prop : Continuous (fun y : E => ⟪v,y⟫ * ⟪w,y⟫))
    continuous_const).measurableSet



end Conjectures.TriangleLogSaving.RadialCut
end

noncomputable section
namespace Conjectures.TriangleLogSaving.RadialCut
open Finset MeasureTheory Metric
open scoped Classical RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {v w : E} {δ : ℝ} {m n : ℕ}

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def unitMass (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : Measure E :=
  volume.restrict (ball (0:E) 1)

instance finite_unitMass : IsFiniteMeasure (unitMass E) := by
  constructor
  rw [unitMass,Measure.restrict_apply_univ]
  exact measure_ball_lt_top

lemma mass_pos (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    0 < (unitMass E).real Set.univ := by
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  rw [unitMass,Measure.restrict_apply_univ]
  exact (measure_ball_pos volume _ (by norm_num : (0:ℝ)<1)).ne'

lemma mass_preserved (T : E ≃ₗᵢ[ℝ] E) :
    MeasurePreserving T (unitMass E) (unitMass E) := by
  have he : T ⁻¹' (ball (0:E) 1) = ball 0 1 := by
    ext x; simp [mem_ball,dist_zero_right]
  have h := T.measurePreserving.restrict_preimage (show MeasurableSet (ball (0:E) 1) from measurableSet_ball)
  rwa [he] at h

theorem volume_cross (hv : ‖v‖=1) (hw : ‖w‖=1) (hd : δ ≤ ‖v-w‖^2)
    (hm : 2 ≤ m*δ) :
    (unitMass E).real Set.univ ≤ ((m:ℝ)+2)*(unitMass E).real (cross v w) := by
  obtain ⟨B,hB⟩ := spin_cover hv hw hd hm
  let μ := unitMass E
  let S (i : ℕ) := B i ⁻¹' cross v w
  have hh (i : ℕ) : ∀ᵐ y : E ∂μ, ⟪v,B i y⟫≠0 := by
    have h := ae_inner (v:=(B i).symm v) (by simpa using hv)
    have h' : ∀ᵐ y : E ∂volume, ⟪v,B i y⟫≠0 := by
      filter_upwards [h] with y hy
      rwa [LinearIsometryEquiv.inner_map_eq_flip,LinearIsometryEquiv.symm_symm] at hy
    exact ae_restrict_of_ae h'
  have ha : (Set.univ : Set E) ≤ᵐ[μ] (⋃ i ∈ range (m+2), S i) := by
    filter_upwards [ae_all_iff.mpr hh] with y hy
    exact fun _ => hB y hy
  have hb : μ.real Set.univ ≤ μ.real (⋃ i ∈ range (m+2), S i) :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ha)
  refine hb.trans ((measureReal_biUnion_finset_le _ S).trans_eq ?_)
  have he (i : ℕ) : μ.real (S i) = μ.real (cross v w) :=
    (mass_preserved (B i)).measureReal_preimage (cross_measurable v w).nullMeasurableSet
  simp only [he,sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_ofNat]
  rfl


end Conjectures.TriangleLogSaving.RadialCut
end

noncomputable section
namespace Conjectures.TriangleLogSaving.RadialCut
open Finset MeasureTheory Metric
open scoped Classical RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {v w : E} {δ : ℝ} {m n : ℕ}

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

lemma total_cross (F : ℕ → E) (k n : ℕ)
    (hc : ∀ y : E, changes (fun i => ⟪F i,y⟫) n ≤ k) :
    ∑ i ∈ range n, (unitMass E).real (cross (F i) (F (i+1))) ≤
      k*(unitMass E).real Set.univ := by
  let μ := unitMass E
  let G (i : ℕ) := (cross (F i) (F (i+1))).indicator (fun _ => (1:ℝ))
  have hi (i : ℕ) (_ : i ∈ range n) : Integrable (G i) μ :=
    (integrable_const 1).indicator (cross_measurable _ _)
  have he (y : E) : ∑ i ∈ range n, G i y = (changes (fun i => ⟪F i,y⟫) n:ℝ) := by
    simp [G,Set.indicator,cross,changes]
  have hv : (∫ y : E, ∑ i ∈ range n, G i y ∂μ) ≤ ∫ _ : E, (k:ℝ) ∂μ := by
    apply integral_mono (integrable_finsetSum _ hi) (integrable_const _)
    intro y
    change ∑ i ∈ range n, G i y ≤ (k:ℝ)
    rw [he]
    exact_mod_cast hc y
  rw [integral_finsetSum _ hi,integral_const,smul_eq_mul,mul_comm] at hv
  refine le_trans (le_of_eq ?_) hv
  refine sum_congr rfl fun i _ => ?_
  exact (integral_indicator_one (μ:=μ) (cross_measurable (F i) (F (i+1)))).symm

theorem jump_count (F : ℕ → E) {k : ℕ}
    (hF : ∀ i ≤ n, ‖F i‖=1) (hm : 2 ≤ m*δ)
    (hc : ∀ y : E, changes (fun i => ⟪F i,y⟫) n ≤ k) :
    ((range n).filter (fun i => δ ≤ ‖F i-F (i+1)‖^2)).card ≤ (m+2)*k := by
  let J := (range n).filter (fun i => δ ≤ ‖F i-F (i+1)‖^2)
  let μ := unitMass E
  let B := μ.real Set.univ
  let g (i : ℕ) := μ.real (cross (F i) (F (i+1)))
  have hh : (J.card:ℝ)*B ≤ (m+2:ℝ)*(k*B) := by
    calc
      _ = ∑ _ ∈ J, B := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ i ∈ J, (m+2:ℝ)*g i := by
        apply sum_le_sum
        intro i hi
        obtain ⟨hl,hd⟩ := mem_filter.mp hi
        have hn := mem_range.mp hl
        exact volume_cross (hF i hn.le) (hF _ hn) hd hm
      _ = (m+2:ℝ)*(∑ i ∈ J, g i) := (mul_sum _ _ _).symm
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => measureReal_nonneg)).trans
          (total_cross F k n hc)
  rw [← mul_assoc] at hh
  have hu := le_of_mul_le_mul_right hh (mass_pos E)
  exact_mod_cast hu


end Conjectures.TriangleLogSaving.RadialCut
end

/- Long blocks of nearby unit vectors -/

noncomputable section
namespace Conjectures.TriangleLogSaving.RadialCut
open Finset MeasureTheory Metric
open scoped Classical RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {v w : E} {δ : ℝ} {m n : ℕ}

lemma empty_block {J B : ℕ} (T : Finset ℕ) (ht : T.card ≤ B) (hn : (B+1)*J ≤ n) :
    ∃ b : ℕ, b+J ≤ n ∧ ∀ i < J, b+i ∉ T := by
  by_contra! h
  have he (j : ℕ) (hj : j ∈ range (B+1)) : ∃ i<J, j*J+i ∈ T := by
    refine h (j*J) ?_
    rw [← Nat.succ_mul]
    exact (Nat.mul_le_mul_right J (mem_range.mp hj)).trans hn
  choose! i hi hu using he
  have hl (j k : ℕ) (hj : j ∈ range (B+1)) (hjk : j<k) : j*J+i j < k*J+i k := by
    have := Nat.mul_le_mul_right J hjk
    rw [Nat.succ_mul] at this
    have := hi j hj
    omega
  have hh : Set.InjOn (fun j => j*J+i j) (range (B+1)) := by
    intro j hj k hk heq
    rcases lt_trichotomy j k with hjk|hjk|hjk
    · exact ((hl j k hj hjk).ne heq).elim
    · exact hjk
    · exact ((hl k j hk hjk).ne heq.symm).elim
  have hcard := card_le_card_of_injOn (fun j => j*J+i j) (fun j hj => hu j hj) hh
  rw [card_range] at hcard
  omega

omit [InnerProductSpace ℝ E] in
lemma flat_block (F : ℕ → E) {J B : ℕ} {ε : ℝ} (hε : 0<ε)
    (ht : ((range n).filter (fun i => ε^2 ≤ ‖F i-F (i+1)‖^2)).card ≤ B)
    (hn : (B+1)*J ≤ n) :
    ∃ b : ℕ, b+J ≤ n ∧ ∀ i ≤ J, ‖F (b+i)-F b‖ ≤ J*ε := by
  obtain ⟨b,hb,h⟩ := empty_block _ ht hn
  refine ⟨b,hb,?_⟩
  intro i hi
  suffices hh : ‖F (b+i)-F b‖ ≤ i*ε from hh.trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hε.le)
  induction i with
  | zero => simp
  | succ i ih =>
    have hv : ‖F (b+i)-F (b+i+1)‖^2 < ε^2 := by
      by_contra! hh
      exact h i hi (mem_filter.mpr ⟨mem_range.mpr (by omega),hh⟩)
    have hu : ‖F (b+i)-F (b+i+1)‖ < ε := by nlinarith
    rw [norm_sub_rev] at hu
    rw [Nat.cast_succ,add_mul,one_mul,add_comm ((i:ℝ)*ε)]
    rw [← dist_eq_norm] at hu ⊢
    have ht := ih (by omega)
    rw [← dist_eq_norm] at ht
    exact (dist_triangle _ (F (b+i)) _).trans (add_le_add hu.le ht)


end Conjectures.TriangleLogSaving.RadialCut
end

noncomputable section
namespace Conjectures.TriangleLogSaving.RadialCut
open Finset MeasureTheory Metric
open scoped Classical RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {v w : E} {δ : ℝ} {m n : ℕ}

lemma ambient_jumps (F : ℕ → E) {k : ℕ}
    (hF : ∀ i ≤ n, ‖F i‖=1) (hm : 2 ≤ m*δ)
    (hc : ∀ y : E, changes (fun i => ⟪F i,y⟫) n ≤ k) :
    ((range n).filter (fun i => δ ≤ ‖F i-F (i+1)‖^2)).card ≤ (m+2)*k := by
  let V := Submodule.span ℝ (Set.range (fun i : Fin (n+1) => F i))
  have : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  let : MeasurableSpace V := borel V
  have : BorelSpace V := ⟨rfl⟩
  let G (i : ℕ) : V := if hi : i ≤ n then
    ⟨F i,Submodule.subset_span (Set.mem_range.mpr ⟨⟨i,by omega⟩,rfl⟩)⟩ else 0
  have he (i : ℕ) (hi : i ≤ n) : (G i : E)=F i := by simp [G,hi]
  have hg (i : ℕ) (hi : i ≤ n) : ‖G i‖=1 := by
    change ‖(G i : E)‖=1
    rw [he i hi,hF i hi]
  have hu (y : V) : changes (fun i => ⟪G i,y⟫) n ≤ k := by
    refine le_trans (le_of_eq ?_) (hc y)
    unfold changes
    congr 1
    apply filter_congr
    intro i hi
    have hh := mem_range.mp hi
    change (⟪(G i : E),(y:E)⟫ * ⟪(G (i+1) : E),(y:E)⟫ < 0) ↔ _
    rw [he i hh.le,he _ hh]
  refine le_trans (le_of_eq ?_) (jump_count G hg hm hu)
  congr 1
  apply filter_congr
  intro i hi
  have hh := mem_range.mp hi
  change _ ↔ δ ≤ ‖(G i : E)-(G (i+1) : E)‖^2
  rw [he i hh.le,he _ hh]

def unitVec (x : E) : E := ‖x‖⁻¹ • x

lemma unitVec_norm (hv : v ≠ 0) : ‖unitVec v‖=1 := by
  rw [unitVec,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

lemma unit_changes (F : ℕ → E) (y : E) (n : ℕ) :
    changes (fun i => ⟪unitVec (F i),y⟫) n ≤ changes (fun i => ⟪F i,y⟫) n := by
  apply card_le_card
  intro i hi
  obtain ⟨hm,he⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨hm,?_⟩
  simp only [unitVec,real_inner_smul_left] at he
  rw [mul_mul_mul_comm] at he
  by_contra! h
  exact he.not_ge (mul_nonneg (by positivity) h)

theorem mode_block {P : Finset ℝ} (hp : ∀ r ∈ P, 0<r)
    (F : ℕ → E) (hF : ∀ i ≤ n, F i≠0)
    {H J : ℕ} (hmode : ∀ y : E, ∃ c : ℝ → ℕ → ℝ,
      ∀ i, ⟪F i,y⟫ = ∑ r ∈ P, ∑ k ∈ range H, c r k * mode r k i)
    {ε : ℝ} (hε : 0<ε) (hm : 2 ≤ m*ε^2)
    (hn : ((m+2)*(P.card*H)+1)*J ≤ n) :
    ∃ b : ℕ, b+J ≤ n ∧ ∀ i ≤ J, ‖unitVec (F (b+i))-unitVec (F b)‖ ≤ J*ε := by
  apply flat_block (fun i => unitVec (F i)) hε _ hn
  apply ambient_jumps _ (fun i hi => unitVec_norm (hF i hi)) hm
  intro y
  obtain ⟨c,hc⟩ := hmode y
  exact (unit_changes F y n).trans (variation hp c hc n)


end Conjectures.TriangleLogSaving.RadialCut
end

/- A weighted polynomial derivative estimate by integration by parts -/

noncomputable section
namespace Conjectures.TriangleLogSaving.RadialCut
open Polynomial
variable {d n a : ℕ} {p q : ℝ[X]}

def area : ℝ[X] →ₗ[ℝ] ℝ where
  toFun p := ∫ x in (-1:ℝ)..1, p.eval x
  map_add' p q := by
    simp only [eval_add]
    exact intervalIntegral.integral_add (p.continuous.intervalIntegrable _ _)
      (q.continuous.intervalIntegrable _ _)
  map_smul' c p := by
    simp only [eval_smul, RingHom.id_apply]
    rw [intervalIntegral.integral_smul]

def W : ℝ[X] := 1-X^2

lemma W_eval (x : ℝ) : W.eval x = 1-x^2 := by simp [W]
lemma W_nonneg {x : ℝ} (hx : x ∈ Set.Icc (-1:ℝ) 1) : 0 ≤ W.eval x := by
  rw [W_eval]
  nlinarith [hx.1,hx.2]
lemma W_deriv : (Polynomial.derivative (R:=ℝ)) W = -(2:ℝ[X])*X := by
  simp [W,derivative_pow,map_ofNat]

lemma area_nonneg (h : ∀ x ∈ Set.Icc (-1:ℝ) 1, 0 ≤ p.eval x) : 0 ≤ area p :=
  intervalIntegral.integral_nonneg (by norm_num) h

lemma area_pos (a : ℕ) (p : ℝ[X]) : 0 ≤ area (W^a*p^2) := by
  apply area_nonneg
  intro x hx
  rw [eval_mul,eval_pow,eval_pow]
  exact mul_nonneg (pow_nonneg (W_nonneg hx) _) (sq_nonneg _)

lemma area_C (c : ℝ) (p : ℝ[X]) : area (C c*p) = c*area p := by
  rw [← smul_eq_C_mul,map_smul,smul_eq_mul]

lemma area_deriv (p : ℝ[X]) :
    area ((Polynomial.derivative (R:=ℝ)) p) = p.eval 1 - p.eval (-1) := by
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => p.hasDerivAt x)
    (((Polynomial.derivative (R:=ℝ)) p).continuous.intervalIntegrable _ _)

lemma area_vanish (n : ℕ) (p : ℝ[X]) : area ((Polynomial.derivative (R:=ℝ)) (W^(n+1)*p)) = 0 := by
  rw [area_deriv]
  simp [W]

def lap (a : ℕ) (p : ℝ[X]) : ℝ[X] :=
  C (2*((a:ℝ)+1))*X*(Polynomial.derivative (R:=ℝ)) p - W*(Polynomial.derivative (R:=ℝ)) ((Polynomial.derivative (R:=ℝ)) p)

lemma lap_deriv (a : ℕ) (p : ℝ[X]) :
    (Polynomial.derivative (R:=ℝ)) (lap a p) = lap (a+1) ((Polynomial.derivative (R:=ℝ)) p)+C (2*((a:ℝ)+1))*(Polynomial.derivative (R:=ℝ)) p := by
  simp only [lap,map_sub,derivative_mul,derivative_C,derivative_X,W_deriv]
  simp only [Nat.cast_add,Nat.cast_one,map_mul,map_add,map_ofNat,map_one]
  ring

lemma lap_form (a : ℕ) (p q : ℝ[X]) :
    area (W^(a+1)*(Polynomial.derivative (R:=ℝ)) p*(Polynomial.derivative (R:=ℝ)) q) = area (W^a*p*lap a q) := by
  have he : (Polynomial.derivative (R:=ℝ)) (W^(a+1)*(p*(Polynomial.derivative (R:=ℝ)) q)) = W^(a+1)*(Polynomial.derivative (R:=ℝ)) p*(Polynomial.derivative (R:=ℝ)) q-W^a*p*lap a q := by
    rw [derivative_mul,derivative_pow_succ,W_deriv,derivative_mul]
    simp only [lap,map_mul,map_add,map_ofNat,map_one]
    ring
  have h := area_vanish a (p*(Polynomial.derivative (R:=ℝ)) q)
  rw [he,map_sub] at h
  exact sub_eq_zero.mp h



end Conjectures.TriangleLogSaving.RadialCut
end

noncomputable section
namespace Conjectures.TriangleLogSaving.RadialCut
open Polynomial
variable {d n a : ℕ} {p q : ℝ[X]}

def energy (a : ℕ) (p : ℝ[X]) := area (W^(a+1)*((Polynomial.derivative (R:=ℝ)) p)^2)
def mass (a : ℕ) (p : ℝ[X]) := area (W^a*p^2)
def eigen (a d : ℕ) : ℝ := d*((d:ℝ)+2*a+1)

lemma energy_form (a : ℕ) (p : ℝ[X]) : energy a p = area (W^a*p*lap a p) := by
  rw [← lap_form,energy,pow_two,mul_assoc]

lemma lap_sq (a : ℕ) (p : ℝ[X]) :
    mass a (lap a p) = energy (a+1) ((Polynomial.derivative (R:=ℝ)) p) + (2*((a:ℝ)+1))*energy a p := by
  unfold mass
  rw [pow_two,← mul_assoc,← lap_form,lap_deriv,energy_form (a+1),energy]
  rw [show W^(a+1)*(lap (a+1) ((Polynomial.derivative (R:=ℝ)) p)+C (2*((a:ℝ)+1))*(Polynomial.derivative (R:=ℝ)) p)*(Polynomial.derivative (R:=ℝ)) p =
    W^(a+1)*(Polynomial.derivative (R:=ℝ)) p*lap (a+1) ((Polynomial.derivative (R:=ℝ)) p)+C (2*((a:ℝ)+1))*(W^(a+1)*((Polynomial.derivative (R:=ℝ)) p)^2) by ring,
    map_add,area_C]

lemma lap_lower (a : ℕ) (p : ℝ[X]) (k : ℝ) :
    2*k*energy a p ≤ mass a (lap a p)+k^2*mass a p := by
  have hh := area_pos a (lap a p-C k*p)
  rw [show W^a*(lap a p-C k*p)^2 =
      W^a*(lap a p)^2+C (k^2)*(W^a*p^2)-C (2*k)*(W^a*p*lap a p) by
        rw [map_pow,map_mul,map_ofNat];ring,
      map_sub,map_add,area_C,area_C,← energy_form] at hh
  unfold mass
  linarith

theorem jacobi (hp : p.natDegree ≤ d) (a : ℕ) : energy a p ≤ eigen a d*mass a p := by
  induction d generalizing p a with
  | zero =>
    have he : (Polynomial.derivative (R:=ℝ)) p=0 := derivative_eq_zero.mpr (by omega)
    simp [energy,he,eigen]
  | succ d ih =>
    have hk : 0 < eigen a (d+1) := by unfold eigen; positivity
    have hh := ih ((natDegree_derivative_le p).trans (by omega)) (a+1)
    change energy (a+1) ((Polynomial.derivative (R:=ℝ)) p) ≤ eigen (a+1) d * energy a p at hh
    have hu := lap_lower a p (eigen a (d+1))
    rw [lap_sq] at hu
    have he : eigen (a+1) d + 2*((a:ℝ)+1) = eigen a (d+1) := by
      unfold eigen
      push_cast
      ring
    apply le_of_mul_le_mul_left _ hk
    linarith only [hu,hh,congrArg (fun t : ℝ => t*energy a p) he]


end Conjectures.TriangleLogSaving.RadialCut
end

noncomputable section
namespace Conjectures.TriangleLogSaving.RadialCut
open Polynomial
variable {d n a : ℕ} {p q : ℝ[X]}

def loss (k : ℕ) (p : ℝ[X]) := area (W^(2*k)*X^2*p^2)

lemma loss_bound (k : ℕ) (p : ℝ[X]) :
    mass (2*k+1) p - mass (2*k+2) p ≤ loss k p := by
  have hh := area_pos (2*k) (X^2*p)
  rw [show W^(2*k)*(X^2*p)^2 =
       W^(2*k)*X^2*p^2 - W^(2*k+1)*p^2 + W^(2*k+2)*p^2 by
         rw [pow_add _ _ 1,pow_add _ _ 2];unfold W;ring,
      map_add,map_sub] at hh
  unfold mass loss
  linarith

set_option maxHeartbeats 600000 in
lemma taper_id (k : ℕ) (p : ℝ[X]) :
    area (((Polynomial.derivative (R:=ℝ)) (W^(k+1)*p))^2) = energy (2*k+1) p +
      (2*((k:ℝ)+1))*mass (2*k+1) p - (4*((k:ℝ)+1)*k)*loss k p := by
  have he : ((Polynomial.derivative (R:=ℝ)) (W^(k+1)*p))^2 =
      W^(2*k+1+1)*((Polynomial.derivative (R:=ℝ)) p)^2 + C (2*((k:ℝ)+1))*(W^(2*k+1)*p^2) -
      C (4*((k:ℝ)+1)*k)*(W^(2*k)*X^2*p^2) -
      C (2*((k:ℝ)+1))*(Polynomial.derivative (R:=ℝ)) (W^(2*k+1)*(X*p^2)) := by
    simp only [derivative_mul,derivative_pow_succ,W_deriv,derivative_X]
    simp only [map_mul,map_add,map_ofNat,map_one,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,pow_one]
    ring
  rw [he,map_sub,map_sub,map_add,area_C,area_C,area_C,area_vanish,mul_zero,sub_zero]
  rfl

lemma taper_est (k : ℕ) (hp : p.natDegree ≤ d) (hk : 2*d+1 ≤ k) :
    area (((Polynomial.derivative (R:=ℝ)) (W^(k+1)*p))^2) ≤ (4*((k:ℝ)+1)*k) * area ((W^(k+1)*p)^2) := by
  have hh := jacobi hp (2*k+1)
  have he : eigen (2*k+1) d + 2*((k:ℝ)+1) ≤ 4*((k:ℝ)+1)*k := by
    have hv : 2*(d:ℝ)+1 ≤ k := by exact_mod_cast hk
    unfold eigen
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ (k:ℝ)),
      mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ (d:ℝ))]
  have hs : 0 ≤ mass (2*k+1) p := area_pos _ _
  have hx : (W^(k+1)*p)^2 = W^(2*k+2)*p^2 := by ring
  rw [taper_id,hx]
  change _ ≤ _ * mass (2*k+2) p
  linarith only [hh,mul_le_mul_of_nonneg_right he hs,
    mul_le_mul_of_nonneg_left (loss_bound k p) (by positivity : 0 ≤ 4*((k:ℝ)+1)*k)]


end Conjectures.TriangleLogSaving.RadialCut
end

/- Controlling variation on the sampling intervals -/

noncomputable section
namespace Conjectures.TriangleLogSaving.RadialCut
open Polynomial
variable {d n a : ℕ} {p q : ℝ[X]}

variable {l r x y : ℝ}

def osc (p : ℝ[X]) (l r : ℝ) :=
  ∫ t in l..r, |((Polynomial.derivative (R:=ℝ)) (p^2)).eval t|

lemma osc_nonneg (p : ℝ[X]) (h : l≤r) : 0 ≤ osc p l r :=
  intervalIntegral.integral_nonneg h (fun _ _ => abs_nonneg _)

lemma osc_aux (p : ℝ[X]) (hl : l≤x) (hx : x≤y) (hr : y≤r) :
    |(p.eval y)^2-(p.eval x)^2| ≤ osc p l r := by
  have he : (∫ t in x..y, ((Polynomial.derivative (R:=ℝ)) (p^2)).eval t)=(p.eval y)^2-(p.eval x)^2 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => (p^2).hasDerivAt t)
      (((Polynomial.derivative (R:=ℝ)) (p^2)).continuous.intervalIntegrable _ _),eval_pow,eval_pow]
  rw [← he]
  exact (intervalIntegral.abs_integral_le_integral_abs hx).trans
    (intervalIntegral.integral_mono_interval hl hx hr
      (Filter.Eventually.of_forall fun _ => abs_nonneg _)
      (((Polynomial.derivative (R:=ℝ)) (p^2)).continuous.abs.intervalIntegrable _ _))

lemma osc_control (p : ℝ[X]) (hx : x ∈ Set.Icc l r) (hy : y ∈ Set.Icc l r) :
    (p.eval x)^2 ≤ (p.eval y)^2 + osc p l r := by
  rw [add_comm,← sub_le_iff_le_add]
  apply le_trans (le_abs_self _)
  rcases le_total x y with h|h
  · rw [abs_sub_comm]
    exact osc_aux p hx.1 h hy.2
  · exact osc_aux p hy.1 h hx.2

lemma zero_between (hx : x ∈ Set.Icc l r) (hy : y ∈ Set.Icc l r)
    (h : p.eval x*p.eval y ≤ 0) : ∃ t ∈ Set.Icc l r, p.eval t = 0 := by
  have hu : (0:ℝ) ∈ Set.uIcc (p.eval x) (p.eval y) := by
    rcases mul_nonpos_iff.mp h with ha|ha
    · exact Set.mem_uIcc.mpr (.inr ha.symm)
    · exact Set.mem_uIcc.mpr (.inl ha)
  obtain ⟨t,ht,he⟩ := intermediate_value_uIcc p.continuous.continuousOn hu
  exact ⟨t,Set.uIcc_subset_Icc hx hy ht,he⟩

lemma sample_osc (hx : x ∈ Set.Icc l r) (hy : y ∈ Set.Icc l r)
    (h : p.eval x*q.eval y ≤ 0) :
    (p.eval x)^2 ≤ osc p l r + ((q-p).eval x)^2 + osc (q-p) l r := by
  by_cases hv : p.eval x * p.eval y ≤ 0
  · obtain ⟨t,ht,he⟩ := zero_between hx hy hv
    have hh := osc_control p hx ht
    rw [he] at hh
    nlinarith [osc_nonneg (q-p) (hx.1.trans hx.2),sq_nonneg ((q-p).eval x)]
  · have hs : p.eval y*q.eval y ≤ 0 := by
      have hm := mul_nonpos_of_nonneg_of_nonpos (not_le.mp hv).le h
      by_contra! hbad
      have hh := sq_pos_of_ne_zero (left_ne_zero_of_mul (not_le.mp hv).ne')
      nlinarith only [hm,mul_pos hh hbad]
    have ht : (p.eval y)^2 ≤ ((q-p).eval y)^2 := by
      rw [eval_sub]
      nlinarith [sq_nonneg (q.eval y)]
    linarith [osc_control p hx hy,osc_control (q-p) hy hx]


end Conjectures.TriangleLogSaving.RadialCut
end

noncomputable section
namespace Conjectures.TriangleLogSaving.RadialCut
open Polynomial
variable {d n a : ℕ} {p q : ℝ[X]}

lemma osc_area (p : ℝ[X]) (b : ℝ) :
    b*osc p (-1) 1 ≤ b^2 * area (p^2)+area (((Polynomial.derivative (R:=ℝ)) p)^2) := by
  rw [← area_C,← map_add]
  let q := C (b^2)*p^2+((Polynomial.derivative (R:=ℝ)) p)^2
  change b*(∫ x in (-1:ℝ)..1, |((Polynomial.derivative (R:=ℝ)) (p^2)).eval x|) ≤ ∫ x in (-1:ℝ)..1, q.eval x
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on (by norm_num)
    ((continuous_const.mul ((Polynomial.derivative (R:=ℝ)) (p^2)).continuous.abs).intervalIntegrable _ _)
    (q.continuous.intervalIntegrable _ _)
  intro x _
  unfold q
  rw [show (Polynomial.derivative (R:=ℝ)) (p^2)=(Polynomial.derivative (R:=ℝ)) p*p+p*(Polynomial.derivative (R:=ℝ)) p by rw [pow_two,derivative_mul]]
  simp only [Pi.mul_apply,eval_add,eval_mul,eval_C,eval_pow]
  rcases le_total 0 (((Polynomial.derivative (R:=ℝ)) p).eval x*p.eval x+p.eval x*((Polynomial.derivative (R:=ℝ)) p).eval x) with h|h
  · rw [abs_of_nonneg h]
    nlinarith only [sq_nonneg (b*p.eval x-((Polynomial.derivative (R:=ℝ)) p).eval x)]
  · rw [abs_of_nonpos h]
    nlinarith only [sq_nonneg (b*p.eval x+((Polynomial.derivative (R:=ℝ)) p).eval x)]

def Smooth (p : ℝ[X]) (b : ℝ) := osc p (-1) 1 ≤ b*area (p^2)

theorem smooth_taper (k : ℕ) (hp : p.natDegree ≤ d) (hk : 2*d+1 ≤ k) :
    Smooth (W^(k+1)*p) (4*((k:ℝ)+1)) := by
  let q := W^(k+1)*p
  have hh : 0 ≤ area (q^2) := by simpa using area_pos 0 q
  have he : area (((Polynomial.derivative (R:=ℝ)) q)^2) ≤ (4*((k:ℝ)+1)*k)*area (q^2) := taper_est k hp hk
  unfold Smooth
  apply le_of_mul_le_mul_left _ (show 0<2*((k:ℝ)+1) by positivity)
  change 2*((k:ℝ)+1)*osc q (-1) 1 ≤ _*(4*((k:ℝ)+1)*area (q^2))
  linarith only [osc_area q (2*((k:ℝ)+1)),he,
    mul_nonneg (by positivity : 0 ≤ 4*((k:ℝ)+1)) hh]


end Conjectures.TriangleLogSaving.RadialCut
end

noncomputable section
namespace Conjectures.TriangleLogSaving.RadialCut
open Polynomial
variable {d n a : ℕ} {p q : ℝ[X]}

open Finset
variable {J : ℕ} {l r : ℝ} {F : ℕ → ℝ[X]}

def localSq (p : ℝ[X]) (l r : ℝ) := ∫ x in l..r, (p.eval x)^2

def Marks (p : ℝ[X]) (F : ℕ → ℝ[X]) (J : ℕ) (l r : ℝ) :=
  ∀ x ∈ Set.Icc l r, ∃ i ∈ range J, ∃ y ∈ Set.Icc l r, p.eval x*(F i).eval y ≤ 0

lemma local_control (hl : l≤r) (h : Marks p F J l r) :
    localSq p l r ≤ (r-l)*osc p l r +
      ∑ i ∈ range J, (localSq (F i-p) l r + (r-l)*osc (F i-p) l r) := by
  let g (i : ℕ) (x : ℝ) := ((F i-p).eval x)^2+osc (F i-p) l r
  have he (x : ℝ) (hx : x ∈ Set.Icc l r) :
      (p.eval x)^2 ≤ osc p l r + ∑ i ∈ range J, g i x := by
    obtain ⟨i,hi,y,hy,hs⟩ := h x hx
    have hg : g i x ≤ ∑ j ∈ range J, g j x :=
      single_le_sum (f:=fun j => g j x)
        (fun j _ => add_nonneg (sq_nonneg _) (osc_nonneg _ hl)) hi
    have hu := sample_osc hx hy hs
    rw [add_assoc] at hu
    exact hu.trans (add_le_add_right hg _)
  have hc (i : ℕ) : Continuous (g i) := ((F i-p).continuous.pow 2).add continuous_const
  have hi : Continuous (fun x => ∑ i ∈ range J, g i x) := continuous_finsetSum _ (fun i _ => hc i)
  have hv := intervalIntegral.integral_mono_on (μ:=MeasureTheory.volume) hl
    ((p.continuous.pow 2).intervalIntegrable _ _)
    ((continuous_const.add hi).intervalIntegrable _ _) he
  simp only [Pi.add_apply,Pi.pow_apply] at hv
  rw [intervalIntegral.integral_add intervalIntegrable_const (hi.intervalIntegrable _ _),
    intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_finsetSum
      (fun i _ => (hc i).intervalIntegrable _ _)] at hv
  refine hv.trans_eq ?_
  congr 1
  apply sum_congr rfl
  intro i _
  unfold g
  rw [intervalIntegral.integral_add (f:=fun x => ((F i-p).eval x)^2) (((F i-p).continuous.pow 2).intervalIntegrable _ _)
    intervalIntegrable_const,intervalIntegral.integral_const,smul_eq_mul]
  rfl

lemma sum_localSq (p : ℝ[X]) {a : ℕ → ℝ} (hl : a 0 = -1) (hr : a n=1) :
    ∑ i ∈ range n, localSq p (a i) (a (i+1)) = area (p^2) := by
  unfold localSq
  rw [intervalIntegral.sum_integral_adjacent_intervals (f:=fun x => (p.eval x)^2)
    (fun _ _ => (p.continuous.pow 2).intervalIntegrable _ _),hl,hr]
  change _ = ∫ x in (-1:ℝ)..1, (p^2).eval x
  simp only [eval_pow]

lemma sum_osc (p : ℝ[X]) {a : ℕ → ℝ} (hl : a 0 = -1) (hr : a n=1) :
    ∑ i ∈ range n, osc p (a i) (a (i+1)) = osc p (-1) 1 := by
  unfold osc
  rw [intervalIntegral.sum_integral_adjacent_intervals
    (fun _ _ => ((Polynomial.derivative (R:=ℝ)) (p^2)).continuous.abs.intervalIntegrable _ _),hl,hr]

lemma sample_energy {a : ℕ → ℝ} {s : ℝ} (hl : a 0 = -1) (hr : a n=1)
    (hs : 0 ≤ s) (hstep : ∀ i, a (i+1)-a i=s)
    (h : ∀ i < n, Marks p F J (a i) (a (i+1))) :
    area (p^2) ≤ s*osc p (-1) 1 +
      ∑ i ∈ range J, (area ((F i-p)^2) + s*osc (F i-p) (-1) 1) := by
  rw [← sum_localSq p hl hr]
  have hv := sum_le_sum (s:=range n) (fun i hi =>
    local_control (sub_nonneg.mp (by rw [hstep];exact hs)) (h i (mem_range.mp hi)))
  refine hv.trans_eq ?_
  simp_rw [hstep]
  rw [sum_add_distrib,← mul_sum,sum_osc p hl hr,sum_comm]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [sum_add_distrib,← mul_sum,sum_osc _ hl hr,sum_localSq _ hl hr]


end Conjectures.TriangleLogSaving.RadialCut
end

noncomputable section
namespace Conjectures.TriangleLogSaving.RadialCut
open Polynomial
variable {d n a : ℕ} {p q : ℝ[X]}

open Finset
variable {J : ℕ} {l r : ℝ} {F : ℕ → ℝ[X]}

theorem sample_exclude {a : ℕ → ℝ} {s b e : ℝ} (hl : a 0 = -1) (hr : a n=1)
    (hs : 0 ≤ s) (hstep : ∀ i, a (i+1)-a i=s)
    (h : ∀ i < n, Marks p F J (a i) (a (i+1)))
    (hp : area (p^2)=1) (hu : Smooth p b) (hb : s*b ≤ 1/4)
    (he : J*e ≤ 1/4)
    (hf : ∀ i < J, Smooth (F i-p) b ∧ area ((F i-p)^2) ≤ e) : False := by
  have hh := sample_energy hl hr hs hstep h
  have hm (q : ℝ[X]) (hq : Smooth q b) : s*osc q (-1) 1 ≤ (1/4)*area (q^2) := by
    refine (mul_le_mul_of_nonneg_left hq hs).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hb (by simpa using area_pos 0 q)
  have hc : ∑ i ∈ range J, (area ((F i-p)^2) + s*osc (F i-p) (-1) 1) ≤
      ∑ _ ∈ range J, (5/4)*e := by
    apply sum_le_sum
    intro i hi
    obtain ⟨h1,h2⟩ := hf i (mem_range.mp hi)
    linarith only [hm _ h1,h2]
  rw [sum_const,card_range,nsmul_eq_mul] at hc
  linarith only [hh,hp,hm p hu,hc,he]


end Conjectures.TriangleLogSaving.RadialCut
end

/- Polynomial families in the real Hilbert space on the interval -/

noncomputable section
namespace Conjectures.TriangleLogSaving.RadialCut
open Polynomial
variable {d n a : ℕ} {p q : ℝ[X]}

open MeasureTheory
open scoped RealInnerProductSpace

def spanMass := (volume : Measure ℝ).restrict (Set.Ioc (-1) 1)
abbrev Hist := Lp ℝ 2 spanMass

lemma mem_hist (p : ℝ[X]) : MemLp (fun x => p.eval x) 2 spanMass := by
  apply (memLp_two_iff_integrable_sq p.continuous.aestronglyMeasurable).mpr
  exact ((p.continuous.pow 2).intervalIntegrable (-1:ℝ) 1).1

def hist : ℝ[X] →ₗ[ℝ] Hist where
  toFun p := (mem_hist p).toLp _
  map_add' p q := by
    apply Lp.ext
    filter_upwards [(mem_hist (p+q)).coeFn_toLp, Lp.coeFn_add
      ((mem_hist p).toLp _) ((mem_hist q).toLp _),
      (mem_hist p).coeFn_toLp,(mem_hist q).coeFn_toLp] with x h1 h2 h3 h4
    rw [h1,h2,Pi.add_apply,h3,h4,eval_add]
  map_smul' c p := by
    apply Lp.ext
    filter_upwards [(mem_hist (c • p)).coeFn_toLp, Lp.coeFn_smul c
      ((mem_hist p).toLp _),(mem_hist p).coeFn_toLp] with x h1 h2 h3
    rw [RingHom.id_apply,h1,h2,Pi.smul_apply,h3,eval_smul]

lemma hist_sq (p : ℝ[X]) : ‖hist p‖^2 = area (p^2) := by
  rw [← real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def]
  change _ = ∫ x in (-1:ℝ)..1, (p^2).eval x
  rw [intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
  refine integral_congr_ae ?_
  have h : (hist p : ℝ → ℝ) =ᵐ[spanMass] (fun x => p.eval x) := (mem_hist p).coeFn_toLp
  filter_upwards [h] with x hx
  rw [hx,real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs,eval_pow]

lemma hist_ne {x : ℝ} (hx : x ∈ Set.Icc (-1:ℝ) 1) (h : p.eval x ≠ 0) : hist p≠0 := by
  have hh : 0 < area (p^2) := by
    apply intervalIntegral.integral_pos (by norm_num) (p^2).continuous.continuousOn
    · intro t _
      rw [eval_pow];exact sq_nonneg _
    · exact ⟨x,hx,by rw [eval_pow];exact sq_pos_of_ne_zero h⟩
  rw [← hist_sq] at hh
  intro hz
  simp [hz] at hh



end Conjectures.TriangleLogSaving.RadialCut
end

noncomputable section
namespace Conjectures.TriangleLogSaving.RadialCut
open Polynomial
variable {d n a : ℕ} {p q : ℝ[X]}

open MeasureTheory Finset
open scoped RealInnerProductSpace
def shade (k : ℕ) (p : ℝ[X]) := W^(k+1)*p
def lead (k : ℕ) (p : ℝ[X]) := C (‖hist (shade k p)‖⁻¹)*p
def shape (k : ℕ) (p : ℝ[X]) := shade k (lead k p)

lemma hist_shape (k : ℕ) (p : ℝ[X]) :
    hist (shape k p) = unitVec (hist (shade k p)) := by
  rw [shape,lead,shade,mul_left_comm,← smul_eq_C_mul,map_smul]
  rfl

lemma shape_deg (k : ℕ) (p : ℝ[X]) : (lead k p).natDegree ≤ p.natDegree := by
  unfold lead
  exact natDegree_C_mul_le _ _

lemma shape_sign (k : ℕ) (p : ℝ[X]) {x t : ℝ} (hx : x ∈ Set.Icc (-1:ℝ) 1)
    (ht : t*p.eval x ≤ 0) : t*(shape k p).eval x ≤ 0 := by
  unfold shape shade lead
  rw [eval_mul,eval_mul,eval_C,eval_pow,← mul_assoc,mul_comm t, mul_assoc,
    mul_left_comm t]
  exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (W_nonneg hx) _)
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) ht)

lemma shade_nonzero (k : ℕ) (p : ℝ[X]) {x : ℝ} (hx : x ∈ Set.Ioo (-1:ℝ) 1)
    (ht : p.eval x ≠ 0) : hist (shade k p) ≠ 0 := by
  apply hist_ne (Set.Ioo_subset_Icc_self hx)
  rw [shade,eval_mul,eval_pow,W_eval]
  exact mul_ne_zero (pow_ne_zero _ (by nlinarith [hx.1,hx.2])) ht

lemma shape_smooth {k : ℕ} (hk : 2*d+1 ≤ k)
    (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) :
    Smooth (shape k p-shape k q) (4*((k:ℝ)+1)) := by
  unfold shape shade
  rw [← mul_sub]
  exact smooth_taper k ((natDegree_sub_le _ _).trans
    (max_le ((shape_deg _ _).trans hp) ((shape_deg _ _).trans hq))) hk

lemma shade_modes {P : Finset ℝ} {H : ℕ} (k : ℕ) {f : ℕ → ℝ[X]}
    (p : ℝ → ℕ → ℝ[X])
    (he : ∀ i, f i = ∑ r ∈ P, ∑ h ∈ range H, mode r h i • p r h)
    (y : Hist) :
    ∃ c : ℝ → ℕ → ℝ, ∀ i, ⟪hist (shade k (f i)),y⟫ =
      ∑ r ∈ P, ∑ h ∈ range H, c r h * mode r h i := by
  refine ⟨fun r h => ⟪hist (shade k (p r h)),y⟫,?_⟩
  intro i
  rw [he i]
  simp only [shade,mul_sum, mul_smul_comm,map_sum,map_smul,sum_inner,real_inner_smul_left]
  refine sum_congr rfl fun r _ => sum_congr rfl fun h _ => ?_
  exact mul_comm _ _



end Conjectures.TriangleLogSaving.RadialCut
end

/- Excluding alternating signs on a sufficiently fine mesh -/

noncomputable section
namespace Conjectures.TriangleLogSaving.RadialCut
open Polynomial
variable {d n a : ℕ} {p q : ℝ[X]}

open MeasureTheory Finset
open scoped RealInnerProductSpace

theorem no_mesh {P : Finset ℝ} {H J k m l : ℕ} {ε s : ℝ} {z : ℕ → ℝ}
    (hP : ∀ r ∈ P, 0<r) (hk : 2*d+1 ≤ k)
    (hε : 0<ε) (hm : 2 ≤ m*ε^2) (he : (J:ℝ)*(J*ε)^2 ≤ 1/4)
    (hn : ((m+2)*(P.card*H)+1)*J ≤ n)
    (hl : z 0 = -1) (hr : z l = 1) (hs : 0 ≤ s)
    (hstep : ∀ i, z (i+1)-z i=s) (hb : s*(4*((k:ℝ)+1)) ≤ 1/4)
    (f : ℕ → ℝ[X]) (p : ℝ → ℕ → ℝ[X])
    (hf : ∀ i, f i = ∑ r ∈ P, ∑ h ∈ range H, mode r h i • p r h)
    (hd : ∀ i ≤ n, (f i).natDegree ≤ d)
    (h0 : ∀ i ≤ n, ∃ x ∈ Set.Ioo (-1:ℝ) 1, (f i).eval x ≠ 0)
    (hmarks : ∀ b : ℕ, b+J ≤ n → ∀ i < l, ∀ t : ℝ, ∃ j < J,
      ∃ y ∈ Set.Icc (z i) (z (i+1)), y ∈ Set.Icc (-1:ℝ) 1 ∧ t*(f (b+j)).eval y ≤ 0) :
    False := by
  let G (i : ℕ) := hist (shade k (f i))
  have hg (i : ℕ) (hi : i ≤ n) : G i ≠ 0 := by
    obtain ⟨x,hx,hv⟩ := h0 i hi
    exact shade_nonzero k (f i) hx hv
  obtain ⟨b,hb',hnear⟩ := mode_block hP G hg (shade_modes k p hf) hε hm hn
  let F (i : ℕ) := shape k (f (b+i))
  let q := shape k (f b)
  have hq : area (q^2)=1 := by
    rw [← hist_sq,show hist q = unitVec (G b) from hist_shape k (f b),
      unitVec_norm (hg b (by omega)),one_pow]
  have hQ : Smooth q (4*((k:ℝ)+1)) :=
    smooth_taper k ((shape_deg _ _).trans (hd b (by omega))) hk
  apply sample_exclude (F:=F) hl hr hs hstep _ hq hQ hb he
  · intro j hj
    refine ⟨shape_smooth hk (hd _ (by omega : b+j ≤ n)) (hd _ (by omega : b ≤ n)),?_⟩
    rw [← hist_sq,map_sub]
    unfold F q
    rw [hist_shape,hist_shape]
    exact pow_le_pow_left₀ (norm_nonneg _) (hnear j hj.le) 2
  · intro i hi x _
    obtain ⟨j,hj,y,hy,hy',ht⟩ := hmarks b hb' i hi (q.eval x)
    exact ⟨j,mem_range.mpr hj,y,hy,shape_sign k _ hy' ht⟩


end Conjectures.TriangleLogSaving.RadialCut
end

/- Separation and the existence of a probability table -/

noncomputable section
namespace Conjectures.TriangleLogSaving.RadialCut
open Finset
open scoped Classical
variable {n k m : ℕ} {f g : ℕ → ℝ} {r : ℝ}

theorem positive_mix {ι κ : Type*}
    (S : Finset ι) (V : ι → κ → ℝ)
    (h : ∀ F : (κ → ℝ) →ₗ[ℝ] ℝ, (∀ t ∈ S, 0 < F (V t)) → False) :
    ∃ u : ι → ℝ, (∀ t ∈ S, 0 ≤ u t) ∧ (∑ t ∈ S, u t)=1 ∧ ∑ t ∈ S, u t • V t = 0 := by
  have hh : (0:κ → ℝ) ∈ convexHull ℝ (V '' (S:Set ι)) := by
    by_contra hn
    have hcomp : IsCompact (convexHull ℝ (V '' (S:Set ι))) := ((S.finite_toSet).image V).isCompact_convexHull ℝ
    obtain ⟨F,c,hc,hf⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _)
      hcomp.isClosed hn
    rw [map_zero] at hc
    exact h F.toLinearMap (fun t ht => hc.trans (hf _ (subset_convexHull ℝ _ ⟨t,ht,rfl⟩)))
  obtain ⟨J,hJ,w,z,hw,hs,hz,h0⟩ := mem_convexHull_iff_exists_fintype.mp hh
  choose t ht he using hz
  change ∀ i, t i ∈ S at ht
  let u (a : ι) := ∑ i : J, if t i=a then w i else 0
  refine ⟨u,fun a _ => sum_nonneg fun i _ => by split;exact hw _;exact le_rfl,?_,?_⟩
  · unfold u
    rw [sum_comm]
    exact (sum_congr rfl fun i _ => by simp [ht i]).trans hs
  · unfold u
    simp_rw [sum_smul]
    rw [sum_comm]
    refine (sum_congr rfl fun i _ => ?_).trans h0
    rw [sum_eq_single_of_mem (t i) (ht i)]
    · simp [he i]
    · intro a _ ha
      simp [Ne.symm ha]


end Conjectures.TriangleLogSaving.RadialCut
end

noncomputable section
namespace Conjectures.TriangleLogSaving.RadialCut
open Polynomial
variable {d n a : ℕ} {p q : ℝ[X]}

open Finset
abbrev Datum := ℕ × ℕ
abbrev Slot := ℝ × ℕ × ℕ
abbrev Table := Slot → ℝ
def unitSlot (r : ℝ) (h k : ℕ) : Table := fun t =>
  if r=t.1 ∧ h=t.2.1 ∧ k=t.2.2 then 1 else 0
def column (P : Finset ℝ) (H d b : ℕ) (x : ℝ) : Table :=
  (-1:ℝ)^b • ∑ r ∈ P, ∑ h ∈ range H, mode r h b •
    ∑ k ∈ range (d+1), x^k • unitSlot r h k

def dualPoly (F : Table →ₗ[ℝ] ℝ) (d : ℕ) (r : ℝ) (h : ℕ) : ℝ[X] :=
  ∑ k ∈ range (d+1), C (F (unitSlot r h k))*X^k

def rows (P : Finset ℝ) (H d : ℕ) (F : Table →ₗ[ℝ] ℝ) (b : ℕ) : ℝ[X] :=
  ∑ r ∈ P, ∑ h ∈ range H, mode r h b • dualPoly F d r h

lemma column_at {P : Finset ℝ} {H d h k : ℕ} {r : ℝ} (hr : r ∈ P)
    (hh : h < H) (hk : k ≤ d) (x : ℝ) (b : ℕ) :
    column P H d b x (r,h,k) = (-1:ℝ)^b*(mode r h b*x^k) := by
  simp only [column,Pi.smul_apply,Finset.sum_apply,smul_eq_mul,unitSlot]
  simp [ite_and,hr,hh,Nat.lt_succ_of_le hk]

lemma column_dual (P : Finset ℝ) (H d b : ℕ) (F : Table →ₗ[ℝ] ℝ) (x : ℝ) :
    F (column P H d b x) = (-1:ℝ)^b*(rows P H d F b).eval x := by
  simp only [column,map_smul,map_sum,smul_eq_mul,rows,dualPoly,eval_finsetSum,
    eval_smul,eval_mul,eval_C,eval_pow,eval_X]
  congr 1
  refine sum_congr rfl fun r _ => sum_congr rfl fun h _ => ?_
  congr 1
  refine sum_congr rfl fun k _ => mul_comm _ _

lemma rows_deg (P : Finset ℝ) (H d b : ℕ) (F : Table →ₗ[ℝ] ℝ) :
    (rows P H d F b).natDegree ≤ d := by
  apply natDegree_sum_le_of_forall_le
  intro r _
  apply natDegree_sum_le_of_forall_le
  intro h _
  rw [smul_eq_C_mul]
  apply (natDegree_C_mul_le _ _).trans
  apply natDegree_sum_le_of_forall_le
  intro k hk
  apply (natDegree_C_mul_le _ _).trans
  rw [natDegree_X_pow]
  exact Nat.le_of_lt_succ (mem_range.mp hk)




end Conjectures.TriangleLogSaving.RadialCut
end

noncomputable section
namespace Conjectures.TriangleLogSaving.RadialCut
open Polynomial
variable {d n a : ℕ} {p q : ℝ[X]}

open Finset
def Moments (S : Finset Datum) (P : Finset ℝ) (H d : ℕ) (x u : Datum → ℝ) :=
  ∀ r ∈ P, ∀ h < H, ∀ k ≤ d,
    ∑ t ∈ S, u t*((-1:ℝ)^t.2*(mode r h t.2*x t^k)) = 0

def GridData (S : Finset Datum) (x : Datum → ℝ) (n J l : ℕ) (z : ℕ → ℝ) :=
  (∀ i ≤ n, ∃ t ∈ S, t.2=i ∧ x t ∈ Set.Ioo (-1:ℝ) 1) ∧
  ∀ b : ℕ, b+J ≤ n → ∀ i < l, ∀ a : ℝ, ∃ t ∈ S,
    b ≤ t.2 ∧ t.2 < b+J ∧ x t ∈ Set.Icc (z i) (z (i+1)) ∧ x t ∈ Set.Icc (-1:ℝ) 1 ∧
      a*(-1:ℝ)^t.2 ≤ 0

theorem mix_mesh {P : Finset ℝ} {H J k m l : ℕ} {ε s : ℝ} {z : ℕ → ℝ}
    (hP : ∀ r ∈ P, 0<r) (hk : 2*d+1 ≤ k)
    (hε : 0<ε) (hm : 2 ≤ m*ε^2) (he : (J:ℝ)*(J*ε)^2 ≤ 1/4)
    (hn : ((m+2)*(P.card*H)+1)*J ≤ n)
    (hl : z 0 = -1) (hr : z l = 1) (hs : 0 ≤ s)
    (hstep : ∀ i, z (i+1)-z i=s) (hb : s*(4*((k:ℝ)+1)) ≤ 1/4)
    {S : Finset Datum} {x : Datum → ℝ} (hg : GridData S x n J l z) :
    ∃ u : Datum → ℝ, (∀ t ∈ S, 0 ≤ u t) ∧ (∑ t ∈ S, u t)=1 ∧ Moments S P H d x u := by
  let V (t : Datum) := column P H d t.2 (x t)
  have hc (F : Table →ₗ[ℝ] ℝ) (hp : ∀ t ∈ S, 0 < F (V t)) : False := by
    have hu (t : Datum) (ht : t ∈ S) :
        0 < (-1:ℝ)^t.2 * (rows P H d F t.2).eval (x t) := by
      rw [← column_dual]
      exact hp t ht
    apply no_mesh hP hk hε hm he hn hl hr hs hstep hb (rows P H d F)
      (dualPoly F d) (fun _ => rfl) (fun i _ => rows_deg P H d i F)
    · intro i hi
      obtain ⟨t,ht,rfl,hx⟩ := hg.1 i hi
      exact ⟨x t,hx,right_ne_zero_of_mul (hu t ht).ne'⟩
    · intro b hbj i hi a
      obtain ⟨t,ht,ht1,ht2,hz,hz',ha⟩ := hg.2 b hbj i hi a
      refine ⟨t.2-b,by omega,x t,hz,hz',?_⟩
      rw [Nat.add_sub_of_le ht1]
      have hv := hu t ht
      rcases mul_pos_iff.mp hv with ⟨h1,h2⟩|⟨h1,h2⟩
      · exact mul_nonpos_of_nonpos_of_nonneg (nonpos_of_mul_nonpos_left ha h1) h2.le
      · exact mul_nonpos_of_nonneg_of_nonpos (by by_contra! h; exact ha.not_gt (mul_pos_of_neg_of_neg h h1)) h2.le
  obtain ⟨u,hu,hu',hv⟩ := positive_mix S V hc
  refine ⟨u,hu,hu',?_⟩
  intro r hR h hH i hi
  have hh := congrFun hv (r,h,i)
  rw [Finset.sum_apply] at hh
  simpa only [V,Pi.smul_apply,smul_eq_mul,column_at hR hH hi,Pi.zero_apply] using hh


end Conjectures.TriangleLogSaving.RadialCut
end

/- Sampling the logarithmic frequencies with both parities -/

noncomputable section
namespace Conjectures.TriangleLogSaving.RadialCut
open Finset Conjectures.Cuts.UH09
open scoped Classical
variable {N n R b a B H J : ℕ} {u : Datum → ℝ} {P : Finset ℝ}

def height (t : Datum) : ℝ := t.1+t.2*Conjectures.Cuts.UH09.slope
def coord (n : ℕ) (t : Datum) := (height t-5*n)/n
def mesh (n R i : ℕ) : ℝ := -1+i*(1/((n:ℝ)*R))

lemma log_two_max : Real.log 2 ≤ 1 := by
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

lemma slope_max : Conjectures.Cuts.UH09.slope ≤ 4 := by
  have hh : 0 < Real.log 2 := by linarith [log_two_lb]
  apply le_of_mul_le_mul_right _ hh
  rw [slope_mul]
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3),log_two_lb]

lemma height_log (t : Datum) :
    height t*Real.log 2=Real.log ((2:ℝ)^t.1*3^t.2) := by
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,height]
  rw [add_mul,mul_assoc,slope_mul]

lemma log_range {t : Datum} (h : t ∈ cells N) :
    0 ≤ height t*Real.log 2 ∧ height t*Real.log 2 ≤ Real.log N := by
  obtain ⟨hl,hh⟩ := Directions.cell_real h
  rw [height_log]
  exact ⟨Real.log_nonneg hl,Real.log_le_log (by positivity) hh⟩

lemma cell_of_height {t : Datum} (hN : 2 ≤ N) (hn : 10*(n:ℝ) ≤ Real.log N)
    (ht : height t ≤ 6*n) : t ∈ cells N := by
  have hp : (0:ℝ) < N := by positivity
  have hu : (2:ℝ)^t.1*3^t.2 ≤ N := by
    rw [← Real.log_le_log_iff (by positivity) hp,← height_log]
    exact (mul_le_mul_of_nonneg_right ht (Real.log_nonneg (by norm_num))).trans
      (by nlinarith [mul_le_mul_of_nonneg_left log_two_max (Nat.cast_nonneg n)])
  have he : 2^t.1*3^t.2 ≤ N := by exact_mod_cast hu
  have ha : t.1 < N := (Nat.lt_pow_self (by decide : 1<2)).trans_le
    ((Nat.le_mul_of_pos_right _ (by positivity)).trans he)
  have hb : t.2 < N := (Nat.lt_pow_self (by decide : 1<3)).trans_le
    ((Nat.le_mul_of_pos_left _ (by positivity)).trans he)
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,he⟩

lemma base_cell (hN : 2 ≤ N) (hn : 10*(n:ℝ) ≤ Real.log N) (hn0 : 0<n)
    (hb : b ≤ n) : ∃ t ∈ cells N, t.2=b ∧ coord n t ∈ Set.Ioo (-1:ℝ) 1 := by
  have hm : (1:ℝ) ≤ n := by exact_mod_cast hn0
  have h : (b:ℝ)*Conjectures.Cuts.UH09.slope ≤ 4*n := by
    rw [mul_comm]
    exact mul_le_mul slope_max (by exact_mod_cast hb) (by positivity) (by norm_num)
  let a := ⌊5*(n:ℝ)-b*Conjectures.Cuts.UH09.slope⌋₊
  have hl : (a:ℝ)+b*Conjectures.Cuts.UH09.slope ≤ 5*n := by
    have := Nat.floor_le (by linarith : 0 ≤ 5*(n:ℝ)-b*Conjectures.Cuts.UH09.slope)
    unfold a;linarith
  have hu : 4*(n:ℝ)<a+b*Conjectures.Cuts.UH09.slope := by
    have := Nat.lt_floor_add_one (5*(n:ℝ)-b*Conjectures.Cuts.UH09.slope)
    unfold a;linarith
  refine ⟨(a,b),cell_of_height hN hn ?_,rfl,?_⟩
  · change (a:ℝ)+b*Conjectures.Cuts.UH09.slope ≤ 6*n
    linarith
  · change ((a:ℝ)+b*Conjectures.Cuts.UH09.slope-5*n)/n ∈ Set.Ioo (-1:ℝ) 1
    rw [Set.mem_Ioo,lt_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
    constructor <;> linarith


end Conjectures.TriangleLogSaving.RadialCut
end

noncomputable section
namespace Conjectures.TriangleLogSaving.RadialCut
open Finset Conjectures.Cuts.UH09
open scoped Classical
variable {N n R b a B H J : ℕ} {u : Datum → ℝ} {P : Finset ℝ}

def Hits (R J : ℕ) := ∀ (b : ℕ) (y t : ℝ), 4*((b:ℝ)+J) ≤ y →
  ∃ x : Datum, b ≤ x.2 ∧ x.2 < b+J ∧ y ≤ height x ∧ height x ≤ y+1/R ∧
    t*(-1:ℝ)^x.2 ≤ 0

lemma init_sign (b : ℕ) (t : ℝ) :
    ∃ c : ℕ, b ≤ c ∧ c ≤ b+1 ∧ t*(-1:ℝ)^c ≤ 0 := by
  by_cases h : t*(-1:ℝ)^b ≤ 0
  · exact ⟨b,le_rfl,by omega,h⟩
  · exact ⟨b+1,by omega,le_rfl,by rw [pow_succ,← mul_assoc];linarith⟩

set_option maxHeartbeats 600000 in
lemma uniform_hits (hR : 0<R) : ∃ J : ℕ, 2≤J ∧ Hits R J := by
  obtain ⟨u,v,_,hpos,hu⟩ := small_step (by positivity : 0 < (1/(R:ℝ))/2)
  let δ : ℝ := 2*((u:ℝ)-v*Conjectures.Cuts.UH09.slope)
  have hd : 0<δ := by unfold δ;linarith
  have hd' : δ < 1/(R:ℝ) := by unfold δ;linarith
  let M := ⌈1/δ⌉₊
  refine ⟨2+2*v*M,by omega,?_⟩
  intro b y t hy
  obtain ⟨c,hc,hc',ht⟩ := init_sign b t
  have hy' : 4*((b:ℝ)+1) ≤ y := by
    push_cast at hy
    linarith [show (0:ℝ) ≤ 2*v*M by positivity]
  have hca : (c:ℝ)*Conjectures.Cuts.UH09.slope ≤ y := by
    rw [mul_comm]
    exact (mul_le_mul slope_max (by exact_mod_cast hc' : (c:ℝ) ≤ b+1)
      (by positivity) (by norm_num)).trans hy'
  let d := ⌈y-c*Conjectures.Cuts.UH09.slope⌉₊
  let e := (d:ℝ)-(y-c*Conjectures.Cuts.UH09.slope)
  have he : 0≤e := sub_nonneg.mpr (Nat.le_ceil _)
  have he' : e<1 := by
    unfold e d
    linarith [Nat.ceil_lt_add_one (sub_nonneg.mpr hca)]
  let j := ⌊e/δ⌋₊
  have hj : (j:ℝ) ≤ e/δ := Nat.floor_le (by positivity)
  have hj' : j ≤ M := by
    have hh := hj.trans ((div_le_div_of_nonneg_right he'.le hd.le).trans (Nat.le_ceil _))
    exact_mod_cast hh
  have h1 := (le_div_iff₀ hd).mp hj
  have h2 : e < ((j:ℝ)+1)*δ := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one _)
  have hsize : c+2*v*j < b+(2+2*v*M) := by
    have := Nat.mul_le_mul_left (2*v) hj'
    omega
  have hcj : ((c:ℝ)+2*v*j)*Conjectures.Cuts.UH09.slope ≤ y := by
    rw [mul_comm]
    exact (mul_le_mul slope_max (by exact_mod_cast hsize.le :
      (c:ℝ)+2*v*j ≤ b+↑(2+2*v*M:ℕ)) (by positivity) (by norm_num)).trans hy
  have ha : 2*u*j ≤ d := by
    have hv : (2:ℝ)*u*j ≤ d := by
      unfold e δ at h1
      linarith
    exact_mod_cast hv
  let x : Datum := (d-2*u*j,c+2*v*j)
  have hh : height x=y+e-j*δ := by
    unfold height x e δ
    simp only [Nat.cast_sub ha]
    push_cast
    ring
  refine ⟨x,?_,?_,?_,?_,?_⟩
  · change b ≤ c+2*v*j
    omega
  · change c+2*v*j < b+(2+2*v*M)
    have := Nat.mul_le_mul_left (2*v) hj'
    omega
  · rw [hh];linarith
  · rw [hh];linarith
  · change t*(-1:ℝ)^(c+2*v*j) ≤ 0
    rw [pow_add,pow_mul,pow_mul,neg_one_sq,one_pow,one_pow,mul_one]
    exact ht


end Conjectures.TriangleLogSaving.RadialCut
end

noncomputable section
namespace Conjectures.TriangleLogSaving.RadialCut
open Finset Conjectures.Cuts.UH09
open scoped Classical
variable {N n R b a B H J : ℕ} {u : Datum → ℝ} {P : Finset ℝ}

lemma mesh_last (hn : 0<n) (hR : 0<R) : mesh n R (2*n*R)=1 := by
  unfold mesh
  push_cast
  field_simp
  ring

lemma mesh_step (n R i : ℕ) :
    mesh n R (i+1)-mesh n R i=1/((n:ℝ)*R) := by
  unfold mesh
  push_cast
  ring

lemma mesh_scale (hn : 0<n) (hR : 0<R) (i : ℕ) :
    mesh n R i*n+5*n=4*n+(i:ℝ)/R := by
  unfold mesh
  field_simp
  ring

lemma hit_grid (hN : 2 ≤ N) (hn : 10*(n:ℝ) ≤ Real.log N) (hn0 : 0<n)
    (hR : 0<R) (hh : Hits R J) :
    GridData (cells N) (coord n) n J (2*n*R) (mesh n R) := by
  refine ⟨fun _ hi => base_cell hN hn hn0 hi,?_⟩
  intro b hb i hi t
  have hb' : (b:ℝ)+J ≤ n := by exact_mod_cast hb
  have hlo : 4*((b:ℝ)+J) ≤ 4*n+(i:ℝ)/R := by
    linarith [show (0:ℝ) ≤ i/(R:ℝ) by positivity]
  obtain ⟨x,h1,h2,h3,h4,h5⟩ := hh b _ t hlo
  have hu : (i:ℝ)+1 ≤ 2*n*(R:ℝ) := by exact_mod_cast hi
  have hj : (i:ℝ)/R+1/R ≤ 2*n := by
    rw [← add_div,div_le_iff₀ (by positivity)]
    exact hu
  have hl : 4*(n:ℝ) ≤ height x := by linarith [show (0:ℝ) ≤ i/(R:ℝ) by positivity]
  have hp : height x ≤ 6*n := by linarith
  refine ⟨x,cell_of_height hN hn hp,h1,h2,?_,?_,h5⟩
  · rw [coord,Set.mem_Icc,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
    have hi0 := mesh_scale hn0 hR i
    have hi1 := mesh_scale hn0 hR (i+1)
    rw [Nat.cast_add,Nat.cast_one,add_div] at hi1
    constructor <;> linarith
  · rw [coord,Set.mem_Icc,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
    constructor <;> linarith


end Conjectures.TriangleLogSaving.RadialCut
end

/- Approximating the two phases along a sequence of table sizes -/

noncomputable section
namespace Conjectures.TriangleLogSaving.RadialCut
open Finset Conjectures.Cuts.UH09
open scoped Classical
variable {N n R b a B H J : ℕ} {u : Datum → ℝ} {P : Finset ℝ}

def Net (N : ℕ) :=
  ∃ (a b : ℕ), b ≤ N ∧ (0:ℝ) < |a-b*Conjectures.Cuts.UH09.slope| ∧ N = ⌊1/|a-b*Conjectures.Cuts.UH09.slope|⌋₊

lemma net_large (K : ℕ) : ∃ N : ℕ, K≤N ∧ Net N := by
  let n := K+1
  have hn : 0 < n := by omega
  obtain ⟨b,hb,hbn,h⟩ := Real.exists_nat_abs_mul_sub_round_le Conjectures.Cuts.UH09.slope hn
  let a := (round (b*Conjectures.Cuts.UH09.slope)).toNat
  have hs : 1 ≤ Conjectures.Cuts.UH09.slope := by
    rw [Conjectures.Cuts.UH09.slope,le_div_iff₀ (by linarith [log_two_lb]),one_mul]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have ha : (a:ℝ) = round (b*Conjectures.Cuts.UH09.slope) := by
    have hu := (abs_le.mp (abs_sub_round (b*Conjectures.Cuts.UH09.slope))).2
    have hb' : (1:ℝ) ≤ b := by exact_mod_cast hb
    have hl : (0:ℝ) ≤ (round (b*Conjectures.Cuts.UH09.slope):ℝ) := by nlinarith
    exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ round (b*Conjectures.Cuts.UH09.slope) by exact_mod_cast hl)
  rw [← ha,abs_sub_comm] at h
  have hd : 0 < |(a:ℝ)-b*Conjectures.Cuts.UH09.slope| := abs_pos.mpr (sub_ne_zero.mpr (slope_gap a b hb))
  have hl : n ≤ ⌊1/|(a:ℝ)-b*Conjectures.Cuts.UH09.slope|⌋₊ := by
    apply Nat.le_floor
    rw [le_div_iff₀ hd]
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith
  exact ⟨_,(show K≤n by omega).trans hl,a,b,hbn.trans hl,hd,rfl⟩

lemma net_step {δ : ℝ} (hd : 0 < δ) (hN : N = ⌊1/δ⌋₊)
    (hN0 : 0 < N) (t : ℝ) :
    ∃ k : ℕ, k ≤ N ∧ ∃ e : ℝ, |e| ≤ 1/N ∧ t-k*δ=⌊t⌋+e := by
  let u := Int.fract t
  have hu : 0 ≤ u := Int.fract_nonneg _
  have hu' : u < 1 := Int.fract_lt_one _
  let k := ⌊u/δ⌋₊
  have hk : (k:ℝ)*δ ≤ u := (le_div_iff₀ hd).mp (Nat.floor_le (by positivity))
  have hk' : u < ((k:ℝ)+1)*δ := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one _)
  have he : δ ≤ 1/(N:ℝ) := by
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact (le_div_iff₀ hd).mp (by rw [hN];exact Nat.floor_le (by positivity))
  refine ⟨k,by rw [hN];exact Nat.floor_mono (div_le_div_of_nonneg_right hu'.le hd.le),u-k*δ,?_,?_⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr hk)]
    linarith
  · unfold u Int.fract
    ring



end Conjectures.TriangleLogSaving.RadialCut
end

noncomputable section
namespace Conjectures.TriangleLogSaving.RadialCut
open Finset Conjectures.Cuts.UH09
open scoped Classical
variable {N n R b a B H J : ℕ} {u : Datum → ℝ} {P : Finset ℝ}

lemma reach_net (hN : Net N) (hn : 0<N) (x y : ℝ) :
    ∃ t e : ℝ, 0 ≤ t ∧ t ≤ 1+(N:ℝ)^2 ∧ |e| ≤ 1/N ∧
      turn t = turn x ∧ turn (t*Conjectures.Cuts.UH09.slope) = turn (y+e) := by
  obtain ⟨a,b,hb,hd,he⟩ := hN
  let u := Int.fract x
  have hu : 0 ≤ u := Int.fract_nonneg _
  have hu' : u < 1 := Int.fract_lt_one _
  have hh (k : ℕ) (hk : k≤N) : 0 ≤ u+k*b ∧ u+k*b ≤ 1+(N:ℝ)^2 ∧ turn (u+k*b) = turn x := by
    refine ⟨by positivity,?_,?_⟩
    · rw [pow_two]
      exact add_le_add hu'.le (mul_le_mul (by exact_mod_cast hk) (by exact_mod_cast hb)
        (by positivity) (by positivity))
    · rw [turn_add,show (k:ℝ)*b = ((↑(k*b):ℤ):ℝ) by push_cast;rfl,turn_int,mul_one]
      exact turn_fract _
  rcases le_total 0 ((a:ℝ)-b*Conjectures.Cuts.UH09.slope) with hc|hc
  · obtain ⟨k,hk,e,h1,h2⟩ := net_step hd he hn (u*Conjectures.Cuts.UH09.slope-y)
    obtain ⟨hp,hq,ht⟩ := hh k hk
    refine ⟨_,e,hp,hq,h1,ht,?_⟩
    rw [abs_of_nonneg hc] at h2
    have hu : (u+(k:ℝ)*b)*Conjectures.Cuts.UH09.slope=y+e+↑(⌊u*Conjectures.Cuts.UH09.slope-y⌋+↑(k*a):ℤ) := by
      push_cast
      linarith
    rw [hu,turn_add,turn_int,mul_one]
  · obtain ⟨k,hk,e,h1,h2⟩ := net_step hd he hn (y-u*Conjectures.Cuts.UH09.slope)
    obtain ⟨hp,hq,ht⟩ := hh k hk
    refine ⟨_,-e,hp,hq,by rwa [abs_neg],ht,?_⟩
    rw [abs_of_nonpos hc] at h2
    have hu : (u+(k:ℝ)*b)*Conjectures.Cuts.UH09.slope=y+(-e)+↑(↑(k*a)-⌊y-u*Conjectures.Cuts.UH09.slope⌋:ℤ) := by
      push_cast
      linarith
    rw [hu,turn_add,turn_int,mul_one]

lemma net_time {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1+(N:ℝ)^2) (hn : 32 ≤ N) :
    idx t ≤ N^3 ∧ |(idx t:ℝ)-time t| ≤ 1 := by
  have hN : (32:ℝ) ≤ N := by exact_mod_cast hn
  have hp := time_nonneg ht
  have hl : (idx t:ℝ) ≤ time t := Nat.floor_le hp
  have hh : time t < idx t + (1:ℝ) := Nat.lt_floor_add_one _
  refine ⟨?_,abs_le.mpr ⟨by linarith,by linarith⟩⟩
  have hv : time t ≤ 16*t := by
    rw [time,div_le_iff₀ (by linarith [log_two_lb])]
    nlinarith [mul_le_mul_of_nonneg_right Real.pi_lt_four.le ht,
      mul_le_mul_of_nonneg_right log_two_lb ht]
  have hx : (idx t:ℝ) ≤ (N:ℝ)^3 := by
    nlinarith [mul_le_mul_of_nonneg_right hN (sq_nonneg (N:ℝ))]
  exact_mod_cast hx



end Conjectures.TriangleLogSaving.RadialCut
end

noncomputable section
namespace Conjectures.TriangleLogSaving.RadialCut
open Finset Conjectures.Cuts.UH09
open scoped Classical
variable {N n R b a B H J : ℕ} {u : Datum → ℝ} {P : Finset ℝ}

open Complex

lemma phase_err (hn : 256 ≤ N) {e : ℝ} (he : |e| ≤ 1/N) :
    ‖turn e-1‖ ≤ 1 ∧ ‖turn e-1‖^2 * (N:ℝ) ≤ 1 := by
  have hn' : (256:ℝ) ≤ N := by exact_mod_cast hn
  have hn0 : (0:ℝ) < N := by linarith
  let v : ℂ := e*(2*Real.pi*I)
  have hv : ‖v‖ ≤ 8/N := by
    unfold v
    simp only [norm_mul,norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
    norm_num
    have hu := mul_le_mul he Real.pi_lt_four.le Real.pi_pos.le (by positivity)
    simp only [div_eq_mul_inv] at hu ⊢
    linarith
  have hb : ‖turn e-1‖ ≤ 16/N := by
    have hm : ‖v‖ ≤ 1 := hv.trans ((div_le_iff₀ hn0).mpr (by linarith))
    refine (Complex.norm_exp_sub_one_le hm).trans ?_
    simp only [div_eq_mul_inv] at hv ⊢
    linarith
  refine ⟨hb.trans ((div_le_iff₀ hn0).mpr (by linarith)),?_⟩
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hb 2) hn0.le).trans
  field_simp
  linarith

lemma align_phase (hN : Net N) (hn : 256≤N) {z w : ℂ} {r : ℝ}
    (hz : ‖z‖=1) (hw : ‖w‖=r) (hr : 0<r) :
    ∃ t : ℝ, ∃ d : ℂ, idx t ≤ N^3 ∧ |(idx t:ℝ)-time t| ≤ 1 ∧
      ‖d‖≤1 ∧ ‖d‖^2*(N:ℝ)≤1 ∧ z*turn t=1 ∧ w*turn (t*Conjectures.Cuts.UH09.slope)= -(r:ℂ)*(1+d) := by
  have h1 : ‖z⁻¹‖ = 1 := by simp [hz]
  have h2 : ‖(-(r:ℂ))/w‖=1 := by
    rw [norm_div,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,hw,div_self hr.ne']
  obtain ⟨x,hx⟩ := turn_surj h1
  obtain ⟨y,hy⟩ := turn_surj h2
  obtain ⟨t,e,ht,hu,he,hz',hw'⟩ := reach_net hN (by omega) x y
  obtain ⟨ha,hb⟩ := net_time ht hu (by omega)
  obtain ⟨hc,hd⟩ := phase_err hn he
  refine ⟨t,turn e-1,ha,hb,hc,hd,?_,?_⟩
  · rw [hz',hx,mul_inv_cancel₀ (norm_ne_zero_iff.mp (by rw [hz];norm_num))]
  · have hnw : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw];exact hr.ne')
    rw [hw',turn_add,hy,← mul_assoc,mul_div_cancel₀ _ hnw]
    ring


end Conjectures.TriangleLogSaving.RadialCut
end

/- Error estimates for the two truncated series -/

noncomputable section
namespace Conjectures.TriangleLogSaving.RadialCut
open Finset
def bin (H b : ℕ) (z : ℂ) := ∑ h ∈ range H, z^h*(b.choose h:ℂ)

lemma bin_eq (H b : ℕ) (z : ℂ) :
    bin H b z = ∑ h ∈ range (b+1), if h < H then z^h*(b.choose h:ℂ) else 0 := by
  rw [← sum_filter]
  symm
  apply sum_subset
  · intro h hh
    exact mem_range.mpr (mem_filter.mp hh).2
  · intro h hh hn
    have hu : b<h := by
      by_contra! hle
      exact hn (mem_filter.mpr ⟨mem_range.mpr (by omega),mem_range.mp hh⟩)
    simp [Nat.choose_eq_zero_of_lt hu]

lemma bin_bound {z : ℂ} (hz : ‖z‖ ≤ 1) (H b : ℕ) : ‖bin H b z‖ ≤ (2:ℝ)^b := by
  rw [bin_eq]
  refine (norm_sum_le _ _).trans ?_
  have hi : ∑ h ∈ range (b+1), (b.choose h:ℝ) = 2^b := by exact_mod_cast Nat.sum_range_choose b
  refine le_trans ?_ hi.le
  apply sum_le_sum
  intro i _
  split
  · rw [norm_mul,norm_pow,Complex.norm_natCast]
    exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg _) hz)
  · simp

lemma bin_tail {z : ℂ} (hz : ‖z‖ ≤ 1) (H b : ℕ) :
    ‖(1+z)^b-bin H b z‖ ≤ ‖z‖^H*2^b := by
  rw [bin_eq,add_comm,add_pow,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hi : ∑ h ∈ range (b+1), (b.choose h:ℝ) = 2^b := by exact_mod_cast Nat.sum_range_choose b
  rw [← hi,mul_sum]
  apply sum_le_sum
  intro i _
  rw [one_pow,mul_one]
  split
  · rw [sub_self,norm_zero];positivity
  · rename_i h
    rw [sub_zero,norm_mul,norm_pow,Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one (norm_nonneg _) hz (not_lt.mp h)) (by positivity)

lemma bin_error {z : ℂ} {N : ℕ} (hz : ‖z‖≤1) (he : ‖z‖^2 * (N:ℝ) ≤ 1)
    (A b : ℕ) :
    ‖(1+z)^b-bin (2*A) b z‖*(N:ℝ)^A ≤ (2:ℝ)^b := by
  refine (mul_le_mul_of_nonneg_right (bin_tail hz (2*A) b) (by positivity)).trans ?_
  rw [pow_mul,mul_right_comm,← mul_pow]
  exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by positivity) he)


end Conjectures.TriangleLogSaving.RadialCut
end

noncomputable section
namespace Conjectures.TriangleLogSaving.RadialCut
open Finset
def polyExp (d : ℕ) (z : ℂ) := ∑ m ∈ range d, z^m/m.factorial

set_option maxHeartbeats 1500000 in
lemma exp_tail (x : ℝ) (hx : 0 ≤ x) (d : ℕ) :
    (2:ℝ)^d*(Real.exp x-∑ i ∈ range d, x^i/i.factorial) ≤ Real.exp (2*x) := by
  have he (y : ℝ) : HasSum (fun i : ℕ => y^i/i.factorial) (Real.exp y) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp y
  have tail (y : ℝ) : HasSum (fun i : ℕ => y^(i+d)/(i+d).factorial)
      (Real.exp y-∑ i ∈ range d, y^i/i.factorial) := by
    refine (hasSum_nat_add_iff (f := fun i : ℕ => y^i/i.factorial) d).mpr ?_
    rw [sub_add_cancel]
    exact he y
  have hs := tail x
  have ht := tail (2*x)
  refine (hasSum_le ?_ (hs.mul_left ((2:ℝ)^d)) ht).trans ?_
  · intro i
    rw [mul_pow,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : d ≤ i+d)) (by positivity)) (by positivity)
  · exact sub_le_self _ (sum_nonneg fun i _ => by positivity)

lemma exp_error (z : ℂ) (d : ℕ) : (2:ℝ)^d * ‖Complex.exp z-polyExp d z‖ ≤ Real.exp (2*‖z‖) :=
  (mul_le_mul_of_nonneg_left (Complex.norm_exp_sub_sum_le_exp_norm_sub_sum z d)
    (by positivity : 0 ≤ (2:ℝ)^d)).trans (exp_tail _ (norm_nonneg _) d)

lemma exp_small {z : ℂ} {N d A : ℕ} (hN : 0<N) (hz : ‖z‖≤2*Real.log N)
    (hd : (N:ℝ)^(A+4) ≤ 2^d) :
    ‖Complex.exp z-polyExp d z‖ * (N:ℝ)^A ≤ 1 := by
  have hn : (0:ℝ)<N := by positivity
  have hh : Real.exp (2*‖z‖) ≤ (N:ℝ)^4 := by
    rw [← Real.exp_log (pow_pos hn 4),Real.log_pow,Real.exp_le_exp]
    push_cast
    linarith
  apply le_of_mul_le_mul_right _ (pow_pos hn 4)
  rw [one_mul,mul_assoc,← pow_add,mul_comm]
  exact (mul_le_mul_of_nonneg_right hd (norm_nonneg _)).trans ((exp_error z d).trans hh)


end Conjectures.TriangleLogSaving.RadialCut
end

noncomputable section
namespace Conjectures.TriangleLogSaving.RadialCut
variable {N A b d : ℕ} {v z : ℂ}

lemma binexp_err (hn : 2 ≤ N) (hb : (2:ℝ)^b ≤ N) (hz : ‖z‖ ≤ 1) (he : ‖z‖^2 * (N:ℝ) ≤ 1)
    (hv : ‖v‖ ≤ 2*Real.log N) (hv' : ‖Complex.exp v‖ ≤ N)
    (hd : (N:ℝ)^((A+3)+4) ≤ 2^d) :
    ‖(1+z)^b*Complex.exp v-bin (2*(A+3)) b z*polyExp d v‖*(N:ℝ)^A ≤ 1 := by
  let L := bin (2*(A+3)) b z
  have hn' : (2:ℝ) ≤ N := by exact_mod_cast hn
  have h1 : ‖(1+z)^b-L‖*(N:ℝ)^(A+3) ≤ N := (bin_error hz he _ _).trans hb
  have h2 : ‖Complex.exp v-polyExp d v‖*(N:ℝ)^(A+3) ≤ 1 := exp_small (by omega) hv hd
  have h3 : ‖L‖ ≤ N := (bin_bound hz _ _).trans hb
  have hu : ‖(1+z)^b*Complex.exp v-L*polyExp d v‖*(N:ℝ)^(A+3) ≤ (N:ℝ)^3 := by
    rw [show (1+z)^b*Complex.exp v-L*polyExp d v =
        ((1+z)^b-L)*Complex.exp v+L*(Complex.exp v-polyExp d v) by ring]
    refine (mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity)).trans ?_
    rw [add_mul,norm_mul,norm_mul,mul_right_comm _ ‖Complex.exp v‖,mul_assoc ‖L‖]
    refine (add_le_add (mul_le_mul h1 hv' (norm_nonneg _) (by positivity))
      (mul_le_mul h3 h2 (by positivity) (by positivity))).trans ?_
    nlinarith [mul_le_mul_of_nonneg_right hn' (sq_nonneg (N:ℝ))]
  rw [pow_add] at hu
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (N:ℝ)^3)
  rw [one_mul,mul_assoc]
  exact hu


end Conjectures.TriangleLogSaving.RadialCut
end

/- Vanishing of the truncated sum and smallness of the reading -/

noncomputable section
namespace Conjectures.TriangleLogSaving.RadialCut
open Finset Conjectures.Cuts.UH09
open scoped Classical
variable {N n R b a B H J : ℕ} {u : Datum → ℝ} {P : Finset ℝ}

variable {d : ℕ} {S : Finset Datum} {x : Datum → ℝ} {r : ℝ} {h : ℕ}

lemma momentsC (hm : Moments S P H d x u) (hr : r ∈ P) (hh : h < H)
    (k : ℕ) (hk : k≤d) :
    ∑ t ∈ S, (u t:ℂ)*(-(r:ℂ))^t.2*(t.2.choose h:ℂ)*(x t:ℂ)^k=0 := by
  have he := congrArg Complex.ofReal (hm r hr h hh k hk)
  rw [Complex.ofReal_sum,Complex.ofReal_zero] at he
  refine Eq.trans (sum_congr rfl fun t _ => ?_) he
  unfold mode
  push_cast
  rw [show -(r:ℂ)=(-1:ℂ)*r by ring,mul_pow]
  ring

lemma moments_affine (hm : Moments S P H d x u) (hr : r ∈ P) (hh : h < H)
    (a b : ℂ) (i k : ℕ) (hik : i+k ≤ d) :
    ∑ t ∈ S, (u t:ℂ)*(-(r:ℂ))^t.2*(t.2.choose h:ℂ)*(x t:ℂ)^k*
      (a*(x t:ℂ)+b)^i=0 := by
  induction i generalizing k with
  | zero =>
    simp only [pow_zero,mul_one]
    exact momentsC hm hr hh k (by omega)
  | succ i ih =>
    have h1 := ih (k+1) (by omega)
    have h2 := ih k (by omega)
    conv_rhs => rw [← show a*0+b*0=(0:ℂ) by ring]
    conv_rhs =>
      lhs;rhs;rw [← h1]
    conv_rhs =>
      rhs;rhs;rw [← h2]
    rw [mul_sum,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro t _
    ring

lemma moments_power (hm : Moments (cells N) P H d (coord n) u) (hr : r ∈ P) (hh : h < H)
    (hn : 0<n) (s : ℂ) (i : ℕ) (hi : i ≤ d) :
    ∑ t ∈ cells N, (u t:ℂ)*(-(r:ℂ))^t.2*(t.2.choose h:ℂ)*
      (s*↑(Real.log ((2:ℝ)^t.1*3^t.2)))^i=0 := by
  let a := s*(Real.log 2:ℂ)*n
  have he := moments_affine hm hr hh a (5*a) i 0 (by omega)
  simp only [pow_zero,mul_one] at he
  refine Eq.trans (sum_congr rfl fun t _ => ?_) he
  have ht : s*↑(Real.log ((2:ℝ)^t.1*3^t.2))=a*(coord n t:ℂ)+5*a := by
    rw [← height_log]
    unfold a coord
    push_cast
    have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp [hn']
    ring
  rw [ht]


end Conjectures.TriangleLogSaving.RadialCut
end

noncomputable section
namespace Conjectures.TriangleLogSaving.RadialCut
open Finset Conjectures.Cuts.UH09
open scoped Classical
variable {N n R b a B H J : ℕ} {u : Datum → ℝ} {P : Finset ℝ}

variable {d : ℕ} {r : ℝ}

def phase (s : ℂ) (t : Datum) := s*↑(Real.log ((2:ℝ)^t.1*3^t.2))

lemma packet_zero (hm : Moments (cells N) P H d (coord n) u) (hr : r ∈ P) (hn : 0<n)
    (s z : ℂ) :
    ∑ t ∈ cells N, (u t:ℂ)*(-(r:ℂ))^t.2*(bin H t.2 z*polyExp d (phase s t))=0 := by
  let term (t : Datum) (h i : ℕ) :=
    (u t:ℂ)*(-(r:ℂ))^t.2*(t.2.choose h:ℂ)*(phase s t)^i
  have he (t : Datum) :
      (u t:ℂ)*(-(r:ℂ))^t.2*(bin H t.2 z*polyExp d (phase s t)) =
      ∑ h ∈ range H, ∑ i ∈ range d, (z^h/i.factorial)*term t h i := by
    unfold bin polyExp
    rw [sum_mul,mul_sum]
    refine sum_congr rfl fun h _ => ?_
    rw [mul_sum,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    unfold term
    ring
  simp_rw [he]
  rw [sum_comm]
  apply sum_eq_zero
  intro h hh
  rw [sum_comm]
  apply sum_eq_zero
  intro i hi
  rw [← mul_sum]
  have hv : ∑ t ∈ cells N, term t h i = 0 := moments_power hm hr (mem_range.mp hh) hn s i (mem_range.mp hi).le
  rw [hv,mul_zero]

lemma phase_control (s : ℂ) (h1 : ‖s‖≤2) (h2 : s.re ≤ 1) {t : Datum} (ht : t ∈ cells N) :
    ‖phase s t‖ ≤ 2*Real.log N ∧ ‖Complex.exp (phase s t)‖ ≤ N ∧ (2:ℝ)^t.2 ≤ N := by
  have h := log_range ht
  rw [height_log] at h
  have hv := Directions.cell_real ht
  unfold phase
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h.1,Complex.norm_exp,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  refine ⟨mul_le_mul h1 h.2 h.1 (by norm_num),?_,?_⟩
  · have hh := Real.exp_le_exp.mpr (mul_le_of_le_one_left h.1 h2)
    rw [Real.exp_log (by positivity)] at hh
    exact hh.trans hv.2
  · exact (pow_le_pow_left₀ (by norm_num) (by norm_num : (2:ℝ) ≤ 3) t.2).trans
      ((le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))).trans hv.2)



end Conjectures.TriangleLogSaving.RadialCut
end

/- Choosing all parameters before the radii are specified -/

noncomputable section
namespace Conjectures.TriangleLogSaving.RadialCut
open Finset Conjectures.Cuts.UH09
open scoped Classical
variable {N n R b a B H J : ℕ} {u : Datum → ℝ} {P : Finset ℝ}


lemma sqrt_slow {D L : ℝ} (hD : 0<D) (hL : (2*D^2)^2 ≤ L) :
    D*Real.sqrt (L*Real.log L) ≤ L := by
  have hL0 : 0 < L := lt_of_lt_of_le (by positivity) hL
  have h1 : 2*D^2 ≤ Real.sqrt L := (Real.le_sqrt (by positivity) hL0.le).mpr hL
  have h2 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hL0)
  rw [Real.log_sqrt hL0.le] at h2
  have h3 : D^2*Real.log L ≤ L := by
    nlinarith [mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg L), Real.sq_sqrt hL0.le,
      mul_le_mul_of_nonneg_left h2 (sq_nonneg D)]
  rcases le_total 0 (L*Real.log L) with ha|ha
  · apply le_of_sq_le_sq _ hL0.le
    rw [mul_pow,Real.sq_sqrt ha]
    nlinarith [mul_le_mul_of_nonneg_left h3 hL0.le]
  · rw [Real.sqrt_eq_zero_of_nonpos ha,mul_zero]
    exact hL0.le

lemma mesh_budget {m H : ℕ} {C L : ℝ} (hC : 0<C) (hH : 0<H) (hJ : 2≤J)
    (hL : (2*(40*((m:ℝ)+2)*H*J*C)^2)^2 ≤ L) (hJ' : 40*(J:ℝ) ≤ L)
    (hn : L ≤ 20*n) (hP : (P.card:ℝ) ≤ C*Real.sqrt (L*Real.log L)) :
    ((m+2)*(P.card*H)+1)*J ≤ n := by
  have h := sqrt_slow (by positivity) hL
  have hp := mul_le_mul_of_nonneg_left hP (by positivity : 0 ≤ 40*((m:ℝ)+2)*H*J)
  have he : (((m:ℝ)+2)*(P.card*H)+1)*J ≤ n := by linarith
  exact_mod_cast he

lemma mesh_eps (hJ : 2 ≤ J) :
    ∃ (ε : ℝ) (m : ℕ), 0<ε ∧ 2 ≤ m*ε^2 ∧ (J:ℝ)*(J*ε)^2 ≤ 1/4 := by
  let ε := 1/(2*(J:ℝ)^2)
  have hp : 0 < ε := by unfold ε;positivity
  obtain ⟨m,hm⟩ := exists_nat_gt (2/ε^2)
  refine ⟨ε,m,hp,((div_lt_iff₀ (by positivity)).mp hm).le,?_⟩
  have hj : (2:ℝ) ≤ J := by exact_mod_cast hJ
  unfold ε
  field_simp
  linarith



end Conjectures.TriangleLogSaving.RadialCut
end

noncomputable section
namespace Conjectures.TriangleLogSaving.RadialCut
open Finset Conjectures.Cuts.UH09
open scoped Classical
variable {N n R b a B H J : ℕ} {u : Datum → ℝ} {P : Finset ℝ}


lemma enough_degree (hN : 2≤N) (hn : Real.log N ≤ 20*n) (A : ℕ) :
    (N:ℝ)^((A+3)+4) ≤ 2^(40*((A+3)+4)*n) := by
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_pow,Real.log_pow]
  push_cast
  have ht := mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ (A:ℝ)+3+4)
  have hu := mul_le_mul_of_nonneg_left log_two_lb (by positivity : 0 ≤ 40*((A:ℝ)+3+4)*n)
  linarith

lemma step_ok (hn : 0<n) (B : ℕ) :
    1/((n:ℝ)*↑(64*(B+1):ℕ))*(4*((↑(2*(B*n)+1:ℕ):ℝ)+1)) ≤ 1/4 := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  push_cast
  rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [show 0 ≤ (B:ℝ)*n from by positivity]

lemma net_beyond (T : ℝ) :
    ∃ N : ℕ, 256 ≤ N ∧ Net N ∧ T ≤ Real.log N := by
  obtain ⟨K,hK⟩ := exists_nat_gt (Real.exp T)
  obtain ⟨N,hN,he⟩ := net_large (max K 256)
  have hn : 256 ≤ N := by omega
  refine ⟨N,hn,he,(Real.le_log_iff_exp_le (by positivity)).mpr ?_⟩
  exact hK.le.trans (by exact_mod_cast (show K ≤ N by omega))

lemma pick_rows (hJ : 2≤J) (m H : ℕ) (hH : 0<H) {C : ℝ} (hC : 0<C) :
    ∃ N n : ℕ, 256 ≤ N ∧ Net N ∧ 0<n ∧ 10*(n:ℝ) ≤ Real.log N ∧ Real.log N ≤ 20*n ∧
      ∀ P : Finset ℝ, (P.card:ℝ) ≤ C*Real.sqrt (Real.log N*Real.log (Real.log N)) →
        ((m+2)*(P.card*H)+1)*J ≤ n := by
  obtain ⟨N,hN,he,ht⟩ := net_beyond (max ((2*(40*((m:ℝ)+2)*H*J*C)^2)^2) (40*(J:ℝ)))
  obtain ⟨ha,hb⟩ := max_le_iff.mp ht
  have hj : (2:ℝ) ≤ J := by exact_mod_cast hJ
  let n := ⌊Real.log N/10⌋₊
  have hf : (n:ℝ) ≤ Real.log N/10 := Nat.floor_le (by linarith)
  have hg : Real.log N/10 < (n:ℝ)+1 := Nat.lt_floor_add_one _
  have hn : 0<n := by exact_mod_cast (show (0:ℝ)<n by linarith)
  have hd : Real.log N ≤ 20*n := by linarith
  exact ⟨N,n,hN,he,hn,by linarith,hd,fun _ hp => mesh_budget hC hH hJ ha hb hd hp⟩


end Conjectures.TriangleLogSaving.RadialCut
end

noncomputable section
namespace Conjectures.TriangleLogSaving.RadialCut
open Finset Conjectures.Cuts.UH09
open scoped Classical
variable {N n R b a B H J : ℕ} {u : Datum → ℝ} {P : Finset ℝ}


theorem construct_table (A : ℕ) {C : ℝ} (hC : 0<C) :
    ∃ N : ℕ, 256 ≤ N ∧ Net N ∧
      ∀ P : Finset ℝ, (∀ r ∈ P, r ∈ Set.Icc (1/2:ℝ) 1) →
        (P.card:ℝ) ≤ C*Real.sqrt (Real.log N*Real.log (Real.log N)) →
        ∃ (u : Datum → ℝ) (n d : ℕ), prob N u ∧ 0<n ∧ (N:ℝ)^((A+3)+4) ≤ 2^d ∧
          Moments (cells N) P (2*(A+3)) d (coord n) u := by
  let B := 40*((A+3)+4)
  let R := 64*(B+1)
  have hR : 0<R := by unfold R;positivity
  obtain ⟨J,hJ,hits⟩ := uniform_hits hR
  obtain ⟨ε,m,hε,hm,he⟩ := mesh_eps hJ
  obtain ⟨N,n,hN,ht,hn,hu,hl,hcard⟩ := pick_rows hJ m (2*(A+3)) (by positivity) hC
  refine ⟨N,hN,ht,?_⟩
  intro P hr hp
  have hpos : ∀ r ∈ P, 0<r := fun r h => lt_of_lt_of_le (by norm_num) (hr r h).1
  have hg := hit_grid (by omega : 2≤N) hu hn hR hits
  have h0 : mesh n R 0 = -1 := by simp [mesh]
  obtain ⟨u,h1,h2,h3⟩ := mix_mesh hpos (le_refl (2*(B*n)+1)) hε hm he (hcard P hp)
    h0 (mesh_last hn hR) (by positivity) (mesh_step n R) (step_ok hn B) hg
  exact ⟨u,n,B*n,⟨h1,h2⟩,hn,enough_degree (by omega) hl A,h3⟩


end Conjectures.TriangleLogSaving.RadialCut
end

noncomputable section
namespace Conjectures.TriangleLogSaving.RadialCut
open Finset Conjectures.Cuts.UH09
open scoped Classical
variable {N n R b a B H J : ℕ} {u : Datum → ℝ} {P : Finset ℝ}

variable {A d : ℕ} {r : ℝ} {s z : ℂ}

lemma small_signal (hm : Moments (cells N) P (2*(A+3)) d (coord n) u) (hu : prob N u)
    (hr : r ∈ P) (hr' : r ∈ Set.Icc (1/2:ℝ) 1) (hn : 0<n) (hN : 2≤N)
    (hd : (N:ℝ)^((A+3)+4) ≤ 2^d)
    (h1 : ‖s‖≤2) (h2 : s.re ≤ 1) (hz : ‖z‖ ≤ 1) (he : ‖z‖^2 * (N:ℝ) ≤ 1) :
    ‖signal N u 1 (-(r:ℂ)*(1+z)) s‖*(N:ℝ)^A ≤ 1 := by
  let err (t : Datum) := (1+z)^t.2*Complex.exp (phase s t)-
    bin (2*(A+3)) t.2 z*polyExp d (phase s t)
  have heq : signal N u 1 (-(r:ℂ)*(1+z)) s =
      ∑ t ∈ cells N, (u t:ℂ)*(-(r:ℂ))^t.2*err t := by
    unfold signal
    conv_lhs => rw [← sub_zero (∑ _t ∈ cells N, _), ← packet_zero hm hr hn s z, ← sum_sub_distrib]
    apply sum_congr rfl
    intro t _
    unfold err phase
    rw [one_pow,mul_pow]
    ring
  rw [heq]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans ?_
  rw [sum_mul]
  refine le_trans (sum_le_sum ?_) hu.2.le
  intro t ht
  obtain ⟨hv,hv',hb⟩ := phase_control s h1 h2 ht
  have hh : ‖err t‖*(N:ℝ)^A ≤ 1 := binexp_err hN hb hz he hv hv' hd
  rw [norm_mul,norm_mul,norm_pow,norm_neg,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (hu.1 t ht),Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith [hr'.1] : 0≤r),
    mul_assoc, mul_assoc]
  exact mul_le_of_le_one_right (hu.1 t ht) ((mul_le_of_le_one_left (by positivity)
    (pow_le_one₀ (by linarith [hr'.1]) hr'.2)).trans hh)


end Conjectures.TriangleLogSaving.RadialCut
end

noncomputable section
namespace Conjectures.TriangleLogSaving.RadialCut
open Finset Conjectures.Cuts.UH09
open scoped Classical
variable {N n R b a B H J : ℕ} {u : Datum → ℝ} {P : Finset ℝ}

open Complex
variable {A d : ℕ} {z w : ℂ}

lemma small_reading (hm : Moments (cells N) P (2*(A+3)) d (coord n) u) (hu : prob N u)
    (hP : ∀ r ∈ P, r ∈ Set.Icc (1/2:ℝ) 1) (hn : 0<n) (hN : 256≤N)
    (hd : (N:ℝ)^((A+3)+4) ≤ 2^d) (ht : Net N) (hz : ‖z‖=1) (hw : ‖w‖ ∈ P) :
    ∃ j : ℕ, j ≤ N^3 ∧ reading N u j z w ≤ 1/(N:ℝ)^A := by
  have hr := hP _ hw
  obtain ⟨t,v,hj,hj',hv,hv',hz',hw'⟩ :=
    align_phase ht hN hz rfl (by linarith [hr.1] : 0<‖w‖)
  refine ⟨idx t,hj,csSup_le ((Set.nonempty_Icc.mpr zero_le_one).image _) ?_⟩
  rintro _ ⟨x,hx,rfl⟩
  let s := (x:ℂ)+I*((idx t:ℝ)-time t:ℝ)
  have he : (x:ℂ)+I*idx t=s+I*(time t:ℂ) := by
    unfold s
    push_cast
    ring
  have h1 : ‖s‖≤2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_I,one_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
      Real.norm_eq_abs,abs_of_nonneg hx.1]
    linarith [hx.2]
  have h2 : s.re ≤ 1 := by simpa [s] using hx.2
  dsimp only
  rw [he,(Directions.as_packet hu).move,(time_turn t).1,(time_turn t).2,hz',hw',
    le_div_iff₀ (by positivity)]
  exact small_signal hm hu hw hr hn (by omega) hd h1 h2 hv hv'


end Conjectures.TriangleLogSaving.RadialCut
end

theorem Conjectures.Cuts.Refute33258854c6d8dd48b5001301 : ¬ (open scoped Classical in
let S := fun N : ℕ => (Finset.range (N+1) ×ˢ Finset.range (N+1)).filter
 (fun t => 2^t.1 * 3^t.2 ≤ N)
let prob := fun (N : ℕ) (u : ℕ × ℕ → ℝ) => (∀ t ∈ S N, 0 ≤ u t) ∧
 (∑ t ∈ S N, u t) = 1
let R := fun (N : ℕ) (u : ℕ × ℕ → ℝ) (j : ℕ) (z w : ℂ) =>
 sSup ((fun x : ℝ => ‖∑ t ∈ S N, (u t : ℂ)*z^t.1*w^t.2 *
 Complex.exp (((x:ℂ)+Complex.I*j)*Real.log ((2:ℝ)^t.1*3^t.2))‖) '' Set.Icc 0 1)
∃ A C : ℝ, 0 < A ∧ 0 < C ∧ ∀ N : ℕ, 16 ≤ N →
let L := Real.log N
∃ P : Finset ℝ, P.Nonempty ∧ (∀ r ∈ P, r ∈ Set.Icc (1/2:ℝ) 1) ∧
 (P.card:ℝ) ≤ C*Real.sqrt (L*Real.log L) ∧ ∀ u, prob N u →
 ∃ z w : ℂ, ‖z‖ = 1 ∧ ‖w‖ ∈ P ∧ ∀ j : ℕ, j ≤ N^3 → (N:ℝ)^(-A) ≤ R N u j z w) := by
  intro h
  obtain ⟨a,C,_,hC,hall⟩ := h
  obtain ⟨A,hA⟩ := exists_nat_gt a
  obtain ⟨N,hN,ht,hbuild⟩ :=
    Conjectures.TriangleLogSaving.RadialCut.construct_table A hC
  obtain ⟨P,_,hr,hp,hu⟩ := hall N (by omega)
  obtain ⟨u,n,d,hprob,hn,hd,hm⟩ := hbuild P hr hp
  obtain ⟨z,w,hz,hw,hread⟩ := hu u hprob
  obtain ⟨j,hj,hsmall⟩ :=
    Conjectures.TriangleLogSaving.RadialCut.small_reading hm hprob hr hn hN hd ht hz hw
  have hh : (1:ℝ) < N := by exact_mod_cast (show 1<N by omega)
  have hlt : 1/(N:ℝ)^A < (N:ℝ)^(-a) := by
    have hpow := Real.rpow_lt_rpow_of_exponent_lt hh (neg_lt_neg hA)
    rw [Real.rpow_neg (by positivity),Real.rpow_natCast,← one_div] at hpow
    exact hpow
  exact hlt.not_ge ((hread j hj).trans hsmall)
