import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup035Raw
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup013FlatChart
import Conjectures.TwinPrimes.OddtwinSignedSieveProducts.CompositeWeil

section zRawPlane

/-! Passage to the full polynomial matrix packet at arbitrary determinant. -/

noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open scoped Classical
namespace DSWBlock
variable {K : Type} [Field K] [Fintype K] {Q H b z w m : K[X]} {ψ : K → ℂ} {k s t i j d : ℕ}

namespace Plane

omit [Fintype K] in
lemma rep_point (Q H b z w a : K[X]) :
    ((rep H b z w).map (mk Q)).act (mk Q a,1) =
      (mk Q (-(w*a+(z*w-H)/b)),mk Q (z+b*a)) := by
  simp [Arr.act,Arr.map,rep,add_comm]

lemma chart_rep (hH : IsCoprime Q H) (hb : b ≠ 0) (hd : b ∣ z*w-H)
    (F : K[X] → ℂ) (a : K[X]) :
    op (mk Q) (rep H b z w) (chart Q F) (mk Q a,1) =
      ∑ t ∈ V K Q.natDegree, if connects Q H b z w a t then F t else 0 := by
  rw [op,pull_eval,rep_point,chart_def]
  refine sum_congr rfl fun t _ => if_congr ?_ rfl rfl
  rw [← map_mul,mk_eq_mk,sub_neg_eq_add,mul_comm t,← add_assoc]
  refine ⟨fun h => h.2, fun h => ⟨?_,h⟩⟩
  have hz := (dvd_mul_right Q b).trans ((split_det hb Q H z w a t).mpr ⟨hd,h⟩)
  rw [mul_comm (z+b*a)] at hz
  have h' := (coprime_det hH hz).map (mk Q)
  rw [mk_eq_zero.mpr (dvd_refl Q),isCoprime_zero_right] at h'
  exact h'

def traceOp (ψ : K → ℂ) (Q m : K[X]) (N : Arr K[X]) (F : K[X] → ℂ) :=
  ft ψ Q (fun a => op (mk Q) N (chart Q F) (mk Q a,1)) m

lemma trace_eq (hH : IsCoprime Q H) (hb : b ≠ 0) (hd : b ∣ z*w-H)
    (hj : j ≤ Q.natDegree) (ψ : K → ℂ) (m : K[X]) (f : K[X] → ℂ) :
    (∑ l ∈ V K j, f l*tracePair ψ Q H b z w m l) =
      traceOp ψ Q m (rep H b z w) (ft ψ Q (cut (V K j) f)) := by
  simp only [tracePair,mul_sum]
  rw [sum_comm,traceOp,ft]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm,chart_rep hH hb hd,sum_mul]
  refine sum_congr rfl fun t _ => ?_
  by_cases h : connects Q H b z w a t
  · simp only [ite_eq_left h]
    rw [ft,sum_cut (V_subset hj),sum_mul]
    refine sum_congr rfl fun l _ => ?_
    rw [mul_comm t l]
    ring
  simp [h]

def mainOp (Q H : K[X]) (k s t : ℕ) (F : K[X] → ℂ) (a : K[X]) :=
  piece (mk Q) (k+s+t) (k+s) s 0 (-H) mainEdge (chart Q F) (mk Q a,1)

lemma trace_sum (ψ : K → ℂ) (Q H m : K[X]) (k s t : ℕ) (F : K[X] → ℂ) :
    ft ψ Q (mainOp Q H k s t F) m =
      ∑ N ∈ mainSet k s t H, traceOp ψ Q m N F := by
  simp only [ft,mainOp,piece,eval_sum,sum_mul,mainSet,traceOp]
  rw [sum_comm]

lemma raw_on_plane (hψ : Good ψ) (hQ : Q.Monic) (hH : IsCoprime Q H)
    (hi : i ≤ Q.natDegree) (hj : j ≤ Q.natDegree) (hd : Q.natDegree ≤ d)
    (hh : i+j+H.natDegree ≤ 2*d) (hm : m ∈ V K i) (f : K[X] → ℂ) :
    vol K ((Q.natDegree-i)+(Q.natDegree-j)) *
      out (V K j) (aggregate (raw ψ) Q H d) f m =
      ft ψ Q (mainOp Q H (d-Q.natDegree) (Q.natDegree-i) (Q.natDegree-j)
        (ft ψ Q (cut (V K j) f))) m := by
  rw [trace_sum,sum_main _ (by omega)]
  simp only [out,aggregate,mods_eq hQ rfl hd,sum_image (mul_right_injective₀ hQ.ne_zero).injOn,
    mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun b hb => ?_
  obtain ⟨hb,hk⟩ := mem_M.mp hb
  trans ∑ l ∈ V K j, f l*(∑ z ∈ V K (d-Q.natDegree+(Q.natDegree-i)),
    ∑ w ∈ V K (d-Q.natDegree+(Q.natDegree-j)),
      if b ∣ z*w-H then tracePair ψ Q H b z w m l else 0)
  · refine sum_congr rfl fun l hl => ?_
    rw [mul_left_comm,wide_raw hψ hQ.ne_zero hb hk hi hj hm hl]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  by_cases h : b ∣ z*w-H
  · simp only [ite_eq_left h]
    exact trace_eq hH hb.ne_zero h hj ψ m f
  simp [h]

end Plane
end DSWBlock

end

end zRawPlane

section zRawEstimate

/-! Transfer of the two local estimates to the unrestricted determinant sum.
The factors from enlarging the residue ranges cancel exactly. -/

noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open scoped Classical
namespace DSWBlock
variable {K : Type} [Field K] [Fintype K] {Q H : K[X]} {ψ : K → ℂ}
variable {k s t i j d : ℕ} {A L : ℝ}

namespace Plane

lemma col_le {R : Type} [CommRing R] [Fintype R] {F : Vec R} (hF : hom F) :
    copies R * (∑ x : R, ‖F (x,1)‖^2) ≤ ‖F‖^2 := by
  rw [EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type,sum_comm,copies,
    ← nsmul_eq_mul,← sum_const]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (filter_subset IsUnit (univ : Finset R))
    (f := fun y => ∑ x : R, ‖F (x,y)‖^2) (fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _))
  exact le_of_eq (sum_congr rfl fun y hy => (col_energy hF (mem_filter.mp hy).2).symm)

def FiniteBound (Q : K[X]) (s : ℕ) (H : K[X]) (L : ℝ) :=
  ∀ [Fintype (AdjoinRoot Q)], LocalCap (mk Q) s 0 (-H) L

lemma main_mass (hQ : Q ≠ 0) (hg : LevelGap Q) (hn : H ≠ 0)
    (hl : 0 ≤ L) (hc : FiniteBound Q s H L) (k t : ℕ)
    {F : K[X] → ℂ} (ht : (∑ a ∈ V K Q.natDegree, F a)=0) :
    mass (V K Q.natDegree) (mainOp Q H k s t F) ≤
      (globalCost K (k+s+t)*L*(Fintype.card K:ℝ)^(k+s+t))^2 * mass (V K Q.natDegree) F := by
  let := fin hQ
  have hr := chart_regular Q F
  have h := piece_bound (mk Q) (gap_of_level hQ hg) hr (chart_total hQ ht)
    (Nat.le_add_right (k+s) t) (neg_ne_zero.mpr hn) hl hc mainEdge
  have he := col_le (piece_regular (mk Q) hr (k+s+t) (k+s) s 0 (-H) mainEdge).scale
  rw [residue_sum hQ] at he
  have hw := he.trans (pow_le_pow_left₀ (norm_nonneg _) h 2)
  rw [mul_pow,chart_norm hQ,mul_left_comm _ (copies (AdjoinRoot Q))] at hw
  exact le_of_mul_le_mul_left hw (copies_pos _)

lemma scale_raw (hψ : Good ψ) (hQ : Q.Monic) (hH : IsCoprime Q H)
    (hi : i ≤ Q.natDegree) (hj : j ≤ Q.natDegree) (hd : Q.natDegree ≤ d)
    (hh : i+j+H.natDegree ≤ 2*d) (f : K[X] → ℂ) :
    ((Fintype.card K:ℝ)^((Q.natDegree-i)+(Q.natDegree-j)))^2 *
      mass ((V K i).erase 0) (out (V K j) (aggregate (raw ψ) Q H d) f) ≤
        (Fintype.card K:ℝ)^Q.natDegree *
        mass (V K Q.natDegree) (mainOp Q H (d-Q.natDegree) (Q.natDegree-i) (Q.natDegree-j)
          (ft ψ Q (cut (V K j) f))) := by
  rw [← parseval hψ hQ.ne_zero]
  apply le_trans _ (mass_mono ((erase_subset (0:K[X]) _).trans (V_subset hi)) _)
  unfold mass
  rw [mul_sum]
  exact le_of_eq (sum_congr rfl fun m hm => by
    rw [← raw_on_plane hψ hQ hH hi hj hd hh (mem_erase.mp hm).2,
      vol,norm_mul,norm_pow,Complex.norm_natCast,mul_pow])

lemma raw_power (K : Type) [Field K] [Fintype K] {r : ℕ} (hd : r ≤ d) (s t : ℕ) (A x : ℝ) :
    (Fintype.card K:ℝ)^r * ((A*(Fintype.card K:ℝ)^(d-r+s+t))^2 *
      ((Fintype.card K:ℝ)^r * x)) =
    ((Fintype.card K:ℝ)^(s+t))^2 * ((A*(Fintype.card K:ℝ)^d)^2*x) := by
  rw [show d-r+s+t=d-r+(s+t) by omega,pow_add _ (d-r)]
  conv_rhs => rw [show d=r+(d-r) by omega,pow_add]
  ring

theorem raw_bound (hψ : Good ψ) (hQ : Q.Monic) (hg : LevelGap Q)
    (hn : H ≠ 0) (hH : IsCoprime Q H) (hi : i ≤ Q.natDegree) (hj : j ≤ Q.natDegree)
    (hd : Q.natDegree ≤ d) (hh : i+j+H.natDegree ≤ 2*d)
    (hl : 0 ≤ L) (hc : FiniteBound Q (Q.natDegree-i) H L) :
    Bil i j (globalCost K (d-Q.natDegree+(Q.natDegree-i)+(Q.natDegree-j))*L*(Fintype.card K:ℝ)^d)
      (aggregate (raw ψ) Q H d) := by
  have ha := globalCost_nonneg K (d-Q.natDegree+(Q.natDegree-i)+(Q.natDegree-j))
  refine MatrixBound.bil ?_ (by positivity)
  intro f hf
  have h := (scale_raw hψ hQ hH hi hj hd hh f).trans (mul_le_mul_of_nonneg_left
    (main_mass hQ.ne_zero hg hn hl hc _ _ (ft_mean (i := j) hψ hQ.ne_zero f hf)) (by positivity))
  rw [parseval hψ hQ.ne_zero,mass_cut (V_subset hj),raw_power K hd] at h
  exact le_of_mul_le_mul_left h (by positivity)

end Plane
end DSWBlock

end

end zRawEstimate

section zFactor

/-! A twist can be distributed between the two frequency windows.
Any factor moved to the other side costs at most its squared divisor count. -/

noncomputable section
open Polynomial Finset CuspWindow
open OddEulerRemoval (divs)
open scoped Classical
namespace DSWBlock
variable {K : Type} [Field K] [Fintype K]
variable {ψ : K → ℂ} {Q H U V₀ b : K[X]} {i j k r d : ℕ} {A : ℝ}

lemma Bil.smaller {T : MatrixFn K} (h : Bil k r A T) (hi : i ≤ k) (hj : j ≤ r) :
    Bil i j A T := by
  intro s t hs ht
  exact h s t (hs.trans (erase_subset_erase _ (V_subset hi)))
    (ht.trans (erase_subset_erase _ (V_subset hj)))

lemma bil_absorb (ha : 0 ≤ A) (hn : H ≠ 0) (hk : i + H.natDegree ≤ k)
    (h : Bil k j A (aggregate (primitiveSum ψ) Q 1 d)) :
    Bil i j A (aggregate (primitiveSum ψ) Q H d) :=
  (h.multiply ha hn hk).congr fun m l => (aggregate_absorb ψ Q H d m l).symm

lemma quotient_short (hn : H ≠ 0) (hb : b ∈ divs H) :
    H/b ≠ 0 ∧ (H/b).natDegree ≤ H.natDegree ∧ divs (H/b) ⊆ divs H := by
  obtain ⟨hm,hd⟩ := (divs_mem hn).mp hb
  have he := EuclideanDomain.mul_div_cancel' hm.ne_zero hd
  have hh : H/b ∣ H := ⟨b,by rw [mul_comm,he]⟩
  have hx : H/b ≠ 0 := by intro h; apply hn; rw [← he,h,mul_zero]
  refine ⟨hx,natDegree_le_of_dvd hh hn,?_⟩
  intro a h
  obtain ⟨hm',hd'⟩ := (divs_mem hx).mp h
  exact (divs_mem hn).mpr ⟨hm',hd'.trans hh⟩

lemma bil_raw_absorb (hψ : Good ψ) (hQ : Q ≠ 0) (hn : H ≠ 0) (hH : IsCoprime Q H)
    (hk : i+H.natDegree ≤ k) (hj : j ≤ r) (ha : 0 ≤ A)
    (h : ∀ d', Q.natDegree ≤ d' → d' ≤ d →
      Bil k r (A*(Fintype.card K:ℝ)^d') (aggregate (primitiveSum ψ) Q 1 d')) :
    Bil i j ((divs H).card * (A*(Fintype.card K:ℝ)^d)) (aggregate (raw ψ) Q H d) := by
  apply bil_raw hψ hQ hn hH ha
  intro b hb hd
  obtain ⟨hx,he,_⟩ := quotient_short hn hb
  exact bil_absorb (by positivity) hx (by omega)
    ((h (d-b.natDegree) (by omega) (by omega)).smaller (le_refl k) hj)

lemma bil_move (hψ : Good ψ) (hQ : Q ≠ 0) (hn : H ≠ 0) (hH : IsCoprime Q H)
    (hk : i ≤ k) (hj : j+H.natDegree ≤ r) (ha : 0 ≤ A)
    (h : ∀ d', Q.natDegree ≤ d' → d' ≤ d →
      Bil k r (A*(Fintype.card K:ℝ)^d') (aggregate (primitiveSum ψ) Q 1 d')) :
    Bil i j (((divs H).card:ℝ)^2 * (A*(Fintype.card K:ℝ)^d))
      (aggregate (primitiveSum ψ) Q H d) := by
  rw [sq,mul_assoc,← mul_assoc ((divs H).card:ℝ) A]
  apply bil_primitive hψ hQ hn hH (by positivity)
  intro b hb hd
  obtain ⟨hx,he,hu⟩ := quotient_short hn hb
  obtain ⟨hm,hb'⟩ := (divs_mem hn).mp hb
  have hq := coprime_quotient hH hm.ne_zero hb'
  have hh : ∀ d', Q.natDegree ≤ d' → d' ≤ d-b.natDegree →
      Bil r k (A*(Fintype.card K:ℝ)^d') (aggregate (primitiveSum ψ) Q 1 d') := by
    intro d' h₁ h₂
    refine (h d' h₁ (by omega)).transpose.congr fun m l => ?_
    simp only [aggregate,primitiveSum,one_mul]
    exact sum_congr rfl fun _ _ => kl_comm _ _ _ _
  have hv := bil_raw_absorb (i := j) (j := i-b.natDegree)
    hψ hQ hx hq (by omega) (by omega) ha hh
  apply (hv.transpose.congr (fun m l => aggregate_comm ψ Q (H/b) _ l m)).mono
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card hu) (by positivity)

theorem bil_factors (hψ : Good ψ) (hQ : Q ≠ 0) (hn : U*V₀ ≠ 0) (hH : IsCoprime Q (U*V₀))
    (hk : i+U.natDegree ≤ k) (hj : j+V₀.natDegree ≤ r) (ha : 0 ≤ A)
    (h : ∀ d', Q.natDegree ≤ d' → d' ≤ d →
      Bil k r (A*(Fintype.card K:ℝ)^d') (aggregate (primitiveSum ψ) Q 1 d')) :
    Bil i j (((divs V₀).card:ℝ)^2 * (A*(Fintype.card K:ℝ)^d))
      (aggregate (primitiveSum ψ) Q (U*V₀) d) := by
  have he := bil_move hψ hQ (right_ne_zero_of_mul hn) hH.of_mul_right_right
    (le_refl k) hj ha h
  refine (he.multiply (by positivity) (left_ne_zero_of_mul hn) hk).congr fun m l => ?_
  simp only [aggregate,primitiveSum,mul_left_comm V₀ U,mul_assoc]

end DSWBlock

end

end zFactor

section zFitted

/-! Uniform epsilon losses for twists whose factors fit in the two windows. -/

noncomputable section
open Polynomial Finset CuspWindow
open OddEulerRemoval (divs)
open scoped Classical
namespace DSWBlock
variable {K : Type} [Field K] [Fintype K]
variable {ψ : K → ℂ} {Q H U V₀ : K[X]} {i j d : ℕ} {A ε : ℝ}

def Fits (Q H : K[X]) (i j : ℕ) : Prop :=
  ∃ U V : K[X], H = U*V ∧ i+U.natDegree ≤ Q.natDegree ∧ j+V.natDegree ≤ Q.natDegree

def Untwisted (ψ : K → ℂ) (S : K[X] → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, 0 < A ∧ ∀ Q : K[X], Q.Monic → S Q →
    ∀ d ≥ Q.natDegree, MatrixBound Q.natDegree Q.natDegree
      (A * (Fintype.card K:ℝ)^(ε*d) * (Fintype.card K:ℝ)^d) (aggregate (primitiveSum ψ) Q 1 d)

lemma scale_sq (K : Type) [Field K] [Fintype K] (A ε : ℝ) (d : ℕ) :
    (A * (Fintype.card K:ℝ)^(ε*d) * (Fintype.card K:ℝ)^d)^2 =
      A^2 * (Fintype.card K:ℝ)^(2*(1+ε)*d) := by
  have hq := zero_lt_one.trans_le (q_ge_one K)
  have he := Real.rpow_mul_natCast hq.le (ε*d+d) 2
  norm_num at he
  rw [show 2*(1+ε)*(d:ℝ) = (ε*d+d)*2 by ring,he,Real.rpow_add hq,Real.rpow_natCast,
    mul_assoc, mul_pow]

lemma fitted_loss (ho : Odd (Fintype.card K)) (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ (d : ℕ) (V₀ : K[X]), V₀ ≠ 0 → V₀.natDegree ≤ d →
      ((divs V₀).card:ℝ)^2 * (Fintype.card K:ℝ)^(ε/2*d) ≤
        B * (Fintype.card K:ℝ)^(ε*d) := by
  obtain ⟨C,hC,hc⟩ := budget ho (show 0 < ε/4 by positivity)
  refine ⟨C^2,by positivity,?_⟩
  intro d v hv hd
  have h1 := (hc v hv).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (q_ge_one K)
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hd) (by positivity))) hC.le)
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h1 2)
    (by positivity)).trans_eq ?_
  have hq := zero_lt_one.trans_le (q_ge_one K)
  rw [mul_pow,mul_assoc,sq ((Fintype.card K:ℝ)^(ε/4*d)),← Real.rpow_add hq,← Real.rpow_add hq]
  ring_nf

lemma fit_nonzero (hψ : Good ψ) (ho : Odd (Fintype.card K)) {S : K[X] → Prop}
    (h : Untwisted ψ S) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q H : K[X]) (i j d : ℕ), Q.Monic → S Q → H ≠ 0 →
      IsCoprime Q H → Q.natDegree ≤ d → Fits Q H i j → ∀ f : K[X] → ℂ, f 0 = 0 →
        mass ((V K i).erase 0) (block ψ Q H j d f) ≤
          C * (Fintype.card K:ℝ)^(2*(1+ε)*d) * mass (V K j) f := by
  obtain ⟨A,hA,ha⟩ := h (ε/2) (by positivity)
  obtain ⟨B,hB,hb⟩ := fitted_loss ho hε
  refine ⟨(B*A)^2, by positivity,?_⟩
  rintro Q H i j d hQ hS hn hH hd ⟨U,V₀,rfl,hi,hj⟩ f hf
  have hh : ∀ d', Q.natDegree ≤ d' → d' ≤ d → Bil Q.natDegree Q.natDegree
      (A * (Fintype.card K:ℝ)^(ε/2*d) * (Fintype.card K:ℝ)^d')
      (aggregate (primitiveSum ψ) Q 1 d') := by
    intro d' hd' hu
    apply ((ha Q hQ hS d' hd').bil (by positivity)).mono
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (q_ge_one K)
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hu) (by positivity))) hA.le) (by positivity)
  have hw := bil_factors hψ hQ.ne_zero hn hH hi hj (by positivity) hh
  have hv := hb d V₀ (right_ne_zero_of_mul hn) (by omega)
  have hc : ((divs V₀).card:ℝ)^2 *
      (A*(Fintype.card K:ℝ)^(ε/2*d)*(Fintype.card K:ℝ)^d) ≤
      B*A*(Fintype.card K:ℝ)^(ε*d)*(Fintype.card K:ℝ)^d := by
    convert mul_le_mul_of_nonneg_right hv
      (show 0 ≤ A*(Fintype.card K:ℝ)^d by positivity) using 1 <;> ring
  have hz := (hw.mono hc).matrix f hf
  rw [scale_sq] at hz
  exact hz

end DSWBlock

end

end zFitted

section zLocalTransfer

/-! Either frequency window may supply the finite local estimate. -/

noncomputable section
open Polynomial Finset CuspWindow
open OddEulerRemoval (divs)
open scoped Classical
namespace DSWBlock
variable {K : Type} [Field K] [Fintype K] {Q H b : K[X]} {ψ : K → ℂ}
variable {i j d : ℕ} {A L : ℝ}

lemma bil_no_row (hA : 0 ≤ A) (j : ℕ) (G : MatrixFn K) : Bil 0 j A G := by
  intro s t hs _ g f
  have he : (V K 0).erase 0 = ∅ := by
    ext x
    simp [mem_iff]
  rw [he,subset_empty] at hs
  have := mass_nonneg t f
  rw [hs,pair,sum_empty,norm_zero]
  positivity

lemma deg_quotient (hn : H ≠ 0) (hb : b ∈ divs H) :
    (H/b).natDegree+b.natDegree=H.natDegree := by
  have hm := ((divs_mem hn).mp hb).1.ne_zero
  rw [Nat.add_comm,← natDegree_mul hm (quotient_short hn hb).1,
    EuclideanDomain.mul_div_cancel' hm ((divs_mem hn).mp hb).2]

def LocalReady (Q H : K[X]) (i j : ℕ) (L : ℝ) : Prop :=
  ∀ b ∈ divs H, b.natDegree < i →
    Plane.FiniteBound Q (Q.natDegree-(i-b.natDegree)) (H/b) L ∨
    Plane.FiniteBound Q (Q.natDegree-j) (H/b) L

lemma bil_local (hψ : Good ψ) (hQ : Q.Monic) (hg : LevelGap Q)
    (hn : H ≠ 0) (hH : IsCoprime Q H) (hi : i ≤ Q.natDegree) (hj : j ≤ Q.natDegree)
    (hd : Q.natDegree ≤ d) (hh : i+j+H.natDegree ≤ 2*d)
    (hl : 0 ≤ L) (hc : LocalReady Q H i j L) :
    Bil i j (((divs H).card:ℝ) *
      (Plane.globalCost K (d-Q.natDegree+(Q.natDegree-i)+(Q.natDegree-j))*L*
        (Fintype.card K:ℝ)^d)) (aggregate (primitiveSum ψ) Q H d) := by
  have ha := Plane.globalCost_nonneg K (d-Q.natDegree+(Q.natDegree-i)+(Q.natDegree-j))
  apply bil_primitive hψ hQ.ne_zero hn hH (by positivity)
  intro b hb hbd
  by_cases hx : b.natDegree < i
  · have hn' := (quotient_short hn hb).1
    obtain ⟨hm,hdiv⟩ := (divs_mem hn).mp hb
    have hH' := coprime_quotient hH hm.ne_zero hdiv
    have hd' := deg_quotient hn hb
    have hs := Nat.sub_le i b.natDegree
    rcases hc b hb hx with g|g
    · rw [show d-Q.natDegree+(Q.natDegree-i)+(Q.natDegree-j) =
          d-b.natDegree-Q.natDegree+(Q.natDegree-(i-b.natDegree))+(Q.natDegree-j) by omega]
      exact Plane.raw_bound hψ hQ hg hn' hH' (by omega) hj (by omega) (by omega) hl g
    · rw [show d-Q.natDegree+(Q.natDegree-i)+(Q.natDegree-j) =
          d-b.natDegree-Q.natDegree+(Q.natDegree-j)+(Q.natDegree-(i-b.natDegree)) by omega]
      exact (Plane.raw_bound (j := i-b.natDegree) (d := d-b.natDegree)
        hψ hQ hg hn' hH' hj (by omega) (by omega) (by omega) hl g).transpose.congr
          (fun m l => aggregate_comm ψ Q _ _ l m)
  rw [show i-b.natDegree=0 by omega]
  exact bil_no_row (by positivity) _ _

lemma local_nonzero (hψ : Good ψ) (hQ : Q.Monic) (hg : LevelGap Q)
    (hn : H ≠ 0) (hH : IsCoprime Q H) (hi : i ≤ Q.natDegree) (hj : j ≤ Q.natDegree)
    (hd : Q.natDegree ≤ d) (hh : i+j+H.natDegree ≤ 2*d)
    (hl : 0 ≤ L) (hc : LocalReady Q H i j L) {f : K[X] → ℂ} (hf : f 0=0) :
    mass ((V K i).erase 0) (block ψ Q H j d f) ≤
      (((divs H).card:ℝ) * Plane.globalCost K
        (d-Q.natDegree+(Q.natDegree-i)+(Q.natDegree-j))*L*(Fintype.card K:ℝ)^d)^2 *
          mass (V K j) f := by
  have h := (bil_local hψ hQ hg hn hH hi hj hd hh hl hc).matrix f hf
  simp only [mul_assoc] at h ⊢
  exact h

end DSWBlock

end

end zLocalTransfer

section zLocalLoss

/-! Absorb the five powers from the infinite-place bound and the two divisor
budgets into any prescribed positive exponent. -/

noncomputable section
open Polynomial Finset CuspWindow
open OddEulerRemoval (divs)
open scoped Classical
namespace DSWBlock
variable {K : Type} [Field K] [Fintype K] {u d : ℕ} {H : K[X]} {A ε δ U : ℝ}

def baseCost (K : Type) [Field K] [Fintype K] :=
  (Fintype.card (Arr K):ℝ) * ((Fintype.card K:ℝ)^3*(1+14*Plane.amplitude K))

lemma baseCost_pos (K : Type) [Field K] [Fintype K] : 0 < baseCost K := by
  have := Plane.amp_pos K
  have : Nonempty (Arr K) := ⟨1⟩
  unfold baseCost
  positivity

lemma polynomial_cost (K : Type) [Field K] [Fintype K] (hu : (u:ℝ)+1 ≤ U) :
    Plane.globalCost K u ≤ U^5 * baseCost K := by
  have ha := Plane.amp_pos K
  have hp : 1 ≤ U := by linarith [Nat.cast_nonneg (α := ℝ) u]
  have hn := zero_lt_one.trans_le hp
  unfold Plane.globalCost Plane.unitCost baseCost
  calc
    _ ≤ U^2 * (Fintype.card (Arr K):ℝ) * ((Fintype.card K:ℝ)^3 *
        (U^3+U^3*(14*Plane.amplitude K))) := by
      gcongr
      exact one_le_pow₀ hp
    _ = _ := by ring

def localRate (A δ : ℝ) (H : K[X]) (d : ℕ) : ℝ :=
  A*((divs H).card:ℝ)*(Fintype.card K:ℝ)^(δ*d)

lemma localRate_nonneg (hA : 0 ≤ A) (δ : ℝ) (H : K[X]) (d : ℕ) :
    0 ≤ localRate A δ H d := by unfold localRate; positivity

lemma local_loss (ho : Odd (Fintype.card K)) (hδ : δ < ε) (hA : 0 < A) :
    ∃ B : ℝ, 0 < B ∧ ∀ (d u : ℕ) (H : K[X]), H ≠ 0 → H.natDegree ≤ 2*d → u ≤ 2*d →
      ((divs H).card:ℝ) * Plane.globalCost K u * localRate A δ H d ≤
        B*(Fintype.card K:ℝ)^(ε*d) := by
  have hp : 0 < (ε-δ)/14 := by linarith
  obtain ⟨C,hC,hc⟩ := budget ho hp
  have hq := zero_lt_one.trans_le (q_ge_one K)
  have hb := baseCost_pos K
  refine ⟨C^7*baseCost K*A,by positivity,?_⟩
  intro d u H hn hh hu
  let q := (Fintype.card K:ℝ)
  let U := C*q^((ε-δ)/7*(d:ℝ))
  have hU : 0 < U := by unfold U q; positivity
  have hs (a : K[X]) (ha : a ≠ 0) (h : a.natDegree ≤ 2*d) : ((divs a).card:ℝ) ≤ U := by
    apply (hc a ha).trans
    apply mul_le_mul_of_nonneg_left _ hC.le
    refine Real.rpow_le_rpow_of_exponent_le (q_ge_one K) ?_
    have h' : (a.natDegree:ℝ) ≤ 2*d := by exact_mod_cast h
    linarith only [mul_le_mul_of_nonneg_left h' hp.le]
  have hw := hs H hn hh
  have h₁ := (Nat.cast_le (α := ℝ) |>.mpr (degree_loss K u)).trans
    (hs _ (monic_X_pow _).ne_zero (by rwa [natDegree_X_pow]))
  rw [Nat.cast_add,Nat.cast_one] at h₁
  have hg := polynomial_cost K h₁
  unfold localRate
  calc
    _ ≤ U * (U^5*baseCost K) * (A*U*q^(δ*d)) := by
      have := Plane.globalCost_nonneg K u
      gcongr
    _ = C^7*baseCost K*A*q^(ε*d) := by
      have he : (q^((ε-δ)/7*(d:ℝ)))^7*q^(δ*d)=q^(ε*d) := by
        rw [← Real.rpow_mul_natCast hq.le,← Real.rpow_add hq]
        push_cast
        unfold q
        ring
      rw [← he]
      unfold U
      ring

end DSWBlock

end

end zLocalLoss

section zCriterion

/-! Removing the zero column, the near-level case and the additive character
gives an equivalent problem for finite incidence matrices. -/

noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical
namespace DSWBlock

def Target {K : Type} [Field K] [Fintype K] (ψ : K → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, 0 < A ∧
    ∀ (Q H : K[X]) (r i j d : ℕ), Q.Monic → Q.natDegree = r → H ≠ 0 → IsCoprime Q H →
      1 ≤ i → i ≤ r → j ≤ r → r ≤ d → i+j+H.natDegree ≤ 2*d → ∀ f : K[X] → ℂ,
      mass ((V K i).erase 0) (block ψ Q H j d f) ≤
        A * (Fintype.card K : ℝ)^(2*(1+ε)*d) * mass (V K j) f

def Core (K : Type) [Field K] [Fintype K] : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, 0 < A ∧ ∀ (Q H : K[X]) (i j k : ℕ),
    Q.Monic → H ≠ 0 → IsCoprime Q H →
    1 ≤ i → i ≤ Q.natDegree → 1 ≤ j → j ≤ Q.natDegree →
    i+j+H.natDegree ≤ 2*(Q.natDegree+k) → ε*(Q.natDegree+(k:ℝ)) < k →
    ∀ F : K[X] → ℂ, short Q j F → (∑ t ∈ V K Q.natDegree, F t) = 0 →
      mass (V K Q.natDegree) (centered Q i (walk Q H k F)) ≤
        A * (Fintype.card K : ℝ)^(2*((k:ℝ)+ε*(Q.natDegree+(k:ℝ)))) * mass (V K Q.natDegree) F

variable {K : Type} [Field K] [Fintype K]
variable {ψ : K → ℂ}

lemma to_core (hψ : Good ψ) (ht : Target ψ) : Core K := by
  intro ε hε
  obtain ⟨A,hA,ha⟩ := ht ε hε
  refine ⟨A,hA,?_⟩
  intro Q H i j k hQ hn hH hi₀ hi _ hj hdeg _ F hshort _
  obtain ⟨f,hf⟩ := short_inverse hψ hQ.ne_zero hj hshort
  have he := (bound_iff hψ hQ hH hi hj (Nat.le_add_right _ k) hf A ε).mp
    (ha Q H _ i j _ hQ rfl hn hH hi₀ hi hj (Nat.le_add_right _ k) hdeg f)
  rw [Nat.add_sub_cancel_left, Nat.cast_add] at he
  exact he

lemma of_core (hψ : Good ψ) (ho : Odd (Fintype.card K)) (hc : Core K) : Target ψ := by
  intro ε hε
  obtain ⟨A,hA,ha⟩ := hc ε hε
  obtain ⟨B,hB,hb⟩ := zero_col hψ ho hε
  refine ⟨2*(max 1 A + B), by positivity, ?_⟩
  intro Q H r i j d hQ hr hn hH hi₀ hi hj hd ht f
  subst r
  have hq : 0 < (Fintype.card K : ℝ) := zero_lt_one.trans_le (q_ge_one K)
  have hR := (Real.rpow_pos_of_pos hq (2*(1+ε)*d)).le
  refine combine_zero (le_trans zero_le_one (le_max_left 1 A)) hR
    (hb Q H _ i d hQ rfl hn hH hi hd (by omega)) ?_ f
  intro g hg
  by_cases hj0 : j = 0
  · subst j
    simp [mass, block, v_zero, hg]
  by_cases hnear : (d : ℝ) - Q.natDegree ≤ ε*d
  · apply (near_level hψ hQ rfl hH hi hj hd hnear g).trans
    apply mul_le_mul_of_nonneg_right _ (mass_nonneg _ _)
    exact le_mul_of_one_le_left hR (le_max_left _ _)
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right 1 A) hR) (mass_nonneg _ _))
  apply (bound_iff hψ hQ hH hi hj hd (F := ft ψ Q (cut (V K j) g)) (fun _ _ => rfl) A ε).mpr
  have hu := ha Q H i j (d-Q.natDegree) hQ hn hH hi₀ hi (by omega) hj
    (by rw [Nat.add_sub_of_le hd]; exact ht) (by rw [Nat.cast_sub hd]; linarith)
    _ (ft_short hψ hQ.ne_zero hj g) (ft_mean hψ hQ.ne_zero g hg)
  rw [show (Q.natDegree : ℝ) + ↑(d-Q.natDegree) = ↑d by rw [Nat.cast_sub hd]; ring] at hu
  exact hu

theorem criterion (hψ : Good ψ) (ho : Odd (Fintype.card K)) :
    Target ψ ↔ Core K := ⟨to_core hψ, of_core hψ ho⟩

end DSWBlock

end

end zCriterion

section zTwoPlaces

/-! A sufficient pair of independent estimates, at infinity and on reduced
bases. The finite estimate has no constraint tying determinant degree to the
shell of the Kloosterman sum. -/

noncomputable section
open Polynomial Finset CuspWindow
open OddEulerRemoval (divs)
open scoped Classical
namespace DSWBlock
variable {K : Type} [Field K] [Fintype K] {Q H : K[X]} {ψ : K → ℂ}
variable {i j d : ℕ} {A ε δ : ℝ}

lemma Plane.FiniteBound.mono {s : ℕ} {L M : ℝ} (h : Plane.FiniteBound Q s H L)
    (h' : L ≤ M) : Plane.FiniteBound Q s H M := by
  intro _ i j hj D F hF ht
  exact (h i j hj D F hF ht).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h' (by positivity)) (norm_nonneg _))

theorem block_local (hψ : Good ψ) (ho : Odd (Fintype.card K))
    (hA : 0 < A) (hε : 0 < ε) (hδ : δ < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q H : K[X]) (i j d : ℕ), Q.Monic → LevelGap Q →
    H ≠ 0 → IsCoprime Q H → i ≤ Q.natDegree → j ≤ Q.natDegree → Q.natDegree ≤ d →
    i+j+H.natDegree ≤ 2*d → LocalReady Q H i j (localRate A δ H d) →
    ∀ f : K[X] → ℂ, mass ((V K i).erase 0) (block ψ Q H j d f) ≤
      C*(Fintype.card K:ℝ)^(2*(1+ε)*d)*mass (V K j) f := by
  obtain ⟨B,hB,hb⟩ := local_loss ho hδ hA
  obtain ⟨Z,hZ,hz⟩ := zero_col hψ ho hε
  refine ⟨2*(B^2+Z),by positivity,?_⟩
  intro Q H i j d hQ hg hn hH hi hj hd hh hc f
  refine combine_zero (sq_nonneg _) (by positivity) (hz Q H _ i d hQ rfl hn hH hi hd
    (by omega)) ?_ f
  intro g hf
  have hl := localRate_nonneg hA.le δ H d
  apply (local_nonzero hψ hQ hg hn hH hi hj hd hh hl hc hf).trans
  apply mul_le_mul_of_nonneg_right _ (mass_nonneg _ _)
  rw [← scale_sq K B ε d]
  have ha := Plane.globalCost_nonneg K (d-Q.natDegree+(Q.natDegree-i)+(Q.natDegree-j))
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right
    (hb d _ H hn (by omega) (by omega)) (by positivity)) 2

def HeckeAt (Q : K[X]) (A : ℝ) : Prop :=
  ∀ (s : ℕ) (H : K[X]), s ≤ Q.natDegree → H ≠ 0 → IsCoprime Q H →
    Plane.FiniteBound Q s H (A*((divs H).card:ℝ))

lemma HeckeAt.ready (h : HeckeAt Q A) (hA : 0 < A) (hn : H ≠ 0)
    (hH : IsCoprime Q H) (i j d : ℕ) : LocalReady Q H i j (localRate A 0 H d) := by
  intro b hb _
  obtain ⟨hm,hb'⟩ := (divs_mem hn).mp hb
  obtain ⟨hn',_,hs⟩ := quotient_short hn hb
  left
  refine Plane.FiniteBound.mono (h _ _ (Nat.sub_le _ _) hn' (coprime_quotient hH hm.ne_zero hb')) ?_
  rw [localRate,zero_mul,Real.rpow_zero,mul_one]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hs)) hA.le

theorem target_of_places (hψ : Good ψ) (ho : Odd (Fintype.card K)) (hA : 0 < A)
    (hg : ∀ Q : K[X], Q.Monic → 1 ≤ Q.natDegree → LevelGap Q)
    (hf : ∀ Q : K[X], Q.Monic → 1 ≤ Q.natDegree → HeckeAt Q A) : Target ψ := by
  intro ε hε
  obtain ⟨C,hC,h⟩ := block_local hψ ho hA hε hε
  refine ⟨C,hC,?_⟩
  intro Q H r i j d hQ hr hn hH hi₀ hi hj hd hh
  subst r
  exact h Q H i j d hQ (hg Q hQ (hi₀.trans hi)) hn hH hi hj hd hh
    ((hf Q hQ (hi₀.trans hi)).ready hA hn hH i j d)

end DSWBlock

end

end zTwoPlaces

section zWeil

/-! The composite Weil estimate in the double-sum normalization. -/

noncomputable section
open Polynomial Finset CuspWindow
open OddEulerRemoval (divs)
open OddTwin.Char3Prop26Closure OddTwin.Char3ReflectionEngine
open scoped Classical
namespace DSWBlock
variable {K : Type} [Field K]
variable {ψ : K → ℂ} {c : K[X]}

def Good.asChar (hψ : Good ψ) : AddChar K ℂ :=
  ⟨ψ, zero_char ψ hψ.add hψ.norm, hψ.add⟩

lemma Good.asChar_ne (hψ : Good ψ) : hψ.asChar ≠ 1 := by
  obtain ⟨x,hx⟩ := hψ.nontrivial
  intro h
  apply hx
  change hψ.asChar x = 1
  rw [h, one_apply]

variable [Fintype K]

lemma weil_bridge (hψ : Good ψ) (hc : c.Monic) (a b : K[X]) :
    Kl ψ c a b = polyKloostermanSum hψ.asChar c b a := by
  rw [kl_unit hψ, polyKloostermanSum]
  symm
  rw [sum_filter]
  refine sum_bij (fun y _ => y.val) (fun y _ => CuspWindow.mem.mpr y.property)
    (fun _ _ _ _ h => Subtype.ext h)
    (fun y hy => ⟨⟨y,CuspWindow.mem.mp hy⟩, mem_univ _,rfl⟩) ?_
  intro y _
  by_cases hy : IsCoprime y.val c
  · have h := dvd_mul_polyModInv_sub_one hy
    rw [mul_comm] at h
    rw [ite_eq_left hy, unit_eval ψ a hc.ne_zero h, ← hψ.E_add, add_comm (a*_)]
    unfold OddTwin.residueChar OddTwin.residueCoeff
    rw [modByMonic_eq_mod _ hc]
    rfl
  · rw [ite_eq_right hy, unit_zero ψ a hy, zero_mul]

lemma factorSet_card (hc : c ≠ 0) :
    (2:ℝ)^(OddTwin.AsymmetricRough.factorSet c).card ≤ ((divs c).card : ℝ) := by
  have he : monicDivisors c = divs c := by
    ext b
    rw [mem_monicDivisors_iff hc, divs_mem hc]
  rw [← he]
  exact_mod_cast two_pow_card_factorSet_le_card_monicDivisors hc

lemma common_weight (hc : c ≠ 0) (a b : K[X]) :
    (Fintype.card K : ℝ)^(EuclideanDomain.gcd c (EuclideanDomain.gcd b a)).natDegree ≤
      weight c b := by
  let g := EuclideanDomain.gcd c (EuclideanDomain.gcd b a)
  have hd : g ∣ c := EuclideanDomain.gcd_dvd_left _ _
  have hg : g ≠ 0 := ne_zero_of_dvd_ne_zero hc hd
  have hb : g ∣ b := (EuclideanDomain.gcd_dvd_right c _).trans
    (EuclideanDomain.gcd_dvd_left b a)
  have hmem : normalize g ∈ (divs c).filter (fun x => x ∣ b) :=
    mem_filter.mpr ⟨(divs_mem hc).mpr ⟨monic_normalize hg, normalize_dvd_iff.mpr hd⟩,
      normalize_dvd_iff.mpr hb⟩
  rw [weight, ← sum_filter, ← natDegree_normalize (p := g)]
  exact single_le_sum (f := fun x : K[X] => (Fintype.card K : ℝ)^x.natDegree)
    (fun _ _ => by positivity) hmem

lemma weil_sq (hψ : Good ψ) (ho : Odd (Fintype.card K)) (hc : c.Monic) (a b : K[X]) :
    ‖Kl ψ c a b‖^2 ≤ ((divs c).card : ℝ)^2 * (Fintype.card K : ℝ)^c.natDegree *
      weight c b := by
  rw [weil_bridge hψ hc a b]
  have h := FruitG1.CompositeWeil.bound ho hc hψ.asChar_ne b a
  apply (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  exact mul_le_mul (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (factorSet_card hc.ne_zero) 2) (by positivity))
    (common_weight hc.ne_zero a b) (by positivity) (by positivity)

lemma weil_mean (hψ : Good ψ) (ho : Odd (Fintype.card K)) (hc : c.Monic) (a : K[X]) (j : ℕ) :
    mass ((V K j).erase 0) (Kl ψ c a) ≤
      ((divs c).card : ℝ)^3 * (Fintype.card K : ℝ)^(c.natDegree+j) := by
  apply (sum_le_sum fun b _ => weil_sq hψ ho hc a b).trans
  rw [← mul_sum]
  apply (mul_le_mul_of_nonneg_left
    (weight_mean (Finset.Subset.refl ((V K j).erase 0)) hc.ne_zero) (by positivity)).trans
  rw [pow_add]
  exact le_of_eq (by ring)

end DSWBlock

end

end zWeil

section zWeilWindow

/-! The range supplied by simultaneous short rows and columns. -/

noncomputable section
open Polynomial Finset CuspWindow
open OddEulerRemoval (divs)
open scoped Classical
namespace DSWBlock
variable {K : Type} [Field K] [Fintype K]
variable {ψ : K → ℂ} {Q c : K[X]} {i j r d : ℕ}

omit [Fintype K] in
lemma cs_mul (s : Finset K[X]) (f g : K[X] → ℂ) :
    ‖∑ l ∈ s, f l * g l‖^2 ≤ mass s f * mass s g := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s (fun l => f l * g l)) 2).trans ?_
  simp only [norm_mul]
  exact sum_mul_sq_le_sq_mul_sq _ _ _

lemma weil_row (hψ : Good ψ) (ho : Odd (Fintype.card K)) (hc : c.Monic) (a : K[X])
    (j : ℕ) {f : K[X] → ℂ} (hf : f 0 = 0) :
    ‖∑ l ∈ V K j, f l * Kl ψ c a l‖^2 ≤
      ((divs c).card : ℝ)^3 * (Fintype.card K : ℝ)^(c.natDegree+j) * mass (V K j) f := by
  rw [← sum_erase_add _ _ (zero_mem K j), hf, zero_mul, add_zero, mul_comm _ (mass _ _)]
  apply (cs_mul ((V K j).erase 0) f (Kl ψ c a)).trans
  exact mul_le_mul (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => sq_nonneg _))
    (weil_mean hψ ho hc a j) (mass_nonneg _ _) (mass_nonneg _ _)

lemma weil_sum (hψ : Good ψ) (ho : Odd (Fintype.card K)) (hQ : Q.Monic) (hr : Q.natDegree = r)
    (hd : r ≤ d) (H : K[X]) (i j : ℕ) {U : ℝ}
    (hu : ∀ c ∈ mods Q d, ((divs c).card : ℝ) ≤ U) (hu₀ : 0 ≤ U)
    {f : K[X] → ℂ} (hf : f 0 = 0) :
    mass ((V K i).erase 0) (block ψ Q H j d f) ≤ U^3 *
      (Fintype.card K : ℝ)^(2*(d-r)+i+d+j) * mass (V K j) f := by
  let E := U^3 * (Fintype.card K : ℝ)^(d+j) * mass (V K j) f
  have he : 0 ≤ E := mul_nonneg (by positivity) (mass_nonneg _ _)
  have hh (c) (hc : c ∈ mods Q d) :
      mass ((V K i).erase 0) (fun m => ∑ l ∈ V K j, f l * Kl ψ c (H*m) l) ≤
        (Fintype.card K : ℝ)^i * E := by
    obtain ⟨hm,hn⟩ := (mem_mods.mp hc).1
    have hs := Nat.cast_le (α := ℝ) |>.mpr (card_le_card (erase_subset (0 : K[X]) (V K i)))
    rw [CuspWindow.count, Nat.cast_pow] at hs
    apply le_trans _ (mul_le_mul_of_nonneg_right hs he)
    rw [← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun m _ => ?_
    apply (weil_row hψ ho hm (H*m) j hf).trans
    rw [hn]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (hu c hc) 3) (by positivity)) (mass_nonneg _ _)
  rw [show block ψ Q H j d f = _ from funext (block_eq ψ Q H j d f)]
  apply (mass_sum_bound _ _ (fun c m => ∑ l ∈ V K j, f l * Kl ψ c (H*m) l) _ hh).trans
  rw [card_mods hQ hr hd, Nat.cast_pow, ← pow_mul, Nat.mul_comm (d-r),
    pow_add _ (2*(d-r)+i+d), pow_add _ (2*(d-r)+i), pow_add _ (2*(d-r))]
  unfold E
  rw [pow_add]
  exact le_of_eq (by ring)

lemma weil_power {q A ε : ℝ} (hq : 1 ≤ q) (hA : 0 < A) (hd : r ≤ d)
    (hw : (d : ℝ)+i+j ≤ 2*r + ε*d) :
    (A * q^(ε/3*(d:ℝ)))^3 * q^(2*(d-r)+i+d+j) ≤ A^3 * q^(2*(1+ε)*d) := by
  have hq' := zero_lt_one.trans_le hq
  rw [mul_pow, ← Real.rpow_mul_natCast hq'.le, mul_assoc,
    ← Real.rpow_natCast q (2*(d-r)+i+d+j), ← Real.rpow_add hq']
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.rpow_le_rpow_of_exponent_le hq
  push_cast [Nat.cast_sub hd]
  linarith

theorem weil_window (hψ : Good ψ) (ho : Odd (Fintype.card K)) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ (Q H : K[X]) (r i j d : ℕ),
    Q.Monic → Q.natDegree = r → H ≠ 0 → IsCoprime Q H →
    i ≤ r → r ≤ d → i+H.natDegree ≤ 2*d →
    (d : ℝ)+i+j ≤ 2*r + ε*d → ∀ f : K[X] → ℂ,
      mass ((V K i).erase 0) (block ψ Q H j d f) ≤
        A * (Fintype.card K : ℝ)^(2*(1+ε)*d) * mass (V K j) f := by
  obtain ⟨A,hA,ha⟩ := budget ho (show 0 < ε/3 by positivity)
  obtain ⟨B,hB,hb⟩ := zero_col hψ ho hε
  refine ⟨2*(A^3+B), by positivity, ?_⟩
  intro Q H r i j d hQ hr hn hH hi hd ht hw f
  refine combine_zero (by positivity) (by positivity) (hb Q H r i d hQ hr hn hH hi hd ht) ?_ f
  intro g hg
  apply le_trans _ (mul_le_mul_of_nonneg_right (weil_power (q_ge_one K) hA hd hw)
    (mass_nonneg _ _))
  refine weil_sum hψ ho hQ hr hd H i j ?_ (by positivity) hg
  intro c hc
  obtain ⟨hm,he⟩ := (mem_mods.mp hc).1
  simpa only [he] using ha c hm.ne_zero

end DSWBlock

end

end zWeilWindow

section zLinearLevel

/-! The whole short-residue part, and hence all degrees at a linear level. -/

noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical
namespace DSWBlock
variable {K : Type} [Field K] [Fintype K]
variable {ψ : K → ℂ} {Q H : K[X]} {i j d r : ℕ}

def completed (ψ : K → ℂ) (Q H : K[X]) (k : ℕ) (m l : K[X]) :=
  ∑ y ∈ (V K (k+1)).erase 0, residueSum ψ Q k (H*m) l y

def completedBlock (ψ : K → ℂ) (Q H : K[X]) (j d : ℕ) (f : K[X] → ℂ) (m : K[X]) :=
  ∑ l ∈ V K j, f l * completed ψ Q H (d-Q.natDegree) m l

lemma completed_bound (hψ : Good ψ) (ho : Odd (Fintype.card K)) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ (Q H : K[X]) (r i j d : ℕ), Q.Monic → Q.natDegree = r →
      H ≠ 0 → i ≤ r → j ≤ r → r ≤ d → i+r+H.natDegree ≤ 2*d → ∀ f : K[X] → ℂ,
      mass ((V K i).erase 0) (completedBlock ψ Q H j d f) ≤
        A * (Fintype.card K : ℝ)^(2*(1+ε)*d) * mass (V K j) f := by
  obtain ⟨A,hA,ha⟩ := complete_loss ho hε
  refine ⟨A^2, by positivity, ?_⟩
  intro Q H r i j d hQ hr hn hi hj hd hdeg f
  subst r
  apply window_bound (completed ψ Q H (d-Q.natDegree)) A ε hi hj hd _ f
  intro m hm l hl
  obtain ⟨hm₀,hm'⟩ := ne_zero_short hm
  apply (complete_range_bound hψ hQ (V_subset hj hl) (mul_ne_zero hn hm₀)
    (k := d-Q.natDegree) (by rw [natDegree_mul hn hm₀]; omega)).trans
  exact ha d _ _ (Nat.sub_le _ _) (mul_ne_zero hn hm₀) (by rw [natDegree_mul hn hm₀]; omega)

lemma linear_eq (hψ : Good ψ) (hQ : Q.Monic) (hr : Q.natDegree = 1) (hd : 1 ≤ d)
    (H : K[X]) (j : ℕ) (f : K[X] → ℂ) :
    block ψ Q H j d f = completedBlock ψ Q H j d f := by
  funext m
  refine sum_congr rfl fun l _ => ?_
  rw [entry_residues hψ hQ hr hd hd, completed, hr, Nat.sub_add_cancel hd]

theorem linear_level (hψ : Good ψ) (ho : Odd (Fintype.card K)) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ (Q H : K[X]) (i j d : ℕ),
    Q.Monic → Q.natDegree = 1 → H ≠ 0 → IsCoprime Q H →
    1 ≤ i → i ≤ 1 → j ≤ 1 → 1 ≤ d → i+j+H.natDegree ≤ 2*d → ∀ f : K[X] → ℂ,
      mass ((V K i).erase 0) (block ψ Q H j d f) ≤
        A * (Fintype.card K : ℝ)^(2*(1+ε)*d) * mass (V K j) f := by
  obtain ⟨A,hA,ha⟩ := completed_bound hψ ho hε
  obtain ⟨B,_,hb⟩ := zero_block hψ ho hε
  refine ⟨max A B, lt_max_of_lt_left hA, ?_⟩
  intro Q H i j d hQ hr hn hH _ hi hj hd ht f
  have hp : 0 ≤ (Fintype.card K : ℝ)^(2*(1+ε)*d) := by positivity
  interval_cases j
  · exact (hb Q H 1 i d hQ hr hn hH hi hd (by omega) f).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hp)
        (mass_nonneg _ _))
  · rw [linear_eq hψ hQ hr hd]
    exact (ha Q H 1 i 1 d hQ hr hn hi hj hd ht f).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hp)
        (mass_nonneg _ _))

end DSWBlock

end

end zLinearLevel
