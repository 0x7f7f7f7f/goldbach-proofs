import Conjectures.Goldbach.Ogp01AnglesTypical.Book010Line
import Conjectures.Goldbach.Ogp01AnglesTypical.Book038Cubic
import Conjectures.Goldbach.Ogp01AnglesTypical.Book073TwistLog
-- SPDX-License-Identifier: Apache-2.0

namespace Ogp01AnglesTypicalProof

-- Siegel.Sign
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.RealTwist
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex
open scoped ComplexOrder
open Metric
variable {F G H : ℂ → ℂ} {a₀ : ℕ → ℂ}
  {X Y x₀ y₀ σ η δ ρ h A B C D L M T R d K : ℝ}
variable {v l : ℝ}
lemma Center.value (hc : Center F G v) (hv : 0 < v) :
    0 ≤ (F (↑(1+v:ℝ))).re := by
  have h : 1 ≤ G (↑(1+v:ℝ)) := by simpa [ec] using hc.one
  have h' : 1 ≤ (G (↑(1+v:ℝ))).re := h.1
  rw [hc.equal.eq_of_nhds,Pi.mul_apply,gap,id_eq,neg_add_eq_sub,
    show (↑(1+v:ℝ):ℂ)-1 = v by push_cast;ring,re_ofReal_mul]
  exact mul_nonneg hv.le (zero_le_one.trans h')
lemma Center.sign (hc : Center F G v) (hd : Disk F (1+v) R M)
    (hv : 0 < v) (hr : 2*v < R) (hh : 0 < h) (hh' : h ≤ v)
    (hn : ∀ l : ℝ, 0 ≤ l → l ≤ h → F (1-l) ≠ 0)
    (hp : ∀ z : ℂ, 1 < z.re → F z ≠ 0) :
    0 ≤ (F (1-h)).re := by
  have hu (t : ℝ) (ht : t ∈ Set.Icc (1-h) (1+v)) : |1+v-t| < R := by
    obtain ⟨ht,ht'⟩ := ht
    rw [abs_of_nonneg (sub_nonneg.mpr ht')]
    linarith
  have ht : ContinuousOn (fun t : ℝ => (F t).re) (Set.Icc (1-h) (1+v)) := by
    intro t h
    have ha : (t:ℂ) ∈ closedBall ((1+v:ℝ):ℂ) R := by
      rw [mem_closedBall_iff_norm,norm_sub_rev,← ofReal_sub,norm_real,Real.norm_eq_abs]
      exact (hu _ h).le
    exact (continuous_re.continuousAt.comp ((hd.analytic t ha).continuousAt.comp
      continuous_ofReal.continuousAt)).continuousWithinAt
  by_contra! hg
  have he : (F (↑(1-h:ℝ))).re ≤ 0 := by push_cast; exact hg.le
  obtain ⟨t,ht,hz⟩ := intermediate_value_Icc (by linarith) ht (show (0:ℝ) ∈
    Set.Icc (F (↑(1-h:ℝ))).re (F (↑(1+v:ℝ))).re from ⟨he,hc.value hv⟩)
  have hi := hc.real hd (hu t ht)
  rw [show (↑(1+v:ℝ):ℂ) - (↑(1+v-t:ℝ):ℂ) = t by push_cast;ring] at hi
  have hz' : F t = 0 := Complex.ext hz hi
  rcases le_or_gt t 1 with ht'|ht'
  · exact hn (1-t) (by linarith) (by linarith [ht.1])
      (by push_cast;rw [sub_sub_cancel];exact hz')
  exact hp _ ht' hz'
end GLPrime.Eisen.RealTwist
end
end

-- Siegel.Equivalent
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.RealTwist
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Line GLPrime.Line.Series
open Quartic Quartic.Axis
open Metric
open Real (log exp)
variable {X Y x₀ y₀ t₀ σ η δ ρ u₀ v₀ h A B C D H T R d K : ℝ} {b₀ c₀ : ℕ}
  {F G : ℂ → ℂ} {a₀ b' : ℕ → ℂ} {W : ℕ → ℝ} {ψ : DirichletCharacter ℂ q}
open scoped ComplexOrder
variable (hsys : TransformSystem W d C)
open General (combine combine_nat)
open Axis (weighted)
variable {v : ℝ}
include hsys in
lemma same_twist (he : χ^2=1) (ha : combine (χ,ψ)=1) (hq : 0 < q) (hQ : 0 < Q)
    (n : ℕ) (hn : n ∉ (Q*q).primeFactors) :
    Axis.weighted W χ n = Axis.weighted W ψ n := by
  by_cases hp : n.Prime
  · have hu := hp.coprime_iff_not_dvd.mpr (show ¬n ∣ Q*q from fun h =>
      hn (Nat.mem_primeFactors.mpr ⟨hp,h,(mul_pos hQ hq).ne'⟩))
    have ht : χ n * ψ n = 1 := by
      rw [← combine_nat,ha,MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr hu)]
    have hs : χ n ^ 2 = 1 := by
      rw [← MulChar.pow_apply' χ two_ne_zero,he,MulChar.one_apply
        ((ZMod.isUnit_iff_coprime _ _).mpr (hu.of_dvd_right (dvd_mul_right _ _)))]
    have hv : χ n = ψ n := by
      calc
        χ n = χ n * (χ n * ψ n) := by rw [ht,mul_one]
        _ = ψ n := by rw [← mul_assoc,← sq,hs,one_mul]
    rw [Axis.weighted,Axis.weighted,hv]
  simp [Axis.weighted,hsys.nonprime n hp]
variable [NeZero Q] [NeZero q]
lemma TransformSystem.equivalent (he : χ^2=1) (hψ : ψ^2=1) (ha : combine (χ,ψ)=1)
    (hc : χ ≠ 1) (hp : ψ ≠ 1) (hz : ‖z-1‖ < d/4)
    (h : hsys.duo χ z ≠ 0) : hsys.duo ψ z ≠ 0 := by
  let S := (Q*q).primeFactors
  let g := Complex.exp ∘ diff S (Axis.weighted W χ) (Axis.weighted W ψ)
  have hu : ∀ p ∈ S, Nat.Prime p := fun p h => (Nat.mem_primeFactors.mp h).1
  have hg (z : ℂ) : AnalyticAt ℂ g z := (diff_analytic hu _ _ _).cexp
  have h₁ : AnalyticOnNhd ℂ (hsys.rep ψ) (ball 1 (d/4)) :=
    fun z hz => hsys.analytic ψ (mem_ball_iff_norm.mp hz).le
  have h₂ : AnalyticOnNhd ℂ (hsys.rep χ * g) (ball 1 (d/4)) :=
    fun z hz => (hsys.analytic χ (mem_ball_iff_norm.mp hz).le).mul (hg z)
  have hd := hsys.pos
  have heq : hsys.rep ψ =ᶠ[𝓝 1] hsys.rep χ * g := by
    apply germ (hsys.at_one ψ) ((hsys.at_one χ).mul (hg 1))
    intro s hs
    rw [Pi.mul_apply,hsys.right_np hψ hp hs,hsys.right_np he hc hs]
    unfold g
    rw [Function.comp_apply,change_eq hs hu (hsys.bounded χ) (hsys.bounded ψ)
      (same_twist hsys he ha (NeZero.pos _) (NeZero.pos _)),← Complex.exp_add,add_sub_cancel]
  have ht := h₁.eqOn_of_preconnected_of_eventuallyEq h₂ (convex_ball _ _).isPreconnected
    (mem_ball_self (by positivity)) heq (mem_ball_iff_norm.mpr hz)
  rw [TransformSystem.duo,Pi.mul_apply,ht,Pi.mul_apply,← mul_assoc]
  exact mul_ne_zero h (Complex.exp_ne_zero _)
omit [NeZero q] in
lemma TransformSystem.interval (hP : Polar W) (he : χ^2=1) (hc : χ ≠ 1) :
    ∃ h : ℝ, 0 < h ∧ h ≤ reach d C ∧ ∀ {q : ℕ} [NeZero q]
      (ψ : DirichletCharacter ℂ q), ψ^2=1 → ψ ≠ 1 → combine (χ,ψ)=1 →
      ∀ l : ℝ, 0 ≤ l → l ≤ h → hsys.duo ψ (1-l) ≠ 0 := by
  have ha : ContinuousAt (hsys.duo χ) 1 :=
    (hsys.at_one trivialOne).continuousAt.mul (hsys.at_one χ).continuousAt
  obtain ⟨r,hr,hh⟩ := Metric.mem_nhds_iff.mp (ha.eventually_ne (hsys.duo_ne hP he hc))
  have hv := reach_pos hsys.pos hsys.cost
  refine ⟨min (reach d C) (r/2),lt_min hv (by positivity),min_le_left _ _,?_⟩
  intro q inst ψ hψ hp ha l hl hl'
  have ht : ‖(1:ℂ)-l-1‖ = l := by
    rw [sub_right_comm,sub_self,zero_sub,norm_neg,Complex.norm_real,Real.norm_of_nonneg hl]
  apply hsys.equivalent he hψ ha hc hp
  · rw [ht]
    linarith [(le_min_iff.mp hl').1,reach_le hsys.pos hsys.cost,hsys.pos]
  exact hh (mem_ball_iff_norm.mpr (ht.trans_lt (by linarith [(le_min_iff.mp hl').2])))
end GLPrime.Eisen.RealTwist
end
end

-- Siegel.Siegel
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.RealTwist
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Line GLPrime.Line.Series
open Quartic Quartic.Axis
open Metric
open Real (log exp)
variable {X Y x₀ y₀ t₀ σ η δ ρ u₀ v₀ h A B C D H T R d K : ℝ} {b₀ c₀ : ℕ}
  {F G : ℂ → ℂ} {a₀ b' : ℕ → ℂ} {W : ℕ → ℝ} {ψ : DirichletCharacter ℂ q}
open scoped ComplexOrder
variable (hsys : TransformSystem W d C)
open General (combine combine_nat)
open Axis (weighted)
variable {v : ℝ}
lemma reach_small (hd : 0 < d) (hc : 0 < C) : 2*reach d C < d/4 := by
  linarith [reach_le hd hc]
theorem TransformSystem.lower_interval [NeZero q] (hr : Room d C j) (hq : Allowed j q)
    (he : ψ^2=1) (hp : ψ ≠ 1)
    (hh : 0 < h) (hh' : h ≤ reach d C) (h₀ : 4 ≤ h*size j)
    (hn : ∀ l : ℝ, 0 ≤ l → l ≤ h → hsys.duo ψ (1-l) ≠ 0) :
    (size j ^ 20)⁻¹ ≤ ‖hsys.rep ψ 1‖ := by
  have hv := reach_pos hsys.pos hsys.cost
  refine hsys.lower_duo hr hq he hp hh hh' h₀ ((hsys.duo_center he hp hv).sign
    (hsys.duo_disk hr.pos hq ψ) hv (reach_small hsys.pos hsys.cost) hh hh' hn ?_)
  intro z hz
  rw [hsys.duo_right he hp hz]
  exact mul_ne_zero (sub_ne_zero.mpr (fun h => by rw [h,Complex.one_re] at hz;exact lt_irrefl _ hz))
    (Complex.exp_ne_zero _)
def TransformSystem.Exceptional :=
  ∃ (q : ℕ) (_ : NeZero q) (ψ : DirichletCharacter ℂ q) (l : ℝ),
    ψ^2=1 ∧ ψ ≠ 1 ∧ 0 < l ∧ l ≤ reach d C ∧ hsys.duo ψ (1-l)=0
lemma large_at (q : ℕ) {h : ℝ} (hh : 0 < h) :
    ∀ᶠ j in atTop, Allowed j q ∧ 4 ≤ h*size j := by
  have ht : Tendsto size atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)
  filter_upwards [eventually_gt_atTop 0,ht.eventually (eventually_ge_atTop (q:ℝ)),
    ht.eventually (eventually_ge_atTop (4/h))] with j hj hq h₀
  exact ⟨hq.trans (le_self_pow₀ (by linarith [size_ge hj]) (by decide)),(div_le_iff₀' hh).mp h₀⟩
theorem TransformSystem.residue (hP : Polar W) :
    ∀ᶠ j in atTop, ∀ {q : ℕ} [NeZero q], Allowed j q →
      ∀ ψ : DirichletCharacter ℂ q, ψ^2=1 → ψ ≠ 1 → (size j ^ 20)⁻¹ ≤ ‖hsys.rep ψ 1‖ := by
  by_cases he : hsys.Exceptional
  · obtain ⟨Q,iQ,χ,l,hχ,hc,hl,hl',hz⟩ := he
    obtain ⟨h,hh,hh',hv⟩ := hsys.interval hP hχ hc
    filter_upwards [hsys.room,large_at Q hl,large_at Q hh] with j hr hQ h₀ q _ hq ψ hψ hp
    by_cases ha : combine (χ,ψ) = 1
    · exact hsys.lower_interval hr hq hψ hp hh hh' h₀.2 (hv ψ hψ hp ha)
    exact hsys.lower_quad hr hQ.1 hq hχ hψ hc hp ha hl hl' hQ.2 hz
  filter_upwards [hsys.room] with j hr q inst hq ψ hψ hp
  apply hsys.lower_interval hr hq hψ hp (reach_pos hsys.pos hsys.cost) le_rfl hr.step
  intro l hl hl'
  rcases eq_or_lt_of_le hl with rfl|hl
  · simpa using hsys.duo_ne hP hψ hp
  exact fun hn => he ⟨q,inst,ψ,l,hψ,hp,hl,hl',hn⟩
theorem TransformSystem.siegel (hP : Polar W) :
    ∀ᶠ j in atTop, ∀ {q : ℕ} [NeZero q], Allowed j q →
      ∀ ψ : DirichletCharacter ℂ q, ψ^2=1 → ψ ≠ 1 →
      ∀ z : ℂ, ‖z-1‖ ≤ (size j ^ 40)⁻¹ → ‖logDeriv (hsys.rep ψ) z‖ ≤ size j ^ 27 := by
  filter_upwards [hsys.residue hP,hsys.room] with j h hr q inst hq ψ hψ hp z hz
  exact (hsys.interpolation ψ hr.pos (hq.expand hr.pos) hr.cap).log_bound (size_ge hr.pos)
    (by rw [mul_comm];exact hr.step) (h hq ψ hψ hp) hz
end GLPrime.Eisen.RealTwist
end
end

-- Axis.Prime
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Axis
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Line GLPrime.Line.Series
open Goldbach GoldbachSubexp
open Metric
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d K : ℝ} {b c : ℕ}
  {F G : ℂ → ℂ} {a a' g : ℕ → ℂ} {f : ℕ → ℝ} {ψ : DirichletCharacter ℂ q}
open OGP Square
open GLPrime.Line.Satake (P sym)
variable (m₀ : Datum)
open Law.Trunc
def sums (N k : ℕ) (a : ℕ → ℂ) (m : ℕ) (ψ : DirichletCharacter ℂ q) (n : ℕ) :=
  ∑ i ∈ range (n+1), scalar (sym N k a m ψ) i
lemma fourth_difference (ψ : DirichletCharacter ℂ q) (n : ℕ) :
    sums m₀.L m₀.k m₀.c 4 ψ n =
      ∑ i ∈ range (n+1), scalar (packet4 m₀ ψ) i -
      ∑ i ∈ range (n+1), scalar (values m₀ ψ 2) i := by
  simp only [sums,packet4,values,scalar,Pi.add_apply,mul_add,sum_add_distrib, add_sub_cancel_right]
def Low (m : ℕ) := m = 2 ∨ m = 4
theorem raw_estimate :
    ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ}, 0 < q → (q:ℝ) ≤ limitQ X^2 →
      ∀ ψ : DirichletCharacter ℂ q, eligible ψ → ∀ n : ℕ, (n:ℝ) ≤ X →
      ∀ m : ℕ, Low m → ‖sums m₀.L m₀.k m₀.c m ψ n‖ ≤ 2*(X/(limitQ X)^8) := by
  obtain ⟨_,h₂⟩ := family_second m₀
  obtain ⟨_,h₄⟩ := family_packet m₀
  filter_upwards [h₂.estimate,h₄.estimate] with X hH hG q hq ht ψ hp n hn m hm
  have hs := hH hq ht ψ hp n hn
  have hh := hG hq ht ψ hp n hn
  rw [matches_second] at hs
  rw [matches_packet] at hh
  rcases hm with rfl|rfl
  · exact hs.trans (by linarith [(norm_nonneg _).trans hs])
  rw [fourth_difference]
  exact (norm_sub_le _ _).trans ((add_le_add hh hs).trans_eq (by ring))
variable {ξ : DirichletCharacter ℂ N}
lemma scalar_mul (a : ℕ → ℂ) (N k m : ℕ) (ψ : DirichletCharacter ℂ q) (n : ℕ) :
    scalar (sym N k a m ψ) n =
      scalar (sym N k a m (1:DirichletCharacter ℂ 1)) n * ψ n := by
  have he : IsUnit (n : ZMod 1) := Subsingleton.elim (n:ZMod 1) 1 ▸ isUnit_one
  unfold scalar sym
  split
  · rw [MulChar.one_apply he,mul_one,mul_assoc]
  simp
lemma adjust {a' : ℕ → ℂ} (h : ∀ᶠ p : ℕ in atTop, p.Prime →
    a p = a' p ∧ ¬p ∣ N ∧ ¬p ∣ P) (m : ℕ) (k : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {q : ℕ} (ψ : DirichletCharacter ℂ q) (n : ℕ),
      ‖sums N k a m ψ n - sums P k a' m ψ n‖ ≤ D := by
  obtain ⟨d,hd⟩ := eventually_atTop.1 h
  let ρ := (1 : DirichletCharacter ℂ 1)
  let w := fun n => ‖scalar (sym N k a m ρ) n - scalar (sym P k a' m ρ) n‖
  refine ⟨∑ n ∈ range d, w n, sum_nonneg (fun _ _ => norm_nonneg _),?_⟩
  intro q ψ n
  let S := range (n+1)
  rw [sums,sums,← sum_sub_distrib]
  have he : ∑ i ∈ S ∩ range d, w i = ∑ i ∈ S, w i := by
    refine sum_subset inter_subset_left ?_
    intro i hi hh
    have hi' : d ≤ i := le_of_not_gt (fun hv => hh (mem_inter.mpr ⟨hi,mem_range.mpr hv⟩))
    by_cases hp : i.Prime
    · obtain ⟨hi₁,hi₂,hi₃⟩ := hd _ hi' hp
      simp [w,scalar,sym,hp,hi₂,hi₃,HolShift.absolute,normalized,hi₁]
    simp [w,scalar,sym,hp]
  apply (norm_sum_le _ _).trans
  apply le_trans (b := ∑ i ∈ S, w i)
  · apply sum_le_sum
    intro i _
    rw [scalar_mul a,scalar_mul a',← sub_mul,norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (ψ.norm_le_one _)
  rw [← he]
  exact sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _ => norm_nonneg _)
end GLPrime.Eisen.Quartic.Axis
end
end

-- Axis.All
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Axis
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Line GLPrime.Line.Series
open Goldbach GoldbachSubexp
open Metric
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d K : ℝ} {b c : ℕ}
  {F G : ℂ → ℂ} {a a' g : ℕ → ℂ} {f : ℕ → ℝ} {ψ : DirichletCharacter ℂ q}
open OGP Square
open GLPrime.Line.Satake (P sym)
variable (m₀ : Datum)
open Law.Trunc
variable {ξ : DirichletCharacter ℂ N} {ζ : ℂ → ℂ} {θ : ℕ → ℝ}
open HolShift (HasCM)
lemma absorb (A : ℝ) : ∀ᶠ X : ℝ in atTop, A ≤ X / (limitQ X)^8 := by
  filter_upwards [Law.Trunc.ready,setup,Real.tendsto_log_atTop.eventually_ge_atTop A]
    with X hr hx ha
  exact (((ha.trans (le_self_pow₀ (by linarith [hx.log_large] : 1 ≤ Real.log X)
    (by decide : 32 ≠ 0))).trans hx.saving).trans (le_self_pow₀ hx.lo
    (by decide : 3 ≠ 0))).trans (hx.tiny hr)
theorem all_sums (hf : Form N k ξ a) (hn : ¬HasCM a) :
    ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ}, 0 < q → (q:ℝ) ≤ limitQ X^2 →
      ∀ ψ : DirichletCharacter ℂ q, eligible ψ → ∀ n : ℕ, (n:ℝ) ≤ X →
      ∀ m : ℕ, Low m → ‖sums N k a m ψ n‖ ≤ 3*(X/(limitQ X)^8) := by
  obtain ⟨m₀,rfl,h⟩ := Mertens.witness hf hn
  have he : ∀ᶠ p in atTop, Nat.Prime p → a p = m₀.c p ∧ ¬p ∣ N ∧ ¬p ∣ m₀.L := by
    filter_upwards [h,eventually_gt_atTop N,eventually_gt_atTop m₀.L] with p hp hi ht h'
    exact ⟨(hp h').symm,Nat.not_dvd_of_pos_of_lt hf.level hi,
      Nat.not_dvd_of_pos_of_lt m₀.form.level ht⟩
  obtain ⟨D,_,hd⟩ := adjust he 2 m₀.k
  obtain ⟨B,_,hb⟩ := adjust he 4 m₀.k
  filter_upwards [absorb D,absorb B,raw_estimate m₀] with X hD hB hh q hq ht ψ hp n hy m hm
  have hv := hh hq ht ψ hp n hy m hm
  apply (norm_le_norm_sub_add _ (sums m₀.L m₀.k m₀.c m ψ n)).trans
  rcases hm with rfl|rfl
  · linarith only [hv,hD,hd ψ n]
  linarith only [hv,hB,hb ψ n]
theorem angle_estimate (hf : Form N k ξ a) (hn : ¬HasCM a) (h : Angles k ξ a ζ θ) :
    ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ}, 0 < q → (q:ℝ) ≤ limitQ X^2 →
      ∀ ψ : DirichletCharacter ℂ q, eligible ψ → ∀ n : ℕ, (n:ℝ) ≤ X →
      ∀ m : ℕ, Low m →
      ‖∑ p ∈ GLPrime.good N (n:ℝ), ψ p * ((Real.log p:ℂ)*U m (θ p))‖ ≤ 3*(X/(limitQ X)^8) := by
  filter_upwards [all_sums hf hn] with X hu q hq ht ψ hp n hy m hm
  have hi : m % 2 = 0 := by rcases hm with rfl|rfl <;> decide
  have hv := hu hq ht ψ hp n hy m hm
  rw [sums,Satake.sym_eq h,← rotated_sum] at hv
  simpa only [Line.rotated,hi,pow_zero,one_mul,Circle.coeff] using hv
end GLPrime.Eisen.Quartic.Axis
end
end

-- Axis.First
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Axis
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Line GLPrime.Line.Series
open Goldbach GoldbachSubexp
open Metric
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d K : ℝ} {b c : ℕ}
  {F G : ℂ → ℂ} {a a' g : ℕ → ℂ} {f : ℕ → ℝ} {ψ : DirichletCharacter ℂ q}
open OGP
open GLPrime.Line.Satake (sym)
open Law.Trunc
variable {ξ : DirichletCharacter ℂ N} {ζ : ℂ → ℂ} {θ : ℕ → ℝ}
open HolShift (HasCM absolute)
def principal (N k : ℕ) (a : ℕ → ℂ) :=
  sym N k a 4 (1:DirichletCharacter ℂ 1) + sym N k a 2 (1:DirichletCharacter ℂ 1)
lemma principal_bound (hf : Form N k ξ a) :
    ∃ H : ℝ, ∀ n, ‖principal N k a n‖ ≤ H := by
  obtain ⟨B,hB⟩ := sym_bounded hf 4 (1:DirichletCharacter ℂ 1)
  obtain ⟨D,hD⟩ := sym_bounded hf 2 (1:DirichletCharacter ℂ 1)
  exact ⟨B+D,fun n => (norm_add_le _ _).trans (add_le_add (hB n) (hD n))⟩
lemma stable_principal (hf : Form N k ξ a) (hn : ¬HasCM a) :
    Stable (principal N k a) := by
  obtain ⟨m₀,rfl,hm⟩ := Mertens.witness hf hn
  obtain ⟨H,hH⟩ := principal_bound hf
  obtain ⟨d,hd⟩ := eventually_atTop.mp (hm.and
    ((eventually_gt_atTop N).and (eventually_gt_atTop m₀.L)))
  apply (stable_packet m₀).change (S := (range d).filter Nat.Prime)
    (fun _ hh => (mem_filter.mp hh).2) (Square.packet_bound m₀ _) hH
  intro p hp
  simp only [principal,Square.packet4,Square.values,Pi.add_apply]
  by_cases hv : p.Prime
  · have hu : d ≤ p := le_of_not_gt fun h => hp (mem_filter.mpr ⟨mem_range.mpr h,hv⟩)
    obtain ⟨he,hi,hl⟩ := hd p hu
    have h₁ := Nat.not_dvd_of_pos_of_lt hf.level hi
    have h₂ := Nat.not_dvd_of_pos_of_lt m₀.form.level hl
    simp [sym,hv,h₁,h₂,absolute,normalized,he hv]
  simp [sym,hv]
lemma principal_upper (hf : Form N k ξ a) (hn : ¬HasCM a) :
    ∃ D : ℝ, 0 < D ∧ ∀ δ : ℝ, 0 < δ → δ*D ≤ 1/100 →
      Upper (Line.test δ) (fun n => -project (principal N k a) 0 n) (1/(25*δ)) := by
  obtain ⟨M,hm⟩ := principal_bound hf
  obtain ⟨C,hc,h⟩ := (stable_principal hf hn).estimate hm
    (by intro n hn;simp [principal,sym,hn])
  refine ⟨C,hc,fun δ hd hh => ?_⟩
  obtain ⟨_,hp,hp'⟩ := h 0 δ hd hh (by rw [abs_zero];positivity)
  have hu := projected (test_gt hd) hm 0
  have hv := hp.positive (x:=-_) (by rw [neg_neg];exact hu) hp'
  rw [show (4:ℝ)/(25*δ)=4*(1/(25*δ)) by ring] at hv
  exact ⟨_,by simpa only [neg_one_mul] using hu.mul (-1),by linarith only [hv]⟩
lemma majorant (hx : 0 ≤ x) (hy : x ≤ 2) :
    x ≤ 17/18 + 1/2*(x^2-1) + 1/18*(-((x^2-1)^2-1)) := by
  have hh : (x+1)^2 ≤ 9 := by nlinarith
  nlinarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg (x-1))]
lemma first_positive (ht : Angles k ξ a ζ θ) (ψ : DirichletCharacter ℂ q) (u : ℝ) (n : ℕ) :
    0 ≤ (17/18*1 + 1/2*evenAt N k a 2 n + 1/18*(-project (principal N k a) 0 n)) +
      project (sym N k a 1 ψ) u n := by
  by_cases hp : n.Prime ∧ ¬n ∣ N
  · let x := absolute k a n
    have hx : 0 ≤ x := norm_nonneg _
    have hy : x ≤ 2 := by
      unfold x
      rw [ht.value hp.1 hp.2,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
      linarith [Real.abs_cos_le_one (θ n)]
    have he : project (principal N k a) 0 n = (x^2-1)^2-1 := by
      rw [show project (principal N k a) 0 n =
          evenAt N k a 4 n + evenAt N k a 2 n by
            simp only [principal,evenAt,project,Pi.add_apply,add_mul,Complex.add_re],
        even_on hp 2,even_on hp 1]
      exact (Square.p₂_sq x).trans (by rw [Square.p₂])
    rw [even_on hp 1,he,odd_on hp (by decide : 1 % 2 = 1)]
    change 0 ≤ 17/18*1 + 1/2*Satake.P x 2 + 1/18*(-((x^2-1)^2-1)) +
      x*scalarX (normalized k a n) ψ u n
    rw [Square.p₂]
    linarith only [majorant hx hy,mul_le_mul_of_nonneg_left
      (abs_le.mp (x_small (normalized k a n) ψ u hp.1)).1 hx]
  norm_num [principal,evenAt,project,sym,hp]
end GLPrime.Eisen.Quartic.Axis
end
end

-- Axis.Edge
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Axis
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Line GLPrime.Line.Series
open Goldbach GoldbachSubexp
open Metric
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d K : ℝ} {b c : ℕ}
  {F G : ℂ → ℂ} {a a' g : ℕ → ℂ} {f : ℕ → ℝ} {ψ : DirichletCharacter ℂ q}
open OGP
open GLPrime.Line.Satake (sym)
open Law.Trunc
variable {ξ : DirichletCharacter ℂ N} {ζ : ℂ → ℂ} {θ : ℕ → ℝ}
open HolShift (HasCM absolute)
theorem first_safe (hf : Form N k ξ a) (hn : ¬HasCM a) (ht : Angles k ξ a ζ θ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {q : ℕ}, 0 < q → ∀ ψ : DirichletCharacter ℂ q,
      Safe (sym N k a 1 ψ) C q := by
  obtain ⟨A,hA,hW⟩ := weight_size
  obtain ⟨D,hD,hv⟩ := principal_upper hf hn
  obtain ⟨B,hB,hb⟩ := degree_two hf hn
  let C := A+B+D+1
  have hC : 1 ≤ C := by unfold C;linarith
  refine ⟨C,hC,?_⟩
  intro q hq ψ u δ hd hδ
  have hs := small_of hC hd hδ
  have hz := le_mul_of_one_le_right (zero_le_one.trans hC) (toll_base q u)
  have h₀ := hs.constant hW (by unfold C at *;linarith)
  have h₂ := hs.even hf hq (hb _ one_pos 1) hB (by unfold C;linarith)
  have hv' := hv δ hd (by
    have hh : D ≤ C*toll q u := (show D ≤ C by unfold C;linarith).trans hz
    linarith only [hδ,mul_le_mul_of_nonneg_left hh hd.le])
  have hh := ((h₀.mul (by norm_num : (0:ℝ) ≤ 17/18)).add
    (h₂.mul (by norm_num : (0:ℝ) ≤ 1/2))).add (hv'.mul (by norm_num : (0:ℝ) ≤ 1/18))
  refine ⟨_,hh.mono ?_,first_positive ht ψ u⟩
  field_simp
  linarith only [hδ]
lemma narrow (hK : 1 ≤ K) (h : Edge F t (radius C q t) K) (hC : 1 ≤ C)
    (hd : 0 < δ) (hb : δ * ((10^16*C*K) * toll q t) ≤ 1/100000000) :
    (logDeriv F (point (Line.test δ) t)).re ≤ 1/(25*δ) := by
  have hc := zero_lt_one.trans_le hC
  have ht := toll_pos q t
  have h₁ : 20*δ ≤ radius C q t := by
    rw [radius,le_div_iff₀ (by positivity)]
    nlinarith only [hb,mul_le_mul_of_nonneg_left hK
      (show 0 ≤ δ*C*toll q t by positivity)]
  have hx : |(point (Line.test δ) t).re-1| ≤ radius C q t := by
    change |Line.test δ-1| ≤ _
    rw [Line.test,add_sub_cancel_left,abs_of_pos (by positivity : 0 < 20*δ)]
    exact h₁
  have hy : |(point (Line.test δ) t).im-t| ≤ radius C q t := by
    change |t-t| ≤ _
    rw [sub_self,abs_zero]
    exact (sized hC t q).1.le
  refine (Complex.re_le_norm _).trans ((h _ hx hy).2.2.trans ?_)
  rw [radius]
  field_simp
  linarith only [hb]
theorem narrow_good (hC : 1 ≤ C) (hA : 0 < A) (hW : WeightBound A)
    (ha : ∀ i, ‖a i‖ ≤ M) (hr : Rigid a D m q) (hD : D ≤ C) (hs : Safe a C q)
    (hd : 0 < δ) (hd' : δ ≤ 1/100) (hb : δ*B ≤ 1/100000000)
    (he : ∀ t : ℝ, |t| ≤ H+1 → (10^16*C*earned A M)*toll q t ≤ B) :
    Good a H δ B := by
  obtain ⟨F,hf,_,hu⟩ := hr.extract hD
  have hK := earned_one hA ((norm_nonneg _).trans (ha 0))
  have hc := zero_lt_one.trans_le hC
  refine ⟨F,hf,hd,hd',fun t ht => (hu t).grow ?_,hb,fun t ht =>
    narrow hK (hs.edge hC ha hf hu hA hW t) hC hd
      ((mul_le_mul_of_nonneg_left (he _ ht) hd.le).trans hb)⟩
  apply le_trans _ (he _ ht)
  apply mul_le_mul_of_nonneg_right _ (toll_pos q t).le
  exact le_trans (by linarith : C ≤ 10^16*C)
    (le_mul_of_one_le_right (by positivity) hK)
end GLPrime.Eisen.Quartic.Axis
end
end

-- Axis.Progressions
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Axis
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Line GLPrime.Line.Series
open Goldbach GoldbachSubexp
open Metric
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d K : ℝ} {b c : ℕ}
  {F G : ℂ → ℂ} {a a' g : ℕ → ℂ} {f : ℕ → ℝ} {ψ : DirichletCharacter ℂ q}
open OGP
open GLPrime.Line.Satake (sym)
open Law.Trunc
variable {ξ : DirichletCharacter ℂ N} {ζ : ℂ → ℂ} {θ : ℕ → ℝ}
open HolShift (HasCM absolute)
open OGP.Gain.Pairs (center)
def Contour (N k : ℕ) (a : ℕ → ℂ) (m : ℕ) (X : ℝ) :=
  ∀ {q : ℕ}, 0 < q → (q:ℝ) ≤ limitQ X^2 →
    ∀ ψ : DirichletCharacter ℂ q,
    Good (sym N k a m ψ) (height X) (width X) (funds X)
theorem first_contour (hf : Form N k ξ a) (hn : ¬HasCM a) (ht : Angles k ξ a ζ θ) :
    ∀ᶠ X : ℝ in atTop, Contour N k a 1 X := by
  obtain ⟨A,hA,hW⟩ := weight_size
  obtain ⟨D,hD,hd⟩ := rigid_one hf
  obtain ⟨B,hB,hb⟩ := first_safe hf hn ht
  let C := B+D
  have hC : 1 ≤ C := by unfold C;linarith
  obtain ⟨H,hH,hh⟩ := prime_bound hf
  let K := 10^16*C*earned A (H+1)
  have hk : 0 < K :=
    mul_pos (mul_pos (by norm_num) (zero_lt_one.trans_le hC))
      (zero_lt_one.trans_le (earned_one hA (by linarith)))
  filter_upwards [ready hk] with X hx q hq hq' ψ
  refine narrow_good hC hA hW (sym_one_bound hH hh N ψ) (hd q hq ψ) (by unfold C;linarith)
    ((hb hq ψ).grow (by unfold C;linarith)) hx.size.width_pos hx.size.small (by linarith [hx.cap])
    (fun t hv => hx.room q t hq' (by linarith [abs_nonneg t]))
lemma phase (ht : Angles k ξ a ζ θ) : Phase N (fun p => ζ (ξ p)) := by
  intro p hp hd
  have hu := (ZMod.isUnit_iff_coprime p N).mpr (hp.coprime_iff_not_dvd.mpr hd)
  have hz : ‖ξ p‖ = 1 := ξ.unit_norm_eq_one hu.unit
  have hv : ‖ζ (ξ p)‖ ^ 2 = 1 := by rw [← norm_pow,(ht p hp hd).1,hz]
  nlinarith [norm_nonneg (ζ (ξ p))]
lemma on_progressions (ht : Angles k ξ a ζ θ) (hN : 0 < N)
    (h : Setup X) (hr : Law.Trunc.Ready X) (hNX : (N:ℝ) ≤ limitQ X)
    (hb : (m:ℝ) ≤ center X^2) (hc : Contour N k a m X) :
    Circle.OnProgressions N (Circle.coeff θ m) X (limitQ X) (X/limitQ X^6) := by
  let ω : ℕ → ℂ := fun p => ζ (ξ p)
  have hω := phase ht
  have hp (q p : ℕ) (hd : N ∣ q) : ω p = ω (p % q) :=
    congrArg (fun x => ζ (ξ x)) (by
      rw [ZMod.natCast_eq_natCast_iff',Nat.mod_mod_of_dvd p hd])
  intro q hq hu i _ n hn
  have h₀ := mul_pos hq hN
  have h₁ : ((q*N:ℕ):ℝ) ≤ limitQ X ^ 2 := by
    rw [Nat.cast_mul,sq]
    exact mul_le_mul hu hNX (by positivity) (q_pos X).le
  have h₃ (ψ : DirichletCharacter ℂ (q*N)) :
      Good (Line.twist N θ ω m ψ) (height X) (width X) (funds X) := by
    rw [show Line.twist N θ ω m ψ = _ from (Satake.sym_eq ht _ ψ).symm]
    exact hc h₀ h₁ ψ
  have h₄ := bounded_mod hω hr h hb ((Nat.le_floor_iff hr.base.pos.le).mp hn) h₀ h₁ h₃
  have h₅ : 0 ≤ X/limitQ X^8 := div_nonneg hr.base.pos.le (pow_nonneg (q_pos X).le _)
  refine (split_bound (ω:=fun p => ω p^(m % 2)) h₀ (dvd_mul_right q N) h₅
    (fun p h => ?_) (fun p => congrArg (· ^ (m % 2)) (hp _ _ (dvd_mul_left N q))) h₄ i).trans ?_
  · obtain ⟨h₆,h₇⟩ := (mem_filter.mp h).2
    rw [norm_pow,hω _ h₆ h₇,one_pow]
  · refine (mul_le_mul_of_nonneg_right h₁ h₅).trans_eq ?_
    have := q_pos X
    field_simp
theorem first_primes (hf : Form N k ξ a) (hn : ¬HasCM a) (ht : Angles k ξ a ζ θ) :
    ∀ᶠ X : ℝ in atTop,
    Circle.OnProgressions N (Circle.coeff θ 1) X (limitQ X) (X/limitQ X^6) := by
  have hu : Tendsto limitQ atTop atTop := Real.tendsto_exp_atTop.comp scale_top
  filter_upwards [first_contour hf hn ht,setup,Law.Trunc.ready,hu.eventually_ge_atTop N]
    with X hc hs hr hN
  exact on_progressions ht hf.level hs hr hN (by rw [Nat.cast_one];exact one_le_pow₀ (by linarith [hr.y])) hc
end GLPrime.Eisen.Quartic.Axis
end
end

-- Axis.Rms
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Axis
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Line GLPrime.Line.Series
open Goldbach GoldbachSubexp
open Metric
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d K : ℝ} {b c : ℕ}
  {F G : ℂ → ℂ} {a a' g : ℕ → ℂ} {f : ℕ → ℝ} {ψ : DirichletCharacter ℂ q}
open OGP
open GLPrime.Line.Satake (sym)
open Law.Trunc
variable {ξ : DirichletCharacter ℂ N} {ζ : ℂ → ℂ} {θ : ℕ → ℝ}
open HolShift (HasCM absolute)
open GLPrime.Circle
open OGP.Gain.Pairs (center)
theorem rms_first (hf : Form N k ξ a) (hn : ¬HasCM a) (ht : Angles k ξ a ζ θ) :
    ∀ᶠ X : ℝ in atTop, ∀ g : ℕ → ℂ, Bounded g →
      energy N θ X g 1 ≤ 1600*X^3/Real.log X := by
  filter_upwards [first_primes hf hn ht,Law.Trunc.ready,total_bound,rest_eventually]
    with X hp hr h₁ h₂ g hg
  have h₀ : OnProgressions N (Circle.coeff θ 1) X (cut X) (X/(Real.log X)^26) := by
    intro q hq hu b hb H hH
    have hh := hu.trans ((pow_le_pow_right₀ hr.base.lo (by decide : 8 ≤ 32)).trans hr.lower)
    have he := (pow_le_pow_right₀ hr.base.lo (by decide : 26 ≤ 32)).trans (hr.lower.trans hr.inc)
    exact (hp q hq hh b hb H hH).trans (div_le_div_of_nonneg_left hr.base.pos.le
      (pow_pos hr.base.lp _) he)
  rw [show (1600:ℝ) = 400*((↑(1:ℕ):ℝ)+1)^2 by norm_num]
  refine combine hr.base (h₁ N) (θ:=θ) (m:=1) (fun x => ?_) hg (fun i hi => h₂ N i g hi hg)
  by_cases hu : Major X (cut X) x
  · exact Or.inl (major hr.base hu h₀)
  exact Or.inr (minor hr.base hu hg)
end GLPrime.Eisen.Quartic.Axis
end
end

-- Second.Periodic
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.RealTwist
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Line GLPrime.Line.Series
open Quartic Quartic.Axis
open Metric
open Real (log exp)
variable {X Y x₀ y₀ t₀ σ η δ ρ u₀ v₀ h A B C D H T R d K : ℝ} {b₀ c₀ : ℕ}
  {F G : ℂ → ℂ} {a₀ b' : ℕ → ℂ} {W : ℕ → ℝ} {ψ : DirichletCharacter ℂ q}
open Square (plain)
open Law.Trunc
variable {t v : ℝ} {m₀ : Datum}
lemma range_character [NeZero q] (hp : ψ ≠ 1) (n : ℕ) :
    ‖∑ i ∈ range n, ψ i‖ ≤ (q:ℝ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases le_or_gt n q with h|h
    · refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ 1
        (fun i _ => ψ.norm_le_one _)).trans ?_)
      simpa using (show (n:ℝ) ≤ q by exact_mod_cast h)
    have hi : (∑ i ∈ range q, ψ i) = 0 := by
      rw [← GLPrime.Registry.sum_reps, MulChar.sum_eq_zero_of_ne_one hp]
    have hv : n-q < n := by have := NeZero.pos q;omega
    rw [← Nat.add_sub_of_le h.le,sum_range_add,hi,zero_add]
    simpa only [Nat.cast_add,ZMod.natCast_self,zero_add] using ih _ hv
lemma character_count [NeZero q] (hp : ψ ≠ 1) (n : ℕ) :
    ‖Series.count (plain ψ) n‖ ≤ (q:ℝ) := by
  have ht : ψ 0 = 0 := by
    refine MulChar.map_nonunit _ ?_
    rw [← Nat.cast_zero,ZMod.isUnit_iff_coprime,Nat.coprime_zero_left]
    exact (nontrivial_level hp).ne'
  have he : (range (n+1)) = insert 0 (Icc 1 n) := by ext; simp;omega
  have hh := range_character hp (n+1)
  rw [he,sum_insert (by simp),Nat.cast_zero,ht,zero_add] at hh
  exact hh
lemma saver [NeZero q] (hp : ψ ≠ 1) (P : ℕ) [NeZero P] :
    Saving (base P ψ) 0 (1/4) ((P:ℝ)*(q+1)) := by
  have ht : inflated P ψ ≠ 1 := mt (DirichletCharacter.changeLevel_eq_one_iff _).mp hp
  refine ⟨by norm_num,by norm_num,by simp;positivity,fun n hn => ?_⟩
  rw [zero_mul,sub_zero]
  refine (character_count ht n).trans (le_trans ?_ (le_mul_of_one_le_right
    (by positivity : 0 ≤ (P:ℝ)*(q+1))
    (Real.one_le_rpow (by exact_mod_cast hn) (by norm_num : (0:ℝ) ≤ 1-1/4))))
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (by simp) (by positivity)
end GLPrime.Eisen.RealTwist
end
end

-- Second.Ordinary
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.RealTwist
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Line GLPrime.Line.Series
open Quartic Quartic.Axis
open Metric
open Real (log exp)
variable {X Y x₀ y₀ t₀ σ η δ ρ u₀ v₀ h A B C D H T R d K : ℝ} {b₀ c₀ : ℕ}
  {F G : ℂ → ℂ} {a₀ b' : ℕ → ℂ} {W : ℕ → ℝ} {ψ : DirichletCharacter ℂ q}
open Square (plain)
open Law.Trunc
variable {t v : ℝ} {m₀ : Datum}
lemma ordinary_bound (ψ : DirichletCharacter ℂ q) (n : ℕ) :
    ‖selected (plain ψ) n‖ ≤ 1 :=
  selected_bound zero_le_one (fun _ _ => ψ.norm_le_one _) n
lemma ordinary_flexible :
    ∃ H : ℝ, 0 < H ∧ ∀ {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q), ψ ≠ 1 →
      Flexible (selected (plain ψ)) H 0 4 q := by
  let P := (16:ℕ).factorial
  have hP : 0 < P := Nat.factorial_pos _
  let _ : NeZero P := ⟨hP.ne'⟩
  let B := 20*(P:ℝ)/(1/4)+3+Series.budget 1+2*(log P+1)*(1+1)
  have hb : 0 < B := by
    have := Series.budget_nn 1
    have := Real.log_natCast_nonneg P
    unfold B
    positivity
  refine ⟨(2*B+4*1/(1/4)+1)/(1/4),by positivity,?_⟩
  intro q inst ψ hp
  have hq := NeZero.pos q
  have hu := base_euler (P:=P) (dvd_refl _) ψ
  have hm := hu.single (saver hp P) (by positivity) le_rfl
  have hh (n : ℕ) (hn : n ∉ (P*q).primeFactors) :
      selected (base P ψ) n = selected (plain ψ) n := by
    by_cases he : n.Prime
    · have ht := he.coprime_iff_not_dvd.mpr (show ¬n ∣ P*q from fun h =>
        hn (Nat.mem_primeFactors.mpr ⟨he,h,(mul_pos hP hq).ne'⟩))
      rw [selected,selected,ite_eq_left he,ite_eq_left he,base_unit ht,plain]
    simp [selected,he]
  have ht := hm.change le_rfl hP hq hu.bounded (ordinary_bound ψ) hh
  exact ht.flexible (by norm_num) (by norm_num) hb.le (ordinary_bound ψ)
    (fun n hn => by simp [selected,hn]) (by rw [pow_zero];unfold B;linarith)
lemma mass_decomposition (m₀ : Datum) (ψ : DirichletCharacter ℂ q) :
    Axis.weighted (mass m₀) ψ = selected (plain ψ) + Axis.weighted (secondTerm m₀) ψ := by
  ext1 n
  by_cases hn : n.Prime
  · simp [Axis.weighted,mass,hn,selected,plain,add_mul]
  have hh : ¬Square.good m₀ n := fun h => hn h.1
  simp [Axis.weighted,mass,hn,selected,secondTerm,away_level _ _ _ hh]
lemma project_mass (m₀ : Datum) (ψ : DirichletCharacter ℂ q) (n : ℕ) (t : ℝ) :
    project (Axis.weighted (mass m₀) ψ) t n =
      project (selected (plain ψ)) t n + project (Axis.weighted (secondTerm m₀) ψ) t n := by
  simp only [mass_decomposition,project,Pi.add_apply,add_mul,Complex.add_re]
end GLPrime.Eisen.RealTwist
end
end

-- Second.Scale
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.RealTwist
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Line GLPrime.Line.Series
open Quartic Quartic.Axis
open Metric
open Real (log exp)
variable {X Y x₀ y₀ t₀ σ η δ ρ u₀ v₀ h A B C D H T R d K : ℝ} {b₀ c₀ : ℕ}
  {F G : ℂ → ℂ} {a₀ b' : ℕ → ℂ} {W : ℕ → ℝ} {ψ : DirichletCharacter ℂ q}
open Square (plain)
open Law.Trunc
variable {t v : ℝ} {m₀ : Datum}
lemma power_size {L B : ℝ} (J : ℕ) (hb : 1 < B) (hx : B ^ J ≤ L) :
    ∃ j : ℕ, J ≤ j ∧ B^j ≤ L ∧ L < B^(j+1) := by
  obtain ⟨j,hj,hs⟩ := exists_nat_pow_near ((one_le_pow₀ hb.le).trans hx) hb
  have he : J ≤ j := Nat.le_of_lt_succ ((pow_lt_pow_iff_right₀ hb).mp (hx.trans_lt hs))
  exact ⟨j,he,hj,hs⟩
lemma choose_size (P : ℕ → Prop) (hp : ∀ᶠ j in atTop, P j) :
    ∀ᶠ X : ℝ in atTop, ∃ j : ℕ, P j ∧ 4 ≤ j ∧
      size j ^ 80 ≤ log X ∧ log X ≤ size j ^ 100 := by
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (hp.and (eventually_ge_atTop 4))
  obtain ⟨B,hB,hb⟩ : ∃ B : ℝ, B = 2^80 ∧ 1 < B := ⟨_,rfl,by norm_num⟩
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (B^J)] with X hx
  obtain ⟨j,he,hj,hs⟩ := power_size (B:=B) (L:=log X) J hb hx
  obtain ⟨h₁,h₂⟩ := hJ j he
  refine ⟨j,h₁,h₂,le_trans (le_of_eq ?_) hj,hs.le.trans ?_⟩
  · rw [size,← pow_mul,mul_comm,pow_mul,hB]
  rw [hB]
  unfold size
  rw [← pow_mul,← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) (by omega)
lemma allowed_cut (hj : 4 ≤ j) (hl : 0 ≤ log X) (hh : log X ≤ size j ^ 100)
    (hq : (q:ℝ) ≤ Circle.cut X) : Allowed j q := by
  have hs : 1 ≤ size j := by linarith [size_ge (by omega : 0 < j)]
  have ht := pow_le_pow_left₀ hl hh 8
  rw [← pow_mul] at ht
  exact hq.trans (ht.trans (pow_le_pow_right₀ hs (by decide)))
lemma size_funds (hs : size j ^ 80 ≤ log X) :
    size j ^ 40 ≤ 100*funds X := by
  have hh := size_pos j
  have ht := Real.sqrt_le_sqrt hs
  rw [show 80 = 40*2 by decide,pow_mul,Real.sqrt_sq (by positivity)] at ht
  rw [funds,Line.allowance,← Real.sqrt_eq_rpow]
  linarith
lemma center_arg (hd : 0 < δ) (ht : |t| ≤ 1000*δ) :
    ‖point (test δ) t-1‖ ≤ 1020*δ := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [point,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,sub_zero]
  change |test δ-1|+|t| ≤ _
  rw [test,add_sub_cancel_left,abs_of_pos (by positivity : 0 < 20*δ)]
  linarith
end GLPrime.Eisen.RealTwist
end
end

-- Second.Control
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.RealTwist
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Line GLPrime.Line.Series
open Quartic Quartic.Axis
open Metric
open Real (log exp)
variable {X Y x₀ y₀ t₀ σ η δ ρ u₀ v₀ h A B C D H T R d K : ℝ} {b₀ c₀ : ℕ}
  {F G : ℂ → ℂ} {a₀ b' : ℕ → ℂ} {W : ℕ → ℝ} {ψ : DirichletCharacter ℂ q}
open Square (plain)
open Law.Trunc
variable {t v : ℝ} {m₀ : Datum}
lemma mass_test [NeZero q] (hh : TransformSystem W d C) (hψ : ψ^2 = 1) (hp : ψ ≠ 1)
    (hd : 0 < δ) (he : ‖logDeriv (hh.rep ψ) (point (test δ) t)‖ ≤ B) :
    Upper (test δ) (fun n => -1 * project (Axis.weighted W ψ) t n) B := by
  let s := point (test δ) t
  have hs : 1 < s.re := test_gt hd
  have hv : hh.rep ψ =ᶠ[𝓝 s] (Complex.exp ∘ LSeries (Axis.weighted W ψ)) :=
    (isOpen_lt (continuous_const (y:=(1:ℝ))) Complex.continuous_re).eventually_mem hs |>.mono
      fun _ hz => hh.right_np hψ hp hz
  have hu : -logDeriv (hh.rep ψ) s = LSeries (scalar (Axis.weighted W ψ)) s := by
    rw [logDeriv_apply,hv.deriv_eq,hv.eq_of_nhds]
    exact log_deriv (hh.bounded ψ) (fun n hn => by simp [Axis.weighted,hh.nonprime n hn]) hs
  refine ⟨_,(projected (test_gt hd) (hh.bounded ψ) t).mul (-1),?_⟩
  change -1*(LSeries (scalar (Axis.weighted W ψ)) s).re ≤ B
  rw [← hu,Complex.neg_re,neg_mul,one_mul,neg_neg]
  exact (Complex.re_le_norm _).trans he
def Secured (m₀ : Datum) (X : ℝ) :=
  ∀ {q : ℕ} [NeZero q], (q:ℝ) ≤ Circle.cut X →
    ∀ ψ : DirichletCharacter ℂ q, ψ^2=1 → ψ ≠ 1 →
    ∀ t : ℝ, |t| ≤ 1000*width X →
    Upper (test (width X)) (fun n => -1*project (Axis.weighted (mass m₀) ψ) t n) (100*funds X)
lemma secured (m₀ : Datum) : ∀ᶠ X : ℝ in atTop, Secured m₀ X := by
  obtain ⟨d,C,hh⟩ := mass_system m₀
  filter_upwards [choose_size _ (hh.siegel (mass_polar m₀)),Axis.ready (by norm_num : (0:ℝ)<1)]
    with X h hr q inst hq ψ he hp t ht
  obtain ⟨j,hj,hj',h₁,h₂⟩ := h
  have hd := hr.size.width_pos
  have hy : 0 ≤ log X := by linarith [hr.size.log_large]
  have hh' := hj (allowed_cut hj' hy h₂ hq) ψ he hp
  have hw : ‖point (test (width X)) t-1‖ ≤ (size j ^ 40)⁻¹ := by
    refine (center_arg hd ht).trans ?_
    rw [← one_div,le_div_iff₀ (pow_pos (size_pos j) _)]
    linarith only [mul_le_mul_of_nonneg_left (size_funds h₁) hd.le,hr.cap]
  refine (mass_test hh he hp hd (hh' _ hw)).mono ((pow_le_pow_right₀ ?_ (by decide : 27 ≤ 40)).trans
    (size_funds h₁))
  linarith [size_ge (by omega : 0 < j)]
lemma near_guard {ψ : DirichletCharacter ℂ q} [NeZero q]
    (hs : Secured m₀ X) (hq : (q:ℝ) ≤ Circle.cut X)
    (he : ψ^2=1) (hp : ψ ≠ 1) (ht : |t| ≤ 1000*width X)
    (hd : 0 < width X) (hc : width X * funds X ≤ 1/1000000000)
    (hu : Upper (test (width X)) (project (selected (plain ψ)) t) (325500*funds X)) :
    Guard (Axis.weighted (secondTerm m₀) ψ) t (width X) := by
  have hv := ((hs hq ψ he hp t ht).add hu).mul (by norm_num : (0:ℝ) ≤ 4)
  refine ⟨_,hv.mono ?_,fun n => ?_⟩
  · rw [le_div_iff₀ (by positivity)]
    linarith only [hc]
  rw [project_mass]
  linarith
end GLPrime.Eisen.RealTwist
end
end

-- Second.Region
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.RealTwist
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Line GLPrime.Line.Series
open Quartic Quartic.Axis
open Metric
open Real (log exp)
variable {X Y x₀ y₀ t₀ σ η δ ρ u₀ v₀ h A B C D H T R d K : ℝ} {b₀ c₀ : ℕ}
  {F G : ℂ → ℂ} {a₀ b' : ℕ → ℂ} {W : ℕ → ℝ} {ψ : DirichletCharacter ℂ q}
open Square (plain)
open Law.Trunc
variable {t v : ℝ} {m₀ : Datum}
lemma cut_le (h : Law.Trunc.Ready X) : Circle.cut X ≤ limitQ X^2 :=
  (pow_le_pow_right₀ h.base.lo (by decide : 8 ≤ 32)).trans
    (h.lower.trans (le_self_pow₀ (by linarith [h.base.lo,h.lower,one_le_pow₀ h.base.lo (n:=32)])
      (by decide)))
theorem region (m₀ : Datum) :
    ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ}, 0 < q → (q:ℝ) ≤ Circle.cut X →
      ∀ ψ : DirichletCharacter ℂ q, ψ ≠ 1 →
        Good (Axis.weighted (secondTerm m₀) ψ) (height X) (width X) (funds X) := by
  obtain ⟨A,hA,hW⟩ := weight_size
  obtain ⟨D,hD,hd⟩ := rot_bound
  obtain ⟨B,hB,hb⟩ := ordinary_flexible
  obtain ⟨_,h⟩ := family_second m₀
  obtain ⟨C,hC,hc⟩ := degree_two m₀.form m₀.nonCM
  let K := A+B+C+D
  have hk : 0 < K := by unfold K; positivity
  filter_upwards [Axis.ready hk,secured m₀,Law.Trunc.ready] with X hx hg hy q hq hq' ψ hp
  have ht := hq'.trans (cut_le hy)
  have hh := hx.size
  let _ : NeZero q := ⟨hq.ne'⟩
  have hc' : C ≤ K := by unfold K;linarith
  have h₀ := hx.paid hk
  have hδ := hh.width_pos
  have hη : width X * funds X ≤ 1/100000000 := by linarith [hx.cap]
  have hE {q : ℕ} (h : 0 < q) (hu : (q:ℝ) ≤ limitQ X^2) (ψ : DirichletCharacter ℂ q) :
      Extension (Axis.weighted (secondTerm m₀) ψ) (2*(height X+1)) (funds X) := by
    rw [matches_second]
    refine (hc q h ψ).localize fun t h' => ?_
    rw [Line.cost,pow_zero,mul_one]
    exact hx.lower hc' hu h'
  refine (hE hq ht ψ).good (h.bound _) (by linarith [hh.height_large]) hδ hh.small hη ?_
  intro t h₁
  have h₂ : |2*t| ≤ 2*(height X+1) := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith
  have h₃ : |t| ≤ 2*(height X+1) := by linarith [abs_nonneg t]
  by_cases hw' : Away (ψ^2) (2*t) (width X)
  · have hw : Away ψ t (width X) := Or.inl hp
    have hZ := hE (q:=1) one_pos (by simpa using one_le_pow₀ hh.lo (n:=2)) 1
    have hI := hE hq ht (ψ^2)
    have hD' : D ≤ K := by unfold K;linarith
    have hs : Upper (test (width X)) (fun _ => 1) (1/(20*width X)+funds X) := by
      have he := test_gt hδ
      refine ⟨_,by simpa only [hasMoment,mul_one] using (weights he).hasSum,
        (hW _ he (by linarith [test_le hh.small])).trans ?_⟩
      rw [test,add_sub_cancel_left]
      exact add_le_add le_rfl (by unfold K at h₀;linarith)
    exact away_guard (secondTerm m₀) ψ h.below hδ hx.cap hs
      (hZ.upper (h.bound _) hδ hh.small hη (by rw [abs_zero];linarith [hh.height_large]))
      ((hd _ _ _ hδ hh.small hw).mono (add_le_add le_rfl (hx.lower hD' ht h₃)))
      ((hd _ _ _ hδ hh.small hw').mono (add_le_add le_rfl (hx.lower hD' ht h₂)))
      (hI.upper (h.bound _) hδ hh.small hη h₂)
  have he : ψ^2=1 := by by_contra he;exact hw' (Or.inl he)
  have hl : |t| ≤ 1000*width X := by
    by_contra! hl
    exact hw' (both_away ψ hl.le).2
  have hj : Extension (selected (plain ψ)) (2*(height X+1)) (funds X) := by
    refine (hb ψ hp).localize fun t h' => ?_
    rw [Line.cost,pow_zero,mul_one]
    exact hx.lower (show B ≤ K by unfold K;linarith) ht h'
  exact near_guard hg hq' he hp hl hδ hx.cap (hj.upper (ordinary_bound ψ) hδ hh.small hη h₃)
end GLPrime.Eisen.RealTwist
end
end

-- Second.Prime
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.RealTwist
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Line GLPrime.Line.Series
open Quartic Quartic.Axis
open Metric
open Real (log exp)
variable {X Y x₀ y₀ t₀ σ η δ ρ u₀ v₀ h A B C D H T R d K : ℝ} {b₀ c₀ : ℕ}
  {F G : ℂ → ℂ} {a₀ b' : ℕ → ℂ} {W : ℕ → ℝ} {ψ : DirichletCharacter ℂ q}
open Square (plain)
open Law.Trunc
variable {t v : ℝ} {m₀ : Datum}
open OGP
open HolShift (HasCM)
variable {ξ : DirichletCharacter ℂ N} {f : ℕ → ℂ} {ζ : ℂ → ℂ} {θ : ℕ → ℝ}
lemma nonprincipal (m₀ : Datum) :
    ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ}, 0 < q → (q:ℝ) ≤ Circle.cut X →
      ∀ ψ : DirichletCharacter ℂ q, ψ ≠ 1 → ∀ n : ℕ, (n:ℝ) ≤ X →
      ‖sums m₀.L m₀.k m₀.c 2 ψ n‖ ≤ X/(limitQ X)^8 := by
  obtain ⟨_,hh⟩ := family_second m₀
  filter_upwards [setup,region m₀] with X hx hr q hq ht ψ hp n hn
  have hv := Good.prefix_bound hx hn (fun i => (hh.bound ψ i).trans
    (by linarith [hx.log_large])) (hr hq ht ψ hp)
  rw [matches_second] at hv
  exact hv
theorem angle_nonprincipal (hf : Form N k ξ f) (hn : ¬HasCM f) (ht : Angles k ξ f ζ θ) :
    ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ}, 0 < q → (q:ℝ) ≤ Circle.cut X →
      ∀ ψ : DirichletCharacter ℂ q, ψ ≠ 1 → ∀ n : ℕ, (n:ℝ) ≤ X →
      ‖∑ p ∈ GLPrime.good N (n:ℝ), ψ p * Circle.coeff θ 2 p‖ ≤ 2*(X/(limitQ X)^8) := by
  obtain ⟨m₀,rfl,h⟩ := Mertens.witness hf hn
  have he : ∀ᶠ p in atTop, Nat.Prime p → f p = m₀.c p ∧ ¬p ∣ N ∧ ¬p ∣ m₀.L := by
    filter_upwards [h,eventually_gt_atTop N,eventually_gt_atTop m₀.L] with p hp hi ha h'
    exact ⟨(hp h').symm,Nat.not_dvd_of_pos_of_lt hf.level hi,
      Nat.not_dvd_of_pos_of_lt m₀.form.level ha⟩
  obtain ⟨D,_,hd⟩ := adjust he 2 m₀.k
  filter_upwards [absorb D,nonprincipal m₀] with X hD hh q hq hu ψ hp n hy
  have hv : ‖sums N m₀.k f 2 ψ n‖ ≤ 2*(X/(limitQ X)^8) := by
    refine (norm_le_norm_sub_add _ (sums m₀.L m₀.k m₀.c 2 ψ n)).trans ?_
    linarith only [hd ψ n,hD,hh hq hu ψ hp n hy]
  rw [sums,Satake.sym_eq ht,← rotated_sum] at hv
  simpa only [Line.rotated,show 2 % 2=0 by decide,pow_zero,one_mul] using hv
lemma coeff_limit (θ : ℕ → ℝ) (hx : Setup X) (hr : Law.Trunc.Ready X)
    (hn : (n:ℝ) ≤ X) (hp : p ∈ GLPrime.good N (n:ℝ)) :
    ‖Circle.coeff θ 2 p‖ ≤ limitQ X := by
  obtain ⟨hp',hd,hpn⟩ := (mem_good (by positivity)).mp hp
  refine (Circle.coeff_X θ 2 hr.base ((mem_good hr.base.pos.le).mpr
    ⟨hp',hd,hpn.trans hn⟩)).trans ?_
  push_cast
  exact le_trans (by nlinarith [hx.log_large]) hx.saves
end GLPrime.Eisen.RealTwist
end
end

-- Second.Drift
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.RealTwist
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Line GLPrime.Line.Series
open Quartic Quartic.Axis
open Metric
open Real (log exp)
variable {X Y x₀ y₀ t₀ σ η δ ρ u₀ v₀ h A B C D H T R d K : ℝ} {b₀ c₀ : ℕ}
  {F G : ℂ → ℂ} {a₀ b' : ℕ → ℂ} {W : ℕ → ℝ} {ψ : DirichletCharacter ℂ q}
open Square (plain)
open Law.Trunc
variable {t v : ℝ} {m₀ : Datum}
open OGP
open HolShift (HasCM)
variable {ξ : DirichletCharacter ℂ N} {f : ℕ → ℂ} {ζ : ℂ → ℂ} {θ : ℕ → ℝ}
lemma principal_change {S : Finset ℕ} (hq : 0 < q) (hS : ∀ p ∈ S, p.Prime)
    (hB : 0 ≤ B) (hf : ∀ p ∈ S, ‖f p‖ ≤ B) :
    ‖(∑ p ∈ S, (1:DirichletCharacter ℂ q) p * f p) - ∑ p ∈ S, f p‖ ≤ q*B := by
  let T := S.filter (fun i => ¬ i.Coprime q)
  have ht : T ⊆ Icc 1 q := by
    intro p hp
    obtain ⟨h₀,h₁⟩ := mem_filter.mp hp
    exact mem_Icc.mpr ⟨(hS _ h₀).one_le,Nat.le_of_dvd hq
      (not_not.mp (mt (hS _ h₀).coprime_iff_not_dvd.mpr h₁))⟩
  rw [← sum_sub_distrib,← sum_subset (show T ⊆ S from filter_subset _ _) (fun p hp hu => by
    have hv := not_not.mp (show ¬¬p.Coprime q from fun h => hu (mem_filter.mpr ⟨hp,h⟩))
    rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr hv),one_mul,sub_self])]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ B ?_).trans ?_)
  · intro p hp
    obtain ⟨h₀,h₁⟩ := mem_filter.mp hp
    rw [MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime _ _).mp h₁),zero_mul,zero_sub,norm_neg]
    exact hf p h₀
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    ((card_le_card ht).trans (by simp))) hB
theorem all_twists (hf : Form N k ξ f) (hn : ¬HasCM f) (ht : Angles k ξ f ζ θ) :
    ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ}, 0 < q → (q:ℝ) ≤ Circle.cut X →
      ∀ ψ : DirichletCharacter ℂ q, ∀ n : ℕ, (n:ℝ) ≤ X →
      ‖∑ p ∈ GLPrime.good N (n:ℝ), ψ p * Circle.coeff θ 2 p‖ ≤ 4*(X/(limitQ X)^8) := by
  filter_upwards [angle_nonprincipal hf hn ht,angle_estimate hf hn ht,setup,Law.Trunc.ready]
    with X h₁ h₂ hx hr q hq hu ψ n hy
  have hh := hx.tiny hr
  have hj := q_pos X
  by_cases he : ψ = 1
  · subst ψ
    have hv := h₂ (q:=1) one_pos (by simpa using one_le_pow₀ hx.lo (n:=2)) 1
      (Or.inl ⟨rfl,rfl⟩) n hy 2 (Or.inl rfl)
    have hv' : ‖∑ p ∈ GLPrime.good N (n:ℝ), Circle.coeff θ 2 p‖ ≤ 3*(X/(limitQ X)^8) := by
      simpa only [one_at,one_mul,Circle.coeff] using hv
    have hd := principal_change (f:=Circle.coeff θ 2) (S:=GLPrime.good N (n:ℝ)) hq
      (fun _ hp => (mem_filter.mp hp).2.1) hj.le (fun _ => coeff_limit θ hx hr hy)
    have hb := (mul_le_mul_of_nonneg_right (hu.trans (cut_le hr)) hj.le).trans
      ((le_of_eq (pow_succ _ 2).symm).trans hh)
    refine (norm_le_norm_sub_add _ (∑ p ∈ GLPrime.good N (n:ℝ), Circle.coeff θ 2 p)).trans ?_
    linarith only [hd,hb,hv']
  exact (h₁ hq hu ψ he n hy).trans (by linarith [(pow_pos hj 3).trans_le hh])
end GLPrime.Eisen.RealTwist
end
end

-- Second.Rms
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.RealTwist
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Line GLPrime.Line.Series
open Quartic Quartic.Axis
open Metric
open Real (log exp)
variable {X Y x₀ y₀ t₀ σ η δ ρ u₀ v₀ h A B C D H T R d K : ℝ} {b₀ c₀ : ℕ}
  {F G : ℂ → ℂ} {a₀ b' : ℕ → ℂ} {W : ℕ → ℝ} {ψ : DirichletCharacter ℂ q}
open Square (plain)
open Law.Trunc
variable {t v : ℝ} {m₀ : Datum}
open OGP
open HolShift (HasCM)
variable {ξ : DirichletCharacter ℂ N} {f : ℕ → ℂ} {ζ : ℂ → ℂ} {θ : ℕ → ℝ}
open GLPrime.Circle
lemma to_cut (hx : Setup X) (hr : Law.Trunc.Ready X) :
    4*(X/(limitQ X)^8) ≤ X/log X ^ 26 := by
  have h₁ : 4 ≤ log X^6 :=
    (show 4 ≤ log X by linarith [hx.log_large]).trans (le_self_pow₀ hr.base.lo (by decide))
  have h₂ := mul_le_mul_of_nonneg_right h₁ (pow_pos hr.base.lp 26).le
  rw [← pow_add] at h₂
  have hv := h₂.trans (hr.lower.trans (le_self_pow₀ hx.lo (by decide : 8 ≠ 0)))
  rw [← mul_div_assoc,div_le_div_iff₀ (pow_pos (q_pos X) _) (pow_pos hr.base.lp _)]
  linarith only [mul_le_mul_of_nonneg_left hv hr.base.pos.le]
theorem on_progressions (hf : Form N k ξ f) (hn : ¬HasCM f) (ht : Angles k ξ f ζ θ) :
    ∀ᶠ X : ℝ in atTop, OnProgressions N (Circle.coeff θ 2) X (cut X) (X/log X^26) := by
  filter_upwards [all_twists hf hn ht,setup,Law.Trunc.ready] with X hu hx hr q hq hy i hi n hv
  have hh := (Nat.le_floor_iff hr.base.pos.le).mp hv
  refine le_trans ?_ (to_cut hx hr)
  by_cases hc : i.Coprime q
  · exact reduced_bound hq hi hc (fun ψ => hu hq hy ψ n hh)
  have hj := q_pos X
  refine (nonunit_bound hq hc (fun _ hp => (mem_filter.mp hp).2.1) hj.le
    (fun _ => coeff_limit θ hx hr hh)).trans ?_
  have hb := (mul_le_mul_of_nonneg_right (hy.trans (cut_le hr)) hj.le).trans
    ((le_of_eq (pow_succ _ 2).symm).trans (hx.tiny hr))
  exact hb.trans (by linarith [(pow_pos hj 3).trans_le (hx.tiny hr)])
theorem rms_second (hf : Form N k ξ f) (hn : ¬HasCM f) (ht : Angles k ξ f ζ θ) :
    ∀ᶠ X : ℝ in atTop, ∀ g : ℕ → ℂ, Bounded g →
      energy N θ X g 2 ≤ 3600*X^3/log X := by
  filter_upwards [on_progressions hf hn ht,Law.Trunc.ready,total_bound,rest_eventually]
    with X hp hr h₁ h₂ g hg
  rw [show (3600:ℝ) = 400*((↑(2:ℕ):ℝ)+1)^2 by norm_num]
  refine Circle.combine hr.base (h₁ N) (θ:=θ) (m:=2) (fun x => ?_) hg (fun i hi => h₂ N i g hi hg)
  by_cases hu : Major X (cut X) x
  · exact Or.inl (major hr.base hu hp)
  exact Or.inr (minor hr.base hu hg)
theorem rms_two (hf : Form N k ξ f) (hn : ¬HasCM f) (ht : Angles k ξ f ζ θ) :
    ∀ᶠ X : ℝ in atTop, ∀ (g : ℕ → ℂ) (m : ℕ), Bounded g → 1 ≤ m → m ≤ 2 →
      energy N θ X g m ≤ 400*((m:ℝ)+1)^2*X^3/log X := by
  filter_upwards [rms_first hf hn ht,rms_second hf hn ht] with X h₁ h₂ g m hg hm hb
  interval_cases m
  · rw [show (400:ℝ)*((↑(1:ℕ):ℝ)+1)^2=1600 by norm_num]
    exact h₁ g hg
  rw [show (400:ℝ)*((↑(2:ℕ):ℝ)+1)^2=3600 by norm_num]
  exact h₂ g hg
end GLPrime.Eisen.RealTwist
end
end

-- Mixed.Phase
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Mixed
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Line GLPrime.Line.Series
open Quartic Quartic.Axis
open Metric
open Real (log exp)
variable {X Y x₀ y₀ t₀ σ η δ ρ u₀ v₀ h A B C D H T R d K : ℝ} {b₀ c₀ : ℕ}
  {F G : ℂ → ℂ} {a₀ b' : ℕ → ℂ} {W : ℕ → ℝ} {ψ : DirichletCharacter ℂ q}
open Square (plain rot)
open OGP.Model hiding rot
open GLPrime.Eisen.Cubic (mixed mixed_prime mixed_bound mixed_rigid mixed_flexible)
open General (combine combine_nat)
open GLPrime.Line.Satake (sym)
open Law.Trunc
variable {t v : ℝ} {m₀ : Datum}
open OGP
open HolShift (HasCM)
variable {ξ : DirichletCharacter ℂ N} {f : ℕ → ℂ} {ζ : ℂ → ℂ} {θ : ℕ → ℝ}
def realAt (ξ : DirichletCharacter ℂ N) (ψ : DirichletCharacter ℂ q) : Prop :=
  combine (ξ,ψ^2) = 1
lemma value_square (hf : Form N k ξ f) (hp : p.Prime) (hd : ¬p ∣ N) :
    normalized k f p ^ 2 = (wt k f p:ℂ) * ξ p := by
  have hx : normalized k f p = ξ p * conj (normalized k f p) := by
    rw [OGP.normalized,map_div₀,Complex.conj_ofReal,← mul_div_assoc,← self_dual hf hp
      (hp.coprime_iff_not_dvd.mpr hd)]
  have he : ((‖normalized k f p‖:ℂ))^2 = normalized k f p * conj (normalized k f p) := by
    rw [Complex.mul_conj,← Complex.sq_norm,Complex.ofReal_pow]
  rw [wt,Complex.ofReal_pow,he]
  linear_combination normalized k f p * hx
lemma form_parity (hf : Form N k ξ f) : ξ (-1) * (-1:ℂ)^k = 1 := by
  by_contra he
  have hv (x : ℝ) : series f (x+Complex.I) = 0 := by
    have h := hf.modular (-1) 0 0 (-1) (by norm_num) (by simp) (x+Complex.I) (by simp)
    simp only [Int.cast_neg,Int.cast_one,Int.cast_zero,zero_mul,zero_add,neg_one_mul, add_zero,div_neg_eq_neg_div,div_one,neg_neg] at h
    exact (mul_eq_zero.mp (show (ξ (-1)*(-1:ℂ)^k-1)*series f (x+Complex.I) = 0 by
      rw [sub_mul,one_mul,← h,sub_self])).resolve_left (sub_ne_zero.mpr he)
  have hh := DM.coeff_int (hf.summ Complex.I (by simp)) 1
  simp [hv,term,hf.one] at hh
  exact ((map_ne_zero (starRingEnd ℂ)).mpr (Complex.exp_ne_zero _)) hh.symm
lemma sign_phase (ξ : DirichletCharacter ℂ N) (ψ : DirichletCharacter ℂ q) :
    combine (ξ,ψ^2) (-1) = ξ (-1) := by
  have hg : IsUnit (-1 : ZMod (N*q)) := isUnit_one.neg
  rw [General.combine_unit _ _ hg,map_neg (Registry.firstMod N q),map_one,
    map_neg (Registry.lastMod N q),map_one,
    MulChar.pow_apply' _ two_ne_zero,← map_pow,neg_sq,one_pow,map_one,mul_one]
lemma odd_not_real (hf : Form N k ξ f) (hk : Odd k) (ψ : DirichletCharacter ℂ q) :
    ¬realAt ξ ψ := by
  intro he
  have hs := sign_phase ξ ψ
  rw [show combine (ξ,ψ^2) = 1 from he,MulChar.one_apply isUnit_one.neg] at hs
  have ht := form_parity hf
  rw [← hs,hk.neg_one_pow,one_mul] at ht
  norm_num at ht
def atPoint (k : ℕ) (f : ℕ → ℂ) (ψ : DirichletCharacter ℂ q) (t : ℝ) (p : ℕ) :=
  normalized k f p * (ψ p * turn t p)
lemma square_at (hf : Form N k ξ f) (hp : p.Prime) (hd : ¬p ∣ N)
    (ψ : DirichletCharacter ℂ q) (t : ℝ) :
    (atPoint k f ψ t p ^ 2).re = wt k f p * rot (combine (ξ,ψ^2)) (2*t) p := by
  rw [atPoint,mul_pow,value_square hf hp hd,rot,combine_nat,MulChar.pow_apply' _ two_ne_zero,
    turn_double _ hp.pos,mul_pow,mul_assoc,mul_assoc,Complex.re_ofReal_mul]
lemma norm_at (k : ℕ) (f : ℕ → ℂ) (hp : p.Prime) (ψ : DirichletCharacter ℂ q) (t : ℝ) :
    ‖atPoint k f ψ t p‖^2 ≤ wt k f p := by
  rw [atPoint,norm_mul,norm_mul,turn_unit t hp.pos,mul_one,wt]
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_of_le_one_right (norm_nonneg _) (ψ.norm_le_one _)) _
end GLPrime.Eisen.Mixed
end
end

-- Mixed.Positive
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Mixed
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Line GLPrime.Line.Series
open Quartic Quartic.Axis
open Metric
open Real (log exp)
variable {X Y x₀ y₀ t₀ σ η δ ρ u₀ v₀ h A B C D H T R d K : ℝ} {b₀ c₀ : ℕ}
  {F G : ℂ → ℂ} {a₀ b' : ℕ → ℂ} {W : ℕ → ℝ} {ψ : DirichletCharacter ℂ q}
open Square (plain rot)
open OGP.Model hiding rot
open GLPrime.Eisen.Cubic (mixed mixed_prime mixed_bound mixed_rigid mixed_flexible)
open General (combine combine_nat)
open GLPrime.Line.Satake (sym)
open Law.Trunc
variable {t v : ℝ} {m₀ : Datum}
open OGP
open HolShift (HasCM)
variable {ξ : DirichletCharacter ℂ N} {f : ℕ → ℂ} {ζ : ℂ → ℂ} {θ : ℕ → ℝ}
lemma rot_lower (ψ : DirichletCharacter ℂ q) (t : ℝ) (n : ℕ) :
    -1 ≤ rot ψ t n := by
  unfold rot
  have hr := Complex.abs_re_le_norm (ψ n * turn t n)
  rw [norm_mul] at hr
  exact (abs_le.mp (hr.trans ((mul_le_of_le_one_right (norm_nonneg _)
    (turns n t).1).trans (ψ.norm_le_one _)))).1
lemma mix_project (hp : p.Prime ∧ ¬p ∣ N) :
    project (mixed N k f ψ) t p = (wt k f p - 1) * (atPoint k f ψ t p).re := by
  rw [project,mixed_prime hp.1 hp.2,atPoint,← Complex.re_ofReal_mul]
  push_cast
  congr 1
  ring
lemma sec_project (hp : p.Prime ∧ ¬p ∣ N) :
    project (sym N k f 2 ψ) t p = (wt k f p - 1) * rot ψ t p := by
  rw [project,sym_two hp.1 hp.2,rot,← Complex.re_ofReal_mul]
  push_cast
  rw [mul_assoc]
lemma main_project (hp : p.Prime ∧ ¬p ∣ N) :
    project (Axis.principal N k f) 0 p = (wt k f p-1)^2-1 := by
  rw [show project (Axis.principal N k f) 0 p =
          evenAt N k f 4 p + evenAt N k f 2 p by
        simp only [Axis.principal,evenAt,project,Pi.add_apply,add_mul,Complex.add_re],
      even_on hp 2,even_on hp 1]
  exact (Square.p₂_sq (HolShift.absolute k f p)).trans (by rw [Square.p₂];rfl)
lemma support (h : ‖w‖^2 ≤ a) :
    0 ≤ 3*1+2*((a-1)^2-1)+(a-1)+(w^2).re+4*((a-1)*w.re) := by
  rw [Complex.sq_norm,Complex.normSq_apply] at h
  rw [sq w,Complex.mul_re]
  nlinarith only [h,sq_nonneg (a-1+w.re)]
lemma positive (hf : Form N k ξ f) (ψ : DirichletCharacter ℂ q) (t : ℝ) (n : ℕ) :
    0 ≤ (3*1 + 2*project (Axis.principal N k f) 0 n + evenAt N k f 2 n +
      (rot (combine (ξ,ψ^2)) (2*t) n + project (sym N k f 2 (combine (ξ,ψ^2))) (2*t) n)) +
      4*project (mixed N k f ψ) t n := by
  by_cases hp : n.Prime ∧ ¬n ∣ N
  · rw [mix_project hp,sec_project hp,main_project hp,even_on hp 1,Square.p₂]
    have hh := support (norm_at k f hp.1 ψ t)
    rw [square_at hf hp.1 hp.2] at hh
    change 0 ≤ 3*1+2*((wt k f n-1)^2-1)+(wt k f n-1)+_+_
    linarith only [hh]
  simp [Axis.principal,evenAt,mixed,project,sym,hp]
  linarith only [rot_lower (combine (ξ,ψ^2)) (2*t) n]
end GLPrime.Eisen.Mixed
end
end

-- Mixed.Major
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Mixed
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Line GLPrime.Line.Series
open Quartic Quartic.Axis
open Metric
open Real (log exp)
variable {X Y x₀ y₀ t₀ σ η δ ρ u₀ v₀ h A B C D H T R d K : ℝ} {b₀ c₀ : ℕ}
  {F G : ℂ → ℂ} {a₀ b' : ℕ → ℂ} {W : ℕ → ℝ} {ψ : DirichletCharacter ℂ q}
open Square (plain rot)
open OGP.Model hiding rot
open GLPrime.Eisen.Cubic (mixed mixed_prime mixed_bound mixed_rigid mixed_flexible)
open General (combine combine_nat)
open GLPrime.Line.Satake (sym)
open Law.Trunc
variable {t v : ℝ} {m₀ : Datum}
open OGP
open HolShift (HasCM)
variable {ξ : DirichletCharacter ℂ N} {f : ℕ → ℂ} {ζ : ℂ → ℂ} {θ : ℕ → ℝ}
lemma width_limit : Tendsto width atTop (𝓝[>] (0:ℝ)) := by
  have ht : ∀ᶠ X : ℝ in atTop, 0 < width X :=
    (Axis.ready zero_lt_one).mono fun _ h => h.size.width_pos
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_order.mpr ⟨?_,?_⟩,ht⟩
  · intro a ha
    exact ht.mono fun _ h => ha.trans h
  intro a ha
  have hp : 0 < (1:ℝ)/a := by positivity
  filter_upwards [Axis.ready hp] with X h
  rw [← div_lt_one ha,div_eq_mul_one_div]
  exact ((mul_le_mul_of_nonneg_left (h.paid hp) h.size.width_pos.le).trans h.cap).trans_lt
    (by norm_num)
lemma main_bound (hf : Form N k ξ f) (hn : ¬HasCM f) :
    ∀ᶠ X : ℝ in atTop, Upper (test (width X)) (project (Axis.principal N k f) 0) (funds X) := by
  obtain ⟨F,hF,h₁,he⟩ := stable_principal hf hn
  obtain ⟨A,ha⟩ := principal_bound hf
  have hm : Matches F (Axis.principal N k f) := by
    intro s hs _
    have hv : F =ᶠ[𝓝 s] (Complex.exp ∘ LSeries (Axis.principal N k f)) :=
      (isOpen_lt (continuous_const (y:=(1:ℝ))) Complex.continuous_re).eventually_mem hs |>.mono
        fun z hz => he z hz
    rw [logDeriv_apply,hv.deriv_eq,hv.eq_of_nhds]
    exact Series.log_deriv ha (by intro n hn; simp [Axis.principal,sym,hn]) hs
  obtain ⟨B,hB,hu⟩ := Square.bounded_probe ha hF h₁ hm
  filter_upwards [Axis.ready hB,width_limit.eventually hu] with X h hb
  exact hb.mono (h.paid hB)
lemma guard (hf : Form N k ξ f) (hd : 0 < δ) (hb : δ*B ≤ 1/1000000000)
    (h₀ : Upper (test δ) (fun _ => 1) (1/(20*δ)+B))
    (hm : Upper (test δ) (project (Axis.principal N k f) 0) B)
    (h₂ : Upper (test δ) (evenAt N k f 2) (325500*B))
    (hc : Upper (test δ) (rot (combine (ξ,ψ^2)) (2*t)) (1/(1000*δ)+B))
    (hc' : Upper (test δ) (project (sym N k f 2 (combine (ξ,ψ^2))) (2*t)) (325500*B)) :
    Guard (mixed N k f ψ) t δ := by
  have hv := (((h₀.mul (by norm_num : (0:ℝ) ≤ 3)).add
    (hm.mul (by norm_num : (0:ℝ) ≤ 2))).add h₂).add (hc.add hc')
  refine ⟨_,hv.mono ?_,positive hf ψ t⟩
  field_simp
  linarith only [hb]
end GLPrime.Eisen.Mixed
end
end

-- Mixed.Region
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Mixed
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Line GLPrime.Line.Series
open Quartic Quartic.Axis
open Metric
open Real (log exp)
variable {X Y x₀ y₀ t₀ σ η δ ρ u₀ v₀ h A B C D H T R d K : ℝ} {b₀ c₀ : ℕ}
  {F G : ℂ → ℂ} {a₀ b' : ℕ → ℂ} {W : ℕ → ℝ} {ψ : DirichletCharacter ℂ q}
open Square (plain rot)
open OGP.Model hiding rot test
open GLPrime.Eisen.Cubic (mixed mixed_prime mixed_bound mixed_rigid mixed_flexible)
open General (combine combine_nat)
open GLPrime.Line.Satake (sym)
open Law.Trunc
variable {t v : ℝ} {m₀ : Datum}
open OGP
open HolShift (HasCM)
variable {ξ : DirichletCharacter ℂ N} {f : ℕ → ℂ} {ζ : ℂ → ℂ} {θ : ℕ → ℝ}
def Nearby (ξ : DirichletCharacter ℂ N) (k : ℕ) (f : ℕ → ℂ)
    (ψ : DirichletCharacter ℂ q) (X : ℝ) :=
  realAt ξ ψ → ∀ t : ℝ, |t| ≤ 1000*width X → Guard (mixed N k f ψ) t (width X)
theorem region (hf : Form N k ξ f) (hn : ¬HasCM f) :
    ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ}, 0 < q → ((N*q:ℕ):ℝ) ≤ limitQ X^2 →
      ∀ ψ : DirichletCharacter ℂ q, Nearby ξ k f ψ X →
        Good (mixed N k f ψ) (height X) (width X) (funds X) := by
  obtain ⟨A,hA,hW⟩ := weight_size
  obtain ⟨D,hD,hd⟩ := rot_bound
  obtain ⟨B,hB,hb⟩ := mixed_flexible hf hn
  obtain ⟨C,hC,hc⟩ := degree_two hf hn
  obtain ⟨H,hH,hh⟩ := prime_bound hf
  let K := A+B+C+D
  have hk : 0 < K := by unfold K; positivity
  filter_upwards [Axis.ready hk,main_bound hf hn] with X hx hg q hq ht ψ hp
  have hv := hx.size
  have hu := mul_pos hf.level hq
  let _ : NeZero (N*q) := ⟨hu.ne'⟩
  have hs : (q:ℝ) ≤ limitQ X^2 :=
    le_trans (by exact_mod_cast Nat.le_mul_of_pos_left q hf.level) ht
  have hc' : C ≤ K := by unfold K;linarith
  have h₀ := hx.paid hk
  have hδ := hv.width_pos
  have hη : width X * funds X ≤ 1/100000000 := by linarith [hx.cap]
  have hE {q : ℕ} (h : 0 < q) (hu : (q:ℝ) ≤ limitQ X^2) (ψ : DirichletCharacter ℂ q) :
      Extension (sym N k f 2 ψ) (2*(height X+1)) (funds X) := by
    refine (hc q h ψ).localize fun t h' => ?_
    rw [Line.cost,pow_zero,mul_one]
    exact hx.lower hc' hu h'
  have hM : Extension (mixed N k f ψ) (2*(height X+1)) (funds X) := by
    refine (hb q hq ψ).localize fun t h' => ?_
    rw [Line.cost,pow_zero,mul_one]
    exact hx.lower (show B ≤ K by unfold K;linarith) hs h'
  refine hM.good (mixed_bound hH hh N ψ) (by linarith [hv.height_large]) hδ hv.small hη ?_
  intro t h₁
  have h₂ : |2*t| ≤ 2*(height X+1) := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith
  by_cases hw : Away (combine (ξ,ψ^2)) (2*t) (width X)
  · have hZ := hE (q:=1) one_pos (by simpa using one_le_pow₀ hv.lo (n:=2)) 1
    have hI := hE hu ht (combine (ξ,ψ^2))
    have hD' : D ≤ K := by unfold K;linarith
    have hS : Upper (test (width X)) (fun _ => 1) (1/(20*width X)+funds X) := by
      have he := test_gt hδ
      refine ⟨_,by simpa only [hasMoment,mul_one] using (weights he).hasSum,
        (hW _ he (by linarith [test_le hv.small])).trans ?_⟩
      rw [test,add_sub_cancel_left]
      exact add_le_add le_rfl (by unfold K at h₀;linarith)
    obtain ⟨_,hZ'⟩ := sym_bounded hf 2 (1 : DirichletCharacter ℂ 1)
    obtain ⟨_,hI'⟩ := sym_bounded hf 2 (combine (ξ,ψ^2))
    exact guard hf hδ hx.cap hS hg
      (hZ.upper hZ' hδ hv.small hη (by rw [abs_zero];linarith [hv.height_large]))
      ((hd _ _ _ hδ hv.small hw).mono (add_le_add le_rfl (hx.lower hD' ht h₂)))
      (hI.upper hI' hδ hv.small hη h₂)
  have he : realAt ξ ψ := by by_contra he;exact hw (Or.inl he)
  exact hp he t (by
    by_contra! hl
    exact hw (Or.inr (by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)];linarith)))
end GLPrime.Eisen.Mixed
end
end

-- Mixed.Prime
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Mixed
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Line GLPrime.Line.Series
open Quartic Quartic.Axis
open Metric
open Real (log exp)
variable {X Y x₀ y₀ t₀ σ η δ ρ u₀ v₀ h A B C D H T R d K : ℝ} {b₀ c₀ : ℕ}
  {F G : ℂ → ℂ} {a₀ b' : ℕ → ℂ} {W : ℕ → ℝ} {ψ : DirichletCharacter ℂ q}
open Square (plain rot)
open OGP.Model hiding rot test scalar
open GLPrime.Eisen.Cubic (mixed mixed_prime mixed_bound mixed_rigid mixed_flexible)
open General (combine combine_nat)
open GLPrime.Line.Satake (sym)
open Law.Trunc
variable {t v : ℝ} {m₀ : Datum}
open OGP
open HolShift (HasCM)
variable {ξ : DirichletCharacter ℂ N} {f : ℕ → ℂ} {ζ : ℂ → ℂ} {θ : ℕ → ℝ}
lemma mix_difference (ψ : DirichletCharacter ℂ q) (n : ℕ) :
    sums N k f 3 ψ n =
      ∑ i ∈ range (n+1), scalar (mixed N k f ψ) i - sums N k f 1 ψ n := by
  simp only [sums,scalar,mixed,Pi.add_apply,mul_add,sum_add_distrib,add_sub_cancel_right]
theorem prime_estimate (hf : Form N k ξ f) (hn : ¬HasCM f) (ht : Angles k ξ f ζ θ) :
    ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ}, 0 < q → ((N*q:ℕ):ℝ) ≤ limitQ X^2 →
      ∀ ψ : DirichletCharacter ℂ q, Nearby ξ k f ψ X → ∀ n : ℕ, (n:ℝ) ≤ X →
      ‖∑ p ∈ GLPrime.good N (n:ℝ), ψ p * Line.rotated θ (fun p => ζ (ξ p)) 3 p‖ ≤
        2*(X/(limitQ X)^8) := by
  obtain ⟨H,hH,hh⟩ := prime_bound hf
  filter_upwards [region hf hn,first_contour hf hn ht,setup,
    Real.tendsto_log_atTop.eventually_ge_atTop ((H+1)^2)]
    with X hg h₁ hx hB q hq hu ψ hψ n hp
  have hs : (q:ℝ) ≤ limitQ X^2 :=
    le_trans (by exact_mod_cast Nat.le_mul_of_pos_left q hf.level) hu
  have hM := (hg hq hu ψ hψ).prefix_bound hx hp
    (fun i => (mixed_bound hH hh N ψ i).trans (by linarith only [hB,hx.log_large]))
  have hF := (h₁ hq hs ψ).prefix_bound hx hp
    (fun i => (sym_one_bound hH hh N ψ i).trans (by nlinarith only [hB,hH]))
  rw [rotated_sum,← Satake.sym_eq ht]
  change ‖sums N k f 3 ψ n‖ ≤ _
  rw [mix_difference,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add hM hF)
end GLPrime.Eisen.Mixed
end
end

-- Mixed.Progressions
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Mixed
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Line GLPrime.Line.Series
open Quartic Quartic.Axis
open Metric
open Real (log exp)
variable {X Y x₀ y₀ t₀ σ η δ ρ u₀ v₀ h A B C D H T R d K : ℝ} {b₀ c₀ : ℕ}
  {F G : ℂ → ℂ} {a₀ b' : ℕ → ℂ} {W : ℕ → ℝ} {ψ : DirichletCharacter ℂ q}
open Square (plain rot)
open OGP.Model hiding rot test scalar
open GLPrime.Eisen.Cubic (mixed mixed_prime mixed_bound mixed_rigid mixed_flexible)
open General (combine combine_nat)
open GLPrime.Line.Satake (sym)
open Law.Trunc
variable {t v : ℝ} {m₀ : Datum}
open OGP
open HolShift (HasCM)
variable {ξ : DirichletCharacter ℂ N} {f : ℕ → ℂ} {ζ : ℂ → ℂ} {θ : ℕ → ℝ}
def AllNear (ξ : DirichletCharacter ℂ N) (k : ℕ) (f : ℕ → ℂ) :=
  ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ}, 0 < q → (q:ℝ) ≤ Circle.cut X →
    ∀ ψ : DirichletCharacter ℂ (q*N), Nearby ξ k f ψ X
lemma budget (hx : Setup X) (hr : Law.Trunc.Ready X) :
    limitQ X^2*(2*(X/(limitQ X)^8)) ≤ X/log X ^ 26 := by
  have hp := q_pos X
  have he : 2 ≤ limitQ X := by linarith [hx.log_large,hx.saves,sq_nonneg (log X-1)]
  have hu := (pow_le_pow_right₀ hr.base.lo (by decide : 26 ≤ 32)).trans hr.lower
  have hv : 2*log X^26 ≤ limitQ X^6 := (mul_le_mul he hu (pow_pos hr.base.lp 26).le hp.le).trans
    (by rw [← sq];exact pow_le_pow_right₀ hx.lo (by decide : 2 ≤ 6))
  calc
    _ = 2*X/limitQ X^6 := by field_simp
    _ ≤ _ := by
      rw [div_le_div_iff₀ (pow_pos hp _) (pow_pos hr.base.lp _)]
      linarith only [mul_le_mul_of_nonneg_left hv hr.base.pos.le]
theorem progressions (hf : Form N k ξ f) (hn : ¬HasCM f) (ht : Angles k ξ f ζ θ)
    (hh : AllNear ξ k f) :
    ∀ᶠ X : ℝ in atTop, Circle.OnProgressions N (Circle.coeff θ 3) X
      (Circle.cut X) (X/log X^26) := by
  let ω : ℕ → ℂ := fun p => ζ (ξ p)
  have ht' : Tendsto limitQ atTop atTop := Real.tendsto_exp_atTop.comp scale_top
  filter_upwards [prime_estimate hf hn ht,hh,Law.Trunc.ready,setup,ht'.eventually_ge_atTop ((N:ℝ)^2)]
    with X hE hT hr hx hN q hq hu i _ n hh
  have hω := phase ht
  have hp (q p : ℕ) (hd : N ∣ q) : ω p = ω (p % q) :=
    congrArg (fun x => ζ (ξ x)) (by
      rw [ZMod.natCast_eq_natCast_iff',Nat.mod_mod_of_dvd p hd])
  have hb : (n:ℝ) ≤ X := (Nat.le_floor_iff hr.base.pos.le).mp hh
  have h₀ := mul_pos hq hf.level
  have hs := hu.trans ((pow_le_pow_right₀ hr.base.lo (by decide : 8 ≤ 32)).trans hr.lower)
  have h₁ : ((N*(q*N):ℕ):ℝ) ≤ limitQ X ^ 2 := by
    push_cast
    rw [show (N:ℝ)*(q*N) = N^2*(q:ℝ) by ring,sq (limitQ X)]
    exact mul_le_mul hN hs (by positivity) (q_pos X).le
  have h₂ : ((q*N:ℕ):ℝ) ≤ limitQ X ^ 2 :=
    le_trans (by exact_mod_cast Nat.le_mul_of_pos_left (q*N) hf.level) h₁
  have he : 0 ≤ 2*(X/limitQ X^8) :=
    mul_nonneg (by norm_num) (div_nonneg hr.base.pos.le (pow_nonneg (q_pos X).le _))
  have hd : ∀ j < q*N, ‖∑ p ∈ (GLPrime.good N (n:ℝ)).filter (fun p => p % (q*N) = j),
      Line.rotated θ ω 3 p‖ ≤ 2*(X/(limitQ X)^8) := by
    intro j hj
    by_cases hc : j.Coprime (q*N)
    · exact reduced_bound h₀ hj hc (fun ψ => hE h₀ h₁ ψ (hT hq hu ψ) n hb)
    have hy := q_pos X
    refine (nonunit_bound h₀ hc (fun _ hp => (mem_filter.mp hp).2.1) hy.le ?_).trans ?_
    swap
    · refine ((mul_le_mul_of_nonneg_right h₂ hy.le).trans
        ((le_of_eq (pow_succ _ 2).symm).trans (hx.tiny hr))).trans ?_
      linarith only [he]
    intro p hp
    obtain ⟨hp',hd,hpn⟩ := (mem_good (by positivity)).mp hp
    rw [Line.rotated,norm_mul,norm_pow,hω p hp' hd,one_pow,one_mul]
    refine (Circle.coeff_X θ 3 hr.base ((mem_good hr.base.pos.le).mpr
      ⟨hp',hd,hpn.trans hb⟩)).trans ?_
    push_cast
    exact le_trans (by nlinarith [hx.log_large]) hx.saves
  refine (split_bound (ω:=fun p => ω p^(3 % 2)) h₀ (dvd_mul_right q N) he
    (fun p h => ?_) (fun p => congrArg (· ^ (3 % 2)) (hp _ _ (dvd_mul_left N q))) hd i).trans ?_
  · obtain ⟨h₆,h₇⟩ := (mem_filter.mp h).2
    rw [norm_pow,hω _ h₆ h₇,one_pow]
  exact (mul_le_mul_of_nonneg_right h₂ he).trans (budget hx hr)
end GLPrime.Eisen.Mixed
end
end

-- Mixed.Rms
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Mixed
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Line GLPrime.Line.Series
open Quartic Quartic.Axis
open Metric
open Real (log exp)
variable {X Y x₀ y₀ t₀ σ η δ ρ u₀ v₀ h A B C D H T R d K : ℝ} {b₀ c₀ : ℕ}
  {F G : ℂ → ℂ} {a₀ b' : ℕ → ℂ} {W : ℕ → ℝ} {ψ : DirichletCharacter ℂ q}
open Square (plain rot)
open OGP.Model hiding rot test scalar
open GLPrime.Eisen.Cubic (mixed mixed_prime mixed_bound mixed_rigid mixed_flexible)
open General (combine combine_nat)
open GLPrime.Line.Satake (sym)
open Law.Trunc
variable {t v : ℝ} {m₀ : Datum}
open OGP
open HolShift (HasCM)
variable {ξ : DirichletCharacter ℂ N} {f : ℕ → ℂ} {ζ : ℂ → ℂ} {θ : ℕ → ℝ}
open GLPrime.Circle
theorem rms_third (hf : Form N k ξ f) (hn : ¬HasCM f) (ht : Angles k ξ f ζ θ)
    (hh : AllNear ξ k f) :
    ∀ᶠ X : ℝ in atTop, ∀ g : ℕ → ℂ, Bounded g →
      energy N θ X g 3 ≤ 400*((↑(3:ℕ):ℝ)+1)^2*X^3/log X := by
  filter_upwards [progressions hf hn ht hh,Law.Trunc.ready,total_bound,rest_eventually]
    with X hp hr h₁ h₂ g hg
  refine Circle.combine hr.base (h₁ N) (θ:=θ) (m:=3) (fun x => ?_) hg (fun i hi => h₂ N i g hi hg)
  by_cases hu : Major X (cut X) x
  · exact Or.inl (major hr.base hu hp)
  exact Or.inr (minor hr.base hu hg)
theorem three (hf : Form N k ξ f) (hn : ¬HasCM f) (ht : Angles k ξ f ζ θ)
    (hh : AllNear ξ k f) :
    ∀ᶠ X : ℝ in atTop, ∀ (g : ℕ → ℂ) (m : ℕ), Bounded g → 1 ≤ m → m ≤ 3 →
      energy N θ X g m ≤ 400*((m:ℝ)+1)^2*X^3/log X := by
  filter_upwards [RealTwist.rms_two hf hn ht,rms_third hf hn ht hh] with X h₁ h₃ g m hg hm hb
  rcases eq_or_lt_of_le hb with rfl|hl
  · exact h₃ g hg
  exact h₁ g m hg hm (by omega)
end GLPrime.Eisen.Mixed
end
end

-- Isolation.Approx
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Mixed
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex
open scoped ComplexOrder
open Metric
variable {F G H : ℂ → ℂ} {a₀ : ℕ → ℂ}
  {X Y x₀ y₀ σ η δ ρ h A B C D L M T R d K : ℝ}
open GLPrime.Eisen.RealTwist
variable {v l S : ℝ}
lemma poly_close (hf : AnalyticAt ℂ F (x₀:ℂ)) (hg : AnalyticAt ℂ G (x₀:ℂ))
    (hh : Disk (F-G) x₀ (v/2) ((size j^5)⁻¹)) (hz : ‖z‖ ≤ 2*v) :
    ‖polynomial F x₀ z (j+1) - polynomial G x₀ z (j+1)‖ ≤ (size j^2)⁻¹ := by
  have he : polynomial F x₀ z (j+1) - polynomial G x₀ z (j+1) =
      polynomial (F-G) x₀ z (j+1) := by
    rw [polynomial,polynomial,polynomial,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [ec,ec,ec,iteratedDeriv_sub hf.contDiffAt hg.contDiffAt]
    ring
  rw [he]
  have hp := size_pos j
  have ht (i : ℕ) (hi : i ∈ range (j+1)) :
      ‖ec (F-G) x₀ i * z^i‖ ≤ (size j^5)⁻¹ * 4^j :=
    (hh.term (show ‖z‖ ≤ v/2*4 by linarith) i).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num) (Nat.le_of_lt_succ (mem_range.mp hi))) (by positivity))
  refine (norm_sum_le _ _).trans ((sum_le_sum ht).trans ?_)
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  refine (mul_le_mul_of_nonneg_right (size_sum j) (by positivity)).trans_eq ?_
  rw [show (4:ℝ)^j = size j ^ 2 by rw [size,← pow_mul,mul_comm,pow_mul];norm_num]
  field_simp
lemma obstruction (hv : v = RealTwist.step R D) (hd : 1 ≤ D) (hj : 0 < j)
    (hf : AnalyticAt ℂ F (↑(1+v:ℝ):ℂ)) (hg : Disk G (1+v) R (D^j))
    (hp : 1 ≤ ec F (1+v) 0 ∧ ∀ n, 0 ≤ ec F (1+v) n)
    (hh : Disk (F-G) (1+v) (v/2) ((size j^5)⁻¹)) (hl : 0 ≤ l) (hl' : l ≤ 2*v)
    (he : G (↑(1+v:ℝ)-l) = 0) : False := by
  have hu : (1:ℂ) ≤ polynomial F (1+v) l (j+1) := by
    have h := single_le_sum (f:=fun i => ec F (1+v) i * (l:ℂ)^i)
      (fun i _ => mul_nonneg (hp.2 i) (pow_nonneg (zero_le_real.mpr hl) i))
      (mem_range.mpr (Nat.succ_pos j))
    exact hp.1.trans (by simpa only [polynomial,pow_zero,mul_one] using h)
  have hl₀ : ‖(l:ℂ)‖ ≤ 2*v := by rw [norm_real,Real.norm_of_nonneg hl];exact hl'
  have hx := poly_close hf (hg.analytic _ (mem_closedBall_self hg.pos.le)) hh hl₀
  have hz := hg.small_error hd hj (hl₀.trans_eq (by rw [hv]))
  rw [he,zero_sub,norm_neg] at hz
  have ht := (norm_le_norm_sub_add _ _).trans (add_le_add hx hz)
  have hm := (show (1:ℝ) ≤ (polynomial F (1+v) l (j+1)).re from
    (Complex.le_def.mp hu).1).trans ((re_le_norm _).trans ht)
  have ha : (4:ℝ) ≤ size j^2 := by nlinarith [size_ge hj]
  have hb : (4:ℝ) ≤ size j^4 := ha.trans (pow_le_pow_right₀ (by linarith [size_ge hj]) (by decide))
  linarith only [hm,inv_anti₀ (by norm_num) ha,inv_anti₀ (by norm_num) hb]
end GLPrime.Eisen.Mixed
end
end

-- Isolation.Slope
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Mixed
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex
open scoped ComplexOrder
open Metric
variable {F G H : ℂ → ℂ} {a₀ : ℕ → ℂ}
  {X Y x₀ y₀ σ η δ ρ h A B C D L M T R d K : ℝ}
open GLPrime.Eisen.RealTwist
variable {v l S : ℝ}
lemma slope_disk (hf : Disk F 1 v M) (h : 0 < R) (hv : R < v) :
    Disk (dslope F 1) 1 R (2*M/v) := by
  have hd : DifferentiableOn ℂ F (ball (1:ℂ) v) := by
    intro s hs
    exact (hf.analytic _ (by rw [ofReal_one];exact ball_subset_closedBall hs)).differentiableAt.differentiableWithinAt
  have hm : Set.MapsTo F (ball (1:ℂ) v) (closedBall (F 1) (2*M)) := by
    intro s hs
    rw [mem_closedBall_iff_norm]
    exact (norm_sub_le _ _).trans (by
      linarith [hf.norm s (by rw [ofReal_one];exact ball_subset_closedBall hs),
        hf.norm 1 (by rw [ofReal_one];exact mem_closedBall_self hf.pos.le)])
  have hh : closedBall (↑(1:ℝ):ℂ) R ⊆ ball (1:ℂ) v := by
    rw [ofReal_one]
    exact closedBall_subset_ball hv
  refine ⟨h,div_nonneg (mul_nonneg (by norm_num) hf.bound) hf.pos.le,
    fun z hz => (hf.analytic _ (closedBall_subset_closedBall hv.le hz)).dslope _,
    fun z hz => norm_dslope_le_div_of_mapsTo_ball hd hm (hh hz)⟩
lemma offset_disk (hf : Disk F 1 (2*R) M) (hv : 0 ≤ v) (hub : v ≤ R) :
    Disk F (1+v) R M := by
  have hh : closedBall (↑(1+v:ℝ):ℂ) R ⊆ closedBall (↑(1:ℝ):ℂ) (2*R) := by
    intro z hz
    rw [mem_closedBall_iff_norm,ofReal_one]
    refine (norm_sub_le_norm_sub_add_norm_sub z (↑(1+v:ℝ):ℂ) 1).trans ?_
    have he := mem_closedBall_iff_norm.mp hz
    rw [ofReal_add,ofReal_one,add_sub_cancel_left,norm_real,Real.norm_of_nonneg hv]
    rw [ofReal_add,ofReal_one] at he
    linarith
  exact ⟨by linarith [hf.pos],hf.bound,fun z hz => hf.analytic _ (hh hz),
    fun z hz => hf.norm _ (hh hz)⟩
def cleaned (F G : ℂ → ℂ) := G * dslope F 1 * dslope F 1
lemma clean_disk (hf : Disk F 1 (4*R) (M^j)) (hg : Disk G 1 (4*R) (M^j))
    (hv : 0 ≤ v) (hub : v ≤ R) (hh : 1 ≤ R^2*M^j) :
    Disk (cleaned F G) (1+v) R ((M^4)^j) := by
  have hr : 0 < R := by linarith [hf.pos]
  have hm : 0 ≤ M^j := hf.bound
  have hp := slope_disk hf (by positivity : 0 < 2*R) (by linarith)
  have hs : Disk G 1 (2*R) (M^j) :=
    ⟨by positivity,hm,fun z hz => hg.analytic _ (closedBall_subset_closedBall (by linarith) hz),
      fun z hz => hg.norm _ (closedBall_subset_closedBall (by linarith) hz)⟩
  apply offset_disk _ hv hub
  refine ((hs.mul hp).mul hp).relax ?_
  rw [← pow_mul,mul_comm 4 j,pow_mul]
  field_simp
  nlinarith only [hh,mul_le_mul_of_nonneg_right hh (pow_nonneg hm 3),pow_nonneg hm 3]
end GLPrime.Eisen.Mixed
end
end

-- Isolation.Error
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Mixed
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex
open scoped ComplexOrder
open Metric
variable {F G H : ℂ → ℂ} {a₀ : ℕ → ℂ}
  {X Y x₀ y₀ σ η δ ρ h A B C D L M T R d K : ℝ}
open GLPrime.Eisen.RealTwist
variable {v l S : ℝ}
lemma error_arithmetic (hs : 2 ≤ S) (hp : ‖x‖ ≤ S^5) (hg : ‖y‖ ≤ S^5)
    (ha : ‖w‖ ≤ (S^20)⁻¹) (hz : 1 ≤ S*‖z‖) :
    ‖y*w*(x+x-w) / z^2‖ ≤ (S^5)⁻¹ := by
  have hs' : 0 < S := by linarith
  have hb : ‖w‖ ≤ S^5 := ha.trans ((inv_le_one_of_one_le₀
    (one_le_pow₀ (by linarith))).trans (one_le_pow₀ (by linarith)))
  have ht : ‖x+x-w‖ ≤ S^7 := by
    refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le x x) hb).trans ?_)
    nlinarith only [hp,mul_le_mul_of_nonneg_right (show 3 ≤ S^2 by nlinarith)
      (pow_nonneg hs'.le 5)]
  rw [norm_div,norm_pow,norm_mul,norm_mul]
  refine (div_le_div_of_nonneg_right
    (mul_le_mul (mul_le_mul hg ha (norm_nonneg _) (by positivity)) ht
      (norm_nonneg _) (by positivity)) (sq_nonneg _)).trans ?_
  have he : S⁻¹ ≤ ‖z‖ := (inv_le_iff_one_le_mul₀ hs').mpr (by rwa [mul_comm])
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_left₀ (by positivity) he 2)).trans ?_
  field_simp
  nlinarith only [hs]
lemma near_approx (hs : 2 ≤ S) (hv : 0 < v) (hv' : v ≤ 1/4) (hu : 4 ≤ v*S)
    (hf : Disk F (1+v) (v/2) (S^5)) (hg : Disk G (1+v) (v/2) (S^5))
    (ha : ‖F 1‖ ≤ (S^20)⁻¹) (haa : ∀ s : ℂ, 1 < s.re → AnalyticAt ℂ H s)
    (he : ∀ s : ℂ, 1 < s.re → (s-1)^2 * H s = G s * F s ^ 2) :
    Disk (H-cleaned F G) (1+v) (v/2) ((S^5)⁻¹) := by
  have hp (z : ℂ) (hz : z ∈ closedBall (↑(1+v:ℝ):ℂ) (v/2)) :
      1 < z.re ∧ 1 ≤ S*‖z-1‖ := by
    obtain ⟨hh,_⟩ := right_disk hv hv' hz
    have hh' : v/2 ≤ ‖z-1‖ :=
      le_trans (by rw [sub_re,one_re];linarith) (re_le_norm (z-1))
    exact ⟨by linarith,by nlinarith⟩
  refine ⟨hf.pos,by have := hf.bound;positivity,fun z hz =>
    (haa z (hp z hz).1).sub (((hg.analytic z hz).mul ((hf.analytic z hz).dslope _)).mul
      ((hf.analytic z hz).dslope _)),fun z hz => ?_⟩
  obtain ⟨ht,hz'⟩ := hp z hz
  have hn : z ≠ 1 := fun h => by simp [h] at ht
  have hh : H z = G z*F z^2 / (z-1)^2 := by
    rw [eq_div_iff (by exact pow_ne_zero _ (sub_ne_zero.mpr hn)),mul_comm,he z ht]
  rw [Pi.sub_apply,cleaned,Pi.mul_apply,Pi.mul_apply,dslope_of_ne _ hn,slope_def_field,hh]
  refine le_trans (le_of_eq (congrArg norm ?_))
    (error_arithmetic hs (hf.norm z hz) (hg.norm z hz) ha hz')
  field_simp [sub_ne_zero.mpr hn]
  ring
end GLPrime.Eisen.Mixed
end
end

end Ogp01AnglesTypicalProof
