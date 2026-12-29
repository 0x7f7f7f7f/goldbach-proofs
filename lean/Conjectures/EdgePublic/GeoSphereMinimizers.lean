import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.LeftRight
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.Calculus.ContDiff.Deriv

open Filter Topology Set Real
noncomputable section
namespace GeoMinimizer

abbrev Vec (d : ℕ) := Fin (d+1) → ℝ
variable {d n : ℕ}

def unit (x : Vec d) : Prop := (∑ k, (x k)^2) = 1

def sqDist (x y : Vec d) : ℝ := ∑ k, (x k - y k)^2

def chord (x y : Vec d) := √(sqDist x y)

def ker (s r : ℝ) : ℝ :=
  if 0 < s then r^(-s) else if s = 0 then -Real.log r else -(r^(-s))

def allowed (s : ℝ) (x : Fin n → Vec d) : Prop :=
  (∀ i, unit (x i)) ∧ (0 ≤ s → Function.Injective x)

def energy (s : ℝ) (x : Fin n → Vec d) : ℝ :=
  ∑ i, ∑ j, if i = j then (0:ℝ) else ker s (chord (x i) (x j))

def best (s : ℝ) (x : Fin n → Vec d) : Prop :=
  allowed s x ∧ ∀ y : Fin n → Vec d, allowed s y → energy s x ≤ energy s y

lemma coordinate_le (x y : Vec d) (k : Fin (d+1)) :
    |x k - y k| ≤ chord x y := by
  unfold chord sqDist
  refine (Real.le_sqrt (abs_nonneg _) (by positivity)).2 ?_
  rw [sq_abs]
  exact Finset.single_le_sum (f := fun i => (x i-y i)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ k)

@[simp] lemma chord_self (x : Vec d) : chord x x = 0 := by
  simp [chord,sqDist]

lemma chord_pos {x y : Vec d} (h : x ≠ y) : 0 < chord x y := by
  by_contra! hn
  apply h
  ext k
  exact sub_eq_zero.mp (abs_nonpos_iff.mp ((coordinate_le x y k).trans hn))

lemma compact_configs (d n : ℕ) :
    IsCompact {x : Fin n → Vec d | ∀ i, unit (x i)} := by
  have HC : IsClosed {x : Fin n → Vec d | ∀ i, unit (x i)} := by
    simp only [unit, Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_eq (by fun_prop) continuous_const
  refine (isCompact_Icc (a := fun (_ : Fin n) (_ : Fin (d+1)) => (-1:ℝ))
    (b := fun _ _ => (1:ℝ))).of_isClosed_subset HC ?_
  intro x hx
  have bound (i : Fin n) (k : Fin (d+1)) : (x i k)^2 ≤ 1 := by
    have hh : ∑ j, (x i j)^2 = 1 := hx i
    rw [← hh]
    exact Finset.single_le_sum (f := fun j => (x i j)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
  constructor
  · intro i k
    change -1 ≤ x i k
    nlinarith [bound i k, sq_nonneg (x i k + 1)]
  · intro i k
    change x i k ≤ 1
    nlinarith [bound i k, sq_nonneg (x i k - 1)]

end GeoMinimizer
end
open Filter Topology Set Real
noncomputable section
namespace GeoMinimizer
variable {d n : ℕ}

/-- Free one coordinate and rescale all the others by a common smooth factor. -/
lemma chart (hd : 2 ≤ d) {x : Vec d} (hu : unit x) :
    ∃ (z : ℝ → Vec d) (k : Fin (d+1)), z 0 = x ∧
      (∀ t, z t k = x k + t) ∧
      (∀ᶠ t in 𝓝 (0:ℝ), unit (z t)) ∧
      ∀ j, ContDiffAt ℝ 2 (fun t => z t j) 0 := by
  unfold unit at hu
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    simp [h] at hu
  have : Nontrivial (Fin (d+1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  obtain ⟨k,hki⟩ := exists_ne i
  have hk := Finset.sum_erase_add Finset.univ (fun j => (x j)^2) (Finset.mem_univ k)
  rw [hu] at hk
  have hp : 0 < 1 - (x k)^2 := by
    have hs : 0 < ∑ j ∈ Finset.univ.erase k, (x j)^2 :=
      Finset.sum_pos' (fun _ _ => sq_nonneg _)
        ⟨i,Finset.mem_erase.mpr ⟨hki.symm,Finset.mem_univ _⟩,sq_pos_of_ne_zero hi⟩
    linarith
  let a := fun t : ℝ => (1 - (x k+t)^2)/(1 - (x k)^2)
  have a0 : a 0 = 1 := by simp [a,div_self hp.ne']
  have ha : ContDiff ℝ 2 a := by unfold a; fun_prop
  let z := fun (t : ℝ) j => if j = k then x k+t else √(a t)*x j
  refine ⟨z,k,?_,fun t => by simp [z],?_,?_⟩
  · ext j
    by_cases hj : j = k <;> simp [z,hj,a0]
  · filter_upwards [ha.continuous.continuousAt.eventually
      (lt_mem_nhds (show (0:ℝ) < a 0 by rw [a0]; norm_num))] with t ht
    change 0 < a t at ht
    unfold unit
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k)]
    have he : ∑ j ∈ Finset.univ.erase k, (z t j)^2 =
        a t * ∑ j ∈ Finset.univ.erase k, (x j)^2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro j hj
      simp only [z,ite_eq_right (Finset.mem_erase.mp hj).1,mul_pow,Real.sq_sqrt ht.le]
    rw [he,show z t k = x k+t by simp [z],
      show ∑ j ∈ Finset.univ.erase k, (x j)^2 = 1 - (x k)^2 by linarith]
    unfold a
    rw [div_mul_cancel₀ _ hp.ne']
    ring
  · intro j
    by_cases hj : j = k
    · simp only [z,hj,ite_true]
      fun_prop
    · simp only [z,ite_eq_right hj]
      exact (ha.contDiffAt.sqrt (by rw [a0]; norm_num)).mul contDiffAt_const

lemma exists_injective (hd : 2 ≤ d) (n : ℕ) :
    ∃ x : Fin n → Vec d, (∀ i, unit (x i)) ∧ Function.Injective x := by
  let e : Vec d := fun j => if j = 0 then 1 else 0
  have he : unit e := by simp [unit,e,ite_pow]
  obtain ⟨z,k,_,hz,hu,_⟩ := chart hd he
  let S : Set ℝ := {t | unit (z t)}
  have hs : S.Infinite := infinite_of_mem_nhds 0 hu
  let f := Set.Infinite.natEmbedding S hs
  refine ⟨fun i => z (f i.val).val,fun i => (f i.val).property,?_⟩
  intro i j hij
  have heq := congrFun hij k
  change z (f i.val).val k = z (f j.val).val k at heq
  rw [hz,hz] at heq
  exact Fin.ext (f.injective (Subtype.ext (add_left_cancel heq)))

end GeoMinimizer
end
open Filter Topology Set Real
noncomputable section
namespace GeoMinimizer

/-- A smooth function at a local minimum cannot dominate a cusp of order below two. -/
lemma no_cusp {g : ℝ → ℝ} {p : ℝ} (hp : p < 2) (hg : ContDiffAt ℝ 2 g 0)
    (hl : ∀ᶠ t in 𝓝 (0:ℝ), g 0 + |t|^p ≤ g t) : False := by
  have hm : IsLocalMin g 0 := by
    filter_upwards [hl] with t ht
    exact (le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg t) p)).trans ht
  have hd : ContDiffAt ℝ 1 (deriv g) 0 := hg.derivWithin (by norm_num)
  let B := |deriv (deriv g) 0| + 1
  have hB : 0 < B := by unfold B; positivity
  have hs : ∀ᶠ y in 𝓝[≠] (0:ℝ), slope (deriv g) 0 y < B :=
    hd.differentiableAt_one.hasDerivAt.tendsto_slope.eventually
      (gt_mem_nhds (show deriv (deriv g) 0 < B by
        unfold B; linarith [le_abs_self (deriv (deriv g) 0)]))
  have he := (hg.eventually (by norm_num)).and (eventually_nhdsWithin_iff.mp hs)
  obtain ⟨δ,hδ,hnear⟩ := Metric.eventually_nhds_iff.mp he
  have hbig := (tendsto_rpow_neg_nhdsGT_zero (show p - 2 < 0 by linarith)).eventually
    (eventually_gt_atTop B)
  have hu : ∀ᶠ t in 𝓝[>] (0:ℝ), t < δ ∧ g 0 + |t|^p ≤ g t :=
    ((show ∀ᶠ t in 𝓝 (0:ℝ), t < δ from gt_mem_nhds hδ).and hl).filter_mono nhdsWithin_le_nhds
  have hv : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,⟨hsmall,hcmp⟩,htp⟩ := (hbig.and (hu.and hv)).exists
  change 0 < t at htp
  change B < t ^ (p - 2) at ht
  rw [abs_of_pos htp] at hcmp
  have ball {y : ℝ} (hy : y ∈ Icc 0 t) : dist y 0 < δ := by
    rw [Real.dist_eq,sub_zero,abs_of_nonneg hy.1]
    exact hy.2.trans_lt hsmall
  obtain ⟨c,hc,hgc⟩ := exists_deriv_eq_slope g htp
    (fun _ hy => (hnear (ball hy)).1.continuousAt.continuousWithinAt)
    (fun _ hy => ((hnear (ball (Ioo_subset_Icc_self hy))).1.differentiableAt
      (by norm_num)).differentiableWithinAt)
  have hbound := (hnear (ball (Ioo_subset_Icc_self hc))).2 (show c ≠ 0 from hc.1.ne')
  rw [slope_def_field, hm.deriv_eq_zero, sub_zero, sub_zero] at hbound
  have hder := ((div_lt_iff₀ hc.1).mp hbound).trans (mul_lt_mul_of_pos_left hc.2 hB)
  rw [hgc,sub_zero] at hder
  have hup := (div_lt_iff₀ htp).mp hder
  rw [Real.rpow_sub htp,Real.rpow_two] at ht
  have hlow := (lt_div_iff₀ (sq_pos_of_pos htp)).mp ht
  nlinarith

end GeoMinimizer
end
open Filter Topology Set Real
noncomputable section
namespace GeoMinimizer
variable {d n : ℕ}

/-- Extend exp(-energy) by zero at forbidden collisions. -/
def weight (s r : ℝ) : ℝ :=
  if 0 ≤ s ∧ r = 0 then 0 else Real.exp (-(ker s r))

lemma weight_cont (s : ℝ) : ContinuousOn (weight s) (Ici 0) := by
  by_cases hs : 0 ≤ s
  · intro x hx
    rcases (show (0:ℝ) ≤ x from hx).eq_or_lt with he|hp
    · subst x
      apply continuousWithinAt_Ioi_iff_Ici.mp
      have hlim : Tendsto (fun r => -(ker s r)) (𝓝[>] (0:ℝ)) atBot := by
        rcases hs.eq_or_lt with hz|hz
        · subst s
          simpa only [ker,lt_self_iff_false,ite_false,ite_true,neg_neg] using
            Real.tendsto_log_nhdsGT_zero
        · unfold ker
          simp only [hz,ite_true]
          exact tendsto_neg_atTop_atBot.comp (tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.mpr hz))
      change Tendsto (weight s) (𝓝[>] 0) (𝓝 (weight s 0))
      rw [show weight s 0 = 0 by simp [weight,hs]]
      refine (Real.tendsto_exp_atBot.comp hlim).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r hr
      simp [Function.comp,weight,ne_of_gt (show 0 < r from hr)]
    · have hk : ContinuousAt (ker s) x := by
        rcases hs.eq_or_lt with hz|hz
        · subst s
          unfold ker
          simp only [lt_self_iff_false,ite_false,ite_true]
          exact (Real.continuousAt_log hp.ne').neg
        · unfold ker
          simp only [hz,ite_true]
          exact continuousAt_id.rpow_const (.inl hp.ne')
      apply ContinuousAt.continuousWithinAt
      refine hk.neg.rexp.congr ?_
      filter_upwards [lt_mem_nhds hp] with y hy
      simp [weight,ne_of_gt (show 0 < y from hy)]
  · have hn := lt_of_not_ge hs
    have hh : weight s = fun r => Real.exp (r ^ (-s)) := by
      ext r
      simp [weight,ker,hs,not_lt.mpr hn.le,hn.ne]
    rw [hh]
    exact (Real.continuous_rpow_const (neg_nonneg.mpr hn.le)).rexp.continuousOn

def merit (s : ℝ) (x : Fin n → Vec d) : ℝ :=
  ∏ i, ∏ j, if i = j then 1 else weight s (chord (x i) (x j))

lemma merit_cont (s : ℝ) (n d : ℕ) : Continuous (merit (n := n) (d := d) s) := by
  unfold merit
  refine continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun j _ => ?_
  by_cases h : i = j
  · simp only [h,ite_true]
    exact continuous_const
  · simp only [ite_eq_right h]
    exact (weight_cont s).comp_continuous
      (f := fun x : Fin n → Vec d => chord (x i) (x j))
      (by unfold chord sqDist; fun_prop) (fun x => Real.sqrt_nonneg _)

lemma merit_eq {x : Fin n → Vec d} {s : ℝ} (hx : allowed s x) :
    merit s x = Real.exp (-energy s x) := by
  unfold merit energy
  rw [← Finset.sum_neg_distrib,Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib,Real.exp_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hij : i = j
  · simp [hij]
  · have hn : ¬ (0 ≤ s ∧ chord (x i) (x j) = 0) := by
      rintro ⟨hs,he⟩
      exact (chord_pos ((hx.2 hs).ne hij)).ne' he
    simp only [ite_eq_right hij,weight,ite_eq_right hn]

lemma merit_injective {x : Fin n → Vec d} {s : ℝ} (hp : 0 < merit s x) (hs : 0 ≤ s) :
    Function.Injective x := by
  intro i j he
  by_contra h
  apply hp.ne'
  unfold merit
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  simp [he,h,weight,hs]

end GeoMinimizer
end
open Filter Topology Set Real
noncomputable section
namespace GeoMinimizer
variable {d n : ℕ}

/-- Keep the interactions of points that were different at the original configuration. -/
def regular (p : ℝ) (x y : Fin n → Vec d) : ℝ :=
  ∑ i, ∑ j, if x i = x j then 0 else -(chord (y i) (y j) ^ p)

def gain (p : ℝ) (x y : Fin n → Vec d) (i j : Fin n) : ℝ :=
  if i ≠ j ∧ x i = x j then chord (y i) (y j) ^ p else 0

lemma partition {s : ℝ} (hs : s < 0) (x y : Fin n → Vec d) :
    energy s y = regular (-s) x y - ∑ i, ∑ j, gain (-s) x y i j := by
  unfold energy regular
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i = j
  · simp [h,gain]
  · by_cases he : x i = x j <;> simp [gain,h,he,ker,not_lt.mpr hs.le,hs.ne]

lemma initial {s : ℝ} (hs : s < 0) (x : Fin n → Vec d) :
    energy s x = regular (-s) x x := by
  have hz (i j : Fin n) : gain (-s) x x i j = 0 := by
    unfold gain
    split
    · next h => rw [h.2,chord_self,Real.zero_rpow (neg_ne_zero.mpr hs.ne)]
    · rfl
  simp only [partition hs x x,hz,Finset.sum_const_zero,sub_zero]

lemma one_gain (p : ℝ) (x y : Fin n → Vec d) {i j : Fin n}
    (hij : i ≠ j) (he : x i = x j) :
    chord (y i) (y j) ^ p ≤ ∑ k, ∑ l, gain p x y k l := by
  have nn (k l : Fin n) : 0 ≤ gain p x y k l := by
    unfold gain
    split
    · exact Real.rpow_nonneg (Real.sqrt_nonneg _) _
    · exact le_rfl
  calc
    _ = gain p x y i j := by simp [gain,hij,he]
    _ ≤ ∑ l, gain p x y i l :=
      Finset.single_le_sum (f := gain p x y i) (fun l _ => nn i l) (Finset.mem_univ j)
    _ ≤ _ := Finset.single_le_sum (f := fun k => ∑ l, gain p x y k l)
      (fun k _ => Finset.sum_nonneg fun l _ => nn k l) (Finset.mem_univ i)

lemma smooth_regular {x : Fin n → Vec d} {y : ℝ → Fin n → Vec d}
    (p : ℝ) (hy : y 0 = x) (hd : ∀ i k, ContDiffAt ℝ 2 (fun t => y t i k) 0) :
    ContDiffAt ℝ 2 (fun t => regular p x (y t)) 0 := by
  unfold regular
  refine ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => ?_
  by_cases h : x i = x j
  · simp only [h,ite_true]
    exact contDiffAt_const
  simp only [ite_eq_right h]
  have hp : 0 < chord (y 0 i) (y 0 j) := by rw [hy]; exact chord_pos h
  have hs : 0 < sqDist (y 0 i) (y 0 j) := Real.sqrt_pos.mp hp
  have hc : ContDiffAt ℝ 2 (fun t => sqDist (y t i) (y t j)) 0 := by
    unfold sqDist
    exact ContDiffAt.sum fun k _ => ((hd i k).sub (hd j k)).pow 2
  exact ((hc.sqrt hs.ne').rpow_const_of_ne hp.ne').neg

end GeoMinimizer
end
open Filter Topology Set Real
noncomputable section
namespace GeoMinimizer
variable {d n : ℕ}

lemma exists_best (hd : 2 ≤ d) (s : ℝ) (n : ℕ) :
    ∃ x : Fin n → Vec d, best s x := by
  obtain ⟨w,hw,hw'⟩ := exists_injective hd n
  obtain ⟨x,hx,hm⟩ := (compact_configs d n).exists_isMaxOn ⟨w,hw⟩
    (merit_cont s n d).continuousOn
  have hp : 0 < merit s w := by
    rw [merit_eq (show allowed s w from ⟨hw,fun _ => hw'⟩)]
    exact Real.exp_pos _
  have ha : allowed s x := ⟨hx,merit_injective (hp.trans_le (hm hw))⟩
  refine ⟨x,ha,?_⟩
  intro y hy
  have h : merit s y ≤ merit s x := hm hy.1
  rw [merit_eq hy,merit_eq ha,Real.exp_le_exp,neg_le_neg_iff] at h
  exact h

lemma best_injective (hd : 2 ≤ d) {s : ℝ} (hs : -2 < s) {x : Fin n → Vec d}
    (hx : best s x) : Function.Injective x := by
  rcases le_or_gt 0 s with hn | hn
  · exact hx.1.2 hn
  intro i j he
  by_contra hij
  obtain ⟨z,k,hz0,hzk,hzu,hzd⟩ := chart hd (hx.1.1 i)
  let y := fun (t : ℝ) (l : Fin n) => if l = i then z t else x l
  have hy : y 0 = x := by
    ext l
    by_cases hl : l = i <;> simp [y,hl,hz0]
  have hdif (l : Fin n) (k : Fin (d+1)) : ContDiffAt ℝ 2 (fun t => y t l k) 0 := by
    by_cases hl : l = i
    · simp only [y,hl,ite_true]
      exact hzd k
    · simp only [y,ite_eq_right hl]
      exact contDiffAt_const
  refine no_cusp (show -s < 2 by linarith) (smooth_regular (-s) hy hdif) ?_
  filter_upwards [hzu] with t ht
  have ha : allowed s (y t) := by
    refine ⟨?_,fun h => (hn.not_ge h).elim⟩
    intro l
    by_cases hl : l = i
    · simpa only [y,hl,ite_true] using ht
    · simpa only [y,ite_eq_right hl] using hx.1.1 l
  have hmin := hx.2 (y t) ha
  rw [initial hn x,partition hn x (y t)] at hmin
  have hch : |t| ≤ chord (y t i) (y t j) := by
    have h := coordinate_le (y t i) (y t j) k
    simpa only [y,ite_true,ite_eq_right (Ne.symm hij),hzk,he,add_sub_cancel_left] using h
  have hg := (Real.rpow_le_rpow (abs_nonneg _) hch (neg_nonneg.mpr hn.le)).trans
    (one_gain (-s) x (y t) hij he)
  rw [hy]
  exact (add_le_add le_rfl hg).trans (le_sub_iff_add_le.mp hmin)

end GeoMinimizer
end

theorem Conjectures.EdgePublic.GeoSphereMinimizers : (by
  classical
  exact (∀ d : ℕ, 2 ≤ d → ∀ s : ℝ, -2 < s → s < (d:ℝ) →
let X := Fin (d+1) → ℝ
let sphere := fun x : X => ∑ i, (x i)^2 = 1
let chord := fun x y : X => Real.sqrt (∑ i, (x i-y i)^2)
let kernel := fun r : ℝ =>
 if 0 < s then r^(-s) else if s = 0 then -Real.log r else -(r^(-s))
let h := fun N : ℕ => (N:ℝ)^(-(1:ℝ)/d)
let admissible := fun (N : ℕ) (x : Fin N → X) =>
 (∀ i, sphere (x i)) ∧ (0 ≤ s → Function.Injective x)
let cost := fun (N : ℕ) (x : Fin N → X) =>
 ∑ i, ∑ j, if i = j then (0:ℝ) else kernel (chord (x i) (x j))
let best := fun (N : ℕ) (x : Fin N → X) =>
 admissible N x ∧ ∀ y, admissible N y → cost N x ≤ cost N y

∀ N : ℕ, 2 ≤ N → (∃ x, best N x) ∧ ∀ x, best N x → Function.Injective x)) := by
  intro d hd s hs _
  dsimp only
  intro n _
  exact ⟨GeoMinimizer.exists_best hd s n, fun _ hx => GeoMinimizer.best_injective hd hs hx⟩
