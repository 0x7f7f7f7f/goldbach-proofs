import Conjectures.Cuts.Refute1d69b31b6c13613450f21615.Z03Lift

section PartRatio
noncomputable section
namespace Twist
open Complex Osc Many MeasureTheory Finset

def prefix2 (K : ℕ) (u : ℕ → ℂ) (r : ℕ) :=
  ∑ i ∈ range (K+1), if r*2^i ≤ K then u i else 0
def prefix3 (K : ℕ) (u : ℕ → ℂ) (r : ℕ) (z : ℂ) :=
  ∑ i ∈ range (K+1), prefix2 K u (r*3^i)*z^i
def quotient (K : ℕ) (u : ℕ → ℂ) (r : ℕ) (z : ℂ) := prefix3 K u r z / polyG K z

variable {K r : ℕ} {z : ℂ} {u : ℕ → ℂ}

lemma prefix_zero (K r : ℕ) (u : ℕ → ℂ) : prefix3 K u r 0 = prefix2 K u r := by
  rw [prefix3,sum_range_succ'];simp

lemma prefix_lone (hr : K < 2*r) (he : r ≤ K) (hu : u 0 = 1) : prefix2 K u r = 1 := by
  rw [prefix2,sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos K))]
  · simp [he,hu]
  intro i _ hi
  have hf : 2 ≤ 2^i := le_self_pow₀ (by decide) hi
  rw [ite_eq_right (by nlinarith : ¬ r*2^i ≤ K)]

lemma prefix_full (hr : K < 2*r) (he : r ≤ K) (hu : u 0 = 1) (z : ℂ) :
    prefix3 K u r z = 1 := by
  rw [prefix3,sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos K))]
  · simp [prefix_lone hr he hu]
  intro i _ hi
  have hf : 3 ≤ 3^i := le_self_pow₀ (by decide) hi
  have hp : K < r*3^i := by nlinarith
  suffices prefix2 K u (r*3^i)=0 by simp [this]
  refine sum_eq_zero fun j _ => ite_eq_right (not_le.mpr ?_)
  exact hp.trans_le (Nat.le_mul_of_pos_right _ (by positivity))

def orb (s : ℝ) := (decay 3:ℂ)*cis (-s)
lemma orb_norm (s : ℝ) : ‖orb s‖ = decay 3 := by
  rw [orb,norm_mul,cis_norm,mul_one,norm_real,Real.norm_eq_abs,abs_of_nonneg (decay_nn _)]
lemma orb_cap (s t : ℝ) : ‖orb s * turn t‖ ≤ 3/4 := by
  rw [norm_mul,orb_norm,turn_one,mul_one];exact decay_low (by decide)
end Twist
end
end PartRatio

section PartResidues
noncomputable section
namespace Twist
open Finset Many
open PrimeRows (free)
variable {Q K n r : ℕ} {g : Grid K}

lemma free2 (r : ℕ) : free 2 r ↔ ¬2 ∣ r := by
  refine ⟨fun h e => (lt_irrefl _) (h 2 Nat.prime_two e), ?_⟩
  intro h p hp hd
  by_contra! he
  have : p=2 := by have := hp.two_le;omega
  exact h (this ▸ hd)

lemma free3 (r : ℕ) : free 3 r ↔ ¬2 ∣ r ∧ ¬3 ∣ r := by
  refine ⟨fun h => ⟨fun e => (by have := h 2 Nat.prime_two e;omega),
    fun e => (lt_irrefl _) (h 3 Nat.prime_three e)⟩,?_⟩
  intro h p hp hd
  by_contra! he
  have : p=2 ∨ p=3 := by have := hp.two_le;omega
  rcases this with rfl|rfl <;> tauto

lemma factor2 (h : g.Q=2) : g.factor = 1 := by
  have he : block 2 = {1} := by
    ext1 r;rw [block,roughs_mem,show step 2=2 by decide,free2,mem_singleton];omega
  rw [Grid.factor,h,he,show step 2=2 by decide];norm_num
lemma factor3 (h : g.Q=3) : g.factor = 3/2 := by
  have he : block 3 = {1,5} := by
    ext1 r
    rw [block,roughs_mem,show step 3=6 by decide,free3,mem_insert,mem_singleton]
    omega
  rw [Grid.factor,h,he,show step 3=6 by decide];norm_num

def group (Q : ℕ) : Finset ℕ := if Q=2 then {1,3,5} else {1,5}
lemma group_free (h : Q=2 ∨ Q=3) (i a : ℕ) :
    a ∈ group Q ↔ a<6 ∧ 1 ≤ a ∧ free Q (6*i+a) := by
  rcases h with rfl|rfl
  · simp only [group,ite_true,mem_insert,mem_singleton,free2];omega
  simp only [group,show ¬(3:ℕ)=2 by decide,ite_false,mem_insert,mem_singleton,free3];omega

lemma group_inv (h : Q=2 ∨ Q=3) (hr : free Q r) : r % 6 ∈ group Q := by
  rcases h with rfl|rfl
  · rw [free2] at hr;simp only [group,ite_true,mem_insert,mem_singleton];omega
  rw [free3] at hr;simp only [group,show ¬(3:ℕ)=2 by decide,ite_false,mem_insert,mem_singleton];omega
end Twist
end
end PartResidues

section PartRights
noncomputable section
namespace Twist
open Finset Many
open PrimeRows (free)
variable {Q K n r : ℕ} {g : Grid K}

lemma right_mem (hs : point g.Q g.n = 6*n+1) :
    r ∈ g.right ↔ 6*n+1 ≤ r ∧ r ≤ K ∧ free g.Q r := by
  have ha : 1 < point g.Q g.n := point_strict g.Q (g.start.trans g.ordered)
  rw [Grid.right,mem_filter,axes_mem,hs]
  rw [hs] at ha
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨ha.trans_le h.1,h.2⟩,h.1⟩⟩

lemma collect (h : g.Q=2 ∨ g.Q=3) (hs : point g.Q g.n = 6*n+1)
    (f : ℕ → ℝ) (hz : ∀ r, K<r → f r=0) :
    ∑ r ∈ g.right, f r = ∑ i ∈ Ico n K, ∑ a ∈ group g.Q, f (6*i+a) := by
  let s := Ico n K ×ˢ group g.Q
  let t := s.filter (fun p => 6*p.1+p.2 ≤ K)
  rw [← sum_product']
  symm
  rw [← sum_subset (show t ⊆ s from filter_subset _ _)
    (fun p hp hn => hz _ (lt_of_not_ge fun he => hn (mem_filter.mpr ⟨hp,he⟩)))]
  refine sum_bij (fun p _ => 6*p.1+p.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨i,a⟩ hp
    obtain ⟨hp,hk⟩ := mem_filter.mp hp
    obtain ⟨hi,ha⟩ := mem_product.mp hp
    obtain ⟨hl,hu⟩ := mem_Ico.mp hi
    obtain ⟨_,he,hf⟩ := (group_free h i a).mp ha
    exact (right_mem hs).mpr ⟨by dsimp;omega,hk,hf⟩
  · rintro ⟨i,a⟩ hi ⟨j,b⟩ hj he
    have ha := ((group_free h i a).mp (mem_product.mp (mem_filter.mp hi).1).2).1
    have hb := ((group_free h j b).mp (mem_product.mp (mem_filter.mp hj).1).2).1
    change 6*i+a=6*j+b at he
    exact Prod.ext (by dsimp;omega) (by dsimp;omega)
  intro r hr
  obtain ⟨hl,hu,hf⟩ := (right_mem hs).mp hr
  exact ⟨(r/6,r % 6),mem_filter.mpr ⟨mem_product.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,
    group_inv h hf⟩,by dsimp;omega⟩,Nat.div_add_mod r 6⟩
end Twist
end
end PartRights

section PartVariation
noncomputable section
namespace Twist
open Complex Osc Many Finset

def Priced (u : ℕ → ℂ) := ∀ i, ‖u i‖ = decay 2 ^ i
def shield (K : ℕ) (u : ℕ → ℂ) (r : ℕ) :=
  ∑ i ∈ range (K+1), if r*2^i ≤ K then ‖u i‖ else 0

variable {K r s : ℕ} {u : ℕ → ℂ}

lemma shield_nn (K : ℕ) (u : ℕ → ℂ) (r : ℕ) : 0 ≤ shield K u r :=
  sum_nonneg fun _ _ => by split <;> simp

lemma shield_cap (K r : ℕ) (hu : Priced u) : shield K u r ≤ 4 := by
  have hn := decay_nn 2
  have ht : decay 2 ≤ 3/4 := decay_low (by decide)
  have he := hasSum_geometric_of_lt_one hn (show decay 2 < 1 by linarith)
  refine le_trans (b := ∑ i ∈ range (K+1), decay 2 ^ i) (sum_le_sum fun i _ => ?_) ?_
  · split; exact (hu i).le;exact pow_nonneg hn _
  refine (he.summable.sum_le_tsum _ (fun i _ => pow_nonneg hn _)).trans ?_
  rw [he.tsum_eq,inv_le_comm₀ (by linarith) (by norm_num)]
  linarith

lemma prefix_bound (K : ℕ) (u : ℕ → ℂ) (r : ℕ) :
    ‖prefix2 K u r‖ ≤ shield K u r :=
  (norm_sum_le _ _).trans (sum_le_sum fun i _ => by split <;> simp_all)

lemma prefix_diff (K : ℕ) (u : ℕ → ℂ) (hs : r ≤ s) :
    ‖prefix2 K u r-prefix2 K u s‖ ≤ shield K u r - shield K u s := by
  rw [prefix2,prefix2,shield,shield,← sum_sub_distrib,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  have := Nat.mul_le_mul_right (2^i) hs
  split_ifs <;> first | simp | omega
  all_goals omega

def score (K : ℕ) (u : ℕ → ℂ) (r : ℕ) := ‖prefix2 K u r‖^2/(r:ℝ)
def roof (K : ℕ) (u : ℕ → ℂ) (r : ℕ) := 8*shield K u r/(r:ℝ)
lemma prefix_variation (K : ℕ) (hu : Priced u) (hs : r ≤ s) :
    |‖prefix2 K u r‖^2 - ‖prefix2 K u s‖^2| ≤ 8*(shield K u r-shield K u s) := by
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (by positivity : 0 ≤ ‖prefix2 K u r‖+‖prefix2 K u s‖)]
  have hr := (prefix_bound K u r).trans (shield_cap _ _ hu)
  have hh := (prefix_bound K u s).trans (shield_cap _ _ hu)
  exact mul_le_mul (by linarith) ((abs_norm_sub_norm_le _ _).trans (prefix_diff K u hs))
    (abs_nonneg _) (by norm_num)
end Twist
end
end PartVariation

section PartTriple
noncomputable section
namespace Twist
open Finset

variable {K r s : ℕ} {u : ℕ → ℂ}

lemma roof_nn (K : ℕ) (u : ℕ → ℂ) (r : ℕ) : 0 ≤ roof K u r :=
  div_nonneg (mul_nonneg (by norm_num) (shield_nn ..)) (by positivity)
lemma bounded (K : ℕ) (hu : Priced u) (s : ℕ) : ‖prefix2 K u s‖^2 ≤ 8*shield K u s := by
  have hh := prefix_bound K u s
  nlinarith [hh.trans (shield_cap K s hu),norm_nonneg (prefix2 K u s)]
lemma variation (K : ℕ) (hu : Priced u) (hr : 0 < r) (hs : r ≤ s) :
    |score K u r-score K u s| ≤ roof K u r - roof K u s := by
  have hp : (0:ℝ)<r := Nat.cast_pos.mpr hr
  have hh : (r:ℝ) ≤ s := Nat.cast_le.mpr hs
  have hn : 0 ≤ shield K u s := shield_nn ..
  obtain ⟨hd,he⟩ := abs_le.mp (prefix_variation K hu hs)
  rw [abs_le,score,score,roof,roof]
  have cmp {a b r s : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) (hp : 0 < r) (hh : r ≤ s) :
      a/s ≤ b/r := (div_le_div_of_nonneg_left ha hp hh).trans
        (div_le_div_of_nonneg_right hb hp.le)
  constructor
  · have hx := cmp
      (add_nonneg (mul_nonneg (by norm_num) hn) (sq_nonneg (‖prefix2 K u s‖)))
      (by linarith : 8*shield K u s+‖prefix2 K u s‖^2 ≤ 8*shield K u r+‖prefix2 K u r‖^2)
      hp hh
    rw [add_div,add_div] at hx;linarith
  have hx := cmp (sub_nonneg.mpr (bounded K hu s))
    (by linarith : 8*shield K u s-‖prefix2 K u s‖^2 ≤ 8*shield K u r-‖prefix2 K u r‖^2)
    hp hh
  rw [sub_div,sub_div] at hx;linarith

lemma within (K : ℕ) (hu : Priced u) (i : ℕ) :
    score K u (6*i+1) + score K u (6*i+3) + score K u (6*i+5) ≤
      3/2 * (score K u (6*i+1) + score K u (6*i+5)) +
      (roof K u (6*i+1) - roof K u (6*(i+1)+1)) := by
  have h := (abs_le.mp (variation K hu (Nat.succ_pos (6*i)) (s := 6*i+3) (by omega))).1
  have he := (abs_le.mp (variation K hu (r := 6*i+3) (by omega) (s := 6*i+5) (by omega))).2
  have hh := (abs_nonneg _).trans (variation K hu (r := 6*i+5) (by omega) (s := 6*(i+1)+1) (by omega))
  have ht := (abs_nonneg _).trans (variation K hu (r := 6*i+1) (by omega) (s := 6*i+5) (by omega))
  change -(roof K u (6*i+1)-_) ≤ score K u (6*i+1)-_ at h
  linarith
end Twist
end
end PartTriple

section PartCompare
noncomputable section
namespace Twist
open Finset Many
variable {K n : ℕ} {g h : Grid K} {u : ℕ → ℂ}

lemma score_off (K : ℕ) (u : ℕ → ℂ) : ∀ r, K < r → score K u r = 0 := by
  intro r hr
  have he : prefix2 K u r = 0 := by
    refine sum_eq_zero (fun i _ => ite_eq_right (not_le.mpr ?_))
    exact hr.trans_le (Nat.le_mul_of_pos_right _ (by positivity))
  simp [score,he]

structure Coupled (g h : Grid K) (n : ℕ) : Prop where
  two : g.Q=2
  three : h.Q=3
  start : point g.Q g.n=6*n+1
  stop : point h.Q h.n=6*n+1
  low : 100000000 ≤ 6*n+1
  high : 2*(6*n+1) ≤ K

lemma Coupled.compare (hc : Coupled g h n) (hu : Priced u) :
    (∑ r ∈ g.right, score K u r) ≤
      3/2*(∑ r ∈ h.right, score K u r) + 1/1000000 := by
  rw [collect (Or.inl hc.two) hc.start _ (score_off K u),
    collect (Or.inr hc.three) hc.stop _ (score_off K u),hc.two,hc.three]
  simp only [group,ite_true,show ¬(3:ℕ)=2 by decide,ite_false]
  let F := fun i => roof K u (6*i+1)
  have hh : n ≤ K := by have := hc.high;omega
  have ht := sum_Ico_sub F hh
  have hs : ∑ i ∈ Ico n K, (F i-F (i+1)) ≤ 1/1000000 := by
    simp_rw [show ∀ i, F i-F (i+1) = -(F (i+1)-F i) from fun i => (neg_sub ..).symm]
    rw [sum_neg_distrib,ht,neg_sub]
    refine (sub_le_self _ (roof_nn ..)).trans ?_
    have he : (100000000:ℝ) ≤ (↑(6*n+1:ℕ):ℝ) := by exact_mod_cast hc.low
    unfold F;rw [roof,div_le_iff₀ (by positivity)]
    linarith [shield_cap K (6*n+1) hu]
  refine le_trans ?_ (add_le_add le_rfl hs)
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have he := within K hu i
  norm_num [sum_insert,F]
  linarith
end Twist
end
end PartCompare

section PartMeanRatio
noncomputable section
namespace Twist
open Complex Many Osc MeasureTheory Finset
variable {K r : ℕ} {u : ℕ → ℂ}

lemma qdiff (K : ℕ) (u : ℕ → ℂ) (r : ℕ) (s : ℝ) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    DifferentiableAt ℂ (fun w => quotient K u r (orb s*w)) z := by
  have he : ‖orb s*z‖ ≤ 3/4 := by
    rw [norm_mul,orb_norm]
    exact (mul_le_of_le_one_right (decay_nn _) hz).trans (decay_low (by decide))
  exact DifferentiableAt.div (c := fun w => prefix3 K u r (orb s*w))
    (d := fun w => polyG K (orb s*w)) (by unfold prefix3;fun_prop)
    (by unfold polyG;fun_prop) (geo_ne K he)

def visit (K : ℕ) (u : ℕ → ℂ) (r : ℕ) (s t : ℝ) := quotient K u r (orb s*turn t)

lemma visit_ct (K : ℕ) (u : ℕ → ℂ) (r : ℕ) (s : ℝ) : Continuous (visit K u r s) := by
  unfold visit quotient
  exact (show Continuous (fun t => prefix3 K u r (orb s*turn t)) by
    unfold prefix3 turn;fun_prop).div (by unfold polyG turn;fun_prop)
    (fun t => geo_ne K (orb_cap s t))

lemma visit_mean (K : ℕ) (u : ℕ → ℂ) (r : ℕ) (s : ℝ) :
    (∫ t, visit K u r s t ∂unitLaw) = prefix2 K u r := by
  apply (mean _ (qdiff K u r s)).trans
  rw [mul_zero,quotient,geo_zero,prefix_zero,div_one]

def bonus (K r : ℕ) := if K < 2*r then (1:ℝ)/4096 else 0

lemma visit_gain (hk : 1 ≤ K) (hr : r ≤ K) (hu : u 0 = 1) (s : ℝ) :
    ‖prefix2 K u r‖^2 + bonus K r ≤ ∫ t, ‖visit K u r s t‖^2 ∂unitLaw := by
  have hc := visit_ct K u r s
  rw [← center_sq (unit_int hc) (unit_int (hc.norm.pow 2)) (visit_mean ..)]
  refine add_le_add le_rfl ?_
  have hh := unit_int ((hc.sub (continuous_const (y := prefix2 K u r))).norm.pow 2)
  refine (show bonus K r = ∫ _ : ℝ, bonus K r ∂unitLaw by simp).trans_le ?_
  refine integral_mono (integrable_const _) hh fun t => ?_
  rw [bonus];split
  next h =>
    change 1/4096 ≤ ‖visit K u r s t - _‖^2
    rw [prefix_lone h hr hu,visit,quotient,prefix_full h hr hu]
    have hm : 1/2 ≤ ‖orb s*turn t‖ := by
      rw [norm_mul,orb_norm,turn_one,mul_one];exact decay_mid
    exact le_trans (by norm_num : (1:ℝ)/4096 ≤ (1/64)^2)
      (pow_le_pow_left₀ (by norm_num) (geo_gap hk hm (orb_cap s t)) 2)
  exact sq_nonneg _
end Twist
end
end PartMeanRatio

section PartBonus
noncomputable section
namespace Twist
open Finset Many
variable {K : ℕ} {g : Grid K}

def prize (K r : ℕ) := bonus K r/(r:ℝ)

lemma prize_lower (hq : g.Q = 3) (ht : 2 * point g.Q g.n ≤ K) (hk : 48 ≤ K) :
    1/200000 ≤ ∑ r ∈ g.right, prize K r := by
  have hs : (upper g.Q K).image Fin.val ⊆ g.right := by
    intro r hr
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
    have hed := upper_mem.mp hi
    have hm : 1 < point g.Q g.n := point_strict g.Q (g.start.trans g.ordered)
    refine mem_filter.mpr ⟨axes_mem.mpr ⟨by omega,Nat.le_of_lt_succ i.isLt,hed.2⟩,by omega⟩
  have hh : 8*step g.Q ≤ K := by rw [hq,show step 3=6 by decide];omega
  have hc := upper_card hh
  rw [hq,show step 3=6 by decide] at hc
  have hp : (0:ℝ)<K := Nat.cast_pos.mpr (by omega)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs ?_)
  · rw [sum_image Fin.val_injective.injOn]
    refine le_trans (b := ∑ _ ∈ upper g.Q K, (1/4096:ℝ)/K) ?_ ?_
    · rw [sum_const,nsmul_eq_mul,← mul_div_assoc,le_div_iff₀ hp,hq]
      have hu : (K:ℝ) ≤ 8*6*((upper 3 K).card:ℝ) := by exact_mod_cast hc
      linarith
    refine sum_le_sum fun i hi => ?_
    rw [prize,bonus,ite_eq_left (upper_mem.mp hi).1]
    exact div_le_div_of_nonneg_left (by norm_num) (Nat.cast_pos.mpr (by have := (upper_mem.mp hi).1; omega))
      (Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt))
  intro r _ _
  unfold prize bonus;split <;> positivity
end Twist
end
end PartBonus
