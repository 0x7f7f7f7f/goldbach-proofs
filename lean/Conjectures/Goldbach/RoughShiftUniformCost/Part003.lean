import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.TailMertens
import Conjectures.Goldbach.RoughShiftUniformCost.Part001
import Conjectures.Goldbach.RoughShiftUniformCost.Part002
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.LossPrice

/-!
由移动端点的素数调和和估计，逐层累加截断分支的单纯形体积。
用前缀质量的望远镜不等式保留每层积分的分母。
-/

namespace UniformCostResearch.RoughShift
open Finset Filter WangSieve Wang2
noncomputable section

theorem power_step {x w : ℝ} (hx : 0 ≤ x) (hw : 0 ≤ w) (j : ℕ) :
    x^(j+1) + ((j:ℝ)+1)*w*x^j ≤ (x+w)^(j+1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := mul_le_mul_of_nonneg_right ih (add_nonneg hx hw)
    have hp := mul_nonneg (show 0 ≤ ((j:ℝ)+1)*w*x^j by positivity) hw
    rw [Nat.cast_succ]
    apply le_trans _ h
    rw [pow_succ _ (j+1),pow_succ _ j]
    linarith only [hp]

theorem volume_step {S : Finset ℕ} {v w : ℕ → ℝ} {M u : ℝ}
    (hM : 0 ≤ M) (hu : 0 < u)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hv : ∀ i ∈ S, 0 ≤ v i)
    (hd : ∀ T ⊆ S, ∀ i ∈ T, (∀ j ∈ T, v i ≤ v j) →
      u * (∑ j ∈ T, w j) + v i ≤ M) (l : ℕ) :
    (M-u*(∑ i ∈ S, w i))^(l+1) + ((l:ℝ)+1)*u*(∑ i ∈ S, w i * v i^l) ≤ M^(l+1) ∧
      0 ≤ M-u*(∑ i ∈ S, w i) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hne
    · simpa using hM
    obtain ⟨i,hi,hmin⟩ := exists_min_image S v hne
    have he := hd S (Subset.refl _) i hi hmin
    have hm : v i ≤ M-u*(∑ j ∈ S, w j) := by linarith
    have hp := (hv i hi).trans hm
    refine ⟨?_,hp⟩
    have hs := erase_subset i S
    have hrec := (ih (S.erase i) (erase_ssubset hi)
      (fun j hj => hw j (hs hj)) (fun j hj => hv j (hs hj))
      (fun T ht => hd T (ht.trans hs))).1
    have hs₁ := power_step hp (mul_nonneg hu.le (hw i hi)) l
    have hs₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hv i hi) hm l)
      (show 0 ≤ ((l:ℝ)+1)*(u*w i) from mul_nonneg (by positivity) (mul_nonneg hu.le (hw i hi)))
    rw [show M-u*(∑ j ∈ S, w j) + u*w i = M-u*(∑ j ∈ S.erase i, w j) by
      rw [← sum_erase_add _ w hi]; ring] at hs₁
    rw [← sum_erase_add _ (fun j => w j*v j^l) hi]
    linarith only [hs₁,hs₂,hrec]

def logShare (N p : ℕ) : ℝ := Real.log p / Real.log N

def floorShare : ℝ := 1067/10000
def volSlack : ℝ := 1/10^8

theorem floorShare_pos : 0 < floorShare := by norm_num [floorShare]
theorem volSlack_pos : 0 < volSlack := by norm_num [volSlack]

def VolumeLaw (N : ℕ) : Prop :=
  ∀ (S : Finset ℕ) (a T c : ℝ) (l : ℕ),
    (∀ p ∈ S, p.Prime ∧ 2 < p) → floorShare ≤ a → 0 ≤ T → 0 < c →
    (∀ p ∈ S, a ≤ logShare N p ∧ c*(logShare N p-a) ≤ T) →
    (∑ p ∈ S, phiWeight p * (T-c*(logShare N p-a))^l) ≤
      (T+c*volSlack)^(l+1)/(((l:ℝ)+1)*c*floorShare)

theorem volume_law : ∀ᶠ N : ℕ in atTop, VolumeLaw N := by
  have hf := floorShare_pos
  have he := volSlack_pos
  filter_upwards [Tail.harmonic (div_pos he hf) hf] with N hh S a T c l hP ha hT hc hS
  let v := fun p => T-c*(logShare N p-a)
  have hr : ∀ R ⊆ S, ∀ i ∈ R, (∀ j ∈ R, v i ≤ v j) →
      c*floorShare*(∑ q ∈ R, phiWeight q) + v i ≤ T+c*volSlack := by
    intro R hr i hi hm
    let b := logShare N i
    have hab : a ≤ b := (hS i (hr hi)).1
    have hh' := hh R (fun p hp => hP p (hr hp)) a b ha hab (fun p hp => by
      refine ⟨(hS p (hr hp)).1,?_⟩
      have hv := hm p hp
      apply le_of_mul_le_mul_left _ hc
      change c * logShare N p ≤ c * logShare N i
      unfold v at hv
      linarith only [hv])
    have ha' := hf.trans_le ha
    have hu := Real.log_le_sub_one_of_pos (div_pos (ha'.trans_le hab) ha')
    have hrat : b / a - 1 ≤ (b-a)/floorShare := by
      rw [div_sub_one ha'.ne']
      exact div_le_div_of_nonneg_left (sub_nonneg.mpr hab) hf ha
    have ht : floorShare*(∑ q ∈ R, phiWeight q) ≤ b-a+volSlack := by
      rw [mul_comm,← le_div_iff₀ hf,add_div]
      exact hh'.trans (add_le_add_left (hu.trans hrat) _)
    have hd := mul_le_mul_of_nonneg_left ht hc.le
    unfold v
    unfold b at hd
    linarith only [hd]
  have hw : ∀ p ∈ S, 0 ≤ phiWeight p := fun p hp => (phiWeight_bounds (hP p hp).2).1
  have hv : ∀ p ∈ S, 0 ≤ v p := fun p hp => sub_nonneg.mpr (hS p hp).2
  obtain ⟨h,hp⟩ := volume_step (M := T+c*volSlack) (by positivity) (mul_pos hc hf) hw hv hr l
  rw [le_div_iff₀ (by positivity)]
  change (∑ p ∈ S, phiWeight p * (v p)^l) * _ ≤ _
  linarith only [h,pow_nonneg hp (l+1)]

end
end UniformCostResearch.RoughShift

/-! 三个素因子按从小到大排列，允许相等以扩大上界。
按最大的素数、中间素数和最小素数依次求和。 -/

namespace UniformCostResearch.RoughShift
open Finset Filter WangSieve
noncomputable section

def lowPrimes (N : ℕ) (P : Finset ℕ) :=
  P.filter fun r => floorShare ≤ logShare N r ∧ 5*logShare N r ≤ prunedLevel

def midPrimes (N : ℕ) (P : Finset ℕ) (r : ℕ) :=
  P.filter fun q => logShare N r ≤ logShare N q ∧
    2*logShare N q + 3*logShare N r ≤ prunedLevel

def topPrimes (N : ℕ) (P : Finset ℕ) (r q : ℕ) :=
  P.filter fun p => logShare N q ≤ logShare N p ∧
    logShare N p + logShare N q + 3*logShare N r ≤ prunedLevel

def topRoom (N r q p : ℕ) :=
  prunedLevel - (logShare N p + logShare N q + 3*logShare N r)

def midRoom (N r q : ℕ) :=
  prunedLevel - (2*logShare N q + 3*logShare N r) + volSlack

def lowRoom (N r : ℕ) :=
  prunedLevel - 5*logShare N r + 3*volSlack

def totalRoom := prunedLevel - 5*floorShare + 8*volSlack

def denom (j : ℕ) (c : ℝ) := ((j:ℝ)+1)*c*floorShare

theorem denom_pos (j : ℕ) {c : ℝ} (hc : 0 < c) : 0 < denom j c := by
  have h := floorShare_pos
  unfold denom
  positivity

variable {N r q : ℕ} {P : Finset ℕ}

theorem VolumeLaw.top_bound (h : VolumeLaw N) (hP : ∀ p ∈ P, p.Prime ∧ 2 < p)
    (hr : r ∈ lowPrimes N P) (hq : q ∈ midPrimes N P r) (l : ℕ) :
    (∑ p ∈ topPrimes N P r q, phiWeight p * topRoom N r q p ^ l) ≤
      midRoom N r q ^(l+1)/denom l 1 := by
  obtain ⟨h₁,h₂⟩ := (mem_filter.mp hq).2
  let T := prunedLevel - (2*logShare N q + 3*logShare N r)
  have hm := h (topPrimes N P r q) (logShare N q) T 1 l
    (fun p hp => hP p (mem_filter.mp hp).1)
    ((mem_filter.mp hr).2.1.trans h₁) (sub_nonneg.mpr h₂) zero_lt_one (by
      intro p hp
      refine ⟨(mem_filter.mp hp).2.1,?_⟩
      unfold T
      linarith only [(mem_filter.mp hp).2.2])
  have he (p) : topRoom N r q p = T-1*(logShare N p-logShare N q) := by
    unfold topRoom T
    ring
  simp_rw [he]
  simpa only [denom,midRoom,T,one_mul] using hm

theorem VolumeLaw.mid_bound (h : VolumeLaw N) (hP : ∀ p ∈ P, p.Prime ∧ 2 < p)
    (hr : r ∈ lowPrimes N P) (l : ℕ) :
    (∑ q ∈ midPrimes N P r, phiWeight q * midRoom N r q ^ l) ≤
      lowRoom N r ^(l+1)/denom l 2 := by
  obtain ⟨h₁,h₂⟩ := (mem_filter.mp hr).2
  let T := prunedLevel - 5*logShare N r + volSlack
  have hm := h (midPrimes N P r) (logShare N r) T 2 l
    (fun q hq => hP q (mem_filter.mp hq).1)
    h₁ (add_nonneg (sub_nonneg.mpr h₂) volSlack_pos.le) zero_lt_two (by
      intro q hq
      refine ⟨(mem_filter.mp hq).2.1,?_⟩
      unfold T
      linarith only [(mem_filter.mp hq).2.2,volSlack_pos])
  have he (q) : midRoom N r q = T-2*(logShare N q-logShare N r) := by
    unfold midRoom T
    ring
  have he' : lowRoom N r = T+2*volSlack := by unfold lowRoom T; ring
  simp_rw [he,he']
  exact hm

theorem VolumeLaw.low_bound (h : VolumeLaw N) (hP : ∀ p ∈ P, p.Prime ∧ 2 < p)
    (l : ℕ) :
    (∑ r ∈ lowPrimes N P, phiWeight r * lowRoom N r ^ l) ≤
      totalRoom ^(l+1)/denom l 5 := by
  let T := prunedLevel - 5*floorShare + 3*volSlack
  have hm := h (lowPrimes N P) floorShare T 5 l
    (fun r hr => hP r (mem_filter.mp hr).1)
    le_rfl (by norm_num [T,floorShare,prunedLevel,volSlack]) (by norm_num) (by
      intro r hr
      refine ⟨(mem_filter.mp hr).2.1,?_⟩
      unfold T
      linarith only [(mem_filter.mp hr).2.2,volSlack_pos])
  have he (r) : lowRoom N r = T-5*(logShare N r-floorShare) := by
    unfold lowRoom T
    ring
  have he' : totalRoom = T+5*volSlack := by unfold totalRoom T; ring
  simp_rw [he,he']
  exact hm

abbrev PrimeTriple := Σ _ : ℕ, Σ _ : ℕ, ℕ

def primeTriples (N : ℕ) (P : Finset ℕ) : Finset PrimeTriple :=
  (lowPrimes N P).sigma fun r => (midPrimes N P r).sigma (topPrimes N P r)

def tripleTerm (N : ℕ) (l : ℕ) (s : PrimeTriple) :=
  phiWeight s.1 * (phiWeight s.2.1 * (phiWeight s.2.2 *
    topRoom N s.1 s.2.1 s.2.2 ^ l))

def tripleBound (l : ℕ) :=
  totalRoom^(l+3)/denom (l+2) 5/denom (l+1) 2/denom l 1

theorem VolumeLaw.triple_bound (h : VolumeLaw N) (hP : ∀ p ∈ P, p.Prime ∧ 2 < p) (l : ℕ) :
    (∑ s ∈ primeTriples N P, tripleTerm N l s) ≤ tripleBound l := by
  unfold primeTriples tripleTerm
  rw [sum_sigma]
  simp_rw [sum_sigma,← mul_sum]
  have hw : ∀ p ∈ P, 0 ≤ phiWeight p := fun p hp => (phiWeight_bounds (hP p hp).2).1
  have hi (r : ℕ) (hr : r ∈ lowPrimes N P) :
      (∑ q ∈ midPrimes N P r, phiWeight q *
        ∑ p ∈ topPrimes N P r q, phiWeight p * topRoom N r q p ^ l) ≤
          lowRoom N r ^ (l+2) / denom (l+1) 2 / denom l 1 := by
    apply le_trans _ (div_le_div_of_nonneg_right (h.mid_bound hP hr (l+1))
      (denom_pos l zero_lt_one).le)
    rw [Finset.sum_div]
    refine sum_le_sum fun q hq => ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (h.top_bound hP hr hq l) (hw q (mem_filter.mp hq).1)
  apply le_trans _ (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (h.low_bound hP (l+2)) (denom_pos (l+1) zero_lt_two).le) (denom_pos l zero_lt_one).le)
  rw [Finset.sum_div,Finset.sum_div]
  refine sum_le_sum fun r hr => ?_
  rw [mul_div_assoc,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hi r hr) (hw r (mem_filter.mp hr).1)

end
end UniformCostResearch.RoughShift

/-! 把被截断的素数集合按从小到大排列，并验证每个集合都落在计价区域内。 -/

namespace UniformCostResearch.RoughShift
open Finset Filter WangSieve Wang2 Wang2.Cut Wang2.Sort
open scoped Classical
noncomputable section

def tripleSet (s : PrimeTriple) : Finset ℕ := {s.1, s.2.1, s.2.2}

def triSlack (N : ℕ) (s : PrimeTriple) :=
  topRoom N s.1 s.2.1 s.2.2

def triWeight (s : PrimeTriple) := phiWeight s.1 * (phiWeight s.2.1 * phiWeight s.2.2)

theorem price_bin_share {N k p : ℕ} (hN : 1 < (N:ℝ)) (hu : N ≤ 2^k) (hk : 100000 ≤ k)
    (hp : 0 < p) (hb : thirdTag < bin k p) : floorShare ≤ logShare N p := by
  have h₂ := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have h := JointTenth.Sort.bin_log (show 0 < k by omega) hp
  have hN₂ := Real.log_le_log (zero_lt_one.trans hN)
    (show (N:ℝ) ≤ (2:ℝ)^k by exact_mod_cast hu)
  have ht := mul_le_mul_of_nonneg_right hb.le
    ((Real.log_pos hN).le.trans hN₂)
  rw [Real.log_pow] at h hN₂ ht
  have hk' : (100000:ℝ) ≤ k := by exact_mod_cast hk
  have hp' := mul_le_mul_of_nonneg_right hk' h₂.le
  rw [logShare,le_div_iff₀ (Real.log_pos hN)]
  norm_num [thirdTag] at ht
  unfold floorShare
  linarith only [h,hN₂,ht,hp',h₂]

theorem small_triangle {F : Finset ℕ} {k N : ℕ} (hN : 1 < (N:ℝ))
    (hP : ∀ p ∈ F, p.Prime) (hF : PrunedFirst k ⌊(N:ℝ)^prunedLevel⌋₊ F) :
    (∑ p ∈ F, logShare N p) + 2*logShare N (F.min' hF.nonempty) ≤ prunedLevel := by
  let r := F.min' hF.nonempty
  have hr := min'_mem F hF.nonempty
  have he : F.filter (r ≤ ·) = F := filter_eq_self.mpr (fun p hp => min'_le F p hp)
  have h := hF.legal r hr (by rw [he,hF.card]; decide)
  rw [he] at h
  have hd : (↑(∏ p ∈ F, p) : ℝ) * (r:ℝ)^2 ≤ (N:ℝ)^prunedLevel := by
    refine le_trans ?_ (Nat.floor_le (by positivity))
    exact_mod_cast h.le
  have hj (p) (hp : p ∈ F) : 0 < (p:ℝ) := by exact_mod_cast (hP p hp).pos
  have hr₀ := hj r hr
  rw [Nat.cast_prod] at hd
  have h₀ := prod_pos hj
  have ht := Real.log_le_log (mul_pos h₀ (sq_pos_of_pos hr₀)) hd
  rw [Real.log_mul h₀.ne' (sq_pos_of_pos hr₀).ne',Real.log_pow,Real.log_prod (fun p hp =>
    (hj p hp).ne'),Real.log_rpow (zero_lt_one.trans hN), Nat.cast_ofNat] at ht
  unfold logShare
  rw [← sum_div,← mul_div_assoc,← add_div,div_le_iff₀ (Real.log_pos hN)]
  exact ht

theorem ordered_two {T : Finset ℕ} (hc : T.card = 2) :
    ∃ q p, q < p ∧ T = {q,p} := by
  obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp hc
  rcases lt_or_gt_of_ne hab with h|h
  · exact ⟨a,b,h,rfl⟩
  exact ⟨b,a,h,pair_comm _ _⟩

theorem first_triple {F P : Finset ℕ} {k N : ℕ} (hN : 1 < (N:ℝ))
    (hu : N ≤ 2^k) (hk : 100000 ≤ k)
    (hP : ∀ p ∈ P, p.Prime ∧ 2 < p) (hs : F ⊆ P)
    (hF : PrunedFirst k ⌊(N:ℝ)^prunedLevel⌋₊ F) :
    ∃ s ∈ primeTriples N P, tripleSet s = F ∧ s.1 = F.min' hF.nonempty ∧
      (∏ p ∈ F, 1 / ((p : ℝ)-1)) = triWeight s ∧
      prunedLevel - (∑ p ∈ F, logShare N p) - 2*logShare N (F.min' hF.nonempty) =
        triSlack N s := by
  let r := F.min' hF.nonempty
  have hr : r ∈ F := min'_mem F _
  obtain ⟨q,p,hqp,hT⟩ := ordered_two (T := F.erase r) (by rw [card_erase_of_mem hr,hF.card])
  have hq := mem_erase.mp (show q ∈ F.erase r by simp [hT])
  have hp := mem_erase.mp (show p ∈ F.erase r by simp [hT])
  have he : F = {r,q,p} := by rw [← hT,insert_erase hr]
  have hne : r ∉ ({q,p} : Finset ℕ) := by rw [← hT]; simp
  have hle := min'_le F q hq.2
  have h₀ := price_bin_share hN hu hk (hP r (hs hr)).1.pos (hF.big r hr)
  have h₁ : logShare N r ≤ logShare N q :=
    div_le_div_of_nonneg_right (Real.log_le_log
      (by exact_mod_cast (hP r (hs hr)).1.pos) (by exact_mod_cast hle)) (Real.log_pos hN).le
  have h₂ : logShare N q ≤ logShare N p :=
    div_le_div_of_nonneg_right (Real.log_le_log
      (by exact_mod_cast (hP q (hs hq.2)).1.pos) (by exact_mod_cast hqp.le)) (Real.log_pos hN).le
  have hsum : (∑ v ∈ F, logShare N v) = logShare N r + (logShare N q + logShare N p) := by
    rw [he,sum_insert hne,sum_pair hqp.ne]
  have h₃ := small_triangle hN (fun p hp => (hP p (hs hp)).1) hF
  rw [hsum] at h₃
  change _ + 2*logShare N r ≤ prunedLevel at h₃
  refine ⟨⟨r,q,p⟩,?_,he.symm,rfl,?_,?_⟩
  · exact mem_sigma.mpr ⟨mem_filter.mpr ⟨hs hr,h₀,by dsimp; linarith⟩,mem_sigma.mpr
      ⟨mem_filter.mpr ⟨hs hq.2,h₁,by dsimp; linarith⟩,
      mem_filter.mpr ⟨hs hp.2,h₂,by dsimp; linarith⟩⟩⟩
  · rw [he,prod_insert hne,prod_pair hqp.ne]
    rfl
  · rw [hsum]
    change prunedLevel - _ - 2 * logShare N r = topRoom N r q p
    unfold topRoom
    ring

end
end UniformCostResearch.RoughShift
