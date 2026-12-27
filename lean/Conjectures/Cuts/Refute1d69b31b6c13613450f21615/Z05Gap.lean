import Conjectures.Cuts.Refute1d69b31b6c13613450f21615.Z04Ratio

section PartGap
noncomputable section
namespace Twist
open Finset Many Osc MeasureTheory

variable {K n : ℕ} {g h : Many.Grid K} {u : ℕ → ℂ}

def baseSum (g : Many.Grid K) (u : ℕ → ℂ) := ∑ r ∈ g.right, score K u r
def sampled (g : Many.Grid K) (u : ℕ → ℂ) (s t : ℝ) :=
  ∑ r ∈ g.right, ‖visit K u r s t‖^2 / (r:ℝ)

lemma sampled_ct (g : Many.Grid K) (u : ℕ → ℂ) (s : ℝ) : Continuous (sampled g u s) :=
  continuous_finsetSum _ fun r _ => ((visit_ct ..).norm.pow 2).div_const _

lemma Coupled.gain (hc : Coupled g h n) (hu : Priced u) (he : u 0 = 1) (s : ℝ) :
    g.factor * baseSum g u + 1/1000000 ≤
      ∫ t, h.factor * sampled h u s t ∂unitLaw := by
  have hk : 48 ≤ K := by have := hc.low;have := hc.high;omega
  have hp := prize_lower hc.three (by rw [hc.stop];exact hc.high) hk
  have hh := hc.compare hu
  have hb : (∑ r ∈ h.right, score K u r) + (∑ r ∈ h.right, prize K r) ≤
      ∫ t, sampled h u s t ∂unitLaw := by
    unfold sampled
    rw [← sum_add_distrib,integral_finsetSum]
    · refine sum_le_sum fun r hr => ?_
      rw [score,prize,← add_div,integral_div]
      exact div_le_div_of_nonneg_right (visit_gain (by omega) (Many.axes_mem.mp (h.right_sub hr)).2.1
        he s) (by positivity)
    intro r hr;exact unit_int (((visit_ct ..).norm.pow 2).div_const _)
  rw [integral_const_mul,factor2 hc.two,factor3 hc.three,baseSum]
  linarith
end Twist
end
end PartGap

section PartFactors
noncomputable section
namespace Twist
open Many Osc Complex Finset
open PrimeRows (X coord)
variable {Q K : ℕ}

def pairU (d : Tune) (x s : ℝ) (n : ℕ) :=
  cis (2*Real.pi*((n:ℝ)*x) + d 2 n)*(decay 2:ℂ)^n * cis (-(s*Real.log 2)*n)
def totalU (K : ℕ) (d : Tune) (x s : ℝ) := ∑ i ∈ range (K+1), pairU d x s i

lemma priced (d : Tune) (x s : ℝ) : Priced (pairU d x s) := by
  intro n;simp [pairU,cis_norm,abs_of_nonneg (decay_nn _)]
lemma u_zero {d : Tune} (h : d 2 0=0) (x s : ℝ) : pairU d x s 0=1 := by
  simp [pairU,h,cis_zero]
lemma u_small (K : ℕ) (d : Tune) (x s : ℝ) : ‖totalU K d x s‖ ≤ 4 := by
  have he : totalU K d x s = prefix2 K (pairU d x s) 0 := by simp [totalU,prefix2]
  rw [he]
  exact (prefix_bound ..).trans (shield_cap _ _ (priced d x s))

lemma u_as (d : Tune) (x : X K) (s : ℝ) :
    (Many.note 2 K (lifted x d)).val (s*Real.log 2) = totalU K d (coord x 2) s := by
  rw [totalU,← Fin.sum_univ_eq_sum_range]
  rfl
lemma z_as {d : Tune} (x : X K) (hd : ∀ n, d 3 n = 0) (s : ℝ) (i : Fin (K+1)) :
    (Many.note 3 K (lifted x d)).term (s*Real.log 3) i =
      (orb (s*Real.log 3)*turn (coord x 3))^i.val := by
  simp only [Many.note,Sound.term,lifted,hd,add_zero,orb,mul_pow,← Angles.cis_n]
  rw [show turn (coord x 3) = cis (2*Real.pi*coord x 3) from rfl,← Angles.cis_n]
  rw [show 2*Real.pi*((i.val:ℝ)*coord x 3)=2*Real.pi*coord x 3*i.val by ring]
  ring

lemma z_all {d : Tune} (x : X K) (hd : ∀ n, d 3 n = 0) (s : ℝ) :
    (Many.note 3 K (lifted x d)).val (s*Real.log 3) =
      polyG K (orb (s*Real.log 3)*turn (coord x 3)) := by
  rw [polyG,← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun i _ => z_as x hd s i

lemma base_plain (K : ℕ) (x s : ℝ) : 1/8 ≤ ‖totalU K 0 x s‖ := by
  let z := (decay 2:ℂ)*cis (-(s*Real.log 2))*turn x
  have he (i : ℕ) : pairU 0 x s i = z^i := by
    simp only [pairU,Pi.zero_apply,add_zero,z,show turn x = cis (2*Real.pi*x) from rfl,
      mul_pow,← Angles.cis_n]
    rw [show 2*Real.pi*((i:ℝ)*x)=2*Real.pi*x*i by ring];ring
  simp only [totalU,he]
  exact geo_floor K (z := z) (by
    simp [z,norm_mul,cis_norm,turn_one,abs_of_nonneg (decay_nn _)]
    exact decay_low (by decide))
end Twist
end
end PartFactors

section PartDigits
noncomputable section
namespace Twist
open Many Osc Finset Complex

def pp : Pr 2 := ⟨2,PrimeRows.mem.mpr ⟨Nat.prime_two,le_rfl⟩⟩
def qq : Pr 3 := ⟨2,PrimeRows.mem.mpr ⟨Nat.prime_two,by decide⟩⟩
def rr : Pr 3 := ⟨3,PrimeRows.mem.mpr ⟨Nat.prime_three,le_rfl⟩⟩

lemma pp_all (p : Pr 2) : p=pp := by
  apply Subtype.ext;change p.val=2;have := (prime p).two_le;have := upto p;omega
lemma pq_all (p : Pr 3) : p=qq ∨ p=rr := by
  have he : p.val=2 ∨ p.val=3 := by have := (prime p).two_le;have := upto p;omega
  exact he.imp Subtype.ext Subtype.ext
lemma pair_ne : qq≠rr := by
  intro h;exact (show (2:ℕ)≠3 by decide) (congrArg Subtype.val h)

lemma pp_full : (univ : Finset (Pr 2)) = {pp} := by ext1 i;simp [pp_all i]
lemma pq_full : (univ : Finset (Pr 3)) = {qq,rr} := by
  ext1 i;simp only [mem_univ,mem_insert,mem_singleton,true_iff];exact pq_all i

def proj2 (K : ℕ) : Digit 2 K ≃ Fin (K+1) where
  toFun a := a pp
  invFun i := fun _ => i
  left_inv a := funext fun i => congrArg a (pp_all i).symm
  right_inv i := rfl

def proj3 (K : ℕ) : Digit 3 K ≃ Fin (K+1) × Fin (K+1) where
  toFun a := (a rr,a qq)
  invFun p := fun i => if i=qq then p.2 else p.1
  left_inv a := by
    ext1 i;rcases pq_all i with rfl|rfl <;> simp [Ne.symm pair_ne]
  right_inv i := by simp [Ne.symm pair_ne]

lemma term_digit {K Q : ℕ} (d : Tune) (s : ℝ) (a : Digit Q K) :
    (choir Q K d).term s a = ∏ p : Pr Q, (Many.note p K d).term (s*Real.log p.val) (a p) := by
  simp only [note_term,choir_term,prod_div_distrib,pitch,part_log_sum,part_sqrt_prod,ofReal_prod]
  rw [mul_sum,← sum_sub_distrib]
  simp only [cis,ofReal_sum,sum_mul,Complex.exp_sum,ofReal_pow]
end Twist
end
end PartDigits

section PartPartials
noncomputable section
namespace Twist
open Many Osc Finset Complex
open PrimeRows (X coord)
variable {K Q : ℕ} {d : Tune}

def clipped (Q K r : ℕ) (d : Tune) (s : ℝ) :=
  ∑ a ∈ Many.powers Q K r, (choir Q K d).term s a

lemma clipped_two (r : ℕ) (s : ℝ) (x : X K) (d : Tune) :
    clipped 2 K r (lifted x d) s = prefix2 K (pairU d (coord x 2) s) r := by
  rw [clipped,Many.powers,sum_filter,prefix2,← Fin.sum_univ_eq_sum_range]
  rw [← Equiv.sum_comp (proj2 K) (fun i : Fin (K+1) =>
    if r*2^i.val ≤ K then pairU d (coord x 2) s i else 0)]
  refine sum_congr rfl fun a _ => ?_
  rw [part,pp_full,prod_singleton,term_digit,pp_full,prod_singleton];rfl

lemma clipped_three (r : ℕ) (s : ℝ) (x : X K) (hd : ∀ n, d 3 n = 0) :
    clipped 3 K r (lifted x d) s = prefix3 K (pairU d (coord x 2) s) r
      (orb (s*Real.log 3)*turn (coord x 3)) := by
  let z := orb (s*Real.log 3)*turn (coord x 3)
  let f (p : Fin (K+1) × Fin (K+1)) :=
    (if r*3^p.1.val*2^p.2.val ≤ K then pairU d (coord x 2) s p.2 else 0)*z^p.1.val
  have he : (∑ p, f p) = prefix3 K (pairU d (coord x 2) s) r z := by
    rw [Fintype.sum_prod_type,prefix3,← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun a _ => ?_
    rw [prefix2,← Fin.sum_univ_eq_sum_range,sum_mul]
  rw [clipped,Many.powers,sum_filter,← he,← Equiv.sum_comp (proj3 K)]
  refine sum_congr rfl fun a _ => ?_
  rw [part,pq_full,prod_insert (by simpa using pair_ne : qq ∉ ({rr} : Finset _)),prod_singleton,
    term_digit,pq_full,prod_insert (by simpa using pair_ne : qq ∉ ({rr} : Finset _)),prod_singleton]
  change (if r*(2^(a qq).val*3^(a rr).val) ≤ K then
    pairU d (coord x 2) s (a qq) * (Many.note 3 K (lifted x d)).term (s*Real.log 3) (a rr)
    else 0) = (if r*3^(a rr).val*2^(a qq).val ≤ K then pairU d (coord x 2) s (a qq) else 0) * _
  rw [z_as x hd,mul_comm (2^_),← mul_assoc]
  split <;> simp [z,proj3]
end Twist
end
end PartPartials

section PartOrthogonal
noncomputable section
namespace Twist
open Many Osc Complex Finset MeasureTheory
open PrimeRows (X coord)
variable {K : ℕ} {s : Finset ℕ}

lemma centered_re (a : ℂ) : (∫ t, (a*turn t).re ∂unitLaw) = 0 := by
  have he := flip_int id (g := fun t => (a*turn t).re) (fun t => by
    rw [turn_half,mul_neg,neg_re])
  simp only [id_eq,integral_neg] at he
  exact neg_eq_self.mp he

lemma orth_inj (hs : s ⊆ odds K) (f : ℕ → ℝ → ℝ) (hf : ∀ i, Continuous (f i))
    (hc : ∀ i, (∫ t, f i t ∂unitLaw) = 0) :
    (∫ x : X K, (∑ i ∈ s, f i (coord x i))^2 ∂law K) = ∑ i ∈ s, ∫ t, f i t^2 ∂unitLaw := by
  have hj : Set.InjOn (ix K) (s:Set ℕ) := ix_inj.mono hs
  have he := orth_sq (s.image (ix K)) (fun i => f i.val) (fun i => hf i.val) (fun i _ => hc i.val)
  have hi (i : ℕ) (h : i ∈ s) : (ix K i).val=i := num_eq (odds_mem.mp (hs h)).2.1
  simp only [sum_image hj] at he
  refine Eq.trans ?_ (he.trans (sum_congr rfl fun i h => by rw [hi i h]))
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  congr 1
  exact sum_congr rfl fun i h => by rw [hi i h];rfl

lemma stream_var (g : Many.Grid K) (s : Finset ℕ) (hs : s ⊆ odds K) (f : ℕ → Vec) :
    (∫ x : X K, (Many.stream g s f x).1^2 ∂law K) =
      ∑ i ∈ s, g.mass i*‖(f i).1‖^2/2 := by
  let F := fun i t => (Many.play g f i t).1
  have he := orth_inj hs F (fun i =>
    (show Continuous (Many.play g f i) from duo_ct _ _ _).fst) (fun i => centered_re _)
  simp only [Many.stream_sum,Prod.fst_sum]
  apply he.trans
  refine sum_congr rfl fun i _ => ?_
  have hv := congrArg Prod.fst (Many.play_cov g f i)
  have hh : (covar (f i)).1 = ‖(f i).1‖^2/4 := by
    rw [← act_stats,act,stats_duo,contractions]
  simp only [stats,Prod.smul_fst,smul_eq_mul,hh,integral_div] at hv
  unfold F;linarith
end Twist
end
end PartOrthogonal

section PartFull
noncomputable section
namespace Twist
open Many Osc Complex Finset
open PrimeRows (X coord)
variable {K Q : ℕ} {d : Tune}

lemma choir_two (x : X K) (s : ℝ) (d : Tune) :
    (choir 2 K (lifted x d)).val s = totalU K d (coord x 2) s := by
  rw [choir_prod,pp_full,prod_singleton]
  simpa only [pp,Nat.cast_ofNat] using u_as d x s

lemma choir_three (x : X K) (s : ℝ) (hd : ∀ n, d 3 n = 0) :
    (choir 3 K (lifted x d)).val s = totalU K d (coord x 2) s *
      polyG K (orb (s*Real.log 3)*turn (coord x 3)) := by
  rw [choir_prod,pq_full,prod_insert (by simpa using pair_ne : qq ∉ ({rr} : Finset _)),
    prod_singleton,← u_as d x s,← z_all x hd s]
  norm_num [qq,rr]

def offset (D : Device) (x s : ℝ) := s*Real.log 2 - 2*Real.pi*x + D.A.germ 1

lemma u_jolt (D : Device) (b : Base) (x s : ℝ) (K : ℕ) :
    totalU K (D.swing b) x s = D.amplitude b K (offset D x s) := by
  refine sum_congr rfl fun n _ => ?_
  simp only [pairU,Device.swing,Angles.tune,ite_true,Device.amplitude,Angles.turn,Angles.z,
    ← D.A.germ_eq,offset]
  simp only [mul_right_comm (cis _) ((decay 2:ℂ)^n),← cis_add]
  apply congrArg (fun z => z * (decay 2:ℂ)^n)
  apply congrArg cis
  generalize wob b = a
  ring

lemma swing_two (D : Device) (b : Base) : D.swing b 2 0 = 0 := by
  simp [Device.swing,Angles.tune,Angles.germ,Angles.unit,Angles.tilt]
lemma swing_three (D : Device) (b : Base) : ∀ n, D.swing b 3 n = 0 := by
  simp [Device.swing,Angles.tune]
end Twist
end
end PartFull

section PartBias
noncomputable section
namespace Twist
open Many Osc Complex Finset MeasureTheory
open PrimeRows (X coord)
variable {K : ℕ} {S : Many.Spec K} {b : Base} {j : ℝ}

def energy (S : Many.Spec K) (b : Base) (j : ℝ) :=
  ∫ x, (S.bias b j x)^2 ∂law K

lemma bias_formula (h : b.w (-2280000) ≤ S.amp j) :
    energy S b j = (2/Real.log K) * S.g.factor * ∑ r ∈ S.g.right,
      ‖clipped S.g.Q K r S.d (S.arg j) / S.C j‖^2 / (r:ℝ) := by
  have hs : S.g.right ⊆ odds K := S.g.right_sub.trans (Many.axes_odd S.g.lo)
  unfold energy Many.Spec.bias
  rw [stream_var S.g _ hs,mul_sum]
  refine sum_congr rfl fun r _ => ?_
  have ht : ‖S.upperTag j r‖ = ‖clipped S.g.Q K r S.d (S.arg j)‖ := by
    rw [Many.Spec.upperTag,norm_mul,S.spin_norm,one_mul];rfl
  have he : S.den b j = S.amp j := max_eq_right h
  simp only [Many.Spec.peg,he,norm_mul,norm_inv,norm_real,Real.norm_eq_abs,abs_norm,ht,norm_ofNat,norm_div,
    Many.Grid.mass,Many.Spec.amp]
  simp only [div_eq_mul_inv,mul_inv];ring

lemma bias_two (hq : S.g.Q = 2) (x : X K)
    (h : b.w (-2280000) ≤ (S.rehold x).amp j) :
    energy (S.rehold x) b j =
      2 / (Real.log K * ‖totalU K S.d (coord x 2) (S.arg j)‖^2) *
        (S.g.factor * baseSum S.g (pairU S.d (coord x 2) (S.arg j))) := by
  have he : (S.rehold x).C j = totalU K S.d (coord x 2) (S.arg j) := by
    change (choir S.g.Q K (lifted x S.d)).val (S.arg j) = _
    rw [hq,choir_two]
  rw [bias_formula h,he]
  simp only [Many.Spec.rehold,Many.Spec.arg,hq,clipped_two,baseSum,score,norm_div]
  rw [mul_sum,mul_sum, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

lemma bias_three (hq : S.g.Q = 3) (hd : ∀ n, S.d 3 n = 0) (x : X K)
    (h : b.w (-2280000) ≤ (S.rehold x).amp j) :
    energy (S.rehold x) b j =
      2 / (Real.log K * ‖totalU K S.d (coord x 2) (S.arg j)‖^2) *
        (S.g.factor * sampled S.g (pairU S.d (coord x 2) (S.arg j))
          (S.arg j*Real.log 3) (coord x 3)) := by
  have he : (S.rehold x).C j = totalU K S.d (coord x 2) (S.arg j) *
      polyG K (orb (S.arg j*Real.log 3)*turn (coord x 3)) := by
    change (choir S.g.Q K (lifted x S.d)).val (S.arg j) = _
    rw [hq,choir_three x _ hd]
  rw [bias_formula h,he]
  simp only [Many.Spec.rehold,Many.Spec.arg,hq,clipped_three _ _ _ hd,
    sampled,visit,quotient,norm_div,norm_mul]
  rw [mul_sum,mul_sum,mul_sum]
  exact sum_congr rfl fun _ _ => by ring
end Twist
end
end PartBias
