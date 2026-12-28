import Conjectures.TriangleLogSaving.Rv01.Scale
import Conjectures.TriangleLogSaving.Rv01.SieveDefs

/-! Weighted row comparison. The estimates for the middle rows are
formulated in terms of their empirical measure. This allows the number
of small primes, as well as the weight at one prime, to vary. The
covariance computations follow Am15.Z03Edges. -/
noncomputable section
namespace TriangleRv01.Rising
open Osc hiding axes axes_mem
open Finset
open Many (axes axes_mem axes_odd axes_base)

structure Grid (K : ℕ) where
  Q : ℕ
  lo : 2 ≤ Q
  log : 1 ≤ Real.log K
  rise : ℕ → ℝ
  rise_nn : ∀ r, 0 ≤ rise r
  rise_one : rise 1 = 1
  scale : ℝ
  scale_pos : 0 < scale
  scale_min : 1 ≤ 2 * scale ^ 2
  gain : ℝ
  gain_ge : 1 ≤ gain
  fieldRate : ℝ
  rate_ge : 1 ≤ fieldRate
  budget : ℝ
  budget_pos : 0 < budget
  flaw : ℝ
  flaw_nn : 0 ≤ flaw
  debt : ℝ
  debt_large : 4 ≤ debt
  stop : ℕ
  stop_le : stop ≤ K
  stop_gt : 1 < stop
  body : Finset ℕ
  left : Finset ℕ
  right : Finset ℕ
  body_sub : body ⊆ axes Q K
  left_sub : left ⊆ axes Q K
  right_sub : right ⊆ axes Q K
  body_lt : ∀ r ∈ body, r < stop
  left_lt : ∀ r ∈ left, r < stop
  right_iff : ∀ r, r ∈ right ↔ r ∈ axes Q K ∧ stop ≤ r
  split : (left ∪ right) ∪ body = axes Q K
  sep : Disjoint (left ∪ right) body
  left_cost : ∑ r ∈ left, (rise r)^2 ≤ debt
  right_cost : ∑ r ∈ right, (rise r)^2 ≤ debt
  total_cost : ∑ r ∈ axes Q K, (rise r)^2 ≤ 2 * Real.log K
  total_mass : ∑ r ∈ body, (scale * (Real.sqrt (Real.log K))⁻¹ * rise r)^2 ≤ 2
  integral : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {B : ℝ} {f : ℝ → E}, Tame (Real.log K) B f →
    ‖(∑ r ∈ body, (scale * (Real.sqrt (Real.log K))⁻¹ * rise r)^2 • f (freq (Real.log K) r)) -
      bandMean f‖ ≤ debt / Real.log K * B

namespace Grid
variable {K r : ℕ} (g : Grid K)

include g in
lemma logpos : 0 < Real.log K := zero_lt_one.trans_le g.log

lemma gain_pos : 0 < g.gain := zero_lt_one.trans_le g.gain_ge

def mass (r : ℕ) := (g.scale * (Real.sqrt (Real.log K))⁻¹ * g.rise r)^2
lemma mass_nn (r : ℕ) : 0 ≤ g.mass r := sq_nonneg _
lemma mass_sum : ∑ r ∈ g.body, g.mass r ≤ 2 := g.total_mass

lemma split_sum {M : Type} [AddCommMonoid M] (f : ℕ → M) :
    (∑ r ∈ axes g.Q K, f r) =
    (∑ r ∈ g.left, f r)+(∑ r ∈ g.right, f r)+(∑ r ∈ g.body, f r) := by
  have hd : Disjoint g.left g.right :=
    disjoint_left.mpr fun r hl hr => not_le_of_gt (g.left_lt r hl) ((g.right_iff _).mp hr).2
  rw [← sum_union hd, ← sum_union g.sep, g.split]

lemma left_out (hr : r ∈ g.left) : r ∉ g.body :=
  disjoint_left.mp g.sep (mem_union.mpr (Or.inl hr))

lemma right_out (hr : r ∈ g.right) : r ∉ g.body :=
  disjoint_left.mp g.sep (mem_union.mpr (Or.inr hr))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
def comb (f : ℕ → E) := ∑ r ∈ g.body, g.mass r • f r
lemma quadrature [CompleteSpace E] {B : ℝ} {f : ℝ → E}
    (hf : Tame (Real.log K) B f) :
    ‖g.comb (fun r => f (freq (Real.log K) r)) - bandMean f‖ ≤ g.debt/Real.log K*B :=
  g.integral hf

include g in
lemma freq_mem (hr : 1 ≤ r) (hu : r ≤ K) : freq (Real.log K) r ∈ interval := by
  have hk := g.logpos
  have hn : (1:ℝ) ≤ r := by exact_mod_cast hr
  have ha := Real.log_le_log (by linarith : (0:ℝ) < r) (Nat.cast_le.mpr hu)
  exact ⟨sub_nonneg.mpr ((div_le_iff₀ hk).mpr (by simpa)),
    sub_le_self _ (div_nonneg (Real.log_nonneg hn) hk.le)⟩
end Grid
end TriangleRv01.Rising
end

section PartHarm
noncomputable section
namespace TriangleRv01.Rising.Grid
open Osc (freq Tame bandMean interval modulate)
open Finset
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : ℕ} (g : Grid K)

def bandSum (f : ℝ → E) := g.comb (fun r => f (freq (Real.log K) r))

lemma comb_add (f h : ℕ → E) : g.comb (f+h) = g.comb f + g.comb h := by
  simp [comb,smul_add,sum_add_distrib]
lemma comb_sub (f h : ℕ → E) : g.comb (f-h) = g.comb f - g.comb h := by
  simp [comb,smul_sub,sum_sub_distrib]
lemma comb_le {f : ℕ → E} {B : ℝ} (hb : 0 ≤ B) (hf : ∀ r ∈ g.body, ‖f r‖ ≤ B) :
    ‖g.comb f‖ ≤ 2*B := by
  refine (norm_sum_le _ _).trans (le_trans (b := ∑ r ∈ g.body, g.mass r * B) ?_ ?_)
  · refine sum_le_sum (fun r hr => ?_)
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (g.mass_nn _)]
    exact mul_le_mul_of_nonneg_left (hf _ hr) (g.mass_nn _)
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right g.mass_sum hb

lemma combine {f : ℕ → E} {h : ℝ → E} {B : ℝ} (hb : 0 ≤ B)
    (hf : ∀ r ∈ g.body, ‖f r - h (freq (Real.log K) r)‖ ≤ B) :
    ‖g.comb f - bandSum g h‖ ≤ 2*B := by
  change ‖g.comb f - g.comb (fun r => h (freq (Real.log K) r))‖ ≤ _
  rw [← g.comb_sub]
  exact g.comb_le hb hf

lemma body_freq {r : ℕ} (hr : r ∈ g.body) : freq (Real.log K) r ∈ interval :=
  g.freq_mem (Many.axes_mem.mp (g.body_sub hr)).1.le (Many.axes_mem.mp (g.body_sub hr)).2.1

lemma transfer [CompleteSpace E] {f : ℕ → E} {h : ℝ → E} {B D : ℝ}
    (hh : Tame 1 B h) (hd : 0 ≤ D)
    (hf : ∀ r ∈ g.body, ‖f r - h (freq (Real.log K) r)‖ ≤ D) :
    ‖g.comb f - bandMean h‖ ≤ 2*D+g.debt/Real.log K*B := by
  apply (norm_sub_le_norm_sub_add_norm_sub _ (bandSum g h) _).trans
  apply add_le_add (g.combine hd hf)
  exact g.quadrature ⟨hh.nn,hh.ct,hh.val,fun t ht v hv =>
    (hh.lip _ ht _ hv).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right g.log hh.nn) (abs_nonneg _))⟩

lemma far {U : Type} [NormedAddCommGroup U] [NormedSpace ℂ U] [CompleteSpace U]
    {f : ℝ → U} {B d : ℝ} (hf : Tame 1 B f) (hd : 4 ≤ |d|) (hu : |d| ≤ 40*Real.log K) :
    ‖g.bandSum (modulate d f)‖ ≤ g.debt/Real.log K * (41*B) + 8*B/|d| := by
  apply (norm_le_norm_sub_add _ (bandMean (modulate d f))).trans
  apply add_le_add (g.quadrature (hf.mod g.log hu))
  rw [bandMean,norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans (hf.cancel hd)
end TriangleRv01.Rising.Grid
end
end PartHarm

section PartProxy
noncomputable section
namespace TriangleRv01.Rising
open Osc (Tame Vec freq Cov covar ideal twistAt twist_norm gram_rot covar_diff)
open Finset Complex
open scoped ComplexConjugate

def actualCov {K : ℕ} (g : Grid K) (f : ℕ → Vec) := g.comb (fun r => covar (f r))

structure Proxy {K : ℕ} (g : Grid K) (η : ℕ → ℂ) (j : ℝ) (f : ℕ → Vec)
    (F : ℝ → Vec) (B D : ℝ) : Prop where
  tune : Tame 1 B F
  cost : D ≤ B
  nn : 0 ≤ D
  shade : ∀ r ∈ g.body, ‖η r‖ = 1
  anchor : ∃ e : ℂ, ‖e‖ = 1 ∧ ∀ r ∈ g.body, let v := freq (Real.log K) r
                          ‖f r - twistAt η j e r v • F v‖ ≤ D

variable {K r : ℕ} {g : Grid K} {η : ℕ → ℂ} {j k B D : ℝ}
    {f h : ℕ → Vec} {F H : ℝ → Vec} {e a : ℂ}

lemma Proxy.form (hp : Proxy g η j f F B D) (hr : r ∈ g.body) (he : ‖e‖ = 1) :
    let v := freq (Real.log K) r
    ‖twistAt η j e r v • F v‖ ≤ B := by
  dsimp only
  rw [norm_smul,twist_norm (hp.shade _ hr) he,one_mul]
  exact hp.tune.val _ (g.body_freq hr)

lemma Proxy.bound (hp : Proxy g η j f F B D) (hr : r ∈ g.body) : ‖f r‖ ≤ 2*B := by
  obtain ⟨e,he,ht⟩ := hp.anchor
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add ((ht _ hr).trans hp.cost)
    (hp.form hr he)).trans_eq (two_mul _).symm)

lemma Proxy.near (hp : Proxy g η j f F B D) :
    ‖actualCov g f-ideal F‖ ≤ 2*(4*(2*B)*D)+g.debt/Real.log K*(4*(B*B)) := by
  have hb := hp.tune.nn;have hd := hp.nn
  refine g.transfer hp.tune.covar (by positivity) (fun r hr => ?_)
  obtain ⟨e,he,ht⟩ := hp.anchor
  have hh := covar_diff (hp.bound hr) ((hp.form hr he).trans (by linarith : B ≤ 2*B)) (ht r hr)
  rw [covar,covar,gram_rot (twist_norm (hp.shade _ hr) he _ _)] at hh
  exact hh
end TriangleRv01.Rising
end
end PartProxy

section PartCross
noncomputable section
namespace TriangleRv01.Rising
open Osc (Vec Mat gram farRate gram_comp gram_pad twist_rot realGram realGram_add covar gram_add add_gram realGram_le)
open Finset Complex
open scoped ComplexConjugate

variable {K : ℕ} {g : Grid K} {η : ℕ → ℂ} {j k B D : ℝ}
    {f h : ℕ → Vec} {F H : ℝ → Vec} {e : ℂ}

lemma Proxy.cross (hp : Proxy g η j f F B D) (hq : Proxy g η k h H B D)
    (hl : 4 ≤ |k-j|) (hu : |k-j| ≤ 40*Real.log K) :
    ‖g.comb (fun r => gram (f r) (h r))‖ ≤ farRate B D (k-j) (g.debt/Real.log K) := by
  obtain ⟨e,he,hf⟩ := hp.anchor
  obtain ⟨a,ha,hh⟩ := hq.anchor
  have hc : ‖conj e*a‖ = 1 := by simp [ha,he]
  have hs := g.far ((hq.tune.gram hp.tune).unit hc) hl hu
  have hb := hp.tune.nn;have hd := hp.nn
  apply (norm_le_norm_sub_add _ _).trans
  refine add_le_add (g.combine (by positivity) ?_) hs
  intro r hr
  have ht := gram_comp (hq.bound hr) (hp.form hr he) (hh _ hr) (hf _ hr)
  rw [gram_pad,twist_rot (hp.shade r hr),mul_comm (conj e*a),mul_smul] at ht
  exact ht

lemma real_comb (g : Grid K) (m : ℕ → Mat) :
    g.comb (fun r => realGram (m r)) = realGram (g.comb m) := by
  unfold Grid.comb
  induction g.body using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty];rfl
  | insert r s hr ih =>
    rw [sum_insert hr,sum_insert hr,realGram_add,ih]
    congr 1
    exact Prod.ext (map_smul Complex.reCLM (g.mass r) (m r).1).symm rfl

lemma Proxy.far (hp : Proxy g η j f F B D) (hq : Proxy g η k h H B D)
    (hl : 4 ≤ |k-j|) (hu : |k-j| ≤ 40*Real.log K) :
    ‖actualCov g (f+h)-(actualCov g f+actualCov g h)‖ ≤
      2*farRate B D (k-j) (g.debt/Real.log K) := by
  have ha := hp.cross hq hl hu
  rw [abs_sub_comm] at hl hu
  have hb := hq.cross hp hl hu
  rw [farRate,abs_sub_comm] at hb
  have hh : (fun r => covar ((f+h) r)) - ((fun r => covar (f r))+(fun r => covar (h r))) =
        (fun r => realGram (gram (f r) (h r)))+(fun r => realGram (gram (h r) (f r))) := by
    ext1 r
    simp only [Pi.sub_apply,Pi.add_apply,covar,gram_add,add_gram,realGram_add];abel
  rw [actualCov,actualCov,actualCov,← g.comb_add,← g.comb_sub,hh,g.comb_add,real_comb,real_comb,two_mul]
  exact (norm_add_le _ _).trans (add_le_add ((realGram_le _).trans ha) ((realGram_le _).trans hb))
end TriangleRv01.Rising
end
end PartCross
