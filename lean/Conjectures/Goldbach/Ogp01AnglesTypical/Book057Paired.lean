import Conjectures.Goldbach.Ogp01AnglesTypical.Book033Rise
import Conjectures.Goldbach.Ogp01AnglesTypical.Book056Critical
-- SPDX-License-Identifier: Apache-2.0

namespace Ogp01AnglesTypicalProof

-- Paired.Limit
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Paired
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex
open Voronoi hiding layer
open Weyl
open GLPrime.Smooth GLPrime.Smooth.Smoothed
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {K B v h r' a' d' e' F₀ b' c' g l : ℕ} {neg : Bool} {W : Joint} {F : Face}
variable {f g : ℝ → ℂ} {U V : Field2} {x r : ℝ}
lemma decrease : rate-1 < 0 := by norm_num [rate]
lemma estimate (hf : ∀ t : ℝ, ‖f t‖ ≤ r * Real.exp ((rate-1)*t)) (x : ℝ) (n : ℕ) :
    ‖f (n+x)‖ ≤ r * Real.exp ((rate-1)*x) * Real.exp (rate-1)^n := by
  rw [← Real.exp_nat_mul,mul_assoc,← Real.exp_add,show (rate-1)*x+(n:ℝ)*(rate-1)=
    (rate-1)*(n+x) by ring]
  exact hf _
lemma fast_sum (h : fast f) (x : ℝ) : Summable (fun n : ℕ => f (n+x)) := by
  obtain ⟨C,_,h⟩ := h
  exact ((summable_geometric_of_lt_one (Real.exp_pos _).le (Weyl.exp_lt decrease)).mul_left
    _).of_norm_bounded (estimate h x)
theorem lim_step (h : fast (Weyl.step f)) (x : ℝ) :
    Tendsto (fun n : ℕ => f (n+x)) atTop (𝓝 (limitAt f x)) := by
  have he := (fast_sum h x).hasSum.tendsto_sum_nat
  have h₁ (N : ℕ) : (∑ n ∈ range N, Weyl.step f (n+x)) = f (N+x)-f x := by
    simpa only [Weyl.step,Nat.cast_add,Nat.cast_one,Nat.cast_zero,zero_add,add_right_comm _ 1 x]
      using sum_range_sub (fun n : ℕ => f (n+x)) N
  have h₂ := (tendsto_const_nhds (x:=f x)).add he
  have aux (a b : ℂ) : a + (b-a) = b := by abel
  simpa only [h₁,aux,limitAt] using h₂
theorem common_limit (h : fast (Weyl.step f)) (hf : ∀ w, fast (fun t => f (t+w)-f t)) (x : ℝ) :
    limitAt f x = limitAt f 0 := by
  have h₁ := lim_step h x
  have h₂ := lim_step h 0
  simp only [add_zero] at h₂
  exact sub_eq_zero.mp (tendsto_nhds_unique (h₁.sub h₂) (by simpa using (fast_sum (hf x) 0).tendsto_atTop_zero))
theorem flat (h : fast (Weyl.step f)) (hf : ∀ w, fast (fun t => f (t+w)-f t)) :
    fast (fun x => f x - limitAt f 0) := by
  obtain ⟨C,hC,hb⟩ := id h
  have hr := Weyl.exp_lt decrease
  have hg := hasSum_geometric_of_lt_one (Real.exp_pos _).le hr
  have he : 0 < 1 - Real.exp (rate-1) := sub_pos.mpr hr
  refine ⟨C*(1-Real.exp (rate-1))⁻¹,by positivity,fun x => ?_⟩
  dsimp only
  rw [← common_limit h hf x,limitAt,show ∀ a b : ℂ, a - (a+b) = -b by intros;abel,norm_neg,mul_right_comm]
  exact tsum_of_norm_bounded (hg.mul_left _) (estimate hb x)
theorem centered (h : ∀ w, slow (shiftErr f w)) :
    ∃ a, slow (fun x => f x - E x * a) := by
  have hg := rescaled h
  obtain ⟨C,hC,hb⟩ := flat (hg 1) hg
  refine ⟨limitAt (rescale f) 0,C,hC,fun x => ?_⟩
  have he : E x*E (-x) = 1 := by rw [← E_add,add_neg_cancel,E_zero]
  have h' := mul_le_mul_of_nonneg_left (hb x) (norm_nonneg (E x))
  rw [← norm_mul,mul_sub,rescale,← mul_assoc,he,one_mul,E_norm] at h'
  apply h'.trans_eq
  rw [mul_left_comm,← Real.exp_add]
  ring_nf
end GLPrime.Eisen.Higher.Paired
end
end

-- Paired.Diagonal
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Paired
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex
open Voronoi hiding layer
open Weyl
open GLPrime.Smooth GLPrime.Smooth.Smoothed
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {K B v h r' a' d' e' F₀ b' c' g l : ℕ} {neg : Bool} {W : Joint} {F : Face}
open Quartic.Select (sum_shared mu sum_mobius)
variable {x t θ η C : ℝ} {g : Face}
def diagonal (neg : Bool) (W : Joint) (x t : ℝ) :=
  ∑' p, bundle neg (diag neg W x (t-Real.log level)) p
def remainder (neg : Bool) (W : Joint) (x t : ℝ) :=
  ∑' p, bundle neg (off neg W x (t-Real.log level)) p
theorem break_up (h : Valid neg W) (x t : ℝ) :
    moment neg W x t = diagonal neg W x t + remainder neg W x t := by
  unfold moment diagonal remainder
  rw [← (bundled (diag_sum (h x _)) neg).tsum_add (bundled (off_sum (h x _)) neg)]
  exact tsum_congr fun p => by simp only [bundle,entry_split,mul_add]
lemma no_diag (W : Joint) (x t : ℝ) : diagonal true W x t = 0 := by
  apply Weyl.tsum_eq_zero
  rintro ⟨b,c,d,j,m,n⟩
  simp only [bundle,Weyl.diag,gap,ite_true]
  split
  next h => rw [amp_zero (Or.inl (by omega)),zero_mul,mul_zero]
  simp
def included : Ray → Prop
  | (b,c,d,_) => c.Coprime base ∧ (b*d).Coprime base
def onlyRays (f : Ray → ℂ) := fun p => if included p then f p else 0
theorem only_sum {f : Ray → ℂ} (h : Summable f) : Summable (onlyRays f) :=
  (h.indicator {p | included p}).congr fun p => by simp [Set.indicator,onlyRays]
def sample (W : Joint) (x t : ℝ) :=
  ∑' p, onlyRays (sampleLine W x t) p
def principal (g : Face) (x : ℝ) := ∑' p, onlyRays (lead g x) p
lemma integration (h : Profile W g θ η C) (hw : Valid false W) :
    Approx θ η (sample W) (principal g) := by
  refine ⟨C * damped θ,mul_nonneg h.hc (damped_nn _),fun x t => ?_⟩
  have hs := only_sum (diagonal_sum (hw x t)).summable
  have hl := only_sum (h.leading_sum hw x)
  rw [sample,principal,← (hs.hasSum.sub (hl.hasSum.mul_left (Real.exp t:ℂ))).tsum_eq,
    mul_right_comm]
  refine tsum_of_norm_bounded ((damp_sum h.hθ).hasSum.mul_left _) (fun p => ?_)
  unfold onlyRays
  by_cases hp : included p
  · simp only [hp,ite_true]
    exact h.price x t p
  have hh := h.hc
  simp only [hp,ite_false,mul_zero,sub_zero,norm_zero]
  exact mul_nonneg (by positivity) (damp_nn _ _)
end GLPrime.Eisen.Higher.Paired
end
end

-- Paired.Average
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Paired
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex
open Voronoi hiding layer
open Weyl
open GLPrime.Smooth GLPrime.Smooth.Smoothed
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {K B v h r' a' d' e' F₀ b' c' g l : ℕ} {neg : Bool} {W : Joint} {F : Face}
open Quartic.Select (sum_shared mu sum_mobius)
variable {x t θ η C : ℝ} {g : Face}
def vol := ((units level).card:ℂ)
theorem mark_image (p : Ray) (j : ℕ) :
    mark false (embed (p,j)) =
      vol * ((if base.Coprime j then (1:ℂ) else 0) * (if included p then 1 else 0)) := by
  obtain ⟨b,c,d,m⟩ := p
  simp only [mark,valid,Weyl.key,badge,embed,tail,ram_diag,vol,included,← mul_assoc b d j,
    Nat.coprime_mul_iff_left,show base.Coprime j ↔ j.Coprime base from Nat.coprime_comm]
  split_ifs <;> simp_all <;> tauto
lemma dilation (he : e ≠ 0) (W : Joint) (x t : ℝ) (p : Ray) (j : ℕ) :
    Weyl.diag false W x t (embed (p,e*j)) =
    Weyl.diag false W x (t-Real.log e) (embed (p,j)) := by
  by_cases hj : j=0
  · simp [hj,sample_entry,readings]
  rw [sample_entry,sample_entry,readings,readings,ite_eq_left (mul_ne_zero he hj),
    ite_eq_left hj,Nat.cast_mul,Real.log_mul (Nat.cast_ne_zero.mpr he) (Nat.cast_ne_zero.mpr hj)]
  ring_nf
def along (e : ℕ) (W : Joint) (x t : ℝ) (p : Ray) (j : ℕ) :=
  if e ∣ j then Weyl.diag false W x t (embed (p,j)) else 0
lemma along_sum (he : e ≠ 0) (hw : Valid false W) (x t : ℝ) (p : Ray) :
    HasSum (along e W x t p) (sampleLine W x (t-Real.log e) p) := by
  have hu : Function.Injective (fun j : ℕ => e*j) :=
    fun _ _ h => Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero he) h
  apply (hu.hasSum_iff (f:=along e W x t p) (fun j hj => ite_eq_right
    (show ¬ e ∣ j from fun ⟨a,ha⟩ => hj ⟨a,ha.symm⟩))).mp
  have hz := ((diag_sum (hw x (t-Real.log e))).comp_injective embed_inj).prod_factor p
  have hi : along e W x t p ∘ (fun j => e*j) = fun j => Weyl.diag false W x (t-Real.log e) (embed (p,j)) := by
    funext j
    rw [Function.comp_apply,along,ite_eq_left (dvd_mul_right e _),dilation he]
  rw [hi]
  simpa only [Function.comp_apply,
    sample_entry,sampleLine,tsum_mul_left] using hz.hasSum
lemma averaged (hw : Valid false W) (x t : ℝ) (p : Ray) :
    HasSum (fun j => bundle false (Weyl.diag false W x t) (embed (p,j)))
      (∑ e ∈ base.divisors, (vol*mu e) * onlyRays (sampleLine W x (t-Real.log e)) p) := by
  by_cases hp : included p
  · simp only [onlyRays,hp,ite_true]
    refine (hasSum_sum (s:=base.divisors) fun e he =>
      (along_sum (Nat.pos_of_mem_divisors he).ne' hw x t p).mul_left (vol*mu e)).congr_fun ?_
    intro j
    simp only [bundle,mark_image,hp,ite_true,mul_one,← sum_shared base_pos j,sum_mul,mul_sum]
    refine sum_congr rfl fun e _ => ?_
    by_cases he : e ∣ j <;> simp [along,he]
  simp [bundle,mark_image,onlyRays,hp,hasSum_zero]
theorem exact_d (hw : Valid false W) (x t : ℝ) :
    diagonal false W x t =
      ∑ e ∈ base.divisors, (vol*mu e) * sample W x (t-Real.log level-Real.log e) := by
  let u := t-Real.log level
  have hg := bundled (diag_sum (hw x u)) false
  have he : HasSum (bundle false (Weyl.diag false W x u) ∘ embed) (diagonal false W x t) := by
    refine (embed_inj.hasSum_iff ?_).mpr hg.hasSum
    rintro ⟨b,c,d,j,m,n⟩ hn
    have hm : m ≠ n := by
      rintro rfl
      exact hn ⟨((b,c,d,m),j),rfl⟩
    simp [bundle,Weyl.diag,gap_zero,hm]
  have hr := he.prod_fiberwise (averaged hw x u)
  exact hr.unique (hasSum_sum (s:=base.divisors) fun e _ =>
    (only_sum (diagonal_sum (hw x (u-Real.log e))).summable).hasSum.mul_left (vol*mu e))
end GLPrime.Eisen.Higher.Paired
end
end

-- Paired.Constant
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Paired
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex
open Voronoi hiding layer
open Weyl
open GLPrime.Smooth GLPrime.Smooth.Smoothed
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {K B v h r' a' d' e' F₀ b' c' g l : ℕ} {neg : Bool} {W : Joint} {F : Face}
open Quartic.Select (sum_shared mu sum_mobius)
variable {x t θ η C : ℝ} {g : Face}
lemma finite {ι : Type} (s : Finset ι) (V : ι → Field2) (f : ι → ℝ → ℂ)
    (h : ∀ i ∈ s, Approx θ η (V i) (f i)) :
    Approx θ η (fun x t => ∑ i ∈ s, V i x t) (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using (Approx.zero (θ:=θ) (η:=η))
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih (fun i hi => h i (mem_insert_of_mem hi)))
lemma by_shift {V : Field2} {f : ℝ → ℂ} (h : Approx θ η V f) (u : ℂ) (b c : ℝ) :
    Approx θ η (fun x t => u * V x (t-b-c)) (fun x => u * E (-b-c) * f x) := by
  obtain ⟨A,hA,h⟩ := h
  refine ⟨‖u‖*A*Real.exp (η*(-b-c)),by positivity,fun x t => ?_⟩
  change ‖u * V x _ - E t * _‖ ≤ _
  rw [show E t * (u * E (-b-c) * f x) = u * (E (t-b-c) * f x) by
    rw [show t-b-c = t+(-b-c) by ring,E_add]; ring,← mul_sub,norm_mul]
  refine (mul_le_mul_of_nonneg_left (h x (t-b-c)) (norm_nonneg u)).trans_eq ?_
  rw [← mul_assoc,mul_assoc (‖u‖*A),← Real.exp_add]
  ring_nf
def constant := vol / (level:ℂ) * ((base.totient:ℂ) / base)
theorem constant_ne : constant ≠ 0 := by
  have hu : (units level).card = level.totient := by
    rw [Nat.totient_eq_card_coprime,units]
    congr 1
    exact filter_congr fun _ _ => Nat.coprime_comm
  unfold constant vol
  rw [hu]
  have hl := Nat.totient_pos.mpr (NeZero.pos level)
  have hb := Nat.totient_pos.mpr base_pos
  exact mul_ne_zero (div_ne_zero (Nat.cast_ne_zero.mpr hl.ne') (Nat.cast_ne_zero.mpr (NeZero.ne _)))
    (div_ne_zero (Nat.cast_ne_zero.mpr hb.ne') (Nat.cast_ne_zero.mpr (NeZero.ne _)))
lemma exp_nat (he : e ≠ 0) : E (-Real.log e) = (e:ℂ)⁻¹ := by
  rw [E,Real.exp_neg,Real.exp_log (by positivity),ofReal_inv,ofReal_natCast]
theorem diagonal_main (h : Profile W g θ η C) (hw : Valid false W) :
    Approx θ η (diagonal false W) (fun x => constant * principal g x) := by
  have he := finite base.divisors
    (fun e x t => (vol*mu e)*sample W x (t-Real.log level-Real.log e))
    (fun e x => vol*mu e*E (-Real.log level-Real.log e)*principal g x)
    (fun e _ => by_shift (integration h hw) _ _ _)
  have hz : ∀ x, constant * principal g x =
      ∑ e ∈ base.divisors, vol*mu e*E (-Real.log level-Real.log e)*principal g x := by
    intro x
    rw [constant,← sum_mobius,mul_sum,sum_mul]
    refine sum_congr rfl fun e he => ?_
    rw [sub_eq_add_neg,E_add,exp_nat (NeZero.ne level),exp_nat (Nat.pos_of_mem_divisors he).ne']
    ring
  simpa only [← exact_d hw,← hz] using he
theorem diagonal_has (n : Bool) (hw : Valid n W) (hp : ∃ g C, Profile W g θ η C) :
    HasMain θ η (diagonal n W) := by
  cases n
  · obtain ⟨g,C,hg⟩ := hp
    exact ⟨_,diagonal_main hg hw⟩
  exact ⟨fun _ => 0,by simp only [show diagonal true W = fun _ _ => 0 from funext
    (fun x => funext (no_diag W x))];exact Approx.zero⟩
end GLPrime.Eisen.Higher.Paired
end
end

-- Paired.Transfer
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Paired
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex
open Voronoi hiding layer
open Weyl
open GLPrime.Smooth GLPrime.Smooth.Smoothed
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {K B v h r' a' d' e' F₀ b' c' g l : ℕ} {neg : Bool} {W : Joint} {F : Face}
theorem slow.offset {f : ℝ → ℂ} (h : slow f) (a : ℝ) :
    ErrorAt (1/60) (fun x => f (1/3*x+a)) := by
  obtain ⟨A,hA,h⟩ := h
  refine ⟨A*Real.exp (rate*a),by positivity,fun x hx => ?_⟩
  apply (h _).trans
  rw [mul_assoc,← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hA
  unfold rate
  linarith
variable {F G U V : Field2} {f g : ℝ → ℂ}
theorem transfer (h : Circuit F G U V) (hf : Approx loss loss F f)
    (hg : Approx loss loss G g) (hu : changes U)
    (hv : changes V) (w : ℝ) :
    ∃ c : ℂ, ErrorAt price (fun x => f (x+w) - g x - E (-(x/3))*c) := by
  have h₀ := hg.first_line w 0
  simp only [add_zero] at h₀
  obtain ⟨u,hu⟩ := centered (hu w)
  obtain ⟨v,hv⟩ := centered (hv (-w))
  have hd : ErrorAt (1/60) (fun x => V x (mid x w) - E (down x w)*v) := by
    have hh := hv.offset (-(w/3))
    convert hh using 1
    funext x
    rw [down,center,mid]
    ring_nf
  have hp : ErrorAt (1/60) (fun x => U (x+w) (mid x w) - E (up x w)*u) := by
    have hh := hu.offset (2*w/3)
    convert hh using 1
    funext x
    rw [up,center,mid]
    ring_nf
  have h₁ := hd.sub hp
  have he := (h₁.sub ((hf.first_line w w).sub h₀)).scale (-(2/3)) (-(w/3))
  rw [show (1/60:ℝ) + -(2/3) = price by norm_num [price]] at he
  refine ⟨E (-(2*w/3))*v - E (w/3)*u, ?_⟩
  refine Eq.mp (congrArg (ErrorAt price) ?_) he
  funext x
  let l : ℝ := -(2/3)*x + -(w/3)
  have hm : E l * E (mid x w) = 1 := by
    rw [← E_add,show l+mid x w = 0 by unfold l mid;ring,E_zero]
  have hd : E l * E (down x w) = E (-(x/3))*E (-(2*w/3)) := by
    rw [← E_add,← E_add]
    unfold l down
    ring_nf
  have ha : E l * E (up x w) = E (-(x/3))*E (w/3) := by
    rw [← E_add,← E_add]
    unfold l up
    ring_nf
  unfold l at *
  linear_combination
    - E (-(2/3)*x + -(w/3)) * h.midline x w + (f (x+w) - g x) * hm -
    v * hd + u * ha
theorem transfer_moves (he : Circuit F G U V) (hf : Approx loss loss F f)
    (hk : HasMain loss loss G) (hu : changes U) (hv : changes V) : Moves f := by
  obtain ⟨g,hg⟩ := hk
  have hi := transfer he hf hg hu hv
  intro w
  obtain ⟨a,ha⟩ := hi w
  obtain ⟨b,hb⟩ := hi 0
  refine ⟨a-b,?_⟩
  refine Eq.mp (congrArg (ErrorAt price) ?_) (ha.sub hb)
  funext x
  rw [add_zero]
  ring
end GLPrime.Eisen.Higher.Paired
end
end

-- Frequency.XInterchange
section
namespace GLPrime.Eisen.Higher.Spectral
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Voronoi GLPrime.Eisen.Higher.Weyl
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {α β : Type} [MeasureSpace α] [Countable β]
  {F : β → α → ℂ} {g : α → ℝ} {h : β → ℝ}
structure Bound (F : β → α → ℂ) (g : α → ℝ) (h : β → ℝ) : Prop where
  int : Integrable g
  sum : Summable h
  meas : ∀ b, Measurable (F b)
  le : ∀ b a, ‖F b a‖ ≤ g a * h b
theorem Bound.int_term (p : Bound F g h) (b : β) : Integrable (F b) :=
  (p.int.mul_const (h b)).mono' (p.meas b).aestronglyMeasurable (.of_forall (p.le b))
theorem Bound.int_sum (p : Bound F g h) : Integrable (fun a => ∑' b, F b a) := by
  have hm : Measurable (fun a => ∑' b, F b a) := Measurable.tsum p.meas
  refine (p.int.mul_const (∑' b, h b)).mono' hm.aestronglyMeasurable ?_
  filter_upwards with a
  exact tsum_of_norm_bounded (p.sum.hasSum.mul_left _) (fun b => p.le b a)
theorem Bound.swap (p : Bound F g h) :
    (∑' b, ∫ a, F b a) = ∫ a, ∑' b, F b a := by
  apply integral_tsum_of_summable_integral_norm p.int_term
  refine Summable.of_nonneg_of_le (fun b => integral_nonneg (fun a => norm_nonneg _))
    ?_ (p.sum.mul_left (∫ a, g a))
  intro b
  rw [← integral_mul_const]
  exact integral_mono (p.int_term b).norm (p.int.mul_const _) (p.le b)
end
end GLPrime.Eisen.Higher.Spectral
end

-- Frequency.XEnvelope
section
namespace GLPrime.Eisen.Higher.Spectral
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Voronoi GLPrime.Eisen.Higher.Weyl
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
def plane (s t : ℝ) : ℂ := E (s+t)
theorem plane_regular : Regular plane := by
  let W : Weyl.Joint := fun r s t => E (s+t-2*r)
  have hw : Price W 1 := ⟨zero_le_one, fun r s t => by simp only [W,E_norm,one_mul,le_refl]⟩
  have he : W 0 = plane := by funext s t; simp [W,plane]
  rw [← he]
  exact hw.admissible _
structure Envelope {α : Type} [MeasureSpace α] (F : α → Face) (g : α → ℝ) : Prop where
  int : Integrable g
  meas : ∀ s t, Measurable (fun a => F a s t)
  le : ∀ a s t, ‖F a s t‖ ≤ g a * Real.exp (s+t)
def addUp {α : Type} [MeasureSpace α] (F : α → Face) : Face :=
  fun s t => ∫ a, F a s t
def component (neg : Bool) (x : ℝ) (d q : ℕ) (p : Indices) (F : Face) :=
  score F x d p * ram neg q p.1 p.2
variable {α : Type} [MeasureSpace α] {F : α → Face} {g : α → ℝ}
theorem Envelope.components (h : Envelope F g) (neg : Bool) (x : ℝ) {d q : ℕ}
    (hd : 0 < d) (hq : q ≠ 0) :
    Bound (fun p a => component neg x d q p (F a)) g (fun p => ‖component neg x d q p plane‖) := by
  refine ⟨h.int,(plane_regular.has_cell hd hq neg x).summable.norm,?_,?_⟩
  · intro p
    simp only [component,score]
    exact (measurable_const.mul (h.meas _ _)).mul measurable_const
  intro p a
  simp only [component,score,plane,E_norm,norm_mul]
  rw [← mul_assoc (g a),mul_left_comm (g a)]
  gcongr
  exact h.le _ _ _
theorem integrated_component (neg : Bool) (x : ℝ) (d q : ℕ) (p : Indices) (F : α → Face) :
    component neg x d q p (addUp F) = ∫ a, component neg x d q p (F a) := by
  simp only [component,score,addUp,integral_mul_const,integral_const_mul]
end
end GLPrime.Eisen.Higher.Spectral
end

-- Frequency.XLayer
section
namespace GLPrime.Eisen.Higher.Spectral
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Voronoi GLPrime.Eisen.Higher.Weyl
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {α : Type} [MeasureSpace α] {F : α → Face} {g : α → ℝ}
theorem Envelope.int_cell (h : Envelope F g) (neg : Bool) (x : ℝ) {d q : ℕ}
    (hd : 0 < d) (hq : q ≠ 0) :
    Integrable (fun a => cellSum neg (F a) x d q) :=
  (h.components neg x hd hq).int_sum
theorem Envelope.cell_eq (h : Envelope F g) (neg : Bool) (x : ℝ) {d q : ℕ}
    (hd : 0 < d) (hq : q ≠ 0) :
    cellSum neg (addUp F) x d q = ∫ a, cellSum neg (F a) x d q := by
  change (∑' p : Indices, component neg x d q p (addUp F)) = _
  simp_rw [integrated_component]
  exact (h.components neg x hd hq).swap
theorem Envelope.int_layer (h : Envelope F g) (neg : Bool) (x : ℝ) (K : ℕ) :
    Integrable (fun a => layer neg (F a) x K) :=
  integrable_finsetSum K.divisors fun d hd => h.int_cell neg x
    (Nat.pos_of_mem_divisors hd) (quotient_ne hd)
theorem Envelope.layer_eq (h : Envelope F g) (neg : Bool) (x : ℝ) (K : ℕ) :
    layer neg (addUp F) x K = ∫ a, layer neg (F a) x K := by
  have hh (d : ℕ) (hd : d ∈ K.divisors) :=
    h.int_cell neg x (Nat.pos_of_mem_divisors hd) (quotient_ne hd)
  unfold Weyl.layer
  rw [integral_finsetSum _ hh]
  exact sum_congr rfl fun d hd => h.cell_eq neg x
    (Nat.pos_of_mem_divisors hd) (quotient_ne hd)
theorem int_average {a b c d : α → ℂ} (ha : Integrable a) (hb : Integrable b)
    (hc : Integrable c) (hd : Integrable d) :
    (∫ i, Weyl.average (a i) (b i) (c i) (d i)) =
      Weyl.average (∫ i, a i) (∫ i, b i) (∫ i, c i) (∫ i, d i) := by
  unfold Weyl.average
  rw [integral_div,integral_sub _ hd,integral_add _ hc,integral_add ha hb]
  · exact ha.add hb
  · exact (ha.add hb).add hc
end
end GLPrime.Eisen.Higher.Spectral
end

-- Frequency.XMatch
section
namespace GLPrime.Eisen.Higher.Spectral
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Voronoi GLPrime.Eisen.Higher.Weyl
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
def Matches (F : Face) (H : Bool → Face) : Prop :=
  ∀ (n : Bool) (x : ℝ) (K : ℕ), K ≠ 0 → base^2 ∣ K →
    Weyl.layer n F x K = Weyl.average
      (Weyl.layer n (H false) (Voronoi.shift K x) K)
      (Weyl.layer (!n) (H false) (Voronoi.shift K x) K)
      (Weyl.layer n (H true) (Voronoi.shift K x) K)
      (Weyl.layer (!n) (H true) (Voronoi.shift K x) K)
def BoundedFamily {α : Type} [MeasureSpace α] (F : α → Face) :=
  ∃ g : α → ℝ, Envelope F g
def scaleBy (c : ℂ) (F : Face) : Face := fun s t => c * F s t
theorem Matches.mul {F : Face} {H : Bool → Face} (h : Matches F H) (c : ℂ) :
    Matches (scaleBy c F) (fun p => scaleBy c (H p)) := by
  intro n x K hk hbase
  unfold scaleBy
  simp only [layer_const,h n x K hk hbase,Weyl.average]
  ring
theorem Matches.integrate {α : Type} [MeasureSpace α] {F : α → Face} {H : Bool → α → Face}
    (h : ∀ a, Matches (F a) (fun p => H p a))
    (hf : BoundedFamily F) (hh : ∀ p, BoundedFamily (H p)) :
    Matches (addUp F) (fun p => addUp (H p)) := by
  obtain ⟨b,hb⟩ := hf
  choose c hc using hh
  intro n x K hk hbase
  rw [hb.layer_eq,(hc false).layer_eq,(hc false).layer_eq,(hc true).layer_eq,(hc true).layer_eq,
    ← int_average ((hc false).int_layer _ _ _) ((hc false).int_layer _ _ _)
      ((hc true).int_layer _ _ _) ((hc true).int_layer _ _ _)]
  exact integral_congr_ae (.of_forall fun a => h a n x K hk hbase)
theorem matches_beams (a t b u : ℝ) :
    Matches (input a t b u 0) (fun p => output a t b u p 0) := by
  intro n x K hk hbase
  simpa only [mul_zero,sub_zero] using relates_beams a t b u n 0 x K hk hbase
end
end GLPrime.Eisen.Higher.Spectral
end

-- Frequency.XPlane
section
namespace GLPrime.Eisen.Higher.Spectral
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Voronoi GLPrime.Eisen.Higher.Weyl
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
abbrev Pair := ℝ × ℝ
abbrev Signal := Pair → ℂ
def liftWave (p s : ℝ) : ℂ := E s * wave p s
def liftPair (p z : Pair) := conj (liftWave p.1 z.1) * liftWave p.2 z.2
def height (z : Pair) := Real.exp (z.1+z.2)
def synth (F : Signal) : Face :=
  fun s t => ∫ p, F p * liftPair p (s,t)
def read (k : Signal) : Signal :=
  fun p => ∫ z, k z * liftPair p z
def flip (k : Signal) : Signal := fun z => k (-z)
theorem height_pos (z : Pair) : 0 < height z := Real.exp_pos _
theorem height_add (z w : Pair) : height (z+w) = height z * height w := by
  simp only [height,Prod.fst_add,Prod.snd_add,← Real.exp_add]
  ring_nf
theorem lifted_norm (p s : ℝ) : ‖liftWave p s‖ = Real.exp s := by
  rw [liftWave,norm_mul,E_norm,wave_norm,mul_one]
theorem lift_norm (p z : Pair) : ‖liftPair p z‖ = height z := by
  rw [liftPair,norm_mul,norm_conj,lifted_norm,lifted_norm,← Real.exp_add]
  rfl
theorem lifted_add (p s t : ℝ) : liftWave p (s+t) = liftWave p s * liftWave p t := by
  rw [liftWave,liftWave,liftWave,E_add,wave,ofReal_add,mul_add,exp_add,wave,wave]
  ring
theorem lift_add (p z w : Pair) : liftPair p (z+w) = liftPair p z * liftPair p w := by
  rw [liftPair,liftPair,liftPair,Prod.fst_add,Prod.snd_add,lifted_add,lifted_add,map_mul,
    mul_mul_mul_comm]
theorem synth_bound {F : Signal} (h : Integrable F) (s t : ℝ) :
    ‖synth F s t‖ ≤ (∫ p, ‖F p‖) * Real.exp (s+t) := by
  rw [synth,← integral_mul_const]
  apply norm_integral_le_of_norm_le (h.norm.mul_const _)
  exact .of_forall fun p => by rw [norm_mul,lift_norm];rfl
end
end GLPrime.Eisen.Higher.Spectral
end

-- Frequency.XMeas
section
namespace GLPrime.Eisen.Higher.Spectral
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Voronoi GLPrime.Eisen.Higher.Weyl
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
theorem param_meas {α β : Type} [MeasurableSpace α] [MeasureSpace β] [SigmaFinite (volume : Measure β)]
    {f : α → β → ℂ} (h : Measurable (Function.uncurry f)) :
    Measurable (fun a => ∫ b, f a b) :=
  h.stronglyMeasurable.integral_prod_right'.measurable
theorem lift_meas {α : Type} [MeasurableSpace α] {p z : α → Pair}
    (hp : Measurable p) (hz : Measurable z) : Measurable (fun i => liftPair (p i) (z i)) :=
  by unfold liftPair liftWave E wave;fun_prop
theorem read_meas {k : Signal} (h : Measurable k) : Measurable (read k) := by
  apply param_meas
  exact (h.comp measurable_snd).mul (lift_meas measurable_fst measurable_snd)
theorem synth_meas {F : Signal} (h : Measurable F) :
    Measurable (fun z : Pair => synth F z.1 z.2) := by
  unfold synth
  apply param_meas
  exact (h.comp measurable_snd).mul (lift_meas measurable_snd measurable_fst)
structure Load (k : Signal) : Prop where
  meas : Measurable k
  int : Integrable (fun w => ‖k w‖ * height w)
theorem synth_integrable {F : Signal} (hi : Integrable F) (z : Pair) :
    Integrable (fun p => F p * liftPair p z) := by
  have hh : AEStronglyMeasurable (fun p => liftPair p z) volume := (lift_meas (p:=id) measurable_id (measurable_const (a:=z))).aestronglyMeasurable
  refine (hi.norm.mul_const (height z)).mono' (hi.aestronglyMeasurable.mul hh) ?_
  exact .of_forall fun p => by rw [norm_mul,lift_norm]
end
end GLPrime.Eisen.Higher.Spectral
end

-- Frequency.XOrbit
section
namespace GLPrime.Eisen.Higher.Spectral
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Voronoi GLPrime.Eisen.Higher.Weyl
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
def orbit (F k : Signal) (w : Pair) : Face :=
  fun s t => k w * synth F (s+w.1) (t+w.2)
variable {F k : Signal}
theorem orbit_family (hf : Measurable F) (hi : Integrable F) (hk : Load k) :
    BoundedFamily (orbit F k) := by
  refine ⟨fun w => (∫ p, ‖F p‖) * (‖k w‖ * height w),hk.int.const_mul _,?_,?_⟩
  · intro s t
    have hm := (synth_meas hf).comp (show Measurable (fun z : Pair => (s,t)+z) by fun_prop)
    exact hk.meas.mul hm
  intro w s t
  rw [orbit,norm_mul]
  apply (mul_le_mul_of_nonneg_left (synth_bound hi _ _) (norm_nonneg (k w))).trans_eq
  rw [show s+w.1+(t+w.2) = (w.1+w.2)+(s+t) by ring,Real.exp_add,height]
  ring
theorem orbit_int (hf : Measurable F) (hi : Integrable F) (hk : Load k) (z : Pair) :
    Integrable (Function.uncurry (fun w p => k w * (F p * liftPair p (z+w))))
      (volume.prod volume) := by
  have hm : Measurable (fun a : Pair × Pair =>
      k a.1 * (F a.2 * liftPair a.2 (z+a.1))) :=
    (hk.meas.comp measurable_fst).mul ((hf.comp measurable_snd).mul
      (lift_meas measurable_snd (by fun_prop)))
  refine ((hk.int.mul_prod hi.norm).mul_const (height z)).mono' hm.aestronglyMeasurable ?_
  filter_upwards with a
  simp only [Function.uncurry,norm_mul,lift_norm,height_add]
  exact le_of_eq (by ring)
theorem orbit_value (hf : Measurable F) (hi : Integrable F) (hk : Load k) :
    addUp (orbit F k) = synth (fun p => F p * read k p) := by
  funext s t
  simp only [addUp,orbit,synth,← integral_const_mul]
  simp_rw [show ∀ w : Pair, (s+w.1,t+w.2) = (s,t)+w from fun _ => rfl]
  rw [integral_integral_swap (orbit_int hf hi hk (s,t))]
  refine integral_congr_ae (.of_forall fun p => ?_)
  dsimp only
  rw [GLPrime.Eisen.Higher.Spectral.read,← integral_const_mul,← integral_mul_const]
  refine integral_congr_ae (.of_forall fun w => ?_)
  dsimp only
  rw [lift_add]
  ring
end
end GLPrime.Eisen.Higher.Spectral
end

-- Frequency.XGaussian
section
namespace GLPrime.Eisen.Higher.Spectral
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Voronoi GLPrime.Eisen.Higher.Weyl
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
def gaussian (u : ℝ) := cexp ((line 1 u)^2/2)
def doubleGauss (p : Pair) := conj (gaussian p.1) * gaussian p.2
theorem gaussian_cont : Continuous gaussian := by
  unfold gaussian line
  fun_prop
theorem doubleGauss_cont : Continuous doubleGauss := by
  unfold doubleGauss gaussian line
  fun_prop
theorem gaussian_eq (u : ℝ) : gaussian u = E (1/2) * ((gauss u:ℂ) * wave 1 u) := by
  rw [gaussian,line,E,gauss,wave,ofReal_exp,ofReal_exp,← exp_add,← exp_add]
  push_cast
  congr 1
  ring_nf
  simp [I_sq]
  <;> ring
theorem gaussian_norm (u : ℝ) : ‖gaussian u‖ = Real.exp (1/2) * gauss u := by
  rw [gaussian_eq,norm_mul,E_norm,norm_mul,wave_norm,mul_one,norm_real,Real.norm_eq_abs,
    abs_of_pos (gauss_pos _)]
theorem gaussian_int : Integrable gaussian :=
  (gauss_int.const_mul (Real.exp (1/2))).mono' gaussian_cont.aestronglyMeasurable
    (.of_forall fun u => (gaussian_norm u).le)
theorem gaussian_mass : (∫ u, gaussian u) = (mass:ℂ) := by
  simp only [gaussian_eq,integral_const_mul,gauss_transform]
  rw [E,gauss,mul_left_comm,← ofReal_mul,← Real.exp_add,
    show (1:ℝ)/2 + -(1/2)*1^2 = 0 by ring,Real.exp_zero,ofReal_one,mul_one]
theorem double_int : Integrable doubleGauss := by
  unfold doubleGauss
  rw [Measure.volume_eq_prod]
  have hg : Integrable (fun u => conj (gaussian u)) :=
    gaussian_int.norm.mono' (by unfold gaussian line;fun_prop) (.of_forall fun u => (norm_conj _).le)
  exact hg.mul_prod gaussian_int
theorem double_mass : (∫ p, doubleGauss p) = (mass:ℂ)^2 := by
  rw [Measure.volume_eq_prod]
  unfold doubleGauss
  rw [integral_prod_mul (fun u => conj (gaussian u)) gaussian,integral_conj,gaussian_mass,conj_ofReal,sq]
end
end GLPrime.Eisen.Higher.Spectral
end

-- Frequency.XRay
section
namespace GLPrime.Eisen.Higher.Spectral
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Voronoi GLPrime.Eisen.Higher.Weyl
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
def ray (F : ℂ → ℂ) (v p : ℝ) := gaussian (p-v) * F (line 1 p)
variable {F : ℂ → ℂ}
theorem ray_cont (h : Strip F) (v : ℝ) : Continuous (ray F v) := by
  have hc : Continuous (fun p => F (line 1 p)) := by
    refine continuous_iff_continuousAt.mpr fun p => ?_
    exact (h.diff _ (by simp [Set.mem_Icc])).continuousAt.comp (line_cont 1).continuousAt
  exact (gaussian_cont.comp (continuous_id.sub continuous_const)).mul hc
theorem slide (F : ℂ → ℂ) (x v p : ℝ) :
    Smoothed.packet F x v (line 1 (p-v)) = ray F v p * liftWave p x := by
  have h : line 1 (p-v) + v*I = line 1 p := by unfold line;push_cast;ring
  rw [Smoothed.packet,Smoothed.bump,h,exp_add,ray,gaussian,liftWave,E,wave,ofReal_exp,← exp_add]
  have hh : line 1 p * x = ↑x + ↑p * I * x := by unfold line;push_cast;ring
  rw [hh,exp_add,exp_add]
  ring
theorem ray_int (h : Strip F) (v : ℝ) : Integrable (ray F v) := by
  have h₁ := (h.integrable 0 v (Set.right_mem_Icc.mpr zero_le_one)).comp_sub_right v
  simp only [slide,show ∀ p, liftWave p 0 = 1 by intro p;simp [liftWave,wave,E],mul_one] at h₁
  exact h₁
theorem right_edge (h : Strip F) (x v : ℝ) :
    kernel F x v = ∫ p, ray F v p * liftWave p x := by
  rw [h.shift,verticalInt,← integral_sub_right_eq_self
    (fun p => Smoothed.packet F x v (line 1 p)) v]
  simp only [slide]
def symbol (F : ℂ → ℂ) (p : Pair) :=
  conj (F (line 1 p.1)) * F (line 1 p.2)
def cut (ψ : Signal) (v p : Pair) := doubleGauss (p-v) * ψ p
theorem cut_eq (F : ℂ → ℂ) (v p : Pair) :
    cut (symbol F) v p = conj (ray F v.1 p.1) * ray F v.2 p.2 := by
  rw [cut,doubleGauss,symbol,ray,ray,map_mul,Prod.fst_sub,Prod.snd_sub]
  ring
end
end GLPrime.Eisen.Higher.Spectral
end

-- Frequency.XBeam
section
namespace GLPrime.Eisen.Higher.Spectral
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Voronoi GLPrime.Eisen.Higher.Weyl
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {F : ℂ → ℂ}
theorem cut_cont (h : Strip F) (v : Pair) : Continuous (cut (symbol F) v) := by
  have hh : cut (symbol F) v = fun p : Pair =>
      conj (ray F v.1 p.1) * ray F v.2 p.2 := funext (cut_eq _ _)
  rw [hh]
  exact ((ray_cont h _).comp continuous_fst).star.mul ((ray_cont h _).comp continuous_snd)
theorem cut_int (h : Strip F) (v : Pair) : Integrable (cut (symbol F) v) := by
  have hg := (ray_int h v.1).norm.mul_prod (ray_int h v.2).norm
  rw [Measure.volume_eq_prod]
  refine hg.mono' (cut_cont h v).aestronglyMeasurable (.of_forall fun p => ?_)
  rw [cut_eq,norm_mul,norm_conj]
theorem synth_value (h : Strip F) (v : Pair) (x y : ℝ) :
    synth (cut (symbol F) v) x y = conj (kernel F x v.1) * kernel F y v.2 := by
  rw [synth,Measure.volume_eq_prod,right_edge h,right_edge h,← integral_conj,← integral_prod_mul]
  refine integral_congr_ae (.of_forall fun p => ?_)
  dsimp only
  rw [cut_eq,liftPair,map_mul,mul_mul_mul_comm]
def mult (p : Bool) := transform (Voronoi.arch p)
theorem mult_strip (p : Bool) : Strip (mult p) :=
  strip_transform _ (Adjoint.params_bound data.k (!p))
def direct (v : Pair) := cut (symbol (fun _ => 1)) v
def partner (p : Bool) (v : Pair) := cut (symbol (mult p)) v
theorem beam_match (v w : Pair) :
    Matches (fun s t => synth (direct v) (s+w.1) (t+w.2))
      (fun p s t => synth (partner p (-v)) (s+(-w).1) (t+(-w).2)) := by
  have h := matches_beams w.1 v.1 w.2 v.2
  unfold input output beams at h
  unfold direct partner
  simp only [synth_value one_strip,synth_value (mult_strip _),Prod.fst_neg,Prod.snd_neg]
  simpa only [mult,mul_zero,zero_sub] using h
end
end GLPrime.Eisen.Higher.Spectral
end

-- Frequency.XTranslate
section
namespace GLPrime.Eisen.Higher.Spectral
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Voronoi GLPrime.Eisen.Higher.Weyl
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
theorem neg_family {W : Pair → Face} (h : BoundedFamily W) :
    BoundedFamily (fun z : Pair => W (-z)) := by
  obtain ⟨g,hg⟩ := h
  exact ⟨fun z => g (-z),hg.int.comp_neg,fun s t => (hg.meas s t).comp measurable_neg,
    fun z => hg.le (-z)⟩
theorem neg_sum (W : Pair → Face) :
    addUp (fun z : Pair => W (-z)) = addUp W := by
  funext s t
  exact integral_neg_eq_self (fun z => W z s t) _
def spectrum (k : Signal) (p : Bool) : Signal :=
  fun t => symbol (mult p) t * read k t
theorem orbit_match (k : Signal) (v w : Pair) :
    Matches (orbit (direct v) (flip k) w) (fun p => orbit (partner p (-v)) k (-w)) := by
  exact (beam_match v w).mul (k (-w))
theorem integrated_cut {F : ℂ → ℂ} {k : Signal} (h : Strip F) (hk : Load k) (v : Pair) :
    addUp (orbit (cut (symbol F) v) k) =
      synth (cut (fun p => symbol F p * read k p) v) := by
  rw [orbit_value (cut_cont h v).measurable (cut_int h v) hk]
  congr 1
  funext p
  rw [cut,cut,mul_assoc]
theorem first {k : Signal} (hk : Load k) (hn : Load (flip k)) (v : Pair) :
    Matches (synth (cut (read (flip k)) v))
      (fun p => synth (cut (spectrum k p) (-v))) := by
  have hf : BoundedFamily (orbit (direct v) (flip k)) :=
    orbit_family (cut_cont one_strip v).measurable (cut_int one_strip v) hn
  have hh (p : Bool) : BoundedFamily (orbit (partner p (-v)) k) :=
    orbit_family (cut_cont (mult_strip p) _).measurable (cut_int (mult_strip p) _) hk
  have he := Matches.integrate (H:=fun p w => orbit (partner p (-v)) k (-w))
    (orbit_match k v) hf (fun p => neg_family (hh p))
  simp only [neg_sum,direct,partner,integrated_cut one_strip hn,integrated_cut (mult_strip _) hk]
    at he
  unfold spectrum
  simpa only [show symbol (fun _ => 1) = fun _ => 1 by funext p;simp [symbol],one_mul] using he
end
end GLPrime.Eisen.Higher.Spectral
end

-- Frequency.XCut
section
namespace GLPrime.Eisen.Higher.Spectral
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Voronoi GLPrime.Eisen.Higher.Weyl
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {ψ : Signal}
theorem gaussian_bounded (u : ℝ) : ‖gaussian u‖ ≤ Real.exp (1/2) := by
  rw [gaussian_norm]
  refine mul_le_of_le_one_right (Real.exp_pos _).le ?_
  rw [gauss,Real.exp_le_one_iff]
  nlinarith [sq_nonneg u]
theorem double_bounded (p : Pair) : ‖doubleGauss p‖ ≤ Real.exp 1 := by
  rw [doubleGauss,norm_mul,norm_conj]
  apply (mul_le_mul (gaussian_bounded _) (gaussian_bounded _) (norm_nonneg _)
    (Real.exp_pos _).le).trans_eq
  rw [← Real.exp_add,show (1:ℝ)/2 + 1/2 = 1 by norm_num]
theorem cut_meas (h : Measurable ψ) : Measurable (Function.uncurry (cut ψ)) := by
  unfold Function.uncurry cut
  exact (doubleGauss_cont.measurable.comp (measurable_snd.sub measurable_fst)).mul
    (h.comp measurable_snd)
theorem single_cut (h : Measurable ψ) (hi : Integrable ψ) (v : Pair) :
    Integrable (cut ψ v) := by
  have hm : Measurable (cut ψ v) :=
    (doubleGauss_cont.measurable.comp (measurable_id.sub (measurable_const (a:=v)))).mul h
  refine (hi.norm.const_mul (Real.exp 1)).mono' hm.aestronglyMeasurable ?_
  filter_upwards with p
  rw [cut,norm_mul]
  exact mul_le_mul_of_nonneg_right (double_bounded _) (norm_nonneg _)
theorem joint_cut (h : Measurable ψ) (hi : Integrable ψ) :
    Integrable (Function.uncurry (cut ψ)) (volume.prod volume) := by
  rw [integrable_prod_iff' (cut_meas h).aestronglyMeasurable]
  constructor
  · exact .of_forall fun p => (double_int.comp_sub_left p).mul_const (ψ p)
  have he (p : Pair) :
      (∫ v, ‖Function.uncurry (cut ψ) (v,p)‖) =
        (∫ z, ‖doubleGauss z‖) * ‖ψ p‖ := by
    simp only [Function.uncurry,cut,norm_mul,integral_mul_const]
    rw [integral_sub_left_eq_self (fun z => ‖doubleGauss z‖)]
  simpa only [he] using hi.norm.const_mul (∫ z, ‖doubleGauss z‖)
end
end GLPrime.Eisen.Higher.Spectral
end

-- Frequency.XModulate
section
namespace GLPrime.Eisen.Higher.Spectral
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Voronoi GLPrime.Eisen.Higher.Weyl
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {ψ : Signal}
def family (ψ : Signal) (v : Pair) := synth (cut ψ v)
theorem joint_lift (h : Measurable ψ) (hi : Integrable ψ) (z : Pair) :
    Integrable (Function.uncurry (fun v p => cut ψ v p * liftPair p z))
      (volume.prod volume) := by
  have hm := (cut_meas h).mul (lift_meas measurable_snd (measurable_const (a:=z)))
  refine ((joint_cut h hi).norm.mul_const (height z)).mono' hm.aestronglyMeasurable ?_
  filter_upwards with a
  simp only [Function.uncurry,norm_mul,lift_norm,le_refl]
theorem family_bound (h : Measurable ψ) (hi : Integrable ψ) :
    BoundedFamily (family ψ) := by
  refine ⟨fun v => ∫ p, ‖cut ψ v p‖, (joint_cut h hi).norm.integral_prod_left, ?_,?_⟩
  · intro s t
    apply param_meas
    exact (cut_meas h).mul (lift_meas measurable_snd (measurable_const (a:=(s,t))))
  exact fun v s t => synth_bound (single_cut h hi v) s t
theorem family_integral (h : Measurable ψ) (hi : Integrable ψ) :
    addUp (family ψ) = scaleBy ((mass:ℂ)^2) (synth ψ) := by
  funext s t
  simp only [addUp,family,scaleBy,synth]
  rw [integral_integral_swap (joint_lift h hi (s,t)),← integral_const_mul]
  refine integral_congr_ae (.of_forall fun p => ?_)
  simp only [cut,integral_mul_const]
  rw [integral_sub_left_eq_self doubleGauss,double_mass,mul_assoc]
end
end GLPrime.Eisen.Higher.Spectral
end

-- Frequency.XSecond
section
namespace GLPrime.Eisen.Higher.Spectral
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Voronoi GLPrime.Eisen.Higher.Weyl
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
theorem symbol_cont {F : ℂ → ℂ} (h : Strip F) : Continuous (symbol F) := by
  have hc : Continuous (fun p => F (line 1 p)) := by
    refine continuous_iff_continuousAt.mpr fun p => ?_
    exact (h.diff _ (by simp [Set.mem_Icc])).continuousAt.comp (line_cont 1).continuousAt
  exact (hc.comp continuous_fst).star.mul (hc.comp continuous_snd)
theorem spectrum_meas {k : Signal} (h : Measurable k) (p : Bool) :
    Measurable (spectrum k p) :=
  (symbol_cont (mult_strip p)).measurable.mul (read_meas h)
theorem Matches.cancel {c : ℂ} {F : Face} {G : Bool → Face}
    (h : Matches (scaleBy c F) (fun p => scaleBy c (G p))) (hc : c ≠ 0) :
    Matches F G := by
  have hx := h.mul c⁻¹
  unfold scaleBy at hx
  simp only [inv_mul_cancel_left₀ hc] at hx
  exact hx
structure Modes (k : Signal) : Prop where
  plus : Load k
  minus : Load (flip k)
  direct_int : Integrable (read (flip k))
  dual_int : ∀ p, Integrable (spectrum k p)
theorem Modes.second {k : Signal} (h : Modes k) :
    Matches (synth (read (flip k))) (fun p => synth (spectrum k p)) := by
  have hd := read_meas h.minus.meas
  have hm := spectrum_meas h.plus.meas
  have hh (p : Bool) := family_bound (hm p) (h.dual_int p)
  have he := Matches.integrate (H:=fun p v => family (spectrum k p) (-v))
    (F:=family (read (flip k))) (first h.plus h.minus) (family_bound hd h.direct_int)
    (fun p => neg_family (hh p))
  simp only [neg_sum,family_integral hd h.direct_int,
    family_integral (hm _) (h.dual_int _)] at he
  exact Matches.cancel (c:=(mass:ℂ)^2) he
    (pow_ne_zero _ (ofReal_ne_zero.mpr mass_pos.ne'))
end
end GLPrime.Eisen.Higher.Spectral
end

-- Frequency.XCoordinates
section
namespace GLPrime.Eisen.Higher.Spectral
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Voronoi GLPrime.Eisen.Higher.Weyl
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
open scoped RealInnerProductSpace Real FourierTransform
def change (z : ℂ) : Pair := measurableEquivRealProd ((-2*π) • conj z)
def jac : ℂ := (↑((2*π)^2:ℝ):ℂ)⁻¹
theorem change_eq (z : ℂ) : change z = (-2*π*z.re,2*π*z.im) := by
  rw [change,measurableEquivRealProd_apply]
  simp [real_smul]
theorem coord_inner (z w : ℂ) : ⟪z,w⟫ = z.re*w.re + z.im*w.im := by
  change (w * conj z).re = _
  rw [mul_re,conj_re,conj_im]
  ring
theorem change_int (F : Signal) (h : Integrable F) :
    Integrable (fun z : ℂ => F (change z)) := by
  have he := (volume_preserving_equiv_real_prod.integrable_comp h.aestronglyMeasurable).mpr h
  have hs := (integrable_comp_smul_iff volume _
    (show (-2:ℝ)*π ≠ 0 by exact mul_ne_zero (by norm_num) Real.pi_ne_zero)).mpr he
  exact (conjLIE.measurePreserving.integrable_comp hs.aestronglyMeasurable).mpr hs
theorem change_integral (F : Signal) :
    (∫ z : ℂ, F (change z)) = jac * ∫ p, F p := by
  let f := fun z : ℂ => F (measurableEquivRealProd ((-2*π) • z))
  change (∫ z, f (conjLIE z)) = _
  rw [conjLIE.measurePreserving.integral_comp conjLIE.toHomeomorph.measurableEmbedding f]
  unfold f
  rw [Measure.integral_comp_smul volume (fun z => F (measurableEquivRealProd z)) (-2*π),
    volume_preserving_equiv_real_prod.integral_comp' F,finrank_real_complex]
  rw [abs_of_nonneg (by positivity),neg_mul,neg_sq,real_smul,jac,ofReal_inv]
end
end GLPrime.Eisen.Higher.Spectral
end

-- Frequency.XCharacter
section
namespace GLPrime.Eisen.Higher.Spectral
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Voronoi GLPrime.Eisen.Higher.Weyl
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
open scoped RealInnerProductSpace Real FourierTransform
theorem lift_formula (p z : Pair) :
    liftPair p z = E (z.1+z.2) * cexp ((-(p.1:ℂ)*z.1 + p.2*z.2)*I) := by
  rw [liftPair,liftWave,liftWave,map_mul,E_add,E,E,conj_ofReal,mul_mul_mul_comm,
    wave,wave,← exp_conj,← exp_add]
  simp only [map_mul,conj_ofReal,conj_I]
  ring_nf
theorem lift_forward (z w : ℂ) :
    liftPair (change w) (-measurableEquivRealProd z) =
      E (-(z.re+z.im)) * cexp (↑(-2*π*⟪z,w⟫) * I) := by
  rw [lift_formula,change_eq,coord_inner,measurableEquivRealProd_apply]
  simp only [Prod.fst_neg,Prod.snd_neg]
  push_cast
  ring_nf
theorem lift_backward (z w : ℂ) :
    liftPair (change w) (measurableEquivRealProd z) =
      E (z.re+z.im) * cexp (↑(2*π*⟪w,z⟫) * I) := by
  rw [lift_formula,change_eq,coord_inner,measurableEquivRealProd_apply]
  push_cast
  ring_nf
def weighted (k : Signal) (z : ℂ) :=
  k (measurableEquivRealProd z) * E (-(z.re+z.im))
theorem weighted_spec (k : Signal) (w : ℂ) :
    𝓕 (weighted k) w = read (flip k) (change w) := by
  rw [Real.fourier_eq',Spectral.read,← integral_neg_eq_self
    (fun p => flip k p * liftPair (change w) p) volume,
    ← volume_preserving_equiv_real_prod.integral_comp'
      (fun p => flip k (-p) * liftPair (change w) (-p))]
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp only [flip,neg_neg,lift_forward,smul_eq_mul,weighted]
  ring
end
end GLPrime.Eisen.Higher.Spectral
end

-- Frequency.XInversion
section
namespace GLPrime.Eisen.Higher.Spectral
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Voronoi GLPrime.Eisen.Higher.Weyl
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
open scoped RealInnerProductSpace Real FourierTransform
variable {k : Signal}
theorem weighted_cont (h : Continuous k) : Continuous (weighted k) := by
  unfold Spectral.weighted
  simp only [measurableEquivRealProd_apply,E]
  exact (h.comp (continuous_re.prodMk continuous_im)).mul (by fun_prop)
theorem weighted_int (h : Continuous k) (hn : Load (flip k)) : Integrable (weighted k) := by
  have ha := hn.int.comp_neg
  have he := (volume_preserving_equiv_real_prod.integrable_comp ha.aestronglyMeasurable).mpr ha
  refine he.mono' (weighted_cont h).aestronglyMeasurable ?_
  filter_upwards with z
  simp only [weighted,norm_mul,E_norm,Function.comp_apply,flip,neg_neg,height,
    Prod.fst_neg,Prod.snd_neg,measurableEquivRealProd_apply]
  ring_nf
  exact le_rfl
theorem synthesis (k : Signal) (z : ℂ) :
    jac * synth (read (flip k)) z.re z.im = E (z.re+z.im)*𝓕⁻ (𝓕 (weighted k)) z := by
  rw [synth,← change_integral (fun p => read (flip k) p * liftPair p (z.re,z.im)),
    Real.fourierInv_eq',← integral_const_mul]
  refine integral_congr_ae (.of_forall fun w => ?_)
  dsimp only
  have hl := lift_backward z w
  rw [measurableEquivRealProd_apply] at hl
  rw [hl,smul_eq_mul,weighted_spec]
  ring
theorem Modes.invert (h : Modes k) (hc : Continuous k) :
    scaleBy jac (synth (read (flip k))) = fun s t => k (s,t) := by
  have hs : Integrable (𝓕 (weighted k)) := by
    simp_rw [show 𝓕 (weighted k) = _ from funext (weighted_spec k)]
    exact change_int _ h.direct_int
  have hv := (weighted_cont hc).fourierInv_fourier_eq (weighted_int hc h.minus) hs
  funext s t
  have hh := synthesis k (measurableEquivRealProd.symm (s,t))
  rw [hv,weighted,measurableEquivRealProd.apply_symm_apply] at hh
  change jac * synth (read (flip k)) s t = E (s+t) * (k (s,t) * E (-(s+t))) at hh
  rw [mul_left_comm,← E_add,add_neg_cancel,E_zero,mul_one] at hh
  exact hh
end
end GLPrime.Eisen.Higher.Spectral
end

-- Frequency.XRelates
section
namespace GLPrime.Eisen.Higher.Spectral
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Voronoi GLPrime.Eisen.Higher.Weyl
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
def image (k : Signal) (p : Bool) := scaleBy jac (synth (spectrum k p))
def shiftBy (F : Face) (v : ℝ) : Face := fun s t => F (s+v) (t+v)
def trace (W : Weyl.Joint) (r : ℝ) : Signal := fun z => W r z.1 z.2
def imageOf (W : Weyl.Joint) (p : Bool) : Weyl.Joint :=
  fun r => shiftBy (image (trace W r) p) (3*r)
theorem Modes.matches {k : Signal} (h : Modes k) (hc : Continuous k) :
    Matches (fun s t => k (s,t)) (image k) := by
  have hh := h.second.mul jac
  rw [h.invert hc] at hh
  exact hh
theorem layer_shift (n : Bool) (F : Face) (x v : ℝ) (K : ℕ) :
    Weyl.layer n (shiftBy F v) (x-v) K = Weyl.layer n F x K := by
  refine sum_congr rfl fun d _ => tsum_congr fun p => ?_
  simp only [score,shiftBy]
  rw [show x-v-Real.log (↑(d^2):ℝ)-Real.log p.1+v =
      x-Real.log (↑(d^2):ℝ)-Real.log p.1 by ring,
    show x-v-Real.log (↑(d^2):ℝ)-Real.log p.2+v =
      x-Real.log (↑(d^2):ℝ)-Real.log p.2 by ring]
theorem relates {W : Weyl.Joint} (h : ∀ r, Modes (trace W r))
    (hc : ∀ r, Continuous (trace W r)) : Relates W (imageOf W) := by
  intro n r x K hk hbase
  unfold imageOf
  simp only [layer_shift]
  exact (h r).matches (hc r) n x K hk hbase
end
end GLPrime.Eisen.Higher.Spectral
end

-- Frequency.YDecay
section
namespace GLPrime.Eisen.Higher.GapAnalysis
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Weyl GLPrime.Eisen.Higher.Spectral
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
abbrev Test := Weyl.Joint
abbrev Triple := ℝ × ℝ × ℝ
def size (u s t : ℝ) := Real.exp (|u|+|s|+|t|)
def flat (W : Test) (x : Triple) := W x.1 x.2.1 x.2.2
theorem size_pos (u s t : ℝ) : 0 < size u s t := Real.exp_pos _
theorem size_one (u s t : ℝ) : 1 ≤ size u s t :=
  Real.one_le_exp (by positivity)
structure Fast (W : Test) : Prop where
  cont : Continuous (flat W)
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ u s t, ‖W u s t‖ * (size u s t)^40 ≤ C
def Differential (W U S T : Test) : Prop :=
  ∀ {u s t : ℝ → ℝ} {a b c x : ℝ}, HasDerivAt u a x → HasDerivAt s b x → HasDerivAt t c x →
    HasDerivAt (fun v => W (u v) (s v) (t v))
      ((a:ℂ) * U (u x) (s x) (t x) + (b:ℂ) * S (u x) (s x) (t x) +
        (c:ℂ) * T (u x) (s x) (t x)) x
def Good : ℕ → Test → Prop
  | 0, W => Fast W
  | k+1, W => Fast W ∧ ∃ U S T, Differential W U S T ∧ Good k U ∧ Good k S ∧ Good k T
variable {W : Test} {k : ℕ}
theorem Good.fast (h : Good k W) : Fast W := by
  cases k with
  | zero => exact h
  | succ _ => exact h.1
theorem Good.lower (h : Good (k+1) W) : Good k W := by
  induction k generalizing W with
  | zero => exact h.fast
  | succ _ ih =>
    obtain ⟨hf,U,S,T,hd,hu,hs,ht⟩ := h
    exact ⟨hf,U,S,T,hd,ih hu,ih hs,ih ht⟩
end
end GLPrime.Eisen.Higher.GapAnalysis
end

-- Frequency.YLinear
section
namespace GLPrime.Eisen.Higher.GapAnalysis
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Weyl GLPrime.Eisen.Higher.Spectral
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
def combine (a b c : ℂ) (F G H : Test) : Test :=
  fun u s t => a * F u s t + b * G u s t + c * H u s t
variable {F G H : Test} {k : ℕ}
theorem Fast.combine (h : Fast F) (i : Fast G) (j : Fast H) (a b c : ℂ) :
    Fast (GapAnalysis.combine a b c F G H) := by
  obtain ⟨A,hA,ha⟩ := h.bound
  obtain ⟨B,hB,hb⟩ := i.bound
  obtain ⟨C,hC,hc⟩ := j.bound
  refine ⟨((continuous_const.mul h.cont).add (continuous_const.mul i.cont)).add
    (continuous_const.mul j.cont),‖a‖*A+‖b‖*B+‖c‖*C,by positivity,fun u s t => ?_⟩
  rw [GapAnalysis.combine]
  have h₁ := (norm_add_le (a*F u s t + b*G u s t) (c*H u s t)).trans
    (add_le_add_left (norm_add_le _ _) _)
  apply (mul_le_mul_of_nonneg_right h₁ (show 0 ≤ size u s t ^ 40 from
    pow_nonneg (size_pos _ _ _).le _)).trans
  simp only [add_mul,norm_mul,mul_assoc]
  gcongr
  · exact ha _ _ _
  · exact hb _ _ _
  · exact hc _ _ _
theorem Good.combine (h : Good k F) (i : Good k G) (j : Good k H) (a b c : ℂ) :
    Good k (GapAnalysis.combine a b c F G H) := by
  induction k generalizing F G H with
  | zero => exact h.fast.combine i.fast j.fast a b c
  | succ k ih =>
    obtain ⟨hf,U,S,T,hd,hu,hs,ht⟩ := h
    obtain ⟨hg,U',S',T',hd',hu',hs',ht'⟩ := i
    obtain ⟨hh,U₁,S₁,T₁,hd₁,hu₁,hs₁,ht₁⟩ := j
    refine ⟨hf.combine hg hh a b c,_,_,_,?_,ih hu hu' hu₁,ih hs hs' hs₁,ih ht ht' ht₁⟩
    intro u s t x y z r h₁ h₂ h₃
    have h₄ := (((hd h₁ h₂ h₃).const_mul a).add
      ((hd' h₁ h₂ h₃).const_mul b)).add ((hd₁ h₁ h₂ h₃).const_mul c)
    convert h₄ using 1
    · rfl
    unfold GapAnalysis.combine
    ring
end
end GLPrime.Eisen.Higher.GapAnalysis
end

-- Frequency.YDistance
section
namespace GLPrime.Eisen.Higher.GapAnalysis
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Weyl GLPrime.Eisen.Higher.Spectral
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
theorem exp_lower {s t : ℝ} (_ : t ≤ s) :
    (s-t) * Real.exp (-s) ≤ Real.exp (-t)-Real.exp (-s) := by
  have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (s-t)) (Real.exp_pos (-s)).le
  rw [← Real.exp_add,show s-t + -s = -t by ring] at he
  linarith
theorem exp_upper {s t : ℝ} (_ : t ≤ s) :
    Real.exp (-t)-Real.exp (-s) ≤ (s-t) * Real.exp (-t) := by
  have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (t-s)) (Real.exp_pos (-t)).le
  rw [← Real.exp_add,show t-s + -t = -s by ring] at he
  linarith
theorem dist_order {s t : ℝ} (h : t ≤ s) :
    |s-t| ≤ |Real.exp (-s) - Real.exp (-t)| * Real.exp (|s|+|t|) ∧
      |Real.exp (-s) - Real.exp (-t)| ≤ |s-t| * Real.exp (|s|+|t|) := by
  have hm : Real.exp (-s) ≤ Real.exp (-t) := Real.exp_le_exp.mpr (neg_le_neg h)
  rw [abs_of_nonneg (sub_nonneg.mpr h),abs_sub_comm (Real.exp _),
    abs_of_nonneg (sub_nonneg.mpr hm)]
  constructor
  · apply le_trans _ (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (show s ≤ |s|+|t| by
      linarith [le_abs_self s,abs_nonneg t])) (sub_nonneg.mpr hm))
    rw [← div_le_iff₀ (Real.exp_pos _),div_eq_mul_inv,← Real.exp_neg]
    exact exp_lower h
  · exact (exp_upper h).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (by linarith [neg_le_abs t,abs_nonneg s])) (sub_nonneg.mpr h))
theorem dist_all (s t : ℝ) : |s-t| ≤ delta false s t * Real.exp (|s|+|t|) ∧
      delta false s t ≤ |s-t| * Real.exp (|s|+|t|) := by
  rcases le_total t s with h|h
  · exact dist_order h
  rw [abs_sub_comm,show delta false s t = delta false t s from abs_sub_comm _ _,add_comm |s|]
  exact dist_order h
theorem delta_order (n : Bool) (s t : ℝ) : delta false s t ≤ delta n s t := by
  cases n
  · exact le_rfl
  change |Real.exp (-s)-Real.exp (-t)| ≤ Real.exp (-s)+Real.exp (-t)
  simpa using abs_sub (Real.exp (-s)) (Real.exp (-t))
theorem delta_nn (n : Bool) (s t : ℝ) : 0 ≤ delta n s t := by unfold delta;split <;> positivity
theorem delta_bound (n : Bool) (s t : ℝ) : delta n s t ≤ 2 * Real.exp (|s|+|t|) := by
  have h : delta n s t ≤ delta true s t := by cases n;exact delta_order _ _ _;rfl
  refine h.trans ?_
  rw [delta,ite_eq_left rfl,two_mul]
  apply add_le_add <;> rw [Real.exp_le_exp] <;>
    linarith [neg_le_abs s,neg_le_abs t,abs_nonneg s,abs_nonneg t]
end
end GLPrime.Eisen.Higher.GapAnalysis
end

-- Frequency.YGap
section
namespace GLPrime.Eisen.Higher.GapAnalysis
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Weyl GLPrime.Eisen.Higher.Spectral
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
def direction (n : Bool) : ℝ := if n then -1 else 1
def signed (n : Bool) (s t : ℝ) := Real.exp (-s) - direction n * Real.exp (-t)
def offset (n : Bool) (r s t : ℝ) := Real.log (delta n s t) - r
def slope (n : Bool) (r s t : ℝ) :=
  Real.exp r * (direction n * Real.exp (-t)) / signed n s t
theorem signed_abs (n : Bool) (s t : ℝ) : |signed n s t| = delta n s t := by
  cases n
  · simp [signed,direction,delta]
  simp [signed,direction,delta,abs_of_pos (add_pos (Real.exp_pos _) (Real.exp_pos _))]
theorem signed_zero (n : Bool) (s t : ℝ) : signed n s t = 0 ↔ delta n s t = 0 := by
  rw [← signed_abs,abs_eq_zero]
theorem delta_zero {s t : ℝ} : delta false s t = 0 ↔ s=t := by
  simp [delta,abs_eq_zero,sub_eq_zero]
theorem delta_pos (s t : ℝ) : 0 < delta true s t := add_pos (Real.exp_pos _) (Real.exp_pos _)
variable {n : Bool} {s t : ℝ}
theorem offset_exp (h : delta n s t ≠ 0) (r : ℝ) :
    Real.exp (offset n r s t) = delta n s t * Real.exp (-r) := by
  rw [offset,sub_eq_add_neg,Real.exp_add,Real.exp_log (lt_of_le_of_ne (delta_nn _ _ _) (Ne.symm h))]
theorem size_large (h : delta n s t ≠ 0) (r : ℝ) :
    Real.exp r ≤ 2 * size (offset n r s t) s t := by
  let u := offset n r s t
  have he : Real.exp r = delta n s t * Real.exp (-u) := by
    rw [Real.exp_neg,show Real.exp u = _ from offset_exp h r,Real.exp_neg,mul_inv,
      inv_inv,← mul_assoc,mul_inv_cancel₀ h,one_mul]
  rw [he]
  apply (mul_le_mul_of_nonneg_right (delta_bound n s t) (Real.exp_pos _).le).trans
  rw [mul_assoc,← Real.exp_add,size]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [neg_le_abs u])) (by norm_num)
theorem slope_bound (h : delta n s t ≠ 0) (r : ℝ) :
    |slope n r s t| ≤ size (offset n r s t) s t := by
  have he : |direction n| = 1 := by cases n <;> simp [direction]
  have hx : Real.exp r * (delta n s t)⁻¹ = Real.exp (-offset n r s t) := by
    rw [Real.exp_neg,offset_exp h,Real.exp_neg,mul_inv,inv_inv,mul_comm]
  rw [slope,abs_div,abs_mul,abs_mul,he,one_mul,Real.abs_exp,Real.abs_exp,signed_abs,
    div_eq_mul_inv,mul_right_comm,hx,← Real.exp_add,size,Real.exp_le_exp]
  linarith [neg_le_abs (offset n r s t),neg_le_abs t,abs_nonneg s]
end
end GLPrime.Eisen.Higher.GapAnalysis
end

-- Frequency.YScale
section
namespace GLPrime.Eisen.Higher.GapAnalysis
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Weyl GLPrime.Eisen.Higher.Spectral
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
def edge (r a b : ℝ) := a+Real.exp r*b
theorem edge_gap (r a b : ℝ) : |a-edge r a b| * Real.exp (-r) = |b| := by
  rw [edge,show a-(a+Real.exp r*b) = -(Real.exp r*b) by ring,abs_neg,abs_mul,
    Real.abs_exp,mul_right_comm,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul]
theorem edge_eq (r a b : ℝ) : a = edge r a b ↔ b=0 := by
  simp [edge,eq_comm,(Real.exp_pos r).ne]
theorem nonsingular (n : Bool) (r a b : ℝ) :
    delta n a (edge r a b) = 0 ↔ n=false ∧ b=0 := by
  cases n
  · simp [delta_zero,edge_eq]
  simp [(delta_pos _ _).ne']
variable {n : Bool} {r a b : ℝ}
theorem separation (h : delta n a (edge r a b) ≠ 0) :
    |b| ≤ size (offset n r a (edge r a b)) a (edge r a b) := by
  let t := edge r a b
  have hh := (dist_all a t).1.trans (mul_le_mul_of_nonneg_right
    (delta_order n a t) (Real.exp_pos _).le)
  rw [← edge_gap r a b]
  apply (mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le).trans
  rw [mul_right_comm,← offset_exp h,← Real.exp_add,size,Real.exp_le_exp]
  linarith [le_abs_self (offset n r a t)]
theorem vanishing (h : delta false a (edge r a b) ≠ 0) :
    1 ≤ |b| * size (offset false r a (edge r a b)) a (edge r a b) := by
  let t := edge r a b
  let u := offset false r a t
  have hh := mul_le_mul_of_nonneg_right (dist_all a t).2 (Real.exp_pos (-r)).le
  rw [← offset_exp h,mul_right_comm,edge_gap] at hh
  have he := mul_le_mul_of_nonneg_left hh (Real.exp_pos (-u)).le
  rw [← Real.exp_add,show -u+offset false r a t = 0 by unfold u;ring,Real.exp_zero,
    mul_left_comm,← Real.exp_add] at he
  apply he.trans
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (show -u+(|a|+|t|) ≤ |u|+|a|+|t| by linarith [neg_le_abs u])) (abs_nonneg _)
end
end GLPrime.Eisen.Higher.GapAnalysis
end

-- Frequency.YTerm
section
namespace GLPrime.Eisen.Higher.GapAnalysis
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Weyl GLPrime.Eisen.Higher.Spectral
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
def term (n : Bool) (W : Test) (σ r : ℝ) (i j : ℕ) (a b : ℝ) :=
  let t := edge r a b
  E (σ*(a+t)) * E r ^ i * (slope n r a t:ℂ)^j * complementary n W r a t
def chamber (n : Bool) (r a b : ℝ) :=
  size (offset n r a (edge r a b)) a (edge r a b)
theorem chamber_one (n : Bool) (r a b : ℝ) : 1 ≤ chamber n r a b := size_one _ _ _
theorem term_zero {n : Bool} {r a b : ℝ} (h : delta n a (edge r a b)=0)
    (W : Test) (σ : ℝ) (i j : ℕ) : term n W σ r i j a b = 0 := by
  simp only [term,complementary,ite_eq_left h,mul_zero]
theorem tilt_bound {σ : ℝ} (h : |σ| ≤ 1) (u s t : ℝ) :
    Real.exp (σ*(s+t)) ≤ size u s t := by
  rw [size,Real.exp_le_exp]
  have hh : σ*(s+t) ≤ |s|+|t| := (le_abs_self (σ*(s+t))).trans (by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) h).trans (abs_add_le _ _))
  linarith [abs_nonneg u]
theorem term_bound {W : Test} {σ C : ℝ} (hs : |σ| ≤ 1) (hc : 0 ≤ C)
    (h : ∀ u s t, ‖W u s t‖ * (size u s t)^40 ≤ C)
    (n : Bool) (r : ℝ) {i j : ℕ} (hij : i+j ≤ 10) (a b : ℝ) :
    ‖term n W σ r i j a b‖ * chamber n r a b ^ 29 ≤ 2^10*C := by
  by_cases hz : delta n a (edge r a b)=0
  · rw [term_zero hz,norm_zero,zero_mul];positivity
  let t := edge r a b
  let u := offset n r a t
  let R := size u a t
  have hr : 1 ≤ R := size_one _ _ _
  have hr₀ : 0 ≤ R := zero_le_one.trans hr
  simp only [term,complementary,ite_eq_right hz,norm_mul,norm_pow,E_norm,norm_real,Real.norm_eq_abs]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul (tilt_bound hs u a t)
      (pow_le_pow_left₀ (Real.exp_pos _).le (size_large hz r) i)
      (by positivity) hr₀) (pow_le_pow_left₀ (abs_nonneg _) (slope_bound hz r) j)
      (by positivity) (by positivity)) (norm_nonneg _)) (pow_nonneg hr₀ 29)).trans
  change R * (2*R)^i * R^j * ‖W u a t‖ * R^29 ≤ _
  calc
    _ = 2^i * (‖W u a t‖ * R^(1+i+j+29)) := by simp only [mul_pow,pow_add,pow_one];ring
    _ ≤ 2^10 * (‖W u a t‖ * R^40) := by gcongr <;> first | omega | norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left (h u a t) (by positivity)
end
end GLPrime.Eisen.Higher.GapAnalysis
end

-- Frequency.YVanishing
section
namespace GLPrime.Eisen.Higher.GapAnalysis
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Weyl GLPrime.Eisen.Higher.Spectral
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {W : Test} {σ : ℝ} {i j : ℕ}
theorem Fast.quadratic (h : Fast W) (hs : |σ| ≤ 1) (hij : i+j ≤ 10) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r a b : ℝ, ‖term false W σ r i j a b‖ ≤ C * |b|^2 := by
  obtain ⟨C,hc,hb⟩ := h.bound
  refine ⟨2^10*C,by positivity,fun r a b => ?_⟩
  by_cases hz : delta false a (edge r a b)=0
  · rw [term_zero hz,norm_zero]; positivity
  let R := chamber false r a b
  have hu : 1 ≤ R := chamber_one _ _ _ _
  have ht : 1 ≤ |b| * R := vanishing hz
  have hh : 1 ≤ R^29 * |b|^2 := by
    rw [mul_comm]
    apply le_trans (one_le_pow₀ ht (n:=2))
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu (by norm_num)) (sq_nonneg _)
  apply (le_mul_of_one_le_right (norm_nonneg _) hh).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (term_bound hs hc hb _ _ hij a b) (sq_nonneg _)
theorem quadratic_deriv {f : ℝ → ℂ} {C : ℝ} (h : ∀ b, ‖f b‖ ≤ C*|b|^2) :
    HasDerivAt f 0 0 := by
  have hz : f 0 = 0 := norm_le_zero_iff.mp (by simpa using h 0)
  rw [hasDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro c hc
  have ht : Tendsto (fun b : ℝ => C * |b|) (𝓝 0) (𝓝 0) :=
    by simpa using (tendsto_const_nhds (x:=C) (f:=𝓝 (0:ℝ))).mul (tendsto_id.abs)
  filter_upwards [ht.eventually (gt_mem_nhds hc)] with b hb
  simp only [hz,sub_zero,smul_zero,Real.norm_eq_abs]
  apply (h b).trans
  rw [sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_of_lt hb) (abs_nonneg _)
theorem Fast.at_zero (h : Fast W) (hs : |σ| ≤ 1) (r a : ℝ) (hij : i+j ≤ 10) :
    HasDerivAt (term false W σ r i j a) 0 0 := by
  obtain ⟨_,_,hc⟩ := h.quadratic hs hij
  exact quadratic_deriv (hc r a)
end
end GLPrime.Eisen.Higher.GapAnalysis
end

-- Frequency.YContinuity
section
namespace GLPrime.Eisen.Higher.GapAnalysis
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Weyl GLPrime.Eisen.Higher.Spectral
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
theorem delta_cont (n : Bool) : Continuous (fun z : Pair => delta n z.1 z.2) := by
  cases n <;> simp only [delta,ite_true,Bool.false_eq_true,ite_false] <;> fun_prop
theorem at_ordinary (W : Test) (r a b : ℝ) :
    term false W 0 r 0 0 a b = complementary false W r a (edge r a b) := by
  simp [term,E]
variable {W : Test}
theorem Fast.across (h : Fast W) (n : Bool) (r : ℝ) :
    Continuous (Spectral.trace (complementary n W) r) := by
  refine continuous_iff_continuousAt.mpr ?_
  rintro ⟨s,t⟩
  by_cases hz : delta n s t = 0
  · cases n
    case true => exact ((delta_pos s t).ne' hz).elim
    have he := delta_zero.mp hz
    obtain ⟨C,hc,hh⟩ := h.quadratic (σ:=0) (by norm_num) (i:=0) (j:=0) (by norm_num)
    let b := fun z : Pair => (z.2-z.1)/Real.exp r
    have hb : Continuous b := by unfold b;fun_prop
    have hc' : Tendsto (fun z => C*|b z|^2) (𝓝 (s,t)) (𝓝 0) := by
      have ht : Continuous (fun z => C*|b z|^2) := by fun_prop
      simpa [b,he] using (ht.tendsto (s,t))
    have hv : Spectral.trace (complementary false W) r (s,t) = 0 := by
      simp only [Spectral.trace,complementary,ite_eq_left hz]
    rw [ContinuousAt,hv,tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun z => ?_) hc'
    have hr : edge r z.1 (b z) = z.2 := by
      unfold edge b
      rw [mul_div_cancel₀ _ (Real.exp_pos r).ne']
      ring
    rw [sub_zero]
    simpa only [at_ordinary,hr,Spectral.trace] using hh r z.1 (b z)
  let f : Pair → Triple := fun z => (offset n r z.1 z.2,z)
  have hd : ContinuousAt (fun z : Pair => delta n z.1 z.2) (s,t) := (delta_cont n).continuousAt
  have hf : ContinuousAt f (s,t) := by
    exact ((hd.log hz).sub continuousAt_const).prodMk continuousAt_id
  have he := hd.eventually_ne (y:=0) hz
  refine ((h.cont.continuousAt (x:=f (s,t))).comp hf).congr ?_
  filter_upwards [he] with z hne
  simp only [Spectral.trace,complementary,ite_eq_right hne,f,flat,offset,Function.comp_apply]
end
end GLPrime.Eisen.Higher.GapAnalysis
end

-- Frequency.YShape
section
namespace GLPrime.Eisen.Higher.GapAnalysis
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Weyl GLPrime.Eisen.Higher.Spectral
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
def cauchy (a : ℝ) : ℝ := (1+a^2)⁻¹
def weight (r : ℝ) := Real.exp (-8 * max r 0)
def cover (a b : ℝ) := cauchy a * cauchy b
theorem cauchy_pos (a : ℝ) : 0 < cauchy a := by unfold cauchy;positivity
theorem cauchy_int : Integrable cauchy := integrable_inv_one_add_sq
theorem weight_pos (r : ℝ) : 0 < weight r := Real.exp_pos _
theorem cover_pos (a b : ℝ) : 0 < cover a b := mul_pos (cauchy_pos _) (cauchy_pos _)
theorem weight_bound {r u s t : ℝ} (h : Real.exp r ≤ 2*size u s t) :
    (weight r)⁻¹ ≤ (2*size u s t)^8 := by
  have he : Real.exp (max r 0) ≤ 2 * size u s t := by
    rcases le_total 0 r with h₁|h₁
    · rwa [max_eq_left h₁]
    rw [max_eq_right h₁,Real.exp_zero]
    linarith [size_one u s t]
  rw [weight,← Real.exp_neg,neg_mul,neg_neg,show (8:ℝ)=↑(8:ℕ) by norm_num,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le he _
theorem cost_cauchy {a R : ℝ} (hr : 1 ≤ R) (ha : |a| ≤ R) :
    (cauchy a)⁻¹ ≤ 2*R^2 := by
  rw [cauchy,inv_inv,two_mul]
  have hh := pow_le_pow_left₀ (abs_nonneg a) ha 2
  rw [sq_abs] at hh
  exact add_le_add (one_le_pow₀ hr) hh
theorem at_chamber {n : Bool} {r a b : ℝ} (h : delta n a (edge r a b) ≠ 0) :
    (weight r * cover a b)⁻¹ ≤ 2^10 * chamber n r a b ^ 29 := by
  let R := chamber n r a b
  have hr : 1 ≤ R := chamber_one _ _ _ _
  have ha : |a| ≤ R := by
    apply le_trans (show |a| ≤ Real.exp |a| by linarith [Real.add_one_le_exp |a|])
    unfold R chamber size
    rw [Real.exp_le_exp]
    linarith [abs_nonneg (offset n r a (edge r a b)),abs_nonneg (edge r a b)]
  have hw := weight_bound (u:=offset n r a (edge r a b)) (s:=a) (t:=edge r a b) (size_large h r)
  have hr' : 0 ≤ R := zero_le_one.trans hr
  have hb : |b| ≤ R := separation h
  have h₁ := cauchy_pos a
  have h₂ := cauchy_pos b
  rw [cover,mul_inv,mul_inv]
  apply (mul_le_mul hw (mul_le_mul (cost_cauchy hr ha) (cost_cauchy hr hb)
    (by positivity) (by positivity)) (by positivity) (pow_nonneg (mul_nonneg (by norm_num) hr') _)).trans
  change (2*R)^8 * (2*R^2 * (2*R^2)) ≤ 2^10*R^29
  rw [show (2*R)^8 * (2*R^2 * (2*R^2)) = 2^10*R^12 by ring]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (by norm_num)) (by norm_num)
end
end GLPrime.Eisen.Higher.GapAnalysis
end

-- Frequency.YCovers
section
namespace GLPrime.Eisen.Higher.GapAnalysis
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Weyl GLPrime.Eisen.Higher.Spectral
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
def sectionAt (n : Bool) (W : Test) (σ : ℝ) (i j : ℕ) : Test :=
  fun r => term n W σ r i j
structure Covered (F : Test) (C : ℝ) : Prop where
  nn : 0 ≤ C
  meas : ∀ r, Measurable (Function.uncurry (F r))
  le : ∀ r a b, ‖F r a b‖ ≤ C * weight r * cover a b
variable {W : Test} {σ : ℝ} {i j : ℕ}
theorem section_meas (h : Fast W) (n : Bool) (σ r : ℝ) (i j : ℕ) :
    Measurable (Function.uncurry (sectionAt n W σ i j r)) := by
  have hm := (h.across n r).measurable.comp
    (show Measurable (fun z : Pair => (z.1,edge r z.1 z.2)) by unfold edge;fun_prop)
  unfold Function.uncurry sectionAt term
  dsimp only
  refine Measurable.mul ?_ hm
  unfold E slope signed edge
  fun_prop
theorem Fast.covered (h : Fast W) (n : Bool) (hs : |σ| ≤ 1) (hij : i+j ≤ 10) :
    ∃ C, Covered (sectionAt n W σ i j) C := by
  obtain ⟨C,hc,hb⟩ := h.bound
  refine ⟨2^10*(2^10*C),by positivity,fun r => section_meas h n σ r i j,fun r a b => ?_⟩
  have hw := weight_pos r
  have hp := cover_pos a b
  rw [sectionAt]
  by_cases hz : delta n a (edge r a b) = 0
  · rw [term_zero hz,norm_zero]; positivity
  rw [mul_assoc (2^10*(2^10*C)),← div_le_iff₀ (mul_pos hw hp),div_eq_mul_inv]
  apply (mul_le_mul_of_nonneg_left (at_chamber hz) (norm_nonneg _)).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (term_bound hs hc hb _ _ hij a b) (by positivity)
theorem cover_integrable : Integrable (Function.uncurry cover) := by
  rw [Measure.volume_eq_prod]
  exact cauchy_int.mul_prod cauchy_int
theorem Covered.integrable {C : ℝ} (h : Covered W C) (r : ℝ) :
    Integrable (Function.uncurry (W r)) :=
  (cover_integrable.const_mul _).mono' (h.meas r).aestronglyMeasurable
    (.of_forall fun ⟨a,b⟩ => h.le r a b)
end
end GLPrime.Eisen.Higher.GapAnalysis
end

-- Frequency.YDeriv
section
namespace GLPrime.Eisen.Higher.GapAnalysis
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Weyl GLPrime.Eisen.Higher.Spectral
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {n : Bool} {s t : ℝ → ℝ} {A B r x : ℝ}
theorem signed_deriv (h : delta n (s x) (t x) ≠ 0)
    (hs : HasDerivAt s A x) (ht : HasDerivAt t (A+Real.exp r*B) x) :
    HasDerivAt (fun v => signed n (s v) (t v))
      (signed n (s x) (t x) * (-A+slope n r (s x) (t x)*B)) x := by
  have hn := mt (signed_zero n (s x) (t x)).mp h
  have hh := hs.neg.exp.sub (ht.neg.exp.const_mul (direction n))
  convert hh using 1
  · rfl
  rw [slope,mul_add,← mul_assoc,mul_div_cancel₀ _ hn,signed]
  simp only [Pi.neg_apply]
  ring
theorem offset_deriv (h : delta n (s x) (t x) ≠ 0)
    (hs : HasDerivAt s A x) (ht : HasDerivAt t (A+Real.exp r*B) x) :
    HasDerivAt (fun v => offset n r (s v) (t v))
      (-A+slope n r (s x) (t x)*B) x := by
  have hn := mt (signed_zero n (s x) (t x)).mp h
  have hh := ((signed_deriv h hs ht).log hn).sub_const r
  simp only [offset,← signed_abs,Real.log_abs]
  simpa only [mul_div_cancel_left₀ _ hn] using hh
theorem slope_deriv (h : delta n (s x) (t x) ≠ 0)
    (hs : HasDerivAt s A x) (ht : HasDerivAt t (A+Real.exp r*B) x) :
    HasDerivAt (fun v => slope n r (s v) (t v))
      ((-(Real.exp r)-slope n r (s x) (t x))*B * slope n r (s x) (t x)) x := by
  have hn := mt (signed_zero n (s x) (t x)).mp h
  have hu := (ht.neg.exp.const_mul (direction n)).const_mul (Real.exp r)
  convert hu.div (signed_deriv h hs ht) hn using 1
  · rfl
  unfold slope
  field_simp
  simp only [Pi.neg_apply]
  ring
end
end GLPrime.Eisen.Higher.GapAnalysis
end

-- Frequency.YAlong
section
namespace GLPrime.Eisen.Higher.GapAnalysis
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Weyl GLPrime.Eisen.Higher.Spectral
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
def multiplierAt (n : Bool) (σ r : ℝ) (i j : ℕ) (s t : ℝ) :=
  E (σ*(s+t)) * E r ^ i * (slope n r s t:ℂ)^j
variable {n : Bool} {s t : ℝ → ℝ} {A B r x : ℝ}
theorem slope_pow {k : ℝ → ℝ} {D : ℝ} (h : HasDerivAt k (D*k x) x) (j : ℕ) :
    HasDerivAt (fun v => (k v:ℂ)^j) (((j:ℂ) * D) * (k x:ℂ)^j) x := by
  cases j with
  | zero => simpa using hasDerivAt_const x (1:ℂ)
  | succ j =>
    convert (h.ofReal_comp.pow (j+1)) using 1
    rw [Nat.add_sub_cancel,ofReal_mul,pow_succ]
    ring
theorem multiplier_deriv (h : delta n (s x) (t x) ≠ 0)
    (hs : HasDerivAt s A x) (ht : HasDerivAt t (A+Real.exp r*B) x)
    (σ : ℝ) (i j : ℕ) :
    HasDerivAt (fun v => multiplierAt n σ r i j (s v) (t v))
      (multiplierAt n σ r i j (s x) (t x) *
        ((↑(σ*(A+(A+Real.exp r*B))):ℂ) +
        (j:ℂ)*↑((-(Real.exp r)-slope n r (s x) (t x))*B))) x := by
  have hh := (((hs.add ht).const_mul σ).exp.ofReal_comp.mul_const (E r^i)).mul
    (slope_pow (slope_deriv h hs ht) j)
  convert hh using 1
  · rfl
  simp only [multiplierAt,E,Pi.add_apply,ofReal_mul]
  ring
theorem complementary_deriv {W U S T : Test} (hd : Differential W U S T)
    (h : delta n (s x) (t x) ≠ 0)
    (hs : HasDerivAt s A x) (ht : HasDerivAt t (A+Real.exp r*B) x) :
    HasDerivAt (fun v => complementary n W r (s v) (t v))
      (↑(-A+slope n r (s x) (t x)*B) * complementary n U r (s x) (t x) +
       ↑A * complementary n S r (s x) (t x) +
       ↑(A+Real.exp r*B) * complementary n T r (s x) (t x)) x := by
  have hn : ContinuousAt (fun v => delta n (s v) (t v)) x :=
    ((delta_cont n).continuousAt (x:=(s x,t x))).comp (f:=fun v => (s v,t v))
      (hs.continuousAt.prodMk ht.continuousAt)
  have hh := hd (offset_deriv h hs ht) hs ht
  simp only [complementary,ite_eq_right h,offset] at hh ⊢
  refine hh.congr_of_eventuallyEq ?_
  filter_upwards [hn.eventually_ne h] with v hv
  rw [ite_eq_right hv]
end
end GLPrime.Eisen.Higher.GapAnalysis
end

-- Frequency.YRow
section
namespace GLPrime.Eisen.Higher.GapAnalysis
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Weyl GLPrime.Eisen.Higher.Spectral
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
def nextRow (σ : ℝ) (W U S T : Test) :=
  combine (2*σ) (-1) 1 W U (combine 1 1 0 S T W)
variable {W U S T : Test} {n : Bool} {a b : ℝ}
theorem row_edge (r a b : ℝ) : HasDerivAt (fun v => edge r v b)
    (1+Real.exp r*0) a := by
  simpa [edge] using (hasDerivAt_id' a).add_const (Real.exp r*b)
theorem row_deriv (hd : Differential W U S T) (n : Bool) (σ r a b : ℝ) (i j : ℕ) :
    HasDerivAt (fun v => term n W σ r i j v b) (term n (nextRow σ W U S T) σ r i j a b) a := by
  by_cases hz : delta n a (edge r a b) = 0
  · obtain ⟨rfl,rfl⟩ := (nonsingular _ _ _ _).mp hz
    have hh (W : Test) (v : ℝ) : term false W σ r i j v 0 = 0 :=
      term_zero ((nonsingular _ _ _ _).mpr ⟨rfl,rfl⟩) _ _ _ _
    simp only [hh]
    exact hasDerivAt_const _ _
  have ha := hasDerivAt_id' a
  have hb := row_edge r a b
  have hh := (multiplier_deriv (s:=fun v => v) (t:=fun v => edge r v b)
      hz ha hb σ i j).mul (complementary_deriv (s:=fun v => v) (t:=fun v => edge r v b) hd hz ha hb)
  convert hh using 1
  · rfl
  simp only [term,multiplierAt,complementary,ite_eq_right hz,nextRow,combine]
  simp
  ring
theorem nextRow_good {k : ℕ} (hw : Good k W) (hu : Good k U) (hs : Good k S) (ht : Good k T)
    (σ : ℝ) : Good k (nextRow σ W U S T) :=
  hw.combine hu (hs.combine ht hw _ _ _) _ _ _
end
end GLPrime.Eisen.Higher.GapAnalysis
end

-- Frequency.YColumn
section
namespace GLPrime.Eisen.Higher.GapAnalysis
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Weyl GLPrime.Eisen.Higher.Spectral
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
def nextCol (σ : ℝ) (j : ℕ) (W T : Test) := combine (σ - (j:ℂ)) 1 0 W T W
def nextSlope (j : ℕ) (W U : Test) := combine (-(j:ℂ)) 1 0 W U W
variable {W U S T : Test} {σ : ℝ} {i j : ℕ}
theorem column_edge (r a b : ℝ) : HasDerivAt (edge r a)
    (0+Real.exp r*1) b := by
  rw [zero_add]
  exact (((hasDerivAt_id' b).const_mul (Real.exp r)).const_add a)
theorem column_deriv (hw : Fast W) (hd : Differential W U S T) (hs : |σ| ≤ 1)
    (hij : i+j ≤ 10) (n : Bool) (r a b : ℝ) :
    HasDerivAt (term n W σ r i j a)
      (term n (nextCol σ j W T) σ r (i+1) j a b +
       term n (nextSlope j W U) σ r i (j+1) a b) b := by
  by_cases hz : delta n a (edge r a b)=0
  · rw [term_zero hz,term_zero hz,zero_add]
    obtain ⟨rfl,rfl⟩ := (nonsingular _ _ _ _).mp hz
    exact hw.at_zero hs _ _ hij
  have ha := hasDerivAt_const b a
  have hb := column_edge r a b
  have hh := (multiplier_deriv (s:=fun _ => a) (t:=edge r a)
      hz ha hb σ i j).mul (complementary_deriv (s:=fun _ => a) (t:=edge r a) hd hz ha hb)
  convert hh using 1
  · rfl
  simp only [term,multiplierAt,complementary,ite_eq_right hz,nextCol,nextSlope,combine,
    E,pow_succ,ofReal_zero,ofReal_mul,ofReal_neg,ofReal_sub,
    zero_add,zero_mul,mul_one,one_mul,add_zero,neg_zero]
  ring
theorem nextCol_good {k : ℕ} (hw : Good k W) (ht : Good k T) (σ : ℝ) (j : ℕ) :
    Good k (nextCol σ j W T) := hw.combine ht hw _ _ _
theorem nextSlope_good {k : ℕ} (hw : Good k W) (hu : Good k U) (j : ℕ) :
    Good k (nextSlope j W U) := hw.combine hu hw _ _ _
end
end GLPrime.Eisen.Higher.GapAnalysis
end

-- Frequency.YFourier
section
namespace GLPrime.Eisen.Higher.GapAnalysis
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Weyl GLPrime.Eisen.Higher.Spectral
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
def mode (F : Face) (u v : ℝ) (z : Pair) :=
  F z.1 z.2 * wave u z.1 * wave v z.2
def four (F : Face) (u v : ℝ) := ∫ z, mode F u v z
theorem mode_norm (F : Face) (u v : ℝ) (z : Pair) :
    ‖mode F u v z‖ = ‖F z.1 z.2‖ := by simp [mode,wave_norm]
theorem times_wave {f : ℝ → ℂ} (hf : Integrable f) (u : ℝ) : Integrable (f * wave u) := by
  refine hf.norm.mono' (hf.aestronglyMeasurable.mul (wave_cont u).aestronglyMeasurable) ?_
  exact .of_forall fun a => by rw [Pi.mul_apply,norm_mul,wave_norm,mul_one]
theorem parts {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g)
    (h : ∀ a, HasDerivAt f (g a) a) (u : ℝ) :
    (∫ a, f a * wave u a) * (u*I) = -(∫ a, g a * wave u a) := by
  have hi : Integrable (f * fun a => wave u a * (u*I)) :=
    by simpa only [Pi.mul_apply,mul_assoc] using! (times_wave hf u).mul_const (u*I)
  have hh := integral_mul_deriv_eq_deriv_mul_of_integrable (fun a _ => h a)
    (fun a _ => wave_diff u a) hi (times_wave hg u) (times_wave hf u)
  simpa only [← mul_assoc,integral_mul_const] using hh
variable {F : Test} {C : ℝ}
theorem Covered.mode_int (h : Covered F C) (r u v : ℝ) : Integrable (mode (F r) u v) := by
  have hm : Measurable (mode (F r) u v) :=
    ((h.meas r).mul ((wave_cont u).measurable.comp measurable_fst)).mul
      ((wave_cont v).measurable.comp measurable_snd)
  exact (h.integrable r).norm.mono' hm.aestronglyMeasurable (.of_forall fun z =>
    (mode_norm _ _ _ _).le)
theorem Covered.row_int (h : Covered F C) (r b : ℝ) : Integrable (fun a => F r a b) := by
  have hm := (h.meas r).comp (show Measurable (fun a : ℝ => (a,b)) by fun_prop)
  refine ((cauchy_int.mul_const (cauchy b)).const_mul (C*weight r)).mono'
    hm.aestronglyMeasurable ?_
  exact .of_forall fun a => h.le r a b
theorem Covered.col_int (h : Covered F C) (r a : ℝ) : Integrable (F r a) := by
  have hm := (h.meas r).comp (show Measurable (fun b : ℝ => (a,b)) by fun_prop)
  refine ((cauchy_int.const_mul (cauchy a)).const_mul (C*weight r)).mono'
    hm.aestronglyMeasurable ?_
  exact .of_forall fun b => h.le r a b
end
end GLPrime.Eisen.Higher.GapAnalysis
end

end Ogp01AnglesTypicalProof
