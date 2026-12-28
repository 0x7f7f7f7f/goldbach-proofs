import Conjectures.Goldbach.Ogp01AnglesFixed.Book008PrimeMass
import Conjectures.Goldbach.Ogp01AnglesFixed.Book011Series
import Conjectures.Goldbach.Ogp01AnglesFixed.Book017Hecke
import Conjectures.Goldbach.Ogp01AnglesFixed.Book025Delta
import Conjectures.Goldbach.Ogp01AnglesFixed.Book026Climb
-- SPDX-License-Identifier: Apache-2.0

namespace Ogp01AnglesFixedProof

-- Box.Moment
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Box
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP Complex
open Real (log)
variable {ξ : DirichletCharacter ℂ N} {f g : ℕ → ℂ} {r : ℕ}
variable {X Y T D E R H K B U M W c η ε ρ θ α β : ℝ}
variable {S T : Finset ℕ} {F G : ℕ → ℂ} {b' : ℤ}
open Adjoint (A weights)
open GLPrime.Line.Series (divisor_summable divisor_bound)
open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux (tau)
def clean (P : ℕ) (k : ℕ) (f : ℕ → ℂ) (n : ℕ) :=
  if n.Coprime P then (A k f n)^2 else 0
def regular (P : ℕ) (k : ℕ) (f : ℕ → ℂ) :=
  ∀ p : ℕ, p.Prime → p.Coprime P → ∀ i : ℕ, wt k f (p^i) ≤ (i+1:ℝ)^2
lemma regular_exists (hf : Form N k ξ f) :
    ∃ P : ℕ, 0 < P ∧ N ∣ P ∧ 4 ∣ P ∧ regular P k f := by
  obtain ⟨B,hB⟩ := hf.ramanujan
  refine ⟨N*(4*B.factorial),mul_pos hf.level (mul_pos (by decide) (Nat.factorial_pos _)),
    dvd_mul_right _ _,dvd_mul_of_dvd_right (dvd_mul_right _ _) _,fun p hp hc i =>
    hB p ?_ hp i⟩
  by_contra! h
  exact (hp.coprime_iff_not_dvd.mp hc) (dvd_mul_of_dvd_right
    (dvd_mul_of_dvd_right (Nat.dvd_factorial hp.pos h.le) _) _)
lemma clean_bound (hf : Form N k ξ f) (hP : regular P k f) :
    ∀ n, ‖clean P k f n‖ ≤ tau n ^ 6 := by
  refine divisor_bound ?_ ?_ ?_
  · simp [clean,A,LSeries.convolution_map_zero]
  · intro m n hm
    simp only [clean,Nat.coprime_mul_iff_left,Periodic.A_mul k f hf hm]
    rw [mul_pow]
    split_ifs <;> grind
  intro p hp i
  by_cases hi : i = 0
  · simp [hi,clean,Periodic.A_one k f hf]
  rw [clean]
  split
  next hu =>
    have hc := Nat.Coprime.of_dvd_left (dvd_pow_self _ hi) hu
    have he : ∀ i : ℕ, ‖A k f (p^i)‖ ≤ (i+1:ℝ)^3 := by
      intro j
      induction j with
      | zero => simp [Periodic.A_one k f hf]
      | succ j ih =>
        rw [Periodic.A_step k f hp j]
        refine (norm_sub_le _ _).trans ?_
        rw [weights,Complex.norm_real,Real.norm_of_nonneg (wt_nonneg _)]
        refine (add_le_add (hP p hp hc (j+1)) ih).trans ?_
        push_cast
        nlinarith [Nat.cast_nonneg (α:=ℝ) j]
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) (he i) 2).trans_eq (by ring)
  rw [norm_zero]
  positivity
end GLPrime.Eisen.Box
end
end

-- Climb.Local
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Climb
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP
open DirichletCharacter
open General (combine combine_nat)
variable {B : ℕ} [NeZero B] [NeZero q] [NeZero Q]
  {β : DirichletCharacter ℂ B} {ψ : DirichletCharacter ℂ q} {ξ : DirichletCharacter ℂ N}
open Real (log exp)
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Adjoint (params A mark conductor)
open Quartic (spectrum orthogonal marked_sum)
variable {f g v : ℕ → ℂ} {h : ℕ → ℝ} {S : Finset ℕ}
variable {X Y T D E R H K U M C c η ε ρ θ δ : ℝ}
variable (β : DirichletCharacter ℂ B) (k : ℕ) (f : ℕ → ℂ)
lemma local_weight (hv : Growth ρ v) (hd : 2*ρ < 1+δ) (hp : p.Prime) :
    Summable (fun i : ℕ => weight δ v (p^i)) := by
  obtain ⟨D,hD,he⟩ := hv
  have hh : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have ht : (p:ℝ)^(2*ρ-(1+δ)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hh (by linarith)
  apply Summable.of_nonneg_of_le (fun n => weight_nn _ _ _) _ <|
    (summable_geometric_of_lt_one (by positivity) ht).mul_left (D^2)
  intro i
  have hi : 0 < p^i := pow_pos hp.pos i
  have hr : (0:ℝ) < (p^i:ℕ) := by positivity
  rw [weight]
  refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
    (he _ hi) 2) (by positivity : 0 ≤ ((p^i:ℕ):ℝ)^(1+δ))).trans_eq ?_
  rw [mul_pow,← Real.rpow_mul_natCast hr.le,Nat.cast_ofNat,mul_div_assoc,
    ← Real.rpow_sub hr,mul_comm ρ,Nat.cast_pow,← Real.rpow_natCast_mul (by positivity),
    ← Real.rpow_mul_natCast (by positivity),mul_comm (i:ℝ)]
omit [NeZero B] in
lemma clean_energy (hf : Form N k ξ f) (hr : Box.regular P k f) (hd : 0 < δ) :
    Summable (restrict P (weight δ (mark β (A k f)))) := by
  have hv := (GLPrime.Line.Series.divisor_summable (Box.clean_bound hf hr)
    (show 1 < ((1+δ:ℝ):ℂ).re by simpa)).norm
  refine Summable.of_nonneg_of_le (restricted (weight_nn _ _) _) (fun n => ?_) hv
  by_cases hn : n = 0
  · simp [hn,restrict,weight,Adjoint.mark_zero]
  rw [LSeries.norm_term_eq,ite_eq_right hn,Complex.ofReal_re,Box.clean,restrict]
  split
  · rw [norm_pow,weight]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
      (Adjoint.mark_norm β _ n) 2) (by positivity)
  simp
omit [NeZero B] in
lemma coeff_mul (hf : Form N k ξ f) (i j : ℕ) (h : i.Coprime j) :
    mark β (A k f) (i*j) = mark β (A k f) i * mark β (A k f) j := by
  simp only [mark,Periodic.A_mul k f hf h,Nat.cast_mul,map_mul]
  ring
omit [NeZero B] in
theorem energy_of_growth (hf : Form N k ξ f) (hd : 0 < δ)
    (hg : Growth ρ (mark β (A k f))) (hh : 2*ρ < 1+δ) :
    Energy δ (mark β (A k f)) := by
  obtain ⟨P,hP,_,_,hr⟩ := Box.regular_exists hf
  exact restore (weight_nn _ _) (by simp [weight,Adjoint.mark_zero])
    (weight_mul _ (coeff_mul β k f hf)) (fun _ hp => local_weight hg hh hp)
    hP (clean_energy β k f hf hr hd)
end GLPrime.Eisen.Climb
end
end

-- Climb.Initial
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Hybrid
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP
open DirichletCharacter
variable {B : ℕ} [NeZero B] [NeZero q] [NeZero Q]
  {β : DirichletCharacter ℂ B} {ψ : DirichletCharacter ℂ q} {ξ : DirichletCharacter ℂ N}
open Real (log exp)
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Adjoint (params A mark conductor)
variable {f g v : ℕ → ℂ} {h : ℕ → ℝ} {S : Finset ℕ}
variable {X Y T D E R H K U M C c η ε ρ θ δ : ℝ}
variable (β : DirichletCharacter ℂ B) (k : ℕ) (f : ℕ → ℂ)
open GLPrime.Line.Series (Saving count)
variable {k : ℕ} {L : ℕ} {ξ₀ : DirichletCharacter ℂ L} {c₀ : ℕ → ℂ}
lemma has_saving (hc : Form L k ξ₀ c₀) (hn : ¬HolShift.HasCM c₀)
    [NeZero P] (β : DirichletCharacter ℂ P) :
    ∃ η D : ℝ, η ≤ 1/4 ∧ Saving (mark β (Adjoint.A k c₀)) 0 η D := by
  obtain ⟨η,D,j,hη,hη',hD,he⟩ := Periodic.periodic hc hn
  refine ⟨η,D*(P:ℝ)^j,hη',hη,by linarith,by rw [norm_zero];positivity,fun n _ => ?_⟩
  have hv : Finset.Icc 1 n = Finset.Ioc 0 n := by
    ext x; simp;omega
  simpa only [GLPrime.Line.Series.count,hv,zero_mul,sub_zero,mark,Periodic.evaluate]
    using he P (NeZero.pos P) β β.norm_le_one n
end GLPrime.Eisen.Hybrid
end
end

-- Climb.Iteration
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Climb
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP
open DirichletCharacter
open General (combine combine_nat)
variable {B : ℕ} [NeZero B] [NeZero q] [NeZero Q]
  {β : DirichletCharacter ℂ B} {ψ : DirichletCharacter ℂ q} {ξ : DirichletCharacter ℂ N}
open Real (log exp)
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Adjoint (params A mark conductor)
open Quartic (spectrum orthogonal marked_sum)
variable {f g v : ℕ → ℂ} {h : ℕ → ℝ} {S : Finset ℕ}
variable {X Y T D E R H K U M C c η ε ρ θ δ : ℝ}
variable (β : DirichletCharacter ℂ B) (k : ℕ) (f : ℕ → ℂ)
open GLPrime.Line.Series (Saving count)
lemma from_power (hs : Saving v 0 η D) : Growth (1-η) v := by
  have hd := hs.nn
  have hh (m : ℕ) : ‖count v m‖ ≤ D*(m:ℝ)^(1-η) := by
    by_cases hm : m = 0
    · simp only [count,hm,Icc_eq_empty_of_lt (by decide : 0 < (1:ℕ)),sum_empty,norm_zero]
      positivity
    simpa using hs.bound m (Nat.pos_of_ne_zero hm)
  refine ⟨D+D+1,by positivity,fun n hn => ?_⟩
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h : ‖count v i‖ ≤ D*((i+1:ℕ):ℝ)^(1-η) := (hh i).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
      (Nat.cast_le.mpr i.le_succ) (sub_nonneg.mpr hs.small)) hd)
  rw [show v (i+1) = count v (i+1) - count v i by
    unfold count;rw [sum_Icc_succ_top (by omega)];abel]
  refine (norm_sub_le _ _).trans ((add_le_add (hh (i+1)) h).trans ?_)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
variable {β k f}
lemma step (hf : Form N k ξ f) (hb : Base N B β) (hd : 0 < δ) (hu : δ < 1)
    (h : Energy δ (mark β⁻¹ (A k f))) :
    Energy (δ*(7/8)) (mark β⁻¹ (A k f)) :=
  energy_of_growth _ _ _ hf (by positivity) (extraction hf hb hd hu h) (by linarith)
lemma iteration (hf : Form N k ξ f) (hb : Base N B β) (hn : ¬HolShift.HasCM f)
    (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ δ < ε ∧ Energy δ (mark β⁻¹ (A k f)) := by
  obtain ⟨η,D,hη,hs⟩ := Hybrid.has_saving hf hn β⁻¹
  have hp := hs.pos
  have hh : 0 < 1-η := by linarith
  let d := fun j : ℕ => (1-η)*(7/8:ℝ)^j
  have h (j : ℕ) : 0 < d j ∧ d j < 1 ∧ Energy (d j) (mark β⁻¹ (A k f)) := by
    induction j with
    | zero =>
      rw [show d 0 = 1-η by simp [d]]
      exact ⟨hh,by linarith,energy_of_growth _ _ _ hf hh (from_power hs) (by linarith)⟩
    | succ j ih =>
      have he : d (j+1) = d j * (7/8) := by dsimp [d];rw [pow_succ,mul_assoc]
      rw [he]
      exact ⟨mul_pos ih.1 (by norm_num),by linarith [ih.2.1],step hf hb ih.1 ih.2.1 ih.2.2⟩
  have ht : Tendsto d atTop (𝓝 0) := by
    simpa [d] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 7/8) (by norm_num)).const_mul (1-η)
  obtain ⟨j,hj⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  exact ⟨d j,(h j).1,(h j).2.1,hj,(h j).2.2⟩
theorem final_growth (hf : Form N k ξ f) (hb : Base N B β) (hn : ¬HolShift.HasCM f)
    (hε : 0 < ε) :
    Growth (1/2+ε) (mark β⁻¹ (A k f)) := by
  obtain ⟨δ,hd,hu,hv,hh⟩ := iteration hf hb hn hε
  obtain ⟨D,hD,he⟩ := extraction hf hb hd hu hh
  refine ⟨D,hD,fun n h => (he n h).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast h : (1:ℝ) ≤ n) (by linarith)) hD.le
end GLPrime.Eisen.Climb
end
end

-- Climb.Powers
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Climb
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP
open DirichletCharacter
open General (combine combine_nat)
variable {B : ℕ} [NeZero B] [NeZero q] [NeZero Q]
  {β : DirichletCharacter ℂ B} {ψ : DirichletCharacter ℂ q} {ξ : DirichletCharacter ℂ N}
open Real (log exp)
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Adjoint (params A mark conductor)
open Quartic (spectrum orthogonal marked_sum)
variable {f g v : ℕ → ℂ} {h : ℕ → ℝ} {S : Finset ℕ}
variable {X Y T D E R H K U M C c η ε ρ θ δ : ℝ}
open HolShift (absolute absolute_nn HasCM)
open GLPrime.Local
def AtPrime (ρ : ℝ) (p : ℕ) (v : ℕ → ℂ) : Prop :=
  ∃ D : ℝ, 0 < D ∧ ∀ i : ℕ, ‖v (p^i)‖ ≤ D * ((p^i:ℕ):ℝ)^ρ
omit [NeZero B] in
lemma AtPrime.of_growth (hg : Growth ρ (mark β v)) (hp : p.Prime) (he : ¬ p ∣ B) :
    AtPrime ρ p v := by
  obtain ⟨D,hD,hd⟩ := hg
  refine ⟨D,hD,fun i => ?_⟩
  have hu := (ZMod.isUnit_iff_coprime (p^i) B).mpr ((hp.coprime_iff_not_dvd.mpr he).pow_left i)
  have h := hd _ (pow_pos hp.pos i)
  have ht : ‖β (p^i:ℕ)‖ = 1 := β.unit_norm_eq_one hu.unit
  rwa [mark,norm_mul,ht,mul_one] at h
lemma unramified_adjoint (hf : Form N k ξ f) (hn : ¬HasCM f) (hp : p.Prime)
    (hd : ¬ p ∣ N) (hε : 0 < ε) : AtPrime (1/2+ε) p (A k f) := by
  obtain ⟨B,hB,hb,β,hβ⟩ := base_exists hf.level hp hd
  let _ : NeZero B := ⟨hB.ne'⟩
  exact AtPrime.of_growth (final_growth hf hβ hn hε) hp hb
lemma monotone_power (hp : p.Prime) (hρ : 0 ≤ ρ) (j : ℕ) :
    ((p^j:ℕ):ℝ)^ρ ≤ ((p^(j+1):ℕ):ℝ)^ρ :=
  Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr
    (Nat.pow_le_pow_right hp.pos (Nat.le_succ _))) hρ
lemma unramified (hf : Form N k ξ f) (hn : ¬HasCM f) (hp : p.Prime)
    (hd : ¬ p ∣ N) (hε : 0 < ε) : AtPrime (1/4+ε) p (normalized k f) := by
  obtain ⟨D,hD,ht⟩ := unramified_adjoint hf hn hp hd (show 0 < 2*ε by positivity)
  have hh (i : ℕ) : ‖normalized k f (p^i)‖^2 ≤
      (2*D+1) * ((p^i:ℕ):ℝ)^(1/2+2*ε) := by
    cases i with
    | zero =>
      simp [normalized,hf.one]
      linarith
    | succ j =>
      have he := Periodic.A_step k f hp j
      have hv := norm_add_le (A k f (p^(j+1))) (A k f (p^j))
      conv_lhs at hv => rw [he,sub_add_cancel,Adjoint.weights,Complex.norm_real,Real.norm_of_nonneg (wt_nonneg _)]
      refine hv.trans ((add_le_add (ht (j+1)) ((ht j).trans (mul_le_mul_of_nonneg_left
        (monotone_power hp (by positivity) j) hD.le))).trans ?_)
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  refine ⟨√(2*D+1),by positivity,fun i => ?_⟩
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),← Real.rpow_mul_natCast (by positivity),
    show (1/4+ε)*((2:ℕ):ℝ) = 1/2+2*ε by push_cast;ring]
  exact hh i
end GLPrime.Eisen.Climb
end
end

-- Climb.Quarter
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Climb
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP
open DirichletCharacter
open General (combine combine_nat)
variable {B : ℕ} [NeZero B] [NeZero q] [NeZero Q]
  {β : DirichletCharacter ℂ B} {ψ : DirichletCharacter ℂ q} {ξ : DirichletCharacter ℂ N}
open Real (log exp)
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Adjoint (params A mark conductor)
open Quartic (spectrum orthogonal marked_sum)
variable {f g v : ℕ → ℂ} {h : ℕ → ℝ} {S : Finset ℕ}
variable {X Y T D E R H K U M C c η ε ρ θ δ : ℝ}
open HolShift (absolute absolute_nn HasCM)
open GLPrime.Local
lemma linear_bound (hp : p.Prime) (hρ : 0 < ρ)
    (hv : ∀ i : ℕ, ‖v (p^i)‖ ≤ i+1) : AtPrime ρ p v := by
  obtain ⟨D,hD,hd⟩ := GLPrime.Registry.AllLevel.small_tau hρ
  refine ⟨D,hD,fun i => (hv i).trans ?_⟩
  have ht := hd (p^i) (pow_pos hp.pos i)
  rwa [Conjectures.Goldbach.Ogp12DiagonalWeighted_aux.tau,Nat.divisors_prime_pow hp,
    card_map,card_range,Nat.cast_add,Nat.cast_one] at ht
lemma ordinary (hf : Form N k ξ f) (hp : p.Prime) (hd : ¬ p ∣ N) (hε : 0 < ε) :
    AtPrime (1/4+ε) p (normalized k f) := by
  by_cases hn : HasCM f
  · exact linear_bound hp (by positivity) (GLPrime.Registry.cm_local hf hn hp)
  exact unramified hf hn hp hd hε
omit [NeZero Q] in
lemma rescale (hf : Form N k ξ f) (hg : Form Q k χ g) (hp : p.Prime) (hd : p ∣ N)
    (hs : f p + z = g p) (hm : f p * z = χ p * (p:ℂ)^(k-1)) (j : ℕ) :
    normalized k f (p^(j+1)) = normalized k g (p^(j+1)) -
      z/((p:ℝ)^(((k:ℝ)-1)/2):ℝ) * normalized k g (p^j) := by
  rw [normalized,normalized,normalized,ramified_pow hf hp hd,← hg.split_eq hp hs hm,
    pow_succ',Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity),Complex.ofReal_mul,
    div_mul_div_comm,sub_div]
theorem quarter (hf : Form N k ξ f) (hp : p.Prime) (hε : 0 < ε) :
    AtPrime (1/4+ε) p (normalized k f) := by
  by_cases hd : p ∣ N
  case neg => exact ordinary hf hp hd hε
  by_cases ha : absolute k f p ≤ 1
  · exact linear_bound hp (by positivity) (ramified_local hf hp hd ha)
  obtain ⟨M,_,ht,ψ,g,z,hg,_,hs,hm⟩ := descend_large hf hp hd (lt_of_not_ge ha)
  obtain ⟨D,hD,hh⟩ := ordinary hg hp (hp.coprime_iff_not_dvd.mp ht) hε
  let b := z/((p:ℝ)^(((k:ℝ)-1)/2):ℝ)
  refine ⟨1+(D+‖b‖*D),by positivity,fun i => ?_⟩
  cases i with
  | zero =>
    simp only [pow_zero,normalized,hf.one,Nat.cast_one,Real.one_rpow,Complex.ofReal_one,
      div_one,norm_one,mul_one]
    exact le_add_of_nonneg_right (by positivity)
  | succ j =>
    rw [rescale hf hg hp hd hs hm]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    refine (add_le_add (hh _) (mul_le_mul_of_nonneg_left ((hh j).trans
      (mul_le_mul_of_nonneg_left (monotone_power hp (by positivity) j) hD.le))
        (norm_nonneg _))).trans ?_
    rw [← mul_assoc,← add_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)
end GLPrime.Eisen.Climb
end
end

-- MeanFourth.Prime
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry.AllLevel
open OGP DM GLPrime.Eisen.Climb
open GLPrime.Line.Series (norm_mult divisor_bound divisor_summable)
open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux (tau)
open Operators (apply at_n up up_nat up_int Packet)
variable {N P k n m r j p q M : ℕ} {x y z w μ : ℂ} {a b : ℝ}
  {χ ψ : DirichletCharacter ℂ M} {c d e : ℕ → ℂ} 
  {ε δ θ ρ A B C D : ℝ} {S T : Finset ℕ} {ξ : DirichletCharacter ℂ N}
def fourth (k : ℕ) (c : ℕ → ℂ) (n : ℕ) := (normalized k c n)^2
lemma fourth_mul (hf : Form N k ξ c) (i j : ℕ) (hc : i.Coprime j) :
    fourth k c (i*j) = fourth k c i * fourth k c j := by
  rw [fourth,norm_mult hf hc,mul_pow,fourth,fourth]
def masked (P k : ℕ) (c : ℕ → ℂ) (n : ℕ) :=
  if n.Coprime P then fourth k c n ^ 2 else 0
lemma masked_bound (hf : Form N k ξ c) (hr : GLPrime.Eisen.Box.regular P k c) :
    ∀ n, ‖masked P k c n‖ ≤ tau n ^ 4 := by
  refine divisor_bound ?_ ?_ ?_
  · simp [masked,fourth,normalized,hf.zero]
  · intro m n hm
    simp only [masked,Nat.coprime_mul_iff_left,fourth_mul hf m n hm]
    rw [mul_pow]
    split_ifs <;> grind
  intro p hp i
  by_cases hi : i = 0
  · simp [hi,masked,fourth,normalized,hf.one]
  rw [masked]
  split
  next hu =>
    have hc := Nat.Coprime.of_dvd_left (dvd_pow_self _ hi) hu
    rw [norm_pow,fourth,norm_pow]
    exact (pow_le_pow_left₀ (sq_nonneg _) (hr p hp hc i) 2).trans_eq (by ring)
  rw [norm_zero]
  positivity
lemma masked_weight (hf : Form N k ξ c) (hr : GLPrime.Eisen.Box.regular P k c) (hδ : 0 < δ) :
    Summable (restrict P (weight δ (fourth k c))) := by
  have hv := (divisor_summable (masked_bound hf hr)
    (show 1 < ((1+δ:ℝ):ℂ).re by simpa)).norm
  refine Summable.of_nonneg_of_le (restricted (weight_nn _ _) _) (fun n => ?_) hv
  by_cases hn : n = 0
  · simp [hn,Eisen.Climb.restrict,weight,fourth,normalized,hf.zero]
  rw [LSeries.norm_term_eq,ite_eq_right hn,Complex.ofReal_re,masked,Eisen.Climb.restrict]
  split
  · rw [norm_pow,weight]
  simp
lemma fourth_local (hf : Form N k ξ c) (hp : p.Prime) (hδ : 0 < δ) :
    Summable fun i : ℕ => weight δ (fourth k c) (p^i) := by
  obtain ⟨D,hD,hd⟩ := quarter hf hp (by positivity : 0 < δ/8)
  let g := fun n => if ∃ i : ℕ, n = p^i then fourth k c n else 0
  have hh : Growth (1/2+δ/4) g := by
    refine ⟨D^2,by positivity,fun n hn => ?_⟩
    unfold g
    split
    next he =>
      obtain ⟨i,rfl⟩ := he
      rw [fourth,norm_pow]
      refine (pow_le_pow_left₀ (norm_nonneg _) (hd i) 2).trans_eq ?_
      rw [mul_pow,← Real.rpow_mul_natCast (by positivity),
        show (1/4+δ/8)*((2:ℕ):ℝ) = 1/2+δ/4 by push_cast;ring]
    rw [norm_zero]
    positivity
  refine (local_weight hh (by linarith : 2*(1/2+δ/4) < 1+δ) hp).congr (fun i => ?_)
  simp only [weight,g,ite_eq_left (show ∃ j : ℕ, p^i = p^j from ⟨i,rfl⟩)]
theorem form_fourth (hf : Form N k ξ c) (hδ : 0 < δ) :
    Energy δ (fourth k c) := by
  obtain ⟨P,hP,_,_,hr⟩ := GLPrime.Eisen.Box.regular_exists hf
  exact restore (weight_nn _ _) (by simp [weight,fourth,normalized,hf.zero])
    (weight_mul _ (fourth_mul hf)) (fun _ hp => fourth_local hf hp hδ)
    hP (masked_weight hf hr hδ)
end GLPrime.Registry.AllLevel
end
end

-- MeanFourth.Vector
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry.AllLevel
open OGP DM GLPrime.Eisen.Climb
open GLPrime.Line.Series (norm_mult divisor_bound divisor_summable)
open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux (tau)
open Operators (apply at_n up up_nat up_int Packet)
variable {N P k n m r j p q M : ℕ} {x y z w μ : ℂ} {a b : ℝ}
  {χ ψ : DirichletCharacter ℂ M} {c d e : ℕ → ℂ} 
  {ε δ θ ρ A B C D : ℝ} {S T : Finset ℕ} {ξ : DirichletCharacter ℂ N}
def exponent (k : ℕ) (δ : ℝ) := 4 * size k (1/4+δ/4)
def entry (k : ℕ) (δ : ℝ) (c : ℕ → ℂ) (n : ℕ) :=
  ‖c n‖^4 / (n:ℝ)^exponent k δ
lemma entry_eq (hn : 0 < n) : entry k δ c n = weight δ (fourth k c) n := by
  have h : (0:ℝ) < n := by positivity
  rw [weight,fourth,norm_pow,← pow_mul,normalized,norm_div,Complex.norm_real,
    Real.norm_of_nonneg (by positivity),div_pow,div_div,
    ← Real.rpow_mul_natCast h.le,← Real.rpow_add h]
  unfold entry exponent size
  norm_num
  ring_nf
lemma entry_scale (v : ℂ) : entry k δ (v • c) n = ‖v‖^4 * entry k δ c n := by
  rw [entry,Pi.smul_apply,norm_smul,mul_pow,mul_div_assoc,entry]
lemma entry_add : entry k δ (c+d) n ≤ 16 * (entry k δ c n + entry k δ d n) := by
  rw [entry,entry,entry,Pi.add_apply,← add_div,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 4).trans ?_
  rcases le_total ‖c n‖ ‖d n‖ with h|h
  · refine (pow_le_pow_left₀ (by positivity) (add_le_add_left h _) 4).trans ?_
    nlinarith [show 0 ≤ ‖c n‖^4 by positivity]
  refine (pow_le_pow_left₀ (by positivity) (add_le_add_right h _) 4).trans ?_
  nlinarith [show 0 ≤ ‖d n‖^4 by positivity]
def fourthSpace (k : ℕ) (δ : ℝ) (R : ℕ → Prop) : Submodule ℂ (ℕ → ℂ) := {
  carrier := {a | ∃ C : ℝ, 0 ≤ C ∧ ∀ S : Finset ℕ, (∀ n ∈ S, 0 < n ∧ R n) →
    ∑ n ∈ S, entry k δ a n ≤ C}
  zero_mem' := ⟨0,le_rfl,fun S _ => by simp [entry]⟩
  , add_mem' := by
    rintro c d ⟨B,hB,hc⟩ ⟨C,hC,hd⟩
    refine ⟨16*(B+C),by positivity,fun S hs => ?_⟩
    refine (sum_le_sum fun n (_ : n ∈ S) => entry_add).trans ?_
    rw [← mul_sum,sum_add_distrib]
    exact mul_le_mul_of_nonneg_left (add_le_add (hc S hs) (hd S hs)) (by norm_num)
  smul_mem' := by
    rintro v c ⟨B,hB,hc⟩
    refine ⟨‖v‖^4*B,by positivity,fun S hs => ?_⟩
    simp only [entry_scale,← mul_sum]
    exact mul_le_mul_of_nonneg_left (hc S hs) (by positivity)
}
end GLPrime.Registry.AllLevel
end
end

-- MeanFourth.Units
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry.AllLevel
open OGP DM GLPrime.Eisen.Climb
open GLPrime.Line.Series (norm_mult divisor_bound divisor_summable)
open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux (tau)
open Operators (apply at_n up up_nat up_int Packet)
variable {N P k n m r j p q M : ℕ} {x y z w μ : ℂ} {a b : ℝ}
  {χ ψ : DirichletCharacter ℂ M} {c d e : ℕ → ℂ} 
  {ε δ θ ρ A B C D : ℝ} {S T : Finset ℕ} {ξ : DirichletCharacter ℂ N}
lemma member_of_energy (he : Energy ε (fourth k c)) :
    c ∈ fourthSpace k ε (fun _ => True) := by
  refine ⟨_,mass_nn ε (fourth k c),fun S hs => ?_⟩
  change ∑ n ∈ S, entry k ε c n ≤ ∑' n, weight ε (fourth k c) n
  refine le_trans (le_of_eq (sum_congr rfl (fun n hn => entry_eq (hs n hn).1))) ?_
  exact (show Summable (weight ε (fourth k c)) from he).sum_le_tsum S (fun n _ => weight_nn _ _ n)
variable [NeZero M]
lemma unit_of_packet (hM : 5 ≤ M) (hk : 2 ≤ k) (V : Submodule ℂ (ℕ → ℂ))
    (he : ∀ a : Packet M k, a.seq ∈ V) : unitPart M k ≤ V := by
  have h : ⊤ ≤ V.comap (unitPart M k).subtype := by
    refine (Operators.Packet.spans hM hk).trans (Submodule.span_le.mpr ?_)
    rintro _ ⟨a,rfl⟩
    exact he a
  exact fun c hc => h (show (⟨c,hc⟩ : unitPart M k) ∈ ⊤ from trivial)
theorem unit_fourth (hM : 5 ≤ M) (hk : 2 ≤ k) (hε : 0 < ε) :
    unitPart M k ≤ fourthSpace k ε (fun _ => True) :=
  unit_of_packet hM hk _ fun a => member_of_energy (form_fourth (a.eigen.form hk) hε)
theorem initial_fourth (hM : 5 ≤ M) (hk : 2 ≤ k) (hε : 0 < ε)
    (hc : c ∈ principal M k) : c ∈ fourthSpace k ε (allowed M ∅) := by
  let d := ∑ u : (ZMod M)ˣ, cut u.val c
  have hd : d ∈ unitPart M k := Submodule.sum_mem _ fun u _ =>
    strand_unit (cut_strand hc _) u.isUnit
  obtain ⟨D,hD,hh⟩ := unit_fourth hM hk hε hd
  refine ⟨D,hD,fun S hS => ?_⟩
  refine le_trans (le_of_eq ?_) (hh S (fun n hn => ⟨(hS n hn).1,trivial⟩))
  refine Finset.sum_congr rfl fun n hn => ?_
  have ht := (hS n hn).2
  have hc' : n.Coprime M := by
    by_contra hh'
    obtain ⟨p,hp,hpn,hpm⟩ := Nat.Prime.not_coprime_iff_dvd.mp hh'
    exact notMem_empty _ (ht p (Nat.mem_primeFactors.mpr ⟨hp,hpm,NeZero.ne M⟩) hpn)
  have h := (ZMod.isUnit_iff_coprime n M).mpr hc'
  have he : d n = c n := by
    unfold d
    rw [Finset.sum_apply,sum_eq_single h.unit,cut,ite_eq_left h.unit_spec]
    · intro u _ hu
      exact ite_eq_right (fun he => hu (Units.ext (he.trans h.unit_spec.symm)))
    simp
  rw [entry,entry,he]
end GLPrime.Registry.AllLevel
end
end

-- MeanFourth.Radius
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry.AllLevel
open OGP DM GLPrime.Eisen.Climb
open GLPrime.Line.Series (norm_mult divisor_bound divisor_summable)
open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux (tau)
open Operators (apply at_n up up_nat up_int Packet)
variable {N P k n m r j p q M : ℕ} {x y z w μ : ℂ} {a b : ℝ}
  {χ ψ : DirichletCharacter ℂ M} {c d e : ℕ → ℂ} 
  {ε δ θ ρ A B C D : ℝ} {S T : Finset ℕ} {ξ : DirichletCharacter ℂ N}
open GLPrime.Local
variable [NeZero M]
omit [NeZero M] in
lemma ramified_radius (hf : Form N k ξ c) (hp : p.Prime) (hd : p ∣ N)
    (hε : 0 < ε) : ‖c p‖ < (p:ℝ)^size k (1/4+ε) := by
  obtain ⟨D,hD,hh⟩ := quarter hf hp (by positivity : 0 < ε/2)
  have hpp : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hu : 0 < (p:ℝ) := by linarith
  have ht : ‖normalized k c p‖ ≤ (p:ℝ)^(1/4+ε/2) := by
    by_contra! he
    obtain ⟨i,hi⟩ := pow_unbounded_of_one_lt D ((one_lt_div (by positivity)).mpr he)
    have hg := hh i
    rw [ramified_normalized hf hp hd,norm_pow,Nat.cast_pow,← Real.rpow_natCast_mul hu.le,
      mul_comm (i:ℝ),Real.rpow_mul_natCast hu.le] at hg
    rw [div_pow,lt_div_iff₀ (by positivity)] at hi
    exact hi.not_ge hg
  have hh := ht.trans_lt <| Real.rpow_lt_rpow_of_exponent_lt hpp
    (show 1/4+ε/2 < 1/4+ε by linarith)
  rw [normalized,norm_div,Complex.norm_real,Real.norm_of_nonneg (by positivity),
    div_lt_iff₀ (by positivity),← Real.rpow_add hu,add_comm] at hh
  exact hh
theorem radius (hδ : 0 < δ) (hM : 5 ≤ M) (hk : 2 ≤ k)
    (hp : p.Prime) (hd : p ∣ M)
    (he : (action (by omega : 0 < k) χ ⟨p,hp⟩).HasEigenvalue μ) : ‖μ‖ < (p:ℝ)^size k (1/4+δ/4) := by
  have := neb_finite hM k χ
  have hk' : 0 < k := by omega
  obtain ⟨a,ha,hn,hv⟩ := Operators.simultaneous (commuting hk' χ)
    (Operators.eigenspace_invariant (commuting hk' χ) ⟨p,hp⟩ μ) he
  have hc := normalize a.property (fun q hq => by
    obtain ⟨z,hz⟩ := hv ⟨q,hq⟩
    exact ⟨z,congrArg Subtype.val hz⟩) (fun h => hn (Subtype.ext h))
  have he' : apply k p χ a.val = μ • a.val :=
    congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp ha)
  have t := congrFun he' 1
  rw [at_n,mul_one,ite_eq_right hp.not_dvd_one,add_zero,Pi.smul_apply,smul_eq_mul] at t
  have ht : a.val 1 ≠ 0 := by
    intro hh
    have h := hc.one
    simp [hh] at h
  have H := ramified_radius (hc.form hk) hp (hd.trans (dvd_pow_self _ (by decide)))
    (by positivity : 0 < δ/4)
  rw [Pi.smul_apply,smul_eq_mul,t,mul_comm μ,inv_mul_cancel_left₀ ht] at H
  exact H
end GLPrime.Registry.AllLevel
end
end

-- MeanFourth.Shrink
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry.AllLevel
open OGP DM GLPrime.Eisen.Climb
open GLPrime.Line.Series (norm_mult divisor_bound divisor_summable)
open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux (tau)
open Operators (apply at_n up up_nat up_int Packet)
variable {N P k n m r j p q M : ℕ} {x y z w μ : ℂ} {a b : ℝ}
  {χ ψ : DirichletCharacter ℂ M} {c d e : ℕ → ℂ} 
  {ε δ θ ρ A B C D : ℝ} {S T : Finset ℕ} {ξ : DirichletCharacter ℂ N}
lemma split_norm (hA : ‖μ‖ < A) (x y : ℂ) :
    ‖x‖^4 ≤ A^4 * ‖y‖^4 + (A/(A-‖μ‖))^4 * ‖x-μ*y‖^4 := by
  have ha := (norm_nonneg μ).trans_lt hA
  by_cases ht : ‖x‖ ≤ A*‖y‖
  · have hh := pow_le_pow_left₀ (norm_nonneg _) ht 4
    rw [mul_pow] at hh
    exact hh.trans (le_add_of_nonneg_right (by positivity))
  have h : ‖x‖ ≤ A/(A-‖μ‖)*‖x-μ*y‖ := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (sub_pos.mpr hA)]
    have hv := norm_le_norm_sub_add x (μ*y)
    rw [norm_mul] at hv
    nlinarith only [mul_le_mul_of_nonneg_left hv ha.le,
      mul_le_mul_of_nonneg_left (le_of_not_ge ht) (norm_nonneg μ)]
  have hh := pow_le_pow_left₀ (norm_nonneg _) h 4
  rw [mul_pow] at hh
  exact hh.trans (le_add_of_nonneg_left (by positivity))
lemma shrink (c : ℕ → ℂ) (hp : p.Prime) (hμ : ‖μ‖ < (p:ℝ)^size k (1/4+δ/4)) :
    ∃ ρ C : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ 0 ≤ C ∧
      ∀ n : ℕ, entry k δ c (p*n) ≤ ρ*entry k δ c n + C*entry k δ (thin p c - μ • c) n := by
  obtain ⟨A,ha,hA⟩ := exists_between hμ
  have ht := (norm_nonneg μ).trans_lt ha
  have hv := hp.pos
  let P := (p:ℝ)^exponent k δ
  have hP : 0 < P := by unfold P;positivity
  have hh : A^4 < P := by
    refine (pow_lt_pow_left₀ hA ht.le (by decide : (4:ℕ) ≠ 0)).trans_eq ?_
    rw [← Real.rpow_mul_natCast (by positivity),Nat.cast_ofNat,mul_comm]
    rfl
  refine ⟨A^4/P,(A/(A-‖μ‖))^4/P,by positivity,(div_lt_one hP).mpr hh,by positivity,fun n => ?_⟩
  rw [entry,entry,entry,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Nat.cast_mul,
    Real.mul_rpow (by positivity) (by positivity)]
  refine (div_le_div_of_nonneg_right (split_norm ha (c (p*n)) (c n)) (by positivity)).trans_eq ?_
  change _ = A^4/P * _ + (A/(A-‖μ‖))^4/P * (‖c (p*n)-μ*c n‖^4 / _)
  rw [add_div,div_mul_div_comm,div_mul_div_comm]
end GLPrime.Registry.AllLevel
end
end

end Ogp01AnglesFixedProof
