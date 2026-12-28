import Conjectures.Goldbach.Ogp01AnglesTypical.Book025Delta
-- SPDX-License-Identifier: Apache-2.0

namespace Ogp01AnglesTypicalProof

-- Climb.Direct
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Climb
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Real (log exp)
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Adjoint (params A mark conductor)
open Quartic (spectrum orthogonal marked_sum)
variable {f g v : ℕ → ℂ} {h : ℕ → ℝ} {S : Finset ℕ}
variable {X Y T D E R H K U M C c η ε ρ θ δ : ℝ}
variable [NeZero q]
def off (q m : ℕ) (v : ℕ → ℂ) (n : ℕ) :=
  if m ≡ n [MOD q] ∧ m ≠ n then ‖v n‖ else 0
lemma off_nn (q m : ℕ) (v : ℕ → ℂ) (n : ℕ) : 0 ≤ off q m v n := by
  unfold off;split <;> positivity
lemma off_sum (q m : ℕ) (hv : Summable v) : Summable (off q m v) :=
  Summable.of_nonneg_of_le (off_nn q m v) (by intro n;unfold off;split <;> simp) hv.norm
lemma eq_spectrum (hv : Summable v) (hc : m.Coprime q) :
    ∑ ψ : DirichletCharacter ℂ q, conj (ψ m) * spectrum q ψ v =
      q.totient * ∑' n, if m ≡ n [MOD q] then v n else 0 := by
  simp only [Quartic.spectrum,← tsum_mul_left]
  rw [← Summable.tsum_finsetSum (fun ψ _ => (marked_sum ψ hv).mul_left (conj (ψ m)))]
  apply tsum_congr
  intro n
  simp only [← mul_assoc,← sum_mul,orthogonal]
  by_cases hn : m ≡ n [MOD q]
  · rw [ite_eq_left ⟨hc,hn⟩,ite_eq_left hn]
  rw [ite_eq_right (fun h => hn h.2),ite_eq_right hn,zero_mul,mul_zero]
lemma other_add (q m : ℕ) [NeZero q] (hv : Summable v) :
    ‖∑ ψ : DirichletCharacter ℂ q, conj (ψ m) * spectrum q ψ v‖ ≤
      Other q v + ∑' n, ‖v n‖ := by
  refine (norm_sum_le _ _).trans (le_trans (sum_le_sum
    (g:=fun ψ => ‖spectrum q ψ v‖) fun ψ _ => ?_) ?_)
  · rw [norm_mul,Complex.norm_conj]
    exact mul_le_of_le_one_left (norm_nonneg _) (ψ.norm_le_one _)
  rw [← add_sum_erase _ _ (mem_univ (1 : DirichletCharacter ℂ q)),add_comm]
  refine add_le_add le_rfl ((norm_tsum_le_tsum_norm (marked_sum 1 hv).norm).trans ?_)
  refine (marked_sum 1 hv).norm.tsum_le_tsum (fun n => ?_) hv.norm
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) ((1:DirichletCharacter ℂ q).norm_le_one _)
lemma initial_cost (hv : Summable v) (hc : m.Coprime q) :
    (q.totient:ℝ)*‖v m‖ ≤ Other q v + (∑' n, ‖v n‖) + q.totient*∑' n, off q m v n := by
  let R := fun n => if m ≡ n [MOD q] ∧ m ≠ n then v n else 0
  have he : (fun n => ‖R n‖) = off q m v := by
    funext n
    simp [R,off,apply_ite norm]
  have hs : Summable R := Summable.of_norm (he ▸ off_sum q m hv)
  have ho := other_add q m hv
  rw [eq_spectrum hv hc,norm_mul,Complex.norm_natCast] at ho
  refine le_trans ?_ (add_le_add ho le_rfl)
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hi : (∑' n, if m ≡ n [MOD q] then v n else 0) = v m + ∑' n, R n := by
    rw [← ((hasSum_ite_eq' m (v m)).add hs.hasSum).tsum_eq]
    apply tsum_congr
    intro n
    by_cases ht : m = n
    · subst n
      simp [R,Nat.ModEq.refl]
    simp [ht,R]
  rw [hi]
  exact (norm_le_norm_add_norm_sub (v m + ∑' n, R n) (v m)).trans (by
    rw [show (v m + ∑' n, R n) - v m = ∑' n, R n by ring]
    exact add_le_add le_rfl (by rw [← he];exact norm_tsum_le_tsum_norm hs.norm))
end GLPrime.Eisen.Climb
end
end

-- Climb.Off
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Climb
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Real (log exp)
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Adjoint (params A mark conductor)
open Quartic (spectrum orthogonal marked_sum)
variable {f g v : ℕ → ℂ} {h : ℕ → ℝ} {S : Finset ℕ}
variable {X Y T D E R H K U M C c η ε ρ θ δ : ℝ}
open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux (tau)
def moment (ε : ℝ) (v : ℕ → ℂ) (n : ℕ) := ‖v n‖*(n:ℝ)^ε
lemma net (hε : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ (m : ℕ) (S : Finset ℕ) (v : ℕ → ℂ), 0 < m → v 0 = 0 →
      Summable v → Summable (moment ε v) →
      ∑ q ∈ S, ∑' n, off q m v n ≤ D*(m:ℝ)^ε * ∑' n, moment ε v n := by
  obtain ⟨D,hD,hd⟩ := GLPrime.Registry.AllLevel.small_tau hε
  refine ⟨D,hD,fun m S v hm h0 hv hs => ?_⟩
  rw [← Summable.tsum_finsetSum (fun q _ => off_sum q m hv),← tsum_mul_left]
  refine Summable.tsum_le_tsum ?_ (summable_sum (fun q _ => off_sum q m hv))
    (hs.mul_left _)
  intro n
  have he : (∑ q ∈ S, off q m v n) =
      ((S.filter (fun q => m ≡ n [MOD q] ∧ m ≠ n)).card:ℝ) * ‖v n‖ := by
    rw [← nsmul_eq_mul,← sum_const,sum_filter];rfl
  rw [he,moment]
  by_cases hn : n = 0
  · simp [hn,h0]
  by_cases hr : m = n
  · rw [hr,show (S.filter fun q => n ≡ n [MOD q] ∧ n ≠ n) = ∅ by simp,card_empty,
      Nat.cast_zero,zero_mul]
    positivity
  have hd' : 0 < m.dist n := Nat.pos_of_ne_zero (mt Nat.eq_of_dist_eq_zero hr)
  have hit : S.filter (fun q => m ≡ n [MOD q] ∧ m ≠ n) ⊆ (m.dist n).divisors :=
    fun q hq => Nat.mem_divisors.mpr ⟨Quartic.Band.dist_dvd.mp (mem_filter.mp hq).2.1,hd'.ne'⟩
  have hmn : m.dist n ≤ m*n := by
    rcases le_total m n with ht|ht
    · rw [Nat.dist_eq_sub_of_le ht]
      exact (Nat.sub_le ..).trans (Nat.le_mul_of_pos_left _ hm)
    rw [Nat.dist_eq_sub_of_le_right ht]
    exact (Nat.sub_le ..).trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hn))
  have hh := (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card hit)).trans (hd _ hd')
  have hc := hh.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
    (Nat.cast_le (α:=ℝ) |>.mpr hmn) hε.le) hD.le)
  rw [Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity)] at hc
  refine (mul_le_mul_of_nonneg_right hc (norm_nonneg _)).trans_eq ?_
  ring
end GLPrime.Eisen.Climb
end
end

-- Climb.Gaussian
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
lemma gaussian (u c : ℝ) : gauss u ≤ exp (c^2/2) * exp (u*c) := by
  rw [gauss,← Real.exp_add,Real.exp_le_exp]
  nlinarith [sq_nonneg (c+u)]
omit [NeZero B] in
lemma front_norm (m : ℕ) (hn : 0 < n) :
    ‖forward β k f m n‖ = ‖mark β (A k f) n‖ *
      ((n:ℝ)^(-(1/2):ℝ) * (GLPrime.Smooth.mass * gauss (log m-log n))) := by
  rw [forward,sample_one,norm_mul,norm_mul,Osc.norm_raw hn,norm_mul,wave_norm,mul_one,
    norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg mass_pos.le,
    Real.norm_of_nonneg (gauss_pos _).le]
omit [NeZero B] in
lemma self_norm (hm : 0 < m) :
    ‖forward β k f m m‖ * (m:ℝ)^(1/2:ℝ) = ‖mark β (A k f) m‖ * GLPrime.Smooth.mass := by
  rw [front_norm β k f m hm,sub_self,gauss,Real.rpow_neg (by positivity),neg_mul,
    zero_pow (by decide : 2 ≠ 0),mul_zero,neg_zero,Real.exp_zero]
  field_simp
omit [NeZero B] in
lemma gaussian_entry (hm : 0 < m) (n : ℕ) (ε : ℝ) :
    moment ε (forward β k f m) n ≤
      (GLPrime.Smooth.mass * exp ((1/2+2*ε)^2/2)) * (m:ℝ)^(1/2+2*ε) *
        ‖LSeries.term (mark β (A k f)) ((1+ε:ℝ):ℂ) n‖ := by
  by_cases hn : n = 0
  · simp [moment,forward,hn,Adjoint.mark_zero]
  have hn' := Nat.pos_of_ne_zero hn
  have hu : 0 < (n:ℝ) := by positivity
  have hw := mass_pos
  rw [moment,front_norm β k f m hn',LSeries.norm_term_eq,ite_eq_right hn,Complex.ofReal_re]
  let c := 1/2+2*ε
  have he := gaussian (log m-log n) c
  rw [sub_mul,Real.exp_sub,← Real.rpow_def_of_pos (by positivity : 0 < (m:ℝ)),
    ← Real.rpow_def_of_pos hu] at he
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left he hw.le) (by positivity : 0 ≤ (n:ℝ)^(-(1/2):ℝ)))
    (norm_nonneg _)) (by positivity : 0 ≤ (n:ℝ)^ε)).trans_eq ?_
  rw [Real.rpow_neg hu.le]
  have ht : (n:ℝ)^c * (n:ℝ)^(1/2:ℝ) = (n:ℝ)^(1+ε) * (n:ℝ)^ε := by
    rw [← Real.rpow_add hu,← Real.rpow_add hu]
    unfold c;ring_nf
  change _ = GLPrime.Smooth.mass * exp (c^2/2) * (m:ℝ)^c * _
  field_simp
  linear_combination -‖mark β (A k f) n‖ * ht
end GLPrime.Eisen.Climb
end
end

-- Climb.Budget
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
def Budget (ε D : ℝ) (m : ℕ) (v : ℕ → ℂ) : Prop :=
  (∑' n, ‖v n‖) ≤ D * (m:ℝ)^(1/2+2*ε) ∧
    ∀ S : Finset ℕ, ∑ q ∈ S, ∑' n, off q m v n ≤ D*(m:ℝ)^(1/2+3*ε)
omit [NeZero B] in
lemma budget (hf : Form N k ξ f) (hε : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ m : ℕ, 0 < m → Budget ε D m (forward β k f m) := by
  let g := fun n => ‖LSeries.term (mark β (A k f)) ((1+ε:ℝ):ℂ) n‖
  have ht : Summable g :=
    (Adjoint.A_sum β k f hf (show 1 < ((1+ε:ℝ):ℂ).re by simpa)).norm
  have h₁ := mass_pos
  have h₂ : 0 ≤ ∑' n, g n := tsum_nonneg fun _ => norm_nonneg _
  let H := GLPrime.Smooth.mass * exp ((1/2+2*ε)^2/2)
  let E := H * ∑' n, g n
  have hE : 0 ≤ E := by dsimp [E,H];positivity
  obtain ⟨D,hD,hd⟩ := net hε
  refine ⟨E+D*E+1,by positivity,fun m hm => ?_⟩
  let v := forward β k f m
  have hv := forward_sum β k f hf m
  have hx : v 0 = 0 := by simp [v,forward,Adjoint.mark_zero]
  have hh := ht.mul_left (H*(m:ℝ)^(1/2+2*ε))
  have hs : Summable (moment ε v) := Summable.of_nonneg_of_le (by intro n;unfold moment;positivity)
    (fun n => gaussian_entry β k f hm n ε) hh
  have hp : ∑' n, moment ε v n ≤ E*(m:ℝ)^(1/2+2*ε) := by
    refine (hs.tsum_le_tsum (fun n => gaussian_entry β k f hm n ε) hh).trans_eq ?_
    rw [tsum_mul_left]
    exact mul_right_comm _ _ _
  constructor
  · refine (hv.norm.tsum_le_tsum ?_ hs).trans (hp.trans ?_)
    · intro n
      change ‖v n‖ ≤ ‖v n‖*(n:ℝ)^ε
      by_cases h : n = 0
      · simp [h,hx]
      exact le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_rpow
        (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h) hε.le)
    gcongr
    linarith [mul_nonneg hD.le hE]
  intro S
  refine (hd m S v hm hx hv hs).trans ((mul_le_mul_of_nonneg_left hp (by positivity)).trans ?_)
  rw [mul_mul_mul_comm D _ E,← Real.rpow_add (by positivity),
    show ε+(1/2+2*ε) = 1/2+3*ε by ring]
  gcongr;linarith
end GLPrime.Eisen.Climb
end
end

-- Climb.Primes
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Climb
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Real (log exp)
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Adjoint (params A mark conductor)
open Quartic (spectrum orthogonal marked_sum)
variable {f g v : ℕ → ℂ} {h : ℕ → ℝ} {S : Finset ℕ}
variable {X Y T D E R H K U M C c η ε ρ θ δ : ℝ}
def trial (B m q : ℕ) (ε : ℝ) : Prop :=
  q.Prime ∧ B.Coprime q ∧ m.Coprime q ∧ (m:ℝ)^(1/2:ℝ) < q ∧ (q:ℝ) ≤ (m:ℝ)^(1/2+ε)
lemma prime_count (hε : 0 < ε) (hu : ε ≤ 1/2) (hD : 0 < D) :
    ∀ᶠ X : ℝ in atTop,
      D*X^(1/2:ℝ) ≤ ((Nat.primesLE ⌊X^(1/2+ε)⌋₊).card:ℝ) := by
  have ht := Real.log_pos (by norm_num : (1:ℝ) < 2)
  filter_upwards [(isLittleO_log_rpow_atTop hε).bound
    (show 0 < log 2 / (2*D) by positivity),
    (tendsto_rpow_atTop (show 0 < 1/2+ε by positivity)).eventually (eventually_ge_atTop (8:ℝ)),
    eventually_ge_atTop (1:ℝ)] with X hl he hx
  simp only [Real.norm_of_nonneg (Real.log_nonneg hx),
    Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hx) _)] at hl
  let u := ⌊X^(1/2+ε)⌋₊
  have h₁ := Nat.lt_floor_add_one (X^(1/2+ε))
  change X^(1/2+ε) < u+1 at h₁
  have h₄ : 4 ≤ u := by exact_mod_cast (show (4:ℝ) ≤ u by linarith)
  have h₂ : (1:ℝ) < u := by linarith
  have hh : (u:ℝ) ≤ X :=
    (Nat.floor_le (by positivity)).trans (Real.rpow_le_self_of_one_le hx (by linarith))
  rw [Nat.primesLE_card_eq_primeCounting]
  refine (le_trans ?_ (Chebyshev.pi_ge_of_four_le h₄))
  rw [le_div_iff₀ (Real.log_pos h₂)]
  have hc : D*log u ≤ log 2 * X^ε / 2 := by
    have ha := (Real.log_le_log (by linarith : (0:ℝ) < u) hh).trans hl
    field_simp at ha
    linarith
  apply (show D*X^(1/2:ℝ)*log u ≤ (X^(1/2:ℝ)*X^ε/2)*log 2 by
    linarith [mul_le_mul_of_nonneg_right hc (show 0 ≤ X^(1/2:ℝ) by positivity)]).trans
  rw [← Real.rpow_add (zero_lt_one.trans_le hx)]
  exact mul_le_mul_of_nonneg_right (by linarith) ht.le
lemma trials (B : ℕ) (hB : 0 < B) (hε : 0 < ε) (hu : ε ≤ 1/2) :
    ∀ᶠ m : ℕ in atTop, ∃ S : Finset ℕ, (m:ℝ)^(1/2:ℝ) ≤ S.card ∧
      ∀ q ∈ S, trial B m q ε := by
  obtain ⟨D,hD,hd⟩ := GLPrime.Registry.AllLevel.small_tau (by norm_num : (0:ℝ)<1/2)
  have ht := prime_count hε hu (show 0 < 2+D by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually ht,
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (B:ℝ)),
    eventually_ge_atTop 1] with m he h hm
  change (B:ℝ) ≤ (m:ℝ)^(1/2:ℝ) at h
  let R := (m:ℝ)^(1/2:ℝ)
  let S := Nat.primesLE ⌊(m:ℝ)^(1/2+ε)⌋₊
  let T := Ioc 0 ⌊R⌋₊
  refine ⟨(S \ T) \ m.divisors,?_,fun q hq => ?_⟩
  · have h₁ : S.card ≤ ((S \ T) \ m.divisors).card + m.divisors.card + T.card :=
      card_le_card_sdiff_add_card.trans (Nat.add_le_add_right card_le_card_sdiff_add_card _)
    have h₂ : (T.card:ℝ) ≤ R := by
      rw [show T.card = ⌊R⌋₊ by simp [T]]
      exact Nat.floor_le (by dsimp [R];positivity)
    have hi : (m.divisors.card:ℝ) ≤ D*R := hd m hm
    change (2+D)*R ≤ S.card at he
    have hj : (S.card:ℝ) ≤ ((S \ T) \ m.divisors).card + (m.divisors.card:ℝ) + T.card :=
      by exact_mod_cast h₁
    change R ≤ _
    linarith
  obtain ⟨ht,hd⟩ := mem_sdiff.mp hq
  obtain ⟨hs,hv⟩ := mem_sdiff.mp ht
  have hp := Nat.prime_of_mem_primesLE hs
  have hl := Nat.le_of_mem_primesLE hs
  have hl' : R < q := Nat.floor_lt' hp.ne_zero |>.mp
    (lt_of_not_ge fun hw => hv (mem_Ioc.mpr ⟨hp.pos,hw⟩))
  have hq' : B < q := by exact_mod_cast h.trans_lt hl'
  exact ⟨hp,(hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hB hq')).symm,
    (hp.coprime_iff_not_dvd.mpr fun hv => hd (Nat.mem_divisors.mpr ⟨hv,by omega⟩)).symm,
    hl',Nat.le_floor_iff (by positivity) |>.mp hl⟩
end GLPrime.Eisen.Climb
end
end

-- Climb.Scale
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
variable {k}
omit [NeZero B] [NeZero q] in
lemma trial_length (hm : 0 < m) (ht : trial B m q ε) :
    (q:ℝ)^2/m ≤ (m:ℝ)^(2*ε) := by
  rw [div_le_iff₀ (by positivity)]
  refine (pow_le_pow_left₀ (by positivity) ht.2.2.2.2 2).trans_eq ?_
  rw [← Real.rpow_mul_natCast (by positivity),show (1/2+ε)*((2:ℕ):ℝ) = 2*ε+1 by push_cast;ring,
    Real.rpow_add (by positivity),Real.rpow_one]
omit [NeZero B] [NeZero q] in
lemma trial_scale (hm : 0 < m) (ht : trial B m q (δ/32)) (h₀ : 0 < δ) (hu : δ < 1) :
    (m:ℝ)^(2*(δ/32))*(q:ℝ)^(δ/2) ≤ (m:ℝ)^(3*δ/8) := by
  have hx : (1:ℝ) ≤ m := by exact_mod_cast hm
  refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ht.2.2.2.2
    (by positivity : 0 ≤ δ/2)) (by positivity : 0 ≤ (m:ℝ)^(2*(δ/32)))).trans ?_
  rw [← Real.rpow_mul (by positivity),← Real.rpow_add (by positivity)]
  exact Real.rpow_le_rpow_of_exponent_le hx (by nlinarith)
variable {β f}
lemma scaled (hf : Form N k ξ f) (hb : Base N B β)
    (ht : trial B m q (δ/32)) (hm : 0 < m)
    (h₀ : 0 < δ) (hu : δ < 1) (he : Energy δ (mark β⁻¹ (A k f)))
    (hC : 0 ≤ C) (hc : Bound k C) :
    Other q (forward β k f m) ≤
      q.totient * (2*(C*(B:ℝ)^3*total δ (mark β⁻¹ (A k f))) * (m:ℝ)^(3*δ/8)) := by
  have h₁ : (1:ℝ) ≤ B := by exact_mod_cast NeZero.pos B
  have h₂ : (1:ℝ) ≤ m := by exact_mod_cast hm
  let H := C*(B:ℝ)^3*(m:ℝ)^(2*(δ/32))
  have hw : C ≤ H := (le_mul_of_one_le_right hC (one_le_pow₀ h₁)).trans
    (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow h₂ (by positivity)))
  have hw' : C*(B:ℝ)^3*((q:ℝ)^2/m) ≤ H :=
    mul_le_mul_of_nonneg_left (trial_length hm ht) (by positivity)
  refine (front_average β k f hf hb ht.1 ht.2.1 hm h₀.le hu he hC hc hw hw').trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (trial_scale hm ht h₀ hu)
    (by have := total_nn δ (mark β⁻¹ (A k f));positivity))
  unfold H
  ring
end GLPrime.Eisen.Climb
end
end

-- Climb.Compare
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Climb
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Real (log exp)
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Adjoint (params A mark conductor)
open Quartic (spectrum orthogonal marked_sum)
variable {f g v : ℕ → ℂ} {h : ℕ → ℝ} {S : Finset ℕ}
variable {X Y T D E R H K U M C c η ε ρ θ δ : ℝ}
variable {B : ℕ}
lemma Budget.test [NeZero q] (hm : 0 < m) (hδ : 0 < δ) (hD : 0 ≤ D)
    (hv : Summable v) (hd : Budget (δ/32) D m v) (ht : trial B m q (δ/32))
    (ho : Other q v ≤ q.totient * (C*(m:ℝ)^(3*δ/8))) :
    ‖v m‖ ≤ (C+2*D)*(m:ℝ)^(3*δ/8) + ∑' n, off q m v n := by
  have hp : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr ht.1.pos
  have hh : (m:ℝ)^(1/2:ℝ) ≤ 2*q.totient := by
    refine ht.2.2.2.1.le.trans ?_
    exact_mod_cast (show q ≤ 2*q.totient by rw [Nat.totient_prime ht.1];have := ht.1.one_lt;omega)
  have hx : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hi : D*(m:ℝ)^(1/2+2*(δ/32)) ≤ (q.totient:ℝ)*(2*D*(m:ℝ)^(3*δ/8)) := by
    rw [Real.rpow_add (by positivity)]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul hh
      (Real.rpow_le_rpow_of_exponent_le hx (by linarith : 2*(δ/32) ≤ 3*δ/8))
      (by positivity) (by positivity)) hD).trans_eq ?_
    ring
  apply le_of_mul_le_mul_left _ hp
  linarith only [initial_cost hv ht.2.2.1,ho,hd.1.trans hi]
lemma Budget.compare (hm : 0 < m) (hδ : 0 < δ) (hD : 0 ≤ D)
    (hv : Summable v) (hd : Budget (δ/32) D m v) (hs : (m:ℝ)^(1/2:ℝ) ≤ S.card)
    (ht : ∀ q ∈ S, trial B m q (δ/32)) (ho : ∀ q ∈ S, ∀ [NeZero q],
      Other q v ≤ q.totient * (C*(m:ℝ)^(3*δ/8))) :
    ‖v m‖ ≤ (C+3*D)*(m:ℝ)^(3*δ/8) := by
  have h (q : ℕ) (hq : q ∈ S) :
      ‖v m‖ ≤ (C+2*D)*(m:ℝ)^(3*δ/8) + ∑' n, off q m v n := by
    let _ : NeZero q := ⟨(ht q hq).1.ne_zero⟩
    exact hd.test hm hδ hD hv (ht q hq) (ho q hq)
  have h₁ := Finset.sum_le_sum h
  rw [sum_add_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at h₁
  have hx : (1:ℝ) ≤ m := by exact_mod_cast hm
  have h₂ := hd.2 S
  rw [Real.rpow_add (by positivity)] at h₂
  have hh := h₂.trans (mul_le_mul_of_nonneg_left (mul_le_mul hs
    (Real.rpow_le_rpow_of_exponent_le hx (by linarith : 3*(δ/32) ≤ 3*δ/8))
      (by positivity) (by positivity)) hD)
  apply le_of_mul_le_mul_left _ ((by positivity : 0 < (m:ℝ)^(1/2:ℝ)).trans_le hs)
  linarith only [h₁,hh]
end GLPrime.Eisen.Climb
end
end

-- Climb.Extraction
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
variable {β f k}
def Growth (ρ : ℝ) (v : ℕ → ℂ) : Prop :=
  ∃ D : ℝ, 0 < D ∧ ∀ n : ℕ, 0 < n → ‖v n‖ ≤ D * (n:ℝ)^ρ
lemma growth_of_eventual (C ρ : ℝ) (he : ∀ᶠ n : ℕ in atTop, ‖v n‖ ≤ C*(n:ℝ)^ρ) :
    Growth ρ v := by
  obtain ⟨m,hm⟩ := eventually_atTop.1 he
  let f := fun n : ℕ => ‖v n‖/(n:ℝ)^ρ
  have hn (n : ℕ) : 0 ≤ f n := by unfold f;positivity
  have ht := sum_nonneg (fun n (_ : n ∈ range m) => hn n)
  refine ⟨|C| + (∑ n ∈ range m, f n) + 1,by positivity,fun n h => ?_⟩
  rcases le_or_gt m n with hv|hv
  · exact (hm n hv).trans (mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) (by positivity))
  rw [← div_le_iff₀ (by positivity)]
  exact (single_le_sum (f:=f) (fun i _ => hn i) (mem_range.mpr hv)).trans
    (by linarith [abs_nonneg C])
theorem extraction (hf : Form N k ξ f) (hb : Base N B β) (h₀ : 0 < δ) (hu : δ < 1)
    (he : Energy δ (mark β⁻¹ (A k f))) :
    Growth (1/2+3*δ/8) (mark β⁻¹ (A k f)) := by
  obtain ⟨C,hC,hc⟩ := bound k
  obtain ⟨D,hD,hd⟩ := budget β k f hf (by positivity : 0 < δ/32)
  let G := 2*(C*(B:ℝ)^3*total δ (mark β⁻¹ (A k f)))
  refine growth_of_eventual ((G+3*D)/GLPrime.Smooth.mass) _ ?_
  filter_upwards [trials B (NeZero.pos B) (by positivity : 0 < δ/32) (by linarith),
    eventually_ge_atTop 1] with m hs hm
  obtain ⟨S,hs,ht⟩ := hs
  have ho (q : ℕ) (hq : q ∈ S) [NeZero q] :=
    scaled hf hb (ht q hq) hm h₀ hu he hC.le hc
  have hh := (hd m hm).compare hm h₀ hD.le (forward_sum β k f hf m) hs ht ho
  have hv : ‖mark β⁻¹ (A k f) m‖ = ‖mark β (A k f) m‖ := by
    rw [mark,mark,norm_mul,norm_mul,← Rankin.char_conj,Complex.norm_conj]
  rw [hv,div_mul_eq_mul_div,le_div_iff₀ mass_pos,← self_norm β k f hm,Real.rpow_add (by positivity)]
  exact (mul_le_mul_of_nonneg_right hh (by positivity)).trans_eq (by unfold G;ring)
end GLPrime.Eisen.Climb
end
end

-- Climb.Restore
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Climb
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Real (log exp)
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Adjoint (params A mark conductor)
open Quartic (spectrum orthogonal marked_sum)
variable {f g v : ℕ → ℂ} {h : ℕ → ℝ} {S : Finset ℕ}
variable {X Y T D E R H K U M C c η ε ρ θ δ : ℝ}
def restrict (P : ℕ) (h : ℕ → ℝ) (n : ℕ) := if n.Coprime P then h n else 0
lemma restricted (h₀ : ∀ n, 0 ≤ h n) (P n : ℕ) : 0 ≤ restrict P h n := by
  unfold restrict;split
  · exact h₀ _
  exact le_rfl
lemma restore_one (hp : p.Prime) (h₀ : ∀ n, 0 ≤ h n) (hz : h 0 = 0)
    (hm : ∀ i j : ℕ, i.Coprime j → h (i*j) = h i * h j)
    (ha : Summable (restrict (p*P) h)) (hb : Summable (fun j : ℕ => h (p^j))) :
    Summable (restrict P h) := by
  let F := fun n : ℕ => (n.factorization p, n / p^(n.factorization p))
  have hh (n : ℕ) : p^(F n).1 * (F n).2 = n := Nat.ordProj_mul_ordCompl_eq_self n p
  have hi : Function.Injective F := by
    intro m n e
    apply (hh m).symm.trans
    rw [e,hh]
  have hs := (hb.norm.mul_norm ha.norm).comp_injective hi
  apply Summable.of_norm_bounded hs
  intro n
  rw [Real.norm_of_nonneg (restricted h₀ _ _)]
  change _ ≤ ‖h (p^(F n).1) * restrict (p*P) h (F n).2‖
  rw [norm_mul]
  by_cases hn : n = 0
  · simp only [restrict,hn,hz,ite_self];positivity
  have hv : p.Coprime (F n).2 := Nat.coprime_ordCompl hp hn
  rw [Real.norm_of_nonneg (h₀ _),Real.norm_of_nonneg (restricted h₀ _ _)]
  by_cases ht : n.Coprime P
  · have hu : (F n).2.Coprime P :=
      ht.of_dvd_left (show (F n).2 ∣ n from ⟨_,by rw [mul_comm,hh]⟩)
    rw [restrict,ite_eq_left ht,restrict,ite_eq_left (hv.symm.mul_right hu),
      ← hm _ _ (hv.pow_left _),hh]
  rw [restrict,ite_eq_right ht]
  exact mul_nonneg (h₀ _) (restricted h₀ _ _)
lemma restore (h₀ : ∀ n, 0 ≤ h n) (hz : h 0 = 0)
    (hm : ∀ i j : ℕ, i.Coprime j → h (i*j) = h i * h j)
    (hl : ∀ p : ℕ, p.Prime → Summable (fun j : ℕ => h (p^j)))
    (hP : 0 < P) (hs : Summable (restrict P h)) : Summable h := by
  induction P using Nat.strong_induction_on with
  | ind P ih =>
    by_cases ht : P = 1
    · unfold restrict at hs
      simpa [ht] using hs
    obtain ⟨p,hp,r,hr⟩ := Nat.exists_prime_and_dvd ht
    subst P
    have hr := Nat.pos_of_mul_pos_left hP
    exact ih r (by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hr)
      hr (restore_one hp h₀ hz hm hs (hl p hp))
lemma weight_mul (δ : ℝ) (hv : ∀ i j : ℕ, i.Coprime j → v (i*j) = v i * v j)
    (i j : ℕ) (h : i.Coprime j) :
    weight δ v (i*j) = weight δ v i * weight δ v j := by
  rw [weight,hv _ _ h,norm_mul,mul_pow,Nat.cast_mul,Real.mul_rpow (by positivity)
    (by positivity),weight,weight,div_mul_div_comm]
end GLPrime.Eisen.Climb
end
end

-- Osc.Core
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Osc
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Smooth GLPrime.Smooth.Smoothed GLPrime.Smooth.Dual
open GLPrime.Line.Series (count)
open OGP
open Adjoint (A params conductor)
open Periodic (Uniform Fast evaluate counted)
variable {ξ : DirichletCharacter ℂ N} {f g w' : ℕ → ℂ}
variable {X Y T D E R H K B U M c η ε ρ θ : ℝ}
variable (l : ℕ) (v : Bool) (y t θ : ℝ)
lemma variation_nonneg (hH : 0 ≤ H) : 0 ≤ variation t θ H :=
  (momentCost_nn _).trans (variation_le t θ hH)
lemma osc_norm (hn : 0 < n) :
    ‖osc l v y t θ (n+1)‖ ≤ variation t θ n * (n:ℝ)^(-(1/2):ℝ) := by
  rw [osc,norm_mul,mul_comm]
  refine mul_le_mul ((phase_norm _ _ _ _ _ _).trans (variation_le t θ (by positivity))) ?_
    (norm_nonneg _) (variation_nonneg t θ (by positivity))
  rw [norm_raw (Nat.succ_pos _)]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by simp) (by norm_num)
lemma osc_step {i : ℕ} (hi : i ∈ Ioc 0 n) :
    ‖osc l v y t θ i - osc l v y t θ (i+1)‖ ≤
      variation t θ n * ((i:ℝ)^(-(1/2):ℝ)/i) := by
  obtain ⟨hi,hn⟩ := mem_Ioc.mp hi
  rw [osc,osc]
  refine product_change.trans ((add_le_add (mul_le_mul_of_nonneg_left
    (phase_step _ _ _ _ _ hi (by exact_mod_cast hn : (i:ℝ) ≤ n)) (norm_nonneg _))
    (mul_le_mul (raw_step hi) (phase_norm _ _ _ _ _ _) (norm_nonneg _) (by positivity))).trans_eq ?_)
  rw [norm_raw hi,variation]
  ring
lemma osc_bound (hη : 0 < η) (hη' : η ≤ 1/4) (hD : 0 ≤ D) (hf : Fast f η D) (n : ℕ) :
    ‖∑ i ∈ Ioc 0 n, f i * osc l v y t θ i‖ ≤
      D * variation t θ n * (n:ℝ)^(1/2-η/2) * cost η :=
  abel hη hη' hD (variation_nonneg t θ (Nat.cast_nonneg n)) hf
    (osc_norm l v y t θ) (fun _ => osc_step l v y t θ)
lemma truncated (hη : 0 < η) (hη' : η ≤ 1/4) (hD : 0 ≤ D)
    (hf : Uniform (A l f) q η D) (F : ZMod q → ℂ) (hF : ∀ x, ‖F x‖ ≤ 1) (n : ℕ) :
    ‖∑ i ∈ Ioc 0 n, Delta.dualAt l f y t v i * (F i * wave θ i)‖ ≤
      D * variation t θ n * (n:ℝ)^(1/2-η/2) * cost η := by
  have hh : Fast (fun i => A l f i * F i) η D := by
    intro i _
    rw [counted]
    exact hf _ hF i
  have he (i : ℕ) : Delta.dualAt l f y t v i * (F i * wave θ i) =
      (A l f i * F i) * osc l v y t θ i := by
    rw [Delta.dualAt,Delta.terms,sample,osc,phase]
    ring
  simp_rw [he]
  exact osc_bound l v y t θ hη hη' hD hh n
end GLPrime.Eisen.Osc
end
end

-- Osc.Absolute
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Osc
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Smooth GLPrime.Smooth.Smoothed GLPrime.Smooth.Dual
open GLPrime.Line.Series (count)
open OGP
open Adjoint (A params conductor)
open Periodic (Uniform Fast evaluate counted)
variable {ξ : DirichletCharacter ℂ N} {f g w' : ℕ → ℂ}
variable {X Y T D E R H K B U M c η ε ρ θ : ℝ}
open Periodic (cut Cubic)
def loadAt (f : ℕ → ℂ) (ρ : ℝ) (n : ℕ) := ‖f n‖ / (n:ℝ)^ρ
def Budget (f : ℕ → ℂ) (ρ D : ℝ) :=
  ∀ n : ℕ, (∑ i ∈ Ioc 0 n, loadAt f ρ i) ≤ D
lemma load_nn (f : ℕ → ℂ) (ρ : ℝ) (n : ℕ) : 0 ≤ loadAt f ρ n := by
  rw [loadAt]
  positivity
lemma budget_exists (hf : Form N k ξ f) (hρ : 1 < ρ) :
    ∃ D : ℝ, 1 ≤ D ∧ Budget (A k f) ρ D := by
  have hh := (Adjoint.A_plain_sum k f hf (by simpa using hρ : 1 < (ρ:ℂ).re)).norm
  refine ⟨max 1 (∑' i, ‖LSeries.term (A k f) (ρ:ℂ) i‖),le_max_left _ _,fun n => ?_⟩
  refine le_trans ?_ (le_max_right _ _)
  refine le_trans ?_ (hh.sum_le_tsum (Ioc 0 n) fun i _ => norm_nonneg _)
  refine sum_le_sum fun i hi => ?_
  rw [LSeries.norm_term_eq,ite_eq_right (mem_Ioc.mp hi).1.ne',Complex.ofReal_re,loadAt]
lemma load_dilation (g : ℕ → ℂ) (hd : 0 < d) (n : ℕ) :
    loadAt (cut g d) ρ (d*n) = 1/(d:ℝ)^ρ * loadAt g ρ n := by
  rw [loadAt,Periodic.cut_dvd g hd,loadAt,Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity)]
  ring
lemma budget_cut (hρ : 0 ≤ ρ) (hf : Budget f ρ D) (hd : 0 < d) :
    Budget (cut f d) ρ D := by
  intro n
  rw [← sum_filter_of_ne (p:=fun i => d ∣ i) (by
    intro i _ h
    by_contra hv
    exact h (by simp [loadAt,Periodic.cut,hv])),
    DM.Mark.sum_multiples hd n (fun i _ => loadAt (cut f d) ρ i)]
  simp_rw [load_dilation f hd]
  rw [← mul_sum]
  exact (mul_le_of_le_one_left (sum_nonneg (fun i _ => load_nn _ _ _))
    (one_div_le_one_div_of_le zero_lt_one (Real.one_le_rpow (by exact_mod_cast hd) hρ) |>.trans_eq
      (div_one _))).trans (hf _)
lemma budget_prime (hρ : 0 ≤ ρ) (hf : Budget f ρ D) (hk : Cubic f K)
    (hK : 0 ≤ K) (hp : p.Prime) :
    Budget (fun n => f (p*n)) ρ (3*K*D) := by
  obtain ⟨a,b,c,ha,hb,hc,h⟩ := hk p hp
  intro n
  refine le_trans (b := ∑ i ∈ Ioc 0 n, (K*loadAt f ρ i + K*loadAt (cut f p) ρ i +
    K*loadAt (cut f (p^2)) ρ i)) (sum_le_sum fun i hi => ?_) ?_
  · simp only [loadAt,h _ (mem_Ioc.mp hi).1,← mul_div_assoc,← add_div]
    refine div_le_div_of_nonneg_right ((norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) (by positivity)
    all_goals rw [norm_mul];gcongr
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum]
  refine le_trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hf n) hK)
    (mul_le_mul_of_nonneg_left (budget_cut hρ hf hp.pos n) hK))
    (mul_le_mul_of_nonneg_left (budget_cut hρ hf (pow_pos hp.pos 2) n) hK)) (le_of_eq ?_)
  ring
end GLPrime.Eisen.Osc
end
end

-- Osc.Mass
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Osc
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Smooth GLPrime.Smooth.Smoothed GLPrime.Smooth.Dual
open GLPrime.Line.Series (count)
open OGP
open Adjoint (A params conductor)
open Periodic (Uniform Fast evaluate counted)
variable {ξ : DirichletCharacter ℂ N} {f g w' : ℕ → ℂ}
variable {X Y T D E R H K B U M c η ε ρ θ : ℝ}
open Periodic (cut Cubic)
structure L1 (f : ℕ → ℂ) (D : ℝ) : Prop where
  zero : f 0 = 0
  bound (n : ℕ) : ∑ i ∈ Ioc 0 n, ‖f i‖ ≤ D
theorem L1.range (h : L1 f D) (n : ℕ) : (∑ i ∈ Finset.range n, ‖f i‖) ≤ D := by
  have he : Ioc 0 n ⊆ Finset.range (n+1) := by
    intro i hi;exact mem_range.mpr (Nat.lt_succ_of_le (mem_Ioc.mp hi).2)
  have hh : (∑ i ∈ Ioc 0 n, ‖f i‖) = ∑ i ∈ Finset.range (n+1), ‖f i‖ := by
    apply sum_subset he
    intro i hi ht
    have : i = 0 := by simp only [mem_range,mem_Ioc] at hi ht;omega
    rw [this,h.zero,norm_zero]
  refine le_trans ?_ (h.bound n)
  rw [hh,sum_range_succ]
  exact le_add_of_nonneg_right (norm_nonneg _)
theorem L1.sum (h : L1 f D) : Summable f :=
  (summable_of_sum_range_le (fun _ => norm_nonneg _) h.range).of_norm
theorem L1.total (h : L1 f D) : ‖∑' i, f i‖ ≤ D :=
  (norm_tsum_le_tsum_norm h.sum.norm).trans (Real.tsum_le_of_sum_range_le (fun _ => norm_nonneg _) h.range)
theorem L1.scale (h : L1 f D) (hK : 0 ≤ K) (hg : ∀ i, ‖g i‖ ≤ K * ‖f i‖) :
    L1 g (K*D) := by
  refine ⟨norm_le_zero_iff.mp (by simpa only [h.zero,norm_zero,mul_zero] using hg 0),fun n => ?_⟩
  refine le_trans (sum_le_sum (s:=Ioc 0 n) (fun i _ => hg i)) ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (h.bound _) hK
theorem L1.under (h : L1 f D) (hg : ∀ i, ‖g i‖ ≤ ‖f i‖) : L1 g D := by
  simpa only [one_mul] using h.scale (g:=g) zero_le_one (fun i => by simpa using hg i)
theorem L1.mul (h : L1 f D) (hg : ∀ i, ‖g i‖ ≤ 1) :
    L1 (fun i => f i * g i) D :=
  h.under fun i => by rw [norm_mul];exact mul_le_of_le_one_right (norm_nonneg _) (hg i)
theorem L1.of_budget (hf : Budget f ρ D) (hK : 0 ≤ K) (hg : g 0 = 0)
    (hb : ∀ i : ℕ, 0 < i → ‖g i‖ ≤ K*loadAt f ρ i) : L1 g (K*D) := by
  refine ⟨hg,fun n => ?_⟩
  refine le_trans (sum_le_sum (s:=Ioc 0 n) (fun i hi => hb i (mem_Ioc.mp hi).1)) ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (hf n) hK
def select (p : ℕ) (f : ℕ → ℂ) (n : ℕ) := if p ∣ n then f n else 0
lemma select_budget (hp : p.Prime) (hρ : 0 ≤ ρ) (hf : Budget f ρ D)
    (hK : 0 ≤ K) (hc : Cubic f K) : Budget (select p f) ρ (1/(p:ℝ)^ρ*(3*K*D)) := by
  have he : select p f = cut (fun n => f (p*n)) p := by
    funext i
    rw [select,Periodic.cut]
    split
    · rename_i hi;rw [Nat.mul_div_cancel' hi]
    rfl
  intro n
  rw [he,← sum_filter_of_ne (p:=fun i => p ∣ i) (by
    intro i _ h
    by_contra hv
    exact h (by simp [loadAt,Periodic.cut,hv])),
    DM.Mark.sum_multiples hp.pos n (fun i _ => loadAt (cut (fun n => f (p*n)) p) ρ i)]
  simp_rw [load_dilation _ hp.pos]
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (budget_prime hρ hf hc hK hp _) (by positivity)
lemma select_L1 (hp : p.Prime) (hρ : 0 ≤ ρ) (hf : Budget f ρ D)
    (hK : 0 ≤ K) (hc : Cubic f K) (hT : 0 ≤ T) (hg : g 0 = 0)
    (hb : ∀ i : ℕ, 0 < i → ‖g i‖ ≤ T*loadAt f ρ i) :
    L1 (select p g) (T * (1/(p:ℝ)^ρ*(3*K*D))) := by
  refine L1.of_budget (select_budget hp hρ hf hK hc) hT (by simp [select,hg]) ?_
  intro i hi
  by_cases h : p ∣ i
  · simpa [select,h,loadAt] using hb i hi
  simp [select,h,loadAt]
end GLPrime.Eisen.Osc
end
end

-- Osc.Decay
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Osc
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Smooth GLPrime.Smooth.Smoothed GLPrime.Smooth.Dual
open GLPrime.Line.Series (count)
open OGP
open Adjoint (A params conductor)
open Periodic (Uniform Fast evaluate counted)
variable {ξ : DirichletCharacter ℂ N} {f g w' : ℕ → ℂ}
variable {X Y T D E R H K B U M c η ε ρ θ : ℝ}
open Periodic (cut Cubic)
open Delta (terms base dualAt)
variable (k : ℕ) (f : ℕ → ℂ)
theorem interpolate {p C Y : ℝ} (hC : 0 ≤ C) (hY : 0 < Y) (h : p ≤ C)
    (h' : p ≤ C*Y) {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) :
    p ≤ C * Y^δ := by
  rcases le_total Y 1 with h₁|h₁
  · apply h'.trans
    apply mul_le_mul_of_nonneg_left _ hC
    exact (Real.rpow_one _).symm.le.trans (Real.rpow_le_rpow_of_exponent_ge hY h₁ hδ')
  exact h.trans (le_mul_of_one_le_right hC (Real.one_le_rpow h₁ hδ))
lemma norm_terms (F : ℂ → ℂ) (x t σ C : ℝ) (hn : 0 < n)
    (h : ‖kernel F (x-Real.log n) t‖ ≤ C * (Real.exp x/n)^σ) :
    ‖terms k f F x t n‖ ≤ C * (Real.exp x)^σ * loadAt (A k f) (1/2+σ) n := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [terms,sample,norm_mul,norm_mul,norm_raw hn]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by positivity))
    (norm_nonneg _)).trans_eq ?_
  rw [loadAt,Real.div_rpow (Real.exp_pos _).le hp.le,Real.rpow_add hp,Real.rpow_neg hp.le]
  ring
def directCost (σ : ℝ) := mass * Real.exp (σ^2 / 2)
lemma direct_terms (x t σ : ℝ) (hn : 0 < n) :
    ‖base k f x t n‖ ≤ directCost σ * (Real.exp x)^σ * loadAt (A k f) (1/2+σ) n := by
  refine norm_terms _ _ _ _ _ _ _ hn ?_
  let y := x-Real.log n
  have he : kernel (fun _ => 1) y t = (mass:ℂ) * gauss y * wave y t :=
    mul_left_cancel₀ (by exact Complex.exp_ne_zero _ : raw n ≠ 0) (sample_one x t n)
  rw [he,norm_mul,wave_norm,mul_one,norm_mul,Complex.norm_of_nonneg mass_pos.le,
    Complex.norm_of_nonneg (gauss_pos _).le,directCost,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ mass_pos.le
  have hm : Real.exp x / n = Real.exp y := by
    rw [show y = x-Real.log n by rfl,Real.exp_sub,Real.exp_log (by positivity : 0 < (n:ℝ))]
  rw [hm,← Real.exp_mul,← Real.exp_add,gauss,Real.exp_le_exp]
  nlinarith [sq_nonneg (σ+y)]
def KernelBound (k : ℕ) (C : ℝ) :=
  ∀ (v : Bool) (x t : ℝ), ‖kernel (transform (params k v)) x t‖ ≤ C * Real.exp x * (1+|t|)^3
lemma bound_exists : ∃ C : ℝ, 1 ≤ C ∧ momentCost 0 ≤ C ∧ KernelBound k C := by
  obtain ⟨C,hC,hc⟩ := kernel_right _ (Adjoint.params_bound k true)
  obtain ⟨D,hD,hd⟩ := kernel_right _ (Adjoint.params_bound k false)
  refine ⟨max (max 1 (momentCost 0)) (max C D),(le_max_left _ _).trans (le_max_left _ _),
    (le_max_right _ _).trans (le_max_left _ _),?_⟩
  intro v x t
  cases v
  · refine (hd x t).trans ?_
    gcongr
    exact (le_max_right _ _).trans (le_max_right _ _)
  refine (hc x t).trans ?_
  gcongr
  exact (le_max_left _ _).trans (le_max_right _ _)
lemma dual_terms (hB : 1 ≤ B) (hm : momentCost 0 ≤ B) (hk : KernelBound k B)
    (v : Bool) (x t σ : ℝ) (hs : 0 ≤ σ) (hs' : σ ≤ 1) (hn : 0 < n) :
    ‖dualAt k f x t v n‖ ≤ B * (1+|t|)^3 * (Real.exp x)^σ * loadAt (A k f) (1/2+σ) n := by
  refine norm_terms _ _ _ _ _ _ _ hn ?_
  refine interpolate (by positivity) (by positivity) ?_ ?_ hs hs'
  · exact (kernel_mid _ _ _).trans (hm.trans (le_mul_of_one_le_right (by linarith)
      (one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _)))))
  refine (hk v _ _).trans_eq ?_
  rw [Real.exp_sub,Real.exp_log (by positivity : 0 < (n:ℝ))]
  ring
end GLPrime.Eisen.Osc
end
end

-- Osc.Cutoff
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Osc
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Smooth GLPrime.Smooth.Smoothed GLPrime.Smooth.Dual
open GLPrime.Line.Series (count)
open OGP
open Adjoint (A params conductor)
open Periodic (Uniform Fast evaluate counted)
variable {ξ : DirichletCharacter ℂ N} {f g w' : ℕ → ℂ}
variable {X Y T D E R H K B U M c η ε ρ θ : ℝ}
open Periodic (cut Cubic)
lemma tail_load (hH : 0 < H) (hi : H < n) (hρ : ρ ≤ η) :
    loadAt f η n ≤ H^(ρ-η)*loadAt f ρ n := by
  have hn := hH.trans hi
  have he : loadAt f η n = (n:ℝ)^(ρ-η) * loadAt f ρ n := by
    rw [loadAt,loadAt,Real.rpow_sub hn]
    have hh := Real.rpow_pos_of_pos hn ρ
    field_simp
  rw [he]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hH hi.le (sub_nonpos.mpr hρ)) (load_nn _ _ _)
lemma truncate_sum (hf : Budget f ρ D) (hH : 0 < H) (hρ : ρ ≤ η) (hT : 0 ≤ T)
    (hg : g 0 = 0) (hb : ∀ i : ℕ, H < i → ‖g i‖ ≤ T*loadAt f η i) :
    ‖(∑' i, g i) - ∑ i ∈ Ioc 0 ⌊H⌋₊, g i‖ ≤ T * H^(ρ-η) * D := by
  let h (i : ℕ) := if i ∈ Ioc 0 ⌊H⌋₊ then g i else 0
  let r (i : ℕ) := g i - h i
  have hr : L1 r (T*H^(ρ-η)*D) := by
    refine L1.of_budget hf (by positivity) (by simp [r,h,hg]) ?_
    intro i hi
    by_cases hiH : (i:ℝ) ≤ H
    · have hh := mem_Ioc.mpr ⟨hi,Nat.le_floor hiH⟩
      simp only [r,h,ite_eq_left hh,sub_self,norm_zero]
      exact mul_nonneg (by positivity) (load_nn _ _ _)
    have hp := lt_of_not_ge hiH
    have hh : i ∉ Ioc 0 ⌊H⌋₊ := fun he => hiH (Nat.le_floor_iff hH.le |>.mp (mem_Ioc.mp he).2)
    rw [show r i = g i by simp only [r,h,ite_eq_right hh,sub_zero],mul_assoc]
    exact (hb _ hp).trans (mul_le_mul_of_nonneg_left (tail_load hH hp hρ) hT)
  have hh : HasSum h (∑ i ∈ Ioc 0 ⌊H⌋₊, g i) := by
    have hv : HasSum h (∑ i ∈ Ioc 0 ⌊H⌋₊, h i) := (hasSum_sum_of_ne_finset_zero (s:=Ioc 0 ⌊H⌋₊) (f:=h)
      (fun i hi => by simp only [h,ite_eq_right hi]))
    have he : (∑ i ∈ Ioc 0 ⌊H⌋₊, h i) = ∑ i ∈ Ioc 0 ⌊H⌋₊, g i :=
      sum_congr rfl (fun i hi => ite_eq_left hi)
    rwa [he] at hv
  have he : (∑' i, g i) = (∑' i, r i) + ∑ i ∈ Ioc 0 ⌊H⌋₊, g i := by
    exact ((hr.sum.hasSum.add hh).congr_fun (fun i => by simp [r])).tsum_eq
  rw [he,add_sub_cancel_right]
  exact hr.total
lemma remove_prime (p : ℕ) (hs : L1 (select p g) D) (hw : ∀ i, ‖w' i‖ ≤ 1)
    (hf : Summable (fun i => g i * w' i)) :
    ‖∑' i, g i * (if p ∣ i then 0 else w' i)‖ ≤ ‖∑' i, g i * w' i‖ + D := by
  have hh := hs.mul hw
  have he (i : ℕ) : g i * (if p ∣ i then 0 else w' i) =
      g i * w' i - select p g i * w' i := by
    by_cases h : p ∣ i <;> simp [select,h]
  simp_rw [he]
  rw [hf.tsum_sub hh.sum]
  exact (norm_sub_le _ _).trans (add_le_add le_rfl hh.total)
end GLPrime.Eisen.Osc
end
end

-- Osc.Frequency
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Osc
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Smooth GLPrime.Smooth.Smoothed GLPrime.Smooth.Dual
open GLPrime.Line.Series (count)
open OGP
open Adjoint (A params conductor)
open Periodic (Uniform Fast evaluate counted)
variable {ξ : DirichletCharacter ℂ N} {f g w' : ℕ → ℂ}
variable {X Y T D E R H K B U M c η ε ρ θ : ℝ}
open Periodic (cut Cubic)
open Delta (mask Modulus series dualAt)
variable {r : ℕ} [NeZero Q] (M₀ : Modulus r p Q) {b : ZMod Q}
lemma mask_norm (x : ZMod Q) : ‖mask x‖ ≤ 1 := by rw [mask];split <;> simp
lemma mask_split [NeZero r] (M₀ : Modulus r p Q) (n : ℕ) :
    mask (n:ZMod Q) = if p ∣ n then 0 else mask (n:ZMod r) := by
  simp only [mask,ZMod.isUnit_iff_coprime,M₀.eq,Nat.coprime_mul_iff_right]
  have h : n.Coprime p ↔ ¬p ∣ n := Nat.coprime_comm.trans M₀.prime.coprime_iff_not_dvd
  by_cases hp : p ∣ n <;> simp [h,hp]
include M₀
lemma inverse_witness {u : ℤ} (hb : IsUnit b)
    (hv : ZMod.castHom M₀.aux (ZMod p) b * (u:ZMod p) = m) :
    ∃ j : ℤ, (((b⁻¹).val:ℤ)*m) = u+p*j := by
  have h : ((p:ℤ) ∣ (((b⁻¹).val:ℤ)*m - u)) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [← hv,← map_natCast (ZMod.castHom M₀.aux (ZMod p)) (b⁻¹).val,ZMod.natCast_zmod_val,
      ← mul_assoc,← map_mul,ZMod.inv_mul_of_unit _ hb,map_one,one_mul,sub_self]
  obtain ⟨j,hj⟩ := h
  exact ⟨j,by linarith⟩
lemma frequency_identity [NeZero (m*r)] (hm : 0 < m) (j u : ℤ)
    (hj : (((b⁻¹).val:ℤ)*m) = u+p*j) (n : ℕ) :
    stdAddChar (b⁻¹ * (n:ZMod Q)) =
      stdAddChar ((j:ZMod (m*r)) * (n:ZMod (m*r))) *
        wave (2*Real.pi*u/((m:ℝ)*Q)) n := by
  have h₁ := ZMod.stdAddChar_coe (N:=Q) (((b⁻¹).val:ℤ)*n)
  have h₂ := ZMod.stdAddChar_coe (N:=m*r) (j*n)
  rw [Int.cast_mul,Int.cast_natCast,Int.cast_natCast,ZMod.natCast_zmod_val] at h₁
  rw [Int.cast_mul,Int.cast_natCast] at h₂
  rw [h₁,h₂,wave,← Complex.exp_add]
  push_cast
  congr 1
  have hu : (u:ℂ) = ((b⁻¹).val:ℂ)*m-p*j := by
    have h : (u:ℤ) = ((b⁻¹).val:ℤ)*m-p*j := by linarith
    exact_mod_cast h
  have he : (Q:ℂ) = r*(p:ℂ) := by exact_mod_cast M₀.eq
  have hr : (r:ℂ) ≠ 0 := by exact_mod_cast M₀.base_pos.ne'
  have hp : (p:ℂ) ≠ 0 := by exact_mod_cast M₀.prime.ne_zero
  have hm' : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [hu,he]
  field_simp [hm']
  ring
end GLPrime.Eisen.Osc
end
end

-- Osc.Split
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Osc
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Smooth GLPrime.Smooth.Smoothed GLPrime.Smooth.Dual
open GLPrime.Line.Series (count)
open OGP
open Adjoint (A params conductor)
open Periodic (Uniform Fast evaluate counted)
variable {ξ : DirichletCharacter ℂ N} {f g w' : ℕ → ℂ}
variable {X Y T D E R H K B U M c η ε ρ θ : ℝ}
open Periodic (cut Cubic)
open Delta (mask Modulus series dualAt)
variable {r : ℕ} [NeZero Q] (M₀ : Modulus r p Q) {b : ZMod Q}
include M₀
theorem low_period {u : ℤ} (hu : |(u:ℝ)| ≤ 1) (hm : 0 < m)
    (hv : ZMod.castHom M₀.aux (ZMod p) b * (u:ZMod p) = m) :
    ∃ (F : ZMod (m*r) → ℂ) (θ : ℝ), (∀ x, ‖F x‖ ≤ 1) ∧ |θ| ≤ 2*Real.pi/Q ∧
      ∀ n : ℕ, Delta.out b n = if p ∣ n then 0 else F n * wave θ n := by
  have hq := NeZero.pos Q
  by_cases hb : IsUnit b
  · let _ : NeZero r := ⟨M₀.base_pos.ne'⟩
    let _ : NeZero m := ⟨hm.ne'⟩
    obtain ⟨j,hj⟩ := inverse_witness M₀ hb hv
    let F (x : ZMod (m*r)) := mask (ZMod.castHom (dvd_mul_left r m) (ZMod r) x) *
      stdAddChar ((j:ZMod (m*r))*x)
    refine ⟨F,2*Real.pi*u/((m:ℝ)*Q),fun x => ?_,?_,fun n => ?_⟩
    · unfold F
      rw [norm_mul,Delta.norm_e,mul_one]
      exact mask_norm _
    · rw [abs_div,abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi),
        abs_of_pos (by positivity : (0:ℝ) < m*Q)]
      exact (div_le_div_of_nonneg_right (mul_le_of_le_one_right (by positivity) hu)
        (by positivity)).trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hm)))
    rw [Delta.out,mask_split M₀,show mask b = 1 by rw [mask,ite_eq_left hb],one_mul]
    split
    · rw [zero_mul]
    unfold F
    rw [frequency_identity M₀ hm j u hj n,map_natCast,mul_assoc (mask _)]
  refine ⟨fun _ => 0,0,by simp,by rw [abs_zero];positivity,fun n => ?_⟩
  simp [Delta.out,mask,hb]
lemma at_positive (hm : 0 < m) (hv : ZMod.castHom M₀.aux (ZMod p) b = (m:ZMod p)) :
    ∃ (F : ZMod (m*r) → ℂ) (θ : ℝ), (∀ x, ‖F x‖ ≤ 1) ∧ |θ| ≤ 2*Real.pi/Q ∧
      ∀ n : ℕ, Delta.out b n = if p ∣ n then 0 else F n * wave θ n :=
  low_period M₀ (u:=1) (by norm_num) hm (by simpa using hv)
lemma at_negative (hm : 0 < m) (hv : ZMod.castHom M₀.aux (ZMod p) b = (m:ZMod p)) :
    ∃ (F : ZMod (m*r) → ℂ) (θ : ℝ), (∀ x, ‖F x‖ ≤ 1) ∧ |θ| ≤ 2*Real.pi/Q ∧
      ∀ n : ℕ, Delta.out (-b) n = if p ∣ n then 0 else F n * wave θ n :=
  low_period M₀ (u:=-1) (by norm_num) hm (by rw [map_neg,hv,Int.cast_neg,Int.cast_one,neg_mul_neg,mul_one])
lemma at_reduced (hm : 0 < m) (hp : m < p) (hv : ZMod.castHom M₀.aux (ZMod p) b = (m:ZMod p)) :
    ¬p ∣ b.val := by
  intro hd
  have he : (m:ZMod p) = 0 := by
    rw [← hv,← ZMod.natCast_zmod_val b,map_natCast,ZMod.natCast_eq_zero_iff]
    exact hd
  exact Nat.not_dvd_of_pos_of_lt hm hp ((ZMod.natCast_eq_zero_iff _ _).mp he)
end GLPrime.Eisen.Osc
end
end

-- Osc.Data
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Osc
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Smooth GLPrime.Smooth.Smoothed GLPrime.Smooth.Dual
open GLPrime.Line.Series (count)
open OGP
open Adjoint (A params conductor)
open Periodic (Uniform Fast evaluate counted)
variable {ξ : DirichletCharacter ℂ N} {f g w' : ℕ → ℂ}
variable {X Y T D E R H K B U M c η ε ρ θ : ℝ}
open Periodic (cut Cubic)
open Delta (base dualAt mask series Modulus)
variable {W : ℝ} {r : ℕ} {v : Bool}
structure Data (k : ℕ) (f : ℕ → ℂ) (η : ℝ) (j : ℕ) (ε R : ℝ) : Prop where
  pos : 0 < η
  small : η ≤ 1/4
  epos : 0 < ε
  esmall : ε ≤ 1/4
  large : 100 ≤ R
  per : ∀ q : ℕ, 0 < q → Uniform (A k f) q η (R*(q:ℝ)^j)
  mass : Budget (A k f) (1+ε) R
  cub : Cubic (A k f) R
  kern : KernelBound k R
  mid : momentCost 0 ≤ R
  step : momentCost 1 ≤ R
  cost : Osc.cost η ≤ R
  first : directCost (1/2+ε) ≤ R
lemma prepare (hf : Form N k ξ f) (hn : ¬HolShift.HasCM f) :
    ∃ (η : ℝ) (j : ℕ), 0 < η ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1/4 →
      ∀ᶠ R : ℝ in atTop, Data k f η j ε R := by
  obtain ⟨η,D,j,hη,hη',hd,h⟩ := Periodic.periodic hf hn
  obtain ⟨K,hK,hc⟩ := Periodic.A_cubic k f hf
  obtain ⟨B,hB,hb,hb'⟩ := bound_exists k
  refine ⟨η,j,hη,fun ε hε hε' => ?_⟩
  obtain ⟨E,hE,he⟩ := budget_exists hf (by linarith : 1 < 1+ε)
  filter_upwards [eventually_ge_atTop 100,eventually_ge_atTop D,eventually_ge_atTop K,
    eventually_ge_atTop B,eventually_ge_atTop E,eventually_ge_atTop (momentCost 1),
    eventually_ge_atTop (cost η),eventually_ge_atTop (directCost (1/2+ε))]
    with R hR hd' hk' hh' he' hstep hcost hdir
  refine ⟨hη,hη',hε,hε',hR,?_,fun n => (he n).trans he',?_,?_,hb.trans hh',hstep,hcost,hdir⟩
  · intro q hq F hF n
    exact (h q hq F hF n).trans (by gcongr)
  · intro p hp
    obtain ⟨a,b,c,ha,hb,hc,hp⟩ := hc p hp
    exact ⟨a,b,c,ha.trans hk',hb.trans hk',hc.trans hk',hp⟩
  intro v x t
  exact (hb' v x t).trans (by gcongr)
def height (R y t σ : ℝ) := R * (1+|t|)^3 * (Real.exp y)^σ
variable (h : Data k f η j ε R)
include h
lemma Data.one : 1 ≤ R := by linarith [h.large]
lemma Data.nn : 0 ≤ R := zero_le_one.trans h.one
lemma Data.raw (x t : ℝ) (hn : 0 < n) :
    ‖base k f x t n‖ ≤ R*(Real.exp x)^(1/2+ε)*loadAt (A k f) (1+ε) n := by
  refine (direct_terms k f x t (1/2+ε) hn).trans ?_
  rw [show (1:ℝ)/2+(1/2+ε) = 1+ε by ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h.first (by positivity)) (load_nn _ _ _)
lemma Data.dual (v : Bool) (y t : ℝ) (hn : 0 < n) :
    ‖dualAt k f y t v n‖ ≤ height R y t (1/2+ε)*loadAt (A k f) (1+ε) n := by
  have he := dual_terms k f h.one h.mid h.kern v y t (1/2+ε)
    (by linarith [h.epos]) (by linarith [h.esmall]) hn
  rwa [show (1:ℝ)/2+(1/2+ε) = 1+ε by ring] at he
lemma Data.end_bound (v : Bool) (y t : ℝ) (hn : 0 < n) :
    ‖dualAt k f y t v n‖ ≤ height R y t 1*loadAt (A k f) (3/2) n := by
  have he := dual_terms k f h.one h.mid h.kern v y t 1 zero_le_one le_rfl hn
  rwa [show (1:ℝ)/2+1 = 3/2 by norm_num] at he
omit h in
lemma zero (k : ℕ) (f : ℕ → ℂ) (T : ℂ → ℂ) (x t : ℝ) :
    Delta.terms k f T x t 0 = 0 := by
  rw [Delta.terms,A,LSeries.convolution_map_zero,zero_mul]
end GLPrime.Eisen.Osc
end
end

-- Osc.Prices
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Osc
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Smooth GLPrime.Smooth.Smoothed GLPrime.Smooth.Dual
open GLPrime.Line.Series (count)
open OGP
open Adjoint (A params conductor)
open Periodic (Uniform Fast evaluate counted)
variable {ξ : DirichletCharacter ℂ N} {f g w' : ℕ → ℂ}
variable {X Y T D E R H K B U M c η ε ρ θ : ℝ}
open Periodic (cut Cubic)
open Delta (base dualAt mask series Modulus)
variable {W : ℝ} {r : ℕ} {v : Bool}
variable (h : Data k f η j ε R)
include h
lemma Data.base_L1 (x t : ℝ) : L1 (base k f x t) (R*(Real.exp x)^(1/2+ε)*R) :=
  L1.of_budget h.mass (by have := h.nn;positivity) (zero _ _ _ _ _) (fun _ => h.raw x t)
lemma Data.base_p (hp : p.Prime) (x t : ℝ) :
    L1 (select p (base k f x t)) (R*(Real.exp x)^(1/2+ε)*(1/(p:ℝ)^(1+ε)*(3*R*R))) :=
  select_L1 hp (by linarith [h.epos]) h.mass h.nn h.cub (by have := h.nn;positivity)
    (zero _ _ _ _ _) (fun _ => h.raw x t)
lemma Data.dual_L1 (v : Bool) (y t : ℝ) : L1 (dualAt k f y t v) (height R y t (1/2+ε)*R) :=
  L1.of_budget h.mass (by have := h.nn;unfold height;positivity) (zero _ _ _ _ _) (fun _ => h.dual v y t)
lemma Data.dual_p (hp : p.Prime) (v : Bool) (y t : ℝ) :
    L1 (select p (dualAt k f y t v)) (height R y t (1/2+ε)*(1/(p:ℝ)^(1+ε)*(3*R*R))) :=
  select_L1 hp (by linarith [h.epos]) h.mass h.nn h.cub (by have := h.nn;unfold height;positivity)
    (zero _ _ _ _ _) (fun _ => h.dual v y t)
omit h in
lemma twist_norm {χ : DirichletCharacter ℂ q} (hg : L1 g D) : ‖Delta.twist g χ‖ ≤ D :=
  (hg.mul (g:=fun n => χ n) (fun _ => χ.norm_le_one _)).total
omit h in
lemma test_norm {F : ZMod q → ℂ} (hF : ∀ x, ‖F x‖ ≤ 1) (θ : ℝ) (n : ℕ) :
    ‖F n * wave θ n‖ ≤ 1 := by rw [norm_mul,wave_norm,mul_one];exact hF _
lemma Data.tail (v : Bool) (y t θ : ℝ) (hH : 0 < H) {F : ZMod q → ℂ} (hF : ∀ x, ‖F x‖ ≤ 1) :
    ‖(∑' i : ℕ, dualAt k f y t v i * (F i * wave θ i)) -
       ∑ i ∈ Ioc 0 ⌊H⌋₊, dualAt k f y t v i * (F i * wave θ i)‖ ≤
      height R y t 1 * H^(1+ε-3/2) * R := by
  refine truncate_sum h.mass hH (by linarith [h.esmall] : 1+ε ≤ 3/2)
    (by have := h.nn;unfold height;positivity) ?_ ?_
  · rw [dualAt,zero,zero_mul]
  intro i hi
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (test_norm hF _ _)).trans
    (h.end_bound _ _ _ (by exact_mod_cast hH.trans hi : 0 < i))
lemma Data.series_bound [NeZero Q] {b : ZMod Q} (hp : p.Prime) (v : Bool) (y t θ : ℝ)
    (hH : 0 < H) (hq : 0 < q) {F : ZMod q → ℂ} (hF : ∀ x, ‖F x‖ ≤ 1)
    (hv : ∀ n : ℕ, Delta.out b n = if p ∣ n then 0 else F n * wave θ n) :
    ‖series b (dualAt k f y t v)‖ ≤
      (R*(q:ℝ)^j * variation t θ ⌊H⌋₊ * (⌊H⌋₊:ℝ)^(1/2-η/2) * Osc.cost η +
        height R y t 1 * H^(1+ε-3/2) * R) +
      height R y t (1/2+ε)*(1/(p:ℝ)^(1+ε)*(3*R*R)) := by
  simp only [Delta.series,hv]
  have hs := ((h.dual_L1 v y t).mul (test_norm hF θ)).sum
  refine (remove_prime p (h.dual_p hp v y t) (test_norm hF θ) hs).trans ?_
  refine add_le_add_left ?_ _
  rw [add_comm]
  refine (norm_le_norm_sub_add _ _).trans (add_le_add (h.tail v y t θ hH hF) ?_)
  exact truncated k v y t θ h.pos h.small (by have := h.nn;positivity) (h.per q hq) F hF _
end GLPrime.Eisen.Osc
end
end

-- Osc.Scale
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Osc
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Smooth GLPrime.Smooth.Smoothed GLPrime.Smooth.Dual
open GLPrime.Line.Series (count)
open OGP
open Adjoint (A params conductor)
open Periodic (Uniform Fast evaluate counted)
variable {ξ : DirichletCharacter ℂ N} {f g w' : ℕ → ℂ}
variable {X Y T D E R H K B U M c η ε ρ θ : ℝ}
open Periodic (cut Cubic)
open Delta (base dualAt mask series Modulus)
variable {W : ℝ} {r : ℕ} {v : Bool}
open Real (exp log)
structure Scale (W R η : ℝ) (j : ℕ) (ε : ℝ) : Prop where
  large : 100 ≤ R
  one : 1 ≤ W
  long : R^2400 ≤ W
  gap : R^(4000+200*j) ≤ W^η
  small : (W^4)^ε ≤ R
lemma get_scale (hη : 0 < η) :
    ∃ δ ε : ℝ, 0 < δ ∧ 0 < ε ∧ ε ≤ 1/4 ∧
      ∀ᶠ W : ℝ in atTop, Scale W (W^δ) η j ε := by
  let δ := min (1/2500 : ℝ) (η/((4000+200*j:ℕ):ℝ))
  have hδ : 0 < δ := by dsimp [δ];positivity
  have he : δ ≤ 1/2500 := min_le_left _ _
  refine ⟨δ,δ/4,hδ,by positivity,by linarith,?_⟩
  filter_upwards [(tendsto_rpow_atTop hδ).eventually (eventually_ge_atTop 100),
    eventually_ge_atTop 1] with W hR hW
  have hp : 0 ≤ W := by linarith
  refine ⟨hR,hW,?_,?_,?_⟩
  · rw [← Real.rpow_mul_natCast hp]
    exact (Real.rpow_le_rpow_of_exponent_le hW
      (show δ*((2400:ℕ):ℝ) ≤ 1 by push_cast;linarith)).trans_eq (Real.rpow_one W)
  · rw [← Real.rpow_mul_natCast hp]
    exact Real.rpow_le_rpow_of_exponent_le hW
      ((le_div_iff₀ (by positivity)).mp (min_le_right _ _))
  rw [← Real.rpow_natCast_mul hp]
  exact Real.rpow_le_rpow_of_exponent_le hW (by push_cast;linarith)
def cutoff (W R : ℝ) := W^2*R^1200
namespace Scale
variable (S : Scale W R η j ε)
include S
lemma r1 : 1 ≤ R := by linarith [S.large]
lemma rp : 0 < R := by linarith [S.large]
lemma wp : 0 < W := by linarith [S.one]
lemma below {m : ℕ} (hm : m ≤ 2400) : R^m ≤ W :=
  (pow_le_pow_right₀ S.r1 hm).trans S.long
lemma fourth {m : ℕ} (hm : m ≤ 2400) : W^2 * R^m ≤ W^4 := by
  have := S.wp
  exact (mul_le_mul_of_nonneg_left (S.below hm) (by positivity)).trans
    (by rw [← pow_succ];exact pow_le_pow_right₀ S.one (by decide))
set_option maxRecDepth 10000 in
lemma cut_pos : 0 < cutoff W R := by
  rw [cutoff]
  exact mul_pos (pow_pos S.wp 2) (pow_pos S.rp 1200)
lemma cut_top : cutoff W R ≤ W^4 := S.fourth (by decide)
lemma cut_sqrt : (cutoff W R)^(1/2:ℝ) = W*R^600 := by
  have := S.wp
  have := S.rp
  rw [← Real.sqrt_eq_rpow,show cutoff W R = (W*R^600)^2 by rw [cutoff];ring,
    Real.sqrt_sq (by positivity)]
lemma cut_gap (hη : 0 < η) : R^(4000+200*j) ≤ (cutoff W R)^(η/2) := by
  have := S.wp
  refine S.gap.trans ?_
  calc
    W^η = (W^2)^(η/2) := by rw [← Real.rpow_natCast_mul S.wp.le];push_cast;ring_nf
    _ ≤ _ := Real.rpow_le_rpow (by positivity) (le_mul_of_one_le_right
      (by positivity) (one_le_pow₀ S.r1)) (by positivity)
end Scale
end GLPrime.Eisen.Osc
end
end

-- Osc.Sizes
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Osc
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Smooth GLPrime.Smooth.Smoothed GLPrime.Smooth.Dual
open GLPrime.Line.Series (count)
open OGP
open Adjoint (A params conductor)
open Periodic (Uniform Fast evaluate counted)
variable {ξ : DirichletCharacter ℂ N} {f g w' : ℕ → ℂ}
variable {X Y T D E R H K B U M c η ε ρ θ : ℝ}
open Periodic (cut Cubic)
open Delta (base dualAt mask series Modulus)
variable {W : ℝ} {r : ℕ} {v : Bool}
open Real (exp log)
namespace Scale
variable (S : Scale W R η j ε)
include S
lemma one_plus {t : ℝ} (ht : |t| ≤ R) : 1+|t| ≤ R^2 := by
  nlinarith [S.large]
lemma vertical {t : ℝ} (ht : |t| ≤ R) : R * (1+|t|)^3 ≤ R^7 := by
  have := S.rp
  refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (S.one_plus ht) 3)
    S.rp.le) ?_
  exact le_of_eq (by ring)
lemma modulus_power {Y : ℝ} (hY : 0 < Y) (hy : Y ≤ W^2 * R^96) (hε : 0 < ε) :
    Y^(1/2+ε) ≤ W*R^49 := by
  have := S.wp
  have := S.rp
  have hh : Y^(1/2:ℝ) ≤ W*R^48 := by
    rw [← Real.sqrt_eq_rpow,Real.sqrt_le_iff]
    refine ⟨by positivity,hy.trans_eq ?_⟩
    ring
  have he : Y^ε ≤ R := (Real.rpow_le_rpow hY.le (hy.trans (S.fourth (by decide))) hε.le).trans S.small
  rw [Real.rpow_add hY]
  exact (mul_le_mul hh he (by positivity) (by positivity)).trans_eq (by ring)
lemma tall {t y : ℝ} (ht : |t| ≤ R) (hy : exp y ≤ W^2*R^96) (hε : 0 < ε) :
    height R y t (1/2+ε) ≤ W*R^56 := by
  have := S.wp
  have := S.rp
  exact (mul_le_mul (S.vertical ht) (S.modulus_power (Real.exp_pos y) hy hε)
    (by positivity) (by positivity)).trans_eq (by ring)
lemma base_power {X : ℝ} (hx : X = W^4) : R*X^(1/2+ε) ≤ W^2*R^2 := by
  have := S.rp
  have := S.wp
  have hX : 0 < X := hx ▸ by positivity
  have he : X^(1/2:ℝ) = W^2 := by
    rw [hx,← Real.sqrt_eq_rpow,show W^4 = (W^2)^2 by ring,Real.sqrt_sq (by positivity)]
  rw [Real.rpow_add hX,he,hx]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left S.small (by positivity)) S.rp.le).trans_eq
    (by ring)
lemma aux_factor (hε : 0 < ε) {P : ℝ} (hp : W^2*R^30 ≤ P) :
    1/P^(1+ε)*(3*R*R) ≤ 1/(W^2*R^27) := by
  have := S.wp
  have := S.rp
  have hp' : 1 ≤ P := (one_le_mul_of_one_le_of_one_le (one_le_pow₀ S.one)
    (one_le_pow₀ S.r1)).trans hp
  have he : P ≤ P^(1+ε) := (Real.rpow_one P).symm.le.trans
    (Real.rpow_le_rpow_of_exponent_le hp' (by linarith))
  have hb : 3*R*R ≤ R^3 := calc
    _ ≤ R*R*R := by gcongr;linarith [S.large]
    _ = _ := by ring
  refine (mul_le_mul (one_div_le_one_div_of_le (by positivity) (hp.trans he)) hb
    (by positivity) (by positivity)).trans_eq ?_
  field_simp
lemma tiny {t y : ℝ} (ht : |t| ≤ R) (hy : exp y ≤ W^2*R^96)
    (hε : 0 < ε) {P : ℝ} (hp : W^2*R^30 ≤ P) :
    height R y t (1/2+ε)*(1/P^(1+ε)*(3*R*R)) ≤ W/R^400 := by
  have := S.rp
  have := S.wp
  have hP : 0 < P := lt_of_lt_of_le (by positivity) hp
  refine (mul_le_mul (S.tall ht hy hε) (S.aux_factor hε hp) (by positivity)
    (by positivity)).trans ?_
  have hv := (S.below (by decide : 429 ≤ 2400)).trans (le_self_pow₀ S.one (by decide : (2:ℕ) ≠ 0))
  field_simp
  exact hv
end Scale
end GLPrime.Eisen.Osc
end
end

-- Osc.Short
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Osc
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Smooth GLPrime.Smooth.Smoothed GLPrime.Smooth.Dual
open GLPrime.Line.Series (count)
open OGP
open Adjoint (A params conductor)
open Periodic (Uniform Fast evaluate counted)
variable {ξ : DirichletCharacter ℂ N} {f g w' : ℕ → ℂ}
variable {X Y T D E R H K B U M c η ε ρ θ : ℝ}
open Periodic (cut Cubic)
open Delta (base dualAt mask series Modulus)
variable {W : ℝ} {r : ℕ} {v : Bool}
open Real (exp log)
namespace Scale
variable (S : Scale W R η j ε)
include S
set_option maxRecDepth 10000 in
lemma tail_factor (hε : 0 < ε) :
    (cutoff W R)^(1+ε-3/2) ≤ R/(W*R^600) := by
  have he := (Real.rpow_le_rpow S.cut_pos.le S.cut_top hε.le).trans S.small
  rw [show (1:ℝ)+ε-3/2 = ε-1/2 by ring,Real.rpow_sub S.cut_pos,S.cut_sqrt]
  have := S.rp
  have := S.wp
  exact div_le_div_of_nonneg_right he (by positivity)
set_option maxRecDepth 10000 in
lemma tail_bound {y t : ℝ} (ht : |t| ≤ R) (hy : exp y ≤ W^2*R^96) (hε : 0 < ε) :
    height R y t 1 * (cutoff W R)^(1+ε-3/2) * R ≤ W/R^400 := by
  have := S.wp
  have := S.rp
  have hh : height R y t 1 ≤ R^7 * (W^2*R^96) := by
    rw [height,Real.rpow_one]
    exact mul_le_mul (S.vertical ht) hy (Real.exp_pos _).le (by positivity)
  have hf := mul_le_mul hh (S.tail_factor hε) (Real.rpow_nonneg S.cut_pos.le _) (by positivity)
  refine (mul_le_mul_of_nonneg_right hf S.rp.le).trans ?_
  field_simp
  apply one_le_pow₀ S.r1
set_option maxRecDepth 10000 in
lemma vary_factor (hQ : W^2 ≤ (Q:ℝ)) (hθ : |θ| ≤ 2*Real.pi/Q) :
    1+|θ| * (⌊cutoff W R⌋₊:ℝ) ≤ R^1202 := by
  have := S.wp
  have := S.rp
  have hh : 2*Real.pi ≤ R := by linarith [S.large,Real.pi_lt_four]
  have he : |θ| ≤ R/W^2 := hθ.trans ((div_le_div_of_nonneg_left
    (by positivity : 0 ≤ 2*Real.pi) (by positivity) hQ).trans (div_le_div_of_nonneg_right hh (by positivity)))
  have hv : |θ| * (⌊cutoff W R⌋₊:ℝ) ≤ R^1201 :=
    (mul_le_mul he (Nat.floor_le S.cut_pos.le) (Nat.cast_nonneg _) (by positivity)).trans_eq (by
      rw [cutoff];field_simp)
  rw [show R^1202 = R^1201 * R by rw [← pow_succ]]
  nlinarith [one_le_pow₀ (n:=1201) S.r1,S.large]
set_option maxRecDepth 10000 in
lemma variation_bound {t : ℝ} (ht : |t| ≤ R) (hQ : W^2 ≤ (Q:ℝ)) (hθ : |θ| ≤ 2*Real.pi/Q)
    (hm : momentCost 0 ≤ R) (hs : momentCost 1 ≤ R) :
    variation t θ ⌊cutoff W R⌋₊ ≤ R^1204 := by
  have := S.rp
  have hv := mul_le_mul (S.vary_factor hQ hθ) hm (momentCost_nn _) (by positivity)
  have he := mul_le_mul ((S.one_plus ht).trans (pow_le_pow_right₀ S.r1
    (by decide : 2 ≤ 1202))) hs (momentCost_nn _) (by positivity)
  refine (add_le_add hv he).trans ?_
  rw [← pow_succ,show R^1204 = R^(1202+1)*R by rw [← pow_succ]]
  nlinarith [S.large,show 0 ≤ R^(1202+1) by positivity]
end Scale
end GLPrime.Eisen.Osc
end
end

-- Osc.Save
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Osc
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Smooth GLPrime.Smooth.Smoothed GLPrime.Smooth.Dual
open GLPrime.Line.Series (count)
open OGP
open Adjoint (A params conductor)
open Periodic (Uniform Fast evaluate counted)
variable {ξ : DirichletCharacter ℂ N} {f g w' : ℕ → ℂ}
variable {X Y T D E R H K B U M c η ε ρ θ : ℝ}
open Periodic (cut Cubic)
open Delta (base dualAt mask series Modulus)
variable {W : ℝ} {r : ℕ} {v : Bool}
open Real (exp log)
namespace Scale
variable (S : Scale W R η j ε)
include S
set_option maxRecDepth 10000 in
lemma head_power (hη : 0 < η) (hη' : η ≤ 1/4) :
    (⌊cutoff W R⌋₊:ℝ)^(1/2-η/2) ≤ (W*R^600)/(R^4000*(R^200)^j) := by
  have := S.rp
  have := S.wp
  refine (Real.rpow_le_rpow (by positivity) (Nat.floor_le S.cut_pos.le)
    (by linarith : 0 ≤ 1/2-η/2)).trans ?_
  rw [Real.rpow_sub S.cut_pos,S.cut_sqrt,← pow_mul,← pow_add]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (S.cut_gap hη)
set_option maxRecDepth 10000 in
lemma head_bound (h : Data k f η j ε R) {t : ℝ} (ht : |t| ≤ R)
    (hQ : W^2 ≤ (Q:ℝ)) (hθ : |θ| ≤ 2*Real.pi/Q) (hq : (q:ℝ) ≤ R^200) :
    R*(q:ℝ)^j * variation t θ ⌊cutoff W R⌋₊ * (⌊cutoff W R⌋₊:ℝ)^(1/2-η/2) * cost η ≤ W/R^400 := by
  have := S.rp
  have := S.wp
  have hv := S.variation_bound ht hQ hθ h.mid h.step
  have hf := mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg q)
    hq j) S.rp.le) hv (variation_nonneg _ _ (Nat.cast_nonneg _)) (by positivity)
  have he := mul_le_mul hf (S.head_power h.pos h.small) (by positivity) (by positivity)
  refine (mul_le_mul he h.cost (cost_pos _).le (by positivity)).trans ?_
  field_simp
  apply one_le_pow₀ S.r1
set_option maxRecDepth 10000 in
lemma reflected_save (h : Data k f η j ε R) [NeZero Q] {b : ZMod Q} {t y : ℝ}
    (ht : |t| ≤ R) (hy : exp y ≤ W^2*R^96) (hQ : W^2 ≤ (Q:ℝ))
    (hp : p.Prime) (hl : W^2*R^30 ≤ (p:ℝ)) (hq : 0 < q) (hh : (q:ℝ) ≤ R^200)
    (hf : ∃ (F : ZMod q → ℂ) (θ : ℝ), (∀ x, ‖F x‖ ≤ 1) ∧ |θ| ≤ 2*Real.pi/Q ∧
      ∀ n : ℕ, Delta.out b n = if p ∣ n then 0 else F n * wave θ n) (v : Bool) :
    ‖series b (dualAt k f y t v)‖ ≤ W/R^300 := by
  obtain ⟨F,θ,hF,hθ,he⟩ := hf
  refine (h.series_bound hp v y t θ S.cut_pos hq hF he).trans ?_
  refine (add_le_add (add_le_add (S.head_bound h ht hQ hθ hh)
    (S.tail_bound ht hy h.epos)) (S.tiny ht hy h.epos hl)).trans ?_
  have := S.rp
  have := S.wp
  have h₁ := (show (3:ℝ) ≤ R by linarith [S.large]).trans (le_self_pow₀ S.r1
    (by decide : (100:ℕ) ≠ 0))
  field_simp
  linarith
end Scale
end GLPrime.Eisen.Osc
end
end

-- Osc.Band
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Osc
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Smooth GLPrime.Smooth.Smoothed GLPrime.Smooth.Dual
open GLPrime.Line.Series (count)
open OGP
open Adjoint (A params conductor)
open Periodic (Uniform Fast evaluate counted)
variable {ξ : DirichletCharacter ℂ N} {f g w' : ℕ → ℂ}
variable {X Y T D E R H K B U M c η ε ρ θ : ℝ}
open Periodic (cut Cubic)
open Delta (base dualAt mask series Modulus)
variable {W : ℝ} {r : ℕ} {v : Bool}
open Real (exp log)
structure Band (W R : ℝ) (r p Q : ℕ) : Prop extends Modulus r p Q where
  low : W^2*R^30 ≤ (p:ℝ)
  high : (p:ℝ) ≤ W^2*R^31
  width : (r:ℝ) ≤ R
namespace Band
variable [NeZero Q] (U₀ : Band W R r p Q) (S : Scale W R η j ε)
include U₀
lemma q_low : W^2*R^30 ≤ (Q:ℝ) :=
  U₀.low.trans (by exact_mod_cast Nat.le_of_dvd (NeZero.pos Q) U₀.toModulus.aux)
omit [NeZero Q] in
lemma q_upper : (Q:ℝ) ≤ W^2*R^32 := by
  rw [U₀.eq,Nat.cast_mul]
  have hr := (Nat.cast_nonneg r (α:=ℝ)).trans U₀.width
  exact (mul_le_mul U₀.width U₀.high (by positivity) hr).trans_eq (by ring)
include S
lemma q_two : W^2 ≤ (Q:ℝ) :=
  (le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ S.r1)).trans U₀.q_low
lemma totient : W^2 ≤ (Q.totient:ℝ) := by
  have hc := (U₀.prime.coprime_iff_not_dvd.mpr U₀.cop).symm
  have hr := Nat.totient_pos.mpr U₀.toModulus.base_pos
  have he : 2 ≤ R^30 := (show 2 ≤ R by linarith [S.large]).trans
    (le_self_pow₀ S.r1 (by decide))
  have hm : W^2 + 1 ≤ p := by
    refine le_trans ?_ U₀.low
    nlinarith [one_le_pow₀ (n:=2) S.one]
  rw [U₀.eq,Nat.totient_mul hc,Nat.totient_prime U₀.prime,Nat.cast_mul,
    Nat.cast_sub U₀.prime.one_le,Nat.cast_one]
  exact (show W^2 ≤ (p:ℝ)-1 by linarith).trans
    (le_mul_of_one_le_left (by nlinarith) (by exact_mod_cast hr))
omit [NeZero Q] in
lemma sqrt_q : Real.sqrt Q ≤ W*R^16 := by
  have := S.wp
  have := S.rp
  rw [Real.sqrt_le_iff]
  exact ⟨by positivity,U₀.q_upper.trans_eq (by ring)⟩
lemma reflected_length {x : ℝ} (hx : exp x = W^4) : exp (conductor Q-x) ≤ W^2*R^96 := by
  have := S.wp
  have := S.rp
  have hp := NeZero.pos Q
  rw [Adjoint.conductor,Real.exp_sub,hx,show 3 * log Q = (3:ℕ) * log Q by norm_num,Real.exp_nat_mul,
    Real.exp_log (by positivity),div_le_iff₀ (by positivity)]
  exact (pow_le_pow_left₀ (by positivity) U₀.q_upper 3).trans_eq (by ring)
omit [NeZero Q] in
lemma small_product (hm : (m:ℝ) ≤ R^100) : ((m*r:ℕ):ℝ) ≤ R^200 := by
  have := S.rp
  rw [Nat.cast_mul]
  exact (mul_le_mul hm U₀.width (by positivity) (by positivity)).trans
    (by rw [← pow_succ];exact pow_le_pow_right₀ S.r1 (by decide))
omit [NeZero Q] in
lemma m_lt (hm : (m:ℝ) ≤ R^100) : m < p := by
  have := S.wp
  have := S.rp
  have hr : R ≤ W := by simpa using S.below (by decide : 1 ≤ 2400)
  have hh : 1 < W := by linarith [S.large]
  have hp : W < (p:ℝ) := lt_of_lt_of_le (by nlinarith : W < W^2)
    ((le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ S.r1)).trans U₀.low)
  exact_mod_cast (hm.trans (S.below (by decide))).trans_lt hp
end Band
end GLPrime.Eisen.Osc
end
end

-- Osc.Costs
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Osc
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Smooth GLPrime.Smooth.Smoothed GLPrime.Smooth.Dual
open GLPrime.Line.Series (count)
open OGP
open Adjoint (A params conductor)
open Periodic (Uniform Fast evaluate counted)
variable {ξ : DirichletCharacter ℂ N} {f g w' : ℕ → ℂ}
variable {X Y T D E R H K B U M c η ε ρ θ : ℝ}
open Periodic (cut Cubic)
open Delta (base dualAt mask series Modulus)
variable {W : ℝ} {r : ℕ} {v : Bool}
open Real (exp log)
variable (U₀ : Band W R r p Q) (S : Scale W R η j ε)
include U₀ S
lemma price_le : Delta.price r Q (W^2*R^3) (W*R^57) ≤ W^2*R^76 := by
  have := S.rp
  have := S.wp
  have hv : R^2*(W^2*R^3) ≤ W^2*R^74 := by
    rw [show R^2*(W^2*R^3) = W^2*R^5 by ring]
    gcongr
    exact S.r1
    decide
  have hd : Delta.price r Q (W^2*R^3) (W*R^57) ≤
      R*(R^2*(W^2*R^3) + W*R^16*R*(W*R^57)) := by
    rw [Delta.price]
    gcongr
    all_goals first | exact U₀.width | exact U₀.sqrt_q S
  refine hd.trans ?_
  rw [show W*R^16*R*(W*R^57) = W^2*R^74 by ring]
  calc
    _ ≤ R*(W^2*R^74 + W^2*R^74) := by gcongr
    _ = 2*(W^2*R^75) := by ring
    _ ≤ R*(W^2*R^75) := by gcongr;linarith [S.large]
    _ = _ := by ring
lemma recover [NeZero Q] {Z : ℝ}
    (h : Q.totient*Z ≤ Delta.price r Q (W^2*R^3) (W*R^57) +
      Real.sqrt Q*(Q.totient*(2*(W/R^300)))) :
    Z ≤ W^2/R^200 := by
  have := S.rp
  have := S.wp
  have he : (0:ℝ) < Q.totient := (by positivity : 0 < W^2).trans_le (U₀.totient S)
  have hp : Delta.price r Q (W^2*R^3) (W*R^57) ≤ Q.totient*(W^2/R^201) := by
    refine (price_le U₀ S).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (U₀.totient S) (by positivity))
    field_simp
    exact (S.below (by decide : 277 ≤ 2400)).trans (le_self_pow₀ S.one (by decide))
  have hu : Real.sqrt Q * (2*(W/R^300)) ≤ W^2/R^201 := by
    refine (mul_le_mul_of_nonneg_right (U₀.sqrt_q S) (by positivity : 0 ≤ 2*(W/R^300))).trans ?_
    field_simp
    exact (show 2 ≤ R by linarith [S.large]).trans (le_self_pow₀ S.r1 (by decide))
  rw [mul_left_comm _ (Q.totient:ℝ)] at h
  refine le_of_mul_le_mul_left (h.trans ?_) he
  refine (add_le_add hp (mul_le_mul_of_nonneg_left hu he.le)).trans ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ he.le
  field_simp
  linarith [S.large]
end GLPrime.Eisen.Osc
end
end

-- Osc.Inverse
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Osc
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Smooth GLPrime.Smooth.Smoothed GLPrime.Smooth.Dual
open GLPrime.Line.Series (count)
open OGP
open Adjoint (A params conductor)
open Periodic (Uniform Fast evaluate counted)
variable {ξ : DirichletCharacter ℂ N} {f g w' : ℕ → ℂ}
variable {X Y T D E R H K B U M c η ε ρ θ : ℝ}
open Periodic (cut Cubic)
open Delta (base dualAt mask series Modulus)
variable {W : ℝ} {r : ℕ} {v : Bool}
open Real (exp log)
variable (U₀ : Band W R r p Q) (S : Scale W R η j ε)
include U₀ S
variable [NeZero Q] {b : ZMod Q}
set_option maxRecDepth 10000 in
theorem inverse_bound (hf : Form N k ξ f) (hh : Data k f η j ε R)
    (h : N ∣ Q) (h₂ : N^2 ∣ Q)
    {x t : ℝ} (hx : exp x = W^4) (ht : |t| ≤ R)
    (hm : 0 < m) (hm' : (m:ℝ) ≤ R^100)
    (hb : ZMod.castHom U₀.toModulus.aux (ZMod p) b = m) :
    ‖Delta.direct b (base k f x t)‖ ≤ W^2/R^200 := by
  have hM := U₀.reflected_length S hx
  have ht' : |-t| ≤ R := by rwa [abs_neg]
  have hv := U₀.small_product S hm'
  have hr := Nat.mul_pos hm U₀.toModulus.base_pos
  have := S.rp
  have := S.wp
  have hd := at_reduced U₀.toModulus hm (U₀.m_lt S hm') hb
  refine recover U₀ S (Delta.transformed k f hf h h₂ U₀.toModulus hd x t ?_ ?_ ?_ ?_)
  · intro χ
    refine (twist_norm (χ:=χ) (hh.base_L1 x t)).trans ?_
    exact (mul_le_mul_of_nonneg_right (S.base_power hx) S.rp.le).trans_eq (by ring)
  · intro v χ
    refine (twist_norm (χ:=χ) (hh.dual_L1 v _ _)).trans ?_
    exact (mul_le_mul_of_nonneg_right (S.tall ht' hM hh.epos) S.rp.le).trans_eq (by ring)
  · exact S.reflected_save hh ht' hM (U₀.q_two S) U₀.prime U₀.low hr hv
      (at_positive U₀.toModulus hm hb)
  exact S.reflected_save hh ht' hM (U₀.q_two S) U₀.prime U₀.low hr hv
    (at_negative U₀.toModulus hm hb)
omit [NeZero Q] in
lemma prime_loss (hh : Data k f η j ε R) {x : ℝ} (hx : exp x = W^4) (t : ℝ) :
    L1 (select p (base k f x t)) (1/R^25) := by
  have := S.rp
  have := S.wp
  have := U₀.prime.pos
  have hb := hh.base_p U₀.prime x t
  refine ⟨hb.zero,fun n => (hb.bound n).trans ?_⟩
  refine (mul_le_mul (S.base_power hx) (S.aux_factor hh.epos U₀.low) (by positivity)
    (by positivity)).trans_eq ?_
  field_simp
omit S U₀ [NeZero Q] in
theorem inverse_ready (hf : Form N k ξ f) (hn : ¬HolShift.HasCM f) :
    ∃ (η : ℝ) (j : ℕ) (δ ε : ℝ), 0 < δ ∧ 0 < ε ∧ ∀ᶠ W : ℝ in atTop,
      Scale W (W^δ) η j ε ∧ Data k f η j ε (W^δ) := by
  obtain ⟨η,j,hη,h⟩ := prepare hf hn
  obtain ⟨δ,ε,hδ,hε,he,hs⟩ := get_scale (j:=j) hη
  exact ⟨η,j,δ,ε,hδ,hε,hs.and ((tendsto_rpow_atTop hδ).eventually (h ε hε he))⟩
end GLPrime.Eisen.Osc
end
end

-- Heat.Sum
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Heat
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP Complex
open Osc (Data Scale Band L1)
open Delta (Modulus mask base)
open Real (log)
variable {ξ : DirichletCharacter ℂ N} {f g : ℕ → ℂ} {r : ℕ}
variable {X Y T D E R H K B U M W c η ε ρ θ α β : ℝ}
def point (X α : ℝ) := (α:ℂ)+I/X
def normFactor (k : ℕ) (X : ℝ) : ℝ := (1/X)^((k:ℝ)/2)
def read (k : ℕ) (f : ℕ → ℂ) (X α : ℝ) :=
  OGP.series f (point X α) * normFactor k X
def mode (k : ℕ) (f : ℕ → ℂ) (X : ℝ) (n : ℕ) :=
  term f (point X 0) n * normFactor k X
def phase (α : ℝ) (n : ℕ) := cexp (2 * Real.pi * I * n * α)
lemma point_im (X α : ℝ) : (point X α).im = 1/X := by simp [point]
lemma point_pos (hX : 0 < X) (α : ℝ) : 0 < (point X α).im := by rw [point_im];positivity
lemma phase_norm (α : ℝ) (n : ℕ) : ‖phase α n‖ = 1 := by simp [phase,norm_exp]
lemma phase_add (α β : ℝ) (n : ℕ) : phase (α+β) n = phase α n * phase β n := by
  rw [phase,phase,phase,ofReal_add,mul_add,exp_add]
lemma mode_rotated (k : ℕ) (f : ℕ → ℂ) (X α : ℝ) (n : ℕ) :
    term f (point X α) n * normFactor k X = mode k f X n * phase α n := by
  simp only [mode,term,phase,point,ofReal_zero,zero_add,mul_add,exp_add]
  ring
variable (hf : Form N k ξ f)
include hf
lemma read_bound : ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 0 < X → ∀ α : ℝ, ‖read k f X α‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := hf.bound
  refine ⟨C,hC,fun X hX α => ?_⟩
  rw [read,norm_mul,Complex.norm_of_nonneg (by unfold normFactor;positivity),normFactor,← point_im X α]
  exact h _ (point_pos hX α)
lemma mode_zero (X : ℝ) : mode k f X 0 = 0 := by simp [mode,term,hf.zero]
lemma mode_sum (hX : 0 < X) (α : ℝ) :
    HasSum (fun n => mode k f X n * phase α n) (read k f X α) :=
  ((hf.summ _ (point_pos hX α)).hasSum.mul_right (normFactor k X:ℂ)).congr_fun
    (fun n => (mode_rotated k f X α n).symm)
omit hf in
lemma phase_residue [NeZero Q] (a : ZMod Q) (n : ℕ) :
    phase (a.val/Q) n = stdAddChar (a*(n:ZMod Q)) := by
  have ht := ZMod.stdAddChar_coe (N:=Q) ((a.val:ℤ)*n)
  rw [Int.cast_mul,Int.cast_natCast,Int.cast_natCast,ZMod.natCast_zmod_val] at ht
  rw [phase,ht]
  push_cast
  congr 1
  ring
end GLPrime.Eisen.Heat
end
end

-- Heat.Bounds
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Heat
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP Complex
open Osc (Data Scale Band L1)
open Delta (Modulus mask base)
open Real (log)
variable {ξ : DirichletCharacter ℂ N} {f g : ℕ → ℂ} {r : ℕ}
variable {X Y T D E R H K B U M W c η ε ρ θ α β : ℝ}
lemma mode_norm (k : ℕ) (f : ℕ → ℂ) (n : ℕ) (hX : 0 < X) :
    ‖mode k f X n‖ = ‖f n‖ * Real.exp (-(2*Real.pi*n/X))*normFactor k X := by
  rw [mode,term,norm_mul,norm_mul,norm_exp,Complex.norm_of_nonneg (by unfold normFactor;positivity)]
  rw [point,ofReal_zero,zero_add,← mul_div_assoc]
  simp
  ring_nf
  simp
lemma mode_twice (k : ℕ) (f : ℕ → ℂ) (n : ℕ) (hX : 0 < X) :
    ‖mode k f X n‖ = ‖mode k f (2*X) n‖ * (2:ℝ)^((k:ℝ)/2) *
      Real.exp (-(Real.pi*n/X)) := by
  rw [mode_norm k f n hX,mode_norm k f n (by positivity : 0 < 2*X)]
  have he : normFactor k (2*X) * (2:ℝ)^((k:ℝ)/2) = normFactor k X := by
    rw [normFactor,normFactor,← Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    field_simp
  rw [mul_assoc (_ * _) (normFactor _ _),he,
    show -(2*Real.pi*n/X) = -(2*Real.pi*n/(2*X)) + -(Real.pi*n/X) by ring,Real.exp_add]
  ring
lemma coefficient_bound (hf : Form N k ξ f) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 0 < X → ∀ n : ℕ, ‖mode k f X n‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := hf.bound
  refine ⟨C,hC,fun X hX n => ?_⟩
  have hp : 0 < normFactor k X := by unfold normFactor;positivity
  rw [mode,norm_mul,Complex.norm_of_nonneg hp.le,← le_div_iff₀ hp,← RCLike.norm_conj,
    ← DM.coeff_int (hf.summ _ (point_pos hX 0))]
  refine le_trans (intervalIntegral.norm_integral_le_of_norm_le_const
    (C:=C/normFactor k X) ?_) (by simp)
  intro x _
  rw [norm_mul,DM.osc_norm,one_mul,RCLike.norm_conj,le_div_iff₀ hp]
  have hu : ((x:ℂ)+point X 0).im = 1/X := by rw [add_im,ofReal_im,zero_add,point_im]
  have hv := h ((x:ℂ)+point X 0) (by rw [hu];positivity)
  rwa [hu] at hv
structure Bounded (k : ℕ) (f : ℕ → ℂ) (C : ℝ) : Prop where
  one : 1 ≤ C
  read_le : ∀ X, 0 < X → ∀ α, ‖read k f X α‖ ≤ C
  mode_le : ∀ X, 0 < X → ∀ n : ℕ, ‖mode k f X n‖ ≤ C * Real.exp (-(2*n/X))
lemma bounded (hf : Form N k ξ f) : ∀ᶠ C : ℝ in atTop, Bounded k f C := by
  obtain ⟨A,hA,ha⟩ := read_bound hf
  obtain ⟨B,hB,hb⟩ := coefficient_bound hf
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop A,eventually_ge_atTop
    (B*(2:ℝ)^((k:ℝ)/2))] with C hC hc hd
  refine ⟨hC,fun X hX α => (ha _ hX α).trans hc,fun X hX n => ?_⟩
  rw [mode_twice k f n hX]
  refine mul_le_mul ((mul_le_mul_of_nonneg_right (hb _ (by positivity) _) (by positivity)).trans hd)
    (Real.exp_le_exp.mpr ?_) (by positivity) (by positivity)
  exact neg_le_neg (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by linarith [Real.pi_gt_three] : (2:ℝ) ≤ Real.pi) (by positivity)) hX.le)
lemma Bounded.crude (h : Bounded k f R) (hX : 0 < X) (n : ℕ) : ‖mode k f X n‖ ≤ R :=
  (h.mode_le _ hX n).trans (mul_le_of_le_one_right (zero_le_one.trans h.one)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))
end GLPrime.Eisen.Heat
end
end

-- Heat.Modular
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Heat
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP Complex
open Osc (Data Scale Band L1)
open Delta (Modulus mask base)
open Real (log)
variable {ξ : DirichletCharacter ℂ N} {f g : ℕ → ℂ} {r : ℕ}
variable {X Y T D E R H K B U M W c η ε ρ θ α β : ℝ}
variable [NeZero Q]
def length (Q : ℕ) (X : ℝ) := (Q:ℝ)^2 / X
lemma length_pos (Q : ℕ) [NeZero Q] (hX : 0 < X) : 0 < length Q X := by
  have := NeZero.pos Q
  rw [length];positivity
lemma denominator (d : ℤ) (hX : 0 < X) :
    (Q:ℂ) * point (length Q X) (-d/Q) + d = I * (X/Q:ℝ) := by
  have hq : (Q:ℂ) ≠ 0 := Zag.q_ne
  have hx : (X:ℂ) ≠ 0 := ofReal_ne_zero.mpr hX.ne'
  rw [point,length]
  push_cast
  field_simp
  ring
lemma transport (d u v : ℤ) (he : u*d-v*Q = 1) (hX : 0 < X) :
    ((u:ℂ) * point (length Q X) (-d/Q) + v) /
      ((Q:ℂ)*point (length Q X) (-d/Q)+d) = point X (u/Q) := by
  have hq : (Q:ℂ) ≠ 0 := Zag.q_ne
  have hx : (X:ℂ) ≠ 0 := ofReal_ne_zero.mpr hX.ne'
  have hh : (u:ℂ)*d-v*Q = 1 := by exact_mod_cast he
  rw [denominator d hX,point,point,length]
  push_cast
  rw [div_eq_iff (mul_ne_zero I_ne_zero (div_ne_zero hx hq))]
  field_simp
  linear_combination -(Q:ℂ) * hh - (Q:ℂ) * I_sq
lemma change_size (k : ℕ) (hX : 0 < X) :
    (I * (X/Q:ℝ))^k * (normFactor k X:ℂ) = Complex.I ^ k * (normFactor k (length Q X):ℂ) := by
  have hp := NeZero.pos Q
  rw [mul_pow,mul_assoc]
  congr 1
  rw [← ofReal_pow,← ofReal_mul,normFactor,normFactor,length]
  congr 1
  rw [show (1:ℝ)/(Q^2/X) = (X/Q)^2*(1/X) by field_simp,
    Real.mul_rpow (by positivity) (by positivity),← Real.rpow_natCast_mul (by positivity)]
  push_cast
  rw [show (2:ℝ)*(k/2) = k by ring,Real.rpow_natCast]
lemma read_modular (hf : Form N k ξ f) (h : N ∣ Q)
    (u v d : ℤ) (he : u*d-v*Q=1) (hX : 0 < X) :
    read k f X (u/Q) = Complex.I ^ k * ξ d * read k f (length Q X) (-d/Q) := by
  have ht := hf.modular u v Q d he (by exact_mod_cast h) _
    (point_pos (length_pos Q hX) (-d/Q))
  rw [Int.cast_natCast,transport _ _ _ he hX,denominator _ hX] at ht
  rw [read,read,ht]
  linear_combination ξ (d:ZMod N) * OGP.series f (point (length Q X) (-d/Q)) *
    change_size (Q:=Q) k hX
lemma lift_residue {a b : ZMod Q} (h : a*b = 1) :
    ∃ v : ℤ, (a.val:ℤ)*b.val-v*Q=1 := by
  have hv : (Q:ℤ) ∣ ((a.val:ℤ)*b.val-1) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,h,sub_self]
  obtain ⟨v,hv⟩ := hv
  exact ⟨v,by linarith⟩
end GLPrime.Eisen.Heat
end
end

end Ogp01AnglesTypicalProof
