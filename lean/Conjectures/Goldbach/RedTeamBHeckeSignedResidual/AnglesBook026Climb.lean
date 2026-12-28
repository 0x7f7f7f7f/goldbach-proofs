import Mathlib
import Conjectures.Goldbach.RedTeamBHeckeSignedResidual.AnglesBook025Delta
-- SPDX-License-Identifier: Apache-2.0

/- Adapted from Conjectures.Goldbach.Ogp01AnglesFixed.Book026Climb, goldbach-proofs (Apache-2.0).
The namespace and imports have been changed for compatibility. -/
namespace SignedDelta
namespace Ogp01AnglesFixedProof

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
end GLPrime.Eisen.Osc
end
end

end Ogp01AnglesFixedProof
end SignedDelta
