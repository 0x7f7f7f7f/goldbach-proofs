import Mathlib
import Conjectures.Goldbach.RedTeamBHeckeSignedResidual.AnglesBook010Line
-- SPDX-License-Identifier: Apache-2.0

/- Adapted from Conjectures.Goldbach.Ogp01AnglesFixed.Book011Series, goldbach-proofs (Apache-2.0).
The namespace and imports have been changed for compatibility. -/
namespace SignedDelta
namespace Ogp01AnglesFixedProof

-- Series.Divisor
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line.Series
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d : ℝ} {p q N m n j : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
variable {d' r u' v' E L K : ℝ} {c : ℂ} {G : ℂ → ℂ} {ψ : DirichletCharacter ℂ q}
open OGP
variable {k P : ℕ} {χ : DirichletCharacter ℂ N} {θ : ℕ → ℝ} {ζ : ℂ → ℂ}
open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux
lemma divisor_summable (h : ∀ n, ‖a n‖ ≤ tau n ^ m) (hs : 1 < s.re) :
    LSeriesSummable a s := by
  let δ := (s.re-1)/2
  have hδ : 0 < δ := by unfold δ;linarith
  apply LSeriesSummable_of_sum_norm_bigO _ (by positivity : 0 ≤ 1+δ) (by unfold δ;linarith)
  refine Asymptotics.isBigO_iff.mpr ⟨1,?_⟩
  let l := (2:ℕ)^m
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (Mass.saving hδ ((2:ℝ)^l) l),tendsto_natCast_atTop_atTop.eventually
      (Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)),
    eventually_ge_atTop 1] with n hn hh hv
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hv
  have hu := tau_moment hn' m
  rw [Nat.floor_natCast] at hu
  rw [one_mul,Real.norm_of_nonneg (sum_nonneg (fun i _ => norm_nonneg _)),
    Real.norm_of_nonneg (by positivity),Real.rpow_add (zero_lt_one.trans_le hn'),Real.rpow_one]
  refine (sum_le_sum (fun i _ => h i)).trans (hu.trans (mul_le_mul_of_nonneg_left ?_
    (Nat.cast_nonneg n)))
  have hv : 1 + log n ≤ 2*log n := by linarith
  have hl := pow_le_pow_left₀ (by linarith) hv l
  rw [mul_pow] at hl
  exact hl.trans hn
lemma divisor_bound (ha : a 0 = 0) (hm : ∀ n j : ℕ, n.Coprime j → a (n*j) = a n*a j)
    (h : ∀ p : ℕ, p.Prime → ∀ j : ℕ, ‖a (p^j)‖ ≤ ((j:ℝ)+1)^m)
    (n : ℕ) : ‖a n‖ ≤ tau n ^ m := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => rw [ha,norm_zero];unfold tau;positivity
  | prime_pow p j hp =>
    simpa [tau,Nat.divisors_prime_pow hp] using h p hp j
  | coprime n l _ _ hc ih jh =>
    rw [hm n l hc,norm_mul,show tau (n*l) = tau n * tau l by
      rw [tau,tau,tau,hc.card_divisors_mul,Nat.cast_mul],mul_pow]
    exact mul_le_mul ih jh (norm_nonneg _) ((norm_nonneg _).trans ih)
end GLPrime.Line.Series
end
end

-- Dihedral.Slash
section
noncomputable section
open Finset Filter OGP
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Dihedral
variable {N M k p q m n j l P W f : ℕ} {χ : DirichletCharacter ℂ N} {a b : ℕ → ℂ}
  {t x y r u v A B C D K H R X Y : ℝ} {z w : ℂ}
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
variable {g : ℍ → ℂ} {γ : SL(2, ℤ)} {τ : ℍ}
open ModularGroup
lemma slide_shift (g : ℍ → ℂ) (k : ℕ) (n : ℤ) (τ : ℍ) :
    (g ∣[(k:ℤ)] (T^n)) τ = g ((n:ℝ) +ᵥ τ) := by
  rw [SL_slash_apply,modular_T_zpow_smul]
  have hd : denom (T^n : SL(2, ℤ)) τ = 1 := by
    change (↑(((T^n) 1 0:ℤ):ℝ):ℂ)*τ + (↑(((T^n) 1 1:ℤ):ℝ):ℂ) = 1
    rw [coe_T_zpow]
    simp
  rw [hd,one_zpow,mul_one]
end GLPrime.Dihedral
end
end

-- Dihedral.Bridge
section
noncomputable section
open Finset Filter OGP
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Dihedral
variable {N M k p q m n j l P W f : ℕ} {χ : DirichletCharacter ℂ N} {a b : ℕ → ℂ}
  {t x y r u v A B C D K H R X Y : ℝ} {z w : ℂ}
open GLPrime.Line GLPrime.Mass
variable {Q : Quad f} {φ : DirichletCharacter ℂ M} {v' : ℕ → ℂ} {κ : ℕ → ℕ}
def weight (k m : ℕ) : ℕ := 2*m*(k-1)+1
def LocalCM : Prop :=
  ∀ (N k : ℕ) (χ : DirichletCharacter ℂ N) (a : ℕ → ℂ), Form N k χ a →
    HolShift.HasCM a → ∀ p : ℕ, p.Prime → ¬p ∣ N → HolShift.absolute k a p ≤ 2
end GLPrime.Dihedral
end
end

-- Dihedral.Sample
section
noncomputable section
open Finset Filter OGP
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Dihedral
variable {N M k p q m n j l P W f : ℕ} {χ : DirichletCharacter ℂ N} {a b : ℕ → ℂ}
  {t x y r u v A B C D K H R X Y : ℝ} {z w : ℂ}
open GLPrime.Line DM
variable {U s e : ℕ} {c : ℕ → ℂ} {t₀ t₁ t₂ d₀ d₁ d₂ : ℤ}
  {F G : ℂ → ℂ} {v₀ v₁ : ℂ} {φ : DirichletCharacter ℂ M}
def Sample (P n : ℕ) (F : ℂ → ℂ) (v : ℂ) :=
  ∃ a : ℕ → ℂ, (∀ z : ℂ, 0 < z.im → HasSum (term a z) (F (P*z))) ∧ a (P*n) = v
namespace Sample
theorem unique (h : Sample P n F v₀) (g : Sample P n G v₁)
    (he : ∀ z : ℂ, 0 < z.im → F z = G z) (hP : 0 < P) : v₀ = v₁ := by
  obtain ⟨a,ha,rfl⟩ := h
  obtain ⟨b,hb,rfl⟩ := g
  have ht (x : ℝ) : series a (x + Complex.I) = series b (x + Complex.I) := by
    have h₁ : 0 < ((x:ℂ)+Complex.I).im := by simp
    rw [series,series,(ha _ h₁).tsum_eq,(hb _ h₁).tsum_eq]
    apply he
    simp [hP]
  have hv : conj (term a Complex.I (P*n)) = conj (term b Complex.I (P*n)) := by
    rw [← coeff_int (ha Complex.I (by simp)).summable,
      ← coeff_int (hb Complex.I (by simp)).summable]
    simp_rw [ht]
  exact mul_right_cancel₀ (Complex.exp_ne_zero _) ((starRingEnd ℂ).injective hv)
lemma add (h : Sample P n F v₀) (g : Sample P n G v₁) :
    Sample P n (fun z => F z + G z) (v₀ + v₁) := by
  obtain ⟨a,ha,rfl⟩ := h
  obtain ⟨b,hb,rfl⟩ := g
  refine ⟨fun n => a n + b n,fun z hz => ?_, rfl⟩
  exact ((ha z hz).add (hb z hz)).congr_fun (by simp [term,add_mul])
lemma sub (h : Sample P n F v₀) (g : Sample P n G v₁) :
    Sample P n (fun z => F z - G z) (v₀ - v₁) := by
  obtain ⟨a,ha,rfl⟩ := h
  obtain ⟨b,hb,rfl⟩ := g
  refine ⟨fun n => a n - b n,fun z hz => ?_, rfl⟩
  exact ((ha z hz).sub (hb z hz)).congr_fun (by simp [term,sub_mul])
lemma mul (h : Sample P n F v₀) (v : ℂ) :
    Sample P n (fun z => v * F z) (v * v₀) := by
  obtain ⟨a,ha,rfl⟩ := h
  refine ⟨fun n => v * a n,fun z hz => ?_, rfl⟩
  exact ((ha z hz).mul_left v).congr_fun (by simp [term,mul_assoc])
lemma shift (ha : Fourier a) (hP : 0 < P) (hs : s ∣ P) (t₀ : ℤ) (n : ℕ) :
    Sample P n (fun z => series a ((z-t₀)/s)) (a (s*n)) := by
  obtain ⟨r,rfl⟩ := hs
  have hs := Nat.pos_of_mul_pos_right hP
  have hr := Nat.pos_of_mul_pos_left hP
  have hs' : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have : NeZero r := ⟨hr.ne'⟩
  let d : ℝ := -(t₀:ℝ)/s
  let b (n : ℕ) := a n * osc n d
  have hb (z : ℂ) (hz : 0 < z.im) : HasSum (term b z) (series a (d+z)) := by
    have h₁ : 0 < ((d:ℂ)+z).im := by simpa
    exact (ha _ h₁).hasSum.congr_fun (fun i => by rw [shift_term];unfold b term;ring)
  have hf : Fourier b := fun z hz => (hb z hz).summable
  refine ⟨DM.stretch r b,fun z hz => ?_,?_⟩
  · have hv : ((↑(s*r):ℂ)*z-t₀)/s = d + r*z := by
      dsimp [d]
      push_cast
      field_simp
      ring
    dsimp only
    rw [hv,← (hb _ (dil_pos r hz)).tsum_eq]
    exact stretch_sum hf r hz
  · rw [mul_comm s r,mul_assoc,stretch_eq]
    have hd : osc (s*n) d = 1 := by
      rw [osc,show 2*(π:ℂ)*Complex.I*↑(s*n)*d =
        ↑(-(t₀*(n:ℤ))) * (2*π*Complex.I) by
          unfold d;push_cast;field_simp]
      simpa only [mul_assoc] using Complex.exp_int_mul_two_pi_mul_I (-(t₀*n))
    exact (congrArg (a (s*n) * ·) hd).trans (mul_one _)
lemma plain (ha : Fourier a) (hP : 0 < P) (n : ℕ) :
    Sample P n (series a) (a n) := by
  simpa using shift ha hP (one_dvd P) 0 n
end Sample
end GLPrime.Dihedral
end
end

-- Dihedral.Across
section
noncomputable section
open Finset Filter OGP
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Dihedral
variable {N M k p q m n j l P W f : ℕ} {χ : DirichletCharacter ℂ N} {a b : ℕ → ℂ}
  {t x y r u v A B C D K H R X Y : ℝ} {z w : ℂ}
open GLPrime.Line DM
variable {U s e : ℕ} {c : ℕ → ℂ} {t₀ t₁ t₂ d₀ d₁ d₂ : ℤ}
  {F G : ℂ → ℂ} {v₀ v₁ : ℂ} {φ : DirichletCharacter ℂ M}
def across (k M : ℕ) (F : ℂ → ℂ) (z : ℂ) :=
  F (z/(M*z+1)) / (M*z+1)^k
lemma step_ne (M : ℕ) (hz : 0 < z.im) : (M:ℂ)*z+1 ≠ 0 := by
  simpa using raw_ne (by simp : (1:ℤ)*1-0*M=1) hz
lemma step_pos (M : ℕ) (hz : 0 < z.im) : 0 < (z/(M*z+1)).im := by
  simpa using raw_pos (by simp : (1:ℤ)*1-0*M=1) hz
lemma Sample.congr (h : Sample P n F v₀) (hP : 0 < P)
    (he : ∀ z : ℂ, 0 < z.im → F z = G z) :
    Sample P n G v₀ := by
  obtain ⟨b,hb,hv⟩ := h
  refine ⟨b,fun z hz => ?_,hv⟩
  rw [← he _ (by simp [hz,hP])]
  exact hb _ hz
lemma across_step (hf : Form M k φ b) (hs : 0 < s)
    (ht : (s:ℤ)*d₀-t₀*M=1) (hz : 0 < z.im) :
    across k M (fun w => series b (s*w)) z =
      (φ s * (s:ℂ)^k)⁻¹ * series b ((z-t₀)/s) := by
  have : NeZero s := ⟨hs.ne'⟩
  have hs' : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hd := congrArg (Int.cast (R := ZMod M)) ht
  push_cast at hd
  rw [ZMod.natCast_self,mul_zero,sub_zero] at hd
  have hc : φ (d₀:ZMod M) = (φ s)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← map_mul,mul_comm,hd,map_one]
  have he := congrArg (Int.cast (R := ℂ)) ht
  push_cast at he
  have h₁ : M*((z-t₀)/s)+d₀ = (M*z+1)/s := by
    field_simp
    linear_combination he
  have h₂ : (s:ℂ)*((z-t₀)/s)+t₀ = z := by field_simp;ring
  have hv := hf.modular s t₀ M d₀ ht (dvd_refl _)
    _ (shr_pos s (show 0 < (z-t₀).im by simpa))
  push_cast at hv
  rw [h₁,h₂,hc,div_div_eq_mul_div,mul_comm z,div_pow] at hv
  rw [across,← mul_div_assoc,hv,mul_inv]
  have h₃ := step_ne M hz
  field_simp
theorem across_sample (hf : Form M k φ b) (hP : 0 < P) (hs : s ∣ P)
    (hc : s.Coprime M) (n : ℕ) :
    Sample P n (across k M (fun w => series b (s*w))) ((φ s * (s:ℂ)^k)⁻¹ * b (s*n)) := by
  obtain ⟨t,d,he⟩ := special hc
  have ht := (Sample.shift hf.summ hP hs t n).mul (φ s * (s:ℂ)^k)⁻¹
  exact ht.congr hP fun z hz => (across_step hf (Nat.pos_of_dvd_of_pos hs hP) he hz).symm
end GLPrime.Dihedral
end
end

-- Dihedral.Removed
section
noncomputable section
open Finset Filter OGP
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Dihedral
variable {N M k p q m n j l P W f : ℕ} {χ : DirichletCharacter ℂ N} {a b : ℕ → ℂ}
  {t x y r u v A B C D K H R X Y : ℝ} {z w : ℂ}
open GLPrime.Line DM
variable {U s e : ℕ} {c : ℕ → ℂ} {t₀ t₁ t₂ d₀ d₁ d₂ : ℤ}
  {F G : ℂ → ℂ} {v₀ v₁ : ℂ} {φ : DirichletCharacter ℂ M}
def raw (k p : ℕ) (φ : DirichletCharacter ℂ M) (b : ℕ → ℂ) (n : ℕ) :=
  b n - b p * ((φ p * (p:ℂ)^k)⁻¹ * b (p*n)) +
    φ p * (p:ℂ)^(k-1) * ((φ (↑(p*p:ℕ)) * (↑(p*p:ℕ):ℂ)^k)⁻¹ * b (p*p*n))
theorem dropped (hf : Form M k φ b) (hp : p.Prime) (hc : p.Coprime M)
    (hP : 0 < P) (hd : p*p ∣ P) (n : ℕ) :
    Sample P n (across k M (series (OGP.drop p b))) (raw k p φ b n) := by
  have h₁ : Sample P n (across k M (series b)) (b n) := by
    simpa using across_sample hf hP (one_dvd P) (Nat.coprime_one_left _) n
  have h₂ := (across_sample hf hP (dvd_trans (dvd_mul_right _ _) hd) hc n).mul (b p)
  have h₃ := (across_sample hf hP hd (hc.mul_left hc) n).mul (φ p * (p:ℂ)^(k-1))
  apply ((h₁.sub h₂).add h₃).congr hP
  intro z hz
  dsimp only [across]
  rw [hf.drop_series hp _ (step_pos _ hz),Form.D,add_div,sub_div,mul_div_assoc (b p),
    mul_div_assoc (φ p * (p:ℂ)^(k-1))]
def Planar (k : ℕ) (a : ℕ → ℂ) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, ‖normalized k a (p^j)‖ ≤ C*(j+1)
def AtCusps (k P : ℕ) (a : ℕ → ℂ) : Prop :=
  ∀ u v w d : ℤ, u*d-v*w=1 → ∃ c : ℕ → ℂ, Fourier c ∧ Planar k c ∧
    ∀ z : ℂ, 0 < z.im → series a (((u*z+v)/(w*z+d))/P) =
      (w*z+d)^k * series c (z/P)
lemma to_lower (hM : M = N*U^2) (hU : 0 < U) (hs : 0 < s)
    (hc : s.Coprime M) (hf : AtCusps k (s*U) a) :
    ∃ c : ℕ → ℂ, Planar k c ∧ ∀ n : ℕ,
      Sample (s*s) n (across k M (series a)) (((s:ℂ)^k)⁻¹ * c (s*s*n)) := by
  have : NeZero U := ⟨hU.ne'⟩
  have : NeZero s := ⟨hs.ne'⟩
  obtain ⟨t,d,ht⟩ := special hc
  have hs' : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hU' : (U:ℂ) ≠ 0 := by exact_mod_cast hU.ne'
  have hv : (s:ℤ)*d-(t*U)*(N*U)=1 := by rw [hM] at ht;push_cast at ht;linear_combination ht
  obtain ⟨c,hh,hl,hg⟩ := hf _ _ _ _ hv
  refine ⟨c,hl,fun n => ?_⟩
  apply ((Sample.shift hh (Nat.mul_pos hs hs) (dvd_refl _) t n).mul
    ((s:ℂ)^k)⁻¹).congr (Nat.mul_pos hs hs)
  intro z hz
  have he := congrArg (Int.cast (R := ℂ)) ht
  push_cast at he
  have h₀ : 0 < (z-t).im := by simpa
  have h₁ : (N:ℂ)*U*(U*((z-t)/s))+d = (M*z+1)/s := by
    field_simp
    rw [hM] at he ⊢
    push_cast at he ⊢
    linear_combination he
  have h₂ : (s:ℂ)*(U*((z-t)/s))+t*U = U*z := by field_simp;ring
  have h₃ : (U:ℂ)*z/((M*z+1)/s)/(s*U) = z/(M*z+1) := by
    have hh' := step_ne M hz
    field_simp
  have h₄ : (U:ℂ)*((z-t)/s)/(s*U) = (z-t)/(s*s) := by field_simp
  have h₅ := hg _ (dil_pos U (shr_pos s h₀))
  push_cast at h₅
  rw [h₁,h₂,h₃,h₄,div_pow] at h₅
  dsimp only [across]
  rw [Nat.cast_mul,h₅]
  have h₆ := step_ne M hz
  field_simp
  rw [mul_div_cancel_right₀ _ (pow_ne_zero _ (by rwa [mul_comm]))]
end GLPrime.Dihedral
end
end

-- Dihedral.Adjustment
section
noncomputable section
open Finset Filter OGP
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Dihedral
variable {N M k p q m n j l P W f : ℕ} {χ : DirichletCharacter ℂ N} {a b : ℕ → ℂ}
  {t x y r u v A B C D K H R X Y : ℝ} {z w : ℂ}
open GLPrime.Line DM
variable {U s e : ℕ} {c : ℕ → ℂ} {t₀ t₁ t₂ d₀ d₁ d₂ : ℤ}
  {F G : ℂ → ℂ} {v₀ v₁ : ℂ} {φ : DirichletCharacter ℂ M}
def scale (k n : ℕ) := (↑((n:ℝ)^(((k:ℝ)-1)/2)):ℂ)
lemma normalized_dilate (hk : 1 ≤ k) (hs : 0 < s) (a : ℕ → ℂ) (n : ℕ) :
    (((s:ℂ)^k)⁻¹ * a (s*s*n)) / scale k n = normalized k a (s*s*n) / s := by
  have hs' : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have h : (s:ℝ)^(((k:ℝ)-1)/2)*(s:ℝ)^(((k:ℝ)-1)/2) = (s:ℝ)^(k-1) := by
    rw [← Real.rpow_add (Nat.cast_pos.mpr hs),← Real.rpow_natCast (s:ℝ) (k-1),
      Nat.cast_sub hk,Nat.cast_one]
    congr 1
    ring
  rw [normalized,Nat.cast_mul,Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity),h,Complex.ofReal_mul,Complex.ofReal_pow,
    Complex.ofReal_natCast,← div_mul_eq_div_div,show (s:ℂ)^k =
      (s:ℂ)^(k-1)*s from by rw [← pow_succ,Nat.sub_add_cancel hk]]
  unfold scale
  simp only [div_eq_mul_inv,mul_inv]
  ring
lemma raw_algebra (hp : z ≠ 0) (hw : w ≠ 0) (hc : v₀ ≠ 0)
    (a x y u : ℂ) (hr : a*x=y+v₀*w*u) :
    u - a * ((v₀*(w*z))⁻¹*x) + v₀*w * ((v₀^2*(w*z)^2)⁻¹*y) =
      (1-z⁻¹)*(u-v₀⁻¹*((w*z)⁻¹*y)) := by
  field_simp
  linear_combination -z*hr
lemma raw_eq (hf : Form M k φ b) (hp : p.Prime) (hc : p.Coprime M) (j : ℕ) :
    raw k p φ b (p^j) = (1-(p:ℂ)⁻¹)*(b (p^j) -
      (φ p)⁻¹*(((p:ℂ)^k)⁻¹ * b (p*p*p^j))) := by
  have hz : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hh : φ p ≠ 0 := (MulChar.apply_eq_zero_iff.not).mpr
    (not_not.mpr ((ZMod.isUnit_iff_coprime _ _).mpr hc))
  have hv : (p:ℂ)^k = (p:ℂ)^(k-1)*p := by
    rw [← pow_succ,Nat.sub_add_cancel (by have := hf.weight;omega)]
  rw [raw,Nat.cast_mul,map_mul,Nat.cast_mul,← sq,← sq,← pow_mul,mul_comm 2,pow_mul,hv]
  apply raw_algebra hz (pow_ne_zero _ hz) hh
  rw [show p*p*p^j = p^(j+2) by ring,show p*p^j = p^(j+1) by ring,hf.recursion hp]
  ring
lemma adjust (hf : Form M k φ b) (hp : p.Prime) (hc : p.Coprime M) (j : ℕ) :
    raw k p φ b (p^j) / scale k (p^j) =
      (1-(p:ℂ)⁻¹)*(normalized k b (p^j) -
        (φ p)⁻¹*(normalized k b (p^(j+2))/p)) := by
  rw [raw_eq hf hp hc, mul_div_assoc,sub_div,mul_div_assoc,
    normalized_dilate (by have := hf.weight;omega) hp.pos,
    show p*p*p^j = p^(j+2) by ring]
  rfl
end GLPrime.Dihedral
end
end

-- Dihedral.Tail
section
noncomputable section
open Finset Filter OGP
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Dihedral
variable {N M k p q m n j l P W f : ℕ} {χ : DirichletCharacter ℂ N} {a b : ℕ → ℂ}
  {t x y r u v A B C D K H R X Y : ℝ} {z w : ℂ}
open GLPrime.Line DM
variable {U s e : ℕ} {c : ℕ → ℂ} {t₀ t₁ t₂ d₀ d₁ d₂ : ℤ}
  {F G : ℂ → ℂ} {v₀ v₁ : ℂ} {φ : DirichletCharacter ℂ M}
open HolShift
lemma no_tail {g : ℕ → ℝ} (hp : p.Prime)
    (ht : Tendsto (fun i : ℕ => g i ^ 2 / (p:ℝ)^i) atTop (𝓝 0))
    (hC : 0 < C) (h : ∀ j : ℕ, g j ≤ C*(j+1) + g (j+2)/p) (j : ℕ) :
    g j ≤ 4*C*(j+4) := by
  have h₂ : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp' : (0:ℝ) < p := by linarith
  let E (i : ℕ) := g i-4*C*(i+4)
  have he (i : ℕ) : (p:ℝ)*E i ≤ E (i+2) := by
    have hv := (le_div_iff₀ hp').mp (sub_le_iff_le_add'.mpr (h i))
    dsimp only [E]
    push_cast
    have hu : 0 ≤ C*i := by positivity
    nlinarith [mul_le_mul_of_nonneg_right h₂ hu, mul_le_mul_of_nonneg_right h₂ hC.le]
  by_contra! ht'
  have h₀ : 0 < E j := sub_pos.mpr ht'
  have hu (i : ℕ) : (p:ℝ)^i * E j ≤ E (j+2*i) := by
    induction i with
    | zero => simp
    | succ i hi =>
      rw [pow_succ',mul_assoc,show j+2*(i+1)=j+2*i+2 by omega]
      exact (mul_le_mul_of_nonneg_left hi hp'.le).trans (he _)
  have hb : 0 < E j ^ 2 / (p:ℝ)^j := by positivity
  have hh : Tendsto (fun i : ℕ => j+2*i) atTop atTop :=
    tendsto_atTop_mono (fun i => by change i ≤ j+2*i;omega) tendsto_id
  obtain ⟨i,hi⟩ := ((ht.comp hh).eventually (gt_mem_nhds hb)).exists
  change g (j+2*i)^2/(p:ℝ)^(j+2*i) < E j ^2/(p:ℝ)^j at hi
  have hv : (p:ℝ)^i * E j ≤ g (j+2*i) :=
    (hu i).trans (sub_le_self _ (by positivity))
  have hw := pow_le_pow_left₀ (by positivity) hv 2
  rw [pow_add,mul_comm 2,pow_mul,← div_div,div_right_comm,div_lt_div_iff_of_pos_right
    (pow_pos hp' _),div_lt_iff₀ (by positivity)] at hi
  rw [mul_pow,mul_comm,mul_comm 2] at hw
  exact hi.not_ge hw
lemma from_linear (hf : Form N k χ a) (hp : p.Prime) (hd : ¬p ∣ N)
    (hC : 0 < C) (h : ∀ j : ℕ, absolute k a (p^j) ≤ 4*C*(j+4)) :
    absolute k a p ≤ 2 := by
  by_contra! ht
  let z := absolute k a p-1
  have hz : 1 < z := by dsimp [z];linarith
  have hd' : Tendsto (fun n : ℕ => 20*C*((n:ℝ)/z^n)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_const_div_const_pow_of_one_lt 1 hz).const_mul (20*C)
  obtain ⟨n,hn,hv⟩ := ((eventually_ge_atTop 1).and (hd'.eventually
    (gt_mem_nhds zero_lt_one))).exists
  rw [← mul_div_assoc,div_lt_iff₀ (pow_pos (zero_lt_one.trans hz) _),one_mul] at hv
  have hm : z^n ≤ absolute k a (p^n) := by
    rw [Series.abs_power hf hp hd]
    exact (Satake.P_large ht _).1.trans (le_abs_self _)
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  nlinarith [hm.trans (h n)]
theorem from_error (hf : Form N k χ a) (hp : p.Prime) (hd : ¬p ∣ N)
    (hC : 0 < C) (h : ∀ j : ℕ, absolute k a (p^j) ≤ C*(j+1)+absolute k a (p^(j+2))/p) :
    absolute k a p ≤ 2 :=
  from_linear hf hp hd hC (no_tail (g:=fun j => absolute k a (p^j)) hp
    (hf.local_summable hp).tendsto_atTop_zero hC h)
end GLPrime.Dihedral
end
end

-- Dihedral.Rescue
section
noncomputable section
open Finset Filter OGP
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Dihedral
variable {N M k p q m n j l P W f : ℕ} {χ : DirichletCharacter ℂ N} {a b : ℕ → ℂ}
  {t x y r u v A B C D K H R X Y : ℝ} {z w : ℂ}
open GLPrime.Line DM
variable {U s e : ℕ} {c : ℕ → ℂ} {t₀ t₁ t₂ d₀ d₁ d₂ : ℤ}
  {F G : ℂ → ℂ} {v₀ v₁ : ℂ} {φ : DirichletCharacter ℂ M}
open HolShift
lemma small_error (hp : p.Prime) (hs : 0 < s) (hv : ‖v₀‖ = 1)
    (h : (1-(p:ℂ)⁻¹)*(z-v₀⁻¹*(w/p)) = v₁/s) :
    ‖z‖ ≤ 2 * ‖v₁‖ + ‖w‖/p := by
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hs' : (1:ℝ) ≤ s := by exact_mod_cast hs
  have ht : (1:ℝ)/2 ≤ ‖1-(p:ℂ)⁻¹‖ := by
    have hh := norm_sub_norm_le (1:ℂ) (p:ℂ)⁻¹
    rw [norm_one,norm_inv,Complex.norm_natCast,← one_div] at hh
    linarith [one_div_le_one_div_of_le (by norm_num) hp']
  refine (norm_le_norm_sub_add z (v₀⁻¹*(w/p))).trans (add_le_add ?_ ?_)
  · have he := congrArg norm h
    rw [norm_mul,norm_div,Complex.norm_natCast] at he
    linarith [mul_le_mul_of_nonneg_right ht (norm_nonneg (z-v₀⁻¹*(w/p))),
      div_le_self (norm_nonneg v₁) hs']
  · rw [norm_mul,norm_inv,hv,inv_one,one_mul,norm_div,Complex.norm_natCast]
theorem at_removed (hf : Form M k φ b) (hM : M = N*U^2) (hU : 0 < U)
    (hp : p.Prime) (hc : p.Coprime M) (he : 0 < e)
    (ht : AtCusps k (p^e*U) (OGP.drop p b)) : absolute k b p ≤ 2 := by
  have hs := pow_pos hp.pos e
  have hd : p*p ∣ p^e*p^e := Nat.mul_dvd_mul (dvd_pow_self _ he.ne') (dvd_pow_self _ he.ne')
  obtain ⟨c,hl,hq⟩ := to_lower hM hU hs (hc.pow_left _) ht
  obtain ⟨C,hC,h⟩ := hl _ hp
  have hv : ‖φ p‖ = 1 := φ.unit_norm_eq_one ((ZMod.isUnit_iff_coprime _ _).mpr hc).unit
  refine from_error hf hp (hp.coprime_iff_not_dvd.mp hc)
    (C:=2*C*(e+e+1)) (by positivity) fun j => ?_
  have hx := (dropped hf hp hc (Nat.mul_pos hs hs) hd (p^j)).unique (hq _)
    (by intros;rfl) (Nat.mul_pos hs hs)
  have hy := congrArg (· / scale k (p^j)) hx
  rw [adjust hf hp hc,normalized_dilate (by have := hf.weight;omega) hs,
    ← pow_add,← pow_add] at hy
  refine (small_error hp hs hv hy).trans (add_le_add ?_ le_rfl)
  refine (mul_le_mul_of_nonneg_left (h _) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  push_cast
  have : 0 ≤ (2*C*e*j) := by positivity
  linarith
end GLPrime.Dihedral
end
end

-- Dihedral.CuspLocal
section
noncomputable section
open Finset Filter OGP
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Dihedral
variable {N M k p q m n j l P W f : ℕ} {χ : DirichletCharacter ℂ N} {a b : ℕ → ℂ}
  {t x y r u v A B C D K H R X Y : ℝ} {z w : ℂ}
open GLPrime.Line DM
variable {U s e : ℕ} {c : ℕ → ℂ} {t₀ t₁ t₂ d₀ d₁ d₂ : ℤ}
  {F G : ℂ → ℂ} {v₀ v₁ : ℂ} {φ : DirichletCharacter ℂ M}
open HolShift (absolute)
open Mass
lemma remove_zero (h : ¬n.Coprime P) (a : ℕ → ℂ) : Exclude.remove P a n = 0 := by
  unfold Exclude.remove DM.twist
  rw [MulChar.apply_eq_zero_iff.mpr (mt (ZMod.isUnit_iff_coprime _ _).mp h),mul_zero]
lemma remove_drop (hp : p.Prime) (he : 0 < e) (a : ℕ → ℂ) (U : ℕ) :
    Exclude.remove (p^e*U) a = OGP.drop p (Exclude.remove U a) := by
  funext n
  have hh : n.Coprime (p^e*U) ↔ ¬p ∣ n ∧ n.Coprime U := by
    rw [Nat.coprime_mul_iff_right,Nat.coprime_pow_right_iff he,Nat.coprime_comm,
      hp.coprime_iff_not_dvd]
  by_cases hn : p ∣ n
  · rw [remove_zero (by simp [hh,hn]),OGP.drop,ite_eq_left hn]
  rw [OGP.drop,ite_eq_right hn]
  by_cases h : n.Coprime U
  · rw [Exclude.value a (hh.mpr ⟨hn,h⟩),Exclude.value _ h]
  rw [remove_zero (by simp [hh,h]),remove_zero h]
lemma AtCusps.planar (h : AtCusps k P b) (hP : 0 < P) (hb : Fourier b) :
    Planar k b := by
  have : NeZero P := ⟨hP.ne'⟩
  obtain ⟨c,hc,hl,he⟩ := h _ _ _ _ (by norm_num : (1:ℤ)*1-0*0=1)
  have hp : (P:ℂ) ≠ 0 := by exact_mod_cast hP.ne'
  have he' (z : ℂ) (hz : 0 < z.im) : series b z = series c z := by
    simpa [mul_div_cancel_left₀ _ hp] using he _ (dil_pos P hz)
  have ht : b = c := funext fun n =>
    (Sample.plain hb (show 0 < 1 by decide) n).unique (Sample.plain hc (by decide) n) he' (by decide)
  rwa [ht]
theorem all_local (hf : Form N k χ a) (hP : 0 < P)
    (ht : AtCusps k P (Exclude.remove P a)) (hp : p.Prime) (hd : ¬p ∣ N) :
    absolute k a p ≤ 2 := by
  have hc := hp.coprime_iff_not_dvd.mpr hd
  by_cases h : p ∣ P
  · let e := P.factorization p
    let U := P / p^e
    have h₁ : 0 < e := hp.factorization_pos_of_dvd hP.ne' h
    have h₂ : 0 < U := Nat.ordCompl_pos _ hP.ne'
    have h₃ : p^e*U = P := Nat.ordProj_mul_ordCompl_eq_self P p
    have h₄ : p.Coprime U := Nat.coprime_ordCompl hp hP.ne'
    have : NeZero U := ⟨h₂.ne'⟩
    have hx : AtCusps k (p^e*U) (OGP.drop p (Exclude.remove U a)) := by
      rw [← remove_drop hp h₁,h₃]
      exact ht
    have hy := at_removed (Exclude.form (q:=U) hf) rfl h₂ hp
      (hc.mul_right (h₄.pow_right _)) h₁ hx
    rwa [absolute,normalized,Exclude.value a h₄] at hy
  have : NeZero P := ⟨hP.ne'⟩
  obtain ⟨C,hC,hv⟩ := ht.planar hP (Exclude.form (q:=P) hf).summ p hp
  apply from_linear hf hp hd hC
  intro j
  have hx := hv j
  rw [normalized,Exclude.value a ((hp.coprime_iff_not_dvd.mpr h).pow_left j)] at hx
  exact hx.trans (by nlinarith [show 0 ≤ C*j by positivity])
def Cusps : Prop :=
  ∀ (N k : ℕ) (χ : DirichletCharacter ℂ N) (a : ℕ → ℂ), Form N k χ a →
    ∀ f : ℕ, ∀ Q : Quad f, Q.Supports a →
      ∃ P : ℕ, 0 < P ∧ AtCusps k P (Exclude.remove P a)
theorem Cusps.localCM (h : Cusps) : LocalCM := by
  intro N k χ a hf hm p hp hd
  obtain ⟨f,Q,hs⟩ := supports hm
  obtain ⟨P,hP,ht⟩ := h _ _ _ _ hf _ Q hs
  exact all_local hf hP ht hp hd
end GLPrime.Dihedral
end
end

-- Registry.Lattice
section
namespace GLPrime.BaseRegistryLattice
alias zpow_negBase := zpow_neg
end GLPrime.BaseRegistryLattice
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open UpperHalfPlane ModularForm CongruenceSubgroup Matrix EisensteinSeries
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
variable {τ : ℍ} {v u t : Fin 2 → ZMod N} {γ δ : DM.Label N}
  {A B D : DM.SL} {i : ℤ}
def lattice (τ : ℍ) (r : Fin 2 → ℤ) : ℂ := r 0 * (τ:ℂ) + r 1
lemma lattice_inj (τ : ℍ) : Function.Injective (lattice τ) := by
  intro v w h
  have hi := congrArg Complex.im h
  simp only [lattice,Complex.add_im,Complex.mul_im,Complex.intCast_im,
    Complex.intCast_re,zero_mul,add_zero] at hi
  have h₁ : v 0 = w 0 := by exact_mod_cast mul_right_cancel₀ τ.im_pos.ne' hi
  have h₂ : v 1 = w 1 := by
    rw [lattice,lattice,h₁] at h
    exact_mod_cast add_left_cancel h
  funext i
  fin_cases i <;> assumption
lemma lattice_ne {r : Fin 2 → ℤ} (τ : ℍ) (hr : (r 0).gcd (r 1) = 1) :
    lattice τ r ≠ 0 := by
  intro h
  have hh := lattice_inj τ (show lattice τ r = lattice τ 0 by simpa [lattice] using h)
  simp [hh] at hr
def atoms (τ : ℍ) (v : Fin 2 → ZMod N) (r : gammaSet N 1 v) := (lattice τ r.val)⁻¹
lemma atoms_inj (τ : ℍ) (v : Fin 2 → ZMod N) : Function.Injective (atoms τ v) :=
  fun _ _ he => Subtype.ext (lattice_inj τ (inv_injective he))
lemma atoms_sum (τ : ℍ) (v : Fin 2 → ZMod N) (n : ℕ) :
    HasSum (fun r => atoms τ v r ^ (3+n))
      (eisensteinSeries v ((3+n:ℕ):ℤ) τ) := by
  have hh := ((summable_norm_eisSummand (show 3 ≤ ((3+n:ℕ):ℤ) by omega)
    τ).of_norm.subtype (· ∈ gammaSet N 1 v)).hasSum
  exact hh.congr_fun fun r => by
    simp only [eisSummand,atoms,lattice,Function.comp_apply,GLPrime.BaseRegistryLattice.zpow_negBase,zpow_natCast,inv_pow]
def Aligned (τ : ℍ) (μ : ℂ) (v u : Fin 2 → ZMod N) :=
  ∀ m : ℕ, 3 ≤ m → eisensteinSeries v m τ = μ^m * eisensteinSeries u m τ
theorem Aligned.row (h : Aligned τ μ v u) (hμ : μ ≠ 0)
    {r : Fin 2 → ℤ} (hr : r ∈ gammaSet N 1 v) :
    ∃ s ∈ gammaSet N 1 u, lattice τ s = μ * lattice τ r := by
  let g (s : gammaSet N 1 u) := μ * atoms τ u s
  have hg : Function.Injective g :=
    fun _ _ he => atoms_inj _ _ (mul_left_cancel₀ hμ he)
  have hi : atoms τ v ⟨r,hr⟩ ≠ 0 := inv_ne_zero (lattice_ne τ hr.2)
  have hh (j : ℕ) : ∃ z, HasSum (fun r => atoms τ v r ^ (3+j)) z ∧
      HasSum (fun s => g s ^ (3+j)) z := by
    refine ⟨_,atoms_sum τ v j,?_⟩
    rw [h _ (by omega)]
    exact ((atoms_sum τ u j).mul_left _).congr_fun (fun s => mul_pow μ _ _)
  obtain ⟨s,hs⟩ := matching (atoms_inj _ _) hg hh _ hi
  refine ⟨s,s.property,?_⟩
  change μ * (lattice τ s.val)⁻¹ = (lattice τ r)⁻¹ at hs
  have hs' := lattice_ne τ s.property.2
  have hr' := lattice_ne τ hr.2
  field_simp at hs
  exact hs.symm
end GLPrime.Registry
end
end

-- Registry.Rows
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open UpperHalfPlane ModularForm CongruenceSubgroup Matrix EisensteinSeries
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
variable {τ : ℍ} {v u t : Fin 2 → ZMod N} {γ δ : DM.Label N}
  {A B D : DM.SL} {i : ℤ}
def tracePair (γ δ : DM.Label N) : ZMod N :=
  (γ⁻¹*δ).val 0 0 + (γ⁻¹*δ).val 1 1
def Tracks (τ : ℍ) (μ : ℂ) (γ δ : DM.Label N) : Prop :=
  ∀ v : Fin 2 → ZMod N, Aligned τ μ (v ᵥ* γ.val.val) (v ᵥ* δ.val.val)
lemma Tracks.rotated (h : Tracks τ μ γ δ) (v : Fin 2 → ZMod N) :
    Aligned τ μ v (v ᵥ* (γ⁻¹*δ).val.val) := by
  have hh := h (v ᵥ* (γ⁻¹).val.val)
  rw [vecMul_vecMul,vecMul_vecMul] at hh
  change Aligned τ μ (v ᵥ* (γ⁻¹*γ).val.val) (v ᵥ* (γ⁻¹*δ).val.val) at hh
  rw [inv_mul_cancel] at hh
  change Aligned τ μ (v ᵥ* (1 : Matrix (Fin 2) (Fin 2) (ZMod N))) _ at hh
  rwa [vecMul_one] at hh
def rowA : Fin 2 → ℤ := ![1,0]
def rowB : Fin 2 → ℤ := ![0,1]
lemma Tracks.first (h : Tracks τ μ γ δ) (hμ : μ ≠ 0) :
    ∃ v : Fin 2 → ℤ, ((↑) ∘ v : Fin 2 → ZMod N) = (γ⁻¹*δ).val.val 0 ∧
      lattice τ v = μ*τ := by
  have hv : Registry.rowA ∈ gammaSet N 1 ![1,0] := by
    constructor
    · funext i;fin_cases i <;> simp [Registry.rowA]
    simp [Registry.rowA]
  obtain ⟨v,hv',he⟩ := (h.rotated _).row hμ hv
  refine ⟨v,?_,by simpa [lattice,Registry.rowA] using he⟩
  rw [hv'.1]
  funext i
  simp [vecMul,dotProduct,Fin.sum_univ_two]
lemma Tracks.second (h : Tracks τ μ γ δ) (hμ : μ ≠ 0) :
    ∃ v : Fin 2 → ℤ, ((↑) ∘ v : Fin 2 → ZMod N) = (γ⁻¹*δ).val.val 1 ∧
      lattice τ v = μ := by
  have hv : Registry.rowB ∈ gammaSet N 1 ![0,1] := by
    constructor
    · funext i;fin_cases i <;> simp [Registry.rowB]
    simp [Registry.rowB]
  obtain ⟨v,hv',he⟩ := (h.rotated _).row hμ hv
  refine ⟨v,?_,by simpa [lattice,Registry.rowB] using he⟩
  rw [hv'.1]
  funext i
  simp [vecMul,dotProduct,Fin.sum_univ_two]
theorem Tracks.one (h : Tracks τ 1 γ δ) : γ = δ := by
  obtain ⟨v,hv,he⟩ := h.first one_ne_zero
  obtain ⟨u,hu,hf⟩ := h.second one_ne_zero
  have he' : v = Registry.rowA := lattice_inj τ (by simpa [lattice,Registry.rowA] using he)
  have hf' : u = Registry.rowB := lattice_inj τ (by simpa [lattice,Registry.rowB] using hf)
  subst v u
  apply inv_mul_eq_one.mp
  refine Subtype.ext (Subtype.ext (Matrix.ext fun i j => ?_))
  change (γ⁻¹*δ).val.val i j = (1 : Matrix (Fin 2) (Fin 2) (ZMod N)) i j
  fin_cases i
  · change (γ⁻¹*δ).val.val 0 j = _
    rw [← hv]
    fin_cases j <;> simp [rowA]
  · change (γ⁻¹*δ).val.val 1 j = _
    rw [← hu]
    fin_cases j <;> simp [rowB]
theorem Tracks.trace (h : Tracks τ μ γ δ) (hμ : μ ≠ 0) :
    ∃ t : ℤ, (t:ZMod N) = tracePair γ δ ∧ (t:ℝ) = 2*μ.re := by
  obtain ⟨v,hv,he⟩ := h.first hμ
  obtain ⟨u,hu,hf⟩ := h.second hμ
  refine ⟨v 0 + u 1,?_,?_⟩
  · rw [Int.cast_add,tracePair,← hv,← hu];rfl
  have hi := congrArg Complex.im he
  have hj := congrArg Complex.im hf
  have hr := congrArg Complex.re hf
  simp only [lattice,Complex.add_im,Complex.add_re,Complex.mul_im,Complex.mul_re,
    Complex.intCast_im,Complex.intCast_re,zero_mul,add_zero,sub_zero] at hi hj hr
  apply mul_right_cancel₀ τ.im_pos.ne'
  rw [Int.cast_add]
  simp only [coe_im,coe_re] at hi hj hr
  linear_combination hi - τ.re*hj + τ.im*hr
end GLPrime.Registry
end
end

-- Registry.Separate
section
namespace GLPrime.BaseRegistrySeparate
end GLPrime.BaseRegistrySeparate
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open UpperHalfPlane ModularForm CongruenceSubgroup Matrix EisensteinSeries
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
variable {τ : ℍ} {v u t : Fin 2 → ZMod N} {γ δ : DM.Label N}
  {A B D : DM.SL} {i : ℤ}
open DM (label trans Label)
lemma trace_comm (γ δ : Label N) : tracePair γ δ = (δ*γ⁻¹).val 0 0 + (δ*γ⁻¹).val 1 1 := by
  have ht := trace_mul_comm (γ⁻¹).val.val δ.val.val
  rw [Matrix.trace,Matrix.trace,Fin.sum_univ_two,Fin.sum_univ_two] at ht
  exact ht
lemma trace_trans (γ : Label N) (i : ℤ) :
    tracePair γ (label N (trans i)*γ) = 2 := by
  rw [trace_comm,mul_inv_cancel_right]
  change (↑(trans i 0 0):ZMod N) + ↑(trans i 1 1) = 2
  simp [DM.trans_eq,one_add_one_eq_two]
theorem Tracks.rigid_pair (hN : 5 ≤ N) (h : Tracks τ μ γ δ)
    (hn : ‖μ‖ = 1) (ht : tracePair γ δ = 2) : γ = δ ∧ μ = 1 := by
  obtain ⟨t,he,hv⟩ := h.trace (norm_ne_zero_iff.mp (by rw [hn];norm_num))
  have hu : |μ.re| ≤ 1 := (Complex.abs_re_le_norm _).trans_eq hn
  rw [abs_le] at hu
  have ha : -2 ≤ t := by exact_mod_cast (show (-2:ℝ) ≤ t by linarith)
  have hb : t ≤ 2 := by exact_mod_cast (show (t:ℝ) ≤ 2 by linarith)
  have hc : (N:ℤ) ∣ 2 - t := (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp (by
    rw [Int.cast_sub,he,ht,Int.cast_ofNat,sub_self])
  have hd : t = 2 := by
    by_contra h'
    have := Int.le_of_dvd (by omega : 0 < 2-t) hc
    omega
  rw [hd,Int.cast_ofNat] at hv
  have hx : μ.re = 1 := by linarith
  have hy := Complex.sq_norm_sub_sq_re μ
  have hz : μ.im = 0 := by nlinarith
  have hμ : μ = 1 := Complex.ext hx hz
  subst μ
  exact ⟨h.one,rfl⟩
end GLPrime.Registry
end
end

-- Registry.Leading
section
namespace GLPrime.BaseRegistryLeading
alias zpow_add₀Base := zpow_add₀
end GLPrime.BaseRegistryLeading
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
variable {τ : ℍ} {γ δ : Label N} {A B : DM.SL} {i l t h s : ℤ}
  {f g : ℍ → ℂ} {ι κ : Type*}
def qt (N : ℕ) (τ : ℍ) := Function.Periodic.qParam N τ
lemma qt_ne (N : ℕ) (τ : ℍ) : qt N τ ≠ 0 :=
  Function.Periodic.qParam_ne_zero _
lemma qt_zero [NeZero N] : Tendsto (qt N) atImInfty (𝓝 0) :=
  qParam_tendsto_atImInfty (Nat.cast_pos.mpr (NeZero.pos N))
lemma qt_hol (N : ℕ) : MDiff (qt N) := by
  exact Function.Periodic.differentiable_qParam.mdifferentiable.comp mdifferentiable_coe
lemma qt_avg [NeZero N] (τ : ℍ) :
    qt N τ ^ N = Function.Periodic.qParam 1 τ := by
  have hn : (N:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  unfold qt Function.Periodic.qParam
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp
def Leading (N : ℕ) (l : ℤ) (f : ℍ → ℂ) (z : ℂ) :=
  Tendsto (fun τ => qt N τ ^ (-l) * f τ) atImInfty (𝓝 z)
namespace Leading
lemma zero : Leading N 0 f z ↔ Tendsto f atImInfty (𝓝 z) := by
  simp [Leading]
lemma const (z : ℂ) : Leading N 0 (fun _ => z) z := zero.mpr tendsto_const_nhds
lemma void (N : ℕ) (l : ℤ) : Leading N l (fun _ => 0) 0 := by
  simp [Leading]
lemma unique (a : Leading N l f z) (b : Leading N l f w) : z = w :=
  tendsto_nhds_unique a b
lemma add (a : Leading N l f z) (b : Leading N l g w) :
    Leading N l (fun τ => f τ + g τ) (z+w) := by
  simpa only [Leading,mul_add] using Tendsto.add a b
lemma sub (a : Leading N l f z) (b : Leading N l g w) :
    Leading N l (fun τ => f τ - g τ) (z-w) := by
  simpa only [Leading,mul_sub] using Tendsto.sub a b
lemma mul (a : Leading N l f z) (b : Leading N t g w) :
    Leading N (l+t) (fun τ => f τ * g τ) (z*w) := by
  apply (Tendsto.mul a b).congr
  intro τ
  dsimp
  rw [neg_add,GLPrime.BaseRegistryLeading.zpow_add₀Base (qt_ne _ _)]
  ring
lemma inv (a : Leading N l f z) (hz : z ≠ 0) :
    Leading N (-l) (fun τ => (f τ)⁻¹) z⁻¹ := by
  apply (Tendsto.inv₀ a hz).congr
  intro τ
  simp [mul_comm]
lemma prod (S : Finset ι) (u : ι → ℍ → ℂ) (v : ι → ℂ) (n : ι → ℤ)
    (h : ∀ j ∈ S, Leading N (n j) (u j) (v j)) :
    Leading N (∑ j ∈ S, n j) (fun τ => ∏ j ∈ S, u j τ) (∏ j ∈ S, v j) := by
  induction S using Finset.induction_on with
  | empty => simpa using (const (N:=N) 1)
  | @insert a S ha ih =>
    simp only [prod_insert ha,sum_insert ha]
    exact (h a (mem_insert_self _ _)).mul (ih fun i hi => h i (mem_insert_of_mem hi))
lemma before [NeZero N] (a : Leading N l f z) (hl : t < l) : Leading N t f 0 := by
  let r := (l-t).toNat
  have hr : r ≠ 0 := by unfold r;omega
  have hh : Tendsto (fun τ => qt N τ ^ r) atImInfty (𝓝 0) := by
    simpa [zero_pow hr] using (qt_zero (N:=N)).pow r
  rw [← zero_mul z]
  apply (Tendsto.mul hh a).congr
  intro τ
  rw [← mul_assoc,← zpow_natCast,← zpow_add₀ (qt_ne _ _),
    show (r:ℤ)+ -l = -t by unfold r;omega]
lemma later [NeZero N] (a : Leading N l f z) (hl : 0 < l) : IsZeroAtImInfty f :=
  zero.mp (a.before hl)
lemma scale (a : Leading N l f z) (w : ℂ) :
    Leading N l (fun τ => w*f τ) (w*z) := by simpa using (const w).mul a
lemma sum (S : Finset ι) (u : ι → ℍ → ℂ) (v : ι → ℂ)
    (h : ∀ j ∈ S, Leading N l (u j) (v j)) :
    Leading N l (fun τ => ∑ j ∈ S, u j τ) (∑ j ∈ S, v j) := by
  induction S using Finset.induction_on with
  | empty => simpa using void N l
  | @insert a S ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))
end Leading
end GLPrime.Registry
end
end

-- Registry.Advance
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
variable {τ : ℍ} {γ δ : Label N} {A B : DM.SL} {i l t h s : ℤ}
  {f g : ℍ → ℂ} {ι κ : Type*}
def omegaN (N : ℕ) := Complex.exp (2 * π * Complex.I / N)
lemma omega_ne (N : ℕ) : omegaN N ≠ 0 := Complex.exp_ne_zero _
lemma omega_primitive (N : ℕ) [NeZero N] : IsPrimitiveRoot (omegaN N) N :=
  Complex.isPrimitiveRoot_exp N (NeZero.ne _)
lemma omega_iff [NeZero N] (t l : ℤ) :
    omegaN N ^ t = omegaN N ^ l ↔ (t:ZMod N) = l := by
  rw [← div_eq_one_iff_eq (zpow_ne_zero _ (omega_ne _)),
    ← zpow_sub₀ (omega_ne _),(omega_primitive N).zpow_eq_one_iff_dvd,
    ← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,sub_eq_zero]
lemma qt_trans (N : ℕ) (i : ℤ) (τ : ℍ) :
    qt N ((i:ℝ) +ᵥ τ) = omegaN N ^ i * qt N τ := by
  unfold qt omegaN Function.Periodic.qParam
  rw [coe_vadd,← Complex.exp_int_mul,← Complex.exp_add]
  congr 1
  push_cast
  ring
lemma qt_period [NeZero N] (τ : ℍ) : qt N ((N:ℝ) +ᵥ τ) = qt N τ := by
  simpa [zpow_natCast,(omega_primitive N).pow_eq_one] using qt_trans N N τ
lemma hol_inv (hf : MDiff f) (he : ∀ τ, f τ ≠ 0) : MDiff (fun τ => (f τ)⁻¹) := by
  simpa [Pi.div_def] using (show MDiff (fun _ : ℍ => (1:ℂ)) from mdifferentiable_const).div hf he
lemma hol_pow (hf : MDiff f) (he : ∀ τ, f τ ≠ 0) (i : ℤ) :
    MDiff (fun τ => f τ ^ i) := by
  rcases Int.eq_nat_or_neg i with ⟨n,rfl|rfl⟩
  · simp only [zpow_natCast]
    exact hf.pow n
  simp only [zpow_neg,zpow_natCast,← inv_pow]
  exact (hol_inv hf he).pow n
lemma promote [NeZero N] (hp : ∀ τ : ℍ, f ((N:ℝ) +ᵥ τ) = f τ)
    (hd : MDiff f) (hz : IsZeroAtImInfty f) :
    ∃ c, Tendsto (fun τ => (qt N τ)⁻¹ * f τ) atImInfty (𝓝 c) := by
  have hh : (0:ℝ) < N := Nat.cast_pos.mpr (NeZero.pos _)
  have h₁ := periodic_comp_ofComplex hp
  have h₂ := (analyticAt_cuspFunction_zero hh h₁ hd hz.isBoundedAtImInfty).differentiableAt
  have hu := (continuousAt_dslope_same.mpr h₂).tendsto.comp (qt_zero (N:=N))
  refine ⟨_,hu.congr fun τ => ?_⟩
  dsimp only [Function.comp_apply]
  rw [dslope_of_ne _ (qt_ne N τ),slope_def_field]
  rw [hz.cuspFunction_apply_zero hh,show cuspFunction N f (qt N τ) = f τ from
    eq_cuspFunction τ hh.ne' h₁,sub_zero,sub_zero,div_eq_inv_mul]
lemma Leading.next [NeZero N] (h : Leading N l f 0) (hd : MDiff f)
    (hp : ∀ τ : ℍ, f ((N:ℝ) +ᵥ τ) = f τ) :
    ∃ z : ℂ, Leading N (l+1) f z := by
  obtain ⟨z,hz⟩ := promote (N:=N) (f:=fun τ => qt N τ ^ (-l) * f τ)
    (fun τ => by rw [qt_period,hp]) ((hol_pow (qt_hol N) (qt_ne N) _).mul hd) h
  refine ⟨z,hz.congr fun τ => ?_⟩
  rw [neg_add,zpow_add₀ (qt_ne _ _),zpow_neg_one]
  ring
lemma Leading.shift (h : Leading N l f z) (i : ℤ) :
    Leading N l (fun τ => f ((i:ℝ) +ᵥ τ)) (omegaN N ^ (i*l)*z) := by
  have ht : Tendsto (fun τ : ℍ => (i:ℝ) +ᵥ τ) atImInfty atImInfty := by
    rw [UpperHalfPlane.atImInfty, tendsto_comap_iff]
    simpa only [Function.comp_def,← coe_im,coe_vadd,Complex.add_im,Complex.ofReal_im,zero_add]
      using! (show Tendsto UpperHalfPlane.im atImInfty atTop from tendsto_comap)
  apply ((Tendsto.comp h ht).const_mul (omegaN N ^ (i*l))).congr
  intro τ
  dsimp
  rw [qt_trans,mul_zpow,zpow_mul,zpow_neg (omegaN N ^ i),
    ← mul_assoc,← mul_assoc,mul_inv_cancel₀ (zpow_ne_zero _ (zpow_ne_zero _ (omega_ne _))),one_mul]
end GLPrime.Registry
end
end

-- Registry.Scalar
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
variable {τ : ℍ} {γ δ : Label N} {A B : DM.SL} {i l t h s : ℤ}
  {f g : ℍ → ℂ} {ι κ : Type*}
def top (l : ℤ) (A : DM.SL) (τ : ℍ) := denom A τ ^ l
lemma top_ne (l : ℤ) (A : DM.SL) (τ : ℍ) : top l A τ ≠ 0 := zpow_ne_zero _ (denom_ne_zero _ _)
lemma top_add (l i : ℤ) (A : DM.SL) (τ : ℍ) : top (l+i) A τ = top l A τ * top i A τ :=
  zpow_add₀ (denom_ne_zero _ _) _ _
lemma top_mul (l i : ℤ) (A : DM.SL) (τ : ℍ) : top (l*i) A τ = top l A τ ^ i :=
  zpow_mul _ _ _
lemma slash_val (h : f ∣[l] A = g) (τ : ℍ) : f (A • τ) = top l A τ * g τ := by
  have he := congrFun h τ
  rw [SL_slash_apply,zpow_neg] at he
  unfold top
  rw [← he]
  have ht := zpow_ne_zero l (denom_ne_zero A τ)
  field_simp
lemma slash_of (h : ∀ τ : ℍ, f (A • τ) = top l A τ * g τ) : f ∣[l] A = g := by
  funext τ
  rw [SL_slash_apply,h,top,zpow_neg]
  have ht := zpow_ne_zero l (denom_ne_zero A τ)
  field_simp
lemma at_trans (l : ℤ) (f : ℍ → ℂ) (i : ℤ) (τ : ℍ) :
    (f ∣[l] trans i) τ = f ((i:ℝ) +ᵥ τ) := by
  rw [SL_slash_apply,DM.trans_z]
  have hd : denom (trans i) τ = 1 := by
    change (↑(((trans i) 1 0:ℤ):ℝ):ℂ)*τ + (↑(((trans i) 1 1:ℤ):ℝ):ℂ) = 1
    rw [DM.trans_eq]
    simp
  rw [hd,one_zpow,mul_one]
lemma trans_kernel (N : ℕ) : label N (trans N) = 1 := by
  have hh := (DM.trans_iff N N 0).mpr (by simp [ZMod.natCast_self])
  simpa [DM.trans] using hh
structure Scalar (N : ℕ) (l : ℤ) (f : ℍ → ℂ) : Prop where
  hol : MDiff f
  law : ∀ A : DM.SL, label N A = 1 → f ∣[l] A = f
  bdd : ∀ A : DM.SL, IsBoundedAtImInfty (f ∣[l] A)
lemma Scalar.period (h : Scalar N l f) (τ : ℍ) : f ((N:ℝ) +ᵥ τ) = f τ := by
  simpa [at_trans] using congrFun (h.law _ (trans_kernel N)) τ
def Scalar.pack [NeZero N] (h : Scalar N l f) : ModularForm (Gamma N) l where
  toFun := f
  slash_action_eq' := by
    rintro _ ⟨γ,hγ,rfl⟩
    change f ∣[l] (γ : GL (Fin 2) ℝ) = f
    rw [← SL_slash]
    exact h.law γ (Subtype.ext (Gamma_mem'.mp hγ))
  holo' := h.hol
  bdd_at_cusps' := by
    intro c hc
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    intro γ _
    exact h.bdd γ
lemma Scalar.negative [NeZero N] (h : Scalar N l f) (hl : l < 0) : f = 0 :=
  congrArg (fun a : ModularForm (Gamma N) l => (a : ℍ → ℂ))
    (ModularForm.isZero_of_neg_weight hl h.pack)
lemma Scalar.constant [NeZero N] (h : Scalar N 0 f) :
    ∃ c, f = Function.const ℍ c := ModularForm.eq_const_of_weight_zero h.pack
end GLPrime.Registry
end
end

end Ogp01AnglesFixedProof
end SignedDelta
