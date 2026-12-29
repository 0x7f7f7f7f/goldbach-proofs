import Conjectures.Collatz.InverseUniformGrowth.G067
section
 


noncomputable section

namespace Ternary.ModBlock
open Finset Real

variable {p n m r : ℕ} [Fact p.Prime] {ν : Family p} {q ω F R : ℝ}


 
def Component (ν : Family p) (q : ℝ) (m : ℕ) (P : ZMod (p^m) → ℝ) (E : ℝ) : Prop :=
  (E = 1 ∧ moment q P ≤ moment q (ν m)) ∨
    ∃ (ρ : ZMod (p^m) → ℝ) (u : (ZMod (p^m))ˣ) (v : ZMod (p^m)),
    Law ρ ∧ P = convolve (fun x => ν m (u.val*x + v)) ρ ∧ E = moment q ρ



 
def Grouped (ν : Family p) (q : ℝ) (n m r : ℕ) (R : ℝ) : Prop :=
  ∃ (w : ZMod (p^n) → Fin r → ℝ) (P : ZMod (p^n) → Fin r → ZMod (p^m) → ℝ)
    (E : ZMod (p^n) → Fin r → ℝ),
    (∀ y i, 0 ≤ w y i) ∧ (∀ y, ∑ i, w y i = ν n y) ∧
    (∀ y i, Law (P y i)) ∧
    (∀ y i, Component ν q m (P y i) (E y i)) ∧
    (∀ y z, push (splitEquiv p n m) (ν (n+m)) (y,z) = ∑ i, w y i * P y i z) ∧
    (∑ y, ∑ i, (w y i)^q * E y i) ≤ R


 
theorem heavy_charge {ρ : ZMod (p^m) → ℝ} (hρ : Law ρ) (hq : 1 < q)
    (h : ¬∀ y, ρ y ≤ (p : ℝ) ^ (-(ω*m))) :
    1 ≤ (p : ℝ) ^ (q*ω*m) * moment q ρ := by
  push Not at h
  obtain ⟨y,hy⟩ := h
  have hp := prime_real_pos p
  have hl : ((p : ℝ) ^ (-(ω*m))) ^ q ≤ moment q ρ :=
    (rpow_le_rpow (rpow_nonneg hp.le _) hy.le (zero_lt_one.trans hq).le).trans
      (single_le_sum (f := fun x => ρ x ^ q)
        (fun x _ => rpow_nonneg (hρ.nonneg x) _) (mem_univ y))
  apply le_trans _ (mul_le_mul_of_nonneg_left hl (rpow_nonneg hp.le (q*ω*m)))
  rw [← Real.rpow_mul hp.le, ← Real.rpow_add hp,
    show q*ω*m + -(ω*m)*q = 0 by ring, Real.rpow_zero]

 
def FlatAt (ν : Family p) (q ω F : ℝ) (m : ℕ) : Prop :=
  ∀ (b : ZMod (p^m) → ℝ) (u : (ZMod (p^m))ˣ) (v : ZMod (p^m)),
    Law b → (∀ y, b y ≤ (p : ℝ) ^ (-(ω*m))) →
    moment q (convolve (fun x => ν m (u.val*x+v)) b) ≤ F * moment q (ν m)

theorem Component.bound (T : Tower ν q) (hq : 1 < q) (hω : 0 < ω) (hF : 0 ≤ F)
    (hf : FlatAt ν q ω F m) {P : ZMod (p^m) → ℝ} {E : ℝ} (h : Component ν q m P E) :
    moment q P ≤ (F + (p : ℝ) ^ (q*ω*m) * E) * moment q (ν m) := by
  have hz := moment_pos (T.law m) q
  have hp := prime_real_pos p
  rcases h with ⟨rfl, ht⟩ | ⟨ρ,u,v,hρ,rfl,rfl⟩
  · rw [mul_one]
    have h1 : 1 ≤ (p : ℝ) ^ (q*ω*m) :=
      one_le_rpow (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
        (mul_nonneg (mul_pos (zero_lt_one.trans hq) hω).le (Nat.cast_nonneg m))
    exact ht.trans (le_mul_of_one_le_left hz.le (h1.trans (le_add_of_nonneg_left hF)))
  · by_cases hc : ∀ y, ρ y ≤ (p : ℝ) ^ (-(ω*m))
    · exact (hf ρ u v hρ hc).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (mul_nonneg (rpow_nonneg hp.le _) (moment_pos hρ q).le)) hz.le)
    · have hb := heavy_charge hρ hq hc
      refine le_trans ?_ (le_mul_of_one_le_left hz.le
        (hb.trans (le_add_of_nonneg_left hF)))
      rw [affine_moment]
      let b := ρ ∘ (Units.mulLeft u).symm
      have hB : Law b := ⟨fun _ => hρ.nonneg _, (Equiv.sum_comp _ ρ).trans hρ.total⟩
      have hg := gibbs_nonneg (T.law m) hB hq
      have hc' := moment_pos ((T.law m).convolve hB) q
      rw [Real.log_div hz.ne' hc'.ne', sub_nonneg] at hg
      exact (Real.log_le_log_iff hc' hz).mp hg

 
theorem Grouped.bound (T : Tower ν q) (hq : 1 < q) (hω : 0 < ω) (hF : 0 ≤ F)
    (hf : FlatAt ν q ω F m) (h : Grouped ν q n m r R) :
    moment q (ν (n+m)) ≤
      (r : ℝ)^(q-1) * ((F * moment q (ν n) + (p : ℝ)^(q*ω*m) * R) * moment q (ν m)) := by
  obtain ⟨w,P,E,hw,hs,hP,hcomp,he,hR⟩ := h
  let B := (p : ℝ)^(q*ω*m)
  let Z := moment q (ν m)
  have hB : 0 ≤ B := rpow_nonneg (prime_real_pos p).le _
  have hZ : 0 ≤ Z := (moment_pos (T.law m) q).le
  have hmass : ∑ y, ∑ i, (w y i)^q ≤ moment q (ν n) := by
    apply sum_le_sum
    intro y _
    rw [← hs]
    exact moment_le_mass (hw y) hq
  have hc : ∑ y, ∑ i, w y i ^ q * moment q (P y i) ≤
      (F * (∑ y, ∑ i, w y i ^ q) + B * (∑ y, ∑ i, w y i ^ q * E y i)) * Z := by
    rw [mul_sum, mul_sum, ← sum_add_distrib, sum_mul]
    apply sum_le_sum
    intro y _
    rw [mul_sum, mul_sum, ← sum_add_distrib, sum_mul]
    apply sum_le_sum
    intro i _
    have hb : moment q (P y i) ≤ (F + B * E y i) * Z :=
      (hcomp y i).bound T hq hω hF hf
    linarith only [mul_le_mul_of_nonneg_left hb (rpow_nonneg (hw y i) q)]
  have hu := hc.trans (mul_le_mul_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_left hmass hF)
      (mul_le_mul_of_nonneg_left hR hB)) hZ)
  rw [← moment_equiv (splitEquiv p n m), moment, Fintype.sum_prod_type]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu
    (rpow_nonneg (Nat.cast_nonneg r) (q-1)))
  rw [mul_sum]
  apply sum_le_sum
  intro y _
  simp only [he]
  simpa only [moment, Fintype.card_fin] using moment_recombine (hw y) (hP y) hq


 
theorem separated_charge {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hq : 1 < q)
    {f : ι → α} (hf : Function.Injective f) :
    (∑ i, w i)^q * moment q (fun x => push f w x / ∑ i, w i) = moment q w := by
  classical
  let S := ∑ i, w i
  have hn : 0 ≤ S := sum_nonneg fun i _ => hw i
  have hsingle (i : ι) : push f w (f i) = w i := by simp [push, hf.eq_iff]
  have he : moment q (push f w) = moment q w := by
    classical
    let A := univ.image f
    have hz (x : α) (h : x ∉ A) : push f w x = 0 := by
      apply sum_eq_zero
      intro i _
      exact ite_eq_right (fun he => h (mem_image.mpr ⟨i, mem_univ _, he⟩))
    unfold moment
    rw [← sum_subset (subset_univ A) (fun x _ hx => by
      rw [hz x hx, Real.zero_rpow (by linarith : q ≠ 0)])]
    rw [sum_image hf.injOn]
    simp only [hsingle]
  rw [← he, moment, moment, mul_sum]
  apply sum_congr rfl
  intro x _
  have hx : 0 ≤ push f w x := by
    apply sum_nonneg
    intro i _
    split
    · exact hw _
    · exact le_rfl
  change S^q * (push f w x / S)^q = _
  rcases hn.eq_or_lt with h | h
  · have hz := (sum_eq_zero_iff_of_nonneg (s := univ) (fun i _ => hw i)).mp h.symm
    have hz' : push f w x = 0 := by simp [push, fun i => hz i (mem_univ _)]
    simp [hz', Real.zero_rpow (by linarith : q ≠ 0)]
  · rw [← Real.mul_rpow h.le (div_nonneg hx h.le), mul_div_cancel₀ _ h.ne']

end Ternary.ModBlock
end
end

section
 


noncomputable section

namespace Ternary.ModBlock

open Finset Real Filter
open scoped Topology

variable {p n m K L : ℕ} [Fact p.Prime] {ν : Family p}
    {q ω h c η : ℝ}

 
theorem polynomial_loss (p K : ℕ) [Fact p.Prime] (hq : 1 < q) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, log 3 + (q-1)*log ((K*n+2 : ℕ) : ℝ) ≤ η*n*log p := by
  have hp := log_prime_pos p
  have hq' := sub_pos.mpr hq
  let d := η * log p / 2
  let B := (q-1)*((K : ℝ)+2)
  let ε := d / B
  have hd : 0 < d := half_pos (mul_pos hη hp)
  have hB : 0 < B := mul_pos hq' (by positivity)
  have he : 0 < ε := div_pos hd hB
  have he' : B * ε = d := mul_div_cancel₀ _ hB.ne'
  let A := log 3 - (q-1)*log ε
  obtain ⟨N,hN⟩ := exists_nat_gt (A / d)
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 1] with n hn hn'
  have hlarge : A < n*d := (div_lt_iff₀ hd).mp (hN.trans_le (Nat.cast_le.mpr hn))
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn'
  let x := ((K*n+2 : ℕ) : ℝ)
  have hx : 0 < x := by unfold x; positivity
  have hx' : x ≤ ((K : ℝ)+2)*n := by
    unfold x
    push_cast
    linarith only [hn1]
  have hlog := Real.log_le_sub_one_of_pos (mul_pos he hx)
  rw [Real.log_mul he.ne' hx.ne'] at hlog
  have hu := mul_le_mul_of_nonneg_left
    (hlog.trans (sub_le_self _ zero_le_one)) hq'.le
  have hv := mul_le_mul_of_nonneg_left hx' (mul_pos hq' he).le
  have hw : (q-1)*((K : ℝ)+2)*ε*n = η*log p/2*n :=
    congrArg (fun z : ℝ => z * n) he'
  change log 3 + (q-1)*log x ≤ _
  unfold A d at hlarge
  linarith only [hu, hv, hw, hlarge]

theorem Tower.power_lower (T : Tower ν q) (hq : 1 < q) (n : ℕ) :
    (p : ℝ) ^ (-(sigma ν q * n)) ≤ moment q (ν n) := by
  have hp := prime_real_pos p
  rw [← Real.log_le_log_iff (rpow_pos_of_pos hp _) (moment_pos (T.law _) _),
    Real.log_rpow hp, ← neg_mul]
  exact T.global hq n

theorem Tower.eventual_upper (T : Tower ν q) (hq : 1 < q) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, log (moment q (ν n)) ≤ -(sigma ν q - η)*n*log p := by
  have ht := (T.convergence hq).eventually (lt_mem_nhds (sub_lt_self _ hη))
  filter_upwards [ht, eventually_ge_atTop 1] with n hn hn'
  change sigma ν q - η < rate ν q n at hn
  rw [rate, lt_neg, div_lt_iff₀ (Nat.cast_pos.mpr (show 0 < n from hn')),
    logZ, div_lt_iff₀ (log_prime_pos p)] at hn
  exact hn.le

 
theorem Grouped.log_gain (T : Tower ν q) (hq : 1 < q) (hω : 0 < ω)
    (hf : FlatAt ν q ω ((p : ℝ)^(-(c*m))) m)
    (hg : Grouped ν q n m (K*n+2) (2*(p : ℝ)^(-(h*n))))
    (h1 : η*n ≤ c*m) (h2 : η*n + q*ω*m ≤ (h-sigma ν q)*n) :
    log (moment q (ν (n+m))) ≤ log (moment q (ν n)) + log (moment q (ν m)) -
      η*n*log p + (log 3 + (q-1)*log ((K*n+2 : ℕ) : ℝ)) := by
  let Z := fun k => moment q (ν k)
  let F := (p : ℝ)^(-(c*m))
  let A := (p : ℝ)^(-(η*n))
  let R := (p : ℝ)^(q*ω*m)
  let r := ((K*n+2 : ℕ) : ℝ)
  have hp := prime_real_pos p
  have hp' : 1 ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hz (k) : 0 < Z k := moment_pos (T.law k) q
  have hr : 0 < r := by unfold r; positivity
  have hA : 0 < A := rpow_pos_of_pos hp _
  have hF : F ≤ A := rpow_le_rpow_of_exponent_le hp' (neg_le_neg h1)
  have hR : R * (p : ℝ)^(-(h*n)) ≤ A * Z n := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (T.power_lower hq n) hA.le)
    unfold R A
    rw [← Real.rpow_add hp, ← Real.rpow_add hp]
    exact rpow_le_rpow_of_exponent_le hp' (by linarith only [h2])
  have hbound : Z (n+m) ≤ r^(q-1) * (3 * A * Z n * Z m) := by
    refine (hg.bound T hq hω (rpow_nonneg hp.le _) hf).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (hz m).le)
        (rpow_nonneg hr.le _))
    change F * Z n + R * (2*(p : ℝ)^(-(h*n))) ≤ 3*A*Z n
    linarith only [hR, mul_le_mul_of_nonneg_right hF (hz n).le]
  have hu := Real.log_le_log (hz _) hbound
  have h3 : (0:ℝ) < 3 := by norm_num
  have ht := mul_pos h3 hA
  rw [Real.log_mul (rpow_pos_of_pos hr _).ne'
      (mul_pos (mul_pos ht (hz n)) (hz m)).ne',
      Real.log_mul (mul_pos ht (hz n)).ne' (hz m).ne',
      Real.log_mul ht.ne' (hz n).ne', Real.log_mul h3.ne' hA.ne',
      Real.log_rpow hr, Real.log_rpow hp] at hu
  change log (Z (n+m)) ≤ log (Z n) + log (Z m) - η*n*log p + (log 3 + (q-1)*log r)
  linarith only [hu]


 
theorem Tower.sigma_lower_of_grouped (T : Tower ν q) (hq : 1 < q) (hL : 0 < L)
    (hg : ∀ᶠ n : ℕ in atTop,
      Grouped ν q n (L*n) (K*n+2) (2*(p : ℝ)^(-(h*n)))) :
    min (q-1) h ≤ sigma ν q := by
  by_contra! hbad
  obtain ⟨hσ,hh⟩ := lt_min_iff.mp hbad
  let d := (h-sigma ν q)/2
  let ω := d / (q*L)
  have hd : 0 < d := half_pos (sub_pos.mpr hh)
  have hL' : 0 < (L : ℝ) := Nat.cast_pos.mpr hL
  have hqL := mul_pos (zero_lt_one.trans hq) hL'
  have hω : 0 < ω := div_pos hd hqL
  have he : q * L * ω = d := mul_div_cancel₀ _ hqL.ne'
  obtain ⟨c,hc,N,hf⟩ := T.flattening_affine hq hσ hω
  let η := min (c*L) d
  have hη : 0 < η := lt_min (mul_pos hc hL') hd
  let α := η / (4*(1+L))
  have hden : (0:ℝ) < 4*(1+L) := by positivity
  have hα : 0 < α := div_pos hη hden
  have ha : α * (4*(1+L)) = η := div_mul_cancel₀ _ hden.ne'
  obtain ⟨M,hu⟩ := eventually_atTop.mp (T.eventual_upper hq hα)
  have hp := polynomial_loss p K hq (half_pos hη)
  obtain ⟨n,hn,hp',hg'⟩ := ((eventually_ge_atTop (max 1 (max M N))).and
    (hp.and hg)).exists
  have hn0 : 0 < n := by omega
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn0
  have hmn : n ≤ L*n := Nat.le_mul_of_pos_left n hL
  have hm0 : M ≤ n := by omega
  have hm1 : M ≤ L*n := by omega
  have hfact : FlatAt ν q ω ((p : ℝ)^(-(c*(L*n : ℕ)))) (L*n) := hf (L*n) (by omega)
  have h1 : η*n ≤ c*(L*n : ℕ) := by
    rw [Nat.cast_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) hn'.le
  have h2 : η*n + q*ω*(L*n : ℕ) ≤ (h-sigma ν q)*n := by
    rw [Nat.cast_mul]
    have he' := congrArg (fun x : ℝ => x*n) he
    have hd' := mul_le_mul_of_nonneg_right (show η ≤ d from min_le_right _ _) hn'.le
    change q*L*ω*n = d*n at he'
    unfold d at he' hd'
    linarith only [he',hd']
  have hl := hg'.log_gain T hq hω hfact h1 h2
  have hu1 := hu n hm0
  have hu2 := hu (L*n) hm1
  have hlow := T.global hq (n+L*n)
  rw [Nat.cast_add] at hlow
  have hx : η*n*log p / 2 ≤ α*(n+(L*n : ℕ))*log p := by
    linarith only [hl,hu1,hu2,hlow,hp']
  rw [Nat.cast_mul] at hx
  have hy : α*(4*(1+L))*n*log p = η*n*log p := congrArg (fun z : ℝ => z*n*log p) ha
  linarith only [hx, hy, mul_pos (mul_pos hη hn') (log_prime_pos p)]


 
theorem Tower.sigma_of_grouped (T : Tower ν q) (hq : 1 < q) (hL : 0 < L)
    (hg : ∀ᶠ n : ℕ in atTop,
      Grouped ν q n (L*n) (K*n+2) (2*(p : ℝ)^(-(h*n))))
    (hword : ∀ n : ℕ, (p : ℝ)^(-(h*n)) ≤ moment q (ν n)) :
    sigma ν q = min (q-1) h := by
  refine le_antisymm (le_min (T.sigma_le hq) ?_) (T.sigma_lower_of_grouped hq hL hg)
  apply csSup_le (Set.nonempty_Ici.image _)
  rintro _ ⟨n,hn,rfl⟩
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (show 0 < n from hn)
  rw [rate, neg_le, le_div_iff₀ hn', logZ, le_div_iff₀ (log_prime_pos p)]
  have hp := prime_real_pos p
  have he := Real.log_le_log (rpow_pos_of_pos hp _) (hword n)
  rw [Real.log_rpow hp, ← neg_mul] at he
  exact he

 
theorem Tower.root_limit (T : Tower ν q) (hq : 1 < q) :
    Tendsto (fun n : ℕ => moment q (ν n) ^ (n : ℝ)⁻¹) atTop
      (𝓝 ((p : ℝ)^(-sigma ν q))) := by
  rw [Real.rpow_def_of_pos (prime_real_pos p)]
  apply (((T.convergence hq).neg.const_mul (log p)).rexp).congr'
  filter_upwards with n
  simp only [rate, neg_neg, logZ, Real.rpow_def_of_pos
    (moment_pos (T.law n) q)]
  rw [← mul_div_assoc, mul_div_cancel₀ _ (log_prime_pos p).ne', div_eq_mul_inv]

 
theorem Tower.grouped_root_limit (T : Tower ν q) (hq : 1 < q) (hL : 0 < L)
    {W : ℝ} (hW : 0 < W)
    (hg : ∀ᶠ n : ℕ in atTop, Grouped ν q n (L*n) (K*n+2) (2*W^n))
    (hword : ∀ n : ℕ, W^n ≤ moment q (ν n)) :
    Tendsto (fun n : ℕ => moment q (ν n) ^ (n : ℝ)⁻¹) atTop
      (𝓝 (max ((p : ℝ)^(1-q)) W)) := by
  let h := -(log W / log p)
  have hp := prime_real_pos p
  have he : (p : ℝ)^(-h) = W := by
    rw [Real.rpow_def_of_pos hp]
    unfold h
    rw [neg_neg, mul_div_cancel₀ _ (log_prime_pos p).ne', Real.exp_log hW]
  have he' (n : ℕ) : (p : ℝ)^(-(h*n)) = W^n := by
    rw [← neg_mul, Real.rpow_mul hp.le, Real.rpow_natCast, he]
  have hg' : ∀ᶠ n : ℕ in atTop,
      Grouped ν q n (L*n) (K*n+2) (2*(p : ℝ)^(-(h*n))) := by
    simpa only [he'] using hg
  have hs := T.sigma_of_grouped hq hL hg' (fun n => by rw [he']; exact hword n)
  have hm : (p : ℝ)^(-sigma ν q) = max ((p : ℝ)^(1-q)) W := by
    have hp' : 1 ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
    rw [hs, ← he]
    rcases le_total (q-1) h with h1 | h1
    · rw [min_eq_left h1, neg_sub, max_eq_left
        (rpow_le_rpow_of_exponent_le hp' (by linarith only [h1] : -h ≤ 1-q))]
    · rw [min_eq_right h1, max_eq_right
        (rpow_le_rpow_of_exponent_le hp' (by linarith only [h1] : 1-q ≤ -h))]
  rw [← hm]
  exact T.root_limit hq

end Ternary.ModBlock
end
end

section
 


noncomputable section

namespace Ternary
open Finset Real Filter
open scoped Topology

variable {ι : Type*} [Fintype ι] [Nonempty ι] {a : ι → ℝ} {q : ℝ}

 
def peak (a : ι → ℝ) : ℝ := univ.sup' univ_nonempty a

theorem peak_pos (ha : Law a) : 0 < peak a := by
  obtain ⟨i,hi⟩ := ha.exists_pos
  exact hi.trans_le (le_sup' a (mem_univ i))

theorem peak_sandwich (ha : Law a) (hq : 1 < q) :
    peak a ^ q ≤ moment q a ∧ moment q a ≤ peak a ^ (q-1) := by
  constructor
  · obtain ⟨i,hi,he⟩ := exists_mem_eq_sup' univ_nonempty a
    unfold peak
    rw [he]
    exact single_le_sum (fun j _ => rpow_nonneg (ha.nonneg j) _) hi
  · have hpt (i : ι) : a i ^ q ≤ a i * peak a ^ (q-1) := by
      rcases (ha.nonneg i).eq_or_lt with h | h
      · simp [← h, Real.zero_rpow (by linarith : q ≠ 0)]
      have ht : a i ^ (q-1) ≤ peak a ^ (q-1) :=
        rpow_le_rpow h.le (le_sup' a (mem_univ i)) (sub_nonneg.mpr hq.le)
      have hh := mul_le_mul_of_nonneg_left ht h.le
      rwa [Real.rpow_sub_one h.ne', mul_div_cancel₀ _ h.ne'] at hh
    refine (sum_le_sum (s := univ) (fun i _ => hpt i)).trans_eq ?_
    rw [← sum_mul, ha.total, one_mul]

private theorem root_peak_bounds (ha : Law a) (hq : 1 < q) (n : ℕ) :
    (moment q a ^ (n : ℝ)⁻¹) ^ (q-1)⁻¹ ≤ peak a ^ (n : ℝ)⁻¹ ∧
    peak a ^ (n : ℝ)⁻¹ ≤ (moment q a ^ (n : ℝ)⁻¹) ^ q⁻¹ := by
  obtain ⟨h1,h2⟩ := peak_sandwich ha hq
  have hp := (peak_pos ha).le
  have hm := (moment_pos ha q).le
  have hq' := zero_lt_one.trans hq
  have hn : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  constructor
  · have he := rpow_le_rpow (rpow_nonneg hm _) (rpow_le_rpow hm h2 hn)
      (inv_pos.mpr (sub_pos.mpr hq)).le
    rw [← Real.rpow_mul hp, mul_comm (q-1), Real.rpow_mul hp,
      Real.rpow_rpow_inv (rpow_nonneg hp _) (sub_pos.mpr hq).ne'] at he
    exact he
  · have he := rpow_le_rpow (rpow_nonneg (rpow_nonneg hp _) _) (rpow_le_rpow
      (rpow_nonneg hp q) h1 hn) (inv_pos.mpr hq').le
    rw [← Real.rpow_mul hp, mul_comm q, Real.rpow_mul hp,
      Real.rpow_rpow_inv (rpow_nonneg hp _) hq'.ne'] at he
    exact he


 
theorem peak_limit_of_moments {A : ℕ → Type*} [∀ n, Fintype (A n)]
    [∀ n, Nonempty (A n)] (ν : (n : ℕ) → A n → ℝ) (hν : ∀ n, Law (ν n))
    {z : ℝ} (hz : 0 < z)
    (hlim : ∀ q : ℝ, 1 < q → ∃ W : ℝ, z^q ≤ W ∧ W ≤ z^(q-1) ∧
      Tendsto (fun n : ℕ => moment q (ν n) ^ (n : ℝ)⁻¹) atTop (𝓝 W)) :
    Tendsto (fun n : ℕ => peak (ν n) ^ (n : ℝ)⁻¹) atTop (𝓝 z) := by
  have hconst : Tendsto (fun _ : ℝ => z) atTop (𝓝 z) := tendsto_const_nhds
  have hinv : Tendsto (fun q : ℝ => q⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hone : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have ht := hconst.rpow (hone.add hinv) (Or.inl hz.ne')
    rw [add_zero, Real.rpow_one] at ht
    obtain ⟨s,hs,h⟩ := ((eventually_gt_atTop 0).and
      (ht.eventually (lt_mem_nhds ha))).exists
    have hs' : 1 < s+1 := by linarith
    obtain ⟨W,hl,_,hw⟩ := hlim _ hs'
    have hu : a < W ^ s⁻¹ := by
      have h1 := rpow_le_rpow (rpow_nonneg hz.le _) hl (inv_pos.mpr hs).le
      rw [← Real.rpow_mul hz.le, add_mul, mul_inv_cancel₀ hs.ne', one_mul] at h1
      exact h.trans_le h1
    have h2 := hw.rpow_const (Or.inr (inv_pos.mpr hs).le)
    filter_upwards [h2.eventually (lt_mem_nhds hu)] with n hn
    have he := (root_peak_bounds (hν n) hs' n).1
    rw [add_sub_cancel_right] at he
    exact hn.trans_le he
  · intro b hb
    have ht := hconst.rpow (hone.sub hinv) (Or.inl hz.ne')
    rw [sub_zero, Real.rpow_one] at ht
    obtain ⟨s,hs,h⟩ := ((eventually_gt_atTop 1).and
      (ht.eventually (gt_mem_nhds hb))).exists
    obtain ⟨W,hl,hu,hw⟩ := hlim s hs
    have hs' := zero_lt_one.trans hs
    have h1 := rpow_le_rpow ((rpow_nonneg hz.le _).trans hl) hu (inv_pos.mpr hs').le
    rw [← Real.rpow_mul hz.le, sub_mul, mul_inv_cancel₀ hs'.ne', one_mul] at h1
    have h2 := hw.rpow_const (Or.inr (inv_pos.mpr hs').le)
    filter_upwards [h2.eventually (gt_mem_nhds (h1.trans_lt h))] with n hn
    exact (root_peak_bounds (hν n) hs n).2.trans_lt hn


 
theorem letter_moment_bounds {I : Type*} {weights : I → ℝ} {z : ℝ}
    (hn : ∀ i, 0 ≤ weights i) (ht : HasSum weights 1) (hz : IsGreatest (Set.range weights) z)
    (hq : 1 < q) : z^q ≤ ∑' i, weights i ^ q ∧ (∑' i, weights i ^ q) ≤ z^(q-1) := by
  have hu (i : I) : weights i ^ q ≤ weights i * z^(q-1) := by
    rcases (hn i).eq_or_lt with hi | hi
    · simp [← hi, Real.zero_rpow (by linarith : q ≠ 0)]
    have hle : weights i ≤ z := hz.2 ⟨i,rfl⟩
    have he := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hi.le hle (sub_nonneg.mpr hq.le)) hi.le
    rwa [Real.rpow_sub_one hi.ne', mul_div_cancel₀ _ hi.ne'] at he
  have ht' := ht.mul_right (z^(q-1))
  have hs := Summable.of_nonneg_of_le (fun i => rpow_nonneg (hn i) q) hu ht'.summable
  constructor
  · obtain ⟨i,hi⟩ := hz.1
    rw [← hi]
    exact hs.le_tsum i (fun j _ => rpow_nonneg (hn j) _)
  · exact (hs.tsum_le_tsum hu ht'.summable).trans_eq (ht'.tsum_eq.trans (one_mul _))

namespace ModBlock

variable {p : ℕ} [Fact p.Prime] {ν : Family p}



 
structure GroupedModel {I : Type*} (weights : I → ℝ) (ν : Family p) : Prop where
  nonneg : ∀ i, 0 ≤ weights i
  total : HasSum weights 1
  tower : ∀ q : ℝ, 1 < q → Tower ν q
  merging : ∀ q : ℝ, 1 < q → ∀ n : ℕ, (∑' i, weights i ^ q)^n ≤ moment q (ν n)
  groups : ∀ q : ℝ, 1 < q → ∃ K L : ℕ, 0 < L ∧
    ∀ᶠ n : ℕ in atTop, Grouped ν q n (L*n) (K*n+2) (2*(∑' i, weights i ^ q)^n)



 
theorem GroupedModel.limits {I : Type*} {weights : I → ℝ} {z : ℝ}
    (M : GroupedModel weights ν) (hz : IsGreatest (Set.range weights) z) :
    (∀ q : ℝ, 1 < q →
      Tendsto (fun n : ℕ => moment q (ν n) ^ (n : ℝ)⁻¹) atTop
        (𝓝 (max ((p : ℝ)^(1-q)) (∑' i, weights i ^ q)))) ∧
    Tendsto (fun n : ℕ => peak (ν n) ^ (n : ℝ)⁻¹) atTop
      (𝓝 (max (p : ℝ)⁻¹ z)) := by
  have hz' : 0 < z := by
    by_contra! hn
    have he : weights = 0 := funext fun i =>
      le_antisymm ((hz.2 (show weights i ∈ Set.range weights from ⟨i,rfl⟩)).trans hn) (M.nonneg i)
    have ht := M.total.tsum_eq
    simp [he] at ht
  have hlim (q : ℝ) (hq : 1 < q) :
      Tendsto (fun n : ℕ => moment q (ν n) ^ (n : ℝ)⁻¹) atTop
        (𝓝 (max ((p : ℝ)^(1-q)) (∑' i, weights i ^ q))) := by
    obtain ⟨K,L,hL,hg⟩ := M.groups q hq
    have hw := (rpow_pos_of_pos hz' q).trans_le
      (letter_moment_bounds M.nonneg M.total hz hq).1
    exact (M.tower q hq).grouped_root_limit hq hL hw hg (M.merging q hq)
  refine ⟨hlim, ?_⟩
  have hp := prime_real_pos p
  have hp' := inv_pos.mpr hp
  have hp1 : (p : ℝ)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  apply peak_limit_of_moments ν (M.tower 2 (by norm_num)).law (lt_max_of_lt_right hz')
  intro q hq
  obtain ⟨hl,hu⟩ := letter_moment_bounds M.nonneg M.total hz hq
  have he : (p : ℝ)⁻¹ ^ (q-1) = (p : ℝ)^(1-q) := by
    rw [Real.inv_rpow hp.le, ← Real.rpow_neg hp.le, neg_sub]
  refine ⟨_, ?_, ?_, hlim q hq⟩
  · rw [Real.rpow_max hp'.le hz'.le (zero_lt_one.trans hq).le]
    exact max_le_max ((Real.rpow_le_rpow_of_exponent_ge hp' hp1
      (show q-1 ≤ q by linarith)).trans_eq he) hl
  · rw [Real.rpow_max hp'.le hz'.le (sub_nonneg.mpr hq.le), he]
    exact max_le_max le_rfl hu

end ModBlock

end Ternary
end
end

section
 


noncomputable section

namespace Ternary.ModBlock
open Finset Real Filter
open scoped Topology

variable {I : Type*} [Fintype I] {weights : I → ℝ} {q : ℝ}
  {p n m r K L : ℕ} [Fact p.Prime] {ν : Family p}

 
def iid (weights : I → ℝ) (n : ℕ) (v : Fin n → I) : ℝ :=
  ∏ j, weights (v j)

theorem iid_law (hw : Law weights) (n : ℕ) : Law (iid weights n) where
  nonneg _ := prod_nonneg fun _ _ => hw.nonneg _
  total := by
    unfold iid
    rw [← Fintype.prod_sum (fun _ : Fin n => weights)]
    simp [hw.total]

theorem iid_moment (hw : Law weights) (n : ℕ) (q : ℝ) :
    moment q (iid weights n) = moment q weights ^ n := by
  have he (v : Fin n → I) : iid weights n v ^ q = ∏ j, weights (v j)^q :=
    (Real.finsetProd_rpow univ _ (fun _ _ => hw.nonneg _) q).symm
  simp only [moment, he]
  rw [← Fintype.prod_sum (fun _ : Fin n => fun i => weights i ^ q)]
  simp

 
structure AffineStep (weights : I → ℝ) (ν : Family p) (n m r : ℕ) where
  y : (Fin n → I) → ZMod (p^n)
  label : (Fin n → I) → Fin r
  offset : (Fin n → I) → ZMod (p^m)
  unit : ZMod (p^n) × Fin r → (ZMod (p^m))ˣ
  low_law : push y (iid weights n) = ν n
  high_law : ∀ a z, push (splitEquiv p n m) (ν (n+m)) (a,z) =
    ∑ i, ∑ x, push (pair (pair y label) offset) (iid weights n) ((a,i),x) *
      ν m ((unit (a,i)).val * (z-x))

namespace AffineStep

variable (S : AffineStep weights ν n m r)

 
def J := push (pair (pair S.y S.label) S.offset) (iid weights n)

 
def mass := push (pair S.y S.label) (iid weights n)

theorem joint_law (hw : Law weights) : Law S.J := (iid_law hw n).push _

theorem mass_law (hw : Law weights) : Law S.mass := (iid_law hw n).push _

theorem mass_sum (a : ZMod (p^n)) : ∑ i, S.mass (a,i) = ν n a := by
  change left (push (pair S.y S.label) (iid weights n)) a = _
  rw [left_push, S.low_law]

theorem joint_sum (s : ZMod (p^n) × Fin r) : ∑ x, S.J (s,x) = S.mass s := by
  change left (push (pair (pair S.y S.label) S.offset) (iid weights n)) s = _
  rw [left_push]
  rfl

include S in
theorem local_bound (hw : Law weights) (ha : Law (ν m)) (hq : 1 < q)
    (hc : push (low n) (ν (n+m)) = ν n) (a : ZMod (p^n)) (h : 0 < ν n a) :
    moment q (cond (ν (n+m)) (low n) (block n m) a) ≤ moment q (ν m) := by
  let w := fun i : Fin r × ZMod (p^m) => S.J ((a,i.1),i.2) / ν n a
  let e := fun i : Fin r × ZMod (p^m) =>
    (Equiv.addRight (-i.2)).trans (Units.mulLeft (S.unit (a,i.1)))
  have ht : Law w := by
    refine ⟨fun i => div_nonneg ((S.joint_law hw).nonneg _) h.le, ?_⟩
    rw [Fintype.sum_prod_type]
    simp only [w, div_eq_mul_inv, ← sum_mul, S.joint_sum, S.mass_sum,
      mul_inv_cancel₀ h.ne']
  have he : cond (ν (n+m)) (low n) (block n m) a =
      fun z => ∑ i, w i * ν m (e i z) := by
    funext z
    rw [cond, hc, Fintype.sum_prod_type]
    change push (splitEquiv p n m) (ν (n+m)) (a,z) / ν n a = _
    rw [S.high_law]
    simp only [div_eq_mul_inv, sum_mul]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro x _
    change S.J ((a,i),x) * ν m ((S.unit (a,i)).val * (z-x)) * (ν n a)⁻¹ =
      (S.J ((a,i),x) / ν n a) * ν m ((S.unit (a,i)).val * (z + -x))
    rw [sub_eq_add_neg]
    ring
  rw [he]
  exact mixture_of_permutations ha hq ht e


 
def noise (s : ZMod (p^n) × Fin r) (x : ZMod (p^m)) : ℝ :=
  if 0 < S.mass s then S.J (s,x) / S.mass s else ν m x

theorem noise_law (hw : Law weights) (ha : Law (ν m)) (s : ZMod (p^n) × Fin r) :
    Law (S.noise s) := by
  by_cases h : 0 < S.mass s
  · have he : S.noise s =
        cond (iid weights n) (pair S.y S.label) S.offset s := by
      funext x
      simp only [noise, h, ite_true]
      rfl
    rw [he]
    exact (iid_law hw n).cond _ _ h
  · simpa only [show S.noise s = ν m by funext x; simp [noise, h]] using ha

theorem mass_noise (hw : Law weights) (s : ZMod (p^n) × Fin r) (x : ZMod (p^m)) :
    S.mass s * S.noise s x = S.J (s,x) := by
  rcases ((S.mass_law hw).nonneg s).eq_or_lt with hs | hs
  · have hz := S.joint_sum s
    rw [← hs] at hz
    rw [← hs, zero_mul]
    exact ((sum_eq_zero_iff_of_nonneg (fun i _ =>
      (S.joint_law hw).nonneg (s,i))).mp hz x (mem_univ _)).symm
  · simp only [noise, hs, ite_true, mul_div_cancel₀ _ hs.ne']


 
theorem joint_moment (hw : Law weights) (hq : 1 < q)
    (hinj : Function.Injective (pair (pair S.y S.label) S.offset)) :
    moment q S.J = moment q weights ^ n := by
  have h := separated_charge (iid_law hw n).nonneg hq hinj
  rw [(iid_law hw n).total, Real.one_rpow, one_mul, iid_moment hw] at h
  simpa only [div_one, J] using h

theorem grouped (hw : Law weights) (ha : Law (ν m)) (hq : 1 < q)
    (hinj : Function.Injective (pair (pair S.y S.label) S.offset)) :
    Grouped ν q n m r (2 * moment q weights ^ n) := by
  let f := fun (s : ZMod (p^n) × Fin r) (x : ZMod (p^m)) => ν m ((S.unit s).val*x)
  let P := fun s => convolve (f s) (S.noise s)
  have hf (s) : Law (f s) :=
    ⟨fun _ => ha.nonneg _, (Equiv.sum_comp (Units.mulLeft (S.unit s)) (ν m)).trans ha.total⟩
  refine ⟨fun a i => S.mass (a,i), fun a i => P (a,i),
    fun a i => moment q (S.noise (a,i)), fun _ _ => (S.mass_law hw).nonneg _,
    S.mass_sum, fun _ _ => (hf _).convolve (S.noise_law hw ha _), ?_, ?_, ?_⟩
  · intro a i
    right
    refine ⟨S.noise (a,i), S.unit (a,i), 0, S.noise_law hw ha _, ?_, rfl⟩
    simp only [add_zero]
    rfl
  · intro a z
    rw [S.high_law]
    apply sum_congr rfl
    intro i _
    unfold P convolve left
    rw [mul_sum]
    apply sum_congr rfl
    intro x _
    change S.J ((a,i),x) * f (a,i) (z-x) =
      S.mass (a,i) * (f (a,i) (z-x) * S.noise (a,i) x)
    rw [← S.mass_noise hw]
    ring
  · have hpt (s : ZMod (p^n) × Fin r) :
        S.mass s ^ q * moment q (S.noise s) = ∑ x, S.J (s,x) ^ q := by
      rw [moment, mul_sum]
      apply sum_congr rfl
      intro x _
      rw [← S.mass_noise hw, Real.mul_rpow ((S.mass_law hw).nonneg _)
        ((S.noise_law hw ha _).nonneg _)]
    have h := S.joint_moment hw hq hinj
    rw [moment, Fintype.sum_prod_type, Fintype.sum_prod_type] at h
    simp only [hpt]
    exact h.le.trans (le_mul_of_one_le_left (pow_nonneg (moment_pos hw q).le _) (by norm_num))

end AffineStep

end Ternary.ModBlock
end
end

section
 


noncomputable section

namespace Ternary.ModBlock
open Finset Real Filter
open scoped Topology

variable {I : Type*} [Fintype I] {weights : I → ℝ} {q : ℝ}
  {p n m K L : ℕ} [Fact p.Prime]

omit [Fintype I] in
theorem iid_append (weights : I → ℝ) (v : Fin n → I) (w : Fin m → I) :
    iid weights (n+m) (Fin.append v w) = iid weights n v * iid weights m w := by
  rw [iid, Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  rfl


 
structure AffineCode (I : Type*) (p K : ℕ) where
  code : ∀ n, (Fin n → I) → ZMod (p^n)
  label : ∀ n, (Fin n → I) → Fin (K*n+2)
  offset : ∀ n m, (Fin n → I) → ZMod (p^m)
  unit : ∀ n m, ZMod (p^n) × Fin (K*n+2) → (ZMod (p^m))ˣ
  low_step : ∀ n m (v : Fin n → I) (w : Fin m → I),
    low n (code (n+m) (Fin.append v w)) = code n v
  high_step : ∀ n m (v : Fin n → I) (w : Fin m → I),
    (unit n m (code n v, label n v)).val *
      (block n m (code (n+m) (Fin.append v w)) - offset n m v) = code m w

namespace AffineCode

variable (C : AffineCode I p K)

 
def dist (weights : I → ℝ) : Family p := fun n => push (C.code n) (iid weights n)

theorem dist_law (hw : Law weights) (n : ℕ) : Law (C.dist weights n) :=
  (iid_law hw n).push _

theorem compatible (hw : Law weights) {n m : ℕ} (h : n ≤ m) :
    push (low n) (C.dist weights m) = C.dist weights n := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [dist, push_push]
  funext a
  unfold push
  rw [← Equiv.sum_comp (Fin.appendEquiv n d (α := I)), Fintype.sum_prod_type]
  change _ = ∑ v, if C.code n v = a then iid weights n v else 0
  apply sum_congr rfl
  intro v _
  change (∑ w, if low n (C.code (n+d) (Fin.append v w)) = a then
    iid weights (n+d) (Fin.append v w) else 0) = _
  by_cases hv : C.code n v = a <;> simp [C.low_step, hv, iid_append, ← mul_sum,
    (iid_law hw d).total]

theorem split_distribution (weights : I → ℝ) (n m : ℕ)
    (a : ZMod (p^n)) (z : ZMod (p^m)) :
    push (splitEquiv p n m) (C.dist weights (n+m)) (a,z) =
      ∑ v, iid weights n v * (if C.code n v = a then
        C.dist weights m ((C.unit n m (a,C.label n v)).val * (z-C.offset n m v)) else 0) := by
  rw [dist, push_push, push, ← Equiv.sum_comp (Fin.appendEquiv n m (α := I)),
    Fintype.sum_prod_type]
  apply sum_congr rfl
  intro v _
  change (∑ w, if (low n (C.code (n+m) (Fin.append v w)),
    block n m (C.code (n+m) (Fin.append v w))) = (a,z) then
    iid weights (n+m) (Fin.append v w) else 0) = _
  by_cases hv : C.code n v = a
  · rw [← hv]
    simp only [C.low_step, Prod.mk.injEq, true_and, ite_true, iid_append]
    rw [dist, push, mul_sum]
    apply sum_congr rfl
    intro w _
    have he : block n m (C.code (n+m) (Fin.append v w)) = z ↔
        C.code m w = (C.unit n m (C.code n v,C.label n v)).val * (z-C.offset n m v) := by
      rw [← C.high_step n m v w]
      exact ⟨fun h => by rw [h], fun h =>
        sub_left_inj.mp ((C.unit n m (C.code n v,C.label n v)).isUnit.mul_left_cancel h)⟩
    simp only [he, mul_ite, mul_zero]
  · simp [hv, C.low_step]

 
def step (weights : I → ℝ) (n m : ℕ) :
    AffineStep weights (C.dist weights) n m (K*n+2) where
  y := C.code n
  label := C.label n
  offset := C.offset n m
  unit := C.unit n m
  low_law := rfl
  high_law := by
    intro a z
    rw [C.split_distribution]
    let g := fun b : (ZMod (p^n) × Fin (K*n+2)) × ZMod (p^m) =>
      if b.1.1 = a then C.dist weights m
        ((C.unit n m (a,b.1.2)).val * (z-b.2)) else 0
    have he := push_sum (pair (pair (C.code n) (C.label n)) (C.offset n m)) (iid weights n) g
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at he
    simp only [g, mul_ite, mul_zero, ← ite_sum_zero, sum_ite_eq', mem_univ, ite_true] at he
    simp only [pair, mul_ite, mul_zero] at he ⊢
    exact he.symm

 
theorem tower (hw : Law weights) (hq : 1 < q) : Tower (C.dist weights) q := by
  refine ⟨C.dist_law hw, C.compatible hw, ?_⟩
  intro k D
  exact (C.step weights k D).local_bound hw (C.dist_law hw D) hq
    (C.compatible hw (Nat.le_add_right k D))

 
def Separated (L : ℕ) : Prop := ∀ n : ℕ, Function.Injective
  (pair (pair (C.code n) (C.label n)) (C.offset n (L*n)))

theorem grouped_model (hw : Law weights) (hL : 0 < L) (hs : C.Separated L) :
    GroupedModel weights (C.dist weights) := by
  refine ⟨hw.nonneg, ?_, fun _ hq => C.tower hw hq, ?_, ?_⟩
  · rw [← hw.total]
    exact hasSum_fintype weights
  · intro q hq n
    rw [tsum_fintype]
    change moment q weights ^ n ≤ _
    rw [← iid_moment hw]
    exact moment_push_ge (iid_law hw n) hq (C.code n)
  · intro q hq
    refine ⟨K,L,hL,Eventually.of_forall ?_⟩
    intro n
    rw [tsum_fintype]
    exact (C.step weights n (L*n)).grouped hw (C.dist_law hw _) hq (hs n)


 
theorem limits [Nonempty I] (hw : Law weights) (hL : 0 < L) (hs : C.Separated L) :
    (∀ q : ℝ, 1 < q →
      Tendsto (fun n : ℕ => moment q (C.dist weights n) ^ (n : ℝ)⁻¹) atTop
        (𝓝 (max ((p : ℝ)^(1-q)) (moment q weights)))) ∧
    Tendsto (fun n : ℕ => peak (C.dist weights n) ^ (n : ℝ)⁻¹) atTop
      (𝓝 (max (p : ℝ)⁻¹ (peak weights))) := by
  have hm : IsGreatest (Set.range weights) (peak weights) := by
    obtain ⟨i,_,hi⟩ := exists_mem_eq_sup' univ_nonempty weights
    refine ⟨⟨i,hi.symm⟩,?_⟩
    rintro _ ⟨j,rfl⟩
    exact le_sup' _ (mem_univ j)
  simpa only [tsum_fintype, moment] using (C.grouped_model hw hL hs).limits hm

end AffineCode

end Ternary.ModBlock
end
end
