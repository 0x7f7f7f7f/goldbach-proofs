import Conjectures.Collatz.InverseUniformGrowth.G043
import Conjectures.Collatz.InverseUniformGrowth.G047
section
 



noncomputable section

namespace Ternary.Syracuse.Controlled

open Finset Filter Real
open scoped Topology

variable {θ : Profile} {n m : ℕ} {q : ℝ}

open Ternary.ModBlock

variable {β γ ω : ℝ}


 
def Good (q β : ℝ) : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, ∀ θ : Profile, Valid θ → log (moment q (mu θ n)) ≤ -β*n*log 3

def rates (q : ℝ) := {β : ℝ | β ≤ q-1 ∧ Good q β}

def exponent (q : ℝ) := sSup (rates q)

theorem good_zero (hq : 1 < q) : Good q 0 := by
  refine ⟨0,?_⟩
  intro n _ θ hθ
  have ha := mu_law hθ n
  have hh : moment q (mu θ n) ≤ 1 := by
    apply le_trans _ ha.total.le
    exact sum_le_sum fun i _ => Real.rpow_le_self_of_le_one (ha.nonneg i)
      (ha.le_one i) hq.le
  rw [neg_zero, zero_mul, zero_mul]
  exact Real.log_nonpos (moment_pos ha q).le hh

theorem rate_le (h : β ∈ rates q) : β ≤ exponent q :=
  le_csSup (show BddAbove (rates q) from ⟨q-1,fun _ ha => ha.1⟩) h

theorem exponent_bounds (hq : 1 < q) : 0 ≤ exponent q ∧ exponent q ≤ q-1 := by
  have h0 : (0:ℝ) ∈ rates q := ⟨sub_nonneg.mpr hq.le, good_zero hq⟩
  exact ⟨rate_le h0, csSup_le ⟨0,h0⟩ (fun _ ha => ha.1)⟩

theorem good_mono (h : Good q β) (hγ : γ ≤ β) : Good q γ := by
  obtain ⟨N,hh⟩ := h
  refine ⟨N,?_⟩
  intro n hn θ hθ
  exact (hh n hn θ hθ).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (neg_le_neg hγ) (Nat.cast_nonneg _))
    (Real.log_pos (by norm_num : (1:ℝ) < 3)).le)

theorem good_of_lt (hq : 1 < q) (hβ : β < exponent q) : Good q β := by
  have h0 : (rates q).Nonempty := ⟨0,sub_nonneg.mpr hq.le,good_zero hq⟩
  obtain ⟨γ,hγ,h⟩ := exists_lt_of_lt_csSup h0 hβ
  exact good_mono hγ.2 h.le

 
def admissible (n : ℕ) (a : ZMod (3^n) → ℝ) : Prop := ∃ θ : Profile, Valid θ ∧ a = mu θ n

theorem whole (hq : 1 < q) (β : ℝ) (hβ : β < exponent q) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ a, admissible n a → log (moment q a) ≤ -β*n*log 3 := by
  obtain ⟨N,h⟩ := good_of_lt hq hβ
  refine ⟨N,?_⟩
  rintro n hn _ ⟨θ,hθ,rfl⟩
  exact h n hn θ hθ

theorem windows (hq : 1 < q) (β : ℝ) (hβ : β < exponent q) :
    ∃ D : ℕ, 0 < D ∧ ∀ n ≥ D, ∀ a, admissible n a → Regular a D q β := by
  obtain ⟨N,h⟩ := good_of_lt hq hβ
  refine ⟨N+1,Nat.succ_pos _,?_⟩
  rintro n _ _ ⟨θ,hθ,rfl⟩
  have he := h (N+1) (Nat.le_succ _) θ hθ
  exact (tower hθ hq).regular (by simpa using he) _


 
theorem fresh_gain (hq : 1 < q) (hσ : exponent q < q-1) (hω : 0 < ω) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ m ≥ N, ∀ θ : Profile, Valid θ →
      FlatAt (mu θ) q ω
        ((3:ℝ)^(-((exponent q+c)*m)) / moment q (mu θ m)) m := by
  obtain ⟨c,hc,N,hu⟩ := envelope_affine admissible hq hσ hω (whole hq) (windows hq)
  refine ⟨c,hc,N,?_⟩
  intro m hm θ hθ b u v hb hcap
  have ha := mu_law hθ m
  have hcap' (y) : b y ≤ ((3:ℕ):ℝ)^(-(ω*m)) := hcap y
  have he := hu m hm (mu θ m) b ⟨θ,hθ,rfl⟩ ha hb hcap' u v
  rw [div_mul_cancel₀ _ (moment_pos ha q).ne', affine_moment]
  rw [affine_moment] at he
  let b' := b ∘ (Units.mulLeft u).symm
  have hb' : Law b' := ⟨fun _ => hb.nonneg _, (Equiv.sum_comp _ b).trans hb.total⟩
  have hp : (0:ℝ) < 3 := by norm_num
  change moment q (convolve (mu θ m) b') ≤ (3:ℝ)^(-((exponent q+c)*m))
  rw [← Real.log_le_log_iff (moment_pos (ha.convolve hb') q)
      (rpow_pos_of_pos hp _), Real.log_rpow hp, ← neg_mul]
  simpa only [Nat.cast_ofNat] using he

end Ternary.Syracuse.Controlled
end
end

section
 



noncomputable section

namespace Ternary.Syracuse.Controlled

open Finset Filter Real
open scoped Topology

variable {θ : Profile} {n m : ℕ} {q : ℝ}

open Ternary.ModBlock

variable {ω c δ ε σ : ℝ}


 
theorem cut_bound (hθ : Valid θ) (hq : 1 < q) (hω : 0 < ω)
    (h1 : 2*δ ≤ c*20) (h2 : δ + (δ+q*ω)*20 ≤ q-1-σ)
    (hf : FlatAt (mu θ) q ω
      ((3:ℝ)^(-((σ+c)*(20*n : ℕ))) / moment q (mu θ (20*n))) (20*n))
    (hpref : log (moment q (mu θ n)) ≤ -(σ-δ)*n*log 3)
    (hsuff : log (moment q (mu θ (20*n))) ≤ -(σ-δ)*(20*n : ℕ)*log 3) :
    log (moment q (mu θ (n+20*n))) ≤ (-σ*(n+20*n : ℕ) - δ*n)*log 3 +
      (log 3 + (q-1)*log ((20*n+2 : ℕ) : ℝ)) := by
  let Z := fun j => moment q (mu θ j)
  let F := (3:ℝ)^(-((σ+c)*(20*n : ℕ)))
  let W := (3:ℝ)^(-((q-1)*n))
  let T := (3:ℝ)^(-σ*(n+20*n : ℕ) - δ*n)
  let R := (3:ℝ)^(q*ω*(20*n : ℕ))
  let r := ((20*n+2 : ℕ) : ℝ)
  have hz (j) : 0 < Z j := moment_pos (mu_law hθ _) q
  have hp : (0:ℝ) < 3 := by norm_num
  have hF : 0 < F := rpow_pos_of_pos hp _
  have hT : 0 < T := rpow_pos_of_pos hp _
  have hR : 0 < R := rpow_pos_of_pos hp _
  have hW : 0 < W := rpow_pos_of_pos hp _
  have hr : 0 < r := by unfold r; positivity
  have hu : 0 ≤ (n : ℝ) * log 3 := mul_nonneg (Nat.cast_nonneg _) (Real.log_pos (by norm_num)).le
  have hl : F * Z n ≤ T := by
    rw [← Real.log_le_log_iff (mul_pos hF (hz n)) hT, Real.log_mul hF.ne' (hz n).ne']
    unfold F T Z
    rw [Real.log_rpow hp, Real.log_rpow hp]
    push_cast
    linarith only [hpref, mul_le_mul_of_nonneg_right h1 hu]
  have hh : Z (20*n) * R * W ≤ T := by
    rw [← Real.log_le_log_iff (mul_pos (mul_pos (hz _) hR) hW) hT,
      Real.log_mul (mul_pos (hz _) hR).ne' hW.ne', Real.log_mul (hz _).ne' hR.ne']
    unfold Z R W T
    rw [Real.log_rpow hp, Real.log_rpow hp, Real.log_rpow hp]
    push_cast at hsuff ⊢
    linarith only [hsuff, mul_le_mul_of_nonneg_right h2 hu]
  have hb := (grouped hθ hq n).bound (tower hθ hq) hq hω
    (div_nonneg hF.le (hz (20*n)).le) hf
  have hb' : Z (n+20*n) ≤ r^(q-1) * (3 * T) := by
    refine hb.trans (mul_le_mul_of_nonneg_left ?_ (rpow_nonneg hr.le _))
    change (F / Z (20*n) * Z n + R * (2*W)) * Z (20*n) ≤ 3*T
    have he : F / Z (20*n) * Z n * Z (20*n) = F * Z n := by
      rw [mul_right_comm, div_mul_cancel₀ _ (hz _).ne']
    rw [add_mul, he]
    linarith only [hl,hh]
  have hh' := Real.log_le_log (hz _) hb'
  rw [Real.log_mul (rpow_pos_of_pos hr _).ne' (mul_pos hp hT).ne',
    Real.log_mul hp.ne' hT.ne', Real.log_rpow hr] at hh'
  unfold T at hh'
  rw [Real.log_rpow hp] at hh'
  change log (Z (n+20*n)) ≤ _ + (log 3 + (q-1)*log r)
  linarith only [hh']

theorem improved_cuts (hq : 1 < q) (hgap : exponent q < q-1) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ θ : Profile, Valid θ →
      log (moment q (mu θ (n+20*n))) ≤ (-exponent q*(n+20*n : ℕ) - δ*n)*log 3 := by
  let g := q-1-exponent q
  have hg : 0 < g := sub_pos.mpr hgap
  let ω := g / (80*q)
  have hden : 0 < 80*q := by positivity
  have hω : 0 < ω := div_pos hg hden
  have he : 80*q*ω = g := mul_div_cancel₀ _ hden.ne'
  obtain ⟨c,hc,M,hf⟩ := fresh_gain hq hgap hω
  let δ := min (c/2) (g/80)
  have hδ : 0 < δ := lt_min (half_pos hc) (by positivity)
  have hl : δ ≤ c/2 := min_le_left _ _
  have hu : δ ≤ g/80 := min_le_right _ _
  have h1 : 2*δ ≤ c*20 := by linarith only [hl,hc]
  have h2 : δ + (δ+q*ω)*20 ≤ g := by linarith only [hu, he, hg]
  obtain ⟨N,hgood⟩ := good_of_lt hq (sub_lt_self _ hδ)
  obtain ⟨P,hp⟩ := eventually_atTop.mp (polynomial_loss 3 20 hq (half_pos hδ))
  refine ⟨δ/2,half_pos hδ,max M (max N P),?_⟩
  intro n hn θ hθ
  have h := cut_bound hθ hq hω h1 h2 (hf (20*n) (by omega) θ hθ)
    (hgood n (by omega) θ hθ) (hgood (20*n) (by omega) θ hθ)
  have h' := hp n (by omega)
  simp only [Nat.cast_ofNat] at h'
  linarith only [h,h']


 
theorem improve (hq : 1 < q) (hδ : 0 < δ) (hσ : 0 ≤ σ) {N : ℕ}
    (h : ∀ n ≥ N, ∀ θ : Profile, Valid θ →
      log (moment q (mu θ (n+20*n))) ≤ (-σ*(n+20*n : ℕ) - δ*n)*log 3) :
    Good q (σ + δ/42) := by
  refine ⟨21 * max N (Nat.ceil (42*(σ+δ/42)/δ)),?_⟩
  intro r hr θ hθ
  let n := r / 21
  have hn : max N (Nat.ceil (42*(σ+δ/42)/δ)) ≤ n :=
    (Nat.le_div_iff_mul_le (by decide : 0 < 21)).mpr (by rw [Nat.mul_comm]; exact hr)
  have h1 : N ≤ n := (le_max_left _ _).trans hn
  have h2 : 42*(σ+δ/42) ≤ n*δ := (div_le_iff₀ hδ).mp
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hn)))
  have hk : n+20*n ≤ r := by unfold n; omega
  have hh : (r : ℝ) ≤ 21*(n+1) := by
    exact_mod_cast (show r ≤ 21*(n+1) by unfold n; omega)
  have hu := moment_push_ge (mu_law hθ r) hq (ModBlock.low (n+20*n))
  rw [(tower hθ hq).compatible hk] at hu
  have hl := (Real.log_le_log (moment_pos (mu_law hθ r) q) hu).trans (h n h1 θ hθ)
  refine hl.trans (mul_le_mul_of_nonneg_right ?_ (Real.log_pos (by norm_num)).le)
  have hb : 0 ≤ σ+δ/42 := by linarith only [hσ,hδ]
  push_cast
  linarith only [h2, mul_le_mul_of_nonneg_left hh hb]

theorem exponent_eq (hq : 1 < q) : exponent q = q-1 := by
  obtain ⟨h0,h1⟩ := exponent_bounds hq
  refine le_antisymm h1 ?_
  by_contra! hgap
  obtain ⟨δ,hδ,N,h⟩ := improved_cuts hq hgap
  have hu := improve hq hδ h0 h
  have hh := good_mono hu (min_le_right (q-1) _)
  have hl := rate_le (β := min (q-1) (exponent q+δ/42)) ⟨min_le_left _ _,hh⟩
  exact (lt_min hgap (lt_add_of_pos_right _ (by positivity : 0 < δ/42))).not_ge hl

 
theorem peak_bound (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ θ : Profile, Valid θ → ∀ t : ZMod (3^n),
      mu θ n t ≤ (3:ℝ)^(-((1-ε)*n)) := by
  let q := 2 + ε⁻¹
  have hq : 1 < q := by unfold q; linarith only [inv_pos.mpr hε]
  have hqε : q*(1-ε) < exponent q := by
    rw [exponent_eq hq]
    unfold q
    linarith only [hε, inv_mul_cancel₀ hε.ne']
  obtain ⟨N,h⟩ := good_of_lt hq hqε
  refine ⟨N,?_⟩
  intro n hn θ hθ t
  have ha := mu_law hθ n
  have hp : (0:ℝ) < 3 := by norm_num
  have ht : mu θ n t ^ q ≤ moment q (mu θ n) :=
    single_le_sum (f := fun y => mu θ n y ^ q)
      (fun y _ => rpow_nonneg (ha.nonneg y) _) (mem_univ t)
  apply (Real.rpow_le_rpow_iff (ha.nonneg t) (rpow_nonneg hp.le _)
    (zero_lt_one.trans hq)).mp
  rw [← Real.rpow_mul hp.le]
  refine ht.trans ?_
  rw [← Real.log_le_log_iff (moment_pos ha q) (rpow_pos_of_pos hp _), Real.log_rpow hp]
  linarith only [h n hn θ hθ]

 
theorem peak_all {r : ℝ} (hr : 1 < r) :
    ∃ N : ℕ, ∀ n : ℕ, ∀ θ : Profile, Valid θ → ∀ t : ZMod (3^n),
      (3:ℝ)^n * mu θ n t ≤ (3:ℝ)^N * r^n := by
  let ε := log r / log 3
  have hp : (0:ℝ) < 3 := by norm_num
  have hp1 : (1:ℝ) < 3 := by norm_num
  have hε : 0 < ε := div_pos (Real.log_pos hr) (Real.log_pos hp1)
  have he : (3:ℝ)^ε = r := by
    rw [Real.rpow_def_of_pos hp, mul_div_cancel₀ _ (Real.log_pos hp1).ne',
        Real.exp_log (zero_lt_one.trans hr)]
  obtain ⟨N,h⟩ := peak_bound hε
  refine ⟨N,?_⟩
  intro n θ hθ t
  rcases le_total n N with hn | hn
  · exact mul_le_mul (pow_le_pow_right₀ hp1.le hn)
      (((mu_law hθ n).le_one t).trans (one_le_pow₀ hr.le)) ((mu_law hθ n).nonneg _) (by positivity)
  · refine (mul_le_mul_of_nonneg_left (h n hn θ hθ t) (pow_nonneg hp.le _)).trans ?_
    rw [← Real.rpow_natCast, ← Real.rpow_add hp,
      show (n:ℝ) + -((1-ε)*n) = ε*n by ring, Real.rpow_mul_natCast hp.le, he]
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hp1.le)

end Ternary.Syracuse.Controlled
end
end

section
 



noncomputable section

namespace Ternary.Syracuse.Controlled

open Finset Filter Real
open scoped Topology

variable {K n : ℕ} {s : ℝ}

 
def normalizer (s : ℝ) (K : ℕ) : ℝ := ∑ i : Fin K, s^i.val

def geometric (s : ℝ) (K : ℕ) : Profile :=
  ⟨K,fun i => s^i.val / normalizer s K⟩

theorem normalizer_ge (hs : 3/4 ≤ s) (hK : 10 ≤ K) : 15/4 ≤ normalizer s K := by
  have h0 : 0 ≤ s := by linarith
  rw [normalizer, Fin.sum_univ_eq_sum_range (fun i => s^i)]
  have hl : (15/4:ℝ) ≤ ∑ i ∈ range 10, (3/4:ℝ)^i := by norm_num [sum_range_succ]
  refine hl.trans (le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg
    (range_subset_range.mpr hK) (fun i _ _ => pow_nonneg h0 _)))
  intro i _
  exact pow_le_pow_left₀ (by norm_num) hs i

theorem normalizer_upper (h0 : 0 ≤ s) (K : ℕ) :
    normalizer s K * (1-s) ≤ 1 := by
  rw [normalizer, Fin.sum_univ_eq_sum_range (fun i => s^i),geom_sum_mul_neg]
  exact sub_le_self _ (pow_nonneg h0 _)


 
theorem geometric_valid (hs : 3/4 ≤ s) (hu : s ≤ 4/5) (hK : 10 ≤ K) :
    Valid (geometric s K) := by
  have h0 : 0 < s := by linarith
  have h1 : s ≤ 1 := by linarith
  have hn := normalizer_ge hs hK
  have hn0 : 0 < normalizer s K := by linarith
  constructor
  · constructor
    · exact fun i => div_nonneg (pow_nonneg h0.le _) hn0.le
    · simp only [geometric,div_eq_mul_inv,← sum_mul]
      exact mul_inv_cancel₀ hn0.ne'
  · intro i
    change s^i.val / normalizer s K ≤ _
    rw [div_le_iff₀ hn0]
    linarith only [hn,pow_le_one₀ (n := i.val) h0.le h1]
  · change ∑ i : Fin K, s^i.val / normalizer s K * (9/8:ℝ)^(i.val+1) ≤ 3
    have he (i : Fin K) : s^i.val / normalizer s K * (9/8:ℝ)^(i.val+1) ≤
        ((9/8)/normalizer s K) * (9/10:ℝ)^i.val := by
      have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ s*(9/8))
        (show s*(9/8) ≤ 9/10 by linarith only [hu]) i.val
      rw [pow_succ]
      rw [mul_pow] at hpow
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hpow
        (show 0 ≤ (9/8)/normalizer s K by positivity))
      exact le_of_eq (by ring)
    refine (sum_le_sum (s := univ) (fun i _ => he i)).trans ?_
    rw [← mul_sum,Fin.sum_univ_eq_sum_range (fun i => (9/10:ℝ)^i),
      div_mul_eq_mul_div,div_le_iff₀ hn0]
    have ht := geom_sum_mul_neg (9/10:ℝ) K
    linarith only [ht,hn,show 0 ≤ (9/10:ℝ)^K by positivity]


 
theorem letter_ge (hs : 3/4 ≤ s) (hK : 10 ≤ K) (i : Fin K) :
    (3*(1-s)/s)/3 * s^(i.val+1) ≤ (geometric s K).prob i := by
  have h0 : 0 < s := by linarith
  have hn0 : 0 < normalizer s K := by linarith only [normalizer_ge hs hK]
  have he : (3*(1-s)/s)/3 * s^(i.val+1) = (1-s)*s^i.val := by
    rw [pow_succ]
    field_simp
  change _ ≤ s^i.val / normalizer s K
  rw [he,le_div_iff₀ hn0]
  linarith only [mul_le_mul_of_nonneg_right (normalizer_upper h0.le K)
    (pow_nonneg h0.le i.val)]

theorem tilted_mass_ge (hs : 3/4 ≤ s) (hu : s ≤ 4/5) (hK : 10 ≤ K)
    (v : Fin n → Fin K) :
    ((3*(1-s)/s)/3)^n * s^(letters v).sum ≤ mass (geometric s K) n v := by
  have h0 : 0 < s := by linarith
  have h1 : 0 < 1-s := by linarith
  have h := Finset.prod_le_prod₀ (s := univ) (fun i _ => by positivity)
    (fun i _ => letter_ge hs hK (v i))
  rw [prod_mul_distrib, prod_const, card_univ,Fintype.card_fin,prod_pow_eq_pow_sum] at h
  simpa only [letters,List.sum_reverse,List.sum_ofFn,mass,ModBlock.iid,geometric] using h

end Ternary.Syracuse.Controlled
end
end
