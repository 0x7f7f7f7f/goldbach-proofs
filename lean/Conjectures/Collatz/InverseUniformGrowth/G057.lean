import Conjectures.Collatz.InverseUniformGrowth.G047
import Conjectures.Collatz.InverseUniformGrowth.G056
section
 



noncomputable section

namespace Ternary.Syracuse.Geometric

open Finset Filter Real
open scoped Topology

variable {K n m : ℕ} {q : ℝ}

open Ternary.ModBlock

variable {β γ ω : ℝ}


 
def Good (q β : ℝ) : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, ∀ K ≥ 5, log (moment q (mu K n)) ≤ -β*n*log 3

def rates (q : ℝ) := {β : ℝ | β ≤ q-1 ∧ Good q β}

def exponent (q : ℝ) := sSup (rates q)

theorem good_zero (hq : 1 < q) : Good q 0 := by
  refine ⟨0,?_⟩
  intro n _ K hK
  have ha := mu_law hK n
  have hh : moment q (mu K n) ≤ 1 := by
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
  intro n hn K hK
  exact (hh n hn K hK).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (neg_le_neg hγ) (Nat.cast_nonneg _))
    (Real.log_pos (by norm_num : (1:ℝ) < 3)).le)

theorem good_of_lt (hq : 1 < q) (hβ : β < exponent q) : Good q β := by
  have h0 : (rates q).Nonempty := ⟨0,sub_nonneg.mpr hq.le,good_zero hq⟩
  obtain ⟨γ,hγ,h⟩ := exists_lt_of_lt_csSup h0 hβ
  exact good_mono hγ.2 h.le

 
def admissible (n : ℕ) (a : ZMod (3^n) → ℝ) : Prop := ∃ K ≥ 5, a = mu K n

theorem whole (hq : 1 < q) (β : ℝ) (hβ : β < exponent q) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ a, admissible n a → log (moment q a) ≤ -β*n*log 3 := by
  obtain ⟨N,h⟩ := good_of_lt hq hβ
  refine ⟨N,?_⟩
  rintro n hn _ ⟨K,hK,rfl⟩
  exact h n hn K hK

theorem windows (hq : 1 < q) (β : ℝ) (hβ : β < exponent q) :
    ∃ D : ℕ, 0 < D ∧ ∀ n ≥ D, ∀ a, admissible n a → Regular a D q β := by
  obtain ⟨N,h⟩ := good_of_lt hq hβ
  refine ⟨N+1,Nat.succ_pos _,?_⟩
  rintro n _ _ ⟨K,hK,rfl⟩
  have he := h (N+1) (Nat.le_succ _) K hK
  exact (tower hK hq).regular (by simpa using he) _


 
theorem fresh_gain (hq : 1 < q) (hσ : exponent q < q-1) (hω : 0 < ω) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ m ≥ N, ∀ K ≥ 5,
      FlatAt (mu K) q ω
        ((3:ℝ)^(-((exponent q+c)*m)) / moment q (mu K m)) m := by
  obtain ⟨c,hc,N,hu⟩ := envelope_affine admissible hq hσ hω (whole hq) (windows hq)
  refine ⟨c,hc,N,?_⟩
  intro m hm K hK b u v hb hcap
  have ha := mu_law hK m
  have hcap' (y) : b y ≤ ((3:ℕ):ℝ)^(-(ω*m)) := hcap y
  have he := hu m hm (mu K m) b ⟨K,hK,rfl⟩ ha hb hcap' u v
  rw [div_mul_cancel₀ _ (moment_pos ha q).ne', affine_moment]
  rw [affine_moment] at he
  let b' := b ∘ (Units.mulLeft u).symm
  have hb' : Law b' := ⟨fun _ => hb.nonneg _, (Equiv.sum_comp _ b).trans hb.total⟩
  have hp : (0:ℝ) < 3 := by norm_num
  change moment q (convolve (mu K m) b') ≤ (3:ℝ)^(-((exponent q+c)*m))
  rw [← Real.log_le_log_iff (moment_pos (ha.convolve hb') q)
      (rpow_pos_of_pos hp _), Real.log_rpow hp, ← neg_mul]
  simpa only [Nat.cast_ofNat] using he

end Ternary.Syracuse.Geometric
end
end

section
 



noncomputable section

namespace Ternary.Syracuse.Geometric

open Finset Filter Real
open scoped Topology

variable {K n m : ℕ} {q : ℝ}

open Ternary.ModBlock

variable {ω c δ ε σ : ℝ}


 
theorem cut_bound (hK : 5 ≤ K) (hq : 1 < q) (hω : 0 < ω)
    (h1 : 2*δ ≤ c*20) (h2 : δ + (δ+q*ω)*20 ≤ q-1-σ)
    (hf : FlatAt (mu K) q ω
      ((3:ℝ)^(-((σ+c)*(20*n : ℕ))) / moment q (mu K (20*n))) (20*n))
    (hpref : log (moment q (mu K n)) ≤ -(σ-δ)*n*log 3)
    (hsuff : log (moment q (mu K (20*n))) ≤ -(σ-δ)*(20*n : ℕ)*log 3) :
    log (moment q (mu K (n+20*n))) ≤ (-σ*(n+20*n : ℕ) - δ*n)*log 3 +
      (log 3 + (q-1)*log ((20*n+2 : ℕ) : ℝ)) := by
  let Z := fun j => moment q (mu K j)
  let F := (3:ℝ)^(-((σ+c)*(20*n : ℕ)))
  let W := (3:ℝ)^(-((q-1)*n))
  let T := (3:ℝ)^(-σ*(n+20*n : ℕ) - δ*n)
  let R := (3:ℝ)^(q*ω*(20*n : ℕ))
  let r := ((20*n+2 : ℕ) : ℝ)
  have hz (j) : 0 < Z j := moment_pos (mu_law hK _) q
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
  have hb := (grouped hK hq n).bound (tower hK hq) hq hω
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
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ K ≥ 5,
      log (moment q (mu K (n+20*n))) ≤ (-exponent q*(n+20*n : ℕ) - δ*n)*log 3 := by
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
  intro n hn K hK
  have h := cut_bound hK hq hω h1 h2 (hf (20*n) (by omega) K hK)
    (hgood n (by omega) K hK) (hgood (20*n) (by omega) K hK)
  have h' := hp n (by omega)
  simp only [Nat.cast_ofNat] at h'
  linarith only [h,h']


 
theorem improve (hq : 1 < q) (hδ : 0 < δ) (hσ : 0 ≤ σ) {N : ℕ}
    (h : ∀ n ≥ N, ∀ K ≥ 5,
      log (moment q (mu K (n+20*n))) ≤ (-σ*(n+20*n : ℕ) - δ*n)*log 3) :
    Good q (σ + δ/42) := by
  refine ⟨21 * max N (Nat.ceil (42*(σ+δ/42)/δ)),?_⟩
  intro r hr K hK
  let n := r / 21
  have hn : max N (Nat.ceil (42*(σ+δ/42)/δ)) ≤ n :=
    (Nat.le_div_iff_mul_le (by decide : 0 < 21)).mpr (by rw [Nat.mul_comm]; exact hr)
  have h1 : N ≤ n := (le_max_left _ _).trans hn
  have h2 : 42*(σ+δ/42) ≤ n*δ := (div_le_iff₀ hδ).mp
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hn)))
  have hk : n+20*n ≤ r := by unfold n; omega
  have hh : (r : ℝ) ≤ 21*(n+1) := by
    exact_mod_cast (show r ≤ 21*(n+1) by unfold n; omega)
  have hu := moment_push_ge (mu_law hK r) hq (ModBlock.low (n+20*n))
  rw [(tower hK hq).compatible hk] at hu
  have hl := (Real.log_le_log (moment_pos (mu_law hK r) q) hu).trans (h n h1 K hK)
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
    ∃ N : ℕ, ∀ n ≥ N, ∀ K ≥ 5, ∀ t : ZMod (3^n),
      mu K n t ≤ (3:ℝ)^(-((1-ε)*n)) := by
  let q := 2 + ε⁻¹
  have hq : 1 < q := by unfold q; linarith only [inv_pos.mpr hε]
  have hqε : q*(1-ε) < exponent q := by
    rw [exponent_eq hq]
    unfold q
    linarith only [hε, inv_mul_cancel₀ hε.ne']
  obtain ⟨N,h⟩ := good_of_lt hq hqε
  refine ⟨N,?_⟩
  intro n hn K hK t
  have ha := mu_law hK n
  have hp : (0:ℝ) < 3 := by norm_num
  have ht : mu K n t ^ q ≤ moment q (mu K n) :=
    single_le_sum (f := fun y => mu K n y ^ q)
      (fun y _ => rpow_nonneg (ha.nonneg y) _) (mem_univ t)
  apply (Real.rpow_le_rpow_iff (ha.nonneg t) (rpow_nonneg hp.le _)
    (zero_lt_one.trans hq)).mp
  rw [← Real.rpow_mul hp.le]
  refine ht.trans ?_
  rw [← Real.log_le_log_iff (moment_pos ha q) (rpow_pos_of_pos hp _), Real.log_rpow hp]
  linarith only [h n hn K hK]

 
theorem peak_all {r : ℝ} (hr : 1 < r) :
    ∃ N : ℕ, ∀ n : ℕ, ∀ K ≥ 5, ∀ t : ZMod (3^n),
      (3:ℝ)^n * mu K n t ≤ (3:ℝ)^N * r^n := by
  let ε := log r / log 3
  have hp : (0:ℝ) < 3 := by norm_num
  have hp1 : (1:ℝ) < 3 := by norm_num
  have hε : 0 < ε := div_pos (Real.log_pos hr) (Real.log_pos hp1)
  have he : (3:ℝ)^ε = r := by
    rw [Real.rpow_def_of_pos hp, mul_div_cancel₀ _ (Real.log_pos hp1).ne',
        Real.exp_log (zero_lt_one.trans hr)]
  obtain ⟨N,h⟩ := peak_bound hε
  refine ⟨N,?_⟩
  intro n K hK t
  rcases le_total n N with hn | hn
  · exact mul_le_mul (pow_le_pow_right₀ hp1.le hn)
      (((mu_law hK n).le_one t).trans (one_le_pow₀ hr.le)) ((mu_law hK n).nonneg _) (by positivity)
  · refine (mul_le_mul_of_nonneg_left (h n hn K hK t) (pow_nonneg hp.le _)).trans ?_
    rw [← Real.rpow_natCast, ← Real.rpow_add hp,
      show (n:ℝ) + -((1-ε)*n) = ε*n by ring, Real.rpow_mul_natCast hp.le, he]
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hp1.le)

end Ternary.Syracuse.Geometric
end
end
