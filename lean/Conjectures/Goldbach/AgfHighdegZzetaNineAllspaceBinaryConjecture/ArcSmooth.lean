import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.RationalCM
import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.BallsCM
import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.CoarseCM

-- SPDX-License-Identifier: Apache-2.0
/- Adapted to the ninth cyclotomic ring from CoupledVolume in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/

section

/-! A positive box average in physical space is bounded below on its dual arc.
It moves a slowly varying weight to the physical side while preserving mass. -/
noncomputable section
open Finset Filter Real
open scoped Classical BigOperators ComplexConjugate
namespace NineCM.Sparse
open Edge Supply Fejer

variable {T H N : ℕ} [NeZero N] {g : Grid N → ℂ} {A B : Finset Triple}
  {r : ℝ} {ξ ρ : Freq N}

def smoothed (H : ℕ) (g : Grid N → ℂ) (d : Triple) : ℂ :=
  𝔼 w ∈ box3 H, g (reduce N (d+w))

def localWave (A B : Finset Triple) (H : ℕ) (ρ : Freq N) (y : Grid N) : ℂ :=
  𝔼 x ∈ A, 𝔼 z ∈ B, ρ (reduce N (prod x z)) *
    (𝔼 w ∈ box3 H, if reduce N (prod x z+w) = y then (1:ℂ) else 0)

omit [NeZero N] in
lemma smoothed_one (H : ℕ) (hg : ∀ y, ‖g y‖ ≤ 1) (d : Triple) :
    ‖smoothed H g d‖ ≤ 1 :=
  (Cubic81.Fejer.norm_expect_le_avg _ _).trans (expect_le (Fock.box_nonempty H) fun _ _ => hg _)

omit [NeZero N] in
lemma smoothed_lip (H : ℕ) (hg : ∀ y, ‖g y‖ ≤ 1) (d e : Triple) :
    ‖smoothed H g d - smoothed H g e‖ ≤ 24*‖d-e‖/(2*H+1) := by
  let f (x : Triple) := g (reduce N (e+x))
  have hs := Fock.sum_shift (box3 H) (d-e) (g:=f) (fun x => hg _)
  have he (x : Triple) : f (x+(d-e)) = g (reduce N (d+x)) := by
    unfold f
    rw [show e+(x+(d-e)) = d+x by abel]
  simp_rw [he] at hs
  rw [smoothed,smoothed,expect_eq_sum_div_card,expect_eq_sum_div_card,
    ← sub_div,norm_div,Complex.norm_natCast,Fock.box_card_nat]
  apply (div_le_div_of_nonneg_right hs (by positivity)).trans
  calc
    _ ≤ (24*‖d-e‖*(2*H+1)^5)/(2*H+1)^6 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith only [Fock.overlap_le H (d:=d-e) le_rfl]
    _ = _ := by field_simp

lemma localWave_pair (A B : Finset Triple) (H : ℕ) (ρ : Freq N) (g : Grid N → ℂ) :
    (∑ y, localWave A B H ρ y * g y) = weighted A B ρ (smoothed H g) := by
  simp only [localWave,weighted,expect_mul]
  rw [← expect_sum_comm]
  refine expect_congr rfl fun x _ => ?_
  rw [← expect_sum_comm]
  refine expect_congr rfl fun z _ => ?_
  simp only [mul_assoc,expect_mul,← mul_sum,← expect_sum_comm]
  simp [ite_mul,smoothed]

lemma localWave_fourier (A B : Finset Triple) (H : ℕ) (ρ ξ : Freq N) :
    Cubic81.Fejer.wave (localWave A B H ρ) ξ =
    signal A B (ρ+ξ) * (𝔼 w ∈ box3 H, ξ (reduce N w)) := by
  rw [Cubic81.Fejer.wave,localWave_pair]
  simp only [weighted,smoothed,map_add,AddChar.map_add_eq_mul,signal,
    ← mul_expect,expect_mul,AddChar.add_apply,mul_assoc]

lemma smooth_lower (h : near ξ 0 r) (hr : 0 ≤ r) (hh : 6*H*r ≤ 1/2) :
    1/2 ≤ ‖𝔼 w ∈ box3 H, ξ (reduce N w)‖ := by
  have hs : ‖(𝔼 w ∈ box3 H, ξ (reduce N w)) - 1‖ ≤ 1/2 := by
    rw [← expect_const (Fock.box_nonempty H) (1:ℂ),← expect_sub_distrib]
    apply (Cubic81.Fejer.norm_expect_le_avg _ _).trans
    refine expect_le (Fock.box_nonempty H) fun w hw => ?_
    have hw' := near_eval hr h w
    rw [AddChar.zero_apply] at hw'
    exact hw'.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (box_mem.mp hw) (by norm_num : (0:ℝ) ≤ 6)) hr).trans hh)
  have hl := norm_sub_norm_le (1:ℂ) (𝔼 w ∈ box3 H, ξ (reduce N w))
  rw [show ‖(1:ℂ)‖ = 1 by simp,norm_sub_rev] at hl
  linarith

lemma arc_energy (T : ℕ) (A B : Finset Triple) (ρ : Freq N) (hr : 0 ≤ r)
    (hh : 6*H*r ≤ 1/2) :
    energy T (ball ρ r) (signal A B) ≤ 4*(T:ℝ)^6*∑ y, ‖localWave A B H ρ y‖^2 := by
  have he : (𝔼 ξ : Freq N, if ξ ∈ ball ρ r then ‖signal A B ξ‖^2 else 0) =
      𝔼 ξ : Freq N, if ρ+ξ ∈ ball ρ r then ‖signal A B (ρ+ξ)‖^2 else 0 :=
    (Fintype.expect_equiv (Equiv.addLeft ρ)
      (fun ξ : Freq N => if ρ+ξ ∈ ball ρ r then ‖signal A B (ρ+ξ)‖^2 else 0)
      (fun ξ : Freq N => if ξ ∈ ball ρ r then ‖signal A B ξ‖^2 else (0:ℝ)) (by intro ξ; rfl)).symm
  rw [energy,he,← wave_parseval,mul_comm 4,mul_assoc]
  conv_rhs => rhs; rw [mul_expect]
  refine mul_le_mul_of_nonneg_left (expect_le_expect fun ξ _ => ?_) (by positivity)
  rw [localWave_fourier]
  by_cases h : ρ+ξ ∈ ball ρ r
  · rw [ite_eq_left h,norm_mul,mul_pow]
    rw [mem_ball,near_shift,add_sub_cancel_left] at h
    have hi := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) (smooth_lower h hr hh) 2
    linarith only [mul_le_mul_of_nonneg_left hi (sq_nonneg ‖signal A B (ρ+ξ)‖)]
  rw [ite_eq_right h]
  positivity

lemma dual_l2 {F : Grid N → ℂ} {M R : ℝ} (hm : 0 < M) (hf : ∀ y, ‖F y‖ ≤ M)
    (hg : ∀ g : Grid N → ℂ, (∀ y, ‖g y‖ ≤ 1) → ‖∑ y, F y*g y‖ ≤ R) :
    (∑ y, ‖F y‖^2) ≤ M * R := by
  have he (y : Grid N) : ‖conj (F y)/(M:ℂ)‖ ≤ 1 := by
    rw [norm_div,RCLike.norm_conj,Complex.norm_real,Real.norm_of_nonneg hm.le]
    exact (div_le_one hm).mpr (hf y)
  have hs := hg _ he
  simp only [← mul_div_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    ← sum_div,← Complex.ofReal_sum,norm_div,Complex.norm_real,Real.norm_of_nonneg hm.le,
    Real.norm_of_nonneg (sum_nonneg (fun _ _ => sq_nonneg _))] at hs
  rw [mul_comm]
  exact (div_le_iff₀ hm).mp hs

end NineCM.Sparse

end
end

section

/-! Twisted mass on a physical box, estimated in duality against a bounded test.
We retain a power of the additive order using small cells before smoothing. -/

noncomputable section
open Finset Filter Real
open scoped Classical BigOperators
namespace NineCM.Sparse
open Edge Supply

variable {t a b C J K : ℝ} {T H N q : ℕ} [NeZero N]
  {A B : Finset Triple} {g : Grid N → ℂ} {ρ : Freq N}

lemma sample_mesh (hT : 1 < (T:ℝ)) (he : a*b=T) (ha : Sample T C a A)
    (hb : Sample T C b B) : Mesh T a (a/(T:ℝ)^(0.02:ℝ)) := by
  have hp := ha.pos hT.le
  have hi := div_le_self hp.le (one_le_rpow hT.le (by norm_num : (0:ℝ) ≤ 0.02))
  have ht : 0 < (T:ℝ) := by linarith
  refine ⟨?_, hi.trans ?_, hi⟩
  · rw [le_div_iff₀ (by positivity),← rpow_add ht]
    exact (rpow_le_rpow_of_exponent_le hT.le (by norm_num : (0.3:ℝ)+0.02 ≤ 0.405)).trans ha.large
  · exact (le_mul_of_one_le_right hp.le (hb.one_le hT.le)).trans he.le

lemma mesh_product (hk : Geometry t K) (hT : 1 < (T:ℝ)) (he : a*b=T)
    (ha : Sample T C a A) (hb : Sample T C b B)
    {c d x y : Triple} (hc : c ∈ anchors C a)
    (hx : x ∈ cell A (a/(T:ℝ)^(0.02:ℝ)) c) (hy : y ∈ cell B (b/(T:ℝ)^(0.02:ℝ)) d) :
    ‖prod x y - prod c d‖ ≤ K*(2*C+1)*(T:ℝ)^(0.98:ℝ) := by
  have hp := ha.pos hT.le
  have hq := hb.pos hT.le
  have hk' : 0 < K := lt_of_lt_of_le zero_lt_one hk.large
  have ht : 0 < (T:ℝ) := by linarith
  have hxe := (mem_filter.mp hx).2
  have hye := (mem_filter.mp hy).2
  have hys := hb.small y (mem_filter.mp hy).1
  have hcs := box_mem.mp hc
  have hw : prod x y-prod c d = prod (x-c) y+prod c (y-d) := by
    rw [prod_comm (x-c),prod_sub,prod_sub,prod_comm y x,prod_comm y c]
    abel
  rw [hw]
  refine (norm_add_le _ _).trans ((add_le_add (hk.mul _ _) (hk.mul _ _)).trans ?_)
  calc
    _ ≤ K * (a/(T:ℝ)^(0.02:ℝ)) * (C*b) + K * ((C+1)*a) * (b/(T:ℝ)^(0.02:ℝ)) := by
      have := (norm_nonneg _).trans hcs
      gcongr
    _ = K*(2*C+1) * (a*b/(T:ℝ)^(0.02:ℝ)) := by ring
    _ = _ := by rw [he,show (0.98:ℝ) = 1-0.02 by norm_num,rpow_sub ht,rpow_one]

lemma order_vs_scale (hT : 1 < (T:ℝ)) (hh : (T:ℝ)^(0.99:ℝ) ≤ H)
    (hq : 0 < (q:ℝ)) (hq' : (q:ℝ) ≤ (T:ℝ)^(0.01:ℝ)) :
    (T:ℝ)^(0.98:ℝ) ≤ (q:ℝ)^(-0.25:ℝ)*(2*H+1) := by
  have ht : 0 < (T:ℝ) := by linarith
  calc
    _ ≤ (T:ℝ)^((0.01:ℝ)*(-0.25)+0.99) := rpow_le_rpow_of_exponent_le hT.le (by norm_num)
    _ = ((T:ℝ)^(0.01:ℝ))^(-0.25:ℝ)*(T:ℝ)^(0.99:ℝ) := by rw [rpow_add ht,rpow_mul ht.le]
    _ ≤ _ := mul_le_mul (rpow_le_rpow_of_nonpos hq hq' (by norm_num))
      (hh.trans (by linarith [Nat.cast_nonneg (α:=ℝ) H])) (by positivity) (by positivity)

def localPrice (C J K : ℝ) := (overhead C J)^2 * (1+24*K*(2*C+1))

lemma Coarse.local_test (h : Coarse J T) (hk : Geometry t K) (hT : 1 < (T:ℝ))
    (hC : 0 < C) (hJ : 0 < J) (he : a*b=T) (ha : Sample T C a A) (hb : Sample T C b B)
    (hh : (T:ℝ)^(0.99:ℝ) ≤ H) (heq : addOrderOf ρ = q) (hq : (q:ℝ) ≤ (T:ℝ)^(0.01:ℝ))
    (hg : ∀ y, ‖g y‖ ≤ 1) :
    ‖∑ y, localWave A B H ρ y * g y‖ ≤ localPrice C J K * (q:ℝ)^(-0.25:ℝ) := by
  have hp : 0 < (q:ℝ) := by exact_mod_cast heq ▸ addOrderOf_pos ρ
  have hk' : 0 < K := lt_of_lt_of_le zero_lt_one hk.large
  have hu := sample_mesh hT he ha hb
  have hv := sample_mesh hT ((mul_comm _ _).trans he) hb ha
  rw [localWave_pair]
  refine le_trans (h.weighted_estimate hT hC hJ ha hb hu hv heq hq
    (R:=24*K*(2*C+1)*(q:ℝ)^(-0.25:ℝ)) (by positivity) (smoothed_one H hg) ?_) ?_
  case refine_2 => exact le_of_eq (by unfold localPrice; ring)
  intro c hc d _ x hx y hy
  refine (smoothed_lip _ hg _ _).trans ?_
  rw [div_le_iff₀ (by positivity)]
  refine le_trans (mul_le_mul_of_nonneg_left (mesh_product hk hT he ha hb hc hx hy)
    (by norm_num : (0:ℝ) ≤ 24)) ?_
  have hs := order_vs_scale hT hh hp hq
  convert mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 24*K*(2*C+1)) using 1 <;> ring

end NineCM.Sparse

end
end

section

/-! Pointwise control after smoothing. Inverting multiplication by the first
factor confines the second to a short box where the sieve is uniform. -/
noncomputable section
open Finset Filter Real
open scoped Classical BigOperators
namespace NineCM.Sparse
open Edge Supply Fejer

variable {t a b C J K : ℝ} {T H N q : ℕ} [NeZero N]
  {A B : Finset Triple} {x : Triple} {ρ : Freq N}

def hits (B : Finset Triple) (x : Triple) (H : ℕ) (y : Grid N) :=
  B.filter fun z => ∃ w ∈ box3 H, reduce N (prod x z+w) = y

lemma local_hits (hn : 2*(H:ℝ) < N) (B : Finset Triple) (ρ : Freq N) (x : Triple)
    (y : Grid N) :
    ‖𝔼 z ∈ B, ρ (reduce N (prod x z)) *
      (𝔼 w ∈ box3 H, if reduce N (prod x z+w) = y then (1:ℂ) else 0)‖ ≤
      ((hits B x H y).card:ℝ) / (box3 H).card / B.card := by
  rw [expect_eq_sum_div_card,norm_div,Complex.norm_natCast]
  refine div_le_div_of_nonneg_right ((norm_sum_le _ _).trans ?_) (by positivity)
  unfold hits
  rw [card_filter,Nat.cast_sum,sum_div]
  refine sum_le_sum fun z _ => ?_
  rw [norm_mul,AddChar.norm_apply,one_mul,expect_eq_sum_div_card,← sum_filter,
    sum_const,nsmul_eq_mul,mul_one,norm_div,Complex.norm_natCast,Complex.norm_natCast]
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (by positivity)
  split_ifs with h
  · refine card_le_one.mpr fun u hu v hv => grid_inj hn (mem_filter.mp hu).1
      (mem_filter.mp hv).1 ?_
    have he := (mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm
    rwa [map_add,map_add,add_right_inj] at he
  · simp only [nonpos_iff_eq_zero,card_eq_zero,eq_empty_iff_forall_notMem,mem_filter]
    exact fun w hw => h ⟨w,hw.1,hw.2⟩

omit [NeZero N] in
lemma hits_cluster (hk : Geometry t K) (hT : 1 < (T:ℝ)) (hC : 0 < C)
    (he : a*b=T) (ha : Sample T C a A) (hb : Sample T C b B)
    (hx : x∈A) (hl : ∀ i : Semi.Places, 0.9*a ≤ ‖Semi.ev (Semi.coeff x) i‖) (hh : (H:ℝ) ≤ T)
    (hn : 2*((K*C*C+1)*T) < N)
    (h₁ : (T:ℝ)^(0.3:ℝ) ≤ 2*K*H/a) (h₂ : 2*K*H/a ≤ T) (y : Grid N) :
    Cluster T (2*K*H/a) (hits B x H y) := by
  have hp := ha.pos hT.le
  have hq := hb.pos hT.le
  have hk' : 0 < K := lt_of_lt_of_le zero_lt_one hk.large
  have hw (z : Triple) (hz : z ∈ B) (w : Triple) (hw : w ∈ box3 H) :
      prod x z+w ∈ box3 ((K*C*C+1)*T) := by
    apply box_mem.mpr
    refine (norm_add_le _ _).trans ((add_le_add (hk.mul _ _) ((box_mem.mp hw).trans hh)).trans ?_)
    calc
      _ ≤ K*(C*a)*(C*b)+T := by
        have := ha.small x hx
        have := hb.small z hz
        gcongr
      _ = _ := by rw [← he]; ring
  refine ⟨h₁,h₂,?_,fun z hz => hb.prime z (mem_filter.mp hz).1⟩
  by_cases hne : (hits B x H y).Nonempty
  · obtain ⟨c,hc⟩ := hne
    refine ⟨c,fun z hz => ?_⟩
    obtain ⟨hz',w,hw',he'⟩ := mem_filter.mp hz
    obtain ⟨hc',v,hv,he''⟩ := mem_filter.mp hc
    have hxy := grid_inj hn (hw z hz' w hw') (hw c hc' v hv) (he'.trans he''.symm)
    have hr : prod x (z-c) = v-w := by
      rw [prod_sub]
      exact sub_eq_sub_iff_add_eq_add.mpr (hxy.trans (add_comm _ _))
    rw [le_div_iff₀ hp,mul_comm]
    refine (hk.inv a x _ hp hl).trans ?_
    rw [hr]
    calc
      _ ≤ K*(H+(H:ℝ)) := mul_le_mul_of_nonneg_left
        ((norm_sub_le _ _).trans (add_le_add (box_mem.mp hv) (box_mem.mp hw'))) hk'.le
      _ = _ := by ring
  · exact ⟨0,fun z hz => (hne ⟨z,hz⟩).elim⟩

def supPrice (C J K : ℝ) := J*(2*K)^6*C

lemma Sample.hit_price (hT : 1 < (T:ℝ)) (_hC : 0 < C) (hJ : 0 < J) (hk : 0 < K)
    (he : a*b=T) (ha : Sample T C a A) (hb : Sample T C b B) (H : ℕ) :
    countPrice J T (2*K*H/a) / (box3 H).card / B.card ≤ supPrice C J K / (T:ℝ)^6 := by
  have hp := ha.pos hT.le
  have hq := hb.pos hT.le
  have hl := log_pos hT
  have hb' := hb.card_pos hT.le
  have hw : 0 < ((box3 H).card:ℝ) := by rw [Fock.box_card_nat]; positivity
  have ht : 0 < (T:ℝ) := by linarith
  rw [div_le_div_iff₀ hb' (by positivity),div_mul_eq_mul_div,div_le_iff₀ hw,
    countPrice,div_mul_eq_mul_div,div_le_iff₀ hl]
  calc
    _ = J*(2*K)^6*(H:ℝ)^6*b^6 := by rw [← he]; field_simp
    _ ≤ J*(2*K)^6*(box3 H).card*(C*log T*B.card) := by
      have := hb.dense
      have := box_lower (Nat.cast_nonneg H)
      gcongr
    _ = _ := by unfold supPrice; ring

lemma Coarse.local_sup (h : Coarse J T) (hk : Geometry t K) (hT : 1 < (T:ℝ))
    (hC : 0 < C) (hJ : 0 < J) (he : a*b=T) (ha : Sample T C a A) (hb : Sample T C b B)
    (hl : ∀ x∈A, ∀ i : Semi.Places, 0.9*a ≤ ‖Semi.ev (Semi.coeff x) i‖) (hh : (H:ℝ) ≤ T)
    (hn : 2*((K*C*C+1)*T) < N) (h₁ : (T:ℝ)^(0.3:ℝ) ≤ 2*K*H/a) (h₂ : 2*K*H/a ≤ T)
    (ρ : Freq N) (y : Grid N) : ‖localWave A B H ρ y‖ ≤ supPrice C J K / (T:ℝ)^6 := by
  have hk' : 0 < K := lt_of_lt_of_le zero_lt_one hk.large
  have hn' : 2*(H:ℝ) < N := by linarith [show 0 ≤ K*C*C*T by positivity]
  have hA : A.Nonempty := card_pos.mp (by exact_mod_cast ha.card_pos hT.le)
  unfold localWave
  refine (Cubic81.Fejer.norm_expect_le_avg _ _).trans (expect_le hA fun x hx =>
    (local_hits hn' B ρ x y).trans ?_)
  apply le_trans _ (Sample.hit_price hT hC hJ hk' he ha hb H)
  have hh' := hits_cluster hk hT hC he ha hb hx (hl x hx) hh hn h₁ h₂ y
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (h.count hT hh') (by positivity))
    (by positivity)

end NineCM.Sparse

end
end

section

/-! Uniform order saving on each rational arc. All losses are absolute once
the sample density, the field, and the sieve constant have been fixed. -/
noncomputable section
open Finset Filter Real
open scoped Classical BigOperators
namespace NineCM.Sparse
open Edge Supply Fejer

variable {t a b s C J K : ℝ} {T H N q : ℕ} [NeZero N]
  {A B : Finset Triple} {ρ : Freq N}

lemma later_factorial (M : ℝ) :
    ∀ᶠ T : ℕ in atTop, ∀ (N : ℕ) [NeZero N], T.factorial ∣ N → M*T < (N:ℝ) := by
  obtain ⟨m,hm⟩ := exists_nat_gt M
  filter_upwards [eventually_gt_atTop m] with T hT
  intro N hn hd
  cases T with
  | zero => omega
  | succ T =>
    have h := Nat.le_of_dvd (NeZero.pos N) hd
    rw [Nat.factorial_succ] at h
    have hu : m ≤ T.factorial := (show m ≤ T by omega).trans (Nat.self_le_factorial _)
    have hh : (T.succ:ℝ)*m ≤ N := by exact_mod_cast (Nat.mul_le_mul_left _ hu).trans h
    rw [mul_comm]
    exact (mul_lt_mul_of_pos_left hm (by positivity)).trans_le hh

lemma choose_window (hs : s ≤ 1/10^6) (hk : 1 ≤ K) :
    ∀ᶠ T : ℕ in atTop, ∃ H : ℕ,
      (T:ℝ)^(0.99:ℝ) ≤ H ∧ (H:ℝ) ≤ T ∧ 6*H*((T:ℝ)^s/T) ≤ 1/2 ∧
      ∀ a : ℝ, 1 ≤ a → a ≤ (T:ℝ)^(0.435:ℝ) →
        (T:ℝ)^(0.3:ℝ) ≤ 2*K*H/a ∧ 2*K*H/a ≤ T := by
  filter_upwards [eventually_gt_atTop 1,later_power (4*K) (by norm_num : (0.99:ℝ) < 1),
    later_power 24 (show 0.99+s < 1 by linarith)] with T ht hu hv
  have hT : 1 < (T:ℝ) := by exact_mod_cast ht
  have hp : 0 < (T:ℝ) := by linarith
  let H := ⌈(T:ℝ)^(0.99:ℝ)⌉₊
  have hh : (T:ℝ)^(0.99:ℝ) ≤ H := Nat.le_ceil _
  have h₀ := one_le_rpow hT.le (by norm_num : (0:ℝ) ≤ 0.99)
  have h₁ : (H:ℝ) ≤ 2*(T:ℝ)^(0.99:ℝ) := by
    unfold H
    linarith only [h₀,Nat.ceil_lt_add_one (by positivity : 0 ≤ (T:ℝ)^(0.99:ℝ))]
  rw [rpow_one] at hu
  rw [rpow_add hp,rpow_one] at hv
  have h₂ : 2*K*H ≤ T := by
    linarith only [hu,mul_le_mul_of_nonneg_left h₁ (by linarith : 0 ≤ K)]
  have h₃ : (H:ℝ) ≤ 2*K*H :=
    le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith)
  refine ⟨H,hh,h₃.trans h₂,?_,?_⟩
  · rw [← mul_div_assoc,div_le_iff₀ hp]
    linarith only [hv,mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ (T:ℝ)^s)]
  intro a ha ha'
  refine ⟨?_,(div_le_self ((Nat.cast_nonneg H).trans h₃) ha).trans h₂⟩
  rw [le_div_iff₀ (by linarith)]
  calc
    _ ≤ (T:ℝ)^(0.3:ℝ) * (T:ℝ)^(0.435:ℝ) := by gcongr
    _ ≤ (T:ℝ)^(0.99:ℝ) := by
      rw [← rpow_add hp]
      exact rpow_le_rpow_of_exponent_le hT.le (by norm_num)
    _ ≤ _ := hh.trans h₃

def arcPrice (C J K : ℝ) := 4*supPrice C J K*localPrice C J K

lemma Coarse.order_energy (h : Coarse J T) (hk : Geometry t K) (hT : 1 < (T:ℝ))
    (hC : 0 < C) (hJ : 0 < J) (hs : s ≤ 1/10^6) (hab : Pair t C T A B)
    (hn : 2*((K*C*C+1)*T) < N)
    (hh : (T:ℝ)^(0.99:ℝ) ≤ H) (hh' : (H:ℝ) ≤ T) (h₀ : 6*H*((T:ℝ)^s/T) ≤ 1/2)
    (hwin : ∀ a : ℝ, 1 ≤ a → a ≤ (T:ℝ)^(0.435:ℝ) →
      (T:ℝ)^(0.3:ℝ) ≤ 2*K*H/a ∧ 2*K*H/a ≤ T)
    (hq : (addOrderOf ρ:ℝ) ≤ (T:ℝ)^s) :
    energy T (ball ρ ((T:ℝ)^s/T)) (signal A B) ≤ arcPrice C J K * (addOrderOf ρ:ℝ)^(-0.25:ℝ) := by
  obtain ⟨a,b,he,ha',_,ha,hb,hl⟩ := hab.unpack hT.le
  obtain ⟨h₁,h₂⟩ := hwin a (ha.one_le hT.le) ha'
  have ht : 0 < (T:ℝ) := by linarith
  have hk' : 0 < K := zero_lt_one.trans_le hk.large
  have hq' := hq.trans (rpow_le_rpow_of_exponent_le hT.le (show s ≤ 0.01 by linarith))
  have hm : 0 < supPrice C J K / (T:ℝ)^6 := by unfold supPrice; positivity
  have hf := h.local_sup hk hT hC hJ he ha hb hl hh' hn h₁ h₂ ρ
  have he' := dual_l2 hm hf (fun g hg => h.local_test hk hT hC hJ he ha hb hh rfl hq' hg)
  refine (arc_energy T A B ρ (by positivity) h₀).trans
    ((mul_le_mul_of_nonneg_left he' (by positivity)).trans_eq ?_)
  unfold arcPrice
  field_simp

theorem order_energy (r : Root t) (hC : 0 < C) (hs : s ≤ 1/10^6) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ T : ℕ in atTop,
      ∀ (N : ℕ) [NeZero N], T.factorial ∣ N → ∀ A B, Pair t C T A B →
      ∀ ρ : Freq N, (addOrderOf ρ:ℝ) ≤ (T:ℝ)^s →
        energy T (ball ρ ((T:ℝ)^s/T)) (signal A B) ≤ D * (addOrderOf ρ:ℝ)^(-0.25:ℝ) := by
  obtain ⟨K,hk⟩ := geometry r
  obtain ⟨J,hJ,hc⟩ := Sieve.coarse_count
  have hk' : 0 < K := zero_lt_one.trans_le hk.large
  refine ⟨arcPrice C J K,by unfold arcPrice supPrice localPrice overhead; positivity,?_⟩
  filter_upwards [hc,choose_window hs hk.large,later_factorial (2*(K*C*C+1)),
    eventually_gt_atTop 1] with T h hwin hn ht
  intro N hN hd A B hab ρ hρ
  obtain ⟨H,hh,hh',h₀,hH⟩ := hwin
  have hT : 1 < (T:ℝ) := by exact_mod_cast ht
  have hh'' := hn N hd
  rw [mul_assoc] at hh''
  exact Coarse.order_energy h hk hT hC hJ hs hab hh'' hh hh' h₀ hH hρ

end NineCM.Sparse

end
end
