import Conjectures.Goldbach.AntoQuarticPureThreeAllspaceEvenSumConjecture.RationalKernel

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from dhw1225, AntoCubicCosTwoPiNineAllspaceUniversalConjecture.CoupledVolume, revision 2e79e8c715 (Apache-2.0).

section

/-! Volume of the neighbourhoods used for major arcs and for resampling. -/

noncomputable section
open Finset Filter
open scoped Classical
namespace Quartic3.Sparse
open Edge Fejer Supply

variable {N : ℕ} [NeZero N]

def ball (ρ : Freq N) (r : ℝ) := univ.filter fun ξ => near ξ ρ r

lemma mem_ball {ξ ρ : Freq N} {r : ℝ} : ξ ∈ ball ρ r ↔ near ξ ρ r :=
  mem_filter.trans (and_iff_right (mem_univ _))

lemma ball_card_le (ρ : Freq N) {r : ℝ} (hr : 0 ≤ r) :
    ((ball ρ r).card : ℝ) ≤ ((N:ℝ)*r/2 + 1)^4 := by
  have hsub : ball ρ r ⊆ (box4 ((N:ℝ)*r/4)).image (fun y => gridDual N (reduce N y)+ρ) := by
    intro ξ hξ
    obtain ⟨y,hy,hs⟩ := near_repr (mem_ball.mp hξ)
    exact mem_image.mpr ⟨y,box_mem.mpr hs,hy⟩
  have hh := (card_le_card hsub).trans card_image_le
  have hc : ((ball ρ r).card:ℝ) ≤ ((box4 ((N:ℝ)*r/4)).card:ℝ) := by exact_mod_cast hh
  rw [box_card (by positivity)] at hc
  refine hc.trans ?_
  have hp : 0 ≤ (⌊(N:ℝ)*r/4⌋:ℝ) := by exact_mod_cast (Int.floor_nonneg.mpr
    (by positivity : 0 ≤ (N:ℝ)*r/4))
  have hx : 2*(⌊(N:ℝ)*r/4⌋:ℝ)+1 ≤ (N:ℝ)*r/2 + 1 := by
    linarith [Int.floor_le ((N:ℝ)*r/4)]
  gcongr

omit [NeZero N] in
lemma grid_inj {R : ℝ} (hR : 2*R < N) : Set.InjOn (reduce N) (↑(box4 R) : Set Quad) := by
  intro x hx y hy he
  apply sub_eq_zero.mp
  exact small_eq_zero ((norm_sub_le _ _).trans_lt
    (by linarith [box_mem.mp hx,box_mem.mp hy])) (by rw [map_sub,he,sub_self])

lemma ball_card_ge (ρ : Freq N) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    ((N:ℝ)*r/8)^4 ≤ ((ball ρ r).card : ℝ) := by
  let d := (N:ℝ)*r/8
  have hp : 0 ≤ d := by unfold d; positivity
  have hs : 2*d < N := by
    have hn : (0:ℝ) < N := by exact_mod_cast NeZero.pos N
    unfold d
    linarith [mul_le_mul_of_nonneg_left hr' hn.le]
  have hc : (box4 d).card ≤ (ball ρ r).card := by
    refine card_le_card_of_injOn (fun y => gridDual N (reduce N y) + ρ) ?_ ?_
    · intro y hy
      exact mem_ball.mpr (near_move (near_of_short (by
        have := box_mem.mp hy
        unfold d at this
        linarith)))
    · intro x hx y hy he
      exact grid_inj hs hx hy (dual_inj (add_right_cancel he))
  have hc' : ((box4 d).card:ℝ) ≤ (ball ρ r).card := by exact_mod_cast hc
  rw [box_card hp] at hc'
  have hf : 0 ≤ (⌊d⌋:ℝ) := by exact_mod_cast Int.floor_nonneg.mpr hp
  have hx : d ≤ 2*(⌊d⌋:ℝ)+1 := by linarith [Int.lt_floor_add_one d]
  exact le_trans (pow_le_pow_left₀ hp hx 4) hc'

lemma major_card_bound {T Q : ℕ} {b : ℝ} (hT : 1 ≤ T) (hb : 0 < b)
    (hN : T ≤ N) :
    (#{ξ : Freq N | major T b Q ξ} : ℝ) ≤
      (Q.factorial:ℝ)^4 * 16 * ((N:ℝ)*(T:ℝ)^b/T)^4 := by
  let S := univ.filter fun ρ : Freq N => addOrderOf ρ ≤ Q
  let r := (T:ℝ)^b/T
  have hS : S.card ≤ Q.factorial^4 := order_bound Q
  have hsub : (univ.filter fun ξ : Freq N => major T b Q ξ) ⊆ S.biUnion (fun ρ => ball ρ r) := by
    intro ξ hξ
    obtain ⟨ρ,hq,hr⟩ := (mem_filter.mp hξ).2
    exact mem_biUnion.mpr ⟨ρ,mem_filter.mpr ⟨mem_univ _,hq⟩,mem_ball.mpr hr⟩
  have hcard := (card_le_card hsub).trans card_biUnion_le
  have hh : (#{ξ : Freq N | major T b Q ξ} : ℝ) ≤ ∑ ρ ∈ S, ((ball ρ r).card : ℝ) :=
    by exact_mod_cast hcard
  have hs' : (S.card:ℝ) ≤ (Q.factorial:ℝ)^4 := by exact_mod_cast hS
  have ht : (1:ℝ) ≤ T := by exact_mod_cast hT
  have hp := Real.one_le_rpow ht hb.le
  have hx : 1 ≤ (N:ℝ)*r := by
    unfold r
    rw [← mul_div_assoc,le_div_iff₀ (by linarith : (0:ℝ) < T)]
    have hn : (T:ℝ) ≤ N := by exact_mod_cast hN
    nlinarith
  have hr : 0 ≤ r := by unfold r; positivity
  calc
    _ ≤ ∑ ρ ∈ S, ((N:ℝ)*r/2 + 1)^4 :=
      hh.trans (sum_le_sum fun ρ _ => ball_card_le ρ hr)
    _ = (S.card:ℝ) * ((N:ℝ)*r/2 + 1)^4 := by rw [sum_const,nsmul_eq_mul]
    _ ≤ (Q.factorial:ℝ)^4 * (2*((N:ℝ)*r))^4 := by gcongr; linarith
    _ = _ := by unfold r; ring

theorem major_card (Q : ℕ) (b : ℝ) (hb : 0 < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℕ in atTop, ∀ (N : ℕ) [NeZero N],
      32*T < N → T.factorial ∣ N →
      (#{ξ : Freq N | major T b Q ξ} : ℝ) ≤ C * ((N:ℝ)*(T:ℝ)^b/T)^4 := by
  have hp := Nat.factorial_pos Q
  refine ⟨(Q.factorial:ℝ)^4 * 16,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1] with T hT
  intro N hn hN _
  exact major_card_bound hT hb (by omega)

end Quartic3.Sparse

end
end

section

/-! A positive box average in physical space is bounded below on its dual arc.
It moves a slowly varying weight to the physical side while preserving mass. -/
noncomputable section
open Finset Filter Real
open scoped Classical BigOperators ComplexConjugate
namespace Quartic3.Sparse
open Edge Supply Fejer

variable {T H N : ℕ} [NeZero N] {g : Grid N → ℂ} {A B : Finset Quad}
  {r : ℝ} {ξ ρ : Freq N}

def smoothed (H : ℕ) (g : Grid N → ℂ) (d : Quad) : ℂ :=
  𝔼 w ∈ box4 H, g (reduce N (d+w))

def localWave (A B : Finset Quad) (H : ℕ) (ρ : Freq N) (y : Grid N) : ℂ :=
  𝔼 x ∈ A, 𝔼 z ∈ B, ρ (reduce N (prod x z)) *
    (𝔼 w ∈ box4 H, if reduce N (prod x z+w) = y then (1:ℂ) else 0)

omit [NeZero N] in
lemma smoothed_one (H : ℕ) (hg : ∀ y, ‖g y‖ ≤ 1) (d : Quad) :
    ‖smoothed H g d‖ ≤ 1 :=
  (norm_expect_le_avg _ _).trans (expect_le (Fock.box_nonempty H) fun _ _ => hg _)

omit [NeZero N] in
lemma smoothed_lip (H : ℕ) (hg : ∀ y, ‖g y‖ ≤ 1) (d e : Quad) :
    ‖smoothed H g d - smoothed H g e‖ ≤ 16*‖d-e‖/(2*H+1) := by
  let f (x : Quad) := g (reduce N (e+x))
  have hs := Fock.sum_shift (box4 H) (d-e) (g:=f) (fun x => hg _)
  have he (x : Quad) : f (x+(d-e)) = g (reduce N (d+x)) := by
    unfold f
    rw [show e+(x+(d-e)) = d+x by abel]
  simp_rw [he] at hs
  rw [smoothed,smoothed,expect_eq_sum_div_card,expect_eq_sum_div_card,
    ← sub_div,norm_div,Complex.norm_natCast,Fock.box_card_nat]
  apply (div_le_div_of_nonneg_right hs (by positivity)).trans
  calc
    _ ≤ (16*‖d-e‖*(2*H+1)^3)/(2*H+1)^4 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith only [Fock.overlap_le H (d:=d-e) le_rfl]
    _ = _ := by field_simp

lemma localWave_pair (A B : Finset Quad) (H : ℕ) (ρ : Freq N) (g : Grid N → ℂ) :
    (∑ y, localWave A B H ρ y * g y) = weighted A B ρ (smoothed H g) := by
  simp only [localWave,weighted,expect_mul]
  rw [← expect_sum_comm]
  refine expect_congr rfl fun x _ => ?_
  rw [← expect_sum_comm]
  refine expect_congr rfl fun z _ => ?_
  simp only [mul_assoc,expect_mul,← mul_sum,← expect_sum_comm]
  simp [ite_mul,smoothed]

lemma localWave_fourier (A B : Finset Quad) (H : ℕ) (ρ ξ : Freq N) :
    Fejer.wave (localWave A B H ρ) ξ =
    signal A B (ρ+ξ) * (𝔼 w ∈ box4 H, ξ (reduce N w)) := by
  rw [Fejer.wave,localWave_pair]
  simp only [weighted,smoothed,map_add,AddChar.map_add_eq_mul,signal,
    ← mul_expect,expect_mul,AddChar.add_apply,mul_assoc]

lemma smooth_lower (h : near ξ 0 r) (hr : 0 ≤ r) (hh : 4*H*r ≤ 1/2) :
    1/2 ≤ ‖𝔼 w ∈ box4 H, ξ (reduce N w)‖ := by
  have hs : ‖(𝔼 w ∈ box4 H, ξ (reduce N w)) - 1‖ ≤ 1/2 := by
    rw [← expect_const (Fock.box_nonempty H) (1:ℂ),← expect_sub_distrib]
    apply (norm_expect_le_avg _ _).trans
    refine expect_le (Fock.box_nonempty H) fun w hw => ?_
    have hw' := near_eval hr h w
    rw [AddChar.zero_apply] at hw'
    exact hw'.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (box_mem.mp hw) (by norm_num : (0:ℝ) ≤ 4)) hr).trans hh)
  have hl := norm_sub_norm_le (1:ℂ) (𝔼 w ∈ box4 H, ξ (reduce N w))
  rw [show ‖(1:ℂ)‖ = 1 by simp,norm_sub_rev] at hl
  linarith

lemma arc_energy (T : ℕ) (A B : Finset Quad) (ρ : Freq N) (hr : 0 ≤ r)
    (hh : 4*H*r ≤ 1/2) :
    energy T (ball ρ r) (signal A B) ≤ 4*(T:ℝ)^4*∑ y, ‖localWave A B H ρ y‖^2 := by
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

end Quartic3.Sparse

end
end

section

/-! Twisted mass on a physical box, estimated in duality against a bounded test.
We retain a power of the additive order using small cells before smoothing. -/

noncomputable section
open Finset Filter Real
open scoped Classical BigOperators
namespace Quartic3.Sparse
open Edge Supply

variable {t a b C J K : ℝ} {T H N q : ℕ} [NeZero N]
  {A B : Finset Quad} {g : Grid N → ℂ} {ρ : Freq N}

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
    {c d x y : Quad} (hc : c ∈ anchors C a)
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

def localPrice (C J K : ℝ) := (overhead C J)^2 * (1+16*K*(2*C+1))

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
    (R:=16*K*(2*C+1)*(q:ℝ)^(-0.25:ℝ)) (by positivity) (smoothed_one H hg) ?_) ?_
  case refine_2 => exact le_of_eq (by unfold localPrice; ring)
  intro c hc d _ x hx y hy
  refine (smoothed_lip _ hg _ _).trans ?_
  rw [div_le_iff₀ (by positivity)]
  refine le_trans (mul_le_mul_of_nonneg_left (mesh_product hk hT he ha hb hc hx hy)
    (by norm_num : (0:ℝ) ≤ 16)) ?_
  have hs := order_vs_scale hT hh hp hq
  convert mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 16*K*(2*C+1)) using 1 <;> ring

end Quartic3.Sparse

end
end

section

/-! Pointwise control after smoothing. Inverting multiplication by the first
factor confines the second to a short box where the sieve is uniform. -/
noncomputable section
open Finset Filter Real
open scoped Classical BigOperators
namespace Quartic3.Sparse
open Edge Supply Fejer

variable {t a b C J K : ℝ} {T H N q : ℕ} [NeZero N]
  {A B : Finset Quad} {x : Quad} {ρ : Freq N}

def hits (B : Finset Quad) (x : Quad) (H : ℕ) (y : Grid N) :=
  B.filter fun z => ∃ w ∈ box4 H, reduce N (prod x z+w) = y

lemma local_hits (hn : 2*(H:ℝ) < N) (B : Finset Quad) (ρ : Freq N) (x : Quad)
    (y : Grid N) :
    ‖𝔼 z ∈ B, ρ (reduce N (prod x z)) *
      (𝔼 w ∈ box4 H, if reduce N (prod x z+w) = y then (1:ℂ) else 0)‖ ≤
      ((hits B x H y).card:ℝ) / (box4 H).card / B.card := by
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
    (hx : x∈A) (hl : ∀ i, a ≤ ‖arch t i x‖) (hh : (H:ℝ) ≤ T)
    (hn : 2*((K*C*C+1)*T) < N)
    (h₁ : (T:ℝ)^(0.3:ℝ) ≤ 2*K*H/a) (h₂ : 2*K*H/a ≤ T) (y : Grid N) :
    Cluster T (2*K*H/a) (hits B x H y) := by
  have hp := ha.pos hT.le
  have hq := hb.pos hT.le
  have hk' : 0 < K := lt_of_lt_of_le zero_lt_one hk.large
  have hw (z : Quad) (hz : z ∈ B) (w : Quad) (hw : w ∈ box4 H) :
      prod x z+w ∈ box4 ((K*C*C+1)*T) := by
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

def supPrice (C J K : ℝ) := J*(2*K)^4*C

lemma Sample.hit_price (hT : 1 < (T:ℝ)) (_hC : 0 < C) (hJ : 0 < J) (hk : 0 < K)
    (he : a*b=T) (ha : Sample T C a A) (hb : Sample T C b B) (H : ℕ) :
    countPrice J T (2*K*H/a) / (box4 H).card / B.card ≤ supPrice C J K / (T:ℝ)^4 := by
  have hp := ha.pos hT.le
  have hq := hb.pos hT.le
  have hl := log_pos hT
  have hb' := hb.card_pos hT.le
  have hw : 0 < ((box4 H).card:ℝ) := by rw [Fock.box_card_nat]; positivity
  have ht : 0 < (T:ℝ) := by linarith
  rw [div_le_div_iff₀ hb' (by positivity),div_mul_eq_mul_div,div_le_iff₀ hw,
    countPrice,div_mul_eq_mul_div,div_le_iff₀ hl]
  calc
    _ = J*(2*K)^4*(H:ℝ)^4*b^4 := by rw [← he]; field_simp
    _ ≤ J*(2*K)^4*(box4 H).card*(C*log T*B.card) := by
      have := hb.dense
      have := box_lower (Nat.cast_nonneg H)
      gcongr
    _ = _ := by unfold supPrice; ring

lemma Coarse.local_sup (h : Coarse J T) (hk : Geometry t K) (hT : 1 < (T:ℝ))
    (hC : 0 < C) (hJ : 0 < J) (he : a*b=T) (ha : Sample T C a A) (hb : Sample T C b B)
    (hl : ∀ x∈A, ∀ i, a ≤ ‖arch t i x‖) (hh : (H:ℝ) ≤ T)
    (hn : 2*((K*C*C+1)*T) < N) (h₁ : (T:ℝ)^(0.3:ℝ) ≤ 2*K*H/a) (h₂ : 2*K*H/a ≤ T)
    (ρ : Freq N) (y : Grid N) : ‖localWave A B H ρ y‖ ≤ supPrice C J K / (T:ℝ)^4 := by
  have hk' : 0 < K := lt_of_lt_of_le zero_lt_one hk.large
  have hn' : 2*(H:ℝ) < N := by linarith [show 0 ≤ K*C*C*T by positivity]
  have hA : A.Nonempty := card_pos.mp (by exact_mod_cast ha.card_pos hT.le)
  unfold localWave
  refine (norm_expect_le_avg _ _).trans (expect_le hA fun x hx =>
    (local_hits hn' B ρ x y).trans ?_)
  apply le_trans _ (Sample.hit_price hT hC hJ hk' he ha hb H)
  have hh' := hits_cluster hk hT hC he ha hb hx (hl x hx) hh hn h₁ h₂ y
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (h.count hT hh') (by positivity))
    (by positivity)

end Quartic3.Sparse

end
end

section

/-! Uniform order saving on each rational arc. All losses are absolute once
the sample density, the field, and the sieve constant have been fixed. -/
noncomputable section
open Finset Filter Real
open scoped Classical BigOperators
namespace Quartic3.Sparse
open Edge Supply Fejer

variable {t a b s C J K : ℝ} {T H N q : ℕ} [NeZero N]
  {A B : Finset Quad} {ρ : Freq N}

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
      (T:ℝ)^(0.99:ℝ) ≤ H ∧ (H:ℝ) ≤ T ∧ 4*H*((T:ℝ)^s/T) ≤ 1/2 ∧
      ∀ a : ℝ, 1 ≤ a → a ≤ (T:ℝ)^(0.435:ℝ) →
        (T:ℝ)^(0.3:ℝ) ≤ 2*K*H/a ∧ 2*K*H/a ≤ T := by
  filter_upwards [eventually_gt_atTop 1,later_power (4*K) (by norm_num : (0.99:ℝ) < 1),
    later_power 16 (show 0.99+s < 1 by linarith)] with T ht hu hv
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
    (hh : (T:ℝ)^(0.99:ℝ) ≤ H) (hh' : (H:ℝ) ≤ T) (h₀ : 4*H*((T:ℝ)^s/T) ≤ 1/2)
    (hwin : ∀ a : ℝ, 1 ≤ a → a ≤ (T:ℝ)^(0.435:ℝ) →
      (T:ℝ)^(0.3:ℝ) ≤ 2*K*H/a ∧ 2*K*H/a ≤ T)
    (hq : (addOrderOf ρ:ℝ) ≤ (T:ℝ)^s) :
    energy T (ball ρ ((T:ℝ)^s/T)) (signal A B) ≤ arcPrice C J K * (addOrderOf ρ:ℝ)^(-0.25:ℝ) := by
  obtain ⟨a,b,he,ha',_,ha,hb,hl⟩ := hab.unpack hT.le
  obtain ⟨h₁,h₂⟩ := hwin a (ha.one_le hT.le) ha'
  have ht : 0 < (T:ℝ) := by linarith
  have hk' : 0 < K := zero_lt_one.trans_le hk.large
  have hq' := hq.trans (rpow_le_rpow_of_exponent_le hT.le (show s ≤ 0.01 by linarith))
  have hm : 0 < supPrice C J K / (T:ℝ)^4 := by unfold supPrice; positivity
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

end Quartic3.Sparse

end
end

section

/-! Moving a rational frequency by a unit preserves its order. A continuous
detector is stable on a ball of radius c/Y at secondary scale Y. -/
noncomputable section
open Finset Filter Real
open scoped Classical BigOperators Topology
namespace Quartic3.Sparse
open Edge Fejer Rank

variable {t η ε d : ℝ} {N : ℕ} [NeZero N] {ξ ρ : Freq N}

def pushUnit (u : Expo) (ξ : Freq N) : Freq N :=
  ξ.compAddMonoidHom (Residue.unitAction N (unitVec_norm u)).toAddMonoidHom

lemma pushUnit_eval (u : Expo) (ξ : Freq N) (x : Quad) :
    pushUnit u ξ (reduce N x) = ξ (reduce N (act u x)) := by
  change ξ (Residue.unitAction N (unitVec_norm u) (reduce N x)) = _
  rw [Residue.unitAction_reduce,act_apply]

lemma pushUnit_inj (u : Expo) : Function.Injective (pushUnit (N:=N) u) := by
  intro ξ ρ he
  ext x
  obtain ⟨y,rfl⟩ := (Residue.unitAction N (unitVec_norm u)).surjective x
  exact DFunLike.congr_fun he y

lemma pushUnit_order (u : Expo) (ξ : Freq N) :
    addOrderOf (pushUnit u ξ) ≤ addOrderOf ξ := by
  refine Nat.le_of_dvd (addOrderOf_pos _) ((annihilates_iff _ _).mpr fun y => ?_)
  change ξ ((Residue.unitAction N (unitVec_norm u)) (addOrderOf ξ • y)) = _
  rw [map_nsmul]
  exact (annihilates_iff ξ _).mp dvd_rfl _

def readout (r : Root t) (D : Torus → ℝ) (ξ : Freq N) (u : Expo) : ℝ :=
  D (r.frame.model.op u (freqLift ξ))

lemma readout_mul (r : Root t) (D : Torus → ℝ) (ξ : Freq N) (u v : Expo) :
    readout r D (pushUnit u ξ) v = readout r D ξ (u*v) := by
  unfold readout
  congr 1
  funext i
  apply (AddCircle.homeomorphCircle (show (1:ℝ) ≠ 0 by norm_num)).injective
  apply Subtype.ext
  rw [AddCircle.homeomorphCircle_apply,AddCircle.homeomorphCircle_apply]
  have h (x : Torus) : (AddCircle.toCircle (x i) : ℂ) = chi x (axisVec i) := by
    rw [chi_apply,pairing_axis]
  rw [h,h,r.chi_act,r.chi_act,chi_freqLift,chi_freqLift,pushUnit_eval,act_mul]

def rating (r : Root t) (η : ℝ) (Y : ℕ) (D : Torus → ℝ) (ξ : Freq N) : ℝ :=
  𝔼 v ∈ pool t η Y, readout r D ξ v

lemma detector_continuous {D : Torus → ℝ} (hD : Continuous D) (he : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ x y : Torus,
      (∀ i, ‖chi x (axisVec i) - chi y (axisVec i)‖ ≤ c) → |D x-D y| ≤ ε := by
  let e := AddCircle.homeomorphCircle (show (1:ℝ) ≠ 0 by norm_num)
  let f : (Coord → Circle) → ℝ := fun x => D (fun i => e.symm (x i))
  have hf : Continuous f := hD.comp (continuous_pi fun i => e.symm.continuous.comp (continuous_apply i))
  obtain ⟨c,hc,hh⟩ := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous hf)
    ε he
  refine ⟨c/2,half_pos hc,fun x y hxy => ?_⟩
  have hx : dist (fun i => e (x i)) (fun i => e (y i)) < c := by
    apply (dist_pi_lt_iff hc).mpr
    intro i
    have hi := hxy i
    simp only [chi_apply,pairing_axis] at hi
    change dist (e (x i)) (e (y i)) < c
    unfold e
    rw [AddCircle.homeomorphCircle_apply,AddCircle.homeomorphCircle_apply]
    change dist (AddCircle.toCircle (x i) : ℂ) (AddCircle.toCircle (y i) : ℂ) < c
    rw [dist_eq_norm]
    linarith
  have h := hh hx
  simpa only [f,Homeomorph.symm_apply_apply,Real.dist_eq] using h.le

lemma pool_action (r : Root t) (hη : regular η) :
    ∀ᶠ Y : ℕ in atTop, ∀ u ∈ pool t η Y, ∀ i, ‖act u (axisVec i)‖ ≤ Y := by
  have h := eventually_all.mpr (fun i => r.pool_short hη (axisVec i))
  filter_upwards [h,eventually_ge_atTop 2] with Y hh hy u hu i
  apply (hh i u hu).trans
  have hy' : 1 ≤ (Y:ℝ) := by exact_mod_cast (show 1 ≤ Y by omega)
  exact (rpow_le_rpow_of_exponent_le hy' (show 1-2*η ≤ 1 by linarith [hη.1])).trans_eq
    (rpow_one _)

lemma pushUnit_near {u : Expo} {Y : ℕ} (hd : 0 ≤ d)
    (hu : ∀ i, ‖act u (axisVec i)‖ ≤ Y) (h : near ξ ρ d) :
    near (pushUnit u ξ) (pushUnit u ρ) (4*Y*d) := by
  intro i
  rw [pushUnit_eval,pushUnit_eval]
  exact (near_eval hd h _).trans (by have := hu i; gcongr)

lemma rating_stable (r : Root t) (hη : regular η) {D : Torus → ℝ} (hD : Continuous D)
    (he : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ᶠ Y : ℕ in atTop,
      ∀ (N : ℕ) [NeZero N] (ξ ρ : Freq N), near ξ ρ (c/Y) →
        |rating r η Y D ξ - rating r η Y D ρ| ≤ ε := by
  obtain ⟨c,hc,hh⟩ := detector_continuous hD he
  refine ⟨min (c/4) 1,by positivity,min_le_right _ _,?_⟩
  filter_upwards [pool_action r hη,eventually_ge_atTop 2] with Y hs hY N hn ξ ρ h
  have hy : 0 < (Y:ℝ) := by exact_mod_cast (show 0 < Y by omega)
  have hp := card_pos.mp (r.pool_pos hη hY)
  rw [rating,rating,← expect_sub_distrib]
  refine (abs_expect_le _ _).trans (expect_le hp fun v hv => ?_)
  refine hh _ _ (fun i => ?_)
  rw [r.chi_act,r.chi_act,chi_freqLift,chi_freqLift]
  refine (near_eval (by positivity) h _).trans ?_
  rw [← mul_div_assoc,div_le_iff₀ hy]
  calc
    _ ≤ 4*Y*(c/4) := by have := hs v hv i; gcongr; exact min_le_left _ _
    _ = _ := by ring

end Quartic3.Sparse

end
end
