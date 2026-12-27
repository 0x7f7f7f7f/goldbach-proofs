import Conjectures.Goldbach.AntoQuarticPureThreeAllspaceEvenSumConjecture.LiftClasses
import Conjectures.Goldbach.AntoQuarticPureThreeAllspaceEvenSumConjecture.LogCaps

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from dhw1225, AntoCubicCosTwoPiNineAllspaceUniversalConjecture.LocalProfile, revision 2e79e8c715 (Apache-2.0).

section

/-! Assign the exact output masses to integer points, directly on the finite grid. -/

noncomputable section
namespace Quartic3.LogGrid
open Semi Finset Edge
open scoped Classical BigOperators

variable {N T : ℕ} {U : Finset Quad} {ι : Type*} [Fintype ι]
    {W : ι → Finset Quad} {a : ι → ℝ}

def spot (N : ℕ) (U : Finset Quad) (y : Grid N) : ℂ :=
  if y ∈ U.image (reduce N) then (U.card : ℂ)⁻¹ else 0

def scatter (N : ℕ) (a : ι → ℝ) (W : ι → Finset Quad) :=
  blend univ a (fun i => spot N (W i))

lemma spot_loc {y : Grid N} (h : spot N U y ≠ 0) :
    ∃ x ∈ U, reduce N x = y := by
  apply mem_image.mp
  by_contra hn
  exact h (ite_eq_right hn)

lemma spot_inj (hN : 32*T < N) (hU : ∀ x ∈ U, ‖x‖ ≤ (T:ℝ)) :
    Set.InjOn (reduce N) ↑U :=
  fun x hx y hy e => grid_equal hN
    (by linarith only [hU x hx,Nat.cast_nonneg (α:=ℝ) T]) (hU y hy) e

variable [NeZero N]

lemma spot_test (hN : 32*T < N) (hU : ∀ x ∈ U, ‖x‖ ≤ (T:ℝ)) (f : Grid N → ℂ) :
    (∑ y, spot N U y * f y) = 𝔼 x ∈ U, f (reduce N x) := by
  simp only [spot,ite_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter,
    sum_image (spot_inj hN hU),← mul_sum,expect_eq_sum_div_card,div_eq_inv_mul]

lemma spot_mass (hN : 32*T < N) (hU : ∀ x ∈ U, ‖x‖ ≤ (T:ℝ)) (he : U.Nonempty) :
    ∑ y, spot N U y = 1 := by
  simpa only [mul_one,expect_const he] using spot_test hN hU (fun _ => 1)

lemma spot_energy (hN : 32*T < N) (hU : ∀ x ∈ U, ‖x‖ ≤ (T:ℝ)) (he : U.Nonempty) :
    ∑ y, ‖spot N U y‖^2 = (U.card : ℝ)⁻¹ := by
  have hc : (U.card:ℝ) ≠ 0 := by exact_mod_cast he.card_pos.ne'
  simp only [spot,apply_ite norm,norm_zero,norm_inv,Complex.norm_natCast,ite_pow,
    zero_pow (by decide : (2:ℕ) ≠ 0),← sum_filter,filter_mem_eq_inter,univ_inter,
    sum_const,card_image_of_injOn (spot_inj hN hU),nsmul_eq_mul]
  field_simp

structure ScatterReady (T : ℕ) (W : ι → Finset Quad) (c : ℝ) : Prop where
  size : ∀ i, ∀ x ∈ W i, ‖x‖ ≤ (T:ℝ)
  separate : ∀ i j, ∀ x ∈ W i, x ∈ W j → i = j
  count : ∀ i, c ≤ (W i).card
  positive : 0 < c

variable {c : ℝ}

omit [Fintype ι] in
lemma ScatterReady.pos (h : ScatterReady T W c) (i) : (W i).Nonempty :=
  card_pos.mp (by exact_mod_cast h.positive.trans_le (h.count i))

omit [Fintype ι] [NeZero N] in
lemma ScatterReady.spots (h : ScatterReady T W c) (hN : 32*T < N)
    (i j : ι) (y : Grid N) (hi : spot N (W i) y ≠ 0) (hj : spot N (W j) y ≠ 0) :
    i = j := by
  obtain ⟨x,hx,he⟩ := spot_loc hi
  obtain ⟨z,hz,hf⟩ := spot_loc hj
  have heq := grid_equal hN
    (by linarith only [h.size i x hx,Nat.cast_nonneg (α:=ℝ) T] : ‖x‖ ≤ 2*(T:ℝ))
    (h.size j z hz) (he.trans hf.symm)
  exact h.separate i j x hx (heq.symm ▸ hz)

lemma ScatterReady.mass (h : ScatterReady T W c) (hN : 32*T < N) (ha : ∑ i, a i = 1) :
    ∑ y, scatter N a W y = 1 :=
  blend_mass ha (fun i _ => spot_mass hN (h.size i) (h.pos i))

lemma ScatterReady.energy (h : ScatterReady T W c) (hN : 32*T < N) (a : ι → ℝ) :
    ∑ y, ‖scatter N a W y‖^2 ≤ (∑ i, a i^2) / c := by
  rw [scatter,blend_disjoint a (fun i _ j _ => h.spots hN i j),sum_div]
  refine sum_le_sum fun i _ => ?_
  rw [spot_energy hN (h.size i) (h.pos i),← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (sq_nonneg _) h.positive (h.count i)

lemma ScatterReady.wave (h : ScatterReady T W c) (hN : 32*T < N)
    (a : ι → ℝ) (ξ : Freq N) :
    Fejer.wave (scatter N a W) ξ =
      ∑ i, (a i:ℂ) * (𝔼 u ∈ W i, ξ (reduce N u)) := by
  rw [scatter,blend_wave]
  exact sum_congr rfl fun i _ => congrArg ((a i:ℂ)*·) (spot_test hN (h.size i) ξ)

end Quartic3.LogGrid

end
end

section

/-! Large prime norms and the distribution of the finitely many unit classes. -/

noncomputable section
namespace Quartic3.LogGrid
open Semi Finset Real Filter Supply
open scoped Classical BigOperators Topology

variable {t A : ℝ} {W : Set Space} {D M : Level} {x : Residue.Ring M}

variable [Fintype (Residue.Ring D)]

lemma Regular.lift_parts (hW : Regular W) (ht : t^4 = 3) (hd : 0 < D)
    (h : D ≤ M) (x : Residue.Ring M) :
    ∀ᶠ A : ℝ in atTop, Parts (lifts h x) (fun a => primes t W A D a) (primes t W A M x) := by
  filter_upwards [hW.large ht,eventually_ge_atTop (1:ℝ),eventually_ge_atTop (idx D:ℝ)]
    with A hb hA ha
  have hp := zero_lt_one.trans_le hA
  constructor
  · intro a
    rw [mem_primes ht hW.bounded hp]
    constructor
    · rintro ⟨he,hg,hx⟩
      have hn : idx D < nval a := by
        exact_mod_cast ha.trans_lt ((le_self_pow₀ hA (by decide : (2:ℕ) ≠ 0)).trans_lt
          (hb _ he))
      have hu := isUnit_residue ((Nat.Prime.coprime_iff_not_dvd hg).mpr
        (fun hi => hn.not_ge (Nat.le_of_dvd (idx_pos hd) hi)))
      exact ⟨Residue.res D a,mem_lifts.mpr ⟨(down_res h a).trans hx,hu⟩,
        (mem_primes ht hW.bounded hp).mpr ⟨he,hg,rfl⟩⟩
    rintro ⟨w,hw,ha⟩
    obtain ⟨he,hg,hx⟩ := (mem_primes ht hW.bounded hp).mp ha
    exact ⟨he,hg,by rw [← down_res h,hx,(mem_lifts.mp hw).1]⟩
  intro a _ b _ y hy hz
  exact ((mem_primes ht hW.bounded hp).mp hy).2.2.symm.trans
    ((mem_primes ht hW.bounded hp).mp hz).2.2

lemma weight_at_lift (hd : 0 < D) (h : D ≤ M) (hx : IsUnit x) :
    weightConstant D * (lifts h x).card = weightConstant M := by
  have he : (phiK D:ℝ) = (lifts h x).card * (phiK M:ℝ) := by
    exact_mod_cast (lifts_card hd h hx).symm
  have hh : ((lifts h x).card:ℝ) ≠ 0 := by exact_mod_cast (lifts_nonempty hd h hx).card_pos.ne'
  rw [weightConstant,he,weightConstant,div_mul_eq_div_div,div_right_comm,
    div_mul_cancel₀ _ hh]

lemma Regular.lift_mass (hW : Regular W) (ht : t^4 = 3) (hp : 0 < vol W)
    (hd : 0 < D) (h : D ≤ M) (hx : IsUnit x)
    {y : Residue.Ring M} (hy : IsUnit y) :
    ∀ᶠ A : ℝ in atTop, ∀ a ∈ lifts h x,
      weight (primes t W A M x) (primes t W A D a) * (lifts h y).card ∈
        Set.Icc (0.99999:ℝ) 1.00001 := by
  apply (eventually_all_finset _).mpr
  intro a ha
  have hm := hd.trans_le h
  have hu := (weight_limit ht hW hW hd (mem_lifts.mp ha).2 hm hx hp).mul_const
    ((lifts h y).card:ℝ)
  rw [div_mul_eq_mul_div,mul_right_comm (weightConstant D),weight_at_lift hd h hy,
    div_self (mul_pos (weightConstant_pos hm) hp).ne'] at hu
  exact hu.eventually (Icc_mem_nhds (by norm_num) (by norm_num))

end Quartic3.LogGrid

end
end

