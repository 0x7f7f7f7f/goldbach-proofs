import Conjectures.TriangleLogSaving.Zj04.Base
import Conjectures.Goldbach.RoughLeastPrimeLayerDistributionWithWindows.Pnt

noncomputable section
open Finset Filter
namespace ZReg

-- Lay.uniform_pi from allezgavin's rough layer estimate gives a common error at both ends.
private theorem band {K : ℕ} (hK : 2 ≤ K) (p : Fin (K+1)) (hp : p ∈ top K) :
    1 / 2 < (p.val:ℝ)/K ∧ (p.val:ℝ)/K ≤ 1 := by
  have k : 0 < (K:ℝ) := by positivity
  constructor
  · rw [lt_div_iff₀ k]
    have h : (K:ℝ) < 2*p.val := by exact_mod_cast (mem_filter.mp hp).2.2
    linarith
  · rw [div_le_iff₀ k, one_mul]
    exact_mod_cast Nat.le_of_lt_succ p.isLt

theorem loc {K : ℕ} (hK : 2 ≤ K) (p : Fin (K+1)) (hp : p ∈ top K) :
    x p ∈ box := by
  obtain ⟨hl,hu⟩ := band hK p hp
  refine ⟨?_,Real.log_nonpos (by linarith) hu⟩
  unfold x
  rw [← Real.exp_le_exp, Real.exp_log (by linarith : 0 < (p.val:ℝ)/K), Real.exp_neg]
  exact (inv_le_of_inv_le₀ (by positivity : (0:ℝ)<1/2) (by linarith [Real.add_one_le_exp (1:ℝ)])).trans hl.le

private theorem count (K : ℕ) (s : Finset (Fin (K+1))) (l h : ℝ)
    (hl : 0 ≤ l) (hlh : l ≤ h)
    (hs : ∀ p ∈ s, p.val.Prime ∧ l*K < p.val ∧ (p.val:ℝ) ≤ h*K) :
    (s.card:ℝ) ≤ Lay.cnt (h*K) - Lay.cnt (l*K) := by
  have hi : s.image Fin.val ⊆ Nat.primesLE ⌊h*K⌋₊ \ Nat.primesLE ⌊l*K⌋₊ := by
    intro n hn
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hn
    obtain ⟨h1,h2,h3⟩ := hs p hp
    exact mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor h3,h1⟩,
      fun h4 => (Nat.floor_lt (by positivity)).mpr h2 |>.not_ge (Nat.le_of_mem_primesLE h4)⟩
  have sub := Nat.primesLE_mono (Nat.floor_mono (mul_le_mul_of_nonneg_right hlh
    (Nat.cast_nonneg K : (0:ℝ) ≤ K)))
  have hcard := card_le_card hi
  rw [card_image_of_injective _ Fin.val_injective, card_sdiff_of_subset sub] at hcard
  unfold Lay.cnt
  rw [← Nat.cast_sub (card_le_card sub)]
  exact_mod_cast hcard

private theorem lower (K : ℕ) :
    Lay.cnt (1*K) - Lay.cnt ((1/2)*K) ≤ ((top K).card:ℝ) := by
  have hsub : Nat.primesLE ⌊(1/2:ℝ)*K⌋₊ ⊆ Nat.primesLE K :=
    Nat.primesLE_mono (Nat.floor_le_of_le (by linarith [(Nat.cast_nonneg K : (0:ℝ) ≤ K)]))
  have hi : Nat.primesLE K \ Nat.primesLE ⌊(1/2:ℝ)*K⌋₊ ⊆ (top K).image Fin.val := by
    intro n hn
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hn
    obtain ⟨hu,hp⟩ := Nat.mem_primesLE.mp h1
    have hl : (1/2:ℝ)*K < n := by
      exact (Nat.floor_lt (by positivity)).mp (lt_of_not_ge fun hh =>
        h2 (Nat.mem_primesLE.mpr ⟨hh,hp⟩))
    have hx : (K:ℝ) < 2*n := by linarith
    exact mem_image.mpr ⟨⟨n,Nat.lt_succ_of_le hu⟩,mem_filter.mpr ⟨mem_univ _,hp,by
      change K < 2*n
      exact_mod_cast hx⟩,rfl⟩
  have hc := card_le_card hi
  rw [card_sdiff_of_subset hsub, card_image_of_injective _ Fin.val_injective] at hc
  unfold Lay.cnt
  rw [one_mul, Nat.floor_natCast, ← Nat.cast_sub (card_le_card hsub)]
  exact_mod_cast hc

private theorem log_shift {K : ℕ} (hK : 2 ≤ K) {p q : Fin (K+1)}
    (hp : p ∈ top K) (hq : q ∈ top K) (d : ℝ)
    (hd : 0 < d) (hw : x q - x p ≤ d) : (q.val:ℝ)/K ≤ (p.val:ℝ)/K + d := by
  obtain ⟨hl,hu⟩ := band hK q hq
  have eq : Real.exp (x q) = (q.val:ℝ)/K := Real.exp_log (by linarith)
  have ep : Real.exp (x p) = (p.val:ℝ)/K := Real.exp_log (by linarith [(band hK p hp).1])
  have hn : 1 - d ≤ Real.exp (x p - x q) :=
    le_trans (by linarith : 1 - d ≤ x p - x q + 1) (Real.add_one_le_exp _)
  rw [Real.exp_sub, eq, ep, le_div_iff₀ (by linarith : 0 < (q.val:ℝ)/K)] at hn
  nlinarith

def size (K : ℕ) : ℝ := (K:ℝ) / Real.log K

theorem abundance (η : ℝ) (hη : 0 < η) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ ∀ᶠ K : ℕ in atTop,
      size K / 4 ≤ (top K).card ∧
      ∀ S ⊆ top K, ∀ p ∈ S,
        ((S.filter (fun q => |x q - x p| ≤ d)).card : ℝ) ≤ η*size K := by
  let d := min (η/8) (1/16)
  have hd : 0 < d := by unfold d; positivity
  have hd' : d ≤ 1/16 := min_le_right _ _
  have hde : d ≤ η/8 := min_le_left _ _
  obtain ⟨C,hC,h⟩ := Lay.uniform_pi
  have ht : Tendsto (fun k : ℕ => Real.log (k:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨d,hd,by linarith,?_⟩
  filter_upwards [h,ht.eventually (eventually_ge_atTop (C / d)),eventually_ge_atTop 2]
    with K hK he hk
  have hKp : 1 < (K:ℝ) := by exact_mod_cast hk
  have hp : 0 < (K:ℝ) := by linarith
  have hl := Real.log_pos hKp
  have hT : 0 < size K := div_pos hp hl
  have hb (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      |Lay.cnt (t*K) - t*size K| ≤ d*size K := by
    have h0 := (hK hk K (by unfold Lay.L; linarith) hKp.le).2 t ht
    unfold size
    rw [← mul_div_assoc]
    refine h0.trans ?_
    unfold Lay.L
    rw [div_le_iff₀ hd] at he
    field_simp
    nlinarith
  constructor
  · have e := (abs_le.mp (hb 1 (by simp))).1
    have f := (abs_le.mp (hb (1/2) (by constructor <;> norm_num))).2
    nlinarith [lower K]
  intro S hS p hps
  have hpt := hS hps
  obtain ⟨hpl,hpu⟩ := band hk p hpt
  let u : ℝ := (p.val:ℝ)/K - 2*d
  let v : ℝ := min 1 ((p.val:ℝ)/K+d)
  have hu : u ∈ Set.Icc (0:ℝ) 1 := by unfold u; constructor <;> linarith
  have hv : v ∈ Set.Icc (0:ℝ) 1 := by
    unfold v
    exact ⟨le_min zero_le_one (by linarith),min_le_left _ _⟩
  have huv : u ≤ v := le_min hu.2 (by unfold u; linarith)
  refine le_trans (count K _ u v hu.1 huv ?_) ?_
  · intro q hq
    obtain ⟨hqs,hclose⟩ := mem_filter.mp hq
    have hqt := hS hqs
    have hw := log_shift hk hqt hpt d hd (by linarith [(abs_le.mp hclose).1])
    have hz := log_shift hk hpt hqt d hd (abs_le.mp hclose).2
    refine ⟨(mem_filter.mp hqt).2.1,(lt_div_iff₀ hp).mp ?_,(div_le_iff₀ hp).mp ?_⟩
    · unfold u
      linarith
    · exact le_min (band hk q hqt).2 hz
  · have hspan : v-u ≤ η - 2*d := by
      have hw : v ≤ (p.val:ℝ)/K+d := min_le_right _ _
      unfold u
      linarith
    nlinarith [(abs_le.mp (hb v hv)).2,(abs_le.mp (hb u hu)).1]
end ZReg
