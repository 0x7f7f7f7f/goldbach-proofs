import Conjectures.SunTwentyFour.TargetExceptionalSetHalf.Base

-- Adapted from allezgavin’s Sun24ExceptionalSet11Part16 Counting,
-- using its charts, dyadic splitting and scale selection.
open Finset S24
open scoped Classical
namespace HalfSun
open Filter
def Thin : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧ ∀ L : ℕ, 1 ≤ L → 6*577 ∣ L →
    ∀ᶠ P : ℕ in atTop, ∀ x y r : ℕ, 1 ≤ r → r ≤ 4 →
      ((leaf P L (1/((P:ℝ)^η)^2) (x,y,r)).card : ℝ) ≤ (P:ℝ)^(2+δ)

private lemma chart_cover {S : Finset ℕ} (hs : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    {L P : ℕ} (hdef : L = 16 * ∏ p ∈ S, p) (hp : 1 ≤ P)
    {u V₀ : ℝ} (hM : ∀ n, slab P n → lowerAt P n L u)
    (hD : ∀ x y r : ℕ, 1 ≤ r → r ≤ 4 → ((leaf P L u (x,y,r)).card:ℝ) ≤ V₀) :
    ((badBand P).card:ℝ) ≤ (choices L).card * V₀ := by
  have hi : badBand P ⊆ (choices L).biUnion (leaf P L u) := by
    intro n hn
    obtain ⟨hf,hd,he⟩ := bad_info hn
    have h := charts S hs P n u hp hf hd he
    rw [← hdef] at h
    obtain ⟨x,y,r,hx,hy,hr,hr',hb⟩ := h (hM n hf)
    exact mem_biUnion.mpr ⟨(x,y,r),mem_product.mpr ⟨mem_range.mpr hx,mem_product.mpr
      ⟨mem_range.mpr hy,mem_Icc.mpr ⟨hr,hr'⟩⟩⟩,mem_filter.mpr ⟨hn,hb⟩⟩
  refine (Nat.cast_le.mpr ((card_le_card hi).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro t ht
  obtain ⟨hr,hr'⟩ := mem_Icc.mp (mem_product.mp (mem_product.mp ht).2).2
  exact hD t.1 t.2.1 t.2.2 hr hr'

private lemma thin_bands (h : Thin) (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ P : ℕ in atTop,
      ((badBand P).card:ℝ) ≤ K * (P:ℝ)^(2+δ) := by
  obtain ⟨η,hη,ht⟩ := h δ hδ
  obtain ⟨S,c,P₀,hs,h3,h577,hc,hM⟩ := main_term η hη
  let L := 16 * ∏ p ∈ S, p
  obtain ⟨hL,hd⟩ := L_condition hs h3 h577
  have hn : (choices L).Nonempty :=
    ⟨(0,0,1),mem_product.mpr ⟨mem_range.mpr hL,mem_product.mpr
      ⟨mem_range.mpr hL,mem_Icc.mpr (by decide)⟩⟩⟩
  refine ⟨(choices L).card,by exact_mod_cast card_pos.mpr hn,?_⟩
  have htend : Tendsto (fun P : ℕ => (P:ℝ)^η) atTop atTop :=
    (tendsto_rpow_atTop hη).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht L hL hd, eventually_ge_atTop P₀, eventually_ge_atTop 1,
    htend.eventually (eventually_ge_atTop (1/c))] with P hD hp₀ hp hu
  have hp' : 0 < (P:ℝ)^η := by positivity
  have hmain : 1/((P:ℝ)^η)^2 ≤ c/(P:ℝ)^η := by
    have hlow := (div_le_iff₀ hc).mp hu
    rw [sq,← div_div]
    exact div_le_div_of_nonneg_right ((div_le_iff₀ hp').mpr (by rwa [mul_comm])) hp'.le
  refine chart_cover hs rfl hp ?_ hD
  intro n hn D hd'
  exact hmain.trans (hM P n D hp₀ hp
    ((Nat.mul_le_mul_right _ (by decide : 64 ≤ 128)).trans hn.1) hn.2 hd')

private lemma shell_budget {X P : ℕ} (hx : 512*P^4 ≤ X) {ε : ℝ} (hε : 0 < ε) :
    (P:ℝ)^(2+4*ε) ≤ (X:ℝ)^((1:ℝ)/2+ε) := by
  have he : (2+4*ε) = (↑(4:ℕ):ℝ) * ((1:ℝ)/2+ε) := by
    push_cast
    ring
  rw [he,Real.rpow_natCast_mul (by positivity)]
  exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast (by omega : P^4 ≤ X))
    (by positivity)

private lemma shell_power {ε : ℝ} (hε : 0 < ε) (X : ℕ) :
    2 * (((X/4:ℕ):ℝ)^((1:ℝ)/2+ε)) ≤ (X:ℝ)^((1:ℝ)/2+ε) ∧
    4 * (((X/16:ℕ):ℝ)^((1:ℝ)/2+ε)) ≤ (X:ℝ)^((1:ℝ)/2+ε) := by
  have hl : 1 / 2 ≤ ((1:ℝ)/2+ε) := by linarith
  have hs (j : ℕ) (hj : 1 ≤ j) :
      (j:ℝ) * (((X/j^2:ℕ):ℝ)^((1:ℝ)/2+ε)) ≤ (X:ℝ)^((1:ℝ)/2+ε) := by
    have hi : (1:ℝ) ≤ j := by exact_mod_cast hj
    have ht : (j:ℝ) ≤ ((j:ℝ)^2)^((1:ℝ)/2+ε) := by
      rw [← Real.rpow_natCast_mul (by positivity)]
      simpa using Real.rpow_le_rpow_of_exponent_le hi
        (show (1:ℝ) ≤ (↑(2:ℕ):ℝ) * ((1:ℝ)/2+ε) by push_cast; linarith)
    refine (mul_le_mul_of_nonneg_right ht (by positivity)).trans ?_
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.mul_div_le X (j^2))
      (by linarith)
  constructor
  · simpa using hs 2 (by decide)
  simpa using hs 4 (by decide)

private lemma shell_assemble {ε K : ℝ} (hε : 0 < ε) (hK : 0 < K)
    (p : ℕ) (hp : 6 ≤ p)
    (hh : ∀ P : ℕ, p ≤ P → ((badBand P).card:ℝ) ≤ K * (P:ℝ)^(2+4*ε))
    {C : ℝ} (h1 : 4*K ≤ C) (h2 : ((512*p^4:ℕ):ℝ) ≤ C) (X : ℕ) :
    ((fail X).card:ℝ) ≤ C * (X:ℝ)^((1:ℝ)/2+ε) := by
  have hC : 0 ≤ C := by linarith
  induction X using Nat.strong_induction_on with
  | ind X ih =>
    by_cases hz : X = 0
    · rw [show (fail X).card = 0 by have := fail_small X; omega,Nat.cast_zero]
      positivity
    have hX : 1 ≤ X := Nat.one_le_iff_ne_zero.mpr hz
    by_cases hx : 512 * p^4 ≤ X
    · obtain ⟨P,hp',hlo,hhi⟩ := chooseScale hp hx
      have he := (hh P hp').trans (mul_le_mul_of_nonneg_left (shell_budget hlo hε) hK.le)
      have h4 := ih (X/4) (by omega)
      have h16 := ih (X/16) (by omega)
      have hh4 := mul_le_mul_of_nonneg_left (shell_power hε X).1 hC
      have hh16 := mul_le_mul_of_nonneg_left (shell_power hε X).2 hC
      have hhC := mul_le_mul_of_nonneg_right h1
        (show (0:ℝ) ≤ (X:ℝ)^((1:ℝ)/2+ε) by positivity)
      have hb := Nat.cast_le (α:=ℝ) |>.mpr (fail_split hlo hhi)
      push_cast at hb
      linarith only [h4,h16,hh4,hh16,hhC,he,hb]
    refine (Nat.cast_le.mpr ((fail_small X).trans (le_of_not_ge hx))).trans (h2.trans ?_)
    exact le_mul_of_one_le_right hC
      (Real.one_le_rpow (by exact_mod_cast hX) (by positivity))

theorem global_bound (h : Thin) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      ((S24.fail X).card:ℝ) ≤ C * (X:ℝ)^((1:ℝ)/2+ε) := by
  intro ε hε
  obtain ⟨K,hK,hb⟩ := thin_bands h (4*ε) (by positivity)
  obtain ⟨p,hh⟩ := eventually_atTop.mp hb
  let M := max 6 p
  let C : ℝ := max (4*K) ((512*M^4:ℕ):ℝ)
  refine ⟨C,lt_of_lt_of_le (by positivity : (0:ℝ) < 4*K) (le_max_left ..), fun X _ => ?_⟩
  exact shell_assemble hε hK M (le_max_left ..)
    (fun P hp => hh P (le_trans (le_max_right ..) hp)) (le_max_left ..) (le_max_right ..) X

end HalfSun
