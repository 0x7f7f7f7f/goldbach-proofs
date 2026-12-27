import Mathlib
import Conjectures.Goldbach.BsdClosureExportArithTests
import Conjectures.Bsd.ClosureDotPort02.AssemblyLayout
import Conjectures.Bsd.ClosureHwLayoutCanonicalRatioCharging
import Conjectures.Bsd.ClosureHwBudgetsConditionalAssembly
import Conjectures.Bsd.ClosureHwEpsCoverRatio

theorem Conjectures.Bsd.ClosureHwLegalBudgetShapeRatioCover : ((∀ {I E : Type} [Fintype I] [Fintype E] {S : Set Nat.Primes} (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → Nonempty I → ∃ δ C R P K c : ℝ, 0 < δ ∧ δ ≤ 1 / 10 ∧ (∀ j : I × Bool, δ ≤ (L.slot j).ℓ) ∧ (∀ i : I, δ ≤ (L.slot (i, false)).ℓ) ∧ L.cost = C * (L.d.N : ℝ) ∧ 0 ≤ C ∧ R = C / δ ∧ R * δ = C ∧ R * δ * (L.d.N : ℝ) = L.cost ∧ 0 < R ∧ P = ((L.ret.p.val : ℝ) + (∑ a, ((L.step a).q.1.val : ℝ)) + 2) ∧ 2 ≤ P ∧ 0 < Real.log P ∧ c = (δ * (R * (Real.log (200 * (L.d.N : ℝ)) / Real.log 200) + Real.log 200 * (2 * L.cover) / (2 * Real.log P)^2)) ∧ 0 ≤ c ∧ R ≤ c / δ ∧ K = Real.sqrt (R / Real.log 200) ∧ 0 ≤ K ∧ (∀ j : I × Bool, (L.slot j).b * (L.slot j).m ≤ K) ∧ 0 < L.cover ∧ Real.log 200 * (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) ≤ R ∧ (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) ≤ 2 * L.cover / δ^2 ∧ (∑ j, (L.slot j).b * (L.slot j).m) ≤ Real.sqrt (2 * L.cover) / δ ∧ (∑ a, Conjectures.Bsd.SeedTests.Window.weight (L.step a).q * min (L.slot (L.step a).low).ℓ (L.slot (L.step a).high).ℓ * (((L.slot (L.step a).low).m * (L.slot (L.step a).low).b * (L.slot (L.step a).high).m * (L.slot (L.step a).high).b) + (2 + 2 * (L.d.η ^ 2 / 3)) * ((L.slot (L.step a).low).m * (L.slot (L.step a).high).m))) / Real.sqrt L.cover ≤ ((2 * Real.log P) / δ)^2 * ((Finset.univ : Finset E).card : ℝ) * (2 * Real.exp (-1)) * (451 / 150) * (Real.sqrt 2 * (Real.sqrt (c / (δ * Real.log 200)))) ∧ (∑ j, (L.slot j).b * (L.slot j).m) ≤ ((2 * Real.log P) / δ) * (Real.sqrt (c / (δ * Real.log 200))) ∧ (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) ≤ c / (δ * Real.log (200 * (L.d.N : ℝ))) ∧ ((Finset.univ : Finset (I × Bool)).card : ℝ) ≤ (4 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p) / δ ∧ ((Finset.univ : Finset E).card : ℝ) ≤ ((2 * Real.log P) / δ)^2 * ((Finset.univ : Finset E).card : ℝ) ∧ (∀ j : I × Bool, (L.slot j).b * (L.slot j).m ≤ (Real.sqrt (c / (δ * Real.log (200 * (L.d.N : ℝ))))) ∧ (L.slot j).m ≤ (Real.sqrt (c / (δ * Real.log (200 * (L.d.N : ℝ))))) / 1000))) := by
  intro I E _ _ S L hL hI
  obtain ⟨δ,C,R,hd,hs,h,_,hc,hc0,he,hm,hn,_,hp,_,_,hr,hQ,hb,_,_,_,_,_,_,_,hq,_⟩ :=
    Conjectures.Bsd.ClosureHwLayoutCanonicalRatioCharging L
  let P : ℝ := (L.ret.p.val : ℝ) + (∑ a, ((L.step a).q.1.val : ℝ)) + 2
  have hP : 2 ≤ P := le_add_of_nonneg_left (by positivity)
  let K := Real.sqrt (R / Real.log 200)
  have hk : 0 ≤ K := Real.sqrt_nonneg _
  have hj (j : I × Bool) : (L.slot j).b * (L.slot j).m ≤ K :=
    Real.le_sqrt_of_sq_le (hb j)
  have hf (i : I) := h (i,false)
  have hw := (Conjectures.Bsd.ClosureHwEpsCoverRatio L hL δ hd hf).1
  have hv : 0 < L.cover := by
    have hpos : 0 < ∑ j, (L.slot j).b * (L.slot j).m := by
      apply Finset.sum_pos
      · exact fun j _ => mul_pos (zero_lt_one.trans_le (L.slot j).bank_one) (L.slot j).weight
      · exact ⟨(Classical.choice hI,false),Finset.mem_univ _⟩
    have ht := Real.sqrt_pos.mp ((mul_pos hd hpos).trans_le hw)
    linarith only [ht]
  have hR := hp hI
  have ht : 0 < Real.log 200 := Real.log_pos (by norm_num)
  have hT : Real.log 200 ≤ Real.log (200 * (L.d.N : ℝ)) :=
    Real.log_le_log (by norm_num) (le_mul_of_one_le_right (by norm_num) L.d.casts)
  have hT0 := ht.trans_le hT
  have hlog : 1 / 2 ≤ Real.log P := by
    apply le_trans _ (Real.log_le_log (by norm_num : (0 : ℝ) < 2) hP)
    exact le_trans (by norm_num) (Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2))
  have hl : 0 < Real.log P := by linarith only [hlog]
  let c := δ * (R * (Real.log (200 * (L.d.N : ℝ)) / Real.log 200) +
    Real.log 200 * (2 * L.cover) / (2 * Real.log P)^2)
  have hcd : c / δ = R * (Real.log (200 * (L.d.N : ℝ)) / Real.log 200) +
      Real.log 200 * (2 * L.cover) / (2 * Real.log P)^2 := mul_div_cancel_left₀ _ hd.ne'
  have ha : R / Real.log 200 ≤ c / (δ * Real.log (200 * (L.d.N : ℝ))) := by
    rw [← div_div, le_div_iff₀ hT0, hcd, div_mul_eq_mul_div, ← mul_div_assoc R]
    exact le_add_of_nonneg_right (by positivity)
  have hrc : R ≤ c / δ := by
    rw [hcd]
    exact (le_mul_of_one_le_right hR.le ((one_le_div ht).mpr hT)).trans
      (le_add_of_nonneg_right (by positivity))
  have hK : K ≤ Real.sqrt (c / (δ * Real.log 200)) := by
    rw [← div_div]
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hrc ht.le)
  have hu : 1 ≤ ((2 * Real.log P) / δ)^2 := by
    have hu' : 1 ≤ (2 * Real.log P) / δ := (one_le_div hd).mpr (by linarith only [hlog,hs])
    exact one_le_pow₀ hu'
  have hE : ((Finset.univ : Finset E).card : ℝ) ≤
      ((2 * Real.log P) / δ)^2 * ((Finset.univ : Finset E).card : ℝ) :=
    le_mul_of_one_le_left (by positivity) hu
  obtain ⟨_,_,_,_,hrb,hcard,_⟩ :=
    Conjectures.Bsd.ClosureHwBudgetsConditionalAssembly L hL K δ hk hj hd hf hv
  rw [mul_comm] at hw
  have hwd := (le_div_iff₀ hd).mpr hw
  refine ⟨δ,C,R,P,K,c,hd,hs,h,hf,hc,hc0,he,hm,hn,hR,rfl,hP,hl,rfl,
    by dsimp [c]; positivity,hrc,rfl,hk,hj,hv,hr,hq,hwd,hrb.trans ?_,hwd.trans ?_,
    hQ.trans ha,hcard,hE,?_⟩
  · exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hE
      (by positivity)) (by norm_num)) (mul_le_mul_of_nonneg_left hK (by positivity))
      (by positivity) (by positivity)
  · have hz : 2 * L.cover ≤ (2 * Real.log P)^2 * (c / (δ * Real.log 200)) := by
      rw [mul_comm ((2 * Real.log P)^2), ← div_div, ← div_le_iff₀ (by positivity : 0 < (2 * Real.log P)^2),
        le_div_iff₀ ht, hcd, div_mul_eq_mul_div, mul_comm (2 * L.cover)]
      exact le_add_of_nonneg_left (by positivity)
    have hz' := Real.sqrt_le_sqrt hz
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity : 0 ≤ 2 * Real.log P)] at hz'
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hz' hd.le
  · intro j
    have hbm := Real.le_sqrt_of_sq_le ((hb j).trans ha)
    refine ⟨hbm,(le_div_iff₀ (by norm_num : (0:ℝ) < 1000)).mpr (le_trans ?_ hbm)⟩
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith only [(L.slot j).bank,(L.slot j).clip])
      (L.slot j).weight.le
