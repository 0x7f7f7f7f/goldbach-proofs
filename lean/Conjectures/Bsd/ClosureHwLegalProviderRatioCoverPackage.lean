import Mathlib
import Conjectures.Bsd.ClosureHwLegalRatioBudgetsAssembly
import Conjectures.Goldbach.BsdClosureExportArithTests
import Conjectures.Bsd.ClosureDotPort02.AssemblyLayout
import Conjectures.Bsd.ClosureHwLayoutCanonicalRatioCharging
import Conjectures.Bsd.ClosureHwBudgetsConditionalAssembly
import Conjectures.Bsd.ClosureHwEpsCoverRatio
import Conjectures.Bsd.ClosureHwLayoutRatioCoverCostCharging

theorem Conjectures.Bsd.ClosureHwLegalProviderRatioCoverPackage : ((∀ {I E : Type} [Fintype I] [Fintype E] {S : Set Nat.Primes} (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → Nonempty I → ∃ δ C R P K : ℝ, 0 < δ ∧ δ ≤ 1 / 10 ∧ (∀ j : I × Bool, δ ≤ (L.slot j).ℓ) ∧ (∀ i : I, δ ≤ (L.slot (i, false)).ℓ) ∧ L.cost = C * (L.d.N : ℝ) ∧ 0 ≤ C ∧ R = C / δ ∧ R * δ = C ∧ R * δ * (L.d.N : ℝ) = L.cost ∧ 0 < R ∧ P = ((L.ret.p.val : ℝ) + (∑ a, ((L.step a).q.1.val : ℝ)) + 2) ∧ 2 ≤ P ∧ 0 < Real.log P ∧ K = Real.sqrt (R / Real.log 200) ∧ 0 ≤ K ∧ (∀ j : I × Bool, (L.slot j).b * (L.slot j).m ≤ K) ∧ 0 < L.cover ∧ (L.ret.p.val : ℝ) ≤ P ∧ (∀ a : E, ((L.step a).q.1.val : ℝ) ≤ P) ∧ (∑ a, ((L.step a).q.1.val : ℝ)) ≤ P ∧ ((Finset.univ : Finset E).card : ℝ) ≤ P / 2 ∧ ((Finset.univ : Finset (I × Bool)).card : ℝ) ≤ (4 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p) / δ ∧ (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m)^2) / Real.sqrt L.cover ≤ Real.sqrt 2 * K ∧ (∑ a, Conjectures.Bsd.SeedTests.Window.weight (L.step a).q * min (L.slot (L.step a).low).ℓ (L.slot (L.step a).high).ℓ * (((L.slot (L.step a).low).m * (L.slot (L.step a).low).b * (L.slot (L.step a).high).m * (L.slot (L.step a).high).b) + (2 + 2 * (L.d.η ^ 2 / 3)) * ((L.slot (L.step a).low).m * (L.slot (L.step a).high).m))) / Real.sqrt L.cover ≤ ((Finset.univ : Finset E).card : ℝ) * (2 * Real.exp (-1)) * (451 / 150) * (Real.sqrt 2 * K) ∧ Real.log 200 * (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m)^2) ≤ C ∧ (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m)^2) ≤ 2 * L.cover / δ ∧ δ * (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) ≤ (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m)^2) ∧ 1000000 * Real.log 200 * (∑ j, (L.slot j).m^2) ≤ R ∧ 1000000 * Real.log 200 * (∑ j, (L.slot j).ℓ * (L.slot j).m^2) ≤ C ∧ (∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m^2 * (L.slot j).taxLog L.d) ≤ C ∧ (∀ j : I × Bool, (L.slot j).taxLog L.d ≤ Real.log (2 * (L.d.N : ℝ) / (L.d.η * δ))) ∧ ((Finset.univ : Finset (I × Bool)).card : ℝ) * L.d.η^2 ≤ R * δ * (L.d.N : ℝ) ∧ ((Finset.univ : Finset (I × Bool)).card : ℝ) * L.d.fee ≤ R * δ * (L.d.N : ℝ) ∧ Real.sqrt L.d.η * (∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m) ≤ R * δ * (L.d.N : ℝ) ∧ (∑ j, (L.slot j).ℓ * (L.slot j).m * (L.slot j).b^2) ≤ R * δ * (L.d.N : ℝ)^2 ∧ (∑ j, (L.slot j).b * (L.slot j).m) ≤ Real.sqrt (2 * L.cover) / δ ∧ (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) ≤ 2 * L.cover / δ^2 ∧ Real.log 200 * (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) ≤ R)) := by
  intro I E _ _ S L h hI
  obtain ⟨δ,C,R,P,K,hd,hd10,hj,hi,hcost,hC,hr,hrd,hrn,hR,hp,hp2,hl,
    hk,hkn,hcap,hcov,hlog,hq,_,hw,_⟩ :=
    Conjectures.Bsd.ClosureHwLegalRatioBudgetsAssembly L h hI
  obtain ⟨hdc,_,_,_,hstep,hcard,_,_,hcost',_,_,hfloor⟩ :=
    Conjectures.Bsd.ClosureHwBudgetsConditionalAssembly L h K δ hkn hcap hd hi hcov
  obtain ⟨_,_,_,_,_,_,ht,hη,hfee,hsqrt,hlin,hm,hm',htax,htax',hcd,hcostle,_⟩ :=
    Conjectures.Bsd.ClosureHwLayoutRatioCoverCostCharging L δ C hd hj hcost.le
  have hsum : (∑ a, ((L.step a).q.1.val : ℝ)) ≤ P := by
    rw [hp]
    linarith only [show 0 ≤ (L.ret.p.val : ℝ) by positivity]
  refine ⟨δ,C,R,P,K,hd,hd10,hj,hi,hcost,hC,hr,hrd,hrn,hR,hp,hp2,hl,hk,hkn,hcap,hcov,
    ?_,?_,hsum,?_,hcard,hdc,hstep,hcost'.trans hcostle,(ht hI).2.2,hfloor,?_,hm',?_,?_⟩
  · rw [hp]
    linarith [show (0:ℝ) ≤ ∑ a, ((L.step a).q.1.val : ℝ) from Finset.sum_nonneg fun _ _ => by positivity]
  · intro a
    exact le_trans (Finset.single_le_sum (f := fun a => ((L.step a).q.1.val : ℝ))
      (fun _ _ => by positivity) (Finset.mem_univ a)) hsum
  · rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
    calc
      _ = ∑ _a : E, (2:ℝ) := by simp
      _ ≤ ∑ a, ((L.step a).q.1.val : ℝ) := Finset.sum_le_sum fun a _ => by
        exact_mod_cast (L.step a).q.1.property.two_le
      _ ≤ P := hsum
  · rwa [hr]
  · apply le_trans _ (htax.trans_eq hcd.symm)
    apply Finset.sum_le_sum
    intro j _
    have hb : 1 ≤ (L.slot j).b := by linarith only [(L.slot j).bank, (L.slot j).clip]
    have hn : 0 ≤ (L.slot j).taxLog L.d := by
      unfold OAI.NumberTheory.RankCircuits.Assembly.Strip.taxLog
      apply Real.log_nonneg
      rw [le_div_iff₀ (mul_pos L.d.jitter (L.slot j).pos)]
      linarith only [L.d.casts, mul_le_mul L.d.small (L.slot j).short (L.slot j).pos.le (by norm_num : (0:ℝ) ≤ 1/10)]
    apply mul_le_mul_of_nonneg_right _ hn
    rw [mul_assoc, mul_pow]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by nlinarith only [hb] : (L.slot j).b ≤ (L.slot j).b^2) (sq_nonneg _)) (L.slot j).pos.le
  · rw [← hr] at hη hfee hsqrt hlin
    exact ⟨htax',hη,hfee,by simpa only [mul_assoc] using hsqrt,hlin,hw,hq,hlog⟩
