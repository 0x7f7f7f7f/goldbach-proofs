import Conjectures.TriangleLogSaving.Ec03.QGlobal
import Conjectures.TriangleLogSaving.Ec03.QSigns

open Finset ArithmeticFunction Filter
noncomputable section
namespace EC03.Q

def chosen (U j : ℕ) (σ : ℤ) : ℝ :=
  ∑ S ∈ groups U j, wt S * (marked (2^U) σ S).card

variable {U j Y : ℕ}

private theorem all_counts (hu : 1 ≤ U) (hj : 1 ≤ j)
    (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) :
    total U j ≤ 2 * (chosen U j σ + loss U j) := by
  rw [total,chosen,loss,← sum_add_distrib,Finset.mul_sum]
  refine sum_le_sum fun S hS => ?_
  have h := spec_of_mem hu hS
  have hn : S.Nonempty := card_pos.mp (by rw [h.card]; omega)
  have he := sign_count (2^U) σ hσ h.primes hn
  rw [h.card] at he
  unfold factor charge
  refine (mul_le_mul_of_nonneg_left he (wt_nonneg S)).trans_eq ?_
  rw [mul_left_comm, mul_add]

theorem chosen_lower (hu : 1 ≤ U) (hj : 1 ≤ j) (hr : ∀ i, Rich (boxP U i))
    (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) :
    (2:ℝ)^(3808*j) ≤ 4 * chosen U j σ := by
  have ha := (loss_le hu hr j).trans
    (mul_le_mul_of_nonneg_right (debt_le j) (total_nn U j))
  refine (total_lb hu hr j).trans ?_
  linarith only [ha, all_counts hu hj σ hσ]

def table (U j : ℕ) (σ : ℤ) : Finset (Σ _ : Parts, Parts) :=
  (groups U j).sigma (marked (2^U) σ)

def values (x : Σ _ : Parts, Parts) := (num x.1, num x.2)

theorem table_inj (hu : 1 ≤ U) (j : ℕ) (σ : ℤ) :
    Set.InjOn values (↑(table U j σ)) := by
  rintro ⟨S,A⟩ h ⟨T,B⟩ h' he
  obtain ⟨hs,ha⟩ := mem_sigma.mp h
  obtain ⟨ht,hb⟩ := mem_sigma.mp h'
  have ps := (spec_of_mem hu hs).primes
  have pt := (spec_of_mem hu ht).primes
  have pa : Pr A := ps.sub (mem_marked.mp ha).1.1
  have pb : Pr B := pt.sub (mem_marked.mp hb).1.1
  have he1 : S = T := ps.eq_of_num pt (congrArg Prod.fst he)
  have he2 : A = B := pa.eq_of_num pb (congrArg Prod.snd he)
  subst T B
  rfl

theorem extract (hu : 1 ≤ U) (hj : 1 ≤ j) (hr : ∀ i, Rich (boxP U i))
    (hy : 2^(4000*cut U j) ≤ Y) (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) :
    ∃ D : Finset (ℕ × ℕ), (∀ a ∈ D, Isolated (2^U) Y σ a.1 a.2) ∧
      (2:ℝ)^(3808*j) ≤ 4 * ∑ a ∈ D, (a.1:ℝ)⁻¹ := by
  refine ⟨(table U j σ).image values, ?_, ?_⟩
  · intro a ha
    obtain ⟨⟨S,A⟩,h,rfl⟩ := mem_image.mp ha
    obtain ⟨hs,ha⟩ := mem_sigma.mp h
    have hp := spec_of_mem hu hs
    exact mark_iso hp.primes (hp.size.trans hy) hp.lo ha
  · rw [sum_image (table_inj hu j σ),table,Finset.sum_sigma]
    have he : (∑ S ∈ groups U j, ∑ A ∈ marked (2^U) σ S, wt S) = chosen U j σ := by
      simp only [sum_const, nsmul_eq_mul,chosen]
      exact sum_congr rfl fun _ _ => mul_comm _ _
    exact (chosen_lower hu hj hr σ hσ).trans_eq
      (congrArg (fun x : ℝ => 4*x) he.symm)

end EC03.Q
