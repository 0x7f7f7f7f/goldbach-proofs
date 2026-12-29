import Conjectures.TriangleLogSaving.Eu06.AFourier
import Conjectures.TriangleLogSaving.Eu06.AEnergy

noncomputable section
open Finset EK04
open scoped Classical BigOperators
namespace EU6.Mix

variable {P Y Q d T : ℕ} (A B : Side Y Q P d T)

private lemma supp_color (x : ZMod P) (i : Color d) :
    x ∈ supp Y Q P (A.D i) ↔ x ∈ A.pts ∧ A.col (A.v x) = i := by
  constructor
  · exact fun hx => ⟨mem_biUnion.mpr ⟨i,mem_univ _,hx⟩,(A.vert i x hx).2.2.2⟩
  rintro ⟨hx,he⟩
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp hx
  rwa [← he,(A.vert j x hj).2.2.2]

def discrepancy (i j : Color d) (n : ZMod P) : ℝ :=
  dev (graph A B n) A.v (fun x => B.v (n-x)) B.col i j

theorem discrepancy_nn (i j : Color d) (n : ZMod P) : 0 ≤ discrepancy A B i j n :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem dev_symm (i j : Color d) (n : ZMod P) :
    dev (graph A B n) (fun x => B.v (n-x)) A.v A.col i j = discrepancy B A i j n := by
  let f (x : ZMod P) := n-x
  have hi : Function.Injective f := fun _ _ h => sub_right_inj.mp h
  have he : graph B A n = (graph A B n).image f := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxB,hxA⟩ := mem_filter.mp hx
      refine mem_image.mpr ⟨n-x, mem_filter.mpr ⟨hxA,?_⟩, sub_sub_cancel _ _⟩
      rwa [sub_sub_cancel]
    · intro hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      obtain ⟨hyA,hyB⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨hyB, by simpa [f] using hyA⟩
  unfold discrepancy dev
  rw [he, image_image]
  refine sum_congr rfl fun v _ => ?_
  rw [filter_image,filter_image,card_image_of_injective _ hi,card_image_of_injective _ hi]
  simp only [f,sub_sub_cancel]

theorem deviation_le (i j : Color d) (n : ZMod P) :
    discrepancy A B i j n ≤
      ∑ v ∈ A.pts.image A.v, |∑ x ∈ A.pts with A.v x = v, diff B i j (n-x)| := by
  have he (v : ℕ) (u : Color d) :
      (((graph A B n).filter fun x => A.v x = v ∧ B.col (B.v (n-x)) = u).card:ℝ) =
      ∑ x ∈ A.pts with A.v x = v, ind (supp Y Q P (B.D u)) (n-x) := by
    simp only [ind,sum_boole,graph,filter_filter]
    congr 2
    ext x
    simp only [mem_filter,supp_color]
    tauto
  unfold discrepancy dev
  simp only [he,diff,sum_sub_distrib]
  exact sum_le_sum_of_subset_of_nonneg
    (image_subset_image (filter_subset _ _)) (fun _ _ _ => abs_nonneg _)

variable [Fact P.Prime]

theorem avg_sq (η : ℝ) (hη : 0 ≤ η)
    (hF : ∀ i j k, ‖coeff (diff B i j) k‖ ≤ η) (D : ℝ) (hD : 0 ≤ D)
    (hdiv : ∀ n < P, (n.divisors.card : ℝ) ≤ D) (i j : Color d) :
    (𝔼 n, discrepancy A B i j n) ^ 2 ≤
      (P:ℝ) * ((Y:ℝ)^1650 + 2 * D * (P * η)) := by
  have hv (x : ZMod P) (hx : x ∈ A.pts) :
      0 < A.v x ∧ A.v x ≤ Y^1650 ∧ A.v x ∣ x.val := by
    obtain ⟨u,_,hu⟩ := mem_biUnion.mp hx
    obtain ⟨h₁,h₂,h₃,_⟩ := A.vert u x hu
    exact ⟨h₁,h₂,h₃⟩
  have hs : A.pts.image A.v ⊆ Icc 1 (Y^1650) := by
    intro v h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact mem_Icc.mpr ⟨(hv _ hx).1,(hv _ hx).2.1⟩
  have hc := card_le_card hs
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hc
  refine (pow_le_pow_left₀ (expect_nonneg fun n _ => discrepancy_nn A B i j n)
    (expect_le_expect fun n _ => deviation_le A B i j n) 2).trans ?_
  refine (grouped_sq _ (diff_bound B i j) η hη (hF i j) D hD hdiv A.pts A.v
    (fun x hx => (hv x hx).2.2)).trans ?_
  exact mul_le_mul_of_nonneg_left (add_le_add_left (by exact_mod_cast hc) _) (by positivity)

theorem graph_avg :
    (T:ℝ)^2 / P ≤ 𝔼 n, ((graph A B n).card : ℝ) := by
  have hpt (S : Side Y Q P d T) : T ≤ S.pts.card := by
    let i : Color d := fun _ => false
    exact (S.size i).1.trans (card_le_card (fun _ hx => mem_biUnion.mpr ⟨i,mem_univ _,hx⟩))
  have he (x : ZMod P) : (𝔼 n, ind B.pts (n-x)) = (B.pts.card:ℝ)/P := by
    rw [Fintype.expect_equiv (Equiv.subRight x) (fun n => ind B.pts (n-x)) (ind B.pts) (fun _ => rfl),
      Fintype.expect_eq_sum_div_card, ZMod.card]
    simp [ind]
  have hg (n : ZMod P) : ((graph A B n).card:ℝ) = ∑ x ∈ A.pts, ind B.pts (n-x) := by
    simp [ind, graph]
  simp only [hg,expect_sum_comm,he,sum_const,nsmul_eq_mul]
  rw [← mul_div_assoc,sq]
  exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.mul_le_mul (hpt A) (hpt B))
    (by positivity)

end EU6.Mix
