import Conjectures.TwinPrimes.OddtwinCuspFiniteHermite.Cloud

noncomputable section
open Polynomial Finset DSWBlock DSWBlock.Plane
open scoped Classical InnerProductSpace
namespace Herm

variable {K R I J : Type} [Field K] [Fintype K] [CommRing R] [Fintype R] [Fintype I] [Fintype J]
variable {Q H : K[X]} {n : ℕ}

private lemma cross_sum (π : K[X] →+* R) (H : K[X]) (n : ℕ) (F : I → Key K → Vec R)
    (G : J → Key K → Vec R) (z : I → ℂ) (w : J → ℂ) :
    cross π H n (fun p => ∑ i, z i • F i p) (fun p => ∑ j, w j • G j p) =
      ∑ i, ∑ j, cross π H n (F i) (G j) * starRingEnd ℂ (z i) * w j := by
  have aux (p q : Key K) (M : Arr K[X]) :
      ⟪op π M (∑ i, z i • F i p), ∑ j, w j • G j q⟫_ℂ =
      ∑ i, ∑ j, ⟪op π M (F i p),G j q⟫_ℂ * starRingEnd ℂ (z i) * w j := by
    rw [map_sum,sum_inner]
    refine sum_congr rfl fun i _ => ?_
    rw [map_smul,inner_sum]
    exact sum_congr rfl fun j _ => by rw [inner_smul_left,inner_smul_right]; ring
  unfold cross kernel
  simp_rw [aux]
  simp only [Finset.mul_sum,Finset.sum_mul]
  simp_rw [sum_comm (s:=blockSet H _ _) (t:=(univ : Finset I)),
    sum_comm (s:=cells K n) (t:=(univ : Finset I)),
    sum_comm (s:=blockSet H _ _) (t:=(univ : Finset J)),
    sum_comm (s:=cells K n) (t:=(univ : Finset J))]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => sum_congr rfl fun M _ => ?_
  ring

variable [Fintype (AdjoinRoot Q)]
private lemma cross_atom (hc : IsCoprime Q H) (x y : Site K)
    (hx : x.ht < n) (hy : y.ht < n) :
    cross (AdjoinRoot.mk Q) H n (atom (AdjoinRoot.mk Q) x) (atom (AdjoinRoot.mk Q) y) =
      (siteWeight x.key : ℂ) * (siteWeight y.key : ℂ) *
        ((copies (AdjoinRoot Q) : ℂ) * ((hits Q H x y).card : ℂ)) := by
  have h₁ : x.key ∈ cells K n := mem_product.mpr ⟨mem_range.mpr hx, mem_univ _⟩
  have h₂ : y.key ∈ cells K n := mem_product.mpr ⟨mem_range.mpr hy, mem_univ _⟩
  rw [cross,sum_eq_single_of_mem x.key h₁]
  · rw [sum_eq_single_of_mem y.key h₂]
    · simp only [atom,ite_true]
      congr 1
      rw [kernel,hits,mul_comm (copies (AdjoinRoot Q) : ℂ), ← nsmul_eq_mul, ← sum_const,sum_filter]
      refine sum_congr rfl fun M hm => ?_
      have hM := link_det (mem_filter.mp hm).1
      rw [line_inner x.one y.one (by rwa [hM])]
    intro q _ hq
    simp [atom,Ne.symm hq,kernel]
  intro p _ hp
  simp [atom,Ne.symm hp,kernel]

private lemma cross_spray (hc : IsCoprime Q H) (x y : Site K) (hx : x.ht < n) (hy : y.ht < n) :
    cross (AdjoinRoot.mk Q) H n (spray (AdjoinRoot.mk Q) x) (spray (AdjoinRoot.mk Q) y) =
      (copies (AdjoinRoot Q) : ℂ) * ((hits Q H x y).card : ℂ) := by
  have he := cross_sum (AdjoinRoot.mk Q) H n (fun r => atom (AdjoinRoot.mk Q) (spin x r))
    (fun r => atom (AdjoinRoot.mk Q) (spin y r)) (fun _ => 1) (fun _ => 1)
  simp only [one_smul,map_one,mul_one] at he
  unfold spray
  rw [he]
  have e (r : GroupAt x) (s : GroupAt y) :=
    cross_atom (n:=n) hc (spin x r) (spin y s) hx hy
  simp_rw [e, spin_hits]
  change (∑ _ : GroupAt x, ∑ _ : GroupAt y, (siteWeight x.key : ℂ) * (siteWeight y.key : ℂ) *
      ((copies (AdjoinRoot Q) : ℂ) * ((hits Q H x y).card : ℂ))) = _
  rw [sum_const,card_univ,nsmul_eq_mul,sum_const,card_univ,nsmul_eq_mul]
  linear_combination (Fintype.card (GroupAt y) : ℂ) * siteWeight y.key *
    (copies (AdjoinRoot Q) : ℂ) * (hits Q H x y).card * spin_card x +
    (copies (AdjoinRoot Q) : ℂ) * (hits Q H x y).card * spin_card y

theorem cloud_cross {K I J : Type} [Field K] [Fintype K] [Fintype I] [Fintype J]
    {Q H : K[X]} [Fintype (AdjoinRoot Q)] (hc : IsCoprime Q H)
    {n : ℕ} (X : I → Site K) (Y : J → Site K) (z : I → ℂ) (w : J → ℂ)
    (hx : ∀ i, (X i).ht < n) (hy : ∀ j, (Y j).ht < n) :
    cross (AdjoinRoot.mk Q) H n (cloud (AdjoinRoot.mk Q) X z) (cloud (AdjoinRoot.mk Q) Y w) =
      (copies (AdjoinRoot Q) : ℂ) * coeff Q H X Y z w := by
  unfold cloud
  rw [cross_sum]
  simp_rw [coeff,mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [cross_spray hc _ _ (hx i) (hy j)]
  ring

end Herm
end
