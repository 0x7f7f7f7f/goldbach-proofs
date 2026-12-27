import Conjectures.TwinPrimes.OddtwinCuspFiniteHermite.Cloud

/- Uses quietsmile's DSWBlock action, links and adjugate identities
with the congruence condition from wuyichao71's CGU. -/
noncomputable section
open Polynomial Finset DSWBlock DSWBlock.Plane
open scoped Classical InnerProductSpace
namespace Herm

variable {K : Type} [Field K] [Fintype K]

private theorem fixed_spin (y : Site K) : ∃ S : GroupAt y, spin y S = y := by
  have h : (1 : Arr K[X]) ∈ autos K y.ht 0 := by
    exact mem_autos.mpr ⟨Arr.det_one, .inr (by simp), by simp, by simp, .inr (by simp)⟩
  have hf : face y.ht y.ht 1 (1 : Arr K[X]) = 1 := by
    apply Arr.ext <;> simp [face,drift,edge,rim]
  have ha : (1 : Arr K[X]).adj = 1 := by
    apply Arr.ext <;> simp [Arr.adj]
  refine ⟨⟨1,h⟩,?_⟩
  simp [spin,hf,ha]

private def chosen (Q : K[X]) (x y : Site K) (S : GroupAt y) : Prop :=
  (spin y S).key = x.key ∧ Q ∣ (x.U * (spin y S).U.adj).c

private theorem chosen_card (Q : K[X]) (x y : Site K) :
    (univ.filter (chosen Q x y)).card = (hits Q 1 x y).card := by
  apply card_bij (fun S _ => S.val)
  · intro S h
    obtain ⟨he,hq⟩ := (mem_filter.mp h).2
    change (y.ht,face y.ht y.ht 1 S.val * y.D) = (x.ht,x.D) at he
    obtain ⟨ht,hD⟩ := Prod.mk.inj he
    change Q ∣ (x.U * (y.U*S.val.adj).adj).c at hq
    rw [Cover.adj_prod,Arr.adj_adj,← mul_assoc] at hq
    rw [hits,mem_filter,blockSet,mem_filter]
    refine ⟨?_,hq⟩
    simp only [Site.key,← ht]
    exact ⟨link_auto S.property,hD⟩
  · exact fun _ _ _ _ he => Subtype.ext he
  · intro M hm
    rw [hits,mem_filter,blockSet,mem_filter] at hm
    simp only [Site.key] at hm
    obtain ⟨⟨hl,hD⟩,hq⟩ := hm
    obtain ⟨ht,ha⟩ := link_one hl
    rw [← ht] at ha hD
    refine ⟨⟨M,ha⟩,mem_filter.mpr ⟨mem_univ _,?_,?_⟩,rfl⟩
    · change (y.ht,face y.ht y.ht 1 M * y.D) = (x.ht,x.D)
      exact Prod.ext ht hD
    · change Q ∣ (x.U * (y.U*M.adj).adj).c
      rwa [Cover.adj_prod,Arr.adj_adj,← mul_assoc]

variable (Q : K[X]) [Fintype (AdjoinRoot Q)]

private theorem line_spray (x y : Site K) :
    ⟪line (AdjoinRoot.mk Q) x.U,spray (AdjoinRoot.mk Q) y x.key⟫_ℂ =
      (copies (AdjoinRoot Q) : ℂ) * (hits Q 1 x y).card := by
  rw [spray,inner_sum,← chosen_card]
  have he (S : GroupAt y) :
      ⟪line (AdjoinRoot.mk Q) x.U, atom (AdjoinRoot.mk Q) (spin y S) x.key⟫_ℂ =
        if chosen Q x y S then (copies (AdjoinRoot Q) : ℂ) else 0 := by
    by_cases h : (spin y S).key = x.key
    · have ho : op (AdjoinRoot.mk Q) 1 (line (AdjoinRoot.mk Q) x.U) =
          line (AdjoinRoot.mk Q) x.U := by
        refine PiLp.ext fun z => ?_
        simp [op, Arr.act_one]
      have hi := line_inner (Q:=Q) (M:=1) x.one (spin y S).one ⟨0,1,by simp⟩
      rw [ho,mul_one] at hi
      simpa only [atom,ite_true,chosen,h,true_and] using hi
    · simp [atom,h,chosen]
  simp only [he,← sum_filter,sum_const,nsmul_eq_mul]
  rw [mul_comm]

private theorem spray_pair {n : ℕ} (x y : Site K) (hx : x.ht < n) :
    ∑ p ∈ cells K n, (siteWeight p : ℂ) *
        ⟪spray (AdjoinRoot.mk Q) x p,spray (AdjoinRoot.mk Q) y p⟫_ℂ =
      (copies (AdjoinRoot Q) : ℂ) * (hits Q 1 x y).card := by
  obtain ⟨S,hS⟩ := fixed_spin y
  have single (R : GroupAt x) :
      ∑ p ∈ cells K n, (siteWeight p : ℂ) *
        ⟪atom (AdjoinRoot.mk Q) (spin x R) p,spray (AdjoinRoot.mk Q) y p⟫_ℂ =
        (siteWeight x.key : ℂ) * ((copies (AdjoinRoot Q) : ℂ) * (hits Q 1 x y).card) := by
    have h := spin_hits Q 1 x y R S
    rw [hS] at h
    rw [sum_eq_single (spin x R).key]
    · rw [atom,ite_eq_left rfl,line_spray,h]
      rfl
    · intro p _ hp
      simp [atom,Ne.symm hp]
    · intro hh
      exact (hh (mem_product.mpr ⟨mem_range.mpr hx, mem_univ _⟩)).elim
  unfold spray at single
  simp only [spray,sum_inner,mul_sum]
  rw [sum_comm]
  simp only [single,sum_const,card_univ,nsmul_eq_mul]
  rw [← mul_assoc,mul_comm _ (siteWeight x.key : ℂ),spin_card,one_mul]

theorem cloud_sq {K I : Type} [Field K] [Fintype K] [Fintype I] (Q : K[X]) [Fintype (AdjoinRoot Q)]
    {n : ℕ} (X : I → Site K) (z : I → ℂ) (hn : ∀ i, (X i).ht < n) :
    (sq n (cloud (AdjoinRoot.mk Q) X z) : ℂ) =
      (copies (AdjoinRoot Q) : ℂ) * coeff Q 1 X X z z := by
  let F := cloud (AdjoinRoot.mk Q) X z
  have h : (sq n F : ℂ) = ∑ p ∈ cells K n, (siteWeight p : ℂ) * ⟪F p,F p⟫_ℂ := by
    rw [sq,Complex.ofReal_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [Complex.ofReal_mul,Complex.ofReal_pow,inner_self_eq_norm_sq_to_K]
    rfl
  rw [h]
  simp only [F,cloud,sum_inner]
  simp only [inner_sum,inner_smul_left,inner_smul_right,mul_sum,coeff]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  have hij := spray_pair Q (X i) (X j) (hn i)
  calc
    _ = (starRingEnd ℂ (z i) * z j) *
        ∑ p ∈ cells K n, (siteWeight p : ℂ) *
          ⟪spray (AdjoinRoot.mk Q) (X i) p,spray (AdjoinRoot.mk Q) (X j) p⟫_ℂ := by
            rw [mul_sum]
            refine sum_congr rfl fun p _ => ?_
            ring
    _ = _ := by rw [hij]; ring

end Herm
end
