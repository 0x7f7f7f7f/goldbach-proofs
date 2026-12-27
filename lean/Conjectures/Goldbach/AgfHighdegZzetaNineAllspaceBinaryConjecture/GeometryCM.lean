import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.BoxCM

-- SPDX-License-Identifier: Apache-2.0
/- Adapted to the ninth cyclotomic ring from FieldSupply in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/

section

open NumberField Finset CMGold Filter
open scoped Classical nonZeroDivisors
noncomputable section

namespace NineCM.Supply
open NineCM.Field


instance totallyComplex : IsTotallyComplex K := by
  let _ : IsCyclotomicExtension {9} ℚ K := CyclotomicField.isCyclotomicExtension _ _
  exact IsCyclotomicExtension.Rat.isTotallyComplex K (n := 9) (by decide)

lemma placeCount : Fintype.card (InfinitePlace K) = 3 := by
  have h := two_mul_card_inf K
  rw [deg_eq,rank] at h
  omega

lemma emb_upper : ∃ C : ℝ, 1 ≤ C ∧ ∀ v : Triple, ‖emb (ofTriple v)‖ ≤ C * ‖v‖ := by
  let t := CycloNine.t
  let r := CycloNine.r
  let A (u : O) := ht u + ht (u*t) + ht (u*t^2)
  have hp (u : O) : 0 ≤ A u := add_nonneg
    (add_nonneg (ht_nonneg _) (ht_nonneg _)) (ht_nonneg _)
  refine ⟨1+geoConst K*(A 1+A r),
    le_add_of_nonneg_right (mul_nonneg (geoConst_pos _).le (add_nonneg (hp _) (hp _))),?_⟩
  have hpart (u : O) (v : Cubic81.Triple) :
      ht (u * CycloNine.cubic v) ≤ ‖v‖ * A u := by
    have hh := (@Cubic81.Supply.height_iff v ‖v‖).mp le_rfl
    have he : u * CycloNine.cubic v = v.1 • u + v.2.1 • (u*t) + v.2.2 • (u*t^2) := by
      simp only [t,CycloNine.cubic,zsmul_eq_mul]
      ring
    rw [he]
    refine (ht_add_le _ _).trans ((add_le_add_left (ht_add_le _ _) _).trans ?_)
    rw [ht_zsmul,ht_zsmul,ht_zsmul]
    unfold A
    rw [mul_add,mul_add]
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right hh.1 (ht_nonneg _))
      (mul_le_mul_of_nonneg_right hh.2.1 (ht_nonneg _)))
      (mul_le_mul_of_nonneg_right hh.2.2 (ht_nonneg _))
  intro v
  refine (norm_emb_le _).trans ?_
  have hw : ht (ofTriple v) ≤ ‖v‖*(A 1 + A r) := by
    change ht (CycloNine.cubic v.1 + r*CycloNine.cubic v.2) ≤ _
    have h := hpart 1 v.1
    rw [one_mul] at h
    rw [Prod.norm_def,mul_add]
    exact (ht_add_le _ _).trans (add_le_add
      (h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hp _)))
      ((hpart r v.2).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hp _))))
  refine (mul_le_mul_of_nonneg_left hw (geoConst_pos K).le).trans ?_
  nlinarith only [norm_nonneg v]

lemma emb_lower : ∃ C : ℝ, 1 ≤ C ∧ ∀ v : Triple, ‖v‖ ≤ C * ‖emb (ofTriple v)‖ := by
  let b := RingOfIntegers.basis K
  let A := ∑ i, ‖coords.symm (b i)‖
  have hA : 0 ≤ A := sum_nonneg (fun i _ => norm_nonneg _)
  refine ⟨1+geoConst K*A, le_add_of_nonneg_right (mul_nonneg (geoConst_pos _).le hA),?_⟩
  intro v
  have h : v = ∑ i, coord (ofTriple v) i • coords.symm (b i) := by
    have he := congrArg coords.symm (sum_coord_basis (ofTriple v))
    rw [map_sum] at he
    simp only [map_zsmul,show ofTriple v = coords v from rfl,AddEquiv.symm_apply_apply] at he
    exact he.symm
  calc
    ‖v‖ ≤ ∑ i, ‖coord (ofTriple v) i • coords.symm (b i)‖ := by
      exact (congrArg norm h).le.trans (norm_sum_le _ _)
    _ ≤ ∑ i, geoConst K * ‖emb (ofTriple v)‖ * ‖coords.symm (b i)‖ := by
      apply sum_le_sum
      intro i _
      apply (norm_zsmul_le _ _).trans
      rw [Int.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right ((abs_coord_le_ht _ _).trans (ht_le_norm_emb _))
        (norm_nonneg _)
    _ ≤ (1+geoConst K*A) * ‖emb (ofTriple v)‖ := by
      rw [← Finset.mul_sum]
      unfold A
      nlinarith only [norm_nonneg (emb (ofTriple v))]

theorem coordinates_bound : ∃ C : ℝ, 1 ≤ C ∧
    (∀ v : Triple, ‖emb (ofTriple v)‖ ≤ C * ‖v‖) ∧
    (∀ v : Triple, ‖v‖ ≤ C * ‖emb (ofTriple v)‖) ∧
    (∀ v : Triple, mass v ≤ (C * ‖v‖)^6) := by
  obtain ⟨a,ha,hx⟩ := emb_upper
  obtain ⟨b,_,hy⟩ := emb_lower
  have hu (v : Triple) : ‖emb (ofTriple v)‖ ≤ max a b*‖v‖ :=
    (hx v).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  refine ⟨max a b,ha.trans (le_max_left ..),hu,
    fun v => (hy v).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _)),?_⟩
  intro v
  have hn := nrm_le_norm_emb (ofTriple v)
  rw [nrm_eq,deg_eq,rank] at hn
  exact hn.trans (pow_le_pow_left₀ (norm_nonneg _) (hu v) _)



private def tailFive (v : Triple) := (v.1.2,v.2)

/-- The affine coordinate interval containing the first coordinates in one strip. -/
private lemma strip_count {g : Triple →+ ℝ}
    (hg : ∀ a : ℤ, g ((a,0,0),0) = (a:ℝ)) {R L : ℝ} (hR : 0 ≤ R) (hL : 0 ≤ L) :
    (((box3 R).filter fun x => |g x| ≤ L).card : ℝ) ≤ (2*R+1)^5 * (2*L+1) := by
  let S := (box3 R).filter fun x => |g x| ≤ L
  let F := fun p : (ℤ × ℤ) × Cubic81.Triple => S.filter (fun x => tailFive x = p)
  have hcount (p : (ℤ × ℤ) × Cubic81.Triple) : ((F p).card:ℝ) ≤ 2*L+1 := by
    let r := g ((0,p.1),p.2)
    let I : Finset ℤ := Icc ⌈-L-r⌉ ⌊L-r⌋
    have hc : (F p).card ≤ I.card := by
      apply card_le_card_of_injOn (fun v => v.1.1)
      · intro x hx
        obtain ⟨h₁,h₂⟩ := mem_filter.mp hx
        have hb := abs_le.mp (mem_filter.mp h₁).2
        have he : g x = x.1.1+r := by
          rw [← hg,show r=g ((0,p.1),p.2) from rfl,← map_add,←h₂]
          change g x = g (((x.1.1,0),0) + ((0,x.1.2),x.2))
          simp
        rw [he] at hb
        unfold I
        rw [mem_coe, mem_Icc, Int.ceil_le,Int.le_floor]
        constructor <;> linarith
      · intro a ha b hb hab
        obtain ⟨h,k⟩ := Prod.mk.inj ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
        exact Prod.ext (Prod.ext hab h) k
    refine (Nat.cast_le.mpr hc).trans ?_
    unfold I
    rw [Int.card_Icc,← Int.cast_natCast]
    rcases le_total (0:ℤ) (⌊L-r⌋+1-⌈-L-r⌉) with h|h
    · rw [Int.toNat_of_nonneg h]
      push_cast
      linarith [Int.floor_le (L-r),Int.le_ceil (-L-r)]
    rw [Int.toNat_of_nonpos h]
    positivity
  let P := (side R ×ˢ side R) ×ˢ Cubic81.Supply.box3 R
  have he : ∑ p ∈ P, (F p).card = S.card := by
    symm
    apply card_eq_sum_card_fiberwise (s:=S) (f:=tailFive) (t:=P)
    intro x hx
    obtain ⟨a,b⟩ := mem_product.mp (mem_filter.mp hx).1
    exact mem_product.mpr ⟨(mem_product.mp a).2,b⟩
  change (S.card:ℝ) ≤ _
  rw [←he, Nat.cast_sum]
  refine (sum_le_sum (fun p _ => hcount p)).trans ?_
  unfold P
  rw [sum_const,nsmul_eq_mul,card_product,card_product,Nat.cast_mul,Nat.cast_mul,
    Cubic81.Supply.box_card hR,side,Cubic81.Supply.side_card hR,
    show (2*(⌊R⌋:ℝ)+1)*(2*⌊R⌋+1)*(2*⌊R⌋+1)^3 = (2*(⌊R⌋:ℝ)+1)^5 by ring]
  have hf : (0:ℝ) ≤ ⌊R⌋ := by exact_mod_cast Int.floor_nonneg.mpr hR
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (by linarith only [Int.floor_le R]) 5) (by positivity)

def low (R X : ℝ) : Finset Triple := (box3 R).filter fun x => mass x ≤ X


def realPart (v : InfinitePlace K) : Triple →+ ℝ where
  toFun x := (emb (ofTriple x) v).re
  map_zero' := by simp
  map_add' := by intro x y;rw [map_add,emb_add,Pi.add_apply,Complex.add_re]

theorem low_card {R L : ℝ} (hR : 0 ≤ R) (hL : 0 ≤ L) :
    ((low R (L^6)).card:ℝ) ≤ 3 * ((2*R+1)^5 * (2*L+1)) := by
  let A := fun i : InfinitePlace K => (box3 R).filter fun x => |realPart i x| ≤ L
  have hs : low R (L^6) ⊆ univ.biUnion A := by
    intro x hx
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hx
    obtain ⟨v,_,hv⟩ := exists_min_image (univ : Finset (InfinitePlace K))
      (fun i => ‖emb (ofTriple x) i‖) univ_nonempty
    have h := nrm_lower_of_le_emb (norm_nonneg (emb (ofTriple x) v)) (x:=ofTriple x)
      (fun i => hv i (mem_univ _))
    rw [deg_eq,rank,nrm_eq] at h
    have hl := le_of_pow_le_pow_left₀ (n:=6) (by decide) hL (h.trans h₂)
    exact mem_biUnion.mpr ⟨v,mem_univ _,mem_filter.mpr
      ⟨h₁,(Complex.abs_re_le_norm _).trans hl⟩⟩
  refine (Nat.cast_le.mpr ((card_le_card hs).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  have ha (i : InfinitePlace K) : ((A i).card:ℝ) ≤ (2*R+1)^5 * (2*L+1) := by
    apply strip_count _ hR hL
    intro a
    change (i.embedding ((ofTriple ((a,0,0),0) : O) : K)).re = _
    simp [ofTriple_def,CycloNine.cubic]
  simpa [placeCount] using sum_le_sum (s:=univ) (fun i _ => ha i)

end NineCM.Supply
end
end
