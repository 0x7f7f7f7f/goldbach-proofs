import Conjectures.Goldbach.AgocHighdegZfourthTwoAllspaceEvenConstConjecture.BoxFour

-- SPDX-License-Identifier: Apache-2.0
/- Adapted for a quartic field of signature (2,1) from FieldSupply in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/

section

open NumberField Finset CMGold Filter
open scoped Classical nonZeroDivisors
noncomputable section

namespace Qrt2.Supply
open Qrt2.Field


lemma placeCount : Fintype.card (InfinitePlace K) = 3 := by
  rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,real_places,complex_places]
lemma emb_upper : ∃ C : ℝ, 1 ≤ C ∧ ∀ v : Triple, ‖emb (ofTriple v)‖ ≤ C * ‖v‖ := by
  let A := ht (1:O) + ht root + ht (root^2) + ht (root^3)
  have hA : 0 ≤ A := add_nonneg (add_nonneg (add_nonneg (ht_nonneg _) (ht_nonneg _)) (ht_nonneg _)) (ht_nonneg _)
  refine ⟨1+geoConst K*A, le_add_of_nonneg_right (mul_nonneg (geoConst_pos _).le hA),?_⟩
  rintro ⟨a,b,c,d⟩
  let v : Triple := (a,b,c,d)
  have hh := (@height_iff v ‖v‖).mp le_rfl
  have he : ofTriple v = a • (1:O) + b • root + c • root^2 + d • root^3 := by
    simp [v,ofTriple_def,zsmul_eq_mul]
  refine (norm_emb_le (ofTriple v)).trans ?_
  have hw : ht (ofTriple v) ≤ ‖v‖*A := by
    rw [he]
    refine (ht_add_le _ _).trans ((add_le_add_left ((ht_add_le _ _).trans (add_le_add_left (ht_add_le _ _) _)) _).trans ?_)
    rw [ht_zsmul,ht_zsmul,ht_zsmul,ht_zsmul]
    unfold A
    rw [mul_add,mul_add,mul_add]
    exact add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_right hh.1 (ht_nonneg _))
      (mul_le_mul_of_nonneg_right hh.2.1 (ht_nonneg _)))
      (mul_le_mul_of_nonneg_right hh.2.2.1 (ht_nonneg _)))
      (mul_le_mul_of_nonneg_right hh.2.2.2 (ht_nonneg _))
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
    (∀ v : Triple, mass v ≤ (C * ‖v‖)^4) := by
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


/-- The affine coordinate interval containing the first coordinates in one strip. -/
private lemma strip_count {g : Triple →+ ℝ}
    (hg : ∀ a : ℤ, g (a,0,0,0) = (a:ℝ)) {R L : ℝ} (hR : 0 ≤ R) (hL : 0 ≤ L) :
    (((box3 R).filter fun x => |g x| ≤ L).card : ℝ) ≤ (2*R+1)^3 * (2*L+1) := by
  let S := (box3 R).filter fun x => |g x| ≤ L
  let F := fun p : ℤ × ℤ × ℤ => S.filter (fun x => x.2 = p)
  have hcount (p : ℤ × ℤ × ℤ) : ((F p).card:ℝ) ≤ 2*L+1 := by
    let r := g (0,p)
    let I : Finset ℤ := Icc ⌈-L-r⌉ ⌊L-r⌋
    have hc : (F p).card ≤ I.card := by
      apply card_le_card_of_injOn Prod.fst
      · intro x hx
        obtain ⟨h₁,h₂⟩ := mem_filter.mp hx
        have hb := abs_le.mp (mem_filter.mp h₁).2
        have he : g x = x.1+r := by
          rw [← hg,show r=g (0,p) from rfl,← map_add,←h₂]
          change g x = g ((x.1,(0:ℤ × ℤ × ℤ)) + (0,x.2))
          simp
        rw [he] at hb
        unfold I
        rw [mem_coe, mem_Icc, Int.ceil_le,Int.le_floor]
        constructor <;> linarith
      · intro a ha b hb hab
        exact Prod.ext hab ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
    refine (Nat.cast_le.mpr hc).trans ?_
    unfold I
    rw [Int.card_Icc,← Int.cast_natCast]
    rcases le_total (0:ℤ) (⌊L-r⌋+1-⌈-L-r⌉) with h|h
    · rw [Int.toNat_of_nonneg h]
      push_cast
      linarith [Int.floor_le (L-r),Int.le_ceil (-L-r)]
    rw [Int.toNat_of_nonpos h]
    positivity
  let P := side R ×ˢ side R ×ˢ side R
  have he : ∑ p ∈ P, (F p).card = S.card := by
    symm
    apply card_eq_sum_card_fiberwise (s:=S) (f:=Prod.snd) (t:=P)
    intro x hx
    exact (mem_product.mp (mem_filter.mp hx).1).2
  change (S.card:ℝ) ≤ _
  rw [←he, Nat.cast_sum]
  refine (sum_le_sum (fun p _ => hcount p)).trans ?_
  unfold P
  rw [sum_const,nsmul_eq_mul,card_product,card_product,Nat.cast_mul,Nat.cast_mul,side_card hR,
    show (2*(⌊R⌋:ℝ)+1)*((2*⌊R⌋+1)*(2*⌊R⌋+1)) = (2*(⌊R⌋:ℝ)+1)^3 by ring]
  have hf : (0:ℝ) ≤ ⌊R⌋ := by exact_mod_cast Int.floor_nonneg.mpr hR
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (by linarith only [Int.floor_le R]) 3) (by positivity)

def low (R X : ℝ) : Finset Triple := (box3 R).filter fun x => mass x ≤ X

def realPart (v : InfinitePlace K) : Triple →+ ℝ where
  toFun x := (emb (ofTriple x) v).re
  map_zero' := by simp
  map_add' := by intro x y;rw [map_add,emb_add,Pi.add_apply,Complex.add_re]

theorem low_card {R L : ℝ} (hR : 0 ≤ R) (hL : 0 ≤ L) :
    ((low R (L^4)).card:ℝ) ≤ 3 * ((2*R+1)^3 * (2*L+1)) := by
  let A := fun i : InfinitePlace K => (box3 R).filter fun x => |realPart i x| ≤ L
  have hs : low R (L^4) ⊆ univ.biUnion A := by
    intro x hx
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hx
    obtain ⟨v,_,hv⟩ := exists_min_image (univ : Finset (InfinitePlace K))
      (fun i => ‖emb (ofTriple x) i‖) univ_nonempty
    have h := nrm_lower_of_le_emb (norm_nonneg (emb (ofTriple x) v)) (x:=ofTriple x)
      (fun i => hv i (mem_univ _))
    rw [deg_eq,rank,nrm_eq] at h
    have hl := le_of_pow_le_pow_left₀ (n:=4) (by decide) hL (h.trans h₂)
    exact mem_biUnion.mpr ⟨v,mem_univ _,mem_filter.mpr
      ⟨h₁,(Complex.abs_re_le_norm _).trans hl⟩⟩
  refine (Nat.cast_le.mpr ((card_le_card hs).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  have ha (i : InfinitePlace K) : ((A i).card:ℝ) ≤ (2*R+1)^3 * (2*L+1) := by
    apply strip_count _ hR hL
    intro a
    change (i.embedding ((ofTriple (a,0,0,0) : O) : K)).re = _
    simp [ofTriple_def]
  simpa [placeCount] using sum_le_sum (s:=univ) (fun i _ => ha i)

end Qrt2.Supply
end
end
