import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.DualCM

-- SPDX-License-Identifier: Apache-2.0
/- Adapted to the ninth cyclotomic ring from SparseOuter in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/


section

/-! Translation pigeonholing in the unit direction.
A large set of differences yields a short and a long return, both in all six coordinates. -/
noncomputable section
open Finset Filter
open scoped Classical
namespace NineCM.Sparse
open Edge Fejer Band Supply

variable {a b K m N : ℕ} {D : ℝ}

lemma triple_add (u v w : Triple) : prod u (v+w) = prod u v + prod u w := by
  have h := prod_sub u (v+w) w
  rw [add_sub_cancel_right] at h
  exact (eq_sub_iff_add_eq.mp h).symm

lemma triple_nsmul (x y : Triple) (q : ℕ) : prod x (q • y) = q • prod x y := by
  induction q with
  | zero => apply Field.ofTriple_inj; simp [Field.ofTriple_mul]
  | succ q ih => rw [succ_nsmul,succ_nsmul,triple_add,ih]

lemma small_axis (i : Fin 6) : ‖axisVec i‖ ≤ 1 := by
  fin_cases i <;> norm_num [axisVec,Prod.norm_def]

lemma small_one : ‖one‖ ≤ 1 := by
  have he : one = axisVec 0 := by
    apply Field.ofTriple_inj
    rw [Field.ofTriple_one]
    change 1 = Field.ofTriple ((1,0,0),0)
    simp [Field.ofTriple_def,CycloNine.cubic]
  rw [he]; exact small_axis 0

private lemma ordered_collision {x y : Triple} {i j : ℕ}
    (hij : i < j) (he : x + (i*m) • one = y + (j*m) • one) :
    m ≤ j*m - i*m ∧ x-y = (j*m-i*m) • one := by
  have hs := Nat.mul_le_mul_right m (Nat.succ_le_iff.mpr hij)
  rw [Nat.succ_mul] at hs
  refine ⟨by omega,?_⟩
  have he' : x-y+(i*m) • one = (j*m-i*m) • one + (i*m) • one := by
    rw [← add_smul,Nat.sub_add_cancel (by omega : i*m ≤ j*m)]
    rw [sub_add_eq_add_sub,he,add_sub_cancel_left]
  exact add_right_cancel he'

lemma gap {S : Finset Triple} (hs : S ⊆ box3 (2*(a:ℝ))) (ha : 1 ≤ a)
    (hk : D ≤ (K:ℝ)) (hm : K*m ≤ a) (hbig : 117649*(a:ℝ)^6 < S.card * D) :
    ∃ n : ℕ, m ≤ n ∧ n ≤ K*m ∧ ∃ x ∈ S, ∃ y ∈ S, x-y = n • one := by
  let A := S ×ˢ range (K+1)
  let f (p : Triple × ℕ) := p.1 + (p.2*m) • one
  have hmap (p : Triple × ℕ) (hp : p ∈ A) : f p ∈ box3 (3*(a:ℝ)) := by
    obtain ⟨hx,hi⟩ := mem_product.mp hp
    have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
    have hl := (Nat.mul_le_mul_right m hi').trans hm
    have he : ‖(p.2*m) • one‖ ≤ (a:ℝ) :=
      norm_nsmul_le.trans ((mul_le_of_le_one_right (Nat.cast_nonneg _) small_one).trans
        (Nat.cast_le.mpr hl))
    exact box_mem.mpr ((norm_add_le _ _).trans (by linarith [box_mem.mp (hs hx)]))
  have hcard : (box3 (3*(a:ℝ))).card < A.card := by
    have hv : (1:ℝ) ≤ a := by exact_mod_cast ha
    have hh : ((box3 (3*(a:ℝ))).card:ℝ) ≤ 117649*(a:ℝ)^6 := by
      rw [box_card (by positivity),show 117649*(a:ℝ)^6 = (7*(a:ℝ))^6 by ring]
      have hz : 0 ≤ (⌊3*(a:ℝ)⌋:ℝ) := by exact_mod_cast (Int.floor_nonneg.mpr (by positivity : 0 ≤ 3*(a:ℝ)))
      gcongr
      linarith [Int.floor_le (3*(a:ℝ))]
    have ha' : (S.card : ℝ)*D ≤ A.card := by
      unfold A
      rw [card_product, card_range, Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left (hk.trans (Nat.cast_le.mpr (Nat.le_succ _)))
        (Nat.cast_nonneg _)
    exact_mod_cast (hh.trans_lt (hbig.trans_le ha'))
  obtain ⟨⟨x,i⟩,hxi,⟨y,j⟩,hyj,hne,he⟩ :=
    exists_ne_map_eq_of_card_lt_of_maps_to (f := f) hcard hmap
  obtain ⟨hx,hi⟩ := mem_product.mp hxi
  obtain ⟨hy,hj⟩ := mem_product.mp hyj
  have hi' := Nat.mul_le_mul_right m (Nat.le_of_lt_succ (mem_range.mp hi))
  have hj' := Nat.mul_le_mul_right m (Nat.le_of_lt_succ (mem_range.mp hj))
  change x + (i*m) • one = y + (j*m) • one at he
  rcases lt_trichotomy i j with h|rfl|h
  · obtain ⟨hp,hxy⟩ := ordered_collision h he
    exact ⟨_,hp,(Nat.sub_le _ _).trans hj',x,hx,y,hy,hxy⟩
  · exact (hne (Prod.ext (add_right_cancel he) rfl)).elim
  · obtain ⟨hp,hxy⟩ := ordered_collision h he.symm
    exact ⟨_,hp,(Nat.sub_le _ _).trans hi',y,hy,x,hx,hxy⟩

def bad (a b : ℕ) (D : ℝ) (ξ : Freq N) : Finset Triple :=
  (box3 (2*(a:ℝ))).filter fun x =>
    ∀ i, ‖ξ (reduce N (prod x (axisVec i))) - 1‖ ≤ D/b

variable [NeZero N]

lemma diff_norm (ξ : Freq N) (x y : Grid N) :
    ‖ξ (x-y)-1‖ = ‖ξ x - ξ y‖ := by
  rw [AddChar.map_sub_eq_div,div_sub_one (ξ.val_isUnit _).ne_zero,norm_div,
    AddChar.norm_apply,div_one]

lemma bad_gap {ξ : Freq N} {x y : Triple} (hx : x ∈ bad a b D ξ)
    (hy : y ∈ bad a b D ξ) {n : ℕ} (h : x-y = n • one) :
    near (n • ξ) 0 (2*(D/b)) := by
  apply power_near
  intro i
  have he : n • axisVec i = prod x (axisVec i) - prod y (axisVec i) := by
    rw [prod_comm x,prod_comm y,← prod_sub,h,triple_nsmul,prod_comm,one_prod]
  rw [he,map_sub,diff_norm,two_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ 1 _).trans
    (add_le_add ((mem_filter.mp hx).2 i) (by rw [norm_sub_rev];exact (mem_filter.mp hy).2 i))

lemma returns {ξ : Freq N} (ha : 4*D ≤ a) (hD : 1 ≤ D)
    (h : 117649*(a:ℝ)^6 < (bad a b D ξ).card * D) :
    ∃ q n : ℕ, 1 ≤ q ∧ (q:ℝ) ≤ 2*D ∧ q ≤ a ∧ n ≤ a ∧
      (a:ℝ) ≤ 4*D*n ∧ near (q • ξ) 0 (2*(D/b)) ∧ near (n • ξ) 0 (2*(D/b)) := by
  let k := ⌈D⌉₊
  have hk : D ≤ (k:ℝ) := Nat.le_ceil D
  have hk' : (k:ℝ) ≤ 2*D := by unfold k; linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ D)]
  have hka : k ≤ a := by exact_mod_cast (show (k:ℝ) ≤ a by linarith)
  have hak : 1 ≤ a := by exact_mod_cast (show (1:ℝ) ≤ a by linarith)
  have hmap : bad a b D ξ ⊆ box3 (2*(a:ℝ)) := filter_subset _ _
  have h₁ := gap hmap hak hk (show k*1 ≤ a by simpa using hka) h
  obtain ⟨q,hq,hqa,x,hx,y,hy,hxy⟩ := h₁
  have h₂ := gap hmap hak hk (Nat.mul_div_le a k) h
  obtain ⟨n,hn,hna,z,hz,w,hw,hzw⟩ := h₂
  have hkpos : 0 < k := by exact_mod_cast (show (0:ℝ) < k by linarith)
  have hsmall : q ≤ k := by simpa using hqa
  refine ⟨q,n,hq,(Nat.cast_le.mpr hsmall).trans hk',hsmall.trans hka,hna.trans (Nat.mul_div_le a k),?_,bad_gap hx hy hxy,
    bad_gap hz hw hzw⟩
  have hu := Nat.lt_div_mul_add (a:=a) hkpos
  have hu' : (a:ℝ) < n*k + (k:ℝ) := by
    exact_mod_cast lt_of_lt_of_le hu (Nat.add_le_add_right (Nat.mul_le_mul_right k hn) k)
  nlinarith [mul_le_mul_of_nonneg_left hk' (Nat.cast_nonneg n)]

end NineCM.Sparse

end
end

section

/-! Two simultaneous short returns force a rational approximation. -/
noncomputable section
open Finset
open scoped Classical
namespace NineCM.Sparse
open Edge Fejer Band

variable {N q n a b : ℕ} [NeZero N] {D : ℝ} {ξ : Freq N}

lemma two_short_returns {r : ℝ} (hqr : ((n:ℝ)+q)*r < 4)
    (h₁ : near (q • ξ) 0 r) (h₂ : near (n • ξ) 0 r) :
    ∃ y : Triple, gridDual N (reduce N y) = q • ξ ∧
      (n:ℝ)*‖y‖ ≤ q*((N:ℝ)*r/4) := by
  obtain ⟨y,hy,hs⟩ := near_repr h₁
  obtain ⟨z,hz,ht⟩ := near_repr h₂
  rw [add_zero] at hy hz
  have hn : (0:ℝ) < N := by exact_mod_cast NeZero.pos N
  have hsize : ‖n • y - q • z‖ < (N:ℝ) := by
    apply (norm_sub_le _ _).trans_lt
    rw [nsmul_norm,nsmul_norm]
    calc
      _ ≤ (n:ℝ)*(N*r/4) + q*(N*r/4) := by gcongr
      _ < N := by linarith [mul_lt_mul_of_pos_left hqr hn]
  have he : reduce N (n • y - q • z) = 0 := by
    apply dual_inj
    rw [map_sub,map_nsmul,map_nsmul,map_sub,map_nsmul,map_nsmul,hy,hz,
      smul_comm n q,sub_self,map_zero]
  have hh := sub_eq_zero.mp (small_eq_zero hsize he)
  refine ⟨y,hy,?_⟩
  rw [← nsmul_norm,hh,nsmul_norm]
  exact mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)

lemma improved_return (ha : 0 < (a:ℝ)) (hb : 0 < (b:ℝ)) (hD : 0 < D)
    (hsize : 8*a*D ≤ (b:ℝ)) (hq : (q:ℝ) ≤ 2*D)
    (hqa : q ≤ a) (hna : n ≤ a) (hn : (a:ℝ) ≤ 4*D*n)
    (h₁ : near (q • ξ) 0 (2*(D/b))) (h₂ : near (n • ξ) 0 (2*(D/b))) :
    near (q • ξ) 0 (32*D^3/(a*(b:ℝ))) := by
  have hqr : ((n:ℝ)+q)*(2*(D/b)) < 4 := by
    have hv : (n:ℝ)+q ≤ 2*a := by linarith [(Nat.cast_le (α:=ℝ)).mpr hna, (Nat.cast_le (α:=ℝ)).mpr hqa]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ 2*(D/b)))
    field_simp
    linarith only [hsize,hb]
  obtain ⟨y,hy,hs⟩ := two_short_returns hqr h₁ h₂
  rw [← hy]
  apply near_of_short
  have he : (a:ℝ)*‖y‖ ≤ 4*D*(2*D*(N*(2*(D/b))/4)) := by
    calc
      _ ≤ (4*D*n)*‖y‖ := by gcongr
      _ = 4*D*(n*‖y‖) := by ring
      _ ≤ 4*D*(q*(N*(2*(D/b))/4)) := by gcongr
      _ ≤ _ := by gcongr
  field_simp at he ⊢
  linarith only [he]

lemma inverse {T : ℕ} {s : ℝ} (ha : 4*D ≤ a) (hD : 1 ≤ D) (hb : 0 < (b:ℝ))
    (hsize : 8*a*D ≤ (b:ℝ)) (hd : T.factorial ∣ N) (hk : 2*D ≤ (T:ℝ))
    (hord : 2*D ≤ (T:ℝ)^s) (hgap : 64*D^3/(a*(b:ℝ)) ≤ (T:ℝ)^s/T)
    (h : 117649*(a:ℝ)^6 < (bad a b D ξ).card * D) :
    major T s ⌊(T:ℝ)^s⌋₊ ξ := by
  obtain ⟨q,n,hq,hq',hqa,hna,hn,h₁,h₂⟩ := returns ha hD h
  have hqt : q ≤ T := by exact_mod_cast hq'.trans hk
  have hqd := (Nat.dvd_factorial hq hqt).trans hd
  have hqa' : q ≤ ⌊(T:ℝ)^s⌋₊ := Nat.le_floor (hq'.trans hord)
  obtain ⟨ρ,hρ,hr⟩ := approximate_order hq hqd
    (improved_return (by linarith) hb (by linarith) hsize hq' hqa hna hn h₁ h₂)
  refine ⟨ρ,hρ.trans hqa',fun i => (hr i).trans (le_trans ?_ hgap)⟩
  exact le_of_eq (by ring)

end NineCM.Sparse

end
end
