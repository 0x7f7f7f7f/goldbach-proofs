import Conjectures.Goldbach.AntoQuarticPureSevenAllspaceOddprimeIffConjecture.SparseOuter
import Conjectures.Goldbach.AntoQuarticPureSevenAllspaceOddprimeIffConjecture.Separation
import Conjectures.Goldbach.AntoQuarticPureSevenAllspaceOddprimeIffConjecture.FourierTools
import Conjectures.Goldbach.AntoQuarticPureSevenAllspaceOddprimeIffConjecture.ShiftedSieve
import Conjectures.Goldbach.AntoQuarticPureSevenAllspaceOddprimeIffConjecture.FieldSupply

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the pure quartic seven development of the Goldbach mini-fleet
-- in gb_agoc_cayley_eis_twin_acct1.
-- Adapted from @dhw1225, AntoCubicCosTwoPiNineAllspaceUniversalConjecture
-- (2e79e8c715). Source notices for Seven and Twenty are retained.

section

/-! Coordinate continuity and product geometry for the local Fourier estimates. -/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace Quartic7.Sparse
open Edge Fejer Supply

variable {N : ℕ} [NeZero N]

lemma split_axes (x : Quad) :
    x = ∑ i : Fin 4, Fock.coord4 i x • axisVec i := by
  ext <;> simp [Fin.sum_univ_four,axisVec,Fock.coord4]

lemma norm_coordinate (x : Quad) (i : Fin 4) :
    |(Fock.coord4 i x:ℝ)| ≤ ‖x‖ := Fock.coord4_le.mp le_rfl i

lemma char_gap (ξ ρ : Freq N) (x : Grid N) :
    ‖(ξ-ρ) x - 1‖ = ‖ξ x - ρ x‖ := by
  rw [AddChar.sub_apply',div_sub_one (ρ.val_isUnit _).ne_zero,norm_div,
    AddChar.norm_apply,div_one]

lemma subadd (ξ : Freq N) (x y : Grid N) :
    ‖ξ (x+y) - 1‖ ≤ ‖ξ x-1‖ + ‖ξ y-1‖ := by
  apply (norm_sub_le_norm_sub_add_norm_sub _ (ξ y) _).trans
  rw [← diff_norm,add_sub_cancel_right]

lemma nsmul_gap (ξ : Freq N) (x : Grid N) (m : ℕ) :
    ‖ξ (m • x) - 1‖ ≤ (m:ℝ)*‖ξ x-1‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [succ_nsmul,Nat.cast_succ]
    exact (subadd ξ _ _).trans (by linarith)

lemma zsmul_gap (ξ : Freq N) (x : Grid N) (m : ℤ) :
    ‖ξ (m • x) - 1‖ ≤ |(m:ℝ)| * ‖ξ x-1‖ := by
  rcases Int.eq_nat_or_neg m with ⟨m,rfl|rfl⟩
  · simpa using nsmul_gap ξ x m
  · have hn (y : Grid N) : ‖ξ (-y)-1‖ = ‖ξ y-1‖ := by
      simpa only [zero_sub,AddChar.map_zero_eq_one,norm_sub_rev (1:ℂ)] using diff_norm ξ 0 y
    rw [neg_smul,hn,natCast_zsmul,Int.cast_neg,Int.cast_natCast,abs_neg,Nat.abs_cast]
    exact nsmul_gap ξ x m

lemma char_sum_gap (ξ : Freq N) (s : Finset (Fin 4)) (f : Fin 4 → Grid N) :
    ‖ξ (∑ i ∈ s, f i)-1‖ ≤ ∑ i ∈ s, ‖ξ (f i)-1‖ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s h ih =>
    rw [sum_insert h,sum_insert h]
    exact (subadd _ _ _).trans (add_le_add le_rfl ih)

lemma near_eval {ξ ρ : Freq N} {r : ℝ} (_hr : 0 ≤ r) (h : near ξ ρ r) (x : Quad) :
    ‖ξ (reduce N x)-ρ (reduce N x)‖ ≤ 4*‖x‖*r := by
  rw [← char_gap]
  conv_lhs => rw [split_axes x,map_sum]
  apply (char_sum_gap _ _ _).trans
  calc
    _ ≤ ∑ _i : Fin 4, ‖x‖*r := by
      apply sum_le_sum
      intro i _
      rw [map_zsmul]
      apply (zsmul_gap _ _ _).trans
      rw [char_gap]
      exact mul_le_mul (norm_coordinate x i) (h i) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; push_cast; ring

lemma bound_place (t : ℝ) (x : Quad) (i : Fin 3) :
    ‖arch t i x‖ ≤ width t * ‖x‖ := by
  have hh : ∑ j : Fin 4, ‖arch t i (axisVec j)‖ ≤ width t := by
    unfold width
    exact (single_le_sum (f:=fun k => ∑ j : Fin 4, ‖arch t k (axisVec j)‖)
      (fun _ _ => by positivity) (mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
  conv_lhs => rw [split_axes x,map_sum]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hh (norm_nonneg _))
  rw [sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [map_zsmul]
  apply (norm_zsmul_le _ _).trans
  rw [Int.norm_eq_abs,mul_comm]
  exact mul_le_mul_of_nonneg_left (norm_coordinate x j) (norm_nonneg _)

structure Geometry (t K : ℝ) : Prop where
  large : 1 ≤ K
  mul : ∀ x y : Quad, ‖prod x y‖ ≤ K*‖x‖*‖y‖
  inv : ∀ (a : ℝ) (x y : Quad), 0 < a → (∀ i, a ≤ ‖arch t i x‖) →
    a*‖y‖ ≤ K*‖prod x y‖

lemma geometry {t : ℝ} (r : Root t) : ∃ K : ℝ, Geometry t K := by
  let K := 1+distortion t*width t*(1+width t)
  have hu := width_pos t
  have hv := distortion_pos t
  refine ⟨K,by unfold K; exact le_add_of_nonneg_right (by positivity),?_,?_⟩
  · intro x y
    have hx (i : Fin 3) : ‖arch t i (prod x y)‖ ≤
        width t*‖x‖*(width t*‖y‖) := by
      rw [arch_mul r.quart,norm_mul]
      exact mul_le_mul (bound_place _ _ _) (bound_place _ _ _) (norm_nonneg _) (by positivity)
    apply (r.physical_size (by positivity) hx).trans
    calc
      _ = (distortion t * width t * width t)*‖x‖*‖y‖ := by ring
      _ ≤ _ := by gcongr; unfold K; nlinarith [mul_pos hv hu]
  · intro a x y ha h
    have hp (i : Fin 3) :
        ‖arch t i y‖ ≤ width t*‖prod x y‖ / a := by
      rw [le_div_iff₀ ha,mul_comm]
      refine (mul_le_mul_of_nonneg_right (h i)
        (norm_nonneg _)).trans ?_
      rw [← norm_mul,← arch_mul r.quart]
      exact bound_place _ _ _
    apply (mul_le_mul_of_nonneg_left (r.physical_size (by positivity) hp) ha.le).trans
    calc
      _ = distortion t * width t * ‖prod x y‖ := by field_simp
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        unfold K
        nlinarith [mul_pos hv hu,mul_pos (mul_pos hv hu) hu]

end Quartic7.Sparse

end
end

section

/-! A bilinear matrix estimate over an integer modulus.
The row coincidence condition is tested on the single element 1. -/

noncomputable section
open Finset Filter
open scoped Classical BigOperators
namespace Quartic7.Sparse
open Edge Residue

variable {q N : ℕ} [NeZero N]

lemma residue_sum_le {P : Finset Quad} [NeZero q] {U : ℝ}
    (hp : ∀ y : Grid q, (#{x ∈ P | reduce q x = y} : ℝ) ≤ U)
    (g : Grid q → ℝ) (hg : ∀ y, 0 ≤ g y) :
    ∑ x ∈ P, g (reduce q x) ≤ U * ∑ y, g y := by
  rw [← sum_fiberwise P (reduce q) (fun x => g (reduce q x)),mul_sum]
  refine sum_le_sum fun y _ => ?_
  refine le_trans (b := ∑ _x ∈ P.filter (fun x => reduce q x = y), g y) ?_ ?_
  · exact le_of_eq (sum_congr rfl fun x hx => congrArg g (mem_filter.mp hx).2)
  · rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hp y) (hg y)

lemma char_level (χ : Freq N) (x : Grid N) (hχ : addOrderOf χ = N) :
    #{y : Grid N | χ (x-y) = 1} = N^3 := by
  have hk (y : Grid N) :
      ∑ j ∈ range N, (j • χ) (x-y) = if χ (x-y) = 1 then (N:ℂ) else 0 := by
    simp only [AddChar.nsmul_apply]
    by_cases he : χ (x-y) = 1
    · simp [he]
    rw [ite_eq_right he]
    have hz : χ (x-y) ^ N = 1 := by
      rw [← AddChar.map_nsmul_eq_pow]
      exact (annihilates_iff χ N).mp hχ.dvd _
    exact (mul_eq_zero.mp ((geom_sum_mul (χ (x-y)) N).trans
      (sub_eq_zero.mpr hz))).resolve_right (sub_ne_zero.mpr he)
  have hpos := NeZero.pos N
  have htot : (#{y : Grid N | χ (x-y) = 1} : ℂ)*N = (N:ℂ)^4 := by
    calc
      _ = ∑ y : Grid N, if χ (x-y) = 1 then (N:ℂ) else 0 := by
        rw [← sum_filter,sum_const,nsmul_eq_mul]
      _ = ∑ j ∈ range N, ∑ y : Grid N, (j • χ) (x-y) := by
        simp_rw [← hk]
        rw [sum_comm]
      _ = _ := by
        rw [sum_eq_single_of_mem 0 (mem_range.mpr hpos)]
        · simp
          ring
        intro j hj hj'
        have hz : j • χ ≠ 0 := by
          rw [Ne,← addOrderOf_dvd_iff_nsmul_eq_zero,hχ]
          exact fun hd => Nat.not_le_of_gt (mem_range.mp hj) (Nat.le_of_dvd
            (Nat.pos_of_ne_zero hj') hd)
        exact (Equiv.sum_comp (Equiv.subLeft x) (j • χ)).trans
          (AddChar.sum_eq_zero_iff_ne_zero.mpr hz)
  have hreal : #{y : Grid N | χ (x-y) = 1} * N = N^4 := by exact_mod_cast htot
  exact Nat.eq_of_mul_eq_mul_right hpos (hreal.trans (pow_succ N 3))

omit [NeZero N] in
lemma period_mul {ξ : Freq N} (hξ : addOrderOf ξ ∣ q) {x y : Quad}
    (he : reduce q x = reduce q y) (v : Quad) :
    line ξ v x = line ξ v y := by
  have hr : res (Supply.level q) x = res (Supply.level q) y := (res_eq _ _ _).mpr ((reduce_eq _ _ _).mp he)
  apply period_same hξ
  rw [reduce_eq, ← res_eq,res_mul,res_mul,hr]

variable [NeZero q] {ξ : Freq N} {A B : Finset Quad} {U V : ℝ}

lemma kernel_rational (hξ : addOrderOf ξ ∣ q) (x : Quad) :
    ‖kernel ξ univ (lift (N:=q)) x‖ ≤
      if factor ξ hξ (reduce q x) = 1 then (q:ℝ)^4 else 0 := by
  rw [factor_eval hξ]
  split_ifs with hx
  · simpa only [card_univ,grid_card,Nat.cast_pow] using
      kernel_norm ξ univ (lift (N:=q)) x
  have hv (y : Grid q) :
      line ξ x (lift (y+reduce q one)) = line ξ x (lift y)*ξ (reduce N x) := by
    have he : reduce q (lift (y+reduce q one)) = reduce q (lift y + one) := by
      rw [lift_eq,map_add,lift_eq]
    rw [period_mul hξ he,AddChar.map_add_eq_mul,line_eval ξ x one,prod_comm x one,one_prod]
  have hs : kernel ξ univ (lift (N:=q)) x * ξ (reduce N x) =
      kernel ξ univ (lift (N:=q)) x := by
    unfold kernel
    rw [sum_mul]
    simp_rw [← hv]
    exact Equiv.sum_comp (Equiv.addRight (reduce q one)) (fun y => line ξ x (lift y))
  have hz := (mul_eq_zero.mp ((mul_sub_one _ _).trans (sub_eq_zero.mpr hs))).resolve_right
    (sub_ne_zero.mpr hx)
  rw [hz,norm_zero]

lemma rational_row (hξ : addOrderOf ξ = q)
    (hA : ∀ y : Grid q, (#{x ∈ A | reduce q x = y} : ℝ) ≤ U) (x : Quad) :
    ∑ z ∈ A, ‖kernel ξ univ (lift (N:=q)) (x-z)‖ ≤ U * (q:ℝ)^7 := by
  let χ := factor ξ hξ.dvd
  let g (y : Grid q) : ℝ := if χ (reduce q x - y) = 1 then (q:ℝ)^4 else 0
  have hg (y : Grid q) : 0 ≤ g y := by unfold g; split <;> positivity
  have hc : ∑ y : Grid q, g y = (q:ℝ)^7 := by
    unfold g
    rw [← sum_filter,sum_const,nsmul_eq_mul,char_level χ _
      ((factor_order hξ.dvd).trans hξ),Nat.cast_pow]
    ring
  refine le_trans ?_ ((residue_sum_le hA g hg).trans_eq (congrArg (U*·) hc))
  refine sum_le_sum fun z _ => ?_
  simpa only [g,χ,map_sub] using kernel_rational hξ.dvd (x-z)

lemma rational_bilinear (hξ : addOrderOf ξ = q)
    (hA : ∀ y : Grid q, (#{x ∈ A | reduce q x = y} : ℝ) ≤ U)
    (hB : ∀ y : Grid q, (#{x ∈ B | reduce q x = y} : ℝ) ≤ V)
    (hV : 0 ≤ V) :
    ‖∑ x ∈ A, ∑ y ∈ B, ξ (reduce N (prod x y))‖^2 ≤
      B.card * (V * (A.card * (U * (q:ℝ)^7))) := by
  let g (y : Grid q) := ‖window ξ A (lift y)‖^2
  have he (y : Quad) : g (reduce q y) = ‖window ξ A y‖^2 := by
    unfold g window
    rw [sum_congr (s₁:=A) (s₂:=A) rfl (fun x _ => period_mul hξ.dvd (lift_eq (reduce q y)) x)]
  apply (bilinear_sq _ _ _).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  simp_rw [← he]
  exact (residue_sum_le hB g (fun _ => sq_nonneg _)).trans
    (mul_le_mul_of_nonneg_left (row_estimate ξ A univ lift
      (fun x _ => rational_row hξ hA x)) hV)

end Quartic7.Sparse

end
end

section

/-! The coarse sieve input in the form needed by the local bilinear estimate. -/
noncomputable section
open Finset Filter Real
open scoped Classical BigOperators
namespace Quartic7.Sparse
open Edge Supply

def Coarse (J : ℝ) (T : ℕ) : Prop :=
  ∀ m : ℕ, 1 ≤ m → (m:ℝ) ≤ (T:ℝ)^(0.01:ℝ) →
    ∀ H : ℝ, (T:ℝ)^(0.3:ℝ) ≤ H → H ≤ T →
      ∀ (c : Quad) (r : Grid m) (P : Finset Quad),
        (∀ x ∈ P, ‖x-c‖ ≤ H ∧ (nval x).Prime ∧ (T:ℝ)^(0.1:ℝ) < nval x ∧ reduce m x = r) →
        P.card * log T ≤ J * (H/m)^4 * (m:ℝ)^(0.01:ℝ)

structure Cluster (T : ℕ) (H : ℝ) (P : Finset Quad) : Prop where
  side : (T:ℝ)^(0.3:ℝ) ≤ H
  small : H ≤ T
  bound : ∃ c : Quad, ∀ x ∈ P, ‖x-c‖ ≤ H
  prime : ∀ x ∈ P, good x ∧ (T:ℝ)^(0.1:ℝ) < nval x

def countPrice (J : ℝ) (T : ℕ) (H : ℝ) := J * H^4 / log T

variable {T q N : ℕ} {J H U V : ℝ} {P A B : Finset Quad}

lemma Coarse.count (h : Coarse J T) (ht : 1 < (T:ℝ)) (hP : Cluster T H P) :
    (P.card:ℝ) ≤ countPrice J T H := by
  obtain ⟨c,hc⟩ := hP.bound
  have hh := h 1 le_rfl (by simpa using one_le_rpow ht.le (by norm_num : (0:ℝ) ≤ 0.01))
    H hP.side hP.small c 0 P (fun x hx =>
      ⟨hc x hx,(hP.prime x hx).1,(hP.prime x hx).2,Subsingleton.elim _ _⟩)
  rw [countPrice,le_div_iff₀ (log_pos ht)]
  simpa using hh

lemma Coarse.fibre (h : Coarse J T) (ht : 1 < (T:ℝ)) (hP : Cluster T H P)
    (hq : 1 ≤ q) (hq' : (q:ℝ) ≤ (T:ℝ)^(0.01:ℝ)) (y : Grid q) :
    (#{x ∈ P | reduce q x = y}:ℝ) ≤ countPrice J T H * (q:ℝ)^(-3.99:ℝ) := by
  obtain ⟨c,hc⟩ := hP.bound
  let S := P.filter fun x => reduce q x = y
  have hh := h q hq hq' H hP.side hP.small c y S (fun x hx =>
    ⟨hc x (mem_filter.mp hx).1,(hP.prime x (mem_filter.mp hx).1).1,
     (hP.prime x (mem_filter.mp hx).1).2,(mem_filter.mp hx).2⟩)
  have hp : 0 < (q:ℝ) := by exact_mod_cast hq
  rw [countPrice,div_mul_eq_mul_div,le_div_iff₀ (log_pos ht)]
  refine hh.trans_eq ?_
  rw [show (-3.99:ℝ) = 0.01 - 4 by norm_num,rpow_sub hp,
    show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,rpow_natCast]
  ring

private lemma cost_power (U V : ℝ) (hq : 1 ≤ (q:ℝ)) :
    V * (V*(q:ℝ)^(-3.99:ℝ) * (U * (U*(q:ℝ)^(-3.99:ℝ) * (q:ℝ)^7))) ≤
      (U * V * (q:ℝ)^(-0.25:ℝ))^2 := by
  have hq' : 0 < (q:ℝ) := zero_lt_one.trans_le hq
  have hh : (q:ℝ)^(-3.99:ℝ) * (q:ℝ)^(-3.99:ℝ) * (q:ℝ)^7 ≤ ((q:ℝ)^(-0.25:ℝ))^2 := by
    rw [← rpow_natCast (q:ℝ) 7,← rpow_add hq',← rpow_add hq',
      sq,← rpow_add hq']
    exact rpow_le_rpow_of_exponent_le hq (by norm_num)
  convert mul_le_mul_of_nonneg_left hh (sq_nonneg (U*V)) using 1 <;> ring

lemma Coarse.bilinear (h : Coarse J T) (ht : 1 < (T:ℝ))
    (hA : Cluster T U A) (hB : Cluster T V B) [NeZero N]
    (ξ : Freq N) (he : addOrderOf ξ = q) (hq : (q:ℝ) ≤ (T:ℝ)^(0.01:ℝ)) :
    ‖∑ x ∈ A, ∑ y ∈ B, ξ (reduce N (prod x y))‖ ≤
      countPrice J T U * countPrice J T V * (q:ℝ)^(-0.25:ℝ) := by
  have hp : 1 ≤ q := he ▸ addOrderOf_pos ξ
  have : NeZero q := ⟨Nat.ne_of_gt hp⟩
  have ha := h.count ht hA
  have hb := h.count ht hB
  have hu := (Nat.cast_nonneg _).trans ha
  have hv := (Nat.cast_nonneg _).trans hb
  apply le_of_sq_le_sq _ (by positivity)
  have hh := rational_bilinear he (h.fibre ht hA hp hq) (h.fibre ht hB hp hq)
    (by positivity)
  refine hh.trans (le_trans ?_ (cost_power (countPrice J T U) (countPrice J T V) (by exact_mod_cast hp : 1 ≤ (q:ℝ))))
  gcongr

end Quartic7.Sparse

end
end

section

/-! Exact averaging over translates of short boxes.
Each point of a window belongs to the same number of translates. -/

noncomputable section
open Finset Filter Real
open scoped Classical BigOperators
namespace Quartic7.Sparse
open Edge Supply

def cell (P : Finset Quad) (U : ℝ) (c : Quad) := P.filter fun x => ‖x-c‖ ≤ U

def anchors (C a : ℝ) := box4 ((C+1)*a)

variable {T : ℕ} {a b C J U V : ℝ} {P A B : Finset Quad}

lemma box_lower (hU : 0 ≤ U) : U^4 ≤ ((box4 U).card:ℝ) := by
  rw [box_card hU]
  have hf : (0:ℝ) ≤ ⌊U⌋ := by exact_mod_cast Int.floor_nonneg.mpr hU
  exact pow_le_pow_left₀ hU (by linarith [Int.lt_floor_add_one U]) 4

lemma box_upper (hU : 1 ≤ U) : ((box4 U).card:ℝ) ≤ (3*U)^4 := by
  rw [box_card (by linarith)]
  have hf : (0:ℝ) ≤ ⌊U⌋ := by exact_mod_cast Int.floor_nonneg.mpr (by linarith : 0 ≤ U)
  exact pow_le_pow_left₀ (by positivity) (by linarith [Int.floor_le U]) 4

lemma anchor_count {x : Quad} (hx : ‖x‖ ≤ C*a) (hu : U ≤ a) :
    #{c ∈ anchors C a | ‖x-c‖ ≤ U} = (box4 U).card := by
  refine card_bij (fun c _ => x-c) (fun _ hc => box_mem.mpr (mem_filter.mp hc).2)
    (fun _ _ _ _ h => sub_right_injective h) ?_
  intro y hy
  have hh : ‖x-y‖ ≤ (C+1)*a := (norm_sub_le _ _).trans (by
    linarith [box_mem.mp hy])
  exact ⟨x-y,mem_filter.mpr ⟨box_mem.mpr hh,by rw [sub_sub_cancel]; exact box_mem.mp hy⟩,
    sub_sub_cancel x y⟩

lemma Sample.resample (hP : Sample T C a P) (hu : U ≤ a) (f : Quad → ℂ) :
    ∑ c ∈ anchors C a, ∑ x ∈ cell P U c, f x = ((box4 U).card:ℂ)*∑ x ∈ P, f x := by
  simp only [cell,sum_filter]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun x hx => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,anchor_count (hP.small x hx) hu]

lemma reblock (hA : Sample T C a A) (hB : Sample T C b B) (hu : U ≤ a) (hv : V ≤ b)
    (f : Quad → Quad → ℂ) :
    ∑ c ∈ anchors C a, ∑ d ∈ anchors C b, ∑ x ∈ cell A U c, ∑ y ∈ cell B V d, f x y =
    ((box4 U).card:ℂ) * (box4 V).card * ∑ x ∈ A, ∑ y ∈ B, f x y := by
  calc
    _ = ∑ c ∈ anchors C a, ∑ x ∈ cell A U c, ((box4 V).card:ℂ) * ∑ y ∈ B, f x y := by
      refine sum_congr rfl fun c _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun x _ => hB.resample hv (f x)
    _ = _ := by
      rw [hA.resample hu,mul_assoc,← mul_sum]

lemma Sample.cluster (hA : Sample T C a A) (hl : (T:ℝ)^(0.3:ℝ) ≤ U)
    (hh : U ≤ T) (c : Quad) : Cluster T U (cell A U c) :=
  ⟨hl,hh,⟨c,fun _ hx => (mem_filter.mp hx).2⟩,fun x hx => hA.prime x (mem_filter.mp hx).1⟩

def overhead (C J : ℝ) := (3*(C+1))^4 * J * C

lemma Sample.overhead (hP : Sample T C a P) (ht : 1 < (T:ℝ)) (hC : 0 < C) (hJ : 0 < J)
    (hU : 0 ≤ U) :
    (anchors C a).card * countPrice J T U ≤
      Sparse.overhead C J * P.card * (box4 U).card := by
  have ha := hP.one_le ht.le
  have hl := log_pos ht
  have hc := box_upper (show 1 ≤ (C+1)*a by nlinarith)
  unfold anchors countPrice Sparse.overhead
  rw [← mul_div_assoc,div_le_iff₀ hl]
  calc
    _ ≤ (3*((C+1)*a))^4 * (J*U^4) := by gcongr
    _ = (3*(C+1))^4 * J * a^4 * U^4 := by ring
    _ ≤ (3*(C+1))^4 * J * (C*log T*P.card) * (box4 U).card := by
      have := hP.dense
      have := box_lower hU
      gcongr
    _ = _ := by ring

end Quartic7.Sparse

end
end

section

/-! Bilinear sums with a weight varying on a longer scale than the cell diameter. -/
noncomputable section
open Finset Filter Real
open scoped Classical BigOperators
namespace Quartic7.Sparse
open Edge Supply

variable {T q N : ℕ} [NeZero N] {C a b J U V M R : ℝ} {A B : Finset Quad}
  {ξ : Freq N} {g : Quad → ℂ}

def weighted (A B : Finset Quad) (ξ : Freq N) (g : Quad → ℂ) : ℂ :=
  𝔼 x ∈ A, 𝔼 y ∈ B, ξ (reduce N (prod x y)) * g (prod x y)

omit [NeZero N] in
lemma weighted_sum (A B : Finset Quad) (ξ : Freq N) (g : Quad → ℂ) :
    (A.card:ℂ)*B.card*weighted A B ξ g =
    ∑ x ∈ A, ∑ y ∈ B, ξ (reduce N (prod x y)) * g (prod x y) := by
  rw [weighted,mul_comm (A.card:ℂ),mul_assoc,card_mul_expect,mul_sum]
  exact sum_congr rfl fun _ _ => card_mul_expect _ _

lemma Coarse.frozen (h : Coarse J T) (ht : 1 < (T:ℝ)) (hA : Cluster T U A)
    (hB : Cluster T V B) (he : addOrderOf ξ = q) (hq : (q:ℝ) ≤ (T:ℝ)^(0.01:ℝ))
    (hR : 0 ≤ R) (hg : ∀ x, ‖g x‖ ≤ M) (w : Quad)
    (hd : ∀ x ∈ A, ∀ y ∈ B, ‖g (prod x y) - g w‖ ≤ R) :
    ‖∑ x ∈ A, ∑ y ∈ B, ξ (reduce N (prod x y))*g (prod x y)‖ ≤
      countPrice J T U * countPrice J T V * (M * (q:ℝ)^(-0.25:ℝ) + R) := by
  have hx := h.count ht hA
  have hy := h.count ht hB
  have hu := (Nat.cast_nonneg _).trans hx
  have hv := (Nat.cast_nonneg _).trans hy
  have hm := (norm_nonneg _).trans (hg w)
  let f (x y : Quad) := ξ (reduce N (prod x y))
  have hsplit :
      (∑ x ∈ A, ∑ y ∈ B, f x y*g (prod x y)) =
        (∑ x ∈ A, ∑ y ∈ B, f x y) * g w +
        ∑ x ∈ A, ∑ y ∈ B, f x y*(g (prod x y)-g w) := by
    simp only [mul_sub,sum_sub_distrib,← sum_mul,add_sub_cancel]
  change ‖∑ x ∈ A, ∑ y ∈ B, f x y*g (prod x y)‖ ≤ _
  rw [hsplit,mul_add]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, mul_comm M,← mul_assoc]
    exact mul_le_mul (h.bilinear ht hA hB ξ he hq) (hg w) (norm_nonneg _) (by positivity)
  · refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _x ∈ A, ∑ _y ∈ B, R := by
        refine sum_le_sum fun x hx' => (norm_sum_le _ _).trans (sum_le_sum fun y hy' => ?_)
        rw [norm_mul,show ‖f x y‖ = 1 from AddChar.norm_apply _ _,one_mul]
        exact hd x hx' y hy'
      _ = (A.card:ℝ)*B.card*R := by rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul hx hy (by positivity) hu) hR

structure Mesh (T : ℕ) (d U : ℝ) : Prop where
  low : (T:ℝ)^(0.3:ℝ) ≤ U
  high : U ≤ T
  inside : U ≤ d

lemma Mesh.pos (h : Mesh T a U) (ht : 1 < (T:ℝ)) : 0 < U :=
  (rpow_pos_of_pos (by linarith) _).trans_le h.low

lemma Coarse.weighted_estimate (h : Coarse J T) (ht : 1 < (T:ℝ)) (hC : 0 < C) (hJ : 0 < J)
    (hA : Sample T C a A) (hB : Sample T C b B) (hu : Mesh T a U) (hv : Mesh T b V)
    (he : addOrderOf ξ = q) (hq : (q:ℝ) ≤ (T:ℝ)^(0.01:ℝ))
    (hR : 0 ≤ R) (hg : ∀ x, ‖g x‖ ≤ M)
    (hd : ∀ c ∈ anchors C a, ∀ d ∈ anchors C b, ∀ x ∈ cell A U c, ∀ y ∈ cell B V d,
       ‖g (prod x y)-g (prod c d)‖ ≤ R) :
    ‖weighted A B ξ g‖ ≤ (overhead C J)^2 * (M * (q:ℝ)^(-0.25:ℝ) + R) := by
  let f (x y : Quad) := ξ (reduce N (prod x y)) * g (prod x y)
  let M' := M * (q:ℝ)^(-0.25:ℝ) + R
  have hp : 0 ≤ M := (norm_nonneg _).trans (hg 0)
  have hm : 0 ≤ M' := by unfold M'; positivity
  have hw := reblock hA hB hu.inside hv.inside f
  have hsum : (∑ x ∈ A, ∑ y ∈ B, f x y) = (A.card:ℂ)*B.card*weighted A B ξ g :=
    (weighted_sum A B ξ g).symm
  rw [hsum] at hw
  have hbound :
      ‖∑ c ∈ anchors C a, ∑ d ∈ anchors C b, ∑ x ∈ cell A U c,
        ∑ y ∈ cell B V d, f x y‖ ≤
      ((anchors C a).card * countPrice J T U) * ((anchors C b).card * countPrice J T V) * M' := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _c ∈ anchors C a, ∑ _d ∈ anchors C b,
          countPrice J T U * countPrice J T V * M' := by
        refine sum_le_sum fun c hc => (norm_sum_le _ _).trans (sum_le_sum fun d hd' => ?_)
        exact h.frozen ht (hA.cluster hu.low hu.high c) (hB.cluster hv.low hv.high d)
          he hq hR hg (prod c d) (hd c hc d hd')
      _ = _ := by rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]; ring
  rw [hw] at hbound
  simp only [norm_mul,Complex.norm_natCast] at hbound
  have hU := hu.pos ht
  have hV := hv.pos ht
  have hL := log_pos ht
  have ha := hA.card_pos ht.le
  have hb := hB.card_pos ht.le
  have h₁ := (pow_pos hU 4).trans_le (box_lower hU.le)
  have h₂ := (pow_pos hV 4).trans_le (box_lower hV.le)
  have h₃ : 0 ≤ (anchors C b).card * countPrice J T V := by unfold countPrice; positivity
  have h₄ : 0 ≤ overhead C J * A.card * (box4 U).card := by unfold overhead; positivity
  have hf := hbound.trans (mul_le_mul_of_nonneg_right (mul_le_mul (hA.overhead ht hC hJ hU.le)
    (hB.overhead ht hC hJ hV.le) h₃ h₄) hm)
  have he' : 0 < ((box4 U).card:ℝ) * (box4 V).card * (A.card * (B.card:ℝ)) := by positivity
  refine (mul_le_mul_iff_right₀ he').mp ?_
  unfold M' at hf
  convert hf using 1 <;> ring

end Quartic7.Sparse

end
end

section

/-! Volume of the neighbourhoods used for major arcs and for resampling. -/

noncomputable section
open Finset Filter
open scoped Classical
namespace Quartic7.Sparse
open Edge Fejer Supply

variable {N : ℕ} [NeZero N]

def ball (ρ : Freq N) (r : ℝ) := univ.filter fun ξ => near ξ ρ r

lemma mem_ball {ξ ρ : Freq N} {r : ℝ} : ξ ∈ ball ρ r ↔ near ξ ρ r :=
  mem_filter.trans (and_iff_right (mem_univ _))

lemma ball_card_le (ρ : Freq N) {r : ℝ} (hr : 0 ≤ r) :
    ((ball ρ r).card : ℝ) ≤ ((N:ℝ)*r/2 + 1)^4 := by
  have hsub : ball ρ r ⊆ (box4 ((N:ℝ)*r/4)).image (fun y => gridDual N (reduce N y)+ρ) := by
    intro ξ hξ
    obtain ⟨y,hy,hs⟩ := near_repr (mem_ball.mp hξ)
    exact mem_image.mpr ⟨y,box_mem.mpr hs,hy⟩
  have hh := (card_le_card hsub).trans card_image_le
  have hc : ((ball ρ r).card:ℝ) ≤ ((box4 ((N:ℝ)*r/4)).card:ℝ) := by exact_mod_cast hh
  rw [box_card (by positivity)] at hc
  refine hc.trans ?_
  have hp : 0 ≤ (⌊(N:ℝ)*r/4⌋:ℝ) := by exact_mod_cast (Int.floor_nonneg.mpr
    (by positivity : 0 ≤ (N:ℝ)*r/4))
  have hx : 2*(⌊(N:ℝ)*r/4⌋:ℝ)+1 ≤ (N:ℝ)*r/2 + 1 := by
    linarith [Int.floor_le ((N:ℝ)*r/4)]
  gcongr

omit [NeZero N] in
lemma grid_inj {R : ℝ} (hR : 2*R < N) : Set.InjOn (reduce N) (↑(box4 R) : Set Quad) := by
  intro x hx y hy he
  apply sub_eq_zero.mp
  exact small_eq_zero ((norm_sub_le _ _).trans_lt
    (by linarith [box_mem.mp hx,box_mem.mp hy])) (by rw [map_sub,he,sub_self])

lemma ball_card_ge (ρ : Freq N) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    ((N:ℝ)*r/8)^4 ≤ ((ball ρ r).card : ℝ) := by
  let d := (N:ℝ)*r/8
  have hp : 0 ≤ d := by unfold d; positivity
  have hs : 2*d < N := by
    have hn : (0:ℝ) < N := by exact_mod_cast NeZero.pos N
    unfold d
    linarith [mul_le_mul_of_nonneg_left hr' hn.le]
  have hc : (box4 d).card ≤ (ball ρ r).card := by
    refine card_le_card_of_injOn (fun y => gridDual N (reduce N y) + ρ) ?_ ?_
    · intro y hy
      exact mem_ball.mpr (near_move (near_of_short (by
        have := box_mem.mp hy
        unfold d at this
        linarith)))
    · intro x hx y hy he
      exact grid_inj hs hx hy (dual_inj (add_right_cancel he))
  have hc' : ((box4 d).card:ℝ) ≤ (ball ρ r).card := by exact_mod_cast hc
  rw [box_card hp] at hc'
  have hf : 0 ≤ (⌊d⌋:ℝ) := by exact_mod_cast Int.floor_nonneg.mpr hp
  have hx : d ≤ 2*(⌊d⌋:ℝ)+1 := by linarith [Int.lt_floor_add_one d]
  exact le_trans (pow_le_pow_left₀ hp hx 4) hc'

lemma major_card_bound {T Q : ℕ} {b : ℝ} (hT : 1 ≤ T) (hb : 0 < b)
    (hN : T ≤ N) :
    (#{ξ : Freq N | major T b Q ξ} : ℝ) ≤
      (Q.factorial:ℝ)^4 * 16 * ((N:ℝ)*(T:ℝ)^b/T)^4 := by
  let S := univ.filter fun ρ : Freq N => addOrderOf ρ ≤ Q
  let r := (T:ℝ)^b/T
  have hS : S.card ≤ Q.factorial^4 := order_bound Q
  have hsub : (univ.filter fun ξ : Freq N => major T b Q ξ) ⊆ S.biUnion (fun ρ => ball ρ r) := by
    intro ξ hξ
    obtain ⟨ρ,hq,hr⟩ := (mem_filter.mp hξ).2
    exact mem_biUnion.mpr ⟨ρ,mem_filter.mpr ⟨mem_univ _,hq⟩,mem_ball.mpr hr⟩
  have hcard := (card_le_card hsub).trans card_biUnion_le
  have hh : (#{ξ : Freq N | major T b Q ξ} : ℝ) ≤ ∑ ρ ∈ S, ((ball ρ r).card : ℝ) :=
    by exact_mod_cast hcard
  have hs' : (S.card:ℝ) ≤ (Q.factorial:ℝ)^4 := by exact_mod_cast hS
  have ht : (1:ℝ) ≤ T := by exact_mod_cast hT
  have hp := Real.one_le_rpow ht hb.le
  have hx : 1 ≤ (N:ℝ)*r := by
    unfold r
    rw [← mul_div_assoc,le_div_iff₀ (by linarith : (0:ℝ) < T)]
    have hn : (T:ℝ) ≤ N := by exact_mod_cast hN
    nlinarith
  have hr : 0 ≤ r := by unfold r; positivity
  calc
    _ ≤ ∑ ρ ∈ S, ((N:ℝ)*r/2 + 1)^4 :=
      hh.trans (sum_le_sum fun ρ _ => ball_card_le ρ hr)
    _ = (S.card:ℝ) * ((N:ℝ)*r/2 + 1)^4 := by rw [sum_const,nsmul_eq_mul]
    _ ≤ (Q.factorial:ℝ)^4 * (2*((N:ℝ)*r))^4 := by gcongr; linarith
    _ = _ := by unfold r; ring

theorem major_card (Q : ℕ) (b : ℝ) (hb : 0 < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℕ in atTop, ∀ (N : ℕ) [NeZero N],
      32*T < N → T.factorial ∣ N →
      (#{ξ : Freq N | major T b Q ξ} : ℝ) ≤ C * ((N:ℝ)*(T:ℝ)^b/T)^4 := by
  have hp := Nat.factorial_pos Q
  refine ⟨(Q.factorial:ℝ)^4 * 16,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1] with T hT
  intro N hn hN _
  exact major_card_bound hT hb (by omega)

end Quartic7.Sparse

end
end

section

/-! A positive box average in physical space is bounded below on its dual arc.
It moves a slowly varying weight to the physical side while preserving mass. -/
noncomputable section
open Finset Filter Real
open scoped Classical BigOperators ComplexConjugate
namespace Quartic7.Sparse
open Edge Supply Fejer

variable {T H N : ℕ} [NeZero N] {g : Grid N → ℂ} {A B : Finset Quad}
  {r : ℝ} {ξ ρ : Freq N}

def smoothed (H : ℕ) (g : Grid N → ℂ) (d : Quad) : ℂ :=
  𝔼 w ∈ box4 H, g (reduce N (d+w))

def localWave (A B : Finset Quad) (H : ℕ) (ρ : Freq N) (y : Grid N) : ℂ :=
  𝔼 x ∈ A, 𝔼 z ∈ B, ρ (reduce N (prod x z)) *
    (𝔼 w ∈ box4 H, if reduce N (prod x z+w) = y then (1:ℂ) else 0)

omit [NeZero N] in
lemma smoothed_one (H : ℕ) (hg : ∀ y, ‖g y‖ ≤ 1) (d : Quad) :
    ‖smoothed H g d‖ ≤ 1 :=
  (norm_expect_le_avg _ _).trans (expect_le (Fock.box_nonempty H) fun _ _ => hg _)

omit [NeZero N] in
lemma smoothed_lip (H : ℕ) (hg : ∀ y, ‖g y‖ ≤ 1) (d e : Quad) :
    ‖smoothed H g d - smoothed H g e‖ ≤ 16*‖d-e‖/(2*H+1) := by
  let f (x : Quad) := g (reduce N (e+x))
  have hs := Fock.sum_shift (box4 H) (d-e) (g:=f) (fun x => hg _)
  have he (x : Quad) : f (x+(d-e)) = g (reduce N (d+x)) := by
    unfold f
    rw [show e+(x+(d-e)) = d+x by abel]
  simp_rw [he] at hs
  rw [smoothed,smoothed,expect_eq_sum_div_card,expect_eq_sum_div_card,
    ← sub_div,norm_div,Complex.norm_natCast,Fock.box_card_nat]
  apply (div_le_div_of_nonneg_right hs (by positivity)).trans
  calc
    _ ≤ (16*‖d-e‖*(2*H+1)^3)/(2*H+1)^4 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith only [Fock.overlap_le H (d:=d-e) le_rfl]
    _ = _ := by field_simp

lemma localWave_pair (A B : Finset Quad) (H : ℕ) (ρ : Freq N) (g : Grid N → ℂ) :
    (∑ y, localWave A B H ρ y * g y) = weighted A B ρ (smoothed H g) := by
  simp only [localWave,weighted,expect_mul]
  rw [← expect_sum_comm]
  refine expect_congr rfl fun x _ => ?_
  rw [← expect_sum_comm]
  refine expect_congr rfl fun z _ => ?_
  simp only [mul_assoc,expect_mul,← mul_sum,← expect_sum_comm]
  simp [ite_mul,smoothed]

lemma localWave_fourier (A B : Finset Quad) (H : ℕ) (ρ ξ : Freq N) :
    Fejer.wave (localWave A B H ρ) ξ =
    signal A B (ρ+ξ) * (𝔼 w ∈ box4 H, ξ (reduce N w)) := by
  rw [Fejer.wave,localWave_pair]
  simp only [weighted,smoothed,map_add,AddChar.map_add_eq_mul,signal,
    ← mul_expect,expect_mul,AddChar.add_apply,mul_assoc]

lemma smooth_lower (h : near ξ 0 r) (hr : 0 ≤ r) (hh : 4*H*r ≤ 1/2) :
    1/2 ≤ ‖𝔼 w ∈ box4 H, ξ (reduce N w)‖ := by
  have hs : ‖(𝔼 w ∈ box4 H, ξ (reduce N w)) - 1‖ ≤ 1/2 := by
    rw [← expect_const (Fock.box_nonempty H) (1:ℂ),← expect_sub_distrib]
    apply (norm_expect_le_avg _ _).trans
    refine expect_le (Fock.box_nonempty H) fun w hw => ?_
    have hw' := near_eval hr h w
    rw [AddChar.zero_apply] at hw'
    exact hw'.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (box_mem.mp hw) (by norm_num : (0:ℝ) ≤ 4)) hr).trans hh)
  have hl := norm_sub_norm_le (1:ℂ) (𝔼 w ∈ box4 H, ξ (reduce N w))
  rw [show ‖(1:ℂ)‖ = 1 by simp,norm_sub_rev] at hl
  linarith

lemma arc_energy (T : ℕ) (A B : Finset Quad) (ρ : Freq N) (hr : 0 ≤ r)
    (hh : 4*H*r ≤ 1/2) :
    energy T (ball ρ r) (signal A B) ≤ 4*(T:ℝ)^4*∑ y, ‖localWave A B H ρ y‖^2 := by
  have he : (𝔼 ξ : Freq N, if ξ ∈ ball ρ r then ‖signal A B ξ‖^2 else 0) =
      𝔼 ξ : Freq N, if ρ+ξ ∈ ball ρ r then ‖signal A B (ρ+ξ)‖^2 else 0 :=
    (Fintype.expect_equiv (Equiv.addLeft ρ)
      (fun ξ : Freq N => if ρ+ξ ∈ ball ρ r then ‖signal A B (ρ+ξ)‖^2 else 0)
      (fun ξ : Freq N => if ξ ∈ ball ρ r then ‖signal A B ξ‖^2 else (0:ℝ)) (by intro ξ; rfl)).symm
  rw [energy,he,← wave_parseval,mul_comm 4,mul_assoc]
  conv_rhs => rhs; rw [mul_expect]
  refine mul_le_mul_of_nonneg_left (expect_le_expect fun ξ _ => ?_) (by positivity)
  rw [localWave_fourier]
  by_cases h : ρ+ξ ∈ ball ρ r
  · rw [ite_eq_left h,norm_mul,mul_pow]
    rw [mem_ball,near_shift,add_sub_cancel_left] at h
    have hi := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) (smooth_lower h hr hh) 2
    linarith only [mul_le_mul_of_nonneg_left hi (sq_nonneg ‖signal A B (ρ+ξ)‖)]
  rw [ite_eq_right h]
  positivity

lemma dual_l2 {F : Grid N → ℂ} {M R : ℝ} (hm : 0 < M) (hf : ∀ y, ‖F y‖ ≤ M)
    (hg : ∀ g : Grid N → ℂ, (∀ y, ‖g y‖ ≤ 1) → ‖∑ y, F y*g y‖ ≤ R) :
    (∑ y, ‖F y‖^2) ≤ M * R := by
  have he (y : Grid N) : ‖conj (F y)/(M:ℂ)‖ ≤ 1 := by
    rw [norm_div,RCLike.norm_conj,Complex.norm_real,Real.norm_of_nonneg hm.le]
    exact (div_le_one hm).mpr (hf y)
  have hs := hg _ he
  simp only [← mul_div_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    ← sum_div,← Complex.ofReal_sum,norm_div,Complex.norm_real,Real.norm_of_nonneg hm.le,
    Real.norm_of_nonneg (sum_nonneg (fun _ _ => sq_nonneg _))] at hs
  rw [mul_comm]
  exact (div_le_iff₀ hm).mp hs

end Quartic7.Sparse

end
end

section

/-! Twisted mass on a physical box, estimated in duality against a bounded test.
We retain a power of the additive order using small cells before smoothing. -/

noncomputable section
open Finset Filter Real
open scoped Classical BigOperators
namespace Quartic7.Sparse
open Edge Supply

variable {t a b C J K : ℝ} {T H N q : ℕ} [NeZero N]
  {A B : Finset Quad} {g : Grid N → ℂ} {ρ : Freq N}

lemma sample_mesh (hT : 1 < (T:ℝ)) (he : a*b=T) (ha : Sample T C a A)
    (hb : Sample T C b B) : Mesh T a (a/(T:ℝ)^(0.02:ℝ)) := by
  have hp := ha.pos hT.le
  have hi := div_le_self hp.le (one_le_rpow hT.le (by norm_num : (0:ℝ) ≤ 0.02))
  have ht : 0 < (T:ℝ) := by linarith
  refine ⟨?_, hi.trans ?_, hi⟩
  · rw [le_div_iff₀ (by positivity),← rpow_add ht]
    exact (rpow_le_rpow_of_exponent_le hT.le (by norm_num : (0.3:ℝ)+0.02 ≤ 0.405)).trans ha.large
  · exact (le_mul_of_one_le_right hp.le (hb.one_le hT.le)).trans he.le

lemma mesh_product (hk : Geometry t K) (hT : 1 < (T:ℝ)) (he : a*b=T)
    (ha : Sample T C a A) (hb : Sample T C b B)
    {c d x y : Quad} (hc : c ∈ anchors C a)
    (hx : x ∈ cell A (a/(T:ℝ)^(0.02:ℝ)) c) (hy : y ∈ cell B (b/(T:ℝ)^(0.02:ℝ)) d) :
    ‖prod x y - prod c d‖ ≤ K*(2*C+1)*(T:ℝ)^(0.98:ℝ) := by
  have hp := ha.pos hT.le
  have hq := hb.pos hT.le
  have hk' : 0 < K := lt_of_lt_of_le zero_lt_one hk.large
  have ht : 0 < (T:ℝ) := by linarith
  have hxe := (mem_filter.mp hx).2
  have hye := (mem_filter.mp hy).2
  have hys := hb.small y (mem_filter.mp hy).1
  have hcs := box_mem.mp hc
  have hw : prod x y-prod c d = prod (x-c) y+prod c (y-d) := by
    rw [prod_comm (x-c),prod_sub,prod_sub,prod_comm y x,prod_comm y c]
    abel
  rw [hw]
  refine (norm_add_le _ _).trans ((add_le_add (hk.mul _ _) (hk.mul _ _)).trans ?_)
  calc
    _ ≤ K * (a/(T:ℝ)^(0.02:ℝ)) * (C*b) + K * ((C+1)*a) * (b/(T:ℝ)^(0.02:ℝ)) := by
      have := (norm_nonneg _).trans hcs
      gcongr
    _ = K*(2*C+1) * (a*b/(T:ℝ)^(0.02:ℝ)) := by ring
    _ = _ := by rw [he,show (0.98:ℝ) = 1-0.02 by norm_num,rpow_sub ht,rpow_one]

lemma order_vs_scale (hT : 1 < (T:ℝ)) (hh : (T:ℝ)^(0.99:ℝ) ≤ H)
    (hq : 0 < (q:ℝ)) (hq' : (q:ℝ) ≤ (T:ℝ)^(0.01:ℝ)) :
    (T:ℝ)^(0.98:ℝ) ≤ (q:ℝ)^(-0.25:ℝ)*(2*H+1) := by
  have ht : 0 < (T:ℝ) := by linarith
  calc
    _ ≤ (T:ℝ)^((0.01:ℝ)*(-0.25)+0.99) := rpow_le_rpow_of_exponent_le hT.le (by norm_num)
    _ = ((T:ℝ)^(0.01:ℝ))^(-0.25:ℝ)*(T:ℝ)^(0.99:ℝ) := by rw [rpow_add ht,rpow_mul ht.le]
    _ ≤ _ := mul_le_mul (rpow_le_rpow_of_nonpos hq hq' (by norm_num))
      (hh.trans (by linarith [Nat.cast_nonneg (α:=ℝ) H])) (by positivity) (by positivity)

def localPrice (C J K : ℝ) := (overhead C J)^2 * (1+16*K*(2*C+1))

lemma Coarse.local_test (h : Coarse J T) (hk : Geometry t K) (hT : 1 < (T:ℝ))
    (hC : 0 < C) (hJ : 0 < J) (he : a*b=T) (ha : Sample T C a A) (hb : Sample T C b B)
    (hh : (T:ℝ)^(0.99:ℝ) ≤ H) (heq : addOrderOf ρ = q) (hq : (q:ℝ) ≤ (T:ℝ)^(0.01:ℝ))
    (hg : ∀ y, ‖g y‖ ≤ 1) :
    ‖∑ y, localWave A B H ρ y * g y‖ ≤ localPrice C J K * (q:ℝ)^(-0.25:ℝ) := by
  have hp : 0 < (q:ℝ) := by exact_mod_cast heq ▸ addOrderOf_pos ρ
  have hk' : 0 < K := lt_of_lt_of_le zero_lt_one hk.large
  have hu := sample_mesh hT he ha hb
  have hv := sample_mesh hT ((mul_comm _ _).trans he) hb ha
  rw [localWave_pair]
  refine le_trans (h.weighted_estimate hT hC hJ ha hb hu hv heq hq
    (R:=16*K*(2*C+1)*(q:ℝ)^(-0.25:ℝ)) (by positivity) (smoothed_one H hg) ?_) ?_
  case refine_2 => exact le_of_eq (by unfold localPrice; ring)
  intro c hc d _ x hx y hy
  refine (smoothed_lip _ hg _ _).trans ?_
  rw [div_le_iff₀ (by positivity)]
  refine le_trans (mul_le_mul_of_nonneg_left (mesh_product hk hT he ha hb hc hx hy)
    (by norm_num : (0:ℝ) ≤ 16)) ?_
  have hs := order_vs_scale hT hh hp hq
  convert mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 16*K*(2*C+1)) using 1 <;> ring

end Quartic7.Sparse

end
end

section

/-! Pointwise control after smoothing. Inverting multiplication by the first
factor confines the second to a short box where the sieve is uniform. -/
noncomputable section
open Finset Filter Real
open scoped Classical BigOperators
namespace Quartic7.Sparse
open Edge Supply Fejer

variable {t a b C J K : ℝ} {T H N q : ℕ} [NeZero N]
  {A B : Finset Quad} {x : Quad} {ρ : Freq N}

def hits (B : Finset Quad) (x : Quad) (H : ℕ) (y : Grid N) :=
  B.filter fun z => ∃ w ∈ box4 H, reduce N (prod x z+w) = y

lemma local_hits (hn : 2*(H:ℝ) < N) (B : Finset Quad) (ρ : Freq N) (x : Quad)
    (y : Grid N) :
    ‖𝔼 z ∈ B, ρ (reduce N (prod x z)) *
      (𝔼 w ∈ box4 H, if reduce N (prod x z+w) = y then (1:ℂ) else 0)‖ ≤
      ((hits B x H y).card:ℝ) / (box4 H).card / B.card := by
  rw [expect_eq_sum_div_card,norm_div,Complex.norm_natCast]
  refine div_le_div_of_nonneg_right ((norm_sum_le _ _).trans ?_) (by positivity)
  unfold hits
  rw [card_filter,Nat.cast_sum,sum_div]
  refine sum_le_sum fun z _ => ?_
  rw [norm_mul,AddChar.norm_apply,one_mul,expect_eq_sum_div_card,← sum_filter,
    sum_const,nsmul_eq_mul,mul_one,norm_div,Complex.norm_natCast,Complex.norm_natCast]
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (by positivity)
  split_ifs with h
  · refine card_le_one.mpr fun u hu v hv => grid_inj hn (mem_filter.mp hu).1
      (mem_filter.mp hv).1 ?_
    have he := (mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm
    rwa [map_add,map_add,add_right_inj] at he
  · simp only [nonpos_iff_eq_zero,card_eq_zero,eq_empty_iff_forall_notMem,mem_filter]
    exact fun w hw => h ⟨w,hw.1,hw.2⟩

omit [NeZero N] in
lemma hits_cluster (hk : Geometry t K) (hT : 1 < (T:ℝ)) (hC : 0 < C)
    (he : a*b=T) (ha : Sample T C a A) (hb : Sample T C b B)
    (hx : x∈A) (hl : ∀ i, a ≤ ‖arch t i x‖) (hh : (H:ℝ) ≤ T)
    (hn : 2*((K*C*C+1)*T) < N)
    (h₁ : (T:ℝ)^(0.3:ℝ) ≤ 2*K*H/a) (h₂ : 2*K*H/a ≤ T) (y : Grid N) :
    Cluster T (2*K*H/a) (hits B x H y) := by
  have hp := ha.pos hT.le
  have hq := hb.pos hT.le
  have hk' : 0 < K := lt_of_lt_of_le zero_lt_one hk.large
  have hw (z : Quad) (hz : z ∈ B) (w : Quad) (hw : w ∈ box4 H) :
      prod x z+w ∈ box4 ((K*C*C+1)*T) := by
    apply box_mem.mpr
    refine (norm_add_le _ _).trans ((add_le_add (hk.mul _ _) ((box_mem.mp hw).trans hh)).trans ?_)
    calc
      _ ≤ K*(C*a)*(C*b)+T := by
        have := ha.small x hx
        have := hb.small z hz
        gcongr
      _ = _ := by rw [← he]; ring
  refine ⟨h₁,h₂,?_,fun z hz => hb.prime z (mem_filter.mp hz).1⟩
  by_cases hne : (hits B x H y).Nonempty
  · obtain ⟨c,hc⟩ := hne
    refine ⟨c,fun z hz => ?_⟩
    obtain ⟨hz',w,hw',he'⟩ := mem_filter.mp hz
    obtain ⟨hc',v,hv,he''⟩ := mem_filter.mp hc
    have hxy := grid_inj hn (hw z hz' w hw') (hw c hc' v hv) (he'.trans he''.symm)
    have hr : prod x (z-c) = v-w := by
      rw [prod_sub]
      exact sub_eq_sub_iff_add_eq_add.mpr (hxy.trans (add_comm _ _))
    rw [le_div_iff₀ hp,mul_comm]
    refine (hk.inv a x _ hp hl).trans ?_
    rw [hr]
    calc
      _ ≤ K*(H+(H:ℝ)) := mul_le_mul_of_nonneg_left
        ((norm_sub_le _ _).trans (add_le_add (box_mem.mp hv) (box_mem.mp hw'))) hk'.le
      _ = _ := by ring
  · exact ⟨0,fun z hz => (hne ⟨z,hz⟩).elim⟩

def supPrice (C J K : ℝ) := J*(2*K)^4*C

lemma Sample.hit_price (hT : 1 < (T:ℝ)) (_hC : 0 < C) (hJ : 0 < J) (hk : 0 < K)
    (he : a*b=T) (ha : Sample T C a A) (hb : Sample T C b B) (H : ℕ) :
    countPrice J T (2*K*H/a) / (box4 H).card / B.card ≤ supPrice C J K / (T:ℝ)^4 := by
  have hp := ha.pos hT.le
  have hq := hb.pos hT.le
  have hl := log_pos hT
  have hb' := hb.card_pos hT.le
  have hw : 0 < ((box4 H).card:ℝ) := by rw [Fock.box_card_nat]; positivity
  have ht : 0 < (T:ℝ) := by linarith
  rw [div_le_div_iff₀ hb' (by positivity),div_mul_eq_mul_div,div_le_iff₀ hw,
    countPrice,div_mul_eq_mul_div,div_le_iff₀ hl]
  calc
    _ = J*(2*K)^4*(H:ℝ)^4*b^4 := by rw [← he]; field_simp
    _ ≤ J*(2*K)^4*(box4 H).card*(C*log T*B.card) := by
      have := hb.dense
      have := box_lower (Nat.cast_nonneg H)
      gcongr
    _ = _ := by unfold supPrice; ring

lemma Coarse.local_sup (h : Coarse J T) (hk : Geometry t K) (hT : 1 < (T:ℝ))
    (hC : 0 < C) (hJ : 0 < J) (he : a*b=T) (ha : Sample T C a A) (hb : Sample T C b B)
    (hl : ∀ x∈A, ∀ i, a ≤ ‖arch t i x‖) (hh : (H:ℝ) ≤ T)
    (hn : 2*((K*C*C+1)*T) < N) (h₁ : (T:ℝ)^(0.3:ℝ) ≤ 2*K*H/a) (h₂ : 2*K*H/a ≤ T)
    (ρ : Freq N) (y : Grid N) : ‖localWave A B H ρ y‖ ≤ supPrice C J K / (T:ℝ)^4 := by
  have hk' : 0 < K := lt_of_lt_of_le zero_lt_one hk.large
  have hn' : 2*(H:ℝ) < N := by linarith [show 0 ≤ K*C*C*T by positivity]
  have hA : A.Nonempty := card_pos.mp (by exact_mod_cast ha.card_pos hT.le)
  unfold localWave
  refine (norm_expect_le_avg _ _).trans (expect_le hA fun x hx =>
    (local_hits hn' B ρ x y).trans ?_)
  apply le_trans _ (Sample.hit_price hT hC hJ hk' he ha hb H)
  have hh' := hits_cluster hk hT hC he ha hb hx (hl x hx) hh hn h₁ h₂ y
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (h.count hT hh') (by positivity))
    (by positivity)

end Quartic7.Sparse

end
end

section

/-! Uniform order saving on each rational arc. All losses are absolute once
the sample density, the field, and the sieve constant have been fixed. -/
noncomputable section
open Finset Filter Real
open scoped Classical BigOperators
namespace Quartic7.Sparse
open Edge Supply Fejer

variable {t a b s C J K : ℝ} {T H N q : ℕ} [NeZero N]
  {A B : Finset Quad} {ρ : Freq N}

lemma later_factorial (M : ℝ) :
    ∀ᶠ T : ℕ in atTop, ∀ (N : ℕ) [NeZero N], T.factorial ∣ N → M*T < (N:ℝ) := by
  obtain ⟨m,hm⟩ := exists_nat_gt M
  filter_upwards [eventually_gt_atTop m] with T hT
  intro N hn hd
  cases T with
  | zero => omega
  | succ T =>
    have h := Nat.le_of_dvd (NeZero.pos N) hd
    rw [Nat.factorial_succ] at h
    have hu : m ≤ T.factorial := (show m ≤ T by omega).trans (Nat.self_le_factorial _)
    have hh : (T.succ:ℝ)*m ≤ N := by exact_mod_cast (Nat.mul_le_mul_left _ hu).trans h
    rw [mul_comm]
    exact (mul_lt_mul_of_pos_left hm (by positivity)).trans_le hh

lemma choose_window (hs : s ≤ 1/10^6) (hk : 1 ≤ K) :
    ∀ᶠ T : ℕ in atTop, ∃ H : ℕ,
      (T:ℝ)^(0.99:ℝ) ≤ H ∧ (H:ℝ) ≤ T ∧ 4*H*((T:ℝ)^s/T) ≤ 1/2 ∧
      ∀ a : ℝ, 1 ≤ a → a ≤ (T:ℝ)^(0.435:ℝ) →
        (T:ℝ)^(0.3:ℝ) ≤ 2*K*H/a ∧ 2*K*H/a ≤ T := by
  filter_upwards [eventually_gt_atTop 1,later_power (4*K) (by norm_num : (0.99:ℝ) < 1),
    later_power 16 (show 0.99+s < 1 by linarith)] with T ht hu hv
  have hT : 1 < (T:ℝ) := by exact_mod_cast ht
  have hp : 0 < (T:ℝ) := by linarith
  let H := ⌈(T:ℝ)^(0.99:ℝ)⌉₊
  have hh : (T:ℝ)^(0.99:ℝ) ≤ H := Nat.le_ceil _
  have h₀ := one_le_rpow hT.le (by norm_num : (0:ℝ) ≤ 0.99)
  have h₁ : (H:ℝ) ≤ 2*(T:ℝ)^(0.99:ℝ) := by
    unfold H
    linarith only [h₀,Nat.ceil_lt_add_one (by positivity : 0 ≤ (T:ℝ)^(0.99:ℝ))]
  rw [rpow_one] at hu
  rw [rpow_add hp,rpow_one] at hv
  have h₂ : 2*K*H ≤ T := by
    linarith only [hu,mul_le_mul_of_nonneg_left h₁ (by linarith : 0 ≤ K)]
  have h₃ : (H:ℝ) ≤ 2*K*H :=
    le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith)
  refine ⟨H,hh,h₃.trans h₂,?_,?_⟩
  · rw [← mul_div_assoc,div_le_iff₀ hp]
    linarith only [hv,mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ (T:ℝ)^s)]
  intro a ha ha'
  refine ⟨?_,(div_le_self ((Nat.cast_nonneg H).trans h₃) ha).trans h₂⟩
  rw [le_div_iff₀ (by linarith)]
  calc
    _ ≤ (T:ℝ)^(0.3:ℝ) * (T:ℝ)^(0.435:ℝ) := by gcongr
    _ ≤ (T:ℝ)^(0.99:ℝ) := by
      rw [← rpow_add hp]
      exact rpow_le_rpow_of_exponent_le hT.le (by norm_num)
    _ ≤ _ := hh.trans h₃

def arcPrice (C J K : ℝ) := 4*supPrice C J K*localPrice C J K

lemma Coarse.order_energy (h : Coarse J T) (hk : Geometry t K) (hT : 1 < (T:ℝ))
    (hC : 0 < C) (hJ : 0 < J) (hs : s ≤ 1/10^6) (hab : Pair t C T A B)
    (hn : 2*((K*C*C+1)*T) < N)
    (hh : (T:ℝ)^(0.99:ℝ) ≤ H) (hh' : (H:ℝ) ≤ T) (h₀ : 4*H*((T:ℝ)^s/T) ≤ 1/2)
    (hwin : ∀ a : ℝ, 1 ≤ a → a ≤ (T:ℝ)^(0.435:ℝ) →
      (T:ℝ)^(0.3:ℝ) ≤ 2*K*H/a ∧ 2*K*H/a ≤ T)
    (hq : (addOrderOf ρ:ℝ) ≤ (T:ℝ)^s) :
    energy T (ball ρ ((T:ℝ)^s/T)) (signal A B) ≤ arcPrice C J K * (addOrderOf ρ:ℝ)^(-0.25:ℝ) := by
  obtain ⟨a,b,he,ha',_,ha,hb,hl⟩ := hab.unpack hT.le
  obtain ⟨h₁,h₂⟩ := hwin a (ha.one_le hT.le) ha'
  have ht : 0 < (T:ℝ) := by linarith
  have hk' : 0 < K := zero_lt_one.trans_le hk.large
  have hq' := hq.trans (rpow_le_rpow_of_exponent_le hT.le (show s ≤ 0.01 by linarith))
  have hm : 0 < supPrice C J K / (T:ℝ)^4 := by unfold supPrice; positivity
  have hf := h.local_sup hk hT hC hJ he ha hb hl hh' hn h₁ h₂ ρ
  have he' := dual_l2 hm hf (fun g hg => h.local_test hk hT hC hJ he ha hb hh rfl hq' hg)
  refine (arc_energy T A B ρ (by positivity) h₀).trans
    ((mul_le_mul_of_nonneg_left he' (by positivity)).trans_eq ?_)
  unfold arcPrice
  field_simp

theorem order_energy (r : Root t) (hC : 0 < C) (hs : s ≤ 1/10^6) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ T : ℕ in atTop,
      ∀ (N : ℕ) [NeZero N], T.factorial ∣ N → ∀ A B, Pair t C T A B →
      ∀ ρ : Freq N, (addOrderOf ρ:ℝ) ≤ (T:ℝ)^s →
        energy T (ball ρ ((T:ℝ)^s/T)) (signal A B) ≤ D * (addOrderOf ρ:ℝ)^(-0.25:ℝ) := by
  obtain ⟨K,hk⟩ := geometry r
  obtain ⟨J,hJ,hc⟩ := Sieve.coarse_count
  have hk' : 0 < K := zero_lt_one.trans_le hk.large
  refine ⟨arcPrice C J K,by unfold arcPrice supPrice localPrice overhead; positivity,?_⟩
  filter_upwards [hc,choose_window hs hk.large,later_factorial (2*(K*C*C+1)),
    eventually_gt_atTop 1] with T h hwin hn ht
  intro N hN hd A B hab ρ hρ
  obtain ⟨H,hh,hh',h₀,hH⟩ := hwin
  have hT : 1 < (T:ℝ) := by exact_mod_cast ht
  have hh'' := hn N hd
  rw [mul_assoc] at hh''
  exact Coarse.order_energy h hk hT hC hJ hs hab hh'' hh hh' h₀ hH hρ

end Quartic7.Sparse

end
end

section

/-! Moving a rational frequency by a unit preserves its order. A continuous
detector is stable on a ball of radius c/Y at secondary scale Y. -/
noncomputable section
open Finset Filter Real
open scoped Classical BigOperators Topology
namespace Quartic7.Sparse
open Edge Fejer Rank

variable {t η ε d : ℝ} {N : ℕ} [NeZero N] {ξ ρ : Freq N}

def pushUnit (u : Expo) (ξ : Freq N) : Freq N :=
  ξ.compAddMonoidHom (Residue.unitAction N (unitVec_norm u)).toAddMonoidHom

lemma pushUnit_eval (u : Expo) (ξ : Freq N) (x : Quad) :
    pushUnit u ξ (reduce N x) = ξ (reduce N (act u x)) := by
  change ξ (Residue.unitAction N (unitVec_norm u) (reduce N x)) = _
  rw [Residue.unitAction_reduce,act_apply]

lemma pushUnit_inj (u : Expo) : Function.Injective (pushUnit (N:=N) u) := by
  intro ξ ρ he
  ext x
  obtain ⟨y,rfl⟩ := (Residue.unitAction N (unitVec_norm u)).surjective x
  exact DFunLike.congr_fun he y

lemma pushUnit_order (u : Expo) (ξ : Freq N) :
    addOrderOf (pushUnit u ξ) ≤ addOrderOf ξ := by
  refine Nat.le_of_dvd (addOrderOf_pos _) ((annihilates_iff _ _).mpr fun y => ?_)
  change ξ ((Residue.unitAction N (unitVec_norm u)) (addOrderOf ξ • y)) = _
  rw [map_nsmul]
  exact (annihilates_iff ξ _).mp dvd_rfl _

def readout (r : Root t) (D : Torus → ℝ) (ξ : Freq N) (u : Expo) : ℝ :=
  D (r.frame.model.op u (freqLift ξ))

lemma readout_mul (r : Root t) (D : Torus → ℝ) (ξ : Freq N) (u v : Expo) :
    readout r D (pushUnit u ξ) v = readout r D ξ (u*v) := by
  unfold readout
  congr 1
  funext i
  apply (AddCircle.homeomorphCircle (show (1:ℝ) ≠ 0 by norm_num)).injective
  apply Subtype.ext
  rw [AddCircle.homeomorphCircle_apply,AddCircle.homeomorphCircle_apply]
  have h (x : Torus) : (AddCircle.toCircle (x i) : ℂ) = chi x (axisVec i) := by
    rw [chi_apply,pairing_axis]
  rw [h,h,r.chi_act,r.chi_act,chi_freqLift,chi_freqLift,pushUnit_eval,act_mul]

def rating (r : Root t) (η : ℝ) (Y : ℕ) (D : Torus → ℝ) (ξ : Freq N) : ℝ :=
  𝔼 v ∈ pool t η Y, readout r D ξ v

lemma detector_continuous {D : Torus → ℝ} (hD : Continuous D) (he : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ x y : Torus,
      (∀ i, ‖chi x (axisVec i) - chi y (axisVec i)‖ ≤ c) → |D x-D y| ≤ ε := by
  let e := AddCircle.homeomorphCircle (show (1:ℝ) ≠ 0 by norm_num)
  let f : (Coord → Circle) → ℝ := fun x => D (fun i => e.symm (x i))
  have hf : Continuous f := hD.comp (continuous_pi fun i => e.symm.continuous.comp (continuous_apply i))
  obtain ⟨c,hc,hh⟩ := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous hf)
    ε he
  refine ⟨c/2,half_pos hc,fun x y hxy => ?_⟩
  have hx : dist (fun i => e (x i)) (fun i => e (y i)) < c := by
    apply (dist_pi_lt_iff hc).mpr
    intro i
    have hi := hxy i
    simp only [chi_apply,pairing_axis] at hi
    change dist (e (x i)) (e (y i)) < c
    unfold e
    rw [AddCircle.homeomorphCircle_apply,AddCircle.homeomorphCircle_apply]
    change dist (AddCircle.toCircle (x i) : ℂ) (AddCircle.toCircle (y i) : ℂ) < c
    rw [dist_eq_norm]
    linarith
  have h := hh hx
  simpa only [f,Homeomorph.symm_apply_apply,Real.dist_eq] using h.le

lemma pool_action (r : Root t) (hη : regular η) :
    ∀ᶠ Y : ℕ in atTop, ∀ u ∈ pool t η Y, ∀ i, ‖act u (axisVec i)‖ ≤ Y := by
  have h := eventually_all.mpr (fun i => r.pool_short hη (axisVec i))
  filter_upwards [h,eventually_ge_atTop 2] with Y hh hy u hu i
  apply (hh i u hu).trans
  have hy' : 1 ≤ (Y:ℝ) := by exact_mod_cast (show 1 ≤ Y by omega)
  exact (rpow_le_rpow_of_exponent_le hy' (show 1-2*η ≤ 1 by linarith [hη.1])).trans_eq
    (rpow_one _)

lemma pushUnit_near {u : Expo} {Y : ℕ} (hd : 0 ≤ d)
    (hu : ∀ i, ‖act u (axisVec i)‖ ≤ Y) (h : near ξ ρ d) :
    near (pushUnit u ξ) (pushUnit u ρ) (4*Y*d) := by
  intro i
  rw [pushUnit_eval,pushUnit_eval]
  exact (near_eval hd h _).trans (by have := hu i; gcongr)

lemma rating_stable (r : Root t) (hη : regular η) {D : Torus → ℝ} (hD : Continuous D)
    (he : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ᶠ Y : ℕ in atTop,
      ∀ (N : ℕ) [NeZero N] (ξ ρ : Freq N), near ξ ρ (c/Y) →
        |rating r η Y D ξ - rating r η Y D ρ| ≤ ε := by
  obtain ⟨c,hc,hh⟩ := detector_continuous hD he
  refine ⟨min (c/4) 1,by positivity,min_le_right _ _,?_⟩
  filter_upwards [pool_action r hη,eventually_ge_atTop 2] with Y hs hY N hn ξ ρ h
  have hy : 0 < (Y:ℝ) := by exact_mod_cast (show 0 < Y by omega)
  have hp := card_pos.mp (r.pool_pos hη hY)
  rw [rating,rating,← expect_sub_distrib]
  refine (abs_expect_le _ _).trans (expect_le hp fun v hv => ?_)
  refine hh _ _ (fun i => ?_)
  rw [r.chi_act,r.chi_act,chi_freqLift,chi_freqLift]
  refine (near_eval (by positivity) h _).trans ?_
  rw [← mul_div_assoc,div_le_iff₀ hy]
  calc
    _ ≤ 4*Y*(c/4) := by have := hs v hv i; gcongr; exact min_le_left _ _
    _ = _ := by ring

end Quartic7.Sparse

end
end
