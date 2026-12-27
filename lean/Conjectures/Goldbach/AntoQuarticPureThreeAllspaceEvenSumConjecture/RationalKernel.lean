import Conjectures.Goldbach.AntoQuarticPureThreeAllspaceEvenSumConjecture.SparseOuter
import Conjectures.Goldbach.AntoQuarticPureThreeAllspaceEvenSumConjecture.ShiftedSieve

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from dhw1225, AntoCubicCosTwoPiNineAllspaceUniversalConjecture.CoupledVolume, revision 2e79e8c715 (Apache-2.0).

section

/-! Coordinate continuity and product geometry for the local Fourier estimates. -/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace Quartic3.Sparse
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

end Quartic3.Sparse

end
end

section

/-! A bilinear matrix estimate over an integer modulus.
The row coincidence condition is tested on the single element 1. -/

noncomputable section
open Finset Filter
open scoped Classical BigOperators
namespace Quartic3.Sparse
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

end Quartic3.Sparse

end
end

section

/-! The coarse sieve input in the form needed by the local bilinear estimate. -/
noncomputable section
open Finset Filter Real
open scoped Classical BigOperators
namespace Quartic3.Sparse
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

end Quartic3.Sparse

end
end

section

/-! Exact averaging over translates of short boxes.
Each point of a window belongs to the same number of translates. -/

noncomputable section
open Finset Filter Real
open scoped Classical BigOperators
namespace Quartic3.Sparse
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

end Quartic3.Sparse

end
end

section

/-! Bilinear sums with a weight varying on a longer scale than the cell diameter. -/
noncomputable section
open Finset Filter Real
open scoped Classical BigOperators
namespace Quartic3.Sparse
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

end Quartic3.Sparse

end
end

