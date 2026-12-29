import Conjectures.Cuts.Refute3bc425f7ebd55c8f8aa906cf.Board

-- SPDX-License-Identifier: Apache-2.0
namespace TilingPlane
open Function
open scoped Classical
noncomputable section

def periods (T : Set V) : AddSubgroup V := {
  carrier := {a | Period T a}
  zero_mem' := Period.zero T, add_mem' := fun h k => Period.add h k
  neg_mem' := fun h => Period.neg h }

def fullGrid (T : Set V) : Prop :=
  ∃ b : Module.Basis (Fin 2) ℝ V, ∀ v ∈ Submodule.span ℤ (Set.range b), Period T v

variable {T : Set V}

lemma fullGrid.right (hg : fullGrid T) : ∃ v, Period T v ∧ 0 < v 0 := by
  obtain ⟨b,hb⟩ := hg
  have e (i : Fin 2) := hb (b i) (Submodule.subset_span (Set.mem_range_self i))
  by_contra hn
  have h (i : Fin 2) : b i 0 = 0 := by
    rcases lt_trichotomy (b i 0) 0 with k|k|k
    · exact (hn ⟨-b i,(e i).neg,by rw [Pi.neg_apply]; linarith⟩).elim
    · exact k
    exact (hn ⟨b i,e i,k⟩).elim
  have k := congrFun (b.sum_repr (pt 1 0)) 0
  simp [h] at k

lemma residual_bound (a b : ℝ) : |a * b - (⌊a⌋ : ℝ) * b| ≤ |b| := by
  rw [← sub_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr (Int.floor_le a))]
  exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [Int.lt_floor_add_one a])

lemma fullGrid.sparse (hg : fullGrid T) (ht : localSet T) :
    sparseMod (periods T) (center T) := by
  obtain ⟨b,hb⟩ := hg
  let C : ℝ := (|b 0 0| + |b 1 0|) + (|b 0 1| + |b 1 1|)
  let q := QuotientAddGroup.mk' (periods T)
  apply ((ht C).image (fun t : T => q t.val)).subset
  rintro _ ⟨x,hx,rfl⟩
  let a (i : Fin 2) := b.repr x i
  let v := ⌊a 0⌋ • b 0 + ⌊a 1⌋ • b 1
  have hv : Period T v :=
    hb v (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self 0)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self 1))))
  let p : T := ⟨x - v,hv.sub_mem ⟨x,center_ne.mp hx⟩⟩
  have coord (i : Fin 2) : |p.val i| ≤ |b 0 i| + |b 1 i| := by
    have he : x i = a 0 * b 0 i + a 1 * b 1 i := by
      simpa only [a,Fin.sum_univ_two,Pi.add_apply,Pi.smul_apply,smul_eq_mul] using
        (congrFun (b.sum_repr x) i).symm
    have hk : p.val i =
        (a 0 * b 0 i - (⌊a 0⌋ : ℝ) * b 0 i) +
        (a 1 * b 1 i - (⌊a 1⌋ : ℝ) * b 1 i) := by
      change (x-v) i = _
      simp only [Pi.sub_apply,v,Pi.add_apply,Pi.smul_apply,he]
      simp only [zsmul_eq_mul]
      ring
    rw [hk]
    exact (abs_add_le _ _).trans (add_le_add (residual_bound _ _) (residual_bound _ _))
  refine ⟨p,⟨(coord 0).trans (le_add_of_nonneg_right (by positivity)),
    (coord 1).trans (le_add_of_nonneg_left (by positivity))⟩,?_⟩
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  change x - v - x ∈ periods T
  rw [sub_right_comm,sub_self,zero_sub]
  exact hv.neg

def saturate (P : AddSubgroup V) : Submodule ℚ V := {
  carrier := {z | ∃ m : ℕ, 0 < m ∧ m • z ∈ P}
  zero_mem' := ⟨1, by norm_num, by simp⟩, add_mem' := by
    rintro x y ⟨m,hm,hx⟩ ⟨n,hn,hy⟩
    refine ⟨m*n, Nat.mul_pos hm hn, ?_⟩
    rw [smul_add, mul_smul, mul_smul, smul_comm m n x]
    exact P.add_mem (P.nsmul_mem hx n) (P.nsmul_mem hy m)
  smul_mem' := by
    rintro q z ⟨m,hm,hz⟩
    refine ⟨q.den * m, Nat.mul_pos q.den_pos hm, ?_⟩
    rw [mul_smul, smul_comm m q, ← Nat.cast_smul_eq_nsmul ℚ, ← mul_smul, q.den_mul_eq_num,
      Int.cast_smul_eq_zsmul]
    exact P.zsmul_mem hz q.num }

lemma saturated_mem {P : AddSubgroup V} {x : V} (hx : x ∈ P) : x ∈ saturate P :=
  ⟨1, by norm_num, by rwa [one_smul]⟩

end
end TilingPlane
