import Conjectures.Cuts.Refute3bc425f7ebd55c8f8aa906cf.Shift

-- SPDX-License-Identifier: Apache-2.0
namespace TilingPlane
open Function Set
open scoped Classical

variable {G I : Type} [AddCommGroup G] [Fintype I]

def sparseMod (P : AddSubgroup G) (f : G → ℤ) : Prop :=
  ((QuotientAddGroup.mk' P) '' support f).Finite

lemma sparse_diff {P : AddSubgroup G} {f : G → ℤ}
    (hf : sparseMod P f) (a : G) :
    sparseMod P (fun x => f x - f (x-a)) := by
  let q := QuotientAddGroup.mk' P
  change (q '' support f).Finite at hf
  apply (hf.union (hf.image (fun x => x + q a))).subset
  rintro _ ⟨x,hx,rfl⟩
  by_cases h : f x = 0
  · right
    have ha : f (x-a) ≠ 0 := by
      intro hz
      exact hx (by simp [h,hz])
    exact ⟨q (x-a), ⟨x-a,ha,rfl⟩, by simp [q]⟩
  exact Or.inl ⟨x,h,rfl⟩

lemma torsion_of_sparse {P : AddSubgroup G} {f : G → ℤ}
    (hf : sparseMod P f) (hn : ∃ x, f x ≠ 0) {a : G}
    (hp : ∀ x, f (x+a) = f x) : ∃ n : ℕ, 0 < n ∧ n • a ∈ P := by
  obtain ⟨x,hx⟩ := hn
  let q := QuotientAddGroup.mk' P
  let S := q '' support f
  have hs : S.Finite := hf
  have hw (i : ℕ) : f (x + i • a) = f x := by
    induction i with
    | zero => simp
    | succ i ih => rw [succ_nsmul, ← add_assoc, hp, ih]
  let g (i : ℕ) : S := ⟨q (x+i • a), x+i • a, (hw i).trans_ne hx, rfl⟩
  have := hs.fintype
  have extractPeriod (i j : ℕ) (lt : j < i) (h : g i = g j) :
      ∃ n : ℕ, 0 < n ∧ n • a ∈ P := by
    have hq : q (x + i • a) = q (x + j • a) := congrArg Subtype.val h
    rw [map_add, map_add, add_right_inj] at hq
    have hm : i • a - j • a ∈ P := QuotientAddGroup.eq_iff_sub_mem.mp hq
    have he : (i-j) • a + j • a = i • a := by rw [← add_smul, Nat.sub_add_cancel lt.le]
    exact ⟨i-j, Nat.sub_pos_of_lt lt, by rwa [eq_sub_iff_add_eq.mpr he]⟩
  obtain ⟨i,j,hne,hij⟩ := Finite.exists_ne_map_eq_of_infinite g
  rcases lt_or_gt_of_ne hne with h | h
  · exact extractPeriod j i h hij.symm
  exact extractPeriod i j h hij

lemma descend {P : AddSubgroup G} {f : G → ℤ} (h : sparseMod P f)
    (hper : ∀ v ∈ P, ∀ z, f (z+v) = f z) :
    ∃ F : G ⧸ P → ℤ, HasFiniteSupport F ∧ ∀ z, F (QuotientAddGroup.mk' P z) = f z := by
  let q := QuotientAddGroup.mk' P
  have hs : Surjective q := QuotientAddGroup.mk_surjective
  obtain ⟨r,hr⟩ := hs.hasRightInverse
  refine ⟨f ∘ r, ?_, fun z => ?_⟩
  · apply Set.Finite.subset h
    exact fun u hu => ⟨r u, hu, hr u⟩
  have e : r (q z) - z ∈ P := QuotientAddGroup.eq_iff_sub_mem.mp (hr (q z))
  simpa only [comp_apply, add_sub_cancel] using hper _ e z

theorem peak_mod (u : I → G) (c : I → ℤ) {P : AddSubgroup G} {f : G → ℤ}
    (hf : sparseMod P f) (hper : ∀ v ∈ P, ∀ z, f (z+v) = f z)
    (h : ∀ z, spread u c f z = 0)
    (w : G →+ ℝ) (hw : P ≤ w.ker) (a : ℝ) (hb : ∀ i, w (u i) ≤ a) :
    ∀ z, (∑ i, if w (u i) = a then c i * f (z - u i) else 0) = 0 := by
  let q := QuotientAddGroup.mk' P
  let W := QuotientAddGroup.lift P w hw
  obtain ⟨F,hF,hq⟩ := descend hf hper
  have e : ∀ z, F (q z) = f z := hq
  have hu : ∀ x, spread (q ∘ u) c F x = 0 := by
    intro x
    obtain ⟨z,rfl⟩ := (show Surjective q from QuotientAddGroup.mk_surjective) x
    simpa only [spread, comp_apply, ← map_sub, e] using h z
  have hwq (x : G) : W (q x) = w x := QuotientAddGroup.lift_mk' P hw x
  intro z
  have hk := spread_peak (q ∘ u) c hF hu W a
    (fun i => by rw [comp_apply, hwq]; exact hb i) (q z)
  simpa only [comp_apply, hwq, ← map_sub, e] using hk

end TilingPlane
