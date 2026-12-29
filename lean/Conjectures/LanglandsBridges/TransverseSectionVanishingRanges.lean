import Mathlib

/-!
For the first range, the permitted zero set is smaller than the number
of distinct sample points. For the second range, assign points successively
while bounding the dimensions of both kernels. At each step at most two
nonzero vectors need to be tested.
-/

namespace TSV
noncomputable section
open Module

variable {k X I : Type} [Field k] {d : ℕ}

/-- Vectors killed by the rows already selected. -/
def kerRows (E : X → Fin d → k) (p : I → X) (s : Finset I) :
    Submodule k (Fin d → k) := by
  refine ⟨⟨⟨{v | ∀ i ∈ s, dotProduct (E (p i)) v = 0}, ?_⟩, ?_⟩, ?_⟩
  · intro u v hu hv i hi
    rw [dotProduct_add, hu i hi, hv i hi, add_zero]
  · intro i _
    exact dotProduct_zero _
  · intro a v hv i hi
    rw [dotProduct_smul, hv i hi, smul_zero]

def good (E : X → Fin d → k) (p : I → X) (s : Finset I) : Prop :=
  finrank k ↥(kerRows E p s) + s.card ≤ d

lemma good_empty (E : X → Fin d → k) (p : I → X) : good E p ∅ := by
  simpa [good] using (kerRows E p ∅).finrank_le

lemma good_full (E : X → Fin d → k) (p : I → X) (s : Finset I) (hs : s.card = d)
    (hg : good E p s) (v : Fin d → k) (hv : ∀ i ∈ s, dotProduct (E (p i)) v = 0) :
    v = 0 := by
  unfold good at hg
  have hz : finrank k ↥(kerRows E p s) = 0 := by omega
  have hm : v ∈ kerRows E p s := hv
  rw [Submodule.finrank_eq_zero.mp hz] at hm
  exact hm

variable [DecidableEq I]

/-- Adding one chosen position excludes only finitely many candidate points.
If a nonzero vector remains in the kernel, keep it out of the next kernel. -/
lemma extend (E : X → Fin d → k)
    (hE : ∀ v : Fin d → k, v ≠ 0 → {x | dotProduct (E x) v = 0}.Finite)
    (T s : Finset I) (hT : T.card = d) (i : I) (hi : i ∉ s) (p : I → X)
    (hg : good E p (s ∩ T)) :
    ∃ Z : Set X, Z.Finite ∧ ∀ x ∉ Z, good E (Function.update p i x) (insert i s ∩ T) := by
  have hle (x : X) : kerRows E (Function.update p i x) (insert i s ∩ T) ≤
      kerRows E p (s ∩ T) := by
    intro v hv j hj
    obtain ⟨hjs, hjT⟩ := Finset.mem_inter.mp hj
    have hji : j ≠ i := by rintro rfl; contradiction
    have h := hv j (Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem hjs, hjT⟩)
    rwa [Function.update_of_ne hji] at h
  unfold good at hg ⊢
  by_cases hit : i ∈ T
  · by_cases hk : kerRows E p (s ∩ T) = ⊥
    · refine ⟨∅, Set.finite_empty, fun x _ => ?_⟩
      have hnew := eq_bot_iff.mpr ((hle x).trans hk.le)
      rw [Submodule.finrank_eq_zero.mpr hnew, zero_add, ← hT]
      exact Finset.card_le_card Finset.inter_subset_right
    obtain ⟨v, hv, hv0⟩ := (kerRows E p (s ∩ T)).ne_bot_iff.mp hk
    refine ⟨_, hE v hv0, fun x hx => ?_⟩
    have hlt : kerRows E (Function.update p i x) (insert i s ∩ T) < kerRows E p (s ∩ T) := by
      refine lt_of_le_not_ge (hle x) (fun h => hx ?_)
      have h0 := h hv i (Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, hit⟩)
      rwa [Function.update_self] at h0
    have hr := Submodule.finrank_lt_finrank_of_lt hlt
    have hni : i ∉ s ∩ T := fun h => hi (Finset.mem_inter.mp h).1
    have hc : (insert i s ∩ T).card = (s ∩ T).card + 1 := by
      rw [Finset.insert_inter_of_mem hit, Finset.card_insert_of_notMem hni]
    omega
  · refine ⟨∅, Set.finite_empty, fun x _ => ?_⟩
    have hr := Submodule.finrank_mono (hle x)
    rw [Finset.insert_inter_of_notMem hit] at hr ⊢
    exact (Nat.add_le_add_right hr _).trans hg

/-- For each next position avoid the two exceptional sets and all the
points already selected. -/
lemma choose_points [Infinite X] [Fintype I] {n : ℕ}
    (A : X → Fin n → k) (B : X → Fin d → k)
    (hA : ∀ v : Fin n → k, v ≠ 0 → {x | dotProduct (A x) v = 0}.Finite)
    (hB : ∀ v : Fin d → k, v ≠ 0 → {x | dotProduct (B x) v = 0}.Finite)
    (T U : Finset I) (hT : T.card = n) (hU : U.card = d)
    (Z : I → Set X) (hZ : ∀ i, (Z i).Infinite) :
    ∃ p : I → X, Function.Injective p ∧ (∀ i, p i ∈ Z i) ∧ good A p T ∧ good B p U := by
  have induction_step (s : Finset I) :
      ∃ p : I → X, Set.InjOn p (s : Set I) ∧ (∀ i ∈ s, p i ∈ Z i) ∧
        good A p (s ∩ T) ∧ good B p (s ∩ U) := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨fun _ => Classical.arbitrary X, ?_⟩
      simp [good_empty]
    | @insert i s hi ih =>
      obtain ⟨p, hp, hpZ, hpa, hpb⟩ := ih
      obtain ⟨a, ha, ha'⟩ := extend A hA T s hT i hi p hpa
      obtain ⟨b, hb, hb'⟩ := extend B hB U s hU i hi p hpb
      obtain ⟨x, hx, hnx⟩ := (hZ i).exists_notMem_finite
        ((ha.union hb).union (s.finite_toSet.image p))
      have hne (j : I) (hj : j ∈ s) : j ≠ i := by rintro rfl; contradiction
      refine ⟨Function.update p i x, ?_, ?_, ha' x (fun h => hnx (.inl (.inl h))),
        hb' x (fun h => hnx (.inl (.inr h)))⟩
      · rw [Finset.coe_insert, Set.injOn_insert (show i ∉ (s : Set I) from hi)]
        constructor
        · intro j hj l hl h
          rw [Function.update_of_ne (hne _ hj), Function.update_of_ne (hne _ hl)] at h
          exact hp hj hl h
        · rintro ⟨j, hj, h⟩
          rw [Function.update_of_ne (hne _ hj), Function.update_self] at h
          exact hnx (.inr ⟨j, hj, h⟩)
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · rwa [Function.update_self]
        · rw [Function.update_of_ne (hne _ hj)]
          exact hpZ j hj
  simpa using induction_step Finset.univ

lemma det_iff (E : X → Fin d → k) (p : Fin d → X) :
    (Matrix.of (fun i l : Fin d => E (p i) l)).det ≠ 0 ↔
      ∀ s : Fin d → k, (∀ i, dotProduct (E (p i)) s = 0) → s = 0 := by
  let M := Matrix.of (fun i l : Fin d => E (p i) l)
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  constructor
  · intro h s hs
    apply h
    rw [Matrix.mulVec_zero]
    exact funext hs
  · intro h s t he
    apply sub_eq_zero.mp
    apply h
    have hz : M.mulVec (s - t) = 0 := by rw [Matrix.mulVec_sub, he, sub_self]
    exact congrFun hz

end
end TSV

theorem Conjectures.LanglandsBridges.TransverseSectionVanishingRanges : (by
  classical
  exact
    ∀ (k X : Type) [Field k] [Infinite X]
      (g m j b r n : ℕ), 1 < g → m = 55 * (g-1) →
      2 * g < r → 2 * g + b ≤ m + j + r → n + b + g = m + j + r + 1 →
      ∀ (A : X → Fin n → k) (B : X → Fin r → k),
        let val := fun {d : ℕ} (E : X → Fin d → k) (s : Fin d → k) (x : X) =>
          ∑ i, E x i * s i
        let full := fun {d : ℕ} (E : X → Fin d → k) (p : Fin r → X) =>
          ∀ s : Fin d → k, (∀ i, val E s (p i) = 0) → s = 0
        (∀ s : Fin n → k, s ≠ 0 →
          ∃ Z : Finset X, Z.card + b ≤ m + j + r ∧ ∀ x, val A s x = 0 → x ∈ Z) →
        (∀ s : Fin r → k, s ≠ 0 → {x | val B s x = 0}.Finite) →
        (m + j < b → ∀ p : Fin r → X, Function.Injective p → full A p) ∧
        (m + j ≤ b + (g-1) →
          ∃ e : Fin n ↪ Fin r,
            let minor := fun p : Fin r → X =>
              (Matrix.of (fun i l : Fin n => A (p (e i)) l)).det *
              (Matrix.of (fun i l : Fin r => B (p i) l)).det
            (∀ Z : Fin r → Set X, (∀ i, (Z i).Infinite) →
              ∃ p : Fin r → X, Function.Injective p ∧ (∀ i, p i ∈ Z i) ∧ minor p ≠ 0) ∧
            (∀ p : Fin r → X, minor p ≠ 0 → full A p ∧ full B p))) := by
  classical
  intro k X _ _ g m j b r n hg _ _ _ hn A B val full hA hB
  constructor
  · intro hb p hp s hs
    by_contra h
    obtain ⟨Z, hZ, hz⟩ := hA s h
    have hc : (Finset.univ : Finset (Fin r)).card ≤ Z.card :=
      Finset.card_le_card_of_injOn p (fun i _ => hz _ (hs i)) hp.injOn
    rw [Finset.card_univ, Fintype.card_fin] at hc
    omega
  · intro hb
    let e : Fin n ↪ Fin r := Fin.castLEEmb (by omega)
    let T := Finset.univ.map e
    have hT : T.card = n := by simp [T]
    have hU : (Finset.univ : Finset (Fin r)).card = r := by simp
    have hA' (s : Fin n → k) (h : s ≠ 0) : {x | dotProduct (A x) s = 0}.Finite := by
      obtain ⟨Z, _, hz⟩ := hA s h
      exact Z.finite_toSet.subset fun x hx => hz x hx
    refine ⟨e, ?_⟩
    intro minor
    constructor
    · intro Z hZ
      obtain ⟨p, hp, hpZ, ha, hb'⟩ := TSV.choose_points A B hA' hB T Finset.univ hT hU Z hZ
      refine ⟨p, hp, hpZ, mul_ne_zero ?_ ?_⟩
      · apply (TSV.det_iff A (p ∘ e)).mpr
        intro s hs
        apply TSV.good_full A p T hT ha s
        intro i hi
        obtain ⟨l, _, rfl⟩ := Finset.mem_map.mp hi
        exact hs l
      · apply (TSV.det_iff B p).mpr
        intro s hs
        exact TSV.good_full B p _ hU hb' s fun i _ => hs i
    · intro p hp
      unfold minor at hp
      obtain ⟨ha, hb'⟩ := mul_ne_zero_iff.mp hp
      exact ⟨fun s hs => (TSV.det_iff A (p ∘ e)).mp ha s (fun i => hs (e i)),
        (TSV.det_iff B p).mp hb'⟩
