import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset
import Mathlib.FieldTheory.Finiteness
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

private theorem shortCycle (n : ℕ) (hn : 1 ≤ n) (R : Fin n → Fin n → Prop)
    (hr : ∀ i, ∃ j, R i j) :
    ∃ J : Finset (Fin n), J.Nonempty ∧ ∀ i ∈ J, ∃ j ∈ J, R i j ∧ ∀ k ∈ J, R i k → k = j := by
  classical
  let P := fun s : Finset (Fin n) => s.Nonempty ∧ ∀ i ∈ s, ∃ j ∈ s, R i j
  have h : (Finset.univ.filter P).Nonempty := by
    refine ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨⟨0,hn⟩,Finset.mem_univ _⟩, ?_⟩⟩
    intro i _
    obtain ⟨j,hj⟩ := hr i
    exact ⟨j,Finset.mem_univ _,hj⟩
  obtain ⟨J,hJ,hmin⟩ := Finset.exists_min_image _ Finset.card h
  obtain ⟨hne,hc⟩ := (Finset.mem_filter.mp hJ).2
  have hw (j : ↥J) : ∃ i : ↥J, ∀ k ∈ J, R i.val k → k = j.val := by
    by_contra! hno
    have he (i : ↥J) : ∃ k ∈ J.erase j.val, R i.val k := by
      obtain ⟨k,hk,hrk,hkj⟩ := hno i
      exact ⟨k,Finset.mem_erase.mpr ⟨hkj,hk⟩,hrk⟩
    have hp : P (J.erase j.val) := by
      obtain ⟨k,hk,_⟩ := he j
      exact ⟨⟨k,hk⟩, fun i hi => he ⟨i,(Finset.mem_erase.mp hi).2⟩⟩
    exact (Finset.card_erase_lt_of_mem j.property).not_ge
      (hmin _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩))
  choose f hf using hw
  have hi : Function.Injective f := by
    intro x y he
    obtain ⟨k,hk,hrk⟩ := hc _ (f x).property
    have ha := hf x k hk hrk
    rw [he] at hrk
    exact Subtype.ext (ha.symm.trans (hf y k hk hrk))
  refine ⟨J,hne,fun i hi' => ?_⟩
  obtain ⟨j,hj⟩ := Finite.surjective_of_injective hi ⟨i,hi'⟩
  have hf' := hf j
  rw [hj] at hf'
  obtain ⟨k,hk,hk'⟩ := hc i hi'
  exact ⟨k,hk,hk',fun l hl hr' => (hf' l hl hr').trans (hf' k hk hk').symm⟩

private theorem badPick (n : ℕ) (hn : 1 ≤ n) (H : Fin n → Finset (Fin n → ZMod 2))
    (hh : ∀ i, 2 ≤ (H i).card) (f : Fin n → Fin n → ZMod 2) (hf : ∀ i, f i ∈ H i)
    (hli : LinearIndependent (ZMod 2) f) :
    ∃ g : Fin n → Fin n → ZMod 2, (∀ i, g i ∈ H i) ∧ ¬ LinearIndependent (ZMod 2) g := by
  classical
  let B := basisOfPiSpaceOfLinearIndependent hli
  have bf (i : Fin n) : B i = f i := by simp [B]
  have other (i : Fin n) : ∃ v ∈ H i, v ≠ f i := Finset.exists_mem_ne (hh i) _
  choose v hv hne using other
  let R := fun i j => B.coord j (v i - f i) ≠ 0
  have hr : ∀ i, ∃ j, R i j := by
    intro i
    by_contra h
    apply hne i
    apply sub_eq_zero.mp
    apply B.repr.injective
    rw [map_zero]
    exact Finsupp.ext fun j => not_ne_iff.mp (fun hj => h ⟨j, hj⟩)
  obtain ⟨J, hJ, hR⟩ := shortCycle n hn R hr
  let L := ∑ j ∈ J, B.coord j
  have hL (i : Fin n) : L (f i) = if i ∈ J then 1 else 0 := by
    unfold L
    rw [LinearMap.sum_apply, ← bf]
    simp only [Module.Basis.coord_apply, Module.Basis.repr_self_apply]
    simp
  have binary : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
  have hvL (i : Fin n) (hi : i ∈ J) : L (v i) = 0 := by
    obtain ⟨j, hj, hij, huniq⟩ := hR i hi
    have he : L (v i - f i) = 1 := by
      unfold L
      rw [LinearMap.sum_apply, Finset.sum_eq_single_of_mem j hj]
      · exact binary _ hij
      · intro k hk hkj
        exact not_ne_iff.mp fun hh => hkj (huniq k hk hh)
    rw [map_sub, hL, ite_eq_left hi] at he
    exact (sub_eq_iff_eq_add.mp he).trans (by decide)
  let g := fun i => if i ∈ J then v i else f i
  refine ⟨g, ?_, ?_⟩
  · intro i
    unfold g
    split <;> [exact hv i; exact hf i]
  · intro hg
    have he : L = 0 := by
      apply (basisOfPiSpaceOfLinearIndependent hg).ext
      intro i
      have hgi : basisOfPiSpaceOfLinearIndependent hg i = g i := by simp
      rw [hgi, LinearMap.zero_apply]
      by_cases hi : i ∈ J
      · simpa [g, hi] using hvL i hi
      · simp [g, hi, hL]
    obtain ⟨i, hi⟩ := hJ
    have hh := hL i
    rw [he, LinearMap.zero_apply, ite_eq_left hi] at hh
    exact zero_ne_one hh






private theorem radoPick (n : ℕ) (H : Fin n → Finset (Fin n → ZMod 2))
    (hh : ∀ J : Finset (Fin n), J.card ≤ Module.finrank (ZMod 2)
      (Submodule.span (ZMod 2) (↑(J.biUnion H) : Set (Fin n → ZMod 2)))) :
    ∃ f : Fin n → Fin n → ZMod 2, (∀ i, f i ∈ H i) ∧ LinearIndependent (ZMod 2) f := by
  classical
  let V := Fin n → ZMod 2
  let W := fun (B : Fin n → Finset V) (J : Finset (Fin n)) =>
    Submodule.span (ZMod 2) (↑(J.biUnion B) : Set V)
  let d := fun (B : Fin n → Finset V) (J : Finset (Fin n)) =>
    Module.finrank (ZMod 2) (W B J)
  have mono (B : Fin n → Finset V) {J K : Finset (Fin n)} (h : J ⊆ K) : W B J ≤ W B K :=
    Submodule.span_mono (Finset.coe_subset.mpr (Finset.biUnion_subset_biUnion_of_subset_left B h))
  have shrink (B : Fin n → Finset V) (hB : ∀ J : Finset (Fin n), J.card ≤ d B J)
      (i : Fin n) : ∃ x ∈ B i, ∀ J : Finset (Fin n), J.card ≤ d (Function.update B i {x}) J := by
    let tight := Finset.univ.filter fun J : Finset (Fin n) => i ∉ J ∧ d B J = J.card
    have ht (J : Finset (Fin n)) : J ∈ tight ↔ i ∉ J ∧ d B J = J.card := by simp [tight]
    have he : ∅ ∈ tight := by
      rw [ht]
      refine ⟨Finset.notMem_empty _, ?_⟩
      unfold d W
      rw [Finset.biUnion_empty, Finset.coe_empty, Submodule.span_empty, finrank_bot,
        Finset.card_empty]
    obtain ⟨K, hK, hm⟩ := tight.exists_max_image Finset.card ⟨∅, he⟩
    obtain ⟨hiK, hdK⟩ := (ht K).mp hK
    have hmax (J : Finset (Fin n)) (hi : i ∉ J) (hd : d B J = J.card) : J ⊆ K := by
      have hU : W B (J ∪ K) = W B J ⊔ W B K := by
        unfold W
        rw [Finset.union_biUnion, Finset.coe_union, Submodule.span_union]
      have hI : W B (J ∩ K) ≤ W B J ⊓ W B K :=
        le_inf (mono B Finset.inter_subset_left) (mono B Finset.inter_subset_right)
      have hle := Submodule.finrank_mono hI
      have hdim := Submodule.finrank_sup_add_finrank_inf_eq (W B J) (W B K)
      rw [← hU] at hdim
      have hr : d B (J ∪ K) + d B (J ∩ K) ≤ d B J + d B K :=
        (Nat.add_le_add_left hle _).trans hdim.le
      have hu : d B (J ∪ K) = (J ∪ K).card := by
        have := hB (J ∪ K)
        have := hB (J ∩ K)
        have := Finset.card_union_add_card_inter J K
        omega
      have hcard := hm (J ∪ K) ((ht _).mpr ⟨by simp [hi, hiK], hu⟩)
      exact (Finset.union_eq_right.mp
        (Finset.eq_of_subset_of_card_le Finset.subset_union_right hcard).symm)
    have hx : ∃ x ∈ B i, x ∉ W B K := by
      by_contra! h
      have hle : W B (insert i K) ≤ W B K := by
        unfold W
        rw [Finset.biUnion_insert, Finset.coe_union, Submodule.span_union]
        exact sup_le (Submodule.span_le.mpr h) le_rfl
      have hlt := (hB (insert i K)).trans (Submodule.finrank_mono hle)
      rw [Finset.card_insert_of_notMem hiK] at hlt
      exact Nat.not_succ_le_self _ (hlt.trans hdK.le)
    obtain ⟨x,hxi,hx⟩ := hx
    refine ⟨x,hxi,?_⟩
    let C := Function.update B i ({x} : Finset V)
    have hsame (J : Finset (Fin n)) (hi : i ∉ J) : J.biUnion C = J.biUnion B := by
      refine Finset.biUnion_congr rfl ?_
      exact fun j hj => Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj)) _ _
    intro J
    change J.card ≤ d C J
    by_cases hj : i ∈ J
    · let L := J.erase i
      have hiL : i ∉ L := Finset.notMem_erase _ _
      have hJ : J = insert i L := (Finset.insert_erase hj).symm
      have hW : W C J = W B L ⊔ Submodule.span (ZMod 2) {x} := by
        unfold W
        rw [hJ, Finset.biUnion_insert, hsame L hiL, Finset.coe_union, Submodule.span_union]
        simp only [C, Function.update_self, Finset.coe_singleton, sup_comm]
      have hc : J.card = L.card + 1 := by rw [hJ, Finset.card_insert_of_notMem hiL]
      by_cases hd : d B L = L.card
      · have hxl : x ∉ W B L := fun hm => hx (mono B (hmax L hiL hd) hm)
        unfold d
        rw [hW, Submodule.finrank_sup_span_singleton hxl]
        exact hc.le.trans (Nat.add_le_add_right hd.ge 1)
      · have hl : W B L ≤ W C J := hW.symm ▸ le_sup_left
        have hlt := Nat.lt_of_le_of_ne (hB L) (Ne.symm hd)
        exact hc.le.trans (hlt.trans_le (Submodule.finrank_mono hl))
    · unfold d W
      rw [hsame J hj]
      exact hB J
  have aux (S : Finset (Fin n)) (B : Fin n → Finset V)
      (hB : ∀ J : Finset (Fin n), J.card ≤ d B J)
      (hout : ∀ i ∉ S, ∃ x, B i = {x}) :
      ∃ f : Fin n → V, (∀ i, f i ∈ B i) ∧ LinearIndependent (ZMod 2) f := by
    induction S using Finset.induction_on generalizing B with
    | empty =>
      choose f hf using fun i => hout i (Finset.notMem_empty _)
      refine ⟨f, fun i => by simp [hf], linearIndependent_iff_card_le_finrank_span.mpr ?_⟩
      have he : (↑(Finset.univ.biUnion B) : Set V) = Set.range f := by
        ext x
        simp [hf, eq_comm]
      have h := hB Finset.univ
      unfold d W at h
      rw [he, Finset.card_univ] at h
      exact h
    | @insert i S hi ih =>
      obtain ⟨x,hx,hc⟩ := shrink B hB i
      have ho (j : Fin n) (hj : j ∉ S) : ∃ y, Function.update B i {x} j = {y} := by
        by_cases he : j = i
        · subst j
          exact ⟨x, Function.update_self ..⟩
        rw [Function.update_of_ne he]
        exact hout j (by simp [he,hj])
      obtain ⟨f,hf,hl⟩ := ih _ hc ho
      refine ⟨f, ?_, hl⟩
      intro j
      have h := hf j
      by_cases he : j = i
      · subst j
        rw [Function.update_self, Finset.mem_singleton] at h
        exact h.symm ▸ hx
      rw [Function.update_of_ne he] at h
      exact h
  exact aux Finset.univ H hh (by simp)

set_option maxHeartbeats 900000 in
theorem Conjectures.TriangleLogSaving.Hx06 : (open scoped Classical in
∀ n : ℕ, 1 ≤ n →
  let V := Fin n → ZMod 2
  ∀ H : Fin n → Finset V, (∀ i, 2 ≤ (H i).card) →
    let ok := fun f : Fin n → V => ∀ i, f i ∈ H i
    let basis := fun f : Fin n → V =>
      ∀ J : Finset (Fin n), J.Nonempty → (∑ i ∈ J, f i) ≠ 0
    let hall := ∀ J : Finset (Fin n),
      2^J.card ≤ ((J.biUnion H).powerset.image (fun S => ∑ v ∈ S, v)).card
    hall ↔ ∃ f g : Fin n → V, ok f ∧ ok g ∧ basis f ∧ ¬ basis g ∧
      (Finset.univ.filter (fun i => f i ≠ g i)).card = 1) := by
  classical
  intro n hn V H hh ok basis hall
  have htwo : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  have hs {ι : Type} (s : Finset ι) (f : ι → V) (c : ι → ZMod 2) :
      ∑ i ∈ s, c i • f i = ∑ i ∈ s.filter (fun i => c i = 1), f i := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases htwo (c i) with h|h <;> simp [h]
  have hc (s : Finset V) :
      (s.powerset.image (fun S => ∑ v ∈ S, v)).card =
        2 ^ Module.finrank (ZMod 2) ↥(Submodule.span (ZMod 2) (↑s : Set V)) := by
    let W := Submodule.span (ZMod 2) (↑s : Set V)
    have he : s.powerset.image (fun S => ∑ v ∈ S, v) = Finset.univ.filter (fun v => v ∈ W) := by
      ext v
      simp only [Finset.mem_image, Finset.mem_powerset, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨t,ht,rfl⟩
        exact W.sum_mem (fun x hx => Submodule.subset_span (ht hx))
      · intro hv
        obtain ⟨f,_,hf⟩ := Submodule.mem_span_finset.mp hv
        exact ⟨_, Finset.filter_subset _ s, (hs s id f).symm.trans hf⟩
    rw [he, ← Fintype.card_subtype, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
  have hb (f : Fin n → V) : basis f ↔ LinearIndependent (ZMod 2) f := by
    constructor
    · intro h
      refine Fintype.linearIndependent_iff.mpr fun c he i => ?_
      by_contra hi
      rw [hs] at he
      exact h _ ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,(htwo _).resolve_left hi⟩⟩ he
    · intro h J hJ he
      obtain ⟨i,hi⟩ := hJ
      exact one_ne_zero (linearIndependent_iff'.mp h J (fun _ => 1) (by simpa) i hi)
  constructor
  · intro h
    have hr (J : Finset (Fin n)) :
        J.card ≤ Module.finrank (ZMod 2) ↥(Submodule.span (ZMod 2) (↑(J.biUnion H) : Set V)) := by
      have hJ := h J
      rw [hc] at hJ
      exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hJ
    obtain ⟨f,hf,hli⟩ := radoPick n H hr
    obtain ⟨g,hg,hbad⟩ := badPick n hn H hh f hf hli
    by_contra hno
    let mix := fun (s : Finset (Fin n)) (i : Fin n) => if i ∈ s then g i else f i
    have ho (s : Finset (Fin n)) : ok (mix s) := by
      intro i
      unfold mix
      split <;> [exact hg i; exact hf i]
    have hi (s : Finset (Fin n)) : basis (mix s) := by
      induction s using Finset.induction_on with
      | empty => simpa [mix] using (hb f).mpr hli
      | @insert i s his ih =>
        by_cases e : f i = g i
        · have he : mix (insert i s) = mix s := by
            funext j
            by_cases hj : j = i <;> simp [mix,hj,his,e]
          exact he.symm ▸ ih
        by_contra hne
        refine hno ⟨_,_,ho s,ho (insert i s),ih,hne,?_⟩
        have he : (Finset.univ.filter fun j => mix s j ≠ mix (insert i s) j) = {i} := by
          ext j
          by_cases hj : j = i <;> simp [mix,hj,his,e]
        rw [he, Finset.card_singleton]
    exact hbad ((hb g).mp (by simpa [mix] using hi Finset.univ))
  · rintro ⟨f,g,hf,_,hl,_,_⟩ J
    rw [hc]
    have hi := ((hb f).mp hl).comp (fun x : ↥J => x.val) Subtype.val_injective
    have hle : Submodule.span (ZMod 2) (Set.range (f ∘ (fun x : ↥J => x.val))) ≤
        Submodule.span (ZMod 2) (↑(J.biUnion H) : Set V) := by
      apply Submodule.span_mono
      rintro _ ⟨x,rfl⟩
      exact Finset.mem_biUnion.mpr ⟨x.val,x.property,hf _⟩
    have hdim := Submodule.finrank_mono hle
    rw [finrank_span_eq_card hi,Fintype.card_coe] at hdim
    exact Nat.pow_le_pow_right (by decide) hdim
