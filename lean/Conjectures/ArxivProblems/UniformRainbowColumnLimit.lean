import Mathlib.Combinatorics.SetFamily.LYM
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Combinatorics.Hall.Basic
import Conjectures.ArxivProblems.UniformRainbowColumnLimit.PartC

section
namespace PartitionCuts

open Finset

variable {I V : Type} [DecidableEq I]

theorem reserve_rank (X : Finset I) (w : Finset I → ℕ) (b e : ℕ)
    (hb : 0 < b) (hlarge : b * e + (b + e) ≤ X.card)
    (hzero : w ∅ = 0)
    (hmono : ∀ A B, A ⊆ B → w A ≤ w B)
    (hsub : ∀ A B, w (A ∪ B) + w (A ∩ B) ≤ w A + w B)
    (hbase : w X + b ≤ X.card)
    (hfull : ∀ J ⊆ X, w X + J.card ≤ w J + X.card)
    (hgap : ∀ A ⊆ X, A.Nonempty → w X ≤ w A + e) :
    ∃ Y ⊆ X, Y.Nonempty ∧ X.card ≤ Y.card + b * (w X - w Y) ∧
      ∀ D ⊆ Y, D.card ≤ b → ∀ J ⊆ X \ D, w X + J.card ≤ w J + (X \ D).card := by
  classical
  let pool := X.powerset.filter (fun Z =>
    Z.Nonempty ∧ X.card ≤ Z.card + b * (w X - w Z))
  have hm (A : Finset I) : A ∈ pool ↔
      A ⊆ X ∧ A.Nonempty ∧ X.card ≤ A.card + b * (w X - w A) := by
    simp only [pool,mem_filter,mem_powerset]
  have hx : X.Nonempty := card_pos.mp (by omega)
  obtain ⟨Y,hY,hmin⟩ := pool.exists_min_image Finset.card
    ⟨X,(hm X).mpr ⟨Subset.refl X,hx,by simp⟩⟩
  obtain ⟨hy,hypos,hcost⟩ := (hm Y).mp hY
  refine ⟨Y,hy,hypos,hcost,?_⟩
  intro D hd hdb J hj
  by_contra! hbad
  have dy := card_sdiff_add_card_eq_card (hd.trans hy)
  have jx := hj.trans sdiff_subset
  have jpos : J.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn,hzero,card_empty] at hbad
    omega
  have hybig : b + e ≤ Y.card := by
    have h := Nat.mul_le_mul_left b
      (show w X - w Y ≤ e by have := hgap Y hy hypos; omega)
    omega
  have hyj := card_union_add_card_inter Y J
  have hu : Y ∪ J ⊆ X := union_subset hy jx
  have hle := card_le_card hu
  have hinter : (Y ∩ J).Nonempty := by
    have := hgap J jx jpos
    apply card_pos.mp
    omega
  have hdsmall : D.card + (Y ∩ J).card ≤ Y.card := by
    have hds : D ⊆ Y \ (Y ∩ J) := by
      intro i hi
      refine mem_sdiff.mpr ⟨hd hi,?_⟩
      intro he
      exact (mem_sdiff.mp (hj (mem_inter.mp he).2)).2 hi
    have := card_le_card hds
    have he := card_sdiff_add_card_eq_card (inter_subset_left (s₁ := Y) (s₂ := J))
    omega
  have h1 := hfull _ hu
  have h2 := hsub Y J
  have hlt : w (Y ∩ J) < w Y := by omega
  have hgap' : 0 < w Y - w (Y ∩ J) := by omega
  have hstep : Y.card ≤ (Y ∩ J).card + b * (w Y - w (Y ∩ J)) := by
    have hprod : b + (w Y - w (Y ∩ J)) ≤ b * (w Y - w (Y ∩ J)) + 1 := by
      let a := w Y - w (Y ∩ J)
      have ha : 0 < a := hgap'
      have prod := Nat.mul_le_mul_left (a - 1) hb
      rw [Nat.mul_one, Nat.mul_comm _ b, Nat.mul_sub, Nat.mul_one] at prod
      have hba : b ≤ b * a := by simpa using Nat.mul_le_mul_left b ha
      change b + a ≤ b * a + 1
      omega
    omega
  have hdecomp : b * (w X - w (Y ∩ J)) =
      b * (w X - w Y) + b * (w Y - w (Y ∩ J)) := by
    have := hmono _ _ hy
    rw [← Nat.left_distrib]
    congr 1
    omega
  have hz := hmin (Y ∩ J) ((hm _).mpr
    ⟨inter_subset_left.trans hy,hinter,by omega⟩)
  have hdpos : 0 < D.card := by
    have := hfull _ jx
    omega
  omega

variable [DecidableEq V]

theorem union_rank_submodular (A : I → Finset V) (Y J : Finset I) :
    ((Y ∪ J).biUnion A).card + ((Y ∩ J).biUnion A).card ≤
      (Y.biUnion A).card + (J.biUnion A).card := by
  rw [union_biUnion, ← card_union_add_card_inter (Y.biUnion A) (J.biUnion A)]
  exact Nat.add_le_add_left (card_le_card (subset_inter
    (biUnion_subset_biUnion_of_subset_left A inter_subset_left)
    (biUnion_subset_biUnion_of_subset_left A inter_subset_right))) _

theorem supply_of_rank (A : I → Finset V) (X T : Finset I) (ht : T ⊆ X)
    (hw : ∀ J ⊆ T, (X.biUnion A).card + J.card ≤ (J.biUnion A).card + T.card) :
    ∃ g : ↥(X.biUnion A) → I, Function.Injective g ∧
      ∀ v, g v ∈ T ∧ v.val ∈ A (g v) := by
  let N := fun v : ↥(X.biUnion A) => T.filter (fun i => v.val ∈ A i)
  have hall (S : Finset ↥(X.biUnion A)) : S.card ≤ (S.biUnion N).card := by
    let J := T \ S.biUnion N
    have hj : J ⊆ T := sdiff_subset
    have hs : S.biUnion N ⊆ T := by
      intro i hi
      obtain ⟨v,_,hiv⟩ := mem_biUnion.mp hi
      exact (mem_filter.mp hiv).1
    have hdis : Disjoint (S.image Subtype.val) (J.biUnion A) := by
      apply disjoint_left.mpr
      intro v hv h
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
      obtain ⟨i,hi,hui⟩ := mem_biUnion.mp h
      obtain ⟨hit,hn⟩ := mem_sdiff.mp hi
      exact hn (mem_biUnion.mpr ⟨u,hu,mem_filter.mpr ⟨hit,hui⟩⟩)
    have hb : S.image Subtype.val ∪ J.biUnion A ⊆ X.biUnion A :=
      union_subset (image_subset_iff.mpr fun v _ => v.property)
        (biUnion_subset_biUnion_of_subset_left A (hj.trans ht))
    have hc := card_le_card hb
    rw [card_union_of_disjoint hdis,card_image_of_injective _ Subtype.val_injective] at hc
    have h := hw J hj
    have he : J.card + (S.biUnion N).card = T.card := card_sdiff_add_card_eq_card hs
    omega
  obtain ⟨g,hg,hg'⟩ := (all_card_le_biUnion_card_iff_exists_injective N).mp hall
  exact ⟨g,hg,fun v => mem_filter.mp (hg' v)⟩

theorem reserve_singletons (X : Finset I) (A : I → Finset V) (b e : ℕ)
    (hb : 0 < b) (hlarge : b * e + (b + e) ≤ X.card)
    (hbase : (X.biUnion A).card + b ≤ X.card)
    (hfull : ∀ J ⊆ X, (X.biUnion A).card + J.card ≤ (J.biUnion A).card + X.card)
    (hgap : ∀ i ∈ X, (X.biUnion A).card ≤ (A i).card + e) :
    ∃ Y ⊆ X, Y.Nonempty ∧ X.card ≤ Y.card + b * ((X.biUnion A).card - (Y.biUnion A).card) ∧
      ∀ D ⊆ Y, D.card ≤ b → ∃ g : ↥(X.biUnion A) → I, Function.Injective g ∧
        ∀ v, g v ∈ X \ D ∧ v.val ∈ A (g v) := by
  obtain ⟨Y,hy,hpos,hcost,hrest⟩ := reserve_rank X (fun Z => (Z.biUnion A).card) b e
    hb hlarge (by simp)
    (fun _ _ h => card_le_card (biUnion_subset_biUnion_of_subset_left A h))
    (union_rank_submodular A) hbase hfull (by
      rintro Z hz ⟨i,hi⟩
      exact (hgap i (hz hi)).trans
        (Nat.add_le_add (card_le_card (subset_biUnion_of_mem A hi)) le_rfl))
  exact ⟨Y,hy,hpos,hcost,fun D hd hdb =>
    supply_of_rank A X (X \ D) sdiff_subset (hrest D hd hdb)⟩

theorem dense_supply (X H : Finset I) (Q : Finset V) (A : I → Finset V)
    (b g : ℕ) (hn : Q.card + b ≤ X.card) (hd : H.card ≤ b)
    (hmiss : ∀ i ∈ X, Q.card ≤ (Q ∩ A i).card + g)
    (hdeg : ∀ v ∈ Q, b + g ≤ (X.filter (fun i => v ∈ A i)).card) :
    ∃ f : ↥Q → I, Function.Injective f ∧ ∀ v, f v ∈ X \ H ∧ v.val ∈ A (f v) := by
  let N := fun v : ↥Q => (X \ H).filter (fun i => v.val ∈ A i)
  have hcard : Q.card ≤ (X \ H).card := by
    have := card_sdiff_add_card_inter X H
    have : (X ∩ H).card ≤ H.card := card_le_card inter_subset_right
    omega
  have hall (S : Finset ↥Q) : S.card ≤ (S.biUnion N).card := by
    rcases S.eq_empty_or_nonempty with he | ⟨v,hv⟩
    · simp [he]
    by_cases small : S.card ≤ g
    · let L := X.filter (fun i => v.val ∈ A i)
      have hsub : L \ H ⊆ N v := by
        intro i hi
        obtain ⟨hi',hn'⟩ := mem_sdiff.mp hi
        obtain ⟨hx,hv'⟩ := mem_filter.mp hi'
        exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hx,hn'⟩,hv'⟩
      have hsize : S.card ≤ (L \ H).card := by
        have hL : b + g ≤ L.card := hdeg v.val v.property
        have hi : (L ∩ H).card ≤ H.card := card_le_card inter_subset_right
        have := card_sdiff_add_card_inter L H
        omega
      exact hsize.trans (card_le_card (hsub.trans (subset_biUnion_of_mem _ hv)))
    · have hall' : X \ H ⊆ S.biUnion N := by
        intro i hi
        by_contra hi'
        have hdis : Disjoint (S.image Subtype.val) (Q ∩ A i) := by
          apply disjoint_left.mpr
          intro x hx h
          obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
          exact hi' (mem_biUnion.mpr ⟨u,hu,mem_filter.mpr ⟨hi,(mem_inter.mp h).2⟩⟩)
        have hsub : S.image Subtype.val ∪ (Q ∩ A i) ⊆ Q :=
          union_subset (image_subset_iff.mpr fun x _ => x.property) inter_subset_left
        have hw := card_le_card hsub
        rw [card_union_of_disjoint hdis,card_image_of_injective _ Subtype.val_injective] at hw
        have := hmiss i (mem_sdiff.mp hi).1
        omega
      exact (show S.card ≤ Q.card by simpa using card_le_univ S).trans
        (hcard.trans (card_le_card hall'))
  obtain ⟨f,hf,hf'⟩ := (all_card_le_biUnion_card_iff_exists_injective N).mp hall
  exact ⟨f,hf,fun v => mem_filter.mp (hf' v)⟩

def Selection (X : Finset I) (F : I → Finset V → Prop) (n : ℕ) : Prop :=
  ∃ (c : Fin n → I) (B : Fin n → Finset V), Function.Injective c ∧
    (∀ j, c j ∈ X ∧ F (c j) (B j)) ∧ Pairwise (fun i j => Disjoint (B i) (B j))

omit [DecidableEq I] in

theorem avoid_high {X : Finset I} {F : I → Finset V → Prop} {b : ℕ} (Q : Finset V)
    (h : Selection X F (Q.card + b)) :
    Selection X (fun i B => F i B ∧ Disjoint B Q) b := by
  classical
  obtain ⟨c,B,hc,hm,hdis⟩ := h
  let P := fun i => Disjoint (B i) Q
  have hbad : Fintype.card {i // ¬ P i} ≤ Q.card := by
    have hx (i : {i // ¬ P i}) : ∃ v : ↥Q, v.val ∈ B i.val := by
      obtain ⟨v,hb,hq⟩ := not_disjoint_iff.mp i.property
      exact ⟨⟨v,hq⟩,hb⟩
    choose f hf using hx
    have hinj : Function.Injective f := by
      intro i j he
      by_contra hn
      have hne : i.val ≠ j.val := fun e => hn (Subtype.ext e)
      exact disjoint_left.mp (hdis hne) (hf i) (by rw [he]; exact hf j)
    simpa using Fintype.card_le_of_injective f hinj
  rw [Fintype.card_subtype_compl, Fintype.card_fin] at hbad
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin b) ≤ Fintype.card {i // P i} by rw [Fintype.card_fin]; omega)
  refine ⟨fun i => c (g i).val,fun i => B (g i).val,?_,?_,?_⟩
  · exact fun _ _ e => g.injective (Subtype.ext (hc e))
  · intro j
    exact ⟨(hm _).1,(hm _).2,(g j).property⟩
  · exact fun _ _ hne => hdis (fun e => hne (g.injective (Subtype.ext e)))

theorem compress_iff (X : Finset I) (Q : Finset V) (A : I → Finset V)
    (F : I → Finset V → Prop) (b g : ℕ)
    (hn : Q.card + b ≤ X.card)
    (hmem : ∀ i ∈ X, ∀ v ∈ A i, F i {v})
    (hmiss : ∀ i ∈ X, Q.card ≤ (Q ∩ A i).card + g)
    (hdeg : ∀ v ∈ Q, b + g ≤ (X.filter (fun i => v ∈ A i)).card) :
    Selection X F (Q.card + b) ↔ Selection X (fun i B => F i B ∧ Disjoint B Q) b := by
  classical
  refine ⟨avoid_high Q,?_⟩
  rintro ⟨c,B,hc,hm,hdis⟩
  let H := univ.image c
  have hd : H.card ≤ b := by simp [H,card_image_of_injective _ hc]
  obtain ⟨f,hf,hf'⟩ := dense_supply X H Q A b g hn hd hmiss hdeg
  let e : Fin (Q.card + b) ≃ ↥Q ⊕ Fin b := Fintype.equivOfCardEq (by simp)
  let a : ↥Q ⊕ Fin b → I := Sum.elim f c
  let D : ↥Q ⊕ Fin b → Finset V := Sum.elim (fun v => {v.val}) B
  have hne (v : ↥Q) (j : Fin b) : f v ≠ c j := fun eq =>
    (mem_sdiff.mp (hf' v).1).2 (mem_image.mpr ⟨j,mem_univ j,eq.symm⟩)
  have hi : Function.Injective a := by
    rintro (v|i) (w|j) he
    · exact congrArg Sum.inl (hf he)
    · exact (hne v j he).elim
    · exact (hne w i he.symm).elim
    · exact congrArg Sum.inr (hc he)
  have hgood (x : ↥Q ⊕ Fin b) : a x ∈ X ∧ F (a x) (D x) := by
    cases x with
    | inl v =>
      have hx := (mem_sdiff.mp (hf' v).1).1
      exact ⟨hx,hmem _ hx _ (hf' v).2⟩
    | inr j => exact ⟨(hm j).1,(hm j).2.1⟩
  have hcross (v : ↥Q) (j : Fin b) : Disjoint ({v.val} : Finset V) (B j) :=
    disjoint_singleton_left.mpr (fun hv => disjoint_left.mp (hm j).2.2 hv v.property)
  have hp : Pairwise fun i j => Disjoint (D i) (D j) := by
    rintro (v|i) (w|j) h
    · change Disjoint ({v.val} : Finset V) {w.val}
      exact disjoint_singleton_left.mpr fun he => h
        (congrArg Sum.inl (Subtype.ext (mem_singleton.mp he)))
    · exact hcross v j
    · exact (hcross w i).symm
    · exact hdis (fun he => h (congrArg Sum.inr he))
  exact ⟨a ∘ e,D ∘ e,hi.comp e.injective,fun j => hgood (e j),
    fun _ _ h => hp (fun he => h (e.injective he))⟩

end PartitionCuts
end

section
namespace PartitionCuts.Square.Hits

open Finset
noncomputable section
variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I] [DecidableEq I]
  {k d b : ℕ} {C : I → Finset (Finset V)}

omit [DecidableEq V] [Fintype V] [DecidableEq I] in
lemma selected (h : Rainbow C k) : Selection univ (fun i B => B ∈ C i) k := by
  obtain ⟨H,hc,hp,f,a⟩ := h
  let e : Fin k ≃ ↥H := Fintype.equivOfCardEq (by simp [hc])
  refine ⟨fun j => f (e j),fun j => (e j).val,?_,?_,?_⟩
  · intro i j eq
    exact e.injective (Subtype.ext (a.distinct (e i).property (e j).property eq))
  · exact fun j => ⟨mem_univ _,a.valid _ (e j).property⟩
  · exact fun i j h => hp (e i).property (e j).property (fun eq => h (e.injective (Subtype.ext eq)))

lemma choose_core (hm : Fintype.card V = d+b)
    (hc : ∀ i, (C i).card = b) (hp : ∀ i, Packing (C i)) (hl : ∀ i, Large (C i))
    (hi : allowance d < Fintype.card I + 20*d*d) :
    Selection univ (fun i B => B ∈ C i) b := by
  have pos : 0 < Fintype.card I := by have := holdback d; omega
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp pos
  rcases b with _|(_|r)
  · exact ⟨Fin.elim0,Fin.elim0,fun x => Fin.elim0 x,fun x => Fin.elim0 x,fun x => Fin.elim0 x⟩
  · obtain ⟨E,he⟩ := card_pos.mp (show 0 < (C i).card by rw [hc]; decide)
    exact ⟨fun _ => i,fun _ => E,fun _ _ _ => Fin.ext (by omega),
      fun _ => ⟨mem_univ _,he⟩,fun _ _ h => False.elim (h (Fin.ext (by omega)))⟩
  have n := card_le_univ (Support (C i))
  rw [Support,card_biUnion (hp i)] at n
  simp only [id] at n
  have len := sum_le_sum (s := C i) (fun E he => hl i E he)
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,hc] at len
  apply selected
  by_contra hn
  exact hi.not_ge (core_bound (r := r) (by omega) (by omega) hc hp hl hn)

lemma few_missed (hm : Fintype.card V = d+k)
    {S : Finset (Finset V)} (hc : S.card = k) (hp : Packing S)
    (hl : ∀ E ∈ S, E.Nonempty) :
    Fintype.card V ≤ (univ.filter (fun v => {v} ∈ S)).card + 2*d := by
  let F := univ.filter (fun v => {v} ∈ S)
  have sub : S.filter (fun E => E.card = 1) ⊆ F.image (fun v => ({v} : Finset V)) := by
    intro E he
    obtain ⟨he,h⟩ := mem_filter.mp he
    obtain ⟨v,rfl⟩ := card_eq_one.mp h
    exact mem_image.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,he⟩,rfl⟩
  have a : (S.filter (fun E => E.card = 1)).card ≤ F.card :=
    (card_le_card sub).trans card_image_le
  have n := card_le_univ (Support S)
  rw [Support,card_biUnion hp] at n
  simp only [id] at n
  have cost : ∑ E ∈ S, (2:ℕ) ≤ ∑ E ∈ S, (E.card + if E.card = 1 then 1 else 0) := by
    apply sum_le_sum
    intro E he
    have := card_pos.mpr (hl E he)
    split <;> omega
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,hc,sum_add_distrib,← card_filter] at cost
  change Fintype.card V ≤ F.card + 2*d
  omega

end
end PartitionCuts.Square.Hits
end

section
namespace PartitionCuts.Square.Hits

open Finset
noncomputable section
variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I]
  {d : ℕ}

lemma missed_in {A : Finset V} (h : Fintype.card V ≤ A.card + 2*d) (S : Finset V) :
    S.card ≤ (S ∩ A).card + 2*d := by
  have b := card_le_univ (S ∪ A)
  have c := card_union_add_card_inter S A
  omega

lemma frequent [DecidableEq I] (A : I → Finset V)
    (h : ∀ i, Fintype.card V ≤ (A i).card + 2*d)
    (hi : 10*d < Fintype.card I) :
    ∃ (Q : Finset V) (G : Finset I), (univ \ Q).card ≤ 4*d ∧
      Fintype.card I ≤ G.card + 20*d*d ∧
      (∀ v ∈ Q, 5*d ≤ (univ.filter (fun i => v ∈ A i)).card) ∧ (∀ i ∈ G, A i ⊆ Q) := by
  let F (v : V) := univ.filter (fun i => v ∈ A i)
  let Q := univ.filter (fun v => 5*d ≤ (F v).card)
  let R := univ \ Q
  have le (v) (hv : v ∈ R) : (F v).card ≤ 5*d := by
    have t : v ∉ Q := (mem_sdiff.mp hv).2
    exact le_of_not_ge (fun g => t (mem_filter.mpr ⟨mem_univ _,g⟩))
  have sums : ∑ v ∈ R, (F v).card = ∑ i, (R ∩ A i).card := by
    have eq (i) : R ∩ A i = R.filter (fun v => v ∈ A i) := by ext; simp
    simp only [F,eq,card_filter]
    rw [sum_comm]
  have a := sum_le_sum (s := R) le
  rw [sum_const,nsmul_eq_mul,Nat.cast_id] at a
  have lower := sum_le_sum (s := univ) fun i _ => missed_in (h i) R
  rw [sum_add_distrib,sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul,Nat.cast_id,
    ← sums] at lower
  have few : R.card ≤ 4*d := by
    apply le_of_mul_le_mul_left _ (show 0 < Fintype.card I by omega)
    linarith [Nat.mul_le_mul_right R.card hi.le]
  have size : (R.biUnion F).card ≤ 20*d*d :=
    calc
      _ ≤ _ := card_biUnion_le
      _ ≤ _ := a
      _ ≤ 4*d*(5*d) := Nat.mul_le_mul_right _ few
      _ = _ := by ring
  let G := univ \ R.biUnion F
  have total : G.card + (R.biUnion F).card = Fintype.card I := by
    rw [← card_univ]
    exact card_sdiff_add_card_eq_card (subset_univ _)
  refine ⟨Q,G,few,by omega,fun v hv => (mem_filter.mp hv).2,?_⟩
  intro i hi v hv
  by_contra ne
  have vr : v ∈ R := mem_sdiff.mpr ⟨mem_univ _,ne⟩
  exact (mem_sdiff.mp hi).2 (mem_biUnion.mpr ⟨v,vr,mem_filter.mpr ⟨mem_univ _,hv⟩⟩)

end
end PartitionCuts.Square.Hits
end

section
namespace PartitionCuts.Square.Hits.Slices

open Finset
noncomputable section
section
variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I] [DecidableEq I]
  {d b : ℕ} {C : I → Finset (Finset V)}

lemma choose_core (hm : Fintype.card V = d+b)
    (hc : ∀ i, (C i).card = b) (hp : ∀ i, Packing (C i)) (hl : ∀ i, Large (C i))
    (hi : allowance d < Fintype.card I + 10*d*d) :
    Selection univ (fun i B => B ∈ C i) b := by
  have pos : 0 < Fintype.card I := by have := holdback d; omega
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp pos
  rcases b with _|(_|r)
  · exact ⟨Fin.elim0,Fin.elim0,fun x => Fin.elim0 x,fun x => Fin.elim0 x,fun x => Fin.elim0 x⟩
  · obtain ⟨E,he⟩ := card_pos.mp (show 0 < (C i).card by rw [hc]; decide)
    exact ⟨fun _ => i,fun _ => E,fun _ _ _ => Fin.ext (by omega),
      fun _ => ⟨mem_univ _,he⟩,fun _ _ h => False.elim (h (Fin.ext (by omega)))⟩
  have n := card_le_univ (Support (C i))
  rw [Support,card_biUnion (hp i)] at n
  simp only [id] at n
  have len := sum_le_sum (s := C i) (fun E he => hl i E he)
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,hc] at len
  apply selected
  by_contra hn
  exact hi.not_ge (core_bound (r := r) (by omega) (by omega) hc hp hl hn)

end

variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I] {d : ℕ}

lemma frequent [DecidableEq I] (A : I → Finset V)
    (h : ∀ i, Fintype.card V ≤ (A i).card + 2*d)
    (hi : 20*d < Fintype.card I) :
    ∃ (Q : Finset V) (G : Finset I), (univ \ Q).card ≤ 3*d ∧
      Fintype.card I ≤ G.card + 10*d*d ∧
      (∀ v ∈ Q, 4*d ≤ (univ.filter (fun i => v ∈ A i)).card) ∧ (∀ i ∈ G, A i ⊆ Q) := by
  let F (v : V) := univ.filter (fun i => v ∈ A i)
  let Q := univ.filter (fun v => 4*d ≤ (F v).card)
  let R := univ \ Q
  have le (v) (hv : v ∈ R) : (F v).card ≤ 4*d := by
    have t : v ∉ Q := (mem_sdiff.mp hv).2
    exact le_of_not_ge (fun g => t (mem_filter.mpr ⟨mem_univ _,g⟩))
  have sums : ∑ v ∈ R, (F v).card = ∑ i, (R ∩ A i).card := by
    have eq (i) : R ∩ A i = R.filter (fun v => v ∈ A i) := by ext; simp
    simp only [F,eq,card_filter]
    rw [sum_comm]
  have a := sum_le_sum (s := R) le
  rw [sum_const,nsmul_eq_mul,Nat.cast_id] at a
  have lower := sum_le_sum (s := univ) fun i _ => missed_in (h i) R
  rw [sum_add_distrib,sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul,Nat.cast_id,
    ← sums] at lower
  have few : 2*R.card ≤ 5*d := by
    apply le_of_mul_le_mul_left _ (show 0 < Fintype.card I by omega)
    linarith [Nat.mul_le_mul_right R.card hi.le]
  have size : (R.biUnion F).card ≤ 10*d*d :=
    calc
      _ ≤ _ := card_biUnion_le
      _ ≤ _ := a
      _ ≤ _ := by linarith only [Nat.mul_le_mul_right (2*d) few]
  let G := univ \ R.biUnion F
  have total : G.card + (R.biUnion F).card = Fintype.card I := by
    rw [← card_univ]
    exact card_sdiff_add_card_eq_card (subset_univ _)
  refine ⟨Q,G,by change R.card ≤ 3*d; omega,by omega,fun v hv => (mem_filter.mp hv).2,?_⟩
  intro i hi v hv
  by_contra ne
  have vr : v ∈ R := mem_sdiff.mpr ⟨mem_univ _,ne⟩
  exact (mem_sdiff.mp hi).2 (mem_biUnion.mpr ⟨v,vr,mem_filter.mpr ⟨mem_univ _,hv⟩⟩)

end
end PartitionCuts.Square.Hits.Slices
end

section
namespace PartitionCuts.Square.Hits

open Finset
noncomputable section
variable {V I : Type} [DecidableEq V] [Fintype V] {b : ℕ}
  {S : Finset (Finset V)} {Q : Finset V}

omit [Fintype V] in
lemma avoid_supply (hp : Packing S) (hc : S.card = Q.card + b) :
    ∃ T ⊆ S, T.card = b ∧ ∀ E ∈ T, Disjoint E Q := by
  classical
  let P (E : Finset V) := Disjoint E Q
  let R := S.filter (fun E => ¬P E)
  have h (E : ↥R) : ∃ v : ↥Q, v.val ∈ E.val := by
    have hn : ¬Disjoint E.val Q := (mem_filter.mp E.property).2
    obtain ⟨v,hv,hq⟩ := not_disjoint_iff.mp hn
    exact ⟨⟨v,hq⟩,hv⟩
  choose f hf using h
  have inj : Function.Injective f := by
    intro E F eq
    by_contra ne
    have d := hp (mem_filter.mp E.property).1 (mem_filter.mp F.property).1 (mt Subtype.ext ne)
    exact disjoint_left.mp d (hf E) (by rw [eq]; exact hf F)
  have size : R.card ≤ Q.card := by simpa using Fintype.card_le_of_injective f inj
  have count : (S.filter P).card + R.card = S.card := card_filter_add_card_filter_not P
  obtain ⟨T,ht,he⟩ := exists_subset_card_eq (show b ≤ (S.filter P).card by omega)
  exact ⟨T,ht.trans (filter_subset _ _),he,fun E hE => (mem_filter.mp (ht hE)).2⟩

lemma on_complement (hp : Packing S) (hc : S.card = Q.card + b)
    (hl : ∀ E ∈ S, E.Nonempty) (hq : ∀ v, {v} ∈ S → v ∈ Q) :
    ∃ T : Finset (Finset ↥(univ \ Q)), T.card = b ∧ Packing T ∧ Large T ∧
      ∀ E ∈ T, E.map (Function.Embedding.subtype (fun v => v ∈ univ \ Q)) ∈ S := by
  obtain ⟨T,ht,he,hd⟩ := avoid_supply hp hc
  let p (v : V) := v ∈ univ \ Q
  let f := Function.Embedding.subtype p
  let g (E : Finset V) := E.subtype p
  have inv (E) (h : E ∈ T) : (g E).map f = E := by
    change (E.subtype p).map (Function.Embedding.subtype p) = E
    rw [subtype_map]
    exact filter_true_of_mem (fun v hv => mem_sdiff.mpr
      ⟨mem_univ _,fun hq => disjoint_left.mp (hd E h) hv hq⟩)
  have inj : Set.InjOn g ↑T := by
    intro E hE F hF eq
    exact (inv E hE).symm.trans ((congrArg (Finset.map f) eq).trans (inv F hF))
  refine ⟨T.image g,(card_image_of_injOn inj).trans he,?_,?_,?_⟩
  · intro E hE F hF ne
    obtain ⟨X,hx,rfl⟩ := mem_image.mp hE
    obtain ⟨Y,hy,rfl⟩ := mem_image.mp hF
    change Disjoint (g X) (g Y)
    rw [← disjoint_map f,inv _ hx,inv _ hy]
    exact hp (ht hx) (ht hy) (mt (congrArg g) ne)
  · intro E hE
    obtain ⟨X,hx,rfl⟩ := mem_image.mp hE
    rw [← card_map (f := f),inv X hx]
    have pos := card_pos.mpr (hl X (ht hx))
    by_contra e
    obtain ⟨v,rfl⟩ := card_eq_one.mp (show X.card = 1 by omega)
    exact disjoint_left.mp (hd _ hx) (mem_singleton_self v) (hq v (ht hx))
  · intro E hE
    obtain ⟨X,hx,rfl⟩ := mem_image.mp hE
    change (g X).map f ∈ S
    rw [inv X hx]
    exact ht hx

end
end PartitionCuts.Square.Hits
end

section
namespace PartitionCuts.Square.Hits.Slices

open Finset
noncomputable section
variable {V I : Type} [DecidableEq V] [Fintype V] [DecidableEq I] [Fintype I]
  {d k b : ℕ} {C : I → Finset (Finset V)} {Q : Finset V} {G : Finset I}

lemma respect_reserve (hm : Fintype.card V = d+k)
    (hc : ∀ i, (C i).card = k) (hp : ∀ i, Packing (C i))
    (hl : ∀ i, ∀ E ∈ C i, E.Nonempty) (hb : Q.card+b = k)
    (good : ∀ i ∈ G, ∀ v, {v} ∈ C i → v ∈ Q)
    (big : allowance d < G.card + 10*d*d) :
    Selection univ (fun i E => E ∈ C i ∧ Disjoint E Q) b := by
  let p (v : V) := v ∈ univ \ Q
  let f := Function.Embedding.subtype p
  have count (i) : (C i).card = Q.card + b := (hc i).trans hb.symm
  choose T ht hp' hl' hback using fun i : ↥G =>
    on_complement (hp i.val) (count i.val) (hl i.val) (good _ i.property)
  have size : Fintype.card ↥(univ \ Q) = d+b := by
    rw [Fintype.card_coe,card_sdiff_of_subset (subset_univ _),card_univ]
    omega
  have enough : allowance d < Fintype.card ↥G + 10*d*d := by rwa [Fintype.card_coe]
  obtain ⟨c,B,hc',mem,apart⟩ := choose_core size ht hp' hl' enough
  refine ⟨fun j => (c j).val,fun j => (B j).map f,?_,?_,?_⟩
  · exact fun _ _ h => hc' (Subtype.ext h)
  · intro j
    refine ⟨mem_univ _,hback _ _ (mem j).2,disjoint_left.mpr ?_⟩
    intro v hv h
    obtain ⟨x,_,rfl⟩ := mem_map.mp hv
    exact (mem_sdiff.mp x.property).2 h
  · exact fun _ _ ne => (disjoint_map f).mpr (apart ne)

theorem any_columns (hm : Fintype.card V = d+k)
    (hc : ∀ i, (C i).card = k) (hp : ∀ i, Packing (C i))
    (hl : ∀ i, ∀ E ∈ C i, E.Nonempty) (hk : k ≤ Fintype.card I)
    (hi : allowance d < Fintype.card I) :
    Selection univ (fun i E => E ∈ C i) k := by
  let A (i : I) := univ.filter (fun v => {v} ∈ C i)
  have miss (i) : Fintype.card V ≤ (A i).card + 2*d :=
    few_missed hm (hc i) (hp i) (hl i)
  obtain ⟨Q,G,few,loss,deg,good⟩ := frequent A miss (lt_of_le_of_lt (high_degree d) hi)
  have step (P : Finset V) (b : ℕ) (sub : P ⊆ Q) (size : P.card+b = k) (bound : b ≤ 2*d)
      (small : Selection univ (fun i E => E ∈ C i ∧ Disjoint E P) b) :
      Selection univ (fun i E => E ∈ C i) k := by
    have len : P.card + b ≤ (univ : Finset I).card := by rw [card_univ]; omega
    rw [← size]
    exact (compress_iff univ P A (fun i E => E ∈ C i) b (2*d) len
      (fun _ _ _ hv => (mem_filter.mp hv).2) (fun i _ => missed_in (miss i) P)
      (fun v hv => le_trans (by omega : b+2*d ≤ 4*d) (deg _ (sub hv)))).mpr small
  by_cases e : k ≤ Q.card
  · obtain ⟨P,sub,eq⟩ := exists_subset_card_eq e
    apply step P 0 sub (by omega) (by omega)
    exact ⟨Fin.elim0,Fin.elim0,fun x => Fin.elim0 x,fun x => Fin.elim0 x,fun x => Fin.elim0 x⟩
  · rw [card_sdiff_of_subset (subset_univ _),card_univ] at few
    have h : Q.card + (k-Q.card) = k := by omega
    exact step Q _ Subset.rfl h (by omega) (respect_reserve (G := G) hm hc hp hl h
      (fun i hn v hv => good i hn (mem_filter.mpr ⟨mem_univ _,hv⟩)) (by omega))

end
end PartitionCuts.Square.Hits.Slices
end

theorem Conjectures.ArxivProblems.UniformRainbowColumnLimit :
  (by
  classical
  exact ∀ (V I : Type) [DecidableEq V] [Fintype V] [DecidableEq I] [Fintype I]
    (d k : ℕ) (C : I → Finset (Finset V)),
    let T := fun r : ℕ => (r+1).choose (r/2)
    Fintype.card V = d+k → (∀ i, (C i).card = k) →
    (∀ i, (↑(C i) : Set (Finset V)).PairwiseDisjoint id) →
    (∀ i, ∀ E ∈ C i, E.Nonempty) → k ≤ Fintype.card I →
    min (30*T d) (T (d+5)) < Fintype.card I →
    ∃ (c : Fin k → I) (B : Fin k → Finset V), Function.Injective c ∧
      (∀ j, B j ∈ C (c j)) ∧ Pairwise (fun i j => Disjoint (B i) (B j))) := by
  classical
  intro V I _ _ _ _ d k C T hm count pair nonempty enough bound
  obtain ⟨c,B,hi,mem,disj⟩ :=
    PartitionCuts.Square.Hits.Slices.any_columns (d:=d) (k:=k) (C:=C)
      hm count pair nonempty enough bound
  exact ⟨c,B,hi,fun j => (mem j).2,disj⟩
