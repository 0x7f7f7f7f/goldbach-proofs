import Conjectures.Erdos.P1020.Layer8

-- SPDX-License-Identifier: Apache-2.0
/- Adapted from Rasmus Hjulskov, erdos-1020-lean, for v4.36.
   Files combined, proof steps updated, certificate storage revised.
   Attribution and notices in this proof's entry file. -/
-- Erdos1020General.SelectorCount
section
namespace Erdos1020.Selector
open Finset
variable {q k : ℕ}
noncomputable def avoiding (I : Finset (Fin k)) (X : Finset (Fin q)) :
    Finset (Fin k ↪ Fin q) :=
  univ.filter fun z => Disjoint (I.map z) X
def ExactAvoidance (q k : ℕ) : Prop :=
  ∀ I : Finset (Fin k), ∀ X : Finset (Fin q),
    (avoiding I X).card * q.choose I.card =
       Fintype.card (Fin k ↪ Fin q) * (q-X.card).choose I.card
private lemma transport {S T : Finset (Fin q)} (e : S.card = T.card) :
    ∃ σ : Equiv.Perm (Fin q), S.map σ.toEmbedding = T := by
  let f := equivOfCardEq e
  obtain ⟨σ,h⟩ := Equiv.Perm.exists_extending_pair (fun i : S => i.val)
    (fun i : S => (f i).val) Subtype.val_injective (Subtype.val_injective.comp f.injective)
  refine ⟨σ,?_⟩
  ext i
  rw [mem_map]
  constructor
  · rintro ⟨j,hj,rfl⟩
    change σ j ∈ T
    rw [show σ j = (f ⟨j,hj⟩).val from h ⟨j,hj⟩]
    exact (f ⟨j,hj⟩).property
  intro hi
  obtain ⟨j,rfl'⟩ := f.surjective ⟨i,hi⟩
  exact ⟨j.val,j.property,(h j).trans (congrArg Subtype.val rfl')⟩
private lemma constant_fibre (I : Finset (Fin k)) {S T : Finset (Fin q)}
    (e : S.card = T.card) :
    #{z : Fin k ↪ Fin q | I.map z = S} = #{z : Fin k ↪ Fin q | I.map z = T} := by
  obtain ⟨σ,rfl⟩ := transport e
  refine card_bij (fun z _ => z.trans σ.toEmbedding) ?_ ?_ ?_
  · intro z hz
    simp only [mem_filter,mem_univ,true_and] at hz ⊢
    rw [← map_map,hz]
  · intro z _ w _ h
    apply Function.Embedding.ext
    intro i
    exact σ.injective (congrArg (fun z : Fin k ↪ Fin q => z i) h)
  intro w hw
  have inv : (w.trans σ.symm.toEmbedding).trans σ.toEmbedding = w := by
    ext i
    simp
  refine ⟨w.trans σ.symm.toEmbedding,?_,inv⟩
  simp only [mem_filter,mem_univ,true_and] at hw ⊢
  apply map_injective σ.toEmbedding
  rwa [map_map,inv]
private lemma pool_card (I : Finset (Fin k)) (U : Finset (Fin q))
    {S : Finset (Fin q)} (sz : S.card = I.card) :
    #{z : Fin k ↪ Fin q | I.map z ⊆ U} =
      U.card.choose I.card * #{z : Fin k ↪ Fin q | I.map z = S} := by
  have maps : Set.MapsTo (fun z : Fin k ↪ Fin q => I.map z)
      ↑(univ.filter (fun z : Fin k ↪ Fin q => I.map z ⊆ U)) ↑(U.powersetCard I.card) := by
    intro z hz
    exact mem_powersetCard.mpr ⟨(mem_filter.mp hz).2,card_map z⟩
  rw [card_eq_sum_card_fiberwise maps,← card_powersetCard]
  apply sum_const_nat
  intro T mem
  obtain ⟨sub,sz'⟩ := mem_powersetCard.mp mem
  rw [← constant_fibre I (sz'.trans sz.symm)]
  congr 1
  ext z
  simp only [mem_filter,mem_univ,true_and]
  exact ⟨And.right,fun e => ⟨e ▸ sub,e⟩⟩
theorem exact_avoidance (hk : k ≤ q) : ExactAvoidance q k := by
  intro I X
  have le : I.card ≤ (univ : Finset (Fin q)).card := by
    simpa using (card_le_univ I).trans (show Fintype.card (Fin k) ≤ q by simpa)
  obtain ⟨S,_,sz⟩ := exists_subset_card_eq le
  have total := pool_card I univ sz
  simp at total
  have part := pool_card I Xᶜ sz
  simp only [subset_compl_iff_disjoint_right,card_compl,Fintype.card_fin] at part
  unfold avoiding
  rw [part,Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin,total]
  ac_rfl
end Erdos1020.Selector
end

-- Erdos1020General.SelectorAverage
section
namespace Erdos1020.Selector
open Finset Twin
variable {q k d : ℕ}
open scoped Classical in
noncomputable def good (A : Roles q k) (t : Bool) (X : Finset (Fin q)) :
    Finset (Fin k) := univ.filter fun i => A i (liftEdge t X)
noncomputable def miss (A : Roles q k) (t : Bool) (X : Finset (Fin q)) : ℚ :=
  if (good A t X).card = k then 0
  else ((q-X.card).choose (good A t X).card : ℚ) / q.choose (good A t X).card
def AverageBound (q k d : ℕ) (A : Roles q k) : Prop :=
  (q.choose d : ℚ) * (q-(k-1)).choose (d+1) ≤
    (∑ X ∈ layer q (d+1), miss A false X) * star q (k-1) d +
    (∑ X ∈ layer q d, miss A true X) * (q-(k-1)).choose (d+1)
private lemma full (A : Roles q k) (t : Bool) (X : Finset (Fin q)) :
    (good A t X).card = k ↔ ∀ i, A i (liftEdge t X) := by
  classical
  have e := card_eq_iff_eq_univ (good A t X)
  rw [Fintype.card_fin] at e
  rw [e]
  simp [good,eq_univ_iff_forall]
private lemma off (A : Roles q k) (t : Bool) (X : Finset (Fin q)) (z : Fin k ↪ Fin q)
    (size : (liftEdge t X).card = d+1) :
    X ∉ part (selected d A (site z)) t ↔
      (good A t X).card ≠ k ∧ Disjoint ((good A t X).map z) X := by
  classical
  rw [mem_part,mem_selected,and_iff_right size,accepts,not_or,← full]
  apply and_congr_right
  intro _
  constructor
  · intro h
    apply disjoint_left.mpr
    intro x hx inX
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
    exact h ⟨i,old.mpr inX,(mem_filter.mp hi).2⟩
  rintro dis ⟨i,hit,test⟩
  exact disjoint_left.mp dis (mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,test⟩,rfl⟩) (old.mp hit)
theorem per_row (hk : k ≤ q) (A : Roles q k) (t : Bool) (X : Finset (Fin q))
    (size : (liftEdge t X).card = d+1) :
    (∑ z : Fin k ↪ Fin q, if X ∉ part (selected d A (site z)) t then (1:ℚ) else 0) =
      Fintype.card (Fin k ↪ Fin q) * miss A t X := by
  classical
  rw [sum_boole,miss]
  split_ifs with h
  · have all (z : Fin k ↪ Fin q) : X ∈ part (selected d A (site z)) t :=
      mem_part.mpr (mem_selected.mpr ⟨size,.inl ((full _ _ _).mp h)⟩)
    simp only [all,not_true_eq_false,filter_false,card_empty,Nat.cast_zero,mul_zero]
  have e : univ.filter (fun z : Fin k ↪ Fin q => X ∉ part (selected d A (site z)) t) =
      avoiding (good A t X) X := by
    ext z
    simp only [avoiding,mem_filter,off A t X z size,and_iff_right (show (good A t X).card ≠ k from h)]
  rw [e,← mul_div_assoc]
  have le : (good A t X).card ≤ q := (card_le_univ _).trans (by simpa)
  apply (eq_div_iff (by exact_mod_cast (Nat.choose_pos le).ne')).mpr
  exact_mod_cast exact_avoidance hk (good A t X) X
private lemma layer_sum (hk : k ≤ q) (A : Roles q k) (j : ℕ) (t : Bool)
    (size : ∀ X : Finset (Fin q), (liftEdge t X).card = d+1 ↔ X.card = j) :
    (∑ z : Fin k ↪ Fin q, ((q.choose j : ℚ) - (part (selected d A (site z)) t).card)) =
      Fintype.card (Fin k ↪ Fin q) * ∑ X ∈ layer q j, miss A t X := by
  classical
  have count (z : Fin k ↪ Fin q) :
      (q.choose j : ℚ) - (part (selected d A (site z)) t).card =
      ∑ X ∈ layer q j, if X ∉ part (selected d A (site z)) t then (1:ℚ) else 0 := by
    rw [sum_boole,sub_eq_iff_eq_add',← Nat.cast_add]
    apply congrArg Nat.cast
    have sub : part (selected d A (site z)) t ⊆ layer q j := fun X h =>
      in_layer.mpr ((size X).mp (mem_selected.mp (mem_part.mp h)).1)
    have h := card_filter_add_card_filter_not (s := layer q j)
      (fun X => X ∈ part (selected d A (site z)) t)
    rw [filter_mem_eq_inter,inter_eq_right.mpr sub,layer_size] at h
    exact h.symm
  simp_rw [count]
  rw [sum_comm,mul_sum]
  exact sum_congr rfl fun X hx => per_row hk A t X ((size X).mpr (in_layer.mp hx))
theorem average (hk : 1 ≤ k) (pop : q = k*(d+1)-1) (room : k ≤ q)
    (ls : LSStatement k (d+1)) {A : Roles q k} (cross : CrossDependent d A) (ins : Inserts A) :
    AverageBound q k d A := by
  classical
  let _ : Nonempty (Fin k ↪ Fin q) := ⟨Fin.castLEEmb room⟩
  have pos : (0:ℚ) < Fintype.card (Fin k ↪ Fin q) := by exact_mod_cast Fintype.card_pos
  unfold AverageBound
  apply (mul_le_mul_iff_right₀ pos).mp
  conv_rhs => rw [mul_add,← mul_assoc,← mul_assoc]
  rw [← layer_sum (d := d) room A (d+1) false (by simp [liftEdge]),
    ← layer_sum (d := d) room A d true (by simp [liftEdge]),
    sum_mul,sum_mul,← sum_add_distrib]
  rw [← card_univ,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro z _
  have bound : ((part (selected d A (site z)) false).card : ℚ) * star q (k-1) d +
       (part (selected d A (site z)) true).card * (q-(k-1)).choose (d+1) ≤
       (q.choose (d+1) : ℚ) * star q (k-1) d := by
    exact_mod_cast site_chord hk pop ls cross ins z
  linarith only [bound]
end Erdos1020.Selector
end

-- Erdos1020General.FixedLayerScoreRoles
section
open Finset EMC EMC.Spec Erdos1020.K5M2
noncomputable section
namespace Erdos1020.FixedLayer.Score
open Slice
variable {n q k t d : ℕ} {G L : Family n} {M T : Row n}
  {c : Fin k ↪ Fin n} {e : Fin q ↪ Fin n}
def eraseLast (Y : Row (q+1)) : Row q := univ.filter (fun i => i.castSucc ∈ Y)
def rowAt (c : Fin k ↪ Fin n) (e : Fin q ↪ Fin n) (i : Fin k) (X : Row q) :=
  insert (c i) (X.map e)
def roles (c : Fin k ↪ Fin n) (e : Fin q ↪ Fin n) (G L : Family n) : Selector.Roles q k :=
  fun i Y => rowAt c e i (eraseLast Y) ∈ (if Fin.last q ∈ Y then L else G)
def Separate (c : Fin k ↪ Fin n) (e : Fin q ↪ Fin n) := ∀ i j, c i ≠ e j
def territory (c : Fin k ↪ Fin n) (e : Fin q ↪ Fin n) := univ.map c ∪ univ.map e
def Safe (c : Fin k ↪ Fin n) (e : Fin q ↪ Fin n) (G L : Family n) :=
  ∀ Y ∈ L, Y ⊆ territory c e →
    ¬ (G.filter fun X => Disjoint X Y ∧ X ⊆ territory c e).HasHypergraphMatching (k-1)
@[simp] theorem eraseLast_lift (t : Bool) (X : Row q) :
    eraseLast (Twin.liftEdge t X) = X := by
  ext i
  simp [eraseLast]
@[simp] theorem roles_upper (i : Fin k) (X : Row q) :
    roles c e G L i (Twin.liftEdge false X) ↔ rowAt c e i X ∈ G := by
  simp only [roles,eraseLast_lift,ite_eq_right (by simp [Twin.liftEdge] :
    Fin.last q ∉ Twin.liftEdge false X)]
@[simp] theorem roles_lower (i : Fin k) (X : Row q) :
    roles c e G L i (Twin.liftEdge true X) ↔ rowAt c e i X ∈ L := by
  simp only [roles,eraseLast_lift,ite_eq_left (by simp [Twin.liftEdge] :
    Fin.last q ∈ Twin.liftEdge true X)]
theorem Separate.fresh (s : Separate c e) (i : Fin k) (X : Row q) : c i ∉ X.map e := by
  intro h
  obtain ⟨j,_,hj⟩ := mem_map.mp h
  exact s i j hj.symm
theorem rowAt_sub (i : Fin k) (X : Row q) : rowAt c e i X ⊆ territory c e :=
  insert_subset (mem_union_left _ (mem_map.mpr ⟨i,mem_univ _,rfl⟩))
    ((map_subset_map.mpr (subset_univ _)).trans subset_union_right)
theorem Separate.inserts (s : Separate c e) (ins : Twin.Completes G L) :
    Selector.Inserts (roles c e G L) := by
  intro i Y hy last a off
  induction a using Fin.lastCases with
  | last => exact (off last).elim
  | cast j =>
    have new : Fin.last q ∉ insert j.castSucc (Y.erase (Fin.last q)) := by
      simp [(Fin.castSucc_lt_last j).ne.symm]
    have strip : eraseLast (insert j.castSucc (Y.erase (Fin.last q))) = insert j (eraseLast Y) := by
      ext l
      simp [eraseLast]
    rw [roles,ite_eq_left last] at hy
    rw [roles,ite_eq_right new,strip,rowAt,map_insert,insert_comm]
    apply ins _ hy
    simp [rowAt,(s i j).symm,eraseLast,off]
theorem Separate.pair (s : Separate c e) {X : Fin k → Row (q+1)}
    (dis : Pairwise fun i j => Disjoint (X i) (X j)) :
    Pairwise fun i j => Disjoint (rowAt c e i (eraseLast (X i)))
      (rowAt c e j (eraseLast (X j))) := by
  intro i j ne
  refine disjoint_insert_left.mpr ⟨by simp [rowAt,c.injective.ne ne,s.fresh],
    disjoint_insert_right.mpr ⟨s.fresh _ _,?_⟩⟩
  apply disjoint_left.mpr
  intro a hi hj
  obtain ⟨b,hb,rfl⟩ := mem_map.mp hi
  obtain ⟨v,hv,eq⟩ := mem_map.mp hj
  obtain rfl := e.injective eq
  exact disjoint_left.mp (dis ne) (mem_filter.mp hb).2 (mem_filter.mp hv).2
theorem last_in (pop : q+1 = k*(d+1)) (X : Fin k → Row (q+1))
    (num : ∀ i, (X i).card = d+1) (dis : Pairwise fun i j => Disjoint (X i) (X j)) :
    ∃ i, Fin.last q ∈ X i := by
  have full : univ.biUnion X = univ := by
    refine eq_of_subset_of_card_le (subset_univ _) ?_
    rw [card_biUnion (fun _ _ _ _ ne => dis ne),sum_const_nat (fun i _ => num i),
      card_univ,card_univ,Fintype.card_fin,Fintype.card_fin,pop]
  have z : Fin.last q ∈ univ.biUnion X := full.symm ▸ mem_univ _
  simpa using mem_biUnion.mp z
theorem Separate.cross (s : Separate c e) (safe : Safe c e G L) (pop : q+1 = k*(d+1)) :
    Selector.CrossDependent d (roles c e G L) := by
  intro X hx dis
  obtain ⟨j,hj⟩ := last_in pop X (fun i => (hx i).1) dis
  let Y := fun i => rowAt c e i (eraseLast (X i))
  have ok : Y j ∈ L := by simpa [roles,hj,Y] using (hx j).2
  have pair : Pairwise fun a b => Disjoint (Y a) (Y b) := s.pair dis
  have inj : Function.Injective Y := by
    intro a b h
    by_contra ne
    have mem : c a ∈ Y a := mem_insert_self _ _
    exact disjoint_left.mp (pair ne) mem (h ▸ mem)
  apply safe _ ok (rowAt_sub _ _)
  refine ⟨(univ.erase j).image Y,?_,?_,?_⟩
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    have ne := (mem_erase.mp hi).1
    have off : Fin.last q ∉ X i := fun hit => disjoint_left.mp (dis ne) hit hj
    exact mem_filter.mpr ⟨by simpa [roles,off,Y] using (hx i).2,pair ne,rowAt_sub _ _⟩
  · rw [card_image_of_injective _ inj,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  intro a ha b hb ne
  obtain ⟨u,_,rfl⟩ := mem_image.mp ha
  obtain ⟨v,_,rfl⟩ := mem_image.mp hb
  exact pair fun h => ne (congrArg Y h)
def accepts (M : Row n) (G : Family n) (X : Row n) :=
  M.filter (fun i => insert i X ∈ G)
def response (q k j a : ℕ) : ℝ :=
  if a = k then 0 else ((q-j).choose a:ℝ) / q.choose a
def exclude (q : ℕ) (M : Row n) (G : Family n) (X : Row n) :=
  response q M.card X.card (accepts M G X).card
theorem avg_price (hk : 2 ≤ k) (ht : 2 ≤ d+1) (pop : q = k*(d+1)-1)
    {A : Selector.Roles q k} (a : Selector.AverageBound q k d A) :
    lowWeight k (d+1) ≤ Score k (d+1)
      (mean (d+1) (fun X => (Selector.miss A false X : ℝ)))
      (mean d (fun X => (Selector.miss A true X : ℝ))) := by
  have pos := add_pos_of_nonneg_of_pos (target_nonneg k (d+1)) (failure_pos hk ht)
  have size := (ChordCut.room hk ht pop).trans (Nat.sub_le _ _)
  have u : (0:ℝ) < q.choose (d+1) := by exact_mod_cast Nat.choose_pos size
  have v : (0:ℝ) < q.choose d := by exact_mod_cast Nat.choose_pos (show d ≤ q by omega)
  unfold Selector.AverageBound at a
  have b := (Rat.cast_le (K := ℝ)).mpr a
  push_cast at b
  rw [Score,mean_sum,mean_sum,up_eq hk ht,lowWeight]
  apply (mul_le_mul_iff_right₀ pos).mp
  rw [mul_add, ← mul_assoc, ← mul_assoc _ (_ / (target _ _ + Slice.failure _ _)),
    mul_div_cancel₀ _ pos.ne',mul_div_cancel₀ _ pos.ne']
  unfold target Slice.failure
  rw [← pop,Nat.add_sub_cancel]
  field_simp
  linarith only [b]
theorem good_map (im : univ.map c = M) (b : Bool) (X : Row q) :
    (Selector.good (roles c e G L) b X).map c =
      accepts M (if b then L else G) (X.map e) := by
  classical
  rw [← im]
  ext i
  simp only [Selector.good,accepts,mem_filter,mem_map,mem_univ,true_and]
  constructor
  · rintro ⟨j,h,rfl⟩
    refine ⟨⟨j,rfl⟩,?_⟩
    cases b <;> simpa [rowAt] using h
  rintro ⟨⟨j,rfl⟩,h⟩
  refine ⟨j,?_,rfl⟩
  cases b <;> simpa [rowAt] using h
theorem mean_miss (im : univ.map c = M) (em : univ.map e = T)
    (G L : Family n) (b : Bool) (s : ℕ) :
    mean s (fun X => (Selector.miss (roles c e G L) b X : ℝ)) =
      avg (layer s T) (exclude q M (if b then L else G)) := by
  have size : M.card = k := by rw [← im,card_map,card_univ,Fintype.card_fin]
  rw [← mean_pull em]
  refine avg_congr fun X _ => ?_
  dsimp only [pull,exclude,response,Selector.miss]
  rw [size,← good_map im,card_map,card_map]
  split <;> push_cast <;> rfl
theorem selector (hk : 2 ≤ k) (ht : 2 ≤ t) (pop : T.card = k*t-1)
    (sz : M.card = k) (sep : Disjoint M T)
    (ls : LSStatement k t) (ins : Twin.Completes G L)
    (safe : ∀ Y ∈ L, Y ⊆ M ∪ T →
      ¬ (G.filter fun X => Disjoint X Y ∧ X ⊆ M ∪ T).HasHypergraphMatching (k-1)) :
    lowWeight k t ≤ Score k t
      (avg (layer t T) (exclude T.card M G)) (avg (layer (t-1) T) (exclude T.card M L)) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t ≠ 0 by omega)
  let c := (M.orderEmbOfFin sz).toEmbedding
  let e := (T.orderEmbOfFin rfl).toEmbedding
  have im : univ.map c = M := map_orderEmbOfFin_univ _ _
  have em : univ.map e = T := map_orderEmbOfFin_univ _ _
  have s : Separate c e := fun i j eq =>
    disjoint_left.mp sep (image_mem im i) (eq.symm ▸ image_mem em j)
  have h : Safe c e G L := by
    unfold Safe territory
    rw [im,em]
    exact safe
  have room : k ≤ T.card := by have := Nat.mul_le_mul_left k ht; omega
  have add : T.card+1 = k*(d+1) := by
    rw [pop]
    exact Nat.sub_add_cancel (by omega : 1 ≤ k*d.succ)
  have a := Selector.average (by omega : 1 ≤ k) pop room ls
    (s.cross h add) (s.inserts ins)
  have b := avg_price hk ht pop a
  rw [mean_miss im em,mean_miss im em] at b
  exact b
end Erdos1020.FixedLayer.Score
end
end

-- Erdos1020General.FixedLayerScoreLinks
section
open Finset EMC EMC.Spec Erdos1020.K5M2
noncomputable section
namespace Erdos1020.FixedLayer.Score
open Slice
variable {n q k j a t m r s : ℕ} {M T X : Row n} {G L : Family n} {H f : Row n → ℝ} {i : Fin n}
theorem secant {g : ℕ → ℝ} (slope : ∀ i j, i ≤ j → g (i+1)-g i ≤ g (j+1)-g j)
    (h : a ≤ m) : (m:ℝ)*(g a - g 0) ≤ a*(g m - g 0) := by
  induction m,h using Nat.le_induction with
  | base => exact le_rfl
  | succ b hb ih =>
    have u : g a - g 0 ≤ a*(g (b+1)-g b) := by
      have t := sum_le_sum (s := range a) fun i hi =>
        slope i b ((mem_range.mp hi).le.trans hb)
      rw [sum_range_sub,sum_const,card_range,nsmul_eq_mul] at t
      exact t
    rw [Nat.cast_add,Nat.cast_one]
    linarith only [ih,u]
theorem pascal (h : a ≤ m) (room : m ≤ q) (j : ℕ) :
    (m:ℝ)*((q-a).choose j:ℝ) ≤
      (m-a:ℝ)*q.choose j + (a:ℝ)*(q-m).choose j := by
  let g := fun i : ℕ => ((q-m+i).choose j:ℝ)
  have slope : ∀ i l, i ≤ l → g (i+1)-g i ≤ g (l+1)-g l := by
    intro i l il
    unfold g
    cases j with
    | zero => simp
    | succ j =>
      rw [← Nat.add_assoc,← Nat.add_assoc,Nat.choose_succ_succ,Nat.choose_succ_succ
        (q-m+l) j,Nat.cast_add,Nat.cast_add,add_sub_cancel_right,add_sub_cancel_right]
      exact_mod_cast Nat.choose_le_choose j (Nat.add_le_add_left il _)
  have t := secant slope (Nat.sub_le m a)
  unfold g at t
  rw [Nat.sub_add_cancel room,Nat.add_zero,show q-m+(m-a)=q-a by omega,
    Nat.cast_sub h] at t
  linarith only [t]
def endpoint (q j m : ℕ) := ((q-m).choose j:ℝ)/q.choose j
theorem response_eq (ha : a < k) (room : a+j ≤ q) :
    response q k j a = endpoint q j a := by
  rw [response,ite_eq_right ha.ne,endpoint,← inv_inj,inv_div,inv_div]
  exact (Weights.exchange room).symm
theorem response_bounds (a k j q : ℕ) :
    0 ≤ response q k j a ∧ response q k j a ≤ 1 := by
  rw [response]
  split
  · norm_num
  have t : ((q-j).choose a:ℝ) ≤ q.choose a := by
    exact_mod_cast Nat.choose_le_choose a (Nat.sub_le q j)
  exact ⟨by positivity,div_le_one_of_le₀ t (by positivity)⟩
theorem response_line (ha : a ≤ m) (room : m+j ≤ q) (lt : m < k) :
    (m:ℝ)*response q k j a ≤ m-a+(a:ℝ)*endpoint q j m := by
  have pos : (0:ℝ) < q.choose j := by exact_mod_cast Nat.choose_pos (show j ≤ q by omega)
  rw [response_eq (ha.trans_lt lt) (by omega),endpoint,endpoint]
  field_simp
  linarith only [pascal ha (by omega : m ≤ q) j]
theorem endpoint_lower (hk : 2 ≤ k) (ht : 2 ≤ j) :
    endpoint (k*j-1) (j-1) (k-1) = lowerFail k j := by rw [lower_eq hk ht,endpoint]
def failed (M : Row n) (f : Row n → ℝ) (X : Row n) :=
  avg M fun j => 1-f (insert j X)
theorem failed_range (h : ∀ X, 0 ≤ f X ∧ f X ≤ 1) (M X : Row n) :
    0 ≤ failed M f X ∧ failed M f X ≤ 1 :=
  avg_range fun _ _ => ⟨sub_nonneg.mpr (h _).2,sub_le_self _ (h _).1⟩
theorem single_mean (M T : Row n) (s : ℕ) (f : Row n → ℝ) :
    single s M f T = avg (layer (s-1) T) (failed M f) := by
  unfold single block
  rw [avg_swap]
  refine avg_congr fun X _ => ?_
  rw [layer,powersetCard_one,K5M2.avg_map]
  simp [failed]
theorem failed_ind (hm : 1 ≤ M.card) (G : Family n) (X : Row n) :
    failed M (ind G) X = 1-((accepts M G X).card:ℝ)/M.card := by
  rw [failed,avg_sub,avg_const (card_pos.mp hm)]
  simp only [avg,ind,← sum_filter,sum_const,nsmul_eq_mul,mul_one,accepts]
theorem discount (hm : 1 ≤ M.card) (room : M.card+X.card ≤ q) (hi : i ∉ M)
    (all : insert i X ∈ G → ∀ j ∈ M, insert j X ∈ G) :
    exclude q (insert i M) G X + endpoint q X.card M.card * ind G (insert i X) ≤
      endpoint q X.card M.card + (1-endpoint q X.card M.card)*failed M (ind G) X := by
  rw [exclude,card_insert_of_notMem hi]
  by_cases hit : insert i X ∈ G
  · have eq : accepts (insert i M) G X = insert i M := by
      exact filter_true_of_mem fun j hj => by
        rcases mem_insert.mp hj with rfl | inM
        · exact hit
        exact all hit j inM
    have e : accepts M G X = M := filter_true_of_mem (all hit)
    have pos : 0 < (M.card:ℝ) := by exact_mod_cast (show 0 < M.card by omega)
    rw [eq,card_insert_of_notMem hi,response,ite_eq_left rfl,failed_ind hm,e,div_self pos.ne']
    simp [ind,hit]
  have eq : accepts (insert i M) G X = accepts M G X := by simp [accepts,filter_insert,hit]
  have le : (accepts M G X).card ≤ M.card := card_filter_le _ _
  have g := response_line le room (Nat.lt_succ_self _)
  have pos : 0 < (M.card:ℝ) := by exact_mod_cast (show 0 < M.card by omega)
  rw [eq,failed_ind hm,ind,ite_eq_right hit]
  field_simp
  linarith only [g]
theorem mean_discount (hm : 1 ≤ M.card) (room : M.card+(s-1) ≤ (T.erase i).card)
    (ord : Earlier M T) (hi : i ∈ T) (dec : Decreasing (ind G)) :
    let b := endpoint (T.erase i).card (s-1) M.card
    avg (layer (s-1) (T.erase i)) (exclude (T.erase i).card (insert i M) G) +
      b*link s (ind G) T i ≤ b + (1-b)*single s M (ind G) (T.erase i) := by
  have ne := powersetCard_nonempty.mpr (show s-1 ≤ (T.erase i).card by omega)
  have off : i ∉ M := disjoint_right.mp ord.disjoint hi
  dsimp only
  rw [single_mean,link,← avg_mul_left,← avg_mul_left,← avg_add]
  refine le_trans (b := avg (layer (s-1) (T.erase i)) (fun X =>
    endpoint (T.erase i).card (s-1) M.card +
      (1-endpoint (T.erase i).card (s-1) M.card)*failed M (ind G) X)) ?_
    (by rw [avg_add,avg_const ne])
  refine avg_mono fun X hx => ?_
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hx
  have ok : insert i X ∈ G → ∀ j ∈ M, insert j X ∈ G := by
    intro hit j hj
    have ji := ord j hj i hi
    have x : i ∉ X := fun a => notMem_erase i T (sub a)
    have z : j ∉ X := fun a => disjoint_left.mp ord.disjoint hj (mem_of_mem_erase (sub a))
    by_contra miss
    have e := dec.compare ji z x
    norm_num [ind,hit,miss] at e
  simpa only [sz] using discount hm (by omega : M.card+X.card ≤ (T.erase i).card) off ok
def penalty (k t : ℕ) := (1-Slice.failure k t)/Slice.failure k t
def SelectedLinks (m r : ℕ) (M T : Row n) (G : Family n) (H : Row n → ℝ) :=
  ∀ i ∈ T, (1-lowerFail (m+1) (r-1))*link r (ind G) T i +
    lowerFail (m+1) (r-1)*link (r-1) H T i ≤
    (1-lowerFail (m+1) (r-1))*(penalty (m+1) (r-1)*single r M (ind G) (T.erase i) +
      single (r-1) M H (T.erase i))
theorem reweight {a b u v w : ℝ} (lt : b < 1) (le : a ≤ b) (p : 0 ≤ v)
    (h : (1-b)*u+b*v ≤ (1-b)*w) : (1-a)*u+a*v ≤ (1-a)*w := by
  apply le_of_mul_le_mul_left _ (sub_pos.mpr lt)
  linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr (le.trans lt.le)),
    mul_le_mul_of_nonneg_right le p]
theorem completes_support (sub : L ⊆ Twin.eligible k r G) : Twin.Completes G L := by
  classical
  exact fun _ h => (mem_filter.mp (sub h)).2.1
theorem dec_support (h : Decreasing H) : Decreasing (ind (Positives H)) := by
  apply decreasing_ind
  intro i j ij X hx hj hi
  exact mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp hx).2 (h X _ _ ij hj hi)⟩
theorem unprice (hk : 2 ≤ k) (ht : 2 ≤ t) {u v : ℝ} (h : lowWeight k t ≤ Score k t u v) :
    1 ≤ price k t * u + v := by
  apply le_of_mul_le_mul_left _ (low_pos hk ht)
  rw [mul_one,mul_add,← mul_assoc,price,mul_div_cancel₀ _ (low_pos hk ht).ne']
  exact h
theorem penalty_eq (hk : 2 ≤ k) (ht : 2 ≤ t) :
    (1-lowerFail k t)*penalty k t = price k t*(1-Slice.failure k t) := by
  rw [← price_eq hk ht,penalty,mul_assoc,mul_div_cancel₀ _ (failure_pos hk ht).ne']
theorem selector_price (hk : 2 ≤ k) (ht : 2 ≤ t) {u v x y a b : ℝ}
    (h : lowWeight k t ≤ Score k t u v)
    (hu : u + Slice.failure k t*x ≤ Slice.failure k t+(1-Slice.failure k t)*a)
    (hv : v + lowerFail k t*y ≤ lowerFail k t+(1-lowerFail k t)*b) :
    (1-lowerFail k t)*x + lowerFail k t*y ≤
      (1-lowerFail k t)*(penalty k t*a + b) := by
  rw [mul_add (1-lowerFail k t),← mul_assoc,penalty_eq hk ht]
  linarith only [unprice hk ht h,hv,mul_le_mul_of_nonneg_left hu (price_pos hk ht).le,
    price_eq hk ht,congrArg (· * x) (price_eq hk ht)]
theorem Frame.select_at (p : Frame m r M T) (o : Pair (m+1) r G H)
    (ls : LSStatement (m+1) (r-1)) (hi : i ∈ T) :
    lowWeight (m+1) (r-1) ≤ Score (m+1) (r-1)
      (avg (layer (r-1) (T.erase i)) (exclude (T.erase i).card (insert i M) G))
      (avg (layer (r-1-1) (T.erase i)) (exclude (T.erase i).card (insert i M) (Positives H))) := by
  have t := p.hr
  have k := p.hm
  have sep := p.order.disjoint
  refine selector (by omega) (by omega) (by rw [card_erase_of_mem hi,p.pop])
    (by rw [card_insert_of_notMem (disjoint_right.mp sep hi),p.size])
    (disjoint_insert_left.mpr ⟨notMem_erase i T,sep.mono_right (erase_subset _ _)⟩)
    ls (completes_support o.pos_sub) ?_
  classical
  rintro Y hy _ ⟨A,sub,sz,dis⟩
  apply (mem_filter.mp (o.pos_sub hy)).2.2
  refine ⟨A,fun X hx => ?_,sz,dis⟩
  have z := mem_filter.mp (sub hx)
  exact mem_filter.mpr ⟨z.1,z.2.1⟩
theorem Frame.selected (p : Frame m r M T) (o : Pair (m+1) r G H)
    (ls : LSStatement (m+1) (r-1)) : SelectedLinks m r M T G H := by
  intro i hi
  have a := p.hm
  have h := p.hr
  have k : 2 ≤ m+1 := by omega
  have t : 2 ≤ r-1 := by omega
  have sz : (T.erase i).card = (m+1)*(r-1)-1 := by rw [card_erase_of_mem hi,p.pop]
  have z : M.card+(r-1) ≤ (T.erase i).card := by
    rw [sz,p.size,Nat.succ_mul]
    have := Nat.mul_le_mul_left m t
    omega
  have hm : 1 ≤ M.card := by rw [p.size]; omega
  have u := mean_discount hm z p.order hi (decreasing_ind o.shifted)
  have v := mean_discount hm (by omega : M.card+(r-1-1) ≤ (T.erase i).card)
    p.order hi (dec_support o.dec)
  have e0 : endpoint (T.erase i).card (r-1) M.card = Slice.failure (m+1) (r-1) := by
    rw [sz,p.size,Slice.failure,Nat.add_sub_cancel,endpoint]
  have e1 : endpoint (T.erase i).card (r-1-1) M.card = lowerFail (m+1) (r-1) := by
    rw [sz,p.size,← endpoint_lower k t,Nat.add_sub_cancel]
  dsimp only at u v
  rw [e0] at u
  rw [e1] at v
  have g : link (r-1) H T i ≤ link (r-1) (ind (Positives H)) T i :=
    avg_mono fun Y _ => o.dom _
  have f : single (r-1) M (ind (Positives H)) (T.erase i) ≤ single (r-1) M H (T.erase i) :=
    avg_mono fun J _ => avg_mono fun Y _ => sub_le_sub_left (o.dom _) 1
  apply selector_price k t (p.select_at o ls hi) u
  exact le_trans (add_le_add_right (mul_le_mul_of_nonneg_left g (lower_pos k t).le) _)
    (v.trans (add_le_add_right (mul_le_mul_of_nonneg_left f
      (sub_nonneg.mpr (lower_lt k t).le)) _))
end Erdos1020.FixedLayer.Score
end
end

-- Erdos1020General.FixedLayerScoreOrder
section
open Finset EMC EMC.Spec Erdos1020.K5M2
noncomputable section
namespace Erdos1020.FixedLayer.Score
open Slice
variable {n r t : ℕ} {S T : Row n} {f g : Row n → ℝ} {a : Fin n}
def Left (S : Row n) (f : Row n → ℝ) :=
  ∀ i ∈ S, ∀ j ∈ S, i < j → ∀ Z ⊆ S, i ∉ Z → j ∉ Z →
    f (insert j Z) ≤ f (insert i Z)
def Positive (S : Row n) (r : ℕ) :=
  ∀ f g : Row n → ℝ, Left S f → Left S g →
    avg (layer r S) f * avg (layer r S) g ≤
      avg (layer r S) (fun Z => f Z * g Z)
theorem Left.restrict (h : Left S f) (ht : T ⊆ S) : Left T f :=
  fun i hi j hj lt Z hz => h i (ht hi) j (ht hj) lt Z (hz.trans ht)
theorem Left.insertFirst (h : Left S f) (ht : T ⊆ S) (ha : a ∈ S) (off : a ∉ T) :
    Left T (fun Z => f (insert a Z)) := by
  intro i hi j hj lt Z hz ui uj
  have ia : i ≠ a := by rintro rfl; exact off hi
  have ja : j ≠ a := by rintro rfl; exact off hj
  dsimp only
  rw [insert_comm a,insert_comm a]
  exact h i (ht hi) j (ht hj) lt _ (insert_subset ha (hz.trans ht))
    (by simp [ia,ui]) (by simp [ja,uj])
theorem Left.sites (h : Left (insert a T) f) (early : ∀ j ∈ T, a < j)
    (hr : 1 ≤ r) (ht : r ≤ T.card) :
    avg (layer r T) f ≤ avg (layer (r-1) T) (fun Z => f (insert a Z)) := by
  rw [← avg_inc_marginal ht (Nat.sub_le r 1)]
  refine avg_mono fun W hw => ?_
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hw
  have ne : (layer (r-1) W).Nonempty := powersetCard_nonempty.mpr (by omega)
  rw [← avg_const ne (f W)]
  refine avg_mono fun Z hz => ?_
  obtain ⟨zw,zc⟩ := mem_powersetCard.mp hz
  obtain ⟨j,hj,jn,e⟩ := one_more zw (by omega)
  have no : a ∉ Z := fun z => lt_irrefl a (early a (sub (zw z)))
  rw [← e]
  exact h a (mem_insert_self _ _) j (mem_insert_of_mem (sub hj)) (early j (sub hj)) Z
    ((zw.trans sub).trans (subset_insert _ _)) no jn
theorem mix {p u v x y a b : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (hx : x ≤ u) (hy : y ≤ v)
    (ha : u*v ≤ a) (hb : x*y ≤ b) :
    (p*u+(1-p)*x)*(p*v+(1-p)*y) ≤ p*a+(1-p)*b := by
  linarith only [mul_le_mul_of_nonneg_left ha p0,
    mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr p1),
    mul_nonneg (mul_nonneg p0 (sub_nonneg.mpr p1))
      (mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy))]
theorem combine (off : a ∉ T) (early : ∀ j ∈ T, a < j) (hr : 1 ≤ r) (ht : r ≤ T.card)
    (small : Positive T (r-1)) (large : Positive T r) :
    Positive (insert a T) r := by
  intro f g hf hg
  rw [avg_insert T a off r hr,avg_insert T a off r hr,avg_insert T a off r hr]
  have lt : (r:ℝ) ≤ T.card+1 := by exact_mod_cast (show r ≤ T.card + 1 by omega)
  have sub := subset_insert a T
  have ha := mem_insert_self a T
  exact mix (by positivity) ((div_le_one (by positivity)).mpr lt)
    (hf.sites early hr ht) (hg.sites early hr ht)
    (small _ _ (hf.insertFirst sub ha off) (hg.insertFirst sub ha off))
    (large _ _ (hf.restrict sub) (hg.restrict sub))
theorem positive (S : Row n) (r : ℕ) (hr : r ≤ S.card) : Positive S r := by
  induction S using Finset.strongInductionOn generalizing r with
  | _ S ih =>
    by_cases h : r = 0
    · subst r
      intro f g _ _
      simp [avg,layer]
    by_cases top : r = S.card
    · subst r
      intro f g _ _
      simp [avg,layer]
    have ne : S.Nonempty := card_pos.mp (by omega)
    let i := S.min' ne
    have mem : i ∈ S := S.min'_mem ne
    have early (j) (hj : j ∈ S.erase i) : i < j :=
      lt_of_le_of_ne (S.min'_le j (mem_of_mem_erase hj)) (ne_of_mem_erase hj).symm
    have e := card_erase_of_mem mem
    have ss := erase_ssubset mem
    have a := combine (notMem_erase i S) early (show 1 ≤ r by omega) (by omega)
      (ih _ ss _ (by omega)) (ih _ ss _ (by omega))
    rwa [insert_erase mem] at a
end Erdos1020.FixedLayer.Score
end
end

-- Erdos1020General.FixedLayerScoreFourth
section
open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.FixedLayer.Score
open Slice
variable {n r : ℕ} {f g : Row n → ℝ} {C ν κ : ℝ}
theorem gram_eq (hr : 1 ≤ r) (hn : r < n) (f g : Row n → ℝ) :
    linearGram r f g = ip r (linPart r f) g := by
  have room : r < Fintype.card (Fin n) := by simpa
  have v := ((van_rest hr room g).lin_mul (coeff r f)).mean (by decide)
  have e := avg_lin room.le (sum_coeff r f)
  simp only [rest,sub_mul,avg_sub,avg_mul_left,linPart,e,mul_zero,sub_zero] at v
  rw [linearGram,ip,ip,comm _ _ g,comm _ (linPart r f) (linPart r g)]
  exact (sub_eq_zero.mp v).symm
theorem gram_variance (hr : 1 ≤ r) (hn : r < n) (f : Row n → ℝ) :
    linearGram r f f = variance r (coeff r f) := by
  simp only [linearGram,ip,dot,linPart,variance_eq hr hn (sum_coeff r f),mean,sq]
theorem ip_cauchy (r : ℕ) (f g : Row n → ℝ) :
    (ip r f g)^2 ≤ ip r f f * ip r g g := by
  have p := nonneg (space r (Fin n)) f
  rcases p.eq_or_lt with e | e
  · unfold ip
    rw [dot_zero _ f g e.symm,← e]
    norm_num
  let a := ip r f f
  let b := ip r f g
  let h := fun X => a*g X-b*f X
  have q : 0 ≤ ip r h h := nonneg _ _
  have t : ip r h h = a^2 * ip r g g - 2*a*b*ip r f g + b^2 * ip r f f := by
    simp only [ip,dot,← avg_mul_left,← avg_add,← avg_sub]
    refine avg_congr fun X _ => ?_
    unfold h
    ring
  apply le_of_mul_le_mul_left _ (show 0 < ip r f f from e)
  unfold a b at t
  linarith only [t,q]
def swell (n r : ℕ) := ((n:ℝ)-1)/(n-r)
theorem swell_pos (hr : 1 ≤ r) (hn : r < n) : 0 < swell n r := by
  have a : (r:ℝ) < n := by exact_mod_cast hn
  have b : (1:ℝ) ≤ r := by exact_mod_cast hr
  exact div_pos (by linarith) (by linarith)
theorem coeff_eq (hr : 1 ≤ r) (hn : r < n) (f : Row n → ℝ) (i : Fin n) :
    coeff r f i = swell n r * (siteMean r f i - mean r f) := by
  have a : (r:ℝ) < n := by exact_mod_cast hn
  have b : (1:ℝ) ≤ r := by exact_mod_cast hr
  have h : 0 < (n:ℝ)-1 := by linarith
  have h' : 0 < (n:ℝ)-r := by linarith
  have z : 0 < (n:ℝ) := by linarith
  have e := site_eq hr hn f i
  rw [siteMean,e,swell]
  unfold kap
  field_simp
  ring
structure Fourth (n r : ℕ) (ν κ : ℝ) : Prop where
  nonneg : 0 ≤ κ
  pairs : 3*(inclusionProb n r 2-2*inclusionProb n r 3+inclusionProb n r 4) ≤
    (1+ν)*kap n r^2
  single : inclusionProb n r 1-7*inclusionProb n r 2+12*inclusionProb n r 3-
    6*inclusionProb n r 4 ≤ κ*kap n r
theorem Fourth.square (c : Fourth n r ν κ) (hr : 1 ≤ r) (hn : r < n)
    (cap : ∀ i, |coeff r f i| ≤ C) :
    let v := linearGram r f f
    let u := fun X => linPart r f X ^ 2 - v
    ip r u u ≤ ν*v^2 + κ*C^2*v := by
  have room : r ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  let l := coeff r f
  let v := linearGram r f f
  let L := linPart r f
  let S := ∑ i, l i^2
  have fourth := lin_fourth room (sum_coeff r f)
  rw [Fintype.card_fin] at fourth
  dsimp only at fourth
  have ve : v = kap n r*S := gram_variance hr hn f
  have kp := kap_pos_nat hr hn
  have s0 : 0 ≤ S := by positivity
  have four : ∑ i, l i^4 ≤ C^2*S := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    have a := pow_le_pow_left₀ (abs_nonneg _) (cap i) 2
    rw [sq_abs] at a
    linarith only [mul_le_mul_of_nonneg_right a (sq_nonneg (l i))]
  have b : mean r (fun X => L X^4) ≤ (1+ν)*v^2+κ*C^2*v := by
    have a1 := mul_le_mul_of_nonneg_right c.pairs (sq_nonneg S)
    have a2 := mul_le_mul_of_nonneg_right c.single (by positivity : 0 ≤ ∑ i, l i^4)
    have a3 := mul_le_mul_of_nonneg_left four (mul_nonneg c.nonneg kp.le)
    change avg (layer r univ) (fun X => lin l X^4) ≤ _
    rw [fourth,ve]
    linarith only [a1,a2,a3]
  have id : ip r (fun X => L X ^ 2 - v) (fun X => L X ^ 2 - v) =
      mean r (fun X => L X ^ 4) - 2*v*ip r L L + v^2 := by
    have ne : (space r (Fin n)).Nonempty :=
      powersetCard_nonempty.mpr (by rw [card_univ,Fintype.card_fin]; omega)
    simp only [ip,dot,mean]
    rw [← avg_mul_left,← avg_sub,← avg_const ne (v^2),← avg_add]
    refine avg_congr fun X _ => ?_
    ring
  change ip r (fun X => L X ^ 2 - v) (fun X => L X ^ 2 - v) ≤ ν*v^2+κ*C^2*v
  rw [id,show ip r L L = v from rfl]
  linarith only [b]
end Erdos1020.FixedLayer.Score
end
end

-- Erdos1020General.FixedLayerScoreLower
section
open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.FixedLayer.Score
open Slice
variable {n r : ℕ} {W Z : Row n → ℝ} {a c j M C g : ℝ}
structure Local (r : ℕ) (W Z : Row n → ℝ) (a c j M C g : ℝ) : Prop where
  range : Probability r W
  marked : ∀ X ∈ space r (Fin n), 0 ≤ Z X ∧ Z X ≤ M
  loss : mean r Z ≤ j*mean r W
  order : ip r W Z ≤ mean r W*mean r Z
  link : ∀ i, |coeff r W i| ≤ C*mean r W
  pos : 0 < mean r W
  test : ∀ X ∈ space r (Fin n), 0 < W X → a+c*K r univ W X ≤ K r univ Z X
  keep : 0 ≤ c
  price : 0 < j
  gap : j-c = a*g
def margin (c : ℝ) (W Z : Row n → ℝ) (X : Row n) := c*W X-Z X
theorem ip_margin (r : ℕ) (f : Row n → ℝ) :
    ip r f (margin c W Z) = c*ip r f W-ip r f Z := by
  unfold ip dot margin
  rw [← avg_mul_left,← avg_sub]
  exact avg_congr fun X _ => by ring
theorem mean_margin (r : ℕ) : mean r (margin c W Z) = c*mean r W-mean r Z := by
  unfold mean margin
  rw [avg_sub,avg_mul_left]
theorem Local.disjoint (h : Local r W Z a c j M C g) (hr : 2 ≤ r) (hn : r < n) :
    a*mean r W*(1-g*mean r W) ≤ rate n r*ip r (D r W) (margin c W Z) := by
  have t : a * mean r W + c*ip r (K r univ W) W ≤ ip r (K r univ Z) W := by
    simp only [mean,ip,dot,← avg_mul_left,← avg_add]
    refine avg_mono fun X hx => ?_
    rcases (h.range X hx).1.eq_or_lt with hz | hp
    · simp [← hz]
    linarith only [mul_le_mul_of_nonneg_right (h.test X hx hp) hp.le]
  have sw : ip r (K r univ Z) W = ip r (K r univ W) Z := dotK univ r r Z W
  rw [sw] at t
  have u := D_pair hr hn W W
  have v := D_pair hr hn W Z
  rw [ip_margin]
  linarith only [t,congrArg (c * ·) u,v,mul_le_mul_of_nonneg_right h.loss h.pos.le,
    congrArg (· * (mean r W)^2) h.gap]
theorem two_lists {x y A L P Q N : ℝ} (hA : 0 ≤ A) (hL : 0 ≤ L) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hy : 0 ≤ y) (hx : x^2 ≤ P*Q) (hN : N^2 ≤ A*L) (top : (P+A)*(Q+L) ≤ y^2) : x+N ≤ y := by
  refine le_of_sq_le_sq ?_ hy
  have p : (x*N)^2 ≤ ((P*L+A*Q)/2)^2 := by
    rw [mul_pow]
    refine (mul_le_mul hx hN (sq_nonneg _) (mul_nonneg hP hQ)).trans ?_
    linarith only [sq_nonneg (P*L-A*Q)]
  have s := le_of_sq_le_sq p (by positivity)
  linarith only [s,hx,hN,top]
theorem slope {c V V₁ e K q S : ℝ} (hV : 0 ≤ V) (le : V ≤ V₁) (hS : 0 ≤ S)
    (he : 0 ≤ e) (hK : 0 ≤ K) (hq : q^2 = V*(c^2*(V+e)+K))
    (top : V₁*(c^2*(V₁+e)+K) ≤ S^2) : q+c*(V₁-V) ≤ S := by
  refine le_of_sq_le_sq ?_ hS
  have b : 2*(c*q) ≤ c^2*V+(c^2*(V+e)+K) := by
    have t : (2*(c*q))^2 ≤ (c^2*V+(c^2*(V+e)+K))^2 := by
      have : (2*(c*q))^2 = 4*c^2*(V*(c^2*(V+e)+K)) := by rw [← hq]; ring
      rw [this]
      linarith only [sq_nonneg (c^2*V-(c^2*(V+e)+K))]
    exact le_of_sq_le_sq t (by positivity)
  linarith only [mul_le_mul_of_nonneg_right b (sub_nonneg.mpr le),hq,top]
theorem centre_band {b₂ b₃ R X Y : ℝ} (p : Band b₂ b₃ R X Y) :
    Y+(b₂-b₃)*X+((b₂-b₃)/2)^2*R ≤ ((b₂+b₃)/2)^2*R := by
  linarith only [p.2.2]
theorem Local.lower (h : Local r W Z a c j M C g) (hr : 3 ≤ r) (hn : 2*r ≤ n) {S : ℝ}
    (hS : 0 ≤ S) (top : c^2+M*j ≤ S^2) :
    let b₂ := lo r (n-r)
    let b₃ := hi r (n-r)
    let w := mean r W
    let N := c*linearGram r W W-linearGram r W Z
    a*w*(1-g*w)/rate n r+(b₂-b₃)/2*c*(w*(1-w))-(b₂+b₃)/2*(w*S) ≤ (1-b₃)*N := by
  dsimp only
  have r1 : 1 ≤ r := by omega
  have lt : r < n := by omega
  have room : 2*r ≤ Fintype.card (Fin n) := by simpa
  have room' : r < Fintype.card (Fin n) := by simpa
  set b₂ := lo r (n-r)
  set b₃ := hi r (n-r)
  set w := mean r W
  set A := linearGram r W W
  set P := margin c W Z
  set V := cov r W W
  have w0 : 0 < w := h.pos
  have b0 : 0 ≤ b₃ := hi_nonneg _ _
  have b1 : b₃ ≤ b₂ := hi_le_lo hr (by omega)
  have lin (f g : Row n → ℝ) := gram_eq r1 lt f g
  have np : linearGram r W P = c*A-linearGram r W Z := by
    rw [lin,ip_margin,← lin,← lin]
  rw [← np]
  set N := linearGram r W P
  have m0 : 0 ≤ M := by
    obtain ⟨X,hx⟩ := powersetCard_nonempty.mpr (show r ≤ (univ : Row n).card by simpa using lt.le)
    exact (h.marked X hx).1.trans (h.marked X hx).2
  obtain ⟨a0,a1⟩ := linear_size r1 lt W
  obtain ⟨l0,l1⟩ := linear_size r1 lt P
  have band := centre_band (projected_fin hr hn W)
  have first := first_pair (by omega : 0 < r) room W P
  have second := second_pair (by omega : 0 < r) room W W
  have self := first_pair (by omega : 0 < r) room W W
  have rr (f g : Row n → ℝ) := rest_pair (by omega : 0 < r) room' f g
  let E := fun X => Drest r W X+(b₂-b₃)/2*rest r W X
  have ee : ip r E E ≤ ((b₂+b₃)/2)^2*(V-A) := by
    have e : ip r E E = ip r (Drest r W) (Drest r W)+
        (b₂-b₃)*ip r (Drest r W) (rest r W)+((b₂-b₃)/2)^2*ip r (rest r W) (rest r W) := by
      simp only [ip,dot,← avg_mul_left,← avg_add]
      exact avg_congr fun X _ => by dsimp only [E]; ring
    rw [e,second,self,rr]
    exact band
  have ep : ip r E (rest r P) = ip r (Drest r W) (rest r P)+
      (b₂-b₃)/2*ip r (rest r W) (rest r P) := by
    simp only [ip,dot,← avg_mul_left,← avg_add]
    exact avg_congr fun X _ => by dsimp only [E]; ring
  have cv : c*V ≤ cov r W P := by
    have e : cov r W P = c*V-(ip r W Z-w*mean r Z) := by
      simp only [V,cov]
      rw [ip_margin,mean_margin]
      ring
    linarith only [e,h.order]
  have zz : ip r Z Z ≤ M*(j*w) := by
    have t : ip r Z Z ≤ M*mean r Z := by
      rw [mean,← avg_mul_left]
      exact avg_mono fun X hx => mul_le_mul_of_nonneg_right (h.marked X hx).2 (h.marked X hx).1
    exact t.trans (mul_le_mul_of_nonneg_left h.loss m0)
  have wz : 0 ≤ ip r W Z :=
    div_nonneg (sum_nonneg fun X hx => mul_nonneg (h.range X hx).1 (h.marked X hx).1) (Nat.cast_nonneg _)
  have pp : cov r P P ≤ c^2*(V+w^2)+M*(j*w) := by
    have e : ip r P P = c^2*ip r W W-2*c*ip r W Z+ip r Z Z := by
      simp only [ip,dot,← avg_mul_left,← avg_add,← avg_sub]
      exact avg_congr fun X _ => by dsimp only [P,margin]; ring
    have f : ip r W W = V+w^2 := by simp only [V,cov]; ring
    have u : cov r P P ≤ ip r P P := by
      unfold cov
      linarith only [mul_self_nonneg (mean r P)]
    rw [e,f] at u
    linarith only [u,zz,mul_nonneg h.keep wz]
  have v0 : 0 ≤ V := a0.trans a1
  have v1 : V ≤ w*(1-w) := h.range.variance_bound
  have k0 : 0 ≤ M*(j*w) := mul_nonneg m0 (mul_nonneg h.price.le w0.le)
  set Q := √(V*(c^2*(V+w^2)+M*(j*w)))
  have q2 : Q^2 = V*(c^2*(V+w^2)+M*(j*w)) := Real.sq_sqrt (by positivity)
  have mono : Q+c*(w*(1-w)-V) ≤ w*S := by
    refine slope v0 v1 (mul_nonneg w0.le hS) (sq_nonneg w) k0 q2 ?_
    have t0 : 0 ≤ c^2+M*j := add_nonneg (sq_nonneg c) (mul_nonneg m0 h.price.le)
    have t1 := mul_le_mul_of_nonneg_left top (sq_nonneg w)
    linarith only [t1,mul_nonneg (mul_nonneg (sq_nonneg w) w0.le) t0]
  let x := √(V-A)*√(cov r P P-linearGram r P P)
  have rest0 : 0 ≤ V-A := sub_nonneg.mpr a1
  have rest1 : 0 ≤ cov r P P-linearGram r P P := sub_nonneg.mpr l1
  have x2 : x^2 = (V-A)*(cov r P P-linearGram r P P) := by
    rw [mul_pow,Real.sq_sqrt rest0,Real.sq_sqrt rest1]
  have lists : x+N ≤ Q := by
    refine two_lists a0 l0 rest0 rest1 (Real.sqrt_nonneg _) x2.le ?_ ?_
    · exact ip_cauchy r (linPart r W) (linPart r P)
    rw [sub_add_cancel,sub_add_cancel,q2]
    exact mul_le_mul_of_nonneg_left pp v0
  have cross : ip r E (rest r P) ≤ (b₂+b₃)/2*x := by
    refine le_of_sq_le_sq ?_ (mul_nonneg (by linarith only [b0,b1])
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
    refine (ip_cauchy r E (rest r P)).trans ?_
    rw [rr P P,mul_pow,x2,← mul_assoc]
    exact mul_le_mul_of_nonneg_right ee rest1
  rw [ep,first,rr W P] at cross
  have q := rate_pos (by omega : 2 ≤ r) lt
  have start : a*w*(1-g*w)/rate n r ≤ ip r (D r W) P :=
    (div_le_iff₀' q).mpr (h.disjoint (by omega) lt)
  have s0 : 0 ≤ (b₂-b₃)/2 := by linarith only [b1]
  have s1 : 0 ≤ (b₂+b₃)/2 := by linarith only [b0,b1]
  linarith only [start,cross,mul_le_mul_of_nonneg_left cv s0,mul_le_mul_of_nonneg_left lists s1,
    mul_le_mul_of_nonneg_left mono s1,
    mul_nonneg b0 (mul_nonneg h.keep (sub_nonneg.mpr v1))]
end Erdos1020.FixedLayer.Score
end
end

-- Erdos1020General.FixedLayerScoreUpper
section
open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.FixedLayer.Score
open Slice
variable {n r : ℕ} {W Z : Row n → ℝ} {a c j M C g z ν κ q : ℝ}
def split (z : ℝ) (W Z L : Row n → ℝ) (X : Row n) := if 0 < L X then W X else z*Z X
theorem split_point {w v l s t : ℝ} (w0 : 0 ≤ w) (w1 : w ≤ 1) (v0 : 0 ≤ v) (v1 : v ≤ M)
    (z0 : 0 ≤ z) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    let d := if 0 < l then w else z*v
    0 ≤ d ∧ d ≤ w+z*v ∧ d*d ≤ w+z^2*(M*v) ∧
      2*s*(l*w)-s^2*w-2*(z*t)*(l*v)-z*t^2*v ≤ d*l^2 := by
  have zv := mul_nonneg z0 v0
  have z2 := mul_nonneg (sq_nonneg z) (mul_nonneg (v0.trans v1) v0)
  dsimp only
  split_ifs with h
  · refine ⟨w0,le_add_of_nonneg_right zv,?_,?_⟩
    · linarith only [mul_le_mul_of_nonneg_left w1 w0,z2]
    linarith only [mul_nonneg w0 (sq_nonneg (l-s)),mul_nonneg (mul_nonneg ht h.le) zv,
      mul_nonneg zv (sq_nonneg t)]
  have hl := le_of_not_gt h
  refine ⟨zv,le_add_of_nonneg_left w0,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right v1 v0) (sq_nonneg z),w0]
  linarith only [mul_nonneg zv (sq_nonneg (l+t)),
    mul_nonpos_of_nonpos_of_nonneg hl (mul_nonneg hs w0),mul_nonneg (sq_nonneg s) w0]
theorem Local.upper (h : Local r W Z a c j M C g) (hr : 3 ≤ r) (hn : r < n)
    (f : Fourth n r ν κ) (z0 : 0 ≤ z) {B : ℝ} (hB : 0 ≤ B)
    (hZ : B = 0 ∨ B = -linearGram r W Z) :
    let w := mean r W
    let A := linearGram r W W
    ∃ p R : ℝ, 0 ≤ p ∧ p ≤ w*(1+z*j) ∧ 0 ≤ R ∧
      R^2 ≤ (w*(1+z^2*(M*j))-p^2)*(ν*A^2+κ*(C*w)^2*A) ∧
      A^2+z*B^2/j ≤ w*(p*A+R) := by
  dsimp only
  have r1 : 1 ≤ r := by omega
  set w := mean r W
  set A := linearGram r W W
  let L := linPart r W
  let Y := split z W Z L
  have w0 : 0 < w := h.pos
  have a0 : 0 ≤ A := (linear_size r1 hn W).1
  have point (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (X) (hx : X ∈ space r (Fin n)) :=
    split_point (l := L X) (h.range X hx).1 (h.range X hx).2 (h.marked X hx).1
      (h.marked X hx).2 z0 hs ht
  have m0 : 0 ≤ M := by
    obtain ⟨X,hx⟩ := powersetCard_nonempty.mpr (show r ≤ (univ : Row n).card by simpa using hn.le)
    exact (h.marked X hx).1.trans (h.marked X hx).2
  have p0 : 0 ≤ mean r Y :=
    div_nonneg (sum_nonneg fun X hx => (point 0 0 le_rfl le_rfl X hx).1) (Nat.cast_nonneg _)
  have p1 : mean r Y ≤ w*(1+z*j) := by
    have t : mean r Y ≤ mean r (fun X => W X+z*Z X) :=
      avg_mono fun X hx => (point 0 0 le_rfl le_rfl X hx).2.1
    unfold mean at t
    rw [avg_add,avg_mul_left] at t
    have := mul_le_mul_of_nonneg_left h.loss z0
    unfold mean at this
    simp only [w,mean] at *
    linarith only [t,this]
  have y2 : ip r Y Y ≤ w*(1+z^2*(M*j)) := by
    have t : ip r Y Y ≤ mean r (fun X => W X+z^2*(M*Z X)) :=
      avg_mono fun X hx => (point 0 0 le_rfl le_rfl X hx).2.2.1
    unfold mean at t
    rw [avg_add,avg_mul_left,avg_mul_left] at t
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h.loss m0) (sq_nonneg z)
    unfold mean at this
    simp only [w,mean] at *
    linarith only [t,this]
  have low : A^2+z*B^2/j ≤ w*ip r Y (fun X => L X^2) := by
    let s := A/w
    let t := B/(j*w)
    have jw : 0 < j*w := mul_pos h.price w0
    have hs : 0 ≤ s := div_nonneg a0 w0.le
    have ht : 0 ≤ t := div_nonneg hB jw.le
    have e : mean r (fun X => 2*s*(L X*W X)-s^2*W X-2*(z*t)*(L X*Z X)-z*t^2*Z X) ≤
        ip r Y (fun X => L X^2) := avg_mono fun X hx => (point s t hs ht X hx).2.2.2
    unfold mean at e
    rw [avg_sub,avg_sub,avg_sub,avg_mul_left,avg_mul_left,avg_mul_left,avg_mul_left] at e
    change 2*s*ip r L W-s^2*w-2*(z*t)*ip r L Z-z*t^2*mean r Z ≤ _ at e
    rw [← gram_eq r1 hn,← gram_eq r1 hn] at e
    have tb : t*B ≤ t*(-linearGram r W Z) := by
      rcases hZ with b | b
      · simp [t,b]
      rw [b]
    have s1 : s*w = A := div_mul_cancel₀ _ w0.ne'
    have t1 : t*(j*w) = B := div_mul_cancel₀ _ jw.ne'
    have k := mul_le_mul_of_nonneg_left h.loss (mul_nonneg z0 (sq_nonneg t))
    have t2 := mul_le_mul_of_nonneg_left tb z0
    have main : 2*s*A-s^2*w+2*z*(t*B)-z*t^2*(j*w) ≤ ip r Y (fun X => L X^2) := by
      linarith only [e,k,t2]
    have goal : w*(2*s*A-s^2*w+2*z*(t*B)-z*t^2*(j*w)) = A^2+z*B^2/j := by
      have u : B/j = t*w := by
        rw [div_eq_iff h.price.ne',← t1]
        ring
      rw [mul_div_assoc,sq B,mul_div_assoc,u]
      linear_combination (2*A-s*w-A)*s1-z*t*w*t1
    rw [← goal]
    exact mul_le_mul_of_nonneg_left main w0.le
  let Q := fun X => L X^2-A
  have var : ip r Q Q ≤ ν*A^2+κ*(C*w)^2*A := f.square r1 hn h.link
  have lm : mean r (fun X => L X^2) = A := by
    simp only [mean,A,linearGram,ip,dot]
    exact avg_congr fun X _ => sq _
  let V := fun X => Y X-mean r Y
  have ne : (space r (Fin n)).Nonempty :=
    powersetCard_nonempty.mpr (by rw [card_univ,Fintype.card_fin]; omega)
  have vv : ip r V V = ip r Y Y-(mean r Y)^2 := by
    have e : ip r V V = ip r Y Y-2*mean r Y*mean r Y+(mean r Y)^2 := by
      simp only [ip,dot]
      rw [show avg (space r (Fin n)) (fun X => V X*V X) = avg (space r (Fin n))
        (fun X => Y X*Y X-2*mean r Y*Y X+(mean r Y)^2) from
          avg_congr fun X _ => by dsimp only [V]; ring]
      rw [avg_add,avg_sub,avg_mul_left,avg_const ne]
      rfl
    rw [e]
    ring
  have vq : ip r V Q = ip r Y (fun X => L X^2)-mean r Y*A := by
    have e : ip r V Q = ip r Y (fun X => L X^2)-A*mean r Y-
        mean r Y*mean r (fun X => L X^2)+mean r Y*A := by
      simp only [ip,dot]
      rw [show avg (space r (Fin n)) (fun X => V X*Q X) = avg (space r (Fin n))
        (fun X => Y X*L X^2-A*Y X-mean r Y*L X^2+mean r Y*A) from
          avg_congr fun X _ => by dsimp only [V,Q]; ring]
      rw [avg_add,avg_sub,avg_sub,avg_mul_left,avg_mul_left,avg_const ne]
      rfl
    rw [e,lm]
    ring
  refine ⟨mean r Y,|ip r V Q|,p0,p1,abs_nonneg _,?_,?_⟩
  · rw [sq_abs]
    refine (ip_cauchy r V Q).trans ?_
    have v0 : 0 ≤ ip r V V := nonneg _ _
    refine (mul_le_mul_of_nonneg_left var v0).trans
      (mul_le_mul_of_nonneg_right ?_ ((nonneg _ _).trans var))
    linarith only [vv,y2]
  refine low.trans (mul_le_mul_of_nonneg_left ?_ w0.le)
  linarith only [vq,le_abs_self (ip r V Q)]
end Erdos1020.FixedLayer.Score
end
end

-- Erdos1020General.FixedLayerScoreSqueeze
section
open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.FixedLayer.Score
open Slice
variable {n r : ℕ} {W Z : Row n → ℝ} {a c j M C g z ν κ q S Y T U : ℝ}
structure Price (a c j M C g z ν κ q S Y T U b₂ b₃ ρ : ℝ) : Prop where
  hz : 0 < z
  hν : 0 < ν
  hS : 0 ≤ S
  hY : 0 ≤ Y
  hT : 0 ≤ T
  hU : 0 ≤ U
  sS : c^2+M*j ≤ S^2
  sY : ν*(q*(1+z^2*(M*j))-(q*(1+z*j))^2) ≤ Y^2
  sT : ν*(q*(1+z^2*(M*j))) ≤ T^2
  sU : (c^2+j/z)*((q*(1+z*j)+Y)^2/4+T*(κ*C^2*q/(2*ν))) ≤ U^2
  size : 2*(q*(1+z*j)^2) ≤ 1+z^2*(M*j)
  size' : (1+ν)*(q*(1+z*j)^2) ≤ 1+z^2*(M*j)
  hq : 0 ≤ 1-g*q
  final : (1-b₃)*(c*((q*(1+z*j)+Y)/2)+U) <
    a/ρ*(1-g*q)+(b₂-b₃)/2*c*(1-q)-(b₂+b₃)/2*S
theorem rise {X K w q P Y y ν : ℝ} (hν : 0 < ν) (hw : 0 ≤ w) (le : w ≤ q) (hP : 0 ≤ P)
    (hX : X ≤ w*P) (hY : 0 ≤ Y)
    (s1 : 2*(q*P^2) ≤ K) (s2 : (1+ν)*(q*P^2) ≤ K)
    (top : ν*(q*K-(q*P)^2) ≤ Y^2) (e : y^2 = ν*(w*K-X^2)) : X+y ≤ q*P+Y := by
  have P2 := sq_nonneg P
  have q0 := hw.trans le
  have K0 : 0 ≤ K := le_trans (by positivity) s1
  have mono : ν*(w*K-(w*P)^2) ≤ Y^2 := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hν.le) top
    have t : (q+w)*P^2 ≤ K := le_trans (by
      linarith only [mul_le_mul_of_nonneg_right le P2]) s1
    linarith only [mul_nonneg (sub_nonneg.mpr le) (sub_nonneg.mpr t)]
  have wp := mul_nonneg hw hP
  have base : ν*(w*P) ≤ Y := by
    refine le_of_sq_le_sq ?_ hY
    refine le_trans ?_ mono
    have t : (1+ν)*(w*P^2) ≤ K := le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right le P2) (by linarith)) s2
    linarith only [mul_le_mul_of_nonneg_left t (mul_nonneg hν.le hw)]
  have step : y ≤ Y+(w*P-X) := by
    have d := sub_nonneg.mpr hX
    refine le_of_sq_le_sq ?_ (add_nonneg hY d)
    rw [e]
    linarith only [mono,mul_le_mul_of_nonneg_right base d,mul_nonneg hν.le (sq_nonneg (w*P-X)),
      sq_nonneg (w*P-X)]
  linarith only [step,mul_le_mul_of_nonneg_right le hP]
theorem Local.upper_mean (h : Local r W Z a c j M C g) (hr : 3 ≤ r) (hn : r < n)
    (f : Fourth n r ν κ) {b₂ b₃ ρ : ℝ} (p : Price a c j M C g z ν κ q S Y T U b₂ b₃ ρ)
    (small : mean r W ≤ q) :
    c*linearGram r W W-linearGram r W Z ≤ mean r W*(c*((q*(1+z*j)+Y)/2)+U) := by
  set w := mean r W
  set A := linearGram r W W
  have w0 : 0 < w := h.pos
  have a0 : 0 ≤ A := (linear_size (by omega : 1 ≤ r) hn W).1
  have j0 := h.price
  let B := max 0 (-linearGram r W Z)
  have hB : 0 ≤ B := le_max_left _ _
  have hZ : B = 0 ∨ B = -linearGram r W Z := by
    rcases max_choice 0 (-linearGram r W Z) with e | e
    · exact .inl e
    exact .inr e
  obtain ⟨X,R,X0,X1,R0,R2,main⟩ := h.upper hr hn f p.hz.le hB hZ
  change X ≤ w*(1+z*j) at X1
  change R^2 ≤ (w*(1+z^2*(M*j))-X^2)*(ν*A^2+κ*(C*w)^2*A) at R2
  change A^2+z*B^2/j ≤ w*(X*A+R) at main
  have m0 : 0 ≤ M*j := by
    obtain ⟨X,hx⟩ := powersetCard_nonempty.mpr (show r ≤ (univ : Row n).card by simpa using hn.le)
    exact mul_nonneg ((h.marked X hx).1.trans (h.marked X hx).2) j0.le
  have z0 := p.hz
  have ν0 := p.hν
  have q0 := w0.le.trans small
  set P := 1+z*j
  set K := 1+z^2*(M*j)
  have P0 : 0 ≤ P := by positivity
  have K0 : 0 ≤ K := by positivity
  have inner : 0 ≤ w*K-X^2 := by
    have t : X^2 ≤ (w*P)^2 := pow_le_pow_left₀ X0 X1 2
    have u : w*P^2 ≤ K := by
      have := mul_le_mul_of_nonneg_right small (sq_nonneg P)
      linarith only [this,p.size,mul_nonneg q0 (sq_nonneg P)]
    linarith only [t,mul_le_mul_of_nonneg_left u w0.le]
  let y := √(ν*(w*K-X^2))
  have y0 : 0 ≤ y := Real.sqrt_nonneg _
  have ye : y^2 = ν*(w*K-X^2) := Real.sq_sqrt (mul_nonneg ν0.le inner)
  have sum : X+y ≤ q*P+Y := rise ν0 w0.le small P0 X1 p.hY p.size p.size' p.sY ye
  let t := κ*C^2*w^2/(2*ν)
  have t0 : 0 ≤ t := by have := f.nonneg; positivity
  have Rb : R ≤ y*(A+t) := by
    refine le_of_sq_le_sq (R2.trans ?_) (mul_nonneg y0 (add_nonneg a0 t0))
    have e : κ*(C*w)^2*A = ν*(2*t*A) := by
      dsimp only [t]
      field_simp
    rw [e,mul_pow,ye]
    linarith only [mul_nonneg (mul_nonneg ν0.le inner) (sq_nonneg t)]
  have yT : y ≤ T := by
    refine le_of_sq_le_sq ?_ p.hT
    refine le_trans ?_ p.sT
    rw [ye]
    refine mul_le_mul_of_nonneg_left ?_ ν0.le
    linarith only [mul_le_mul_of_nonneg_right small K0,sq_nonneg X]
  have t1 : t ≤ w*(κ*C^2*q/(2*ν)) := by
    dsimp only [t]
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    linarith only [mul_le_mul_of_nonneg_left small
      (mul_nonneg (mul_nonneg f.nonneg (sq_nonneg C)) w0.le)]
  set D := q*P+Y
  set E := T*(κ*C^2*q/(2*ν))
  have core : A^2+z*B^2/j ≤ w*(D*A+w*E) := by
    refine main.trans (mul_le_mul_of_nonneg_left ?_ w0.le)
    have u := mul_le_mul_of_nonneg_right sum a0
    have v := mul_le_mul yT t1 t0 p.hT
    linarith only [Rb,u,v]
  have fin : c*A+B ≤ w*(c*(D/2)+U) := by
    have s : (c*(A-w*D/2)+B)^2 ≤ (w*U)^2 := by
      have l : (c*(A-w*D/2)+B)^2 ≤ (c^2+j/z)*((A-w*D/2)^2+z*B^2/j) := by
        have e : (c^2+j/z)*((A-w*D/2)^2+z*B^2/j)-(c*(A-w*D/2)+B)^2 =
            (z*c*B-j*(A-w*D/2))^2/(z*j) := by
          field_simp
          ring
        have : 0 ≤ (z*c*B-j*(A-w*D/2))^2/(z*j) := by positivity
        linarith only [e,this]
      refine l.trans ?_
      have k0 : 0 ≤ c^2+j/z := by positivity
      have b : (A-w*D/2)^2+z*B^2/j ≤ w^2*(D^2/4+E) := by linarith only [core]
      refine (mul_le_mul_of_nonneg_left b k0).trans ?_
      linarith only [mul_le_mul_of_nonneg_left p.sU (sq_nonneg w)]
    have := le_of_sq_le_sq s (mul_nonneg w0.le p.hU)
    linarith only [this]
  have := le_max_right 0 (-linearGram r W Z)
  change -linearGram r W Z ≤ B at this
  linarith only [fin,this]
theorem Local.gap_above (h : Local r W Z a c j M C g) (hr : 3 ≤ r) (hn : 2*r ≤ n)
    (f : Fourth n r ν κ) (a0 : 0 ≤ a) (g0 : 0 ≤ g)
    (p : Price a c j M C g z ν κ q S Y T U (lo r (n-r)) (hi r (n-r)) (rate n r)) :
    q < mean r W := by
  by_contra! small
  have lt : r < n := by omega
  have l := h.lower hr hn p.hS p.sS
  have u := h.upper_mean hr lt f p small
  have w0 := h.pos
  dsimp only at l
  set w := mean r W
  set b₂ := lo r (n-r)
  set b₃ := hi r (n-r)
  have b1 : b₃ ≤ 1 := by
    refine (hi_le_lo hr (by omega)).trans ?_
    exact div_le_one_of_le₀ (by exact_mod_cast (show r-1 ≤ n-r-1 by omega)) (Nat.cast_nonneg _)
  have b2 : b₃ ≤ b₂ := hi_le_lo hr (by omega)
  have hp := rate_pos (by omega : 2 ≤ r) lt
  have top := l.trans (mul_le_mul_of_nonneg_left u (sub_nonneg.mpr b1))
  have e : a*w*(1-g*w)/rate n r = w*(a/rate n r*(1-g*w)) := by ring
  rw [e] at top
  have cut : a/rate n r*(1-g*w)+(b₂-b₃)/2*c*(1-w)-(b₂+b₃)/2*S ≤
      (1-b₃)*(c*((q*(1+z*j)+Y)/2)+U) := by
    apply le_of_mul_le_mul_left _ w0
    linarith only [top]
  have x1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left small g0)
    (div_nonneg a0 hp.le)
  have x2 := mul_le_mul_of_nonneg_left small
    (mul_nonneg (by linarith only [b2] : 0 ≤ (b₂-b₃)/2) h.keep)
  linarith only [cut,p.final,x1,x2]
end Erdos1020.FixedLayer.Score
end
end

-- Erdos1020General.FixedLayerScoreExterior
section
open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.FixedLayer.Score
open Slice
variable {n m r s l : ℕ} {M T Z : Row n} {G : Family n} {H f : Row n → ℝ} {i j : Fin n}
theorem nested_swap (hi : i ∉ Z) (hj : j ∉ Z) (s : ℕ)
    (h : ∀ Y ⊆ Z, f (insert i Y) ≤ f (insert j Y)) :
    avg (layer s (insert i Z)) f ≤ avg (layer s (insert j Z)) f := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp [layer]
  rw [avg_insert Z i hi s hs,avg_insert Z j hj s hs]
  refine add_le_add_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) _
  exact avg_mono fun Y hY => h Y (mem_powersetCard.mp hY).1
theorem loss_right (ord : Earlier M T) (dec : Decreasing f) (s p : ℕ) (hi : i ∈ T) (hj : j ∈ T)
    (lt : i < j) (ui : i ∉ Z) (uj : j ∉ Z) :
    loss s p M f (insert i Z) ≤ loss s p M f (insert j Z) := by
  unfold loss hits
  refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (chance_nn _ _ _ _)
  unfold block
  refine avg_mono fun J hJ => nested_swap ui uj _ fun Y hY => sub_le_sub_left ?_ 1
  have off {k : Fin n} (hk : k ∈ T) (uk : k ∉ Z) : k ∉ J ∪ Y := fun h => by
    rcases mem_union.mp h with h | h
    · exact disjoint_left.mp ord.disjoint ((mem_powersetCard.mp hJ).1 h) hk
    exact uk (hY h)
  rw [union_insert,union_insert]
  exact dec.compare lt (off hi ui) (off hj uj)
theorem Frame.gain_left (p : Frame m r M T) (o : Pair (m+1) r G H) :
    Left T (gain m r G H) := by
  intro i _ j _ lt Z _ ui uj
  have hm := p.hm
  have hr := p.hr
  have a := lower_pos (by omega : 2 ≤ m+1) (by omega : 2 ≤ r)
  have b := lower_lt (by omega : 2 ≤ m+1) (by omega : 2 ≤ r)
  unfold gain blend
  refine add_le_add (mul_le_mul_of_nonneg_left ((decreasing_ind o.shifted).compare lt ui uj)
    (sub_nonneg.mpr b.le)) (mul_le_mul_of_nonneg_left ?_ a.le)
  exact nested_swap uj ui _ fun Y hY =>
    o.dec.compare lt (fun h => ui (hY h)) (fun h => uj (hY h))
theorem Frame.opposite_order (p : Frame m r M T) (o : Pair (m+1) r G H) (q : ℕ) :
    avg (layer r T) (fun X => gain m r G H X*deficit m r q M G H X) ≤
      mass m r G H T*avg (layer r T) (deficit m r q M G H) := by
  have hm := p.hm
  have hr := p.hr
  have room := p.room
  have b := low_pos (by omega : 2 ≤ m) (by omega : 2 ≤ r)
  have a := up_nonneg (by omega : 2 ≤ m) (by omega : 2 ≤ r)
  have l : Left T (fun X => -deficit m r q M G H X) := by
    intro i hi j hj lt Z _ ui uj
    refine neg_le_neg (div_le_div_of_nonneg_right ?_ b.le)
    unfold charge Score
    exact add_le_add (mul_le_mul_of_nonneg_left
        (loss_right p.order (decreasing_ind o.shifted) _ _ hi hj lt ui uj) a)
      (mul_le_mul_of_nonneg_left (loss_right p.order o.dec _ _ hi hj lt ui uj) b.le)
  have h := positive T r (by omega) _ _ (p.gain_left o) l
  have e : (fun X => -deficit m r q M G H X) = fun X => (-1)*deficit m r q M G H X := by
    ext X; ring
  rw [e,avg_mul_left] at h
  have e' : (fun X => gain m r G H X * -deficit m r q M G H X) =
      fun X => (-1)*(gain m r G H X*deficit m r q M G H X) := by ext X; ring
  rw [e',avg_mul_left] at h
  unfold mass
  linarith only [h]
def ceiling (m r : ℕ) := 1/lowWeight m r-1+fee m r
theorem Frame.deficit_range (p : Frame m r M T) (o : Pair (m+1) r G H) (X : Row n) :
    0 ≤ deficit m r (T.card-r) M G H X ∧
      deficit m r (T.card-r) M G H X ≤ ceiling m r := by
  have hr := p.hr
  have h := p.room
  have b : 2 ≤ m := p.hm
  have s : 2 ≤ r := by omega
  have u := up_nonneg b s
  have v := low_pos b s
  have l := loss_cap (ind_range G) p.order.disjoint
    (by omega : r ≤ T.card-r) (by omega) X
  have t := loss_cap o.range p.order.disjoint
    (by omega : r-1 ≤ T.card-r) (by omega) X
  rw [p.fresh.1,← dOff] at l
  rw [p.fresh.2,← eOff] at t
  unfold deficit charge Score ceiling
  refine ⟨div_nonneg (add_nonneg
    (mul_nonneg u (loss_nn (ind_range G) _ _ _ _))
    (mul_nonneg v.le (loss_nn o.range _ _ _ _))) v.le,(div_le_iff₀ v).mpr ?_⟩
  have e : (1/lowWeight m r-1+fee m r)*lowWeight m r = 1-lowWeight m r*(1-fee m r) := by
    field_simp
    ring
  rw [e]
  linarith only [mul_le_mul_of_nonneg_left l u,mul_le_mul_of_nonneg_left t v.le,
    weight_sum m r,budget_eq b hr]
def linkCap (m r : ℕ) := (1+xParam m)*
  (max ((1-1/(r:ℝ))*penalty (m+1) (r-1)) ((1-lowerFail (m+1) r)/lowerFail (m+1) r)+
    1/(r:ℝ)*lowerFail (m+1) r)
theorem Frame.link_cap (p : Frame m r M T) (o : Balanced (m+1) r G H)
    (ls : LSStatement (m+1) (r-1)) (hi : i ∈ T) :
    link r (gain m r G H) T i ≤ linkCap m r*mass m r G H T := by
  have hm := p.hm
  have hr := p.hr
  have k : 2 ≤ m+1 := by omega
  have t : 2 ≤ r-1 := by omega
  have t' : 2 ≤ r := by omega
  have e0 := lower_pos k t'
  have pos : 0 ≤ link (r-1) H T i := (avg_range fun Y _ => o.range _).1
  have s := reweight (lower_lt k t) (lower_mono k t (Nat.sub_le r 1)) pos
    (p.selected o.toPair ls _ hi)
  have b := p.omit_price o hi
  have c := p.relax_link o.toPair hi
  have z : 0 ≤ single r M (ind G) (T.erase i) := (block_range (ind_range _) _ _ _ _).1
  have v : 0 ≤ single (r-1) M H (T.erase i) := (block_range o.range _ _ _ _).1
  set E := lowerFail (m+1) r
  set P := price (m+1) r*E
  set Q := max ((1-1/(r:ℝ))*penalty (m+1) (r-1)) ((1-E)/E)
  have pr : (1-1/(r:ℝ))*P = 1-E := by
    have a := price_eq k t'
    rw [fail_eq k t'] at a
    linarith only [a]
  have p0 : 0 ≤ P := (mul_pos (price_pos k t') e0).le
  have a1 : (1-E)*penalty (m+1) (r-1) ≤ Q*P := by
    rw [← pr]
    linarith only [mul_le_mul_of_nonneg_right (le_max_left
      ((1-1/(r:ℝ))*penalty (m+1) (r-1)) ((1-E)/E)) p0]
  have a2 : 1-E ≤ Q*E := (div_le_iff₀ e0).mp (le_max_right _ _)
  have q0 : 0 ≤ Q := (div_nonneg (sub_nonneg.mpr (lower_lt k t').le) e0.le).trans (le_max_right _ _)
  have d1 := mul_le_mul_of_nonneg_right a1 z
  have d2 := mul_le_mul_of_nonneg_right a2 v
  have d3 := mul_le_mul_of_nonneg_left b q0
  have fin : linkCap m r = (1+xParam m)*Q+E*dropRate m r := by
    unfold linkCap dropRate
    ring
  rw [fin]
  linarith only [s,c,d1,d2,d3]
def coefCap (m r : ℕ) := swell ((m+1)*(r-1)) r*max 1 (linkCap m r-1)
theorem Frame.coeff_cap (p : Frame m r M T) (o : Balanced (m+1) r G H)
    (ls : LSStatement (m+1) (r-1)) {e : Fin T.card ↪ Fin n} (im : univ.map e = T)
    (i : Fin T.card) : |coeff r (pull e (gain m r G H)) i| ≤ coefCap m r*mass m r G H T := by
  have hr := p.hr
  have room := p.room
  have lt : r < T.card := by omega
  have pr : Probability r (pull e (gain m r G H)) := fun X hx => by
    have r0 := p.gain_range o.toPair (image_row im hx)
    exact ⟨r0.1,r0.2.trans (ind_range G _).2⟩
  have a := (siteMean_range pr (by omega) lt.le i).1
  have w0 := pr.mean_range.1
  have b := p.link_cap o ls (image_mem im i)
  have sw := swell_pos (by omega : 1 ≤ r) lt
  rw [coeff_eq (by omega) lt,abs_mul,abs_of_pos sw]
  rw [mean_pull im] at w0 ⊢
  rw [siteMean_link (by omega),link_pull im] at a ⊢
  change 0 ≤ mass m r G H T at w0
  change _*|link r (gain m r G H) T (e i)-mass m r G H T| ≤ _
  rw [coefCap,mul_assoc,← p.pop]
  refine mul_le_mul_of_nonneg_left ?_ sw.le
  have c1 := mul_le_mul_of_nonneg_right (le_max_left 1 (linkCap m r-1)) w0
  have c2 := mul_le_mul_of_nonneg_right (le_max_right 1 (linkCap m r-1)) w0
  exact abs_le.mpr ⟨by linarith only [a,c1],by linarith only [b,c2]⟩
theorem Frame.local (p : Frame m r M T) (o : Balanced (m+1) r G H)
    (hit : ∃ X ∈ G, X ⊆ T) (ls : LSStatement m r) (lt : LSStatement (m+1) (r-1))
    {e : Fin T.card ↪ Fin n} (im : univ.map e = T) :
    Local r (pull e (gain m r G H)) (pull e (deficit m r (T.card-r) M G H))
      (fee m r) (keep m r) (adj m r) (ceiling m r) (coefCap m r)
      (1/(1-lowerFail (m+1) r)) := by
  have hm := p.hm
  have hr := p.hr
  have k : 2 ≤ m+1 := by omega
  have e1 : 0 < 1-lowerFail (m+1) r := sub_pos.mpr (lower_lt k (by omega))
  have kr := keep_range hm hr
  refine ⟨?_,?_,?_,?_,?_,?_,?_,kr.1,?_,?_⟩
  · intro X hx
    have r0 := p.gain_range o.toPair (image_row im hx)
    exact ⟨r0.1,r0.2.trans (ind_range G _).2⟩
  · intro X _
    exact p.deficit_range o.toPair _
  · rw [mean_pull im,mean_pull im,p.mean_deficit]
    exact p.deficit_bound o
  · have a := p.opposite_order o.toPair (T.card-r)
    rw [mean_pull im,mean_pull im]
    refine le_trans (le_of_eq ?_) a
    rw [← mean_pull im]
    rfl
  · intro i
    rw [mean_pull im]
    exact p.coeff_cap o lt im i
  · rw [mean_pull im]
    exact p.mass_pos o.toPair hit
  · intro X hx pos
    rw [K_pull im,K_pull im]
    exact p.local_test o.toPair ls (image_row im hx) pos
  · refine pos_of_mul_pos_left ?_ e1.le
    rw [adj_eq hm (by omega),eOff]
    have f := lower_lt hm (by omega : 2 ≤ r)
    have f0 := lower_pos hm (by omega : 2 ≤ r)
    have x0 := x_pos hm
    linarith only [f,mul_pos x0 f0]
  have d := adj_diff hm hr
  rw [← d]
  field_simp
theorem Frame.one_rank (p : Frame m r M T) (o : Balanced (m+1) r G H)
    (hit : ∃ X ∈ G, X ⊆ T) (ls : LSStatement m r) (lt : LSStatement (m+1) (r-1))
    {z ν κ q S Y V U : ℝ} (f : Fourth ((m+1)*(r-1)) r ν κ)
    (c : Price (fee m r) (keep m r) (adj m r) (ceiling m r) (coefCap m r)
      (1/(1-lowerFail (m+1) r)) z ν κ q S Y V U (lo r ((m+1)*(r-1)-r))
      (hi r ((m+1)*(r-1)-r)) (rate ((m+1)*(r-1)) r)) :
    q < mass m r G H T := by
  let e := (T.orderEmbOfFin rfl).toEmbedding
  have im : univ.map e = T := map_orderEmbOfFin_univ _ _
  have hm := p.hm
  have hr := p.hr
  have e1 : 0 < 1-lowerFail (m+1) r := sub_pos.mpr (lower_lt (by omega) (by omega))
  have x0 := x_pos hm
  have a0 : 0 ≤ fee m r := by
    have t := denom hr
    have l := lower_lt hm (by omega : 2 ≤ r)
    have l0 := lower_pos hm (by omega : 2 ≤ r)
    have y : 1/(r:ℝ)*lowerFail m r ≤ 1 := by
      have : 1/(r:ℝ) ≤ 1 := by linarith only [t]
      exact (mul_le_of_le_one_left l0.le this).trans l.le
    exact mul_nonneg x0.le (div_nonneg (sub_nonneg.mpr y) (by linarith only [t]))
  rw [← p.pop] at f c
  have h := (p.local o hit ls lt im).gap_above hr p.room f a0 (one_div_nonneg.mpr e1.le) c
  rw [mean_pull im] at h
  exact h
end Erdos1020.FixedLayer.Score
end
end

-- Erdos1020General.FixedLayerScoreRates
section
open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.FixedLayer.Score
open Slice Box
variable {m r : ℕ}
def outer (m r : ℕ) : ℝ := ((m:ℝ)+1)*(r-1)
theorem outer_nat (hm : 2 ≤ m) (hr : 3 ≤ r) : ((((m+1)*(r-1) : ℕ)):ℝ) = outer m r ∧
    (((m+1)*(r-1)-r : ℕ):ℝ) = outer m r-r ∧ (((m+1)*(r-1)-r-1 : ℕ):ℝ) = outer m r-r-1 ∧
    (((m+1)*(r-1)-r-2 : ℕ):ℝ) = outer m r-r-2 ∧ 3 ≤ outer m r-r := by
  have big : r+3 ≤ (m+1)*(r-1) := by
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hm
    obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hr
    have : 3+b-1 = b+2 := by omega
    rw [this]
    nlinarith
  have e : ((((m+1)*(r-1) : ℕ)):ℝ) = outer m r := by
    rw [Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ r)]
    push_cast
    rfl
  have b : (((r+3:ℕ)):ℝ) ≤ (((m+1)*(r-1) : ℕ):ℝ) := by exact_mod_cast big
  rw [e] at b
  push_cast at b
  refine ⟨e,?_,?_,?_,by linarith only [b]⟩
  · rw [Nat.cast_sub (by omega),e]
  · rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),e,Nat.cast_one]
  · rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),e,Nat.cast_ofNat]
theorem outer_parts (hm : 2 ≤ m) (hr : 3 ≤ r) :
    1/(m:ℝ)*(1/(r:ℝ)) = 1/(m*r) ∧ (1+1/(m:ℝ))*(1-1/(r:ℝ)) = outer m r/(m*r) ∧
    1-1/(r:ℝ)-1/(m:ℝ)*(1/(r:ℝ)) = (outer m r-r)/(m*r) ∧
    1/(m:ℝ)*(1-1/(r:ℝ)) = (r-1)/(m*r) ∧ 1/(m:ℝ)*(1-2*(1/(r:ℝ))) = (r-2)/(m*r) := by
  have mp : (0:ℝ) < m := by positivity
  have rp : (0:ℝ) < r := by positivity
  unfold outer
  refine ⟨?_,?_,?_,?_,?_⟩ <;> field_simp
  ring
def spreadTwo (n r : ℝ) := 3*(r-1)*(n-r-1)*n*(n-1)/(r*(n-r)*(n-2)*(n-3))-1
def spreadOne (n r : ℝ) := max 0 (1-6*(r-1)*(n-r-1)/((n-2)*(n-3)))
theorem inclusion_forms {n r : ℕ} (hr : 3 ≤ r) (hn : 4 ≤ n) :
    inclusionProb n r 1 = (r:ℝ)/n ∧ inclusionProb n r 2 = (r:ℝ)*(r-1)/(n*(n-1)) ∧
    inclusionProb n r 3 = (r:ℝ)*(r-1)*(r-2)/(n*(n-1)*(n-2)) ∧
    inclusionProb n r 4 = (r:ℝ)*(r-1)*(r-2)*(r-3)/(n*(n-1)*(n-2)*(n-3)) := by
  have f (k : ℕ) (hk : 3 ≤ k) : ((k.descFactorial 1:ℕ):ℝ) = k ∧
      ((k.descFactorial 2:ℕ):ℝ) = k*(k-1) ∧ ((k.descFactorial 3:ℕ):ℝ) = k*(k-1)*(k-2) ∧
      ((k.descFactorial 4:ℕ):ℝ) = k*(k-1)*(k-2)*(k-3) := by
    simp only [Nat.descFactorial_succ,Nat.descFactorial_zero,Nat.cast_mul,Nat.sub_zero,
      Nat.cast_sub hk,Nat.cast_sub (by omega : 2 ≤ k),Nat.cast_sub (by omega : 1 ≤ k),
      Nat.cast_one,Nat.cast_ofNat]
    refine ⟨?_,?_,?_,?_⟩ <;> ring
  obtain ⟨a1,a2,a3,a4⟩ := f r hr
  obtain ⟨b1,b2,b3,b4⟩ := f n (by omega)
  unfold inclusionProb
  rw [a1,a2,a3,a4,b1,b2,b3,b4]
  exact ⟨rfl,rfl,rfl,rfl⟩
theorem fourth_forms {n r : ℕ} (hr : 3 ≤ r) (hn : 4 ≤ n) (lt : r < n) :
    Fourth n r (spreadTwo n r) (spreadOne n r) := by
  obtain ⟨p1,p2,p3,p4⟩ := inclusion_forms hr hn
  have n4 : (4:ℝ) ≤ n := by exact_mod_cast hn
  have r3 : (3:ℝ) ≤ r := by exact_mod_cast hr
  have l : (r:ℝ) < n := by exact_mod_cast lt
  have a0 : (0:ℝ) < n := by linarith
  have a1 : (0:ℝ) < n-1 := by linarith
  have a2 : (0:ℝ) < n-2 := by linarith
  have a3 : (0:ℝ) < n-3 := by linarith
  have a4 : (0:ℝ) < r := by linarith
  have a5 : (0:ℝ) < n-r := by linarith
  refine ⟨le_max_left _ _,le_of_eq ?_,?_⟩
  · rw [p2,p3,p4,spreadTwo,add_sub_cancel,kap]
    field_simp
    ring
  · have k : 0 ≤ kap n r := by unfold kap; positivity
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (le_max_right _ _) k)
    rw [p1,p2,p3,p4,kap]
    field_simp
    ring
end Erdos1020.FixedLayer.Score
end
end

-- Erdos1020General.FixedLayerScoreMany
section
open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.FixedLayer.Score
open Slice Box
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ} {a b : ℝ}
def capK (m r : ℕ) := 1+43/100*(43/100)*(ceiling m r*adj m r)
def capP (m r : ℕ) := 1+43/100*adj m r
def tone₂ (m r : ℕ) := spreadTwo (outer m r) r
def tone₁ (m r : ℕ) := spreadOne (outer m r) r
def rootY (m r : ℕ) := √(tone₂ m r*need m r*(capK m r-need m r*capP m r*capP m r))
def rootT (m r : ℕ) := √(tone₂ m r*need m r*capK m r)
def rest₄ (m r : ℕ) := rootT m r*tone₁ m r*(coefCap m r*coefCap m r)*need m r/(2*tone₂ m r)
def manyRest (m r : ℕ) : ℕ → ℝ
  | 0 => Slice.failure (m+1) (r-1)
  | 1 => (1-1/(r:ℝ)*lowerFail m r)/(1-1/(r:ℝ))
  | 2 => 1-1/(r:ℝ)-1/(m:ℝ)*(1/(r:ℝ))
  | 3 => keep m r
  | 4 => adj m r
  | 5 => ceiling m r*adj m r
  | 6 => lo r ((m+1)*(r-1)-r)
  | 7 => hi r ((m+1)*(r-1)-r)
  | 8 => (1+1/(m:ℝ))*(1-1/(r:ℝ))
  | 9 => coefCap m r
  | 10 => tone₂ m r
  | 11 => tone₁ m r
  | 12 => capK m r
  | 13 => capP m r
  | 14 => need m r*capP m r+rootY m r
  | 15 => rest₄ m r
  | _ => 0
theorem fail_low (hm : 2 ≤ m) (hr : 3 ≤ r) :
    Slice.failure (m+1) (r-1) = (1-2*(1/(r:ℝ)))*lowerFail (m+1) (r-1)/(1-1/(r:ℝ)) := by
  have rp : (3:ℝ) ≤ r := by exact_mod_cast hr
  have r1 : (0:ℝ) < r-1 := by linarith
  rw [fail_eq (by omega) (by omega),Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one]
  have : (0:ℝ) < r := by linarith
  field_simp
  ring
theorem band_low (hm : 2 ≤ m) (hr : 3 ≤ r) :
    lo r ((m+1)*(r-1)-r) = 1/(m:ℝ)*(1-1/(r:ℝ))/(1-1/(r:ℝ)-2*(1/(m:ℝ)*(1/(r:ℝ)))) ∧
    hi r ((m+1)*(r-1)-r) = lo r ((m+1)*(r-1)-r)*
      (1/(m:ℝ)*(1-2*(1/(r:ℝ)))/(1-1/(r:ℝ)-3*(1/(m:ℝ)*(1/(r:ℝ))))) := by
  obtain ⟨_,_,e1,e2,big⟩ := outer_nat hm hr
  obtain ⟨c,_,h,d,d'⟩ := outer_parts hm hr
  have mp : (0:ℝ) < m := by positivity
  have rp : (0:ℝ) < r := by positivity
  have q : (0:ℝ) < m*r := mul_pos mp rp
  have h' : 1-1/(r:ℝ)-2*(1/(m:ℝ)*(1/(r:ℝ))) = (outer m r-r-1)/(m*r) := by
    linear_combination h-c
  have h'' : 1-1/(r:ℝ)-3*(1/(m:ℝ)*(1/(r:ℝ))) = (outer m r-r-2)/(m*r) := by
    linear_combination h-2*c
  have x1 : 0 < outer m r-r-1 := by linarith
  have x2 : 0 < outer m r-r-2 := by linarith
  unfold hi lo
  rw [e1,e2,h',h'',d,d',Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_sub (by omega : 2 ≤ r),
    Nat.cast_one,Nat.cast_ofNat]
  constructor <;> field_simp
theorem swell_form (hm : 2 ≤ m) (hr : 3 ≤ r) : swell ((m+1)*(r-1)) r =
    ((1+1/(m:ℝ))*(1-1/(r:ℝ))-1/(m:ℝ)*(1/(r:ℝ)))/(1-1/(r:ℝ)-1/(m:ℝ)*(1/(r:ℝ))) := by
  obtain ⟨e,_,_,_,big⟩ := outer_nat hm hr
  obtain ⟨c,N,h,_⟩ := outer_parts hm hr
  have q : (0:ℝ) < m*r := by positivity
  have x1 : 0 < outer m r-r := by linarith
  rw [swell,e,h,N,c]
  field_simp
theorem tone_forms (hm : 2 ≤ m) (hr : 3 ≤ r) :
    let c := 1/(m:ℝ)*(1/(r:ℝ))
    let R := 1-1/(r:ℝ)
    let N := (1+1/(m:ℝ))*R
    let h := R-c
    tone₂ m r = 3*R*(1-c/h)*N*(N-c)/((N-2*c)*(N-3*c))-1 ∧
    tone₁ m r = max 0 (1-6*(1/(m:ℝ))*R*(h-c)/((N-2*c)*(N-3*c))) := by
  intro c R N h
  obtain ⟨_,_,_,_,big⟩ := outer_nat hm hr
  obtain ⟨c',N',h',d,_⟩ := outer_parts hm hr
  have mp : (0:ℝ) < m := by positivity
  have rp : (3:ℝ) ≤ r := by exact_mod_cast hr
  have r0 : (0:ℝ) < r := by linarith
  have q : (0:ℝ) < m*r := mul_pos mp r0
  have R' : R = (r-1)/r := by unfold R; field_simp
  have x1 : 0 < outer m r-r := by linarith
  have x2 : 0 < outer m r-2 := by linarith
  have x3 : 0 < outer m r-3 := by linarith
  change c = _ at c'
  change N = _ at N'
  change h = _ at h'
  change 1/(m:ℝ)*R = _ at d
  constructor
  · rw [c',N',h',R',tone₂,spreadTwo]
    generalize outer m r = n at *
    have n2 : n/(m*r)-2*(1/(m*(r:ℝ))) = (n-2)/(m*r) := by ring
    have n3 : n/(m*r)-3*(1/(m*(r:ℝ))) = (n-3)/(m*r) := by ring
    rw [n2,n3]
    field_simp
  · have six : 6*(1/(m:ℝ))*R = 6*((r-1)/(m*r)) := by rw [← d]; ring
    rw [six,c',N',h',tone₁,spreadOne]
    generalize outer m r = n at *
    have n2 : n/(m*r)-2*(1/(m*(r:ℝ))) = (n-2)/(m*r) := by ring
    have n3 : n/(m*r)-3*(1/(m*(r:ℝ))) = (n-3)/(m*r) := by ring
    rw [n2,n3]
    congr 2
    field_simp
theorem adj_two (hm : 2 ≤ m) (hr : 3 ≤ r) : adj m r =
    1+(lowerFail (m+1) r-(1-1/(m:ℝ))*lowerFail m r)/(1-lowerFail (m+1) r) := by
  have e := sub_pos.mpr (lower_lt (by omega : 2 ≤ m+1) (by omega : 2 ≤ r))
  unfold adj eOff xParam
  field_simp
  ring
theorem many_valid (hm : 2 ≤ m) (hr : 3 ≤ r) :
    Valid (basic m r (manyRest m r)) 7 many := by
  refine valid_append _ _ _ (base_valid hm hr _) ?_
  change Valid _ 28 P.Many.steps
  obtain ⟨b2,b3⟩ := band_low hm hr
  obtain ⟨t2,t1⟩ := tone_forms hm hr
  refine ⟨ok_one ?_,ok_one ?_,ok_one ?_,ok_one ?_,ok_mid ?_ ?_ ?_,ok_one ?_,ok_one ?_,ok_one ?_,
    ok_one ?_,ok_one ?_,ok_one ?_,ok_one ?_,ok_one ?_,ok_one ?_,ok_one ?_,ok_one ?_,trivial⟩ <;>
    simp only [real_add,real_sub,real_mul,real_div,real_max,real_sqrt,real_var,real_num,real_zero,real_one,real_two,real_three,real_six,basic,Int.cast_ofNat,Nat.cast_ofNat] <;> simp only [manyRest]
  · exact fail_low hm hr
  · unfold keep xParam; ring
  · unfold adj eOff xParam; ring
  · exact (adj_two hm hr).ge
  · exact (adj_two hm hr).le
  · unfold ceiling fee xParam; ring
  · exact b2
  · exact b3
  · unfold coefCap linkCap penalty
    have E0 := (lower_pos (by omega : 2 ≤ m+1) (by omega : 2 ≤ r)).ne'
    have f0 := (failure_pos (by omega : 2 ≤ m+1) (by omega : 2 ≤ r-1)).ne'
    rw [swell_form hm hr,sub_div 1 (lowerFail (m+1) r),div_self E0,
      sub_div 1 (Slice.failure (m+1) (r-1)),div_self f0]
    rfl
  · exact t2
  · exact t1
  · rfl
  · rfl
  · rfl
  · rfl
theorem need_nn (hm : 2 ≤ m) (hr : 3 ≤ r) : 0 ≤ need m r := by
  have a := up_pos hm (by omega : 2 ≤ r)
  have b := low_pos hm (by omega : 2 ≤ r)
  have a' := up_pos (by omega : 2 ≤ m+1) (by omega : 2 ≤ r)
  have b' := low_pos (by omega : 2 ≤ m+1) (by omega : 2 ≤ r)
  have d := (small_parts hm hr).2.2.2.2.2
  have h := near_pos hm hr
  have g : 0 ≤ gapOf m r := by unfold gapOf; split_ifs <;> norm_num
  unfold need
  positivity
theorem root_sq (a : ℝ) : a ≤ √a^2 := by
  rcases le_total 0 a with h | h
  · exact (Real.sq_sqrt h).ge
  · exact h.trans (sq_nonneg _)
theorem adj_pos (hm : 2 ≤ m) (hr : 3 ≤ r) : 0 < adj m r := by
  have e := sub_pos.mpr (lower_lt (by omega : 2 ≤ m+1) (by omega : 2 ≤ r))
  have x := x_pos hm
  have f := lower_pos hm (by omega : 2 ≤ r)
  have f' := lower_lt hm (by omega : 2 ≤ r)
  refine div_pos ?_ e
  unfold eOff
  linarith only [mul_pos x f,f']
theorem many_gain (p : Frame m r M T) (o : Balanced (m+1) r G H)
    (hit : ∃ X ∈ G, X ⊆ T) (ls : LSStatement m r) (lt : LSStatement (m+1) (r-1))
    (c : Pass m r (manyRest m r) P.Many.checks) : need m r < mass m r G H T := by
  have hm := p.hm
  have hr := p.hr
  obtain ⟨n1,n2,_,_,big⟩ := outer_nat hm hr
  obtain ⟨_,_,h,_⟩ := outer_parts hm hr
  unfold Pass P.Many.checks at c
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true] at c
  obtain ⟨c1,c2,c3,c4,c5⟩ := c
  simp only [real_add,real_sub,real_mul,real_div,real_sqrt,real_var,real_num,real_one,real_two,real_four,basic,Int.cast_ofNat,Nat.cast_ofNat] at c1 c2 c3 c4 c5;
  simp only [manyRest] at c1 c2 c3 c4 c5
  have q0 := need_nn hm hr
  have j0 := adj_pos hm hr
  have F : Fourth ((m+1)*(r-1)) r (tone₂ m r) (tone₁ m r) := by
    have l : r < (m+1)*(r-1) := by
      have : ((r:ℕ):ℝ) < (((m+1)*(r-1):ℕ):ℝ) := by rw [n1]; linarith
      exact_mod_cast this
    have := fourth_forms hr (by omega) l
    rwa [n1] at this
  have p0 : 0 ≤ capP m r := by unfold capP; positivity
  have quart : 0 ≤ rest₄ m r := by
    unfold rest₄
    exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) F.nonneg)
      (mul_self_nonneg _)) q0) (by linarith only [c1])
  let U := √((keep m r*keep m r+adj m r/(43/100))*
    ((need m r*capP m r+rootY m r)*(need m r*capP m r+rootY m r)/4+rest₄ m r))
  refine p.one_rank o hit ls lt F (z := 43/100) (S := √(keep m r*keep m r+ceiling m r*adj m r))
    (Y := rootY m r) (V := rootT m r) (U := U)
    ⟨by norm_num,c1,Real.sqrt_nonneg _,Real.sqrt_nonneg _,Real.sqrt_nonneg _,Real.sqrt_nonneg _,
      ?_,?_,?_,?_,?_,?_,?_,?_⟩
  · refine le_trans (le_of_eq ?_) (root_sq _); ring
  · refine le_trans (le_of_eq ?_) (root_sq _); unfold capK capP; ring
  · refine le_trans (le_of_eq ?_) (root_sq _); unfold capK; ring
  · refine le_trans (le_of_eq ?_) (root_sq _); unfold rest₄ capP; ring
  · unfold capK capP at c2; linarith only [c2]
  · unfold capK capP at c3; linarith only [c3]
  · rw [one_div_mul_eq_div]; exact c4.le
  · have rate_eq : fee m r/rate ((m+1)*(r-1)) r = (1-1/(r:ℝ)-1/(m:ℝ)*(1/(r:ℝ)))*
        ((1-1/(r:ℝ)*lowerFail m r)/(1-1/(r:ℝ))) := by
      have mp : (0:ℝ) < m := by positivity
      have rp : (0:ℝ) < r := by positivity
      have b0 : 0 < outer m r-r := by linarith only [big]
      rw [h,fee,rate,n2,xParam]
      field_simp
    rw [rate_eq]
    unfold U
    generalize √((keep m r*keep m r+adj m r/(43/100))*
      ((need m r*capP m r+rootY m r)*(need m r*capP m r+rootY m r)/4+rest₄ m r)) = u at *
    generalize √(keep m r*keep m r+ceiling m r*adj m r) = s at *
    refine sub_pos.mp (c5.trans_eq ?_)
    generalize 1-1/(r:ℝ)-1/(m:ℝ)*(1/(r:ℝ)) = v
    generalize (1-1/(r:ℝ)*lowerFail m r)/(1-1/(r:ℝ)) = w
    unfold capP
    ring
end Erdos1020.FixedLayer.Score
end
end

-- Erdos1020General.FixedLayerScoreMixed
section
open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.FixedLayer.Score
open Slice
variable {α : Type*} [DecidableEq α] {s B : Finset α} {n p r v j : ℕ} {l O : ℝ}
  {f g : Finset α → ℝ}
def tilt (p v : ℕ) (l : ℝ) (s : Finset α) (f : Finset α → ℝ) (X : Finset α) :=
  K v s f X + l*K p s (K v s f) X
theorem adj_tilt (f g : Finset α → ℝ) :
    dot (layer v s) (tilt p r l s g) f = dot (layer r s) (tilt p v l s f) g := by
  unfold tilt
  rw [add,scale,add,scale,dotK s r v,dotK s p v,dotK s p r,
    comm _ (K v s f) (K r s g)]
theorem lead_tilt (hv : v+p ≤ s.card) (hp : p+r ≤ s.card)
    (hf : Van s v j f) (hB : B ⊆ s) (hc : B.card ≤ j) (rv : r+v ≤ s.card) :
    dot (layer r s) (tilt p v l s f) (inc B) =
      (signed r (s.card-v) B.card + l*(signed r (s.card-p) B.card *
        signed p (s.card-v) B.card)) * dot (layer v s) f (inc B) := by
  have hf' := hf.applyK (l := p) (by omega)
  unfold tilt
  rw [add,scale,hf.dotK_inc (by omega) hB hc,hf'.dotK_inc (by omega) hB hc,
    hf.dotK_inc (by omega) hB hc]
  ring
def tone (n r v : ℕ) (l : ℝ) (j : ℕ) :=
  (signed r (n-v) j + l*(signed r r j * signed (n-r) (n-v) j)) *
    (signed v (n-r) j + l*(signed v r j * signed (n-r) (n-r) j))
structure Tone (n r v : ℕ) (l O : ℝ) : Prop where
  nonneg : 0 ≤ l
  one : ratio r (n-v) 1*ratio v (n-r) 1-2*l*ratio v (n-v) 1+
    l^2*(ratio v r 1*ratio (n-r) (n-v) 1) ≤ O
  two : ratio r (n-v) 2*ratio v (n-r) 2+2*l*ratio v (n-v) 2+
    l^2*(ratio v r 2*ratio (n-r) (n-v) 2) ≤ O
theorem tone_eq (hv : v ≤ r) (room : r+v ≤ n) (hj : j ≤ v) (l : ℝ) :
    tone n r v l j = ratio r (n-v) j*ratio v (n-r) j+2*l*(-1)^j*ratio v (n-v) j+
      l^2*(ratio v r j*ratio (n-r) (n-v) j) := by
  have a : ratio v r j*ratio r (n-v) j = ratio v (n-v) j := ratio_trans _ _ (by omega)
  have b : ratio v (n-r) j*ratio (n-r) (n-v) j = ratio v (n-v) j := ratio_trans _ _ (by omega)
  have c : ((-1:ℝ)^j)^2 = 1 := by rw [← pow_mul,mul_comm,pow_mul]; norm_num
  unfold tone signed
  rw [ratio_self (by omega : j ≤ r),ratio_self (by omega : j ≤ n-r)]
  linear_combination (2*l*(-1)^j*ratio v (n-v) j + l^2*(ratio v r j*ratio (n-r) (n-v) j)*
      (((-1:ℝ)^j)^2+1) + ratio r (n-v) j*ratio v (n-r) j - 2*l*(-1)^j*ratio v (n-v) j)*c +
    l*(-1)^j*((-1:ℝ)^j)^2*a+l*(-1)^j*((-1:ℝ)^j)^2*b + 2*l*(-1)^j*ratio v (n-v) j*c
theorem Tone.bound (t : Tone n r v l O) (hv : v ≤ r) (room : r+v ≤ n)
    (h1 : 1 ≤ j) (hj : j ≤ v) : tone n r v l j ≤ O := by
  rw [tone_eq hv room hj]
  rcases h1.eq_or_lt with e | e
  · rw [← e]
    linarith only [t.one]
  refine le_trans ?_ t.two
  have l0 := t.nonneg
  have z (a b : ℕ) (h : a ≤ b) : ratio a b j ≤ ratio a b 2 := ratio_antitone h e
  have sg : (-1:ℝ)^j ≤ 1 := by
    rcases neg_one_pow_eq_or ℝ j with h | h <;> rw [h]
    norm_num
  have a := mul_le_mul (z r (n-v) (by omega)) (z v (n-r) (by omega))
    (ratio_nonneg _ _ _) (ratio_nonneg _ _ _)
  have b := mul_le_mul (z v r hv) (z (n-r) (n-v) (by omega))
    (ratio_nonneg _ _ _) (ratio_nonneg _ _ _)
  have c : 2*l*(-1)^j*ratio v (n-v) j ≤ 2*l*ratio v (n-v) 2 := by
    rw [mul_assoc (2*l)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (mul_le_of_le_one_left (ratio_nonneg _ _ _) sg).trans (z v (n-v) (by omega))
  linarith only [a,c,mul_le_mul_of_nonneg_left b (sq_nonneg l)]
theorem Tone.norm (t : Tone s.card r v l O) (hv : v ≤ r) (room : r+v ≤ s.card)
    (hf : avg (layer v s) f = 0) :
    dot (layer r s) (tilt (s.card-r) v l s f) (tilt (s.card-r) v l s f) ≤
      O*dot (layer v s) f f := by
  let p := s.card-r
  let T := fun g X => O*g X - tilt p r l s (tilt p v l s g) X
  have he (g h : Finset α → ℝ) :
      dot (layer v s) (T g) h = O*dot (layer v s) g h -
        dot (layer r s) (tilt p v l s h) (tilt p v l s g) := by
    unfold T
    rw [sub,scale,adj_tilt]
  rw [← sub_nonneg]
  change 0 ≤ _-dot _ (tilt p v l s f) (tilt p v l s f)
  rw [← he]
  refine psd T ?_ ?_ f (Van.centered hf)
  · intro g h
    rw [he,he,comm _ g h,comm (layer r s)]
  intro j hj hj' g hg
  refine ⟨_,sub_nonneg.mpr (t.bound hv room hj hj'),
    hg.lead (fun i => O-tone s.card r v l i) ?_⟩
  intro B hB hc
  have w : Van s r j (tilt p v l s g) := by
    intro C hC hd
    rw [lead_tilt (by omega) (by omega) hg hC hd.le room,hg C hC hd,mul_zero]
  unfold T
  rw [sub,scale,lead_tilt (by omega) (by omega) w hB hc (by omega),
    lead_tilt (by omega) (by omega) hg hB hc room,sub_mul,tone,
    show s.card-p = r by omega]
  ring
end Erdos1020.FixedLayer.Score
end
end

-- Erdos1020General.FixedLayerScoreAway
section
open Finset EMC EMC.Spec Erdos1020.K5M2
noncomputable section
namespace Erdos1020.FixedLayer.Score
open Slice
variable {n q m s t a j d : ℕ} {M T X Y : Row n} {G : Family n} {H f : Row n → ℝ} {c : ℝ}
def refusal (m t : ℕ) (M : Row n) (G : Family n) := exclude (m*t-1) M G
def testOff (m t : ℕ) (M T : Row n) (G : Family n) (H : Row n → ℝ) (X : Row n) :=
  Score m t (K t T (refusal m t M G) X)
    (K (t-1) T (refusal m t M (Positives H)) X)
theorem Frame.off_top (p : Frame m (t+1) M T) (o : Pair (m+1) (t+1) G H)
    (ls : LSStatement m t) (hx : X ∈ layer (t+1) T) (ok : X ∈ G) :
    lowWeight m t ≤ testOff m t M T G H X := by
  classical
  have hm := p.hm
  have ht := p.hr
  have ⟨sub,sz⟩ := mem_powersetCard.mp hx
  have pop : (T \ X).card = m*t-1 := by
    rw [card_sdiff_of_subset sub,sz,p.pop,Nat.add_sub_cancel,Nat.succ_mul]
    omega
  have sep := p.order.disjoint
  have ux : Disjoint X (M ∪ (T \ X)) :=
    disjoint_union_right.mpr ⟨(sep.mono_right sub).symm,
      disjoint_left.mpr fun _ a b => (mem_sdiff.mp b).2 a⟩
  rw [testOff,K,K,refusal,refusal,← pop]
  apply selector (by omega) (by omega) pop p.size (sep.mono_right sdiff_subset)
    ls (completes_support o.pos_sub)
  rintro A ha subA ⟨L,inc,card,pair⟩
  apply (mem_filter.mp (o.pos_sub ha)).2.2
  rw [Nat.add_sub_cancel,← Nat.sub_add_cancel (by omega : 1 ≤ m)]
  apply Rigidity.matching_insert (F := G.filter fun B => Disjoint B A) (a := X) (mem_filter.mpr ⟨ok,ux.mono_right subA⟩)
    (card_pos.mp (by omega))
  refine ⟨L,fun B hb => ?_,card,pair⟩
  obtain ⟨good,d,out⟩ := mem_filter.mp (inc hb)
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨good,d⟩,(ux.mono_right out).symm⟩
theorem Frame.off_bottom (p : Frame m (t+1) M T) (o : Pair (m+1) (t+1) G H)
    (ls : LSStatement m t) (hy : Y ∈ layer t T) (ok : 0 < H Y) :
    lowWeight m t ≤ testOff m t M T G H Y := by
  have ⟨sub,sz⟩ := mem_powersetCard.mp hy
  have room := p.room
  have a : (T \ Y).card = T.card-t := by rw [card_sdiff_of_subset sub,sz]
  have z : 1+t ≤ (T \ Y).card := by omega
  have e : 1+(t-1) ≤ (T \ Y).card := by omega
  have ne := powersetCard_nonempty.mpr (show 1 ≤ (T \ Y).card by omega)
  rw [testOff,K,K,← avg_disj_marginal _ 1 t z,← avg_disj_marginal _ 1 (t-1) e,
    Score,← avg_mul_left,← avg_mul_left,← avg_add]
  nth_rw 1 [← avg_const ne (lowWeight m t)]
  refine avg_mono fun I hi => ?_
  obtain ⟨si,ci⟩ := mem_powersetCard.mp hi
  obtain ⟨i,rfl⟩ := card_eq_one.mp ci
  obtain ⟨it,iy⟩ := mem_sdiff.mp (si (mem_singleton_self i))
  have g : insert i Y ∈ layer (t+1) T :=
    mem_powersetCard.mpr ⟨insert_subset it sub,by rw [card_insert_of_notMem iy,sz]⟩
  have eq : (T \ Y) \ {i} = T \ insert i Y := by ext j; simp; tauto
  rw [eq]
  exact p.off_top o ls g (o.insert ok iy)
theorem refusal_nn (m t : ℕ) (M : Row n) (G : Family n) (X : Row n) :
    0 ≤ refusal m t M G X := (response_bounds _ _ _ _).1
theorem secant_power {u z l v : ℝ} (hd : d=1 ∨ d=2)
    (u0 : 0 ≤ u) (l0 : 0 ≤ l) (v0 : 0 ≤ v) (sz : l+v=1)
    (h : u ≤ l*z+v) : u^d ≤ l*z^d+v := by
  rcases hd with rfl | rfl
  · simpa only [pow_one] using h
  have p := mul_nonneg (mul_nonneg l0 v0) (sq_nonneg (z-1))
  refine (pow_le_pow_left₀ u0 h 2).trans ?_
  linarith only [p,congrArg (· * (l*z^2+v)) sz]
theorem response_power (hm : 2 ≤ m) (room : m-1+j ≤ q)
    (hd : d=1 ∨ d=2) (ha : a ≤ m)
    (upper : endpoint q j (m-1)^d ≤ c) (lower : 1 ≤ (m:ℝ)*c) :
    response q m j a ^ d ≤ ((m:ℝ)-a)*c := by
  rcases ha.eq_or_lt with rfl | lt
  · rw [response,ite_eq_left rfl,sub_self,zero_mul,zero_pow (by omega : d ≠ 0)]
  have l : a ≤ m-1 := by omega
  have p : 0 < (m:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < m by omega))
  have v := response_line l room (show m-1 < m by omega)
  rw [Nat.cast_sub (by omega : 1 ≤ m),Nat.cast_one] at v
  let r := (a:ℝ)/(m-1)
  have r0 : 0 ≤ r := by unfold r; positivity
  have r1 : r ≤ 1 := (div_le_one p).mpr (by
    linarith only [show (a:ℝ)+1 ≤ m by exact_mod_cast lt])
  have e : r*((m:ℝ)-1)=a := div_mul_cancel₀ _ p.ne'
  have h : response q m j a ≤ r*endpoint q j (m-1) + (1-r) := by
    apply le_of_mul_le_mul_left _ p
    linarith only [v,e,congrArg (· * endpoint q j (m-1)) e]
  have z := secant_power hd (response_bounds _ _ _ _).1 r0 (sub_nonneg.mpr r1) (by ring) h
  linarith only [z,mul_le_mul_of_nonneg_left upper r0,
    mul_le_mul_of_nonneg_left lower (sub_nonneg.mpr r1),congrArg (· * c) e]
theorem refusal_bound (hm : 2 ≤ m) (t : ℕ) (sz : M.card=m)
    (room : m-1+X.card ≤ m*t-1) (hd : d=1 ∨ d=2)
    (upper : endpoint (m*t-1) X.card (m-1)^d ≤ c) (lower : 1 ≤ (m:ℝ)*c)
    (df : ∀ Y, f Y ≤ ind G Y) :
    refusal m t M G X ^ d ≤ (m:ℝ)*c*failed M f X := by
  have ne : 0 < (m:ℝ) := by positivity
  have v : (accepts M G X).card ≤ m := (card_filter_le _ _).trans_eq sz
  have g : failed M (ind G) X ≤ failed M f X :=
    avg_mono fun i _ => sub_le_sub_left (df _) _
  have c0 : 0 ≤ c := le_of_mul_le_mul_left (by rw [mul_zero]; linarith only [lower]) ne
  refine le_trans ?_ (mul_le_mul_of_nonneg_left g (by positivity : 0 ≤ (m:ℝ)*c))
  rw [failed_ind (by omega),refusal,exclude,sz]
  refine (response_power hm room hd v upper lower).trans_eq ?_
  field_simp
theorem refusal_moment (hm : 2 ≤ m) (t : ℕ) (sz : M.card=m)
    (room : m-1+(s-1) ≤ m*t-1) (hd : d=1 ∨ d=2)
    (upper : endpoint (m*t-1) (s-1) (m-1)^d ≤ c) (lower : 1 ≤ (m:ℝ)*c)
    (df : ∀ Y, f Y ≤ ind G Y) (T : Row n) :
    avg (layer (s-1) T) (fun X => refusal m t M G X ^ d) ≤ (m:ℝ)*c*single s M f T := by
  rw [single_mean,← avg_mul_left]
  refine avg_mono fun X hx => ?_
  have eq := (mem_powersetCard.mp hx).2
  exact refusal_bound hm t sz (by omega) hd (by rw [eq]; exact upper) lower df
end Erdos1020.FixedLayer.Score
end
end

-- Erdos1020General.FixedLayerScoreTwin
section
open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.FixedLayer.Score
open Slice
variable {n q m t r v d : ℕ} {M T X Y : Row n} {G : Family n} {H f g : Row n → ℝ}
  {l O : ℝ}
theorem avg_cauchy (S : Finset (Row n)) (f g : Row n → ℝ) :
    (dot S f g)^2 ≤ dot S f f*dot S g g := by
  have p : 0 ≤ dot S f f := nonneg _ _
  rcases p.eq_or_lt with e | e
  · rw [dot_zero _ f g e.symm,← e]
    norm_num
  let a := dot S f f
  let b := dot S f g
  have q : 0 ≤ dot S (fun X => a*g X-b*f X) (fun X => a*g X-b*f X) := nonneg _ _
  have t : dot S (fun X => a*g X-b*f X) (fun X => a*g X-b*f X) =
      a^2*dot S g g-2*a*b*dot S f g+b^2*dot S f f := by
    simp only [dot,← avg_mul_left,← avg_add,← avg_sub]
    exact avg_congr fun X _ => by ring
  rw [t] at q
  unfold a b at q
  apply le_of_mul_le_mul_left _ e
  linarith only [q]
theorem K_nn (h : ∀ X, 0 ≤ f X) (r : ℕ) (T X : Row n) : 0 ≤ K r T f X :=
  div_nonneg (sum_nonneg fun _ _ => h _) (Nat.cast_nonneg _)
theorem avg_nn (S : Finset (Row n)) (h : ∀ X, 0 ≤ f X) : 0 ≤ avg S f :=
  div_nonneg (sum_nonneg fun _ _ => h _) (Nat.cast_nonneg _)
theorem Tone.test (t : Tone T.card r v l O) (o0 : 0 ≤ O) (hv : v ≤ r) (room : r+v ≤ T.card)
    (f0 : ∀ X, 0 ≤ f X) (hg : ∀ X, 0 ≤ g X ∧ g X ≤ 1) :
    ∃ c : ℝ, dot (layer r T) g (K v T f) ≤
        avg (layer r T) g*((1+l)*avg (layer v T) f)+c ∧
      c^2 ≤ avg (layer r T) g*(O*avg (layer v T) (fun X => f X^2)) := by
  let a := avg (layer v T) f
  let h := fun X => f X-a
  have nv := powersetCard_nonempty.mpr (by omega : v ≤ T.card)
  have h0 : avg (layer v T) h = 0 := by
    unfold h
    rw [avg_sub,avg_const nv]
    exact sub_self a
  have n0 := t.norm hv room h0
  have size : dot (layer v T) h h ≤ avg (layer v T) (fun X => f X^2) := by
    have e : dot (layer v T) h h = avg (layer v T) (fun X => f X^2)-a^2 := by
      have e1 : dot (layer v T) h h =
          avg (layer v T) (fun X => f X^2-(2*a*f X-a^2)) :=
        avg_congr fun X _ => by unfold h; ring
      rw [e1,avg_sub,avg_sub,avg_mul_left,avg_const nv]
      change _-(2*a*a-a^2)=_
      ring
    rw [e]
    linarith only [sq_nonneg a]
  refine ⟨dot (layer r T) g (tilt (T.card-r) v l T h),?_,?_⟩
  · have e (X) (hx : X ∈ layer r T) :
        g X*K v T f X ≤ g X*((1+l)*a)+g X*tilt (T.card-r) v l T h X := by
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (hg X).1
      have cX := (mem_powersetCard.mp hx).2
      have sX := (mem_powersetCard.mp hx).1
      have n1 := powersetCard_nonempty.mpr (show v ≤ (T \ X).card by
        rw [card_sdiff_of_subset sX]; omega)
      have n2 := powersetCard_nonempty.mpr (show v ≤ X.card by omega)
      have k1 : K v T h X = K v T f X-a := by
        unfold h
        rw [K,avg_sub,avg_const n1,K]
      have k2 : K (T.card-r) T (K v T h) X = avg (layer v X) f-a := by
        rw [K_compl (by omega) v h hx]
        unfold h
        rw [avg_sub,avg_const n2]
      rw [tilt,k1,k2]
      linarith only [mul_nonneg t.nonneg (avg_nn (layer v X) f0)]
    refine (avg_mono e).trans_eq ?_
    rw [avg_add]
    refine congrArg₂ (· + ·) ?_ rfl
    simp only [mul_comm (g _),avg_mul_left]
    exact mul_comm _ _
  refine (avg_cauchy _ _ _).trans ?_
  refine mul_le_mul ?_ (n0.trans (mul_le_mul_of_nonneg_left size o0)) (Spec.nonneg _ _)
    (avg_nn _ fun X => (hg X).1)
  exact avg_mono fun X _ => mul_le_of_le_one_left (hg X).1 (hg X).2
structure Twin (n t : ℕ) (β v₀ v₁ T₀ T₁ C₀ C₁ D₀ D₁ l₀ l₁ O₀ O₁ A a₀ a₁ z : ℝ) : Prop where
  upper : Tone n (t+1) t l₀ O₀
  lower : Tone n (t+1) (t-1) l₁ O₁
  o₀ : 0 ≤ O₀
  o₁ : 0 ≤ O₁
  a₀_nn : 0 ≤ a₀
  a₁_nn : 0 ≤ a₁
  z_nn : 0 ≤ z
  A_nn : 0 ≤ A
  mean₀ : v₀*((1+l₀)*C₀) ≤ A*T₀
  mean₁ : v₁*((1+l₁)*C₁) ≤ A*T₁
  size₀ : v₀^2*(O₀*D₀) ≤ a₀*T₀
  size₁ : v₁^2*(O₁*D₁) ≤ a₁*T₁
  total : a₀+a₁ ≤ z^2
theorem add_sq_le {p s a b x y : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) (x0 : 0 ≤ x) (y0 : 0 ≤ y)
    (h : p^2 ≤ a*x) (k : s^2 ≤ b*y) : (p+s)^2 ≤ (a+b)*(x+y) := by
  have c : 2*(p*s) ≤ a*y+b*x := by
    apply le_of_sq_le_sq _ (by positivity)
    have e := mul_le_mul h k (sq_nonneg s) (mul_nonneg a0 x0)
    linarith only [e,sq_nonneg (a*y-b*x)]
  linarith only [c,h,k]
theorem Twin.bound {β v₀ v₁ T₀ T₁ C₀ C₁ D₀ D₁ l₀ l₁ O₀ O₁ A a₀ a₁ z t₀ t₁ w : ℝ}
    {f₀ f₁ : Row n → ℝ}
    (p : Twin T.card t β v₀ v₁ T₀ T₁ C₀ C₁ D₀ D₁ l₀ l₁ O₀ O₁ A a₀ a₁ z)
    (room : 2*t+1 ≤ T.card) (v0 : 0 ≤ v₀) (v1 : 0 ≤ v₁) (T0 : 0 ≤ T₀) (T1 : 0 ≤ T₁)
    (s0 : 0 ≤ t₀) (s1 : 0 ≤ t₁)
    (nn₀ : ∀ X, 0 ≤ f₀ X) (nn₁ : ∀ X, 0 ≤ f₁ X) (hg : ∀ X, 0 ≤ g X ∧ g X ≤ 1)
    (test : ∀ X ∈ layer (t+1) T, g X ≠ 0 → β ≤ v₀*K t T f₀ X+v₁*K (t-1) T f₁ X)
    (m₀ : avg (layer t T) f₀ ≤ C₀*t₀) (m₁ : avg (layer (t-1) T) f₁ ≤ C₁*t₁)
    (n₀ : avg (layer t T) (fun X => f₀ X^2) ≤ D₀*t₀)
    (n₁ : avg (layer (t-1) T) (fun X => f₁ X^2) ≤ D₁*t₁)
    (cost : T₀*t₀+T₁*t₁ ≤ w) (wu : w ≤ avg (layer (t+1) T) g) (wp : 0 < w) :
    β ≤ A*w+z := by
  let u := avg (layer (t+1) T) g
  have u0 : 0 < u := wp.trans_le wu
  obtain ⟨c₀,b₀,e₀⟩ := p.upper.test p.o₀ (by omega) (by omega) nn₀ hg
  obtain ⟨c₁,b₁,e₁⟩ := p.lower.test p.o₁ (by omega) (by omega) nn₁ hg
  have all : β*u ≤ v₀*dot (layer (t+1) T) g (K t T f₀)+
      v₁*dot (layer (t+1) T) g (K (t-1) T f₁) := by
    simp only [u,dot,← avg_mul_left,← avg_add]
    refine avg_mono fun X hx => ?_
    by_cases h : g X = 0
    · simp [h]
    have := mul_le_mul_of_nonneg_left (test X hx h) (hg X).1
    linarith only [this]
  have q₀ : (v₀*c₀)^2 ≤ a₀*(u*(T₀*t₀)) := by
    have h := mul_le_mul_of_nonneg_left
      (e₀.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left n₀ p.o₀) u0.le))
      (sq_nonneg v₀)
    have k := mul_le_mul_of_nonneg_right p.size₀ (mul_nonneg u0.le s0)
    linarith only [h,k]
  have q₁ : (v₁*c₁)^2 ≤ a₁*(u*(T₁*t₁)) := by
    have h := mul_le_mul_of_nonneg_left
      (e₁.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left n₁ p.o₁) u0.le))
      (sq_nonneg v₁)
    have k := mul_le_mul_of_nonneg_right p.size₁ (mul_nonneg u0.le s1)
    linarith only [h,k]
  have s := add_sq_le p.a₀_nn p.a₁_nn (by positivity) (by positivity) q₀ q₁
  have s' : v₀*c₀+v₁*c₁ ≤ z*u := by
    refine le_of_sq_le_sq ?_ (mul_nonneg p.z_nn u0.le)
    refine s.trans ?_
    have c : u*(T₀*t₀)+u*(T₁*t₁) ≤ u*u := by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (cost.trans wu) u0.le
    refine (mul_le_mul p.total c (by positivity) (sq_nonneg z)).trans_eq (by ring)
  have k₀ := mul_le_mul_of_nonneg_left b₀ v0
  have k₁ := mul_le_mul_of_nonneg_left b₁ v1
  have r₀ := mul_le_mul_of_nonneg_left m₀
    (mul_nonneg v0 (mul_nonneg u0.le (by linarith only [p.upper.nonneg] : 0 ≤ 1+l₀)))
  have r₁ := mul_le_mul_of_nonneg_left m₁
    (mul_nonneg v1 (mul_nonneg u0.le (by linarith only [p.lower.nonneg] : 0 ≤ 1+l₁)))
  have h₀ := mul_le_mul_of_nonneg_right p.mean₀ (mul_nonneg u0.le s0)
  have h₁ := mul_le_mul_of_nonneg_right p.mean₁ (mul_nonneg u0.le s1)
  have c := mul_le_mul_of_nonneg_left cost (mul_nonneg p.A_nn u0.le)
  apply le_of_mul_le_mul_right _ u0
  change _ ≤ v₀*(u*_+c₀) at k₀
  change _ ≤ v₁*(u*_+c₁) at k₁
  linarith only [all,s',k₀,k₁,r₀,r₁,h₀,h₁,c]
def endCap (m : ℕ) (D : ℝ) := (m:ℝ)*max D (1/(m:ℝ))
theorem Frame.two_rank (p : Frame m (t+1) M T) (o : Balanced (m+1) (t+1) G H)
    (hit : ∃ X ∈ G, X ⊆ T) (ls : LSStatement m t) {l₀ l₁ O₀ O₁ A a₀ a₁ z : ℝ}
    (c : Twin ((m+1)*t) t (lowWeight m t) (upWeight m t) (lowWeight m t)
      (price (m+1) (t+1)*lowerFail (m+1) (t+1))
      (retention m (t+1)*lowerFail (m+1) (t+1))
      (endCap m (Slice.failure m t)) (endCap m (lowerFail m t))
      (endCap m (Slice.failure m t^2)) (endCap m (lowerFail m t^2))
      l₀ l₁ O₀ O₁ A a₀ a₁ z) :
    lowWeight m t ≤ A*mass m (t+1) G H T+z := by
  have hm := p.hm
  have hr := p.hr
  have u : 2 ≤ t := by omega
  have k2 : 2 ≤ m+1 := by omega
  have pop : T.card = (m+1)*t := p.pop
  have z0 : 0 < (m:ℝ) := by positivity
  have mt : m+t ≤ m*t := by
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hm
    obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le u
    ring_nf
    omega
  have g : m-1+t ≤ m*t-1 := by omega
  have a (v : ℝ) : 1 ≤ (m:ℝ)*max v (1/(m:ℝ)) := by
    exact (by rw [mul_one_div,div_self z0.ne'] : 1 ≤ (m:ℝ)*(1/(m:ℝ))).trans
      (mul_le_mul_of_nonneg_left (le_max_right _ _) z0.le)
  have f (d : ℕ) (hd : d=1 ∨ d=2) := refusal_moment (s := t+1) (G := G) (f := ind G) hm t p.size
    g hd (le_max_left (Slice.failure m t^d) (1/(m:ℝ))) (a _) (fun _ => le_rfl) T
  have h (d : ℕ) (hd : d=1 ∨ d=2) := refusal_moment (s := t) hm t p.size (by omega) hd
    (by rw [endpoint_lower hm u]; exact le_max_left (lowerFail m t^d) (1/(m:ℝ)))
    (a (lowerFail m t^d)) o.dom T
  have f1 := f 1 (.inl rfl)
  have h1 := h 1 (.inl rfl)
  simp only [pow_one] at f1 h1
  have nn (s : ℕ) (f : Row n → ℝ) (r : ∀ X, 0 ≤ f X ∧ f X ≤ 1) : 0 ≤ single s M f T := by
    rw [single_mean]
    exact (avg_range fun X _ => failed_range r M X).1
  rw [← pop] at c
  refine c.bound (g := ind G) (f₀ := refusal m t M G) (f₁ := refusal m t M (Positives H))
    (by rw [pop]; nlinarith only [hm,u]) (up_nonneg hm u) (low_pos hm u).le ?_ ?_
    (nn (t+1) _ (ind_range G)) (nn t _ o.range) (refusal_nn m t M G) (refusal_nn m t M _)
    (ind_range G) ?_ f1 h1 (f 2 (.inr rfl)) (h 2 (.inr rfl)) ?_ ?_ (p.mass_pos o.toPair hit)
  · exact mul_nonneg (price_pos k2 (by omega)).le (lower_pos k2 (by omega)).le
  · refine mul_nonneg ?_ (lower_pos k2 (by omega)).le
    have : (1:ℝ) ≤ (t+1:ℕ) := by exact_mod_cast (by omega : 1 ≤ t+1)
    have : 0 ≤ (m:ℝ)*(((t+1:ℕ):ℝ)-1) := mul_nonneg z0.le (by linarith)
    unfold retention
    exact div_nonneg this (by linarith)
  · intro X hx pos
    have ok : X ∈ G := by
      by_contra miss
      simp [ind,miss] at pos
    exact p.off_top o.toPair ls hx ok
  · exact p.singletons o
  exact avg_mono fun X hx => (p.gain_range o.toPair hx).2
end Erdos1020.FixedLayer.Score
end
end

-- Erdos1020General.FixedLayerScoreFew
section
open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.FixedLayer.Score
open Slice Box
variable {n m r t v : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}
def opP (n r v : ℝ) := √(r*v/((n-r)*(n-v)))
def opH (n r v : ℝ) := √((r-1)*(v-1)/((n-r-1)*(n-v-1)))
def opK (n r v : ℝ) := opP n r v*opH n r v
def opJ (n r v : ℝ) := opK n r v*((n-r)/r*((n-r-1)/(r-1)))
def opL (n r v : ℝ) := (opP n r v-opK n r v)/((n-r)/r*opP n r v+opJ n r v)
def opO (n r v : ℝ) := opK n r v+opL n r v*opJ n r v
theorem ratio_forms {a b : ℕ} (ha : 1 ≤ a) (hb : 2 ≤ b) :
    ratio a b 1 = (a:ℝ)/b ∧ ratio a b 2 = (a:ℝ)*(a-1)/(b*(b-1)) := by
  have f (k : ℕ) (hk : 1 ≤ k) : ((k.descFactorial 1:ℕ):ℝ) = k ∧
      ((k.descFactorial 2:ℕ):ℝ) = k*(k-1) := by
    simp only [Nat.descFactorial_succ,Nat.descFactorial_zero,Nat.cast_mul,Nat.sub_zero,
      Nat.cast_sub hk,Nat.cast_one]
    refine ⟨?_,?_⟩ <;> ring
  unfold ratio
  rw [(f a ha).1,(f a ha).2,(f b (by omega)).1,(f b (by omega)).2]
  exact ⟨rfl,rfl⟩
theorem tone_of (hr : 2 ≤ r) (hv : 1 ≤ v) (a : r+2 ≤ n) (b : v+2 ≤ n) (h1 : opH n r v ≤ 1) :
    Tone n r v (opL n r v) (opO n r v^2) := by
  have r2 : (2:ℝ) ≤ r := by exact_mod_cast hr
  have v1 : (1:ℝ) ≤ v := by exact_mod_cast hv
  have a' : (r:ℝ)+2 ≤ n := by exact_mod_cast a
  have b' : (v:ℝ)+2 ≤ n := by exact_mod_cast b
  have r0 : (0:ℝ) < r := by linarith
  have r1 : (0:ℝ) < r-1 := by linarith
  have v0 : (0:ℝ) < v := by linarith
  have v1' : (0:ℝ) ≤ v-1 := by linarith
  have s0 : (0:ℝ) < n-r := by linarith
  have s1 : (0:ℝ) < n-r-1 := by linarith
  have w0 : (0:ℝ) < n-v := by linarith
  have w1 : (0:ℝ) < n-v-1 := by linarith
  have p0 : 0 < opP n r v := Real.sqrt_pos.mpr (by positivity)
  have pp : opP n r v^2 = r*v/((n-r)*(n-v)) := Real.sq_sqrt (by positivity)
  have h0 : 0 ≤ opH n r v := Real.sqrt_nonneg _
  have hh : opH n r v^2 = (r-1)*(v-1)/((n-r-1)*(n-v-1)) := Real.sq_sqrt (by positivity)
  have k0 : 0 ≤ opK n r v := mul_nonneg p0.le h0
  have kk : opK n r v^2 = r*v/((n-r)*(n-v))*((r-1)*(v-1)/((n-r-1)*(n-v-1))) := by
    rw [opK,mul_pow,pp,hh]
  have j0 : 0 ≤ opJ n r v := mul_nonneg k0 (by positivity)
  have d0 : 0 < (n-r)/r*opP n r v+opJ n r v := add_pos_of_pos_of_nonneg (by positivity) j0
  have l0 : 0 ≤ opL n r v := by
    refine div_nonneg (sub_nonneg.mpr ?_) d0.le
    exact mul_le_of_le_one_right p0.le h1
  have same : opP n r v-opL n r v*((n-r)/r*opP n r v) = opO n r v := by
    have := div_mul_cancel₀ (opP n r v-opK n r v) d0.ne'
    unfold opO
    unfold opL
    linear_combination -this
  have nr : ((n-r:ℕ):ℝ) = n-r := Nat.cast_sub (by omega)
  have nv : ((n-v:ℕ):ℝ) = n-v := Nat.cast_sub (by omega)
  obtain ⟨q1,q2⟩ := ratio_forms (a := r) (b := n-v) (by omega) (by omega)
  obtain ⟨q3,q4⟩ := ratio_forms (a := v) (b := n-r) (by omega) (by omega)
  obtain ⟨q5,q6⟩ := ratio_forms (a := v) (b := n-v) (by omega) (by omega)
  obtain ⟨q7,q8⟩ := ratio_forms (a := v) (b := r) (by omega) (by omega)
  obtain ⟨q9,q10⟩ := ratio_forms (a := n-r) (b := n-v) (by omega) (by omega)
  rw [nr] at *
  rw [nv] at *
  have oo : opO n r v = opK n r v*(1+opL n r v*((n-r)/r*((n-r-1)/(r-1)))) := by
    unfold opO opJ; ring
  generalize opL n r v = l at *
  refine ⟨l0,le_of_eq ?_,le_of_eq ?_⟩
  · rw [← same,q1,q3,q5,q7,q9]
    have e : (opP n r v-l*((n-r)/r*opP n r v))^2 = opP n r v^2*(1-l*((n-r)/r))^2 := by ring
    rw [e,pp]
    field_simp
    ring
  · rw [oo,mul_pow,kk,q2,q4,q6,q8,q10]
    field_simp
    ring
theorem op_units {n r v : ℝ} (r0 : 0 < r) :
    opP n r v = √(v/r/((n/r-1)*(n/r-v/r))) ∧
    opH n r v = √((1-1/r)*(v/r-1/r)/((n/r-1-1/r)*(n/r-v/r-1/r))) ∧
    opJ n r v = opK n r v*((n/r-1)*(n/r-1-1/r)/(1-1/r)) := by
  have e1 : n/r-1 = (n-r)/r := by field_simp
  have e2 : n/r-v/r = (n-v)/r := by ring
  have e3 : (n-r)/r-1/r = (n-r-1)/r := by ring
  have e4 : (n-v)/r-1/r = (n-v-1)/r := by ring
  have e5 : 1-1/r = (r-1)/r := by field_simp
  have e6 : v/r-1/r = (v-1)/r := by ring
  rw [e1,e2,e3,e4,e5,e6]
  refine ⟨?_,?_,?_⟩
  · unfold opP; congr 1; field_simp
  · unfold opH; congr 1; field_simp
  · unfold opJ; congr 1; field_simp
def fewRest (m r : ℕ) : ℕ → ℝ
  | 0 => outer m r/r
  | 1 => outer m r/r-1
  | 2 => lowWeight m (r-1)
  | 3 => price (m+1) r*lowerFail (m+1) r
  | 4 => retention m r*lowerFail (m+1) r
  | 5 => Slice.failure m (r-1)
  | 6 => opP (outer m r) r ((r:ℝ)-1)
  | 7 => opH (outer m r) r ((r:ℝ)-1)
  | 8 => opK (outer m r) r ((r:ℝ)-1)
  | 9 => opJ (outer m r) r ((r:ℝ)-1)
  | 10 => opL (outer m r) r ((r:ℝ)-1)
  | 11 => opO (outer m r) r ((r:ℝ)-1)
  | 12 => opP (outer m r) r ((r:ℝ)-2)
  | 13 => opH (outer m r) r ((r:ℝ)-2)
  | 14 => opK (outer m r) r ((r:ℝ)-2)
  | 15 => opJ (outer m r) r ((r:ℝ)-2)
  | 16 => opL (outer m r) r ((r:ℝ)-2)
  | 17 => opO (outer m r) r ((r:ℝ)-2)
  | _ => 0
theorem few_valid (hm : 2 ≤ m) (hr : 3 ≤ r) :
    Valid (basic m r (fewRest m r)) 7 few := by
  refine valid_append _ _ _ (base_valid hm hr _) ?_
  change Valid _ 28 P.Few.steps
  have mp : (0:ℝ) < m := by positivity
  have rp : (3:ℝ) ≤ r := by exact_mod_cast hr
  have r0 : (0:ℝ) < r := by linarith
  have r1 : (0:ℝ) < r-1 := by linarith
  have v1 : ((r:ℝ)-1)/r = 1-1/(r:ℝ) := by field_simp
  have v2 : ((r:ℝ)-2)/r = 1-1/(r:ℝ)-1/(r:ℝ) := by field_simp; ring
  have cast : ((r-1:ℕ):ℝ) = r-1 := by rw [Nat.cast_sub (by omega),Nat.cast_one]
  obtain ⟨p1,h1,j1⟩ := op_units (n := outer m r) (v := (r:ℝ)-1) r0
  obtain ⟨p2,h2,j2⟩ := op_units (n := outer m r) (v := (r:ℝ)-2) r0
  rw [v1] at p1 h1
  rw [v2] at p2 h2
  have s1 : (outer m r-r)/r = outer m r/r-1 := by field_simp
  have f := fail_eq hm (by omega : 2 ≤ r-1)
  have E0 := lower_pos (by omega : 2 ≤ m+1) (by omega : 2 ≤ r)
  refine ⟨ok_one ?_,ok_one ?_,ok_one ?_,ok_one ?_,ok_one ?_,ok_one ?_,ok_one ?_,ok_one ?_,
    ok_one ?_,ok_one ?_,ok_one ?_,ok_one ?_,ok_one ?_,ok_one ?_,ok_one ?_,ok_one ?_,ok_one ?_,
    ok_one ?_,trivial⟩ <;> simp only [real_add,real_sub,real_mul,real_div,real_sqrt,real_var,real_one,real_two,basic] <;> simp only [fewRest]
  · unfold outer; field_simp
  · have w := weight_form hm (by omega : 2 ≤ r-1)
    have ψ1 := lower_lt hm (by omega : 2 ≤ r-1)
    have ψ0 := lower_pos hm (by omega : 2 ≤ r-1)
    rw [cast] at w
    have y1 : 1/(r:ℝ) ≤ 1/3 := one_div_le_one_div_of_le (by norm_num) rp
    have y0 : 0 < 1/(r:ℝ) := by positivity
    have pos : 0 < 1-1/(r:ℝ)-1/(r:ℝ)*lowerFail m (r-1) := by
      have := mul_le_mul_of_nonneg_left ψ1.le y0.le
      linarith only [this,y1]
    rw [eq_div_iff pos.ne']
    have u : 1/((r:ℝ)-1)*(1-1/(r:ℝ)) = 1/(r:ℝ) := by field_simp
    linear_combination (1-1/(r:ℝ))*w+(lowWeight m (r-1)-1)*lowerFail m (r-1)*u
  · have a := price_eq (by omega : 2 ≤ m+1) (by omega : 2 ≤ r)
    rw [fail_eq (by omega) (by omega)] at a
    rw [eq_div_iff (by rw [← v1]; positivity)]
    linarith only [a]
  · unfold retention
    field_simp
  · rw [f,cast]
    field_simp
    ring
  · exact p1
  · exact h1
  · rfl
  · exact j1
  · unfold opL; rw [s1]
  · rfl
  · exact p2
  · exact h2
  · rfl
  · exact j2
  · unfold opL; rw [s1]
  · rfl
theorem cap_form (hm : 2 ≤ m) (D : ℝ) : endCap m D = max 1 (D/(1/(m:ℝ))) := by
  have mp : (0:ℝ) < m := by positivity
  rw [endCap,mul_max_of_nonneg _ _ mp.le,max_comm]
  congr 1 <;> field_simp
theorem few_gain (p : Frame m r M T) (o : Balanced (m+1) r G H)
    (hit : ∃ X ∈ G, X ⊆ T) (ls : LSStatement m (r-1))
    (c : Pass m r (fewRest m r) P.Few.checks) : need m r < mass m r G H T := by
  have hm := p.hm
  have hr := p.hr
  obtain ⟨n1,_,_,_,big⟩ := outer_nat hm hr
  unfold Pass P.Few.checks at c
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true] at c
  obtain ⟨c1,c2,c3⟩ := c
  simp only [real_add,real_sub,real_mul,real_div,real_max,real_sqrt,real_var,real_one,basic] at c1 c2 c3;
  simp only [fewRest] at c1 c2 c3
  obtain ⟨t,rfl⟩ : ∃ t, r = t+1 := ⟨r-1,by omega⟩
  have ht : 2 ≤ t := by omega
  rw [Nat.add_sub_cancel] at c3 ls n1
  have mt : 2*t ≤ m*t := Nat.mul_le_mul_right t hm
  have room : 3*t ≤ (m+1)*t := by
    have : (m+1)*t = m*t+t := by ring
    omega
  have e1 : ((t+1:ℕ):ℝ)-1 = t := by push_cast; ring
  have e2 : ((t+1:ℕ):ℝ)-2 = (t-1:ℕ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ t)]; push_cast; ring
  rw [e1] at c1 c3
  rw [e2] at c2 c3
  rw [← n1] at c1 c2 c3
  have t₀ := tone_of (n := (m+1)*t) (r := t+1) (v := t) (by omega) (by omega) (by omega)
    (by omega) (by linarith only [c1])
  have t₁ := tone_of (n := (m+1)*t) (r := t+1) (v := t-1) (by omega) (by omega) (by omega)
    (by omega) (by linarith only [c2])
  have k2 : 2 ≤ m+1 := by omega
  have E0 := lower_pos k2 (by omega : 2 ≤ t+1)
  have T0 : 0 < price (m+1) (t+1)*lowerFail (m+1) (t+1) :=
    mul_pos (price_pos k2 (by omega)) E0
  have T1 : 0 < retention m (t+1)*lowerFail (m+1) (t+1) := by
    refine mul_pos ?_ E0
    have mp : (0:ℝ) < m := by positivity
    have tp : (0:ℝ) < t := by positivity
    unfold retention
    rw [e1]
    positivity
  have v0 := up_nonneg hm ht
  have v1 := (low_pos hm ht).le
  have b (D : ℝ) : 1 ≤ endCap m D := by rw [cap_form hm]; exact le_max_left _ _
  change 0 < lowWeight m t-need m (t+1)*max
    (upWeight m t*((1+_)*max 1 (Slice.failure m t/(1/(m:ℝ))))/_)
    (_*((1+_)*max 1 (lowerFail m t/(1/(m:ℝ))))/_)-
    √(upWeight m t*upWeight m t*(_*_*max 1 (Slice.failure m t*Slice.failure m t/(1/(m:ℝ))))/_+
      _*_*(_*_*max 1 (lowerFail m t*lowerFail m t/(1/(m:ℝ))))/_) at c3
  rw [← cap_form hm,← cap_form hm,← cap_form hm,← cap_form hm] at c3
  generalize opL (((m+1)*t:ℕ):ℝ) ((t+1:ℕ):ℝ) (t:ℝ) = l₀ at *
  generalize opL (((m+1)*t:ℕ):ℝ) ((t+1:ℕ):ℝ) ((t-1:ℕ):ℝ) = l₁ at *
  generalize opO (((m+1)*t:ℕ):ℝ) ((t+1:ℕ):ℝ) (t:ℝ) = o₀ at *
  generalize opO (((m+1)*t:ℕ):ℝ) ((t+1:ℕ):ℝ) ((t-1:ℕ):ℝ) = o₁ at *
  have l0 := t₀.nonneg
  have l1 := t₁.nonneg
  have m0 : 0 ≤ upWeight m t*((1+l₀)*endCap m (Slice.failure m t)) :=
    mul_nonneg v0 (mul_nonneg (by linarith only [l0]) (zero_le_one.trans (b _)))
  have a0 : 0 ≤ upWeight m t*upWeight m t*(o₀*o₀*endCap m (Slice.failure m t*Slice.failure m t))/
      (price (m+1) (t+1)*lowerFail (m+1) (t+1)) :=
    div_nonneg (mul_nonneg (mul_self_nonneg _) (mul_nonneg (mul_self_nonneg _)
      (zero_le_one.trans (b _)))) T0.le
  have a1 : 0 ≤ lowWeight m t*lowWeight m t*(o₁*o₁*endCap m (lowerFail m t*lowerFail m t))/
      (retention m (t+1)*lowerFail (m+1) (t+1)) :=
    div_nonneg (mul_nonneg (mul_self_nonneg _) (mul_nonneg (mul_self_nonneg _)
      (zero_le_one.trans (b _)))) T1.le
  have A0 := (div_nonneg m0 T0.le).trans (le_max_left _
    (lowWeight m t*((1+l₁)*endCap m (lowerFail m t))/
      (retention m (t+1)*lowerFail (m+1) (t+1))))
  have f := p.two_rank o hit ls ⟨t₀,t₁,sq_nonneg _,sq_nonneg _,a0,a1,Real.sqrt_nonneg _,A0,
    (div_le_iff₀ T0).mp (le_max_left _ _),(div_le_iff₀ T1).mp (le_max_right _ _),
    le_of_eq ?_,le_of_eq ?_,root_sq _⟩
  · refine lt_of_mul_lt_mul_left ?_ A0
    linarith only [f,c3]
  · rw [div_mul_cancel₀ _ T0.ne']; ring_nf
  · rw [div_mul_cancel₀ _ T1.ne']; ring_nf
end Erdos1020.FixedLayer.Score
end
end

