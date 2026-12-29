import Mathlib

private theorem degSum {E V : Type} [DecidableEq V] (F : Finset E) (r : E → V) (A : Finset V) :
    (∑ x ∈ A, (F.filter fun e => r e = x).card) = (F.filter fun e => r e ∈ A).card := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  simp [Finset.sum_ite_eq]

private theorem cutBound {E V : Type} [DecidableEq V] (F : Finset E) (r c : E → V)
    (a b : V → ℕ) (X : Finset E) (hx : X ⊆ F)
    (hr : ∀ x, (X.filter fun e => r e = x).card ≤ a x)
    (hc : ∀ y, (X.filter fun e => c e = y).card ≤ b y) (A B : Finset V) :
    X.card ≤ (∑ x ∈ A, a x) + (∑ y ∈ B, b y) +
      (F.filter fun e => r e ∉ A ∧ c e ∉ B).card := by
  have ha := Finset.sum_le_sum (s := A) (fun i _ => hr i)
  have hb := Finset.sum_le_sum (s := B) (fun i _ => hc i)
  rw [degSum] at ha hb
  have hu := Finset.card_le_card (Finset.filter_subset_filter (fun e => r e ∉ A ∧ c e ∉ B) hx)
  refine le_trans ?_ (Nat.add_le_add (Nat.add_le_add ha hb) hu)
  simp only [Finset.card_filter, ← Finset.sum_add_distrib]
  change X.card ≤ _
  rw [show X.card = ∑ _ ∈ X, 1 from by simp]
  exact Finset.sum_le_sum fun i _ => by by_cases ha : r i ∈ A <;> by_cases hb : c i ∈ B <;> simp [ha,hb]

private theorem tightRow {E V : Type} [DecidableEq V] (F : Finset E) (r c : E → V)
    (a b : V → ℕ) (k : ℕ)
    (hl : ∀ A B : Finset V, k ≤ (∑ x ∈ A, a x) + (∑ y ∈ B, b y) +
      (F.filter fun e => r e ∉ A ∧ c e ∉ B).card)
    (ht : ∀ e ∈ F, ∃ A B : Finset V, r e ∉ A ∧ c e ∉ B ∧
      (∑ x ∈ A, a x) + (∑ y ∈ B, b y) +
      (F.filter fun e => r e ∉ A ∧ c e ∉ B).card = k)
    (x : V) : (F.filter fun e => r e = x).card ≤ a x := by
  classical
  let rest (A B : Finset V) := F.filter fun e => r e ∉ A ∧ c e ∉ B
  let cost (A B : Finset V) := (∑ u ∈ A, a u) + (∑ v ∈ B, b v) + (rest A B).card
  have merge (A B C D : Finset V) (h : cost A B = k) (h' : cost C D = k) :
      cost (A ∪ C) (B ∩ D) = k := by
    have hm : (rest (A ∪ C) (B ∩ D)).card + (rest (A ∩ C) (B ∪ D)).card ≤
        (rest A B).card + (rest C D).card := by
      simp only [rest, Finset.card_filter, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro e _
      by_cases hA : r e ∈ A <;> by_cases hC : r e ∈ C <;>
        by_cases hB : c e ∈ B <;> by_cases hD : c e ∈ D <;> simp [hA, hB, hC, hD]
    have hu := Finset.sum_union_inter (s₁ := A) (s₂ := C) (f := a)
    have hv := Finset.sum_union_inter (s₁ := B) (s₂ := D) (f := b)
    have h1 : k ≤ cost (A ∪ C) (B ∩ D) := hl _ _
    have h2 : k ≤ cost (A ∩ C) (B ∪ D) := hl _ _
    unfold cost at *
    omega
  let row := F.filter fun e => r e = x
  by_cases hrow : row.Nonempty
  · obtain ⟨e₀, he₀⟩ := hrow
    have all (S : Finset E) (hS : S ⊆ row) :
        ∃ A B, x ∉ A ∧ (∀ e ∈ S, c e ∉ B) ∧ cost A B = k := by
      induction S using Finset.induction_on with
      | empty =>
        obtain ⟨hF, he⟩ := Finset.mem_filter.mp he₀
        obtain ⟨A, B, ha, _, hab⟩ := ht e₀ hF
        exact ⟨A, B, he ▸ ha, by simp, hab⟩
      | insert e S _ ih =>
        obtain ⟨hF, he⟩ := Finset.mem_filter.mp (hS (Finset.mem_insert_self e S))
        obtain ⟨A, B, ha, hb, hab⟩ := ht e hF
        obtain ⟨C, D, hc, hd, hcd⟩ := ih (fun _ h => hS (Finset.mem_insert_of_mem h))
        refine ⟨A ∪ C, B ∩ D, ?_, ?_, merge A B C D hab hcd⟩
        · rw [← he] at hc ⊢
          simp [ha, hc]
        · intro f hf hmem
          rcases Finset.mem_insert.mp hf with rfl | hf
          · exact hb (Finset.mem_inter.mp hmem).1
          · exact hd f hf (Finset.mem_inter.mp hmem).2
    obtain ⟨A, B, ha, hb, hab⟩ := all row (Finset.Subset.refl _)
    have hsub : row ∪ rest (insert x A) B ⊆ rest A B := by
      intro e he
      rcases Finset.mem_union.mp he with h | h
      · obtain ⟨hf, hr⟩ := Finset.mem_filter.mp h
        exact Finset.mem_filter.mpr ⟨hf, hr ▸ ha, hb e h⟩
      · obtain ⟨hf, hr, hc⟩ := Finset.mem_filter.mp h
        exact Finset.mem_filter.mpr ⟨hf, fun h => hr (Finset.mem_insert_of_mem h), hc⟩
    have hdis : Disjoint row (rest (insert x A) B) := by
      refine Finset.disjoint_left.mpr ?_
      intro e h h'
      exact (Finset.mem_filter.mp h').2.1
        (Finset.mem_insert.mpr (Or.inl (Finset.mem_filter.mp h).2))
    have hcnt := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdis] at hcnt
    have hge : k ≤ cost (insert x A) B := hl _ _
    unfold cost at hab hge
    rw [Finset.sum_insert ha] at hge
    change row.card ≤ a x
    omega
  · change row.card ≤ a x
    rw [Finset.not_nonempty_iff_eq_empty.mp hrow, Finset.card_empty]
    exact Nat.zero_le _


private theorem getFlow {E V : Type} [DecidableEq V] (F : Finset E) (r c : E → V)
    (a b : V → ℕ) :
    ∃ X ⊆ F, (∀ x, (X.filter fun e => r e = x).card ≤ a x) ∧
      (∀ y, (X.filter fun e => c e = y).card ≤ b y) ∧
      ∃ A B : Finset V, X.card = (∑ x ∈ A, a x) + (∑ y ∈ B, b y) +
        (F.filter fun e => r e ∉ A ∧ c e ∉ B).card := by
  classical
  let cost := fun (Y : Finset E) (A B : Finset V) =>
    (∑ x ∈ A, a x) + (∑ y ∈ B, b y) + (Y.filter fun e => r e ∉ A ∧ c e ∉ B).card
  have ex : ∃ k, ∃ A B, cost F A B = k := ⟨_,∅,∅,rfl⟩
  let k := Nat.find ex
  obtain ⟨A,B,hab⟩ := Nat.find_spec ex
  change cost F A B = k at hab
  let P := fun Y => ∀ A B, k ≤ cost Y A B
  have hf : P F := fun A B => Nat.find_min' ex ⟨A,B,rfl⟩
  have hn : (F.powerset.filter P).Nonempty :=
    ⟨F,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (by exact Finset.Subset.refl _),hf⟩⟩
  obtain ⟨X,hX,hmin⟩ := Finset.exists_min_image _ Finset.card hn
  obtain ⟨hxf,hp⟩ := Finset.mem_filter.mp hX
  have hx : X ⊆ F := Finset.mem_powerset.mp hxf
  have ht (e) (he : e ∈ X) : ∃ A B, r e ∉ A ∧ c e ∉ B ∧ cost X A B = k := by
    have hh : ¬ P (X.erase e) := by
      intro h
      exact (Finset.card_erase_lt_of_mem he).not_ge (hmin _ (Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans hx),h⟩))
    unfold P at hh
    push Not at hh
    obtain ⟨C,D,h⟩ := hh
    have hu := hp C D
    unfold cost at h hu
    rw [Finset.filter_erase] at h
    by_cases hm : e ∈ X.filter (fun i => r i ∉ C ∧ c i ∉ D)
    · rw [Finset.card_erase_of_mem hm] at h
      exact ⟨C,D,(Finset.mem_filter.mp hm).2.1,(Finset.mem_filter.mp hm).2.2,by unfold cost; omega⟩
    rw [Finset.erase_eq_of_notMem hm] at h
    omega
  have hr := tightRow X r c a b k hp ht
  have hc := tightRow X c r b a k (by
    intro C D
    simpa only [cost,and_comm, Nat.add_comm] using hp D C) (by
    intro e he
    obtain ⟨C,D,h1,h2,h3⟩ := ht e he
    refine ⟨D,C,h2,h1,?_⟩
    simpa only [cost,and_comm,Nat.add_comm] using h3)
  refine ⟨X,hx,hr,hc,A,B,le_antisymm (cutBound _ _ _ _ _ _ hx hr hc A B) ?_⟩
  change cost F A B ≤ _
  rw [hab]
  simpa [cost] using hp ∅ ∅

private theorem flowCriterion {E V : Type} [DecidableEq V] (r c : E → V) (U W Z : Finset E) :
    (∃ F ⊆ Z, (∀ x, (F.filter fun e => r e = x).card = (U.filter fun e => r e = x).card) ∧
      (∀ y, (F.filter fun e => c e = y).card = (W.filter fun e => c e = y).card)) ↔
    U.card = W.card ∧ ∀ A B : Finset V, (U.filter fun e => r e ∈ A).card ≤
      (W.filter fun e => c e ∈ B).card + (Z.filter fun e => r e ∈ A ∧ c e ∉ B).card := by
  classical
  have dom {X Y : Finset E} {s : E → V}
      (h : ∀ x, (X.filter fun e => s e = x).card ≤ (Y.filter fun e => s e = x).card)
      (A : Finset V) :
      (X.filter fun e => s e ∈ A).card ≤ (Y.filter fun e => s e ∈ A).card := by
    rw [← degSum, ← degSum]
    exact Finset.sum_le_sum fun x _ => h x
  have total {X Y : Finset E} {s : E → V}
      (h : ∀ x, (X.filter fun e => s e = x).card ≤ (Y.filter fun e => s e = x).card) :
      X.card ≤ Y.card := by
    have ha := dom h (X.image s)
    rw [Finset.filter_true_of_mem (fun _ he => Finset.mem_image_of_mem s he)] at ha
    exact ha.trans (Finset.card_filter_le _ _)
  have fill {X Y : Finset E} {s : E → V}
      (h : ∀ x, (X.filter fun e => s e = x).card ≤ (Y.filter fun e => s e = x).card)
      (ht : Y.card ≤ X.card) (x : V) :
      (X.filter fun e => s e = x).card = (Y.filter fun e => s e = x).card := by
    have hne := dom h ((X.image s).erase x)
    have h1 : (X.filter fun e => ¬ s e = x) = X.filter fun e => s e ∈ (X.image s).erase x := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun h => ⟨h.1, h.2, Finset.mem_image_of_mem _ h.1⟩, fun h => ⟨h.1, h.2.1⟩⟩
    have h2 : (Y.filter fun e => s e ∈ (X.image s).erase x) ⊆ Y.filter fun e => ¬ s e = x := by
      intro e he
      obtain ⟨a, b⟩ := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨a, (Finset.mem_erase.mp b).1⟩
    rw [← h1] at hne
    have h3 := hne.trans (Finset.card_le_card h2)
    have hx := Finset.card_filter_add_card_filter_not (s := X) (fun e => s e = x)
    have hy := Finset.card_filter_add_card_filter_not (s := Y) (fun e => s e = x)
    have h4 := h x
    omega
  constructor
  · rintro ⟨F, hf, hr, hc⟩
    have hur := total (s := r) (X := U) (Y := F) (fun x => (hr x).ge)
    have hwr := total (s := c) (X := W) (Y := F) (fun y => (hc y).ge)
    have hfu := total (s := r) (X := F) (Y := U) (fun x => (hr x).le)
    have hfw := total (s := c) (X := F) (Y := W) (fun y => (hc y).le)
    refine ⟨by omega, ?_⟩
    intro A B
    refine (dom (s := r) (X := U) (Y := F) (fun x => (hr x).ge) A).trans ?_
    apply le_trans _ (Nat.add_le_add (dom (s := c) (X := F) (Y := W) (fun y => (hc y).le) B)
      (Finset.card_le_card (Finset.filter_subset_filter (fun e => r e ∈ A ∧ c e ∉ B) hf)))
    simp only [Finset.card_filter, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => by
      by_cases ha : r i ∈ A <;> by_cases hb : c i ∈ B <;> simp [ha, hb]
  · rintro ⟨hw, htest⟩
    obtain ⟨F, hf, hr, hc, A, B, he⟩ := getFlow Z r c
      (fun x => (U.filter fun e => r e = x).card) (fun y => (W.filter fun e => c e = y).card)
    rw [degSum, degSum] at he
    have h := htest (U.image r \ A) B
    have h1 : (U.filter fun e => r e ∈ U.image r \ A) = U.filter fun e => r e ∉ A := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_sdiff]
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, Finset.mem_image_of_mem _ h.1, h.2⟩⟩
    have h2 : (Z.filter fun e => r e ∈ U.image r \ A ∧ c e ∉ B) ⊆
        Z.filter fun e => r e ∉ A ∧ c e ∉ B := by
      intro e he
      obtain ⟨a, b, d⟩ := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨a, (Finset.mem_sdiff.mp b).2, d⟩
    rw [h1] at h
    have h3 := Finset.card_le_card h2
    have h4 := Finset.card_filter_add_card_filter_not (s := U) (fun e => r e ∈ A)
    have hu : U.card ≤ F.card := by omega
    exact ⟨F, hf, fill hr hu, fill hc (hw ▸ hu)⟩

set_option maxHeartbeats 1600000 in
theorem Conjectures.TriangleLogSaving.Es01 : (open scoped Classical in
∀ n : ℕ, 4 ≤ n → Even n →
let L := 1 + Real.log n
let m := ⌊(n:ℝ)/L^12⌋₊
let J := Finset.Icc 1 n
let E := ((J ×ˢ J) ×ˢ (J ×ˢ J)).filter fun e =>
  let a := e.1.1
  let b := e.1.2
  let p := e.2.1
  let q := e.2.2
  a*p+b*q = n ∧ p ≠ q ∧ p.Prime ∧ q.Prime ∧ n < p^2 ∧ n < q^2 ∧
  m < a*p ∧ a*p+m < n ∧ n < a^4 ∧ b^3 ≤ n ∧
  (a:ℝ)*Real.exp (L^(3/50:ℝ)) < b
let c := fun a : ℕ => -(∑ d ∈ (Finset.Icc 1 a).filter (fun d => d ∣ a ∧ d^16 ≤ n),
  (ArithmeticFunction.moebius d : ℝ))
let sig := fun u : ℕ => (Finset.Icc 1 n).filter fun d => d^16 ≤ n ∧ d ∣ u
let sr := fun e : ((ℕ × ℕ) × (ℕ × ℕ)) => (e.2.1, sig e.1.1)
let sc := fun e : ((ℕ × ℕ) × (ℕ × ℕ)) => (e.2.2, sig e.1.2)
let pos := fun x : ℕ => c x = 1 ∧ ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ sig x = {1,u,v}
let neg := fun x : ℕ => c x = -1 ∧ sig x = {1}
let allowed := fun e : ((ℕ × ℕ) × (ℕ × ℕ)) => e ∈ E ∧ Odd e.1.1 ∧ Odd e.1.2 ∧
 (pos e.1.1 ∨ neg e.1.1) ∧ (pos e.1.2 ∨ neg e.1.2)
let pick := fun (H : Finset ((ℕ × ℕ) × (ℕ × ℕ))) (f : ((ℕ × ℕ) × (ℕ × ℕ)) → Prop) =>
 @Finset.filter _ f (fun _ => Classical.propDecidable _) H
let H := pick E allowed
let nn := pick H fun e => neg e.1.1 ∧ neg e.1.2
let dr := fun (A : (Finset ((ℕ × ℕ) × (ℕ × ℕ)))) (x : (ℕ × Finset ℕ)) => (A.filter fun e => sr e = x).card
let dc := fun (A : (Finset ((ℕ × ℕ) × (ℕ × ℕ)))) (y : (ℕ × Finset ℕ)) => (A.filter fun e => sc e = y).card
let margins := fun D B : (Finset ((ℕ × ℕ) × (ℕ × ℕ))) => (∀ x, dr D x = dr B x) ∧ (∀ y, dc D y = dc B y)
∀ D, D ⊆ nn → ∀ e ∈ D,
 ((∀ B, B ⊆ nn → margins D B → e ∈ B) ↔
 ∃ X Y : Finset (ℕ × Finset ℕ), sr e ∈ X ∧ sc e ∉ Y ∧
 (∀ f ∈ nn, sr f ∈ X → sc f ∉ Y → f ∈ D) ∧
 (∀ f ∈ D, sc f ∈ Y → sr f ∈ X))) := by
  classical
  intro n _ _ L m J E c sig sr sc pos neg allowed pick H nn dr dc margins D hD e he
  have hall : (∀ B, B ⊆ nn → margins D B → e ∈ B) ↔
      ¬ (∀ A B : Finset (ℕ × Finset ℕ), (D.filter fun f => sr f ∈ A).card ≤ (D.filter fun f => sc f ∈ B).card +
        ((nn.erase e).filter fun f => sr f ∈ A ∧ sc f ∉ B).card) := by
    constructor
    · intro h t
      obtain ⟨F,hf,hr,hc⟩ := (flowCriterion sr sc D D (nn.erase e)).mpr ⟨rfl,t⟩
      obtain ⟨h1,h2⟩ := Finset.subset_erase.mp hf
      exact h2 (h F h1 ⟨fun i => (hr i).symm,fun i => (hc i).symm⟩)
    · intro h F hf hm
      by_contra hne
      exact h ((flowCriterion sr sc D D (nn.erase e)).mp
        ⟨F,Finset.subset_erase.mpr ⟨hf,hne⟩,fun i => (hm.1 i).symm,fun i => (hm.2 i).symm⟩).2
  rw [hall]
  push Not
  have part (X Y : Finset (ℕ × Finset ℕ)) :
      (D.filter fun f => sr f ∈ X).card =
      (D.filter fun f => sr f ∈ X ∧ sc f ∈ Y).card +
      (D.filter fun f => sr f ∈ X ∧ sc f ∉ Y).card := by
    simpa only [Finset.filter_filter] using
      (Finset.card_filter_add_card_filter_not (s := D.filter fun f => sr f ∈ X)
        (fun f => sc f ∈ Y)).symm
  constructor
  · rintro ⟨X,Y,h⟩
    rw [part,Finset.filter_erase] at h
    let V := D.filter fun f => sc f ∈ Y
    let K := D.filter fun f => sr f ∈ X ∧ sc f ∈ Y
    let T := D.filter fun f => sr f ∈ X ∧ sc f ∉ Y
    let W := nn.filter fun f => sr f ∈ X ∧ sc f ∉ Y
    change V.card + (W.erase e).card < K.card + T.card at h
    have hkv : K ⊆ V := by
      intro f hf
      obtain ⟨a,_,b⟩ := Finset.mem_filter.mp hf
      exact Finset.mem_filter.mpr ⟨a,b⟩
    have htw : T ⊆ W := Finset.filter_subset_filter _ hD
    have h1 := Finset.card_le_card hkv
    have h2 := Finset.card_le_card htw
    have hw : e ∈ W := by
      by_contra hne
      rw [Finset.erase_eq_of_notMem hne] at h
      omega
    rw [Finset.card_erase_of_mem hw] at h
    have hk := Finset.eq_of_subset_of_card_le hkv (by omega)
    have ht := Finset.eq_of_subset_of_card_le htw (by omega)
    obtain ⟨_,hx,hy⟩ := Finset.mem_filter.mp hw
    refine ⟨X,Y,hx,hy,?_,?_⟩
    · intro f hf hfx hfy
      have h : f ∈ W := Finset.mem_filter.mpr ⟨hf,hfx,hfy⟩
      rw [← ht] at h
      exact (Finset.mem_filter.mp h).1
    · intro f hf hfy
      have h : f ∈ V := Finset.mem_filter.mpr ⟨hf,hfy⟩
      rw [← hk] at h
      exact (Finset.mem_filter.mp h).2.1
  · rintro ⟨X,Y,hx,hy,hxy,hyx⟩
    refine ⟨X,Y,?_⟩
    have hk : (D.filter fun f => sr f ∈ X ∧ sc f ∈ Y) = D.filter fun f => sc f ∈ Y := by
      apply Finset.filter_congr
      exact fun f hf => ⟨And.right,fun h => ⟨hyx f hf h,h⟩⟩
    have ht : (D.filter fun f => sr f ∈ X ∧ sc f ∉ Y) =
        nn.filter fun f => sr f ∈ X ∧ sc f ∉ Y := by
      refine Finset.Subset.antisymm (Finset.filter_subset_filter _ hD) ?_
      intro f hf
      obtain ⟨a,b,c⟩ := Finset.mem_filter.mp hf
      exact Finset.mem_filter.mpr ⟨hxy f a b c,b,c⟩
    rw [part,hk,ht,Finset.filter_erase]
    exact Nat.add_lt_add_left (Finset.card_erase_lt_of_mem
      (Finset.mem_filter.mpr ⟨hD he,hx,hy⟩)) _
