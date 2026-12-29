import Mathlib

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
  rw [show X.card = ∑ _ ∈ X, 1 from by simp]
  exact Finset.sum_le_sum fun i _ => by
    by_cases hi : r i ∈ A <;> by_cases hj : c i ∈ B <;> simp [hi,hj]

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

private theorem cutWeight {E V : Type} [DecidableEq V] (F : Finset E) (r c : E → V)
    (a b : V → ℕ) (A B : Finset V) :
    (∑ e ∈ F, min (1:ℝ) (min ((a (r e):ℝ) / (F.filter fun f => r f = r e).card)
      ((b (c e):ℝ) / (F.filter fun f => c f = c e).card))) ≤
    (((∑ x ∈ A, a x) + (∑ y ∈ B, b y) +
      (F.filter fun e => r e ∉ A ∧ c e ∉ B).card : ℕ) : ℝ) := by
  let u := fun (g : E → V) (h : V → ℕ) (x : V) =>
    (h x : ℝ) / (F.filter fun f => g f = x).card
  have sumle (g : E → V) (h : V → ℕ) (S : Finset V) :
      (∑ e ∈ F.filter (fun e => g e ∈ S), u g h (g e)) ≤ ((∑ x ∈ S, h x : ℕ) : ℝ) := by
    rw [← Finset.sum_fiberwise_eq_sum_filter' F S g (u g h), Nat.cast_sum]
    apply Finset.sum_le_sum
    intro x _
    rw [Finset.sum_const, nsmul_eq_mul]
    unfold u
    by_cases hz : (F.filter fun f => g f = x).card = 0
    · simp [hz]
    · rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hz)]
  rw [Nat.cast_add, Nat.cast_add]
  have he (S : Finset E) : (∑ _ ∈ S, (1 : ℝ)) = (S.card : ℝ) := by simp
  refine le_trans ?_ (add_le_add (add_le_add (sumle r a A) (sumle c b B)) (he _).le)
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro e _
  change min 1 (min (u r a (r e)) (u c b (c e))) ≤ _
  have hc : 0 ≤ u c b (c e) := by unfold u; positivity
  by_cases hr : r e ∈ A
  · simp only [hr, ite_true, not_true_eq_false, false_and, ite_false, add_zero]
    exact (min_le_of_right_le (min_le_left _ _)).trans
      (le_add_of_nonneg_right (by split <;> first | exact hc | exact le_rfl))
  by_cases hb : c e ∈ B
  · simp only [hr, hb, ite_false, ite_true, not_true_eq_false, and_false, zero_add, add_zero]
    exact min_le_of_right_le (min_le_right _ _)
  simp [hr,hb]

theorem Conjectures.TriangleLogSaving.Em01 : (open scoped Classical in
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
∀ H : (Finset ((ℕ × ℕ) × (ℕ × ℕ))), (∀ e ∈ H, allowed e) →
let pp := pick H fun e => pos e.1.1 ∧ pos e.1.2
let pn := pick H fun e => pos e.1.1 ∧ neg e.1.2
let np := pick H fun e => neg e.1.1 ∧ pos e.1.2
let dr := fun (A : (Finset ((ℕ × ℕ) × (ℕ × ℕ)))) (x : (ℕ × Finset ℕ)) => (A.filter fun e => sr e = x).card
let dc := fun (A : (Finset ((ℕ × ℕ) × (ℕ × ℕ)))) (y : (ℕ × Finset ℕ)) => (A.filter fun e => sc e = y).card
let F := pp.filter fun e => 0 < dr pn (sr e) ∧ 0 < dc np (sc e)
let ok := fun X : (Finset ((ℕ × ℕ) × (ℕ × ℕ))) => X ⊆ F ∧ (∀ x, dr X x ≤ dr pn x) ∧ (∀ y, dc X y ≤ dc np y)
let W : ℝ := ∑ e ∈ F, min 1 (min ((dr pn (sr e):ℝ) / dr F (sr e)) ((dc np (sc e):ℝ) / dc F (sc e)))
∃ X, ok X ∧ W ≤ (X.card:ℝ) ∧
 ∃ A B : Finset (ℕ × Finset ℕ),
 X.card = (∑ x ∈ A, dr pn x) + (∑ y ∈ B, dc np y) +
 (F.filter fun e => sr e ∉ A ∧ sc e ∉ B).card) := by
  classical
  intro n _ _ L m J E c sig sr sc pos neg allowed pick H _ pp pn np dr dc F ok W
  obtain ⟨X,hx,hr,hc,A,B,he⟩ := getFlow F sr sc (dr pn) (dc np)
  refine ⟨X,⟨hx,hr,hc⟩,?_,A,B,he⟩
  rw [he]
  exact cutWeight F sr sc (dr pn) (dc np) A B
