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


private theorem fillFlow {E V : Type} [DecidableEq V] (r c : E → V) (N P Z : Finset E)
    (hr : ∀ x, (P.filter fun e => r e = x).card ≤ (N.filter fun e => r e = x).card)
    (hc : ∀ x, (P.filter fun e => c e = x).card ≤ (N.filter fun e => c e = x).card)
    (ht : ∀ A B : Finset V, (N.filter fun e => r e ∈ A).card + (P.filter fun e => c e ∈ B).card ≤
      (P.filter fun e => r e ∈ A).card + (N.filter fun e => c e ∈ B).card +
      (Z.filter fun e => r e ∈ A ∧ c e ∉ B).card) :
    ∃ F ⊆ Z, (∀ x, (P.filter fun e => r e = x).card + (F.filter fun e => r e = x).card =
        (N.filter fun e => r e = x).card) ∧
      (∀ y, (P.filter fun e => c e = y).card + (F.filter fun e => c e = y).card =
        (N.filter fun e => c e = y).card) := by
  classical
  let cap (s : E → V) (x : V) :=
    (N.filter fun e => s e = x).card - (P.filter fun e => s e = x).card
  have agg (s : E → V)
      (h : ∀ x, (P.filter fun e => s e = x).card ≤ (N.filter fun e => s e = x).card)
      (A : Finset V) :
      (P.filter fun e => s e ∈ A).card + (∑ x ∈ A, cap s x) = (N.filter fun e => s e ∈ A).card := by
    rw [← degSum, ← degSum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => Nat.add_sub_of_le (h x)
  obtain ⟨F, hf, hfr, hfc, A, B, he⟩ := getFlow Z r c (cap r) (cap c)
  have htot : N.card ≤ P.card + F.card := by
    have h := ht (N.image r \ A) B
    have hn : (N.filter fun e => r e ∈ N.image r \ A) = N.filter fun e => r e ∉ A := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_sdiff]
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, Finset.mem_image_of_mem _ h.1, h.2⟩⟩
    rw [hn] at h
    have hp : (P.filter fun e => r e ∈ N.image r \ A) ⊆ P.filter fun e => r e ∉ A := by
      intro e he
      obtain ⟨a, b⟩ := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨a, (Finset.mem_sdiff.mp b).2⟩
    have hz : (Z.filter fun e => r e ∈ N.image r \ A ∧ c e ∉ B) ⊆
        Z.filter fun e => r e ∉ A ∧ c e ∉ B := by
      intro e he
      obtain ⟨a, b, d⟩ := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨a, (Finset.mem_sdiff.mp b).2, d⟩
    have h1 := Finset.card_le_card hp
    have h2 := Finset.card_le_card hz
    have h3 := Finset.card_filter_add_card_filter_not (s := N) (fun e => r e ∈ A)
    have h4 := Finset.card_filter_add_card_filter_not (s := P) (fun e => r e ∈ A)
    have h5 := agg r hr A
    have h6 := agg c hc B
    omega
  have sat (s : E → V)
      (h : ∀ x, (P.filter fun e => s e = x).card ≤ (N.filter fun e => s e = x).card)
      (hF : ∀ x, (F.filter fun e => s e = x).card ≤ cap s x) (x : V) :
      (P.filter fun e => s e = x).card + (F.filter fun e => s e = x).card =
        (N.filter fun e => s e = x).card := by
    have le (y : V) : (P.filter fun e => s e = y).card + (F.filter fun e => s e = y).card ≤
        (N.filter fun e => s e = y).card :=
      (Nat.add_le_add_left (hF y) _).trans_eq (Nat.add_sub_of_le (h y))
    by_contra hneq
    let C := insert x (P.image s ∪ F.image s)
    have hl := Finset.sum_lt_sum (s := C) (fun i _ => le i)
      ⟨x, Finset.mem_insert_self _ _, lt_of_le_of_ne (le x) hneq⟩
    rw [Finset.sum_add_distrib, degSum, degSum, degSum] at hl
    have hp : (P.filter fun e => s e ∈ C) = P := Finset.filter_true_of_mem fun _ he =>
      Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem s he))
    have hf' : (F.filter fun e => s e ∈ C) = F := Finset.filter_true_of_mem fun _ he =>
      Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem s he))
    rw [hp, hf'] at hl
    exact htot.not_gt (hl.trans_le (Finset.card_filter_le _ _))
  exact ⟨F, hf, sat r hr hfr, sat c hc hfc⟩

private theorem dualEdge (p u v : Prop) [Decidable p] [Decidable u] [Decidable v] (d : ℤ) :
    let w := (if p then (1:ℤ) else -1) + d
    let y := d + (if v then 1 else 0) - (if u then 1 else 0)
    (if ¬p ∧ v then (1:ℤ) else 0) + (if 0 < w ∧ u then 1 else 0) +
      max 0 (1 + if p then y else -y) =
    (if 0 < w ∧ v then (1:ℤ) else 0) + (if ¬p ∧ u then 1 else 0) +
      (if w = 0 ∧ v ∧ ¬u then 1 else 0) + max 0 (1 + if p then d else -d) := by
  intro w y
  by_cases hp : p <;> by_cases hu : u <;> by_cases hv : v <;>
    simp [w, y, hp, hu, hv] <;> split <;> omega

private theorem dualMin {E V : Type} [DecidableEq V] (H : Finset E) (r c : E → V)
    (pos : E → Prop) [DecidablePred pos] :
    let N := H.filter fun e => ¬ pos e
    ∃ l t : V → ℤ, let w := fun e => (if pos e then (1:ℤ) else -1) + (l (r e) - t (c e))
    let P := H.filter fun e => 0 < w e
    let Z := H.filter fun e => w e = 0
    (∀ x, (P.filter fun e => r e = x).card ≤ (N.filter fun e => r e = x).card) ∧
    (∀ x, (P.filter fun e => c e = x).card ≤ (N.filter fun e => c e = x).card) ∧
    (∀ A B : Finset V, (N.filter fun e => r e ∈ A).card + (P.filter fun e => c e ∈ B).card ≤
      (P.filter fun e => r e ∈ A).card + (N.filter fun e => c e ∈ B).card +
        (Z.filter fun e => r e ∈ A ∧ c e ∉ B).card) := by
  classical
  intro N
  let cost := fun (d : E → ℤ) => ∑ e ∈ H, max 0 (1 + if pos e then d e else -d e)
  let gap := fun (l t : V → ℤ) e => l (r e) - t (c e)
  have hn (d : E → ℤ) : 0 ≤ cost d := Finset.sum_nonneg fun _ _ => le_max_left _ _
  have hex : ∃ n : ℕ, ∃ l t, cost (gap l t) = n :=
    ⟨_, 0, 0, (Int.toNat_of_nonneg (hn _)).symm⟩
  obtain ⟨l,t,he⟩ := Nat.find_spec hex
  have hmin (l' t' : V → ℤ) : cost (gap l t) ≤ cost (gap l' t') := by
    have h := Nat.find_min' hex (m := (cost (gap l' t')).toNat)
      ⟨l', t', (Int.toNat_of_nonneg (hn _)).symm⟩
    have := hn (gap l' t')
    omega
  refine ⟨l, t, ?_⟩
  intro w P Z
  have cut (u v : E → Prop) [DecidablePred u] [DecidablePred v]
      (l' t' : V → ℤ)
      (h : ∀ e, gap l' t' e = gap l t e + (if v e then 1 else 0) - (if u e then 1 else 0)) :
      (N.filter v).card + (P.filter u).card ≤
      (P.filter v).card + (N.filter u).card + (Z.filter fun e => v e ∧ ¬u e).card := by
    have hm := hmin l' t'
    have hs :
        (((N.filter v).card : ℤ) + (P.filter u).card) + cost (gap l' t') =
        (((P.filter v).card : ℤ) + (N.filter u).card) +
          (Z.filter fun e => v e ∧ ¬u e).card + cost (gap l t) := by
      unfold cost N P Z
      simp only [Finset.filter_filter, ← Finset.sum_boole, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro e _
      rw [h]
      exact dualEdge (pos e) (u e) (v e) (gap l t e)
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro x
    have h := cut (fun e => r e = x) (fun _ => False)
      (fun a => l a - if a = x then 1 else 0) t (by intro e; simp [gap]; omega)
    simpa using h
  · intro x
    have h := cut (fun e => c e = x) (fun _ => False)
      l (fun a => t a + if a = x then 1 else 0) (by intro e; simp [gap]; omega)
    simpa using h
  · intro A B
    exact cut (fun e => c e ∈ B) (fun e => r e ∈ A)
      (fun a => l a + if a ∈ A then 1 else 0)
      (fun a => t a + if a ∈ B then 1 else 0) (by intro e; simp only [gap]; omega)

private theorem sameSum {D W : Type} [DecidableEq D] [DecidableEq W]
    (U V : Finset D) (f : D → W)
    (h : ∀ z, (U.filter fun e => f e = z).card = (V.filter fun e => f e = z).card)
    (v : W → ℤ) : ∑ e ∈ U, v (f e) = ∑ e ∈ V, v (f e) := by
  let A := (U ∪ V).image f
  have he (T : Finset D) (ht : T ⊆ U ∪ V) :
      (∑ e ∈ T, v (f e)) = ∑ w ∈ A, ((T.filter fun e => f e = w).card : ℤ) * v w := by
    rw [← Finset.sum_fiberwise_of_maps_to (show ∀ e ∈ T, f e ∈ A from
      fun e h => Finset.mem_image_of_mem _ (ht h))]
    apply Finset.sum_congr rfl
    intro w _
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun e he => congrArg v (Finset.mem_filter.mp he).2
  rw [he U Finset.subset_union_left, he V Finset.subset_union_right]
  simp only [h]

private theorem priceSum {D W : Type} [DecidableEq D] [DecidableEq W]
    (H U V : Finset D) (r c : D → W) (pos : D → Prop) [DecidablePred pos] (l t : W → ℤ)
    (hu : U ⊆ H) (hv : V ⊆ H) (h1 : ∀ e ∈ U, pos e) (h2 : ∀ e ∈ V, ¬ pos e)
    (hr : ∀ z, (U.filter fun e => r e = z).card = (V.filter fun e => r e = z).card)
    (hc : ∀ z, (U.filter fun e => c e = z).card = (V.filter fun e => c e = z).card) :
    let val := fun e => 1 + (if pos e then l (r e) - t (c e) else t (c e) - l (r e))
    (∑ e ∈ H, if e ∈ U ∪ V then val e else 0) = (U.card : ℤ) + V.card := by
  intro val
  have hd : Disjoint U V := Finset.disjoint_left.mpr fun e a b => h2 e b (h1 e a)
  rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr
    (Finset.union_subset hu hv),Finset.sum_union hd]
  have hU : ∑ e ∈ U, val e = ∑ e ∈ U, (1 + (l (r e) - t (c e))) :=
    Finset.sum_congr rfl fun e he => by simp [val,h1 e he]
  have hV : ∑ e ∈ V, val e = ∑ e ∈ V, (1 + (t (c e) - l (r e))) :=
    Finset.sum_congr rfl fun e he => by simp [val,h2 e he]
  rw [hU,hV,Finset.sum_add_distrib,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,Finset.sum_sub_distrib,sameSum U V r hr l,sameSum U V c hc t]
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
  omega

private theorem balanceDiff {E V : Type} [DecidableEq E] [DecidableEq V] (r : E → V)
    (P F N : Finset E) (hd : Disjoint P F)
    (h : ∀ x, (P.filter fun e => r e = x).card + (F.filter fun e => r e = x).card =
      (N.filter fun e => r e = x).card) (x : V) :
    (((P ∪ F) \ N).filter fun e => r e = x).card =
      ((N \ (P ∪ F)).filter fun e => r e = x).card := by
  have he : ((P ∪ F).filter fun e => r e = x).card = (N.filter fun e => r e = x).card := by
    rw [Finset.filter_union, Finset.card_union_of_disjoint (hd.mono
      (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    exact h x
  have hdif (S T : Finset E) : ((S \ T).filter fun e => r e = x) =
      (S.filter fun e => r e = x) \ (T.filter fun e => r e = x) := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_sdiff]
    tauto
  rw [hdif,hdif,Finset.card_sdiff_eq_card_sdiff_iff,he]

set_option maxHeartbeats 1800000 in
theorem Conjectures.TriangleLogSaving.Eu02 : (open scoped Classical in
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
let w := fun e : ((ℕ × ℕ) × (ℕ × ℕ)) => c e.1.1 * c e.1.2
let row := fun e : ((ℕ × ℕ) × (ℕ × ℕ)) => (e.2.1, c e.1.1)
let col := fun e : ((ℕ × ℕ) × (ℕ × ℕ)) => (e.2.2, c e.1.2)
let bal := fun U V : Finset ((ℕ × ℕ) × (ℕ × ℕ)) =>
 ∀ t : ℕ × ℝ, ((U.filter fun e => row e = t).card = (V.filter fun e => row e = t).card) ∧
  ((U.filter fun e => col e = t).card = (V.filter fun e => col e = t).card)
let pair := fun U V : Finset ((ℕ × ℕ) × (ℕ × ℕ)) =>
 U ⊆ E ∧ V ⊆ E ∧ Disjoint U V ∧ bal U V ∧
 ∀ e ∈ U ∪ V, |c e.1.1| = 1 ∧ |c e.1.2| = 1
let flip := fun U V : Finset ((ℕ × ℕ) × (ℕ × ℕ)) =>
 pair U V ∧ (∀ e ∈ U, w e = 1) ∧ (∀ e ∈ V, w e = -1)
let H := E.filter fun e => |c e.1.1| = 1 ∧ |c e.1.2| = 1
∀ B : ℕ,
 (∀ U V, flip U V → U.card + V.card ≤ B) ↔
 (∃ l r : ℕ × ℝ → ℤ, (∑ e ∈ H,
   max (0:ℤ) (1 + (if w e = 1 then l (row e) - r (col e)
                            else r (col e) - l (row e)))) ≤ (B:ℤ))) := by
  classical
  intro n _ _ L m J E c w row col bal pair flip H B
  let D := (ℕ × ℕ) × (ℕ × ℕ)
  let pos := fun e : D => w e = 1
  let N := H.filter fun e => ¬ pos e
  constructor
  · intro hb
    obtain ⟨l,t,hr,hc,ht⟩ := dualMin H row col pos
    let v := fun e => (if pos e then (1:ℤ) else -1) + (l (row e) - t (col e))
    let P := H.filter fun e => 0 < v e
    let Z := H.filter fun e => v e = 0
    obtain ⟨F,hF,h1,h2⟩ := fillFlow row col N P Z hr hc ht
    let X := P ∪ F
    let U := X \ N
    let V := N \ X
    have hX : X ⊆ H := Finset.union_subset (Finset.filter_subset _ _)
      (hF.trans (Finset.filter_subset _ _))
    have hu : U ⊆ H := Finset.sdiff_subset.trans hX
    have hv : V ⊆ H := Finset.sdiff_subset.trans (Finset.filter_subset _ _)
    have hp (e) (he : e ∈ U) : pos e := by
      by_contra h
      exact (Finset.mem_sdiff.mp he).2 (Finset.mem_filter.mpr ⟨hu he,h⟩)
    have hm (e) (he : e ∈ V) : ¬ pos e :=
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).2
    have hneg (e) (he : e ∈ V) : w e = -1 := by
      obtain ⟨_,hx,hy⟩ := Finset.mem_filter.mp (hv he)
      have hn : c e.1.1 * c e.1.2 ≠ 1 := hm e he
      unfold w
      rcases abs_eq (by norm_num : (0:ℝ) ≤ 1) |>.mp hx with hx|hx <;>
        rcases abs_eq (by norm_num : (0:ℝ) ≤ 1) |>.mp hy with hy|hy <;> simp [hx,hy] at hn ⊢
    have hd : Disjoint P F := by
      apply Finset.disjoint_left.mpr
      intro e hep hef
      exact (Finset.mem_filter.mp hep).2.ne' (Finset.mem_filter.mp (hF hef)).2
    have hbal : bal U V := fun z => ⟨balanceDiff row P F N hd h1 z,balanceDiff col P F N hd h2 z⟩
    have hw : U.card + V.card ≤ B := by
      apply hb U V
      exact ⟨⟨hu.trans (Finset.filter_subset _ _),hv.trans (Finset.filter_subset _ _),
        Finset.disjoint_left.mpr (fun _ h h' => (Finset.mem_sdiff.mp h).2 (Finset.mem_sdiff.mp h').1),
        hbal,fun e he => (Finset.mem_filter.mp (Finset.union_subset hu hv he)).2⟩,hp,hneg⟩
    refine ⟨l,t,?_⟩
    have hprice := priceSum H U V row col pos l t hu hv hp hm (fun z => (hbal z).1) (fun z => (hbal z).2)
    dsimp only at hprice
    refine le_trans (b := (U.card:ℤ) + V.card) ?_ (by omega)
    rw [← hprice]
    apply Finset.sum_le_sum
    intro e he
    have hge (h : e ∈ X) : 0 ≤ v e := by
      rcases Finset.mem_union.mp h with h|h
      · exact (Finset.mem_filter.mp h).2.le
      exact (Finset.mem_filter.mp (hF h)).2.ge
    have hle (h : e ∉ X) : v e ≤ 0 :=
      le_of_not_gt fun h' => h (Finset.mem_union_left _ (show e ∈ P from Finset.mem_filter.mpr ⟨he,h'⟩))
    change max 0 (1 + (if pos e then l (row e) - t (col e) else t (col e) - l (row e))) ≤ _
    by_cases hx : e ∈ X
    · have h := hge hx
      by_cases hpos : pos e <;>
        simp [v,hpos,U,V,N,hx,he] at h ⊢ <;> omega
    · have h := hle hx
      by_cases hpos : pos e <;>
        simp [v,hpos,U,V,N,hx,he] at h ⊢ <;> omega
  · rintro ⟨l,t,ht⟩ U V ⟨⟨hu,hv,_,hb,ha⟩,hp,hm⟩
    have hU : U ⊆ H := fun e he => Finset.mem_filter.mpr ⟨hu he,ha e (Finset.mem_union_left _ he)⟩
    have hV : V ⊆ H := fun e he => Finset.mem_filter.mpr ⟨hv he,ha e (Finset.mem_union_right _ he)⟩
    have hneg (e) (h : e ∈ V) : ¬ pos e := by norm_num [pos,hm e h]
    have hprice := priceSum H U V row col pos l t hU hV hp hneg (fun z => (hb z).1) (fun z => (hb z).2)
    dsimp only at hprice
    suffices (U.card:ℤ) + V.card ≤ B by omega
    rw [← hprice]
    refine le_trans (Finset.sum_le_sum ?_) ht
    intro e _
    split <;> [exact le_max_right _ _; exact le_max_left _ _]
