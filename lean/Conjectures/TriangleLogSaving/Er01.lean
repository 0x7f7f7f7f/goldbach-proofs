import Mathlib

private noncomputable def lcSet {E V : Type} (a b : E → V) (h : V → Fin 12)
    (F : Finset E) (S : Set V) : Finset E := by
  classical
  exact F.filter fun e => (h (a e) = 0 ∨ a e ∈ S) ∧ (h (b e) = 0 ∨ b e ∉ S)

private theorem layerIn {E V : Type} [DecidableEq E] [DecidableEq V]
    (F : Finset E) (a b : E → V) (h : V → Fin 12) (k : ℕ)
    (hl : ∀ A, k ≤ (lcSet a b h F A).card)
    (ht : ∀ e ∈ F, ∃ A, e ∈ lcSet a b h F A ∧ (lcSet a b h F A).card = k)
    (v : V) (hv : h v ≠ 0) :
    (F.filter fun e => b e = v).card ≤ (F.filter fun e => a e = v).card := by
  classical
  let C := lcSet a b h F
  have merge (A B : Set V) (ha : (C A).card = k) (hb : (C B).card = k) :
      (C (A ∪ B)).card = k := by
    have hm : (C (A ∪ B)).card + (C (A ∩ B)).card ≤ (C A).card + (C B).card := by
      simp only [C, lcSet, Finset.card_filter, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro e _
      simp only [Set.mem_union]
      grind
    have hu : k ≤ (C (A ∪ B)).card := hl _
    have hi : k ≤ (C (A ∩ B)).card := hl _
    omega
  let row := F.filter fun e => b e = v
  rcases row.eq_empty_or_nonempty with he|⟨w,hw⟩
  · change row.card ≤ _
    rw [he]
    exact Nat.zero_le _
  have witness (e : E) (he : e ∈ row) :
      ∃ A : Set V, v ∉ A ∧ (h (a e) = 0 ∨ a e ∈ A) ∧ (C A).card = k := by
    obtain ⟨hf,heq⟩ := Finset.mem_filter.mp he
    obtain ⟨A,hm,hc⟩ := ht e hf
    obtain ⟨_,ha,hb⟩ := Finset.mem_filter.mp hm
    rw [heq] at hb
    exact ⟨A,hb.resolve_left hv,ha,hc⟩
  have all (S : Finset E) (hS : S ⊆ row) :
      ∃ A : Set V, v ∉ A ∧ (∀ e ∈ S, h (a e) = 0 ∨ a e ∈ A) ∧ (C A).card = k := by
    induction S using Finset.induction_on with
    | empty =>
      obtain ⟨A,ha,_,hc⟩ := witness w hw
      exact ⟨A,ha,by simp,hc⟩
    | insert e S _ ih =>
      obtain ⟨A,ha,he,hc⟩ := witness e (hS (Finset.mem_insert_self _ _))
      obtain ⟨B,hb,hf,hd⟩ := ih (fun _ h => hS (Finset.mem_insert_of_mem h))
      refine ⟨A ∪ B, by simp [ha,hb], ?_, merge A B hc hd⟩
      intro d hm
      rcases Finset.mem_insert.mp hm with rfl|hm
      · exact he.imp_right (fun h => Or.inl h)
      exact (hf d hm).imp_right (fun h => Or.inr h)
  obtain ⟨A,ha,hb,hc⟩ := all row (Finset.Subset.refl _)
  have hge : k ≤ (C (insert v A)).card := hl _
  have bound : (F.filter fun e => b e = v).card + (C (insert v A)).card ≤
      (F.filter fun e => a e = v).card + (C A).card := by
    simp only [C, lcSet, Finset.card_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro e he
    have hx (h : b e = v) := hb e (Finset.mem_filter.mpr ⟨he,h⟩)
    simp only [Set.mem_insert_iff]
    grind
  omega

private theorem layerCut {E V : Type} [DecidableEq E] [DecidableEq V] (H : Finset E)
    (a b : E → V) (h : V → Fin 12) :
    let cut := fun (F : Finset E) (S : Finset V) => F.filter fun e =>
      (h (a e) = 0 ∨ a e ∈ S) ∧ (h (b e) = 0 ∨ b e ∉ S)
    ∃ S : Finset V, ∃ F ⊆ H, (∀ v, h v ≠ 0 →
      (F.filter fun e => b e = v).card = (F.filter fun e => a e = v).card) ∧
      (cut H S).card ≤ (F.filter fun e => h (a e) = 0).card := by
  classical
  intro cut
  let C := lcSet a b h
  have ex : ∃ k, ∃ A, (C H A).card = k := ⟨_,∅,rfl⟩
  let k := Nat.find ex
  obtain ⟨A,ha⟩ := Nat.find_spec ex
  change (C H A).card = k at ha
  let P := fun Y => ∀ B, k ≤ (C Y B).card
  have hf : P H := fun B => Nat.find_min' ex ⟨B,rfl⟩
  have hn : (H.powerset.filter P).Nonempty :=
    ⟨H, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _), hf⟩⟩
  obtain ⟨F,hF,hmin⟩ := Finset.exists_min_image _ Finset.card hn
  obtain ⟨hfh,hp⟩ := Finset.mem_filter.mp hF
  have hsub : F ⊆ H := Finset.mem_powerset.mp hfh
  have ht (e) (he : e ∈ F) : ∃ B, e ∈ C F B ∧ (C F B).card = k := by
    have hh : ¬ P (F.erase e) := by
      intro hh
      exact (Finset.card_erase_lt_of_mem he).not_ge (hmin _ (Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans hsub),hh⟩))
    unfold P at hh
    push Not at hh
    obtain ⟨B,hb⟩ := hh
    have hu := hp B
    have heq : C (F.erase e) B = (C F B).erase e := Finset.filter_erase _ _ _
    rw [heq] at hb
    by_cases hm : e ∈ C F B
    · rw [Finset.card_erase_of_mem hm] at hb
      exact ⟨B,hm,by omega⟩
    rw [Finset.erase_eq_of_notMem hm] at hb
    omega
  let W := H.image a ∪ H.image b
  let S := W.filter fun x => x ∈ A
  have heq : cut H S = C H A := by
    apply Finset.filter_congr
    intro e he
    have h1 : a e ∈ W := Finset.mem_union_left _ (Finset.mem_image_of_mem a he)
    have h2 : b e ∈ W := Finset.mem_union_right _ (Finset.mem_image_of_mem b he)
    simp [S,h1,h2]
  refine ⟨S,F,hsub,?_,?_⟩
  · intro v hv
    refine Nat.le_antisymm (layerIn F a b h k hp ht v hv) ?_
    have flip (B : Set V) : lcSet b a h F B = C F Bᶜ := by
      ext e
      simp [C, lcSet, and_comm]
    apply layerIn F b a h k _ _ v hv
    · intro B
      rw [flip]
      exact hp _
    · intro e he
      obtain ⟨B,hm,hc⟩ := ht e he
      refine ⟨Bᶜ,?_⟩
      rw [flip, compl_compl]
      exact ⟨hm,hc⟩
  · rw [heq,ha]
    simpa [C,lcSet] using hp ∅

private theorem finTwelve {k : ℕ} [NeZero k] (f : Fin 12 → Fin k)
    (hf : ∀ i, f (i+1) = f i + 1) (i : Fin 12) : f i = f 0 + i.val • (1 : Fin k) := by
  have aux (n : ℕ) : f (n • (1 : Fin 12)) = f 0 + n • (1 : Fin k) := by
    induction n with
    | zero => simp
    | succ n ih => rw [succ_nsmul, hf, ih, succ_nsmul, add_assoc]
  have h : ∀ i : Fin 12, i.val • (1 : Fin 12) = i := by decide
  simpa only [h] using aux i.val

private theorem gradedRing : (open scoped Classical in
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
let sig := fun u : ℕ => (Finset.Icc 1 n).filter fun d => d^16 ≤ n ∧ d ∣ u
let sr := fun e : ((ℕ × ℕ) × (ℕ × ℕ)) => (e.2.1, sig e.1.1)
let sc := fun e : ((ℕ × ℕ) × (ℕ × ℕ)) => (e.2.2, sig e.1.2)
let full := fun U V : Finset ((ℕ × ℕ) × (ℕ × ℕ)) =>
 ∀ t : ℕ × Finset ℕ, ((U.filter fun e => sr e = t).card = (V.filter fun e => sr e = t).card) ∧
  ((U.filter fun e => sc e = t).card = (V.filter fun e => sc e = t).card)
let odd := fun U V : Finset ((ℕ × ℕ) × (ℕ × ℕ)) => ∀ e ∈ U ∪ V, Odd e.1.1 ∧ Odd e.1.2
let pos := fun x : ℕ => c x = 1 ∧ ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ sig x = {1,u,v}
let neg := fun x : ℕ => c x = -1 ∧ sig x = {1}
let allowed := fun e : ((ℕ × ℕ) × (ℕ × ℕ)) => e ∈ E ∧ Odd e.1.1 ∧ Odd e.1.2 ∧
 (pos e.1.1 ∨ neg e.1.1) ∧ (pos e.1.2 ∨ neg e.1.2)
let walk12 := fun r : (Fin 12 → ((ℕ × ℕ) × (ℕ × ℕ))) =>
 ∀ i : Fin 12, allowed (r i) ∧
  (if i.val % 4 = 0 ∨ i.val % 4 = 3 then pos (r i).1.1 else neg (r i).1.1) ∧
  (if i.val % 4 < 2 then pos (r i).1.2 else neg (r i).1.2) ∧
  (if i.val % 2 = 0 then sc (r i) = sc (r (i+1)) else sr (r i) = sr (r (i+1)))
let ring12 := fun r : (Fin 12 → ((ℕ × ℕ) × (ℕ × ℕ))) => walk12 r ∧
 Function.Injective (fun j : Fin 6 => sr (r ⟨2*j.val, by omega⟩)) ∧
 Function.Injective (fun j : Fin 6 => sc (r ⟨2*j.val, by omega⟩))
let edges12 := fun r : (Fin 12 → ((ℕ × ℕ) × (ℕ × ℕ))) => Finset.univ.image r
let pack12 := fun R : Finset (Fin 12 → ((ℕ × ℕ) × (ℕ × ℕ))) =>
 (∀ r ∈ R, ring12 r) ∧ ∀ r ∈ R, ∀ t ∈ R, r ≠ t → Disjoint (edges12 r) (edges12 t)
let tailV := fun e : ((ℕ × ℕ) × (ℕ × ℕ)) => if c e.1.1 * c e.1.2 = 1 then (true, sr e) else (false, sc e)
let headV := fun e : ((ℕ × ℕ) × (ℕ × ℕ)) => if c e.1.1 * c e.1.2 = 1 then (false, sc e) else (true, sr e)
∀ h : (Bool × ℕ × Finset ℕ) → Fin 12, ∀ r : Fin 12 → ((ℕ × ℕ) × (ℕ × ℕ)),
 (∀ i, allowed (r i)) → (∀ i, h (headV (r i)) = h (tailV (r i)) + 1) →
 ((∀ i, headV (r i) = tailV (r (i+1))) → ∃ t, ring12 t ∧ edges12 t = edges12 r) ∧
 (ring12 r → ∀ i, headV (r i) = tailV (r (i+1)))) := by
  classical
  intro n _ _ L m J E c w row col bal pair flip sig sr sc full odd pos neg allowed walk12 ring12
    edges12 pack12 tailV headV h r ha hh
  have nxt : ∀ i : Fin 12, (i+1).val % 2 = 0 ↔ ¬ i.val % 2 = 0 := by decide
  have form (t : (ℕ × ℕ) × (ℕ × ℕ)) (i : Fin 12)
      (h1 : if i.val % 4 = 0 ∨ i.val % 4 = 3 then pos t.1.1 else neg t.1.1)
      (h2 : if i.val % 4 < 2 then pos t.1.2 else neg t.1.2) :
      c t.1.1 * c t.1.2 = 1 ↔ i.val % 2 = 0 := by
    have hne : (-1 : ℝ) ≠ 1 := by norm_num
    split_ifs at h1 h2 <;> rw [h1.1, h2.1] <;>
      simp only [one_mul, mul_one, neg_mul_neg, hne, false_iff, true_iff] <;> omega
  constructor
  · intro he
    let base := fun v : Bool × ℕ × Finset ℕ => if v.1 then (if v.2.2 = {1} then (2 : Fin 4) else 0)
      else (if v.2.2 = {1} then (3 : Fin 4) else 1)
    have nz {x : ℕ} (hp : pos x) : sig x ≠ {1} := by
      obtain ⟨u,v,hu,_,_,hs⟩ := hp.2
      intro h
      have h' : u ∈ sig x := by rw [hs]; simp
      exact hu.ne_one (by simpa [h] using h')
    have nm : (-1 : ℝ) ≠ 1 := by norm_num
    have hb (e) (h : allowed e) : base (headV e) = base (tailV e) + 1 := by
      rcases h.2.2.2 with ⟨ha|ha,hb|hb⟩
      · simp [base, headV, tailV, sr, sc, ha.1, hb.1, nz ha, nz hb]
      · simp [base, headV, tailV, sr, sc, ha.1, hb.1, nm, nz ha, hb.2]
      · simp [base, headV, tailV, sr, sc, ha.1, hb.1, nm, ha.2, nz hb]
      · simp [base, headV, tailV, sr, sc, ha.1, hb.1, ha.2, hb.2]
    have rot : ∀ b : Fin 4, ∃ j : Fin 12, b + j.val • (1 : Fin 4) = 0 := by decide
    obtain ⟨k, hk⟩ := rot (base (tailV (r 0)))
    let t := fun i => r (k+i)
    have ht (i) : allowed (t i) := ha _
    have adj (i) : headV (t i) = tailV (t (i+1)) := by unfold t; rw [he, add_assoc]
    have h0 : base (tailV (t 0)) = 0 := by
      unfold t
      rw [add_zero]
      exact (finTwelve (fun i => base (tailV (r i)))
        (fun i => by rw [← he]; exact hb _ (ha i)) k).trans hk
    have lay (i : Fin 12) : (base (tailV (t i))).val = i.val % 4 := by
      have hstep : ∀ i, base (tailV (t (i+1))) = base (tailV (t i)) + 1 :=
        fun i => by rw [← adj]; exact hb _ (ht i)
      have hbase := finTwelve (fun i => base (tailV (t i))) hstep i
      rw [h0, zero_add] at hbase
      rw [hbase]
      exact (by decide : ∀ i : Fin 12, (i.val • (1 : Fin 4)).val = i.val % 4) i
    have pat (i : Fin 12) :
        (if i.val % 4 = 0 ∨ i.val % 4 = 3 then pos (t i).1.1 else neg (t i).1.1) ∧
        (if i.val % 4 < 2 then pos (t i).1.2 else neg (t i).1.2) := by
      rw [← lay]
      rcases (ht i).2.2.2 with ⟨a|a,b|b⟩
      · simp [base, tailV, sr, sc, a.1, b.1, nz a, a, b]
      · simp [base, tailV, sr, sc, a.1, b.1, nm, b.2, a, b]
      · simp [base, tailV, sr, sc, a.1, b.1, nm, nz b, a, b]
      · simp [base, tailV, sr, sc, a.1, b.1, a.2, a, b]
    have sign (i) := form (t i) i (pat i).1 (pat i).2
    have rank (i : Fin 12) : h (tailV (t i)) = h (tailV (t 0)) + i := by
      simpa only [show ∀ i : Fin 12, i.val • (1 : Fin 12) = i from by decide] using finTwelve (fun a => h (tailV (t a)))
        (fun a => by rw [← adj]; exact hh _) i
    have inj : Function.Injective (fun i => tailV (t i)) := by
      intro i j e
      exact add_left_cancel ((rank i).symm.trans ((congrArg h e).trans (rank j)))
    have even (i : Fin 6) : (⟨2*i.val, by omega⟩ : Fin 12).val % 2 = 0 := by change (2*i.val) % 2 = 0; omega
    refine ⟨t, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro i
      refine ⟨ht i, (pat i).1, (pat i).2, ?_⟩
      have h' := adj i
      unfold headV tailV at h'
      by_cases hi : i.val % 2 = 0 <;> simp [sign, nxt, hi] at h' ⊢ <;> exact h'
    · intro i j e
      have hij : (⟨2*i.val, by omega⟩ : Fin 12) = ⟨2*j.val, by omega⟩ := by
        apply inj
        simp only [tailV, sign, even, ite_true, e]
      have hval : 2*i.val = 2*j.val := congrArg Fin.val hij
      omega
    · intro i j e
      have hij : (⟨2*i.val, by omega⟩ : Fin 12) + 1 = ⟨2*j.val, by omega⟩ + 1 := by
        apply inj
        dsimp only
        rw [← adj, ← adj]
        simp only [headV, sign, even, ite_true, e]
      have hval : 2*i.val = 2*j.val := congrArg Fin.val (add_right_cancel hij)
      omega
    · ext x
      simp only [edges12, Finset.mem_image, Finset.mem_univ, true_and, t]
      exact ⟨fun ⟨i,hi⟩ => ⟨k+i,hi⟩, fun ⟨i,hi⟩ => ⟨i-k, by rwa [add_sub_cancel]⟩⟩
  · intro hr i
    have sign (j) := form (r j) j (hr.1 j).2.1 (hr.1 j).2.2.1
    have h' := (hr.1 i).2.2.2
    unfold headV tailV
    by_cases hi : i.val % 2 = 0 <;> simp [sign, nxt, hi] at h' ⊢ <;> exact h'

private theorem degSum {E V : Type} [DecidableEq V] (F : Finset E) (r : E → V) (A : Finset V) :
    (∑ x ∈ A, (F.filter fun e => r e = x).card) = (F.filter fun e => r e ∈ A).card := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  simp [Finset.sum_ite_eq]

private theorem traceCycle {E V : Type} [DecidableEq V] (F : Finset E) (a b : E → V)
    (h : V → Fin 12) (hn : F.Nonempty) (hs : ∀ e ∈ F, h (b e) = h (a e) + 1)
    (hu : ∀ e ∈ F, ∀ f ∈ F, h (a e) = 0 → h (b f) = 0 → a e = b f)
    (hd : ∀ v, h v ≠ 0 → (F.filter fun e => b e = v).card =
      (F.filter fun e => a e = v).card) :
    ∃ r : Fin 12 → E, (∀ i, r i ∈ F) ∧ (∀ i, b (r i) = a (r (i+1))) := by
  classical
  obtain ⟨e, he, hm⟩ := F.exists_min_image (fun f => (h (a f)).val) hn
  have h0 : h (a e) = 0 := by
    by_contra hx
    have hpos : 0 < (F.filter fun f => b f = a e).card := by
      rw [hd _ hx]
      exact Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, rfl⟩⟩
    obtain ⟨d, hd'⟩ := Finset.card_pos.mp hpos
    obtain ⟨hdF, heq⟩ := Finset.mem_filter.mp hd'
    have hle := hm d hdF
    have hval := congrArg Fin.val (hs d hdF)
    rw [heq, Fin.val_add, Fin.val_one] at hval
    omega
  have next (d : E) : ∃ f : E, d ∈ F → h (b d) ≠ 0 → f ∈ F ∧ b d = a f := by
    by_cases hx : d ∈ F ∧ h (b d) ≠ 0
    · have hpos : 0 < (F.filter fun f => a f = b d).card := by
        rw [← hd _ hx.2]
        exact Finset.card_pos.mpr ⟨d, Finset.mem_filter.mpr ⟨hx.1, rfl⟩⟩
      obtain ⟨f,hf⟩ := Finset.card_pos.mp hpos
      obtain ⟨hf',heq⟩ := Finset.mem_filter.mp hf
      exact ⟨f, fun _ _ => ⟨hf',heq.symm⟩⟩
    exact ⟨e, fun h1 h2 => False.elim (hx ⟨h1,h2⟩)⟩
  choose step hstep using next
  let g := fun i : ℕ => step^[i] e
  have gs (i : ℕ) : g (i+1) = step (g i) := Function.iterate_succ_apply' _ _ _
  have hg (i : ℕ) (hi : i < 12) : g i ∈ F ∧ (h (a (g i))).val = i := by
    induction i with
    | zero => exact ⟨he, show (h (a e)).val = 0 by rw [h0]; rfl⟩
    | succ i ih =>
      obtain ⟨hf,hval⟩ := ih (by omega)
      have hb := congrArg Fin.val (hs _ hf)
      rw [Fin.val_add, Fin.val_one, hval] at hb
      obtain ⟨hf',heq⟩ := hstep _ hf (by omega)
      rw [gs, ← heq]
      exact ⟨hf', by omega⟩
  refine ⟨fun i => g i.val, fun i => (hg _ i.isLt).1, ?_⟩
  intro i
  change b (g i.val) = a (g (i+1).val)
  obtain ⟨hf,hval⟩ := hg _ i.isLt
  have hb := congrArg Fin.val (hs _ hf)
  rw [Fin.val_add, Fin.val_one, hval] at hb
  rw [Fin.val_add, Fin.val_one]
  by_cases hi : i.val = 11
  · rw [show (i.val + 1) % 12 = 0 by omega]
    exact (hu e he _ hf h0 (by omega)).symm
  rw [Nat.mod_eq_of_lt (by omega), gs]
  exact (hstep _ hf (by omega)).2

private theorem cycleOrder {E V : Type} (a b : E → V) (h : V → Fin 12)
    (r : Fin 12 → E) (hs : ∀ i, h (b (r i)) = h (a (r i)) + 1)
    (hj : ∀ i, b (r i) = a (r (i+1))) :
    (∀ i, h (a (r i)) = h (a (r 0)) + i) ∧ Function.Injective r := by
  have he (i : Fin 12) : h (a (r i)) = h (a (r 0)) + i := by
    induction i using Fin.induction with
    | zero => simp
    | succ j ih =>
      have eq : j.succ = j.castSucc + (1 : Fin 12) := (by decide : ∀ k : Fin 11, k.succ = k.castSucc + (1 : Fin 12)) j
      rw [eq,← hj,hs,ih,add_assoc]
  refine ⟨he, fun i j e => add_left_cancel (a := h (a (r 0))) ?_⟩
  rw [← he, ← he, e]

private theorem cycleHit {E V : Type} [DecidableEq V] (a b : E → V) (h : V → Fin 12)
    (r : Fin 12 → E) (hs : ∀ i, h (b (r i)) = h (a (r i)) + 1)
    (hj : ∀ i, b (r i) = a (r (i+1))) (S : Finset V) :
    ∃ i, (h (a (r i)) = 0 ∨ a (r i) ∈ S) ∧ (h (b (r i)) = 0 ∨ b (r i) ∉ S) := by
  obtain ⟨he,_⟩ := cycleOrder a b h r hs hj
  let k := - h (a (r 0))
  have hk : h (a (r k)) = 0 := by rw [he]; exact add_neg_cancel _
  by_contra! hc
  have step (i : Fin 12) (hi : h (a (r i)) = 0 ∨ a (r i) ∈ S) :
      h (a (r (i+1))) ≠ 0 ∧ a (r (i+1)) ∈ S := by
    rw [← hj]
    exact hc i hi
  have reach (j : Fin 12) : h (a (r (k+j))) = 0 ∨ a (r (k+j)) ∈ S := by
    induction j using Fin.induction with
    | zero => simpa using (Or.inl hk : h (a (r k)) = 0 ∨ a (r k) ∈ S)
    | succ j ih =>
      have eq : j.succ = j.castSucc + (1 : Fin 12) := (by decide : ∀ l : Fin 11, l.succ = l.castSucc + (1 : Fin 12)) j
      rw [eq,← add_assoc]
      exact .inr (step _ ih).2
  have hx := (step _ (reach 11)).1
  rw [add_assoc,show (11:Fin 12)+1=0 from rfl,add_zero] at hx
  exact hx hk

private theorem cycleBalanced {E V : Type} [DecidableEq E] [DecidableEq V]
    (a b : E → V) (h : V → Fin 12) (r : Fin 12 → E)
    (hs : ∀ i, h (b (r i)) = h (a (r i)) + 1)
    (hj : ∀ i, b (r i) = a (r (i+1))) :
    let X := Finset.univ.image r
    (∀ v, (X.filter fun e => b e = v).card = (X.filter fun e => a e = v).card) ∧
    (X.filter fun e => h (a e) = 0).card ≤ 1 := by
  intro X
  obtain ⟨he,hi⟩ := cycleOrder a b h r hs hj
  constructor
  · intro v
    simp only [X, Finset.card_filter, Finset.sum_image hi.injOn, hj]
    exact Equiv.sum_comp (Equiv.addRight 1) (fun i => if a (r i) = v then (1:ℕ) else 0)
  apply Finset.card_le_one.mpr
  intro e hu f hv
  obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hu
  obtain ⟨h3,h4⟩ := Finset.mem_filter.mp hv
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h1
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h3
  rw [he] at h2 h4
  exact congrArg r (add_left_cancel (h2.trans h4.symm))

set_option maxHeartbeats 800000 in
private theorem packCycles {E V : Type} [DecidableEq E] [DecidableEq V]
    (a b : E → V) (h : V → Fin 12) (ring : (Fin 12 → E) → Prop)
    (H : Finset E)
    (hs : ∀ e ∈ H, h (b e) = h (a e) + 1)
    (hu : ∀ e ∈ H, ∀ f ∈ H, h (a e) = 0 → h (b f) = 0 → a e = b f)
    (hr : ∀ r : Fin 12 → E, (∀ i, r i ∈ H) → (∀ i, b (r i) = a (r (i+1))) →
      ∃ t, ring t ∧ Finset.univ.image t = Finset.univ.image r)
    (F : Finset E) (hf : F ⊆ H) (hd : ∀ v, h v ≠ 0 →
      (F.filter fun e => b e = v).card = (F.filter fun e => a e = v).card) :
    let X := fun t : Fin 12 → E => Finset.univ.image t
    ∃ R : Finset (Fin 12 → E), (∀ r ∈ R, ring r) ∧
      (∀ r ∈ R, ∀ t ∈ R, r ≠ t → Disjoint (X r) (X t)) ∧ (∀ r ∈ R, X r ⊆ F) ∧
      F.card ≤ 12 * R.card ∧ (F.filter fun e => h (a e) = 0).card ≤ R.card := by
  classical
  intro X
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    rcases F.eq_empty_or_nonempty with h0|hn
    · subst F
      exact ⟨∅, by simp⟩
    obtain ⟨r,hm,hj⟩ := traceCycle F a b h hn (fun e he => hs e (hf he))
      (fun e he f h' => hu e (hf he) f (hf h')) hd
    obtain ⟨t,ht,eq⟩ := hr r (fun i => hf (hm i)) hj
    have hX : X t = X r := eq
    have hx : X t ⊆ F := by
      rw [hX]
      intro e he
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
      exact hm i
    have hne : t 0 ∈ X t := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have lt : F \ X t ⊂ F := ⟨Finset.sdiff_subset,
      fun g => (Finset.mem_sdiff.mp (g (hx hne))).2 hne⟩
    have bal := cycleBalanced a b h r (fun i => hs _ (hf (hm i))) hj
    change (∀ v, ((X r).filter fun e => b e = v).card = ((X r).filter fun e => a e = v).card) ∧
      ((X r).filter fun e => h (a e) = 0).card ≤ 1 at bal
    rw [← hX] at bal
    have rem (p : E → Prop) [DecidablePred p] :
        ((F \ X t).filter p).card + ((X t).filter p).card = (F.filter p).card := by
      have d : (F \ X t).filter p = (F.filter p) \ ((X t).filter p) := by
        ext e
        simp only [Finset.mem_sdiff,Finset.mem_filter]
        exact ⟨fun z => ⟨⟨z.1.1,z.2⟩,fun k => z.1.2 k.1⟩,
          fun z => ⟨⟨z.1.1,fun k => z.2 ⟨k,z.1.2⟩⟩,z.1.2⟩⟩
      rw [d]
      exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset_filter _ hx)
    have hd' (v) (hv : h v ≠ 0) :
        ((F \ X t).filter fun e => b e = v).card =
        ((F \ X t).filter fun e => a e = v).card := by
      have g := rem (fun e => b e = v)
      rw [bal.1 v,hd v hv] at g
      exact Nat.add_right_cancel (g.trans (rem (fun e => a e = v)).symm)
    obtain ⟨R,hR,hdis,hsub,hsize,hcnt⟩ := ih _ lt (Finset.sdiff_subset.trans hf) hd'
    have hnR : t ∉ R := fun he => (Finset.mem_sdiff.mp (hsub t he hne)).2 hne
    have ds (s) (hs : s ∈ R) : Disjoint (X t) (X s) :=
      Finset.disjoint_left.mpr fun _ z w => (Finset.mem_sdiff.mp (hsub s hs w)).2 z
    refine ⟨insert t R,?_,?_,?_,?_,?_⟩
    · intro x h
      rcases Finset.mem_insert.mp h with rfl|g
      · exact ht
      exact hR _ g
    · intro s h1 u h2 h3
      rcases Finset.mem_insert.mp h1 with e|e <;> rcases Finset.mem_insert.mp h2 with g|g
      · exact (h3 (e.trans g.symm)).elim
      · rw [e]; exact ds u g
      · rw [g]; exact (ds s e).symm
      exact hdis s e u g h3
    · intro x h
      rcases Finset.mem_insert.mp h with rfl|g
      · exact hx
      exact (hsub _ g).trans Finset.sdiff_subset
    · rw [Finset.card_insert_of_notMem hnR]
      have hc : (X t).card ≤ 12 := Finset.card_image_le.trans (by simp)
      have := Finset.card_sdiff_add_card_eq_card hx
      omega
    · rw [Finset.card_insert_of_notMem hnR, ← rem (fun e => h (a e) = 0)]
      exact Nat.add_le_add hcnt bal.2

private theorem coverBound {E W : Type} [DecidableEq E] (X : W → Finset E) (P : Finset W)
    (C : Finset E) (hd : ∀ r ∈ P, ∀ s ∈ P, r ≠ s → Disjoint (X r) (X s))
    (hit : ∀ r ∈ P, ∃ e ∈ C, e ∈ X r) : P.card ≤ C.card := by
  classical
  rcases P.eq_empty_or_nonempty with h|⟨t,ht⟩
  · simp [h]
  obtain ⟨e,_,_⟩ := hit t ht
  have ex (r) : ∃ f, r ∈ P → f ∈ C ∧ f ∈ X r := by
    by_cases h : r ∈ P
    · obtain ⟨f,hf⟩ := hit r h
      exact ⟨f,fun _ => hf⟩
    exact ⟨e,fun hr => (h hr).elim⟩
  choose g hg using ex
  refine Finset.card_le_card_of_injOn g (fun r hr => (hg r hr).1) ?_
  intro r hr s hs eq
  by_contra h
  exact Finset.disjoint_left.mp (hd r hr s hs h) (hg r hr).2 (eq.symm ▸ (hg s hs).2)

set_option maxHeartbeats 1600000 in
theorem Conjectures.TriangleLogSaving.Er01 : (open scoped Classical in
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
let sig := fun u : ℕ => (Finset.Icc 1 n).filter fun d => d^16 ≤ n ∧ d ∣ u
let sr := fun e : ((ℕ × ℕ) × (ℕ × ℕ)) => (e.2.1, sig e.1.1)
let sc := fun e : ((ℕ × ℕ) × (ℕ × ℕ)) => (e.2.2, sig e.1.2)
let full := fun U V : Finset ((ℕ × ℕ) × (ℕ × ℕ)) =>
 ∀ t : ℕ × Finset ℕ, ((U.filter fun e => sr e = t).card = (V.filter fun e => sr e = t).card) ∧
  ((U.filter fun e => sc e = t).card = (V.filter fun e => sc e = t).card)
let odd := fun U V : Finset ((ℕ × ℕ) × (ℕ × ℕ)) => ∀ e ∈ U ∪ V, Odd e.1.1 ∧ Odd e.1.2
let pos := fun x : ℕ => c x = 1 ∧ ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ sig x = {1,u,v}
let neg := fun x : ℕ => c x = -1 ∧ sig x = {1}
let allowed := fun e : ((ℕ × ℕ) × (ℕ × ℕ)) => e ∈ E ∧ Odd e.1.1 ∧ Odd e.1.2 ∧
 (pos e.1.1 ∨ neg e.1.1) ∧ (pos e.1.2 ∨ neg e.1.2)
let walk12 := fun r : (Fin 12 → ((ℕ × ℕ) × (ℕ × ℕ))) =>
 ∀ i : Fin 12, allowed (r i) ∧
  (if i.val % 4 = 0 ∨ i.val % 4 = 3 then pos (r i).1.1 else neg (r i).1.1) ∧
  (if i.val % 4 < 2 then pos (r i).1.2 else neg (r i).1.2) ∧
  (if i.val % 2 = 0 then sc (r i) = sc (r (i+1)) else sr (r i) = sr (r (i+1)))
let ring12 := fun r : (Fin 12 → ((ℕ × ℕ) × (ℕ × ℕ))) => walk12 r ∧
 Function.Injective (fun j : Fin 6 => sr (r ⟨2*j.val, by omega⟩)) ∧
 Function.Injective (fun j : Fin 6 => sc (r ⟨2*j.val, by omega⟩))
let edges12 := fun r : (Fin 12 → ((ℕ × ℕ) × (ℕ × ℕ))) => Finset.univ.image r
let pack12 := fun R : Finset (Fin 12 → ((ℕ × ℕ) × (ℕ × ℕ))) =>
 (∀ r ∈ R, ring12 r) ∧ ∀ r ∈ R, ∀ t ∈ R, r ≠ t → Disjoint (edges12 r) (edges12 t)
let tailV := fun e : ((ℕ × ℕ) × (ℕ × ℕ)) => if c e.1.1 * c e.1.2 = 1 then (true, sr e) else (false, sc e)
let headV := fun e : ((ℕ × ℕ) × (ℕ × ℕ)) => if c e.1.1 * c e.1.2 = 1 then (false, sc e) else (true, sr e)
∀ H : Finset ((ℕ × ℕ) × (ℕ × ℕ)), (∀ e ∈ H, allowed e) →
 ∀ h : (Bool × ℕ × Finset ℕ) → Fin 12,
 (∀ e ∈ H, h (headV e) = h (tailV e) + 1) →
 (∀ e ∈ H, ∀ f ∈ H, h (tailV e) = 0 → h (tailV f) = 0 → tailV e = tailV f) →
 ∃ R C, pack12 R ∧ (∀ r ∈ R, edges12 r ⊆ H) ∧ C ⊆ H ∧
  (∀ r, ring12 r → edges12 r ⊆ H → ∃ e ∈ C, e ∈ edges12 r) ∧
  C.card = R.card ∧
  ∀ U V, U ⊆ H → V ⊆ H → flip U V → odd U V → full U V → U.card ≤ 6*R.card) := by
  classical
  intro n hn hev L m J E c w row col bal pair flip sig sr sc full odd pos neg allowed
    walk12 ring12 edges12 pack12 tailV headV H ha h hs hu
  let T := (ℕ × ℕ) × (ℕ × ℕ)
  let W := Fin 12 → T
  let Z := H.filter fun e => headV e ∈ H.image tailV
  have hz : Z ⊆ H := Finset.filter_subset _ _
  have un (e) (he : e ∈ Z) (f) (hf : f ∈ Z) (x : h (tailV e) = 0) (y : h (headV f) = 0) :
      tailV e = headV f := by
    obtain ⟨g,hg,eg⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hf).2
    rw [← eg] at y ⊢
    exact hu e (hz he) g hg x y
  have ordr (r : W) (hr : ∀ i, r i ∈ H) := gradedRing n hn hev h r
    (fun i => ha _ (hr i)) (fun i => hs _ (hr i))
  have pc := packCycles tailV headV h ring12 Z (fun _ he => hs _ (hz he)) un
    (fun r hr => (ordr r (fun i => hz (hr i))).1)
  obtain ⟨S,F,hf,hd,k⟩ := layerCut Z tailV headV h
  let C := Z.filter fun e => (h (tailV e) = 0 ∨ tailV e ∈ S) ∧ (h (headV e) = 0 ∨ headV e ∉ S)
  have hit (r : W) (hr : ring12 r) (sub : edges12 r ⊆ H) : ∃ e ∈ C, e ∈ edges12 r := by
    have hmem (i) : r i ∈ edges12 r := Finset.mem_image_of_mem _ (Finset.mem_univ i)
    have hr' (i) := sub (hmem i)
    have hj := (ordr r hr').2 hr
    obtain ⟨i,hi⟩ := cycleHit tailV headV h r (fun i => hs _ (hr' i)) hj S
    exact ⟨r i,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨hr' i, Finset.mem_image.mpr ⟨r (i+1),hr' _,(hj i).symm⟩⟩,hi⟩,hmem i⟩
  obtain ⟨R,hr,hdis,hsub,_,hc⟩ := pc F hf hd
  have hinc (r) (hu : r ∈ R) : edges12 r ⊆ H := (hsub r hu).trans (hf.trans hz)
  have hk : C.card = R.card :=
    le_antisymm (k.trans hc) (coverBound edges12 R C hdis (fun r hu => hit r (hr r hu) (hinc r hu)))
  refine ⟨R,C,⟨hr,hdis⟩,hinc,(Finset.filter_subset _ _).trans hz,hit,hk,?_⟩
  intro U V u v fl _ ff
  let Y := U ∪ V
  have yH : Y ⊆ H := Finset.union_subset u v
  have hy (x : Bool × ℕ × Finset ℕ) :
      (Y.filter fun e => headV e = x).card = (Y.filter fun e => tailV e = x).card := by
    obtain ⟨b,x⟩ := x
    have hm (e : T) (he : e ∈ V) : w e ≠ 1 := by rw [fl.2.2 e he]; norm_num
    have aux (p q : T → Prop) [DecidablePred p] [DecidablePred q]
        (pu : ∀ e ∈ U, p e ↔ q e) (pv : ∀ e ∈ V, ¬p e) : Y.filter p = U.filter q := by
      ext e
      simp only [Y,Finset.mem_filter,Finset.mem_union]
      exact ⟨fun h => by
        rcases h with ⟨he|he,pe⟩
        · exact ⟨he,(pu e he).mp pe⟩
        exact (pv e he pe).elim,fun h => ⟨.inl h.1,(pu e h.1).mpr h.2⟩⟩
    have aux' (p q : T → Prop) [DecidablePred p] [DecidablePred q]
        (pv : ∀ e ∈ V, p e ↔ q e) (pu : ∀ e ∈ U, ¬p e) : Y.filter p = V.filter q := by
      ext e
      simp only [Y,Finset.mem_filter,Finset.mem_union]
      exact ⟨fun h => by
        rcases h with ⟨he|he,pe⟩
        · exact (pu e he pe).elim
        exact ⟨he,(pv e he).mp pe⟩,fun h => ⟨.inr h.1,(pv e h.1).mpr h.2⟩⟩
    cases b
    · rw [aux (fun e => headV e = (false,x)) (fun e => sc e = x) (fun e he => by simp [headV,show c e.1.1 * c e.1.2 = 1 from fl.2.1 e he])
          (fun e he => by simp [headV,show c e.1.1 * c e.1.2 ≠ 1 from hm e he]),
        aux' (fun e => tailV e = (false,x)) (fun e => sc e = x) (fun e he => by simp [tailV,show c e.1.1 * c e.1.2 ≠ 1 from hm e he])
          (fun e he => by simp [tailV,show c e.1.1 * c e.1.2 = 1 from fl.2.1 e he])]
      exact (ff x).2
    · rw [aux' (fun e => headV e = (true,x)) (fun e => sr e = x) (fun e he => by simp [headV,show c e.1.1 * c e.1.2 ≠ 1 from hm e he])
          (fun e he => by simp [headV,show c e.1.1 * c e.1.2 = 1 from fl.2.1 e he]),
        aux (fun e => tailV e = (true,x)) (fun e => sr e = x) (fun e he => by simp [tailV,show c e.1.1 * c e.1.2 = 1 from fl.2.1 e he])
          (fun e he => by simp [tailV,show c e.1.1 * c e.1.2 ≠ 1 from hm e he])]
      exact (ff x).1.symm
  have yz : Y ⊆ Z := by
    intro e he
    have hc : 0 < (Y.filter fun d => headV d = headV e).card :=
      Finset.card_pos.mpr ⟨e,Finset.mem_filter.mpr ⟨he,rfl⟩⟩
    rw [hy] at hc
    obtain ⟨d,hd⟩ := Finset.card_pos.mp hc
    obtain ⟨hd,eq⟩ := Finset.mem_filter.mp hd
    exact Finset.mem_filter.mpr ⟨yH he,Finset.mem_image.mpr ⟨d,yH hd,eq⟩⟩
  obtain ⟨P,ph,pd,ps,psz,_⟩ := pc Y yz (fun x _ => hy x)
  have le := coverBound edges12 P C pd (fun r hp => hit r (ph r hp) ((ps r hp).trans yH))
  have eq : U.card = V.card := by
    let B := Y.image sr
    have eq' : (U.filter fun e => sr e ∈ B).card = (V.filter fun e => sr e ∈ B).card := by
      rw [← degSum,← degSum]
      exact Finset.sum_congr rfl (fun x _ => (ff x).1)
    rw [Finset.filter_true_of_mem (fun e he => Finset.mem_image_of_mem sr (Finset.mem_union_left V he)),
        Finset.filter_true_of_mem (fun e he => Finset.mem_image_of_mem sr (Finset.mem_union_right U he))] at eq'
    exact eq'
  have ysz : Y.card = U.card + V.card := Finset.card_union_of_disjoint fl.1.2.2.1
  omega
