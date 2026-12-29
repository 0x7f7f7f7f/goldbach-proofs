import Mathlib

private theorem hitInsert {E A : Type} [DecidableEq E] [DecidableEq A]
    (F : A → Finset E) (P : A → Prop) (R : Finset A) (a : A) (h : P a)
    (hr : (∀ x ∈ R, P x) ∧ ∀ x ∈ R, ∀ y ∈ R, x ≠ y → Disjoint (F x) (F y))
    (hd : Disjoint (F a) (R.biUnion F)) (hne : (F a).Nonempty) :
    a ∉ R ∧ ((∀ x ∈ insert a R, P x) ∧
      ∀ x ∈ insert a R, ∀ y ∈ insert a R, x ≠ y → Disjoint (F x) (F y)) := by
  have hdis := (Finset.disjoint_biUnion_right _ _ _).mp hd
  refine ⟨?_, (Finset.forall_mem_insert _ _ _).mpr ⟨h, hr.1⟩, ?_⟩
  · intro ha
    obtain ⟨e,he⟩ := hne
    exact Finset.disjoint_left.mp (hdis a ha) he he
  · intro x hx y hy hxy
    rcases Finset.mem_insert.mp hx with hxa|hxr
    · subst x
      exact hdis y (Finset.mem_of_mem_insert_of_ne hy hxy.symm)
    rcases Finset.mem_insert.mp hy with hya|hyr
    · subst y
      exact (hdis x hxr).symm
    exact hr.2 x hxr y hyr hxy

private theorem hitBound {E A B X : Type} [DecidableEq E] (U : Finset E) (W : Finset X)
    (S : X → Finset E) (f : X → ℝ) (P : A → Prop) (Q : B → Prop)
    (F : A → Finset E) (G : B → Finset E) (hs : ∀ x ∈ W, S x ⊆ U)
    (hn : ∀ x ∈ W, 0 ≤ f x)
    (hc : ∀ e ∈ U, (∑ x ∈ W.filter (fun x => e ∈ S x), f x) ≤ 1)
    (ha : ∀ a, (F a).card ≤ 4) (hb : ∀ b, (G b).card ≤ 12)
    (hex : ∀ x ∈ W, (∃ a, P a ∧ F a ⊆ S x ∧ (F a).Nonempty) ∨
      (∃ b, Q b ∧ G b ⊆ S x ∧ (G b).Nonempty)) :
    let H := W.biUnion S
    ∃ (R : Finset A) (T : Finset B), ((∀ a ∈ R, P a) ∧ ∀ a ∈ R, ∀ b ∈ R, a ≠ b → Disjoint (F a) (F b)) ∧
      ((∀ a ∈ T, Q a) ∧ ∀ a ∈ T, ∀ b ∈ T, a ≠ b → Disjoint (G a) (G b)) ∧
      (∀ a ∈ R, F a ⊆ H) ∧ (∀ b ∈ T, G b ⊆ H) ∧ Disjoint (R.biUnion F) (T.biUnion G) ∧
      (∑ x ∈ W, f x) ≤ 4*(R.card:ℝ) + 12*(T.card:ℝ) := by
  classical
  intro H
  let okA := fun R : Finset A => (∀ x ∈ R, P x) ∧
    ∀ x ∈ R, ∀ y ∈ R, x ≠ y → Disjoint (F x) (F y)
  let okB := fun T : Finset B => (∀ x ∈ T, Q x) ∧
    ∀ x ∈ T, ∀ y ∈ T, x ≠ y → Disjoint (G x) (G y)
  suffices aux : ∀ (Y : Finset X), Y ⊆ W → ∃ (R : Finset A) (T : Finset B), okA R ∧ okB T ∧ (∀ a ∈ R, F a ⊆ Y.biUnion S) ∧
      (∀ b ∈ T, G b ⊆ Y.biUnion S) ∧ Disjoint (R.biUnion F) (T.biUnion G) ∧
      (∑ x ∈ Y, f x) ≤ 4*(R.card:ℝ) + 12*(T.card:ℝ) from aux W (Finset.Subset.refl _)
  intro Y
  induction Y using Finset.strongInductionOn with
  | _ Y ih =>
    intro hy
    rcases Y.eq_empty_or_nonempty with h|⟨x,hx⟩
    · subst Y
      exact ⟨∅,∅, by simp [okA,okB]⟩
    have take (M : Finset E) (hm : M ⊆ S x) (hne : M.Nonempty) :
        ∃ (R : Finset A) (T : Finset B), okA R ∧ okB T ∧ (∀ a ∈ R, F a ⊆ Y.biUnion S) ∧
          (∀ b ∈ T, G b ⊆ Y.biUnion S) ∧ Disjoint (R.biUnion F) (T.biUnion G) ∧
          Disjoint M (R.biUnion F) ∧ Disjoint M (T.biUnion G) ∧
          (∑ x ∈ Y, f x) ≤ 4*(R.card:ℝ) + 12*(T.card:ℝ) + (M.card : ℝ) := by
      let Z := Y.filter fun y => Disjoint M (S y)
      have hz : Z ⊂ Y := by
        refine ⟨Finset.filter_subset _ _, ?_⟩
        intro h
        obtain ⟨e,he⟩ := hne
        exact Finset.disjoint_left.mp (Finset.mem_filter.mp (h hx)).2 he (hm he)
      obtain ⟨R,T,hR,hT,hF,hG,hd,hw⟩ := ih Z hz (hz.1.trans hy)
      have hsub := Finset.biUnion_subset_biUnion_of_subset_left S hz.1
      have hdis : Disjoint M (Z.biUnion S) :=
        (Finset.disjoint_biUnion_right _ _ _).mpr fun y h => (Finset.mem_filter.mp h).2
      refine ⟨R,T,hR,hT,fun a h => (hF a h).trans hsub, fun b h => (hG b h).trans hsub, hd,
        Finset.disjoint_of_subset_right (Finset.biUnion_subset.mpr hF) hdis,
        Finset.disjoint_of_subset_right (Finset.biUnion_subset.mpr hG) hdis, ?_⟩
      rw [← Finset.sum_filter_add_sum_filter_not Y (fun y => Disjoint M (S y)) f]
      refine add_le_add hw ?_
      let D := Y.filter fun y => ¬ Disjoint M (S y)
      calc
        _ ≤ ∑ y ∈ D, ∑ e ∈ M, if e ∈ S y then f y else 0 := by
          apply Finset.sum_le_sum
          intro y hy'
          obtain ⟨hyY,hnd⟩ := Finset.mem_filter.mp hy'
          obtain ⟨e,he,he'⟩ := Finset.not_disjoint_iff.mp hnd
          have hfy := hn y (hy hyY)
          simpa only [ite_eq_left he'] using Finset.single_le_sum
            (f := fun i => if i ∈ S y then f y else 0)
            (fun i _ => by split <;> first | exact hfy | exact le_rfl) he
        _ ≤ ∑ _ ∈ M, (1 : ℝ) := by
          rw [Finset.sum_comm]
          apply Finset.sum_le_sum
          intro e he
          rw [← Finset.sum_filter]
          refine le_trans ?_ (hc e (hs x (hy hx) (hm he)))
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.filter_subset_filter _ ((Finset.filter_subset _ Y).trans hy))
            (fun y h _ => hn y (Finset.mem_filter.mp h).1)
        _ = _ := by simp
    rcases hex x (hy hx) with ⟨a,hpa,hma,hna⟩|⟨b,hpb,hmb,hnb⟩
    · obtain ⟨R,T,hR,hT,hF,hG,hd,hr,ht,hw⟩ := take (F a) hma hna
      obtain ⟨hne,hok⟩ := hitInsert F P R a hpa hR hr hna
      refine ⟨insert a R,T,hok,hT,(Finset.forall_mem_insert _ _ _).mpr
        ⟨hma.trans (Finset.subset_biUnion_of_mem S hx), hF⟩,hG,?_,?_⟩
      · rw [Finset.biUnion_insert, Finset.disjoint_union_left]
        exact ⟨ht, hd⟩
      · rw [Finset.card_insert_of_notMem hne, Nat.cast_add, Nat.cast_one]
        have h : ((F a).card : ℝ) ≤ 4 := by exact_mod_cast ha a
        linarith
    · obtain ⟨R,T,hR,hT,hF,hG,hd,hr,ht,hw⟩ := take (G b) hmb hnb
      obtain ⟨hne,hok⟩ := hitInsert G Q T b hpb hT ht hnb
      refine ⟨R,insert b T,hR,hok,hF,(Finset.forall_mem_insert _ _ _).mpr
        ⟨hmb.trans (Finset.subset_biUnion_of_mem S hx),hG⟩,?_,?_⟩
      · rw [Finset.biUnion_insert, Finset.disjoint_union_right]
        exact ⟨hr.symm, hd⟩
      · rw [Finset.card_insert_of_notMem hne, Nat.cast_add, Nat.cast_one]
        have h : ((G b).card : ℝ) ≤ 12 := by exact_mod_cast hb b
        linarith

set_option maxHeartbeats 2000000 in
theorem Conjectures.TriangleLogSaving.Er03 : (open scoped Classical in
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
let walk4 := fun r : (Fin 4 → ((ℕ × ℕ) × (ℕ × ℕ))) =>
 ∀ i : Fin 4, allowed (r i) ∧
  (if i.val % 4 = 0 ∨ i.val % 4 = 3 then pos (r i).1.1 else neg (r i).1.1) ∧
  (if i.val % 4 < 2 then pos (r i).1.2 else neg (r i).1.2) ∧
  (if i.val % 2 = 0 then sc (r i) = sc (r (i+1)) else sr (r i) = sr (r (i+1)))
let ring4 := fun r : (Fin 4 → ((ℕ × ℕ) × (ℕ × ℕ))) => walk4 r ∧
 Function.Injective (fun j : Fin 2 => sr (r ⟨2*j.val, by omega⟩)) ∧
 Function.Injective (fun j : Fin 2 => sc (r ⟨2*j.val, by omega⟩))
let edges4 := fun r : (Fin 4 → ((ℕ × ℕ) × (ℕ × ℕ))) => Finset.univ.image r
let pack4 := fun R : Finset (Fin 4 → ((ℕ × ℕ) × (ℕ × ℕ))) =>
 (∀ r ∈ R, ring4 r) ∧ ∀ r ∈ R, ∀ t ∈ R, r ≠ t → Disjoint (edges4 r) (edges4 t)
∀ W : Finset (Fin 12 → ((ℕ × ℕ) × (ℕ × ℕ))), ∀ f : (Fin 12 → ((ℕ × ℕ) × (ℕ × ℕ))) → ℝ,
 (∀ r ∈ W, walk12 r ∧ 0 ≤ f r) →
 (∀ e ∈ E, (∑ r ∈ W.filter (fun r => e ∈ edges12 r), f r) ≤ 1) →
 let H := W.biUnion edges12
 ∃ A B, pack4 A ∧ pack12 B ∧ (∀ r ∈ A, edges4 r ⊆ H) ∧
  (∀ r ∈ B, edges12 r ⊆ H) ∧ Disjoint (A.biUnion edges4) (B.biUnion edges12) ∧
  (∑ r ∈ W, f r) ≤ 4*(A.card:ℝ) + 12*(B.card:ℝ)) := by
  classical
  intro n _ _ L m J E c sig sr sc pos neg allowed walk12 ring12 edges12 pack12 walk4 ring4 edges4 pack4 W f hw hc H
  let T := (ℕ × ℕ) × (ℕ × ℕ)
  have hpn {a b} (ha : pos a) (hb : neg b) : sig a ≠ sig b := by
    obtain ⟨u,v,hu,_,_,he⟩ := ha.2
    intro he'
    have h : u ∈ sig b := he' ▸ (show u ∈ sig a by rw [he]; simp)
    exact hu.ne_one (by simpa [hb.2] using h)
  have extract (r : Fin 12 → T) (hr : walk12 r) :
      (∃ a, ring4 a ∧ edges4 a ⊆ edges12 r ∧ (edges4 a).Nonempty) ∨
      (∃ b, ring12 b ∧ edges12 b ⊆ edges12 r ∧ (edges12 b).Nonempty) := by
    let j := fun x : Fin 6 => (⟨2*x.val, (by decide : ∀ x : Fin 6, 2*x.val < 12) x⟩ : Fin 12)
    let D := fun k : Fin 12 => if k.val % 2 = 0 then sr (r k) = sr (r (k+4)) else sc (r k) = sc (r (k+4))
    by_cases hd : ∃ k, D k
    · left
      obtain ⟨k,hk⟩ := hd
      let g := fun i : Fin 4 => k + (⟨(i.val + 12 - k.val) % 4, (Nat.mod_lt _ (by decide : 0 < 4)).trans (by decide : 4 < 12)⟩ : Fin 12)
      have hg : ∀ i, (g i).val % 4 = i.val % 4 ∧ (g i).val % 2 = i.val % 2 ∧
          (g i + 1 = g (i+1) ∨ (g i + 1 = k+4 ∧ g (i+1) = k ∧ (g i).val % 2 ≠ k.val % 2)) := by
        unfold g
        fin_cases k <;> decide
      let a := fun i => r (g i)
      have hw4 : walk4 a := by
        intro i
        obtain ⟨e1,e2,e3⟩ := hg i
        obtain ⟨ha,hb,hc',he⟩ := hr (g i)
        rw [e1] at hb hc'
        refine ⟨ha,hb,hc',?_⟩
        unfold a
        rw [← e2]
        rcases e3 with h|⟨h,h',hp⟩
        · rw [h] at he
          exact he
        rw [h] at he
        rw [h']
        unfold D at hk
        split at he <;> split at hk <;> split <;> first | omega | exact he.trans hk.symm
      refine ⟨a,⟨hw4,?_,?_⟩,?_,Finset.image_nonempty.mpr Finset.univ_nonempty⟩
      · have h : sr (a 0) ≠ sr (a 2) := fun h =>
          hpn (show pos (a 0).1.1 from (hw4 0).2.1) (show neg (a 2).1.1 from (hw4 2).2.1) (congrArg Prod.snd h)
        intro x y e
        fin_cases x <;> fin_cases y <;> first | rfl | exact (h e).elim | exact (h e.symm).elim
      · have h : sc (a 0) ≠ sc (a 2) := fun h =>
          hpn (show pos (a 0).1.2 from (hw4 0).2.2.1) (show neg (a 2).1.2 from (hw4 2).2.2.1) (congrArg Prod.snd h)
        intro x y e
        fin_cases x <;> fin_cases y <;> first | rfl | exact (h e).elim | exact (h e.symm).elim
      · intro e he
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
        exact Finset.mem_image_of_mem r (Finset.mem_univ (g i))
    right
    have hz (x : Fin 6) : (j x).val % 2 = 0 := by simp [j]
    have hsign (x : Fin 6) :
        (if x.val % 2 = 0 then pos (r (j x)).1.1 else neg (r (j x)).1.1) ∧
        (if x.val % 2 = 0 then pos (r (j x)).1.2 else neg (r (j x)).1.2) := by
      obtain ⟨_,u,v,_⟩ := hr (j x)
      have e1 : ((j x).val % 4 = 0 ∨ (j x).val % 4 = 3) ↔ x.val % 2 = 0 := by simp only [j]; omega
      have e2 : (j x).val % 4 < 2 ↔ x.val % 2 = 0 := by simp only [j]; omega
      simp only [e1] at u
      simp only [e2] at v
      exact ⟨u,v⟩
    have hin (a : Fin 6 → ℕ) (d : Fin 6 → ℕ) (p : ∀ x, if x.val % 2 = 0 then pos (d x) else neg (d x))
        (h : ∀ x y, j x + 4 = j y → (a x, sig (d x)) = (a y, sig (d y)) → False)
        (x y : Fin 6) (e : (a x, sig (d x)) = (a y, sig (d y))) : x = y := by
      have hp : x.val % 2 = y.val % 2 := by
        have e := congrArg Prod.snd e
        have u := p x
        have v := p y
        split at u <;> split at v <;> first | omega | exact (hpn u v e).elim | exact (hpn v u e.symm).elim
      have tri : ∀ x y : Fin 6, x.val % 2 = y.val % 2 → x = y ∨ j x + 4 = j y ∨ j y + 4 = j x := by
        unfold j
        decide
      rcases tri x y hp with t|t|t
      · exact t
      · exact (h x y t e).elim
      exact (h y x t e.symm).elim
    refine ⟨r,⟨hr,?_,?_⟩,Finset.Subset.refl _,Finset.image_nonempty.mpr Finset.univ_nonempty⟩
    · intro x y he
      refine hin (fun z => (r (j z)).2.1) (fun z => (r (j z)).1.1) (fun z => (hsign z).1) ?_ x y he
      intro u v huv e
      apply hd
      refine ⟨j u,?_⟩
      unfold D
      rw [ite_eq_left (hz u), huv]
      exact e
    · intro x y he
      refine hin (fun z => (r (j z)).2.2) (fun z => (r (j z)).1.2) (fun z => (hsign z).2) ?_ x y he
      intro u v huv e
      apply hd
      refine ⟨j u + 1,?_⟩
      have ho : (j u + 1).val % 2 ≠ 0 := by unfold j; fin_cases u <;> decide
      have hcc (z : Fin 6) : sc (r (j z)) = sc (r (j z + 1)) := by
        have t := (hr (j z)).2.2.2
        rwa [ite_eq_left (hz z)] at t
      unfold D
      rw [ite_eq_right ho,add_right_comm,huv,← hcc,← hcc]
      exact e
  exact hitBound E W edges12 f ring4 ring12 edges4 edges12
    (by
      intro r hr e he
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
      exact ((hw r hr).1 i).1.1)
    (fun r hr => (hw r hr).2) hc
    (fun _ => Finset.card_image_le.trans (by simp))
    (fun _ => Finset.card_image_le.trans (by simp))
    (fun r hr => extract r (hw r hr).1)
