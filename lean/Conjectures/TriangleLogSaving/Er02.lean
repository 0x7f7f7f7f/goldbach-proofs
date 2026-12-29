import Mathlib

private theorem graphBound {D : Type} (R : Finset D) (adj : D → D → Prop) [DecidableRel adj]
    (hr : ∀ x, adj x x) (hs : ∀ x y, adj x y → adj y x) :
    ∃ P ⊆ R, (∀ x ∈ P, ∀ y ∈ P, x ≠ y → ¬ adj x y) ∧
      R.card^2 ≤ (∑ x ∈ R, (R.filter (adj x)).card) * P.card := by
  classical
  have step (n d m k : ℕ) (h : n^2 ≤ m*k) : (n+d)^2 ≤ (m+d^2)*(k+1) := by
    have h2 : (n*d)^2 ≤ m*(k*d^2) := by
      rw [mul_pow, ← mul_assoc]
      exact Nat.mul_le_mul_right _ h
    calc
      _ = n^2 + 2*(n*d) + d^2 := by ring
      _ ≤ m*k + (m + k*d^2) + d^2 :=
        Nat.add_le_add_right (Nat.add_le_add h
          (two_mul_le_add_of_sq_le_mul (Nat.zero_le _) (Nat.zero_le _) h2)) _
      _ = _ := by ring
  induction R using Finset.strongInductionOn with
  | _ R ih =>
    rcases R.eq_empty_or_nonempty with he|hne
    · subst R
      exact ⟨∅, by simp⟩
    obtain ⟨x,hx,hm⟩ := R.exists_min_image (fun y => (R.filter (adj y)).card) hne
    let N := R.filter (adj x)
    have hn : N ⊆ R := Finset.filter_subset _ _
    have hxn : x ∈ N := Finset.mem_filter.mpr ⟨hx, hr x⟩
    obtain ⟨P,hp,hi,hd⟩ := ih (R \ N) (Finset.sdiff_ssubset hn ⟨x,hxn⟩)
    have hxP : x ∉ P := fun h => (Finset.mem_sdiff.mp (hp h)).2 hxn
    have hnot (y : D) (hy : y ∈ P) : ¬ adj x y := by
      obtain ⟨hyR,hyN⟩ := Finset.mem_sdiff.mp (hp hy)
      exact fun h => hyN (Finset.mem_filter.mpr ⟨hyR,h⟩)
    refine ⟨insert x P, Finset.insert_subset hx (hp.trans Finset.sdiff_subset), ?_, ?_⟩
    · intro u hu v hv huv
      rcases Finset.mem_insert.mp hu with hux|huP
      · subst u
        exact hnot v (Finset.mem_of_mem_insert_of_ne hv huv.symm)
      rcases Finset.mem_insert.mp hv with hvx|hvP
      · subst v
        exact fun h => hnot u huP (hs _ _ h)
      exact hi u huP v hvP huv
    · have hsmall : (∑ y ∈ R \ N, ((R \ N).filter (adj y)).card) ≤
          ∑ y ∈ R \ N, (R.filter (adj y)).card :=
        Finset.sum_le_sum fun y _ =>
          Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)
      have hbig : N.card^2 ≤ ∑ y ∈ N, (R.filter (adj y)).card := by
        calc
          _ = ∑ _ ∈ N, N.card := by simp [pow_two]
          _ ≤ _ := Finset.sum_le_sum fun y hy => hm y (hn hy)
      have hsum := Nat.add_le_add hsmall hbig
      rw [Finset.sum_sdiff hn] at hsum
      rw [Finset.card_insert_of_notMem hxP, ← Finset.card_sdiff_add_card_eq_card hn]
      exact (step _ N.card _ _ hd).trans (Nat.mul_le_mul_right _ hsum)

private theorem crossCount {D E : Type} [DecidableEq E] (R : Finset D) (F : Finset E)
    (S : D → Finset E) (p q : D → E) (hS : ∀ x ∈ R, S x ⊆ F) (hp : Set.InjOn p ↑R)
    (hq : Set.InjOn q ↑R) (hpq : ∀ x ∈ R, ∀ y ∈ R, p x ≠ q y)
    (h4 : ∀ x ∈ R, ((S x) ∩ (R.image p ∪ R.image q)).card ≤ 4) :
    let edges := fun x => insert (p x) (insert (q x) (S x))
    let load := fun e => (R.filter fun x => e ∈ S x).card
    (∑ x ∈ R, (R.filter fun y => ¬ Disjoint (edges x) (edges y)).card) ≤
      9 * R.card + ∑ e ∈ F, load e * (load e - 1) := by
  classical
  intro edges load
  let C := fun x => R.filter fun y => p y ∈ S x ∨ q y ∈ S x
  let B := fun x => R.filter fun y => p x ∈ S y ∨ q x ∈ S y
  let M := fun x => (F.filter fun e => e ∈ S x).biUnion fun e =>
    (R.filter fun y => e ∈ S y).erase x
  have hc (x : D) (hx : x ∈ R) : (C x).card ≤ 4 := by
    refine le_trans ?_ (h4 x hx)
    refine Finset.card_le_card_of_injOn (fun y => if p y ∈ S x then p y else q y) ?_ ?_
    · intro y hy
      obtain ⟨hyR,h⟩ := Finset.mem_filter.mp hy
      dsimp only
      split
      · exact Finset.mem_inter.mpr ⟨by assumption, Finset.mem_union_left _
          (Finset.mem_image_of_mem p hyR)⟩
      · exact Finset.mem_inter.mpr ⟨h.resolve_left (by assumption), Finset.mem_union_right _
          (Finset.mem_image_of_mem q hyR)⟩
    · intro y hy z hz he
      have hyR := (Finset.mem_filter.mp hy).1
      have hzR := (Finset.mem_filter.mp hz).1
      dsimp only at he
      split at he <;> split at he
      · exact hp hyR hzR he
      · exact False.elim (hpq y hyR z hzR he)
      · exact False.elim (hpq z hzR y hyR he.symm)
      · exact hq hyR hzR he
  have hcb : (∑ x ∈ R, (B x).card) = ∑ x ∈ R, (C x).card := by
    unfold B C
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    exact Finset.sum_comm
  have hm (x : D) (hx : x ∈ R) : (M x).card ≤
      ∑ e ∈ F, if e ∈ S x then load e - 1 else 0 := by
    rw [← Finset.sum_filter]
    unfold M
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum ?_)
    intro e he
    have hxe : x ∈ R.filter fun y => e ∈ S y :=
      Finset.mem_filter.mpr ⟨hx, (Finset.mem_filter.mp he).2⟩
    exact (Finset.card_erase_of_mem hxe).le
  have hh (x : D) (hx : x ∈ R) :
      (R.filter fun y => ¬ Disjoint (edges x) (edges y)).card ≤
        1 + (C x).card + (B x).card + (M x).card := by
    have hsub : (R.filter fun y => ¬ Disjoint (edges x) (edges y)) ⊆
        {x} ∪ C x ∪ B x ∪ M x := by
      intro y hy
      obtain ⟨hyR,h⟩ := Finset.mem_filter.mp hy
      obtain ⟨e,hex,hey⟩ := Finset.not_disjoint_iff.mp h
      simp only [Finset.mem_union, Finset.mem_singleton]
      by_cases hyx : y = x
      · exact .inl (.inl (.inl hyx))
      simp only [edges, Finset.mem_insert] at hex hey
      have equal : p x ≠ p y := fun h => hyx (hp hx hyR h).symm
      have equal' : q x ≠ q y := fun h => hyx (hq hx hyR h).symm
      rcases hex with hpx|hqx|hse
      · subst e
        have h' := (hey.resolve_left equal).resolve_left (hpq x hx y hyR)
        exact .inl (.inr (Finset.mem_filter.mpr ⟨hyR, .inl h'⟩))
      · subst e
        have h' := (hey.resolve_left (hpq y hyR x hx).symm).resolve_left equal'
        exact .inl (.inr (Finset.mem_filter.mpr ⟨hyR, .inr h'⟩))
      rcases hey with hpy|hqy|hsy
      · subst e
        exact .inl (.inl (.inr (Finset.mem_filter.mpr ⟨hyR, .inl hse⟩)))
      · subst e
        exact .inl (.inl (.inr (Finset.mem_filter.mpr ⟨hyR, .inr hse⟩)))
      exact .inr (Finset.mem_biUnion.mpr ⟨e, Finset.mem_filter.mpr ⟨hS x hx hse, hse⟩,
        Finset.mem_erase.mpr ⟨hyx, Finset.mem_filter.mpr ⟨hyR,hsy⟩⟩⟩)
    refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
    apply Nat.add_le_add_right
    refine (Finset.card_union_le _ _).trans ?_
    apply Nat.add_le_add_right
    simpa only [Finset.card_singleton] using Finset.card_union_le {x} (C x)
  have hct := Finset.sum_le_sum hc
  rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id] at hct
  have hmt := Finset.sum_le_sum hm
  rw [Finset.sum_comm (s := R) (t := F)] at hmt
  simp_rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.cast_id] at hmt
  refine (Finset.sum_le_sum hh).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, hcb,
    Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
  exact Nat.add_le_add (by omega) hmt

set_option maxHeartbeats 1400000 in
theorem Conjectures.TriangleLogSaving.Er02 : (open scoped Classical in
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
∀ R : Finset (Fin 12 → ((ℕ × ℕ) × (ℕ × ℕ))), (∀ r ∈ R, ring12 r) →
 (∀ r ∈ R, ∀ t ∈ R, r ≠ t → r 1 ≠ t 1 ∧ r 2 ≠ t 2) →
 let load := fun e : ((ℕ × ℕ) × (ℕ × ℕ)) => (R.filter fun r => ∃ i : Fin 12, i ≠ 1 ∧ i ≠ 2 ∧ r i = e).card
 let D := ∑ e ∈ E, load e * (load e - 1)
 ∃ P, P ⊆ R ∧ pack12 P ∧ R.card^2 ≤ (9 * R.card + D) * P.card) := by
  classical
  intro n _ _ L m J E c sig sr sc pos neg allowed walk12 ring12 edges12 pack12 R hR hd load D
  let A := (ℕ × ℕ) × (ℕ × ℕ)
  let T := Fin 12 → A
  let p := fun r : T => r 1
  let q := fun r : T => r 2
  let I := (Finset.univ : Finset (Fin 12)).filter fun i => i ≠ 1 ∧ i ≠ 2
  let S := fun r : T => I.image r
  have hs (r : T) (hr : r ∈ R) : S r ⊆ E := by
    intro e he
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
    exact ((hR r hr).1 i).1.1
  have hp : Set.InjOn p ↑R := by
    intro x hx y hy he
    exact Classical.byContradiction fun h => (hd x hx y hy h).1 he
  have hq : Set.InjOn q ↑R := by
    intro x hx y hy he
    exact Classical.byContradiction fun h => (hd x hx y hy h).2 he
  have hpq (x : T) (hx : x ∈ R) (y : T) (hy : y ∈ R) : p x ≠ q y := by
    have ha : pos (p x).1.2 := ((hR x hx).1 1).2.2.1
    have hb : neg (q y).1.2 := ((hR y hy).1 2).2.2.1
    intro e
    rw [e] at ha
    linarith [ha.1,hb.1]
  have h4 (x : T) (hx : x ∈ R) : (S x ∩ (R.image p ∪ R.image q)).card ≤ 4 := by
    let K : Finset (Fin 12) := {5,6,9,10}
    have hsub : S x ∩ (R.image p ∪ R.image q) ⊆ K.image x := by
      intro e he
      obtain ⟨h1,h2⟩ := Finset.mem_inter.mp he
      have hneg : neg e.1.1 := by
        rcases Finset.mem_union.mp h2 with h|h
        · obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
          exact ((hR y hy).1 1).2.1
        · obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
          exact ((hR y hy).1 2).2.1
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h1
      refine Finset.mem_image.mpr ⟨i,?_,rfl⟩
      have hm : ¬ (i.val % 4 = 0 ∨ i.val % 4 = 3) := by
        intro h
        have hp' := ((hR x hx).1 i).2.1
        rw [ite_eq_left h] at hp'
        linarith [hp'.1,hneg.1]
      exact (by decide : ∀ i : Fin 12, i ≠ 1 ∧ i ≠ 2 → ¬ (i.val % 4 = 0 ∨ i.val % 4 = 3) →
        i ∈ ({5,6,9,10} : Finset (Fin 12))) i (Finset.mem_filter.mp hi).2 hm
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by decide))
  let M := fun x : T => insert (p x) (insert (q x) (S x))
  have hm (x : T) : edges12 x = M x := by
    ext e
    simp only [edges12,M,p,q,S,I,Finset.mem_insert,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨i,rfl⟩
      by_cases hi : i = 1
      · exact Or.inl (by rw [hi])
      by_cases hj : i = 2
      · exact Or.inr (Or.inl (by rw [hj]))
      exact Or.inr (Or.inr ⟨i,⟨hi,hj⟩,rfl⟩)
    · rintro (h|h|⟨i,_,h⟩)
      · exact ⟨1,h.symm⟩
      · exact ⟨2,h.symm⟩
      exact ⟨i,h⟩
  have hl (e : A) : (R.filter fun x => e ∈ S x).card = load e := by
    apply congrArg Finset.card
    ext r
    unfold S I
    simp only [Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and,and_assoc]
  have hb := crossCount R E S p q hs hp hq hpq h4
  dsimp only at hb
  have hsum : (∑ e ∈ E, (R.filter fun x => e ∈ S x).card * ((R.filter fun x => e ∈ S x).card - 1)) = D := by
    unfold D
    apply Finset.sum_congr rfl
    intro e _
    rw [hl e]
  have hb2 := hb.trans (Nat.add_le_add_left hsum.le _)
  let adj := fun x y : T => ¬ Disjoint (M x) (M y)
  have hself (x : T) : adj x x :=
    fun h => Finset.disjoint_left.mp h (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _)
  obtain ⟨P,hP,ha,hb'⟩ := graphBound R adj hself (fun _ _ h d => h d.symm)
  refine ⟨P,hP,⟨fun x hx => hR x (hP hx),?_⟩,hb'.trans (Nat.mul_le_mul_right _ hb2)⟩
  intro x hx y hy he
  rw [hm,hm]
  exact not_not.mp (ha x hx y hy he)
