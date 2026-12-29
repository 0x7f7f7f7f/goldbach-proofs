import Mathlib

namespace EllipticSeat

theorem orbit : (by
  classical
  exact
    (∀ (k Γ I V : Type) [Field k] [CharZero k] [IsAlgClosed k]
      [Group Γ] [Fintype I] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
      (r : ℕ) (σ : Γ →* Equiv.Perm I) (S : I → Set (Fin r))
      (M : I → Submodule k V) (z : I → (Fin r → k) →ₗ[k] V)
      (a : Γ → I → Equiv.Perm (Fin r)) (t : Γ → I → V ≃ₗ[k] V),
      let central := fun (i : I) (x : Fin r → k) => ∀ j ∈ S i, x j = 0
      let fixed := fun i : I => {x : V | ∀ g : Γ, (σ g i = i → t g i x = x)}
      ((∀ i, Function.Injective (z i)) →
      (∀ i, (S i = Set.univ → M i = ⊤)) →
      (∀ i x, (central i x → z i x ∈ M i)) →
      (∀ g i j, (a g i j ∈ S (σ g i) ↔ j ∈ S i)) →
      (∀ g i x, (central i x →
        t g i (z i x) = z (σ g i) (fun j => x ((a g i).symm j)))) →
      (∀ g i x, (x ∈ M i → t g i x ∈ M (σ g i))) →
      (∀ g h i x, t (g*h) i x = t g (σ h i) (t h i x)) →
      (∀ x : I → V, ((∀ i, x i ∈ M i) → (∀ g i, t g i (x i) = x (σ g i)) →
        ∀ i, ∃ y, central i y ∧ z i y = x i)) →
      ∀ i, (S i = Set.univ ↔ fixed i = {0})))) := by
  classical
  intro k Γ I V _ _ _ _ _ _ _ _ r σ S M z a t central fixed
    hinj hfull _ hperm hact hmem hcomp hh i
  constructor
  · intro hs
    ext v
    constructor
    · intro hv
      change ∀ g : Γ, σ g i = i → t g i v = v at hv
      have hvi : v ∈ M i := by rw [hfull i hs]; exact Submodule.mem_top
      let orb := fun j => ∃ g, σ g i = j
      let x := fun j => if h : orb j then t h.choose i v else 0
      have htrans (g : Γ) : x (σ g i) = t g i v := by
        have hg : orb (σ g i) := ⟨g, rfl⟩
        have hstab : σ (g⁻¹ * hg.choose) i = i := by
          rw [map_mul, Equiv.Perm.mul_apply, hg.choose_spec,
            ← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one]
          rfl
        have ht := hcomp g (g⁻¹ * hg.choose) i v
        rw [mul_inv_cancel_left, hstab, hv _ hstab] at ht
        exact (dite_eq_left hg).trans ht
      have hx (j : I) : x j ∈ M j := by
        by_cases hj : orb j
        · obtain ⟨g, rfl⟩ := hj
          rw [htrans]
          exact hmem g i v hvi
        · simp only [x, dite_eq_right hj, Submodule.zero_mem]
      have he (g : Γ) (j : I) : t g j (x j) = x (σ g j) := by
        by_cases hj : orb j
        · obtain ⟨b, rfl⟩ := hj
          rw [htrans, ← hcomp, ← Equiv.Perm.mul_apply, ← map_mul, htrans]
        · have hgj : ¬ orb (σ g j) := by
            rintro ⟨b, hb⟩
            apply hj
            refine ⟨g⁻¹ * b, ?_⟩
            rw [map_mul, Equiv.Perm.mul_apply, hb, ← Equiv.Perm.mul_apply,
              ← map_mul, inv_mul_cancel, map_one]
            rfl
          simp only [x, dite_eq_right hj, dite_eq_right hgj, map_zero]
      have hxi := htrans 1
      rw [hv 1 (by simp), map_one, Equiv.Perm.one_apply] at hxi
      obtain ⟨y, hy, hzy⟩ := hh x hx he i
      have hy0 : y = 0 := funext (fun j => hy j (by rw [hs]; exact Set.mem_univ _))
      change v = 0
      rw [← hxi, ← hzy, hy0, map_zero]
    · rintro (rfl : v = 0)
      intro g _
      exact map_zero _
  · intro hf
    let y := fun j => if j ∈ S i then (0 : k) else 1
    have hy : central i y := by
      intro j hj
      exact ite_eq_left hj
    have hzy : z i y ∈ fixed i := by
      intro g hg
      have hu : (fun j => y ((a g i).symm j)) = y := by
        funext j
        have h := hperm g i ((a g i).symm j)
        rw [Equiv.apply_symm_apply, hg] at h
        simp only [y, h]
      rw [hact g i y hy, hu, hg]
    rw [hf] at hzy
    have hy0 : y = 0 := hinj i (hzy.trans (map_zero (z i)).symm)
    apply Set.eq_univ_of_forall
    intro j
    by_contra hj
    have h := congrFun hy0 j
    simp [y, hj] at h

end EllipticSeat

namespace EllipticSeat

abbrev linked (i j : Fin 6) : Prop :=
  let p := min i j
  let q := max i j
  (p = 0 ∧ q ∈ ([1,2,4] : List (Fin 6))) ∨
  (p = 2 ∧ q = 3) ∨ (p = 4 ∧ q = 5)

theorem fewLinks : ∀ x : Fin 6, x ≠ 0 → ∃ a b : Fin 6, ∀ y, linked x y → y = a ∨ y = b := by
  decide

theorem threeLinks : ∀ x i j l : Fin 6, linked x i → linked x j → linked x l →
    i ≠ j → i ≠ l → j ≠ l → x = 0 := by
  intro x i j l hi hj hl hij hil hjl
  by_contra hn
  obtain ⟨a, b, h⟩ := fewLinks x hn
  have h₁ := h i hi
  have h₂ := h j hj
  have h₃ := h l hl
  grind

theorem longLinks : ∀ x y : Fin 6, linked 0 x → linked x y → y ≠ 0 →
    (x = 2 ∧ y = 3) ∨ (x = 4 ∧ y = 5) := by
  decide

theorem otherLink : ∀ x : Fin 6, linked 0 x → x ≠ 2 → x ≠ 4 → x = 1 := by
  decide

theorem shortLinks : ∀ x y : Fin 6, x ∈ ({0,1,2,4} : Set (Fin 6)) →
    y ∈ ({0,1,2,4} : Set (Fin 6)) → linked x y → x = 0 ∨ y = 0 := by
  decide

theorem shortCap : ∀ z : Fin 6, z ∈ ({0,1,2,4} : Set (Fin 6)) → z ≠ 0 →
    ∃ x y : Fin 6, x ≠ y ∧ ∀ i : Fin 6, i ∈ ({0,1,2,4} : Set (Fin 6)) →
      i ≠ 0 → i ≠ z → i = x ∨ i = y := by
  decide

def armFlip (i : Fin 6) := if i = 2 then (4 : Fin 6) else if i = 3 then 5
    else if i = 4 then 2 else if i = 5 then 3 else i

theorem fullAction (a : Equiv.Perm (Fin 6)) (h0 : a 0 = 0)
    (he : ∀ x y, linked x y → linked (a x) (a y)) :
    (∀ i, a i = i) ∨ (∀ i, a i = armFlip i) := by
  have h1 := he 0 1 (by decide)
  have h2 := he 0 2 (by decide)
  have h4 := he 0 4 (by decide)
  rw [h0] at h1 h2 h4
  have h3 : a 3 ≠ 0 := h0 ▸ a.injective.ne (show (3 : Fin 6) ≠ 0 by decide)
  have h5 : a 5 ≠ 0 := h0 ▸ a.injective.ne (show (5 : Fin 6) ≠ 0 by decide)
  have h24 := a.injective.ne (show (2 : Fin 6) ≠ 4 by decide)
  have h12 := a.injective.ne (show (1 : Fin 6) ≠ 2 by decide)
  have h14 := a.injective.ne (show (1 : Fin 6) ≠ 4 by decide)
  rcases longLinks _ _ h2 (he 2 3 (by decide)) h3 with ⟨h₂,h₃⟩ | ⟨h₂,h₃⟩ <;>
    rcases longLinks _ _ h4 (he 4 5 (by decide)) h5 with ⟨h₄,h₅⟩ | ⟨h₄,h₅⟩
  · exact (h24 (h₂.trans h₄.symm)).elim
  · have h₁ := otherLink _ h1 (h₂ ▸ h12) (h₄ ▸ h14)
    left
    intro i
    fin_cases i <;> norm_num [h0,h₁,h₂,h₃,h₄,h₅]
  · have h₁ := otherLink _ h1 (h₄ ▸ h14) (h₂ ▸ h12)
    right
    intro i
    fin_cases i <;> norm_num [armFlip,h0,h₁,h₂,h₃,h₄,h₅]
  · exact (h24 (h₂.trans h₄.symm)).elim

theorem twoAction {C : Set (Fin 6)} (a : Equiv.Perm (Fin 6)) (h0 : a 0 = 0)
    (hC : ∀ i, a i ∈ C ↔ i ∈ C) (x y : Fin 6) (hxy : x ≠ y)
    (hc : ∀ i ∈ C, i ≠ 0 → i = x ∨ i = y) :
    (∀ i ∈ C, a i = i) ∨
      (∀ i ∈ C, a i = if i = 0 then 0 else if i = x then y else x) := by
  have both (i : Fin 6) (hi : i ∈ C) (hn : i ≠ 0) : a i = x ∨ a i = y :=
    hc _ ((hC i).mpr hi) (h0 ▸ a.injective.ne hn)
  by_cases he : ∀ i ∈ C, a i = i
  · exact Or.inl he
  right
  push Not at he
  obtain ⟨i, hi, hn⟩ := he
  have hne : i ≠ 0 := fun h => hn (h ▸ h0)
  have hu := hc i hi hne
  have hv := both i hi hne
  intro j hj
  by_cases hj0 : j = 0
  · simp [hj0, h0]
  have hh := hc j hj hj0
  have hk := both j hj hj0
  have heq := a.apply_eq_iff_eq (x := i) (y := j)
  grind

theorem bound : (by
  classical
  exact
    (∀ (e : Bool) (S : Set (Fin 6)),
      let all := if e then (Set.univ : Set (Fin 6)) else {0,1,2,4}
      let edge := fun i j : Fin 6 =>
        let p := min i j
        let q := max i j
        (p = 0 ∧ q ∈ ([1,2,4] : List (Fin 6))) ∨
        (p = 2 ∧ q = 3) ∨ (p = 4 ∧ q = 5)
      let perm := fun a : Equiv.Perm (Fin 6) =>
        (∀ i, (a i ∈ all ↔ i ∈ all)) ∧
        (∀ i j, (i ∈ all → j ∈ all → (edge (a i) (a j) ↔ edge i j))) ∧
        ∀ i, (a i ∈ S ↔ i ∈ S)
      let path := fun i j : Fin 6 => i ∈ S ∧ j ∈ S ∧ edge i j
      (S ⊂ all → ∀ v ∈ S,
        let C := {i | Relation.ReflTransGen path v i}
        let P := {f : ↥C → Fin 6 | ∃ a : Equiv.Perm (Fin 6), perm a ∧
          (∀ i, (a i ∈ C ↔ i ∈ C)) ∧ ∀ i, f i = a i.val}
        P.Finite ∧ Nat.card ↥P ≤ 2))) := by
  classical
  intro e S all edge perm path hS v hv C P
  have csub : C ⊆ S := by
    intro i hi
    rcases Relation.ReflTransGen.cases_tail hi with he | ⟨j, _, h⟩
    · exact he.symm ▸ hv
    · exact h.2.1
  have base (a : Equiv.Perm (Fin 6)) (ha : perm a) : a 0 = 0 := by
    have h01 := (ha.2.1 0 1 (by cases e <;> simp [all]) (by cases e <;> simp [all])).mpr
      (show linked 0 1 by decide)
    have h02 := (ha.2.1 0 2 (by cases e <;> simp [all]) (by cases e <;> simp [all])).mpr
      (show linked 0 2 by decide)
    have h04 := (ha.2.1 0 4 (by cases e <;> simp [all]) (by cases e <;> simp [all])).mpr
      (show linked 0 4 by decide)
    exact threeLinks _ _ _ _ h01 h02 h04 (a.injective.ne (by decide))
      (a.injective.ne (by decide)) (a.injective.ne (by decide))
  have cover : ∃ t : Fin 6 → Fin 6, ∀ a : Equiv.Perm (Fin 6), perm a →
      (∀ i, a i ∈ C ↔ i ∈ C) → (∀ i ∈ C, a i = i) ∨ (∀ i ∈ C, a i = t i) := by
    by_cases he : e = true
    · have hall : ∀ i, i ∈ all := by simp [all, he]
      refine ⟨armFlip, fun a ha _ => ?_⟩
      have hl : ∀ i j, linked i j → linked (a i) (a j) :=
        fun i j => (ha.2.1 i j (hall i) (hall j)).mpr
      exact (fullAction a (base a ha) hl).imp (fun h i _ => h i) (fun h i _ => h i)
    have hall : all = {0,1,2,4} := by simp [all, he]
    have sub : S ⊆ ({0,1,2,4} : Set (Fin 6)) := hall ▸ hS.1
    by_cases h0 : 0 ∈ S
    · obtain ⟨z, hz, hn⟩ := Set.exists_of_ssubset hS
      obtain ⟨x, y, hxy, hc⟩ := shortCap z (hall ▸ hz) (fun heq => hn (heq ▸ h0))
      refine ⟨fun i => if i = 0 then 0 else if i = x then y else x, fun a ha hC =>
        twoAction a (base a ha) hC x y hxy ?_⟩
      intro i hi hi0
      exact hc i (sub (csub hi)) hi0 (fun heq => hn (heq ▸ csub hi))
    · have sing (i : Fin 6) (hi : i ∈ C) : i = v := by
        rcases Relation.ReflTransGen.cases_tail hi with h | ⟨j, _, h⟩
        · exact h
        rcases shortLinks j i (sub h.1) (sub h.2.1) h.2.2 with h' | h'
        · exact (h0 (h' ▸ h.1)).elim
        · exact (h0 (h' ▸ h.2.1)).elim
      exact ⟨id, fun a _ hC => Or.inl fun i hi =>
        (sing (a i) ((hC i).mpr hi)).trans (sing i hi).symm⟩
  obtain ⟨t, ht⟩ := cover
  let f₁ : ↥C → Fin 6 := fun i => i.val
  let f₂ : ↥C → Fin 6 := fun i => t i.val
  have hP : P ⊆ {f₁, f₂} := by
    rintro f ⟨a, ha, hC, hf⟩
    rw [Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases ht a ha hC with h | h
    · exact Or.inl (funext fun i => (hf i).trans (h i.val i.property))
    · exact Or.inr (funext fun i => (hf i).trans (h i.val i.property))
  refine ⟨Set.toFinite _, ?_⟩
  change P.ncard ≤ 2
  exact (Set.ncard_le_ncard hP).trans ((Set.ncard_insert_le _ _).trans (by simp))

end EllipticSeat

namespace EllipticSeat

def diagram (C : Set (Fin 6)) : Prop :=
  ∃ (n : ℕ) (b : Bool) (f : Fin n → Fin 6),
    0 < n ∧ (b = true → 4 ≤ n) ∧ Function.Injective f ∧ Set.range f = C ∧
    ∀ i j : Fin n, (i < j →
      (linked (f i) (f j) ↔
        if b = true ∧ i.val = 0 then j.val = 2 else i.val+1 = j.val))

theorem orderNodes {u : Fin 6 → Bool} {n : ℕ} (b : Bool) (f : Fin n → Fin 6)
    (h : 0 < n ∧ (b = true → 4 ≤ n) ∧
      (∀ i j, f i = f j → i = j) ∧
      (∀ x : Fin 6, (∃ i, f i = x) ↔ u x = true) ∧
      ∀ i j : Fin n, (i < j →
        (linked (f i) (f j) ↔
          if b = true ∧ i.val = 0 then j.val = 2 else i.val+1 = j.val))) :
    diagram {x | u x = true} := by
  obtain ⟨hn, hb, hi, hr, he⟩ := h
  exact ⟨n, b, f, hn, hb, fun _ _ => hi _ _, Set.ext hr, he⟩

abbrev admissible (a b c d e f : Bool) : Prop :=
  (a || b || c || d || e || f) = true ∧
  (a && b && c && d && e && f) = false ∧
  (a = true → d = true → c = true) ∧
  (a = true → f = true → e = true) ∧
  (a = false → b = true → (c || d || e || f) = false) ∧
  (a = false → (c || d) = true → (e || f) = false)

theorem classify (a b c d e f : Bool) (h : admissible a b c d e f) :
    diagram {x | ![a,b,c,d,e,f] x = true} := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f
  all_goals try exact absurd h (by decide)
  · exact orderNodes false ![5] (by decide)
  · exact orderNodes false ![4] (by decide)
  · exact orderNodes false ![4,5] (by decide)
  · exact orderNodes false ![3] (by decide)
  · exact orderNodes false ![2] (by decide)
  · exact orderNodes false ![2,3] (by decide)
  · exact orderNodes false ![1] (by decide)
  · exact orderNodes false ![0] (by decide)
  · exact orderNodes false ![0,4] (by decide)
  · exact orderNodes false ![0,4,5] (by decide)
  · exact orderNodes false ![0,2] (by decide)
  · exact orderNodes false ![2,0,4] (by decide)
  · exact orderNodes false ![2,0,4,5] (by decide)
  · exact orderNodes false ![0,2,3] (by decide)
  · exact orderNodes false ![3,2,0,4] (by decide)
  · exact orderNodes false ![3,2,0,4,5] (by decide)
  · exact orderNodes false ![0,1] (by decide)
  · exact orderNodes false ![1,0,4] (by decide)
  · exact orderNodes false ![1,0,4,5] (by decide)
  · exact orderNodes false ![1,0,2] (by decide)
  · exact orderNodes true ![1,2,0,4] (by decide)
  · exact orderNodes true ![1,2,0,4,5] (by decide)
  · exact orderNodes false ![1,0,2,3] (by decide)
  · exact orderNodes true ![1,4,0,2,3] (by decide)

theorem connectedDiagram (S : Set (Fin 6)) (v : Fin 6) (hv : v ∈ S) (hprop : ¬ Set.univ ⊆ S) :
    diagram {i | Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ linked x y) v i} := by
  classical
  let path := fun x y => x ∈ S ∧ y ∈ S ∧ linked x y
  let C := {i | Relation.ReflTransGen path v i}
  have hvC : v ∈ C := Relation.ReflTransGen.refl
  have hCS : C ⊆ S := by
    intro i hi
    change Relation.ReflTransGen path v i at hi
    cases hi with
    | refl => exact hv
    | tail _ h => exact h.2.1
  have cut (p : Fin 6 → Bool) (s : Fin 6)
      (hp : ∀ i j, linked i j → p i ≠ p j → i = s ∨ j = s)
      (hs : s ∉ C) : ∀ i ∈ C, ∀ j ∈ C, p i = p j := by
    have aux : ∀ i ∈ C, p i = p v := by
      intro i hi
      change Relation.ReflTransGen path v i at hi
      induction hi with
      | refl => rfl
      | @tail x y hx hxy ih =>
        have h : p x = p y := by
          by_contra h
          rcases hp x y hxy.2.2 h with he | he
          · exact hs (he ▸ (show x ∈ C from hx))
          · exact hs (he ▸ (show y ∈ C from hx.tail hxy))
        exact h.symm.trans ih
    exact fun i hi j hj => (aux i hi).trans (aux j hj).symm
  let u := fun i => decide (i ∈ C)
  have hu (i : Fin 6) : u i = true ↔ i ∈ C := decide_eq_true_iff
  have hf (i : Fin 6) : u i = false ↔ i ∉ C := by
    simp [u]
  have hadm : admissible (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [Bool.or_eq_true, hu]
      fin_cases v <;> simp_all only [Fin.zero_eta, Fin.reduceFinMk] <;> tauto
    · suffices h : ¬ (u 0 && u 1 && u 2 && u 3 && u 4 && u 5) = true from
        Bool.eq_false_iff.mpr (by simpa using h)
      simp only [Bool.and_eq_true, hu]
      rintro ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩
      apply hprop
      intro i _
      apply hCS
      fin_cases i <;> assumption
    · intro h0 h3
      rw [hu]
      by_contra h2
      exact absurd (cut (fun i => i == 3) 2 (by decide) h2 0 ((hu _).mp h0) 3
        ((hu _).mp h3)) (by decide)
    · intro h0 h5
      rw [hu]
      by_contra h4
      exact absurd (cut (fun i => i == 5) 4 (by decide) h4 0 ((hu _).mp h0) 5
        ((hu _).mp h5)) (by decide)
    · intro h0 h1
      have h := cut (fun i => i == 1) 0 (by decide) ((hf _).mp h0) 1 ((hu _).mp h1)
      have hrest (j) (hj : (1 : Fin 6) ≠ j) : u j = false :=
        (hf _).mpr fun hj' => hj (eq_of_beq ((h j hj').symm.trans (by decide))).symm
      rw [hrest 2 (by decide), hrest 3 (by decide), hrest 4 (by decide), hrest 5 (by decide)]
      rfl
    · intro h0 hc
      let p := fun i : Fin 6 => i == 2 || i == 3
      have h := cut p 0 (by decide) ((hf _).mp h0)
      have hx (j) (hj : p j = false) : u j = false := by
        apply (hf _).mpr
        intro hj'
        rcases Bool.or_eq_true _ _ |>.mp hc with h2 | h3
        · exact absurd ((h 2 ((hu _).mp h2) j hj').trans hj) (by decide)
        · exact absurd ((h 3 ((hu _).mp h3) j hj').trans hj) (by decide)
      rw [hx 4 (by decide), hx 5 (by decide)]
      rfl
  have heq : C = {x | ![u 0, u 1, u 2, u 3, u 4, u 5] x = true} := by
    ext i
    fin_cases i <;> exact (hu _).symm
  change diagram C
  rw [heq]
  exact classify _ _ _ _ _ _ hadm

end EllipticSeat

theorem Conjectures.LanglandsBridges.EllipticLeviFullComponentTest : (by
  classical
  exact
    (∀ (k Γ I V : Type) [Field k] [CharZero k] [IsAlgClosed k]
      [Group Γ] [Fintype I] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
      (r : ℕ) (σ : Γ →* Equiv.Perm I) (S : I → Set (Fin r))
      (M : I → Submodule k V) (z : I → (Fin r → k) →ₗ[k] V)
      (a : Γ → I → Equiv.Perm (Fin r)) (t : Γ → I → V ≃ₗ[k] V),
      let central := fun (i : I) (x : Fin r → k) => ∀ j ∈ S i, x j = 0
      let fixed := fun i : I => {x : V | ∀ g : Γ, (σ g i = i → t g i x = x)}
      ((∀ i, Function.Injective (z i)) →
      (∀ i, (S i = Set.univ → M i = ⊤)) →
      (∀ i x, (central i x → z i x ∈ M i)) →
      (∀ g i j, (a g i j ∈ S (σ g i) ↔ j ∈ S i)) →
      (∀ g i x, (central i x →
        t g i (z i x) = z (σ g i) (fun j => x ((a g i).symm j)))) →
      (∀ g i x, (x ∈ M i → t g i x ∈ M (σ g i))) →
      (∀ g h i x, t (g*h) i x = t g (σ h i) (t h i x)) →
      (∀ x : I → V, ((∀ i, x i ∈ M i) → (∀ g i, t g i (x i) = x (σ g i)) →
        ∀ i, ∃ y, central i y ∧ z i y = x i)) →
      ∀ i, (S i = Set.univ ↔ fixed i = {0}))) ∧
    (∀ (e : Bool) (S : Set (Fin 6)),
      let all := if e then (Set.univ : Set (Fin 6)) else {0,1,2,4}
      let edge := fun i j : Fin 6 =>
        let p := min i j
        let q := max i j
        (p = 0 ∧ q ∈ ([1,2,4] : List (Fin 6))) ∨
        (p = 2 ∧ q = 3) ∨ (p = 4 ∧ q = 5)
      let perm := fun a : Equiv.Perm (Fin 6) =>
        (∀ i, (a i ∈ all ↔ i ∈ all)) ∧
        (∀ i j, (i ∈ all → j ∈ all → (edge (a i) (a j) ↔ edge i j))) ∧
        ∀ i, (a i ∈ S ↔ i ∈ S)
      let path := fun i j : Fin 6 => i ∈ S ∧ j ∈ S ∧ edge i j
      (S ⊂ all → ∀ v ∈ S,
        let C := {i | Relation.ReflTransGen path v i}
        let P := {f : ↥C → Fin 6 | ∃ a : Equiv.Perm (Fin 6), perm a ∧
          (∀ i, (a i ∈ C ↔ i ∈ C)) ∧ ∀ i, f i = a i.val}
        P.Finite ∧ Nat.card ↥P ≤ 2 ∧
        ∃ (n : ℕ) (b : Bool) (f : Fin n → Fin 6),
          0 < n ∧ (b = true → 4 ≤ n) ∧ Function.Injective f ∧ Set.range f = C ∧
          ∀ i j : Fin n, (i < j →
            (edge (f i) (f j) ↔
              if b = true ∧ i.val = 0 then j.val = 2 else i.val+1 = j.val))))) := by
  classical
  refine ⟨EllipticSeat.orbit, ?_⟩
  intro e S all edge perm path hS v hv C P
  have hp : ¬ Set.univ ⊆ S := fun h => hS.2 (Set.Subset.trans (Set.subset_univ _) h)
  have hb := EllipticSeat.bound e S hS v hv
  exact ⟨hb.1, hb.2, EllipticSeat.connectedDiagram S v hv hp⟩
