import Mathlib

theorem Conjectures.Liuxiv.Oai158HeckeResidue : (∀ (K : Type) [Field K] (V W : Type) [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] (b : V ≃ₗ[K] Module.Dual K W) (A : ℕ → Module.End K V) (n : ℕ), (∀ f : Module.Dual K (Fin n → W), ∃! x : Fin n → V, ∀ y : Fin n → W, f y = ∑ a : Fin n, b (∑ i : Fin n, if i ≤ a then A (a.val - i.val) (x i) else 0) (y (Fin.rev a))) ↔ n = 0 ∨ Function.Bijective (A 0)) := by
  classical
  intro K _ V W _ _ _ _ b A n
  let T := fun (x : Fin n → V) (a : Fin n) =>
    ∑ i : Fin n, if i ≤ a then A (a.val - i.val) (x i) else 0
  let E : (Fin n → V) ≃ Module.Dual K (Fin n → W) :=
    (Equiv.arrowCongr Fin.revPerm b.toEquiv).trans
      (LinearMap.lsum K (fun _ : Fin n => W) K).toEquiv
  have he (x : Fin n → V) (y : Fin n → W) :
      E x y = ∑ a : Fin n, b (x a) (y (Fin.rev a)) := by
    change (LinearMap.lsum K (fun _ : Fin n => W) K (fun a => b (x (Fin.rev a)))) y = _
    rw [LinearMap.lsum_apply,LinearMap.sum_apply]
    simpa using (Equiv.sum_comp (Fin.revPerm (n := n))
      (fun i => b (x i) (y (Fin.rev i))))
  have hrep (f : Module.Dual K (Fin n → W)) (x : Fin n → V) :
      (∀ y, f y = ∑ a : Fin n, b (T x a) (y (Fin.rev a))) ↔ T x = E.symm f := by
    rw [← E.apply_eq_iff_eq_symm_apply]
    simp_rw [← he]
    exact ⟨fun h => LinearMap.ext (fun y => (h y).symm),fun h y => by rw [h]⟩
  have hred : (∀ f : Module.Dual K (Fin n → W), ∃! x : Fin n → V,
      ∀ y, f y = ∑ a : Fin n, b (T x a) (y (Fin.rev a))) ↔ Function.Bijective T := by
    simp_rw [hrep]
    rw [Function.bijective_iff_existsUnique]
    constructor
    · intro h y
      simpa using h (E y)
    · intro h f
      exact h (E.symm f)
  refine hred.trans ?_
  let S := fun (x : Fin n → V) (a : Fin n) =>
    ∑ i : Fin n, if i < a then A (a.val - i.val) (x i) else 0
  have splitT (x : Fin n → V) (a : Fin n) : T x a = S x a + A 0 (x a) := by
    have e : A 0 (x a) = ∑ i : Fin n, if i = a then A 0 (x i) else 0 := by simp
    unfold T S
    rw [e, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    rcases lt_trichotomy i a with hi|rfl|hi
    · simp [hi,hi.le,hi.ne]
    · simp
    · simp [hi.not_ge,hi.not_gt,hi.ne']
  have sdep (x y : Fin n → V) (a : Fin n) (h : ∀ i, i < a → x i = y i) :
      S x a = S y a := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i < a
    · simp [hi,h i hi]
    · simp [hi]
  constructor
  · intro hb
    by_cases hn : n = 0
    · exact Or.inl hn
    right
    let l : Fin n := ⟨n-1,by omega⟩
    let o : Fin n := ⟨0,by omega⟩
    constructor
    · intro u v huv
      let x := fun t : V => fun i : Fin n => if i = l then t else 0
      have ex : T (x u) = T (x v) := by
        funext a
        rw [splitT,splitT,sdep (x u) (x v) a]
        · by_cases ha : a = l <;> simp [x,ha,huv]
        · intro i hi
          have hne : i ≠ l := by intro e; subst i; change n-1 < a.val at hi; omega
          simp [x,hne]
      simpa [x] using congrFun (hb.1 ex) l
    · intro v
      obtain ⟨x,hx⟩ := hb.2 (fun _ => v)
      refine ⟨x o,?_⟩
      have h := congrFun hx o
      rw [splitT] at h
      have hs : S x o = 0 := Finset.sum_eq_zero fun i _ => if_neg (by change ¬ i.val < 0; omega)
      simpa [hs] using h
  · rintro (rfl | hb)
    · exact ⟨fun x y _ => Subsingleton.elim _ _, fun x => ⟨x,Subsingleton.elim _ _⟩⟩
    constructor
    · intro x y h
      funext a
      refine (wellFounded_lt (α := Fin n)).induction (C := fun a => x a = y a) a ?_
      · intro a ih
        have eq := congrFun h a
        rw [splitT,splitT,sdep x y a ih] at eq
        exact hb.1 (add_left_cancel eq)
    · intro y
      let inv := Equiv.ofBijective (A 0) hb
      let step := fun (a : Fin n) (prev : ∀ i : Fin n, i < a → V) =>
        inv.symm (y a - S (fun i => if h : i < a then prev i h else 0) a)
      let x : Fin n → V := wellFounded_lt.fix (C := fun _ : Fin n => V) step
      refine ⟨x,?_⟩
      funext a
      have h : x a = step a (fun i _ => x i) := WellFounded.fix_eq _ step _
      rw [splitT,h]
      unfold step
      have hS : S (fun i => if _ : i < a then x i else 0) a = S x a := by
        apply sdep
        intro i hi
        simp [hi]
      rw [hS]
      change S x a + inv (inv.symm _) = _
      rw [Equiv.apply_symm_apply, add_sub_cancel]
