import Mathlib

namespace ThickSeat

theorem tower (k : Type*) [Field k] (A W : ℕ → Type*)
    [∀ n, CommRing (A n)] [∀ n, Algebra k (A n)]
    [∀ n, AddCommGroup (W n)] [∀ n, Module k (W n)]
    [∀ n, Module (A n) (W n)] [∀ n, IsScalarTower k (A n) (W n)]
    (p : ∀ n, A (n+1) →ₐ[k] A n) (u : ∀ n, W (n+1) →ₗ[k] W n)
    (hb : ∀ n, Nonempty (A n ≃ₗ[A n] W n))
    (hp : ∀ n, Function.Surjective (u n) ∧ (∀ a, IsUnit (p n a) → IsUnit a) ∧
      ∀ a w, u n (a • w) = p n a • u n w) :
    ∃ e : ∀ n, A n ≃ₗ[A n] W n, ∀ n z, u n (e (n+1) z) = e n (p n z) := by
  classical
  let B (n : ℕ) := A n ≃ₗ[A n] W n
  have step (n : ℕ) (e : B n) : ∃ f : B (n+1), ∀ z, u n (f z) = e (p n z) := by
    obtain ⟨f⟩ := hb (n+1)
    obtain ⟨surj, liftUnit, compat⟩ := hp n
    obtain ⟨w, hw⟩ := surj (e 1)
    obtain ⟨a, rfl⟩ := f.surjective w
    have ha : IsUnit a := by
      apply liftUnit
      apply IsUnit.of_mul_eq_one (e.symm (u n (f 1)))
      have eq : p n a • u n (f 1) = e 1 := by
        rw [← compat, ← f.map_smul, smul_eq_mul, mul_one, hw]
      rw [← smul_eq_mul, ← e.symm.map_smul, eq, e.symm_apply_apply]
    refine ⟨(ha.unit.mulRightLinearEquiv (A (n+1))).trans f, ?_⟩
    intro z
    change u n (f (z • a)) = e (p n z)
    rw [f.map_smul, compat, hw, ← e.map_smul, smul_eq_mul, mul_one]
  choose nextE hnext using step
  let e : ∀ n, B n := Nat.rec (motive := B) (Classical.choice (hb 0)) nextE
  exact ⟨e, fun n => hnext n (e n)⟩

end ThickSeat

theorem Conjectures.LanglandsBridges.ThickeningWhittakerNaturalTor : (by
  classical
  exact
    ∀ (k I : Type*) [Field k]
      (A W : ℕ → Type*) [∀ n, CommRing (A n)] [∀ n, Algebra k (A n)]
      [∀ n, AddCommGroup (W n)] [∀ n, Module k (W n)]
      [∀ n, Module (A n) (W n)] [∀ n, IsScalarTower k (A n) (W n)]
      (p : ∀ n, A (n+1) →ₐ[k] A n) (u : ∀ n, W (n+1) →ₗ[k] W n)
      (X Y : I → Type*) [∀ i, AddCommGroup (X i)] [∀ i, Module k (X i)]
      [∀ i, AddCommGroup (Y i)] [∀ i, Module k (Y i)]
      (r : I → ℕ) (m : I → ℕ → ℕ)
      (d : ∀ i j, Matrix (Fin (m i j)) (Fin (m i (j+1))) (A (r i)))
      (a : ∀ i, (Fin (m i 0) → A (r i)) →ₗ[k] X i)
      (b : ∀ i, (Fin (m i 0) → W (r i)) →ₗ[k] Y i)
      (F : ∀ i n, X i →ₗ[k] (W n →ₗ[k] Y i))
      (H : ∀ i j, Set ((X i →ₗ[k] X j) × (Y i →ₗ[k] Y j))),
      let δ := fun i j (v : Fin (m i (j+1)) → W (r i)) (l : Fin (m i j)) =>
        ∑ h, d i j l h • v h
      (∀ n, Nonempty (A n ≃ₗ[A n] W n)) →
      (∀ n, Function.Surjective (u n) ∧
        (∀ a, (IsUnit (p n a) → IsUnit a)) ∧
        ∀ a w, u n (a • w) = p n a • u n w) →
      (∀ i, Function.Surjective (a i) ∧ Function.Surjective (b i) ∧
        (∀ x, (a i x = 0 ↔ x ∈ Set.range (d i 0).mulVec)) ∧
        (∀ y, (b i y = 0 ↔ y ∈ Set.range (δ i 0))) ∧
        (∀ j x, ((d i j).mulVec x = 0 ↔ x ∈ Set.range (d i (j+1)).mulVec)) ∧
        ∀ x w, F i (r i) (a i x) w = b i (fun h => x h • w)) →
      (∀ i n, (r i ≤ n → ∀ x w, F i (n+1) x w = F i n x (u n w))) →
      (∀ i j (f : X i →ₗ[k] X j) (g : Y i →ₗ[k] Y j), ((f,g) ∈ H i j → ∀ n, (r i ≤ n → r j ≤ n →
        ∀ x w, F j n (f x) w = g (F i n x w)))) →
      ∃ (e : ∀ n, A n ≃ₗ[A n] W n) (iso : ∀ i, X i ≃ₗ[k] Y i),
        (∀ n z, u n (e (n+1) z) = e n (p n z)) ∧
        (∀ i j x, (δ i j x = 0 ↔ x ∈ Set.range (δ i (j+1)))) ∧
        (∀ i n, (r i ≤ n → ∀ x, iso i x = F i n x (e n 1))) ∧
        (∀ i j (f : X i →ₗ[k] X j) (g : Y i →ₗ[k] Y j), ((f,g) ∈ H i j → ∀ x, iso j (f x) = g (iso i x))) ∧
        (∀ i, (Module.finrank k (X i) = 1 → Module.finrank k (Y i) = 1))) := by
  classical
  intro k I _ A W _ _ _ _ _ _ p u X Y _ _ _ _ r m d a b F H δ hb hp hd ht hnat
  obtain ⟨e,he⟩ := ThickSeat.tower k A W p u hb hp
  let L (i : I) (j : ℕ) := fun x : Fin (m i j) → A (r i) =>
    fun l => e (r i) (x l)
  have inj (i : I) (j : ℕ) : Function.Injective (L i j) := by
    intro x y h
    exact funext fun l => (e _).injective (congrFun h l)
  have surj (i : I) (j : ℕ) : Function.Surjective (L i j) := by
    intro y
    exact ⟨fun l => (e (r i)).symm (y l), funext fun l => (e _).apply_symm_apply _⟩
  have comp (i : I) (j : ℕ) (x : Fin (m i (j+1)) → A (r i)) :
      δ i j (L i (j+1) x) = L i j ((d i j).mulVec x) := by
    funext l
    change (∑ h, d i j l h • e (r i) (x h)) = e (r i) (∑ h, d i j l h * x h)
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro h _
    exact (map_smul (e (r i)) (d i j l h) (x h)).symm
  have im (i : I) (j : ℕ) (x : Fin (m i j) → A (r i)) :
      L i j x ∈ Set.range (δ i j) ↔ x ∈ Set.range (d i j).mulVec := by
    constructor
    · rintro ⟨y,hy⟩
      obtain ⟨z,rfl⟩ := surj i (j+1) y
      exact ⟨z, inj i j ((comp i j z).symm.trans hy)⟩
    · rintro ⟨y,rfl⟩
      exact ⟨L i (j+1) y, comp i j y⟩
  have hexact (i : I) (j : ℕ) (x : Fin (m i (j+1)) → W (r i)) :
      δ i j x = 0 ↔ x ∈ Set.range (δ i (j+1)) := by
    obtain ⟨z,rfl⟩ := surj i (j+1) x
    have hz : L i j 0 = 0 := funext fun _ => map_zero (e _)
    rw [comp, im, ← hz, (inj i j).eq_iff]
    exact (hd i).2.2.2.2.1 j z
  let T := fun i => (F i (r i)).flip (e (r i) 1)
  have hbasis (i : I) (x : Fin (m i 0) → A (r i)) :
      T i (a i x) = b i (L i 0 x) := by
    change F i (r i) (a i x) (e (r i) 1) = _
    rw [(hd i).2.2.2.2.2]
    congr 1
    funext h
    change x h • e (r i) 1 = e (r i) (x h)
    rw [← map_smul, smul_eq_mul, mul_one]
  have htbij (i : I) : Function.Bijective (T i) := by
    obtain ⟨ha,hb,hka,hkb,_⟩ := hd i
    constructor
    · apply LinearMap.ker_eq_bot.mp
      apply LinearMap.ker_eq_bot'.mpr
      intro x hx
      obtain ⟨z,rfl⟩ := ha x
      rw [hbasis,hkb,im] at hx
      exact (hka z).mpr hx
    · intro y
      obtain ⟨z,rfl⟩ := hb y
      obtain ⟨x,rfl⟩ := surj i 0 z
      exact ⟨a i x,hbasis i x⟩
  let iso := fun i => LinearEquiv.ofBijective (T i) (htbij i)
  have lift (i : I) (n : ℕ) (hn : r i ≤ n) :
      ∀ x, iso i x = F i n x (e n 1) := by
    induction n, hn using Nat.le_induction with
    | base => intro x; rfl
    | succ n hn ih =>
      intro x
      rw [ht i n hn, he, map_one]
      exact ih x
  refine ⟨e, iso, he, hexact, lift, ?_, ?_⟩
  · intro i j f g hg x
    let n := max (r i) (r j)
    have hi : r i ≤ n := le_max_left _ _
    have hj : r j ≤ n := le_max_right _ _
    rw [lift j n hj, lift i n hi]
    exact hnat i j f g hg n hi hj x _
  · intro i hi
    exact (iso i).finrank_eq.symm.trans hi
