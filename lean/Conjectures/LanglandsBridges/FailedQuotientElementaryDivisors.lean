import Mathlib

set_option maxHeartbeats 6000000 in
theorem Conjectures.LanglandsBridges.FailedQuotientElementaryDivisors : (by
  classical
  exact
    ∀ (k : Type) [Field k] (n d h u : ℕ) (a C : Fin n → k),
      Function.Injective a → (∀ j, a j ≠ 0 ∧ C j ≠ 0) →
      let P := Fin d → k
      let B := Fin h → k
      let R := Fin n → k
      let T := B × B × R
      let V := P × (k × k) × T × (Fin u → k)
      ∀ s : P →ₗ[k] k,
        let ell := fun (t : k) (x : k × k) => t * x.1 + x.2
        let q := fun (t : k) (x : T) => t • x.1 + x.2.1
        let π := fun (x : V) => x.2.2.1
        let lift := fun (t : k) (x : B) (r : R) (l : k) =>
          ((x, (-t) • x, fun j => (1 + t * a j) * r j - a j * C j * l) : T)
        let lattice := fun (t : k) (v : ℕ → V) =>
          ell t (v 0).2.1 = 0 ∧ π (v 0) = 0 ∧ (v 0).2.2.2 = 0 ∧
          q t (π (v 1)) = 0 ∧ ell t (v 1).2.1 = -(s (v 0).1)
        let diag := fun v : ℕ → V =>
          (v 0).2.1.2 = 0 ∧ π (v 0) = 0 ∧ (v 0).2.2.2 = 0 ∧
          (π (v 1)).2.1 = 0 ∧ (v 1).2.1.2 = 0
        ∀ t : k, Function.Surjective (ell t) ∧ Function.Surjective (q t) ∧
          (∀ v : ℕ → V, lattice t (fun j => if j < 2 then 0 else v (j - 2))) ∧
          (∃ F G : V →ₗ[k] V,
            let change := fun (v : ℕ → V) (j : ℕ) =>
              F (v j) + if j = 0 then 0 else G (v (j - 1))
            Function.Bijective change ∧
            ∀ v : ℕ → V, (lattice t v ↔ diag (change v))) ∧
          (∀ y : T, (q t y = 0 ↔ ∃ x r l, lift t x r l = y)) ∧
          ((∀ j, 1 + t * a j ≠ 0) →
            ∀ y : T, (q t y = 0 ↔ ∃ x r, lift t x r 0 = y)) ∧
          ∀ j : Fin n, 1 + t * a j = 0 →
            (∀ y : T, ((∃ x r, lift t x r 0 = y) ↔ q t y = 0 ∧ y.2.2 j = 0)) ∧
            ∀ y : T, q t y = 0 → ∃! l : k, ∃ x r, lift t x r l = y) := by
  classical
  intro k inst n d h u a C ha hn P B R T V s ell q π lift lattice diag t
  have fixed (y : T) (l : k) :
      (∃ x r, lift t x r l = y) ↔
        q t y = 0 ∧ ∀ i, 1 + t * a i = 0 → y.2.2 i = -(a i * C i * l) := by
    constructor
    · rintro ⟨x, r, rfl⟩
      exact ⟨by simp [q, lift], fun i hi => by simp [lift, hi]⟩
    · rintro ⟨hy, hr⟩
      refine ⟨y.1, fun i => (y.2.2 i + a i * C i * l) / (1 + t * a i),
        Prod.ext rfl (Prod.ext ?_ ?_)⟩
      · change (-t) • y.1 = y.2.1
        rw [neg_smul]
        exact (eq_neg_of_add_eq_zero_right hy).symm
      · funext i
        by_cases hi : 1 + t * a i = 0
        · simp [lift, hi, hr i hi]
        · simp [lift, mul_div_cancel₀ _ hi]
  have singular (j : Fin n) (hj : 1 + t * a j = 0) (y : T) (l : k) :
      (∃ x r, lift t x r l = y) ↔ q t y = 0 ∧ l = -y.2.2 j / (a j * C j) := by
    rw [fixed, eq_div_iff (mul_ne_zero (hn j).1 (hn j).2)]
    apply and_congr_right
    intro _
    constructor
    · intro H
      rw [H j hj, neg_neg, mul_comm l]
    · intro H i hi
      have ht : t ≠ 0 := by intro e; simp [e] at hj
      have e : i = j := ha (mul_left_cancel₀ ht (add_left_cancel (hi.trans hj.symm)))
      subst i
      rw [mul_comm _ l, H, neg_neg]
  refine ⟨fun z => ⟨(0, z), by simp [ell]⟩,
    fun z => ⟨(0, z, 0), by simp [q]⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    simp [lattice, ell, π, q]
  · let F : V →ₗ[k] V :=
      { toFun := fun x => (x.1, (x.2.1.1, ell t x.2.1),
          ((π x).1, q t (π x), (π x).2.2), x.2.2.2)
        map_add' := by
          intro x y
          simp [V, T, ell, q, π, mul_add, smul_add, add_add_add_comm]
        map_smul' := by
          intro c x
          simp [V, T, ell, q, π, smul_comm t c, mul_left_comm t c, mul_add] }
    let G : V →ₗ[k] V :=
      { toFun := fun x => (0, (0, s x.1), 0, 0)
        map_add' := by intros; simp [V, T]
        map_smul' := by intros; simp [V, T] }
    let back := fun (v : ℕ → V) (j : ℕ) =>
      let x := v j
      let b := if j = 0 then 0 else s (v (j - 1)).1
      ((x.1, (x.2.1.1, x.2.1.2 - b - t * x.2.1.1),
        ((π x).1, (π x).2.1 - t • (π x).1, (π x).2.2), x.2.2.2) : V)
    refine ⟨F, G, ?_⟩
    intro change
    have first (v : ℕ → V) (j : ℕ) : (change v j).1 = (v j).1 := by
      cases j <;> simp [change, F, G, V]
    have left : Function.LeftInverse back change := by
      intro v
      funext j
      simp only [back, first]
      cases j <;> simp [V, T, change, F, G, π, q, ell]
    have right : Function.RightInverse back change := by
      intro v
      funext j
      cases j <;> simp [V, T, change, F, G, π, q, ell, back, add_sub_cancel]
      rename_i m
      exact congrArg (fun w => (((v (m+1)).1, (v (m+1)).2.1, w) : V)) (add_zero (v (m+1)).2.2)
    refine ⟨⟨left.injective, right.surjective⟩, ?_⟩
    intro v
    have z (x : T) : ((x.1, q t x, x.2.2) : T) = 0 ↔ x = 0 := by
      rcases x with ⟨b, c, r⟩
      change (b, t • b + c, r) = (0, 0, 0) ↔ (b, c, r) = (0, 0, 0)
      simp only [Prod.mk.injEq]
      apply and_congr_right
      intro hb
      simp [hb]
    simp only [lattice, diag, change, ite_true, one_ne_zero, ite_false, add_zero, Nat.sub_self]
    change _ ↔ ell t (v 0).2.1 = 0 ∧
      (((π (v 0)).1, q t (π (v 0)), (π (v 0)).2.2) : T) = 0 ∧
      (v 0).2.2.2 = 0 ∧ q t (π (v 1)) + 0 = 0 ∧ ell t (v 1).2.1 + s (v 0).1 = 0
    rw [z, add_zero, add_eq_zero_iff_eq_neg (a := ell t (v 1).2.1)]
  · intro y
    constructor
    · intro hy
      suffices ∃ l, ∃ x r, lift t x r l = y by
        obtain ⟨l, x, r, e⟩ := this
        exact ⟨x, r, l, e⟩
      by_cases H : ∃ j, 1 + t * a j = 0
      · obtain ⟨j, hj⟩ := H
        exact ⟨_, (singular j hj y _).mpr ⟨hy, rfl⟩⟩
      · exact ⟨0, (fixed y 0).mpr ⟨hy, fun i hi => (H ⟨i, hi⟩).elim⟩⟩
    · rintro ⟨x, r, l, e⟩
      exact ((fixed y l).mp ⟨x, r, e⟩).1
  · intro H y
    rw [fixed]
    exact ⟨fun hy => ⟨hy, fun i hi => (H i hi).elim⟩, And.left⟩
  · intro j hj
    constructor
    · intro y
      rw [singular j hj, eq_div_iff (mul_ne_zero (hn j).1 (hn j).2)]
      simp [eq_comm]
    · intro y hy
      exact ⟨_, (singular j hj y _).mpr ⟨hy, rfl⟩,
        fun l hl => ((singular j hj y l).mp hl).2⟩
