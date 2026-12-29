import Mathlib

theorem Conjectures.LanglandsBridges.FinitePoleKummerPureRecovery : (by
  classical
  exact
    ∀ (k : Type) [Field k] [CharZero k]
      (g m p : ℕ), 1 < g → 81 * (g - 1) ≤ p → p ≤ m →
      let V := fun d : ℕ => Fin d → k
      ∀ (b u l : ℤ → ℕ)
        (edge : ∀ i, V (b i) →ₗ[k] V (u i))
        (forget : ∀ i, V (u i) →ₗ[k] V (l i))
        (swap : ∀ i, V (u i) →ₗ[k] V (u i)),
        (∀ i, LinearMap.range (edge i) = LinearMap.ker (forget i)) →
        (∀ i x, swap i (swap i x) = x) →
        (∀ i x, swap i (edge i x) = edge i x) →
        (∀ i x, forget i (swap i x) = forget i x) →
        let neg := fun i => LinearMap.ker (swap i + LinearMap.id)
        ∀ (mult : ℤ → ℕ) (S : Finset ℤ)
          (aff line pure : ℤ → ℕ)
          (labels : Type) [Fintype labels]
          (legs : labels → Finset ℤ)
          (old factor : labels → ℤ → ℕ),
          let out := fun i : ℤ => (a : labels) → (j : ↥(legs a)) →
            Fin (old a (i - j.val)) → Fin (factor a j.val) → k
          ∀ (proper : ∀ i, V (line i) ≃ₗ[k] out i)
            (left : ∀ i, V (aff i) →ₗ[k] V (line i))
            (res : ∀ i, V (line i) →ₗ[k] V (pure i))
            (bd : ∀ i, V (pure i) →ₗ[k] V (aff (i+1))),
            (∀ i, aff i ≤ ∑ j ∈ S, mult j * Module.finrank k ↥(neg (i-j))) →
            (∀ i, LinearMap.range (left i) = LinearMap.ker (res i)) →
            (∀ i, LinearMap.range (res i) = LinearMap.ker (bd i)) →
            (∀ i, aff i = 0 ∧
              (∃ e : out i ≃ₗ[k] V (pure i), ∀ x, e (proper i x) = res i x) ∧
              ((∃ a : labels, (∀ b : labels, b = a) ∧ legs a = {0} ∧ factor a 0 = 133) →
                ∀ a : labels, pure i = 133 * old a i))) := by
  classical
  intro k _ _ g m p _ _ _ V b u l edge forget swap hker _ hfix hg neg
    mult S aff line pure labels _ legs old factor out proper left res bd hA hL hR
  have kill {W : Type} [AddCommGroup W] [Module k W] (x : W) (h : x+x=0) : x=0 := by
    have hh : (2:k) • x = 0 := by rw [two_smul,h]
    exact (smul_eq_zero.mp hh).resolve_left (by norm_num)
  have vanish (i : ℤ) : neg i = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    change swap i x + x = 0 at hx
    have he : x ∈ LinearMap.range (edge i) := by
      rw [hker,LinearMap.mem_ker]
      exact kill _ (by simpa only [map_add,hg,map_zero] using congrArg (forget i) hx)
    obtain ⟨z,rfl⟩ := he
    rw [hfix] at hx
    exact kill _ hx
  have dimzero (i : ℤ) : Module.finrank k ↥(neg i) = 0 := by
    let h : Subsingleton ↥(neg i) := by
      have h0 (x : neg i) : x.val = 0 := by
        exact (le_of_eq (vanish i)) x.property
      exact ⟨fun x y => Subtype.ext ((h0 x).trans (h0 y).symm)⟩
    exact Module.finrank_eq_zero_of_subsingleton k _
  have zero (i : ℤ) : aff i = 0 := by simpa [dimzero] using hA i
  have trivial (i : ℤ) (x : V (aff i)) : x = 0 := by
    funext j
    have := j.isLt
    have := zero i
    omega
  intro i
  have bij : Function.Bijective (res i) := by
    constructor
    · rw [← LinearMap.ker_eq_bot,← hL,LinearMap.range_eq_bot]
      exact LinearMap.ext fun x => by rw [trivial i x,map_zero];rfl
    · rw [← LinearMap.range_eq_top,hR,LinearMap.ker_eq_top]
      exact LinearMap.ext fun x => trivial _ _
  let isom := (proper i).symm.trans (LinearEquiv.ofBijective (res i) bij)
  refine ⟨zero i,⟨isom,fun x => ?_⟩,?_⟩
  · simp [isom]
  rintro ⟨a,ha,hleg,hfact⟩ t
  rw [ha t]
  have dim := isom.symm.finrank_eq
  dsimp only [out,V] at dim
  rw [Module.finrank_pi,Fintype.card_fin,Module.finrank_pi_fintype,
    Fintype.sum_eq_single a (fun w ne => (ne (ha w)).elim),
    Module.finrank_pi_fintype] at dim
  let j : ↥(legs a) := ⟨0,by simp [hleg]⟩
  rw [Fintype.sum_eq_single j (by
    intro y ne
    exact (ne (Subtype.ext (show y.val = 0 by simpa [hleg] using y.property))).elim)] at dim
  simpa [j,hfact,Module.finrank_pi_fintype, Nat.mul_comm] using dim
