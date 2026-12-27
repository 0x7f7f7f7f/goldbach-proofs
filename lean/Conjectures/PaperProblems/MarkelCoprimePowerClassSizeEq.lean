import Mathlib

theorem Conjectures.PaperProblems.MarkelCoprimePowerClassSizeEq : (∀ (G : Type) [Group G] [Fintype G] (z : G) (k : ℕ), Nat.Coprime k (orderOf z) → Nat.card (ConjClasses.mk (z ^ k)).carrier = Nat.card (ConjClasses.mk z).carrier) := by
  intro G _ _ z k hk
  have hcent : ∀ w : G, Nat.card (ConjClasses.mk w).carrier =
      (Subgroup.centralizer ({w} : Set G)).index := by
    intro w
    have hprod : Nat.card (ConjClasses.mk w).carrier *
        Nat.card (MulAction.stabilizer (ConjAct G) w) = Nat.card G := by
      have h : Nat.card (MulAction.orbit (ConjAct G) w) *
          Nat.card (MulAction.stabilizer (ConjAct G) w) = Nat.card (ConjAct G) := by
        rw [← Nat.card_prod]
        exact Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup (ConjAct G) w)
      rw [ConjAct.orbit_eq_carrier_conjClasses] at h
      rw [h]
      exact Nat.card_congr ConjAct.toConjAct.toEquiv
    have e : MulAction.stabilizer (ConjAct G) w ≃
        Subgroup.centralizer ({w} : Set G) :=
      { toFun := fun x => ⟨ConjAct.ofConjAct x.1, by
        rw [Subgroup.mem_centralizer_iff]
        intro h hh
        rw [Set.mem_singleton_iff] at hh
        subst h
        have hx : x.1 • w = w := x.2
        rw [ConjAct.smul_def] at hx
        have h2 := congrArg (fun u => u * ConjAct.ofConjAct x.1) hx
        simp only [mul_assoc, inv_mul_cancel, mul_one] at h2
        exact h2.symm⟩
        invFun := fun y => ⟨ConjAct.toConjAct y.1, by
        show ConjAct.toConjAct y.1 • w = w
        rw [ConjAct.toConjAct_smul]
        have hy : w * y.1 = y.1 * w :=
          (Subgroup.mem_centralizer_iff.mp y.2) w rfl
        rw [← hy]
        group⟩
        left_inv := fun x => by ext; rfl
        right_inv := fun y => by ext; rfl }
    have hcard : Nat.card (MulAction.stabilizer (ConjAct G) w) =
        Nat.card (Subgroup.centralizer ({w} : Set G)) := Nat.card_congr e
    have hindex : Nat.card (Subgroup.centralizer ({w} : Set G)) *
        (Subgroup.centralizer ({w} : Set G)).index = Nat.card G :=
      Subgroup.card_mul_index _
    haveI : Nonempty (Subgroup.centralizer ({w} : Set G)) :=
      ⟨⟨1, Subgroup.one_mem _⟩⟩
    apply mul_left_cancel₀ (Nat.card_pos.ne' :
      Nat.card (Subgroup.centralizer ({w} : Set G)) ≠ 0)
    calc Nat.card (Subgroup.centralizer ({w} : Set G)) *
          Nat.card (ConjClasses.mk w).carrier
        = Nat.card (ConjClasses.mk w).carrier *
          Nat.card (MulAction.stabilizer (ConjAct G) w) := by
          rw [hcard, mul_comm]
      _ = Nat.card G := hprod
      _ = Nat.card (Subgroup.centralizer ({w} : Set G)) *
          (Subgroup.centralizer ({w} : Set G)).index := hindex.symm
  rw [hcent (z ^ k), hcent z]
  congr 1
  have hcop : IsCoprime (k : ℤ) (orderOf z : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    simp only [Int.gcd, Int.natAbs_natCast]
    exact hk
  obtain ⟨u, v, huv⟩ := hcop
  have hz : (z ^ k) ^ u = z := by
    have hku : (k : ℤ) * u = 1 - (orderOf z : ℤ) * v := by
      linear_combination huv
    calc (z ^ k) ^ u = z ^ ((k : ℤ) * u) := by
          rw [← zpow_natCast, ← zpow_mul]
      _ = z ^ (1 - (orderOf z : ℤ) * v) := by rw [hku]
      _ = z := by
          rw [zpow_sub, zpow_one, zpow_mul, zpow_natCast, pow_orderOf_eq_one,
            one_zpow, inv_one, mul_one]
  apply le_antisymm
  · intro x hx
    rw [Subgroup.mem_centralizer_iff] at hx ⊢
    intro h hh
    rw [Set.mem_singleton_iff] at hh
    subst h
    have hcomm : Commute (z ^ k) x := hx (z ^ k) rfl
    rw [← hz]
    exact (hcomm.zpow_left u).eq
  · intro x hx
    rw [Subgroup.mem_centralizer_iff] at hx ⊢
    intro h hh
    rw [Set.mem_singleton_iff] at hh
    subst h
    have hcomm : Commute z x := hx z rfl
    exact (hcomm.pow_left k).eq
