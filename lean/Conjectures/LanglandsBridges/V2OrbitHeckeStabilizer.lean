import Mathlib

theorem Conjectures.LanglandsBridges.V2OrbitHeckeStabilizer : (by
  classical
  exact
    ∀ (k G Y X : Type) [Field k] [CharZero k] [Group G] [MulAction G Y]
      (r : X → Y) (q : Y → X) (K : Y → Y → k),
      (∀ x, q (r x) = x) →
      (∀ a b, q a = q b ↔ ∃ g : G, g • a = b) →
      (∀ x, Finite (MulAction.stabilizer G (r x))) →
      (∀ a, (Function.support (K a)).Finite ∧ (Function.support (fun b => K b a)).Finite) →
      (∀ (g : G) a b, K (g • a) (g • b) = K a b) →
      let m := fun x => Nat.card (MulAction.stabilizer G (r x))
      let T := fun (J : Y → Y → k) (h : X → k) x => ∑ᶠ b, J (r x) b * h (q b)
      let d := fun x y : X => if y = x then (1 : k) else 0
      ∀ x, (Function.support (T K (d x))).Finite ∧
        ∀ f : X → k, (∑ᶠ y, T K (d x) y * f y / (m y : k)) =
          T (fun a b => K b a) f x / (m x : k)) := by
  classical
  intro k G Y X _ _ _ _ r q K hqr hq hfin hK hKinv m T d x
  have hm_pos : ∀ z : X, 0 < m z := fun z => by
    have : Finite (MulAction.stabilizer G (r z)) := hfin z
    exact Nat.card_pos
  have hm_ne : ∀ z : X, (m z : k) ≠ 0 := fun z => Nat.cast_ne_zero.mpr (hm_pos z).ne'
  have hqg : ∀ (g : G) (a : Y), q (g • a) = q a := fun g a =>
    ((hq a (g • a)).mpr ⟨g, rfl⟩).symm
  have hfib_equiv : ∀ (z : X) (b : Y), q b = z →
      ∃ e : MulAction.stabilizer G (r z) ≃ {g : G // g • r z = b}, True := by
    intro z b hbz
    obtain ⟨g0, hg0⟩ := (hq (r z) b).mp ((hqr z).trans hbz.symm)
    refine ⟨{
      toFun := fun s => ⟨g0 * s.1, by rw [mul_smul, s.2, hg0]⟩
      invFun := fun g => ⟨g0⁻¹ * g.1, by
        show (g0⁻¹ * g.1) • r z = r z
        rw [mul_smul, g.2, ← hg0, inv_smul_smul]⟩
      left_inv := fun s => by ext; simp
      right_inv := fun g => by ext; simp
    }, trivial⟩
  have hfib_fin : ∀ (z : X) (b : Y), q b = z → ({g : G | g • r z = b}).Finite := by
    intro z b hbz
    obtain ⟨e, _⟩ := hfib_equiv z b hbz
    have : Finite (MulAction.stabilizer G (r z)) := hfin z
    exact Finite.of_equiv (MulAction.stabilizer G (r z)) e
  have hfib_card : ∀ (z : X) (b : Y) (hbz : q b = z),
      (hfib_fin z b hbz).toFinset.card = m z := by
    intro z b hbz
    obtain ⟨e, _⟩ := hfib_equiv z b hbz
    rw [← Nat.card_eq_finsetCard]
    have e2 : {g : G // g ∈ (hfib_fin z b hbz).toFinset} ≃ {g : G // g • r z = b} :=
      Equiv.subtypeEquivRight fun g => (hfib_fin z b hbz).mem_toFinset
    exact Nat.card_congr (e2.trans e.symm)
  have orbit_sum : ∀ (J : Y → Y → k) (z w : X), (Function.support (J (r w))).Finite →
      (∑ᶠ g : G, J (r w) (g • r z)) = (m z : k) * T J (d z) w := by
    intro J z w hJ
    let S : Finset Y := hJ.toFinset.filter (fun b => q b = z)
    let fib : Y → Finset G := fun b =>
      if h : q b = z then (hfib_fin z b h).toFinset else ∅
    let E : Finset G := S.biUnion fib
    have hE_supp : Function.support (fun g : G => J (r w) (g • r z)) ⊆ (E : Set G) := by
      intro g hg
      have hne : J (r w) (g • r z) ≠ 0 := hg
      have hqb : q (g • r z) = z := by rw [hqg, hqr]
      refine Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨g • r z, ?_, ?_⟩)
      · exact Finset.mem_filter.mpr ⟨hJ.mem_toFinset.mpr hne, hqb⟩
      · simp [fib, hqb]
    have hdisj : Set.PairwiseDisjoint (S : Set Y) fib := by
      intro b1 hb1 b2 hb2 hne
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro g hg1 hg2
      have h1 : q b1 = z := (Finset.mem_filter.mp hb1).2
      have h2 : q b2 = z := (Finset.mem_filter.mp hb2).2
      simp only [fib, h1, h2, dite_true, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hg1 hg2
      exact hne (hg1.symm.trans hg2)
    have hS_supp : Function.support (fun b : Y => J (r w) b * d z (q b)) ⊆ (S : Set Y) := by
      intro b hb
      have hne : J (r w) b ≠ 0 := left_ne_zero_of_mul hb
      have hqd : d z (q b) ≠ 0 := right_ne_zero_of_mul hb
      have hqb : q b = z := by
        by_contra h
        simp [d, h] at hqd
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hJ.mem_toFinset.mpr hne, hqb⟩)
    rw [finsum_eq_sum_of_support_subset _ hE_supp,
        Finset.sum_biUnion hdisj]
    have hinner : ∀ b ∈ S, ∑ g ∈ fib b, J (r w) (g • r z) = (m z : k) * J (r w) b := by
      intro b hb
      have hqb : q b = z := (Finset.mem_filter.mp hb).2
      have heq : ∀ g ∈ fib b, J (r w) (g • r z) = J (r w) b := by
        intro g hg
        simp only [fib, hqb, dite_true, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hg
        rw [hg]
      rw [Finset.sum_congr rfl heq, Finset.sum_const, nsmul_eq_mul]
      simp [fib, hqb, hfib_card z b hqb]
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
    congr 1
    dsimp [T]
    rw [finsum_eq_sum_of_support_subset _ hS_supp]
    refine Finset.sum_congr rfl ?_
    intro b hb
    have hqb : q b = z := (Finset.mem_filter.mp hb).2
    simp [d, hqb]
  have horbit : ∀ y : X, T K (d x) y / (m y : k) = T (fun a b => K b a) (d y) x / (m x : k) := by
    intro y
    have h1 : (∑ᶠ g : G, K (r y) (g • r x)) = (m x : k) * T K (d x) y :=
      orbit_sum K x y (hK (r y)).1
    have h2 : (∑ᶠ g : G, K (g • r y) (r x)) = (m y : k) * T (fun a b => K b a) (d y) x :=
      orbit_sum (fun a b => K b a) y x (hK (r x)).2
    have h3 : (∑ᶠ g : G, K (r y) (g • r x)) = ∑ᶠ g : G, K (g • r y) (r x) := by
      rw [← finsum_comp_equiv (Equiv.inv G)]
      refine finsum_congr fun g => ?_
      simpa using (hKinv g (r y) (g⁻¹ • r x)).symm
    have heq : (m x : k) * T K (d x) y = (m y : k) * T (fun a b => K b a) (d y) x := by
      rw [← h1, h3, h2]
    rw [div_eq_div_iff (hm_ne y) (hm_ne x)]
    rw [mul_comm (T K (d x) y), heq, mul_comm]
  have hsupp_sub : Function.support (T K (d x)) ⊆ q '' Function.support (fun a => K a (r x)) := by
    intro y hy
    have hne : ∃ b : Y, K (r y) b * d x (q b) ≠ 0 := by
      by_contra h
      push Not at h
      exact hy (by dsimp [T]; exact finsum_eq_zero_of_forall_eq_zero h)
    obtain ⟨b, hb⟩ := hne
    have hKnb : K (r y) b ≠ 0 := left_ne_zero_of_mul hb
    have hqd : d x (q b) ≠ 0 := right_ne_zero_of_mul hb
    have hqb : q b = x := by
      by_contra h
      simp [d, h] at hqd
    obtain ⟨g, hg⟩ := (hq b (r x)).mp (hqb.trans (hqr x).symm)
    refine ⟨g • r y, ?_, ?_⟩
    · show K (g • r y) (r x) ≠ 0
      rw [← hg, hKinv]
      exact hKnb
    · rw [hqg, hqr]
  refine ⟨((hK (r x)).2.image q).subset hsupp_sub, ?_⟩
  intro f
  let S0 : Finset Y := (hK (r x)).2.toFinset
  let Sim : Finset X := S0.image q
  have hS0_sub : Function.support (fun b : Y => K b (r x) * f (q b)) ⊆ (S0 : Set Y) := by
    intro b hb
    exact Finset.mem_coe.mpr ((hK (r x)).2.mem_toFinset.mpr (left_ne_zero_of_mul hb))
  have hSim_sub1 : Function.support (fun y : X => T K (d x) y * f y / (m y : k)) ⊆ (Sim : Set X) := by
    intro y hy
    have hTy : T K (d x) y ≠ 0 := by
      intro hz
      apply hy
      simp [hz]
    obtain ⟨a, ha, hqa⟩ := hsupp_sub hTy
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨a, (hK (r x)).2.mem_toFinset.mpr ha, hqa⟩)
  rw [finsum_eq_sum_of_support_subset _ hSim_sub1]
  have hstep1 : ∀ y ∈ Sim, T K (d x) y * f y / (m y : k) =
      (T (fun a b => K b a) (d y) x * f y) / (m x : k) := by
    intro y _
    have h := horbit y
    calc T K (d x) y * f y / (m y : k)
        = (T K (d x) y / (m y : k)) * f y := by ring
      _ = (T (fun a b => K b a) (d y) x / (m x : k)) * f y := by rw [h]
      _ = (T (fun a b => K b a) (d y) x * f y) / (m x : k) := by ring
  rw [Finset.sum_congr rfl hstep1, ← Finset.sum_div]
  congr 1
  have hstep2 : ∀ y ∈ Sim, T (fun a b => K b a) (d y) x * f y =
      ∑ b ∈ S0.filter (fun b => q b = y), K b (r x) * f (q b) := by
    intro y _
    have hSy_sub : Function.support (fun b : Y => K b (r x) * d y (q b)) ⊆
        (S0.filter (fun b => q b = y) : Set Y) := by
      intro b hb
      have hKnb : K b (r x) ≠ 0 := left_ne_zero_of_mul hb
      have hqd : d y (q b) ≠ 0 := right_ne_zero_of_mul hb
      have hqb : q b = y := by
        by_contra h
        simp [d, h] at hqd
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨(hK (r x)).2.mem_toFinset.mpr hKnb, hqb⟩)
    dsimp [T]
    rw [finsum_eq_sum_of_support_subset _ hSy_sub, Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro b hb
    have hqb : q b = y := (Finset.mem_filter.mp hb).2
    simp [d, hqb]
  rw [Finset.sum_congr rfl hstep2]
  have hmaps : ∀ b ∈ S0, q b ∈ Sim := fun b hb => Finset.mem_image_of_mem q hb
  rw [Finset.sum_fiberwise_of_maps_to hmaps]
  dsimp [T]
  exact (finsum_eq_sum_of_support_subset _ hS0_sub).symm
