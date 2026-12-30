import Mathlib

theorem Conjectures.LanglandsBridges.V29Part2JacquetSchwartzModel : (by
  classical
  exact
    ∀ (L V : Type) [AddCommGroup L] [TopologicalSpace L] [IsTopologicalAddGroup L]
      [T2Space L] [AddCommGroup V] [Module ℂ V]
      (X Y : Representation ℂ (Multiplicative L) V)
      (b : L →+ L →+ Additive ℂˣ),
      let dual := fun K : AddSubgroup L => {x : L | ∀ y ∈ K, b x y = 0}
      (∀ x y, b x y = b y x) →
      (∀ x, IsLocallyConstant (b x)) →
      (∀ S : Set L, IsOpen S → (0 : L) ∈ S →
        ∃ K : AddSubgroup L, IsOpen (K : Set L) ∧ IsCompact (K : Set L) ∧
        (K : Set L) ⊆ S ∧ IsCompact (dual K) ∧
        ∀ x ∉ K, ∃ y ∈ dual K, b x y ≠ 0) →
      (∀ v, IsLocallyConstant (fun x : L => X (Multiplicative.ofAdd x) v)) →
      (∀ v, IsLocallyConstant (fun y : L => Y (Multiplicative.ofAdd y) v)) →
      let A := fun x => X (Multiplicative.ofAdd x)
      let D := fun y => Y (Multiplicative.ofAdd y)
      (∀ x y v, A x (D y v) = (b x y).toMul.val • D y (A x v)) →
      let R := Submodule.span ℂ {w : V | ∃ y v, w = D y v - v}
      let f := fun v x => R.mkQ (A x v)
      Function.Injective f ∧ Set.range f =
        {g : L → (V ⧸ R) | IsLocallyConstant g ∧ ∃ C : Set L, IsCompact C ∧ ∀ x ∉ C, g x = 0}) := by
  classical
  intro L V _ _ _ _ _ _ X Y b dual hsymm hbl hgood hXl hYl A D hAD R f
  let B : L → L → ℂ := fun x y => (b x y).toMul.val
  have hB0 : ∀ x y, b x y = 0 → B x y = 1 := fun x y h => by
    change (b x y).toMul.val = 1
    rw [h]
    rfl
  have hB1 : ∀ x y, b x y ≠ 0 → B x y ≠ 1 := fun x y h h1 => h (Additive.toMul.injective (Units.ext h1))
  have hBne : ∀ x y, B x y ≠ 0 := fun x y => (b x y).toMul.ne_zero
  have hBl : ∀ x x' y, B (x + x') y = B x y * B x' y := fun x x' y => by
    change (b (x + x') y).toMul.val = _
    rw [map_add]
    rfl
  have hBs : ∀ x y, B x y = B y x := fun x y => by
    change (b x y).toMul.val = (b y x).toMul.val
    rw [hsymm]
  have hBr : ∀ x y y', B x (y + y') = B x y * B x y' := fun x y y' => by rw [hBs, hBl, hBs y, hBs y']
  have hAadd : ∀ x x' v, A (x + x') v = A x (A x' v) := fun x x' v => by
    change X (Multiplicative.ofAdd x * Multiplicative.ofAdd x') v = _
    rw [map_mul]
    rfl
  have hA0 : ∀ v, A 0 v = v := fun v => by
    change X 1 v = v
    rw [map_one]
    rfl
  have hDadd : ∀ x x' v, D (x + x') v = D x (D x' v) := fun x x' v => by
    change Y (Multiplicative.ofAdd x * Multiplicative.ofAdd x') v = _
    rw [map_mul]
    rfl
  have hD0 : ∀ v, D 0 v = v := fun v => by
    change Y 1 v = v
    rw [map_one]
    rfl
  have hADB : ∀ x y v, A x (D y v) = B x y • D y (A x v) := hAD
  let dK : AddSubgroup L → AddSubgroup L := fun K => ⨅ y : K, (b.flip y.val).ker
  have hdK : ∀ K x, x ∈ dK K ↔ ∀ y ∈ K, b x y = 0 := by
    intro K x
    change x ∈ (⨅ y : K, (b.flip y.val).ker) ↔ _
    rw [AddSubgroup.mem_iInf]
    exact ⟨fun h y hy => h ⟨y, hy⟩, fun h y => h y.1 y.2⟩
  have hG : ∀ S : Set L, IsOpen S → (0 : L) ∈ S → ∃ K : AddSubgroup L, IsOpen (K : Set L) ∧ (K : Set L) ⊆ S ∧
      IsCompact (dK K : Set L) ∧ ∀ x ∉ K, ∃ y ∈ dK K, b x y ≠ 0 := by
    intro S hS h0
    obtain ⟨K, h1, _, h3, h4, h5⟩ := hgood S hS h0
    have e : (dK K : Set L) = dual K := Set.ext fun x => hdK K x
    refine ⟨K, h1, h3, e ▸ h4, fun x hx => ?_⟩
    obtain ⟨y, hy, hxy⟩ := h5 x hx
    exact ⟨y, (hdK K y).2 hy, hxy⟩
  have hstD : ∀ v, IsOpen {y | D y v = v} := fun v => (hYl v).isOpen_fiber v
  have hstA : ∀ v, IsOpen {y | A y v = v} := fun v => (hXl v).isOpen_fiber v
  have hstB : ∀ x, IsOpen {y | b x y = 0} := fun x => (hbl x).isOpen_fiber 0
  have hfin : ∀ C M : AddSubgroup L, IsCompact (C : Set L) → IsOpen (M : Set L) → Finite (C ⧸ M.addSubgroupOf C) := by
    intro C M hC hM
    have h1 : CompactSpace C := isCompact_iff_compactSpace.1 hC
    exact AddSubgroup.quotient_finite_of_isOpen _ (hM.preimage continuous_subtype_val)
  have hTL : ∀ (W : Type) [AddCommMonoid W] (C M : AddSubgroup L) [Fintype (C ⧸ M.addSubgroupOf C)] (F : L → W),
      (∀ y, ∀ m ∈ M, F (y + m) = F y) → ∀ c ∈ C, ∑ q : C ⧸ M.addSubgroupOf C, F (q.out.val + c) = ∑ q : C ⧸ M.addSubgroupOf C, F q.out.val := by
    intro W _ C M _ F hF c hc
    rw [← Equiv.sum_comp (Equiv.addRight (QuotientAddGroup.mk (⟨c, hc⟩ : C) : C ⧸ M.addSubgroupOf C)) (fun q => F q.out.val)]
    refine Finset.sum_congr rfl fun q _ => ?_
    have h1 : (QuotientAddGroup.mk (q.out + ⟨c, hc⟩) : C ⧸ M.addSubgroupOf C) =
        QuotientAddGroup.mk ((q + QuotientAddGroup.mk (⟨c, hc⟩ : C)).out) := by
      rw [QuotientAddGroup.out_eq', QuotientAddGroup.mk_add, QuotientAddGroup.out_eq']
    have h2 : -(q.out + ⟨c, hc⟩) + (q + QuotientAddGroup.mk (⟨c, hc⟩ : C)).out ∈ M.addSubgroupOf C := QuotientAddGroup.eq.1 h1
    have h3 : -(q.out.val + c) + (q + QuotientAddGroup.mk (⟨c, hc⟩ : C)).out.val ∈ M := h2
    have h4 := hF (q.out.val + c) _ h3
    rw [add_neg_cancel_left] at h4
    exact h4.symm
  have hCS : ∀ (C M : AddSubgroup L) [Fintype (C ⧸ M.addSubgroupOf C)] (E : L → ℂ),
      (∀ x y, E (x + y) = E x * E y) → (∀ m ∈ M, E m = 1) → (∃ c ∈ C, E c ≠ 1) → ∑ q : C ⧸ M.addSubgroupOf C, E q.out.val = 0 := by
    intro C M _ E hE hM ⟨c, hc, hc1⟩
    have h1 := hTL ℂ C M E (fun y m hm => by rw [hE, hM m hm, mul_one]) c hc
    rw [Finset.sum_congr rfl fun q _ => hE _ _, ← Finset.sum_mul] at h1
    have h2 : (∑ q : C ⧸ M.addSubgroupOf C, E q.out.val) * (E c - 1) = 0 := by rw [mul_sub, h1, mul_one, sub_self]
    exact (mul_eq_zero.1 h2).resolve_right (sub_ne_zero.2 hc1)
  have hRgen : ∀ y v, D y v - v ∈ R := fun y v => Submodule.subset_span ⟨y, v, rfl⟩
  have hHX : ∀ v x y, D y v = v → b x y ≠ 0 → A x v ∈ R := by
    intro v x y hv hxy
    have h1 := hADB x y v
    rw [hv] at h1
    have h2 := hRgen y (A x v)
    have h3 : (B x y - 1) • A x v ∈ R := by
      have e : (B x y - 1) • A x v = -(B x y • (D y (A x v) - A x v)) := by
        rw [smul_sub, ← h1, sub_smul, one_smul]
        abel
      rw [e]
      exact R.neg_mem (R.smul_mem _ h2)
    exact (R.smul_mem_iff (sub_ne_zero.2 (hB1 x y hxy))).1 h3
  have hRz : ∀ w ∈ R, ∃ S : Set L, IsOpen S ∧ (0 : L) ∈ S ∧ ∀ (K : AddSubgroup L) [Fintype (dK K ⧸ K.addSubgroupOf (dK K))], (K : Set L) ⊆ S →
      ∑ q : dK K ⧸ K.addSubgroupOf (dK K), D q.out.val w = 0 := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w h =>
      obtain ⟨y, u, rfl⟩ := h
      refine ⟨{z | b y z = 0} ∩ {z | D z u = u}, (hstB y).inter (hstD u), ⟨map_zero _, hD0 u⟩, fun K _ hK => ?_⟩
      have hy : y ∈ dK K := (hdK K y).2 fun z hz => (hK hz).1
      have h1 := hTL V (dK K) K (fun z => D z u) (fun z m hm => by
        change D (z + m) u = D z u
        rw [hDadd, show D m u = u from (hK hm).2]) y hy
      rw [Finset.sum_congr rfl fun q _ => map_sub (D q.out.val) (D y u) u, Finset.sum_sub_distrib, ← h1, sub_eq_zero]
      exact Finset.sum_congr rfl fun q _ => (hDadd _ _ _).symm
    | zero => exact ⟨Set.univ, isOpen_univ, trivial, fun K _ _ => Finset.sum_eq_zero fun q _ => map_zero _⟩
    | add u v _ _ hu hv =>
      obtain ⟨S, s1, s2, s3⟩ := hu
      obtain ⟨T, t1, t2, t3⟩ := hv
      refine ⟨S ∩ T, s1.inter t1, ⟨s2, t2⟩, fun K _ hK => ?_⟩
      rw [Finset.sum_congr rfl fun q _ => map_add (D q.out.val) u v, Finset.sum_add_distrib, s3 K fun z hz => (hK hz).1, t3 K fun z hz => (hK hz).2, zero_add]
    | smul r u _ hu =>
      obtain ⟨S, s1, s2, s3⟩ := hu
      refine ⟨S, s1, s2, fun K _ hK => ?_⟩
      rw [Finset.sum_congr rfl fun q _ => map_smul (D q.out.val) r u, ← Finset.smul_sum, s3 K hK, smul_zero]
  let Fm : V →ₗ[ℂ] (L → V ⧸ R) := LinearMap.pi fun x => R.mkQ.comp (A x)
  have hFm : ∀ v, Fm v = f v := fun v => rfl
  have hmkz : ∀ v, R.mkQ v = 0 ↔ v ∈ R := fun v => Submodule.Quotient.mk_eq_zero R
  have hinj : ∀ v, (∀ x, A x v ∈ R) → v = 0 := by
    intro v hv
    obtain ⟨K0, k1, k2, k3, k4⟩ := hG _ (hstD v) (hD0 v)
    have hc0 : CompactSpace (dK K0) := isCompact_iff_compactSpace.1 k3
    have hvals : (Set.range fun x : dK K0 => A x.val v).Finite :=
      ((hXl v).comp_continuous continuous_subtype_val).range_finite
    choose S s1 s2 s3 using hRz
    let T : Set L := ⋂ w ∈ hvals.toFinset.attach, S w.val (by
      obtain ⟨x, hx⟩ := hvals.mem_toFinset.1 w.2
      rw [← hx]
      exact hv _)
    have hT1 : IsOpen T := isOpen_biInter_finset fun w _ => s1 _ _
    have hT2 : (0 : L) ∈ T := Set.mem_iInter₂.2 fun w _ => s2 _ _
    obtain ⟨K, l1, l2, l3, l4⟩ := hG (T ∩ K0) (hT1.inter k1) ⟨hT2, K0.zero_mem⟩
    have hF1 := hfin (dK K) K l3 l1
    letI : Fintype (dK K ⧸ K.addSubgroupOf (dK K)) := Fintype.ofFinite _
    have hzero : ∀ x ∈ dK K0, ∑ q : dK K ⧸ K.addSubgroupOf (dK K), (B x q.out.val)⁻¹ • D q.out.val v = 0 := by
      intro x hx
      have hm : A x v ∈ hvals.toFinset := hvals.mem_toFinset.2 ⟨⟨x, hx⟩, rfl⟩
      have h1 := s3 (A x v) (hv x) K (fun z hz => Set.mem_iInter₂.1 (l2 hz).1 ⟨_, hm⟩ (Finset.mem_attach _ _))
      have h2 : A x (∑ q : dK K ⧸ K.addSubgroupOf (dK K), (B x q.out.val)⁻¹ • D q.out.val v) = 0 := by
        rw [map_sum, ← h1]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [map_smul, hADB, smul_smul, inv_mul_cancel₀ (hBne _ _), one_smul]
      have h3 := congrArg (A (-x)) h2
      rw [← hAadd, neg_add_cancel, hA0, map_zero] at h3
      exact h3
    obtain ⟨M, m1, m2, m3, m4⟩ := hG (⋂ q : dK K ⧸ K.addSubgroupOf (dK K), {y | b q.out.val y = 0})
      (isOpen_iInter_of_finite fun q => hstB _) (Set.mem_iInter.2 fun q => map_zero _)
    have hF2 := hfin (dK K0) M k3 m1
    letI : Fintype (dK K0 ⧸ M.addSubgroupOf (dK K0)) := Fintype.ofFinite _
    have hd : ∑ p : dK K0 ⧸ M.addSubgroupOf (dK K0), ∑ q : dK K ⧸ K.addSubgroupOf (dK K), (B p.out.val q.out.val)⁻¹ • D q.out.val v = 0 :=
      Finset.sum_eq_zero fun p _ => hzero _ p.out.2
    rw [Finset.sum_comm] at hd
    let N : ℂ := (Fintype.card (dK K0 ⧸ M.addSubgroupOf (dK K0)) : ℂ)
    have hN : N ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    have hin : ∀ q : dK K ⧸ K.addSubgroupOf (dK K), ∑ p : dK K0 ⧸ M.addSubgroupOf (dK K0), (B p.out.val q.out.val)⁻¹ • D q.out.val v =
        (if q.out.val ∈ K0 then N else 0) • v := by
      intro q
      rw [← Finset.sum_smul]
      by_cases hq : q.out.val ∈ K0
      · rw [if_pos hq, show D q.out.val v = v from k2 hq]
        congr 1
        rw [Finset.sum_congr rfl fun p _ => by rw [hB0 _ _ ((hdK K0 _).1 p.out.2 _ hq), inv_one], Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      · rw [if_neg hq, zero_smul]
        obtain ⟨y, hy, hqy⟩ := k4 _ hq
        rw [hCS (dK K0) M (fun x => (B x q.out.val)⁻¹) (fun x x' => by rw [hBl, mul_inv]) (fun m hm => by
          rw [hBs, hB0 _ _ (Set.mem_iInter.1 (m2 hm) q), inv_one]) ⟨y, hy, fun h => hB1 _ _ hqy (by rw [hBs]; exact inv_eq_one.1 h)⟩, zero_smul]
    rw [Finset.sum_congr rfl fun q _ => hin q, ← Finset.sum_smul] at hd
    refine (smul_eq_zero.1 hd).resolve_left ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    refine mul_ne_zero (Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 ⟨0, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩)) hN
    have h0 : (0 : dK K ⧸ K.addSubgroupOf (dK K)).out ∈ K.addSubgroupOf (dK K) :=
      (QuotientAddGroup.eq_zero_iff _).1 (QuotientAddGroup.out_eq' _)
    have h0' : (0 : dK K ⧸ K.addSubgroupOf (dK K)).out.val ∈ K := h0
    exact (l2 h0').2
  have hbump : ∀ (w' : V) (K : AddSubgroup L), IsOpen (K : Set L) → (K : Set L) ⊆ {y | A y w' = w'} → IsCompact (dK K : Set L) →
      (∀ x ∉ K, ∃ y ∈ dK K, b x y ≠ 0) → ∀ x0 : L, (fun x => if x - x0 ∈ K then R.mkQ w' else 0) ∈ LinearMap.range Fm := by
    intro w' K _ hKA hKc hKs x0
    let w : V := A (-x0) w'
    obtain ⟨M, m1, m2, _, _⟩ := hG ({y | D y w = w} ∩ {y | b x0 y = 0}) ((hstD w).inter (hstB x0)) ⟨hD0 w, map_zero _⟩
    have hF := hfin (dK K) M hKc m1
    letI : Fintype (dK K ⧸ M.addSubgroupOf (dK K)) := Fintype.ofFinite _
    let N : ℂ := (Fintype.card (dK K ⧸ M.addSubgroupOf (dK K)) : ℂ)
    have hN : N ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    refine ⟨N⁻¹ • ∑ q : dK K ⧸ M.addSubgroupOf (dK K), (B x0 q.out.val)⁻¹ • D q.out.val w, funext fun x => ?_⟩
    have hBx : ∀ y, (B x0 y)⁻¹ * B x y = B (x - x0) y := by
      intro y
      have h1 := hBl (x - x0) x0 y
      rw [sub_add_cancel] at h1
      rw [h1, mul_comm (B (x - x0) y), inv_mul_cancel_left₀ (hBne _ _)]
    have e1 : Fm (N⁻¹ • ∑ q : dK K ⧸ M.addSubgroupOf (dK K), (B x0 q.out.val)⁻¹ • D q.out.val w) x =
        N⁻¹ • ((∑ q : dK K ⧸ M.addSubgroupOf (dK K), B (x - x0) q.out.val) • R.mkQ (A x w)) := by
      change R.mkQ (A x _) = _
      rw [map_smul, map_smul, map_sum, map_sum, Finset.sum_smul]
      congr 1
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [map_smul, hADB, smul_smul, hBx, map_smul]
      congr 1
      exact (Submodule.Quotient.eq R).2 (hRgen _ _)
    rw [e1]
    by_cases hx : x - x0 ∈ K
    · rw [if_pos hx, Finset.sum_congr rfl fun q _ => hB0 (x - x0) q.out.val (by rw [hsymm]; exact (hdK K _).1 q.out.2 _ hx),
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, smul_smul, inv_mul_cancel₀ hN, one_smul]
      congr 1
      change A x (A (-x0) w') = w'
      rw [← hAadd, ← sub_eq_add_neg]
      exact hKA hx
    · rw [if_neg hx]
      by_cases hM : ∀ m ∈ M, b (x - x0) m = 0
      · obtain ⟨y, hy, hxy⟩ := hKs _ hx
        rw [hCS (dK K) M (fun y => B (x - x0) y) (fun y y' => hBr _ _ _) (fun m hm => hB0 _ _ (hM m hm)) ⟨y, hy, hB1 _ _ hxy⟩, zero_smul, smul_zero]
      · push_neg at hM
        obtain ⟨m, hm, hxm⟩ := hM
        have h1 : b x m ≠ 0 := by
          intro h
          refine hxm ?_
          rw [map_sub, AddMonoidHom.sub_apply, h, show b x0 m = 0 from (m2 hm).2, sub_zero]
        rw [(hmkz _).2 (hHX w x m (m2 hm).1 h1), smul_zero, smul_zero]
  refine ⟨fun u v huv => ?_, ?_⟩
  · refine sub_eq_zero.1 (hinj _ fun x => ?_)
    rw [← hmkz, map_sub, map_sub, sub_eq_zero]
    exact congrFun huv x
  · refine Set.ext fun g => ⟨?_, ?_⟩
    · rintro ⟨v, rfl⟩
      refine ⟨(hXl v).comp R.mkQ, ?_⟩
      obtain ⟨K, _, k2, k3, _⟩ := hG _ (hstD v) (hD0 v)
      refine ⟨dK K, k3, fun x hx => (hmkz _).2 ?_⟩
      have h1 : ∃ y ∈ K, b x y ≠ 0 := by
        by_contra hcon
        push_neg at hcon
        exact hx ((hdK K x).2 hcon)
      obtain ⟨y, hy, hxy⟩ := h1
      exact hHX v x y (k2 hy) hxy
    · rintro ⟨hg, Cg, hCg, hg0⟩
      choose w hw using fun x : L => Submodule.mkQ_surjective R (g x)
      have hloc : ∀ x, ∃ K : AddSubgroup L, IsOpen (K : Set L) ∧ (∀ z ∈ K, g (x + z) = g x) ∧ ∀ z ∈ K, A z (w x) = w x := by
        intro x
        have h1 : IsOpen {z | g (x + z) = g x} := (hg.isOpen_fiber (g x)).preimage (continuous_const.add continuous_id)
        obtain ⟨K, k1, k2, _, _⟩ := hG _ (h1.inter (hstA (w x))) ⟨by change g (x + 0) = g x; rw [add_zero], hA0 _⟩
        exact ⟨K, k1, fun z hz => (k2 hz).1, fun z hz => (k2 hz).2⟩
      choose Kx x1 x2 x3 using hloc
      have hnh : ∀ (K : AddSubgroup L), IsOpen (K : Set L) → ∀ x, {z | z - x ∈ K} ∈ nhds x := by
        intro K hK x
        refine (hK.preimage (continuous_id.sub continuous_const)).mem_nhds ?_
        change x - x ∈ K
        rw [sub_self]
        exact K.zero_mem
      obtain ⟨t, _, ht⟩ := hCg.elim_nhds_subcover (fun x => {z | z - x ∈ Kx x}) (fun x _ => hnh _ (x1 x) x)
      obtain ⟨K, k1, k2, k3, k4⟩ := hG (⋂ x ∈ t, (Kx x : Set L)) (isOpen_biInter_finset fun x _ => x1 x)
        (Set.mem_iInter₂.2 fun x _ => (Kx x).zero_mem)
      have hKx : ∀ x ∈ t, ∀ z ∈ K, z ∈ Kx x := fun x hx z hz => Set.mem_iInter₂.1 (k2 hz) x hx
      have hcov : ∀ x ∈ Cg, ∃ i ∈ t, x - i ∈ Kx i := by
        intro x hx
        obtain ⟨i, hi, h⟩ := Set.mem_iUnion₂.1 (ht hx)
        exact ⟨i, hi, h⟩
      have hinv0 : ∀ x ∈ Cg, ∀ z ∈ K, g (x + z) = g x := by
        intro x hx z hz
        obtain ⟨i, hi, h⟩ := hcov x hx
        have h1 := x2 i _ h
        have h2 := x2 i _ ((Kx i).add_mem h (hKx i hi z hz))
        rw [add_sub_cancel] at h1
        rw [← add_assoc, add_sub_cancel] at h2
        rw [h1, h2]
      have hinv : ∀ x, ∀ z ∈ K, g (x + z) = g x := by
        intro x z hz
        by_cases hx : x ∈ Cg
        · exact hinv0 x hx z hz
        · by_cases hxz : x + z ∈ Cg
          · have h1 := hinv0 _ hxz (-z) (K.neg_mem hz)
            rw [add_neg_cancel_right] at h1
            exact h1.symm
          · rw [hg0 _ hx, hg0 _ hxz]
      obtain ⟨t', _, ht'⟩ := hCg.elim_nhds_subcover (fun x => {z | z - x ∈ K}) (fun x _ => hnh _ k1 x)
      have hq : ∀ (q : L ⧸ K) (x : L), x - q.out ∈ K ↔ (QuotientAddGroup.mk x : L ⧸ K) = q := by
        intro q x
        rw [sub_eq_neg_add, ← QuotientAddGroup.eq, QuotientAddGroup.out_eq', eq_comm]
      let T : Finset (L ⧸ K) := (t'.image fun x => (QuotientAddGroup.mk x : L ⧸ K)).filter fun q => ∃ x ∈ Cg, (QuotientAddGroup.mk x : L ⧸ K) = q
      have hT : ∀ x ∈ Cg, (QuotientAddGroup.mk x : L ⧸ K) ∈ T := by
        intro x hx
        obtain ⟨i, hi, h⟩ := Set.mem_iUnion₂.1 (ht' hx)
        have h1 : x - i ∈ K := h
        refine Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨i, hi, ?_⟩, x, hx, rfl⟩
        rw [QuotientAddGroup.eq, ← sub_eq_neg_add]
        exact h1
      have hsum : g = ∑ q ∈ T, fun x => if x - q.out ∈ K then g q.out else 0 := by
        funext x
        rw [Finset.sum_apply]
        by_cases hx : (QuotientAddGroup.mk x : L ⧸ K) ∈ T
        · rw [Finset.sum_eq_single_of_mem _ hx (fun q _ hqx => if_neg fun h => hqx ((hq q x).1 h).symm), if_pos ((hq _ x).2 rfl)]
          have h1 := hinv (QuotientAddGroup.mk x : L ⧸ K).out _ ((hq _ x).2 rfl)
          rw [add_sub_cancel] at h1
          exact h1
        · rw [Finset.sum_eq_zero fun q hqT => if_neg fun h => hx (((hq q x).1 h).symm ▸ hqT)]
          exact hg0 x fun h => hx (hT x h)
      have hmem : g ∈ LinearMap.range Fm := by
        rw [hsum]
        refine Submodule.sum_mem _ fun q hqT => ?_
        obtain ⟨_, x, hx, hxq⟩ := Finset.mem_filter.1 hqT
        obtain ⟨i, hi, h⟩ := hcov x hx
        have h1 : g q.out = R.mkQ (w i) := by
          have h2 := hinv q.out _ ((hq q x).2 hxq)
          have h3 := x2 i _ h
          rw [add_sub_cancel] at h2 h3
          rw [← h2, h3, hw]
        rw [h1]
        exact hbump (w i) K k1 (fun z hz => x3 i z (hKx i hi z hz)) k3 k4 q.out
      obtain ⟨v, hv⟩ := hmem
      exact ⟨v, hv⟩
