import Mathlib

namespace GorensteinBranchAux

theorem finrank_map_add_ker {k V W : Type*} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k V]
    (f : V →ₗ[k] W) (P : Submodule k V) (h : LinearMap.ker f ≤ P) :
    Module.finrank k (P.map f) + Module.finrank k (LinearMap.ker f) = Module.finrank k P := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (f.comp P.subtype)
  rw [LinearMap.range_comp, Submodule.range_subtype, LinearMap.ker_comp] at h1
  rw [← (Submodule.comapSubtypeEquivOfLe h).finrank_eq]
  exact h1

theorem two_mul_finrank_lagrangian {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (B : V →ₗ[k] Module.Dual k V) (hB : Function.Injective B)
    (L : Submodule k V) (hL : ∀ x, x ∈ L ↔ ∀ y ∈ L, B x y = 0) :
    2 * Module.finrank k L = Module.finrank k V := by
  let Ψ : V →ₗ[k] Module.Dual k L := L.subtype.dualMap.comp B
  have hker : LinearMap.ker Ψ = L := by
    ext x
    rw [LinearMap.mem_ker, hL x]
    constructor
    · intro h y hy
      have h2 := LinearMap.congr_fun h ⟨y, hy⟩
      simpa [Ψ] using h2
    · intro h
      ext ⟨y, hy⟩
      simpa [Ψ] using h y hy
  have hBs : Function.Surjective B := by
    have heq : Module.finrank k V = Module.finrank k (Module.Dual k V) :=
      (Subspace.dual_finrank_eq).symm
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).mp hB
  have hΨs : Function.Surjective Ψ :=
    (LinearMap.dualMap_surjective_of_injective L.injective_subtype).comp hBs
  have h1 := LinearMap.finrank_range_add_finrank_ker Ψ
  rw [LinearMap.range_eq_top.mpr hΨs, finrank_top, hker, Subspace.dual_finrank_eq] at h1
  omega

end GorensteinBranchAux

theorem Conjectures.LanglandsBridges.GorensteinBranchFrobeniusBound : (by
  classical
  exact
    ∀ (k Q I : Type) [Field k] [IsAlgClosed k]
      [AddCommGroup Q] [Module k Q] [FiniteDimensional k Q]
      [Fintype I] [Nonempty I] (p : ℕ) [Fact p.Prime] [CharP k p]
      (c : I → ℕ) (hc : ∀ i, 0 < c i),
      let M := (i : I) → Fin (c i) → k
      let e : M := fun _ h => if h.val = 0 then 1 else 0
      let F : M → M := fun x i j =>
        ∑ h : Fin (c i), if p * h.val = j.val then (x i h)^p else 0
      let node := Fintype.card I = 2 ∧ ∀ i, c i = 1
      let z := fun (x : M) (i : I) => x i ⟨0,hc i⟩
      let top := fun (i : I) => fun (j : I) (h : Fin (c j)) =>
        if i = j ∧ h.val + 1 = c j then (1 : k) else 0
      ∀ (π : M →ₗ[k] Q) (φ : Q → Q) (B : M →ₗ[k] Module.Dual k M),
        Function.Surjective π → π e = 0 →
        (∀ x : M, (π x = 0 → ∀ i j, z x i = z x j)) →
        (∀ x, π (F x) = φ (π x)) →
        Function.Injective B →
        (∀ i, ∃ u : k, u ≠ 0 ∧ ∀ x, B (top i) x = u * z x i) →
        (∀ x, (π x = 0 ↔ ∀ y, (π y = 0 → B x y = 0))) →
        let δ := Module.finrank k ↥(Submodule.span k {x : Q | φ x = 0})
        let maxC := Finset.univ.sup c
        let L := LinearMap.ker π
        let pre := Submodule.span k {x : M | F x ∈ L}
        2 * Module.finrank k ↥L = (∑ i, c i) ∧
        Module.finrank k ↥pre = δ + Module.finrank k ↥L ∧
        ((∃ i, c i = 1) ↔ node) ∧
        (¬ node →
          (∀ i, 2 ≤ c i) ∧ 0 < δ ∧
          ∀ a : ℕ, (1 ≤ a → 3 ≤ p^a →
            let q := p^a
            let mid := 1 + ∑ i, ((c i : ℚ) / 2 - (((c i+q-1)/q : ℕ) : ℚ))
            mid ≤ (a : ℚ) * δ ∧
            1 / (q : ℚ) + (1 / 2 - 1 / (q : ℚ)) * maxC ≤ mid ∧
            ∀ j, 2 + (q-2) * c j ≤ 2*q*a*δ))) := by
  classical
  intro k Q I _ _ _ _ _ _ _ p _ _ c hc M e F node z top π φ B hπ hπe hz hF hB htop hL δ maxC L pre
  have hp : p.Prime := Fact.out
  -- additivity and semilinearity of F
  have hFadd : ∀ x y : M, F (x + y) = F x + F y := by
    intro x y
    funext i j
    show (∑ h : Fin (c i), if p * h.val = j.val then (x i h + y i h)^p else 0) =
      (∑ h : Fin (c i), if p * h.val = j.val then (x i h)^p else 0) +
      (∑ h : Fin (c i), if p * h.val = j.val then (y i h)^p else 0)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun h _ => ?_)
    split_ifs
    · rw [add_pow_char]
    · simp
  have hFsmul : ∀ (r : k) (x : M), F (r • x) = r ^ p • F x := by
    intro r x
    funext i j
    show (∑ h : Fin (c i), if p * h.val = j.val then (r * x i h)^p else 0) =
      r ^ p * (∑ h : Fin (c i), if p * h.val = j.val then (x i h)^p else 0)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun h _ => ?_)
    split_ifs
    · rw [mul_pow]
    · simp
  have hFzero : F 0 = 0 := by
    have h := hFadd 0 0
    simp only [add_zero] at h
    simpa using h
  have hFi_add : ∀ b (x y : M), F^[b] (x + y) = F^[b] x + F^[b] y := by
    intro b
    induction b with
    | zero => intro x y; rfl
    | succ b ih =>
      intro x y
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
        Function.iterate_succ_apply, hFadd, ih]
  have hFi_smul : ∀ b (r : k) (x : M), F^[b] (r • x) = r ^ (p ^ b) • F^[b] x := by
    intro b
    induction b with
    | zero => intro r x; simp
    | succ b ih =>
      intro r x
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hFsmul, ih, ← pow_mul,
        pow_succ', mul_comm p]
  have hFi_zero : ∀ b, F^[b] 0 = 0 := fun b => Function.iterate_fixed hFzero b
  have hφ0 : φ 0 = 0 := by
    have h := hF 0
    rw [hFzero, map_zero] at h
    exact h.symm
  have hFL : ∀ x : M, x ∈ L → F x ∈ L := by
    intro x hx
    have hx' : π x = 0 := LinearMap.mem_ker.mp hx
    show F x ∈ LinearMap.ker π
    rw [LinearMap.mem_ker, hF x, hx', hφ0]
  have hFiL : ∀ b (x : M), x ∈ L → F^[b] x ∈ L := by
    intro b
    induction b with
    | zero => intro x hx; exact hx
    | succ b ih => intro x hx; rw [Function.iterate_succ_apply]; exact ih _ (hFL x hx)
  -- the submodules K b of vectors whose b-th Frobenius image lies in L
  let K : ℕ → Submodule k M := fun b =>
    ⟨⟨⟨{x | F^[b] x ∈ L}, fun {x y} hx hy => by
        show F^[b] (x + y) ∈ L
        rw [hFi_add]
        exact L.add_mem hx hy⟩,
      by
        show F^[b] 0 ∈ L
        rw [hFi_zero]
        exact L.zero_mem⟩,
      fun r {x} hx => by
        show F^[b] (r • x) ∈ L
        rw [hFi_smul]
        exact L.smul_mem _ hx⟩
  have hKmem : ∀ b (x : M), x ∈ K b ↔ F^[b] x ∈ L := fun b x => Iff.rfl
  have hK0 : K 0 = L := Submodule.ext (fun x => Iff.rfl)
  have hK1L : L ≤ K 1 := by
    intro x hx
    rw [hKmem, Function.iterate_one]
    exact hFL x hx
  have hpre : pre = K 1 := by
    apply le_antisymm
    · rw [Submodule.span_le]
      intro x hx
      rw [SetLike.mem_coe, hKmem, Function.iterate_one]
      exact hx
    · intro x hx
      apply Submodule.subset_span
      rw [hKmem, Function.iterate_one] at hx
      exact hx
  -- dimension of M
  have hfinM : Module.finrank k M = ∑ i, c i := by
    show Module.finrank k ((i : I) → Fin (c i) → k) = _
    rw [Module.finrank_pi_fintype]
    simp
  -- part 1
  have hLag : ∀ x : M, x ∈ L ↔ ∀ y ∈ L, B x y = 0 := by
    intro x
    simp only [L, LinearMap.mem_ker]
    exact hL x
  have hsum : 2 * Module.finrank k L = ∑ i, c i := by
    rw [GorensteinBranchAux.two_mul_finrank_lagrangian B hB L hLag, hfinM]
  -- part 2
  have hmapK1 : (K 1).map π = Submodule.span k {x : Q | φ x = 0} := by
    apply le_antisymm
    · rintro _ ⟨x, hx, rfl⟩
      apply Submodule.subset_span
      show φ (π x) = 0
      rw [← hF x]
      have hx' : F x ∈ L := hx
      exact LinearMap.mem_ker.mp hx'
    · rw [Submodule.span_le]
      intro q hq
      obtain ⟨x, rfl⟩ := hπ q
      refine ⟨x, ?_, rfl⟩
      show F x ∈ LinearMap.ker π
      rw [LinearMap.mem_ker, hF x]
      exact hq
  have hK1rank : Module.finrank k (K 1) = δ + Module.finrank k L := by
    have h := GorensteinBranchAux.finrank_map_add_ker π (K 1) hK1L
    rw [hmapK1] at h
    exact h.symm
  have hpart2 : Module.finrank k pre = δ + Module.finrank k L := by
    rw [hpre]
    exact hK1rank
  -- part 3
  have hnodeIff : (∃ i, c i = 1) ↔ node := by
    constructor
    · rintro ⟨i0, hi0⟩
      obtain ⟨u0, hu0, hB0⟩ := htop i0
      have hyL : ∀ (j : I) (uj : k), uj ≠ 0 → (∀ x, B (top j) x = uj * z x j) →
          (u0⁻¹ • top i0 - uj⁻¹ • top j : M) ∈ L := by
        intro j uj huj hBj
        rw [hLag]
        intro y hy
        have hyz := hz y (LinearMap.mem_ker.mp hy) i0 j
        rw [map_sub, map_smul, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
          LinearMap.smul_apply, hB0, hBj, hyz, smul_eq_mul, smul_eq_mul,
          inv_mul_cancel_left₀ hu0, inv_mul_cancel_left₀ huj, sub_self]
      have hzval : ∀ (j : I) (uj : k), uj ≠ 0 → (∀ x, B (top j) x = uj * z x j) →
          ∀ a, z (u0⁻¹ • top i0 - uj⁻¹ • top j : M) i0 =
            z (u0⁻¹ • top i0 - uj⁻¹ • top j : M) a := by
        intro j uj huj hBj a
        exact hz _ (LinearMap.mem_ker.mp (hyL j uj huj hBj)) i0 a
      have hu0i : u0⁻¹ ≠ 0 := inv_ne_zero hu0
      have hone : ∀ j, c j = 1 := by
        intro j
        by_cases hj : j = i0
        · rw [hj]; exact hi0
        · by_contra hcj
          obtain ⟨uj, huj, hBj⟩ := htop j
          have h := hzval j uj huj hBj j
          have hcj' : ¬ (0 + 1 = c j) := by omega
          simp [z, top, hi0, hj, Ne.symm hj, hcj'] at h
          exact hu0 h
      have hcover : ∀ j, j ≠ i0 → ∀ a, a = i0 ∨ a = j := by
        intro j hj a
        by_contra hne
        push_neg at hne
        obtain ⟨uj, huj, hBj⟩ := htop j
        have h := hzval j uj huj hBj a
        simp [z, top, hi0, hj, Ne.symm hne.1, Ne.symm hne.2] at h
        exact hu0 h
      have hex : ∃ j, j ≠ i0 := by
        by_contra hall
        push_neg at hall
        have hs : ∑ i, c i = c i0 := Fintype.sum_eq_single i0 (fun j hj => absurd (hall j) hj)
        rw [hs, hi0] at hsum
        omega
      obtain ⟨j1, hj1⟩ := hex
      refine ⟨?_, hone⟩
      have huniv : (Finset.univ : Finset I) = {i0, j1} := by
        ext a
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        exact hcover j1 hj1 a
      rw [← Finset.card_univ, huniv, Finset.card_pair (Ne.symm hj1)]
    · intro h
      obtain ⟨i⟩ := ‹Nonempty I›
      exact ⟨i, h.2 i⟩
  -- the iteration estimate
  have hstep : ∀ b, Module.finrank k (K (b+1)) + Module.finrank k L ≤
      Module.finrank k (K b) + Module.finrank k (K 1) := by
    intro b
    have hVU : K b ≤ K (b+1) := by
      intro x hx
      rw [hKmem] at hx ⊢
      rw [Function.iterate_succ_apply']
      exact hFL _ hx
    obtain ⟨C, hC⟩ := Submodule.exists_isCompl (K b)
    have hsup : K b ⊔ (K (b+1) ⊓ C) = K (b+1) := by
      rw [inf_comm, ← sup_inf_assoc_of_le C hVU, hC.sup_eq_top, top_inf_eq]
    have hinf : K b ⊓ (K (b+1) ⊓ C) = ⊥ := by
      apply eq_bot_iff.mpr
      calc K b ⊓ (K (b+1) ⊓ C) ≤ K b ⊓ C := inf_le_inf_left _ inf_le_right
        _ = ⊥ := hC.inf_eq_bot
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (K b) (K (b+1) ⊓ C)
    rw [hsup, hinf, finrank_bot] at h1
    have h2 := GorensteinBranchAux.finrank_map_add_ker L.mkQ (K 1)
      (by rw [Submodule.ker_mkQ]; exact hK1L)
    rw [Submodule.ker_mkQ] at h2
    have hmemT : ∀ x : ↥(K (b+1) ⊓ C), L.mkQ (F^[b] (x : M)) ∈ (K 1).map L.mkQ := by
      intro x
      refine ⟨F^[b] (x : M), ?_, rfl⟩
      have hx : (x : M) ∈ K (b+1) := (Submodule.mem_inf.mp x.2).1
      rw [hKmem] at hx
      show F^[1] (F^[b] (x : M)) ∈ L
      rw [Function.iterate_one, ← Function.iterate_succ_apply' F b]
      exact hx
    let j : ↥(K (b+1) ⊓ C) →+ ↥((K 1).map L.mkQ) :=
      AddMonoidHom.mk' (fun x => ⟨L.mkQ (F^[b] (x : M)), hmemT x⟩) (fun x y => by
        apply Subtype.ext
        simp only [Submodule.coe_add, hFi_add, map_add])
    have h3 : Module.finrank k ↥(K (b+1) ⊓ C) ≤ Module.finrank k ↥((K 1).map L.mkQ) := by
      have hr : Module.rank k ↥(K (b+1) ⊓ C) ≤ Module.rank k ↥((K 1).map L.mkQ) := by
        refine rank_le_of_surjective_injective (fun r : k => r ^ (p ^ b)) j ?_ ?_ ?_
        · intro s
          exact IsAlgClosed.exists_pow_nat_eq s (pow_pos hp.pos b)
        · rw [injective_iff_map_eq_zero]
          intro x hx
          have hx1 : L.mkQ (F^[b] (x : M)) = 0 := congrArg Subtype.val hx
          rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hx1
          have hxb : (x : M) ∈ K b := hx1
          have hxbot : (x : M) ∈ K b ⊓ (K (b+1) ⊓ C) := Submodule.mem_inf.mpr ⟨hxb, x.2⟩
          rw [hinf, Submodule.mem_bot] at hxbot
          exact Subtype.ext hxbot
        · intro r x
          apply Subtype.ext
          show L.mkQ (F^[b] ((r • x : ↥(K (b+1) ⊓ C)) : M)) = r ^ (p ^ b) • L.mkQ (F^[b] (x : M))
          rw [Submodule.coe_smul, hFi_smul, map_smul]
      rw [← Module.finrank_eq_rank, ← Module.finrank_eq_rank] at hr
      exact_mod_cast hr
    omega
  have hiter : ∀ a, Module.finrank k (K a) + a * Module.finrank k L ≤
      Module.finrank k L + a * Module.finrank k (K 1) := by
    intro a
    induction a with
    | zero =>
      simp only [Nat.zero_mul, add_zero]
      rw [hK0]
    | succ a ih =>
      have h := hstep a
      rw [Nat.succ_mul, Nat.succ_mul]
      linarith
  -- main assembly
  refine ⟨hsum, hpart2, hnodeIff, ?_⟩
  intro hnn
  have hc2 : ∀ i, 2 ≤ c i := by
    intro i
    by_contra hlt
    have h1 : c i = 1 := by have := hc i; omega
    exact hnn (hnodeIff.mp ⟨i, h1⟩)
  have hbound : ∀ a : ℕ, 1 ≤ a → 3 ≤ p^a →
      let q := p^a
      let mid := 1 + ∑ i, ((c i : ℚ) / 2 - (((c i+q-1)/q : ℕ) : ℚ))
      mid ≤ (a : ℚ) * δ ∧
      1 / (q : ℚ) + (1 / 2 - 1 / (q : ℚ)) * maxC ≤ mid ∧
      ∀ j, 2 + (q-2) * c j ≤ 2*q*a*δ := by
    intro a ha hq3 q mid
    have hq3' : 3 ≤ q := hq3
    have hqpos : 0 < q := by omega
    have hdle : ∀ i, (c i + q - 1) / q ≤ c i := by
      intro i
      apply Nat.div_le_of_le_mul
      obtain ⟨c', hc'⟩ : ∃ c', c i = c' + 1 := ⟨c i - 1, by have := hc i; omega⟩
      rw [hc']
      have h1 : q * (c' + 1) = q * c' + q := by ring
      have h2 : c' ≤ q * c' := Nat.le_mul_of_pos_left c' hqpos
      omega
    let P0 : ((i : I) → Fin (c i) → k) →ₗ[k] ((i : I) → Fin ((c i + q - 1) / q) → k) :=
      LinearMap.pi (fun i => LinearMap.pi (fun h : Fin ((c i + q - 1) / q) =>
        ((LinearMap.proj (R := k) (φ := fun _ : Fin (c i) => k)
          (⟨h.val, lt_of_lt_of_le h.isLt (hdle i)⟩ : Fin (c i))).comp
          (LinearMap.proj (R := k) (φ := fun i : I => Fin (c i) → k) i))))
    let P : M →ₗ[k] ((i : I) → Fin ((c i + q - 1) / q) → k) := P0
    have hkerP : ∑ i, c i ≤ Module.finrank k (LinearMap.ker P) + ∑ i, (c i + q - 1) / q := by
      have h1 := LinearMap.finrank_range_add_finrank_ker P
      have h2 : Module.finrank k (LinearMap.range P) ≤ ∑ i, (c i + q - 1) / q := by
        have h3 := Submodule.finrank_le (LinearMap.range P)
        rw [Module.finrank_pi_fintype] at h3
        simpa using h3
      rw [hfinM] at h1
      omega
    have hvanish : ∀ b (x : M), (∀ i (h : Fin (c i)), p^b * h.val < c i → x i h = 0) →
        F^[b] x = 0 := by
      intro b
      induction b with
      | zero =>
        intro x hx
        funext i h
        exact hx i h (by simpa using h.isLt)
      | succ b ih =>
        intro x hx
        rw [Function.iterate_succ_apply]
        apply ih
        intro i j hj
        show (∑ h : Fin (c i), if p * h.val = j.val then (x i h)^p else 0) = 0
        apply Finset.sum_eq_zero
        intro h _
        split_ifs with hh
        · rw [hx i h (by rw [pow_succ, mul_assoc, hh]; exact hj)]
          exact zero_pow hp.ne_zero
        · rfl
    have hkerK : LinearMap.ker P ≤ K a := by
      intro x hx
      rw [hKmem]
      rw [hvanish a x ?_]
      · exact L.zero_mem
      · intro i h hh
        have hh' : q * h.val < c i := hh
        have hlt : h.val < (c i + q - 1) / q := by
          have h7 : (h.val + 1) * q ≤ c i + q - 1 := by
            have h5 : (h.val + 1) * q = q * h.val + q := by ring
            rw [h5]
            apply Nat.le_sub_of_add_le
            omega
          exact Nat.lt_of_succ_le ((Nat.le_div_iff_mul_le hqpos).mpr h7)
        have h6 := congrFun (congrFun (LinearMap.mem_ker.mp hx) i) ⟨h.val, hlt⟩
        exact h6
    have heP : e ∉ LinearMap.ker P := by
      intro he
      obtain ⟨i0⟩ := ‹Nonempty I›
      have hpos : 0 < (c i0 + q - 1) / q := Nat.div_pos (by have := hc i0; omega) hqpos
      have h6 : e i0 ⟨0, lt_of_lt_of_le hpos (hdle i0)⟩ = 0 :=
        congrFun (congrFun (LinearMap.mem_ker.mp he) i0) ⟨0, hpos⟩
      simp [e] at h6
    have hLKa : L ≤ K a := fun x hx => hFiL a x hx
    have heL : e ∈ L := LinearMap.mem_ker.mpr hπe
    have hKa_lower : Module.finrank k (LinearMap.ker P) + 1 ≤ Module.finrank k (K a) := by
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker P) L
      have h2 : Module.finrank k ↥(LinearMap.ker P ⊔ L) ≤ Module.finrank k (K a) :=
        Submodule.finrank_mono (sup_le hkerK hLKa)
      have h3 : Module.finrank k ↥(LinearMap.ker P ⊓ L) < Module.finrank k L := by
        apply Submodule.finrank_lt_finrank_of_lt
        refine lt_of_le_of_ne inf_le_right ?_
        intro heq
        apply heP
        have h4 : e ∈ LinearMap.ker P ⊓ L := by rw [heq]; exact heL
        exact (Submodule.mem_inf.mp h4).1
      omega
    have hKa_upper : Module.finrank k (K a) ≤ Module.finrank k L + a * δ := by
      have h := hiter a
      rw [hK1rank, Nat.mul_add] at h
      linarith
    have hnat : (∑ i, c i) + 1 ≤ Module.finrank k L + a * δ + ∑ i, (c i + q - 1) / q := by
      linarith
    have hqQ : (3 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq3'
    have hqQpos : (0 : ℚ) < (q : ℚ) := by linarith
    have hfirst : mid ≤ (a : ℚ) * δ := by
      have hmid : mid = 1 + ((∑ i, (c i : ℚ)) / 2 - ∑ i, (((c i + q - 1) / q : ℕ) : ℚ)) := by
        show 1 + ∑ i, ((c i : ℚ) / 2 - (((c i+q-1)/q : ℕ) : ℚ)) = _
        rw [Finset.sum_sub_distrib, Finset.sum_div]
      have hnatQ : ((∑ i, c i : ℕ) : ℚ) + 1 ≤ ((Module.finrank k L : ℕ) : ℚ) + (a : ℚ) * δ +
          ((∑ i, (c i + q - 1) / q : ℕ) : ℚ) := by exact_mod_cast hnat
      have hsumQ : ((∑ i, c i : ℕ) : ℚ) = 2 * ((Module.finrank k L : ℕ) : ℚ) := by
        exact_mod_cast hsum.symm
      push_cast at hnatQ hsumQ
      rw [hmid]
      linarith
    have hterm : ∀ i, (0 : ℚ) ≤ (c i : ℚ) / 2 - (((c i + q - 1) / q : ℕ) : ℚ) := by
      intro i
      have h2c := hc2 i
      have hd : (c i + q - 1) / q * q ≤ c i + q - 1 := Nat.div_mul_le_self _ _
      have hle : 2 * ((c i + q - 1) / q) ≤ c i := by
        rcases Nat.eq_zero_or_pos ((c i + q - 1) / q) with h0 | h0
        · rw [h0]; omega
        · obtain ⟨d', hd'⟩ : ∃ d', (c i + q - 1) / q = d' + 1 := ⟨_, (Nat.succ_pred_eq_of_pos h0).symm⟩
          obtain ⟨q', hq'⟩ : ∃ q', q = q' + 3 := ⟨q - 3, by omega⟩
          rw [hd'] at hd ⊢
          rw [hq'] at hd
          have h7 : (d' + 1) * (q' + 3) = d' * q' + 3 * d' + q' + 3 := by ring
          omega
      have hleQ : (2 : ℚ) * (((c i + q - 1) / q : ℕ) : ℚ) ≤ (c i : ℚ) := by exact_mod_cast hle
      linarith
    have hsecond : 1 / (q : ℚ) + (1 / 2 - 1 / (q : ℚ)) * maxC ≤ mid := by
      obtain ⟨i1, _, hi1⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset I)
        Finset.univ_nonempty c
      have hmaxC : (maxC : ℚ) = (c i1 : ℚ) := by
        show ((Finset.univ.sup c : ℕ) : ℚ) = _
        rw [hi1]
      have hsingle : (c i1 : ℚ) / 2 - (((c i1 + q - 1) / q : ℕ) : ℚ) ≤
          ∑ i, ((c i : ℚ) / 2 - (((c i + q - 1) / q : ℕ) : ℚ)) :=
        Finset.single_le_sum (fun i _ => hterm i) (Finset.mem_univ i1)
      have hd1 : (((c i1 + q - 1) / q : ℕ) : ℚ) * (q : ℚ) ≤ (c i1 : ℚ) + q - 1 := by
        have h1 : (c i1 + q - 1) / q * q ≤ c i1 + q - 1 := Nat.div_mul_le_self _ _
        have h2 : 1 ≤ c i1 + q := by omega
        have h3 : ((c i1 + q - 1 : ℕ) : ℚ) = (c i1 : ℚ) + q - 1 := by
          rw [Nat.cast_sub h2]
          push_cast
          ring
        rw [← h3]
        exact_mod_cast h1
      have hd2 : (((c i1 + q - 1) / q : ℕ) : ℚ) ≤ ((c i1 : ℚ) + q - 1) / q := by
        rw [le_div_iff₀ hqQpos]
        exact hd1
      have hd3 : ((c i1 : ℚ) + q - 1) / q = (c i1 : ℚ) * (1 / q) + 1 - 1 / q := by
        field_simp
      have hmid : mid = 1 + ∑ i, ((c i : ℚ) / 2 - (((c i+q-1)/q : ℕ) : ℚ)) := rfl
      rw [hmid, hmaxC]
      rw [hd3] at hd2
      nlinarith
    refine ⟨hfirst, hsecond, ?_⟩
    intro j
    have hA : 1 / (q : ℚ) + (1 / 2 - 1 / (q : ℚ)) * maxC ≤ (a : ℚ) * δ :=
      le_trans hsecond hfirst
    have hq0 : (q : ℚ) ≠ 0 := ne_of_gt hqQpos
    have hB' : (2 * (q : ℚ)) * (1 / (q : ℚ) + (1 / 2 - 1 / (q : ℚ)) * maxC) =
        2 + ((q : ℚ) - 2) * maxC := by
      field_simp
    have hC' : (2 * (q : ℚ)) * (1 / (q : ℚ) + (1 / 2 - 1 / (q : ℚ)) * maxC) ≤
        (2 * (q : ℚ)) * ((a : ℚ) * δ) :=
      mul_le_mul_of_nonneg_left hA (by positivity)
    rw [hB'] at hC'
    have hcj : c j ≤ maxC := Finset.le_sup (f := c) (Finset.mem_univ j)
    have hcjQ : (c j : ℚ) ≤ (maxC : ℚ) := by exact_mod_cast hcj
    have hprod : ((q : ℚ) - 2) * (c j : ℚ) ≤ ((q : ℚ) - 2) * (maxC : ℚ) :=
      mul_le_mul_of_nonneg_left hcjQ (by linarith)
    have key : ((2 + (q - 2) * c j : ℕ) : ℚ) ≤ ((2 * q * a * δ : ℕ) : ℚ) := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ q)]
      push_cast
      nlinarith
    exact_mod_cast key
  refine ⟨hc2, ?_, hbound⟩
  -- positivity of δ from the bound at a = 2
  have h2 := (hbound 2 (by norm_num) (by
    have h22 : 2 ≤ p := hp.two_le
    have : 4 ≤ p ^ 2 := by nlinarith
    omega)).2.2
  obtain ⟨i0⟩ := ‹Nonempty I›
  have h3 := h2 i0
  rcases Nat.eq_zero_or_pos δ with h0 | h0
  · rw [h0] at h3
    simp at h3
  · exact h0
