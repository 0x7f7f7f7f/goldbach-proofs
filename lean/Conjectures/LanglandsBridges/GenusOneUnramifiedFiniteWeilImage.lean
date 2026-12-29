import Mathlib

theorem Conjectures.LanglandsBridges.GenusOneUnramifiedFiniteWeilImage : (
by
  classical
  exact
    ∀ (k Γ G Δ : Type) [Field k] [Group Γ] [TopologicalSpace Γ]
      [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ] [TotallyDisconnectedSpace Γ]
      [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
      [Group Δ] [Finite Δ] [TopologicalSpace Δ] [DiscreteTopology Δ]
      (W : Subgroup Γ) (N : Subgroup ↥W) (z : ↥W)
      (δ : Γ →* Δ) (pr : G →* Δ) (σ : ↥W →* G)
      (n : ℕ) (ρ : G →* Matrix (Fin n) (Fin n) k),
      Dense (W : Set Γ) → N.Normal →
      (∀ x : ↥W, ∃ y : ↥N, ∃ t : ℤ, x = y.val * z^t) →
      (∀ d : ℕ, (0 < d → ∃ U : Set Γ, IsOpen U ∧ (1 : Γ) ∈ U ∧
        ∀ (y : ↥N) (t : ℤ), (((y.val * z^t : ↥W) : Γ) ∈ U → (d : ℤ) ∣ t))) →
      (∀ d : ℕ, (0 < d →
        ∃ S : Finset ↥N, ∀ x : ↥N, ∃ y ∈ S, ∃ h : ↥N,
          x.val = y.val * (z^d * h.val * (z^d)⁻¹ * h.val⁻¹))) →
      Continuous δ → Continuous pr →
      (∀ x : ↥W, pr (σ x) = δ x.val) →
      Continuous (fun x : ↥N => σ x.val) →
      {g : G | pr g = 1 ∧ ∀ x : ↥W, g * σ x = σ x * g}.Finite →
      Function.Injective ρ →
      (∀ (x : ↥N) (i j : Fin n), (i ≠ j → ρ (σ x.val) i j = 0)) →
      (∃ d : ℕ, 0 < d ∧ σ z ^ d = 1) ∧
      (Set.range σ).Finite ∧
      (∃! τ : Γ →* G, Continuous τ ∧ ∀ x : ↥W, τ x.val = σ x) ∧
      (∀ τ : Γ →* G, (Continuous τ → (∀ x : ↥W, τ x.val = σ x) →
        pr.comp τ = δ ∧ Set.range τ = Set.range σ))
) := by
  classical
  intro k Γ G Δ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W N z δ pr σ n ρ
    dense nrm dec small fin cδ cp prσ cσ cen inj diag
  have rep (x : N) : ρ (σ x.val) = Matrix.diagonal (fun i => ρ (σ x.val) i i) := by
    ext i j
    by_cases h : i = j
    · subst j; simp
    · simp [Matrix.diagonal_apply_ne _ h,diag x i j h]
  let u := σ z
  let code (a : ℕ) := (pr (u^a), fun (i j : Fin n) => decide (ρ (u^a) i j = 0))
  have coinc : ∃ a d : ℕ, 0 < d ∧ code a = code (a+d) := by
    obtain ⟨a,b,h,e⟩ := Finite.exists_ne_map_eq_of_infinite code
    rcases lt_or_gt_of_ne h with h|h
    · exact ⟨a,b-a,by omega, by rwa [Nat.add_sub_of_le h.le]⟩
    · exact ⟨b,a-b,by omega, by rw [Nat.add_sub_of_le h.le,e]⟩
  obtain ⟨a,d,hd,ed⟩ := coinc
  have pc : pr (u^d) = 1 := by
    have h : pr (u^a) = pr (u^(a+d)) := congrArg Prod.fst ed
    rw [pow_add,map_mul] at h
    exact (mul_left_cancel (h.symm.trans (mul_one _).symm))
  have cc (x : N) : Commute (u^d) (σ x.val) := by
    let y : N := ⟨z^(a+d) * x.val * (z^(a+d))⁻¹,nrm.conj_mem _ x.property _⟩
    have hb : u^(a+d) * σ x.val = σ y.val * u^(a+d) := by
      simp [y,u,mul_assoc]
    have hm : ρ (u^(a+d)) * ρ (σ x.val) = ρ (σ y.val) * ρ (u^(a+d)) := by
      rw [← map_mul,← map_mul,hb]
    have ha : u^a * σ x.val = σ y.val * u^a := by
      apply inj
      rw [map_mul,map_mul,rep x,rep y]
      rw [rep x,rep y] at hm
      ext i j
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
      by_cases hz : ρ (u^a) i j = 0
      · rw [hz,zero_mul,mul_zero]
      have hn : ρ (u^(a+d)) i j ≠ 0 := by
        have h : decide (ρ (u^a) i j = 0) = decide (ρ (u^(a+d)) i j = 0) :=
          congrArg (fun c => c.2 i j) ed
        exact fun hh => hz (of_decide_eq_true (h.trans (decide_eq_true hh)))
      have h := congrArg (fun M => M i j) hm
      rw [Matrix.mul_diagonal,Matrix.diagonal_mul,mul_comm _ (ρ (u^(a+d)) i j)] at h
      rw [mul_left_cancel₀ hn h,mul_comm]
    rw [pow_add,mul_assoc,← mul_assoc (σ y.val),←ha,mul_assoc] at hb
    exact mul_left_cancel hb
  have order : ∃ e : ℕ, 0 < e ∧ u^e = 1 := by
    let T := {g : G | pr g = 1 ∧ ∀ x : W, g * σ x = σ x * g}
    let : Finite T := cen
    let b (j : ℕ) : T := ⟨(u^d)^j, by rw [map_pow,pc,one_pow],by
      intro w
      obtain ⟨y,t,rfl⟩ := dec w
      rw [map_mul,map_zpow]
      exact (((cc y).mul_right (((Commute.refl u).pow_left d).zpow_right t)).pow_left j).eq⟩
    obtain ⟨l,r,ne,eq⟩ := Finite.exists_ne_map_eq_of_infinite b
    have sub (i j : ℕ) (h : i < j) (he : b i = b j) : ∃ e : ℕ, 0 < e ∧ u^e = 1 := by
      refine ⟨d*(j-i),mul_pos hd (by omega),?_⟩
      rw [pow_mul]
      apply mul_left_cancel (a := (u^d)^i)
      rw [←pow_add,Nat.add_sub_of_le h.le,mul_one]
      exact congrArg Subtype.val he.symm
    exact (lt_or_gt_of_ne ne).elim (fun h => sub l r h eq) (fun h => sub r l h eq.symm)
  obtain ⟨e,he,heq⟩ := order
  have pow0 (m : ℤ) (h : (e : ℤ) ∣ m) : (σ z)^m = 1 := by
    obtain ⟨b,rfl⟩ := h
    rw [zpow_mul,zpow_natCast,show (σ z)^e = 1 from heq,one_zpow]
  have nf : (Set.range fun x : N => σ x.val).Finite := by
    obtain ⟨S,hS⟩ := fin e he
    refine (S.finite_toSet.image (fun x => σ x.val)).subset ?_
    rintro _ ⟨x,rfl⟩
    obtain ⟨y,hy,b,h⟩ := hS x
    exact ⟨y,hy,by change σ y.val = σ x.val; rw [h];simp [show (σ z)^e = 1 from heq]⟩
  have sf : (Set.range σ).Finite := by
    refine (nf.image2 (· * ·) ((Set.finite_Iio e).image (fun i => u^i))).subset ?_
    rintro _ ⟨w,rfl⟩
    obtain ⟨y,t,rfl⟩ := dec w
    have hp : 0 < (e : ℤ) := by omega
    have ht := Int.emod_nonneg t hp.ne'
    have lt := Int.emod_lt_of_pos t hp
    refine ⟨_,⟨y,rfl⟩,_,⟨(t % e).toNat,show (t % e).toNat < e from by omega,rfl⟩,?_⟩
    change σ y.val * u^(t % e).toNat = σ (y.val * z^t)
    rw [map_mul,map_zpow,← zpow_natCast,Int.toNat_of_nonneg ht,Int.emod_def,zpow_sub,
      show u ^ ((e:ℤ) * (t / (e:ℤ))) = 1 from pow0 _ (dvd_mul_right _ _),inv_one,mul_one]
  have dr : DenseRange (fun w : W => (w : Γ)) := by
    change Dense (Set.range (Subtype.val : W → Γ))
    rw [Subtype.range_val]
    exact dense
  have kerOpen : ∃ V : Set Γ, IsOpen V ∧ 1 ∈ V ∧ ∀ w : W, (w : Γ) ∈ V → σ w = 1 := by
    let R := (Set.range fun x : N => σ x.val) \ {1}
    have op : IsOpen ((fun x : N => σ x.val) ⁻¹' Rᶜ) :=
      (nf.sdiff (t := {1})).isClosed.isOpen_compl.preimage cσ
    obtain ⟨U,oU,hU⟩ := (Topology.IsInducing.subtypeVal.comp
      Topology.IsInducing.subtypeVal).isOpen_iff.mp op
    have h1 : (1 : Γ) ∈ U := by
      change (1 : N) ∈ (Subtype.val ∘ Subtype.val) ⁻¹' U
      apply (Set.ext_iff.mp hU (1 : N)).mpr
      simp [R]
    obtain ⟨H,hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one oU h1
    have : H.toSubgroup.FiniteIndex := Subgroup.finiteIndex_iff_finite_quotient.mpr (finite_of_compact_of_discrete)
    obtain ⟨V,oV,v1,div⟩ := small (e*H.toSubgroup.index) (mul_pos he Subgroup.index_pos)
    refine ⟨V ∩ (H : Set Γ),oV.inter H.isOpen,⟨v1,one_mem H⟩,?_⟩
    intro w hw
    obtain ⟨y,t,rfl⟩ := dec w
    have dt := div y t hw.1
    rw [Nat.cast_mul] at dt
    have hz : (z.val)^t ∈ H := by
      obtain ⟨l,hl⟩ := dvd_trans (dvd_mul_left _ _) dt
      rw [hl,zpow_mul,zpow_natCast]
      exact H.toSubgroup.zpow_mem (H.toSubgroup.pow_index_mem z.val) _
    have hy : (y.val : Γ) ∈ H := by
      have h : (y.val : Γ) * (z.val)^t ∈ H := hw.2
      simpa using mul_mem h (inv_mem hz)
    have a : y ∈ (Subtype.val ∘ Subtype.val) ⁻¹' U := hH hy
    have aa := (Set.ext_iff.mp hU y).mp a
    rw [map_mul,map_zpow,pow0 _ (dvd_trans (dvd_mul_right _ _) dt),mul_one]
    exact Classical.byContradiction fun hh => aa ⟨⟨y,rfl⟩,hh⟩
  obtain ⟨V,oV,v1,kV⟩ := kerOpen
  obtain ⟨B,hB⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one oV v1
  let q := QuotientGroup.mk' B.toSubgroup
  let p := q.comp W.subtype
  have qc : Continuous q := QuotientGroup.continuous_mk
  have ps : Function.Surjective p := by
    intro y
    obtain ⟨x,hx⟩ := QuotientGroup.mk'_surjective B.toSubgroup y
    obtain ⟨a,ha⟩ := dr.exists_mem_open ((isOpen_discrete ({y} : Set (Γ ⧸ B.toSubgroup))).preimage qc) ⟨x,hx⟩
    exact ⟨a,ha⟩
  have pk : p.ker ≤ σ.ker := fun x hx => kV x (hB ((QuotientGroup.eq_one_iff _).mp hx))
  obtain ⟨r,hr⟩ := ps.hasRightInverse
  let e' := p.liftOfRightInverseAux r hr σ pk
  let τ := e'.comp q
  have tc : Continuous τ := (show Continuous e' from continuous_of_discreteTopology).comp qc
  have te (x : W) : τ x.val = σ x := p.liftOfRightInverseAux_comp_apply r hr σ pk x
  refine ⟨⟨e,he,heq⟩,sf,⟨τ,⟨tc,te⟩,?_⟩,?_⟩
  · rintro f ⟨cf,hf⟩
    exact DFunLike.coe_injective (dr.equalizer cf tc (funext fun x => (hf x).trans (te x).symm))
  · intro f cf hf
    refine ⟨DFunLike.coe_injective (dr.equalizer (cp.comp cf) cδ (funext fun x =>
      (congrArg pr (hf x)).trans (prσ x))),Set.Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨x,rfl⟩
      exact dr.induction_on (p := fun z => f z ∈ Set.range σ) x (sf.isClosed.preimage cf)
        (fun a => ⟨a,(hf a).symm⟩)
    · rintro _ ⟨x,rfl⟩
      exact ⟨x.val,hf x⟩
