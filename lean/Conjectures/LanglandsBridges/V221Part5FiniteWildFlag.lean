import Mathlib

theorem Conjectures.LanglandsBridges.V221Part5FiniteWildFlag : (by
  classical
  exact
    ∀ (p : ℕ) [Fact p.Prime] (G V : Type) [Group G] [Finite G] [AddCommGroup V]
      [Module (ZMod p) V] [FiniteDimensional (ZMod p) V] (ρ : Representation (ZMod p) G V),
      IsPGroup p G →
      let n := Module.finrank (ZMod p) V
      ∃ L : ℕ → Submodule (ZMod p) V, Monotone L ∧ L 0 = ⊥ ∧ L n = ⊤ ∧
        (∀ i, Module.finrank (ZMod p) (L i) = min i n) ∧
        ∀ i g, ∀ v ∈ L (i+1), ρ g v - v ∈ L i) := by
  classical
  intro p _ G V _ _ _ _ _ ρ hp n
  let S := {U : Submodule (ZMod p) V // ∀ g, U ≤ U.comap (ρ g)}
  have step (U : S) : ∃ W : S, U.val ≤ W.val ∧
      Module.finrank (ZMod p) W.val = min (Module.finrank (ZMod p) U.val + 1) n ∧
      ∀ g, ∀ v ∈ W.val, ρ g v - v ∈ U.val := by
    by_cases h : U.val = ⊤
    · exact ⟨U,le_rfl,by rw [h];simp [n],by simp [h]⟩
    let Q := V ⧸ U.val
    let σ := ρ.quotient U.val U.property
    letI : MulAction G Q :=
      { smul := fun g x => σ g x
        one_smul := by intro x;change σ 1 x = x;rw [map_one];rfl
        mul_smul := by intro a b x;change σ (a*b) x = σ a (σ b x);rw [map_mul];rfl }
    haveI : Nontrivial Q := by
      by_contra! hs
      apply h; apply top_unique;intro x _
      exact (Submodule.Quotient.mk_eq_zero _).mp (Subsingleton.elim _ _)
    haveI : Finite Q := Module.finite_of_finite (ZMod p)
    have hc : p ∣ Nat.card Q := by
      rw [Module.natCard_eq_pow_finrank (K := ZMod p),Nat.card_zmod]
      exact dvd_pow_self _ (Module.finrank_pos.ne')
    obtain ⟨y,hy,hne⟩ := hp.exists_fixed_point_of_prime_dvd_card_of_fixed_point Q hc
      (show (0 : Q) ∈ MulAction.fixedPoints G Q from fun g => map_zero (σ g))
    obtain ⟨x,rfl⟩ := U.val.mkQ_surjective y
    have hx : x ∉ U.val := fun hx => hne ((Submodule.Quotient.mk_eq_zero _).mpr hx).symm
    let W := U.val ⊔ (ZMod p) ∙ x
    have hw (g) (v) (hv : v ∈ W) : ρ g v - v ∈ U.val := by
      obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hv
      obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hb
      rw [map_add,map_smul,add_sub_add_comm,← smul_sub]
      refine U.val.add_mem (U.val.sub_mem (U.property g ha) ha) (U.val.smul_mem _ ?_)
      rw [← Submodule.Quotient.mk_eq_zero]
      change U.val.mkQ (ρ g x - x) = 0
      rw [map_sub,sub_eq_zero]
      exact hy g
    have hl : U.val ≤ W := le_sup_left
    refine ⟨⟨W,fun g v hv => ?_⟩,hl,?_,hw⟩
    · change ρ g v ∈ W
      simpa using W.add_mem (hl (hw g v hv)) hv
    · change Module.finrank (ZMod p) W = _
      have hdim : Module.finrank (ZMod p) W = Module.finrank (ZMod p) U.val + 1 := by
        unfold W
        rw [Submodule.finrank_sup_span_singleton hx]
      rw [hdim,min_eq_left (hdim ▸ W.finrank_le)]
  choose f hf hd he using step
  let L : ℕ → S := Nat.rec ⟨⊥,by simp⟩ (fun _ U => f U)
  have hr (i) : Module.finrank (ZMod p) (L i).val = min i n := by
    induction i with
    | zero => change Module.finrank (ZMod p) (⊥ : Submodule (ZMod p) V) = _;simp
    | succ i ih => rw [show L (i+1) = f (L i) from rfl,hd,ih];omega
  refine ⟨fun i => (L i).val,monotone_nat_of_le_succ (fun i => hf _),rfl,?_,hr,fun i => he _⟩
  exact Submodule.eq_top_of_finrank_eq (by rw [hr,min_self])
