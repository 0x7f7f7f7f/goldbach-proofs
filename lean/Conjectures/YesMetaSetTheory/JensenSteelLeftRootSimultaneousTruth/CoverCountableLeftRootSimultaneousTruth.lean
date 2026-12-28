import Conjectures.YesMetaSetTheory.JensenSteelLeftRootSimultaneousTruth.CoverCountableLeftRootFormulaValue

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

theoremₛ js_cover_countable_left_root_simultaneous_truth_l
    {ω N V V₀ P P' π K K' L S C A B i₀ i₁ a₀ a₁ D D' X E x₀ x₁ : M.Domain}
    (hw : M.IsOmega ω) (tN : M.TransitiveSet N) (tV : M.TransitiveSet V)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω N P V P' π) (rud : Rd_closed_d N) (closed : Ec_closed_d ω N)
    (fixedω : Rd_entry_d ω ω π) (fixed : ∀ j, M.mem j ω → Rd_entry_d j j π)
    (imageK : Rd_entry_d K K' π) (ωL : M.MemberSubset ω L) (upper : M.MemberSubset L K')
    (capture : ∀ f, Fn0_d ω L f → M.mem f V)
    (supports : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω L S) (aF : Fn0_d ω S A) (bF : Fn0_d ω C B)
    (hits : ∀ j u T, Rd_entry_d j u A → Rd_entry_d j T B →
      ∃ T', Rd_entry_d T T' π ∧ M.mem u T')
    (slot₀ : M.mem i₀ ω) (slot₁ : M.mem i₁ ω) (different : i₀ ≠ i₁)
    (a₀S : M.mem a₀ S) (a₁S : M.mem a₁ S)
    (power : M.IsPowerSetOf V V₀) (domainImage : Rd_entry_d D D' π)
    (a₀D' : M.mem a₀ D') (a₁D' : M.mem a₁ D')
    {n₀ n₁ : Nat} (φ₀ : Delta0UnarySchema n₀) (ρ₀ η₀ : Env M n₀)
    (params₀ : ∀ j, Rd_entry_d (ρ₀.bound j) (η₀.bound j) π)
    (φ₁ : Delta0UnarySchema n₁) (ρ₁ η₁ : Env M n₁)
    (params₁ : ∀ j, Rd_entry_d (ρ₁.bound j) (η₁.bound j) π)
    (index : Fn0_d X ω E) (xi₀ : Rd_entry_d x₀ i₀ E) (xi₁ : Rd_entry_d x₁ i₁ E) :
    ∃ A' B' T₀ T₁ f g U G Id j r₀ r₁, Fn0_d ω S A' ∧ Fn0_d ω N B' ∧
      Rd_entry_d i₀ a₀ A' ∧ Rd_entry_d i₁ a₁ A' ∧
      Rd_entry_d i₀ T₀ B' ∧ Rd_entry_d i₁ T₁ B' ∧
      (∀ q u, q ≠ i₀ → q ≠ i₁ → (Rd_entry_d q u A' ↔ Rd_entry_d q u A)) ∧
      (∀ q T, q ≠ i₀ → q ≠ i₁ → (Rd_entry_d q T B' ↔ Rd_entry_d q T B)) ∧
      M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f ω L ∧ M.mem g N ∧ Fn0_d ω K g ∧
      (∀ q u T, Rd_entry_d q u A' → Rd_entry_d q T B' →
        ∃ s, M.mem s T ∧ Ec_eval_d ω K L f g u s) ∧
      Fn0_d ω U G ∧ Fn0_d N N Id ∧
      (∀ q, M.mem q ω → Rd_entry_d q Id G) ∧ Fn0_d X N j ∧
      (∀ z y, Rd_entry_d z y j ↔ M.mem z X ∧
        Jcr_value_d ω K L f g E A' B' G z y) ∧
      M.mem r₀ T₀ ∧ M.mem r₁ T₁ ∧ Rd_entry_d x₀ r₀ j ∧ Rd_entry_d x₁ r₁ j ∧
      Ec_eval_d ω K L f g a₀ r₀ ∧ Ec_eval_d ω K L f g a₁ r₁ ∧
      M.mem r₀ D ∧ M.mem r₁ D ∧
      (φ₀.toUnarySchema.denote ρ₀ r₀ ↔ φ₀.toUnarySchema.denote η₀ a₀) ∧
      (φ₁.toUnarySchema.denote ρ₁ r₁ ↔ φ₁.toUnarySchema.denote η₁ a₁) ∧
      (a₀ = a₁ → r₀ = r₁) := by
  have map : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) π N V := by
    obtain_dep ⟨_, _, _, _, _, _, h⟩ := emb
    exact h.1.1
  have bN : Fn0_d ω N B := bF.retarget_l fun j T jT => by
    obtain_dep ⟨u, _, ju⟩ := aF.2.1 j (bF.bound_l jT).1
    obtain_dep ⟨_, edge, _⟩ := hits j u T ju jT
    exact map.input_mem_of_pairMember edge
  obtain_dep ⟨T₁, T₁', imageT₁, seed₁, read₁⟩ :=
    js_cover_countable_signed_formula_test_l Z hw tN tV emb power domainImage
      a₁D' φ₁ ρ₁ η₁ params₁
  obtain_dep ⟨A₁, updA₁, graphA₁⟩ := senv_update_exists_l (kp_pair_l (ZF.modelsKP Z)) Z (fn0_function_l (ZF.modelsKP Z) aF) slot₁ a₁S
  obtain_dep ⟨B₁, updB₁, graphB₁⟩ := senv_update_exists_l (kp_pair_l (ZF.modelsKP Z)) Z (fn0_function_l (ZF.modelsKP Z) bN) slot₁
    (map.input_mem_of_pairMember imageT₁)
  have ia₁ : Rd_entry_d i₁ a₁ A₁ := (updA₁.2 i₁ a₁).mpr (Or.inl ⟨rfl, rfl⟩)
  have iT₁ : Rd_entry_d i₁ T₁ B₁ := (updB₁.2 i₁ T₁).mpr (Or.inl ⟨rfl, rfl⟩)
  have keepA₁ q u (old : q ≠ i₁) : Rd_entry_d q u A₁ ↔ Rd_entry_d q u A :=
    (updA₁.2 q u).trans ⟨fun row => row.elim (fun h => (old h.1).elim) And.right,
      fun row => Or.inr ⟨old, row⟩⟩
  have keepB₁ q T (old : q ≠ i₁) : Rd_entry_d q T B₁ ↔ Rd_entry_d q T B :=
    (updB₁.2 q T).trans ⟨fun row => row.elim (fun h => (old h.1).elim) And.right,
      fun row => Or.inr ⟨old, row⟩⟩
  have hits₁ q u T (qu : Rd_entry_d q u A₁) (qT : Rd_entry_d q T B₁) :
      ∃ T', Rd_entry_d T T' π ∧ M.mem u T' := by
    by_cases eq : q = i₁
    · subst q
      have eqA := graphA₁.1.2 i₁ u a₁ qu ia₁
      have eqB := graphB₁.1.2 i₁ T T₁ qT iT₁
      subst u T
      exact ⟨T₁', imageT₁, seed₁⟩
    · exact hits q u T ((keepA₁ q u eq).mp qu) ((keepB₁ q T eq).mp qT)
  have aF₁ := fn0_of_function_l (ZF.modelsKP Z) graphA₁
  have bF₁ := fn0_of_function_l (ZF.modelsKP Z) graphB₁
  obtain_dep ⟨A', B', T₀, f, g, r₀, aF', bF', ia₀, iT₀, keepA₀, keepB₀,
      ff, gN, fg, realizes, eval₀, r₀D, same₀⟩ :=
    js_cover_countable_left_formula_row_l Z hw tN tV emb rud closed fixedω fixed imageK ωL upper
      capture supports aF₁ bF₁ hits₁ slot₀ a₀S power domainImage a₀D' φ₀ ρ₀ η₀ params₀
  have ia₁' : Rd_entry_d i₁ a₁ A' := (keepA₀ i₁ a₁ different.symm).mpr ia₁
  have iT₁' : Rd_entry_d i₁ T₁ B' := (keepB₀ i₁ T₁ different.symm).mpr iT₁
  have keepA q u (q₀ : q ≠ i₀) (q₁ : q ≠ i₁) :
      Rd_entry_d q u A' ↔ Rd_entry_d q u A :=
    (keepA₀ q u q₀).trans (keepA₁ q u q₁)
  have keepB q T (q₀ : q ≠ i₀) (q₁ : q ≠ i₁) :
      Rd_entry_d q T B' ↔ Rd_entry_d q T B :=
    (keepB₀ q T q₀).trans (keepB₁ q T q₁)
  obtain_dep ⟨r₁, r₁T₁, eval₁⟩ := realizes i₁ a₁ T₁ ia₁' iT₁'
  obtain ⟨r₁D, same₁⟩ := (read₁ r₁).mp r₁T₁
  obtain_dep ⟨U, G, Id, j, gF, idF, constant, jF, jRead, graphValue⟩ :=
    jcle_identity_root_graph_l Z tN ff fg index aF' bF' realizes
  obtain_dep ⟨s₀, s₀T₀, evalS₀⟩ := realizes i₀ a₀ T₀ ia₀ iT₀
  have eq₀ := ec_eval_unique_l Z.1 ff.2 fg eval₀ evalS₀
  subst s₀
  have xr₀ := graphValue x₀ i₀ a₀ T₀ r₀ xi₀ ia₀ iT₀ s₀T₀ eval₀
  have xr₁ := graphValue x₁ i₁ a₁ T₁ r₁ xi₁ ia₁' iT₁' r₁T₁ eval₁
  have sameSupport : a₀ = a₁ → r₀ = r₁ := by
    intro supportEq
    subst a₁
    exact ec_eval_unique_l Z.1 ff.2 fg eval₀ eval₁
  exact ⟨A', B', T₀, T₁, f, g, U, G, Id, j, r₀, r₁, aF', bF', ia₀, ia₁', iT₀, iT₁',
    keepA, keepB, ff, gN, fg, realizes, gF, idF, constant, jF, jRead, s₀T₀, r₁T₁,
    xr₀, xr₁, eval₀, eval₁, r₀D, r₁D, same₀, same₁, sameSupport⟩

theoremₛ js_cover_countable_left_root_same_support_truth_l
    {ω N V V₀ P P' π K K' L S C A B i₀ i₁ a D D' X E x₀ x₁ : M.Domain}
    (hw : M.IsOmega ω) (tN : M.TransitiveSet N) (tV : M.TransitiveSet V)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω N P V P' π) (rud : Rd_closed_d N) (closed : Ec_closed_d ω N)
    (fixedω : Rd_entry_d ω ω π) (fixed : ∀ j, M.mem j ω → Rd_entry_d j j π)
    (imageK : Rd_entry_d K K' π) (ωL : M.MemberSubset ω L) (upper : M.MemberSubset L K')
    (capture : ∀ f, Fn0_d ω L f → M.mem f V)
    (supports : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω L S) (aF : Fn0_d ω S A) (bF : Fn0_d ω C B)
    (hits : ∀ j u T, Rd_entry_d j u A → Rd_entry_d j T B →
      ∃ T', Rd_entry_d T T' π ∧ M.mem u T')
    (slot₀ : M.mem i₀ ω) (slot₁ : M.mem i₁ ω) (different : i₀ ≠ i₁)
    (aS : M.mem a S) (power : M.IsPowerSetOf V V₀) (domainImage : Rd_entry_d D D' π)
    (aD' : M.mem a D')
    {n₀ n₁ : Nat} (φ₀ : Delta0UnarySchema n₀) (ρ₀ η₀ : Env M n₀)
    (params₀ : ∀ j, Rd_entry_d (ρ₀.bound j) (η₀.bound j) π)
    (φ₁ : Delta0UnarySchema n₁) (ρ₁ η₁ : Env M n₁)
    (params₁ : ∀ j, Rd_entry_d (ρ₁.bound j) (η₁.bound j) π)
    (index : Fn0_d X ω E) (xi₀ : Rd_entry_d x₀ i₀ E) (xi₁ : Rd_entry_d x₁ i₁ E) :
    ∃ A' B' T₀ T₁ f g j r, Fn0_d ω S A' ∧ Fn0_d ω N B' ∧
      Rd_entry_d i₀ a A' ∧ Rd_entry_d i₁ a A' ∧
      Rd_entry_d i₀ T₀ B' ∧ Rd_entry_d i₁ T₁ B' ∧
      M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f ω L ∧ M.mem g N ∧ Fn0_d ω K g ∧ Fn0_d X N j ∧
      M.mem r T₀ ∧ M.mem r T₁ ∧ Rd_entry_d x₀ r j ∧ Rd_entry_d x₁ r j ∧
      Ec_eval_d ω K L f g a r ∧ M.mem r D ∧
      (φ₀.toUnarySchema.denote ρ₀ r ↔ φ₀.toUnarySchema.denote η₀ a) ∧
      (φ₁.toUnarySchema.denote ρ₁ r ↔ φ₁.toUnarySchema.denote η₁ a) := by
  obtain_dep ⟨A', B', T₀, T₁, f, g, _, _, _, j, r₀, r₁, aF', bF', ia₀, ia₁, iT₀, iT₁,
      _, _, ff, gN, fg, _, _, _, _, jF, _, r₀T₀, r₁T₁, xr₀, xr₁, eval₀, _, r₀D,
      _, same₀, same₁, sameSupport⟩ :=
    js_cover_countable_left_root_simultaneous_truth_l Z hw tN tV emb rud closed fixedω fixed
      imageK ωL upper capture supports aF bF hits slot₀ slot₁ different aS aS power domainImage
      aD' aD' φ₀ ρ₀ η₀ params₀ φ₁ ρ₁ η₁ params₁ index xi₀ xi₁
  have eq := sameSupport rfl
  subst r₁
  exact ⟨A', B', T₀, T₁, f, g, j, r₀, aF', bF', ia₀, ia₁, iT₀, iT₁, ff, gN, fg, jF,
    r₀T₀, r₁T₁, xr₀, xr₁, eval₀, r₀D, same₀, same₁⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
