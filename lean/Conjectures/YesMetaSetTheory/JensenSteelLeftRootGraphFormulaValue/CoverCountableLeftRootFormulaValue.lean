import Conjectures.YesMetaSetTheory.JensenSteelCountableLeftFormulaTest.CoverCountableLeftRootTruth
import Conjectures.YesMetaSetTheory.JensenSteelCoverCountableCompatibleRootMaps.CoverCountableRootMaps

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ jcle_identity_root_graph_l
    {ω N K L f g X S E A B : M.Domain}
    (tN : M.TransitiveSet N) (ff : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f ω L) (fg : Fn0_d ω K g)
    (index : Fn0_d X ω E) (aF : Fn0_d ω S A) (bF : Fn0_d ω N B)
    (realizes : ∀ i a T, Rd_entry_d i a A → Rd_entry_d i T B →
      ∃ r, M.mem r T ∧ Ec_eval_d ω K L f g a r) :
    ∃ U G Id j, Fn0_d ω U G ∧ Fn0_d N N Id ∧
      (∀ i, M.mem i ω → Rd_entry_d i Id G) ∧ Fn0_d X N j ∧
      (∀ x y, Rd_entry_d x y j ↔ M.mem x X ∧ Jcr_value_d ω K L f g E A B G x y) ∧
      ∀ x i a T r, Rd_entry_d x i E → Rd_entry_d i a A → Rd_entry_d i T B →
        M.mem r T → Ec_eval_d ω K L f g a r → Rd_entry_d x r j := by
  obtainₛ Id, idFn, idRead := ⟪x ∈ N ↦ y ∈ N | x = y⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtainₛ U, idU := ⟪{Id}⟫
  obtainₛ G, gFn, gRead := ⟪i ∈ ω ↦ h ∈ U | h = Id⟫ using (kp_pair_l (ZF.modelsKP Z))
  have idF : Fn0_d N N Id := fn0_of_function_l (ZF.modelsKP Z) idFn
  have gF : Fn0_d ω U G := fn0_of_function_l (ZF.modelsKP Z) gFn
  obtainₛ j, jFn, jRead := ⟪x ∈ X ↦ y ∈ N |
    Jcr_value_d(ω, K, L, f, g, E, A, B, G, x, y)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro x hx
    obtain_dep ⟨i, hi, xi⟩ := index.2.1 x hx
    obtain_dep ⟨a, _, ia⟩ := aF.2.1 i hi
    obtain_dep ⟨T, TN, iT⟩ := bF.2.1 i hi
    obtain_dep ⟨r, rT, eval⟩ := realizes i a T ia iT
    have ih : Rd_entry_d i Id G := (gRead i Id).mpr ⟨hi, rfl⟩
    have rr : Rd_entry_d r r Id := (idRead r r).mpr ⟨tN T TN r rT, rfl⟩
    exact ⟨r, i, hi, a, T, Id, r, xi, ia, iT, ih, rT, eval, rr⟩
  case unique =>
    intro x _ y z hy hz
    obtain_dep ⟨i, _, a, T, h₁, r, xi, ia, iT, ih₁, _, eval₁, ry⟩ := hy
    obtain_dep ⟨k, _, b, _, h₂, s, xk, kb, _, ih₂, _, eval₂, sz⟩ := hz
    have ei := (fn0_function_l (ZF.modelsKP Z) index).1.2 x k i xk xi
    subst k
    have ea := (fn0_function_l (ZF.modelsKP Z) aF).1.2 i b a kb ia
    subst b
    have eh₁ := ((gRead i h₁).mp ih₁).2
    have eh₂ := ((gRead i h₂).mp ih₂).2
    subst h₁ h₂
    have eq := ec_eval_unique_l Z.1 ff.2 fg eval₁ eval₂
    subst s
    have ry' := (idRead r y).mp ry
    have sz' := (idRead r z).mp sz
    exact ry'.2.symm.trans sz'.2
  case bound =>
    intro x y _ value
    obtain_dep ⟨i, _, _, _, h, r, _, _, _, ih, _, _, ry⟩ := value
    have eh := ((gRead i h).mp ih).2
    subst h
    obtain ⟨rN, same⟩ := (idRead r y).mp ry
    subst y
    exact rN
  have jF : Fn0_d X N j := fn0_of_function_l (ZF.modelsKP Z) jFn
  refine ⟨U, G, Id, j, gF, idF, fun i hi => (gRead i Id).mpr ⟨hi, rfl⟩, jF, jRead, ?_⟩
  intro x i a T r xi ia iT rT eval
  have iω := (bF.bound_l iT).1
  have TN := (bF.bound_l iT).2
  have ih : Rd_entry_d i Id G := (gRead i Id).mpr ⟨iω, rfl⟩
  have rr : Rd_entry_d r r Id := (idRead r r).mpr ⟨tN T TN r rT, rfl⟩
  have value : Jcr_value_d ω K L f g E A B G x r :=
    ⟨i, iω, a, T, Id, r, xi, ia, iT, ih, rT, eval, rr⟩
  exact (jRead x r).mpr ⟨(index.bound_l xi).1, value⟩

theoremₛ js_cover_countable_left_root_formula_value_l
    {ω N V V₀ P P' π K K' L S C A B i a D D' X E x : M.Domain}
    (hw : M.IsOmega ω) (tN : M.TransitiveSet N) (tV : M.TransitiveSet V)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω N P V P' π) (rud : Rd_closed_d N) (closed : Ec_closed_d ω N)
    (fixedω : Rd_entry_d ω ω π) (fixed : ∀ j, M.mem j ω → Rd_entry_d j j π)
    (imageK : Rd_entry_d K K' π) (ωL : M.MemberSubset ω L) (upper : M.MemberSubset L K')
    (capture : ∀ f, Fn0_d ω L f → M.mem f V)
    (supports : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω L S) (aF : Fn0_d ω S A) (bF : Fn0_d ω C B)
    (hits : ∀ j u T, Rd_entry_d j u A → Rd_entry_d j T B →
      ∃ T', Rd_entry_d T T' π ∧ M.mem u T')
    (slot : M.mem i ω) (aS : M.mem a S)
    (power : M.IsPowerSetOf V V₀) (domainImage : Rd_entry_d D D' π) (aD' : M.mem a D')
    {n : Nat} (φ : Delta0UnarySchema n) (ρ η : Env M n)
    (params : ∀ j, Rd_entry_d (ρ.bound j) (η.bound j) π)
    (index : Fn0_d X ω E) (xi : Rd_entry_d x i E) :
    ∃ A' B' T f g U G Id j r, Fn0_d ω S A' ∧ Fn0_d ω N B' ∧
      Rd_entry_d i a A' ∧ Rd_entry_d i T B' ∧
      (∀ q u, q ≠ i → (Rd_entry_d q u A' ↔ Rd_entry_d q u A)) ∧
      (∀ q T', q ≠ i → (Rd_entry_d q T' B' ↔ Rd_entry_d q T' B)) ∧
      M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f ω L ∧ M.mem g N ∧ Fn0_d ω K g ∧
      (∀ q u T', Rd_entry_d q u A' → Rd_entry_d q T' B' →
        ∃ s, M.mem s T' ∧ Ec_eval_d ω K L f g u s) ∧
      Fn0_d ω U G ∧ Fn0_d N N Id ∧
      (∀ q, M.mem q ω → Rd_entry_d q Id G) ∧ Fn0_d X N j ∧
      (∀ z y, Rd_entry_d z y j ↔ M.mem z X ∧
        Jcr_value_d ω K L f g E A' B' G z y) ∧
      M.mem r T ∧ Rd_entry_d x r j ∧ Ec_eval_d ω K L f g a r ∧ M.mem r D ∧
      (φ.toUnarySchema.denote ρ r ↔ φ.toUnarySchema.denote η a) := by
  obtain_dep ⟨A', B', T, f, g, r, aF', bF', ia, iT, keepA, keepB, ff, gN, fg, realizes,
    eval, rD, same⟩ := js_cover_countable_left_formula_row_l Z hw tN tV emb rud closed
      fixedω fixed imageK ωL upper capture supports aF bF hits slot aS power domainImage aD'
      φ ρ η params
  obtain_dep ⟨U, G, Id, j, gF, idF, constant, jF, jRead, graphValue⟩ :=
    jcle_identity_root_graph_l Z tN ff fg index aF' bF' realizes
  obtain_dep ⟨r₀, r₀T, eval₀⟩ := realizes i a T ia iT
  have eq := ec_eval_unique_l Z.1 ff.2 fg eval eval₀
  subst r₀
  have xr := graphValue x i a T r xi ia iT r₀T eval
  exact ⟨A', B', T, f, g, U, G, Id, j, r, aF', bF', ia, iT, keepA, keepB, ff, gN, fg,
    realizes, gF, idF, constant, jF, jRead, r₀T, xr, eval, rD, same⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
