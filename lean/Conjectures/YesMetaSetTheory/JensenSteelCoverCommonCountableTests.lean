import Conjectures.YesMetaSetTheory.JensenSteelCoverCountableCompatibleRootMaps.CoverCountableRootMaps
import Conjectures.YesMetaSetTheory.JensenSteelCoverCommonCountableTests.CoverCountableTestRecords
import Conjectures.YesMetaSetTheory.JensenSteelCoverCommonCountableTests.CoverCountableTestsTable
import Conjectures.YesMetaSetTheory.JensenSteelCoverCommonCountableTests.CoverCountableTestRootReadback

theorem Conjectures.YesMetaSetTheory.JensenSteelCoverCommonCountableTests :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF)
    (CM : M.Models YesMetaZFC.SetTheory.ZFC),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let e := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  let fn := YesMetaZFC.SetTheory.InnerModel.Fn0_d (M := M)
  let cp := YesMetaZFC.SetTheory.InnerModel.Cp0_d (M := M)
  let tuple {n : Nat} (v : Fin (n + 1) → M.Domain) (p : M.Domain) :=
    @YesMetaZFC.SetTheory.InnerModel.Rt_tuple_d M n v p
  let space := YesMetaZFC.SetTheory.LargeCardinal.Ep_space_d (M := M)
  let root := YesMetaZFC.SetTheory.InnerModel.NoWoodin.Jcr_value_d (M := M)
  let eval := YesMetaZFC.SetTheory.LargeCardinal.Ec_eval_d (M := M)
  let m := M.mem
  let atom (ω L π : M.Domain) (v : Fin 26 → M.Domain) :=
    m (v 0) ω ∧ m (v 1) ω ∧ m (v 2) ω ∧
    fn (v 0) L (v 3) ∧ fn (v 1) L (v 4) ∧ fn (v 2) L (v 5) ∧
    e (v 6) (v 7) π ∧ e (v 8) (v 9) π ∧ e (v 10) (v 11) π ∧
    e (v 12) (v 13) π ∧ e (v 14) (v 15) π ∧ e (v 16) (v 17) π ∧
    fn (v 6) (v 18) (v 12) ∧ fn (v 8) (v 20) (v 14) ∧ fn (v 10) (v 22) (v 16) ∧
    e (v 18) (v 19) π ∧ e (v 20) (v 21) π ∧ e (v 22) (v 23) π ∧ e (v 24) (v 25) π
  let value (K n i q D h s x : M.Domain) := ∃ r, m r D ∧ cp i n K q s r ∧ e r x h
  let test (K n i j k p q r D E F h g f A B C U s : M.Domain) :=
    ∃ a, m a A ∧ ∃ G, m G B ∧ ∃ x, m x C ∧ ∃ W, m W U ∧
      value K n i p D h s a ∧ value K n j q E g s G ∧ value K n k r F f s x ∧ e a W G ∧ m x W
  let upperTest (K' : M.Domain) (v : Fin 26 → M.Domain) (w : Fin 8 → M.Domain) :=
    test K' (w 0) (v 0) (v 1) (v 2) (w 2) (w 3) (w 4)
      (v 7) (v 9) (v 11) (v 13) (v 15) (v 17) (v 19) (v 21) (v 23) (v 25) (w 1)
  let record (ω L K K' π : M.Domain) (v : Fin 26 → M.Domain) (w : Fin 8 → M.Domain) :=
    m (w 0) ω ∧ fn (w 0) L (w 1) ∧
    fn (v 0) (w 0) (w 2) ∧ cp (v 0) (w 0) L (w 2) (w 1) (v 3) ∧
    fn (v 1) (w 0) (w 3) ∧ cp (v 1) (w 0) L (w 3) (w 1) (v 4) ∧
    fn (v 2) (w 0) (w 4) ∧ cp (v 2) (w 0) L (w 4) (w 1) (v 5) ∧
    space K (w 0) (w 5) ∧ e (w 6) (w 7) π ∧ m (w 1) (w 7) ∧
    (∀ s, m s (w 6) → m s (w 5)) ∧
    ∀ s, m s (w 5) → (m s (w 6) ↔
      (test K (w 0) (v 0) (v 1) (v 2) (w 2) (w 3) (w 4)
        (v 6) (v 8) (v 10) (v 12) (v 14) (v 16) (v 18) (v 20) (v 22) (v 24) s ↔ upperTest K' v w))
  ∀ {ω N V V₀ δ P P' π L K K' Atoms Slots Rows S C U A₀ B₀ G E₀ E₁ X₀ X₁ Y₀ Y₁ H : M.Domain}
    (hw : M.IsOmega ω) (tN : M.TransitiveSet N) (tV : M.TransitiveSet V)
    (emb : YesMetaZFC.SetTheory.Internal.Spred_emb_d I ω N P V P' π)
    (rud : YesMetaZFC.SetTheory.InnerModel.Rd_closed_d N)
    (closed : YesMetaZFC.SetTheory.LargeCardinal.Ec_closed_d ω N)
    (rank : YesMetaZFC.SetTheory.V_d I δ V₀) (limit : M.IsLimitOrdinal δ) (power : M.IsPowerSetOf V V₀)
    (ωL : M.MemberSubset ω L) (low : M.MemberSubset L V₀) (upper : M.MemberSubset L K')
    (fixedω : e ω ω π) (fixed : ∀ i, m i ω → e i i π) (imageK : e K K' π)
    (spaces : ∀ n, m n ω → ∃ D, m D N ∧ space K n D)
    (atoms : ∀ p, m p Atoms → ∃ v : Fin 26 → M.Domain, tuple v p ∧ atom ω L π v)
    (sub : M.MemberSubset Slots ω) (rows : fn Slots Atoms Rows)
    (supports : YesMetaZFC.SetTheory.Fseq_space_d I ω L S) (baseA : fn ω S A₀) (baseB : fn ω C B₀)
    (baseHits : ∀ i a T, e i a A₀ → e i T B₀ → ∃ T', e T T' π ∧ m a T')
    (fG : fn ω U G) (index₀ : fn X₀ ω E₀) (index₁ : fn X₁ ω E₁)
    (outside₀ : ∀ x i, e x i E₀ → ¬ m i Slots) (outside₁ : ∀ x i, e x i E₁ → ¬ m i Slots)
    (types₀ : ∀ x i T h, e x i E₀ → e i T B₀ → e i h G → ∃ D, fn D Y₀ h ∧ M.MemberSubset T D)
    (types₁ : ∀ x i T h, e x i E₁ → e i T B₀ → e i h G → ∃ D, fn D Y₁ h ∧ M.MemberSubset T D)
    (overlap₀ : M.MemberSubset H X₀) (overlap₁ : M.MemberSubset H X₁)
    (sameRows : ∀ x, m x H → ∀ i k a b h g,
      e x i E₀ → e x k E₁ → e i a A₀ → e k b A₀ → e i h G → e k g G → a = b ∧ h = g),
    ∃ A B Pool Saved f g j₀ j₁, fn Slots Pool Saved ∧ fn ω S A ∧ fn ω N B ∧
      (∀ i a, ¬ m i Slots → (e i a A ↔ e i a A₀)) ∧
      (∀ i T, ¬ m i Slots → (e i T B ↔ e i T B₀)) ∧
      (∀ i a T, e i a A → e i T B → ∃ T', e T T' π ∧ m a T') ∧
      (∀ i p W, e i p Rows → e i W Saved → ∀ v : Fin 26 → M.Domain,
        tuple v p → ∃ w : Fin 8 → M.Domain,
          tuple w W ∧ record ω L K K' π v w ∧ e i (w 1) A ∧ e i (w 6) B) ∧
      M.IsSetInjectionFromTo I f ω L ∧ m g N ∧ fn ω K g ∧
      (∀ i k x y s t, e i x f → e k y f → e i s g → e k t g → m x y → m s t) ∧
      (∀ i a T, e i a A → e i T B → ∃ r, m r T ∧ eval ω K L f g a r) ∧
      fn X₀ Y₀ j₀ ∧ fn X₁ Y₁ j₁ ∧
      (∀ x y, e x y j₀ ↔ m x X₀ ∧ root ω K L f g E₀ A B G x y) ∧
      (∀ x y, e x y j₁ ↔ m x X₁ ∧ root ω K L f g E₁ A B G x y) ∧
      (∀ x, m x H → ∀ y, e x y j₀ ↔ e x y j₁) ∧
      ∀ i p W, e i p Rows → e i W Saved → ∀ v : Fin 26 → M.Domain, tuple v p →
        ∀ x₀ x₁ x₂ i₀ i₁ i₂ a F x, e x₀ i₀ E₀ → e x₁ i₁ E₀ → e x₂ i₂ E₁ →
          e i₀ (v 3) A₀ → e i₁ (v 4) A₀ → e i₂ (v 5) A₀ →
          e i₀ (v 12) G → e i₁ (v 14) G → e i₂ (v 16) G →
          e x₀ a j₀ → e x₁ F j₀ → e x₂ x j₁ → m x₂ H → fn (v 18) (v 24) F →
          ∃ w : Fin 8 → M.Domain, ∃ T, tuple w W ∧ e x₂ x j₀ ∧ e a T F ∧ (m x T ↔ upperTest K' v w) := by
  intro M Z CM
  dsimp only
  intro ω N V V₀ δ P P' π L K K' Atoms Slots Rows S C U A₀ B₀ G E₀ E₁ X₀ X₁ Y₀ Y₁ H
  intro hw tN tV emb rud closed rank limit power ωL low upper fixedω fixed imageK spaces
    atoms sub rows supports baseA baseB baseHits fG index₀ index₁ outside₀ outside₁ types₀ types₁
    overlap₀ overlap₁ sameRows
  have shaped : ∀ p, M.mem p Atoms → ∃ v : Fin 26 → M.Domain,
      YesMetaZFC.SetTheory.InnerModel.Rt_tuple_d v p ∧
      YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_countable_measure_atom_d ω L π v := by
    intro p hp
    obtain ⟨v, pack, h⟩ := atoms p hp
    obtain ⟨l₀, l₁, l₂, a₀, a₁, a₂, d₀, d₁, d₂, f₀, f₁, f₂, s₀, s₁, s₂, b₀, b₁, b₂, b₃⟩ := h
    exact ⟨v, pack, ⟨l₀, l₁, l₂, a₀, a₁, a₂, d₀, d₁, d₂, f₀, f₁, f₂, s₀, s₁, s₂, b₀, b₁, b₂, b₃⟩⟩
  obtain ⟨A, B, Pool, Saved, f, g, j₀, j₁, table, ff, gN, fg, order, realizes, fj₀, fj₁,
    read₀, read₁, agree, tests⟩ :=
    YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_cover_countable_test_roots_l Z CM
      hw tN tV emb rud closed rank limit power ωL low upper fixedω fixed imageK spaces shaped
      sub rows supports baseA baseB baseHits fG index₀ index₁ outside₀ outside₁ types₀ types₁ overlap₀ overlap₁ sameRows
  exact ⟨A, B, Pool, Saved, f, g, j₀, j₁, table.records, table.supports, table.tests,
    table.base_support, table.base_test, table.hits, table.row, ff, gN, fg, order, realizes,
    fj₀, fj₁, read₀, read₁, agree, tests⟩
