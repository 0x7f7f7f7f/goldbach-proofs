import Conjectures.YesMetaSetTheory.JensenSteelCoverCountableCoordinatePullback.CoverCountableCoordinates
import YesMetaZFC.SetTheory.CumulativeOmega

/-! # §5.22 的两根代表求值

两根为共同低段选定同一支撑和同一代表函数。共同坐标回拉给出同一
有限列的求值，代表函数的单值性使两张实际根图在低段逐点相合。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)


set_predicate_rule jcr_entry := rd_entry0_sat_l

/-- 一点的原代表在本轮共同坐标上的实际求值。 -/
set_predicate Jcr_value_d / jcr_value_m (ω D L f g E A B G x y) in M :=
  ⟪∃ i ∈ ω, ∃ a T h r,
    jcr_entry(x, i, E) ∧ jcr_entry(i, a, A) ∧ jcr_entry(i, T, B) ∧
    jcr_entry(i, h, G) ∧ r ∈ T ∧ Ec_eval_d(ω, D, L, f, g, a, r) ∧ jcr_entry(r, y, h)⟫

private theoremₛ jcr_graph_l {ω D L f g X Y P C U E A B G : M.Domain}
    (ff : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f ω L) (fg : Fn0_d ω D g)
    (indices : Fn0_d X ω E) (aF : Fn0_d ω P A) (bF : Fn0_d ω C B) (gF : Fn0_d ω U G)
    (types : ∀ x i T h, Rd_entry_d x i E → Rd_entry_d i T B → Rd_entry_d i h G →
      ∃ Dom, Fn0_d Dom Y h ∧ M.MemberSubset T Dom)
    (realizes : ∀ i a T, Rd_entry_d i a A → Rd_entry_d i T B →
      ∃ r, M.mem r T ∧ Ec_eval_d ω D L f g a r) :
    ∃ j, Fn0_d X Y j ∧ ∀ x y, Rd_entry_d x y j ↔ M.mem x X ∧ Jcr_value_d ω D L f g E A B G x y := by
  obtainₛ j, fn, read := ⟪x ∈ X ↦ y ∈ Y | Jcr_value_d(ω, D, L, f, g, E, A, B, G, x, y)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro x hx
    obtain_dep ⟨i, hi, xi⟩ := indices.2.1 x hx
    obtain_dep ⟨a, _, ia⟩ := aF.2.1 i hi
    obtain_dep ⟨T, _, iT⟩ := bF.2.1 i hi
    obtain_dep ⟨h, _, ih⟩ := gF.2.1 i hi
    obtain_dep ⟨r, hr, eval⟩ := realizes i a T ia iT
    obtain_dep ⟨Dom, fh, sub⟩ := types x i T h xi iT ih
    obtain_dep ⟨y, _, ry⟩ := fh.2.1 r (sub r hr)
    exact ⟨y, i, hi, a, T, h, r, xi, ia, iT, ih, hr, eval, ry⟩
  case unique =>
    intro x _ y z hy hz
    obtain_dep ⟨i, _, a, T, h, r, xi, ia, iT, ih, _, er, ry⟩ := hy
    obtain_dep ⟨k, _, b, _, e, s, xk, kb, _, ke, _, es, sz⟩ := hz
    have ei := (fn0_function_l (ZF.modelsKP Z) indices).1.2 x k i xk xi
    subst k
    have ea := (fn0_function_l (ZF.modelsKP Z) aF).1.2 i b a kb ia
    subst b
    have eh := (fn0_function_l (ZF.modelsKP Z) gF).1.2 i e h ke ih
    subst e
    have eq := ec_eval_unique_l Z.1 ff.2 fg er es
    subst s
    obtain_dep ⟨_, fh, _⟩ := types x i T h xi iT ih
    exact (fn0_function_l (ZF.modelsKP Z) fh).1.2 r y z ry sz
  case bound =>
    intro x y _ prop
    obtain_dep ⟨i, _, _, T, h, r, xi, _, iT, ih, _, _, ry⟩ := prop
    obtain_dep ⟨_, fh, _⟩ := types x i T h xi iT ih
    exact (fh.bound_l ry).2
  exact ⟨j, fn0_of_function_l (ZF.modelsKP Z) fn, read⟩

/-- 在同一个原嵌入上构造两张实际根图，以一个秩后继包含共同上侧坐标列。 -/
theoremₛ js_cover_countable_root_maps_l
    {ω N V V₀ δ P P' π D D' L S C U A B G E₀ E₁ X₀ X₁ Y₀ Y₁ H : M.Domain}
    (hw : M.IsOmega ω) (tN : M.TransitiveSet N) (tV : M.TransitiveSet V)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω N P V P' π) (rud : Rd_closed_d N) (closed : Ec_closed_d ω N)
    (fixedω : Rd_entry_d ω ω π) (fixed : ∀ i, M.mem i ω → Rd_entry_d i i π)
    (imageD : Rd_entry_d D D' π) (ωL : M.MemberSubset ω L) (upper : M.MemberSubset L D')
    (rank : V_d (kp_pair_l (ZF.modelsKP Z)) δ V₀) (limit : M.IsLimitOrdinal δ) (power : M.IsPowerSetOf V V₀)
    (low : M.MemberSubset L V₀)
    (supports : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω L S)
    (aF : Fn0_d ω S A) (bF : Fn0_d ω C B) (gF : Fn0_d ω U G)
    (hits : ∀ i a T, Rd_entry_d i a A → Rd_entry_d i T B →
      ∃ T', Rd_entry_d T T' π ∧ M.mem a T')
    (index₀ : Fn0_d X₀ ω E₀) (index₁ : Fn0_d X₁ ω E₁)
    (types₀ : ∀ x i T h, Rd_entry_d x i E₀ → Rd_entry_d i T B → Rd_entry_d i h G →
      ∃ Dom, Fn0_d Dom Y₀ h ∧ M.MemberSubset T Dom)
    (types₁ : ∀ x i T h, Rd_entry_d x i E₁ → Rd_entry_d i T B → Rd_entry_d i h G →
      ∃ Dom, Fn0_d Dom Y₁ h ∧ M.MemberSubset T Dom)
    (overlap₀ : M.MemberSubset H X₀) (overlap₁ : M.MemberSubset H X₁)
    (sameRows : ∀ x, M.mem x H → ∀ i k a b h e,
      Rd_entry_d x i E₀ → Rd_entry_d x k E₁ →
      Rd_entry_d i a A → Rd_entry_d k b A → Rd_entry_d i h G → Rd_entry_d k e G → a = b ∧ h = e) :
    ∃ f g j₀ j₁, M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f ω L ∧ M.mem g N ∧ Fn0_d ω D g ∧
      (∀ i j x y s t, Rd_entry_d i x f → Rd_entry_d j y f →
        Rd_entry_d i s g → Rd_entry_d j t g → M.mem x y → M.mem s t) ∧
      (∀ i a T, Rd_entry_d i a A → Rd_entry_d i T B →
        ∃ r, M.mem r T ∧ Ec_eval_d ω D L f g a r) ∧
      Fn0_d X₀ Y₀ j₀ ∧ Fn0_d X₁ Y₁ j₁ ∧
      (∀ x y, Rd_entry_d x y j₀ ↔ M.mem x X₀ ∧ Jcr_value_d ω D L f g E₀ A B G x y) ∧
      (∀ x y, Rd_entry_d x y j₁ ↔ M.mem x X₁ ∧ Jcr_value_d ω D L f g E₁ A B G x y) ∧
      ∀ x, M.mem x H → ∀ y, Rd_entry_d x y j₀ ↔ Rd_entry_d x y j₁ := by
  have capture f (ff : Fn0_d ω L f) : M.mem f V := (power f).mpr fun p hp => by
    obtain_dep ⟨i, hi, x, hx, ix⟩ := ff.1 p hp
    exact ZF.v_kpair_mem_l Z limit rank (low i (ωL i hi)) (low x hx) ix
  obtain_dep ⟨f, g, ff, gN, fg, _, order, tests⟩ :=
    js_cover_countable_coordinates_l Z hw tN tV emb rud closed fixedω fixed imageD ωL upper
      capture supports aF bF hits
  obtain_dep ⟨j₀, fj₀, jRead₀⟩ := jcr_graph_l Z ff fg index₀ aF bF gF types₀ tests
  obtain_dep ⟨j₁, fj₁, jRead₁⟩ := jcr_graph_l Z ff fg index₁ aF bF gF types₁ tests
  have agree x (hx : M.mem x H) y z (xy : Rd_entry_d x y j₀) (xz : Rd_entry_d x z j₁) : y = z := by
    obtain_dep ⟨_, i, _, a, T, h, r, xi, ia, iT, ih, _, eval₀, ry⟩ := (jRead₀ x y).mp xy
    obtain_dep ⟨_, k, _, b, _, e, s, xk, kb, _, ke, _, eval₁, sz⟩ := (jRead₁ x z).mp xz
    obtain ⟨ea, eh⟩ := sameRows x hx i k a b h e xi xk ia kb ih ke
    subst b e
    have eq := ec_eval_unique_l Z.1 ff.2 fg eval₀ eval₁
    subst s
    obtain_dep ⟨_, fh, _⟩ := types₀ x i T h xi iT ih
    exact (fn0_function_l (ZF.modelsKP Z) fh).1.2 r y z ry sz
  refine ⟨f, g, j₀, j₁, ff, gN, fg, order, tests, fj₀, fj₁, jRead₀, jRead₁, ?_⟩
  intro x hx y
  constructor
  · intro xy
    obtain_dep ⟨z, _, xz⟩ := fj₁.2.1 x (overlap₁ x hx)
    exact (agree x hx y z xy xz).symm ▸ xz
  · intro xy
    obtain_dep ⟨z, _, xz⟩ := fj₀.2.1 x (overlap₀ x hx)
    exact agree x hx z y xz xy ▸ xz

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
