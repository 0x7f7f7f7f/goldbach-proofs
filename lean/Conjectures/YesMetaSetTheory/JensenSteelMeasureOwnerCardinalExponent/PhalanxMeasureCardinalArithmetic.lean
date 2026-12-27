import Conjectures.YesMetaSetTheory.JensenSteelMeasureOwnerCardinalExponent.PhalanxMeasurePowerCode
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxExchangeBound.PhalanxExchangeCardinal
import YesMetaZFC.SetTheory.Card.Arithmetic.Basic

/-! # 回返测度拥有者的内部指数

《Measures in Mice》推论 2.10 要求原拥有者中的 `ν = ν^κ` 及指数的后继基数。
从同一相对幂集的编号构造真实函数空间和双射。给定同一拥有者的任一较大
基数，取指数的实际后继基数，并保留它与给定基数的次序。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 原相对幂集的编号给出原拥有者的整个 `κ → ν` 函数空间及其编号。 -/
theoremₛ js_measure_power_function_space_l {ω κ K X R ν P e : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (ord : M.IsOrdinal κ)
    (hν : M.mem ν X) (hP : M.mem P X) (he : M.mem e X)
    (power : Source_d X κ P) (enumerates : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) e ν P) :
    ∃ F j, M.mem F X ∧ M.mem j X ∧ (∀ f, M.mem f F ↔ M.mem f X ∧ Fn0_d κ ν f) ∧
      M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) j ν F := by
  obtain_dep ⟨T, q, hT, hq, product, bq⟩ := js_measure_square_numbering_l Z source ord
  obtain_dep ⟨g, D, hg, fg, decode⟩ :=
    js_measure_decode_graph_l Z source hν hP hT hq he power enumerates
  obtain_dep ⟨c, model⟩ := source.code
  obtain_dep ⟨F, hF, range⟩ := sc_range_source_l Z source.omega source.transitive model source.theory hg
  have qp := bq.1.1
  have fe := enumerates.1.1
  have space f : M.mem f F ↔ M.mem f X ∧ Fn0_d κ ν f := by
    constructor
    · intro hf
      obtain_dep ⟨C, edge⟩ := (range f).mp hf
      exact ⟨(decode C f edge).1, (decode C f edge).2.1⟩
    · rintro ⟨hf, ff⟩
      obtain_dep ⟨C, hC, bits⟩ := js_measure_encode_graph_l Z source hν hP hT hq he hf power
        product bq.1 fe ff
      obtain_dep ⟨w, _, cw⟩ := fg.2.1 C hC
      have dec := decode C w cw
      have eq : w = f := by
        apply dec.2.1.ext_l Z.1 ff
        intro x hx
        obtain_dep ⟨a, ha, xa⟩ := ff.2.1 x hx
        obtain_dep ⟨S, hS, ae⟩ := fe.2.2 a ha
        have row : Js_measure_square_row_d κ T q C x S := by
          refine ⟨((power S).mp hS).2, fun y hy => ?_⟩
          constructor
          · intro hyS
            obtain_dep ⟨p, tag⟩ := ((kp_pair_l (ZF.modelsKP Z))).total x y
            have hp := (product p).mpr ⟨x, hx, y, hy, tag⟩
            obtain_dep ⟨i, hi, pi⟩ := qp.2.2 p hp
            exact ⟨p, hp, i, hi, tag, pi, (bits x y a S p i hp tag pi xa ae).mpr hyS⟩
          · rintro ⟨p, hp, i, _, tag, pi, hi⟩
            exact (bits x y a S p i hp tag pi xa ae).mp hi
        exact ⟨a, (dec.2.2 x a).mpr ⟨hx, ha, S, hS, ae, row⟩, xa⟩
      exact (range f).mpr ⟨C, eq ▸ cw⟩
  have inj C C' f (cf : Rd_entry_d C f g) (cf' : Rd_entry_d C' f g) : C = C' := by
    have smallC := ((power C).mp (fg.bound_l cf).1).2
    have smallC' := ((power C').mp (fg.bound_l cf').1).2
    have first := decode C f cf
    have second := decode C' f cf'
    have bit i (hi : M.mem i κ) : M.mem i C ↔ M.mem i C' := by
      obtain_dep ⟨p, hp, pi⟩ := bq.2 i hi
      obtain_dep ⟨x, hx, y, hy, tag⟩ := (product p).mp hp
      obtain_dep ⟨a, _, xa⟩ := first.2.1.2.1 x hx
      obtain_dep ⟨_, _, S, _, ae, row⟩ := (first.2.2 x a).mp xa
      obtain_dep ⟨_, _, S', _, ae', row'⟩ := (second.2.2 x a).mp xa
      have eq := fe.1.2 a S' S ae' ae
      subst S'
      exact (js_measure_square_row_at_l Z qp hp tag pi hy row).trans
        (js_measure_square_row_at_l Z qp hp tag pi hy row').symm
    exact Z.1.eq_of_same_members C C' fun i =>
      ⟨fun hi => (bit i (smallC i hi)).mp hi, fun hi => (bit i (smallC' i hi)).mpr hi⟩
  have fgF := fg.retarget_l (fun C f cf => (range f).mpr ⟨C, cf⟩)
  have decodeBij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) g P F :=
    ⟨⟨fn0_function_l (ZF.modelsKP Z) fgF, inj⟩, fun f hf => by
      obtain_dep ⟨C, cf⟩ := (range f).mp hf
      exact ⟨C, (fg.bound_l cf).1, cf⟩⟩
  have fe₀ := fn0_of_function_l (ZF.modelsKP Z) fe
  obtain_dep ⟨j, owned, broad⟩ := sc_compose_l Z source.omega source.transitive model source.theory
    hν hP he hg fe₀ (fgF.mono_target_l (source.transitive F hF))
  have composition := broad.retarget_l fgF
  refine ⟨F, j, hF, owned.1, space, ⟨fn0_function_l (ZF.modelsKP Z) composition.1, ?_⟩, ?_⟩
  · intro a b f af bf
    obtain_dep ⟨C, ac, cf⟩ := (composition.entry_l fe₀ fgF).mp af
    obtain_dep ⟨C', bc, c'f⟩ := (composition.entry_l fe₀ fgF).mp bf
    exact enumerates.1.2 a b C ac ((decodeBij.1.2 C' C f c'f cf) ▸ bc)
  · intro f hf
    obtain_dep ⟨C, hC, cf⟩ := decodeBij.2 f hf
    obtain_dep ⟨a, ha, ac⟩ := enumerates.2 C hC
    exact ⟨a, ha, (composition.entry_l fe₀ fgF).mpr ⟨C, ac, cf⟩⟩

/-- 有界构造得到原拥有者的基数指数 `ν^κ = ν`。 -/
theoremₛ js_measure_internal_cardinal_exponent_l {ω κ K X R ν P e : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R)
    (hν : M.mem ν X) (hP : M.mem P X) (he : M.mem e X)
    (power : Source_d X κ P) (enumerates : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) e ν P) :
    let ne : Nonempty {x // M.mem x X} := ⟨⟨κ, source.cardinal_mem⟩⟩
    let N := rt_model_l X ne
    let J := rt_pair_l source.transitive ne Z.1 (source.algebra_l (ZF.modelsKP Z)).pair
    let a : N.Domain := ⟨κ, source.cardinal_mem⟩
    let b : N.Domain := ⟨ν, hν⟩
    N.IsCardinal J a → N.IsCardinal J b → N.IsCardinalExponentiation J b b a := by
  let ne : Nonempty {x // M.mem x X} := ⟨⟨κ, source.cardinal_mem⟩⟩
  let N := rt_model_l X ne
  have pairs := (source.algebra_l (ZF.modelsKP Z)).pair
  let J := rt_pair_l source.transitive ne Z.1 pairs
  let a : N.Domain := ⟨κ, source.cardinal_mem⟩
  let b : N.Domain := ⟨ν, hν⟩
  change N.IsCardinal J a → N.IsCardinal J b → N.IsCardinalExponentiation J b b a
  intro cardκ cardν
  have ord := (rt_ordinal_iff_l source.transitive ne (ZF.modelsKP Z) a).mp cardκ.1
  obtain_dep ⟨F, j, hF, hj, space, bij⟩ :=
    js_measure_power_function_space_l Z source ord hν hP he power enumerates
  obtain_dep ⟨c, model⟩ := source.code
  let D : N.Domain := ⟨F, hF⟩
  have readBij (t A B : N.Domain) : N.IsSetBijectionFromTo J t A B ↔
      M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) t.val A.val B.val :=
    rt_bijection_l source.transitive ne Z.1 (KP.exists_pair (ZF.modelsKP Z)) pairs t A B
  have identity (A : N.Domain) : N.Equinumerous J A A := by
    obtain_dep ⟨t, ht, ft, diag⟩ := sc_identity_l Z source.omega source.transitive model
      source.theory A.property
    refine ⟨⟨t, ht⟩, (readBij ⟨t, ht⟩ A A).mpr ?_⟩
    exact ⟨⟨fn0_function_l (ZF.modelsKP Z) ft, fun x y z xz yz =>
      ((diag x z).mp xz).2.trans ((diag y z).mp yz).2.symm⟩,
      fun x hx => ⟨x, hx, (diag x x).mpr ⟨hx, rfl⟩⟩⟩
  have internalSpace : N.IsFunctionSpace J D a b := by
    intro f
    have readFn : N.IsSetFunctionFromTo J f a b ↔ Fn0_d κ ν f.val :=
      (rt_function_from_l source.transitive ne Z.1 (KP.exists_pair (ZF.modelsKP Z)) pairs f a b).trans
        ⟨fn0_of_function_l (ZF.modelsKP Z), fn0_function_l (ZF.modelsKP Z)⟩
    exact ((space f.val).trans (and_iff_right f.property)).trans readFn.symm
  exact ⟨b, a, D, ⟨cardν, identity b⟩, ⟨cardκ, identity a⟩, internalSpace,
    ⟨cardν, ⟨⟨j, hj⟩, (readBij ⟨j, hj⟩ b D).mpr bij⟩⟩⟩

/-- 任一原内部基数严格高于 `ν` 时，在其下取得 `(ν^κ)^+`。 -/
theoremₛ js_measure_exponent_successor_bound_l {ω κ K X R ν P e : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R)
    (hν : M.mem ν X) (hP : M.mem P X) (he : M.mem e X)
    (power : Source_d X κ P) (enumerates : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) e ν P) :
    let ne : Nonempty {x // M.mem x X} := ⟨⟨κ, source.cardinal_mem⟩⟩
    let N := rt_model_l X ne
    let J := rt_pair_l source.transitive ne Z.1 (source.algebra_l (ZF.modelsKP Z)).pair
    let a : N.Domain := ⟨κ, source.cardinal_mem⟩
    let b : N.Domain := ⟨ν, hν⟩
    N.IsCardinal J a → N.IsCardinalSuccessor J b a →
      ∀ cut : N.Domain, N.IsCardinal J cut → N.mem b cut →
        ∃ δ : N.Domain, N.IsCardinalExponentiation J b b a ∧
          N.IsCardinalSuccessor J δ b ∧ (δ = cut ∨ N.mem δ cut) := by
  let ne : Nonempty {x // M.mem x X} := ⟨⟨κ, source.cardinal_mem⟩⟩
  let N := rt_model_l X ne
  have pairs := (source.algebra_l (ZF.modelsKP Z)).pair
  let J := rt_pair_l source.transitive ne Z.1 pairs
  let a : N.Domain := ⟨κ, source.cardinal_mem⟩
  let b : N.Domain := ⟨ν, hν⟩
  change N.IsCardinal J a → N.IsCardinalSuccessor J b a →
    ∀ cut : N.Domain, N.IsCardinal J cut → N.mem b cut →
      ∃ δ : N.Domain, N.IsCardinalExponentiation J b b a ∧
        N.IsCardinalSuccessor J δ b ∧ (δ = cut ∨ N.mem δ cut)
  intro cardκ next cut cardCut νcut
  have exponent := js_measure_internal_cardinal_exponent_l Z source hν hP he power enumerates cardκ next.1
  have ordν := (rt_ordinal_iff_l source.transitive ne (ZF.modelsKP Z) b).mp next.1.1
  have ordCut := (rt_ordinal_iff_l source.transitive ne (ZF.modelsKP Z) cut).mp cardCut.1
  obtain_dep ⟨c, model⟩ := source.code
  have ωbelow : M.MemberSubset ω ν := fun x hx =>
    ordν.transitive κ next.2.1 x (source.below x hx)
  obtain_dep ⟨_, largerSource⟩ := source.rebase_l hν ωbelow
    (sc_ordinal_small_l Z source.omega source.transitive model source.theory hν ordν)
  have large t f (small : t = ν ∨ M.mem t ν) (hf : M.mem f X)
      (bij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) f t cut.val) : False := by
    have tCut : M.mem t cut.val := small.elim (fun eq => eq.symm ▸ νcut) (ordCut.transitive ν νcut t)
    let t' : N.Domain := ⟨t, source.transitive cut.val cut.property t tCut⟩
    let f' : N.Domain := ⟨f, hf⟩
    exact cardCut.2 t' tCut ⟨f',
      (rt_bijection_l source.transitive ne Z.1 (KP.exists_pair (ZF.modelsKP Z)) pairs f' t' cut).mpr bij⟩
  obtain_dep ⟨δ, successor, bound⟩ :=
    js_phalanx_internal_successor_bound_l Z largerSource cut.property ordCut νcut large
  obtain_dep ⟨trans, p, hν', hδ, actual⟩ := successor
  let d : N.Domain := ⟨δ, hδ⟩
  have succ : N.IsCardinalSuccessor J d b := actual
  exact ⟨d, exponent, succ, bound.imp (fun eq => Subtype.ext eq) id⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
