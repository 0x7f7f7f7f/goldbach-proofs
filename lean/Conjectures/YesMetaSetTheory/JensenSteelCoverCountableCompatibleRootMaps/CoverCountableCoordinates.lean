import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.JointFiber
import YesMetaZFC.SetTheory.LargeCardinal.Extender.IndexedClosure

/-! # §5.22 的共同坐标回拉

同一个反射嵌入处理两根的测试。将所有上侧坐标放入一条单射列，
用内部数字重排描述各行支撑，再把整张测度测试表与坐标顺序一起回拉。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)


set_predicate_rule jcc_entry := rd_entry0_sat_l
set_predicate_rule jcc_comp := cp0_sat_l

private set_predicate Jcc_factor_d / jcc_factor_m (ω L S A f i q) in M :=
  ⟪∃ a ∈ S, ∃ n ∈ ω, jcc_entry(i, a, A) ∧ Fn0_d(n, ω, q) ∧
    jcc_comp(n, ω, L, q, f, a)⟫

private set_predicate Jcc_realization_d / jcc_realization_m (ω D O Q U B R g) in M :=
  ⟪Fn0_d(ω, D, g) ∧
    (∀ i ∈ ω, ∀ j ∈ ω, jcc_entry(i, j, O) →
      ∃ x ∈ D, ∃ y ∈ D, jcc_entry(i, x, g) ∧ jcc_entry(j, y, g) ∧ x ∈ y) ∧
    (∀ i ∈ ω, ∀ q ∈ U, ∀ T ∈ R, (jcc_entry(i, q, Q) ∧ jcc_entry(i, T, B)) →
      ∃ n ∈ ω, ∃ r ∈ T, Fn0_d(n, ω, q) ∧ jcc_comp(n, ω, D, q, g, r))⟫

private theoremₛ jcc_realization_delta_l {d} (ω D O Q U B R g : Term d) :
    (jcc_realization_m ω D O Q U B R g).IsDelta0 := by
  apply Formula.IsDelta0.conj (fn0_delta_l ..)
  apply Formula.IsDelta0.conj
  · exact .forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..)
      (.existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..)
        (.conj (rd_entry0_delta_l ..) (.mem _ _)))))))
  · exact .forallMem _ (.forallMem _ (.forallMem _
      (.imp (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))
        (.existsMem _ (.existsMem _ (.conj (fn0_delta_l ..) (cp0_delta_l ..)))))))

/-- 可数闭性收回非空可数子集的实际满射枚举，空子集由 ω 提供。 -/
private theoremₛ jcc_countable_member_l {ω N C : M.Domain}
    (hw : M.IsOmega ω) (tN : M.TransitiveSet N) (wN : M.mem ω N)
    (rud : Rd_closed_d N) (closed : Ec_closed_d ω N)
    (count : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) C ω) (sub : M.MemberSubset C N) : M.mem C N := by
  classical
  by_cases inhabited : ∃ c, M.mem c C
  · obtain_dep ⟨c, hc⟩ := inhabited
    obtain_dep ⟨_, he⟩ := count
    obtain_dep ⟨F, fF, back⟩ := ZF.injection_retract_l (kp_pair_l (ZF.modelsKP Z)) Z he (fun _ hx => hx) hc
    have fN := closed F ((fn0_of_function_l (ZF.modelsKP Z) fF).mono_target_l sub)
    obtain_dep ⟨R, rN, range⟩ := rud.exists_l (ZF.modelsKP Z) .range fN fN fN
    have eq : R = C := Z.1.eq_of_same_members R C fun x => ⟨
      fun hx => ((range x).mp hx).elim fun i ix => fF.output_mem_of_pairMember ix,
      fun hx => by
        obtain_dep ⟨i, _, xi⟩ := he.1.2.2 x hx
        exact (range x).mpr ⟨i, back x i xi⟩⟩
    exact eq ▸ rN
  · obtain_dep ⟨o, ho, ow⟩ := hw.1.1
    have eq : C = o := Z.1.eq_of_same_members C o fun x => ⟨
      fun hx => (inhabited ⟨x, hx⟩).elim, fun hx => (ho x hx).elim⟩
    exact eq.symm ▸ tN ω wN o ow

/-- 同一个反射图将所有已由其派生测度判为正的测试一次拉回。
    每个原支撑从同一张坐标赋值取值，赋值还保持原坐标上的隶属顺序。 -/
theoremₛ js_cover_countable_coordinates_l {ω N V P P' π D D' L S C A B : M.Domain}
    (hw : M.IsOmega ω) (tN : M.TransitiveSet N) (tV : M.TransitiveSet V)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω N P V P' π) (rud : Rd_closed_d N) (closed : Ec_closed_d ω N)
    (fixedω : Rd_entry_d ω ω π) (fixed : ∀ i, M.mem i ω → Rd_entry_d i i π)
    (imageD : Rd_entry_d D D' π) (ωL : M.MemberSubset ω L) (upper : M.MemberSubset L D')
    (capture : ∀ f, Fn0_d ω L f → M.mem f V)
    (supports : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω L S) (aF : Fn0_d ω S A) (bF : Fn0_d ω C B)
    (hits : ∀ i a T, Rd_entry_d i a A → Rd_entry_d i T B →
      ∃ T', Rd_entry_d T T' π ∧ M.mem a T') :
    ∃ f g, M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f ω L ∧ M.mem g N ∧ Fn0_d ω D g ∧
      (∀ i a j x, Rd_entry_d i a A → Rd_entry_d j x a → ∃ n, Rd_entry_d n x f) ∧
      (∀ i j x y s t, Rd_entry_d i x f → Rd_entry_d j y f →
        Rd_entry_d i s g → Rd_entry_d j t g → M.mem x y → M.mem s t) ∧
      ∀ i a T, Rd_entry_d i a A → Rd_entry_d i T B →
        ∃ r, M.mem r T ∧ Ec_eval_d ω D L f g a r := by
  classical
  have map : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) π N V := by
    obtain_dep ⟨_, _, _, _, _, _, h⟩ := emb
    exact h.1.1
  have wN := map.input_mem_of_pairMember fixedω
  obtain_dep ⟨X, count, coords⟩ := ec_coordinates_l Z hw supports aF
  have xL : M.MemberSubset X L := fun x hx => by
    obtain_dep ⟨i, a, j, ia, jx⟩ := (coords x).mp hx
    obtain_dep ⟨_, _, af⟩ := (supports a).mp (aF.bound_l ia).2
    exact af.output_mem_of_pairMember jx
  obtain_dep ⟨f, ff, cover⟩ := ec_cover_l Z hw ωL xL count
  have fL := fn0_of_function_l (ZF.modelsKP Z) ff.1
  have covered i a j x (ia : Rd_entry_d i a A) (jx : Rd_entry_d j x a) :=
    cover x ((coords x).mpr ⟨i, a, j, ia, jx⟩)
  obtainₛ W, square := ⟪ω × ω⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtainₛ e, identity := ⟪idₛ(ω)⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtain_dep ⟨_, small⟩ := ZF.countable_product_l (kp_pair_l (ZF.modelsKP Z)) Z hw ⟨e, identity.1⟩ ⟨e, identity.1⟩ square
  have wSub : M.MemberSubset W N := fun p hp => by
    obtain_dep ⟨i, hi, j, hj, ij⟩ := (square p).mp hp
    have iN := tN ω wN i hi
    have jN := tN ω wN j hj
    exact rud .opair i j i iN jN iN p (rd_opair_value_l Z.1 ij)
  have takeSub {Y} (sub : M.MemberSubset Y W) : M.mem Y N := by
    obtainₛ k, inc := ⟪Y ↪ W⟫ using (kp_pair_l (ZF.modelsKP Z)) via sub
    exact jcc_countable_member_l Z hw tN wN rud closed
      (ZF.exists_compositionInjection Z (kp_pair_l (ZF.modelsKP Z)) inc small) (fun p hp => wSub p (sub p hp))
  have naturalGraph {n q} (hn : M.mem n ω) (fq : Fn0_d n ω q) : M.mem q N :=
    takeSub fun p hp => by
      obtain_dep ⟨i, hi, k, hk, ik⟩ := fq.1 p hp
      exact (square p).mpr ⟨i, hw.transitive (ZF.modelsKP Z) n hn i hi, k, hk, ik⟩
  have fixGraph {n q} (hn : M.mem n ω) (fq : Fn0_d n ω q) : Rd_entry_d q q π := by
    obtain_dep ⟨q', _, imageQ⟩ := map.2.2 q (naturalGraph hn fq)
    have fq' := (spred_function_l (kp_pair_l (ZF.modelsKP Z)) Z hw emb tN tV (fixed n hn) fixedω imageQ).mp fq
    have eq : q = q' := fq.ext_l Z.1 fq' fun i hi => by
      obtain_dep ⟨k, hk, ik⟩ := fq.2.1 i hi
      have iω := hw.transitive (ZF.modelsKP Z) n hn i hi
      exact ⟨k, ik, (spred_entry_l (kp_pair_l (ZF.modelsKP Z)) Z hw emb tN tV (fixed i iω) (fixed k hk) imageQ).mp ik⟩
    exact eq.symm ▸ imageQ
  obtainₛ O, order := ⟪p ∈ W | ∃ i j x y, kpair_sat_l(p, i, j) ∧
    Rd_entry_d(i, x, f) ∧ Rd_entry_d(j, y, f) ∧ x ∈ y⟫
  have oN := takeSub (fun p hp => ((order p).mp hp).1)
  have readOrder {i j x y} (ix : Rd_entry_d i x f) (jy : Rd_entry_d j y f) :
      Rd_entry_d i j O ↔ M.mem x y := by
    constructor
    · rintro ⟨p, ij, hp⟩
      obtain_dep ⟨_, i', j', x', y', ij', ix', jy', xy⟩ := (order p).mp hp
      obtain ⟨ei, ej⟩ := kpair_injective_l M ij' ij
      subst i' j'
      have ex := ff.1.1.2 i x' x ix' ix
      have ey := ff.1.1.2 j y' y jy' jy
      subst x' y'
      exact xy
    · intro xy
      obtain_dep ⟨p, ij⟩ := (kp_pair_l (ZF.modelsKP Z)).total i j
      have pw := (square p).mpr ⟨i, (fL.bound_l ix).1, j, (fL.bound_l jy).1, ij⟩
      exact ⟨p, ij, (order p).mpr ⟨pw, i, j, x, y, ij, ix, jy, xy⟩⟩
  obtain_dep ⟨Pool, numbers⟩ := ZF.fseq_space_exists_l (kp_pair_l (ZF.modelsKP Z)) Z hw ω
  obtainₛ Q, qFunction, qRead := ⟪i ∈ ω ↦ q ∈ Pool | Jcc_factor_d(ω, L, S, A, f, i, q)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro i hi
    obtain_dep ⟨a, aS, ia⟩ := aF.2.1 i hi
    obtain_dep ⟨n, hn, af⟩ := (supports a).mp aS
    obtain_dep ⟨q, fq, qa⟩ := ec_factor_l Z (fn0_of_function_l (ZF.modelsKP Z) af) ff (fun j x jx => covered i a j x ia jx)
    exact ⟨q, a, aS, n, hn, ia, fq, qa⟩
  case unique =>
    intro i _ q p hq hp
    obtain_dep ⟨a, _, n, _, ia, fq, qa⟩ := hq
    obtain_dep ⟨b, _, m, _, ib, fp, pb⟩ := hp
    have eqA := (fn0_function_l (ZF.modelsKP Z) aF).1.2 i b a ib ia
    subst b
    have eqN := pb.1.domain_eq_l Z.1 qa.1
    subst m
    exact ec_factor_unique_l Z.1 ff.2 fq fp qa pb
  case bound =>
    intro i q _ hq
    obtain_dep ⟨_, _, n, hn, _, fq, _⟩ := hq
    exact (numbers q).mpr ⟨n, hn, fn0_function_l (ZF.modelsKP Z) fq⟩
  have row {i q} (iq : Rd_entry_d i q Q) :
      ∃ a n, M.mem n ω ∧ Rd_entry_d i a A ∧ Fn0_d n ω q ∧ Cp0_d n ω L q f a := by
    obtain_dep ⟨_, a, _, n, hn, ia, fq, qa⟩ := (qRead i q).mp iq
    exact ⟨a, n, hn, ia, fq, qa⟩
  have qN := closed Q ((fn0_of_function_l (ZF.modelsKP Z) qFunction).retarget_l fun i q iq => by
    obtain_dep ⟨_, _, hn, _, fq, _⟩ := row iq
    exact naturalGraph hn fq)
  have bN := closed B (bF.retarget_l fun i T iT => by
    obtain_dep ⟨a, _, ia⟩ := aF.2.1 i (bF.bound_l iT).1
    obtain_dep ⟨T', imageT, _⟩ := hits i a T ia iT
    exact map.input_mem_of_pairMember imageT)
  obtain_dep ⟨U, uN, uRange⟩ := rud.exists_l (ZF.modelsKP Z) .range qN qN qN
  obtain_dep ⟨R, rN, rRange⟩ := rud.exists_l (ZF.modelsKP Z) .range bN bN bN
  obtain_dep ⟨O', _, oImage⟩ := map.2.2 O oN
  obtain_dep ⟨Q', _, qImage⟩ := map.2.2 Q qN
  obtain_dep ⟨U', _, uImage⟩ := map.2.2 U uN
  obtain_dep ⟨B', _, bImage⟩ := map.2.2 B bN
  obtain_dep ⟨R', _, rImage⟩ := map.2.2 R rN
  have qU : Fn0_d ω U Q := (fn0_of_function_l (ZF.modelsKP Z) qFunction).retarget_l
    (fun i q iq => (uRange q).mpr ⟨i, iq⟩)
  have bR : Fn0_d ω R B := bF.retarget_l (fun i T iT => (rRange T).mpr ⟨i, iT⟩)
  have qTarget := fn0_function_l (ZF.modelsKP Z) ((spred_function_l (kp_pair_l (ZF.modelsKP Z)) Z hw emb tN tV fixedω uImage qImage).mp qU)
  have bTarget := fn0_function_l (ZF.modelsKP Z) ((spred_function_l (kp_pair_l (ZF.modelsKP Z)) Z hw emb tN tV fixedω rImage bImage).mp bR)
  have target : Jcc_realization_d ω D' O' Q' U' B' R' f := by
    refine ⟨fL.mono_target_l upper, ?_, ?_⟩
    · intro i hi j hj ij
      obtain_dep ⟨x, hx, ix⟩ := fL.2.1 i hi
      obtain_dep ⟨y, hy, jy⟩ := fL.2.1 j hj
      have sourceIJ := (spred_entry_l (kp_pair_l (ZF.modelsKP Z)) Z hw emb tN tV (fixed i hi) (fixed j hj) oImage).mpr ij
      exact ⟨x, upper x hx, y, upper y hy, ix, jy, (readOrder ix jy).mp sourceIJ⟩
    · rintro i hi q _ T _ ⟨iq, iT⟩
      obtain_dep ⟨q₀, _, iq₀⟩ := qU.2.1 i hi
      obtain_dep ⟨a, n, hn, ia, fq, qa⟩ := row iq₀
      have imageIQ := (spred_entry_l (kp_pair_l (ZF.modelsKP Z)) Z hw emb tN tV (fixed i hi) (fixGraph hn fq) qImage).mp iq₀
      have eqQ := qTarget.1.2 i q q₀ iq imageIQ
      subst q
      obtain_dep ⟨T₀, _, iT₀⟩ := bR.2.1 i hi
      obtain_dep ⟨T₁, imageT, ha⟩ := hits i a T₀ ia iT₀
      have imageIT := (spred_entry_l (kp_pair_l (ZF.modelsKP Z)) Z hw emb tN tV (fixed i hi) imageT bImage).mp iT₀
      have eqT := bTarget.1.2 i T T₁ iT imageIT
      subst T
      exact ⟨n, hn, a, ha, fq, cp0_mono_l upper qa⟩
  let env (D O Q U B R : M.Domain) : Env M 7 :=
    ⟨Fin.cases R (Fin.cases B (Fin.cases U (Fin.cases Q (Fin.cases O
      (Fin.cases D (fun _ => ω)))))), fun _ => ω⟩
  let φ : Formula 1 8 := jcc_realization_m (.bound 7) (.bound 6) (.bound 5) (.bound 4)
    (.bound 3) (.bound 2) (.bound 1) .newest
  have read D O Q U B R g : Formula.satisfies ((env D O Q U B R).push g) φ ↔
      Jcc_realization_d ω D O Q U B R g := jcc_realization_sat_l Z.1 ..
  have φClosed : φ.FreeClosed := by balance [jcc_realization_m_freeClosed, Eq.refl]
  have trans := spred_forall_delta_l (kp_pair_l (ZF.modelsKP Z)) Z hw emb tN tV (.neg φ) φClosed
    (.neg (jcc_realization_delta_l ..)) (env D O Q U B R) (env D' O' Q' U' B' R')
    (Fin.cases rImage (Fin.cases bImage (Fin.cases uImage (Fin.cases qImage
      (Fin.cases oImage (Fin.cases imageD (fun _ => fixedω)))))))
  have pulled : ∃ g, M.mem g N ∧ Jcc_realization_d ω D O Q U B R g := by
    refine Classical.byContradiction fun none => ?_
    have missing g (hg : M.mem g N) : Formula.satisfies ((env D O Q U B R).push g) (.neg φ) :=
      (Formula.satisfies_neg_iff ..).mpr fun yes => none ⟨g, hg, (read D O Q U B R g).mp yes⟩
    have missingF := trans.mp missing f (capture f fL)
    exact (Formula.satisfies_neg_iff ..).mp missingF ((read D' O' Q' U' B' R' f).mpr target)
  obtain_dep ⟨g, gN, fg, orderG, tests⟩ := pulled
  refine ⟨f, g, ff, gN, fg, covered, ?_, ?_⟩
  · intro i j x y s t ix jy is jt xy
    obtain_dep ⟨s', hs', t', ht', is', jt', memST⟩ := orderG i (fL.bound_l ix).1 j (fL.bound_l jy).1
      ((readOrder ix jy).mpr xy)
    have es := fg.2.2 i (fg.bound_l is).1 s' hs' s (fg.bound_l is).2 is' is
    have et := fg.2.2 j (fg.bound_l jt).1 t' ht' t (fg.bound_l jt).2 jt' jt
    subst s' t'
    exact memST
  · intro i a T ia iT
    have hi := (aF.bound_l ia).1
    obtain_dep ⟨q, hqU, iq⟩ := qU.2.1 i hi
    obtain_dep ⟨b, n, hn, ib, fq, qb⟩ := row iq
    have eqA := (fn0_function_l (ZF.modelsKP Z) aF).1.2 i b a ib ia
    subst b
    obtain_dep ⟨m, _, r, hr, fq', qr⟩ := tests i hi q hqU T ((rRange T).mpr ⟨i, iT⟩) ⟨iq, iT⟩
    have eq := fq'.domain_eq_l Z.1 fq
    subst m
    exact ⟨r, hr, n, q, fq, qb, qr⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
