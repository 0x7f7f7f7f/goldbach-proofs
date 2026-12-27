import Conjectures.YesMetaSetTheory.JensenSteelComparisonExcludesOldRoot.CoverComparisonShorter
import Conjectures.YesMetaSetTheory.JensenSteelCoveringWeaselFirstStepFactor.SupportFactor
import YesMetaZFC.SetTheory.Collapse.EmbeddingFixed

/-! # 弱覆盖定理中由实际参数确定的短扩张子因子

从第一个活动后继的原超幂中读参数的有限代表。限制保留截至覆盖基数的
坐标和该代表的全部坐标，再由原超幂的良基性得到传递坍塌。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 保留覆盖段与参数支撑的实际限制、良基施加及同一个原后继中的因子。 -/
noncomputable def Js_cover_weasel_factor_d (ω κ L X c Y d F μ z : M.Domain) : Prop :=
  ∃ n a D f θ B H G b N S j σ v,
    M.mem n ω ∧ Fn0_d n L a ∧ Ep_space_d κ n D ∧ M.mem f X ∧ Fn0_d D X f ∧
    M.SuccessorOf θ μ ∧ (∀ x, M.mem x B ↔ M.mem x L ∧ (M.mem x θ ∨ ∃ i, Rd_entry_d i x a)) ∧
    Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω B H ∧ M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) G F H ∧ (¬ M.mem μ L → B = L ∧ G = F) ∧
    It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω κ B G c b j ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) b N S ∧ M.TransitiveSet N ∧
    Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b d N Y σ ∧ (∀ x, M.mem x θ → Rd_entry_d x x σ) ∧
    M.mem v N ∧ Rd_entry_d v z σ ∧
    ∀ A, M.MemberSubset A μ → (∃ B, Rd_entry_d B A σ) → M.mem A N

theoremₛ js_cover_weasel_parameter_factor_l {ω κ K L X R F c d Y S j μ z : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R)
    (family : Em_source_d ω κ L X F) (coherent : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X F)
    (atoms : Ea_atoms_d ω κ L F) (normal : En_source_d ω κ L X F)
    (oκ : M.IsOrdinal κ) (oL : M.IsOrdinal L) (oμ : M.IsOrdinal μ)
    (graph : M.IsSetRelation (kp_pair_l (ZF.modelsKP Z)) F) (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (ultra : It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω κ L F c d j) (μY : M.mem μ Y) (zY : M.mem z Y) :
    Js_cover_weasel_factor_d Z ω κ L X c Y d F μ z := by
  have tY := ultra.transitive_l Z my.1
  obtain_dep ⟨X', R', Y', S', J, O, U, A, p, T, V, q, e, C, W, _, collapse,
    mx', my', full, limit, model, wc, bij, hc, _, _, _, _⟩ := ultra
  obtain ⟨sameX, sameR⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) mx'.1 mx.1
  obtain ⟨sameY, sameS⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) my'.1 my.1
  subst X' R' Y' S'
  obtain_dep ⟨E, hE, Ez⟩ := bij.2 z zY
  obtain_dep ⟨n, a, D, f, hn, haJ, ha, space, hfX, hf, repr⟩ := ep_repr_surjective_l Z family full limit hE
  obtain_dep ⟨θ, oθ, succ⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) oμ
  obtainₛ B, read := ⟪x ∈ L | x ∈ θ ∨ ∃ i, Rd_entry_d(i, x, a)⟫
  have below : M.MemberSubset B L := fun x hx => ((read x).mp hx).1
  have haB : Fn0_d n B a :=
    ha.retarget_l fun i x ix => (read x).mpr ⟨(ha.bound_l ix).2, Or.inr ⟨i, ix⟩⟩
  have fullSupport (nout : ¬ M.mem μ L) : B = L := by
    have Lμ : M.MemberSubset L μ := by
      rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) oL oμ with eq | lt | gt
      · exact fun x hx => eq ▸ hx
      · exact oμ.transitive L lt
      · exact (nout gt).elim
    exact Z.1.eq_of_same_members B L fun x =>
      ⟨below x, fun hx => (read x).mpr ⟨hx, Or.inl ((succ x).mpr (Or.inl (Lμ x hx)))⟩⟩
  obtain_dep ⟨H, G, J₀, O₀, U₀, A₀, p₀, T₀, V₀, q₀, e₀, C₀, W₀, g,
    supports, restricted, family₀, small, limit₀, model₀, elem₀, hg, reps⟩ :=
    ep_support_factor_l Z source family coherent below full limit model
  have wf := wf_of_collapse_l Z (fn0_of_function_l (ZF.modelsKP Z) bij.1.1) wc
  have wf₀ : Wf_rel_d C₀ W₀ := wf_of_map_l Z wf (fn0_of_function_l (ZF.modelsKP Z) hg.1.1)
    (fun E E' r s rel Er E's => (hg.relation_l (kp_pair_l (ZF.modelsKP Z)) Z source.omega model₀ model Er E's).mp rel)
  obtain_dep ⟨_, c₀, i₀, N, collapse₀, inv₀, b, S₀, j₀, sourceModel, hi₀, constants₀, tN,
    wc₀, bij₀, targetModel, hc₀, _, inverse, hinv₀, hj₀, comp₀, _⟩ :=
    ep_collapse_l Z source family₀ small limit₀ model₀ elem₀ wf₀
  have sameCode := kpair_unique_l M Z.1 sourceModel.1.1 mx.1.1
  subst c₀
  have shortUltra : It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω κ B G c b j₀ :=
    ⟨X, R, N, S₀, J₀, O₀, U₀, A₀, p₀, T₀, V₀, q₀, e₀, C₀, W₀, i₀, collapse₀,
      mx, targetModel, small, limit₀, model₀, wc₀, bij₀, hc₀, hi₀, constants₀, hj₀,
      hj₀.1.1.1.1, fun x y => (comp₀ x y).trans
        ⟨And.right, fun ⟨E, xE, Ey⟩ => ⟨hi₀.1.1.input_mem_of_pairMember xE, E, xE, Ey⟩⟩⟩
  obtain_dep ⟨k, hk, kk⟩ := smap_comp_l (kp_pair_l (ZF.modelsKP Z)) Z hg hc
  obtain_dep ⟨σ, hσ, σspec⟩ := smap_comp_l (kp_pair_l (ZF.modelsKP Z)) Z hinv₀ hk
  have lift {E E' y} (EE' : Rd_entry_d E E' g) (Ey : Rd_entry_d E' y collapse) :
      ∃ v, M.mem v N ∧ Rd_entry_d v y σ := by
    have hE := hg.1.1.input_mem_of_pairMember EE'
    obtain_dep ⟨v, hv, Ev⟩ := bij₀.1.1.2.2 E hE
    exact ⟨v, hv, (σspec v y).mpr ⟨hv, E, (inverse E v).mpr Ev, (kk E y).mpr ⟨hE, E', EE', Ey⟩⟩⟩
  have preimage {m s D' g' E' : M.Domain} (hm : M.mem m ω) (sJ : M.mem s J)
      (hs : Fn0_d m B s) (sp : Ep_space_d κ m D') (hgX : M.mem g' X) (fn : Fn0_d D' X g')
      (old : Ep_repr_d q s g' E') : ∃ E, Rd_entry_d E E' g := by
    obtain_dep ⟨_, _, _, inj⟩ := (full.indices s).mp sJ
    have sJ₀ := (small.indices s).mpr ⟨m, hm, hs, inj⟩
    obtain_dep ⟨E, _, new⟩ := ep_repr_exists_l Z family₀ small limit₀ sJ₀ hs sp hgX fn
    exact ⟨E, (reps s g' E E' new).mpr old⟩
  have originalSeeds := (ep_seed_collapse_l Z source oκ.transitive oL.transitive family coherent atoms normal
    full limit wc (fn0_of_function_l (ZF.modelsKP Z) bij.1.1)).2
  have cover x (hx : M.mem x θ) : ∃ v, Rd_entry_d v x σ := by
    have xOr : M.mem x μ ∨ x = μ := ((succ x).mp hx).imp id (Z.1.eq_of_same_members x μ)
    by_cases μL : M.mem μ L
    · have xL := xOr.elim (oL.transitive μ μL x) (fun eq => eq.symm ▸ μL)
      have xB := (read x).mpr ⟨xL, Or.inl hx⟩
      obtain_dep ⟨E, hE, seed⟩ := ep_seed_exists_l Z source family₀ small limit₀ xB
      obtain_dep ⟨E', _, EE'⟩ := hg.1.1.2.2 E hE
      obtain_dep ⟨m, s, i, D', f', hs, ix, sp, coord, val⟩ := seed
      have original : Ep_seed_d κ L q x E' :=
        ⟨m, s, i, D', f', hs.mono_target_l below, ix, sp, coord, (reps s f' E E' val).mp EE'⟩
      obtain_dep ⟨v, _, vx⟩ := lift EE' (originalSeeds x E' original)
      exact ⟨v, vx⟩
    · have xY := xOr.elim (tY μ μY x) (fun eq => eq.symm ▸ μY)
      obtain_dep ⟨E', hE', E'x⟩ := bij.2 x xY
      obtain_dep ⟨_, _, _, _, hm, sJ, hs, sp, hf'X, hfn, val⟩ := ep_repr_surjective_l Z family full limit hE'
      obtain_dep ⟨E, EE'⟩ := preimage hm sJ ((fullSupport μL).symm ▸ hs) sp hf'X hfn val
      obtain_dep ⟨v, _, vx⟩ := lift EE' E'x
      exact ⟨v, vx⟩
  have fixed := (mem_embedding_fixed_l Z tN hσ.1
    (fun _ _ _ _ hx hy => Smap_d.member_l (kp_pair_l (ZF.modelsKP Z)) Z source.omega targetModel my hσ hx hy) oθ.transitive cover).2
  have subsets A (subA : M.MemberSubset A μ) (inRange : ∃ B, Rd_entry_d B A σ) : M.mem A N := by
    obtain_dep ⟨B, BA⟩ := inRange
    have hB := hσ.1.1.input_mem_of_pairMember BA
    have eq : B = A := Z.1.eq_of_same_members B A fun x => by
      constructor
      · intro hx
        obtain_dep ⟨u, _, xu⟩ := hσ.1.1.2.2 x (tN B hB x hx)
        have uA := (Smap_d.member_l (kp_pair_l (ZF.modelsKP Z)) Z source.omega targetModel my hσ xu BA).mp hx
        have uu := fixed u ((succ u).mpr (Or.inl (subA u uA)))
        exact (hσ.1.2 x u u xu uu).symm ▸ uA
      · intro hx
        have xx := fixed x ((succ x).mpr (Or.inl (subA x hx)))
        exact (Smap_d.member_l (kp_pair_l (ZF.modelsKP Z)) Z source.omega targetModel my hσ xx BA).mpr hx
    exact eq ▸ hB
  obtain_dep ⟨E₀, E₀E⟩ := preimage hn haJ haB space hfX hf repr
  obtain_dep ⟨v, hv, vz⟩ := lift E₀E Ez
  refine ⟨n, a, D, f, θ, B, H, G, b, N, S₀, j₀, σ, v,
    hn, ha, space, hfX, hf, succ, read, supports, restricted, ?_, shortUltra, targetModel, tN, hσ, fixed, hv, vz, subsets⟩
  intro μL
  have eq := fullSupport μL
  exact ⟨eq, js_cover_full_support_restriction_eq_l Z graph family (eq ▸ supports) restricted⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
