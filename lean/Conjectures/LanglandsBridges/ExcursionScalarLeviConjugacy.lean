import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.Group
import Mathlib.Tactic.Abel

theorem Conjectures.LanglandsBridges.ExcursionScalarLeviConjugacy : (by
  classical
  exact
    ∀ (K G Γ : Type) [Field K] [IsAlgClosed K] [CharZero K]
      [Group G] [Group Γ] (M P : Subgroup G) (σ : Γ →* G)
      (n : ℕ) (γ : Fin n → Γ), M ≤ P →
      let X := Fin n → G
      let x : X := σ ∘ γ
      let act := fun (g : G) (y : X) (i : Fin n) => g * y i * g⁻¹
      let orbit := Set.range (fun g : G => act g x)
      let flags := {y : X | ∃ g : G, ∀ i, act g y i ∈ P}
      let inv := fun f : X → K => ∀ g y, f (act g y) = f y
      ∀ A : Subalgebra K (X → K),
        let closed := fun U : Set X =>
          ∀ y : X, y ∉ U → ∃ f ∈ A, f y ≠ 0 ∧ ∀ z ∈ U, f z = 0
        let stable := fun L : Submodule K (X → K) =>
          ∀ f ∈ L, ∀ g : G, f ∘ act g ∈ L
        stable A.toSubmodule → closed flags →
        (∀ L : Submodule K (X → K), L ≤ A.toSubmodule → stable L →
          ∃ N : Submodule K (X → K), stable N ∧ L ⊔ N = A.toSubmodule ∧ Disjoint L N) →
        (∀ J : Ideal A, J ≠ ⊤ → ∃ y : X, ∀ f ∈ J, (f : X → K) y = 0) →
        (∀ y : X, (∀ i, y i ∈ P) →
          ∃ (z : X) (u : K → G), (∀ i, z i ∈ M) ∧
            ∀ f ∈ A, ∃ p : Polynomial K, p.eval 0 = f z ∧
              ∀ t : K, t ≠ 0 → p.eval t = f (act (u t) y)) →
        ∀ (V : Type) [AddCommGroup V] [Module K V] [Nontrivial V]
          (S : ((Fin n → ↥M) → K) → Module.End K V)
          (T : (X → K) → Module.End K V),
          S 0 = 0 →
          (∀ f ∈ A, inv f → T f = S (fun y => f (fun i => (y i).val))) →
          (∀ f ∈ A, inv f →
            T f = f x • (1 : Module.End K V) ∨
            ∃ (d : ℕ) (B : Matrix (Fin d) (Fin d) K)
              (W : X → Matrix (Fin d) (Fin d) K),
              (∀ y, f y = (B * W y).trace) ∧
              ∀ v, T f v = ∑ i, ∑ j, B i j • (W x j i • v)) →
          (∀ f ∈ A, inv f → T f = f x • (1 : Module.End K V)) ∧
          (Subgroup.closure (Set.range γ) = ⊤ → closed orbit →
            ∃ g : G, ∀ h : Γ, g * σ h * g⁻¹ ∈ M)) := by
  classical
  intro K G Γ _ _ _ _ _ M P σ n γ hMP X x act orbit flags inv A closed stable hAstable hflags_cl hred hnull hcurve V _ _ _ S T hS0 hTS hTdisj
  have hTscalar : ∀ f ∈ A, inv f → T f = f x • (1 : Module.End K V) := by
    intro f hf hinv
    rcases hTdisj f hf hinv with h1 | ⟨d, B, W, hftr, hTsum⟩
    · exact h1
    · ext v
      rw [hTsum v]
      change (∑ i : Fin d, ∑ j : Fin d, B i j • (W x j i • v)) = f x • v
      rw [hftr x, Matrix.trace]
      simp only [Matrix.diag_apply, Matrix.mul_apply, smul_smul]
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_smul]
  refine ⟨hTscalar, ?_⟩
  intro hgen horb_cl
  have hact_mul : ∀ (g1 g2 : G) (y : X), act g1 (act g2 y) = act (g1 * g2) y := by
    intro g1 g2 y
    funext i
    dsimp only [act]
    group
  have hact_one : ∀ y : X, act 1 y = y := by
    intro y
    funext i
    dsimp only [act]
    group
  have hflags_inv : ∀ (g : G) (y : X), y ∈ flags → act g y ∈ flags := by
    rintro g y ⟨g1, hg1⟩
    refine ⟨g1 * g⁻¹, ?_⟩
    intro i
    have h1 : act (g1 * g⁻¹) (act g y) i = act g1 y i := by
      rw [hact_mul, inv_mul_cancel_right]
    rw [h1]
    exact hg1 i
  have horb_inv : ∀ (g : G) (y : X), y ∈ orbit → act g y ∈ orbit := by
    rintro g y ⟨g1, rfl⟩
    exact ⟨g * g1, (hact_mul g g1 x).symm⟩
  have hx_in_orb : x ∈ orbit := ⟨1, hact_one x⟩
  have hM_in_flags : ∀ y : X, (∀ i, y i ∈ M) → y ∈ flags := by
    intro y hy
    refine ⟨1, fun i => ?_⟩
    rw [hact_one]
    exact hMP (hy i)
  have horb_flags : (orbit ∩ flags).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    let evF : A →+* (flags → K) :=
      { toFun := fun f z => (f : X → K) z.1
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    let evO : A →+* (orbit → K) :=
      { toFun := fun f z => (f : X → K) z.1
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    let Jf : Ideal A := RingHom.ker evF
    let Jo : Ideal A := RingHom.ker evO
    have hsup_top : Jf ⊔ Jo = ⊤ := by
      by_contra hne
      obtain ⟨y, hy⟩ := hnull (Jf ⊔ Jo) hne
      have hyf : y ∈ flags := by
        by_contra hnf
        obtain ⟨f, hfA, hfy, hfz⟩ := hflags_cl y hnf
        have hmemJ : (⟨f, hfA⟩ : A) ∈ Jf := by
          rw [RingHom.mem_ker]; funext z; exact hfz z.1 z.2
        have hmem : (⟨f, hfA⟩ : A) ∈ Jf ⊔ Jo := Ideal.mem_sup_left hmemJ
        exact hfy (hy ⟨f, hfA⟩ hmem)
      have hyo : y ∈ orbit := by
        by_contra hno
        obtain ⟨f, hfA, hfy, hfz⟩ := horb_cl y hno
        have hmemJ : (⟨f, hfA⟩ : A) ∈ Jo := by
          rw [RingHom.mem_ker]; funext z; exact hfz z.1 z.2
        have hmem : (⟨f, hfA⟩ : A) ∈ Jf ⊔ Jo := Ideal.mem_sup_right hmemJ
        exact hfy (hy ⟨f, hfA⟩ hmem)
      have : y ∈ orbit ∩ flags := ⟨hyo, hyf⟩
      rw [hemp] at this
      exact this
    let resF : (X → K) →ₗ[K] (flags → K) :=
      { toFun := fun f z => f z.1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let resO : (X → K) →ₗ[K] (orbit → K) :=
      { toFun := fun f z => f z.1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let Lf : Submodule K (X → K) := A.toSubmodule ⊓ LinearMap.ker resF
    let Lo : Submodule K (X → K) := A.toSubmodule ⊓ LinearMap.ker resO
    have hLf_le : Lf ≤ A.toSubmodule := inf_le_left
    have hLo_le : Lo ≤ A.toSubmodule := inf_le_left
    have hLf_st : stable Lf := fun f ⟨hfA, hfz⟩ g =>
      ⟨hAstable f hfA g, by
        rw [SetLike.mem_coe, LinearMap.mem_ker]; funext z
        exact congrFun (LinearMap.mem_ker.mp hfz) ⟨act g z.1, hflags_inv g z.1 z.2⟩⟩
    have hLo_st : stable Lo := fun f ⟨hfA, hfz⟩ g =>
      ⟨hAstable f hfA g, by
        rw [SetLike.mem_coe, LinearMap.mem_ker]; funext z
        exact congrFun (LinearMap.mem_ker.mp hfz) ⟨act g z.1, horb_inv g z.1 z.2⟩⟩
    have hLfo_st : stable (Lf ⊓ Lo) := fun f ⟨h1, h2⟩ g => ⟨hLf_st f h1 g, hLo_st f h2 g⟩
    obtain ⟨N0, hN0_st, hN0_sup, hN0_disj⟩ := hred (Lf ⊓ Lo) (inf_le_left.trans hLf_le) hLfo_st
    let N1 : Submodule K (X → K) := N0 ⊓ Lo
    have hN1_st : stable N1 := fun f ⟨h1, h2⟩ g => ⟨hN0_st f h1 g, hLo_st f h2 g⟩
    have hN1_disj : Disjoint Lf N1 := by
      rw [disjoint_iff, eq_bot_iff]
      intro f ⟨hfLf, hfN0, hfLo⟩
      have hmem : f ∈ (Lf ⊓ Lo) ⊓ N0 := ⟨⟨hfLf, hfLo⟩, hfN0⟩
      rw [hN0_disj.eq_bot] at hmem
      exact hmem
    have h1_mem_sup : (1 : A) ∈ Jf ⊔ Jo := by rw [hsup_top]; trivial
    rw [Submodule.mem_sup] at h1_mem_sup
    obtain ⟨f1, hf1, f2, hf2, hf12⟩ := h1_mem_sup
    have hf2_in_A : (f2 : X → K) ∈ A.toSubmodule := f2.2
    rw [← hN0_sup, Submodule.mem_sup] at hf2_in_A
    obtain ⟨d, hd, n1, hn1, hdn1⟩ := hf2_in_A
    have hf1_Lf : (f1 : X → K) ∈ Lf := ⟨f1.2, by
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      funext z
      exact congrFun (RingHom.mem_ker.mp hf1) z⟩
    have hf2_Lo : (f2 : X → K) ∈ Lo := ⟨f2.2, by
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      funext z
      exact congrFun (RingHom.mem_ker.mp hf2) z⟩
    have hn1_Lo : n1 ∈ Lo := by
      have hsub : (f2 : X → K) - d = n1 := (eq_sub_of_add_eq' hdn1).symm
      rw [← hsub]
      exact Lo.sub_mem hf2_Lo hd.2
    let u : X → K := (f1 : X → K) + d
    have hu_Lf : u ∈ Lf := by
      dsimp only [u]
      rw [← sub_neg_eq_add]
      exact Lf.sub_mem hf1_Lf (Lf.neg_mem hd.1)
    have hn1_N1 : n1 ∈ N1 := ⟨hn1, hn1_Lo⟩
    have h1_eq : (1 : X → K) = u + n1 := by
      have hval := congrArg Subtype.val hf12
      change (f1 : X → K) + (f2 : X → K) = 1 at hval
      rw [← hval, ← hdn1]
      dsimp only [u]
      abel
    have hu_inv : inv u := by
      intro g
      have h1g : (1 : X → K) ∘ act g = (1 : X → K) := rfl
      have hdiff : (u ∘ act g - u) + (n1 ∘ act g - n1) = 0 := by
        have hcomp : (u + n1) ∘ act g = u + n1 := by rw [← h1_eq, h1g]
        have heq : u ∘ act g + n1 ∘ act g = u + n1 := hcomp
        calc (u ∘ act g - u) + (n1 ∘ act g - n1)
            = (u ∘ act g + n1 ∘ act g) - (u + n1) := by abel
          _ = 0 := by rw [heq, sub_self]
      have hsub_eq : u ∘ act g - u = -(n1 ∘ act g - n1) := eq_neg_of_add_eq_zero_left hdiff
      have hmem_Lf : u ∘ act g - u ∈ Lf := Lf.sub_mem (hLf_st u hu_Lf g) hu_Lf
      have hmem_N1 : u ∘ act g - u ∈ N1 := by
        rw [hsub_eq]
        exact N1.neg_mem (N1.sub_mem (hN1_st n1 hn1_N1 g) hn1_N1)
      have hzero : u ∘ act g - u = 0 := by
        have hm : u ∘ act g - u ∈ Lf ⊓ N1 := ⟨hmem_Lf, hmem_N1⟩
        rw [hN1_disj.eq_bot] at hm
        exact hm
      intro y
      exact sub_eq_zero.mp (congrFun hzero y)
    have hu_M : (fun y : Fin n → ↥M => u (fun i => (y i).val)) = 0 := by
      funext y
      exact congrFun (LinearMap.mem_ker.mp hu_Lf.2) ⟨fun i => (y i).val, hM_in_flags _ fun i => (y i).2⟩
    have hTu0 : T u = 0 := by
      rw [hTS u hu_Lf.1 hu_inv, hu_M, hS0]
    have hux0 : u x = 0 := by
      rw [hTscalar u hu_Lf.1 hu_inv] at hTu0
      obtain ⟨v0, v1, hne⟩ := exists_pair_ne V
      have hv_ne : v0 - v1 ≠ 0 := sub_ne_zero.mpr hne
      have hv0 : u x • (v0 - v1) = 0 := by
        have := LinearMap.congr_fun hTu0 (v0 - v1)
        simpa using this
      exact (smul_eq_zero.mp hv0).resolve_right hv_ne
    have hn1x0 : n1 x = 0 := congrFun (LinearMap.mem_ker.mp hn1_N1.2.2) ⟨x, hx_in_orb⟩
    have h10 : (1 : K) = 0 := by
      have := congrFun h1_eq x
      change (1 : K) = u x + n1 x at this
      rw [hux0, hn1x0, add_zero] at this
      exact this
    exact one_ne_zero h10
  obtain ⟨y0, ⟨g0, rfl⟩, ⟨g1, hg1⟩⟩ := horb_flags
  let yP : X := act (g1 * g0) x
  have hyP_mem : ∀ i, yP i ∈ P := by
    intro i
    dsimp only [yP]
    rw [← hact_mul]
    exact hg1 i
  obtain ⟨z, ucurve, hzM, hpoly⟩ := hcurve yP hyP_mem
  have hz_orb : z ∈ orbit := by
    by_contra hnz
    obtain ⟨f, hfA, hfz, hforb⟩ := horb_cl z hnz
    obtain ⟨p, hp0, hpt⟩ := hpoly f hfA
    have hp_zero : p = 0 := by
      by_contra hpne
      have hroots_fin : (p.roots.toFinset : Set K).Finite := p.roots.toFinset.finite_toSet
      have hsub : {t : K | t ≠ 0} ⊆ (p.roots.toFinset : Set K) := by
        intro t ht
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hpne, Polynomial.IsRoot.def]
        rw [hpt t ht]
        apply hforb
        refine ⟨ucurve t * (g1 * g0), ?_⟩
        dsimp only [yP]
        rw [hact_mul]
      have hinf_nz : ({t : K | t ≠ 0}).Infinite := by
        have hset : (Set.univ \ {(0 : K)}) = {t : K | t ≠ 0} := by ext t; simp
        rw [← hset]
        exact Set.infinite_univ.diff (Set.finite_singleton (0 : K))
      exact hinf_nz (hroots_fin.subset hsub)
    rw [hp_zero, Polynomial.eval_zero] at hp0
    exact hfz hp0.symm
  obtain ⟨g, hg⟩ := hz_orb
  refine ⟨g, ?_⟩
  let Hsub : Subgroup Γ :=
    { carrier := {h : Γ | g * σ h * g⁻¹ ∈ M}
      mul_mem' := fun {a b} ha hb => by
        change g * σ (a * b) * g⁻¹ ∈ M
        rw [map_mul]
        have h1 : g * (σ a * σ b) * g⁻¹ = (g * σ a * g⁻¹) * (g * σ b * g⁻¹) := by group
        rw [h1]
        exact M.mul_mem ha hb
      one_mem' := by
        change g * σ 1 * g⁻¹ ∈ M
        rw [map_one]
        have h1 : g * (1 : G) * g⁻¹ = 1 := by group
        rw [h1]
        exact M.one_mem
      inv_mem' := fun {a} ha => by
        change g * σ a⁻¹ * g⁻¹ ∈ M
        rw [map_inv]
        have h1 : g * (σ a)⁻¹ * g⁻¹ = (g * σ a * g⁻¹)⁻¹ := by group
        rw [h1]
        exact M.inv_mem ha }
  have hle : Subgroup.closure (Set.range γ) ≤ Hsub := by
    rw [Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    change g * σ (γ i) * g⁻¹ ∈ M
    have hgi : g * σ (γ i) * g⁻¹ = z i := congrFun hg i
    rw [hgi]
    exact hzM i
  rw [hgen] at hle
  intro h
  exact hle (Subgroup.mem_top h)
