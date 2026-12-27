import Conjectures.Cuts.Refute9e8c2ffb8ea7d326dff20041.Setup

/- Lifting on proper subspaces and obstruction at the marked vector. -/

noncomputable section

open P751 Module Filter
open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.ErXtrClean
open W1 (Scale)
open W2 W2.HX W2.ScaleExt
open scoped Classical

namespace WriteObstruction

namespace ChallengeProof

theorem normalized {M : Type} [AddCommGroup M] [Module ℚ M] {x : M} (hx : x ≠ 0) :
    ∃ a : M →ₗ[ℚ] ℚ, a x = 1 := by
  let j : ℚ →ₗ[ℚ] M := (LinearMap.id : ℚ →ₗ[ℚ] ℚ).smulRight x
  have hj : j.ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.2
    intro r hr
    exact (smul_eq_zero.mp (show r • x = 0 from hr)).resolve_right hx
  obtain ⟨a, ha⟩ := j.exists_leftInverse_of_injective hj
  refine ⟨a, ?_⟩
  have h := LinearMap.congr_fun ha 1
  change a ((1 : ℚ) • x) = 1 at h
  rwa [one_smul] at h

theorem separate {M : Type} [AddCommGroup M] [Module ℚ M]
    (S : Submodule ℚ M) {x : M} (hx : x ∉ S) :
    ∃ a : M →ₗ[ℚ] ℚ, (∀ z ∈ S, a z = 0) ∧ a x = 1 := by
  have hn : S.mkQ x ≠ 0 := mt (Submodule.Quotient.mk_eq_zero S).mp hx
  obtain ⟨a, ha⟩ := normalized hn
  refine ⟨a.comp S.mkQ, ?_, ha⟩
  intro z hz
  have h : S.mkQ z = 0 := (Submodule.Quotient.mk_eq_zero S).mpr hz
  rw [LinearMap.comp_apply, h, map_zero]

/-- The allowed corrections in a single coordinate. -/
def corrections (U F : L) : Submodule ℚ (U →ₗ[ℚ] V) :=
  Submodule.mk
    (AddSubmonoid.mk
      (AddSubsemigroup.mk
        {g | (∀ x, g x ∈ F) ∧ ∀ x : U, x.val ∈ F → g x = 0}
        (by
          intro f g hf hg
          exact ⟨fun x => F.add_mem (hf.1 x) (hg.1 x), fun x hx => by
            rw [LinearMap.add_apply, hf.2 x hx, hg.2 x hx, add_zero]⟩))
      (⟨fun _ => F.zero_mem, fun _ _ => rfl⟩))
    (by
      intro c g hg
      exact ⟨fun x => F.smul_mem c (hg.1 x), fun x hx => by
        rw [LinearMap.smul_apply, hg.2 x hx, smul_zero]⟩)

/-- A functional on maps out of U determines a map back into U. -/
theorem transposeFunctional {U : L} [Module.Finite ℚ U] (a : (U →ₗ[ℚ] V) →ₗ[ℚ] ℚ) :
    ∃ T : E, (∀ y, T y ∈ U) ∧
      ∀ (b : V →ₗ[ℚ] ℚ) (y : V), b (T y) = a ((b.comp U.subtype).smulRight y) := by
  let r : V →ₗ[ℚ] Dual ℚ U →ₗ[ℚ] (U →ₗ[ℚ] V) := LinearMap.smulRightₗ.flip
  let d : V →ₗ[ℚ] Dual ℚ (Dual ℚ U) := r.compr₂ a
  let s := (Module.evalEquiv ℚ U).symm.toLinearMap.comp d
  refine ⟨U.subtype.comp s, fun y => (s y).property, ?_⟩
  intro b y
  have he : Module.evalEquiv ℚ U (s y) = d y :=
    (Module.evalEquiv ℚ U).apply_symm_apply (d y)
  exact LinearMap.congr_fun he (b.comp U.subtype)

theorem preserves {U F : L} {a : (U →ₗ[ℚ] V) →ₗ[ℚ] ℚ} {T : E}
    (pair : ∀ (b : V →ₗ[ℚ] ℚ) (y : V), b (T y) = a ((b.comp U.subtype).smulRight y))
    (vanish : ∀ g ∈ corrections U F, a g = 0) (y : V) (hy : y ∈ F) : T y ∈ F := by
  by_contra hn
  obtain ⟨b, hb, h1⟩ := separate F hn
  have hmem : (b.comp U.subtype).smulRight y ∈ corrections U F := by
    refine ⟨fun x => F.smul_mem (b x.val) hy, ?_⟩
    intro x hx
    change b x.val • y = 0
    rw [hb _ hx, zero_smul]
  exact zero_ne_one ((vanish _ hmem).symm.trans ((pair b y).symm.trans h1))

end ChallengeProof

end WriteObstruction

end

noncomputable section

open P751 Module Filter
open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.ErXtrClean
open W1 (Scale)
open W2 W2.HX W2.ScaleExt
open scoped Classical

namespace WriteObstruction

namespace ChallengeProof

abbrev Index (p : Pattern) := Fin (p.t + 1)

def index (p : Pattern) (i : ℕ) : Index p :=
  ⟨min i p.t, Nat.lt_succ_of_le (min_le_right _ _)⟩

theorem index_val (p : Pattern) (i : Index p) : index p i.val = i := by
  exact Fin.ext (min_eq_left (Nat.le_of_lt_succ i.isLt))

theorem mark_index (p : Pattern) (i : ℕ) : p.mark (index p i).val = p.mark i := by
  by_cases hi : i < p.t
  · rw [show (index p i).val = i from min_eq_left hi.le]
  · simp [index, min_eq_right (le_of_not_gt hi), Pattern.mark, hi]

theorem mark_le (p : Pattern) (i : ℕ) : p.mark i ≤ p.D.val := by
  unfold Pattern.mark
  split
  · exact p.sub i
  · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr p.hv)

theorem rigid_image (p : Pattern) (U : L) (hU : U ≤ p.D.val) (T : E)
    (image : ∀ y, T y ∈ U) (flags : ∀ i : Index p, ∀ y ∈ p.mark i.val, T y ∈ p.mark i.val)
    (hne : T p.v ≠ 0) : p.D.val ≤ U := by
  have hv : T p.v ∈ Submodule.span ℚ ({p.v} : Set V) := by
    have h := flags (Fin.last p.t)
    simp only [Fin.val_last, Pattern.mark, lt_self_iff_false, ite_false] at h
    exact h _ (Submodule.subset_span (Set.mem_singleton _))
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hv
  have cn : c ≠ 0 := by
    intro h
    exact hne (hc.symm.trans (by rw [h, zero_smul]))
  have fix : (c⁻¹ • T) p.v = p.v := by
    rw [LinearMap.smul_apply, ← hc, inv_smul_smul₀ cn]
  have good : ∀ i < p.t, ∀ y ∈ p.F i, (c⁻¹ • T) y ∈ p.F i := by
    intro i hi y hy
    have h := flags ⟨i, Nat.lt_succ_of_lt hi⟩
    simp only [Pattern.mark, hi, ite_true] at h
    exact (p.F i).smul_mem _ (h y hy)
  intro y hy
  obtain ⟨x, _, hx⟩ := p.rigid (c⁻¹ • T) fix
    (fun z _ => hU (U.smul_mem _ (image z))) good y hy
  rw [← hx]
  exact U.smul_mem _ (image x)

/-- Separation would force a flag-preserving map onto D with image in U. -/
theorem decompose (p : Pattern) (α : V →ₗ[ℚ] ℚ) (U : L) (hU : U ≤ p.D.val)
    (small : finrank ℚ U < finrank ℚ p.D.val) :
    ∃ g : Index p → U →ₗ[ℚ] V, (∀ i, g i ∈ corrections U (p.mark i.val)) ∧
      ∀ x : U, ∑ i, g i x = α x.val • p.v := by
  let : Module.Finite ℚ p.D.val := p.D.property
  let : Module.Finite ℚ U :=
    Module.Finite.of_injective (Submodule.inclusion hU) (Submodule.inclusion_injective hU)
  let C := fun i : Index p => corrections U (p.mark i.val)
  let φ := (α.comp U.subtype).smulRight p.v
  have hm : φ ∈ iSup C := by
    by_contra hn
    obtain ⟨a, ha, h1⟩ := separate (iSup C) hn
    obtain ⟨T, image, pair⟩ := transposeFunctional a
    have flags : ∀ i : Index p, ∀ y ∈ p.mark i.val, T y ∈ p.mark i.val :=
      fun i => preserves pair (fun g hg => ha g (le_iSup C i hg))
    have hne : T p.v ≠ 0 := by
      intro hz
      have h : α (T p.v) = 1 := (pair α p.v).trans h1
      rw [hz, map_zero] at h
      exact zero_ne_one h
    exact small.not_ge (Submodule.finrank_mono (rigid_image p U hU T image flags hne))
  obtain ⟨g, hg, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp C φ).mp hm
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hsum
  refine ⟨fun i => g i, hg, ?_⟩
  intro x
  rw [← LinearMap.sum_apply, hsum]
  rfl

end ChallengeProof

end WriteObstruction

end

noncomputable section

open P751 Module Filter
open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.ErXtrClean
open W1 (Scale)
open W2 W2.HX W2.ScaleExt
open scoped Classical

namespace WriteObstruction

namespace ChallengeProof

abbrev Box (p : Pattern) := p.D.val × (Index p → p.D.val)

structure Codec (p : Pattern) where
  encode : Box p →ₗ[ℚ] V
  decode : V →ₗ[ℚ] Box p
  left (w : Box p) : decode (encode w) = w

theorem codec_exists (p : Pattern) : Nonempty (Codec p) := by
  let : Module.Finite ℚ p.D.val := p.D.property
  let b := Module.finBasis ℚ (Box p)
  let j : (Fin (finrank ℚ (Box p)) →₀ ℚ) →ₗ[ℚ] V := Finsupp.lmapDomain ℚ ℚ Fin.val
  have hj : Function.Injective j := Finsupp.mapDomain_injective Fin.val_injective
  let e := j.comp b.repr.toLinearMap
  have he : Function.Injective e := hj.comp b.repr.injective
  obtain ⟨d, hd⟩ := e.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr he)
  exact ⟨⟨e, d, fun w => LinearMap.congr_fun hd w⟩⟩

theorem box_dim (p : Pattern) : finrank ℚ (Box p) = (p.t + 2) * finrank ℚ p.D.val := by
  let : Module.Finite ℚ p.D.val := p.D.property
  rw [Module.finrank_prod, Module.finrank_pi_fintype]
  simp only [Finset.sum_const, Finset.card_univ, Index, Fintype.card_fin, smul_eq_mul]
  ring

namespace Codec

variable {p : Pattern} (c : Codec p) (α : V →ₗ[ℚ] ℚ)

def base : E :=
  p.D.val.subtype.comp ((LinearMap.fst ℚ _ _).comp c.decode)

def coord (i : Index p) : V →ₗ[ℚ] p.D.val :=
  (LinearMap.proj i).comp ((LinearMap.snd ℚ _ _).comp c.decode)

theorem base_encode (w : Box p) : c.base (c.encode w) = w.1.val := by
  change (c.decode (c.encode w)).1.val = _
  rw [c.left]

theorem coord_encode (w : Box p) (i : Index p) : c.coord i (c.encode w) = w.2 i := by
  change (c.decode (c.encode w)).2 i = _
  rw [c.left]

def space : L :=
  Submodule.mk
    (AddSubmonoid.mk
      (AddSubsemigroup.mk
        {z | z ∈ c.encode.range ∧ (∀ i, (c.coord i z).val ∈ p.mark i.val) ∧
          ∑ i, c.coord i z = α (c.base z) • (⟨p.v, p.hv⟩ : p.D.val)}
        (by
          intro x y hx hy
          refine ⟨c.encode.range.add_mem hx.1 hy.1, ?_, ?_⟩
          · intro i
            rw [map_add]
            exact (p.mark i.val).add_mem (hx.2.1 i) (hy.2.1 i)
          · simp only [map_add, Finset.sum_add_distrib, hx.2.2, hy.2.2, add_smul]))
      (by
        refine ⟨c.encode.range.zero_mem, ?_, ?_⟩
        · intro i
          rw [map_zero]
          exact (p.mark i.val).zero_mem
        · simp))
    (by
      intro r x hx
      refine ⟨c.encode.range.smul_mem r hx.1, ?_, ?_⟩
      · intro i
        rw [map_smul]
        exact (p.mark i.val).smul_mem r (hx.2.1 i)
      · simp only [map_smul, ← Finset.smul_sum, hx.2.2, smul_eq_mul, mul_smul])

def flag (i : ℕ) : L :=
  c.space α ⊓ (p.mark i).comap c.base ⊓ (c.coord (index p i)).ker

theorem inside (i : ℕ) : c.flag α i ≤ c.space α :=
  fun _ h => h.1.1

theorem space_bounds : Module.Finite ℚ (c.space α) ∧
    finrank ℚ (c.space α) ≤ (p.t + 2) * finrank ℚ p.D.val := by
  let : Module.Finite ℚ p.D.val := p.D.property
  have h : c.space α ≤ c.encode.range := fun _ hz => hz.1
  have : Module.Finite ℚ c.encode.range := c.encode.finiteDimensional_range
  refine ⟨Module.Finite.of_injective (Submodule.inclusion h) (Submodule.inclusion_injective h), ?_⟩
  exact (Submodule.finrank_mono h).trans (c.encode.finrank_range_le.trans_eq (box_dim p))

end Codec

end ChallengeProof

end WriteObstruction

end

noncomputable section

open P751 Module Filter
open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.ErXtrClean
open W1 (Scale)
open W2 W2.HX W2.ScaleExt
open scoped Classical

namespace WriteObstruction

namespace ChallengeProof
namespace Codec

variable {p : Pattern} (c : Codec p) (α : V →ₗ[ℚ] ℚ)

theorem sections (U : L) (hU : U ≤ p.D.val)
    (small : finrank ℚ U < finrank ℚ p.D.val) :
    ∃ σ : E, ∀ x ∈ U, σ x ∈ c.space α ∧ c.base (σ x) = x ∧
      ∀ i, x ∈ p.mark i → σ x ∈ c.flag α i := by
  obtain ⟨g, hg, hsum⟩ := decompose p α U hU small
  let y (i : Index p) : U →ₗ[ℚ] p.D.val :=
    (g i).codRestrict p.D.val (fun x => mark_le p i.val ((hg i).1 x))
  let w : U →ₗ[ℚ] Box p := (Submodule.inclusion hU).prod (LinearMap.pi y)
  obtain ⟨σ, hσ⟩ := (c.encode.comp w).exists_extend
  refine ⟨σ, ?_⟩
  intro x hx
  let u : U := ⟨x, hx⟩
  have hs : σ x = c.encode (w u) := LinearMap.congr_fun hσ u
  have hb : c.base (σ x) = x := hs ▸ c.base_encode (w u)
  have hy (i : Index p) : (c.coord i (σ x)).val = g i u := by
    rw [hs, c.coord_encode]
    rfl
  have hm : σ x ∈ c.space α := by
    refine ⟨⟨w u, hs.symm⟩, ?_, ?_⟩
    · intro i
      rw [hy]
      exact (hg i).1 u
    · apply Subtype.ext
      change p.D.val.subtype (∑ i, c.coord i (σ x)) = α (c.base (σ x)) • p.v
      rw [map_sum, hb]
      simp only [Submodule.subtype_apply, hy]
      exact hsum u
  refine ⟨hm, hb, ?_⟩
  intro i hi
  refine ⟨⟨hm, Submodule.mem_comap.mpr (hb.symm ▸ hi)⟩, LinearMap.mem_ker.mpr ?_⟩
  apply Subtype.ext
  rw [hy]
  exact (hg _).2 u (by rw [mark_index]; exact hi)

end Codec
end ChallengeProof

end WriteObstruction

end

noncomputable section

open P751 Module Filter
open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.ErXtrClean
open W1 (Scale)
open W2 W2.HX W2.ScaleExt
open scoped Classical

namespace WriteObstruction

namespace ChallengeProof

theorem trace_square_zero {M : Type} [AddCommGroup M] [Module ℚ M] [Module.Finite ℚ M]
    (g : M →ₗ[ℚ] M) (hg : ∀ x, g (g x) = 0) : LinearMap.trace ℚ M g = 0 := by
  have hz : g.rangeRestrict.comp g.range.subtype = 0 := by
    apply LinearMap.ext
    rintro ⟨_, x, rfl⟩
    exact Subtype.ext (hg x)
  calc
    LinearMap.trace ℚ M g =
        LinearMap.trace ℚ g.range (g.rangeRestrict.comp g.range.subtype) :=
      LinearMap.trace_comp_comm' g.rangeRestrict g.range.subtype
    _ = 0 := by rw [hz, map_zero]

namespace Codec

variable {p : Pattern} (c : Codec p) (α : V →ₗ[ℚ] ℚ)

theorem all_flags (f : E) (last : f p.v ∈ c.flag α p.t)
    (old : ∀ i < p.t, ∀ a ∈ p.F i, f a ∈ c.flag α i)
    (i : Index p) (a : V) (ha : a ∈ p.mark i.val) : f a ∈ c.flag α i.val := by
  by_cases hi : i.val < p.t
  · rw [Pattern.mark, ite_eq_left hi] at ha
    exact old i.val hi a ha
  · have he : i.val = p.t := le_antisymm (Nat.le_of_lt_succ i.isLt) (le_of_not_gt hi)
    rw [Pattern.mark, ite_eq_right hi] at ha
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp ha
    rw [he, map_smul]
    exact (c.flag α p.t).smul_mem r last

/-- The rank-one sum has trace one even before changing the base map. -/
theorem gap (hα : α p.v = 1) (x : V)
    (hx : x ∈ stepCut (c.space α) (c.flag α) p.t p.k)
    (hlast : x ∈ c.flag α p.t) : c.base x ≠ p.v := by
  intro hbase
  let : Module.Finite ℚ p.D.val := p.D.property
  obtain ⟨f, hfv, hspace, hold⟩ :=
    p.universal (c.space α) (c.flag α) (c.inside α) x hx
  have hall := c.all_flags α f (hfv.symm ▸ hlast) hold
  let g (i : Index p) : End ℚ p.D.val := (c.coord i).comp (f.comp p.D.val.subtype)
  have hz (i : Index p) : LinearMap.trace ℚ p.D.val (g i) = 0 := by
    apply trace_square_zero
    intro a
    have hm : (g i a).val ∈ p.mark i.val := (hspace a.val a.property).2.1 i
    have hk := LinearMap.mem_ker.mp (hall i (g i a).val hm).2
    rw [index_val] at hk
    exact hk
  let b := α.comp (c.base.comp (f.comp p.D.val.subtype))
  let v : p.D.val := ⟨p.v, p.hv⟩
  have hsum : ∑ i, g i = b.smulRight v := by
    apply LinearMap.ext
    intro a
    rw [LinearMap.sum_apply]
    exact (hspace a.val a.property).2.2
  have hb : b v = 1 := by
    change α (c.base (f p.v)) = 1
    rw [hfv, hbase, hα]
  have ht := congrArg (LinearMap.trace ℚ p.D.val) hsum
  rw [map_sum, LinearMap.trace_smulRight, hb, Finset.sum_eq_zero (fun i _ => hz i)] at ht
  exact zero_ne_one ht

end Codec
end ChallengeProof

theorem challenge_exists (p : Pattern) : Nonempty (Challenge p) := by
  obtain ⟨α, hα⟩ := ChallengeProof.normalized p.ne
  obtain ⟨c⟩ := ChallengeProof.codec_exists p
  obtain ⟨hfin, hsize⟩ := c.space_bounds α
  exact ⟨{
    B := ⟨c.space α, hfin⟩
    Y := c.flag α
    sub := c.inside α
    size := hsize
    π := c.base
    lift := c.sections α
    gap := c.gap α hα
  }⟩

end WriteObstruction

end
