import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup091PdRate
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup090PdBoundary

section zPdControl

/-! Simultaneous radii on generalized eigenspaces. -/
noncomputable section
open Finset Dwork TgfqtLongProof.EvalSum
open scoped Classical
namespace DSWBlock.Phase.Grid
open TgfqtLongProof.EvalSum.Action DSWBlock.Phase.Dense DSWBlock.Phase.Germ
variable {J I : Type} {R : Finset I} {i : I}
variable [Fintype I] [BasePrime] {r : Radii J I}
variable {A : Type} [Fintype A] (a : A → K) (W : A → Index I)
open FullMoment Forms Forms.Koszul
variable {e : Order I} {d : ℕ} {h : I}
variable {a W} {ρ : Radius} {U : FredFamily (Forms.weights I ρ)}
  {P : FredFamily (Forms.weights I ρ)} {z : K} {k n : ℕ}

def Control (r : Radii J I) (U : FredFamily (Forms.weights I ρ)) : Prop :=
  ∀ {P : FredFamily (Forms.weights I ρ)} {z : K} {k : ℕ}, Splits U P z k →
    ∀ S, ∀ f ∈ spectralPart (U S) z k, Fits r f

lemma fits_of_fast {f : PowerSeriesCoeffs I} {r : Radii J I}
    (H : ∀ j, ∃ w : I → ℕ, ∃ q : ℝ, 0 < q ∧
      (∀ i, (r j i).val ≤ q ^ w i) ∧ Fast w q f) : Fits r f := by
  intro j
  obtain ⟨w,q,hq,hr,C,hC,hx⟩ := H j
  refine ⟨C,hC,fun u => le_trans ?_ (hx u)⟩
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [wt,←prod_pow_eq_pow_sum]
  refine prod_le_prod₀ (fun i _ => (pow_pos (r j i).2 _).le) (fun i _ => ?_)
  rw [pow_mul]
  exact pow_le_pow_left₀ (r j i).2.le (hr i) _

lemma Fits.add {f g : PowerSeriesCoeffs I} (hf : Fits r f) (hg : Fits r g) :
    Fits r (f+g) := by
  intro j
  obtain ⟨C,hC,h⟩ := hf j
  obtain ⟨B,hB,h'⟩ := hg j
  refine ⟨C+B,add_nonneg hC hB,fun u => ?_⟩
  rw [Pi.add_apply]
  refine (mul_le_mul_of_nonneg_right (norm_add_le _ _)
    (prod_nonneg (fun i _ => (pow_pos (r j i).2 (u i)).le))).trans ?_
  rw [add_mul]
  exact add_le_add (h u) (h' u)

lemma fits_sum {B : Type} (S : Finset B) (f : B → PowerSeriesCoeffs I)
    (h : ∀ i, Fits r (f i)) : Fits r (∑ i ∈ S, f i) := by
  induction S using Finset.induction_on with
  | empty => rw [sum_empty];exact fits_zero _
  | @insert j S hj ih => rw [sum_insert hj]; exact (h j).add ih

end DSWBlock.Phase.Grid

end

end zPdControl

section zPdTopSign

/-! The top sign on the logarithmic complex. Adapted from F3bgcWeilTwoFullModulusMoment.Rate by @zhengjieji (Apache-2.0). -/
noncomputable section
open Finset Dwork TgfqtLongProof.EvalSum
open scoped Classical
namespace DSWBlock.Phase.Grid
open TgfqtLongProof.EvalSum.Action DSWBlock.Phase.Dense DSWBlock.Phase.Germ
variable {J I : Type} {R : Finset I} {i : I}
variable [Fintype I] [BasePrime] {r : Radii J I}
variable {A : Type} [Fintype A] (a : A → K) (W : A → Index I)
open FullMoment Forms Forms.Koszul
variable {e : Order I} {d : ℕ} {h : I}
variable {a W} {ρ : Radius} {U : FredFamily (Forms.weights I ρ)}
  {P : FredFamily (Forms.weights I ρ)} {z : K} {k n : ℕ}

lemma spectral_exact_grid (hc : Compatible U ∅ R a W e) (hg : Gains U)
    {z : K} {P : FredFamily (Forms.weights I ρ)} (hs : Splits U P z k)
    (hr : Control r U) {n : ℕ} (h : Vanishing a W r R e n) (d : ℕ) (hd : d < n) :
    Coh.ExactAt (spectralDiff hc z k) d := by
  intro x hx
  have hx' : raw I ρ d (toSpace U z k d x) ∈ daggerCycles ∅ R a W e d := by
    refine ⟨ρ,toSpace U z k d x,?_,rfl⟩
    rw [LinearMap.mem_ker,← spectral_natural hc,hx,map_zero]
  obtain ⟨l,hl,hx''⟩ := (daggerBoundary_iff _).mp (h d hd _ hx' (fun s => hr hs s.val _ (x s).property))
  obtain ⟨n,hn⟩ := hc.cross_boundary hg hl d _ hx''
  cases d with
  | zero =>
    rw [Coh.boundaries,Submodule.mem_bot] at hn ⊢
    rw [← pullBack_self hs n 0 x,hn,map_zero]
  | succ d =>
    obtain ⟨y,hy⟩ := hn
    refine ⟨pullBack hs n d y,?_⟩
    rw [spectralDiff,← pullBack_natural,hy,pullBack_self]

theorem spectral_sign_grid (hc : Compatible U ∅ R a W e) (hg : Gains U)
    (hu : ∀ s, IsNuclear (U s)) (hz : z ≠ 0)
    (hn : Fintype.card I = d+1) (hr : Control r U) (h : Vanishing a W r R e (d+1)) :
    0 ≤ (-1 : ℤ)^(d+1) * wedgeWeight U z ∧
    (Witness U (entries ρ ∅ R a W e) z d → 0 < (-1 : ℤ)^(d+1) * wedgeWeight U z) := by
  obtain ⟨m,hm⟩ := wedge_splits U hu {z} (by simpa using hz)
  obtain ⟨Q,g,hh⟩ := hm (m+1) (Nat.le_succ _)
  obtain ⟨hf,ht⟩ := hh z (mem_singleton_self z)
  have hs := g ⟨z,mem_singleton_self z⟩
  have hex := spectral_exact_grid hc hg hs hr (n := Fintype.card I) (by rwa [hn])
  have he := wedge_top (spectral_squared hc z (m+1)) hex
  rw [hn] at he
  rw [ht,he]
  refine ⟨by positivity,fun hw => ?_⟩
  have hpos := Witness.top hc.commutes hs hn (Nat.succ_pos _) hw
  exact Nat.cast_pos.mpr hpos

end DSWBlock.Phase.Grid

end

end zPdTopSign

section zPdSpeed

/-! Simultaneous speed conditions for ordinary and logarithmic Frobenius. -/
noncomputable section
open Finset Dwork TgfqtLongProof.EvalSum
open scoped Classical
namespace DSWBlock.Phase.Grid
open TgfqtLongProof.EvalSum.Action DSWBlock.Phase.Dense DSWBlock.Phase.Germ
variable {J I : Type} {R : Finset I} {i : I}
variable [Fintype I] [BasePrime] {r : Radii J I}
variable {A : Type} [Fintype A] (a : A → K) (W : A → Index I)
open FullMoment Forms Forms.Koszul
variable {e : Order I} {d : ℕ} {h : I}
variable {a W} {ρ : Radius} {U : FredFamily (Forms.weights I ρ)}
  {P : FredFamily (Forms.weights I ρ)} {z : K} {k n : ℕ}
open TgfqtLongProof
variable {hd : 0 < d} {b : A → FF pz d 1}
  (M : Realization hd b W ρ) (ha : near ρ (fun l => lift pz d 1 (b l)) a W)

def Speed (r : Radii J I) (b : A → FF pz d 1) (a : A → K) (W : A → Index I) :=
  ∀ j, ∃ w : I → ℕ, ∃ q : ℝ, 1 ≤ q ∧ (∀ i, (r j i).val ≤ q ^ w i) ∧
    (∀ l, q ^ wt w (W l) ≤ maxDist pz) ∧
    (∀ l, ‖lift pz d 1 (b l) - a l‖ * q ^ wt w (W l) ≤ 1)

theorem speed_affine (H : Speed r b a W) : Control r (M.conjugated ∅ ha) := by
  intro P z k hs S f hf
  apply fits_of_fast
  intro j
  obtain ⟨w,q,hq,hr,hw,hc⟩ := H j
  exact ⟨w,q,zero_lt_one.trans_le hq,hr,M.affine_spectral ∅ S ha hq hw hc (hs S) hf⟩

theorem speed_log (H : Speed r b a W) (h : I) : Control r (M.logConjugated ∅ h ha) := by
  intro P z k hs S f hf
  apply fits_of_fast
  intro j
  obtain ⟨w,q,hq,hr,hw,hc⟩ := H j
  exact ⟨w,q,zero_lt_one.trans_le hq,hr,M.fast_spectral ∅ h S ha hq hw hc (hs S) hf⟩

end DSWBlock.Phase.Grid

end

end zPdSpeed

section zPdBoundedCycle

/-! Linear lifts of bounded families of overconvergent cycles. -/
noncomputable section
open Finset Dwork TgfqtLongProof.EvalSum
open scoped Classical
namespace DSWBlock.Phase.Grid
open TgfqtLongProof.EvalSum.Action DSWBlock.Phase.Dense DSWBlock.Phase.Germ
variable {J I : Type} {R : Finset I} {i : I}
variable [Fintype I] [BasePrime] {r : Radii J I}
variable {A : Type} [Fintype A] (a : A → K) (W : A → Index I)
open FullMoment Forms Forms.Koszul
variable {e : Order I} {d : ℕ} {h : I}
variable {a W} {ρ : Radius} {U : FredFamily (Forms.weights I ρ)}
  {P : FredFamily (Forms.weights I ρ)} {z : K} {k n : ℕ}

variable {V : Type} [AddCommGroup V] [Module K V]
  (F : V →ₗ[K] daggerCycles ∅ ∅ a W e d) (HF : ∀ v, FitsForm r (F v).val)
  (ho : Outer r)

def cycleLift (F : V →ₗ[K] daggerCycles ∅ ∅ a W e d) (HF : ∀ v, FitsForm r (F v).val)
    (ho : Outer r) : V →ₗ[K] cyc e univ (conn a W r ∅) d where
  toFun v := ⟨_,extend_cycle a W (.inl rfl) ho (HF v)
    ((daggerCycles_iff _).mp (F v).property).1 ((daggerCycles_iff _).mp (F v).property).2⟩
  map_add' x y := by
    refine Subtype.ext (funext fun S => Subtype.ext (funext fun u => ?_))
    simp only [Submodule.coe_add,Pi.add_apply,extend,fill]
    by_cases h : #S=d <;> by_cases g : ∀ i, 0 ≤ u.val i <;> simp [h,g]
  map_smul' c x := by
    refine Subtype.ext (funext fun S => Subtype.ext (funext fun u => ?_))
    simp only [Submodule.coe_smul_of_tower,Pi.smul_apply,extend,fill,RingHom.id_apply]
    by_cases h : #S=d <;> by_cases g : ∀ i, 0 ≤ u.val i <;> simp [h,g]

theorem cycleLift_zero (v : V)
    (hv : Boundary e univ (conn a W r ∅) d (cycleLift F HF ho v).val) :
    (F v).val ∈ daggerBoundaries ∅ ∅ a W e d := by
  obtain ⟨b,hb⟩ := hv
  have hoc := ((daggerCycles_iff _).mp (F v).property).1
  rw [← cut_fill hoc]
  apply cut_boundary
  refine ⟨fun S => ho.pull ∅ (b S),fun S hS hd => ?_⟩
  rw [←ho.delta a W (y:=b) (fun _ _ => empty_whole _),hb S hS hd]
  exact Subtype.ext (extend_taylor ∅ ((HF v).fill hoc S))

end DSWBlock.Phase.Grid

end

end zPdBoundedCycle

section zPdDetection

/-! A finite family of linear functionals detecting the first surviving degree. -/
noncomputable section
open Finset Dwork TgfqtLongProof.EvalSum
open scoped Classical
namespace DSWBlock.Phase.Grid
open TgfqtLongProof.EvalSum.Action DSWBlock.Phase.Dense DSWBlock.Phase.Germ
variable {J I : Type} {R : Finset I} {i : I}
variable [Fintype I] [BasePrime] {r : Radii J I}
variable {A : Type} [Fintype A] (a : A → K) (W : A → Index I)
open FullMoment Forms Forms.Koszul
variable {e : Order I} {d : ℕ} {h : I}
variable {a W} {ρ : Radius} {U : FredFamily (Forms.weights I ρ)}
  {P : FredFamily (Forms.weights I ρ)} {z : K} {k n : ℕ}

variable {V Y : Type} [AddCommGroup V] [Module K V] [AddCommGroup Y] [Module K Y]
    {D : I → Module.End K V} {E : I → Module.End K Y} {B : Finset I} {c : ℕ}

def Detect (e : Order I) (D : I → Module.End K V) (n c : ℕ) :=
  ∃ F : cyc e univ D n →ₗ[K] (Fin c → K), ∀ x, F x=0 → Boundary e univ D n x.val

def ZeroSpace (E : I → Module.End K Y) (B : Finset I) : Submodule K Y := {
  carrier := {x | ∀ i ∈ B, E i x=0}
  , add_mem' {x y} hx hy i hi := by rw [map_add,hx i hi,hy i hi,add_zero]
  zero_mem' i _ := map_zero _
  smul_mem' a x hx i hi := by rw [map_smul,hx i hi,smul_zero]
}

def initial (e : Order I) (E : I → Module.End K Y) (B : Finset I) :
    cyc e B E 0 →ₗ[K] ZeroSpace E B where
  toFun x := ⟨x.val ∅,fun i hi => by
    have hx := x.property {i} (singleton_subset_iff.mpr hi) (card_singleton _)
    rw [delta_apply,sum_singleton,erase_singleton] at hx
    exact (smul_eq_zero.mp hx).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma initial_zero (x : cyc e B E 0) : initial e E B x = 0 ↔ mkH e B E 0 x=0 := by
  rw [mkH_zero]
  constructor
  · intro hx
    refine ⟨0,fun S _ hS => ?_⟩
    rw [card_eq_zero.mp hS,map_zero]
    exact (congrArg Subtype.val hx).symm
  rintro ⟨b,hb⟩
  have he := hb ∅ (empty_subset _) rfl
  rw [delta_apply,sum_empty] at he
  exact Subtype.ext he.symm

lemma detection_zero (e : Order I) (E : I → Module.End K Y) (B : Finset I) :
    ∃ P : H e B E 0 →ₗ[K] ZeroSpace E B, Function.Injective P := by
  have he : LinearMap.ker (mkH e B E 0) ≤ LinearMap.ker (initial e E B) :=
    fun x hx => (initial_zero x).mpr hx
  let P := LinearMap.liftOfSurjective mkH_surj ⟨initial e E B,he⟩
  refine ⟨P,(injective_iff_map_eq_zero _).mpr fun y => ?_⟩
  obtain ⟨x,rfl⟩ := mkH_surj y
  have hz : P (mkH e B E 0 x) = initial e E B x :=
    LinearMap.equivOfSurjective_apply _ he
  rw [hz,initial_zero]
  exact id

lemma detect_of_map (f : H e univ D n →ₗ[K] H e B E 0) (hf : Function.Injective f)
    (g : ZeroSpace E B →ₗ[K] (Fin c → K)) (hg : Function.Injective g) : Detect e D n c := by
  obtain ⟨p,hp⟩ := detection_zero e E B
  let u := g.comp (p.comp f)
  have hu : Function.Injective u := hg.comp (hp.comp hf)
  exact ⟨u.comp (mkH e univ D n),fun x hx =>
    (mkH_zero _).mp ((injective_iff_map_eq_zero u).mp hu _ hx)⟩

end DSWBlock.Phase.Grid

end

end zPdDetection

section zPdGather

/-! Detecting simultaneous cohomology by linear functionals on the fast complex. -/
noncomputable section
open Finset Dwork TgfqtLongProof.EvalSum
open scoped Classical
namespace DSWBlock.Phase.Grid
open TgfqtLongProof.EvalSum.Action DSWBlock.Phase.Dense DSWBlock.Phase.Germ
variable {J I : Type} {R : Finset I} {i : I}
variable [Fintype I] [BasePrime] {r : Radii J I}
variable {A : Type} [Fintype A] (a : A → K) (W : A → Index I)
open FullMoment Forms Forms.Koszul
variable {e : Order I} {d : ℕ} {h : I}
variable {a W} {ρ : Radius} {U : FredFamily (Forms.weights I ρ)}
  {P : FredFamily (Forms.weights I ρ)} {z : K} {k n : ℕ}

variable {S : Finset K} {Q : ↥S → FredFamily (Forms.weights I ρ)} {c : ℕ}

lemma gathers_fit (hc : Compatible U ∅ ∅ a W e)
    (hr : Control r U) (g : ∀ z : ↥S, Splits U (Q z) z.val k)
    (x : Coh.simultaneousCycles (simultaneousD hc S k) d) :
    FitsForm r (gatherCycle hc S k d x).val := by
  intro s
  let v : ↥S → PowerSeriesCoeffs I := fun z u => ((x z).val s).val u
  have he : (gatherCycle hc S k d x).val s = ∑ z, v z := by
    change raw I ρ d (gather U S k d (fun z => (x z).val)) s = _
    rw [gather,LinearMap.sum_apply,map_sum,Finset.sum_apply]
    rfl
  rw [he]
  exact fits_sum _ _ (fun z => hr (g z) s.val _ ((x z).val s).property)

lemma gather_dimension (hc : Compatible U ∅ ∅ a W e) (hg : Gains U)
    (hr : Control r U) (ho : Outer r) (g : ∀ z : ↥S, Splits U (Q z) z.val k)
    [∀ z : ↥S, ∀ s, FiniteDimensional K (genEigenspace (U s) z.val k)]
    (hb : Detect e (conn a W r ∅) d c) :
    (∑ z : ↥S, Coh.hdim (spectralDiff hc z.val k) d) ≤ c := by
  obtain ⟨F,hF⟩ := hb
  let Y := cycleLift (gatherCycle hc S k d) (gathers_fit hc hr g) ho
  have hh : Module.finrank K (Fin c → K) = c := by simp
  refine le_trans (Coh.sum_hdim_detect (simultaneousSquared hc S k) d (F.comp Y) ?_) hh.le
  intro x hx
  have h1 := cycleLift_zero (gatherCycle hc S k d) (gathers_fit hc hr g) ho x (hF _ hx)
  have h2 : gatherClass hc S k d x = 0 := (daggerClass_zero _).mpr h1
  exact spectral_injective hc hg g d _ ((gatherClass_zero hc x).mp h2)

end DSWBlock.Phase.Grid

end

end zPdGather

section zPdThree

/-! Only three degrees contribute when two parameters remain free. -/
noncomputable section
open Finset Dwork TgfqtLongProof.EvalSum
open scoped Classical
namespace DSWBlock.Phase.Grid
open TgfqtLongProof.EvalSum.Action DSWBlock.Phase.Dense DSWBlock.Phase.Germ
variable {J I : Type} {R : Finset I} {i : I}
variable [Fintype I] [BasePrime] {r : Radii J I}
variable {A : Type} [Fintype A] (a : A → K) (W : A → Index I)
open FullMoment Forms Forms.Koszul
variable {e : Order I} {d : ℕ} {h : I}
variable {a W} {ρ : Radius} {U : FredFamily (Forms.weights I ρ)}
  {P : FredFamily (Forms.weights I ρ)} {z : K} {k n : ℕ}

lemma wedge_three [∀ t, FiniteDimensional K (genEigenspace (U t) z k)]
    {D : wedgeDiff U z k} (h : Coh.SquareZero D)
    (hn : Fintype.card I = n+2) (hp : Even n)
    (he : ∀ d < n, Coh.ExactAt D d) :
    wedgeRank U z k = (Coh.hdim D (n+2) : ℤ) - Coh.hdim D (n+1) + Coh.hdim D n := by
  rw [wedge_euler h,hn,sum_range_succ,sum_range_succ,sum_range_succ,
    sum_eq_zero (fun d hd => by rw [Coh.hdim_at_exact (he d (mem_range.mp hd)),Nat.cast_zero,mul_zero]),
    pow_add _ n 2,pow_succ _ n,hp.neg_one_pow]
  ring

lemma witness_or_control (hc : Compatible U ∅ ∅ a W e) (hg : Gains U)
    (hr : Control r U) (g : Splits U P z k)
    [∀ t, FiniteDimensional K (genEigenspace (U t) z k)]
    (ho : wedgeWeight U z = wedgeRank U z k)
    (hn : Fintype.card I = n+2) (hp : Even n) (he : Vanishing a W r ∅ e n)
    (hw : ¬Witness U (entries ρ ∅ ∅ a W e) z (n+1)) :
    (wedgeWeight U z).toNat ≤ Coh.hdim (spectralDiff hc z k) n := by
  have ht : Coh.hdim (spectralDiff hc z k) (n+2) = 0 := by
    by_contra! h
    exact hw (top_witness hc.commutes g hn (Nat.pos_of_ne_zero h))
  rw [ho,wedge_three (spectral_squared hc z k) hn hp (spectral_exact_grid hc hg g hr he),ht]
  omega

end DSWBlock.Phase.Grid

end

end zPdThree

section zPdHigh

/-! A uniform bound for positive spectral multiplicity away from top witnesses. -/
noncomputable section
open Finset Dwork TgfqtLongProof.EvalSum
open scoped Classical
namespace DSWBlock.Phase.Grid
open TgfqtLongProof.EvalSum.Action DSWBlock.Phase.Dense DSWBlock.Phase.Germ
variable {J I : Type} {R : Finset I} {i : I}
variable [Fintype I] [BasePrime] {r : Radii J I}
variable {A : Type} [Fintype A] (a : A → K) (W : A → Index I)
open FullMoment Forms Forms.Koszul
variable {e : Order I} {d : ℕ} {h : I}
variable {a W} {ρ : Radius} {U : FredFamily (Forms.weights I ρ)}
  {P : FredFamily (Forms.weights I ρ)} {z : K} {k n : ℕ}

theorem count_high (hc : Compatible U ∅ ∅ a W e) (hg : Gains U)
    (hu : ∀ s, IsNuclear (U s)) (hr : Control r U) (ho : Outer r)
    (hn : Fintype.card I = n+2) (hp : Even n) (he : Vanishing a W r ∅ e n)
    {c : ℕ} (hb : Detect e (conn a W r ∅) n c)
    (S : Finset K) (hz : ∀ z ∈ S, z ≠ 0)
    (hw : ∀ z ∈ S, ¬Witness U (entries ρ ∅ ∅ a W e) z (n+1)) :
    ∑ z ∈ S, (wedgeWeight U z).toNat ≤ c := by
  obtain ⟨k,hk⟩ := wedge_splits U hu S hz
  obtain ⟨Q,g,hh⟩ := hk k le_rfl
  haveI : ∀ z : ↥S, ∀ s, FiniteDimensional K (genEigenspace (U s) z.val k) :=
    fun z => (hh z.val z.property).1
  rw [←sum_coe_sort]
  refine le_trans (sum_le_sum (fun z _ => ?_)) (gather_dimension hc hg hr ho g hb)
  exact witness_or_control hc hg hr (g z) (hh _ z.property).2 hn hp he (hw _ z.property)

def HorizontalBound (E : I → Module.End K (Space r ∅)) (B : Finset I)
    (m : I → L (∅ : Finset I)) (e : Order I) (c : ℕ) :=
  ∀ P : Stage E e B (region (mask m) B), ∃ g : ZeroSpace P.op B →ₗ[K] (Fin c → K),
    Function.Injective g

lemma detection [Nonempty J] {m : I → L (∅ : Finset I)} {B : Finset I} {c : ℕ}
    (H : Separated a W r B m) (hd : Fintype.card I = #B + n)
    (hb : HorizontalBound (conn a W r ∅) B m e c) :
    Detect e (conn a W r ∅) n c := by
  obtain ⟨P,_,f,hf⟩ := H.top e hd
  obtain ⟨g,hg⟩ := hb P
  exact detect_of_map f hf g hg

end DSWBlock.Phase.Grid

end

end zPdHigh

section zPdChainIndex

/-! Adapted from F3bgcWeilTwoFullModulusMoment.Boundary by @zhengjieji (Apache-2.0), for arbitrary dimensions, phases and odd primes. -/
open FullMoment
noncomputable section
open Finset Dwork TgfqtLongProof TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Action
open scoped Classical
namespace DSWBlock.Phase.Germ
variable [BasePrime] {k d : ℕ} {I A B : Type} [Fintype I] [Fintype A] [Fintype B]

abbrev chainIdx (k : ℕ) (I : Type) := Index (Option (Fin k × I))

def chainEmbIdx (i : Fin k) (m : Index I) : chainIdx k I
  | none => 0
  | some t => if t.1 = i then m t.2 else 0

def chainHEdge (m : Index (Fin k × I)) : chainIdx k I
  | none => 1
  | some t => m t



def otherRows (i : Fin k) (v u : chainIdx k I) : Prop :=
  u none = 0 ∧ ∀ j : Fin k, j ≠ i → rowOf (rest v) j = rowOf (rest u) j

omit [BasePrime] [Fintype I] in
lemma lowered_chain (i : Fin k) (l : I) (t : Prop) (v u : chainIdx k I)
    (hv : v none = 0) (m : Index (I)) (a : ℕ) :
    v = lowered (some (i,l)) t (u + a • chainEmbIdx i m) ↔
      otherRows i v u ∧ rowOf (rest v) i = lowered l t (rowOf (rest u) i + a • m) := by
  let y := lowered (some (i,l)) t (u + a • chainEmbIdx i m)
  have hy : y none = u none := by
    by_cases ht : t <;> simp [y, lowered, ht, chainEmbIdx, coord]
  have hrow : rowOf (rest y) i = lowered l t (rowOf (rest u) i + a • m) := by
    funext x
    by_cases ht : t <;> by_cases hx : x = l <;>
      simp [y, lowered, ht, rowOf, rest, chainEmbIdx, coord, hx]
  have hother (j : Fin k) (hj : j ≠ i) : rowOf (rest y) j = rowOf (rest u) j := by
    funext x
    by_cases ht : t <;> simp [y, lowered, ht, rowOf, rest, chainEmbIdx, coord, hj]
  change v = y ↔ _
  constructor
  · intro he
    rw [he] at hv ⊢
    exact ⟨⟨hy.symm.trans hv,hother⟩,hrow⟩
  rintro ⟨⟨hu,ho⟩,hi⟩
  funext x
  rcases x with _ | ⟨j,x⟩
  · exact hv.trans (hy.trans hu).symm
  by_cases hj : j = i
  · subst j
    exact congrFun (hi.trans hrow.symm) x
  exact congrFun ((ho j hj).trans (hother j hj).symm) x

lemma delta_chain (i : Fin k) (l : I) (t : Prop) (v u : chainIdx k I)
    (hv : v none = 0) (m : Index (I)) (a : ℕ) :
    entryDelta (some (i,l)) t v (u + a • chainEmbIdx i m) =
      if otherRows i v u then entryDelta l t (rowOf (rest v) i) (rowOf (rest u) i + a • m)
        else 0 := by
  simp only [entryDelta, lowered_chain i l t v u hv m a, ite_and]

lemma eta_chain (i : Fin k) (l : I) (t : Prop) (v u : chainIdx k I)
    (hv : v none = 0) (a : K) (m : Index (I)) :
    etaEntry (some (i,l)) t v u a (chainEmbIdx i m) =
      if otherRows i v u then etaEntry l t (rowOf (rest v) i) (rowOf (rest u) i) a m
        else 0 := by
  by_cases ho : otherRows i v u
  · rw [ite_eq_left ho]
    refine tsum_congr fun n => ?_
    rw [delta_chain i l t v u hv m, ite_eq_left ho]
  rw [ite_eq_right ho]
  refine Eq.trans (tsum_congr fun n => show _ = (0 : K) from ?_) tsum_zero
  rw [delta_chain i l t v u hv m, ite_eq_right ho, mul_zero]

lemma eta_edge_zero (i : Fin k) (l : I) (t : Prop) (v u : chainIdx k I)
    (hv : v none = 0) (a : K) (m : Index (Fin k × I)) :
    etaEntry (some (i,l)) t v u a (chainHEdge m) = 0 := by
  unfold etaEntry
  refine Eq.trans (tsum_congr fun n => show _ = (0 : K) from ?_) tsum_zero
  have hne : v ≠ lowered (some (i,l)) t (u + (pz^n : ℕ) • chainHEdge m) := by
    intro he
    have hx := congrFun he none
    have hp : 0 < pz^n := pow_pos pprime.pos _
    by_cases ht : t <;> simp [ht, lowered, chainHEdge, coord, hv] at hx <;> omega
  rw [entryDelta, ite_eq_right hne, mul_zero]

end DSWBlock.Phase.Germ

end

end zPdChainIndex

section zPdChainSum

/-! Adapted from F3bgcWeilTwoFullModulusMoment.Boundary by @zhengjieji (Apache-2.0), for arbitrary dimensions, phases and odd primes. -/
open FullMoment
noncomputable section
open Finset Dwork TgfqtLongProof TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Action
open scoped Classical
namespace DSWBlock.Phase.Germ
variable [BasePrime] {k d : ℕ} {I A B : Type} [Fintype I] [Fintype A] [Fintype B]
variable (a : A → K) (W : A → Index I) (b : B → K) (V : B → Index (Fin k × I))

def joinCoeff {E : Type} (k : ℕ) (a : A → E) (b : B → E) : (Fin k × A) ⊕ B → E :=
  Sum.elim (fun t => a t.2) b
def joinIndex (W : A → Index I) (V : B → Index (Fin k × I)) :
    (Fin k × A) ⊕ B → chainIdx k I :=
  Sum.elim (fun p => chainEmbIdx p.1 (W p.2)) (fun l => chainHEdge (V l))

lemma derivEntry_chainSum (i : Fin k) (l : I) (t : Prop) (v u : chainIdx k I)
    (hv : v none = 0) :
    (∑ j, (joinIndex W V j (some (i,l)) : K) *
      etaEntry (some (i,l)) t v u (joinCoeff k a b j) (joinIndex W V j)) =
    if otherRows i v u then
      ∑ j, (W j l : K) * etaEntry l t (rowOf (rest v) i) (rowOf (rest u) i) (a j) (W j)
    else 0 := by
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  have hz : (∑ j : B, (joinIndex W V (.inr j) (some (i,l)) : K) *
      etaEntry (some (i,l)) t v u (joinCoeff k a b (.inr j)) (joinIndex W V (.inr j))) = 0 := by
    refine sum_eq_zero fun j _ => ?_
    simp only [joinIndex,Sum.elim_inr,eta_edge_zero i l t v u hv,mul_zero]
  rw [hz,add_zero,sum_eq_single_of_mem i (mem_univ _)]
  · by_cases ho : otherRows i v u
    · rw [ite_eq_left ho]
      refine sum_congr rfl fun j _ => ?_
      simp [joinIndex,joinCoeff,eta_chain i l t v u hv,ho,chainEmbIdx]
    rw [ite_eq_right ho]
    refine sum_eq_zero fun j _ => ?_
    simp [joinIndex,eta_chain i l t v u hv,ho]
  intro j _ hj
  exact sum_eq_zero fun m _ => by simp [joinIndex,chainEmbIdx,Ne.symm hj]

end DSWBlock.Phase.Germ

end

end zPdChainSum

section zPdChainSlice

/-! Adapted from F3bgcWeilTwoFullModulusMoment.Boundary by @zhengjieji (Apache-2.0), for arbitrary dimensions, phases and odd primes. -/
open FullMoment
noncomputable section
open Finset Dwork TgfqtLongProof TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Action
open scoped Classical
namespace DSWBlock.Phase.Germ
variable [BasePrime] {k d : ℕ} {I A B : Type} [Fintype I] [Fintype A] [Fintype B]
variable {hd : 0 < d} {r : Radius} {a : A → FF pz d 1} {W : A → Index I}
    {b : B → FF pz d 1} {V : B → Index (Fin k × I)}
    (R : Realization hd a W r) (Z : Realization hd (joinCoeff k a b) (joinIndex W V) r)

omit [Fintype A] [Fintype B] in
lemma lifted_join (a : A → FF pz d 1) (b : B → FF pz d 1) :
    (fun j => lift pz d 1 (joinCoeff k a b j)) =
      joinCoeff k (Realization.liftA a) (Realization.liftA b) := by
  funext j
  cases j <;> rfl

lemma derivEntry_chain (x : A → K) (y : B → K)
    (i : Fin k) (l : I) (v u : chainIdx k I) (hv : v none = 0) :
    derivEntry (some (i,l)) (some (i,l) ∈ (∅ : Finset _)) v u ∅
      (joinCoeff k x y) (joinIndex W V) =
    if otherRows i v u then
      derivEntry l (l ∈ (∅ : Finset _)) (rowOf (rest v) i) (rowOf (rest u) i) ∅ x W else 0 := by
  have hδ := delta_chain i l False v u hv 0 0
  simp only [zero_smul,add_zero] at hδ
  simp only [notMem_empty,derivEntry,half,ite_false,hδ,derivEntry_chainSum x W y V i l _ v u hv]
  by_cases ho : otherRows i v u
  · simp only [ho,ite_true]
  simp [ho]

include R Z in
theorem deriv_slice (i : Fin k) (l : I) (v u : chainIdx k I) (hv : v none = 0) :
    matrixEntry (Realization.logDir none (some (i,l))
      (Action.deriv r ∅ (Realization.liftA (joinCoeff k a b)) (joinIndex W V) (some (i,l)))) v u =
    if u none = 0 ∧ ∀ j : Fin k, j ≠ i → rowOf (rest v) j = rowOf (rest u) j then
      matrixEntry (Action.deriv r ∅ (Realization.liftA a) W l)
        (rowOf (rest v) i) (rowOf (rest u) i) else 0 := by
  rw [Realization.logDir,ite_eq_right (by simp),deriv_entry _ _ _ _ _ _ Z.support_lift,
    deriv_entry _ _ _ _ _ _ R.support_lift,lifted_join]
  exact Eq.trans (derivEntry_chain (Realization.liftA a) (Realization.liftA b) (W:=W) (V:=V) i l v u hv) (ite_congr rfl (fun _ => rfl) (fun _ => rfl))

include Z in
theorem logDir_slice_zero (v u : chainIdx k I) (hv : v none = 0) :
    matrixEntry (Realization.logDir none none
      (Action.deriv r ∅ (Realization.liftA (joinCoeff k a b)) (joinIndex W V) none)) v u = 0 := by
  have hn : (none : Option (Fin k × I)) ∉ (∅ : Finset _) := notMem_empty _
  rw [Realization.logDir,ite_eq_left rfl,Action.deriv,ite_eq_right hn,←mul_assoc,
    keep_twisted Z.support_lift hn]
  exact twistedE_entry_zero none v u ∅ _ _ Z.support_lift hn hv

end DSWBlock.Phase.Germ

end

end zPdChainSlice

section zPdChainFace

/-! The restriction of the splitting function to the zero face factors over the vertices. -/
open FullMoment
noncomputable section
open Finset Dwork TgfqtLongProof TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Action
open scoped Classical
namespace DSWBlock.Phase.Germ
variable [BasePrime] {k d : ℕ} {I A B : Type} [Fintype I] [Fintype A] [Fintype B]
variable {hd : 0 < d} {r : Radius} {a : A → FF pz d 1} {W : A → Index I}
    {b : B → FF pz d 1} {V : B → Index (Fin k × I)}
    (R : Realization hd a W r) (Z : Realization hd (joinCoeff k a b) (joinIndex W V) r)

omit [BasePrime] in
lemma embed_value {E : Type} [CommMonoid E] (x : Option (Fin k × I) → E)
    (i : Fin k) (m : Index I) :
    (∏ l, (x l)^(chainEmbIdx i m l)) = ∏ j, x (some (i,j)) ^ m j := by
  rw [Fintype.prod_option,Fintype.prod_prod_type,prod_eq_single_of_mem i (mem_univ _)]
  · simp [chainEmbIdx]
  intro j _ hj
  simp [chainEmbIdx,hj]

omit [BasePrime] in
lemma edge_value {E : Type} [CommMonoid E] (x : Option (Fin k × I) → E)
    (m : Index (Fin k × I)) :
    (∏ l, (x l)^(chainHEdge m l)) = x none * ∏ j, x (some j) ^ m j := by
  rw [Fintype.prod_option]
  simp [chainHEdge]

theorem chain_face (x : Fin k × I → K) (hx : ClosedPoint x) :
    Z.e.eval (extension0 x) = ∏ i : Fin k, R.e.eval (fun l => x (i,l)) := by
  have hx' : ClosedPoint (extension0 x) := by
    rintro (_|i)
    · change ‖(0:K)‖ ≤ 1
      simp
    exact hx _
  rw [Z.realizes.2 _ hx',Fintype.prod_sum_type,Fintype.prod_prod_type]
  have hz : (∏ j : B, Expansion.split pz d (lift pz d 1 (joinCoeff k a b (.inr j)) *
      mon (joinIndex W V (.inr j)) (extension0 x))) = 1 := by
    refine prod_eq_one fun j _ => ?_
    simp only [mon,joinIndex,Sum.elim_inr,edge_value]
    simp [extension0,split_zero]
  rw [hz,mul_one]
  refine prod_congr rfl fun i _ => ?_
  rw [R.realizes.2 _ (fun l => hx (i,l))]
  refine prod_congr rfl fun j _ => ?_
  simp only [mon,joinIndex,Sum.elim_inl,embed_value]
  rfl

end DSWBlock.Phase.Germ

end

end zPdChainFace

section zPdTensorWitness

/-! A top-degree witness on one affine phase produces a logarithmic witness on any chain. -/
open FullMoment
noncomputable section
open Finset Dwork TgfqtLongProof TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Action
open scoped Classical
namespace DSWBlock.Phase.Germ
variable [BasePrime] {k d : ℕ} {I A B : Type} [Fintype I] [Fintype A] [Fintype B]
variable {hd : 0 < d} {r : Radius} {a : A → FF pz d 1} {W : A → Index I}
    {b : B → FF pz d 1} {V : B → Index (Fin k × I)}
    (R : Realization hd a W r) (Z : Realization hd (joinCoeff k a b) (joinIndex W V) r)

theorem tensor_entries (u v : chainIdx k I) (hv : v none = 0) :
    matrixEntry (Z.logOp ∅ none univ) v u = if u none = 0 then
      ∏ i, matrixEntry (R.op ∅ univ) (rowOf (rest v) i) (rowOf (rest u) i)
    else 0 := by
  have ht : Z.logOp ∅ none univ = Z.e.operator hd ∅ (univ.erase none) := by
    rw [Realization.logOp,Reduction.logL,card_univ,Nat.sub_self,mul_zero,pow_zero,one_smul]
    apply congrArg (Z.e.operator hd ∅)
    ext i
    simp
  have hr : R.op ∅ univ = R.e.operator hd ∅ univ := by
    rw [Realization.op,Reduction.L,card_univ,Nat.sub_self,mul_zero,pow_zero,one_smul]
  have hB : digit (pz^d) ∅ (univ.erase none) (none : Option (Fin k × I)) = 0 := by
    simp [digit]
  have hb (i : Fin k) :
      rowOf (rest (digit (pz^d) ∅ (univ.erase (none : Option (Fin k × I))))) i =
        digit (pz^d) ∅ univ := by
    funext j
    simp [digit,rowOf,rest]
  rw [ht,hr]
  exact factored_entry R.e Z.e (p_le pz hd) R.realizes.1 Z.realizes.1
    (chain_face R Z) _ _ u v hB hb hv

theorem tensor_witness {z : K} (h : DirWitness (R.op ∅ univ)
    (Action.deriv r ∅ (Realization.liftA a) W) z) :
    DirWitness (Z.logOp ∅ none univ) (fun i => Realization.logDir none i
      (Action.deriv r ∅ (Realization.liftA (joinCoeff k a b)) (joinIndex W V) i)) (z^k) := by
  obtain ⟨l,hl,hf,hk⟩ := h
  obtain ⟨L,hL⟩ := faceDual_exists k l
  refine ⟨L,faceNonzero hL hl,?_,?_⟩
  · simpa only [pow_one] using faceEigen hL (R.op ∅ univ) (Z.logOp ∅ none univ) 1 z hf
      (by simpa only [pow_one] using tensor_entries R Z)
  rintro (_|⟨i,j⟩)
  · exact faceBoundary_zero hL _ (logDir_slice_zero Z)
  exact faceBoundary hL _ _ i (hk j) (deriv_slice R Z i j)

end DSWBlock.Phase.Germ

end

end zPdTensorWitness

section zPdArch

/-! Cardinal argument from KmsFaceBound by lovelytoady, Goldbach d5b5c940b9 (Apache-2.0). -/
open FullMoment
noncomputable section
open Finset Dwork TgfqtLongProof TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Action
open scoped Classical
namespace DSWBlock.Phase.Germ
variable [BasePrime] {k d : ℕ} {I A B : Type} [Fintype I] [Fintype A] [Fintype B]

open Filter Cardinal Topology
omit [BasePrime] in
section
lemma dense_card {X Y : Type} [TopologicalSpace Y] [FirstCountableTopology Y] [T2Space Y]
    {f : X → Y} (h : DenseRange f) (hX : Cardinal.mk X ≤ continuum) :
    Cardinal.mk Y ≤ continuum := by
  have hs (y : Y) : ∃ x : ℕ → X, Tendsto (f ∘ x) atTop (𝓝 y) := by
    obtain ⟨v,hv,ht⟩ := mem_closure_iff_seq_limit.mp (h y)
    choose x hx using hv
    exact ⟨x,by rw [show f ∘ x = v from funext hx]; exact ht⟩
  choose x hx using hs
  have hi : Function.Injective x := fun y z hyz =>
    tendsto_nhds_unique (hx y) (by rw [hyz]; exact hx z)
  apply (Cardinal.mk_le_of_injective hi).trans
  rw [mk_arrow, lift_id, lift_id, mk_nat]
  exact (power_le_power_right hX).trans_eq continuum_power_aleph0

lemma padic_card (p : ℕ) [Fact p.Prime] : Cardinal.mk ℂ_[p] ≤ continuum := by
  have hq := dense_card (Padic.denseRange_ratCast p)
    (Cardinal.mk_le_aleph0.trans aleph0_lt_continuum.le)
  have ha : Cardinal.mk (PadicAlgCl p) ≤ continuum :=
    (Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[p] (PadicAlgCl p)).trans
      (max_le hq aleph0_lt_continuum.le)
  exact dense_card UniformSpace.Completion.denseRange_coe ha

lemma into_complex (R K : Type) [Field R] [Field K] [Algebra R K] [Algebra R ℂ]
    (hr : Cardinal.mk R ≤ ℵ₀) (hk : Cardinal.mk K ≤ continuum) :
    Nonempty (K →ₐ[R] ℂ) := by
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis R K
  obtain ⟨t,ht⟩ := exists_isTranscendenceBasis R ℂ
  have htk := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt'
    _ ht hr (by rw [mk_complex]; exact aleph0_lt_continuum)
  have hst : Cardinal.mk s ≤ Cardinal.mk t := by
    rw [← htk, mk_complex]
    exact (mk_subtype_le _).trans hk
  obtain ⟨i⟩ := (Cardinal.le_def s t).mp hst
  let A := Algebra.adjoin R (Set.range (Subtype.val : s → K))
  let g : A →ₐ[R] ℂ :=
    (MvPolynomial.aeval ((Subtype.val : t → ℂ) ∘ i)).comp hs.1.aevalEquiv.symm.toAlgHom
  have hg : Function.Injective g :=
    (show Function.Injective (MvPolynomial.aeval ((Subtype.val : t → ℂ) ∘ i) :
      MvPolynomial s R →ₐ[R] ℂ) from ht.1.comp i i.injective).comp
        (hs.1.aevalEquiv.symm.injective)
  let _ := g.toRingHom.toAlgebra
  let _ : Module.IsTorsionFree A ℂ := Module.isTorsionFree_iff_algebraMap_injective.mpr hg
  let _ : Algebra.IsAlgebraic A K := hs.isAlgebraic
  let h : K →ₐ[A] ℂ := IsAlgClosed.lift
  refine ⟨⟨h.toRingHom,fun r => ?_⟩⟩
  exact (h.commutes (algebraMap R A r)).trans (g.commutes r)
end

def arch : K →+* ℂ :=
  (Classical.choice (into_complex ℚ K Cardinal.mk_le_aleph0 (padic_card pz))).toRingHom

end DSWBlock.Phase.Germ

end

end zPdArch

section zPdBoundPowers

/-! Power trace isolation from F3bgcWeilTwoFullModulusMoment.Fourier by @zhengjieji (Apache-2.0). -/
open FullMoment
noncomputable section
open Finset Dwork TgfqtLongProof TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Action
open scoped Classical
namespace DSWBlock.Phase.Germ
variable [BasePrime] {k d : ℕ} {I A B : Type} [Fintype I] [Fintype A] [Fintype B]

omit [BasePrime] in
section
lemma isolate_values {ι : Type} [Fintype ι] (z : ι → ℂ) {R C : ℝ}
    (hR : 0 < R) (hC : 0 ≤ C)
    (h : ∀ n : ℕ, 1 ≤ n → ‖∑ i, z i ^ n‖ ≤ C * R^n) (s : Finset ℂ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, 1 ≤ n →
      ‖∑ i, (∏ u ∈ s, (z i - u)) * z i ^ n‖ ≤ B * R^n := by
  induction s using Finset.induction_on with
  | empty => exact ⟨C, hC, by simpa using h⟩
  | @insert u s hu ih =>
    obtain ⟨B,hB,hb⟩ := ih
    refine ⟨B * (R+‖u‖), by positivity, fun n hn => ?_⟩
    let a := fun i => ∏ v ∈ s, (z i - v)
    have he (i : ι) :
        (∏ v ∈ insert u s, (z i - v)) * z i ^ n =
          a i * z i^(n+1) - u * (a i * z i^n) := by
      rw [prod_insert hu]
      unfold a
      ring
    simp_rw [he]
    rw [sum_sub_distrib, ← mul_sum]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    refine (add_le_add (hb _ (by omega : 1 ≤ n+1))
      (mul_le_mul_of_nonneg_left (hb n hn) (norm_nonneg _))).trans ?_
    exact le_of_eq (by ring)

theorem norm_le_of_power_traces {ι : Type} [Fintype ι] (z : ι → ℂ) {R C : ℝ}
    (hR : 0 < R) (hC : 0 ≤ C)
    (h : ∀ n : ℕ, 1 ≤ n → ‖∑ i, z i ^ n‖ ≤ C * R^n) (i : ι) :
    ‖z i‖ ≤ R := by
  let s := (univ.image z).erase (z i)
  let v := ∏ u ∈ s, (z i - u)
  have hv : v ≠ 0 := by
    exact prod_ne_zero_iff.mpr fun u hu => sub_ne_zero.mpr (Ne.symm (mem_erase.mp hu).1)
  let w := univ.filter fun j => z j = z i
  have hw : 0 < w.card := card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have hpos : 0 < (w.card:ℝ) * ‖v‖ := mul_pos (by exact_mod_cast hw) (norm_pos_iff.mpr hv)
  obtain ⟨B,hB,hb⟩ := isolate_values z hR hC h s
  have hb' (n : ℕ) (hn : 1 ≤ n) : (w.card:ℝ) * ‖v‖ * ‖z i‖^n ≤ B * R^n := by
    have he : ∑ j, (∏ u ∈ s, (z j - u)) * z j ^ n = ∑ _j ∈ w, v * z i ^ n := by
      rw [show w = univ.filter (fun j => z j = z i) by rfl, sum_filter]
      refine sum_congr rfl fun j _ => ?_
      by_cases hj : z j = z i
      · rw [ite_eq_left hj, hj]
      · have hm : z j ∈ s := mem_erase.mpr ⟨hj, mem_image.mpr ⟨j, mem_univ _,rfl⟩⟩
        rw [ite_eq_right hj, prod_eq_zero hm (sub_self _), zero_mul]
    have ht := hb n hn
    rw [he, sum_const, nsmul_eq_mul, norm_mul, Complex.norm_natCast, norm_mul, norm_pow,
      ← mul_assoc] at ht
    exact ht
  by_contra! hc
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (B / ((w.card:ℝ) * ‖v‖))
    ((one_lt_div hR).mpr hc)
  have hh := hn.trans_le (pow_le_pow_right₀ ((one_lt_div hR).mpr hc).le
    (Nat.le_succ n))
  rw [div_pow, div_lt_div_iff₀ hpos (by positivity), mul_comm (‖z i‖ ^ _)] at hh
  exact (not_lt_of_ge (hb' _ (Nat.succ_pos n))) hh

end

def Growth (s : ℕ → ℤ) (D : ℝ) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ, 0 < j → |(s j : ℝ)| ≤ C * D^j

variable {s : ℕ → ℤ} {D : ℝ} {z : K}

lemma Model.positive_bound (M : Model s) (hD : 0 < D) (h : Growth s D)
    (hm : ∀ z, z ≠ 0 → 0 ≤ M.mult z) (hz : z ≠ 0) (hp : 0 < M.mult z) :
    ‖arch (z⁻¹)‖ ≤ D := by
  obtain ⟨C,hC,hb⟩ := h
  obtain ⟨m,f,hf,he⟩ := M.positive_powers arch hm
  obtain ⟨i,hi⟩ := he z hz hp
  rw [←hi]
  apply norm_le_of_power_traces f hD hC _ i
  intro j hj
  rw [← hf j hj,←Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs]
  exact hb j hj

end DSWBlock.Phase.Germ

end

end zPdBoundPowers

section zPdIntegralTrace

/-! Integer traces for the two kinds of sums determine their signed models. -/
open FullMoment
noncomputable section
open Finset Dwork TgfqtLongProof TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Action
open scoped Classical
namespace DSWBlock.Phase.Germ
variable [BasePrime] {k d : ℕ} {I A B : Type} [Fintype I] [Fintype A] [Fintype B]

structure IntegerTrace (F : ℕ → K) (s : ℕ → ℤ) : Prop where
  zero : s 0=0
  eqn : ∀ j, 0<j → F j = (s j : K)
  bound : ∃ B : ℝ, 1 ≤ B ∧ ∀ j, |(s j : ℝ)| ≤ B^j

lemma integer_of_growth {s : ℕ → ℤ} {F : ℕ → K} {D : ℝ}
    (hs : s 0=0) (hf : ∀ j, 0<j → F j = (s j : K))
    (hd : 0 < D) (hg : Growth s D) : IntegerTrace F s := by
  obtain ⟨C,hC,hb⟩ := hg
  refine ⟨hs,hf,max 1 (max 1 C*D),le_max_left _ _,fun j => ?_⟩
  by_cases hj : j=0
  · simp [hj,hs]
  refine (hb j (Nat.pos_of_ne_zero hj)).trans ?_
  refine le_trans ?_ (pow_le_pow_left₀ (mul_nonneg (le_max_of_le_left zero_le_one :
    0 ≤ max 1 C) hd.le) (le_max_right _ (max 1 C*D)) j)
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans
    (le_self_pow₀ (le_max_left _ _) hj)) (pow_pos hd j).le

variable {hd : 0 < d} {r : Radius} {a : A → FF pz d 1} {W : A → Index I}
    (R : Realization hd a W r) {x : A → K}
    (hx : near r (fun j => lift pz d 1 (a j)) x W) {s : ℕ → ℤ} {h : I}

def Realization.standard (ht : IntegerTrace (twisted a W ∅) s) : Model s :=
  wedgeModel (R.conjugated ∅ hx) (R.conjugated_nuclear ∅ hx) s ht.zero ht.bound
    (fun j hj => (R.conjugated_trace ∅ hx j hj).trans (ht.eqn j hj))

def Realization.logarithmic (ht : IntegerTrace (fun j => -logTwisted a W ∅ h j) s) :
    Model s :=
  negWedgeModel (R.logConjugated ∅ h hx) (R.logConjugated_nuclear ∅ h hx) s ht.zero ht.bound
    (fun j hj => (congrArg Neg.neg
      (R.logConjugated_trace ∅ h hx (notMem_empty _) j hj)).trans (ht.eqn j hj))

lemma standard_mult (ht : IntegerTrace (twisted a W ∅) s) (z : K) :
    (R.standard hx ht).mult z = wedgeWeight (R.conjugated ∅ hx) z := rfl

lemma log_mult (ht : IntegerTrace (fun j => -logTwisted a W ∅ h j) s) (z : K) :
    (R.logarithmic hx ht).mult z = -wedgeWeight (R.logConjugated ∅ h hx) z :=
  (neg_sub ..).symm

end DSWBlock.Phase.Germ

end

end zPdIntegralTrace
