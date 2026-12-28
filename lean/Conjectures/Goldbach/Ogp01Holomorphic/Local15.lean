import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book002Stickelberger
import Conjectures.Goldbach.Ms01VaalerSelbergChebyshevSatoTateSandwich
import Conjectures.Goldbach.Ogp01Maass
import Conjectures.Goldbach.Ogp06LocalLaw.Invert.Actual
import Conjectures.Goldbach.Ogp06ModelDivisor.Joint.Sieve
import Conjectures.Goldbach.Ogp06ModelSquare.ZGroup022
import Conjectures.Goldbach.Ogp01Holomorphic.Local00
import Conjectures.Goldbach.Ogp01Holomorphic.Local01
import Conjectures.Goldbach.Ogp01Holomorphic.Local02
import Conjectures.Goldbach.Ogp01Holomorphic.Local03
import Conjectures.Goldbach.Ogp01Holomorphic.Local04
import Conjectures.Goldbach.Ogp01Holomorphic.Local05
import Conjectures.Goldbach.Ogp01Holomorphic.Local06
import Conjectures.Goldbach.Ogp01Holomorphic.Local07
import Conjectures.Goldbach.Ogp01Holomorphic.Local08
import Conjectures.Goldbach.Ogp01Holomorphic.Local09
import Conjectures.Goldbach.Ogp01Holomorphic.Local10
import Conjectures.Goldbach.Ogp01Holomorphic.Local11
import Conjectures.Goldbach.Ogp01Holomorphic.Local12
import Conjectures.Goldbach.Ogp01Holomorphic.Local13
import Conjectures.Goldbach.Ogp01Holomorphic.Local14
import Conjectures.Goldbach.Shimura1975CompletedVerticalDecay
import Conjectures.Goldbach.Shimura1975EntireQuotientGrowth
import Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound.WaringCircleMinorArcsDirichlet
import Conjectures.NegMoments.ExpsumUniformGrhClosure
import Lib.ClassField.Places.DecompositionCompletion
import Lib.General.Geometry.GaloisCovers
import Lib.PadicHodge.PeriodRings.Ainf
import Mathlib
-- SPDX-License-Identifier: Apache-2.0
-- Includes adaptations of Goldbach-Proofs and OpenAI math 0364b3e06d for v4.36.
-- Coeff.Orbit
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Coeff
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
variable {A B : (Subalgebra ℚ ℂ)} {F G H : (PowerSeries ℂ)} {U V : Polynomial (PowerSeries ℂ)}
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
variable {l : ℤ} {f g : ℍ → ℂ} {ι : Type*}
open GLPrime.Registry (Scalar slash_val slash_of limit_bdd)
open DM (label Label lift)
variable {S T : Finset (ℍ → ℂ)} {M L : DM.SL}
lemma same_slash (hf : Scalar N l f) (h : label N M = label N L) :
    f ∣[l] M = f ∣[l] L := by
  have he : label N (M*L⁻¹) = 1 := by rw [map_mul,map_inv,h,mul_inv_cancel]
  conv_lhs => rw [← inv_mul_cancel_right M L,SlashAction.slash_mul,hf.law _ he]
lemma shifted (hf : Scalar N l f) (M : DM.SL) : Scalar N l (f ∣[l] M) where
  hol := by rw [SL_slash];exact hf.hol.slash _ _
  law := by
    intro L hL
    rw [← SlashAction.slash_mul]
    exact same_slash hf (by rw [map_mul,hL,mul_one])
  bdd := by
    intro L
    rw [← SlashAction.slash_mul]
    exact hf.bdd _
def translates (N : ℕ) [NeZero N] (l : ℤ) (f : ℍ → ℂ) :=
  (univ : Finset (Label N)).image (fun i => f ∣[l] lift i)
lemma translates_iff [NeZero N] (hf : Scalar N l f) :
    g ∈ translates N l f ↔ ∃ M : DM.SL, f ∣[l] M = g := by
  rw [translates,mem_image]
  constructor
  · rintro ⟨i,_,hi⟩
    exact ⟨_,hi⟩
  · rintro ⟨M,rfl⟩
    exact ⟨label N M,mem_univ _,same_slash hf (DM.label_lift _)⟩
def rightBy (l : ℤ) (M : DM.SL) : (ℍ → ℂ) ↪ (ℍ → ℂ) where
  toFun f := f ∣[l] M
  inj' := by
    intro f g h
    simpa only [← SlashAction.slash_mul,mul_inv_cancel,SlashAction.slash_one] using
      congrArg (fun u : ℍ → ℂ => u ∣[l] M⁻¹) h
lemma permutes [NeZero N] (hf : Scalar N l f) (M : DM.SL) :
    (translates N l f).map (rightBy l M) = translates N l f := by
  apply eq_of_subset_of_card_le _ (card_map _).ge
  intro g hg
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hg
  obtain ⟨L,rfl⟩ := (translates_iff hf).mp hx
  exact (translates_iff hf).mpr ⟨L*M,SlashAction.slash_mul _ _ _ _⟩
lemma on_orbit [NeZero N] (hf : Scalar N l f) (hg : g ∈ translates N l f) :
    Scalar N l g := by
  obtain ⟨L,rfl⟩ := (translates_iff hf).mp hg
  exact shifted hf L
end GLPrime.Eisen.Coeff
end
end
-- Coeff.AtCusp
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Coeff
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
variable {A B : (Subalgebra ℚ ℂ)} {F G H : (PowerSeries ℂ)} {U V : Polynomial (PowerSeries ℂ)}
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
variable {l : ℤ} {f g : ℍ → ℂ} {ι : Type*}
open GLPrime.Registry (Scalar slash_val slash_of limit_bdd)
open DM (label Label lift)
variable {S T : Finset (ℍ → ℂ)} {M L : DM.SL}
def Clean (N : ℕ) (f : ℍ → ℂ) : Prop :=
  AnalyticAt ℂ (cuspFunction N f) 0 ∧ MDiff f ∧ ∃ x : ℂ, Tendsto f atImInfty (𝓝 x)
lemma width_pos [NeZero N] : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
lemma width_strict (N : ℕ) : (N:ℝ) ∈ (Gamma N : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
  rw [strictPeriods_Gamma]
  exact AddSubgroup.mem_zmultiples _
lemma clean [NeZero N] (hf : Scalar N l f) : Clean N f :=
  ⟨ModularFormClass.analyticAt_cuspFunction_zero hf.pack width_pos (width_strict N),
    hf.hol,_,ModularFormClass.tendsto_atImInfty hf.pack width_pos (width_strict N)⟩
lemma expansion_injective [NeZero N] (hf : Scalar N l f) (hg : Scalar N l g)
    (he : qExpansion N f = qExpansion N g) : f = g := by
  have hs (u : ℍ → ℂ) (h : Scalar N l u) : SeriesAt u (qExpansion N u) N :=
    fun τ => ModularForm.hasSum_qExpansion h.pack width_pos (width_strict N) τ
  have hh := hs f hf
  rw [he] at hh
  exact funext fun τ => (hh τ).unique (hs g hg τ)
lemma clean_const [NeZero N] (x : ℂ) : Clean N (fun _ => x) := by
  have hh : Tendsto (fun _ : ℍ => x) atImInfty (𝓝 x) := tendsto_const_nhds
  exact ⟨analyticAt_cuspFunction_zero width_pos (fun _ => rfl) mdifferentiable_const
    (limit_bdd hh),mdifferentiable_const,_,hh⟩
lemma Clean.add (hf : Clean N f) (hg : Clean N g) : Clean N (f+g) := by
  obtain ⟨ha,hb,x,hx⟩ := hf
  obtain ⟨hc,hd,y,hy⟩ := hg
  refine ⟨?_,hb.add hd,_,hx.add hy⟩
  rw [cuspFunction_add ha.continuousAt hc.continuousAt]
  exact ha.add hc
lemma Clean.mul (hf : Clean N f) (hg : Clean N g) : Clean N (f*g) := by
  obtain ⟨ha,hb,x,hx⟩ := hf
  obtain ⟨hc,hd,y,hy⟩ := hg
  refine ⟨?_,hb.mul hd,_,hx.mul hy⟩
  rw [cuspFunction_mul ha.continuousAt hc.continuousAt]
  exact ha.mul hc
lemma clean_sum [NeZero N] (S : Finset ι) (F : ι → ℍ → ℂ)
    (h : ∀ i ∈ S, Clean N (F i)) :
    Clean N (∑ i ∈ S, F i) ∧ qExpansion N (∑ i ∈ S, F i) = ∑ i ∈ S, qExpansion N (F i) := by
  induction S using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty]; exact ⟨clean_const 0,UpperHalfPlane.qExpansion_zero _⟩
  | @insert i s hi ih =>
    have a := h i (mem_insert_self _ _)
    obtain ⟨b,c⟩ := ih (fun _ hh => h _ (mem_insert_of_mem hh))
    rw [sum_insert hi,sum_insert hi,UpperHalfPlane.qExpansion_add a.1 b.1,c]
    exact ⟨a.add b,rfl⟩
lemma clean_prod [NeZero N] (S : Finset ι) (F : ι → ℍ → ℂ)
    (h : ∀ i ∈ S, Clean N (F i)) :
    Clean N (∏ i ∈ S, F i) ∧ qExpansion N (∏ i ∈ S, F i) = ∏ i ∈ S, qExpansion N (F i) := by
  induction S using Finset.induction_on with
  | empty => rw [prod_empty,prod_empty]; exact ⟨clean_const 1,UpperHalfPlane.qExpansion_one _⟩
  | @insert i s hi ih =>
    have a := h i (mem_insert_self _ _)
    obtain ⟨b,c⟩ := ih (fun _ hh => h _ (mem_insert_of_mem hh))
    rw [prod_insert hi,prod_insert hi,UpperHalfPlane.qExpansion_mul a.1 b.1,c]
    exact ⟨a.mul b,rfl⟩
end GLPrime.Eisen.Coeff
end
end
-- World.Normalized
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
open Matrix EisensteinSeries
open scoped Matrix
variable {α β : Fin 2 → ZMod N} {r : Fin 2 → ℤ}
variable [NeZero N]
open Registry (omegaN omega_primitive omega_ne)
open Eisen.Coeff
def normalized (α : Fin 2 → ZMod N) (τ : ℍ) := raw α τ / fee N
def zeroLane (α : Fin 2 → ZMod N) := lane α Classical.ofNonempty 0 / fee N
omit [NeZero N] in
lemma lane_const (α : Fin 2 → ZMod N) (τ : ℍ) : lane α τ 0 / fee N = zeroLane α := by
  simp [zeroLane,lane,grain,eisSummand]
omit [NeZero N] in
lemma lane_zero (ha : α 0 ≠ 0) : zeroLane α = 0 := by
  simp [zeroLane,lane,grain,row_eq,Ne.symm ha]
lemma charge_disk (α : Fin 2 → ZMod N) : InDisk (charge α) :=
  fun _ hz => (charge_sum α hz).summable
lemma side_eq (α : Fin 2 → ZMod N) (τ : ℍ) :
    (∑' m : ℕ+, lane α τ m) / fee N = diskSum (charge α) (Registry.qt N τ) := by
  rw [diskSum,(charge_sum α (qt_inside τ)).tsum_eq]
  simp_rw [lane_fourier,tsum_mul_left]
  rw [mul_div_cancel_left₀ _ (fee_ne N)]
lemma normalized_eq (α : Fin 2 → ZMod N) :
    normalized α = fun τ => zeroLane α + diskSum (charge α) (Registry.qt N τ) +
      diskSum (charge (-α)) (Registry.qt N τ) := by
  funext τ
  rw [normalized,raw_lanes,add_div,add_div,lane_const,side_eq,side_eq]
lemma normalized_hol (α : Fin 2 → ZMod N) : MDiff (normalized α) := by
  rw [normalized_eq]
  exact (mdifferentiable_const.add ((charge_disk α).hol N)).add ((charge_disk (-α)).hol N)
lemma normalized_limit (α : Fin 2 → ZMod N) :
    ∃ x, Tendsto (normalized α) atImInfty (𝓝 x) := by
  have h (β : Fin 2 → ZMod N) :=
    ((charge_disk β).analytic (z:=0) (by simp)).continuousAt.tendsto.comp (Registry.qt_zero (N:=N))
  rw [normalized_eq]
  exact ⟨_,(tendsto_const_nhds.add (h α)).add (h (-α))⟩
def arithmetic (α : Fin 2 → ZMod N) := PowerSeries.mk (fun n => charge α n + charge (-α) n)
lemma normalized_sum (ha : α 0 ≠ 0) : SeriesAt (normalized α) (arithmetic α) N := by
  intro τ
  simp only [normalized_eq,lane_zero ha,zero_add]
  have hs (β : Fin 2 → ZMod N) := (charge_disk β _ (qt_inside (N:=N) τ)).hasSum
  simpa only [arithmetic,PowerSeries.coeff_mk,smul_eq_mul,add_mul,diskSum,Registry.qt] using
    (hs α).add (hs (-α))
end GLPrime.ModularField
end
end
-- World.Interpolate
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
variable {G : Type*} [Group G] [Fintype G] {ρ : DM.SL →* G}
  {t : G → DM.SL} {S : Subfield E}
lemma trace_full (ht : Function.RightInverse t ρ) (ha : a ∈ space ρ) :
    (∑ g : G, act (t g) a) ∈ full := by
  rw [full_iff]
  intro A
  rw [map_sum]
  exact Fintype.sum_equiv (Equiv.mulLeft (ρ A)) _ _ fun g => by
    change (act A * act (t g)) a = act (t (ρ A * g)) a
    rw [← map_mul]
    exact act_equal ha (by rw [map_mul,ht _,ht _])
def still (ρ : DM.SL →* G) (t : G → DM.SL) (g : G) :=
  ∀ x ∈ space ρ, act (t g) x = x
def Separates (ρ : DM.SL →* G) (t : G → DM.SL) (S : Subfield E) :=
  ∀ g, ¬ still ρ t g → ∃ x ∈ space ρ, (x ∈ S ∧ act (t g) x ∈ S) ∧ act (t g) x ≠ x
omit [Fintype G] in
lemma still_one (ht : Function.RightInverse t ρ) : still ρ t 1 :=
  fun _ hx => hx _ (ht 1)
lemma interpolate (ht : Function.RightInverse t ρ) (hs : full ≤ S) (sep : Separates ρ t S) (s : Finset G) :
    ∃ w : G → E, (∀ g, still ρ t g → w g = 1) ∧
      (∀ g ∈ s, ¬ still ρ t g → w g = 0) ∧
      ∀ b ∈ space ρ, (∑ g, w g * act (t g) b) ∈ S := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => 1,fun _ _ => rfl,by simp,fun b hb => by simpa using hs (trace_full ht hb)⟩
  | @insert i s _ ih =>
    obtain ⟨w,hw,h0,h⟩ := ih
    by_cases hi : still ρ t i
    · exact ⟨w,hw,by simpa [hi] using h0,h⟩
    obtain ⟨x,hx,hsx,he⟩ := sep i hi
    let y := act (t i) x
    have hn : x - y ≠ 0 := sub_ne_zero.mpr (Ne.symm he)
    refine ⟨fun g => w g * (act (t g) x - y) / (x-y),fun g hg => ?_,?_,fun b hb => ?_⟩
    · dsimp only
      rw [hw g hg,hg x hx,one_mul,div_self hn]
    · intro g hg hng
      rcases mem_insert.mp hg with rfl|hg
      · simp [y]
      simp [h0 g hg hng]
    have hy : y ∈ S := hsx.2
    have hx' : x ∈ S := hsx.1
    apply Eq.mp _ (S.div_mem (S.sub_mem (h _ ((space ρ).mul_mem hx hb))
      (S.mul_mem hy (h _ hb))) (S.sub_mem hx' hy))
    congr 1
    rw [mul_sum,← sum_sub_distrib,Finset.sum_div]
    exact sum_congr rfl fun g _ => by rw [map_mul];ring
lemma generate (ht : Function.RightInverse t ρ) (hs : full ≤ S) (ha : a ∈ space ρ)
    (sep : Separates ρ t S) : a ∈ S := by
  obtain ⟨w,hw,h0,h⟩ := interpolate ht hs sep univ
  let D := univ.filter (still ρ t)
  have hd : D.Nonempty := ⟨1,mem_filter.mpr ⟨mem_univ _,still_one ht⟩⟩
  have he : (∑ g, w g * act (t g) a) = (D.card:E) * a := by
    rw [← nsmul_eq_mul,← Finset.sum_const]
    apply Eq.trans (sum_subset (filter_subset _ _ : D ⊆ univ) ?_).symm
    · exact sum_congr rfl fun g hg => by
        have hz := (mem_filter.mp hg).2
        rw [hw g hz,hz a ha,one_mul]
    · intro g hg hn
      rw [h0 g hg (fun hh => hn (mem_filter.mpr ⟨hg,hh⟩)),zero_mul]
  have hf := h _ ha
  rw [he] at hf
  have hn : (D.card:E) ≠ 0 := Nat.cast_ne_zero.mpr hd.card_pos.ne'
  have hD : (D.card:E) ∈ S := by simp
  simpa [hn] using S.div_mem hf hD
end GLPrime.ModularField
end
end
-- World.Generator
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
open Matrix EisensteinSeries
open scoped Matrix
variable {α β : Fin 2 → ZMod N} {r : Fin 2 → ℤ}
variable [NeZero N]
open Registry (omegaN omega_primitive omega_ne)
open Eisen.Coeff
omit [NeZero N] in
lemma normalized_law (α : Fin 2 → ZMod N) (A : DM.SL) (τ : ℍ) :
    normalized α (A • τ) = Registry.top 12 A τ * normalized (rotate A α) τ := by
  rw [normalized,normalized,raw_law,mul_div_assoc]
omit [NeZero N] in
lemma rotate_kernel (α : Fin 2 → ZMod N) (h : label N A = 1) : rotate A α = α := by
  have hh : DM.reduce N A = 1 := congrArg Subtype.val h
  rw [rotate,hh];exact vecMul_one _
lemma scalar (α : Fin 2 → ZMod N) : Registry.Scalar N 12 (normalized α) where
  hol := normalized_hol _
  law A h := Registry.slash_of fun τ => by
    rw [normalized_law,rotate_kernel α h]
  bdd A := by
    rw [show normalized α ∣[(12:ℤ)] A = normalized (rotate A α) from
      Registry.slash_of (normalized_law α A)]
    exact Registry.limit_bdd (normalized_limit _).choose_spec
lemma series_eq (ha : α 0 ≠ 0) : arithmetic α = qExpansion N (normalized α) :=
  PowerSeries.ext fun n =>
    @qExpansion_coeff_unique (ℍ → ℂ) ⟨id, Function.injective_id⟩ N _ _
      width_pos (clean (scalar α)).1 (normalized_sum ha) n
def stamp (α : Fin 2 → ZMod N) (τ : ℍ) := normalized α τ / discriminant τ
omit [NeZero N] in
lemma stamp_change (α : Fin 2 → ZMod N) (A : DM.SL) :
    changeAt A (stamp α) = stamp (rotate A⁻¹ α) := by
  funext τ
  unfold changeAt stamp
  rw [normalized_law,Registry.slash_val (Registry.Level.delta.law A⁻¹),
    mul_div_mul_left _ _ (Registry.top_ne _ _ _)]
lemma stamp_growth (α : Fin 2 → ZMod N) : Growth (stamp α) := by
  obtain ⟨x,hx⟩ := normalized_limit α
  have hl : Leading 1 0 (normalized α) x := Leading.zero.mpr hx
  have hd := (Registry.Level.delta.lead 1).inv one_ne_zero
  unfold stamp
  simp only [div_eq_mul_inv]
  exact growth_of (hl.mul hd)
lemma stamp_weak (α : Fin 2 → ZMod N) : Weak (stamp α) where
  hol := (normalized_hol _).div Registry.Level.delta.hol discriminant_ne_zero
  orb := (Set.finite_range (stamp (N:=N))).subset (by
    rintro _ ⟨A,rfl⟩;exact ⟨_,(stamp_change α A).symm⟩)
  cusp A := by rw [stamp_change]; exact stamp_growth _
def genR (α : Fin 2 → ZMod N) : R := ⟨stamp α,stamp_weak α⟩
def gen (α : Fin 2 → ZMod N) := liftR (genR α)
lemma act_gen (A : DM.SL) (α : Fin 2 → ZMod N) :
    act A (gen α) = gen (rotate A⁻¹ α) := by
  rw [gen,gen,act_lift];exact congrArg liftR (Subtype.ext (stamp_change α A))
lemma gen_mem (α : Fin 2 → ZMod N) : gen α ∈ principal N := by
  intro A h
  rw [act_gen,rotate_kernel α (show label N A⁻¹ = 1 by rw [map_inv,h,inv_one])]
end GLPrime.ModularField
end
end
-- World.First
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
open Matrix EisensteinSeries
open scoped Matrix
variable {α β : Fin 2 → ZMod N} {r : Fin 2 → ℤ}
variable [NeZero N]
open Registry (omegaN omega_primitive omega_ne)
open Eisen.Coeff
omit [NeZero N] in
lemma big_one (hN : 4 ≤ N) : (1 : ZMod N) ≠ -1 := by
  intro h
  have hu : (2:ZMod N) = 0 := by rw [← one_add_one_eq_two,← eq_neg_iff_add_eq_zero];exact h
  have ht : N ∣ 2 := (ZMod.natCast_eq_zero_iff _ N).mp (by norm_num;exact hu)
  have := Nat.le_of_dvd (by decide) ht
  omega
omit [NeZero N] in
lemma first (α : Fin 2 → ZMod N) :
    (arithmetic α).coeff 1 =
      (if 1 = α 0 then phase (α 1) else 0) +
      (if 1 = -α 0 then phase (-α 1) else 0) := by
  simp [arithmetic,charge,leg]
omit [NeZero N] in
lemma first_one (hN : 4 ≤ N) (b : ZMod N) :
    (arithmetic ![1,b]).coeff 1 = phase b := by simp [first,big_one hN]
omit [NeZero N] in
lemma first_neg (α : Fin 2 → ZMod N) : arithmetic (-α) = arithmetic α := by
  simp only [arithmetic,neg_neg,add_comm]
lemma first_shape (hN : 4 ≤ N) (b : ZMod N) (h : (arithmetic α).coeff 1 = phase b)
    (ha : α 0 = 1) : α = ![1,b] := by
  rw [first,ha,ite_eq_left rfl,ite_eq_right (big_one hN),add_zero] at h
  have he := phase_inj h
  funext i;fin_cases i <;> assumption
lemma genR_at (α : Fin 2 → ZMod N) (τ : ℍ) : atPoint τ (genR α) = stamp α τ := rfl
lemma normalized_injective (h : gen α = gen β) : normalized α = normalized β := by
  unfold gen at h
  have hg := liftR_inj h
  funext τ
  have hh := congrArg (atPoint τ) hg
  rw [genR_at,genR_at,stamp,stamp] at hh
  exact (div_left_inj₀ (discriminant_ne_zero τ)).mp hh
lemma identify (hN : 4 ≤ N) (b : ZMod N) (h : gen α = gen ![1,b])
    (ha : α 0 ≠ 0) : α = ![1,b] ∨ α = -![1,b] := by
  have he := normalized_injective h
  have hp : ![(1:ZMod N),b] 0 ≠ 0 := by
    have h1 := big_one hN
    change (1:ZMod N) ≠ 0
    intro eh
    exact h1 (by rw [eh,neg_zero])
  have hh : (arithmetic α).coeff 1 = phase b := by
    rw [series_eq ha,he,← series_eq hp,first_one hN]
  by_cases h1 : 1 = α 0
  · exact Or.inl (first_shape hN b hh h1.symm)
  by_cases h2 : 1 = -α 0
  · exact Or.inr (neg_eq_iff_eq_neg.mp (first_shape (α:=-α) hN b
      (by rw [first_neg,hh]) h2.symm))
  rw [first,ite_eq_right h1,ite_eq_right h2,zero_add] at hh
  exact (phase_ne b hh.symm).elim
end GLPrime.ModularField
end
end
-- World.Available
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
open Matrix EisensteinSeries
open scoped Matrix
variable {α β : Fin 2 → ZMod N} {r : Fin 2 → ℤ}
variable [NeZero N]
open Registry (omegaN omega_primitive omega_ne)
open Eisen.Coeff
omit [NeZero N] in
lemma rotate_apply (A : DM.SL) (t : ZMod N) (j : Fin 2) :
    rotate A ![1,t] j = DM.reduce N A 0 j + t * DM.reduce N A 1 j := by
  simp [rotate,Matrix.vecMul,dotProduct,Fin.sum_univ_two]
omit [NeZero N] in
lemma bad_unique (A : DM.SL) {t s : ZMod N} (h : rotate A ![1,t] 0 = 0)
    (g : rotate A ![1,s] 0 = 0) : t = s := by
  rw [rotate_apply] at h g
  have hd := (DM.reduce N A).property
  rw [Matrix.det_fin_two] at hd
  apply sub_eq_zero.mp
  calc
    t - s = (t-s) * 1 := (mul_one _).symm
    _ = _ := by
      rw [← hd]
      linear_combination (t-s) * (DM.reduce N A 1 1) * h -
        (t * DM.reduce N A 1 1 + DM.reduce N A 0 1) * (h-g)
omit [NeZero N] in
lemma available (hN : 4 ≤ N) (A : DM.SL) :
    ∃ t : ZMod N, rotate A ![1,t] 0 ≠ 0 ∧ rotate A ![1,t+1] 0 ≠ 0 := by
  have h := big_one hN
  have h0 : (1:ZMod N) ≠ 0 := fun e => h (by rw [e,neg_zero])
  by_cases h1 : rotate A ![(1:ZMod N),1] 0 = 0
  · refine ⟨-1,fun e => h (bad_unique A h1 e),fun e => h0 ?_⟩
    rw [neg_add_cancel] at e
    exact bad_unique A h1 e
  by_cases h2 : rotate A ![(1:ZMod N),0] 0 = 0
  · refine ⟨1,h1,fun e => h ?_⟩
    exact eq_neg_iff_add_eq_zero.mpr (bad_unique A e h2)
  exact ⟨0,h2,by rwa [zero_add]⟩
end GLPrime.ModularField
end
end
-- World.Sign
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
open Matrix EisensteinSeries
open scoped Matrix
variable {α β : Fin 2 → ZMod N} {r : Fin 2 → ℤ}
lemma recover_label (t : ZMod N)
    (h : rotate A ![1,t] = rotate B ![1,t])
    (k : rotate A ![1,t+1] = rotate B ![1,t+1]) :
    label N A = label N B := by
  apply Subtype.ext
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  have ht := congrFun h j
  have ht' := congrFun k j
  rw [rotate_apply,rotate_apply] at ht ht'
  change DM.reduce N A i j = DM.reduce N B i j
  fin_cases i
  · change DM.reduce N A 0 j = DM.reduce N B 0 j
    linear_combination (t+1) * ht - t * ht'
  · change DM.reduce N A 1 j = DM.reduce N B 1 j
    linear_combination ht' - ht
lemma consecutive (A : DM.SL) (t : ZMod N) :
    rotate A ![1,t] 0 * rotate A ![1,t+1] 1 -
      rotate A ![1,t] 1 * rotate A ![1,t+1] 0 = 1 := by
  simp only [rotate_apply]
  have h := (DM.reduce N A).property
  rw [Matrix.det_fin_two] at h
  linear_combination h
lemma rotate_minus (α : Fin 2 → ZMod N) : rotate (-1) α = -α := by
  have h : (DM.reduce N (-1)).val = (-1:Matrix (Fin 2) (Fin 2) (ZMod N)) := by
    ext i j
    rw [DM.reduce_apply]
    fin_cases i <;> fin_cases j <;> simp
  change α ᵥ* (DM.reduce N (-1)).val = _
  rw [h,vecMul_neg,vecMul_one]
lemma rotate_two (hN : 4 ≤ N) (t : ZMod N)
    (h : rotate A ![1,t] = ![1,t] ∨ rotate A ![1,t] = -![1,t])
    (k : rotate A ![1,t+1] = ![1,t+1] ∨ rotate A ![1,t+1] = -![1,t+1]) :
    label N A = 1 ∨ label N A = label N (-1) := by
  have hd := consecutive A t
  rcases h with h|h <;> rcases k with k|k
  · left
    rw [← map_one (label N)]
    exact recover_label t (h.trans (rotate_one _).symm) (k.trans (rotate_one _).symm)
  · rw [h,k] at hd
    simp only [Pi.neg_apply,cons_val_zero,cons_val_one] at hd
    exfalso
    apply big_one hN
    linear_combination -hd
  · rw [h,k] at hd
    simp only [Pi.neg_apply,cons_val_zero,cons_val_one] at hd
    exfalso
    apply big_one hN
    linear_combination -hd
  · exact Or.inr (recover_label t (h.trans (rotate_minus _).symm)
      (k.trans (rotate_minus _).symm))
lemma minus_fixed (a : E) : act (-1) a = a := by
  obtain ⟨u,v,hv,hs,hh⟩ := fraction a
  apply (move_iff hh hv hs).mpr
  have hi : (-1 : DM.SL)⁻¹ = -1 := by
    apply inv_eq_of_mul_eq_one_right
    simp
  apply values
  intro τ
  rw [move_at,hi,ModularGroup.SL_neg_smul,one_smul]
end GLPrime.ModularField
end
end
-- World.Generated
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
open Matrix EisensteinSeries
open scoped Matrix
variable {α β : Fin 2 → ZMod N} {r : Fin 2 → ℤ}
variable [NeZero N]
open Registry (omegaN omega_primitive omega_ne)
open Eisen.Coeff
omit [NeZero N] in
lemma acts_trivially (ha : a ∈ principal N)
    (h : label N A⁻¹ = 1 ∨ label N A⁻¹ = label N (-1)) : act A a = a := by
  have he : act A⁻¹ a = a := by
    rcases h with h|h
    · exact ha _ h
    exact (act_equal ha h).trans (minus_fixed a)
  have ht := congrArg (act A) he
  change (act A * act A⁻¹) a = act A a at ht
  rw [← map_mul,mul_inv_cancel,map_one] at ht
  exact ht.symm
lemma detects (hN : 4 ≤ N) {S : Subfield E}
    (hs : ∀ α : Fin 2 → ZMod N, α 0 ≠ 0 → gen α ∈ S) :
    Separates (label N) DM.lift S := by
  intro g hg
  by_contra! he
  let A := DM.lift g
  have h0 : (1 : ZMod N) ≠ 0 := fun e => big_one hN (by rw [e,neg_zero])
  have obs (t : ZMod N) (ht : rotate A⁻¹ ![1,t] 0 ≠ 0) :
      rotate A⁻¹ ![1,t] = ![1,t] ∨ rotate A⁻¹ ![1,t] = -![1,t] := by
    have hy : act A (gen ![1,t]) ∈ S := by rw [act_gen];exact hs _ ht
    have he' : act A (gen ![1,t]) = gen ![1,t] := he _ (gen_mem ![1,t]) ⟨hs ![1,t] h0,hy⟩
    rw [act_gen] at he'
    exact identify hN t he' ht
  obtain ⟨t,h,k⟩ := available hN A⁻¹
  exact hg fun _ ha => acts_trivially ha (rotate_two hN t (obs t h) (obs (t+1) k))
theorem principal_generated (hN : 4 ≤ N) {S : Subfield E}
    (hc : ∀ z : ℂ, algebraMap ℂ E z ∈ S) (hj : liftR j ∈ S)
    (hs : ∀ α : Fin 2 → ZMod N, α 0 ≠ 0 → gen α ∈ S) : principal N ≤ S :=
  fun _ ha => generate DM.label_lift (full_generated S hc hj) ha (detects hN hs)
end GLPrime.ModularField
end
end
-- World.Hol
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
section
variable {U V : Type*} [CommRing U] [CommRing V] [IsDomain U] [IsDomain V]
abbrev inc (U : Type*) [CommRing U] := algebraMap U (FractionRing U)
lemma inc_inj (U : Type*) [CommRing U] [IsDomain U] : Function.Injective (inc U) :=
  IsFractionRing.injective U _
lemma inc_ne {x : U} (hx : x ≠ 0) : inc U x ≠ 0 := by
  rw [Ne,← map_zero (inc U)]
  exact (inc_inj _).ne hx
def extend {φ : U →+* V} (h : Function.Injective φ) : FractionRing U →+* FractionRing V :=
  IsFractionRing.lift (g:=(inc V).comp φ) ((inc_inj V).comp h)
lemma extend_inc {φ : U →+* V} (h : Function.Injective φ) (x : U) :
    extend h (inc U x) = inc V (φ x) :=
  IsFractionRing.lift_algebraMap _ _
lemma get_fraction (x : FractionRing U) : ∃ a b : U, b ≠ 0 ∧ inc U a / inc U b = x := by
  obtain ⟨a,b,hb,h⟩ := IsFractionRing.div_surjective U x
  exact ⟨a,b,nonZeroDivisors.ne_zero hb,h⟩
end
def holRing : Subalgebra ℂ (ℍ → ℂ) := {
  carrier := {f | MDiff f}
  algebraMap_mem' _ := mdifferentiable_const
  , add_mem' := fun {_ _} a b => MDifferentiable.add a b
  mul_mem' := fun {_ _} a b => MDifferentiable.mul a b
}
abbrev H := ↥holRing
abbrev Mer := FractionRing H
def keep {f : ℍ → ℂ} (hf : MDiff f) : H := ⟨f,hf⟩
def evalH (τ : ℍ) : H →ₐ[ℂ] ℂ := (Pi.evalAlgHom ℂ (fun _ : ℍ => ℂ) τ).comp holRing.val
lemma keep_eval {f : ℍ → ℂ} (hf : MDiff f) (τ : ℍ) : evalH τ (keep hf) = f τ := rfl
lemma holo (h : H) : MDiff (fun τ => evalH τ h) := h.property
lemma eval_ext {h g : H} (he : ∀ τ, evalH τ h = evalH τ g) : h = g :=
  Subtype.ext (funext he)
instance : IsDomain H := by
  have : NoZeroDivisors H := ⟨by
    intro u v h
    have hh : (fun τ => evalH τ u) * (fun τ => evalH τ v) = 0 := by
      funext τ
      simp only [Pi.mul_apply,← map_mul,h,map_zero,Pi.zero_apply]
    exact ((UpperHalfPlane.mul_eq_zero_iff (holo u) (holo v)).mp hh).imp
      (fun e => Subtype.ext e) (fun e => Subtype.ext e)⟩
  exact NoZeroDivisors.to_isDomain _
def holEmbed : R →+* H := (Subalgebra.inclusion
  (show weakRing ≤ holRing from fun _ hx => Weak.hol hx)).toRingHom
lemma embed_inj : Function.Injective holEmbed :=
  fun _ _ h => Subtype.ext (congrArg (fun z : H => z.val) h)
lemma eval_embed (τ : ℍ) (u : R) : evalH τ (holEmbed u) = atPoint τ u := rfl
def ambient : E →+* Mer := extend embed_inj
lemma ambient_lift (u : R) : ambient (liftR u) = inc H (holEmbed u) := extend_inc embed_inj u
end GLPrime.ModularField
end
end
-- World.Cusp
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
open Eisen.Coeff
variable {h g' : H} {s t : Mer} [NeZero N]
variable {F G : (PowerSeries ℂ)}
def Regular (N : ℕ) (h : H) : Prop :=
  Clean N h.val ∧ ∀ τ : ℍ, h.val ((N:ℝ) +ᵥ τ) = h.val τ
lemma reg_const (N : ℕ) [NeZero N] (z : ℂ) : Regular N (algebraMap ℂ H z) :=
  ⟨clean_const z,fun _ => rfl⟩
omit [NeZero N] in
lemma Regular.add (hf : Regular N h) (hg : Regular N g') : Regular N (h+g') :=
  ⟨hf.1.add hg.1,fun τ => congrArg₂ (·+·) (hf.2 τ) (hg.2 τ)⟩
omit [NeZero N] in
lemma Regular.mul (hf : Regular N h) (hg : Regular N g') : Regular N (h*g') :=
  ⟨hf.1.mul hg.1,fun τ => congrArg₂ (·*·) (hf.2 τ) (hg.2 τ)⟩
lemma Regular.series (hr : Regular N h) :
    SeriesAt h.val (qExpansion N h.val) N := by
  obtain ⟨_,hh,x,hx⟩ := hr.1
  exact UpperHalfPlane.hasSum_qExpansion width_pos (periodic_comp_ofComplex hr.2)
    hh (Registry.limit_bdd hx)
lemma Regular.of_series (hf : SeriesAt h.val F N) : Regular N h := by
  have per : ∀ τ : ℍ, h.val ((N:ℝ) +ᵥ τ) = h.val τ := by
    intro τ
    have hp := hf ((N:ℝ) +ᵥ τ)
    have he : Function.Periodic.qParam N (((N:ℝ) +ᵥ τ : ℍ):ℂ) =
        Function.Periodic.qParam N τ := Registry.qt_period τ
    simp_rw [he] at hp
    exact hp.unique (hf τ)
  have hs := UpperHalfPlane.tendsto_atImInfty_of_hasSum_qExpansion width_pos hf
  exact ⟨⟨UpperHalfPlane.analyticAt_cuspFunction_zero width_pos (periodic_comp_ofComplex per)
    (holo h) (Registry.limit_bdd hs),holo h,_,hs⟩,per⟩
lemma series_unique (hf : SeriesAt h.val F N) : F = qExpansion N h.val :=
  PowerSeries.ext fun n =>
    @qExpansion_coeff_unique (ℍ → ℂ) ⟨id, Function.injective_id⟩ N _ _
      width_pos (Regular.of_series hf).1.1 hf n
def regularRing (N : ℕ) [NeZero N] : Subalgebra ℂ H := {
  carrier := {h | Regular N h}
  algebraMap_mem' := reg_const N
  , add_mem' := Regular.add
  mul_mem' := Regular.mul
}
abbrev ExpRing (N : ℕ) [NeZero N] := ↥(regularRing N)
def extract (N : ℕ) [NeZero N] : ExpRing N →+* (PowerSeries ℂ) where
  toFun h := qExpansion N h.val.val
  map_zero' := UpperHalfPlane.qExpansion_zero _
  map_one' := UpperHalfPlane.qExpansion_one _
  map_add' h g := UpperHalfPlane.qExpansion_add
    (show Regular N h.val from h.property).1.1 (show Regular N g.val from g.property).1.1
  map_mul' h g := UpperHalfPlane.qExpansion_mul
    (show Regular N h.val from h.property).1.1 (show Regular N g.val from g.property).1.1
lemma extract_inj (N : ℕ) [NeZero N] : Function.Injective (extract N) := by
  intro h g he
  have hh : SeriesAt h.val.val (extract N h) N := Regular.series h.property
  have hg : SeriesAt g.val.val (extract N g) N := Regular.series g.property
  rw [he] at hh
  exact Subtype.ext (Subtype.ext (funext fun τ => (hh τ).unique (hg τ)))
end GLPrime.ModularField
end
end
-- World.Chart
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
open Eisen.Coeff
variable {h g' : H} {s t : Mer} [NeZero N]
variable {F G : (PowerSeries ℂ)}
abbrev PField := FractionRing (PowerSeries ℂ)
def regVal (N : ℕ) [NeZero N] : ExpRing N →+* H :=
  (regularRing N).val.toRingHom
lemma regVal_inj (N : ℕ) [NeZero N] : Function.Injective (regVal N) :=
  fun _ _ e => Subtype.ext e
def merVal (N : ℕ) [NeZero N] : FractionRing (ExpRing N) →+* Mer :=
  extend (regVal_inj N)
def formVal (N : ℕ) [NeZero N] : FractionRing (ExpRing N) →+* PField :=
  extend (extract_inj N)
def Chart (N : ℕ) [NeZero N] (s : Mer) (X : PField) :=
  ∃ d, merVal N d = s ∧ formVal N d = X
variable {X Y Z : PField}
namespace Chart
lemma series (hf : SeriesAt h.val F N) : Chart N (inc H h) (inc (PowerSeries ℂ) F) := by
  let a : ExpRing N := ⟨h,Regular.of_series hf⟩
  refine ⟨inc _ a,extend_inc (regVal_inj N) a,?_⟩
  rw [formVal,extend_inc,series_unique hf]
  rfl
lemma cancel (hx : Chart N s X) (hy : Chart N t Y) : s = t ↔ X = Y := by
  obtain ⟨u,rfl,rfl⟩ := hx
  obtain ⟨v,rfl,rfl⟩ := hy
  rw [(merVal N).injective.eq_iff,(formVal N).injective.eq_iff]
set_option synthInstance.maxHeartbeats 85000 in
lemma add (hx : Chart N s X) (hy : Chart N t Y) : Chart N (s+t) (X+Y) := by
  obtain ⟨u,rfl,rfl⟩ := hx
  obtain ⟨v,rfl,rfl⟩ := hy
  exact ⟨u+v,map_add _ _ _,map_add _ _ _⟩
lemma mul (hx : Chart N s X) (hy : Chart N t Y) : Chart N (s*t) (X*Y) := by
  obtain ⟨u,rfl,rfl⟩ := hx
  obtain ⟨v,rfl,rfl⟩ := hy
  exact ⟨u*v,map_mul _ _ _,map_mul _ _ _⟩
lemma inv (hx : Chart N s X) : Chart N s⁻¹ X⁻¹ := by
  obtain ⟨u,rfl,rfl⟩ := hx
  exact ⟨u⁻¹,map_inv₀ _ _,map_inv₀ _ _⟩
set_option synthInstance.maxHeartbeats 85000 in
lemma neg (hx : Chart N s X) : Chart N (-s) (-X) := by
  obtain ⟨u,rfl,rfl⟩ := hx
  exact ⟨-u,map_neg _ _,map_neg _ _⟩
lemma div (hx : Chart N s X) (hy : Chart N t Y) : Chart N (s/t) (X/Y) := by
  rw [div_eq_mul_inv,div_eq_mul_inv];exact hx.mul hy.inv
lemma pow (hx : Chart N s X) (d : ℕ) : Chart N (s^d) (X^d) := by
  obtain ⟨u,rfl,rfl⟩ := hx
  exact ⟨u^d,map_pow _ _ _,map_pow _ _ _⟩
set_option synthInstance.maxHeartbeats 85000 in
lemma zero : Chart N 0 0 := ⟨0,map_zero _,map_zero _⟩
lemma one : Chart N 1 1 := ⟨1,map_one _,map_one _⟩
lemma ind {P : Mer → PField → Prop} (hx : Chart N s X)
    (basic : ∀ h : H, ∀ F : (PowerSeries ℂ), SeriesAt h.val F N → P (inc H h) (inc (PowerSeries ℂ) F))
    (combine : ∀ s t X Y, P s X → P t Y → P (s/t) (X/Y)) : P s X := by
  obtain ⟨u,rfl,rfl⟩ := hx
  obtain ⟨x,y,_,rfl⟩ := get_fraction u
  simp only [merVal,formVal,map_div₀,extend_inc]
  apply combine
  · exact basic _ _ (Regular.series x.property)
  exact basic _ _ (Regular.series y.property)
end Chart
end GLPrime.ModularField
end
end
-- World.BaseExp
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
open Eisen.Coeff
variable {h g' : H} {s t : Mer} [NeZero N]
variable {F G : (PowerSeries ℂ)}
variable {X Y Z : PField}
def fourH := keep Registry.Level.four.hol
def sixH := keep Registry.Level.six.hol
def deltaH := keep Registry.Level.delta.hol
def basicExp (N : ℕ) [NeZero N] (f : ℍ → ℂ) :=
  inc (PowerSeries ℂ) (PowerSeries.expand N (NeZero.ne N) (qExpansion 1 f))
def fourQ (N : ℕ) [NeZero N] := basicExp N E₄
def sixQ (N : ℕ) [NeZero N] := basicExp N E₆
def deltaQ (N : ℕ) [NeZero N] := (fourQ N ^ 3 - sixQ N ^ 2) / 1728
def constQ (z : ℂ) := inc (PowerSeries ℂ) (PowerSeries.C z)
def jQ (N : ℕ) [NeZero N] := fourQ N ^ 3 / deltaQ N
def genQ (α : Fin 2 → ZMod N) := inc (PowerSeries ℂ) (arithmetic α) / deltaQ N
lemma Chart.sub (hx : Chart N s X) (hy : Chart N t Y) : Chart N (s-t) (X-Y) := by
  simp only [sub_eq_add_neg];exact hx.add hy.neg
lemma Chart.nat (n : ℕ) : Chart N n n := by
  induction n with
  | zero => simp only [Nat.cast_zero]; exact zero
  | succ n ih => simp only [Nat.cast_succ];exact ih.add one
lemma constChart (N : ℕ) [NeZero N] (z : ℂ) :
    Chart N (ambient (algebraMap ℂ E z)) (constQ z) := by
  rw [IsScalarTower.algebraMap_apply ℂ R E,ambient_lift]
  apply Chart.series
  intro τ
  convert hasSum_ite_eq (0:ℕ) z using 1
  funext n
  by_cases hn : n = 0 <;> simp [PowerSeries.coeff_C,hn]
  rfl
lemma basicChart (N : ℕ) [NeZero N] (f : ModularForm 𝒮ℒ l) :
    Chart N (inc H (keep f.holo')) (basicExp N f) := by
  apply Chart.series
  apply expand_series
  intro τ
  simpa only [Nat.cast_one,smul_eq_mul] using!
    ModularForm.hasSum_qExpansion f one_pos one_mem_strictPeriods_SL τ
lemma fourChart (N : ℕ) [NeZero N] : Chart N (inc H fourH) (fourQ N) :=
  basicChart N E₄
lemma sixChart (N : ℕ) [NeZero N] : Chart N (inc H sixH) (sixQ N) :=
  basicChart N E₆
lemma delta_eq : deltaH * 1728 = fourH^3 - sixH^2 := by
  apply eval_ext
  intro τ
  rw [map_mul,map_ofNat,map_sub,map_pow,map_pow,deltaH,fourH,sixH,
    keep_eval,keep_eval,keep_eval,discriminant_eq_E₄_cube_sub_E₆_sq]
  exact div_mul_cancel₀ _ (by norm_num)
lemma deltaChart (N : ℕ) [NeZero N] : Chart N (inc H deltaH) (deltaQ N) := by
  have hd : inc H deltaH = (inc H fourH^3 - inc H sixH^2) / 1728 := by
    rw [eq_div_iff (by norm_num),← map_pow,← map_pow,← map_sub,← delta_eq,map_mul,map_ofNat]
  rw [hd]
  exact (((fourChart N).pow 3).sub ((sixChart N).pow 2)).div (by
    simpa only [Nat.cast_ofNat] using (Chart.nat (N:=N) 1728))
lemma delta_ne : deltaH ≠ 0 := by
  intro h
  obtain ⟨τ⟩ := (inferInstance : Nonempty ℍ)
  have he := congrArg (evalH τ) h
  rw [deltaH,keep_eval,map_zero] at he
  exact discriminant_ne_zero τ he
end GLPrime.ModularField
end
end
-- World.Quotients
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
open Eisen.Coeff
variable {h g' : H} {s t : Mer} [NeZero N]
variable {F G : (PowerSeries ℂ)}
variable {X Y Z : PField}
variable {α β : Fin 2 → ZMod N}
lemma jChart (N : ℕ) [NeZero N] : Chart N (ambient (liftR j)) (jQ N) := by
  have hh : holEmbed j * deltaH = fourH ^ 3 := by
    apply eval_ext
    intro τ
    rw [map_mul,map_pow,eval_embed,j_at,deltaH,fourH,keep_eval,keep_eval,invariant]
    rw [mul_assoc,inv_mul_cancel₀ (discriminant_ne_zero _),mul_one]
  have h : ambient (liftR j) = inc H fourH ^ 3 / inc H deltaH := by
    rw [ambient_lift,eq_div_iff (inc_ne delta_ne),← map_mul,hh,map_pow]
  rw [h]
  exact ((fourChart N).pow 3).div (deltaChart N)
lemma genChart (ha : α 0 ≠ 0) : Chart N (ambient (gen α)) (genQ α) := by
  have hh : holEmbed (genR α) * deltaH = keep (normalized_hol α) := by
    apply eval_ext
    intro τ
    rw [map_mul,eval_embed,genR_at,deltaH,keep_eval,keep_eval,stamp,
      div_mul_cancel₀ _ (discriminant_ne_zero τ)]
  have h : ambient (gen α) = inc H (keep (normalized_hol α)) / inc H deltaH := by
    rw [gen,ambient_lift,eq_div_iff (inc_ne delta_ne),← map_mul,hh]
  rw [h]
  exact (Chart.series (h:=keep (normalized_hol α)) (normalized_sum ha)).div (deltaChart N)
def expressed (N : ℕ) [NeZero N] : Subfield E := {
  carrier := {a | ∃ x, Chart N (ambient a) x}
  one_mem' := ⟨_,by rw [map_one];exact Chart.one⟩
  zero_mem' := ⟨_,by rw [map_zero];exact Chart.zero⟩
  inv_mem' := by
    rintro a ⟨x,h⟩;exact ⟨_,by rw [map_inv₀];exact h.inv⟩
  neg_mem' := by
    rintro a ⟨x,h⟩;exact ⟨_,by rw [map_neg];exact h.neg⟩
  , add_mem' := by
    rintro a b ⟨x,h⟩ ⟨y,g⟩;exact ⟨_,by rw [map_add];exact h.add g⟩
  mul_mem' := by
    rintro a b ⟨x,h⟩ ⟨y,g⟩;exact ⟨_,by rw [map_mul];exact h.mul g⟩
}
lemma expression (hN : 4 ≤ N) (ha : a ∈ principal N) :
    ∃ X, Chart N (ambient a) X :=
  principal_generated (S:=expressed N) hN (fun z => ⟨_,constChart N z⟩) ⟨_,jChart N⟩
    (fun _ h => ⟨_,genChart h⟩) ha
end GLPrime.ModularField
end
end
-- World.Cyclotomic
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
open Eisen.Coeff
variable {h g' : H} {s t : Mer} [NeZero N]
variable {F G : (PowerSeries ℂ)}
variable {X Y Z : PField}
variable {α β : Fin 2 → ZMod N} {σ ρ : ℂ ≃+* ℂ} {d' : ZMod N}
open Registry (omegaN omega_primitive omega_ne)
def Multiplier (σ : ℂ ≃+* ℂ) (d : ZMod N) := ∀ x : ZMod N, σ (phase x) = phase (x*d)
lemma phase_cast (N : ℕ) [NeZero N] (m : ℕ) : phase (m:ZMod N) = omegaN N ^ m := by
  have h : omegaN N ^ (((m:ZMod N).val):ℤ) = omegaN N ^ (m:ℤ) :=
    (Registry.omega_iff _ _).mpr (by rw [Int.cast_natCast,Int.cast_natCast,
      ZMod.natCast_zmod_val])
  rwa [zpow_natCast,zpow_natCast] at h
lemma multiplier_exists (N : ℕ) [NeZero N] (σ : ℂ ≃+* ℂ) :
    ∃ d : ZMod N, Multiplier σ d := by
  obtain ⟨i,_,hi⟩ := (omega_primitive N).eq_pow_of_pow_eq_one
    (show σ (omegaN N) ^ N = 1 by rw [← map_pow,(omega_primitive N).pow_eq_one,map_one])
  refine ⟨i,fun x => ?_⟩
  rw [show x*(i:ZMod N) = (↑(i*x.val):ZMod N) by
      rw [Nat.cast_mul,ZMod.natCast_zmod_val,mul_comm],phase_cast,phase,map_pow,← hi,pow_mul]
lemma Multiplier.unit (h : Multiplier σ d') : IsUnit d' := by
  have hi : Function.Injective (fun a : ZMod N => a*d') := by
    intro a b he
    apply phase_inj
    apply σ.injective
    change a*d' = b*d' at he
    rw [h a,h b,he]
  obtain ⟨x,hx⟩ := (Finite.injective_iff_surjective.mp hi) 1
  exact IsUnit.of_mul_eq_one _ (by rw [mul_comm];exact hx)
def scaleRow (d : ZMod N) (α : Fin 2 → ZMod N) : Fin 2 → ZMod N :=
  ![α 0,α 1*d]
omit [NeZero N] in
lemma scale_neg (d : ZMod N) (α : Fin 2 → ZMod N) :
    scaleRow d (-α) = -scaleRow d α := by
  funext i;fin_cases i <;> simp [scaleRow]
omit [NeZero N] in
lemma scale_first (d : ZMod N) (α : Fin 2 → ZMod N) : scaleRow d α 0 = α 0 := rfl
omit [NeZero N] in
lemma scale_leg (h : Multiplier σ d') (α : Fin 2 → ZMod N) (m n : ℕ) :
    σ (leg α m n) = leg (scaleRow d' α) m n := by
  simp [leg,scaleRow,apply_ite σ,h (α 1)]
omit [NeZero N] in
lemma scale_charge (h : Multiplier σ d') (α : Fin 2 → ZMod N) (n : ℕ) :
    σ (charge α n) = charge (scaleRow d' α) n := by
  simp only [charge,map_sum,scale_leg h]
omit [NeZero N] in
lemma scale_arithmetic (h : Multiplier σ d') (α : Fin 2 → ZMod N) :
    PowerSeries.map σ.toRingHom (arithmetic α) = arithmetic (scaleRow d' α) := by
  ext n
  simp only [PowerSeries.coeff_map,RingEquiv.toRingHom_eq_coe,RingEquiv.coe_toRingHom,
    arithmetic,PowerSeries.coeff_mk,map_add,scale_charge h,scale_neg]
end GLPrime.ModularField
end
end
-- World.PowerAction
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
open Eisen.Coeff
variable {h g' : H} {s t : Mer} [NeZero N]
variable {F G : (PowerSeries ℂ)}
variable {X Y Z : PField}
variable {α β : Fin 2 → ZMod N} {σ ρ : ℂ ≃+* ℂ} {d' : ZMod N}
open Registry (omegaN omega_primitive omega_ne)
def qAct (σ : ℂ ≃+* ℂ) : PField →+* PField :=
  extend (PowerSeries.map_injective σ.toRingHom σ.injective)
lemma qAct_inc (σ : ℂ ≃+* ℂ) (F : (PowerSeries ℂ)) :
    qAct σ (inc (PowerSeries ℂ) F) = inc (PowerSeries ℂ) (PowerSeries.map σ.toRingHom F) := extend_inc _ _
lemma qAct_one (X : PField) : qAct 1 X = X := by
  obtain ⟨u,v,_,rfl⟩ := get_fraction X
  have h (f : (PowerSeries ℂ)) : PowerSeries.map (1 : ℂ ≃+* ℂ).toRingHom f = f := by
    ext n;rw [PowerSeries.coeff_map];rfl
  rw [map_div₀,qAct_inc,qAct_inc,h,h]
lemma qAct_mul (σ ρ : ℂ ≃+* ℂ) (X : PField) :
    qAct (σ*ρ) X = qAct σ (qAct ρ X) := by
  obtain ⟨u,v,_,rfl⟩ := get_fraction X
  have h (f : (PowerSeries ℂ)) : PowerSeries.map (σ*ρ).toRingHom f =
      PowerSeries.map σ.toRingHom (PowerSeries.map ρ.toRingHom f) := by
    ext n;rw [PowerSeries.coeff_map,PowerSeries.coeff_map,PowerSeries.coeff_map];rfl
  simp only [map_div₀,qAct_inc,h]
lemma qAct_const (σ : ℂ ≃+* ℂ) (z : ℂ) : qAct σ (constQ z) = constQ (σ z) := by
  rw [constQ,qAct_inc,PowerSeries.map_C];rfl
lemma qAct_basic (N : ℕ) [NeZero N] (σ : ℂ ≃+* ℂ) (hk : 3 ≤ k) (he : Even k) :
    qAct σ (basicExp N (ModularForm.E hk)) = basicExp N (ModularForm.E hk) := by
  have hf : PowerSeries.map σ.toRingHom (qExpansion 1 (ModularForm.E hk)) =
      qExpansion 1 (ModularForm.E hk) := by
    ext m
    rw [PowerSeries.coeff_map,EisensteinSeries.E_qExpansion_coeff hk he]
    split <;> simp [map_ofNat]
  rw [basicExp,qAct_inc,PowerSeries.map_expand,hf]
lemma qAct_four (N : ℕ) [NeZero N] (σ : ℂ ≃+* ℂ) : qAct σ (fourQ N) = fourQ N :=
  qAct_basic N σ (k:=4) (by decide) (by decide)
lemma qAct_six (N : ℕ) [NeZero N] (σ : ℂ ≃+* ℂ) : qAct σ (sixQ N) = sixQ N :=
  qAct_basic N σ (k:=6) (by decide) (by decide)
lemma qAct_delta (N : ℕ) [NeZero N] (σ : ℂ ≃+* ℂ) : qAct σ (deltaQ N) = deltaQ N := by
  rw [deltaQ,map_div₀,map_sub,map_pow,map_pow,map_ofNat,qAct_four,qAct_six]
lemma qAct_j (N : ℕ) [NeZero N] (σ : ℂ ≃+* ℂ) : qAct σ (jQ N) = jQ N := by
  rw [jQ,map_div₀,map_pow,qAct_four,qAct_delta]
lemma qAct_gen (h : Multiplier σ d') (α : Fin 2 → ZMod N) :
    qAct σ (genQ α) = genQ (scaleRow d' α) := by
  rw [genQ,map_div₀,qAct_delta,qAct_inc,scale_arithmetic h];rfl
end GLPrime.ModularField
end
end
-- World.Shift
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
open Eisen.Coeff
variable {h g' : H} {s t : Mer} [NeZero N]
variable {F G : (PowerSeries ℂ)}
variable {X Y Z : PField}
variable {α β : Fin 2 → ZMod N} {σ ρ : ℂ ≃+* ℂ} {d' : ZMod N}
open Registry (omegaN omega_primitive omega_ne)
variable {a' b' c' : E}
def Shift (N : ℕ) [NeZero N] (σ : ℂ ≃+* ℂ) (a b : E) :=
  ∃ X, Chart N (ambient a) X ∧ Chart N (ambient b) (qAct σ X)
namespace Shift
lemma transforms (h : Shift N σ a b) (hx : Chart N (ambient a) X) :
    Chart N (ambient b) (qAct σ X) := by
  obtain ⟨_,ht,he⟩ := h
  rwa [(hx.cancel ht).mp rfl]
lemma unique (h : Shift N σ a b) (g : Shift N σ a c) : b = c := by
  obtain ⟨_,ht,he⟩ := h
  exact ambient.injective ((he.cancel (g.transforms ht)).mpr rfl)
lemma comp (h : Shift N σ a b) (g : Shift N ρ b c) : Shift N (ρ*σ) a c := by
  obtain ⟨X,hx,hy⟩ := h
  exact ⟨X,hx,by rw [qAct_mul];exact g.transforms hy⟩
lemma symm (h : Shift N σ a b) : Shift N σ⁻¹ b a := by
  obtain ⟨X,hx,hy⟩ := h
  exact ⟨_,hy,by rw [← qAct_mul,inv_mul_cancel,qAct_one];exact hx⟩
lemma zero : Shift N σ 0 0 := by
  unfold Shift
  rw [map_zero]
  exact ⟨0,Chart.zero,by rw [map_zero];exact Chart.zero⟩
lemma one : Shift N σ 1 1 := by
  unfold Shift
  rw [map_one]
  exact ⟨1,Chart.one,by rw [map_one];exact Chart.one⟩
lemma add (h : Shift N σ a a') (g : Shift N σ b b') : Shift N σ (a+b) (a'+b') := by
  obtain ⟨X,hx,hy⟩ := h
  obtain ⟨Y,ha,hb⟩ := g
  exact ⟨X+Y,by rw [map_add];exact hx.add ha,by rw [map_add,map_add];exact hy.add hb⟩
lemma mul (h : Shift N σ a a') (g : Shift N σ b b') : Shift N σ (a*b) (a'*b') := by
  obtain ⟨X,hx,hy⟩ := h
  obtain ⟨Y,ha,hb⟩ := g
  exact ⟨X*Y,by rw [map_mul];exact hx.mul ha,by rw [map_mul,map_mul];exact hy.mul hb⟩
lemma inv (h : Shift N σ a b) : Shift N σ a⁻¹ b⁻¹ := by
  obtain ⟨X,hx,hy⟩ := h
  exact ⟨X⁻¹,by rw [map_inv₀];exact hx.inv,by rw [map_inv₀,map_inv₀];exact hy.inv⟩
lemma neg (h : Shift N σ a b) : Shift N σ (-a) (-b) := by
  obtain ⟨X,hx,hy⟩ := h
  exact ⟨-X,by rw [map_neg];exact hx.neg,by rw [map_neg,map_neg];exact hy.neg⟩
lemma pow (h : Shift N σ a b) (m : ℕ) : Shift N σ (a^m) (b^m) := by
  obtain ⟨X,hx,hy⟩ := h
  exact ⟨X^m,by rw [map_pow];exact hx.pow _,by rw [map_pow,map_pow];exact hy.pow _⟩
lemma const (N : ℕ) [NeZero N] (σ : ℂ ≃+* ℂ) (z : ℂ) :
    Shift N σ (algebraMap ℂ E z) (algebraMap ℂ E (σ z)) :=
  ⟨_,constChart N z,by rw [qAct_const];exact constChart _ _⟩
lemma invariant (N : ℕ) [NeZero N] (σ : ℂ ≃+* ℂ) : Shift N σ (liftR j) (liftR j) :=
  ⟨_,jChart N,by rw [qAct_j];exact jChart N⟩
lemma scale (hd : Multiplier σ d') (ha : α 0 ≠ 0) :
    Shift N σ (gen α) (gen (scaleRow d' α)) :=
  ⟨_,genChart ha,by rw [qAct_gen hd];exact genChart (by rw [scale_first];exact ha)⟩
end Shift
end GLPrime.ModularField
end
end
-- World.Respect
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
open Eisen.Coeff
variable {h g' : H} {s t : Mer} [NeZero N]
variable {F G : (PowerSeries ℂ)}
variable {X Y Z : PField}
variable {α β : Fin 2 → ZMod N} {σ ρ : ℂ ≃+* ℂ} {d' : ZMod N}
open Registry (omegaN omega_primitive omega_ne)
variable {a' b' c' : E}
def compatible (N : ℕ) [NeZero N] (σ : ℂ ≃+* ℂ) (A B : DM.SL) : Subfield E := {
  carrier := {a | ∃ b ∈ principal N, Shift N σ a b ∧ Shift N σ (act A a) (act B b)}
  zero_mem' := ⟨0,zero_mem _,Shift.zero,by rw [map_zero,map_zero];exact Shift.zero⟩
  one_mem' := ⟨1,one_mem _,Shift.one,by rw [map_one,map_one];exact Shift.one⟩
  , add_mem' := by
    rintro a c ⟨b,hb,h,x⟩ ⟨d,hd,g,y⟩
    exact ⟨_,(principal N).add_mem hb hd,h.add g,by rw [map_add,map_add];exact x.add y⟩
  mul_mem' := by
    rintro a c ⟨b,hb,h,x⟩ ⟨d,hd,g,y⟩
    exact ⟨_,(principal N).mul_mem hb hd,h.mul g,by rw [map_mul,map_mul];exact x.mul y⟩
  neg_mem' := by
    rintro a ⟨b,hb,h,x⟩
    exact ⟨_,(principal N).neg_mem hb,h.neg,by rw [map_neg,map_neg];exact x.neg⟩
  inv_mem' := by
    rintro a ⟨b,hb,h,x⟩
    exact ⟨_,(principal N).inv_mem hb,h.inv,by rw [map_inv₀,map_inv₀];exact x.inv⟩
}
def Relates (A B : DM.SL) (d : ZMod N) :=
  ∀ α : Fin 2 → ZMod N, α 0 ≠ 0 → rotate A⁻¹ α 0 ≠ 0 ∧
    rotate B⁻¹ (scaleRow d α) = scaleRow d (rotate A⁻¹ α)
lemma compatible_all (hN : 4 ≤ N) (h : Multiplier σ d') (hr : Relates A B d') :
    principal N ≤ compatible N σ A B := by
  apply principal_generated hN
  · intro z
    exact ⟨_,full_le _ (full_c _),Shift.const N σ z,by rw [act_c,act_c]; exact Shift.const N σ z⟩
  · exact ⟨_,full_le _ full_j,Shift.invariant N σ,by
      rw [full_iff.mp full_j A,full_iff.mp full_j B]; exact Shift.invariant N σ⟩
  intro α ha
  obtain ⟨hf,hg⟩ := hr α ha
  exact ⟨_,gen_mem _,Shift.scale h ha,by rw [act_gen,act_gen,hg];exact Shift.scale h hf⟩
lemma transport (hN : 4 ≤ N) (σ : ℂ ≃+* ℂ) (ha : a ∈ principal N) :
    ∃ b ∈ principal N, Shift N σ a b := by
  obtain ⟨d,hd⟩ := multiplier_exists N σ
  have he : Relates 1 1 d := by
    intro α h
    rw [inv_one,rotate_one,rotate_one]
    exact ⟨h,rfl⟩
  obtain ⟨b,hb,h,_⟩ := compatible_all hN hd he ha
  exact ⟨b,hb,h⟩
lemma Shift.action (hs : Shift N σ a b) (hN : 4 ≤ N) (h : Multiplier σ d')
    (hr : Relates A B d') (ha : a ∈ principal N) :
    Shift N σ (act A a) (act B b) := by
  obtain ⟨c,_,hc,he⟩ := compatible_all hN h hr ha
  rwa [hs.unique hc]
end GLPrime.ModularField
end
end
-- World.Triangular
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
open Eisen.Coeff
variable {h g' : H} {s t : Mer} [NeZero N]
variable {F G : (PowerSeries ℂ)}
variable {X Y Z : PField}
variable {α β : Fin 2 → ZMod N} {σ ρ : ℂ ≃+* ℂ} {d' : ZMod N}
open Registry (omegaN omega_primitive omega_ne)
variable {a' b' c' : E}
lemma triangle (hd : IsUnit d') (hB : B ∈ Gamma0 N) :
    ∃ t : ℤ, Relates (B * (trans t)⁻¹) B d' := by
  let U := DM.reduce N B⁻¹
  have hz : U 1 0 = 0 := Gamma0_mem.mp ((Gamma0 N).inv_mem hB)
  have hu := U.property
  rw [Matrix.det_fin_two,hz,mul_zero,sub_zero] at hu
  let x := U 0 1 * (d'⁻¹-1) * U 0 0
  let t : ℤ := x.val
  have ht : (t:ZMod N) = x := by simp [t]
  have he : (U 0 1 + x * U 1 1) * d' = U 0 1 := by
    unfold x
    rw [mul_assoc (U 0 1 * _),hu,mul_one]
    linear_combination U 0 1 * ZMod.inv_mul_of_unit d' hd
  have hi : ∀ i j : Fin 2, DM.reduce N (trans t * B⁻¹) i j =
      ((!![1,x;0,1] : Matrix (Fin 2) (Fin 2) (ZMod N)) * U.val) i j := by
    intro i j
    have hp : (DM.reduce N (trans t)).val = !![1,x;0,1] := by
      ext i j
      rw [DM.reduce_apply]
      fin_cases i <;> fin_cases j <;> simp [DM.trans_eq,ht]
    rw [map_mul];change ((DM.reduce N (trans t)).val * U.val) i j = _
    rw [hp]
  refine ⟨t,fun α ha => ?_⟩
  rw [mul_inv_rev,inv_inv]
  have h₁ (r : Fin 2 → ZMod N) (j : Fin 2) : rotate B⁻¹ r j =
      r 0 * U 0 j + r 1 * U 1 j := by simp [rotate,Matrix.vecMul,dotProduct,Fin.sum_univ_two,U]
  have h₂ (j : Fin 2) : rotate (trans t * B⁻¹) α j =
      α 0 * (U 0 j + x * U 1 j) + α 1 * U 1 j := by
    simp only [rotate,Matrix.vecMul,dotProduct,Fin.sum_univ_two]
    rw [hi,hi]
    simp [Matrix.mul_apply,Fin.sum_univ_two]
  have hn : α 0 * U 0 0 ≠ 0 := by
    intro h0
    apply ha
    simpa [mul_assoc,hu] using congrArg (· * U 1 1) h0
  constructor
  · simpa only [h₂,hz,mul_zero,add_zero] using hn
  funext j
  rw [h₁]
  fin_cases j
  · simp [scaleRow,h₂,hz]
  change α 0 * U 0 1 + α 1 * d' * U 1 1 = rotate (trans t * B⁻¹) α 1 * d'
  rw [h₂]
  linear_combination -(α 0) * he
end GLPrime.ModularField
end
end
-- World.Diamond
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
open Eisen.Coeff
variable {h g' : H} {s t : Mer} [NeZero N]
variable {F G : (PowerSeries ℂ)}
variable {X Y Z : PField}
variable {α β : Fin 2 → ZMod N} {σ ρ : ℂ ≃+* ℂ} {d' : ZMod N}
open Registry (omegaN omega_primitive omega_ne)
variable {a' b' c' : E}
def fixedField (U : Subgroup DM.SL) : Subfield E := {
  carrier := {a | ∀ A ∈ U, act A a = a}
  zero_mem' := fun _ _ => map_zero _
  one_mem' := fun _ _ => map_one _
  inv_mem' := by
    intro a ha A h
    rw [map_inv₀,ha A h]
  , add_mem' := by
    intro a b ha hb A h
    rw [map_add,ha A h,hb A h]
  neg_mem' := by
    intro a ha A h
    rw [map_neg,ha A h]
  mul_mem' := by
    intro a b ha hb A h
    rw [map_mul,ha A h,hb A h]
}
abbrev column (N : ℕ) := fixedField (Gamma1 N)
omit [NeZero N] in
lemma column_le (N : ℕ) : column N ≤ principal N := by
  intro a h A hA
  apply h
  have hv : A ∈ Gamma N := Gamma_mem'.mpr (congrArg Subtype.val hA)
  obtain ⟨u,_,v,w⟩ := Gamma_mem.mp hv
  exact (Gamma1_mem N A).mpr ⟨u,w,v⟩
omit [NeZero N] in
lemma trans_in (N : ℕ) (t : ℤ) : trans t ∈ Gamma1 N := by
  simp [Gamma1_mem,DM.trans_eq]
lemma Shift.diamond (hs : Shift N σ a b) (hN : 4 ≤ N)
    (ha : a ∈ column N) (hB : B ∈ Gamma0 N) : Shift N σ (act B a) (act B b) := by
  obtain ⟨d,hd⟩ := multiplier_exists N σ
  obtain ⟨t,ht⟩ := triangle hd.unit hB
  have h := hs.action hN hd ht (column_le N ha)
  have he : act (B * (trans t)⁻¹) a = act B a := by
    rw [map_mul]
    change act B (act _ a) = _
    rw [ha _ ((Gamma1 N).inv_mem (trans_in _ _))]
  rwa [he] at h
lemma Shift.column_mem (hs : Shift N σ a b) (hN : 4 ≤ N) (ha : a ∈ column N) :
    b ∈ column N := by
  intro B hB
  have h := hs.diamond hN ha (Gamma1_in_Gamma0 N hB)
  rw [ha B hB] at h
  exact h.unique hs
theorem column_transport (hN : 4 ≤ N) (σ : ℂ ≃+* ℂ) (ha : a ∈ column N) :
    ∃ b ∈ column N, Shift N σ a b := by
  obtain ⟨b,_,hb⟩ := transport hN σ (column_le _ ha)
  exact ⟨b,hb.column_mem hN ha,hb⟩
end GLPrime.ModularField
end
end
-- Peak.Free
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
variable {U : Subgroup DM.SL} {ζ ξ : ℍ} {q : ℕ}
open Registry (lattice lattice_inj)
lemma low (A : DM.SL) (ζ : ℍ) : lattice ζ (A.val 1) = denom A ζ := by
  rw [lattice,ModularGroup.denom_apply]
lemma high (A : DM.SL) (ζ : ℍ) : lattice ζ (A.val 0) = (↑(A • ζ):ℂ) * denom A ζ := by
  rw [← div_eq_iff (denom_ne_zero _ _),coe_specialLinearGroup_apply,ModularGroup.denom_apply,
    lattice]
  simp only [algebraMap_int_eq,Int.coe_castRingHom,Complex.ofReal_intCast]
lemma area (A : DM.SL) (ζ : ℍ) : (A • ζ).im * ‖denom A ζ‖^2 = ζ.im := by
  rw [ModularGroup.im_smul_eq_div_normSq,Complex.normSq_eq_norm_sq]
  exact div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr (denom_ne_zero _ _)))
lemma fixed_trace (h : A • ζ = ζ) :
    ((A 0 0+A 1 1 : ℤ):ℝ) = 2*(denom A ζ).re := by
  have hi := congrArg Complex.im (high A ζ)
  have hj := congrArg Complex.im (low A ζ)
  have hr := congrArg Complex.re (low A ζ)
  rw [h,mul_comm] at hi
  simp only [lattice,Complex.add_im,Complex.add_re,Complex.mul_im,Complex.mul_re,
    Complex.intCast_im,Complex.intCast_re,zero_mul,add_zero,sub_zero] at hi hj hr
  apply mul_right_cancel₀ ζ.im_pos.ne'
  rw [Int.cast_add]
  simp only [coe_im,coe_re] at hi hj hr
  linear_combination hi - ζ.re*hj + ζ.im*hr
lemma fixed_denom (hN : 5 ≤ N) (ha : A ∈ Gamma1 N) (h : A • ζ = ζ) :
    denom A ζ = 1 := by
  let t : ℤ := A 0 0 + A 1 1
  have he : (t:ZMod N) = 2 := by
    obtain ⟨h₁,h₂,_⟩ := (Gamma1_mem _ _).mp ha
    unfold t
    rw [Int.cast_add,h₁,h₂,one_add_one_eq_two]
  have hu := area A ζ
  rw [h] at hu
  have hn : ‖denom A ζ‖^2 = 1 := by
    apply mul_left_cancel₀ ζ.im_pos.ne'
    rw [hu,mul_one]
  have hh : ‖denom A ζ‖ = 1 := by nlinarith [norm_nonneg (denom A ζ)]
  have hb : |(denom A ζ).re| ≤ 1 := (Complex.abs_re_le_norm _).trans_eq hh
  rw [abs_le] at hb
  have ht : (t:ℝ) = 2*(denom A ζ).re := fixed_trace h
  have ht₁ : -2 ≤ t := by exact_mod_cast (show (-2:ℝ) ≤ t by linarith)
  have ht₂ : t ≤ 2 := by exact_mod_cast (show (t:ℝ) ≤ 2 by linarith)
  have hc : (N:ℤ) ∣ 2 - t := (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp (by
    rw [Int.cast_sub,he,Int.cast_ofNat,sub_self])
  have hd : t = 2 := by
    by_contra h'
    have := Int.le_of_dvd (by omega : 0 < 2-t) hc
    omega
  rw [hd,Int.cast_ofNat] at ht
  have hx : (denom A ζ).re = 1 := by linarith
  have hy := Complex.sq_norm_sub_sq_re (denom A ζ)
  have hz : (denom A ζ).im = 0 := by nlinarith
  exact Complex.ext hx hz
def Free (U : Subgroup DM.SL) : Prop := ∀ A ∈ U, ∀ ζ : ℍ, A • ζ = ζ → A = 1
lemma free_column (hN : 5 ≤ N) : Free (Gamma1 N) := by
  intro A ha ζ h
  have hd := fixed_denom hN ha h
  have he : denom (1:DM.SL) ζ = 1 := by rw [ModularGroup.denom_apply];simp
  apply Subtype.ext
  funext i
  apply lattice_inj ζ
  fin_cases i
  · change lattice ζ (A.val 0) = lattice ζ ((1:DM.SL).val 0)
    rw [high,high,h,hd,he,one_smul]
  change lattice ζ (A.val 1) = lattice ζ ((1:DM.SL).val 1)
  rw [low,low,hd,he]
end GLPrime.ModularField
end
end
-- Peak.Kernel
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
variable {U : Subgroup DM.SL} {ζ ξ : ℍ} {q : ℕ}
open Registry (lattice lattice_inj)
def offsetD (ζ : ℍ) (A : DM.SL) (τ : ℍ) : ℂ :=
  ((↑(A • τ) : ℂ) - conj (ζ : ℂ)) * denom A τ
def pointKernel (ζ : ℍ) (A : DM.SL) (τ : ℍ) : ℂ :=
  ((ζ:ℂ) - conj (ζ:ℂ)) / offsetD ζ A τ
lemma pos_distance (ξ ζ : ℍ) : ζ.im < ‖(ξ:ℂ) - conj (ζ:ℂ)‖ := by
  refine lt_of_lt_of_le ?_ (Complex.im_le_norm _)
  simp only [Complex.sub_im,Complex.conj_im,coe_im,sub_neg_eq_add]
  exact lt_add_of_pos_left _ ξ.im_pos
lemma distance_ne (ξ ζ : ℍ) : (ξ:ℂ) - conj (ζ:ℂ) ≠ 0 :=
  norm_pos_iff.mp (ζ.im_pos.trans (pos_distance _ _))
lemma offsetD_ne (ζ : ℍ) (A : DM.SL) (τ : ℍ) : offsetD ζ A τ ≠ 0 :=
  mul_ne_zero (distance_ne _ _) (denom_ne_zero _ _)
lemma pointKernel_one (ζ : ℍ) : pointKernel ζ 1 ζ = 1 := by
  rw [pointKernel,offsetD,one_smul,ModularGroup.denom_apply]
  simp only [Matrix.SpecialLinearGroup.coe_one,Matrix.one_apply_ne (by decide : (1:Fin 2) ≠ 0),
    Matrix.one_apply_eq,Int.cast_zero,Int.cast_one,zero_mul,zero_add,mul_one]
  exact div_self (distance_ne _ _)
lemma offsetD_rows (ζ : ℍ) (A : DM.SL) (τ : ℍ) :
    offsetD ζ A τ = lattice τ (A.val 0) - conj (ζ:ℂ) * lattice τ (A.val 1) := by
  rw [offsetD,high,low,sub_mul]
lemma offsetD_hol (ζ : ℍ) (A : DM.SL) : MDiff (offsetD ζ A) := by
  have h (r : Fin 2 → ℤ) : MDiff fun τ => lattice τ r :=
    (mdifferentiable_const.mul mdifferentiable_coe).add mdifferentiable_const
  simp only [show offsetD ζ A = _ from funext (offsetD_rows ζ A)]
  exact (h _).sub (mdifferentiable_const.mul (h _))
lemma pointKernel_hol (ζ : ℍ) (A : DM.SL) : MDiff (pointKernel ζ A) :=
  mdifferentiable_const.div (offsetD_hol ζ A) (offsetD_ne ζ A)
lemma offsetD_mul (ζ : ℍ) (A B : DM.SL) (τ : ℍ) :
    offsetD ζ (A*B) τ = offsetD ζ A (B • τ) * denom B τ := by
  rw [offsetD,offsetD,mul_smul,DM.denom_mul,mul_assoc]
lemma pointKernel_mul (ζ : ℍ) (A B : DM.SL) (τ : ℍ) :
    pointKernel ζ A (B • τ) = pointKernel ζ (A*B) τ * denom B τ := by
  rw [pointKernel,pointKernel,offsetD_mul,div_mul_eq_div_div,div_mul_cancel₀ _ (denom_ne_zero _ _)]
end GLPrime.ModularField
end
end
-- Peak.Decay
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
variable {U : Subgroup DM.SL} {ζ ξ : ℍ} {q : ℕ}
open Registry (lattice lattice_inj)
lemma distance_sq (ξ ζ : ℍ) :
    ‖(ξ:ℂ) - conj (ζ:ℂ)‖^2 = ‖(ξ:ℂ) - ζ‖^2 + 4 * ξ.im * ζ.im := by
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,Complex.conj_re,
    Complex.sub_im,Complex.conj_im,coe_re,coe_im]
  ring
lemma deep (h : A • ζ ≠ ζ) : ‖pointKernel ζ A ζ‖ < 1 := by
  have hn : 0 < ‖denom A ζ‖ := norm_pos_iff.mpr (denom_ne_zero _ _)
  have hd : 0 < ‖(↑(A • ζ):ℂ) - ζ‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (fun e => h (UpperHalfPlane.ext e)))
  rw [pointKernel,norm_div,div_lt_one (norm_pos_iff.mpr (offsetD_ne _ _ _))]
  apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
  rw [offsetD,norm_mul,mul_pow,distance_sq,distance_sq,sub_self,norm_zero]
  have hp := mul_pos (pow_pos hd 2) (pow_pos hn 2)
  nlinarith [congrArg (fun u => 4 * u * ζ.im) (area A ζ)]
lemma bound_lower (ζ : ℍ) (A : DM.SL) (τ : ℍ) :
    ‖pointKernel ζ A τ‖ * ‖lattice τ (A.val 1)‖ ≤
      ‖(ζ:ℂ) - conj (ζ:ℂ)‖ / ζ.im := by
  rw [pointKernel,norm_div,offsetD,norm_mul,low,div_mul_eq_div_div,
    div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (denom_ne_zero _ _))]
  exact div_le_div_of_nonneg_left (norm_nonneg _) ζ.im_pos (pos_distance _ _).le
lemma bound_upper (ζ : ℍ) (A : DM.SL) (τ : ℍ) :
    ‖pointKernel ζ A τ‖ * ‖lattice τ (A.val 0)‖ ≤
      ‖(ζ:ℂ) - conj (ζ:ℂ)‖ + ‖(ζ:ℂ)‖ * (‖(ζ:ℂ) - conj (ζ:ℂ)‖ / ζ.im) := by
  have ho : lattice τ (A.val 0) = offsetD ζ A τ + conj (ζ:ℂ) * lattice τ (A.val 1) := by
    rw [offsetD_rows,sub_add_cancel]
  have he : ‖pointKernel ζ A τ‖ * ‖offsetD ζ A τ‖ = ‖(ζ:ℂ) - conj (ζ:ℂ)‖ := by
    rw [← norm_mul,pointKernel,div_mul_cancel₀ _ (offsetD_ne _ _ _)]
  rw [ho]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)).trans ?_
  rw [mul_add,he,norm_mul,Complex.norm_conj,mul_left_comm]
  gcongr
  exact bound_lower _ _ _
end GLPrime.ModularField
end
end
-- Peak.Majorant
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
variable {U : Subgroup DM.SL} {ζ ξ : ℍ} {q : ℕ}
open Registry (lattice lattice_inj)
open EisensteinSeries
variable {J B₀ : ℝ}
lemma row_nonzero (A : DM.SL) (i : Fin 2) : A.val i ≠ 0 := by
  intro h
  have hd := A.property
  rw [Matrix.det_fin_two] at hd
  have ha := congrFun h 0
  have hb := congrFun h 1
  fin_cases i <;> simp_all
def ceilingD (ζ : ℍ) : ℝ := ‖(ζ:ℂ) - conj (ζ:ℂ)‖ +
    ‖(ζ:ℂ) - conj (ζ:ℂ)‖ / ζ.im + ‖(ζ:ℂ)‖ * (‖(ζ:ℂ) - conj (ζ:ℂ)‖ / ζ.im)
lemma bound_row (ζ : ℍ) (A : DM.SL) (τ : ℍ) (i : Fin 2) :
    ‖pointKernel ζ A τ‖ * ‖lattice τ (A.val i)‖ ≤ ceilingD ζ := by
  have := ζ.im_pos
  unfold ceilingD
  fin_cases i
  · exact (bound_upper ζ A τ).trans (add_le_add (le_add_of_nonneg_right (by positivity)) le_rfl)
  exact (bound_lower ζ A τ).trans
    ((le_add_of_nonneg_left (norm_nonneg _)).trans (le_add_of_nonneg_right (by positivity)))
def cost (ζ : ℍ) (J : ℝ) (hB : 0 < B₀) : ℝ :=
  ceilingD ζ / EisensteinSeries.r ⟨⟨J,B₀⟩,hB⟩
def termRow (k : ℕ) (r : Fin 2 → ℤ) := (‖r‖^k)⁻¹
lemma bound_single (ζ : ℍ) (A : DM.SL) (hB : 0 < B₀) (ht : τ ∈ verticalStrip J B₀)
    (i : Fin 2) (k : ℕ) :
    ‖pointKernel ζ A τ‖ ^ k ≤ cost ζ J hB ^ k * termRow k (A.val i) := by
  have hr := r_pos (⟨⟨J,B₀⟩,hB⟩ : ℍ)
  have hp := norm_pos_iff.mpr (row_nonzero A i)
  have h : EisensteinSeries.r ⟨⟨J,B₀⟩,hB⟩ * ‖A.val i‖ ≤ ‖lattice τ (A.val i)‖ :=
    (mul_le_mul_of_nonneg_right (r_lower_bound_on_verticalStrip τ hB ht) hp.le).trans
      (r_mul_max_le τ (row_nonzero A i))
  have hd := (mul_le_mul_of_nonneg_left h (norm_nonneg (pointKernel ζ A τ))).trans
    (bound_row ζ A τ i)
  rw [termRow,← div_eq_mul_inv,le_div_iff₀ (pow_pos hp _),← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [cost,le_div_iff₀ hr, mul_assoc,mul_comm ‖A.val i‖]
  exact hd
lemma row_sum (q : ℕ) : Summable (termRow (6*(q+1))) := by
  have hi : (2:ℝ) < (↑(6*(q+1):ℕ):ℝ) := by exact_mod_cast (show 2 < 6*(q+1) by omega)
  exact (summable_one_div_norm_rpow hi).congr fun r => by
    rw [Real.rpow_neg (norm_nonneg _),Real.rpow_natCast];rfl
end GLPrime.ModularField
end
end
-- Peak.Series
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
variable {U : Subgroup DM.SL} {ζ ξ : ℍ} {q : ℕ}
open Registry (lattice lattice_inj)
open EisensteinSeries
variable {J B₀ : ℝ}
def feet (A : DM.SL) : (Fin 2 → ℤ) × (Fin 2 → ℤ) := (A.val 0,A.val 1)
lemma feet_injective : Function.Injective feet := by
  intro A B h
  have ha : A.val 0 = B.val 0 := congrArg Prod.fst h
  have hb : A.val 1 = B.val 1 := congrArg Prod.snd h
  apply Subtype.ext
  funext i;fin_cases i <;> assumption
def allowance (ζ : ℍ) (J : ℝ) (hB : 0 < B₀) (q : ℕ) (A : DM.SL) :=
  (cost ζ J hB ^ (6*(q+1)))^2 *
    (termRow (6*(q+1)) (A.val 0) * termRow (6*(q+1)) (A.val 1))
lemma allowance_sum (ζ : ℍ) (J : ℝ) (hB : 0 < B₀) (q : ℕ) :
    Summable (allowance ζ J hB q) := by
  have hn (r : Fin 2 → ℤ) : 0 ≤ termRow (6*(q+1)) r := by unfold termRow; positivity
  exact (((row_sum q).mul_of_nonneg (row_sum q) hn hn).comp_injective feet_injective).mul_left _
lemma dominated (ζ : ℍ) (q : ℕ) (A : DM.SL) (hB : 0 < B₀) (hτ : τ ∈ verticalStrip J B₀) :
    ‖pointKernel ζ A τ ^ (12*(q+1))‖ ≤ allowance ζ J hB q A := by
  have h0 := bound_single ζ A hB hτ 0 (6*(q+1))
  have h1 := bound_single ζ A hB hτ 1 (6*(q+1))
  have h := mul_le_mul h0 h1 (by positivity) (le_trans (by positivity) h0)
  rw [norm_pow,show 12*(q+1) = 6*(q+1)+6*(q+1) by omega,pow_add,allowance,pow_two,
    mul_mul_mul_comm]
  exact h
def loadK (ζ : ℍ) (q : ℕ) (τ : ℍ) (A : DM.SL) := ‖pointKernel ζ A τ ^ (12*(q+1))‖
lemma loadK_sum (ζ : ℍ) (q : ℕ) (τ : ℍ) : Summable (loadK ζ q τ) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun A => dominated ζ q A τ.im_pos
      (show τ ∈ verticalStrip |τ.re| τ.im from ⟨le_rfl,le_rfl⟩))
    (allowance_sum _ _ _ _)
lemma loadK_dominates (ζ : ℍ) (q : ℕ) (τ : ℍ) {ι : Type*} (g : ι → DM.SL)
    (hg : Function.Injective g) {c : ι → ℂ} (hc : ∀ i, ‖c i‖ = 1) :
    Summable (fun i => c i * pointKernel ζ (g i) τ ^ (12*(q+1))) ∧
      ‖∑' i, c i * pointKernel ζ (g i) τ ^ (12*(q+1))‖ ≤ ∑' A, loadK ζ q τ A := by
  have h := (loadK_sum ζ q τ).comp_injective hg
  have hs : Summable fun i => ‖c i * pointKernel ζ (g i) τ ^ (12*(q+1))‖ := by
    simpa only [norm_mul,hc,one_mul] using! h
  exact ⟨hs.of_norm,(norm_tsum_le_tsum_norm hs).trans (by
    simp only [norm_mul,hc,one_mul]
    exact h.tsum_le_tsum_of_inj g hg (fun _ _ => norm_nonneg _) (fun _ => le_rfl) (loadK_sum _ _ _))⟩
end GLPrime.ModularField
end
end
-- Peak.Holomorphic
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
variable {U : Subgroup DM.SL} {ζ ξ : ℍ} {q : ℕ}
open Registry (lattice lattice_inj)
open EisensteinSeries
variable {J B₀ : ℝ}
variable {χ : U →* ℂ}
def Unitary (χ : U →* ℂ) := ∀ A, ‖χ A‖ = 1
def packet (χ : U →* ℂ) (ζ : ℍ) (q : ℕ) (A : U) (τ : ℍ) :=
  χ A * pointKernel ζ A.val τ ^ (12*(q+1))
def pool (χ : U →* ℂ) (ζ : ℍ) (q : ℕ) (τ : ℍ) := ∑' A, packet χ ζ q A τ
lemma packet_hol (χ : U →* ℂ) (ζ : ℍ) (q : ℕ) (A : U) :
    MDiff (packet χ ζ q A) :=
  mdifferentiable_const.mul ((pointKernel_hol ζ A.val).pow _)
lemma cloud (hc : Unitary χ) (ζ : ℍ) (q : ℕ) :
    TendstoLocallyUniformly (fun s : Finset U => fun τ => ∑ A ∈ s, packet χ ζ q A τ)
      (pool χ ζ q) atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  obtain ⟨J,B,hB,hj⟩ := subset_verticalStrip_of_isCompact hK
  have hs : Summable fun A : U => allowance ζ J hB q A.val :=
    (allowance_sum ζ J hB q).comp_injective Subtype.val_injective
  exact tendstoUniformlyOn_tsum (hu:=hs) fun A τ hτ => by
    rw [packet,norm_mul,hc A,one_mul]
    exact dominated _ _ _ _ (hj hτ)
lemma local_hol {κ : Type*} {F : κ → ℍ → ℂ} {l : Filter κ} [l.NeBot]
    (h : TendstoLocallyUniformly F f l)
    (hd : ∀ j, MDiff (F j)) : MDiff f := by
  have hu : TendstoLocallyUniformlyOn (fun j => F j ∘ ofComplex)
      (f ∘ ofComplex) l {z : ℂ | 0 < z.im} := by
    rw [← upperHalfPlaneSet, ← range_coe, ← Set.image_univ]
    apply TendstoLocallyUniformlyOn.comp (s := ⊤) _ _ _ (OpenPartialHomeomorph.continuousOn_symm _)
    · simp only [Set.top_eq_univ,tendstoLocallyUniformlyOn_univ];exact h
    exact fun _ _ => Set.mem_univ _
  rw [UpperHalfPlane.mdifferentiable_iff]
  exact hu.differentiableOn (Eventually.of_forall fun j =>
    UpperHalfPlane.mdifferentiable_iff.mp (hd j)) isOpen_upperHalfPlaneSet
lemma pool_hol (hc : Unitary χ) (ζ : ℍ) (q : ℕ) : MDiff (pool χ ζ q) :=
  local_hol (cloud hc ζ q) fun _ => Registry.hol_sum (fun _ _ => packet_hol _ _ _ _)
end GLPrime.ModularField
end
end
-- Peak.Concentration
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
variable {U : Subgroup DM.SL} {ζ ξ : ℍ} {q : ℕ}
open Registry (lattice lattice_inj)
open EisensteinSeries
variable {J B₀ : ℝ}
variable {χ : U →* ℂ}
lemma strict_peak (hu : Free U) (ζ : ℍ) {A : U} (ha : A ≠ 1) :
    ‖pointKernel ζ A.val ζ‖ < 1 :=
  deep fun e => ha (Subtype.ext (hu A.val A.property ζ e))
lemma pool_tendsto (hu : Free U) (hc : Unitary χ) (ζ : ℍ) :
    Tendsto (fun q : ℕ => pool χ ζ q ζ) atTop (𝓝 1) := by
  let f := fun A : U => if A = 1 then (1:ℂ) else 0
  have h (A : U) : Tendsto (fun q => packet χ ζ q A ζ) atTop (𝓝 (f A)) := by
    by_cases ha : A = 1
    · simp [ha,f,packet,pointKernel_one]
    have hm : Tendsto (fun q : ℕ => 12*(q+1)) atTop atTop :=
      tendsto_atTop_mono (f:=id) (fun _ => by dsimp;omega) tendsto_id
    simpa only [f,ite_eq_right ha,mul_zero,packet,Function.comp_def] using
      ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (strict_peak hu ζ ha)).comp hm).const_mul (χ A)
  have hb (q : ℕ) (A : U) : ‖packet χ ζ q A ζ‖ ≤ loadK ζ 0 ζ A.val := by
    rw [packet,loadK,norm_mul,hc A,one_mul,norm_pow,norm_pow]
    by_cases ha : A = 1
    · simp [ha,pointKernel_one]
    exact pow_le_pow_of_le_one (norm_nonneg _) (strict_peak hu ζ ha).le (by omega)
  have hs : Summable fun A : U => loadK ζ 0 ζ A.val :=
    (loadK_sum ζ 0 ζ).comp_injective Subtype.val_injective
  have hh := tendsto_tsum_of_dominated_convergence hs h (Eventually.of_forall hb)
  simpa [pool,f] using hh
def peak (χ : U →* ℂ) (ζ : ℍ) (q : ℕ) (τ : ℍ) :=
  pool χ ζ q τ / discriminant τ ^ (q+1)
lemma peak_hol (hc : Unitary χ) (ζ : ℍ) (q : ℕ) : MDiff (peak χ ζ q) :=
  (pool_hol hc ζ q).div (Registry.Level.delta.hol.pow _) (fun τ => pow_ne_zero _ (discriminant_ne_zero τ))
lemma peak_hits (hu : Free U) (hc : Unitary χ) (ζ : ℍ) : ∃ q, peak χ ζ q ζ ≠ 0 := by
  obtain ⟨q,hq⟩ := ((pool_tendsto hu hc ζ).eventually_ne one_ne_zero).exists
  exact ⟨q,div_ne_zero hq (pow_ne_zero _ (discriminant_ne_zero ζ))⟩
end GLPrime.ModularField
end
end
-- Peak.Shift
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
variable {U : Subgroup DM.SL} {ζ ξ : ℍ} {q : ℕ}
open Registry (lattice lattice_inj)
open EisensteinSeries
variable {J B₀ : ℝ}
variable {χ : U →* ℂ}
def sides (χ : U →* ℂ) (ζ : ℍ) (q : ℕ) (B : DM.SL) (τ : ℍ) :=
  ∑' A : U, χ A * pointKernel ζ (A.val*B) τ ^ (12*(q+1))
lemma sides_transform (χ : U →* ℂ) (ζ : ℍ) (q : ℕ) (B : DM.SL) (τ : ℍ) :
    peak χ ζ q (B • τ) = sides χ ζ q B τ / discriminant τ ^ (q+1) := by
  have he : pool χ ζ q (B • τ) = sides χ ζ q B τ * (Registry.top 12 B τ)^(q+1) := by
    rw [pool,sides,← tsum_mul_right]
    exact tsum_congr fun A => by
      rw [packet,pointKernel_mul,mul_pow,Registry.top,mul_assoc,pow_mul (denom B τ)]
      norm_num
  rw [peak,he,Registry.slash_val (Registry.Level.delta.law B),mul_pow,
    mul_comm (sides _ _ _ _ _),mul_div_mul_left _ _ (pow_ne_zero _ (Registry.top_ne _ _ _))]
lemma sides_law (χ : U →* ℂ) (ζ : ℍ) (q : ℕ) (B : U) (τ : ℍ) :
    sides χ ζ q B.val⁻¹ τ = χ B * pool χ ζ q τ := by
  rw [sides,pool,← tsum_mul_left,← (Equiv.mulRight B).tsum_eq]
  exact tsum_congr fun A => by
    change χ (A*B) * pointKernel ζ ((A*B).val*B.val⁻¹) τ ^ _ = _
    rw [map_mul,Subgroup.coe_mul,mul_inv_cancel_right,packet]
    ring
lemma peak_law (χ : U →* ℂ) (ζ : ℍ) (q : ℕ) (B : U) (τ : ℍ) :
    changeAt B.val (peak χ ζ q) τ = χ B * peak χ ζ q τ := by
  rw [changeAt,sides_transform,sides_law,peak,mul_div_assoc]
lemma sides_norm (hc : Unitary χ) (ζ : ℍ) (q : ℕ) (B : DM.SL) (τ : ℍ) :
    ‖sides χ ζ q B τ‖ ≤ ∑' A, loadK ζ q τ A :=
  (loadK_dominates ζ q τ (fun A : U => A.val*B)
    (fun _ _ he => Subtype.ext (mul_right_cancel he)) hc).2
end GLPrime.ModularField
end
end
-- Peak.Infinity
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
variable {U : Subgroup DM.SL} {ζ ξ : ℍ} {q : ℕ}
open Registry (lattice lattice_inj)
open EisensteinSeries
variable {J B₀ : ℝ}
variable {χ : U →* ℂ}
lemma load_trans (ζ : ℍ) (q : ℕ) (τ : ℍ) (n : ℤ) :
    ∑' A, loadK ζ q τ A = ∑' A, loadK ζ q (trans n • τ) A := by
  have hd : denom (trans n) τ = 1 := by
    rw [ModularGroup.denom_apply,DM.trans_eq];simp
  rw [← (Equiv.mulRight (trans n)).tsum_eq]
  exact tsum_congr fun A => by
    rw [loadK,loadK,pointKernel_mul,hd,mul_one];rfl
lemma load_bound (ζ : ℍ) (q : ℕ) (τ : ℍ) (ht : 1 ≤ τ.im) :
    ∑' A, loadK ζ q τ A ≤ ∑' A, allowance ζ 1 (show 0 < (1:ℝ) by norm_num) q A := by
  obtain ⟨n,hn⟩ := ModularGroup_T_zpow_mem_verticalStrip τ (show 0 < (1:ℕ) by decide)
  simp only [Nat.cast_one,one_mul] at hn
  have h : trans n • τ ∈ verticalStrip 1 1 := verticalStrip_anti_right 1 ht hn
  rw [load_trans ζ q τ n]
  exact (loadK_sum _ _ _).tsum_le_tsum (fun _ => dominated _ _ _ one_pos h) (allowance_sum _ _ _ _)
lemma growth_of_bounded (g : ℍ → ℂ) {C : ℝ} (h : ∀ τ : ℍ, 1 ≤ τ.im → ‖g τ‖ ≤ C) :
    Growth g := by
  refine ⟨1,?_⟩
  have ht : Tendsto (fun τ => Registry.qt 1 τ * g τ) atImInfty (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (show Tendsto (fun τ => ‖Registry.qt 1 τ‖ * C)
      atImInfty (𝓝 0) from ?_)
    · filter_upwards [show ∀ᶠ τ : ℍ in atImInfty, 1 ≤ τ.im from
        (atImInfty_mem _).mpr ⟨1,fun _ h => h⟩] with τ ht
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (h τ ht) (norm_nonneg _)
    simpa using (Registry.qt_zero (N:=1)).norm.mul_const C
  simpa [Leading] using ht
lemma peak_growth (hc : Unitary χ) (ζ : ℍ) (q : ℕ) (A : DM.SL) :
    Growth (changeAt A (peak χ ζ q)) := by
  have hs : Growth (sides χ ζ q A⁻¹) := growth_of_bounded _
    (fun τ ht => (sides_norm hc ζ q _ τ).trans (load_bound _ _ _ ht))
  have hd : Growth (fun τ => (discriminant τ ^ (q+1))⁻¹) :=
    growth_of (((Registry.Level.delta.pow (q+1)).lead 1).inv one_ne_zero)
  have he : changeAt A (peak χ ζ q) = (sides χ ζ q A⁻¹) *
      (fun τ => (discriminant τ ^ (q+1))⁻¹) := by
    funext τ
    rw [changeAt,sides_transform,Pi.mul_apply,div_eq_mul_inv]
  rw [he];exact hs.mul hd
end GLPrime.ModularField
end
end
-- Peak.Torsion
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
variable {U : Subgroup DM.SL} {ζ ξ : ℍ} {q : ℕ}
open Registry (lattice lattice_inj)
open EisensteinSeries
variable {J B₀ : ℝ}
variable {χ : U →* ℂ}
def FiniteOrder (d : ℕ) (χ : U →* ℂ) := ∀ A, χ A ^ d = 1
lemma FiniteOrder.range [NeZero d] (h : FiniteOrder d χ) : (Set.range χ).Finite := by
  apply ((Set.finite_Iio d).image (fun j : ℕ => Registry.omegaN d ^ j)).subset
  rintro _ ⟨A,rfl⟩
  obtain ⟨j,hj,he⟩ := (Registry.omega_primitive d).eq_pow_of_pow_eq_one (h A)
  exact ⟨j,hj,he⟩
lemma FiniteOrder.unitary [NeZero d] (h : FiniteOrder d χ) : Unitary χ := by
  intro A
  obtain ⟨j,_,he⟩ := (Registry.omega_primitive d).eq_pow_of_pow_eq_one (h A)
  rw [← he,norm_pow,(Registry.omega_primitive d).norm'_eq_one (NeZero.ne _),one_pow]
lemma from_label {A B : DM.SL} (h : label N A = label N B) : B⁻¹*A ∈ Gamma N := by
  exact Gamma_mem'.mpr (congrArg Subtype.val (show label N (B⁻¹*A) = 1 by
    rw [map_mul,map_inv,h,inv_mul_cancel]))
def HasType (χ : U →* ℂ) (f : ℍ → ℂ) :=
  ∀ A : U, ∀ τ, changeAt A.val f τ = χ A * f τ
lemma HasType.finite [NeZero N] [NeZero d] (hf : HasType χ f)
    (hu : Gamma N ≤ U) (hc : FiniteOrder d χ) :
    (Set.range fun A => changeAt A f).Finite := by
  let F (p : Label N × ℂ) := fun τ => p.2 * changeAt (DM.lift p.1) f τ
  refine ((Set.finite_univ.prod hc.range).image F).subset ?_
  rintro _ ⟨A,rfl⟩
  let B := DM.lift (label N A)
  have he : label N A = label N B := (DM.label_lift _).symm
  let C : U := ⟨B⁻¹*A,hu (from_label he)⟩
  refine ⟨(label N A,χ C),⟨Set.mem_univ _,Set.mem_range_self _⟩,?_⟩
  have h : B*C.val = A := mul_inv_cancel_left _ _
  funext τ
  calc
    _ = changeAt B (changeAt C.val f) τ := (hf C (B⁻¹ • τ)).symm
    _ = _ := by rw [← change_mul,h]
lemma peak_weak [NeZero N] [NeZero d] (hu : Gamma N ≤ U) (hc : FiniteOrder d χ)
    (ζ : ℍ) (q : ℕ) : Weak (peak χ ζ q) :=
  ⟨peak_hol hc.unitary _ _, HasType.finite (peak_law χ ζ q) hu hc,peak_growth hc.unitary _ _⟩
def eigen (χ : U →* ℂ) (a : E) := ∀ A : U, act A.val a = algebraMap ℂ E (χ A) * a
lemma hasType_iff : eigen χ (liftR u) ↔ HasType χ u.val := by
  unfold eigen HasType
  apply forall_congr'
  intro A
  rw [act_lift,IsScalarTower.algebraMap_apply ℂ R E,← map_mul, liftR_inj.eq_iff]
  exact ⟨fun he τ => congrArg (fun x : R => x.val τ) he,
    fun h => Subtype.ext (funext h)⟩
theorem unit_at [NeZero N] [NeZero d] (hu : Gamma N ≤ U) (hg : Free U)
    (hc : FiniteOrder d χ) (ζ : ℍ) :
    ∃ u : R, eigen χ (liftR u) ∧ atPoint ζ u ≠ 0 := by
  obtain ⟨q,hq⟩ := peak_hits hg hc.unitary ζ
  exact ⟨⟨_,peak_weak hu hc ζ q⟩,hasType_iff.mpr (peak_law _ _ _),hq⟩
end GLPrime.ModularField
end
end
-- Peak.Avoid
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
variable {U : Subgroup DM.SL} {ζ ξ : ℍ} {q : ℕ}
open Registry (lattice lattice_inj)
open EisensteinSeries
variable {J B₀ : ℝ}
variable {χ : U →* ℂ}
lemma eigen.add (ha : eigen χ a) (hb : eigen χ b) : eigen χ (a+b) := by
  intro A;rw [map_add,ha A,hb A,mul_add]
lemma eigen.scale (ha : eigen χ a) (z : ℂ) : eigen χ (algebraMap ℂ E z * a) := by
  intro A;rw [map_mul,act_c,ha A,mul_left_comm]
lemma eigen.linear (ha : eigen χ (liftR u)) (hb : eigen χ (liftR v)) (z : ℂ) :
    eigen χ (liftR (u + algebraMap ℂ R z * v)) := by
  rw [map_add,map_mul]
  have h := hb.scale z
  rw [IsScalarTower.algebraMap_apply ℂ R E] at h
  exact ha.add h
lemma eigen.div (ha : eigen χ a) (hb : eigen χ b) : a / b ∈ fixedField U := by
  intro A h
  let B : U := ⟨A,h⟩
  have hc : χ B ≠ 0 := (isUnit_iff_ne_zero.mp (Group.isUnit B |>.map χ))
  rw [map_div₀,ha B,hb B,mul_div_mul_left _ _ ((map_ne_zero _).mpr hc)]
lemma eigen.power (ha : eigen χ a) (hc : FiniteOrder d χ) : a ^ d ∈ fixedField U := by
  intro A h
  let B : U := ⟨A,h⟩
  rw [map_pow,ha B,mul_pow,← map_pow,hc B,map_one,one_mul]
lemma simultaneous [NeZero N] [NeZero d] (hu : Gamma N ≤ U) (hg : Free U)
    (hc : FiniteOrder d χ) (s : Finset ℍ) :
    ∃ u : R, eigen χ (liftR u) ∧ ∀ τ ∈ s, atPoint τ u ≠ 0 := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0,fun A => ?_,by simp⟩
    simp
  | @insert τ s _ ih =>
    obtain ⟨u,hu₁,hu₂⟩ := ih
    obtain ⟨v,hv₁,hv₂⟩ := unit_at hu hg hc τ
    obtain ⟨z,hz⟩ := ((insert τ s).image (fun t => -(atPoint t u) / atPoint t v)).exists_notMem
    refine ⟨_,hu₁.linear hv₁ z,fun t ht => ?_⟩
    rw [map_add,map_mul,AlgHom.commutes,show algebraMap ℂ ℂ z = z from rfl]
    intro he
    by_cases hv : atPoint t v = 0
    · rw [hv,mul_zero,add_zero] at he
      rcases mem_insert.mp ht with rfl|ht
      · exact hv₂ hv
      exact hu₂ t ht he
    exact hz (mem_image.mpr ⟨t,ht,(div_eq_iff hv).mpr (by linear_combination -he)⟩)
end GLPrime.ModularField
end
end
-- Kummer.Order
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
variable {U : Subgroup DM.SL} {ζ ξ : ℍ} {q : ℕ}
open Registry (lattice lattice_inj)
open EisensteinSeries
variable {J B₀ : ℝ}
def plane (u : R) (z : ℂ) : ℂ := u.val (ofComplex z)
lemma plane_coe (u : R) (ζ : ℍ) : plane u ζ = atPoint ζ u := by
  rw [plane,ofComplex_apply];rfl
lemma plane_analytic (u : R) : AnalyticOnNhd ℂ (plane u) {z | 0 < z.im} :=
  (UpperHalfPlane.mdifferentiable_iff.mp (weak u).hol).analyticOnNhd isOpen_upperHalfPlaneSet
lemma halfplane_connected : IsPreconnected {z : ℂ | 0 < z.im} := by
  rw [← upperHalfPlaneSet,← range_coe]
  exact isPreconnected_range continuous_coe
lemma finite_order (hu : u ≠ 0) (ζ : ℍ) : analyticOrderAt (plane u) (ζ:ℂ) ≠ ⊤ := by
  intro h
  have he := (plane_analytic u).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    halfplane_connected ζ.im_pos (analyticOrderAt_eq_top.mp h)
  obtain ⟨τ,hτ⟩ := nonzero hu
  exact hτ ((plane_coe _ _).symm.trans (he τ.im_pos))
def multiplicity (ζ : ℍ) (u : R) : ℤ := analyticOrderNatAt (plane u) (ζ:ℂ)
lemma mult_nn (ζ : ℍ) (u : R) : 0 ≤ multiplicity ζ u := Int.natCast_nonneg _
lemma mult_unit (ζ : ℍ) (h : atPoint ζ u ≠ 0) : multiplicity ζ u = 0 := by
  have ho : analyticOrderAt (plane u) (ζ:ℂ) = 0 := analyticOrderAt_eq_zero.mpr
    (Or.inr (by rw [plane_coe];exact h))
  simp [multiplicity,analyticOrderNatAt,ho]
lemma mult_mul (ζ : ℍ) (hu : u ≠ 0) (hv : v ≠ 0) :
    multiplicity ζ (u*v) = multiplicity ζ u + multiplicity ζ v := by
  have he := analyticOrderNatAt_mul (plane_analytic u ζ ζ.im_pos)
    (plane_analytic v ζ ζ.im_pos) (finite_order hu ζ) (finite_order hv ζ)
  unfold multiplicity
  rw [show plane (u*v) = plane u * plane v from rfl,he,Int.natCast_add]
lemma mult_pow (ζ : ℍ) (u : R) (n : ℕ) :
    multiplicity ζ (u^n) = n * multiplicity ζ u := by
  have hp : plane (u^n) = plane u ^ n := by
    funext z
    change atPoint (ofComplex z) (u^n) = _
    rw [map_pow];rfl
  unfold multiplicity
  rw [hp,analyticOrderNatAt_pow (plane_analytic u ζ ζ.im_pos)]
  simp
end GLPrime.ModularField
end
end
-- Kummer.Fraction
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
variable {U : Subgroup DM.SL} {ζ ξ : ℍ} {χ : U →* ℂ} {a' b' c' : E} {σ : ℂ ≃+* ℂ}
lemma lift_ne (hu : u ≠ 0) : liftR u ≠ 0 := inc_ne hu
lemma ratio (ha : a ≠ 0) : ∃ u v : R, u ≠ 0 ∧ v ≠ 0 ∧ a * liftR v = liftR u := by
  obtain ⟨u,v,hv,_,e⟩ := fraction a
  exact ⟨u,v,fun h => (mul_ne_zero ha (lift_ne hv)) (by rw [e,h,map_zero]),hv,e⟩
lemma order_exists (ζ : ℍ) (a : E) : ∃ n : ℤ, ∀ u v : R, u ≠ 0 → v ≠ 0 →
    a * liftR v = liftR u → n + multiplicity ζ v = multiplicity ζ u := by
  obtain ⟨s,t,ht,_,he⟩ := fraction a
  refine ⟨multiplicity ζ s - multiplicity ζ t,fun u v hu hv h => ?_⟩
  have ha : a ≠ 0 := fun e => lift_ne hu (by rw [← h,e,zero_mul])
  have hs : s ≠ 0 := fun e => mul_ne_zero ha (lift_ne ht) (by rw [he,e,map_zero])
  have eq : u * t = s * v := by
    apply liftR_inj
    rw [map_mul,map_mul,← he,← h,mul_right_comm]
  have hh := congrArg (multiplicity ζ) eq
  rw [mult_mul _ hu ht,mult_mul _ hs hv] at hh
  omega
def ord (ζ : ℍ) (a : E) := (order_exists ζ a).choose
lemma ord_eq (ζ : ℍ) (hu : u ≠ 0) (hv : v ≠ 0) (h : a * liftR v = liftR u) :
    ord ζ a + multiplicity ζ v = multiplicity ζ u :=
  (order_exists ζ a).choose_spec _ _ hu hv h
lemma ord_lift (ζ : ℍ) (hu : u ≠ 0) : ord ζ (liftR u) = multiplicity ζ u := by
  simpa only [mult_unit ζ (show atPoint ζ 1 ≠ 0 by simp),add_zero] using
    ord_eq ζ hu (v:=1) one_ne_zero (a:=liftR u) (by rw [map_one,mul_one])
lemma ord_mul (ζ : ℍ) (ha : a ≠ 0) (hb : b ≠ 0) :
    ord ζ (a*b) = ord ζ a + ord ζ b := by
  obtain ⟨u,v,hu,hv,h⟩ := ratio ha
  obtain ⟨s,t,hs,ht,g⟩ := ratio hb
  have hh := ord_eq ζ (mul_ne_zero hu hs) (mul_ne_zero hv ht) (a:=a*b)
    (by rw [map_mul,mul_mul_mul_comm,h,g,map_mul])
  rw [mult_mul _ hv ht,mult_mul _ hu hs,← ord_eq ζ hu hv h,← ord_eq ζ hs ht g] at hh
  omega
lemma ord_pow (ζ : ℍ) (ha : a ≠ 0) (d : ℕ) : ord ζ (a^d) = d * ord ζ a := by
  obtain ⟨u,v,hu,hv,h⟩ := ratio ha
  have hh := ord_eq ζ (pow_ne_zero d hu) (pow_ne_zero d hv) (a:=a^d)
    (by rw [map_pow,← mul_pow,h,map_pow])
  rw [mult_pow,mult_pow,← ord_eq ζ hu hv h,mul_add] at hh
  exact add_right_cancel hh
end GLPrime.ModularField
end
end
-- Kummer.Bounded
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
variable {U : Subgroup DM.SL} {ζ ξ : ℍ} {χ : U →* ℂ} {a' b' c' : E} {σ : ℂ ≃+* ℂ}
def Recurrence (b : E) := ∃ m : ℕ, ∃ f : ℕ → R,
  b^m = ∑ i ∈ range m, liftR (f i) * b^i
lemma Recurrence.clear (h : Recurrence b) :
    ∃ w : R, w ≠ 0 ∧ ∀ n : ℕ, b^n * liftR w ∈ liftR.range := by
  obtain ⟨m,f,hf⟩ := h
  obtain ⟨u,v,hv,_,h⟩ := fraction b
  refine ⟨v^m,pow_ne_zero _ hv,fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < m
    · refine ⟨u^n * v^(m-n),?_⟩
      rw [map_mul,map_pow,map_pow,map_pow,← h,mul_pow,mul_assoc,← pow_add,
        Nat.add_sub_of_le hn.le]
    have ht : b^n = b^m * b^(n-m) := by rw [← pow_add,Nat.add_sub_of_le (le_of_not_gt hn)]
    rw [ht,hf,sum_mul,sum_mul]
    apply Subring.sum_mem
    intro i hi
    rw [mul_assoc (liftR _),← pow_add,mul_assoc]
    exact liftR.range.mul_mem ⟨_,rfl⟩ (ih _ (by have := mem_range.mp hi;omega))
lemma Recurrence.order (h : Recurrence b) (hb : b ≠ 0) (ζ : ℍ) : 0 ≤ ord ζ b := by
  obtain ⟨w,hw,hh⟩ := h.clear
  let n := (multiplicity ζ w).toNat + 1
  obtain ⟨u,he⟩ := hh n
  have hne := mul_ne_zero (pow_ne_zero n hb) (lift_ne hw)
  have hu : u ≠ 0 := fun e => hne (by rw [← he,e,map_zero])
  have hx := congrArg (ord ζ) he
  rw [ord_lift ζ hu,ord_mul ζ (pow_ne_zero _ hb) (lift_ne hw),ord_lift ζ hw,ord_pow ζ hb] at hx
  have hn : multiplicity ζ w < (n:ℤ) := by unfold n;omega
  have hm := mult_nn ζ u
  by_contra! he
  have hg : ord ζ b ≤ -1 := by omega
  have hy := mul_le_mul_of_nonneg_left hg (show 0 ≤ (n:ℤ) by omega)
  linarith
end GLPrime.ModularField
end
end
-- Kummer.Polynomial
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
variable {U : Subgroup DM.SL} {ζ ξ : ℍ} {χ : U →* ℂ} {a' b' c' : E} {σ : ℂ ≃+* ℂ}
open Polynomial
def equation (u : R) : Polynomial R := ∏ v ∈ deck u, (X - C v)
lemma stable_coeff (u : R) (n : ℕ) : Stable ((equation u).coeff n) := by
  intro A
  have h : (equation u).map (move A).toRingHom = equation u := by
    rw [equation,Polynomial.map_prod]
    simpa only [Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,RingEquiv.toRingHom_eq_coe,
      RingEquiv.coe_toRingHom] using deck_product A u (fun x => X - C x)
  change (move A).toRingHom _ = _
  rw [← Polynomial.coeff_map,h]
lemma equation_zero (u : R) : (equation u).eval u = 0 := by
  rw [equation,eval_prod]
  exact prod_eq_zero (in_deck u) (by simp)
lemma weak_relation (u : R) : ∃ m : ℕ, ∃ f : ℕ → R, (∀ i, Stable (f i)) ∧
    liftR u ^ m = ∑ i ∈ range m, liftR (f i) * liftR u ^ i := by
  let P := equation u
  have hp : Monic P := monic_prod_X_sub_C id _
  have hh : P.eval u = 0 := equation_zero u
  rw [eval_eq_sum_range,sum_range_succ,hp.coeff_natDegree,one_mul] at hh
  refine ⟨P.natDegree,fun i => -P.coeff i,fun i A => ?_,?_⟩
  · rw [map_neg,stable_coeff u i A]
  have he : u^P.natDegree = -(∑ i ∈ range P.natDegree, P.coeff i * u ^ i) :=
    eq_neg_of_add_eq_zero_right hh
  rw [← map_pow,he,map_neg,map_sum]
  simp only [map_mul,map_pow,map_neg,neg_mul,Finset.sum_neg_distrib]
end GLPrime.ModularField
end
end
-- Inertia.Algebraic
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {ν : Valuation E Γ}
  {G : Type*} [Group G] {ρ : DM.SL →* G} {t : G → DM.SL} {U : Subgroup DM.SL}
open Polynomial
lemma Stable.full_mem (h : Stable u) : liftR u ∈ full :=
  full_iff.mpr fun A => by rw [act_lift,h A]
lemma algebraic_weak (u : R) : IsAlgebraic full (liftR u) := by
  have hp : Monic (equation u) := monic_prod_X_sub_C id _
  let P := (equation u).map liftR
  have hl : P ∈ lifts (algebraMap full E) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    refine ⟨⟨liftR _,(stable_coeff u n).full_mem⟩,?_⟩
    unfold P
    rw [Polynomial.coeff_map]
    rfl
  obtain ⟨Q,hQ⟩ := (mem_lifts _).mp hl
  refine ⟨Q,fun hz => (hp.map liftR).ne_zero (by rw [hz,Polynomial.map_zero] at hQ;exact hQ.symm),?_⟩
  rw [aeval_def,← eval_map,hQ]
  change ((equation u).map liftR).eval _ = _
  rw [eval_map_apply,equation_zero,map_zero]
theorem algebraic (a : E) : IsAlgebraic full a := by
  obtain ⟨u,v,hv,_,h⟩ := fraction a
  rw [(eq_div_iff (lift_ne hv)).mpr h,div_eq_mul_inv]
  exact ((algebraic_weak u).isIntegral.mul (algebraic_weak v).inv.isIntegral).isAlgebraic
lemma value_power (ν : Valuation E Γ) (a : E) :
    ∃ n : ℕ, ∃ b ∈ full, 0 < n ∧ ν a ^ n = ν b := by
  obtain ⟨n,b,hn,_,h⟩ := ν.exists_map_pow_eq_map_algebraMap_of_isAlgebraic (algebraic a)
  exact ⟨n,b.val,b.property,hn,h⟩
end GLPrime.ModularField
end
end
-- Inertia.Selector
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {ν : Valuation E Γ}
  {G : Type*} [Group G] {ρ : DM.SL →* G} {t : G → DM.SL} {U : Subgroup DM.SL}
def SmallValue (ν : Valuation E Γ) := ∃ b ∈ full, 0 < ν b ∧ ν b < 1
lemma SmallValue.threshold (hv : SmallValue ν) (s : Finset E) :
    ∃ b ∈ full, ∃ m : ℕ, 0 < ν b ∧ ν b < 1 ∧ ∀ x ∈ s, ν x < 1 → ν x ^ m < ν b := by
  let t := s.filter (fun x => 0 < ν x ∧ ν x < 1)
  by_cases ht : t.Nonempty
  · obtain ⟨y,hy,hm⟩ := t.exists_max_image ν ht
    obtain ⟨_,hp,hl⟩ := mem_filter.mp hy
    obtain ⟨n,b,hb,hn,he⟩ := value_power ν y
    refine ⟨b,hb,n+1,he ▸ pow_pos hp n,he ▸ pow_lt_one₀ zero_le hl hn.ne',fun x hx hh => ?_⟩
    by_cases hz : ν x = 0
    · rw [hz,zero_pow (Nat.succ_ne_zero _),← he];exact pow_pos hp _
    have hxy := hm x (mem_filter.mpr ⟨hx,lt_of_le_of_ne zero_le (Ne.symm hz),hh⟩)
    rw [← he,pow_succ]
    exact ((mul_lt_mul_of_pos_left hh (pow_pos (lt_of_le_of_ne zero_le (Ne.symm hz)) n)).trans_eq (mul_one _)).trans_le
      (pow_le_pow_left₀ zero_le hxy _)
  obtain ⟨b,hb,hp,hl⟩ := hv
  refine ⟨b,hb,1,hp,hl,fun x hx hh => ?_⟩
  rw [pow_one]
  exact lt_of_not_ge fun h => ht ⟨x,mem_filter.mpr ⟨hx,hp.trans_le h,hh⟩⟩
lemma selected (hp : 0 < ν b) (hl : ν b < 1) (m : ℕ)
    (ht : ν a < 1 → ν a ^ m < ν b) :
    Reads ν (b/(b+a^m)) (if ν a < 1 then 1 else 0) := by
  split_ifs with ha
  · have he : ν (a^m) < ν b := by rw [map_pow];exact ht ha
    have hx := ν.map_add_eq_of_lt_left he
    have hn : b+a^m ≠ 0 := fun h => hp.ne (by rw [← hx,h,map_zero])
    rw [Reads.at_one,div_sub_one hn,sub_add_cancel_left,map_div₀,ν.map_neg,hx]
    exact (div_lt_one₀ hp).mpr he
  have he : ν b < ν (a^m) := by rw [map_pow];exact hl.trans_le (one_le_pow₀ (le_of_not_gt ha))
  rw [Reads.at_zero,map_div₀,ν.map_add_eq_of_lt_right he]
  exact (div_lt_one₀ (hp.trans he)).mpr he
theorem selector (hv : SmallValue ν) (s : Finset ι) (f : ι → DM.SL) (a : E)
    {L : Subfield E} (hf : full ≤ L) (ha : a ∈ L) :
    ∃ x ∈ L, ∀ i ∈ s, Reads ν (act (f i) x) (if ν (act (f i) a - 1) < 1 then 1 else 0) := by
  obtain ⟨b,hb,m,hp,hl,ht⟩ := hv.threshold (s.image fun i => act (f i) a - 1)
  refine ⟨b/(b+(a-1)^m),L.div_mem (hf hb)
    (L.add_mem (hf hb) (L.pow_mem (L.sub_mem ha L.one_mem) _)),fun i hi => ?_⟩
  rw [map_div₀,map_add,map_pow,map_sub,map_one,full_iff.mp hb]
  exact selected hp hl m (ht _ (mem_image_of_mem _ hi))
end GLPrime.ModularField
end
end
-- Inertia.Trace
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {ν : Valuation E Γ}
  {G : Type*} [Group G] {ρ : DM.SL →* G} {t : G → DM.SL} {U : Subgroup DM.SL}
def partialTrace (t : G → DM.SL) (s : Finset G) (a : E) := ∑ g ∈ s, act (t g) a
def weakTrace (t : G → DM.SL) (s : Finset G) (u : R) := ∑ g ∈ s, move (t g) u
lemma lift_trace (t : G → DM.SL) (s : Finset G) (u : R) :
    liftR (weakTrace t s u) = partialTrace t s (liftR u) := by
  simp only [weakTrace,partialTrace,map_sum,act_lift]
lemma partial_full (s : Finset G)
    (h : ∀ u : R, liftR u ∈ space ρ → partialTrace t s (liftR u) ∈ full)
    (ha : a ∈ space ρ) : partialTrace t s a ∈ full := by
  obtain ⟨u,v,hv,hs,he⟩ := fraction a
  have hm := (space ρ).mul_mem ha (full_le _ hs.full_mem)
  rw [he] at hm
  have hc : partialTrace t s a * liftR v = partialTrace t s (liftR u) := by
    simp only [partialTrace,← he,map_mul,full_iff.mp hs.full_mem,sum_mul]
  rw [(eq_div_iff (lift_ne hv)).mpr hc]
  exact full.div_mem (h u hm) hs.full_mem
lemma trace_witness (ρ : DM.SL →* G) (t : G → DM.SL) (s : Finset G) :
    ∃ u : R, liftR u ∈ space ρ ∧
      (Stable (weakTrace t s u) → ∀ a ∈ space ρ, partialTrace t s a ∈ full) := by
  by_cases h : ∀ u : R, liftR u ∈ space ρ → partialTrace t s (liftR u) ∈ full
  · exact ⟨0,by rw [map_zero];exact (space ρ).zero_mem,fun _ _ ha => partial_full s h ha⟩
  push Not at h
  obtain ⟨u,hu,hn⟩ := h
  exact ⟨u,hu,fun h => (hn (by rw [← lift_trace];exact h.full_mem)).elim⟩
variable [Fintype G]
lemma selector_trace (ht : Function.RightInverse t ρ) (s : Finset G)
    (ha : a ∈ space ρ) (hb : b ∈ space ρ)
    (hx : ∀ g, Reads ν (act (t g) a) (if g ∈ s then 1 else 0))
    (hy : ∀ g, ν (act (t g) b) ≤ 1) :
    ∃ c ∈ full, Reads ν (partialTrace t s b) c := by
  refine ⟨_,trace_full ht ((space ρ).mul_mem ha hb),Reads.symm ?_⟩
  have he := Reads.sum univ (fun g _ => (hx g).mul (Reads.refl (hy g)))
  simp only [map_mul]
  simpa only [ite_mul,one_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter,partialTrace]
    using he
end GLPrime.ModularField
end
end
-- Inertia.Count
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {ν : Valuation E Γ}
  {G : Type*} [Group G] {ρ : DM.SL →* G} {t : G → DM.SL} {U : Subgroup DM.SL}
def SmallNat (ν : Valuation E Γ) (d : ℕ) := ∀ m : ℕ, 0 < m → m ≤ d → ν (m:E) = 1
lemma SmallNat.cancel (hn : SmallNat ν d) {m n : ℕ} (hm : m ≤ n) (he : n ≤ d)
    (h : Reads ν (n:E) (m:E)) : n = m := by
  by_contra hc
  have hh := hn (n-m) (Nat.sub_pos_of_lt (lt_of_le_of_ne hm (Ne.symm hc)))
    ((Nat.sub_le n m).trans he)
  rw [Nat.cast_sub hm] at hh
  exact h.sub.ne hh
lemma trace_count (ht : Function.RightInverse t ρ) (s : Finset G)
    (ha : a ∈ space ρ) (hx : ∀ g, Reads ν (act (t g) a) (if g ∈ s then 1 else 0))
    (hb : partialTrace t s a ∈ full) (A : DM.SL) :
    Reads ν (partialTrace t s a) ((s.filter (fun g => ρ A * g ∈ s)).card:E) := by
  have he (g : G) : act A (act (t g) a) = act (t (ρ A * g)) a := by
    change (act A * act (t g)) a = _
    rw [← map_mul]
    exact act_equal ha (by rw [map_mul,ht _,ht _])
  rw [← full_iff.mp hb A,partialTrace,map_sum]
  simp only [he]
  simpa only [← sum_filter,sum_const,nsmul_eq_mul,mul_one] using
    Reads.sum s (fun g _ => hx (ρ A * g))
lemma trace_invariant {d : ℕ} (ht : Function.RightInverse t ρ) (s : Finset G)
    (ha : a ∈ space ρ) (hx : ∀ g, Reads ν (act (t g) a) (if g ∈ s then 1 else 0))
    (hb : partialTrace t s a ∈ full) (hn : SmallNat ν d) (hs : s.card ≤ d) (h1 : 1 ∈ s)
    (A : DM.SL) : ρ A ∈ s := by
  have hf : Reads ν (partialTrace t s a) (s.card:E) := by
    simpa using trace_count ht s ha hx hb 1
  let r := s.filter (fun g => ρ A * g ∈ s)
  have hl : r ⊆ s := filter_subset _ _
  have hc := hn.cancel (card_le_card hl) hs (hf.symm.trans (trace_count ht s ha hx hb A))
  have he : r = s := eq_of_subset_of_card_le hl hc.le
  have hm : (1:G) ∈ r := he.symm ▸ h1
  simpa using (mem_filter.mp hm).2
end GLPrime.ModularField
end
end
-- Inertia.Fixed
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {ν : Valuation E Γ}
  {G : Type*} [Group G] {ρ : DM.SL →* G} {t : G → DM.SL} {U : Subgroup DM.SL}
def Test (ν : Valuation E Γ) (w : Finset R) :=
  ∀ u ∈ w, (∀ A : DM.SL, ν (act A (liftR u)) ≤ 1) ∧ ∀ b ∈ full, Reads ν (liftR u) b → Stable u
def Inert (ν : Valuation E Γ) (L : Subfield E) :=
  ∀ a ∈ L, Reads ν a 1 → ∀ A, Reads ν (act A a) 1
theorem fixed_test [Fintype G] (ρ : DM.SL →* G) (t : G → DM.SL)
    (ht : Function.RightInverse t ρ) :
    ∃ w : Finset R, ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (ν : Valuation E Γ), SmallValue ν → SmallNat ν (Fintype.card G) →
      Test ν w → Inert ν (space ρ) := by
  choose u hu hs using trace_witness ρ t
  let v : Finset G → R := fun s => weakTrace t s (u s)
  refine ⟨univ.image u ∪ univ.image v,fun Γ _ ν hv hn hw a ha hp A => ?_⟩
  let s := univ.filter fun g => ν (act (t g) a - 1) < 1
  have hs₁ : 1 ∈ s := mem_filter.mpr ⟨mem_univ _,by rw [ha _ (ht 1)];exact hp.sub⟩
  obtain ⟨x,hx,hx'⟩ := selector hv univ t a (full_le ρ) ha
  have hr (g : G) : Reads ν (act (t g) x) (if g ∈ s then 1 else 0) := by
    simpa only [s,mem_filter,mem_univ,true_and] using hx' g (mem_univ _)
  obtain ⟨c,hc,he⟩ := selector_trace ht s hx (hu s) hr (fun g =>
    (hw (u s) (mem_union_left _ (mem_image_of_mem _ (mem_univ _)))).1 (t g))
  have hj := (hw (v s) (mem_union_right _ (mem_image_of_mem _ (mem_univ _)))).2 c hc
  have hz : partialTrace t s x ∈ full := hs s (hj (by unfold v;rw [lift_trace];exact he)) x hx
  have hm := trace_invariant ht s hx hr hz hn (card_le_univ _) hs₁ A
  have hf := (mem_filter.mp hm).2
  rw [act_equal ha (ht (ρ A))] at hf
  exact Reads.at_one.mpr hf
end GLPrime.ModularField
end
end
-- Kummer.Integral
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
variable {U : Subgroup DM.SL} {ζ ξ : ℍ} {χ : U →* ℂ} {a' b' c' : E} {σ : ℂ ≃+* ℂ}
variable [NeZero N]
lemma Shift.sum (s : Finset ι) (f g : ι → E) (h : ∀ i, Shift N σ (f i) (g i)) :
    Shift N σ (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty];exact Shift.zero
  | @insert x s hx ih => rw [sum_insert hx,sum_insert hx];exact (h x).add ih
lemma Stable.shift (h : Stable u) (N : ℕ) [NeZero N]
    (hj : Registry.invariant ζ = σ (Registry.invariant ξ)) :
    ∃ v : R, Shift N σ (liftR u) (liftR v) ∧ atPoint ζ v = σ (atPoint ξ u) := by
  obtain ⟨P,hP⟩ := h.expression
  rw [← hP]
  clear hP
  induction P using Polynomial.induction_on' with
  | add P Q hp hq =>
    obtain ⟨v,hv,h⟩ := hp
    obtain ⟨w,hw,g⟩ := hq
    refine ⟨v+w,?_,?_⟩
    · rw [map_add,map_add,map_add];exact hv.add hw
    rw [map_add,h,g,map_add,map_add,map_add]
  | monomial n z =>
    refine ⟨algebraMap ℂ R (σ z) * j^n,?_,?_⟩
    · rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,Polynomial.aeval_C,map_pow,
        Polynomial.aeval_X,map_mul,map_pow,map_mul,map_pow]
      have ht := Shift.const N σ z
      rw [IsScalarTower.algebraMap_apply ℂ R E,IsScalarTower.algebraMap_apply ℂ R E] at ht
      exact ht.mul ((Shift.invariant N σ).pow _)
    simp only [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,Polynomial.aeval_C,map_pow,
      Polynomial.aeval_X]
    simp only [j_at,hj,AlgHom.commutes,show ∀ x : ℂ, algebraMap ℂ ℂ x = x
      from fun _ => rfl]
theorem Shift.recurrence (hs : Shift N σ (liftR u) b) : Recurrence b := by
  obtain ⟨m,f,hf,h₁⟩ := weak_relation u
  obtain ⟨ζ⟩ := (inferInstance : Nonempty ℍ)
  obtain ⟨ξ,hξ⟩ := j_onto (σ.symm (Registry.invariant ζ))
  have hj : Registry.invariant ζ = σ (Registry.invariant ξ) := by rw [hξ,RingEquiv.apply_symm_apply]
  choose g hg _ using fun i => (hf i).shift N hj
  refine ⟨m,g,?_⟩
  have he := hs.pow m
  rw [h₁] at he
  exact he.unique (Shift.sum _ _ _ fun i => (hg i).mul (hs.pow i))
theorem Shift.order (hs : Shift N σ (liftR u) b) (hu : u ≠ 0) (ζ : ℍ) :
    0 ≤ ord ζ b := by
  have hb : b ≠ 0 := by
    rintro rfl
    exact lift_ne hu (hs.symm.unique Shift.zero)
  exact hs.recurrence.order hb ζ
end GLPrime.ModularField
end
end
-- Kummer.Unit
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
variable {U : Subgroup DM.SL} {ζ ξ : ℍ} {χ : U →* ℂ} {a' b' c' : E} {σ : ℂ ≃+* ℂ}
variable [NeZero N]
def orbitProduct (u : R) := ∏ v ∈ deck u, v
lemma product_ne (h : ∀ A : DM.SL, atPoint ξ (move A u) ≠ 0) :
    atPoint ξ (orbitProduct u) ≠ 0 := by
  rw [orbitProduct,map_prod]
  apply prod_ne_zero_iff.mpr
  intro v hv
  obtain ⟨A,rfl⟩ := mem_deck.mp hv
  exact h A
lemma Shift.ne (hs : Shift N σ a b) (ha : a ≠ 0) : b ≠ 0 := by
  rintro rfl
  exact ha (hs.symm.unique Shift.zero)
lemma Shift.unit_order (hN : 4 ≤ N) (hs : Shift N σ (liftR u) b)
    (hu : liftR u ∈ principal N) (hj : Registry.invariant ζ = σ (Registry.invariant ξ))
    (h : ∀ A : DM.SL, atPoint ξ (move A u) ≠ 0) : ord ζ b = 0 := by
  have hx := product_ne h
  have hd : u ∣ orbitProduct u := dvd_prod_of_mem id (in_deck u)
  obtain ⟨v,hv⟩ := hd
  have hz : u*v ≠ 0 := fun he => hx (by rw [hv,he,map_zero])
  have hnu := left_ne_zero_of_mul hz
  have hnv := right_ne_zero_of_mul hz
  have hy : liftR (orbitProduct u) ∈ full := full_iff.mpr fun A => by
    rw [act_lift];exact congrArg liftR (norm_fixed u A)
  have hw : liftR v ∈ principal N := by
    have he := full_le (label N) hy
    rw [hv,map_mul] at he
    simpa only [mul_div_cancel_left₀ _ (lift_ne hnu)] using (principal N).div_mem he hu
  obtain ⟨c,_,hc⟩ := transport hN σ hw
  obtain ⟨w,hw₁,hw₂⟩ := (norm_fixed u).shift N hj
  have h₀ : atPoint ζ w ≠ 0 := by rw [hw₂];exact (map_ne_zero _).mpr hx
  have hw₀ : w ≠ 0 := fun ee => h₀ (by rw [ee,map_zero])
  have he : b * c = liftR w := by
    change Shift N σ (liftR (orbitProduct u)) (liftR w) at hw₁
    rw [hv,map_mul] at hw₁
    exact (hs.mul hc).unique hw₁
  have hh := congrArg (ord ζ) he
  rw [ord_mul ζ (hs.ne (lift_ne hnu)) (hc.ne (lift_ne hnv)),ord_lift _ hw₀,mult_unit _ h₀] at hh
  have hb := hs.order hnu ζ
  have hcc := hc.order hnv ζ
  omega
end GLPrime.ModularField
end
end
