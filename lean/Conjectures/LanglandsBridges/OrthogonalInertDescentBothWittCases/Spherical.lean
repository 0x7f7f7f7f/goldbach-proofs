import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Span.Basic
import Conjectures.LanglandsBridges.OrthogonalInertDescentBothWittCases.Flags

/- 用双陪集求和构造球商，经相邻交换和末根反射整理参数。 -/

namespace LiuInert

noncomputable section
namespace IFreq

abbrev Triple (k : Type) := Fin 3 → k

variable {k : Type} [NontriviallyNormedField k] {q : ℕ}

def Q (X : Triple k) : k := X 0 * X 1 + X 2 ^ 2
def size (X : Triple k) : ℝ := max (max (max (max 1 ‖X 0‖) ‖X 1‖) ‖X 2‖) ‖Q X‖

def Reps (k : Type) [NontriviallyNormedField k] (q : ℕ) :=
  ∃ r : Fin q → k, (∀ i, ‖r i‖ ≤ 1) ∧
    ∀ x : k, ‖x‖ ≤ 1 → ∃! i, ‖x-r i‖ < 1

structure Balls (k : Type) [NontriviallyNormedField k] (q : ℕ) : Prop where
  large : 2 ≤ q
  na : ∀ x y : k, ‖x+y‖ ≤ max ‖x‖ ‖y‖
  level : ∀ x : k, ∃ m : ℕ, max 1 ‖x‖ = (q:ℝ)^m
  digits : ∀ m : ℕ, ∃ u : Fin q → k, (∀ i, ‖u i‖ ≤ (q:ℝ)^(m+1)) ∧
    ∀ x : k, ‖x‖ ≤ (q:ℝ)^(m+1) → ∃! i, ‖x+u i‖ ≤ (q:ℝ)^m

theorem balls (q : ℕ) (ord : k → ℤ) (π : k) (hq : 2 ≤ q)
    (hu : ∀ x y : k, ‖x+y‖ ≤ max ‖x‖ ‖y‖) (hp : π ≠ 0) (ho : ord π = 1)
    (hnorm : ∀ x : k, x ≠ 0 → ‖x‖ = (q:ℝ)^(-ord x)) (hr : Reps k q) :
    Balls k q := by
  have hq' : (1:ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hq0 := zero_lt_one.trans hq'
  refine ⟨hq,hu,fun x => ?_,fun m => ?_⟩
  · by_cases h : ‖x‖ ≤ 1
    · exact ⟨0,by rw [max_eq_left h,pow_zero]⟩
    have hn : x ≠ 0 := fun e => h (by rw [e,norm_zero]; exact zero_le_one)
    have hpos : 0 < -ord x := by
      rw [← zpow_lt_zpow_iff_right₀ hq',zpow_zero,← hnorm _ hn]
      exact not_le.mp h
    exact ⟨(-ord x).toNat,by rw [max_eq_right (not_le.mp h).le,hnorm _ hn,
      ← zpow_natCast,Int.toNat_of_nonneg hpos.le]⟩
  · obtain ⟨r,hr,hr'⟩ := hr
    let s := (π⁻¹)^(m+1)
    have hs : ‖s‖ = (q:ℝ)^(m+1) := by
      rw [show s = (π⁻¹)^(m+1) from rfl,norm_pow,norm_inv,hnorm _ hp,ho,zpow_neg_one,inv_inv]
    have hs0 : s ≠ 0 := pow_ne_zero _ (inv_ne_zero hp)
    have hpos := pow_pos hq0 (m+1)
    have hdis (z : k) : ‖z‖ < (q:ℝ)^(m+1) ↔ ‖z‖ ≤ (q:ℝ)^m := by
      by_cases hz : z = 0
      · rw [hz,norm_zero]
        exact iff_of_true hpos (pow_pos hq0 _).le
      rw [hnorm _ hz,← zpow_natCast,← zpow_natCast,zpow_lt_zpow_iff_right₀ hq',
        zpow_le_zpow_iff_right₀ hq']
      omega
    refine ⟨fun i => -(s*r i),fun i => ?_,fun x hx => ?_⟩
    · rw [norm_neg,norm_mul,hs]
      exact mul_le_of_le_one_right hpos.le (hr i)
    have hx' : ‖x/s‖ ≤ 1 := by
      rw [norm_div,hs,div_le_iff₀ hpos,one_mul]
      exact hx
    have he (i : Fin q) : ‖x + -(s*r i)‖ ≤ (q:ℝ)^m ↔ ‖x/s-r i‖ < 1 := by
      rw [← hdis,show x + -(s*r i) = s*(x/s-r i) by
        rw [mul_sub,mul_div_cancel₀ _ hs0,sub_eq_add_neg],norm_mul,hs]
      conv_rhs => rw [← mul_lt_mul_iff_right₀ hpos,mul_one]
    obtain ⟨i,hi,he'⟩ := hr' _ hx'
    exact ⟨i,(he i).mpr hi,fun j hj => he' j ((he j).mp hj)⟩

namespace Balls

variable (B : Balls k q)

include B

theorem big : (1:ℝ) < q := by exact_mod_cast (show 1 < q by have := B.large; omega)
theorem pos : (0:ℝ) < q := zero_lt_one.trans B.big

theorem add_le {x y : k} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖x+y‖ ≤ r := (B.na x y).trans (max_le hx hy)

theorem sub_le {x y : k} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖x-y‖ ≤ r := by
  rw [sub_eq_add_neg]
  exact B.add_le hx (by rw [norm_neg];exact hy)

theorem translate (x y : k) {r : ℝ} (hy : ‖y‖ ≤ r) :
    max r ‖x+y‖ = max r ‖x‖ := by
  apply le_antisymm
  · exact max_le (le_max_left _ _) (B.add_le (le_max_right _ _) (hy.trans (le_max_left _ _)))
  · apply max_le (le_max_left _ _)
    have he := B.sub_le (le_max_right r ‖x+y‖) (hy.trans (le_max_left _ _))
    rwa [add_sub_cancel_right] at he

theorem small_shift {x y : k} (hy : ‖y‖ < ‖x‖) : ‖x+y‖ = ‖x‖ := by
  have he := B.translate x y le_rfl
  rw [max_eq_right hy.le] at he
  exact (max_choice ‖y‖ ‖x+y‖).resolve_left (by rw [he];exact hy.ne') |>.symm.trans he

end Balls
end IFreq
end

noncomputable section
namespace Inert

structure Scale (k : Type) [NontriviallyNormedField k] (q : ℕ) (ord : k → ℤ) (π : k) : Prop where
  ds : IFreq.Balls k q
  hp : π ≠ 0
  ho : ord π = 1
  hn : ∀ x : k, x ≠ 0 → ‖x‖ = (q : ℝ)^(-ord x)

namespace Scale
variable {k : Type} [NontriviallyNormedField k] {q : ℕ} {ord : k → ℤ} {π : k}
    (s : Scale k q ord π)
include s

theorem qnz : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := s.ds.large; omega)

theorem ord_one : ord 1 = 0 := by
  apply neg_injective
  apply (zpow_right_inj₀ s.ds.pos s.ds.big.ne').mp
  rw [← s.hn 1 one_ne_zero,norm_one,neg_zero,zpow_zero]

theorem ord_norm {x : k} (h : ‖x‖ = 1) : ord x = 0 := by
  have hx : x ≠ 0 := by rintro rfl; simp at h
  apply neg_injective
  apply (zpow_right_inj₀ s.ds.pos s.ds.big.ne').mp
  rw [← s.hn x hx,h,neg_zero,zpow_zero]

theorem ord_mul {x y : k} (hx : x ≠ 0) (hy : y ≠ 0) :
    ord (x*y) = ord x + ord y := by
  apply neg_injective
  apply (zpow_right_inj₀ s.ds.pos s.ds.big.ne').mp
  rw [← s.hn _ (mul_ne_zero hx hy),norm_mul,s.hn x hx,s.hn y hy,neg_add,
    zpow_add₀ s.ds.pos.ne']

theorem ord_inv {x : k} (hx : x ≠ 0) : ord (x⁻¹) = -ord x := by
  have h := s.ord_mul hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx,s.ord_one] at h
  omega

theorem ord_div {x y : k} (hx : x ≠ 0) (hy : y ≠ 0) : ord (x/y) = ord x - ord y := by
  rw [div_eq_mul_inv,s.ord_mul hx (inv_ne_zero hy), s.ord_inv hy,sub_eq_add_neg]

theorem norm_pow_pi (l : ℕ) : ‖π^l‖ = (q:ℝ)^(-(l:ℤ)) := by
  rw [norm_pow, s.hn _ s.hp,s.ho,zpow_neg_one,inv_pow,zpow_neg,zpow_natCast]

theorem relevel {x : k} (hx : x ≠ 0) {m : ℕ} (h : 1 < ‖x‖)
    (hm : max 1 ‖x‖ = (q:ℝ)^m) : -ord x = (m:ℤ) := by
  rw [max_eq_right h.le,s.hn _ hx, ← zpow_natCast] at hm
  exact zpow_right_injective₀ s.ds.pos s.ds.big.ne' hm

theorem finite_bound {ι : Type} [Fintype ι] (x : ι → k) :
    ∃ m : ℕ, ∀ i, ‖x i‖ ≤ (q:ℝ)^m := by
  classical
  choose t ht using fun i => s.ds.level (x i)
  refine ⟨Finset.univ.sup t,fun i => ?_⟩
  exact (le_max_right _ _).trans ((ht i).le.trans ((pow_le_pow_iff_right₀ s.ds.big).mpr
    (Finset.le_sup (f:=t) (Finset.mem_univ i))))

end Scale
end Inert
end

namespace IT

variable {D V : Type} [Group D]

def shift (a : D) (f : D → V) : D → V := fun x => f (x*a)

structure Test (S : Set (D → V)) : Prop where
  finite : S.Finite
  values : ∀ f ∈ S, (Set.range f).Finite
  stable : ∀ f ∈ S, ∀ a, shift a f ∈ S

def Balanced {T : Type} (S : Set (D → V)) (c : T → D) : Prop :=
  ∀ a : D, ∃ e : Equiv.Perm T, ∀ i, ∀ f ∈ S, f (c (e i)) = f (c i * a)

theorem Test.union {S U : Set (D → V)} (hs : Test S) (hu : Test U) :
    Test (S ∪ U) := by
  refine ⟨hs.finite.union hu.finite,?_,?_⟩
  · rintro f (h|h)
    · exact hs.values f h
    · exact hu.values f h
  · rintro f (h|h) a
    · exact Or.inl (hs.stable f h a)
    · exact Or.inr (hu.stable f h a)

theorem Balanced.mono {S U : Set (D → V)} {T : Type} {c : T → D}
    (h : Balanced S c) (hs : U ⊆ S) : Balanced U c := by
  intro a
  obtain ⟨e,he⟩ := h a
  exact ⟨e,fun i f hf => he i f (hs hf)⟩

/-- One finite list averages any prescribed finite family of functions whose
right translates remain in that family. No topology on D is required. -/
theorem Test.balanced {S : Set (D → V)} (hs : Test S) :
    ∃ (T : Type) (_ : Fintype T) (_ : Nonempty T) (c : T → D), Balanced S c := by
  classical
  let _ : Fintype ↥S := hs.finite.fintype
  let _ (f : ↥S) : Fintype ↥(Set.range f.val) := (hs.values f.val f.property).fintype
  let z (x : D) : (f : ↥S) → ↥(Set.range f.val) := fun f => ⟨f.val x, Set.mem_range_self x⟩
  let T := ↥(Set.range z)
  let c : T → D := fun i => i.property.choose
  have hc (i : T) : z (c i) = i.val := i.property.choose_spec
  have sep (i j : T) (h : ∀ f ∈ S, f (c i) = f (c j)) : i = j := by
    apply Subtype.ext
    rw [← hc,← hc]
    exact funext fun f => Subtype.ext (h f.val f.property)
  let L (a : D) (i : T) : T := ⟨z (c i * a),Set.mem_range_self _⟩
  have he (a : D) (i : T) (f : D → V) (hf : f ∈ S) : f (c (L a i)) = f (c i*a) :=
    congrArg Subtype.val (congrFun (hc (L a i)) ⟨f,hf⟩)
  have hinv (a b : D) (hab : a*b = 1) (i : T) : L b (L a i) = i := by
    apply sep
    intro f hf
    rw [he _ _ _ hf]
    exact (he a i (shift b f) (hs.stable _ hf b)).trans (by rw [shift,mul_assoc,hab,mul_one])
  refine ⟨T,Fintype.ofFinite T,⟨z 1,Set.mem_range_self _⟩,c,fun a => ?_⟩
  exact ⟨⟨L a,L a⁻¹,hinv _ _ (mul_inv_cancel _),hinv _ _ (inv_mul_cancel _)⟩,he a⟩

variable [AddCommGroup V]

def MeanZero (w : D → V) : Prop :=
  ∃ S : Set (D → V), Test S ∧
    ∀ (T : Type) [Fintype T] (c : T → D), Balanced S c → ∑ i, w (c i) = 0

theorem meanZero_zero : MeanZero (fun _ : D => (0 : V)) := by
  refine ⟨∅,⟨Set.finite_empty,by simp,by simp⟩,?_⟩
  intro T _ c hc
  simp

theorem MeanZero.add {u v : D → V} (hu : MeanZero u) (hv : MeanZero v) :
    MeanZero (fun x => u x + v x) := by
  obtain ⟨S,hS,hu⟩ := hu
  obtain ⟨T,hT,hv⟩ := hv
  refine ⟨S ∪ T,hS.union hT,?_⟩
  intro I _ c hc
  rw [Finset.sum_add_distrib,hu I c (hc.mono Set.subset_union_left),
    hv I c (hc.mono Set.subset_union_right),add_zero]

variable [Module ℂ V]

theorem MeanZero.smul {u : D → V} (hu : MeanZero u) (a : ℂ) :
    MeanZero (fun x => a • u x) := by
  obtain ⟨S,hS,hu⟩ := hu
  refine ⟨S,hS,?_⟩
  intro T _ c hc
  rw [← Finset.smul_sum,hu T c hc,smul_zero]

theorem cancel_count {m : ℕ} (hm : m ≠ 0) {w : V} (h : m • w = 0) : w = 0 := by
  have he : (m : ℂ) • w = 0 := by rwa [Nat.cast_smul_eq_nsmul]
  exact (smul_eq_zero.mp he).resolve_left (Nat.cast_ne_zero.mpr hm)

theorem MeanZero.const {v : V} (h : MeanZero (fun _ : D => v)) : v = 0 := by
  obtain ⟨S,hS,hz⟩ := h
  obtain ⟨T,_,_,c,hc⟩ := hS.balanced
  have e := hz T c hc
  rw [Finset.sum_const,Finset.card_univ] at e
  exact cancel_count Fintype.card_ne_zero e

theorem meanZero_of_shifts (u : D → V)
    (hr : (Set.range (fun a => shift a u)).Finite)
    (hv : (Set.range u).Finite) {r : ℕ} (hne : r ≠ 0) (a : Fin r → D)
    (hz : ∀ x, ∑ i, u (x * a i) = 0) : MeanZero u := by
  let S := Set.range fun a => shift a u
  have hs : Test S := by
    refine ⟨hr,?_,?_⟩
    · rintro _ ⟨b,rfl⟩
      exact hv.subset fun _ ⟨x,hx⟩ => ⟨x*b,hx⟩
    · rintro _ ⟨b,rfl⟩ c
      exact ⟨c*b,funext fun x => by simp only [shift,mul_assoc]⟩
  have hu : u ∈ S := ⟨1,funext fun x => by simp [shift]⟩
  refine ⟨S,hs,?_⟩
  intro T _ c hc
  have he (j) : ∑ i, u (c i * a j) = ∑ i, u (c i) := by
    obtain ⟨e,he⟩ := hc (a j)
    exact (Finset.sum_congr rfl fun i _ => (he i _ hu).symm).trans
      (Equiv.sum_comp e fun i => u (c i))
  apply cancel_count hne
  have h : ∑ j, ∑ i, u (c i * a j) = 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun i _ => hz _
  simpa only [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin] using h

end IT

namespace IT

variable {G V : Type} [Group G]

structure Cover (K : Subgroup G) (g : G) {r : ℕ} (b : Fin r → G) : Prop where
  disjoint : ∀ i j, (b i)⁻¹ * b j ∈ K → i = j
  covers : ∀ x : G, (∃ h l, h ∈ K ∧ l ∈ K ∧ x = h*g*l) ↔ ∃ i, (b i)⁻¹ * x ∈ K

variable {K : Subgroup G} {g : G} {r : ℕ} {b : Fin r → G}

theorem Cover.mem (c : Cover K g b) (i : Fin r) :
    ∃ h l, h ∈ K ∧ l ∈ K ∧ b i = h*g*l := by
  exact (c.covers _).mpr ⟨i,by simpa only [inv_mul_cancel] using K.one_mem⟩

theorem Cover.hit (c : Cover K g b) (k : ↥K) :
    ∃ i, (b i)⁻¹ * (k.val * g) ∈ K :=
  (c.covers _).mp ⟨k.val,1,k.property,K.one_mem,(mul_one _).symm⟩

theorem Cover.left (c : Cover K g b) (k : ↥K) :
    ∃ d : Equiv.Perm (Fin r), ∀ i, (b (d i))⁻¹ * (k.val * b i) ∈ K := by
  have h (i) : ∃ j, (b j)⁻¹ * (k.val * b i) ∈ K := by
    obtain ⟨u,l,hu,hl,he⟩ := c.mem i
    exact (c.covers _).mp ⟨k.val*u,l,K.mul_mem k.property hu,hl,by simp only [he,mul_assoc]⟩
  choose d hd using h
  have hinj : Function.Injective d := by
    intro i j hij
    have hs := K.mul_mem (K.inv_mem (hd i)) (hd j)
    rw [hij,mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left,mul_inv_rev,mul_assoc,
      inv_mul_cancel_left] at hs
    exact c.disjoint i j hs
  exact ⟨Equiv.ofBijective d ⟨hinj,Finite.surjective_of_injective hinj⟩,hd⟩

theorem right_const {T : Type} {f : G → T} (hr : ∀ x a, a ∈ K → f (x*a) = f x)
    {x y : G} (h : x⁻¹*y ∈ K) : f y = f x := by
  simpa only [mul_inv_cancel_left] using hr x _ h

variable [AddCommGroup V] [Module ℂ V]

def defect (ρ : G →* Module.End ℂ V) (v : V) (φ : G → ℂ) (x : G) : V :=
  ρ x v - φ x • v

theorem orbit_mean (ρ : G →* Module.End ℂ V) (v : V) (φ : G → ℂ)
    (hvK : ∀ a, a ∈ K → ρ a v = v) (hφK : ∀ x a, a ∈ K → φ (x*a) = φ x)
    (c : Cover K g b) (heq : (∑ i, ρ (b i) v) = (∑ i, φ (b i)) • v) :
    MeanZero (fun k : ↥K => ρ k.val (ρ g v) - φ (k.val*g) • v) := by
  let u (k : ↥K) := defect ρ v φ (k.val*g)
  have hr (x l : G) (hl : l ∈ K) : defect ρ v φ (x*l) = defect ρ v φ x := by
    rw [defect,defect,map_mul,mul_apply_eq_comp,hvK l hl,hφK _ l hl]
  have fr : (Set.range u).Finite := by
    apply (Set.finite_range fun i => defect ρ v φ (b i)).subset
    rintro _ ⟨k,rfl⟩
    obtain ⟨i,hi⟩ := c.hit k
    exact ⟨i,(right_const hr hi).symm⟩
  have fs : (Set.range fun a => shift a u).Finite := by
    apply (Set.finite_range fun i (k : ↥K) => defect ρ v φ (k.val*b i)).subset
    rintro _ ⟨a,rfl⟩
    obtain ⟨i,hi⟩ := c.hit a
    refine ⟨i,funext fun k => ?_⟩
    change defect ρ v φ (k.val*b i) = defect ρ v φ (k.val*a.val*g)
    rw [mul_assoc]
    exact (right_const hr (by rwa [mul_inv_rev,mul_assoc,inv_mul_cancel_left])).symm
  choose h l hh hl hb using c.mem
  let A (i) : ↥K := ⟨h i,hh i⟩
  obtain ⟨i,_⟩ := c.hit 1
  have hz : MeanZero u := by
    apply meanZero_of_shifts u fs fr (Nat.ne_of_gt (Fin.pos i)) A
    intro k
    have hu (j) : u (k*A j) = defect ρ v φ (k.val*b j) := by
      change defect ρ v φ (k.val*h j*g) = _
      rw [hb j,← mul_assoc,hr _ _ (hl j),mul_assoc]
    obtain ⟨d,hd⟩ := c.left k
    have he : ∑ j, φ (k.val*b j) = ∑ j, φ (b j) :=
      (Finset.sum_congr rfl fun j _ => right_const hφK (hd j)).trans
        (Equiv.sum_comp d fun j => φ (b j))
    simp only [hu,defect,map_mul,mul_apply_eq_comp]
    rw [Finset.sum_sub_distrib,← Finset.sum_smul,← map_sum,heq,map_smul,hvK _ k.property,he,sub_self]
  simpa only [u,defect,map_mul,mul_apply_eq_comp] using hz

end IT

noncomputable section
namespace Inert

variable {k G : Type} [NontriviallyNormedField k] [Group G] {n q : ℕ}
    {g : G →* M k n} {a b : G} {ord : k → ℤ} {π : k}

def dv (g : G →* M k n) (ord : k → ℤ) (x : G) (i : J n) := ord (g x (e i) (e i))
def ev (δ : J n → ℂ) (t : J n → ℤ) := ∏ i, (δ i)^(t i)
def chi (g : G →* M k n) (ord : k → ℤ) (δ : J n → ℂ) (x : G) :=
  ev δ (dv g ord x)

def BK (g : G →* M k n) := ∀ x, ∃ b, B g b ∧ K g (b⁻¹*x)

def phi (h : BK g) (ord : k → ℤ) (δ : J n → ℂ) (x : G) :=
  chi g ord δ (h x).choose

theorem dv_mul (s : Scale k q ord π) (hg : model g) (ha : B g a) (hb : B g b) :
    dv g ord (a*b) = dv g ord a + dv g ord b := by
  funext i
  rw [dv,Pi.add_apply,dv,dv,bdiag ha hb,s.ord_mul (bne hg ha _) (bne hg hb _)]

theorem dv_int (s : Scale k q ord π) (hg : model g) (ha : B g a) (hk : K g a) :
    dv g ord a = 0 := by
  funext i
  exact s.ord_norm (bknorm s.ds.na hg ha hk _)

theorem dv_unique (s : Scale k q ord π) (hg : model g)
    (ha : B g a) (hb : B g b) (hk : K g (a⁻¹*b)) :
    dv g ord a = dv g ord b := by
  have hv := dv_mul s hg ha (bmul (binv hg ha) hb)
  rw [mul_inv_cancel_left,dv_int s hg (bmul (binv hg ha) hb) hk,add_zero] at hv
  exact hv.symm

theorem ev_add {δ : J n → ℂ} (hd : ∀ i, δ i ≠ 0) (t u : J n → ℤ) :
    ev δ (t+u) = ev δ t * ev δ u := by
  simp only [ev,Pi.add_apply,zpow_add₀ (hd _),Finset.prod_mul_distrib]

theorem chi_mul (s : Scale k q ord π) (hg : model g) {δ : J n → ℂ}
    (hd : ∀ i, δ i ≠ 0) (ha : B g a) (hb : B g b) :
    chi g ord δ (a*b) = chi g ord δ a * chi g ord δ b := by
  rw [chi,dv_mul s hg ha hb,ev_add hd]
  rfl

theorem phi_at (s : Scale k q ord π) (hg : model g) (h : BK g) (δ : J n → ℂ)
    (x : G) (hb : B g b) (hk : K g (b⁻¹*x)) :
    phi h ord δ x = chi g ord δ b := by
  obtain ⟨ha,ha'⟩ := (h x).choose_spec
  have he := kmul s.ds.na ha' (kinv s.ds.na hg hk)
  rw [mul_inv_rev,inv_inv,← mul_assoc, mul_inv_cancel_right] at he
  exact congrArg (ev δ) (dv_unique s hg ha hb he)

theorem phi_b (s : Scale k q ord π) (hg : model g) (h : BK g) (δ : J n → ℂ)
    (hb : B g b) : phi h ord δ b = chi g ord δ b :=
  phi_at s hg h δ b hb (by rw [inv_mul_cancel];exact kone g)

theorem phi_one (s : Scale k q ord π) (hg : model g) (h : BK g) (δ : J n → ℂ) :
    phi h ord δ 1 = 1 := by
  rw [phi_b s hg h δ (bone _),chi,dv_int s hg (bone _) (kone _)]
  simp [ev]

theorem phi_k (s : Scale k q ord π) (hg : model g) (h : BK g) (δ : J n → ℂ)
    (x a : G) (ha : K g a) : phi h ord δ (x*a) = phi h ord δ x := by
  obtain ⟨hb,hk⟩ := (h x).choose_spec
  exact phi_at s hg h δ _ hb (by rw [← mul_assoc];exact kmul s.ds.na hk ha)

theorem phi_left (s : Scale k q ord π) (hg : model g) (h : BK g) {δ : J n → ℂ}
    (hd : ∀ i, δ i ≠ 0) (hb : B g b) (x : G) :
    phi h ord δ (b*x) = chi g ord δ b * phi h ord δ x := by
  obtain ⟨ha,hk⟩ := (h x).choose_spec
  rw [phi_at s hg h δ _ (bmul hb ha) (by rw [mul_inv_rev,mul_assoc,inv_mul_cancel_left]; exact hk),
    chi_mul s hg hd hb ha]
  rfl

theorem phi_sum (s : Scale k q ord π) (hg : model g) (h : BK g) {δ : J n → ℂ}
    (hd : ∀ i, δ i ≠ 0) {r : ℕ} {l : Fin r → G} {a : G}
    (hc : IT.Cover (integral s.ds.na hg) a l) (hl : ∀ i, B g (l i)) (x : G) :
    ∑ i, phi h ord δ (x*l i) = (∑ i, chi g ord δ (l i)) * phi h ord δ x := by
  obtain ⟨b,hb,hk⟩ := h x
  obtain ⟨d,hp⟩ := hc.left ⟨b⁻¹*x,hk⟩
  have he (i) : phi h ord δ (x*l i) = chi g ord δ (l (d i)) * phi h ord δ x := by
    have hk' : ∀ x u, u ∈ integral s.ds.na hg → phi h ord δ (x*u) = phi h ord δ x :=
      phi_k s hg h δ
    have ht : x*l i = b * ((b⁻¹*x)*l i) := by rw [← mul_assoc,mul_inv_cancel_left]
    rw [ht,phi_left s hg h hd hb,IT.right_const hk' (hp i),
      phi_b s hg h δ (hl _),phi_at s hg h δ x hb hk,mul_comm]
  simp_rw [he]
  rw [← Finset.sum_mul, Equiv.sum_comp d (fun i => chi g ord δ (l i))]

end Inert
end

noncomputable section
namespace Inert
open IFreq

variable {k : Type} [NontriviallyNormedField k] {q : ℕ}

def shellSum (q : ℕ) (z : ℂ) : ℕ → ℂ
  | 0 => 1
  | m+1 => shellSum q z m + (q-1:ℂ)*(q:ℂ)^m*z^(m+1)

theorem shell_diff (z : ℂ) (m : ℕ) :
    shellSum q z (m+1) - q*z*shellSum q z m = 1-z := by
  induction m with
  | zero => simp only [shellSum, pow_zero]; ring
  | succ m ih =>
    simp only [shellSum] at ih ⊢
    linear_combination ih

def kernelVal (q t : ℕ) (z : ℂ) (f : k → ℂ) :=
  ∀ x (j : ℕ), max ((q:ℝ)^t) ‖x‖ = (q:ℝ)^j → f x = z^(j-t)

def BallsSum (q : ℕ) (z : ℂ) (m : ℕ) (s : Fin (q^m) → k) :=
  ∀ (x : k), ‖x‖ ≤ (q:ℝ)^m → ∀ (t : ℕ), t ≤ m →
    ∀ F : k → ℂ, kernelVal q t z F →
      ∑ i, F (x + s i) = (q:ℂ)^t * shellSum q z (m-t)

variable (d : Balls k q)

include d in
theorem shell_base {m : ℕ} (s : Fin (q^m) → k) (hs : ∀ i, ‖s i‖ ≤ (q:ℝ)^m)
    (x : k) (hx : ‖x‖ ≤ (q:ℝ)^m) (z : ℂ) (F : k → ℂ) (hf : kernelVal q m z F) :
    ∑ i, F (x+s i) = (q:ℂ)^m * shellSum q z (m-m) := by
  have he (i) : F (x+s i) = z^(m-m) :=
    hf _ _ (max_eq_left (d.add_le hx (hs i)))
  simp [he,shellSum,nsmul_eq_mul]

include d in
theorem shell_gap (x : k) (m : ℕ) (h1 : (q:ℝ)^m < ‖x‖) (h2 : ‖x‖ ≤ (q:ℝ)^(m+1)) :
    ‖x‖ = (q:ℝ)^(m+1) := by
  obtain ⟨j,hj⟩ := d.level x
  rw [max_eq_right ((one_le_pow₀ d.big.le).trans h1.le)] at hj
  rw [hj] at h1 h2
  have ha := (pow_lt_pow_iff_right₀ d.big).mp h1
  have hb := (pow_le_pow_iff_right₀ d.big).mp h2
  rw [hj,show j=m+1 by omega]

include d in
theorem shell_reps (z : ℂ) (m : ℕ) : ∃ s : Fin (q^m) → k,
    (∀ i, ‖s i‖ ≤ (q:ℝ)^m) ∧ BallsSum q z m s := by
  induction m with
  | zero =>
    have hh (_ : Fin (q^0)) : ‖(0:k)‖ ≤ (q:ℝ)^0 := by simp
    refine ⟨fun _ => 0,hh,?_⟩
    intro x hx t ht F hf
    obtain rfl := Nat.eq_zero_of_le_zero ht
    exact shell_base d _ hh x hx z F hf
  | succ m ih =>
    obtain ⟨p,hp,hps⟩ := ih
    obtain ⟨u,hu,huniq⟩ := d.digits m
    let e : Fin (q^(m+1)) ≃ Fin q × Fin (q^m) :=
      Fintype.equivOfCardEq (by simp [pow_succ,mul_comm])
    let s := fun i => u (e i).1 + p (e i).2
    have hs (i) : ‖s i‖ ≤ (q:ℝ)^(m+1) := d.add_le (hu _)
      ((hp _).trans ((pow_le_pow_iff_right₀ d.big).mpr (Nat.le_succ _)))
    refine ⟨s,hs,?_⟩
    intro x hx t ht F hf
    rcases ht.eq_or_lt with he | hlt
    · subst t
      exact shell_base d s hs x hx z F hf
    obtain ⟨i,hi,honly⟩ := huniq x hx
    let c := (q:ℂ)^m * z^(m+1-t)
    have hv (j : Fin q) :
        (∑ l, F (x + u j + p l)) = c + if j = i then
          (q:ℂ)^t * shellSum q z (m-t) - c else 0 := by
      by_cases hji : j = i
      · subst j
        rw [hps _ hi t (by omega) F hf,ite_eq_left rfl]
        ring
      · have hl : (q:ℝ)^m < ‖x+u j‖ := lt_of_not_ge fun hj => hji (honly _ hj)
        have hm := shell_gap d _ _ hl (d.add_le hx (hu j))
        have hF (l) : F (x+u j+p l) = z^(m+1-t) := by
          apply hf
          rw [d.small_shift ((hp l).trans_lt hl),hm,
            max_eq_right ((pow_le_pow_iff_right₀ d.big).mpr ht)]
        simp [hji,hF,c,nsmul_eq_mul]
    have ee := Equiv.sum_comp e (fun y => F (x + u y.1 + p y.2))
    simp only [Fintype.sum_prod_type,hv,Finset.sum_add_distrib,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at ee
    simp only [s,← add_assoc]
    refine ee.trans ?_
    dsimp [c]
    rw [show m+1-t=m-t+1 by omega,shellSum,show (q:ℂ)^m = (q:ℂ)^t*(q:ℂ)^(m-t) by
      rw [← pow_add,Nat.add_sub_of_le (by omega)]]
    ring

end Inert
end

noncomputable section
namespace Inert

variable {k ι : Type} [NontriviallyNormedField k] [Fintype ι]
    {q : ℕ} {ord : k → ℤ} {π : k} (s : Scale k q ord π)
    {z : ℂ} {φ : k → ℂ}

include s in
theorem scale_kernel (hφ : kernelVal q 0 z φ) {a : k} {t : ℕ} (ha : ‖a‖ = ((q:ℝ)^t)⁻¹) :
    kernelVal q t z (fun x => φ (a*x)) := by
  intro x j hj
  have le : t ≤ j := (pow_le_pow_iff_right₀ s.ds.big).mp ((le_max_left _ _).trans hj.le)
  have hv : max ((q:ℝ)^0) ‖a*x‖ = (q:ℝ)^(j-t) := by
    rw [pow_zero,norm_mul,ha]
    have hp := pow_pos s.ds.pos t
    apply mul_left_cancel₀ hp.ne'
    rw [mul_max_of_nonneg _ _ hp.le,mul_one,mul_inv_cancel_left₀ hp.ne',hj,← pow_add,
      Nat.add_sub_of_le le]
  simpa using hφ _ _ hv

include s in
theorem shell_transfer (hφ : kernelVal q 0 z φ)
    (c aZ : ι → ℂ) (a b : ι → k) (t : ι → ℕ)
    (ha : ∀ i, ‖a i‖ = ((q:ℝ)^t i)⁻¹)
    (haZ : ∀ i, aZ i = (q:ℂ)^t i)
    (he : ∀ x, ∑ i, c i * φ (a i * (x + b i)) = 0)
    (hz : z ≠ 1) : ∑ i, c i * aZ i = 0 := by
  classical
  obtain ⟨m₀,hm₀⟩ := s.finite_bound b
  let m := max m₀ (Finset.univ.sup t)
  have htm (i : ι) : t i ≤ m :=
    (Finset.le_sup (f:=t) (Finset.mem_univ i)).trans (le_max_right _ _)
  have hS (r : ℕ) (hr : m ≤ r) :
      ∑ i, c i * ((q:ℂ)^t i * shellSum q z (r-t i)) = 0 := by
    obtain ⟨u,_,hu⟩ := shell_reps s.ds z r
    have hw (i : ι) : (∑ j, φ (a i * (u j + b i))) = (q:ℂ)^t i * shellSum q z (r-t i) := by
      have hbound := (hm₀ i).trans ((pow_le_pow_iff_right₀ s.ds.big).mpr
        ((le_max_left _ _).trans hr))
      simpa only [add_comm (b i)] using
        hu _ hbound _ ((htm i).trans hr) _ (scale_kernel s hφ (ha i))
    simp_rw [← hw,Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [he,Finset.sum_const_zero]
  apply mul_right_cancel₀ (sub_ne_zero.mpr (Ne.symm hz))
  rw [Finset.sum_mul, zero_mul, ← sub_self (0:ℂ)]
  conv_rhs =>
    lhs
    rw [← hS (m+1) (Nat.le_succ m)]
  conv_rhs =>
    rhs
    rw [← mul_zero ((q:ℂ)*z), ← hS m le_rfl,Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [haZ, show m+1-t i = m-t i+1 by have := htm i; omega, ← shell_diff (q:=q) z (m-t i)]
  ring

end Inert
end

noncomputable section
namespace Inert

variable {k ι : Type} [NontriviallyNormedField k] [Fintype ι]
    {q : ℕ} {ord : k → ℤ} {π : k} (s : Scale k q ord π)
    {z : ℂ} {φ : k → ℂ}

include s

theorem affine_relation (hφ : kernelVal q 0 z φ)
    (c : ι → ℂ) (a b : ι → k) (ha : ∀ i, a i ≠ 0)
    (he : ∀ x, ∑ i, c i * φ (a i * x + b i) = 0)
    (hz : z ≠ 1) : ∑ i, c i * (q:ℂ)^ord (a i) = 0 := by
  classical
  let l := Finset.univ.sup (fun i => (-ord (a i)).toNat)
  let t := fun i => ((l:ℤ) + ord (a i)).toNat
  have ht (i) : (t i:ℤ) = (l:ℤ) + ord (a i) := by
    have h : (-ord (a i)).toNat ≤ l := Finset.le_sup (f:=fun j => (-ord (a j)).toNat)
      (Finset.mem_univ i)
    exact Int.toNat_of_nonneg (by omega)
  let u := fun i => a i * π^l
  have hu (i) : u i ≠ 0 := mul_ne_zero (ha i) (pow_ne_zero _ s.hp)
  have hnorm (i) : ‖u i‖ = ((q:ℝ)^t i)⁻¹ := by
    dsimp only [u]
    rw [norm_mul,s.hn _ (ha i),s.norm_pow_pi,← zpow_add₀ s.ds.pos.ne',← zpow_natCast,
      ← zpow_neg,ht,show -ord (a i) + -(l:ℤ) = -((l:ℤ) + ord (a i)) by omega]
  have hZ (i) : (q:ℂ)^(l:ℤ) * (q:ℂ)^ord (a i) = (q:ℂ)^t i := by
    rw [← zpow_add₀ s.qnz, ← ht,zpow_natCast]
  have hE (x : k) : (∑ i, c i * φ (u i * (x + b i / u i))) = 0 := by
    refine (Finset.sum_congr rfl (fun i _ => ?_)).trans (he (π^l*x))
    rw [mul_add,mul_div_cancel₀ _ (hu i),show u i = a i*π^l from rfl,mul_assoc]
  have hr := shell_transfer s hφ c _ u _ t hnorm hZ hE hz
  apply mul_left_cancel₀ (zpow_ne_zero (l:ℤ) s.qnz)
  rw [mul_zero,Finset.mul_sum]
  refine (Finset.sum_congr rfl (fun i _ => ?_)).trans hr
  exact mul_left_comm _ _ _

theorem reflect_sum (hφ : kernelVal q 0 z φ)
    (c : ι → ℂ) (a b : ι → k) (ha : ∀ i, a i ≠ 0) (H : ℂ)
    (he : ∀ x, ∑ i, c i * φ (a i * x + b i) = H * φ x)
    (hz : z ≠ 1) : ∑ i, c i * (q:ℂ)^ord (a i) = H := by
  let C : Option ι → ℂ := fun i => Option.elim i (-H) c
  let A : Option ι → k := fun i => Option.elim i 1 a
  let D : Option ι → k := fun i => Option.elim i 0 b
  have hA : ∀ i, A i ≠ 0 := by
    rintro (_|i)
    · exact one_ne_zero
    · exact ha i
  have hE (x : k) : (∑ i, C i * φ (A i*x+D i)) = 0 := by
    rw [Fintype.sum_option]
    change -H * φ (1*x+0) + ∑ i, c i * φ (a i*x+b i) = 0
    rw [one_mul,add_zero,he,neg_mul,neg_add_cancel]
  have hr := affine_relation s hφ C A D hA hE hz
  rw [Fintype.sum_option] at hr
  change -H * (q:ℂ)^ord 1 + ∑ i, c i * (q:ℂ)^ord (a i) = 0 at hr
  rw [s.ord_one,zpow_zero,mul_one,neg_add_eq_zero] at hr
  exact hr.symm

end Inert
end

noncomputable section
namespace Inert

variable {k G : Type} [NontriviallyNormedField k] [Group G] {n q : ℕ}
    {g : G →* M k n} {ord : k → ℤ} {π : k}

def EigenSum (g : G →* M k n) (ord : k → ℤ) {r : ℕ} (b : Fin r → G) (δ : J n → ℂ) :=
  ∑ i, chi g ord δ (b i)

theorem rank_one (s : Scale k q ord π) (hg : model g) (h : BK g)
    {r : ℕ} {l : Fin r → G} {a : G}
    (hc : IT.Cover (integral s.ds.na hg) a l) (hl : ∀ i, B g (l i))
    {δ : J n → ℂ} (hd : ∀ i, δ i ≠ 0) (δ' : J n → ℂ) (X : k → G) {z : ℂ} (hz : z ≠ 1)
    (hs : ∀ t, ‖t‖ ≤ 1 → K g (X t))
    (ht : ∀ t, 1 < ‖t‖ → ∃ b, B g b ∧ K g (b⁻¹*X t) ∧ chi g ord δ b = z ^ (-ord t))
    (hw : ∀ b, B g b → ∃ u v : k, u ≠ 0 ∧ ∃ c : ℂ,
      c * (q:ℂ)^ord u = chi g ord δ' b ∧
      ∀ t, B g (X t * b * (X (u*t+v))⁻¹) ∧ chi g ord δ (X t * b * (X (u*t+v))⁻¹) = c) :
    EigenSum g ord l δ = EigenSum g ord l δ' := by
  let φ := fun t => phi h ord δ (X t)
  have hφ : kernelVal q 0 z φ := by
    intro x j hj
    rw [pow_zero] at hj
    rw [Nat.sub_zero]
    by_cases hx : ‖x‖ ≤ 1
    · rw [max_eq_left hx] at hj
      have hj0 : j = 0 := (pow_right_strictMono₀ s.ds.big).injective
        (hj.symm.trans (pow_zero _).symm)
      dsimp only [φ]
      rw [hj0,pow_zero,← phi_one s hg h δ]
      have he := phi_k s hg h δ 1 (X x) (hs x hx)
      rwa [one_mul] at he
    have hn : x ≠ 0 := by rintro rfl;simp at hx
    obtain ⟨b,hb,hk,hc'⟩ := ht x (lt_of_not_ge hx)
    dsimp only [φ]
    rw [phi_at s hg h δ _ hb hk,hc',s.relevel hn (lt_of_not_ge hx) hj,zpow_natCast]
  choose u v hu c hu' hv using fun i => hw (l i) (hl i)
  have H (t) : (∑ i, c i * φ (u i*t+v i)) = EigenSum g ord l δ * φ t := by
    refine (Finset.sum_congr rfl (fun i _ => ?_)).trans (phi_sum s hg h hd hc hl (X t))
    obtain ⟨hb,he⟩ := hv i t
    dsimp only [φ]
    rw [← he,← phi_left s hg h hd hb,inv_mul_cancel_right]
  have hr := reflect_sum s hφ c u v hu _ H hz
  rw [← hr]
  exact Finset.sum_congr rfl fun i _ => hu' i

end Inert
end

noncomputable section
namespace Inert
variable {n q : ℕ} {i j : J n}

def delta (q : ℕ) (α : J n → ℂ) (i : J n) := α i / (q:ℂ)^(2*n-i.val)
def trn (α : J n → ℂ) (i j : J n) (l : J n) := α (Equiv.swap i j l)
def turn (q : ℕ) (α : J n → ℂ) (i l : J n) := if l=i then (q:ℂ)/α l else α l

theorem trn_ne {α : J n → ℂ} (ha : ∀ i, α i ≠ 0) (i j : J n) :
    ∀ l, trn α i j l ≠ 0 := fun _ => ha _

theorem turn_ne (hq : (q:ℂ) ≠ 0) {α : J n → ℂ} (ha : ∀ i, α i ≠ 0) (i : J n) :
    ∀ l, turn q α i l ≠ 0 := by
  intro l;unfold turn;split
  · exact div_ne_zero hq (ha _)
  · exact ha _

theorem delta_ne (hq : (q:ℂ) ≠ 0) {α : J n → ℂ} (ha : ∀ i, α i ≠ 0) :
    ∀ l, delta q α l ≠ 0 := fun l => div_ne_zero (ha l) (pow_ne_zero _ hq)

theorem ev_mul (δ β : J n → ℂ) (t : J n → ℤ) :
    ev (δ*β) t = ev δ t * ev β t := by
  simp only [ev,Pi.mul_apply,mul_zpow,Finset.prod_mul_distrib]

theorem ev_swap (δ : J n → ℂ) (t : J n → ℤ) (i j : J n) :
    ev δ (fun l => t (Equiv.swap i j l)) = ev (trn δ i j) t := by
  simpa [ev,trn] using Equiv.prod_comp (Equiv.swap i j)
    (fun l => δ (Equiv.swap i j l) ^ t l)

def point (i : J n) (x : ℂ) (l : J n) := if l=i then x else 1

theorem ev_point (i : J n) (x : ℂ) (t : J n → ℤ) : ev (point i x) t = x ^ t i := by
  have h (l : J n) : point i x l ^ t l = if l=i then x ^ t i else 1 := by
    by_cases hl : l=i <;> simp [point,hl]
  simp [ev,h]

theorem ev_long (hq : (q:ℂ) ≠ 0) (α : J n → ℂ) (h : i.val+1=j.val) (t : J n → ℤ) :
    ev (delta q (trn α i j)) t =
      ev (delta q α) (fun l => t (Equiv.swap i j l)) * (q:ℂ)^(t j-t i) := by
  have hij : i ≠ j := by rintro rfl;omega
  have hd : delta q (trn α i j) =
      trn (delta q α) i j * (point j (q:ℂ) * point i (q:ℂ)⁻¹) := by
    funext l
    have hp : (q:ℂ)^(2*n-i.val) = (q:ℂ)^(2*n-j.val)*(q:ℂ) := by
      rw [← pow_succ,show 2*n-j.val+1=2*n-i.val by omega]
    by_cases hi : l=i
    · subst l;simp [point,trn,delta,hij,hp];field_simp
    by_cases hj : l=j
    · subst l;simp [point,trn,delta,hij.symm,hp];field_simp
    simp [trn,delta,point,hi,hj,Equiv.swap_apply_of_ne_of_ne hi hj]
  rw [hd,ev_mul,ev_mul,ev_point,ev_point,ev_swap,zpow_sub₀ hq,inv_zpow,div_eq_mul_inv]

theorem ev_short (hq : (q:ℂ) ≠ 0) (α : J n → ℂ) (hi : i.val+1=2*n) (t : J n → ℤ) :
    ev (delta q (turn q α i)) t =
      ev (delta q α) (fun l => if l=i then -t l else t l) * (q:ℂ)^(-t i) := by
  let δ := fun l => if l=i then (delta q α l)⁻¹ else delta q α l
  have hd : delta q (turn q α i) = δ * point i (q:ℂ)⁻¹ := by
    funext l
    by_cases hl : l=i
    · subst l
      simp [point,turn,δ,delta,show 2*n-i.val=1 by omega]
      field_simp
    simp [δ,point,delta,turn,hl]
  rw [hd,ev_mul,ev_point,inv_zpow,zpow_neg]
  congr 1
  apply Finset.prod_congr rfl
  intro l _
  by_cases hl : l=i <;> simp [δ,hl,zpow_neg]

theorem ev_support (δ : J n → ℂ) (i : J n) (m : ℤ) :
    ev δ (fun l => if l=i then m else 0) = (δ i)^m := by
  have h (l : J n) : (δ l)^(if l=i then m else 0) = if l=i then (δ i)^m else 1 := by
    by_cases hl : l=i <;> simp [hl]
  simp [ev,h]

theorem ev_pair {δ : J n → ℂ} (hd : ∀ l, δ l ≠ 0) (h : i ≠ j) (m : ℤ) :
    ev δ (fun l => if l=i then m else if l=j then -m else 0) = (δ i/δ j)^m := by
  have he : (fun l => if l=i then m else if l=j then -m else 0) =
      (fun l => if l=i then m else 0) + (fun l => if l=j then -m else 0 : J n → ℤ) := by
    funext l
    by_cases hl : l=i <;> simp [hl,h]
  rw [he, ev_add hd,ev_support,ev_support,div_zpow,zpow_neg,div_eq_mul_inv]

end Inert
end

noncomputable section
namespace Inert

variable {k G : Type} [NontriviallyNormedField k] [Group G] {n : ℕ}
    {g : G →* M k n} {i j : J n}

def step (i j : J n) (t : k) : M k n :=
  Matrix.transvection (e i) (e j) t * Matrix.transvection (f j) (f i) (-t)

theorem step_e (t : k) (x : P k n) (l : J n) :
    (step i j t).mulVec x (e l) = x (e l) + if l=i then t*x (e j) else 0 := by
  simp [step,Matrix.transvection,← Matrix.mulVec_mulVec,Matrix.add_mulVec,
    Matrix.single_mulVec,Function.update_apply,e,f]

theorem step_f (t : k) (x : P k n) (l : J n) :
    (step i j t).mulVec x (f l) = x (f l) + if l=j then -t*x (f i) else 0 := by
  simp [step,Matrix.transvection,← Matrix.mulVec_mulVec,Matrix.add_mulVec,
    Matrix.single_mulVec,Function.update_apply,e,f]

theorem step_z (t : k) (x : P k n) : (step i j t).mulVec x z = x z := by
  simp [step,Matrix.transvection,← Matrix.mulVec_mulVec,Matrix.add_mulVec,
    Matrix.single_mulVec,e,f,z]

theorem step_det (h : i ≠ j) (t : k) : (step i j t).det = 1 := by
  rw [step,Matrix.det_mul,Matrix.det_transvection_of_ne _ _ (by simpa [e] using h),
    Matrix.det_transvection_of_ne _ _ (by simpa [f] using h.symm),one_mul]

theorem step_Q (h : i ≠ j) (t : k) (x : P k n) : Q ((step i j t).mulVec x) = Q x := by
  have hx (l : J n) :
      (step i j t).mulVec x (e l) * (step i j t).mulVec x (f l) =
        x (e l)*x (f l) + (if l=i then t*x (e j)*x (f i) else 0) -
        (if l=j then t*x (e j)*x (f i) else 0) := by
    rw [step_e,step_f]
    by_cases hl : l=i
    · subst l; simp [h]; ring
    by_cases hj : l=j
    · subst l; simp [h.symm]; ring
    simp [hl,hj]
  simp [Q,hx,step_z,Finset.sum_sub_distrib,Finset.sum_add_distrib]

def she (hg : model g) (h : i ≠ j) (t : k) : G :=
  ((hg _).mpr ⟨step_det h t,step_Q h t⟩).choose

theorem gshe (hg : model g) (h : i ≠ j) (t : k) : g (she hg h t) = step i j t :=
  ((hg _).mpr ⟨step_det h t,step_Q h t⟩).choose_spec

theorem she_row (hg : model g) (h : i ≠ j) (t : k) (a : G) (l r : J n) :
    g (she hg h t * a) (e l) (e r) = g a (e l) (e r) +
      if l=i then t*g a (e j) (e r) else 0 := by
  rw [map_mul,gshe]
  change (step i j t).mulVec (fun u => g a u (e r)) (e l) = _
  rw [step_e]

theorem she_other (hg : model g) (h : i ≠ j) (t : k) (a : G)
    (l : I n) (hl : l ≠ e i) (hl' : l ≠ f j) (r : I n) :
    g (she hg h t * a) l r = g a l r := by
  rw [map_mul,gshe,step,Matrix.mul_assoc,Matrix.transvection_mul_apply_of_ne _ _ _ _ hl,
    Matrix.transvection_mul_apply_of_ne _ _ _ _ hl']

theorem she_right (hg : model g) (h : i ≠ j) (t : k) (a : G) (l : I n) (r : J n) :
    g (a * she hg h t) l (e r) = g a l (e r) +
      if r=j then t*g a l (e i) else 0 := by
  rw [map_mul,gshe,step,← Matrix.mul_assoc,Matrix.mul_transvection_apply_of_ne _ _ _ _
    (show e r ≠ f i by simp [e,f])]
  by_cases hr : r=j
  · subst r; simp
  rw [Matrix.mul_transvection_apply_of_ne _ _ _ _ (by simpa [e] using hr),ite_eq_right hr,add_zero]

theorem iktrans (hu : ∀ x y : k, ‖x+y‖ ≤ max ‖x‖ ‖y‖)
    (l r : I n) {t : k} (ht : ‖t‖ ≤ 1) (a b : I n) :
    ‖Matrix.transvection l r t a b‖ ≤ 1 := by
  rw [Matrix.transvection,Matrix.add_apply,Matrix.one_apply,Matrix.single_apply]
  apply (hu _ _).trans
  apply max_le
  · split <;> simp
  · split
    · exact ht
    · simp

theorem kshe (hu : ∀ x y : k, ‖x+y‖ ≤ max ‖x‖ ‖y‖)
    (hg : model g) (h : i ≠ j) {t : k} (ht : ‖t‖ ≤ 1) : K g (she hg h t) := by
  intro l r
  rw [gshe,step,Matrix.mul_apply]
  refine nsum hu _ _ zero_le_one ?_
  intro u _
  rw [norm_mul]
  have hh : ‖-t‖ ≤ 1 := by simpa using ht
  exact (mul_le_of_le_one_right (norm_nonneg _) (iktrans hu _ _ hh _ _)).trans
    (iktrans hu _ _ ht _ _)

end Inert
end

noncomputable section
namespace Inert

variable {k G : Type} [NontriviallyNormedField k] [Group G] {n : ℕ}
    {g : G →* M k n} {a b : G} {i j : J n}

def eblock (g : G →* M k n) (a : G) :=
  (g a).BlockTriangular (Sum.elim (fun _ => (0:ℕ)) (fun _ => 1))

theorem emul (ha : eblock g a) (hb : eblock g b) : eblock g (a*b) := by
  unfold eblock at *
  rw [map_mul]
  exact ha.mul hb

theorem einv (hg : model g) (ha : eblock g a) : eblock g a⁻¹ := by
  let _inst := Matrix.invertibleOfIsUnitDet (g a) (by rw [md hg]; exact isUnit_one)
  unfold eblock
  rw [ginv]
  exact Matrix.blockTriangular_inv_of_blockTriangular ha

theorem eblock_test (h : ∀ l : J n, ∀ r : J n ⊕ Unit, g a (Sum.inr r) (e l) = 0) :
    eblock g a := by
  intro r l hr
  rcases r with i|i <;> rcases l with j|j <;>
    simp only [Sum.elim_inl,Sum.elim_inr] at hr <;> first | omega | exact h _ _

theorem be (ha : B g a) : eblock g a := by
  apply eblock_test
  rintro l (r|⟨⟩)
  · exact bcol ha l (f r) (by rw [gf];omega)
  · exact bcol ha l z (by rw [gz];omega)

theorem eshe (hg : model g) (h : i ≠ j) (t : k) : eblock g (she hg h t) := by
  apply eblock_test
  intro l r
  simpa [Matrix.one_apply,e] using she_right hg h t 1 (Sum.inr r) l

theorem btest₂ (hg : model g) (ha : eblock g a)
    (h : ∀ l r : J n, r.val < l.val → g a (e l) (e r) = 0) : B g a := by
  apply btest hg
  rintro r (l|l) hr
  · exact h l r (by change _ < grade n (2*n) (e l) at hr; rwa [ge] at hr)
  · exact ha (i:=Sum.inr l) (j:=e r) (show 0 < 1 by decide)

theorem bentry (ha : B g a) (l r : J n) (h : r.val < l.val) :
    g a (e l) (e r) = 0 := bcol ha _ _ (by rwa [ge])

def cross (hg : model g) (h : i ≠ j) (t : k) : G :=
  she hg h 1 * she hg h.symm (-1) * she hg h (1-t)

theorem ecross (hg : model g) (h : i ≠ j) (t : k) : eblock g (cross hg h t) :=
  emul (emul (eshe hg h _) (eshe hg h.symm _)) (eshe hg h _)

theorem kcross (hu : ∀ x y : k, ‖x+y‖ ≤ max ‖x‖ ‖y‖) (hg : model g) (h : i ≠ j)
    {t : k} (ht : ‖t‖ ≤ 1) : K g (cross hg h t) := by
  refine kmul hu (kmul hu (kshe hu hg h (by simp)) (kshe hu hg h.symm (by simp)))
    (kshe hu hg h ?_)
  rw [sub_eq_add_neg]
  exact (hu _ _).trans (max_le (norm_one.le) (by simpa using ht))

theorem cross_left (hg : model g) (h : i ≠ j) (t : k) (a : G) (l r : J n) :
    g (cross hg h t * a) (e l) (e r) =
      if l=i then g a (e j) (e r) else if l=j then t*g a (e j) (e r)-g a (e i) (e r)
      else g a (e l) (e r) := by
  simp only [cross,mul_assoc,she_row,ite_eq_right h.symm]
  by_cases hi : l=i
  · subst l; simp [h];ring
  by_cases hj : l=j
  · subst l; simp [h.symm];ring
  simp [hi,hj]

theorem cross_right (hg : model g) (h : i ≠ j) (t : k) (a : G) (l : I n) (r : J n) :
    g (a * cross hg h t) l (e r) =
      if r=i then -g a l (e j) else if r=j then g a l (e i)+t*g a l (e j)
      else g a l (e r) := by
  simp only [cross,← mul_assoc,she_right,ite_eq_right h]
  by_cases hi : r=i
  · subst r; simp [h]
  by_cases hj : r=j
  · subst r; simp [h.symm];ring
  simp [hi,hj]

theorem cross_inv (hg : model g) (h : i ≠ j) (t : k) (a : G) (l : I n) (r : J n) :
    g (a * (cross hg h t)⁻¹) l (e r) =
      if r=i then g a l (e j)+t*g a l (e i) else if r=j then -g a l (e i)
      else g a l (e r) := by
  let b := a * (cross hg h t)⁻¹
  have hx (r : J n) := cross_right hg h t b l r
  have hb : b * cross hg h t = a := inv_mul_cancel_right _ _
  simp only [hb] at hx
  by_cases hi : r=i
  · subst r; rw [ite_eq_left rfl,hx i,hx j,ite_eq_left rfl,ite_eq_right h.symm,ite_eq_left rfl]
    change g b l (e i) = _
    ring
  by_cases hj : r=j
  · subst r; rw [ite_eq_right h.symm,ite_eq_left rfl,hx i,ite_eq_left rfl,neg_neg]
  rw [ite_eq_right hi,ite_eq_right hj,hx r,ite_eq_right hi,ite_eq_right hj]

end Inert
end

noncomputable section
namespace Inert

variable {k G : Type} [NontriviallyNormedField k] [Group G] {n q : ℕ}
    {g : G →* M k n} {ord : k → ℤ} {π : k} {i j : J n}

def adjIndex (i j : J n) := i.val+1=j.val

theorem adjIndex.ne (h : adjIndex i j) : i ≠ j := by
  unfold adjIndex at h
  intro he
  subst j
  omega

theorem cross_one (hg : model g) (h : i ≠ j) (t : k) (l r : J n) :
    g (cross hg h t) (e l) (e r) = if l=i then (if j=r then 1 else 0)
      else if l=j then t*(if j=r then 1 else 0)-(if i=r then 1 else 0)
      else (if l=r then 1 else 0) := by
  simpa [Matrix.one_apply,e] using cross_left hg h t 1 l r

theorem cross_big (s : Scale k q ord π) (hg : model g) (h : adjIndex i j)
    (t : k) (ht : 1 < ‖t‖) :
    ∃ b, B g b ∧ K g (b⁻¹ * cross hg h.ne t) ∧
      ∀ l : J n, dv g ord b l = if l=i then -ord t else if l=j then ord t else 0 := by
  have hn : t ≠ 0 := by rintro rfl;rw [norm_zero] at ht; exact (not_lt_of_ge zero_le_one ht).elim
  have hij := h.ne
  have hv := show i.val+1=j.val from h
  let y := she hg hij.symm t⁻¹
  let x := cross hg hij t
  have ey (l r : J n) (hr : r.val ≤ l.val) :
      g (x*y) (e l) (e r) =
      if l=r then (if l=i then t⁻¹ else if l=j then t else 1) else 0 := by
    dsimp only [x,y]
    rw [she_right,cross_one,cross_one]
    by_cases hri : r=i
    · subst r
      by_cases hl : l=i
      · subst l;simp [hij.symm]
      by_cases hl' : l=j
      · subst l;simp [hij,hij.symm,hn]
      simp [hl,hl']
    by_cases hlj : l=j
    · subst l
      by_cases hj : j=r
      · subst r;simp [hij,hij.symm]
      simp [hj,hri,Ne.symm hri,hij.symm]
    by_cases hli : l=i
    · subst l
      have hne : j ≠ r := fun e => by subst r; omega
      simp [hri,Ne.symm hri,hne]
    simp [hli,hlj,hri]
  refine ⟨x*y,btest₂ hg (emul (ecross hg hij t) (eshe hg hij.symm t⁻¹)) ?_,?_,?_⟩
  · intro l r hr
    rw [ey l r hr.le,ite_eq_right (by rintro rfl;omega)]
  · change K g ((x*y)⁻¹*x)
    rw [mul_inv_rev,mul_assoc,inv_mul_cancel,mul_one]
    exact kinv s.ds.na hg (kshe s.ds.na hg hij.symm (by
      rw [norm_inv];exact inv_le_one_of_one_le₀ ht.le))
  · intro l
    rw [dv,ey l l le_rfl,ite_eq_left rfl]
    split
    · exact s.ord_inv hn
    · split
      · rfl
      · exact s.ord_one

theorem cross_tri (s : Scale k q ord π) (hg : model g) (h : adjIndex i j)
    {b : G} (hb : B g b) :
    ∃ a r : k, a ≠ 0 ∧ ord a = dv g ord b j - dv g ord b i ∧
    ∀ t, let c := cross hg h.ne t * b * (cross hg h.ne (a*t+r))⁻¹
         B g c ∧ ∀ l : J n, dv g ord c l = dv g ord b (Equiv.swap i j l) := by
  have hii := bne hg hb (e i)
  have hjj := bne hg hb (e j)
  have hij := h.ne
  have hv := show i.val+1=j.val from h
  have hji := bentry hb j i (by omega)
  let a := g b (e j) (e j) / g b (e i) (e i)
  let r := -(g b (e i) (e j) / g b (e i) (e i))
  refine ⟨a,r,div_ne_zero hjj hii,s.ord_div hjj hii,?_⟩
  intro t
  let c := cross hg h.ne t * b * (cross hg h.ne (a*t+r))⁻¹
  have hc (l u : J n) (hu : u.val ≤ l.val) :
      g c (e l) (e u) =
      if l=u then g b (e (Equiv.swap i j l)) (e (Equiv.swap i j l)) else 0 := by
    dsimp only [c]
    rw [cross_inv,cross_left,cross_left,cross_left]
    by_cases hi : u=i
    · subst u
      by_cases hl : l=i
      · subst l;simp [hji]
      by_cases hl' : l=j
      · subst l;simp [hji,hij.symm]
        dsimp [a,r]
        field_simp
        ring
      have hli : l.val ≠ i.val := fun h => hl (Fin.ext h)
      have hlj : l.val ≠ j.val := fun h => hl' (Fin.ext h)
      have hh : j.val < l.val := by omega
      simp [hl,hl',bentry hb l i (by omega),bentry hb l j hh]
    by_cases hj : u=j
    · subst u
      by_cases hl : l=j
      · subst l;simp [hji,hij.symm]
      have hl' : l ≠ i := by rintro rfl;omega
      simp [hl,hl',hij.symm,bentry hb l i (by omega)]
    have hui : u.val ≠ i.val := fun h => hi (Fin.ext h)
    have huj : u.val ≠ j.val := fun h => hj (Fin.ext h)
    by_cases hl : l=i
    · subst l
      simp [hi,Ne.symm hi,hj,bentry hb j u (by omega)]
    by_cases hl' : l=j
    · subst l
      simp [hi,hj,Ne.symm hj,hij.symm,bentry hb i u (by omega),bentry hb j u (by omega)]
    rw [ite_eq_right hi,ite_eq_right hj,ite_eq_right hl,ite_eq_right hl',
      Equiv.swap_apply_of_ne_of_ne hl hl']
    by_cases he : l=u
    · subst u;rw [ite_eq_left rfl]
    have hlu : l.val ≠ u.val := fun h => he (Fin.ext h)
    rw [ite_eq_right he,bentry hb l u (by omega)]
  refine ⟨btest₂ hg (emul (emul (ecross hg hij t) (be hb))
    (einv hg (ecross hg hij _))) ?_,?_⟩
  · intro l u hu
    change g c (e l) (e u) = 0
    rw [hc l u hu.le,ite_eq_right (by rintro rfl;omega)]
  · intro l
    exact congrArg ord ((hc l l le_rfl).trans (ite_eq_left rfl))

end Inert
end

noncomputable section
namespace Inert

variable {k G : Type} [NontriviallyNormedField k] [Group G] {n q : ℕ}
    {g : G →* M k n} {ord : k → ℤ} {π : k}
    (s : Scale k q ord π) (hg : model g) (h : BK g)
    {r : ℕ} {l : Fin r → G} {a : G}
    (hc : IT.Cover (integral s.ds.na hg) a l) (hl : ∀ i, B g (l i))
    {α : J n → ℂ} (ha : ∀ i, α i ≠ 0) {i j : J n}

include h hc hl ha

theorem eigen_swap_gen (hij : adjIndex i j) (hz : delta q α i / delta q α j ≠ 1) :
    EigenSum g ord l (delta q α) = EigenSum g ord l (delta q (trn α i j)) := by
  refine rank_one s hg h hc hl (delta_ne s.qnz ha) _ (cross hg hij.ne)
    hz (fun _ => kcross s.ds.na hg hij.ne) ?_ ?_
  · intro t ht
    obtain ⟨b,hb,hk,hd⟩ := cross_big s hg hij t ht
    refine ⟨b,hb,hk,?_⟩
    rw [chi,funext hd]
    simpa only [neg_neg] using ev_pair (delta_ne s.qnz ha) hij.ne (-ord t)
  intro b hb
  obtain ⟨u,v,hu,ho,ht⟩ := cross_tri s hg hij hb
  refine ⟨u,v,hu,ev (delta q α) (fun m => dv g ord b (Equiv.swap i j m)),?_,?_⟩
  · rw [ho,chi,ev_long s.qnz α hij]
  intro t
  exact ⟨(ht t).1,congrArg (ev (delta q α)) (funext (ht t).2)⟩

omit h hc hl ha in
theorem q_sq_ne (d : IFreq.Balls k q) : (q:ℂ)^2 ≠ 1 := by
  have hq := d.large
  have h2 : q^2 ≠ 1 := by rw [pow_two];have h2 := Nat.mul_le_mul hq hq;omega
  exact_mod_cast h2

theorem eigen_swap (hij : adjIndex i j) :
    EigenSum g ord l (delta q α) = EigenSum g ord l (delta q (trn α i j)) := by
  by_cases hz : delta q α i / delta q α j = 1
  · have he : delta q (trn (trn α i j) i j) = delta q α := by funext m;simp [trn,delta]
    have hz' : delta q (trn α i j) i / delta q (trn α i j) j ≠ 1 := by
      intro heq
      have h1 := (div_eq_one_iff_eq (delta_ne s.qnz ha j)).mp hz
      have h2 := (div_eq_one_iff_eq (delta_ne s.qnz (trn_ne ha i j) j)).mp heq
      have hp : (q:ℂ)^(2*n-i.val) = (q:ℂ)^(2*n-j.val)*(q:ℂ) := by
        rw [← pow_succ,show 2*n-j.val+1=2*n-i.val by unfold adjIndex at hij;omega]
      have hq := s.qnz
      simp only [delta,trn,Equiv.swap_apply_left,Equiv.swap_apply_right,hp] at h1 h2
      field_simp at h1 h2
      apply q_sq_ne s.ds
      apply mul_right_cancel₀ (ha i)
      linear_combination -h1 - (q:ℂ)*h2
    exact (by rw [← he];exact (eigen_swap_gen s hg h hc hl (trn_ne ha i j) hij hz').symm)
  exact eigen_swap_gen s hg h hc hl ha hij hz

end Inert
end

noncomputable section
namespace IFreq.Short
open Inert

variable {k : Type} [NontriviallyNormedField k] {n : ℕ}

def turn (i : J n) (t : k) : M k n :=
  Matrix.diagonal (fun l => if l = z then (-1:k) else 1) *
    (Equiv.swap (e i) (f i)).permMatrix k *
    (Matrix.transvection z (f i) (-t) * Matrix.transvection (e i) (f i) (-t^2) *
      Matrix.transvection (e i) z (2*t))

theorem turn_det (i : J n) (t : k) : (turn i t).det = 1 := by
  have hef : e i ≠ f i := by simp [e,f]
  have hzf : z ≠ f i := by simp [z,f]
  have hez : e i ≠ z := by simp [z,e]
  rw [turn,Matrix.det_mul,Matrix.det_mul,Matrix.det_mul,Matrix.det_mul,
    Matrix.det_transvection_of_ne _ _ hzf,Matrix.det_transvection_of_ne _ _ hef,
    Matrix.det_transvection_of_ne _ _ hez,Matrix.det_permutation,
    Equiv.Perm.sign_swap hef,Matrix.det_diagonal]
  simp

theorem trans_entry (a b l : I n) (t : k) (v : P k n) :
    (Matrix.transvection a b t).mulVec v l = v l + if l = a then t*v b else 0 := by
  rw [Matrix.transvection,Matrix.add_mulVec,Matrix.one_mulVec,Matrix.single_mulVec,Pi.add_apply]
  simp [Function.update_apply]

theorem turn_e (i : J n) (t : k) (v : P k n) : (turn i t).mulVec v (e i) = v (f i) := by
  simp only [turn,← Matrix.mulVec_mulVec,Matrix.mulVec_diagonal,Matrix.permMatrix_mulVec,
    Function.comp_apply,Equiv.swap_apply_left,trans_entry]
  simp [e,f,z]

theorem turn_f (i : J n) (t : k) (v : P k n) :
    (turn i t).mulVec v (f i) = v (e i) + (2*t)*v z - t^2*v (f i) := by
  simp only [turn,← Matrix.mulVec_mulVec,Matrix.mulVec_diagonal,Matrix.permMatrix_mulVec,
    Function.comp_apply,Equiv.swap_apply_right,trans_entry]
  simp [e,f,z,sub_eq_add_neg]

theorem turn_z (i : J n) (t : k) (v : P k n) :
    (turn i t).mulVec v z = t*v (f i) - v z := by
  simp only [turn,← Matrix.mulVec_mulVec,Matrix.mulVec_diagonal,Matrix.permMatrix_mulVec,
    Function.comp_apply,Equiv.swap_apply_def,trans_entry]
  simp [e,f,z,sub_eq_add_neg,add_comm]

theorem turn_other (i : J n) (t : k) (v : P k n) {l : I n}
    (he : l ≠ e i) (hf : l ≠ f i) (hz : l ≠ z) : (turn i t).mulVec v l = v l := by
  simp only [turn,← Matrix.mulVec_mulVec,Matrix.mulVec_diagonal,Matrix.permMatrix_mulVec,
    Function.comp_apply,Equiv.swap_apply_def,trans_entry]
  simp [he,hf,hz]

theorem turn_other_e (i : J n) (t : k) (v : P k n) {l : J n} (hl : l ≠ i) :
    (turn i t).mulVec v (e l) = v (e l) :=
  turn_other _ _ _ (by simp [e,hl]) (by simp [e,f]) (by simp [e,z])

theorem turn_other_f (i : J n) (t : k) (v : P k n) {l : J n} (hl : l ≠ i) :
    (turn i t).mulVec v (f l) = v (f l) :=
  turn_other _ _ _ (by simp [e,f]) (by simp [f,hl]) (by simp [f,z])

theorem turn_Q (i : J n) (t : k) (v : P k n) :
    Inert.Q ((turn i t).mulVec v) = Inert.Q v := by
  let s := (Finset.univ : Finset (J n)).erase i
  have hQ (x : P k n) :
      Inert.Q x = x (e i)*x (f i) + (∑ l ∈ s, x (e l)*x (f l)) + x z^2 := by
    rw [Inert.Q,← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have he : (∑ l ∈ s, (turn i t).mulVec v (e l) * (turn i t).mulVec v (f l)) =
      ∑ l ∈ s, v (e l)*v (f l) := by
    refine Finset.sum_congr rfl fun l hl => ?_
    have hn : l ≠ i := (Finset.mem_erase.mp hl).1
    rw [turn_other_e _ _ _ hn,turn_other_f _ _ _ hn]
  rw [hQ,hQ v,he,turn_e,turn_f,turn_z]
  ring

theorem turn_unit {q : ℕ} (ds : Balls k q) (i : J n) {t : k} (ht : ‖t‖ ≤ 1)
    (v : P k n) (hv : ∀ l, ‖v l‖ ≤ 1) (l : I n) : ‖(turn i t).mulVec v l‖ ≤ 1 := by
  have hm {a b : k} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a*b‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hb).trans ha
  by_cases he : l = e i
  · rw [he,turn_e]; exact hv _
  by_cases hf : l = f i
  · rw [hf,turn_f,two_mul,sq]
    exact ds.sub_le (ds.add_le (hv _) (hm (ds.add_le ht ht) (hv _))) (hm (hm ht ht) (hv _))
  by_cases hz : l = z
  · rw [hz,turn_z]
    exact ds.sub_le (hm ht (hv _)) (hv _)
  rw [turn_other _ _ _ he hf hz]
  exact hv _

theorem turn_integral {q : ℕ} (ds : Balls k q) (i : J n) {t : k} (ht : ‖t‖ ≤ 1)
    (a b : I n) : ‖turn i t a b‖ ≤ 1 := by
  have hv (l : I n) : ‖(Pi.single b 1 : P k n) l‖ ≤ 1 := by rw [Pi.single_apply];split <;> simp
  have h := turn_unit ds i ht _ hv a
  rw [Matrix.mulVec_single_one] at h
  exact h

end IFreq.Short
end

noncomputable section
namespace IFreq.Short
open Inert

variable {k G : Type} [NontriviallyNormedField k] [Group G] {n : ℕ}
    {g : G →* M k n} {i : J n} {X : k → G}

def basisE (k : Type) [NontriviallyNormedField k] (i : J n) : P k n := Pi.single (e i) 1

def liftLine (i : J n) (t : k) : P k n :=
  Pi.single (f i) 1 + t • (Pi.single z 1 : P k n) - t^2 • basisE k i

theorem basis_col (x : M k n) (i : J n) (l : I n) :
    x.mulVec (basisE k i) l = x l (e i) := by
  rw [basisE,Matrix.mulVec_single_one]
  rfl

theorem turn_fix (i : J n) (t : k) (v : P k n) (he : v (e i) = 0)
    (hf : v (f i) = 0) (hz : v z = 0) : (turn i t).mulVec v = v := by
  funext l
  by_cases hle : l = e i
  · rw [hle,turn_e,he,hf]
  by_cases hlf : l = f i
  · rw [hlf,turn_f,he,hf,hz];simp
  by_cases hlz : l = z
  · rw [hlz,turn_z,hf,hz];simp
  exact turn_other _ _ _ hle hlf hlz

theorem turn_basis (i : J n) (t : k) {j : J n} (hj : j ≠ i) :
    (turn i t).mulVec (basisE k j) = basisE k j := by
  apply turn_fix <;> simp [basisE,e,f,z,hj.symm]

theorem turn_lift (i : J n) (t : k) :
    (turn i t).mulVec (liftLine i t) = basisE k i := by
  funext l
  by_cases he : l = e i
  · rw [he,turn_e]
    simp [liftLine,basisE,e,f,z]
  by_cases hf : l = f i
  · rw [hf,turn_f]
    simp [liftLine,basisE,e,f,z]
    ring
  by_cases hz : l = z
  · rw [hz,turn_z]
    simp [liftLine,basisE,e,f,z]
  rw [turn_other _ _ _ he hf hz]
  simp [liftLine,basisE,he,hf,hz]

theorem turn_triple (i : J n) {t : k} (ht : t ≠ 0) :
    (turn i t).mulVec ((turn i (-t⁻¹)).mulVec ((turn i 0).mulVec (basisE k i))) =
      (-(t⁻¹)^2) • basisE k i := by
  funext l
  by_cases he : l = e i
  · rw [he]
    simp only [turn_e,turn_f,turn_z]
    simp [basisE,e,f,z]
  by_cases hf : l = f i
  · rw [hf]
    simp only [turn_e,turn_f,turn_z]
    simp [basisE,e,f,z]
    field_simp
    ring
  by_cases hz : l = z
  · rw [hz]
    simp only [turn_e,turn_f,turn_z]
    simp [basisE,e,f,z]
    field_simp
    ring
  rw [turn_other _ _ _ he hf hz,turn_other _ _ _ he hf hz,turn_other _ _ _ he hf hz]
  simp [basisE,he]

theorem inverse_vec (a : G) (v w : P k n) (he : (g a).mulVec v = w) :
    (g a⁻¹).mulVec w = v := by
  rw [← he,Matrix.mulVec_mulVec,← map_mul,inv_mul_cancel,map_one,Matrix.one_mulVec]

theorem turn_inv_basis (hX : ∀ t, g (X t) = turn i t) (t : k) {j : J n} (hj : j ≠ i) :
    (g (X t)⁻¹).mulVec (basisE k j) = basisE k j :=
  inverse_vec _ _ _ (by rw [hX,turn_basis _ _ hj])

theorem turn_inv_lift (hX : ∀ t, g (X t) = turn i t) (t : k) :
    (g (X t)⁻¹).mulVec (basisE k i) = liftLine i t :=
  inverse_vec _ _ _ (by rw [hX,turn_lift])

theorem triple_cols (hX : ∀ t, g (X t) = turn i t) {t : k} (ht : t ≠ 0) (l : J n) :
    (g (X t * X (-t⁻¹) * X 0)).mulVec (basisE k l) =
      (if l = i then -(t⁻¹)^2 else 1) • basisE k l := by
  rw [map_mul,map_mul,hX,hX,hX,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
  by_cases hl : l = i
  · subst l
    rw [ite_eq_left rfl,turn_triple i ht]
  rw [ite_eq_right hl,turn_basis _ _ hl,turn_basis _ _ hl,turn_basis _ _ hl,one_smul]

theorem triple_b (hg : model g) (hX : ∀ t, g (X t) = turn i t) {t : k} (ht : t ≠ 0) :
    B g (X t * X (-t⁻¹) * X 0) := by
  apply btest hg
  intro j l hl
  have hne : l ≠ e j := fun he => by rw [he,ge] at hl; exact (lt_irrefl _ hl)
  rw [← basis_col (g (X t * X (-t⁻¹) * X 0)),triple_cols hX ht,Pi.smul_apply,basisE,Pi.single_apply,ite_eq_right hne,smul_zero]

theorem triple_diag (hX : ∀ t, g (X t) = turn i t) {t : k} (ht : t ≠ 0) (l : J n) :
    g (X t * X (-t⁻¹) * X 0) (e l) (e l) = if l = i then -(t⁻¹)^2 else 1 := by
  rw [← basis_col (g (X t * X (-t⁻¹) * X 0)),triple_cols hX ht,Pi.smul_apply,basisE,Pi.single_eq_same,smul_eq_mul,mul_one]

end IFreq.Short
end

noncomputable section
namespace IFreq.Short
open Inert

variable {k G : Type} [NontriviallyNormedField k] [Group G] {n : ℕ}
    {g : G →* M k n} {i : J n} {X : k → G} {a b : G}

theorem lift_entry (m : M k n) (i : J n) (t : k) (l : I n) :
    m.mulVec (liftLine i t) l = m l (f i) + t*m l z - t^2*m l (e i) := by
  simp only [liftLine,basisE,Matrix.mulVec_sub,Matrix.mulVec_add,Matrix.mulVec_smul,
    Matrix.mulVec_single_one,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rfl

theorem bzf (hb : B g b) (l : J n) : g b (f l) z = 0 := by
  apply hb
  rw [gz,gf]
  omega

theorem bef (hb : B g b) (j l : J n) : g b (f l) (e j) = 0 := by
  apply bcol hb
  rw [gf]
  omega

theorem bez (hb : B g b) (j : J n) : g b z (e j) = 0 := by
  apply bcol hb
  rw [gz]
  omega

theorem bff (hg : model g) (b : G) (i : J n) :
    g b (f i) (f i) = g b⁻¹ (e i) (e i) := by
  rw [padj hg,fpol,Matrix.mulVec_single_one]
  rfl

theorem bzz (hg : model g) (hb : B g b) : ‖g b z z‖ = 1 := by
  have e := mq hg b (Pi.single z 1)
  have hq : Inert.Q (Pi.single z 1 : P k n) = 1 := by
    simp [Inert.Q,Inert.e,f,z]
  rw [hq,Matrix.mulVec_single_one,Inert.Q] at e
  change (∑ l : J n, g b (Inert.e l) z * g b (f l) z) + (g b z z)^2 = 1 at e
  simp only [bzf hb,mul_zero,Finset.sum_const_zero,zero_add] at e
  have he := congrArg norm e
  rw [norm_pow,norm_one] at he
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (he.trans (one_pow _).symm)

theorem col_zero (hg : model g) (a : G) (j : J n) :
    (∑ l : J n, g a (e l) (e j) * g a (f l) (e j)) + (g a z (e j))^2 = 0 := by
  have h := mq hg a (basisE k j)
  have e0 : Inert.Q (basisE k j) = 0 := by
    simp [Inert.Q,basisE,e,f,z,Pi.single_apply]
  rw [e0,Inert.Q] at h
  simp only [basis_col] at h
  exact h

theorem last_test (hg : model g) (hi : i.val + 1 = 2*n) (hb : B g b)
    (hrest : ∀ l, l ≠ i → ∀ r, g a r (e l) = g b r (e l))
    (hE : g a (e i) (e i) ≠ 0) (hZ : g a z (e i) = 0)
    (hF : ∀ l, l ≠ i → g a (f l) (e i) = 0) : B g a := by
  have hf (l) : g a (f l) (e i) = 0 := by
    by_cases he : l = i
    · subst l
      have h := col_zero hg a i
      rw [Finset.sum_eq_single i,hZ,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero] at h
      · exact (mul_eq_zero.mp h).resolve_left hE
      · intro j _ hj
        rw [hF j hj,mul_zero]
      · simp
    exact hF l he
  apply btest hg
  intro l r hlt
  by_cases hl : l = i
  · subst l
    rcases r with j|j|⟨⟩
    · change i.val < grade n (2*n) (e j) at hlt
      rw [ge] at hlt
      omega
    · exact hf j
    · exact hZ
  rw [hrest _ hl]
  exact bcol hb _ _ hlt

theorem affine_early (hi : i.val + 1 = 2*n) (hX : ∀ t, g (X t) = turn i t)
    (hb : B g b) (t u : k) {l : J n} (hl : l ≠ i) (r : I n) :
    g (X t * b * (X u)⁻¹) r (e l) = g b r (e l) := by
  have he : (g b).mulVec (basisE k l) (e i) = 0 := by
    rw [basis_col]
    apply bcol hb
    rw [ge]
    have hne : l.val ≠ i.val := fun h => hl (Fin.ext h)
    omega
  have hf : (g b).mulVec (basisE k l) (f i) = 0 := by rw [basis_col,bef hb]
  have hz : (g b).mulVec (basisE k l) z = 0 := by rw [basis_col,bez hb]
  rw [← basis_col (g (X t * b * (X u)⁻¹)),map_mul,map_mul,← Matrix.mulVec_mulVec,turn_inv_basis hX _ hl,
    ← Matrix.mulVec_mulVec,hX,turn_fix i t _ he hf hz,basis_col]

theorem affine_col (hX : ∀ t, g (X t) = turn i t) (b : G) (t u : k) (r : I n) :
    g (X t * b * (X u)⁻¹) r (e i) = (turn i t).mulVec ((g b).mulVec (liftLine i u)) r := by
  rw [← basis_col (g (X t * b * (X u)⁻¹)),map_mul,map_mul,← Matrix.mulVec_mulVec,turn_inv_lift hX,
    ← Matrix.mulVec_mulVec,hX]

theorem affine_diag (hX : ∀ t, g (X t) = turn i t) (hb : B g b) (t u : k) :
    g (X t * b * (X u)⁻¹) (e i) (e i) = g b (f i) (f i) := by
  rw [affine_col hX,turn_e,lift_entry,bzf hb,bef hb,mul_zero,mul_zero,add_zero,sub_zero]

theorem affine_b (hg : model g) (hi : i.val + 1 = 2*n) (hX : ∀ t, g (X t) = turn i t)
    (hb : B g b) (t u : k) (he : g b z (f i) + u * g b z z = t * g b (f i) (f i)) :
    B g (X t * b * (X u)⁻¹) := by
  refine last_test hg hi hb (fun l hl => affine_early hi hX hb t u hl) ?_ ?_ ?_
  · rw [affine_diag hX hb]
    exact bne hg hb _
  · rw [affine_col hX,turn_z,lift_entry,lift_entry,bzf hb,bef hb,bez hb,mul_zero,
      mul_zero,add_zero,sub_zero,sub_zero,he,sub_self]
  · intro l hl
    have hl' : l.val ≠ i.val := fun h => hl (Fin.ext h)
    have hf : g b (f l) (f i) = 0 := hb _ _ (by rw [gf,gf];omega)
    rw [affine_col hX,turn_other_f _ _ _ hl,lift_entry,hf,bzf hb,bef hb,mul_zero,
      mul_zero,add_zero,sub_zero]

end IFreq.Short
end

noncomputable section
namespace IFreq
open Inert Short

variable {k G : Type} [NontriviallyNormedField k] [Group G] {n q : ℕ}
    {ord : k → ℤ} {π : k} {g : G →* M k n}

theorem short_root (s : Scale k q ord π) (hg : model g) (i : J n) (hi : i.val+1=2*n) :
    ∃ X : k → G, (∀ t, ‖t‖ ≤ 1 → K g (X t)) ∧
      (∀ t, 1 < ‖t‖ → ∃ b, B g b ∧ K g (b⁻¹ * X t) ∧
        ∀ l : J n, ord (g b (e l) (e l)) = if l = i then 2 * (-ord t) else 0) ∧
      (∀ b, B g b → ∃ a r : k, a ≠ 0 ∧ ord a = -ord (g b (e i) (e i)) ∧
        ∀ t, let c := X t * b * (X (a*t+r))⁻¹
             B g c ∧ ∀ l : J n, ord (g c (e l) (e l)) =
               if l = i then -ord (g b (e l) (e l)) else ord (g b (e l) (e l))) := by
  have hv (t : k) : ∃ a : G, g a = turn i t :=
    (hg _).mpr ⟨turn_det i t,turn_Q i t⟩
  choose X hX using hv
  have hK (t : k) (ht : ‖t‖ ≤ 1) : K g (X t) := by
    intro a b
    rw [hX]
    exact turn_integral s.ds i ht a b
  refine ⟨X,hK,fun t ht => ?_,fun b hb => ?_⟩
  · have hn : t ≠ 0 := fun e => by rw [e,norm_zero] at ht; exact (not_lt.mpr zero_le_one ht)
    have hu : ‖-t⁻¹‖ ≤ 1 := by
      rw [norm_neg,norm_inv]
      exact inv_le_one_of_one_le₀ ht.le
    refine ⟨_,triple_b hg hX hn,?_,fun l => ?_⟩
    · rw [mul_assoc,mul_inv_rev,inv_mul_cancel_right]
      exact kinv s.ds.na hg (kmul s.ds.na (hK _ hu) (hK 0 (by simp)))
    · rw [triple_diag hX hn]
      by_cases hl : l = i
      · rw [ite_eq_left hl,ite_eq_left hl,← neg_one_mul,sq,
          s.ord_mul (neg_ne_zero.mpr one_ne_zero) (mul_ne_zero (inv_ne_zero hn) (inv_ne_zero hn)),
          s.ord_norm (x:=-1) (by simp),zero_add,s.ord_mul (inv_ne_zero hn) (inv_ne_zero hn),
          s.ord_inv hn,two_mul]
      rw [ite_eq_right hl,ite_eq_right hl,s.ord_one]
  · let d := g b (f i) (f i)
    let c := g b z z
    have hd : d ≠ 0 := bne hg hb _
    have hc : c ≠ 0 := bne hg hb _
    have hdc : ord d = -ord (g b (e i) (e i)) := by
      have he := s.ord_mul (bne hg hb (e i)) (bne hg (binv hg hb) (e i))
      rw [bunit hg hb,s.ord_one] at he
      dsimp only [d]
      rw [bff hg]
      omega
    have hc0 : ord c = 0 := s.ord_norm (bzz hg hb)
    refine ⟨d/c, -(g b z (f i))/c,div_ne_zero hd hc,by rw [s.ord_div hd hc,hc0,sub_zero,hdc],
      fun t => ?_⟩
    dsimp only
    constructor
    · apply affine_b hg hi hX hb
      change g b z (f i) + (d/c*t + -(g b z (f i))/c) * c = t*d
      field_simp
      ring
    · intro l
      by_cases hl : l = i
      · subst l
        rw [ite_eq_left rfl,affine_diag hX hb]
        exact hdc
      rw [ite_eq_right hl,affine_early hi hX hb _ _ hl]

end IFreq
end

noncomputable section
namespace Inert

variable {k G : Type} [NontriviallyNormedField k] [Group G] {n q : ℕ}
    {g : G →* M k n} {ord : k → ℤ} {π : k}
    (s : Scale k q ord π) (hg : model g) (h : BK g)
    {r : ℕ} {l : Fin r → G} {a : G}
    (hc : IT.Cover (integral s.ds.na hg) a l) (hl : ∀ i, B g (l i))
    {α : J n → ℂ} (ha : ∀ i, α i ≠ 0) {i j : J n}

include h hc hl ha

theorem eigen_last_gen (hi : i.val+1=2*n) (hz : (delta q α i)^2 ≠ 1) :
    EigenSum g ord l (delta q α) = EigenSum g ord l (delta q (turn q α i)) := by
  obtain ⟨X,hx,hb,hw⟩ := IFreq.short_root s hg i hi
  refine rank_one s hg h hc hl (delta_ne s.qnz ha) _ X hz hx ?_ ?_
  · intro t ht
    obtain ⟨b,hB,hk,hd⟩ := hb t ht
    refine ⟨b,hB,hk,?_⟩
    have hv : dv g ord b = fun l => if l=i then 2*(-ord t) else 0 := funext hd
    rw [chi,hv,ev_support,zpow_mul]
    rfl
  intro b hB
  obtain ⟨u,v,hu,ho,ht⟩ := hw b hB
  refine ⟨u,v,hu,ev (delta q α) (fun m => if m=i then -dv g ord b m else dv g ord b m),?_,?_⟩
  · rw [ho,chi,ev_short s.qnz α hi]
    rfl
  intro t
  exact ⟨(ht t).1,congrArg (ev (delta q α)) (funext (ht t).2)⟩

theorem eigen_last (hi : i.val+1=2*n) :
    EigenSum g ord l (delta q α) = EigenSum g ord l (delta q (turn q α i)) := by
  by_cases hz : (delta q α i)^2 = 1
  · have hq := s.qnz
    have hα := ha i
    have he : turn q (turn q α i) i = α := by
      funext m
      by_cases hm : m=i
      · subst m;simp [turn,hq]
      simp [turn,hm]
    have hz' : (delta q (turn q α i) i)^2 ≠ 1 := by
      intro h'
      apply q_sq_ne s.ds
      simp only [delta,turn,show 2*n-i.val=1 by omega,ite_true,pow_one,div_pow] at hz h'
      field_simp at hz h'
      linear_combination -hz - h'
    have htmp := eigen_last_gen s hg h hc hl (turn_ne hq ha i) hi hz'
    rw [he] at htmp
    exact htmp.symm
  exact eigen_last_gen s hg h hc hl ha hi hz

omit h hc hl ha in
theorem flip_trn (q : ℕ) (α : J n → ℂ) (i j : J n) :
    trn (turn q (trn α i j) j) i j = turn q α i := by
  funext m
  have hf : Equiv.swap i j m = j ↔ m=i := by
    rw [← (Equiv.swap i j).injective.eq_iff (a:=m) (b:=i),Equiv.swap_apply_left]
  simp [trn,turn,hf]

theorem eigen_turn (i : J n) :
    EigenSum g ord l (delta q α) = EigenSum g ord l (delta q (turn q α i)) := by
  suffices ∀ m, i.val+1+m=2*n →
      EigenSum g ord l (delta q α) = EigenSum g ord l (delta q (turn q α i)) by
    exact this (2*n-(i.val+1)) (by omega)
  intro m
  induction m generalizing i α with
  | zero =>
    intro hm
    exact eigen_last s hg h hc hl ha hm
  | succ m ih =>
    intro hm
    let j : J n := ⟨i.val+1,by omega⟩
    have hij : adjIndex i j := rfl
    have hb := trn_ne ha i j
    have h1 := eigen_swap s hg h hc hl ha hij
    have h2 := ih hb j (by dsimp [j];omega)
    have h3 := eigen_swap s hg h hc hl (turn_ne s.qnz hb j) hij
    rw [flip_trn] at h3
    exact (h1.trans h2).trans h3

end Inert
end

noncomputable section
namespace Inert

variable {n q : ℕ}
def evI (t : Fin n) : J n := ⟨2*t.val,by omega⟩
def odI (t : Fin n) : J n := ⟨2*t.val+1,by omega⟩
def lo (hn : 2 ≤ n) : J n := ⟨2*n-2,by omega⟩
def hi (hn : 2 ≤ n) : J n := ⟨2*n-1,by omega⟩
def lft (t : Fin (n-1)) : J n := ⟨2*t.val,by omega⟩
def rgt (t : Fin (n-1)) : J n := ⟨2*t.val+1,by omega⟩

theorem jcases (hn : 2 ≤ n) (l : J n) :
    (∃ t : Fin (n-1), l = lft t ∨ l = rgt t) ∨ l = lo hn ∨ l = hi hn := by
  by_cases h : l.val < 2*n-2
  · left
    refine ⟨⟨l.val/2,by omega⟩,?_⟩
    by_cases he : l.val % 2=0
    · left;apply Fin.ext;dsimp [lft];omega
    · right;apply Fin.ext;dsimp [rgt];omega
  right
  by_cases he : l.val = 2*n-2
  · exact Or.inl (Fin.ext he)
  right;apply Fin.ext;dsimp [hi];omega

def shiftPairs (q : ℕ) (α : J n → ℂ) : ℕ → J n → ℂ
  | 0 => α
  | t+1 => if h : t<n then trn (turn q (shiftPairs q α t) (odI ⟨t,h⟩))
      (evI ⟨t,h⟩) (odI ⟨t,h⟩) else shiftPairs q α t

theorem shiftPairs_ne (hq : (q:ℂ) ≠ 0) {α : J n → ℂ} (ha : ∀ i, α i ≠ 0) (m : ℕ) :
    ∀ l, shiftPairs q α m l ≠ 0 := by
  induction m with
  | zero => exact ha
  | succ m ih =>
    rw [shiftPairs]
    split
    · exact trn_ne (turn_ne hq ih _) _ _
    · exact ih

theorem shiftPairs_val (α : J n → ℂ) (m : ℕ) (p : Fin n) :
    shiftPairs q α m (evI p) = (if p.val<m then (q:ℂ)/α (odI p) else α (evI p)) ∧
    shiftPairs q α m (odI p) = (if p.val<m then α (evI p) else α (odI p)) := by
  induction m with
  | zero => simp [shiftPairs]
  | succ m ih =>
    rw [shiftPairs]
    by_cases hm : m<n
    · rw [dite_eq_left hm]
      let t : Fin n := ⟨m,hm⟩
      rw [show (⟨m,hm⟩ : Fin n) = t from rfl]
      by_cases he : p=t
      · subst p
        have hne : evI t ≠ odI t := fun h => by
          have := congrArg Fin.val h
          dsimp [evI,odI] at this
          omega
        simp [trn,turn,hne,ih.1,ih.2,show t.val=m from rfl]
      · have hpt : p.val ≠ m := fun h => he (Fin.ext h)
        have h1 : evI p ≠ evI t := by intro he;have := congrArg Fin.val he;dsimp [evI,t] at this;omega
        have h2 : evI p ≠ odI t := by intro he;have := congrArg Fin.val he;dsimp [evI,odI,t] at this;omega
        have h3 : odI p ≠ evI t := by intro he;have := congrArg Fin.val he;dsimp [evI,odI,t] at this;omega
        have h4 : odI p ≠ odI t := by intro he;have := congrArg Fin.val he;dsimp [odI,t] at this;omega
        simp only [trn,turn,Equiv.swap_apply_of_ne_of_ne h1 h2,Equiv.swap_apply_of_ne_of_ne h3 h4,
          ite_eq_right h2,ite_eq_right h4,ih.1,ih.2,show p.val<m+1 ↔ p.val<m by omega, and_self]
    · rw [dite_eq_right hm]
      simpa only [show p.val<m+1 ↔ p.val<m by omega] using ih

theorem eigen_pairs {k G : Type} [NontriviallyNormedField k] [Group G]
    {g : G →* M k n} {ord : k → ℤ} {π : k}
    (s : Scale k q ord π) (hg : model g) (h : BK g)
    {r : ℕ} {l : Fin r → G} {a : G}
    (hc : IT.Cover (integral s.ds.na hg) a l) (hl : ∀ i, B g (l i))
    {α : J n → ℂ} (ha : ∀ i, α i ≠ 0) (m : ℕ) :
    EigenSum g ord l (delta q α) = EigenSum g ord l (delta q (shiftPairs q α m)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [shiftPairs]
    split
    next hm =>
      have hn := shiftPairs_ne s.qnz ha m
      have haj : adjIndex (evI (n:=n) ⟨m,hm⟩) (odI ⟨m,hm⟩) := rfl
      exact (ih.trans (eigen_turn s hg h hc hl hn _)).trans
        (eigen_swap s hg h hc hl (turn_ne s.qnz hn _) haj)
    exact ih

end Inert
end

namespace IT

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]

def graphVec (ρ : G →* Module.End ℂ V) (v : V) (φ : G → ℂ) (a : G) :
    (G → ℂ) × V := (fun x => φ (x*a),ρ a v)

def graph (ρ : G →* Module.End ℂ V) (v : V) (φ : G → ℂ) :
    Submodule ℂ ((G → ℂ) × V) := Submodule.span ℂ (Set.range (graphVec ρ v φ))

theorem graph_stable (ρ : G →* Module.End ℂ V) (v : V) (φ : G → ℂ)
    (a : G) {z : (G → ℂ) × V} (hz : z ∈ graph ρ v φ) :
    (fun x => z.1 (x*a),ρ a z.2) ∈ graph ρ v φ := by
  unfold graph at hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨g,rfl⟩ := hz
    apply Submodule.subset_span
    exact ⟨a*g,Prod.ext (funext fun x => congrArg φ (mul_assoc x a g).symm)
      (by simp only [graphVec,map_mul,mul_apply_eq_comp])⟩
  | zero =>
    change ((0 : G → ℂ),ρ a 0) ∈ _
    rw [map_zero]
    exact Submodule.zero_mem _
  | add p q _ _ hp hq =>
    change (_,ρ a (p.2 + q.2)) ∈ _
    rw [map_add]
    exact Submodule.add_mem _ hp hq
  | smul c p _ hp =>
    change (_,ρ a (c • p.2)) ∈ _
    rw [map_smul]
    exact Submodule.smul_mem _ c hp

theorem graph_mean (ρ : G →* Module.End ℂ V) (K : Subgroup G) (v : V) (φ : G → ℂ)
    (hvK : ∀ a, a ∈ K → ρ a v = v) (hφK : ∀ x a, a ∈ K → φ (x*a) = φ x)
    (hHecke : ∀ a : G, ∃ (r : ℕ) (b : Fin r → G),
      (∀ i j, (b i)⁻¹ * b j ∈ K → i = j) ∧
      (∀ x : G, (∃ h l, h ∈ K ∧ l ∈ K ∧ x = h*a*l) ↔ ∃ i, (b i)⁻¹*x ∈ K) ∧
      (∑ i, ρ (b i) v) = (∑ i, φ (b i)) • v)
    {z : (G → ℂ) × V} (hz : z ∈ graph ρ v φ) :
    MeanZero (fun k : ↥K => ρ k.val z.2 - z.1 k.val • v) := by
  unfold graph at hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a,rfl⟩ := hz
    obtain ⟨r,b,hd,hc,he⟩ := hHecke a
    exact orbit_mean ρ v φ hvK hφK (show Cover K a b from ⟨hd,hc⟩) he
  | zero =>
    change MeanZero (fun k : ↥K => ρ k.val 0 - (0 : ℂ) • v)
    simpa only [map_zero,zero_smul,sub_zero] using (meanZero_zero (D := ↥K) (V := V))
  | add p q _ _ hp hq =>
    change MeanZero (fun k : ↥K => ρ k.val (p.2 + q.2) - (p.1 k.val + q.1 k.val) • v)
    simpa only [map_add,add_smul,add_sub_add_comm] using hp.add hq
  | smul c p _ hp =>
    change MeanZero (fun k : ↥K => ρ k.val (c • p.2) - (c * p.1 k.val) • v)
    simpa only [map_smul,smul_sub,smul_smul] using hp.smul c

end IT

namespace IT

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]

/-- The simultaneous cyclic span is the graph of a surjection. -/
theorem spherical_quotient (ρ : G →* Module.End ℂ V) (K : Subgroup G) (v : V) (φ : G → ℂ)
    (hir : ∀ W : Submodule ℂ V, (∀ a : G, ∀ w ∈ W, ρ a w ∈ W) → W = ⊥ ∨ W = ⊤)
    (hv : v ≠ 0) (hvK : ∀ a, a ∈ K → ρ a v = v)
    (hφK : ∀ x a, a ∈ K → φ (x*a) = φ x) (_hφ1 : φ 1 = 1)
    (hHecke : ∀ a : G, ∃ (r : ℕ) (b : Fin r → G),
      (∀ i j, (b i)⁻¹ * b j ∈ K → i = j) ∧
      (∀ x : G, (∃ h l, h ∈ K ∧ l ∈ K ∧ x = h*a*l) ↔ ∃ i, (b i)⁻¹*x ∈ K) ∧
      (∑ i, ρ (b i) v) = (∑ i, φ (b i)) • v) :
    ∃ (M : Submodule ℂ (G → ℂ)) (F : ↥M →ₗ[ℂ] V),
      M = Submodule.span ℂ (Set.range fun a x => φ (x*a)) ∧
      Function.Surjective F ∧
      ∀ x : ↥M, ∀ a : G, ∃ y : ↥M, (∀ h, y.val h = x.val (h*a)) ∧ F y = ρ a (F x) := by
  let U := graph ρ v φ
  let N := U.comap (LinearMap.inr ℂ (G → ℂ) V)
  have hbot : N = ⊥ := by
    have hN (a : G) (w : V) (hw : w ∈ N) : ρ a w ∈ N :=
      graph_stable ρ v φ a (z := (0,w)) hw
    refine (hir N hN).resolve_right fun ht => hv ?_
    have hz : ((0 : G → ℂ),v) ∈ U := show v ∈ N by rw [ht]; exact Submodule.mem_top
    have hm := graph_mean ρ K v φ hvK hφK hHecke hz
    change MeanZero (fun k : ↥K => ρ k.val v - (0 : ℂ) • v) at hm
    have he (k : ↥K) : ρ k.val v = v := hvK k.val k.property
    exact MeanZero.const (D := ↥K) (by simpa only [he,zero_smul,sub_zero] using hm)
  have uniq {x : G → ℂ} {w z : V} (hw : (x,w) ∈ U) (hz : (x,z) ∈ U) : w = z := by
    have h : w-z ∈ N := by
      change ((0 : G → ℂ),w-z) ∈ U
      simpa only [Prod.mk_sub_mk,sub_self] using U.sub_mem hw hz
    rw [hbot] at h
    exact sub_eq_zero.mp h
  let M := U.map (LinearMap.fst ℂ (G → ℂ) V)
  have hex (x : ↥M) : ∃ w, (x.val,w) ∈ U := by
    obtain ⟨⟨f,w⟩,hw,he⟩ := x.property
    change f = x.val at he
    exact ⟨w,he ▸ hw⟩
  choose f hf using hex
  let F : ↥M →ₗ[ℂ] V := {
    toFun := f
    map_add' := fun x y => uniq (hf _) (U.add_mem (hf x) (hf y))
    map_smul' := fun c x => uniq (hf _) (U.smul_mem c (hf x)) }
  have hx (x : ↥M) (a : G) : ∃ y : ↥M, (∀ h, y.val h = x.val (h*a)) ∧ F y = ρ a (F x) := by
    have hs := graph_stable ρ v φ a (hf x)
    let y : ↥M := ⟨fun h => x.val (h*a),⟨_,hs,rfl⟩⟩
    exact ⟨y,fun _ => rfl,uniq (hf y) hs⟩
  refine ⟨M,F,?_,?_,hx⟩
  · dsimp only [M,U,graph]
    simp only [Submodule.map_span,← Set.range_comp,Function.comp_def,graphVec,LinearMap.fst_apply]
  · apply LinearMap.range_eq_top.mp
    have hr (a : G) (w : V) (hw : w ∈ LinearMap.range F) : ρ a w ∈ LinearMap.range F := by
      obtain ⟨x,rfl⟩ := hw
      obtain ⟨y,_,he⟩ := hx x a
      exact ⟨y,he⟩
    refine (hir _ hr).resolve_left fun hb => hv ?_
    have hgraph : (φ,v) ∈ U := by
      have h : graphVec ρ v φ 1 ∈ U := Submodule.subset_span (Set.mem_range_self _)
      simpa only [graphVec,mul_one,map_one,one_apply_eq_self] using h
    let x : ↥M := ⟨φ,⟨_,hgraph,rfl⟩⟩
    have h : v ∈ LinearMap.range F := ⟨x,uniq (hf x) hgraph⟩
    rw [hb] at h
    exact h

end IT

noncomputable section
namespace Inert

variable {n q : ℕ}

structure Parameters (hn : 2 ≤ n) (α : J n → ℂ) : Prop where
  pair : ∀ t : Fin (n-1), α (lft t) * α (rgt t) = 1
  last : α (lo hn) = 1
  sign : α (hi hn) = -1

theorem Parameters.ne {hn : 2 ≤ n} {α : J n → ℂ} (p : Parameters hn α) : ∀ l, α l ≠ 0 := by
  intro l
  rcases jcases hn l with ⟨t,rfl|rfl⟩|rfl|rfl
  · exact left_ne_zero_of_mul_eq_one (p.pair t)
  · exact right_ne_zero_of_mul_eq_one (p.pair t)
  · rw [p.last];exact one_ne_zero
  · rw [p.sign];exact neg_ne_zero.mpr one_ne_zero

def par (q : ℕ) (hn : 2 ≤ n) (α : J n → ℂ) :=
  delta q (shiftPairs q (turn q α (lo hn)) n)

def fac (q : ℕ) (α : J n → ℂ) (t : Fin (n-1)) := α (lft t) / (q:ℂ)^(2*n-2*t.val-1)

variable {hn : 2 ≤ n} {α : J n → ℂ}

theorem par_ne (hq : (q:ℂ) ≠ 0) (p : Parameters hn α) :
    ∀ l, par q hn α l ≠ 0 := delta_ne hq (shiftPairs_ne hq (turn_ne hq p.ne _) _)

theorem par_eq (hq : (q:ℂ) ≠ 0) (p : Parameters hn α) (t : Fin (n-1)) :
    par q hn α (lft t) = fac q α t ∧ par q hn α (rgt t) = fac q α t := by
  have he : lft t ≠ lo hn := by
    intro he;have := congrArg Fin.val he; dsimp [lft,lo] at this;omega
  have ho : rgt t ≠ lo hn := by
    intro he;have := congrArg Fin.val he; dsimp [rgt,lo] at this;omega
  let j : Fin n := ⟨t.val,by omega⟩
  have hh := shiftPairs_val (q:=q) (turn q α (lo hn)) n j
  rw [ite_eq_left j.isLt,ite_eq_left j.isLt] at hh
  change shiftPairs q (turn q α (lo hn)) n (lft t) = _ / turn q α (lo hn) (rgt t) ∧
    shiftPairs q (turn q α (lo hn)) n (rgt t) = turn q α (lo hn) (lft t) at hh
  simp only [turn,ite_eq_right he,ite_eq_right ho] at hh
  have hv := p.ne (rgt t)
  have hl := p.pair t
  have ha : (q:ℂ)/α (rgt t) = α (lft t)*q := by
    rw [div_eq_iff hv]
    rw [mul_right_comm,hl,one_mul]
  constructor
  · unfold par delta fac
    rw [hh.1,ha,show 2*n-(lft t).val = (2*n-2*t.val-1)+1 by dsimp [lft];omega,pow_succ]
    field_simp
  · unfold par delta fac
    rw [hh.2,show 2*n-(rgt t).val = 2*n-2*t.val-1 by dsimp [rgt];omega]

theorem par_end (hq : (q:ℂ) ≠ 0) (p : Parameters hn α) :
    par q hn α (lo hn) = -(q:ℂ)⁻¹ ∧ par q hn α (hi hn) = 1 := by
  let j : Fin n := ⟨n-1,by omega⟩
  have he : evI j = lo hn := by apply Fin.ext; dsimp [evI,j,lo];omega
  have ho : odI j = hi hn := by apply Fin.ext; dsimp [odI,j,hi];omega
  have hne : hi hn ≠ lo hn := by intro he;have := congrArg Fin.val he; dsimp [hi,lo] at this;omega
  have hh := shiftPairs_val (q:=q) (turn q α (lo hn)) n j
  rw [ite_eq_left j.isLt,ite_eq_left j.isLt, he,ho] at hh
  have hl : turn q α (lo hn) (lo hn) = q := by simp [turn,p.last]
  have hr : turn q α (lo hn) (hi hn) = -1 := by simp [turn,hne,p.sign]
  rw [hl,hr] at hh
  unfold par delta
  rw [hh.1,hh.2,show 2*n-(lo hn).val = 2 by dsimp [lo];omega,
    show 2*n-(hi hn).val=1 by dsimp [hi];omega,pow_one,div_self hq]
  exact ⟨by field_simp,rfl⟩

variable {k G V : Type} [NontriviallyNormedField k] [Group G] [AddCommGroup V] [Module ℂ V]
    {g : G →* M k n} {ord : k → ℤ} {π : k}

def Hecke (g : G →* M k n) (ρ : G →* Module.End ℂ V) (v : V)
    (ord : k → ℤ) (δ : J n → ℂ) :=
  ∀ a : G, ∃ (r : ℕ) (b : Fin r → G),
    (∀ i, B g (b i)) ∧
    (∀ i j, K g ((b i)⁻¹ * b j) → i = j) ∧
    (∀ x : G, (∃ h l, K g h ∧ K g l ∧ x = h*a*l) ↔ ∃ i, K g ((b i)⁻¹ * x)) ∧
    (∑ i, ρ (b i) v) = (∑ i, chi g ord δ (b i)) • v

theorem bk_of_hecke {ρ : G →* Module.End ℂ V} {v : V} {δ : J n → ℂ}
    (hc : Hecke g ρ v ord δ) : BK g := by
  intro x
  obtain ⟨_,b,hb,_,he,_⟩ := hc x
  obtain ⟨i,hi⟩ := (he x).mp ⟨1,1,kone g,kone g,by simp⟩
  exact ⟨b i,hb i,hi⟩

theorem spherical (s : Scale k q ord π) (hg : model g) (h : BK g)
    (ρ : G →* Module.End ℂ V) (v : V)
    (hir : ∀ W : Submodule ℂ V, (∀ a : G, ∀ w ∈ W, ρ a w ∈ W) → W = ⊥ ∨ W = ⊤)
    (hv : v ≠ 0) (hvK : ∀ a, K g a → ρ a v = v)
    (p : Parameters hn α) (hc : Hecke g ρ v ord (delta q α)) :
    ∃ (X : Submodule ℂ (G → ℂ)) (F : ↥X →ₗ[ℂ] V),
      X = Submodule.span ℂ (Set.range fun a x => phi h ord (par q hn α) (x*a)) ∧
      Function.Surjective F ∧
      ∀ x : ↥X, ∀ a : G, ∃ y : ↥X, (∀ z, y.val z = x.val (z*a)) ∧ F y = ρ a (F x) := by
  refine IT.spherical_quotient ρ (integral s.ds.na hg) v _ hir hv hvK (phi_k s hg h _)
    (phi_one s hg h _) ?_
  intro a
  obtain ⟨r,b,hb,hd,he,hv⟩ := hc a
  refine ⟨r,b,hd,he,?_⟩
  have H : IT.Cover (integral s.ds.na hg) a b := ⟨hd,he⟩
  have hh := (eigen_turn s hg h H hb p.ne (lo hn)).trans
    (eigen_pairs s hg h H hb (turn_ne s.qnz p.ne (lo hn)) n)
  rw [hv]
  apply congrArg (· • v)
  exact hh.trans (Finset.sum_congr rfl fun i _ => (phi_b s hg h _ (hb i)).symm)

end Inert
end

noncomputable section
namespace Inert

variable {k G : Type} [NontriviallyNormedField k] [Group G] {n : ℕ}
    {g : G →* M k n} {a b : G}
def blockN (i : J n) := if i.val+1=2*n then n else i.val/2
def level (n : ℕ) : I n → ℕ :=
  Sum.elim blockN (Sum.elim (fun i => 2*n-blockN i) (fun _ => n))

theorem block_le (i : J n) : blockN i ≤ n := by unfold blockN;split <;> omega
theorem block_mono (i j : J n) (h : i.val ≤ j.val) : blockN i ≤ blockN j := by
  unfold blockN;split <;> split <;> omega

theorem level_axis (n : ℕ) : Axis (level n) n := by
  rintro (i|i|⟨⟩)
  · change blockN i + (2*n-blockN i) = _
    have := block_le i
    omega
  · change 2*n-blockN i + blockN i = _
    have := block_le i
    omega
  change n+n=2*n
  omega

theorem level_mono {i j : I n} (h : grad n i ≤ grad n j) : level n i ≤ level n j := by
  rcases i with i|i|⟨⟩ <;> rcases j with j|j|⟨⟩ <;>
    simp only [grad,grade,level,blockN,Sum.elim_inl,Sum.elim_inr] at * <;>
    (try split_ifs) <;> omega

abbrev Par (g : G →* M k n) (a : G) := (g a).BlockTriangular (level n)
abbrev parSub (hg : model g) := triSub (level n) hg

theorem bpar (ha : B g a) : Par g a := by
  intro i j h
  exact ha _ _ (lt_of_not_ge (fun he => h.not_ge (level_mono he)))

theorem level_l (i : Fin (n-1)) : level n (e (lft i)) = i.val := by
  change blockN _ = _
  unfold blockN lft
  dsimp;split <;> omega

theorem level_r (i : Fin (n-1)) : level n (e (rgt i)) = i.val := by
  change blockN _ = _
  unfold blockN rgt
  dsimp;split <;> omega

theorem level_lo (hn : 2 ≤ n) : level n (e (lo hn)) = n-1 := by
  change blockN _ = _
  unfold blockN lo
  dsimp;split <;> omega

theorem level_hi (hn : 2 ≤ n) : level n (e (hi hn)) = n := by
  change blockN _ = _
  unfold blockN hi
  dsimp;split <;> omega

theorem level_pair (i : Fin (n-1)) (j : I n) (h : level n j = i.val) :
    j = e (lft i) ∨ j = e (rgt i) := by
  rcases j with l|l|⟨⟩
  · change blockN l = _ at h
    simp only [e,Sum.inl.injEq]
    unfold blockN at h
    by_cases he : l.val % 2=0
    · left;apply Fin.ext;dsimp [lft];split at h <;> omega
    right;apply Fin.ext;dsimp [rgt];split at h <;> omega
  · change 2*n-blockN l = _ at h
    have := block_le l
    omega
  change n = i.val at h
  omega

theorem level_single (hn : 2 ≤ n) (j : I n) (h : level n j = n-1) : j = e (lo hn) := by
  rcases j with l|l|⟨⟩
  · change blockN l = _ at h
    simp only [e,Sum.inl.injEq]
    apply Fin.ext;dsimp [lo];unfold blockN at h;split at h <;> omega
  · change 2*n-blockN l = _ at h
    have := block_le l
    omega
  change n = n-1 at h
  omega

theorem orbit_rep {P U : Subgroup G} {x y : G} (hy : y ∈ IT.orbit P U x) :
    IT.orbit P U y = IT.orbit P U x := by
  obtain ⟨a,ha,b,hb,rfl⟩ := hy
  apply Set.Subset.antisymm
  · rintro _ ⟨c,hc,d,hd,rfl⟩
    exact ⟨c*a,P.mul_mem hc ha,b*d,U.mul_mem hb hd,by simp only [mul_assoc]⟩
  rintro _ ⟨c,hc,d,hd,rfl⟩
  exact ⟨c*a⁻¹,P.mul_mem hc (P.inv_mem ha),b⁻¹*d,U.mul_mem (U.inv_mem hb) hd,
    by simp only [mul_assoc,inv_mul_cancel_left,mul_inv_cancel_left]⟩

theorem cell_local [TopologicalSpace G] [IsTopologicalGroup G] (hg : model g)
    (cg : Continuous g) (x : G) : IsLocallyClosed (IT.orbit (parSub hg) (IT.unip g) x) := by
  obtain ⟨w,r,b,c,hw,hr,hb,hc,rfl⟩ := bruhat hg x
  have hp : b*r*c ∈ IT.orbit (parSub hg) (IT.unip g) (r*c) :=
    ⟨b,bpar hb,1,(IT.unip g).one_mem,by rw [mul_one,mul_assoc]⟩
  rw [orbit_rep hp]
  obtain ⟨T,ht,hst,hn,hbd⟩ := cell_boundary hg cg (level_axis n) hw hr
  let O := IT.orbit (parSub hg) (IT.unip g) (r*c)
  have hx : r*c ∉ T := by
    intro he
    have H := hst _ he 1 (parSub hg).one_mem c⁻¹ (tri_inv hg (b_lev hc))
    rw [one_mul,mul_inv_cancel_right] at H
    exact hn H
  refine ⟨Tᶜ,closure O,ht.isOpen_compl,isClosed_closure,?_⟩
  apply Set.Subset.antisymm
  · rintro y hy
    refine ⟨?_,subset_closure hy⟩
    obtain ⟨a,ha,u,hu,rfl⟩ := hy
    intro he
    have H := hst _ he a⁻¹ ((parSub hg).inv_mem ha) u⁻¹
      (tri_inv hg (u_lev (show U g u from hu)))
    rw [← mul_assoc,inv_mul_cancel_left,mul_inv_cancel_right] at H
    exact hx H
  exact fun _ h => Classical.byContradiction fun h' => h.1 (hbd c (b_lev hc) ⟨h.2,h'⟩)

end Inert
end

noncomputable section
namespace Inert

variable {n : ℕ}

def pre (i : Fin n) : J n := ⟨i.val,by omega⟩
def tail (i : Fin (n-1)) : J n := ⟨n+i.val,by omega⟩
def lastP (hn : 2 ≤ n) : Fin n := ⟨n-1,by omega⟩

def tauE (i : J n) := if i.val<n then 2*n-i.val else if i.val+1=2*n then n else i.val-n
def τ (n : ℕ) : I n → ℕ :=
  Sum.elim tauE (Sum.elim (fun i => 2*n-tauE i) (fun _ => n))

abbrev Cell (n : ℕ) := {ij : Fin n × Fin (n-1) // ij.2.val ≤ ij.1.val}

def Szero {k G : Type} [NontriviallyNormedField k] [Group G] {g : G →* M k n}
    (hg : model g) : Subgroup G := IT.unip g ⊓ triSub (τ n) hg

theorem tau_axis (n : ℕ) : Axis (τ n) n := by
  rintro (l|l|⟨⟩) <;> simp only [τ,bar,f,e,z,tauE,Sum.elim_inl,Sum.elim_inr] <;>
    (try split_ifs) <;> omega

theorem tau_pre (i : Fin n) : τ n (e (pre i)) = 2*n-i.val := by
  change tauE (pre i) = _
  simp [tauE,pre]
theorem tau_pre_f (i : Fin n) : τ n (f (pre i)) = i.val := by
  change 2*n-τ n (e (pre i)) = _
  rw [tau_pre];omega
theorem tau_tail (i : Fin (n-1)) : τ n (e (tail i)) = i.val := by
  change tauE (tail i) = _
  unfold tauE tail
  dsimp;split_ifs <;> omega
theorem tau_tail_f (i : Fin (n-1)) : τ n (f (tail i)) = 2*n-i.val := by
  change 2*n-τ n (e (tail i)) = _
  rw [tau_tail]
theorem tau_hi (hn : 2 ≤ n) : τ n (e (hi hn)) = n := by
  change tauE _ = _
  unfold tauE hi
  dsimp;split_ifs <;> omega
theorem tau_hi_f (hn : 2 ≤ n) : τ n (f (hi hn)) = n := by
  change 2*n-τ n (e (hi hn)) = _
  rw [tau_hi];omega

theorem lev_pre (i : Fin n) : lev n (e (pre i)) = i.val := min_eq_left i.isLt.le
theorem lev_pre_f (i : Fin n) : lev n (f (pre i)) = 2*n-i.val := by
  change 2*n-lev n (e (pre i)) = _
  rw [lev_pre]
theorem lev_tail (i : Fin (n-1)) : lev n (e (tail i)) = n := by
  change min (n+i.val) n = n
  omega
theorem lev_tail_f (i : Fin (n-1)) : lev n (f (tail i)) = n := by
  change 2*n-lev n (e (tail i)) = _
  rw [lev_tail]; omega
theorem lev_hi (hn : 2 ≤ n) : lev n (e (hi hn)) = n := by
  change min (2*n-1) n = n
  omega
theorem lev_hi_f (hn : 2 ≤ n) : lev n (f (hi hn)) = n := by
  change 2*n-lev n (e (hi hn)) = _
  rw [lev_hi]; omega

theorem pt_cases (hn : 2 ≤ n) (l : J n) :
    (∃ i : Fin n, l=pre i) ∨ (∃ j : Fin (n-1), l=tail j) ∨ l=hi hn := by
  by_cases hl : l.val<n
  · exact Or.inl ⟨⟨l.val,hl⟩,rfl⟩
  right
  by_cases hj : l.val+1=2*n
  · right;apply Fin.ext;dsimp [hi];omega
  left
  refine ⟨⟨l.val-n,by omega⟩,?_⟩
  apply Fin.ext;dsimp [tail];omega

end Inert
end

end LiuInert
