import Conjectures.CenterManuscripts.HqqPairedTwists.Twists.Series
import Conjectures.CenterManuscripts.HqqPairedTwists.Twists.Arithmetic
import Conjectures.CenterManuscripts.HqqPairedTwists.Twists.Intersection
import Conjectures.CenterManuscripts.HqqPairedTwists.Twists.Assembly
import Conjectures.CenterManuscripts.HqqPairedTwists.Twists.Theta
import Conjectures.CenterManuscripts.HqqPairedTwists.Twists.Positive
import Conjectures.CenterManuscripts.HqqPairedTwists.Twists.Genus
import Conjectures.CenterManuscripts.HqqPairedTwists.Twists.Packet
import Conjectures.CenterManuscripts.HqqPairedTwists.Twists.Cover1
import Conjectures.CenterManuscripts.HqqPairedTwists.Twists.Orbit

-- Twists.Comparison.Shift
section

/-!
Scalar reindexing in RankTheory/Kernel.md §3.

We are free to choose one complete family for the fixed-point table.
For each positive n we choose a single set of representatives of trace
zero. At determinant M and even trace 2a we use exactly the translate
by aI of the representatives at n = M−a². The odd traces are retained
from an arbitrary complete set at M. This works for both transforms at
once and never compares values at different representatives.
-/

namespace HqqPT.Comparison
open Orbit Orbits Modular.HqqCM HqqTwin Finset
open scoped Classical
noncomputable section

variable {N M m : ℕ} {x y : Node} {a : ℤ}

def TraceBound : Prop :=
  ∀ {n : ℕ} {q : Node}, Fixed n q → q.1.trace ^ 2 < 4*(n:ℤ)

def shift (a : ℤ) (x : Node) : Node := (x.1 + a • (1 : MatInt), x.2)

theorem shift_cancel (a : ℤ) (x : Node) : shift (-a) (shift a x) = x := by
  simp [shift]

theorem shift_cancel' (a : ℤ) (x : Node) : shift a (shift (-a) x) = x := by
  simpa using shift_cancel (-a) x

theorem shift_injective (a : ℤ) : Function.Injective (shift a) :=
  Function.LeftInverse.injective (shift_cancel a)

theorem trace_shift (a : ℤ) (x : Node) :
    (shift a x).1.trace = x.1.trace + 2*a := by
  simp only [shift,Matrix.trace_fin_two,Matrix.add_apply,Matrix.smul_apply,
    Matrix.one_apply,smul_eq_mul,↓reduceIte,mul_one]
  ring

theorem det_shift (a : ℤ) (x : Node) :
    (shift a x).1.det = x.1.det + a*x.1.trace + a^2 := by
  simp only [shift,Matrix.trace_fin_two,Matrix.det_fin_two,Matrix.add_apply,
    Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,show (0:Fin 2) ≠ 1 by decide,
    show (1:Fin 2) ≠ 0 by decide,↓reduceIte,mul_one,mul_zero,add_zero]
  ring

theorem similar_shift (a : ℤ) (h : Similar N x y) :
    Similar N (shift a x) (shift a y) := by
  obtain ⟨γ,hγ,hz,he⟩ := h
  refine ⟨γ,hγ,hz,?_⟩
  simp only [shift,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,he]

theorem pure_pos (h : Pure m x) : 0 < m := by
  have hv := h.2.1.1
  rw [h.1] at hv
  exact_mod_cast hv

theorem pure_nonscalar (h : Pure m x) (a : ℤ) : x.1 ≠ a • (1 : MatInt) := by
  intro he
  have ht := h.2.2
  simp only [he,Matrix.trace_fin_two,Matrix.smul_apply,
    Matrix.one_apply,smul_eq_mul,↓reduceIte,mul_one] at ht
  have ha : a = 0 := by omega
  have hd := h.2.1.1
  simp [he,ha] at hd

theorem sq_lt (t : TraceBound) (h : Fixed M x) (he : x.1.trace = 2*a) :
    a.natAbs^2 < M := by
  have hd := t h
  rw [he] at hd
  have hs : (↑(a.natAbs^2) : ℤ) < M := by rw [Division.sq_cast];linarith
  exact_mod_cast hs

theorem pure_of_fixed (t : TraceBound) (h : Fixed M x) (he : x.1.trace = 2*a) :
    Pure (M-a.natAbs^2) (shift (-a) x) := by
  have hl := sq_lt t h he
  have hd : (shift (-a) x).1.det = ((M-a.natAbs^2 : ℕ) : ℤ) := by
    rw [det_shift,he,h.1,Nat.cast_sub hl.le,Division.sq_cast]
    ring
  have hp : 0 < (shift (-a) x).1.det := by rw [hd];omega
  exact ⟨hd,isogeny_add_scalar h.2.1 (-a) hp,by rw [trace_shift,he];ring⟩

theorem fixed_of_pure (h : Pure (M-a.natAbs^2) x) : Fixed M (shift a x) := by
  have hl := pure_pos h
  have hd : (shift a x).1.det = (M:ℤ) := by
    rw [det_shift,h.2.2,h.1,Nat.cast_sub (by omega),Division.sq_cast]
    ring
  have hp : 0 < (shift a x).1.det := by rw [hd];omega
  refine ⟨hd,isogeny_add_scalar h.2.1 a hp,fun b hb => pure_nonscalar h (b-a) ?_⟩
  rw [sub_smul,eq_sub_iff_add_eq]
  exact hb

structure Reps (N : ℕ) where
  raw : Samples
  full : Full N raw
  traceless : ℕ → Finset Node
  complete : ∀ m, Complete N (Pure m) (traceless m)

theorem reps_exist (fixed : FixedComplete) (pure : PureComplete) (N : ℕ) [NeZero N] :
    Nonempty (Reps N) := by
  choose raw full using fun n : ℕ+ => fixed N n.val n.property
  have h (m : ℕ) : ∃ P, Complete N (Pure m) P := by
    rcases eq_zero_or_pos m with rfl | h
    · exact ⟨∅,by simp,fun x hx => (Nat.lt_irrefl _ (pure_pos hx)).elim⟩
    exact pure N m h
  choose P hP using h
  exact ⟨⟨raw,full,P,hP⟩⟩

namespace Reps

variable (A : Reps N) {n : ℕ+}

def samples (n : ℕ+) : Finset Node :=
  ((A.raw n).filter fun q => ¬ (2 : ℤ) ∣ q.1.trace) ∪
    (Division.box n.val).biUnion fun a =>
      (A.traceless (n.val - a.natAbs^2)).image (shift a)

theorem zero : A.traceless 0 = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun x hx => ?_
  exact Nat.lt_irrefl _ (pure_pos ((A.complete 0).1 x hx))

theorem pure_mem (hx : x ∈ A.traceless m) : Pure m x :=
  (A.complete m).1 x hx

theorem mem_shift (hx : x ∈ A.traceless (n.val - a.natAbs^2)) :
    shift a x ∈ A.samples n := by
  have hp := pure_pos (A.pure_mem hx)
  have ha : a ∈ Division.box n.val :=
    Division.mem_box (d := 1) (by decide) (by unfold Division.deg;omega)
  exact mem_union_right _ (mem_biUnion.mpr ⟨a,ha,mem_image_of_mem _ hx⟩)

theorem mem_cases (hx : x ∈ A.samples n) :
    (x ∈ A.raw n ∧ ¬ (2 : ℤ) ∣ x.1.trace) ∨
      ∃ a : ℤ, ∃ y ∈ A.traceless (n.val - a.natAbs^2), shift a y = x := by
  rcases mem_union.mp hx with h | h
  · exact .inl (mem_filter.mp h)
  obtain ⟨a,_,ha⟩ := mem_biUnion.mp h
  exact .inr ⟨a,mem_image.mp ha⟩

theorem mem_odd (ho : ¬ (2 : ℤ) ∣ x.1.trace) :
    x ∈ A.samples n ↔ x ∈ A.raw n := by
  refine ⟨fun hx => ?_,fun hx => mem_union_left _ (mem_filter.mpr ⟨hx,ho⟩)⟩
  rcases A.mem_cases hx with ⟨h,_⟩ | ⟨a,y,hy,rfl⟩
  · exact h
  exact (ho ⟨a,by rw [trace_shift,(A.pure_mem hy).2.2,zero_add]⟩).elim

theorem mem_even (he : x.1.trace = 2*a) :
    x ∈ A.samples n ↔ shift (-a) x ∈ A.traceless (n.val - a.natAbs^2) := by
  constructor
  · intro hx
    rcases A.mem_cases hx with ⟨_,ho⟩ | ⟨b,y,hy,rfl⟩
    · exact (ho ⟨a,he⟩).elim
    rw [trace_shift,(A.pure_mem hy).2.2] at he
    have hb : b = a := by omega
    rw [hb,shift_cancel]
    rwa [← hb]
  · intro hx
    simpa only [shift_cancel'] using A.mem_shift (n := n) (a := a) hx

theorem slice (n : ℕ+) (a : ℤ) :
    ((A.samples n).filter fun q => q.1.trace = 2*a) =
      (A.traceless (n.val - a.natAbs^2)).image (shift a) := by
  ext x
  rw [mem_filter,mem_image]
  constructor
  · rintro ⟨hx,he⟩
    exact ⟨_,(A.mem_even he).mp hx,shift_cancel' _ _⟩
  · rintro ⟨y,hy,rfl⟩
    exact ⟨A.mem_shift hy,by rw [trace_shift,(A.pure_mem hy).2.2,zero_add]⟩

theorem fixed (hx : x ∈ A.samples n) : Fixed n.val x := by
  rcases A.mem_cases hx with ⟨h,_⟩ | ⟨a,y,hy,rfl⟩
  · exact (A.full n).1 x h
  exact fixed_of_pure (A.pure_mem hy)

theorem samples_full (t : TraceBound) : Full N A.samples := by
  intro n
  refine ⟨fun x hx => A.fixed hx,fun y hy => ?_⟩
  by_cases he : (2 : ℤ) ∣ y.1.trace
  · obtain ⟨a,ha⟩ := he
    obtain ⟨x,⟨hx,he⟩,huniq⟩ :=
      (A.complete _).2 _ (pure_of_fixed t hy ha)
    have hsim := similar_shift a he
    rw [shift_cancel'] at hsim
    refine ⟨shift a x,⟨A.mem_shift hx,hsim⟩,?_⟩
    rintro z ⟨hz,h⟩
    have ht : z.1.trace = 2*a := (similar_trace h).symm.trans ha
    have hz' := huniq (shift (-a) z) ⟨(A.mem_even ht).mp hz,similar_shift _ h⟩
    rw [← hz',shift_cancel']
  · obtain ⟨x,⟨hx,he'⟩,huniq⟩ := (A.full n).2 y hy
    refine ⟨x,⟨(A.mem_odd (by rw [← similar_trace he'];exact he)).mpr hx,he'⟩,?_⟩
    rintro z ⟨hz,h⟩
    exact huniq z ⟨(A.mem_odd (by rw [← similar_trace h];exact he)).mp hz,h⟩

/-- A single summand is counted at exactly one trace, or vanishes. -/
theorem by_trace (t : TraceBound) {D : ℕ} (hd : 0 < D)
    {W : Node → ℂ} (hw : ∀ q, W q ≠ 0 → 2*(D:ℤ) ∣ q.1.trace) (n : ℕ+) :
    ∑ q ∈ A.samples n, W q =
      ∑ k ∈ Division.box n.val, ∑ q ∈ A.traceless (n.val - ((D:ℤ)*k).natAbs^2),
        W (shift ((D:ℤ)*k) q) := by
  let H (k : ℤ) (q : Node) :=
    if q.1.trace = 2*((D:ℤ)*k) then W q else 0
  have hh (q : Node) (hq : q ∈ A.samples n) :
      W q = ∑ k ∈ Division.box n.val, H k q := by
    by_cases hz : W q = 0
    · simp [H,hz]
    obtain ⟨k,hk⟩ := hw q hz
    rw [mul_assoc] at hk
    have hl := sq_lt t (A.fixed hq) hk
    rw [Int.natAbs_mul,Int.natAbs_natCast,mul_pow] at hl
    have hm := Division.mem_box (d := D^2) (k := k) (M := n.val) (by positivity) hl.le
    rw [sum_eq_single_of_mem k hm]
    · exact (ite_eq_left hk).symm
    · intro j _ hj
      refine ite_eq_right fun he => hj ?_
      have hn : (D:ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
      exact mul_left_cancel₀ hn (mul_left_cancel₀ two_ne_zero (he.symm.trans hk))
  rw [sum_congr rfl hh,sum_comm]
  refine sum_congr rfl fun k _ => ?_
  unfold H
  rw [← sum_filter,A.slice,sum_image (shift_injective _).injOn]

end Reps

/-- The remaining indicator has at most one positive complementary
index. Truncated subtraction accounts for overshoot since F 0 = 0. -/
theorem complement {E : ℕ} (he : 0 < E) {F : ℕ → ℂ} (h₀ : F 0 = 0)
    (hz : ∀ m, ¬ E ∣ m → F m = 0) (M d : ℕ) :
    F (M-d) = ∑ m ∈ range (M+1), if M = d + E*m then F (E*m) else 0 := by
  by_cases h : d ≤ M ∧ E ∣ M-d
  · obtain ⟨hd,m,hm⟩ := h
    have hem := Nat.le_mul_of_pos_left m he
    rw [sum_eq_single_of_mem m (mem_range.mpr (by omega : m < M+1))]
    · rw [ite_eq_left (by omega : M = d + E*m),hm]
    · intro j _ hj
      exact ite_eq_right fun hj' => hj (Nat.eq_of_mul_eq_mul_left he (by omega))
  · have hf : F (M-d) = 0 := by
      by_cases hd : d ≤ M
      · exact hz _ (fun e => h ⟨hd,e⟩)
      rw [Nat.sub_eq_zero_of_le (by omega),h₀]
    rw [hf]
    symm
    refine sum_eq_zero fun m _ => ite_eq_right fun hm => h ?_
    exact ⟨by omega,⟨m,by omega⟩⟩

theorem Reps.convolution (A : Reps N) (t : TraceBound) {D E : ℕ} (hd : 0 < D) (he : 0 < E)
    (W : Node → ℂ) (hw : ∀ q, W q ≠ 0 → 2*(D:ℤ) ∣ q.1.trace)
    (hi : ∀ k q, W (shift ((D:ℤ)*k) q) = W q)
    (hz : ∀ m, 0 < m → ¬ E ∣ m → (∑ q ∈ A.traceless m, W q) = 0) (n : ℕ+) :
    ∑ q ∈ A.samples n, W q =
      Division.conv (D^2) E (fun m => ∑ q ∈ A.traceless (E*m), W q) n.val := by
  let F (m : ℕ) := ∑ q ∈ A.traceless m, W q
  have h₀ : F 0 = 0 := by simp [F,A.zero]
  have hx (m) (hm : ¬ E ∣ m) : F m = 0 :=
    hz m (Nat.pos_of_ne_zero fun e => hm (by rw [e];exact dvd_zero _)) hm
  rw [A.by_trace t hd hw n]
  refine sum_congr rfl fun k _ => ?_
  simp only [hi,Int.natAbs_mul,Int.natAbs_natCast,mul_pow]
  exact complement he h₀ hx _ _

end
end HqqPT.Comparison

end

-- Twists.Assembly.Tests
section

/-!
The scalar tests in RankTheory/Kernel.md only need additive functions
to the rationals. Localization at the nonzero integers detects equality
modulo torsion, and linear functionals separate the localized points.
The sign can even be chosen separately for each test.
-/

namespace HqqPT.Assembly

open HqqTwin
open scoped nonZeroDivisors
noncomputable section

variable {P Q : APt}

private theorem clear_localization {R : Type} [CommRing R] (S : Submonoid R)
    {G : Type} [AddCommGroup G] [Module R G] {x y : G}
    (h : LocalizedModule.mkLinearMap S G x = LocalizedModule.mkLinearMap S G y) :
    ∃ a : S, (a : R) • x = (a : R) • y :=
  (IsLocalizedModule.eq_iff_exists S (LocalizedModule.mkLinearMap S G)).mp h

theorem Same.of_tests (h : ∀ f : APt →+ ℚ, f P = f Q) : Same P Q := by
  let i := LocalizedModule.mkLinearMap ℤ⁰ APt
  have he : i P = i Q := by
    by_contra hn
    obtain ⟨f,hf⟩ := Module.Projective.exists_dual_ne_zero (FractionRing ℤ)
      (sub_ne_zero.mpr hn)
    let e := IsLocalization.algEquiv ℤ⁰ (FractionRing ℤ) ℚ
    let g : APt →+ ℚ := e.toAlgHom.toRingHom.toAddMonoidHom.comp
      (f.toAddMonoidHom.comp i.toAddMonoidHom)
    apply hf
    rw [map_sub,sub_eq_zero]
    exact e.injective (h g)
  obtain ⟨a,ha⟩ := clear_localization ℤ⁰ he
  have hn : (a : ℤ) ≠ 0 := nonZeroDivisors.ne_zero a.property
  change (a : ℤ) • P = (a : ℤ) • Q at ha
  have he' : |(a : ℤ)| • P = |(a : ℤ)| • Q := by
    rcases le_total 0 (a : ℤ) with h₀ | h₀
    · rwa [abs_of_nonneg h₀]
    rw [abs_of_nonpos h₀,neg_smul,neg_smul,ha]
  rw [Int.abs_eq_natAbs,natCast_zsmul,natCast_zsmul] at he'
  exact ⟨(a : ℤ).natAbs,by omega,he'⟩

theorem SignedPt.of_tests (h : ∀ f : APt →+ ℚ, f P = f Q ∨ f P = -f Q) :
    SignedPt P Q := by
  by_cases he : ∀ f : APt →+ ℚ, f P = f Q
  · exact .inl (Same.of_tests he)
  obtain ⟨g,hg⟩ := not_forall.mp he
  have hneg := (h g).resolve_left hg
  right
  apply Same.of_tests
  intro f
  rw [map_neg]
  rcases h f with hp | hp
  · have hs := h (g+f)
    simp only [AddMonoidHom.add_apply] at hs
    rcases hs with hs | hs
    · rw [hp] at hs
      exact (hg (add_right_cancel hs)).elim
    rw [hneg,neg_add] at hs
    exact add_left_cancel hs
  · exact hp

end
end HqqPT.Assembly

end

-- Twists.Comparison.Core
section

/-!
RankTheory/Kernel.md §§1,3 and RankTheory/Flow.md §3.
The two expansions are taken on the same fixed-point table. The trace
restrictions supply the two square terms. Vanishing on the other
determinant layers supplies the linear terms. The coefficient of index
three need not come from a squarefree discriminant in the five case:
we eliminate it by cross multiplication against the auxiliary prime.
-/

namespace HqqPT.Comparison

open Orbit Orbits Modular Modular.HqqCM HqqTwin Theta Finset
open scoped Classical
noncomputable section

def Realization : Prop :=
  ∀ (u : ℕ) [NeZero (64*u)], Squarefree u → (u % 8=5 ∨ u % 8=7) →
    ∀ S : Orbit.Samples, Orbit.Full (64*u) S → ∀ l : HqqTwin.APt →+ ℂ,
      Theta.realizes (Orbit.fixedTable (64*u) S l) (Theta.both (Indefinite.w u))

def SecondaryZero : Prop :=
  ∀ {u m : ℕ} [NeZero (64*u)], Squarefree u → (u % 8=5 ∨ u % 8=7) → 0 < m →
    ¬(32*u ∣ m ∧ m/(32*u) % 4=1) →
    ∀ {S : Finset Node}, Complete (64*u) (Pure m) S → ∀ l : APt →+ ℂ,
      secondary u l S = 0

structure Inputs : Prop where
  fixed : FixedComplete
  pure : PureComplete
  trace : TraceBound
  cancel : SecondaryZero

variable {u m v r t : ℕ} {x : Node}

section Primal
open Indefinite
variable [NeZero (64*u)]

def firstWeight (u : ℕ) (x : Node) := w u (reduce (64*u) x.1)

theorem first_trace (h : firstWeight u x ≠ 0) : 2*(↑(4*u : ℕ):ℤ) ∣ x.1.trace := by
  unfold firstWeight at h
  rw [w_reduce] at h
  have ht : 8*(u:ℤ) ∣ x.1 0 0 + x.1 1 1 := by
    by_contra hn
    exact h (ite_eq_right hn)
  rw [Matrix.trace_fin_two,Nat.cast_mul,Nat.cast_ofNat,← mul_assoc]
  exact ht

theorem primal_add (u : ℕ) (t ξ b c k : ℤ) :
    primal u t ξ b c + ((↑(4*u : ℕ):ℤ)*k) • (1 : MatInt) =
      primal u (t+k) ξ b c := by
  ext i j
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp [primal] <;> ring

theorem first_shift_ne (k : ℤ) (h : firstWeight u x ≠ 0) :
    firstWeight u (shift ((↑(4*u : ℕ):ℤ)*k) x) = firstWeight u x := by
  obtain ⟨t,ξ,b,c,he,ha,hb,hc,_⟩ := (w_support (u := u) (Y := x.1)).mp h
  simp only [firstWeight,shift,he,primal_add,w_primal _ _ _ _ ha hb hc]

theorem first_shift (k : ℤ) (x : Node) :
    firstWeight u (shift ((↑(4*u : ℕ):ℤ)*k) x) = firstWeight u x := by
  by_cases h : firstWeight u x ≠ 0
  · exact first_shift_ne k h
  by_cases h' : firstWeight u (shift ((↑(4*u : ℕ):ℤ)*k) x) ≠ 0
  · have he := first_shift_ne (-k) h'
    rw [mul_neg,shift_cancel] at he
    exact he.symm
  exact (not_ne_iff.mp h').trans (not_ne_iff.mp h).symm

theorem first_dvd (hu : Squarefree u) (hx : Pure m x) (h : firstWeight u x ≠ 0) :
    u ∣ m := by
  have hp (p : ℕ) (hp : p ∈ u.primeFactors) : p ∣ m := by
    have ht := (w_layer (Y := x.1) (u := u) (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp) h).2
    have hd : (x.1.det : ZMod p) = 0 := by
      simpa only [Matrix.det_fin_two,reduce_apply,Int.cast_sub,Int.cast_mul] using ht
    rw [hx.1,Int.cast_natCast] at hd
    exact (ZMod.natCast_eq_zero_iff _ _).mp hd
  have ht : ∏ p ∈ u.primeFactors, p ∣ m := prod_primes_dvd m
    (fun _ hp => Nat.prime_iff.mp (Nat.prime_of_mem_primeFactors hp)) hp
  rwa [Nat.prod_primeFactors_of_squarefree hu] at ht

private theorem odd_square (a : ℤ) (ha : Odd a) : a^2 % 8 = 1 := by
  have ho := Int.odd_iff.mp ha
  have he : a % 8 = 1 ∨ a % 8 = 3 ∨ a % 8 = 5 ∨ a % 8 = 7 := by omega
  rw [sq,Int.mul_emod]
  rcases he with h | h | h | h <;> rw [h] <;> norm_num

theorem first_seven (hx : Pure m x) (h : firstWeight u x ≠ 0) : m % 8 = 7 := by
  obtain ⟨t,ξ,b,c,he,ha,_,⟨k,hk⟩,_⟩ := (w_support (u := u) (Y := x.1)).mp h
  have ho := odd_square ξ ha
  have hd : (m:ℤ) = 8*(2*(u:ℤ)^2*t^2-8*b*k)-ξ^2 := by
    rw [← hx.1,he,hk,Matrix.det_fin_two]
    simp [primal]
    ring
  omega

end Primal

variable [NeZero (64*u)]

def aSeq (A : Reps (64*u)) (l : APt →+ ℂ) (m : ℕ) := primary u l (A.traceless (u*m))
def bSeq (A : Reps (64*u)) (l : APt →+ ℂ) (m : ℕ) := secondary u l (A.traceless (32*u*m))

theorem primary_conv (ht : TraceBound) (hu : Squarefree u) (A : Reps (64*u))
    (l : APt →+ ℂ) (n : ℕ+) :
    primary u l (A.samples n) = Division.conv (16*u^2) u (aSeq A l) n.val := by
  have hp := Nat.pos_of_ne_zero hu.ne_zero
  rw [show 16*u^2 = (4*u)^2 by ring]
  refine A.convolution ht (by positivity) hp (fun x => firstWeight u x * l (Curve.mapPt x.2))
    ?_ ?_ ?_ n
  · exact fun _ h => first_trace (left_ne_zero_of_mul h)
  · intro k q
    rw [first_shift]
    rfl
  · intro m _ hm
    refine sum_eq_zero fun x hx => ?_
    have h : firstWeight u x = 0 := by
      by_contra hn
      exact hm (first_dvd hu (A.pure_mem hx) hn)
    rw [h,zero_mul]

theorem secondary_conv (ht : TraceBound) (hz : SecondaryZero) (hu : Squarefree u)
    (h8 : u % 8=5 ∨ u % 8=7) (A : Reps (64*u)) (l : APt →+ ℂ) (n : ℕ+) :
    secondary u l (A.samples n) = Division.conv 64 (32*u) (bSeq A l) n.val := by
  have hp := Nat.pos_of_ne_zero hu.ne_zero
  refine A.convolution ht (by decide : 0 < 8) (by positivity : 0 < 32*u)
    (fun q => detTransform (Indefinite.w u) (reduce (64*u) q.1) * l (Curve.mapPt q.2))
    ?_ ?_ ?_ n
  · intro q h
    exact Indefinite.trace_dvd (left_ne_zero_of_mul h)
  · intro k q
    simp only [shift,Nat.cast_ofNat,Indefinite.trace_shift]
  · exact fun m hm hd => hz hu h8 hm (fun e => hd e.1) (A.complete m) l

theorem a_support (h : (u % 8=7 ∧ t=1) ∨ (u % 8=5 ∧ t=3)) (A : Reps (64*u))
    (l : APt →+ ℂ) (m : ℕ) (hn : m % 8 ≠ t) : aSeq A l m = 0 := by
  apply sum_eq_zero
  intro q hq
  have he : firstWeight u q = 0 := by
    by_contra hw
    have hh := first_seven (A.pure_mem hq) hw
    rw [Nat.mul_mod] at hh
    rcases h with ⟨hu,rfl⟩ | ⟨hu,rfl⟩ <;> rw [hu] at hh <;> omega
  exact mul_eq_zero_of_left he _

theorem b_support (hz : SecondaryZero) (hu : Squarefree u) (h8 : u % 8=5 ∨ u % 8=7)
    (A : Reps (64*u)) (l : APt →+ ℂ) (m : ℕ) (hn : m % 4 ≠ 1) : bSeq A l m = 0 := by
  have hp := Nat.pos_of_ne_zero hu.ne_zero
  rcases eq_zero_or_pos m with rfl | hm
  · simp [bSeq,secondary,A.zero]
  refine hz hu h8 (by positivity) ?_ (A.complete _) l
  rintro ⟨_,he⟩
  rw [Nat.mul_div_cancel_left _ (by positivity)] at he
  exact hn he

theorem exists_series (d : Inputs) (h : Realization) (hu : Squarefree u)
    (ht : (u % 8=7 ∧ t=1) ∨ (u % 8=5 ∧ t=3)) (A : Reps (64*u)) (l : APt →+ ℂ) :
    ∃ f, Theta.Series t (aSeq A l) f := by
  have h8 : u % 8=5 ∨ u % 8=7 := by omega
  obtain ⟨g,hg⟩ := h u hu h8 A.samples (A.samples_full d.trace) l
  refine Division.series (Nat.pos_of_ne_zero hu.ne_zero) (by omega) g (aSeq A l) (bSeq A l)
    (a_support ht A l) (b_support d.cancel hu h8 A l) ?_ ?_
  · intro M hM
    have he : (g.val 1).series.coeff (M:ℤ) =
        sample (fixedTable (64*u) A.samples l) (Indefinite.w u) ⟨M,hM⟩ :=
      hg (false,⟨M,hM⟩)
    exact he.trans ((Orbit.sample_eq A.samples l (Indefinite.w u) ⟨M,hM⟩).trans
      (primary_conv d.trace hu A l ⟨M,hM⟩))
  · intro M hM
    have he : (g.val (turnS (64*u))).series.coeff (M:ℤ) =
        sample (fixedTable (64*u) A.samples l) (detTransform (Indefinite.w u)) ⟨M,hM⟩ :=
      hg (true,⟨M,hM⟩)
    exact he.trans ((Orbit.sample_eq A.samples l (detTransform (Indefinite.w u)) ⟨M,hM⟩).trans
      (secondary_conv d.trace d.cancel hu h8 A l ⟨M,hM⟩))

end
end HqqPT.Comparison

namespace HqqPT.Comparison
open Assembly HqqTwin Genus Untwist Theta
noncomputable section

variable {t u v r : ℕ}

theorem reference {a : ℕ → ℂ} {f : UpperHalfPlane → ℂ} (ht : t = 1 ∨ t = 3)
    (h : Theta.Series t a f) (hv : Squarefree v) (hv8 : v % 8 = t) :
    a v = a t * A v := by
  have hr := Positive.form_series (u := 1) (by simp) (by decide) ht
  have htt : t % 8 = t := by omega
  rw [mul_one,htt] at hr
  have he := Theta.Series.proportional ht h hr v
  have hs : Squarefree t := by
    rcases ht with rfl | rfl
    · simp
    · exact (show Nat.Prime 3 by decide).squarefree
  rw [Positive.coeff_ref hs ht htt,Positive.A_small ht,mul_one,
    Positive.coeff_ref hv ht hv8,Int.cast_mul] at he
  have hn : (Positive.scale t:ℂ) ≠ 0 := Int.cast_ne_zero.mpr (Positive.scale_pos t).ne'
  apply mul_left_cancel₀ hn
  rw [he,mul_left_comm]

theorem pair (d : Inputs) (h : Realization) (hu : Squarefree u)
    (ht : (u % 8=7 ∧ t=1) ∨ (u % 8=5 ∧ t=3))
    (hv : Squarefree (u*v)) (hv8 : v % 8=t) (hr : Squarefree (u*r)) (hr8 : r % 8=t)
    (l : APt →+ ℂ) :
    (A r:ℂ) * l (H u v) = (A v:ℂ) * l (H u r) := by
  let _ : NeZero (64*u) := ⟨mul_ne_zero (by decide) hu.ne_zero⟩
  obtain ⟨R⟩ := reps_exist d.fixed d.pure (64*u)
  obtain ⟨f,hf⟩ := exists_series d h hu ht R l
  obtain ⟨c,hc,hp⟩ := Packet.comparison hu (by omega)
  have eq (m : ℕ) (hs : Squarefree (u*m)) (hm : m % 8=t) :
      c * l (H u m) = aSeq R l t * A m := by
    have h7 : (u*m) % 8 = 7 := by
      rw [Nat.mul_mod,hm]
      rcases ht with ⟨hu',rfl⟩ | ⟨hu',rfl⟩ <;> rw [hu']
    rw [← hp m hs h7 _ (R.complete _) l]
    exact reference (by omega) hf (hs.squarefree_of_dvd (dvd_mul_left _ _)) hm
  apply mul_left_cancel₀ hc
  rw [mul_left_comm c _ (l (H u v)),mul_left_comm c _ (l (H u r)),
    eq v hv hv8,eq r hr hr8]
  ring

theorem same_of_complex {P Q : APt} (h : ∀ l : APt →+ ℂ, l P = l Q) : Same P Q := by
  apply Same.of_tests
  intro f
  let e := algebraMap ℚ ℂ
  exact (algebraMap ℚ ℂ).injective (h (e.toAddMonoidHom.comp f))

theorem compare_of_inputs (d : Inputs) (h : Realization) : Assembly.Compare := by
  constructor
  · intro u v hs hu8 hv8
    have hu : Squarefree u := hs.squarefree_of_dvd (dvd_mul_right _ _)
    left
    apply same_of_complex
    intro l
    have he := pair (t := 1) d h hu (.inl ⟨hu8,rfl⟩) hs hv8
      (r := 1) (by simpa using hu) (by decide) l
    rw [Positive.A_small (n := 1) (.inl rfl),Int.cast_one,one_mul] at he
    rw [map_zsmul,zsmul_eq_mul]
    exact he
  · intro u v r hs hu8 hv8 hr _
    have hu : Squarefree u := hs.squarefree_of_dvd (dvd_mul_right _ _)
    have hc : Nat.Coprime u r := by
      apply Nat.Coprime.symm
      exact hr.prime.coprime_iff_not_dvd.mpr fun hd =>
        hr.not_mem (Nat.mem_primeFactors.mpr ⟨hr.prime,hd,hu.ne_zero⟩)
    have hs' : Squarefree (u*r) := (Nat.squarefree_mul hc).mpr ⟨hu,hr.prime.squarefree⟩
    left
    apply same_of_complex
    intro l
    rw [map_zsmul,map_zsmul,zsmul_eq_mul,zsmul_eq_mul]
    exact pair (t := 3) d h hu (.inr ⟨hu8,rfl⟩) hs hv8 hs' hr.mod8 l

end
end HqqPT.Comparison

end

-- Twists.Cancel.Reduction
section

/-!
The three disjoint regions of the dual lattice. At a bad index the last
region consists of odd x and y with x+y = 2 mod 4. The region itself is
defined using only entries modulo 64, so is constant at full level.
See RankTheory/Analytic.md (indefinite input).
-/

namespace HqqPT.Cancel
open HqqPT.Orbit HqqPT.Indefinite UpperHalfPlane Modular.HqqCM HqqTwin
open Matrix
noncomputable section

inductive Piece
  | upper
  | lower
  | both
  deriving DecidableEq

instance : Fintype Piece where
  elems := {.upper,.lower,.both}
  complete := by intro i; cases i <;> simp

def piece (A : MatInt) : Piece :=
  if 64 ∣ A 1 0 then .upper else if 2 ∣ A 0 1 then .lower else .both

abbrev Vec := ℤ × ℤ × ℤ

def mat (v : Vec) : MatInt := dual 0 v.1 v.2.1 v.2.2

def Fits (i : Piece) (v : Vec) : Prop :=
  let x := v.2.1
  let y := v.2.2
  match i with
  | .upper => Even y
  | .lower => Even x ∧ Odd y
  | .both => Odd x ∧ Odd y ∧ (x+y) % 4 = 2

def step (i : Piece) (v : Vec) : Vec :=
  let (z,x,y) := v
  match i with
  | .upper => (z+2*y,x-8*z-8*y,y)
  | .lower => (z-2*x,x,y+8*z-8*x)
  | .both => (5*z-3*x+y,9*x-12*z-2*y,y+4*z-2*x)

def back (i : Piece) (v : Vec) : Vec :=
  let (z,x,y) := v
  match i with
  | .upper => (z-2*y,x+8*z-8*y,y)
  | .lower => (z+2*x,x,y-8*z-8*x)
  | .both => (5*z+x-3*y,x+4*z-2*y,9*y-12*z-2*x)

def rep : Piece → MatInt
  | .upper => !![2,1;0,2]
  | .lower => !![1,0;16,1]
  | .both => !![12,1;32,4]

theorem rep_pos (i : Piece) : 0 < (rep i).det := by
  cases i <;> norm_num [rep,det_fin_two]

theorem step_back (i : Piece) (v : Vec) : step i (back i v) = v := by
  obtain ⟨z,x,y⟩ := v
  cases i <;> ext <;> simp [step,back] <;> ring

theorem conjugate (i : Piece) (v : Vec) :
    mat (step i v) * rep i = rep i * mat v := by
  obtain ⟨z,x,y⟩ := v
  cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [mat,dual,rep,step,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

variable {i : Piece} {v : Vec}

theorem Fits.piece_eq (h : Fits i v) : piece (mat v) = i := by
  obtain ⟨z,x,y⟩ := v
  change (if (64:ℤ) ∣ 32*y then Piece.upper else if (2:ℤ) ∣ x then .lower else .both) = i
  cases i with
  | upper =>
    change Even y at h
    rw [Int.even_iff] at h
    exact ite_eq_left (by omega)
  | lower =>
    change Even x ∧ Odd y at h
    rw [Int.even_iff,Int.odd_iff] at h
    rw [ite_eq_right (by omega : ¬(64:ℤ) ∣ 32*y),ite_eq_left (by omega : (2:ℤ) ∣ x)]
  | both =>
    change Odd x ∧ Odd y ∧ (x+y) % 4=2 at h
    rw [Int.odd_iff,Int.odd_iff] at h
    rw [ite_eq_right (by omega : ¬(64:ℤ) ∣ 32*y),ite_eq_right (by omega : ¬(2:ℤ) ∣ x)]

theorem Fits.forward (h : Fits i v) : Fits i (step i v) := by
  obtain ⟨z,x,y⟩ := v
  cases i <;> simp only [Fits,step,Int.odd_iff,Int.even_iff] at h ⊢ <;> omega

theorem Fits.reverse (h : Fits i v) : Fits i (back i v) := by
  obtain ⟨z,x,y⟩ := v
  cases i <;> simp only [Fits,back,Int.odd_iff,Int.even_iff] at h ⊢ <;> omega

private theorem residue {u m : ℕ} (h8 : u % 8=5 ∨ u % 8=7)
    {z x y : ℤ} (hdet : (dual 0 z x y).det = (m:ℤ))
    (hz : if u % 8 = 7 then Odd z else Even z) (hd : (u:ℤ) ∣ 2*z^2+x*y)
    (hx : Odd x) (hy : Odd y) (hsum : (x+y) % 4 ≠ 2) :
    32*u ∣ m ∧ m/(32*u) % 4 = 1 := by
  have he : (m:ℤ) = -32 * (2*z^2+x*y) := by
    rw [← hdet]
    simp [dual,Matrix.det_fin_two]
    ring
  have hd' : 32*u ∣ m := by
    obtain ⟨a,ha⟩ := hd
    apply Int.natCast_dvd_natCast.mp
    refine ⟨-a,?_⟩
    rw [he,ha]
    push_cast
    ring
  refine ⟨hd',?_⟩
  let n := m / (32*u)
  have hm : (32:ℤ)*u*n = m := by
    exact_mod_cast (Nat.mul_div_cancel' hd' : 32*u*n=m)
  have hu : (u:ℤ)*n = -(2*z^2+x*y) := by linarith
  have hxy : (x*y) % 4 = 3 := by
    rw [Int.mul_emod]
    rw [Int.odd_iff] at hx hy
    have h1 : x % 4=1 ∧ y % 4=3 ∨ x % 4=3 ∧ y % 4=1 := by omega
    rcases h1 with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b] <;> decide
  have h0 : (2*z^2) % 4 = if u % 8=7 then 2 else 0 := by
    split at hz
    · rename_i h
      obtain ⟨a,rfl⟩ := hz
      rw [ite_eq_left h,show 2*(2*a+1)^2=2+4*(2*a^2+2*a) by ring]
      omega
    · rename_i h
      obtain ⟨a,rfl⟩ := hz
      rw [ite_eq_right h,show 2*(a+a)^2=4*(2*a^2) by ring]
      omega
  have hmod := congrArg (fun t : ℤ => t % 4) hu
  change ((u:ℤ)*n) % 4 = (-(2*z^2+x*y)) % 4 at hmod
  rw [Int.mul_emod] at hmod
  change n % 4=1
  rcases h8 with h|h
  · rw [show (u:ℤ) % 4=1 by omega] at hmod
    rw [ite_eq_right (by omega : u % 8 ≠ 7)] at h0
    omega
  · rw [show (u:ℤ) % 4=3 by omega] at hmod
    rw [ite_eq_left h] at h0
    omega

variable {u m : ℕ} [NeZero (64*u)]

def weight (u : ℕ) [NeZero (64*u)] (A : MatInt) : ℂ :=
  Theta.detTransform (w u) (reduce (64*u) A)

theorem locate (hs : Squarefree u) (h8 : u % 8=5 ∨ u % 8=7)
    (hbad : ¬(32*u ∣ m ∧ m/(32*u) % 4=1))
    {q : Node} (hq : Pure m q) (hw : weight u q.1 ≠ 0) (hi : piece q.1 = i) :
    ∃ v, q.1 = mat v ∧ Fits i v := by
  obtain ⟨t,z,x,y,he,hz,hd⟩ := dual_support hs h8 hw
  have ht := hq.2.2
  rw [he,Matrix.trace_fin_two] at ht
  change 8*(t+z)+8*(t-z) = 0 at ht
  have : t=0 := by omega
  subst t
  refine ⟨(z,x,y),he,?_⟩
  rw [← hi,he]
  have hdet : (dual 0 z x y).det = (m:ℤ) := (congrArg Matrix.det he).symm.trans hq.1
  have hyx : Odd x → Odd y → (x+y) % 4=2 :=
    fun hx hy => Classical.byContradiction fun hn => hbad (residue h8 hdet hz hd hx hy hn)
  simp [piece,dual]
  split_ifs
  · simp only [Fits,Int.even_iff]; omega
  · simp only [Fits,Int.odd_iff,Int.even_iff]; omega
  · have hx : Odd x := Int.odd_iff.mpr (by omega)
    have hy : Odd y := Int.odd_iff.mpr (by omega)
    exact ⟨hx,hy,hyx hx hy⟩

theorem change_weight (hs : Squarefree u) (h8 : u % 8=5 ∨ u % 8=7)
    (h : Fits i v) : weight u (mat (step i v)) =
      if i = .both then -weight u (mat v) else weight u (mat v) := by
  obtain ⟨z,x,y⟩ := v
  cases i with
  | upper => exact D_U2 hs h8 0 z x y h
  | lower =>
    change Even x ∧ Odd y at h
    exact D_V2 hs h8 0 z x y h.1
  | both =>
    change Odd x ∧ Odd y ∧ (x+y) % 4 = 2 at h
    exact D_UV hs h8 0 z x y h.1 h.2.1 h.2.2

def actPoint (i : Piece) (z : ℍ) : ℍ :=
  match i with
  | .upper => Curve.U (Curve.U z)
  | .lower => Curve.V (Curve.V z)
  | .both => Curve.U (Curve.V z)

theorem act_isogeny (i : Piece) (z : ℍ) : IsIsogeny (rep i) z (actPoint i z) := by
  have hU (w : ℍ) : IsIsogeny !![4,1;0,4] w (Curve.U w) := by
    rw [isIsogeny_iff_div_eq,Curve.coe_U]
    norm_num [rowValue]
    ring
  have hV (w : ℍ) : IsIsogeny !![1,0;8,1] w (Curve.V w) := by
    rw [isIsogeny_iff_div_eq,Curve.coe_V]
    norm_num [rowValue]
  cases i with
  | upper =>
    have h := (hU (Curve.U z)).mul (hU z)
    have e : (!![4,1;0,4] : MatInt) * !![4,1;0,4] = (8:ℤ) • rep .upper := by
      ext a b; fin_cases a <;> fin_cases b <;> norm_num [rep,Matrix.mul_apply,Fin.sum_univ_two]
    rw [e,isIsogeny_smul_iff (by decide : (8:ℤ) ≠ 0)] at h
    exact h
  | lower =>
    have h := (hV (Curve.V z)).mul (hV z)
    have e : (!![1,0;8,1] : MatInt) * !![1,0;8,1] = rep .lower := by
      ext a b; fin_cases a <;> fin_cases b <;> norm_num [rep,Matrix.mul_apply,Fin.sum_univ_two]
    rw [e] at h
    exact h
  | both =>
    have h := (hU (Curve.V z)).mul (hV z)
    have e : (!![4,1;0,4] : MatInt) * !![1,0;8,1] = rep .both := by
      ext a b; fin_cases a <;> fin_cases b <;> norm_num [rep,Matrix.mul_apply,Fin.sum_univ_two]
    rw [e] at h
    exact h

theorem point_change (i : Piece) (l : APt →+ ℂ) (z : ℍ) :
    l (Curve.mapPt (actPoint i z)) =
      if i = .both then l (Curve.mapPt z) else -l (Curve.mapPt z) := by
  apply mul_left_cancel₀ (by norm_num : (4:ℂ) ≠ 0)
  cases i with
  | upper =>
    have h := congrArg l (Curve.mapPt_UU z)
    simpa [actPoint,map_nsmul,nsmul_eq_mul] using h
  | lower =>
    have h := congrArg l (Curve.mapPt_VV z)
    simpa [actPoint,map_nsmul,nsmul_eq_mul] using h
  | both =>
    have h := congrArg l (Curve.mapPt_UV z)
    simpa [actPoint,map_nsmul,nsmul_eq_mul] using h

def term (u : ℕ) [NeZero (64*u)] (l : APt →+ ℂ) (q : Node) :=
  weight u q.1 * l (Curve.mapPt q.2)

theorem term_change (hs : Squarefree u) (h8 : u % 8=5 ∨ u % 8=7)
    (l : APt →+ ℂ) (h : Fits i v) (z : ℍ) :
    term u l (mat v,z) = -term u l (mat (step i v),actPoint i z) := by
  simp only [term,change_weight hs h8 h,point_change]
  split <;> simp

end
end HqqPT.Cancel

/-! Filter a complete set by each disjoint region of the nonzero support.
A conjugation transports this region to itself and reverses the sign of
its summand. Reindexing the complete set therefore gives a zero sum. -/

namespace HqqPT.Cancel
open Orbit Orbits HqqTwin UpperHalfPlane Modular.HqqCM Finset
open scoped Classical
noncomputable section

variable {u m : ℕ} [NeZero (64*u)] {i : Piece} {q r : Node}

def selected (u : ℕ) [NeZero (64*u)] (i : Piece) (q : Node) : Prop :=
  weight u q.1 ≠ 0 ∧ piece q.1 = i

def region (u m : ℕ) [NeZero (64*u)] (i : Piece) (q : Node) : Prop :=
  Pure m q ∧ selected u i q

omit [NeZero (64*u)] in
private theorem similar_piece (h : Similar (64*u) q r) : piece q.1 = piece r.1 := by
  have e := similar_reduce h
  have hd (a b : Fin 2) : q.1 a b ≡ r.1 a b [ZMOD (64*u:ℕ)] :=
    (ZMod.intCast_eq_intCast_iff _ _ _).mp (congrArg (fun A : MatMod (64*u) => A a b) e)
  have h64 : (64:ℤ) ∣ ((64*u:ℕ):ℤ) := by simp
  have h2 : (2:ℤ) ∣ ((64*u:ℕ):ℤ) := dvd_trans (by decide : (2:ℤ) ∣ 64) h64
  simp only [piece,((hd 1 0).of_dvd h64).dvd_iff,((hd 0 1).of_dvd h2).dvd_iff]

private theorem similar_selected (h : Similar (64*u) q r) :
    selected u i q ↔ selected u i r := by
  rw [selected,selected,similar_piece h,weight,weight,similar_reduce h]

private theorem descends_term (l : APt →+ ℂ) (i : Piece) :
    Descends (64*u) (region u m i) (term u l) := by
  rintro a b ⟨ha,he⟩ hab
  refine ⟨⟨similar_pure hab ha,(similar_selected hab).mp he⟩,?_⟩
  have hr := similar_reduce hab
  obtain ⟨γ,hγ,hz,_⟩ := hab
  have h32 : 32 ∣ 64*u := dvd_mul_of_dvd_left (by decide : 32 ∣ 64) u
  have ep : Curve.mapPt b.2 = Curve.mapPt a.2 := by
    rw [← hz]
    apply Curve.mapPt_invariant
    have h0 : ((γ 1 0 : ℤ) : ZMod (64*u)) = 0 := by
      change CM.red (64*u) γ 1 0 = 0
      rw [hγ]
      simp
    exact dvd_trans (by exact_mod_cast h32 : (32:ℤ) ∣ ((64*u:ℕ):ℤ))
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0)
  rw [term,term,ep,weight,weight,hr]

private theorem region_complete {S : Finset Node} (hS : Complete (64*u) (Pure m) S) (i : Piece) :
    Complete (64*u) (region u m i) (S.filter (selected u i)) := by
  constructor
  · intro x hx
    obtain ⟨hs,he⟩ := mem_filter.mp hx
    exact ⟨hS.1 x hs,he⟩
  · rintro x ⟨hx,he⟩
    obtain ⟨y,⟨hy,hxy⟩,hu⟩ := hS.2 x hx
    refine ⟨y,⟨mem_filter.mpr ⟨hy,(similar_selected hxy).mp he⟩,hxy⟩,?_⟩
    exact fun z hz => hu z ⟨(mem_filter.mp hz.1).1,hz.2⟩

variable (hs : Squarefree u) (h8 : u % 8=5 ∨ u % 8=7)
  (hbad : ¬(32*u ∣ m ∧ m/(32*u) % 4=1))
include hs h8 hbad

private theorem forward (l : APt →+ ℂ) (h : region u m i q) :
    ∃ r, region u m i r ∧ Via (rep i) q r ∧ term u l q = -term u l r := by
  obtain ⟨v,hv,hf⟩ := locate hs h8 hbad h.1 h.2.1 h.2.2
  let r : Node := (mat (step i v),actPoint i q.2)
  have hab : Via (rep i) q r := ⟨act_isogeny i q.2,by
    change mat (step i v) * rep i = rep i * q.1
    rw [hv,conjugate]⟩
  have hw : weight u (mat v) ≠ 0 := hv ▸ h.2.1
  have hw' : weight u (mat (step i v)) ≠ 0 := by
    rw [change_weight hs h8 hf]
    split <;> simp [hw]
  refine ⟨r,⟨via_pure hab h.1,hw',hf.forward.piece_eq⟩,hab,?_⟩
  have ht := term_change hs h8 l hf q.2
  rw [← hv] at ht
  exact ht

private theorem backward (h : region u m i r) :
    ∃ q, region u m i q ∧ Via (rep i) q r := by
  obtain ⟨v,hv,hf⟩ := locate hs h8 hbad h.1 h.2.1 h.2.2
  have hdet : 0 < (rep i).adjugate.det := by
    simpa [Matrix.det_adjugate] using rep_pos i
  obtain ⟨z,hz⟩ := isogeny_exists hdet r.2
  have hA : IsIsogeny (rep i) z r.2 := by
    simpa [Matrix.adjugate_adjugate'] using hz.adjugate
  let q : Node := (mat (back i v),z)
  have hab : Via (rep i) q r := ⟨hA,by
    change r.1 * rep i = rep i * mat (back i v)
    rw [hv,← conjugate,step_back]⟩
  have hw : weight u (mat (back i v)) ≠ 0 := by
    intro he
    have eq := change_weight hs h8 hf.reverse
    rw [step_back,← hv,he] at eq
    exact h.2.1 (by simpa using eq)
  exact ⟨q,⟨(via_pure_iff hab).mpr h.1,hw,hf.reverse.piece_eq⟩,hab⟩

theorem piece_zero (re : Reindex) {S : Finset Node} (hS : Complete (64*u) (Pure m) S)
    (l : APt →+ ℂ) (i : Piece) :
    (∑ q ∈ S.filter (selected u i), term u l q) = 0 := by
  have hd : Descends (64*u) (region u m i) (term u l) := descends_term l i
  have he : Descends (64*u) (region u m i) (fun r => -term u l r) := by
    intro a b h h'
    obtain ⟨hb,eq⟩ := hd a b h h'
    exact ⟨hb,congrArg Neg.neg eq⟩
  have hN : 32 ≤ 64*u := by have := NeZero.ne (64*u); omega
  have h := re hN (region_complete hS i) (region_complete hS i) hd he (rep i) (rep_pos i)
    (fun _ => forward hs h8 hbad l) (fun _ => backward hs h8 hbad)
  rw [sum_neg_distrib] at h
  exact CharZero.neg_eq_self_iff.mp h.symm

theorem secondary_of_reindex (re : Reindex) {S : Finset Node}
    (hS : Complete (64*u) (Pure m) S) (l : APt →+ ℂ) : Orbit.secondary u l S = 0 := by
  let T := S.filter fun q => weight u q.1 ≠ 0
  have hT : ∀ q ∈ T, piece q.1 ∈ (univ : Finset Piece) := fun _ _ => mem_univ _
  have he : Orbit.secondary u l S = ∑ q ∈ T, term u l q := by
    change (∑ q ∈ S, term u l q) = _
    refine (sum_subset (filter_subset _ _) fun q hq hn => ?_).symm
    have hz : weight u q.1 = 0 := by
      by_contra h
      exact hn (mem_filter.mpr ⟨hq,h⟩)
    rw [term,hz,zero_mul]
  rw [he,← sum_fiberwise_of_maps_to (g := fun q : Node => piece q.1) hT (term u l)]
  apply sum_eq_zero
  intro i _
  have ht : (T.filter fun q => piece q.1 = i) = S.filter (selected u i) := by
    ext q
    simp only [T,selected,mem_filter,and_assoc]
  rw [ht,piece_zero hs h8 hbad re hS l i]

end
end HqqPT.Cancel

end

-- Twists.Cancel.Main
section

/-! The finite dual sum at every index outside the required progression. -/

namespace HqqPT.Cancel
open HqqPT.Orbit

theorem secondary_zero {u m : ℕ} [NeZero (64*u)] (hs : Squarefree u)
    (h8 : u % 8=5 ∨ u % 8=7) (_hm : 0 < m)
    (hbad : ¬(32*u ∣ m ∧ m/(32*u) % 4=1))
    {S : Finset Node} (hS : Complete (64*u) (Pure m) S) (l : HqqTwin.APt →+ ℂ) :
    Orbit.secondary u l S = 0 :=
  secondary_of_reindex hs h8 hbad Orbits.reindex hS l

end HqqPT.Cancel

end

-- Twists.Comparison.Main
section

/-! Full comparison with the single fixed-table realization input. -/

namespace HqqPT.Comparison

theorem compare (h : Realization) : Assembly.Compare :=
  compare_of_inputs
    ⟨@Orbits.fixed_complete,@Orbits.pure_complete,@Orbits.trace_lt,
      @Cancel.secondary_zero⟩ h

end HqqPT.Comparison

end
