import Conjectures.Goldbach.AgocHighdegZfourthTwoAllspaceEvenConstConjecture.TwoPlaces
import Conjectures.Goldbach.AgocHighdegZfourthTwoAllspaceEvenConstConjecture.GridFour

-- SPDX-License-Identifier: Apache-2.0
/- Adapted for a quartic field of signature (2,1) from WordLengths in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/

section
namespace Qrt2.Word
open Finset
open scoped Classical

variable {U : Type*} [Fintype U] {v : U → Triple} {t D : ℝ} {q m s n : ℕ}

structure Window (t : ℝ) (q : ℕ) (v : U → Triple) : Prop where
  root : t^4 = 2
  inj : Function.Injective v
  unit : ∀ x, (normForm (v x)).natAbs = 1
  size : ∀ i x, 2 * |logAt t i (v x)| ≤ q

noncomputable def bin (t : ℝ) (v : U → Triple) (i : Fin 2) (x : U) :=
  ⌊logAt t i (v x)⌋

def around (s : ℕ) (b : ℤ) := Icc (b-(s:ℤ)) (b+(s:ℤ))

theorem around_card (s : ℕ) (b : ℤ) : (around s b).card = 2*s+1 := by
  unfold around
  rw [Int.card_Icc]
  omega

def width (s : ℕ) := 11979 * (2*s+1)

theorem width_pos (s : ℕ) : 0 < width s := by unfold width; positivity

theorem width_large (s : ℕ) : 11979 ≤ width s := by unfold width; omega

private theorem bin_bound {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hd : 0 < D) (hs : Real.log D ≤ (s:ℝ)) (he : |a| ≤ D*|b|) :
    ⌊Real.log |a|⌋ ≤ ⌊Real.log |b|⌋+(s:ℤ) := by
  have hl := Real.log_le_log (abs_pos.mpr ha) he
  rw [Real.log_mul hd.ne' (abs_ne_zero.mpr hb)] at hl
  rw [← Int.lt_add_one_iff,Int.floor_lt]
  push_cast
  linarith [Int.lt_floor_add_one (Real.log |b|)]

namespace Window
variable (H : Window t q v)

private lemma same_bin {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (he : ⌊Real.log |a|⌋ = ⌊Real.log |b|⌋) : |a| ≤ 3 * |b| := by
  have hl : Real.log |a| ≤ 1 + Real.log |b| :=
    by linarith [Int.lt_floor_add_one (Real.log |a|), Int.floor_le (Real.log |b|),
      congrArg (fun z : ℤ => (z:ℝ)) he]
  have hu := Real.exp_le_exp.mpr hl
  rw [Real.exp_log (abs_pos.mpr ha),Real.exp_add,Real.exp_log (abs_pos.mpr hb)] at hu
  exact hu.trans (mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le (abs_nonneg _))

/- Reduction modulo six injects every simultaneous logarithmic bin.
The normalized difference has norm at most 256, while a nonzero
difference divisible by six has norm at least 1296. -/
include H in
theorem joint (i j : Fin 2) (hne : i ≠ j) (a b : ℤ) :
    (univ.filter fun x => bin t v i x = a ∧ bin t v j x = b).card ≤ 1331 := by
  have hcard : (univ : Finset (Edge.Grid 6)).card ≤ 1331 := by
    rw [card_univ,GridResidue.grid_card]
    decide
  refine le_trans (card_le_card_of_injOn (fun x => Edge.reduce 6 (v x))
    (fun _ _ => mem_univ _) ?_) hcard
  intro x hx y hy he
  have hs (k : Fin 2) : bin t v k x = bin t v k y := by
    rcases (show k = i ∨ k = j by omega) with rfl|rfl
    · exact (mem_filter.mp hx).2.1.trans (mem_filter.mp hy).2.1.symm
    · exact (mem_filter.mp hx).2.2.trans (mem_filter.mp hy).2.2.symm
  have hxy (k) : |realPlaces t k (v x)| ≤ 3 * |realPlaces t k (v y)| :=
    same_bin (place_ne H.root (H.unit x) k) (place_ne H.root (H.unit y) k) (hs k)
  have hyx (k) : |realPlaces t k (v y)| ≤ 3 * |realPlaces t k (v x)| :=
    same_bin (place_ne H.root (H.unit y) k) (place_ne H.root (H.unit x) k) (hs k).symm
  have hu := diff_bound H.root (H.unit x) (H.unit y)
    (by norm_num : (0:ℝ) ≤ 4) (by norm_num : (0:ℝ) ≤ 3)
    (fun k => (abs_sub _ _).trans (by linarith only [hxy k])) hyx
  by_contra h
  have hr : GridResidue.res 6 (v x) = GridResidue.res 6 (v y) :=
    (GridResidue.res_eq ..).mpr ((GridResidue.reduce_eq ..).mp he)
  have hh : Field.ofTriple (v x - v y) ∈ Supply.scalar 6 := by
    rw [map_sub]
    exact Ideal.Quotient.eq.mp hr
  have hd : 6^4 ∣ (normForm (v x - v y)).natAbs := by
    rw [← Orders.scalar_absNorm,← Field.norm_eq,← Ideal.absNorm_span_singleton]
    exact Ideal.absNorm_dvd_absNorm_of_le (by rw [Ideal.span_singleton_le_iff_mem]; exact hh)
  have hl : (6:ℝ)^4 ≤ ((normForm (v x - v y)).natAbs:ℝ) := by
    exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.mpr (norm_ne (sub_ne_zero.mpr (H.inj.ne h)))) hd
  linarith only [hl,hu]

include H in
theorem at_most (i j : Fin 2) (hne : i ≠ j) (T : Finset U) (A B : Finset ℤ)
    (hA : ∀ x ∈ T, bin t v i x ∈ A) (hB : ∀ x ∈ T, bin t v j x ∈ B) :
    T.card ≤ 1331 * (A.card * B.card) := by
  rw [← card_product]
  apply card_le_mul_card_image_of_maps_to (f:=fun x => (bin t v i x,bin t v j x))
    (fun x hx => mem_product.mpr ⟨hA _ hx,hB _ hx⟩)
  rintro ⟨a,b⟩ _
  apply le_trans _ (H.joint i j hne a b)
  apply card_le_card
  exact fun _ hx => mem_filter.mpr ⟨mem_univ _,Prod.mk.inj (mem_filter.mp hx).2⟩

omit [Fintype U] in
include H in
theorem fits (i : Fin 2) (hd : 0 < D) (hs : Real.log D ≤ (s:ℝ)) (x y : U)
    (he : CubicCount.Near D (realPlaces t i (v x)) (realPlaces t i (v y))) :
    bin t v i x ∈ around s (bin t v i y) := by
  have h₁ := place_ne H.root (H.unit x) i
  have h₂ := place_ne H.root (H.unit y) i
  exact mem_Icc.mpr ⟨sub_le_iff_le_add.mpr (bin_bound h₂ h₁ hd hs he.2),
    bin_bound h₁ h₂ hd hs he.1⟩

omit [Fintype U] in
include H in
theorem mem (i : Fin 2) (x : U) : bin t v i x ∈ around q 0 := by
  have hh := H.size i x
  unfold bin around
  rw [mem_Icc, Int.le_floor,← Int.lt_add_one_iff,Int.floor_lt]
  push_cast
  constructor <;> linarith [le_abs_self (logAt t i (v x)),neg_le_abs (logAt t i (v x)),
    (show 0 ≤ (q:ℝ) by positivity)]

include H in
theorem bins (hq : 1 ≤ q) (i : Fin 2) :
    (univ.image (bin t v i)).card ≤ width s * q := by
  have h : univ.image (bin t v i) ⊆ around q 0 := by
    intro a ha
    obtain ⟨x,_,rfl⟩ := mem_image.mp ha
    exact H.mem i x
  apply (card_le_card h).trans
  rw [around_card]
  exact le_trans (by omega : 2*q+1 ≤ 11979*q) (Nat.mul_le_mul_right _ (width_large s))

include H in
theorem total : Fintype.card U ≤ 1331 * ((2*q+1)*(2*q+1)) := by
  rw [← card_univ]
  have hh := H.at_most 0 1 (by decide) univ (around q 0) (around q 0)
    (fun x _ => H.mem 0 x) (fun x _ => H.mem 1 x)
  rwa [around_card] at hh

include H in
theorem total_bound (hq : 1 ≤ q) : Fintype.card U ≤ width s * q^2 := by
  apply H.total.trans
  calc
    _ ≤ 1331 * ((3*q)*(3*q)) := by gcongr <;> omega
    _ = 11979 * q^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (width_large s)

include H in
theorem strip (hq : 1 ≤ q) (i : Fin 2) (hd : 0 < D) (hs : Real.log D ≤ (s:ℝ)) (y : U) :
    (univ.filter fun x => CubicCount.Near D (realPlaces t i (v x))
       (realPlaces t i (v y))).card ≤ width s * q := by
  obtain ⟨j,hij⟩ := (show ∀ i : Fin 2, ∃ j, i ≠ j by decide) i
  apply (H.at_most i j hij _ (around s (bin t v i y)) (around q 0)
    (fun x hx => H.fits i hd hs _ _ (mem_filter.mp hx).2) (fun x _ => H.mem j x)).trans
  rw [around_card,around_card]
  apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega : 2*q+1 ≤ 3*q))).trans
  unfold width
  nlinarith

noncomputable def axis (H : Window t q v) (hq : 1 ≤ q)
    (hd : 0 < D) (hs : Real.log D ≤ (s:ℝ)) (i : Fin 2) :
    CubicCount.Axis (fun x => realPlaces t i (v x)) D q (width s) where
  bin := bin t v i
  around := around s
  bins := H.bins hq i
  band := by intro b; rw [around_card]; unfold width; omega
  fits := H.fits i hd hs
  strip := H.strip hq i hd hs
  total := H.total_bound hq

omit [Fintype U] in
include H in
theorem span (i : Fin 2) (x y : U) :
    |logAt t i (v x) - logAt t i (v y)| ≤ q := by
  apply (abs_sub _ _).trans
  linarith [H.size i x,H.size i y]

omit [Fintype U] in
include H in
theorem relative (hq : scaleGood t q) (i : Fin 2) :
    CubicCount.Separated (fun x => realPlaces t i (v x)) (ratio q) :=
  ⟨(place_inj H.root i).comp H.inj, fun x y h => place_relative H.root hq
    (H.unit x) (H.unit y) i (H.span _ _ _) (H.inj.ne h)⟩

omit [Fintype U] in
include H in
theorem true_opp {x y : U} (he : realPlaces t 0 (v x) + realPlaces t 0 (v y) = 0) :
    v x + v y = 0 := by
  apply place_inj H.root 0
  rw [map_zero,map_add]
  exact he

omit [Fintype U] in
include H in
theorem same_opp {x y : U} (he : realPlaces t 0 (v x) + realPlaces t 0 (v y) = 0)
    (i : Fin 2) : realPlaces t i (v x) + realPlaces t i (v y) = 0 := by
  rw [← map_add,H.true_opp he,map_zero]

omit [Fintype U] in
include H in
theorem relative_add (hq : scaleGood t q) (i : Fin 2) (x y : U)
    (hne : realPlaces t 0 (v x) + realPlaces t 0 (v y) ≠ 0) :
    |realPlaces t i (v x)| ≤ ratio q *
      |realPlaces t i (v x) + realPlaces t i (v y)| := by
  apply place_relative_add H.root hq (H.unit x) (H.unit y) i (H.span _ _ _)
  rintro he
  rw [he,map_neg,neg_add_cancel] at hne
  exact hne rfl

end Window

noncomputable def gapSize (n q : ℕ) := (4*(n:ℝ)+8) * ratio q

theorem gapScale (n q : ℕ) : CubicCount.Scale n (ratio q) (gapSize n q) :=
  ⟨by unfold ratio; linarith [(show 0 ≤ (q:ℝ) by positivity)],le_rfl⟩

structure Budget (n q s N : ℕ) : Prop where
  log_gap : Real.log (gapSize n q) ≤ (s:ℝ)
  space : (width s)^30 * q^9 * (2*(n+1))^20 * (n+2)^5 ≤ N^5

noncomputable def Window.alphabet (H : Window t q v) (hq : scaleGood t q)
    (h : Budget n q s (Fintype.card U)) : CubicCount.Alphabet U n where
  f := fun x => realPlaces t 0 (v x)
  g := fun x => realPlaces t 1 (v x)
  R := ratio q
  D := gapSize n q
  L := q
  W := width s
  first := H.axis hq.1 (gapScale n q).pos h.log_gap 0
  second := H.axis hq.1 (gapScale n q).pos h.log_gap 1
  joint := fun a b => (H.joint 0 1 (by decide) a b).trans
    ((by decide : 1331 ≤ 11979).trans (width_large s))
  scale := gapScale n q
  sep₁ := H.relative hq 0
  sep₂ := H.relative hq 1
  hL := hq.1
  hW := width_pos s
  opp := fun _ _ he => H.same_opp he 1
  rel₁ := H.relative_add hq 0
  rel₂ := H.relative_add hq 1
  room := h.space

theorem Window.vanishes (H : Window t q v) (hq : scaleGood t q)
    (h : Budget n q s (Fintype.card U)) {w : ℕ → U}
    (hz : ∑ i ∈ range n, v (w i) = 0) : (H.alphabet hq h).Vanishes w := by
  change (∑ i ∈ range n, realPlaces t 0 (v (w i))) = 0 ∧
      (∑ i ∈ range n, realPlaces t 1 (v (w i))) = 0
  rw [← map_sum,hz,map_zero,← map_sum,hz,map_zero]
  exact ⟨rfl,rfl⟩

end Qrt2.Word

/-!
The local frequency multiplicity is bounded by growing a fiber through
short powers of a unit. Distinct local residues of those powers guarantee
disjoint translates. The same argument works for arbitrary shaped windows.
-/

namespace Qrt2.Word
open Finset
open scoped Classical

variable {U K : Type*} [Fintype U] [Field K] {v : U → Triple} {t : ℝ}
  {q m s n : ℕ} {u z : Triple}

def power (u : Triple) : ℕ → Triple
  | 0 => one
  | n+1 => prod u (power u n)

theorem power_unit (hu : (normForm u).natAbs = 1) (n : ℕ) :
    (normForm (power u n)).natAbs = 1 := by
  induction n with
  | zero => simp [power]
  | succ n ih => exact unit_mul hu ih

theorem logAt_power (h : t^4 = 2) (hu : (normForm u).natAbs = 1) (i : Fin 2) (n : ℕ) :
    logAt t i (power u n) = n * logAt t i u := by
  induction n with
  | zero => fin_cases i <;> norm_num [power,logAt,realPlaces,ev,one]
  | succ n ih =>
    rw [power, logAt_mul h hu (power_unit hu _), ih]
    push_cast
    ring

structure Residue (K : Type*) [Field K] where
  map : Triple →+ K
  one : map one = 1
  mul : ∀ a b, map (prod a b) = map a * map b

namespace Residue
variable (ρ : Residue K)

theorem unit_ne (hu : (normForm u).natAbs = 1) : ρ.map u ≠ 0 := by
  obtain ⟨v,hv,_⟩ := inverse_exists hu
  intro h
  have he := ρ.mul v u
  rw [hv,ρ.one,h,mul_zero] at he
  exact one_ne_zero he

theorem map_power (u : Triple) (n : ℕ) : ρ.map (power u n) = ρ.map u ^ n := by
  induction n with
  | zero => rw [power,ρ.one,pow_zero]
  | succ n ih => rw [power,ρ.mul,ih,pow_succ']

structure Long (ρ : Residue K) (t : ℝ) (q m : ℕ) (u : Triple) : Prop where
  unit : (normForm u).natAbs = 1
  size : ∀ i, 2 * m * |logAt t i u| ≤ q
  order : m ≤ orderOf (ρ.map u)

variable {ρ}

theorem Long.inj (h : ρ.Long t q m u) :
    Function.Injective (fun i : Fin m => ρ.map (power u i.val)) := by
  intro i j he
  simp only [map_power] at he
  exact Fin.ext (pow_injOn_Iio_orderOf (i.isLt.trans_le h.order) (j.isLt.trans_le h.order) he)

theorem Long.fiber_window (h : ρ.Long t q m u) (H : Window t q v)
    (hz : ρ.map z ≠ 0) (b : K) :
    Window t (2*q) (fun a :
        (univ.filter fun x => ρ.map (prod z (v x)) = b) × Fin m =>
      prod (power u a.2.val) (v a.1.val)) := by
  refine ⟨H.root,?_,fun a => unit_mul (power_unit h.unit _) (H.unit _),?_⟩
  · rintro ⟨x,i⟩ ⟨y,j⟩ he
    change prod (power u i.val) (v x.val) = prod (power u j.val) (v y.val) at he
    have he' : ρ.map (v x.val) = ρ.map (v y.val) := by
      apply mul_left_cancel₀ hz
      rw [← ρ.mul,← ρ.mul,(mem_filter.mp x.property).2,(mem_filter.mp y.property).2]
    have hh := congrArg ρ.map he
    rw [ρ.mul,ρ.mul,he'] at hh
    have hij : i = j := h.inj (mul_right_cancel₀ (ρ.unit_ne (H.unit _)) hh)
    subst j
    obtain ⟨r,hr,_⟩ := inverse_exists (power_unit h.unit i.val)
    have ht := congrArg (prod r) he
    rw [← prod_assoc,← prod_assoc,hr,one_prod,one_prod] at ht
    exact Prod.ext (Subtype.ext (H.inj ht)) rfl
  · rintro i ⟨x,j⟩
    change 2 * |logAt t i (prod (power u j.val) (v x.val))| ≤ (↑(2*q:ℕ):ℝ)
    rw [logAt_mul H.root (power_unit h.unit _) (H.unit _),logAt_power H.root h.unit]
    push_cast
    apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num : (0:ℝ) ≤ 2)).trans
    rw [abs_mul,Nat.abs_cast]
    have hle : 2 * (j.val:ℝ) * |logAt t i u| ≤ q := by
      apply le_trans _ (h.size i)
      gcongr
      exact j.isLt.le
    linarith [H.size i x.val]

theorem Long.fiber (h : ρ.Long t q m u) (H : Window t q v) (hz : ρ.map z ≠ 0)
    (hm : 0 < m) (hq : 1 ≤ q) (b : K) :
    (univ.filter fun x => ρ.map (prod z (v x)) = b).card ≤ 33275*q^2 / m := by
  rw [Nat.le_div_iff_mul_le hm]
  have hc := (h.fiber_window H hz b).total
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin] at hc
  apply hc.trans
  apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega : 2*(2*q)+1 ≤ 5*q)
    (by omega : 2*(2*q)+1 ≤ 5*q))).trans
  exact le_of_eq (by ring)

theorem Long.local_bound (h : ρ.Long t q m u) (H : Window t q v)
    (hz : ρ.map z ≠ 0) (hm : 0 < m) (hq : scaleGood t q)
    (hb : Budget n q s (Fintype.card U)) (hf : (n+2)^6 * (33275*q^2) ≤ Fintype.card U * m) :
    (H.alphabet hq hb).Local (fun x => ρ.map (prod z (v x))) := by
  refine ⟨?_,_,h.fiber H hz hm hq.1,?_⟩
  · intro x y he
    rw [ρ.mul,ρ.mul,← mul_add,← map_add,H.true_opp he,map_zero,mul_zero]
  · apply Nat.le_of_mul_le_mul_right _ hm
    rw [mul_assoc]
    exact (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)).trans hf

end Residue
end Qrt2.Word

/-!
One choice of geometric parameters for all short lengths. The letter tags
are arbitrary finite residue homomorphisms, applied after multiplication
by the prescribed displacement z.
-/

namespace Qrt2.Word
open Finset
open scoped Classical

variable {U ι : Type*} [Fintype U] {v : U → Triple} {t : ℝ}
  {q m s n k N l : ℕ} {u z : Triple}

theorem Budget.mono (h : Budget n q s N) (hl : l ≤ n) : Budget l q s N := by
  refine ⟨(Real.log_le_log (gapScale l q).pos ?_).trans h.log_gap,?_⟩
  · unfold gapSize ratio
    gcongr
  · apply le_trans _ h.space
    gcongr

theorem Budget.of_size {A : ℕ} (hq : 1 ≤ q)
    (hl : Real.log (gapSize n q) ≤ (s:ℝ)) (hN : q^2 ≤ A*N)
    (hr : (width s)^30 * (2*(n+1))^20 * (n+2)^5 * A^5 ≤ q) :
    Budget n q s N := by
  have ha : 0 < A := Nat.pos_of_ne_zero fun h => by
    rw [h,zero_mul] at hN
    exact (show 0 < q^2 from by positivity).not_ge hN
  refine ⟨hl,?_⟩
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < A^5)
  calc
    _ = ((width s)^30 * (2*(n+1))^20 * (n+2)^5 * A^5)*q^9 := by ring
    _ ≤ q*q^9 := Nat.mul_le_mul_right _ hr
    _ = (q^2)^5 := by ring
    _ ≤ (A*N)^5 := Nat.pow_le_pow_left hN _
    _ = _ := by ring

theorem fiber_room {A : ℕ} (hN : q^2 ≤ A*N)
    (hM : 33275 * A * (n+2)^6 ≤ m) : (n+2)^6 * (33275*q^2) ≤ N*m := by
  apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hN)).trans
  apply le_trans _ (Nat.mul_le_mul_left N hM)
  exact le_of_eq (by ring)

variable {α : Type*} [Nonempty U] {X : ℕ → α → U} {T : Finset α}

theorem Window.raw (H : Window t q v) (hq : scaleGood t q)
    (hb : Budget l q s (Fintype.card U)) (hN : n ≤ l)
    (a : ℝ) (hn : n = 2*k)
    (hinj : ∀ x ∈ T, ∀ y ∈ T, (∀ i < n, X i x = X i y) → x = y)
    (hz : ∀ x ∈ T, ∑ i ∈ range n, v (X i x) = 0) :
    a^n * (T.card:ℝ) ≤ (64 * a^2 * Fintype.card U * ((n:ℝ)+1))^k :=
  (H.alphabet hq (hb.mono hN)).normalized_raw_zero a hn hinj
    (fun x hx => H.vanishes hq _ (hz x hx))

variable {K : ι → Type*} [∀ i, Field (K i)] {ρ : ∀ i, Residue (K i)}

def tags (ρ : ∀ i, Residue (K i)) (z : Triple) (v : U → Triple) (x : U) (i : ι) :=
  (ρ i).map (prod z (v x))

structure Suitable (v : U → Triple) (ρ : ∀ i, Residue (K i)) (z : Triple)
    (t : ℝ) (q s l m : ℕ) (u : Triple) : Prop where
  window : Window t q v
  good : scaleGood t q
  budget : Budget l q s (Fintype.card U)
  long : ∀ i, (ρ i).Long t q m u
  displacement : ∀ i, (ρ i).map z ≠ 0
  positive : 0 < m
  room : (l+2)^6 * (33275*q^2) ≤ Fintype.card U * m

open CubicCount

theorem Suitable.compressed [Fintype ι] [DecidableEq ι] [∀ i,Fintype (K i)]
    (h : Suitable v ρ z t q s l m u) (hB : 0 < reciprocalSum K)
    (hN : n ≤ l) (a : ℝ) (hn : n = 2*k)
    (hinj : ∀ x ∈ T, ∀ y ∈ T, (∀ i < n, X i x = X i y) → x = y)
    (hz : ∀ x ∈ T, ∑ i ∈ range n, v (X i x) = 0) :
    a^n * ((∑ x ∈ T, ((origins (tags ρ z v) n (fun i => X i x)).card:ℝ)) /
      Fintype.card (∀ i, K i)) ≤
      ((n:ℝ)+2)^2 * Alphabet.weightMax n (Real.exp (-(reciprocalSum K))) *
        (Alphabet.decay n (Fintype.card U) a (Real.exp (-(reciprocalSum K))))^k := by
  have hf : (n+2)^6 * (33275*q^2) ≤ Fintype.card U * m := by
    apply le_trans _ h.room
    gcongr
  exact (h.window.alphabet h.good (h.budget.mono hN)).normalized_compressed_zero
    (tag:=tags ρ z v) a hB (fun i => (h.long i).local_bound h.window
      (h.displacement i) h.positive h.good (h.budget.mono hN) hf) hn hinj
    (fun x hx => h.window.vanishes h.good _ (hz x hx))

end Qrt2.Word

end
