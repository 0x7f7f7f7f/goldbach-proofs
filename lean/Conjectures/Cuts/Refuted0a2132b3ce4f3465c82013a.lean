import Mathlib

/-!
# The two products in the cotangent assertion

The displayed trace in the frozen proposition uses multiplication of
functions. The ascription inside the lambda defining up does not give that
lambda the codomain of a matrix, and the transpose lambda has no matrix
codomain either. Their product has diagonal zero. A unit coordinate paired
with itself should instead have trace one.

We address both readings. OrbitFlags.matrixVersion proves all the conclusions
with the product of matrices. For the literal refutation we construct every
hypothesis, including the base law. Our model uses ternary Laurent series,
compact representatives of flags in dimension three, and two additive
integrals over triangular matrices. Thus the discrepancy occurs in the
nonvacuous case where the characteristic divides the dimension.
-/

/-!
# Flag transport and the regular nilpotent orbital measure

The algebra works over any field. We construct a cyclic frame from the last
coordinate, and obtain the two fibre actions by duality under the trace.
The measure arguments below separate the compactness of a space of frames
from the change of variables in a moving fibre. No division by the dimension
or its factorial is needed.
-/

noncomputable section

namespace OrbitFlags

open Matrix Finset

abbrev M (a : ℕ) (F : Type) := Matrix (Fin a) (Fin a) F
abbrev I (a : ℕ) := {p : Fin a × Fin a // p.1 < p.2}
abbrev U (a : ℕ) (F : Type) := I a → F

variable {a : ℕ} {F : Type}

theorem sumStrict {R : Type} [AddCommMonoid R] (f : Fin a → Fin a → R)
    (h : ∀ i j, j ≤ i → f i j = 0) :
    ∑ i, ∑ j, f i j = ∑ t : I a, f t.val.1 t.val.2 := by
  have e := Fintype.sum_subtype_add_sum_subtype
    (fun p : Fin a × Fin a => p.1 < p.2) (fun p => f p.1 p.2)
  rw [Fintype.sum_prod_type] at e
  have hz : ∑ t : {p : Fin a × Fin a // ¬p.1 < p.2}, f t.val.1 t.val.2 = 0 :=
    sum_eq_zero fun t _ => h _ _ (not_lt.mp t.property)
  rw [hz, add_zero] at e
  exact e.symm

theorem card (a : ℕ) : Fintype.card (I a) = a * (a-1) / 2 := by
  have e := sumStrict (fun i j : Fin a => if i < j then 1 else 0 : Fin a → Fin a → ℕ)
    (fun _ _ h => ite_eq_right (not_lt.mpr h))
  rw [sum_comm] at e
  have p (j : Fin a) : (∑ i, if i < j then 1 else 0 : ℕ) = j.val := by
    rw [← sum_filter]
    have u : univ.filter (fun i => i < j) = Iio j := by ext; simp
    simp [u]
  have r : (∑ t : I a, if t.val.1 < t.val.2 then 1 else 0 : ℕ) =
      Fintype.card (I a) := by
    simp [show ∀ t : I a, t.val.1 < t.val.2 from fun t => t.property]
  simp only [p, r] at e
  rw [← e, sum_fin_eq_sum_range, ← sum_range_id]
  exact sum_congr rfl fun i hi => dite_eq_left (mem_range.mp hi)

section Algebra

variable [Field F]

def ad (g : (M a F)ˣ) (Z : M a F) : M a F := (g : M a F) * Z * ↑g⁻¹

def up (u : U a F) : M a F := fun i j => if h : i < j then u ⟨(i,j),h⟩ else 0

def down (Z : M a F) : U a F := fun i => Z i.val.1 i.val.2

def Low (Z : M a F) : Prop := ∀ i j, j ≤ i → Z i j = 0

def Upper (g : (M a F)ˣ) : Prop := ∀ i j, j < i → (g : M a F) i j = 0

def J (a : ℕ) (F : Type) [Field F] : M a F :=
  fun i j => if j.val = i.val + 1 then 1 else 0

theorem ad_one (Z : M a F) : ad 1 Z = Z := by simp [ad]

theorem ad_mul (g h : (M a F)ˣ) (Z : M a F) : ad (g*h) Z = ad g (ad h Z) := by
  simp [ad, mul_assoc]

theorem ad_back (g : (M a F)ˣ) (Z : M a F) : ad g⁻¹ (ad g Z) = Z := by
  rw [← ad_mul, inv_mul_cancel, ad_one]

theorem ad_forth (g : (M a F)ˣ) (Z : M a F) : ad g (ad g⁻¹ Z) = Z := by
  rw [← ad_mul, mul_inv_cancel, ad_one]

theorem low_up (u : U a F) : Low (up u) :=
  fun _ _ h => dite_eq_right (not_lt.mpr h)

theorem down_up (u : U a F) : down (up u) = u := by
  funext i
  exact dite_eq_left i.property

theorem Low.up_down {Z : M a F} (h : Low Z) : up (down Z) = Z := by
  ext i j
  by_cases p : i < j
  · exact dite_eq_left p
  · simp [up, p, h i j (not_lt.mp p)]

theorem Lowered {g : (M a F)ˣ} {Z : M a F} :
    Low (ad g⁻¹ Z) ↔ ∃! u, ad g (up u) = Z := by
  constructor
  · intro h
    refine ⟨down (ad g⁻¹ Z), ?_, ?_⟩
    · change ad g (up (down (ad g⁻¹ Z))) = Z
      rw [h.up_down, ad_forth]
    · intro v hv
      rw [← hv, ad_back, down_up]
  · rintro ⟨u, rfl, -⟩
    rw [ad_back]
    exact low_up u

theorem Low.ad_upper {g : (M a F)ˣ} {Z : M a F}
    (h : Low Z) (l : Upper g) (r : Upper g⁻¹) : Low (ad g Z) := by
  intro i j hji
  rw [ad, Matrix.mul_apply]
  refine sum_eq_zero fun k _ => ?_
  by_cases p : j < k
  · rw [r k j p, mul_zero]
  rw [Matrix.mul_apply]
  suffices (∑ t, (g : M a F) i t * Z t k) = 0 by rw [this, zero_mul]
  refine sum_eq_zero fun t _ => ?_
  rcases lt_or_ge t i with q|q
  · rw [l i t q, zero_mul]
  · rw [h t k ((not_lt.mp p).trans (hji.trans q)), mul_zero]

theorem pairing (Z : M a F) (u : U a F) :
    Matrix.trace (up u * Z) = ∑ i : I a, u i * Z i.val.2 i.val.1 := by
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply]
  rw [sumStrict (fun i j => up u i j * Z j i)
    (fun i j hj => by rw [low_up u i j hj, zero_mul])]
  exact sum_congr rfl fun t _ =>
    congrArg (fun x => x * Z t.val.2 t.val.1) (congrFun (down_up u) t)

theorem dual_pair (u w : U a F) :
    Matrix.trace (up u * (up w)ᵀ) = ∑ i, u i * w i := by
  rw [pairing]
  exact sum_congr rfl fun t _ => congrArg (u t * ·) (congrFun (down_up w) t)

theorem ad_trace (g : (M a F)ˣ) (Z W : M a F) :
    Matrix.trace (ad g Z * ad g W) = Matrix.trace (Z * W) := by
  have p : ad g Z * ad g W = ad g (Z*W) := by
    simp only [ad, mul_assoc, Units.inv_mul_cancel_left]
  rw [p, ad, Matrix.trace_mul_cycle, Units.inv_mul, one_mul]

def L (g : (M a F)ˣ) : Matrix (I a) (I a) F :=
  fun i j => ad g (up (Pi.single j 1))ᵀ i.val.2 i.val.1

def R (g : (M a F)ˣ) : Matrix (I a) (I a) F :=
  fun i j => ad g (up (Pi.single j 1)) i.val.1 i.val.2

theorem duality {g : (M a F)ˣ} (l : Upper g) (r : Upper g⁻¹) :
    (L g)ᵀ * R g = 1 := by
  ext i j
  have h := (low_up (Pi.single j (1 : F))).ad_upper l r
  have p := ad_trace g (up (Pi.single j 1)) (up (Pi.single i 1))ᵀ
  rw [dual_pair, ← h.up_down, pairing] at p
  rw [Matrix.mul_apply, Matrix.one_apply]
  apply Eq.trans _ (p.trans ?_)
  · exact sum_congr rfl fun t _ => mul_comm _ _
  · simp [Pi.single_apply, eq_comm]

theorem det_duality {g : (M a F)ˣ} (l : Upper g) (r : Upper g⁻¹) :
    (L g).det * (R g).det = 1 := by
  simpa only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] using
    congrArg Matrix.det (duality l r)

theorem expand (u : U a F) :
    up u = ∑ i : I a, u i • up (Pi.single i 1) := by
  ext j k
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, up]
  by_cases h : j < k
  · simp [h, Pi.single_apply]
  · simp [h]

theorem action {g : (M a F)ˣ} (l : Upper g) (r : Upper g⁻¹) (u : U a F) :
    up ((R g).mulVec u) = ad g (up u) := by
  have h : (R g).mulVec u = down (ad g (up u)) := by
    funext i
    rw [expand u, ad, Matrix.mul_sum, Matrix.sum_mul, down, Matrix.sum_apply]
    refine sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, mul_comm]
    rfl
  rw [h, ((low_up u).ad_upper l r).up_down]

/-! A triangular cyclic-frame criterion. -/

def Regular (Z : M a F) : Prop :=
  ∀ i j : Fin a, j.val = i.val + 1 → Z i j ≠ 0

theorem Low.vanish {Z : M a F} (h : Low Z) (n : ℕ) (i j : Fin a)
    (hij : j.val < i.val + n) : (Z^n) i j = 0 := by
  induction n generalizing i with
  | zero =>
    have ne : i ≠ j := by omega
    simp [ne]
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply]
    exact sum_eq_zero fun k _ => if e : k ≤ i then by rw [h i k e, zero_mul]
      else by rw [ih k (by omega), mul_zero]

theorem Low.chain {Z : M a F} (h : Low Z) (n : ℕ) (i j : Fin a)
    (hij : j.val = i.val + n) :
    (Z^n) i j ≠ 0 ↔ ∀ s t : Fin a, i ≤ s → t ≤ j → t.val = s.val+1 → Z s t ≠ 0 := by
  induction n generalizing i with
  | zero =>
    have e : i = j := by omega
    constructor
    · intro _ s t hs ht hst
      omega
    · intro _
      simp [e]
  | succ n ih =>
    let k : Fin a := ⟨i.val+1, by omega⟩
    have ek : k.val = i.val + 1 := rfl
    rw [pow_succ', Matrix.mul_apply, sum_eq_single k]
    · rw [mul_ne_zero_iff, ih k (by omega)]
      constructor
      · rintro ⟨lo,hi⟩ s t hs ht e
        rcases hs.eq_or_lt with eq|lt
        · have a1 : s = i := eq.symm
          have a2 : t = k := by omega
          rwa [a1,a2]
        · exact hi s t (by omega) ht e
      · intro hh
        exact ⟨hh i k le_rfl (by omega) ek, fun s t hs => hh s t (by omega)⟩
    · intro q _ hn
      by_cases eq : q ≤ i
      · rw [h i q eq, zero_mul]
      rw [h.vanish n q j (by omega), mul_zero]
    · simp

theorem low_J (a : ℕ) (F : Type) [Field F] : Low (J a F) := by
  intro i j h
  exact ite_eq_right (by omega)

theorem reg_J (a : ℕ) (F : Type) [Field F] : Regular (J a F) := by
  intro i j h
  simp [J, h]

theorem Reg_criterion {Z : M a F} (ha : 0 < a) (h : Low Z) :
    Regular Z ↔ Z ^ (a-1) ≠ 0 := by
  constructor
  · intro r he
    have hn := (h.chain (a-1) ⟨0,ha⟩ ⟨a-1,by omega⟩ (by simp)).mpr
      (fun i j _ _ => r i j)
    rw [he] at hn
    exact hn rfl
  · intro hp
    by_contra hR
    apply hp
    ext i j
    rw [Matrix.zero_apply]
    by_cases he : j.val < i.val + (a-1)
    · exact h.vanish _ _ _ he
    by_contra hn
    apply hR
    intro s t
    exact (h.chain (a-1) i j (by omega)).mp hn s t (by omega) (by omega)

theorem ad_pow (g : (M a F)ˣ) (Z : M a F) (n : ℕ) :
    (ad g Z)^n = ad g (Z^n) := by
  induction n with
  | zero => simp [ad]
  | succ n ih =>
    rw [pow_succ, ih, pow_succ]
    simp only [ad, mul_assoc, Units.inv_mul_cancel_left]

def frame (Z : M a F) (q : Fin a) : M a F :=
  fun i j => (Z ^ (q.val - j.val)) i q

theorem frame_unit {Z : M a F} (h : Low Z) (r : Regular Z)
    (q : Fin a) (hq : q.val = a-1) : IsUnit (frame Z q) := by
  have ht : (frame Z q).IsUpperTriangular := by
    intro i j hij
    change j < i at hij
    exact h.vanish _ _ _ (by omega)
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isUpperTriangular ht, isUnit_iff_ne_zero]
  refine prod_ne_zero_iff.mpr ?_
  intro i _
  exact (h.chain (q.val-i.val) i q (by omega)).mpr (fun s t _ _ => r s t)

theorem frame_mul {Z : M a F} (h : Low Z)
    (q : Fin a) (hq : q.val = a-1) :
    Z * frame Z q = frame Z q * J a F := by
  ext i j
  have aux : (Z * frame Z q) i j = (Z ^ (q.val-j.val+1)) i q := by
    rw [pow_succ']
    rfl
  rw [aux, Matrix.mul_apply]
  by_cases hj : j.val = 0
  · rw [h.vanish _ _ _ (by omega)]
    simp [J, hj]
  · let k : Fin a := ⟨j.val-1,by omega⟩
    have ke : j.val = k.val + 1 := by simp [k]; omega
    rw [sum_eq_single k]
    · rw [show J a F k j = 1 from ite_eq_left ke, mul_one]
      unfold frame
      rw [show q.val-j.val+1 = q.val-k.val by omega]
    · intro t _ ht
      have et : j.val ≠ t.val+1 := by omega
      simp [J,et]
    · simp

theorem orbit_iff {Z : M a F} (ha : 0 < a) (h : Low Z) :
    Z ∈ Set.range (fun g => ad g (J a F)) ↔ Regular Z := by
  constructor
  · rintro ⟨g, eg⟩
    apply (Reg_criterion ha h).mpr
    rw [← eg, ad_pow]
    intro hz
    apply (Reg_criterion ha (low_J a F)).mp (reg_J a F)
    rw [← ad_back g ((J a F) ^ (a-1)), hz]
    simp [ad]
  · intro r
    let q : Fin a := ⟨a-1,by omega⟩
    obtain ⟨g,hg⟩ := frame_unit h r q rfl
    have e := frame_mul h q rfl
    rw [← hg] at e
    refine ⟨g,?_⟩
    change ad g (J a F) = Z
    rw [ad, ← e, mul_assoc, Units.mul_inv, mul_one]

def O (a : ℕ) (F : Type) [Field F] := Set.range (fun g => ad g (J a F))

theorem ad_mem (g : (M a F)ˣ) (Z : M a F) :
    ad g Z ∈ O a F ↔ Z ∈ O a F := by
  constructor
  · rintro ⟨k,hk⟩
    refine ⟨g⁻¹*k, ?_⟩
    change ad k (J a F) = ad g Z at hk
    change ad (g⁻¹*k) (J a F) = Z
    rw [ad_mul, hk, ad_back]
  · rintro ⟨k,hk⟩
    refine ⟨g*k,?_⟩
    change ad (g*k) (J a F) = ad g Z
    change ad k (J a F) = Z at hk
    rw [ad_mul, hk]

theorem orbit_up (ha : 0 < a) (g : (M a F)ˣ) (u : U a F) :
    ad g (up u) ∈ O a F ↔ ∀ i : I a, i.val.2.val = i.val.1.val+1 → u i ≠ 0 := by
  rw [ad_mem, O, orbit_iff ha (low_up u)]
  constructor
  · intro hr i h
    have hw := hr i.val.1 i.val.2 h
    change down (up u) i ≠ 0 at hw
    rwa [down_up] at hw
  · intro hu i j hij
    have h : i < j := by omega
    simpa only [up, dite_eq_left h] using hu ⟨(i,j),h⟩ hij

end Algebra

section Flags

variable {X : Type} [Field F] (π : (M a F)ˣ → X) (s : X → (M a F)ˣ)

def act (g : (M a F)ˣ) (x : X) := π (g * s x)

def step (g : (M a F)ˣ) (x : X) := (s (act π s g x))⁻¹ * g * s x

def project (z : X × U a F) := ad (s z.1) (up z.2)

def liftAct (g : (M a F)ˣ) (z : X × U a F) : X × U a F :=
  (act π s g z.1, (R (step π s g z.1)).mulVec z.2)

def lowerFlag (z : X × M a F) := Low (ad (s z.1)⁻¹ z.2)

variable (hs : ∀ x, π (s x) = x)
  (hp : ∀ g h, π g = π h ↔ Upper (g⁻¹*h))

include hs hp in
theorem upperPair (g : (M a F)ˣ) : Upper ((s (π g))⁻¹ * g) ∧ Upper (((s (π g))⁻¹ * g)⁻¹) := by
  rw [show ((s (π g))⁻¹ * g)⁻¹ = g⁻¹ * s (π g) by group]
  exact ⟨(hp _ _).mp (hs _), (hp _ _).mp (hs _).symm⟩

include hs hp in
theorem stepUpper (g : (M a F)ˣ) (x : X) :
    Upper (step π s g x) ∧ Upper (step π s g x)⁻¹ := by
  unfold step act
  rw [mul_assoc]
  exact upperPair π s hs hp _

include hs hp in
theorem equivariance (g : (M a F)ˣ) (z : X × U a F) :
    project s (liftAct π s g z) = ad g (project s z) := by
  obtain ⟨l,r⟩ := stepUpper π s hs hp g z.1
  change ad (s (act π s g z.1)) (up ((R (step π s g z.1)).mulVec z.2)) = _
  rw [action l r, ← ad_mul, step, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul,
    ad_mul]
  rfl

include hs hp in
theorem covers : O a F ⊆ Set.range (project s) := by
  rintro _ ⟨g,rfl⟩
  obtain ⟨l,r⟩ := upperPair π s hs hp g
  have ht := (low_J a F).ad_upper l r
  rw [ad_mul] at ht
  obtain ⟨u,hu,-⟩ := Lowered.mp ht
  exact ⟨(π g,u),hu⟩

end Flags

section Topology

variable [NontriviallyNormedField F] {X : Type} [TopologicalSpace X]

theorem contUp : Continuous (up (a := a) (F := F)) := by
  apply continuous_matrix
  intro i j
  by_cases h : i < j
  · simp only [up, dite_eq_left h]
    exact continuous_apply _
  · simp only [up, h, dite_false]
    exact continuous_const

theorem contDown : Continuous (down (a := a) (F := F)) := by
  apply continuous_pi
  intro i
  unfold down
  fun_prop

theorem contAd {g : X → (M a F)ˣ} {Z : X → M a F} (hg : Continuous g) (hz : Continuous Z) :
    Continuous (fun x => ad (g x) (Z x)) := by
  unfold ad
  fun_prop

theorem contR : Continuous (R (a := a) (F := F)) := by
  apply continuous_matrix
  intro i j
  unfold R ad
  fun_prop

theorem contStep {π : (M a F)ˣ → X} {s : X → (M a F)ˣ} (hp : Continuous π)
    (hs : Continuous s) (g : (M a F)ˣ) : Continuous (step π s g) := by
  unfold step act
  fun_prop

theorem contLift {π : (M a F)ˣ → X} {s : X → (M a F)ˣ} (hp : Continuous π)
    (hs : Continuous s) (g : (M a F)ˣ) : Continuous (liftAct π s g) := by
  refine Continuous.prodMk ?_ ?_
  · unfold act
    fun_prop
  exact (contR.comp ((contStep hp hs g).comp continuous_fst)).matrix_mulVec continuous_snd

theorem contProject {s : X → (M a F)ˣ} (hs : Continuous s) :
    Continuous (project s) :=
  contAd (hs.comp continuous_fst) (contUp.comp continuous_snd)

theorem closedFlag {s : X → (M a F)ˣ} (hs : Continuous s) :
    IsClosed {z : X × M a F | lowerFlag s z} := by
  let A := fun z : X × M a F => ad (s z.1)⁻¹ z.2
  have ca : Continuous A := contAd (hs.comp continuous_fst).inv continuous_snd
  have h : {z : X × M a F | lowerFlag s z} = {z | up (down (A z)) = A z} := by
    ext z
    change Low (A z) ↔ _
    exact ⟨fun p => p.up_down, fun e => by
      change up (down (A z)) = A z at e
      rw [← e]
      exact low_up _⟩
  rw [h]
  exact isClosed_eq (contUp.comp (contDown.comp ca)) ca

theorem properProject [CompactSpace X] {s : X → (M a F)ˣ} (hs : Continuous s)
    {K : Set (M a F)} (hk : IsCompact K) :
    IsCompact (project s ⁻¹' K) := by
  let f := fun z : X × M a F => (z.1, down (ad (s z.1)⁻¹ z.2))
  have cf : Continuous f := continuous_fst.prodMk
    (contDown.comp (contAd (hs.comp continuous_fst).inv continuous_snd))
  apply ((isCompact_univ.prod hk).image cf).of_isClosed_subset
    (hk.isClosed.preimage (contProject hs))
  intro z hz
  refine ⟨(z.1,project s z), ⟨Set.mem_univ _,hz⟩,?_⟩
  simp [f, project, ad_back, down_up]

end Topology

open MeasureTheory

/-! For a measurable lift, a base Jacobian can be compensated by the
pushforward factor of the fibre law. This argument also works for
arbitrary measurable spaces with an s-finite fibre measure. -/

theorem balance {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {v : Measure X} {m : Measure Y} [SFinite m]
    (f : X → X) (T : X → Y → Y) (w : X → ENNReal)
    (hm : Measurable (fun z : X × Y => (f z.1, T z.1 z.2)))
    (ht : ∀ x, Measurable (T x))
    (hf : ∀ A : X → ENNReal, Measurable A →
      lintegral v (fun x => A (f x) * w x) = lintegral v A)
    (hc : ∀ x, Measure.map (T x) m = w x • m) :
    Measure.map (fun z : X × Y => (f z.1, T z.1 z.2)) (v.prod m) = v.prod m := by
  ext A hA
  rw [Measure.map_apply hm hA, Measure.prod_apply (hm hA), Measure.prod_apply hA]
  refine Eq.trans ?_ (hf (fun x => m (Prod.mk x ⁻¹' A)) (measurable_measure_prodMk_left hA))
  refine lintegral_congr fun x => ?_
  change m (T x ⁻¹' (Prod.mk (f x) ⁻¹' A)) = m (Prod.mk (f x) ⁻¹' A) * w x
  rw [← Measure.map_apply (ht x) (measurable_prodMk_left hA), hc x,
    smul_apply, smul_eq_mul, mul_comm]

theorem descendLaw {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {m : Measure X} {p : X → Y} {T : X → X} {g : Y → Y} {c : ENNReal}
    (hp : Measurable p) (ht : Measurable T) (hg : Measurable g)
    (htp : ∀ z, p (T z) = g (p z)) (h : Measure.map T m = c • m) :
    Measure.map g (Measure.map p m) = c • Measure.map p m := by
  rw [Measure.map_map hg hp, show g ∘ p = p ∘ T from (funext htp).symm,
    ← Measure.map_map hp ht, h, Measure.map_smul _ hp.aemeasurable]

section Measures

variable [NontriviallyNormedField F] [ProperSpace F]
  {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

variable [MeasurableSpace (M a F)] [BorelSpace (M a F)]
  [MeasurableSpace (U a F)] [BorelSpace (U a F)]

def Law (m : Measure (U a F)) : Prop :=
  ∀ T : Matrix (I a) (I a) F, T.det ≠ 0 →
    Measure.map T.mulVec m = ENNReal.ofReal (‖T.det‖⁻¹) • m

omit [ProperSpace F] [MeasurableSpace (M a F)] [BorelSpace (M a F)] [BorelSpace (U a F)] in
theorem scalarLaw {m : Measure (U a F)} (hm : Law m) (c : Fˣ) :
    Measure.map (fun u : U a F => (c : F) • u) m =
      ENNReal.ofReal (‖(c : F)‖ ^ (-(Fintype.card (I a) : ℤ))) • m := by
  let T := (c : F) • (1 : Matrix (I a) (I a) F)
  have hT : T.det = (c : F) ^ Fintype.card (I a) := by
    rw [Matrix.det_smul, Matrix.det_one, mul_one]
  have e : T.mulVec = fun u : U a F => (c : F) • u := by
    funext u
    rw [Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [← e, hm T (by rw [hT]; exact pow_ne_zero _ c.ne_zero), hT, norm_pow]
  simp

omit [CompactSpace X] [T2Space X] [SecondCountableTopology X] in
theorem scalarProject {v : Measure X} {m : Measure (U a F)} [SFinite m]
    {s : X → (M a F)ˣ} (hs : Continuous s) (hm : Law m) (c : Fˣ) :
    Measure.map (fun Z : M a F => (c : F) • Z)
      (Measure.map (project s) (v.prod m)) =
      ENNReal.ofReal (‖(c : F)‖ ^ (-((a*(a-1)/2 : ℕ) : ℤ))) •
      Measure.map (project s) (v.prod m) := by
  let f := fun u : U a F => (c : F) • u
  have hf : Measurable f := by
    apply Continuous.measurable
    unfold f
    fun_prop
  apply descendLaw (T := Prod.map id f) (contProject hs).measurable
    (measurable_id.prodMap hf) (by apply Continuous.measurable; fun_prop)
  · rintro ⟨x,u⟩
    have h : up (f u) = (c : F) • up u := by
      ext i j
      by_cases hij : i < j <;> simp [up, f, hij]
    change ad (s x) (up (f u)) = (c : F) • ad (s x) (up u)
    rw [h, ad, Matrix.mul_smul, Matrix.smul_mul]
    rfl
  · rw [← Measure.map_prod_map _ _ measurable_id hf, Measure.map_id,
      show Measure.map f m = _ from scalarLaw hm c, card, Measure.prod_smul_right]

omit [MeasurableSpace (U a F)] [BorelSpace (U a F)] in
theorem measureOrbit : MeasurableSet (O a F) := by
  have ct : Continuous (fun g : (M a F)ˣ => ad g (J a F)) :=
    contAd continuous_id continuous_const
  let : SigmaCompactSpace (M a F) :=
    inferInstanceAs (SigmaCompactSpace (Fin a → Fin a → F))
  let : SigmaCompactSpace (M a F)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.isClosedEmbedding.sigmaCompactSpace
  let : SigmaCompactSpace (M a F)ˣ := Units.isClosedEmbedding_embedProduct.sigmaCompactSpace
  obtain ⟨K,hK,e⟩ := isSigmaCompact_range ct
  change MeasurableSet (Set.range (fun g => ad g (J a F)))
  rw [← e]
  exact MeasurableSet.iUnion fun n => (hK n).measurableSet

omit [MeasurableSpace (M a F)] [BorelSpace (M a F)] in
theorem nullCoordinate {m : Measure (U a F)} [m.IsAddHaarMeasure]
    (hm : Law m) (i : I a) : m {u | u i = 0} = 0 := by
  obtain ⟨c,hc⟩ := NormedField.exists_one_lt_norm F
  have nc : c ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hc)
  let d := fun j : I a => if j = i then c else 1
  let T := Matrix.diagonal d
  have dt : T.det = c := by simp [T,d,Matrix.det_diagonal]
  have inject : ∀ u : U a F, (T.mulVec u) i = 0 ↔ u i = 0 := by
    intro u
    simp [T,Matrix.mulVec_diagonal,d,nc]
  have fix : ∀ u : U a F, u i = 0 → T.mulVec u = u := by
    intro u hu
    funext j
    by_cases h : j = i <;> simp [T,Matrix.mulVec_diagonal,d,h,hu]
  let H := {u : U a F | u i = 0}
  have ch : IsClosed H := isClosed_eq (continuous_apply i) continuous_const
  have cT : Continuous T.mulVec := continuous_const.matrix_mulVec continuous_id
  have compactNull (K : Set (U a F)) (hk : IsCompact K) : m (K ∩ H) = 0 := by
    have ht : T.mulVec ⁻¹' (K ∩ H) = K ∩ H := by
      ext u
      change T.mulVec u ∈ K ∧ T.mulVec u i = 0 ↔ u ∈ K ∧ u i = 0
      rw [inject]
      by_cases hu : u i = 0
      · rw [fix u hu]
      · simp [hu]
    have e := congrArg (fun μ : Measure (U a F) => μ (K ∩ H))
      (hm T (dt.symm ▸ nc))
    change (Measure.map T.mulVec m) (K ∩ H) = _ at e
    rw [Measure.map_apply cT.measurable (hk.measurableSet.inter ch.measurableSet), ht,
      dt, smul_apply, smul_eq_mul] at e
    by_contra hn
    have p := (ENNReal.mul_left_inj hn (hk.inter_right ch).measure_lt_top.ne).mp
      (e.symm.trans (one_mul _).symm)
    have l := ENNReal.ofReal_eq_one.mp p
    exact hc.ne (inv_eq_one.mp l).symm
  obtain ⟨K,hK,e⟩ := isSigmaCompact_univ (X := U a F)
  change m H = 0
  conv_lhs => rw [← Set.univ_inter H, ← e, Set.iUnion_inter]
  exact measure_iUnion_null fun n => compactNull (K n) (hK n)

omit [CompactSpace X] [T2Space X] [SecondCountableTopology X] in
theorem fullOrbit (ha : 0 < a) {s : X → (M a F)ˣ} (hs : Continuous s)
    (v : Measure X) {m : Measure (U a F)} [m.IsAddHaarMeasure] (hm : Law m) :
    (Measure.map (project s) (v.prod m)) (O a F)ᶜ = 0 := by
  rw [Measure.map_apply (contProject hs).measurable measureOrbit.compl]
  let D := ⋃ i : I a, {u : U a F | u i = 0}
  have hD : m D = 0 := measure_iUnion_null fun i => nullCoordinate hm i
  refine measure_mono_null (t := Set.univ ×ˢ D) ?_ ?_
  · rintro ⟨x,u⟩ h
    refine ⟨Set.mem_univ x, ?_⟩
    change ¬ ad (s x) (up u) ∈ O a F at h
    rw [orbit_up ha] at h
    push Not at h
    obtain ⟨i,_,hi⟩ := h
    exact Set.mem_iUnion.mpr ⟨i,hi⟩
  · rw [Measure.prod_prod, hD, mul_zero]

variable {π : (M a F)ˣ → X} {s : X → (M a F)ˣ}

def BaseLaw (π : (M a F)ˣ → X) (s : X → (M a F)ˣ) (v : Measure X) : Prop :=
  ∀ (g : (M a F)ˣ) (f : X → ENNReal), Measurable f →
    lintegral v (fun x => f (act π s g x) * ENNReal.ofReal ‖(L (step π s g x)).det‖) =
    lintegral v f

omit [CompactSpace X] [T2Space X] [SecondCountableTopology X] in
theorem invariant (p : Continuous π) (q : Continuous s)
    (hs : ∀ x, π (s x) = x) (hp : ∀ g h, π g = π h ↔ Upper (g⁻¹*h))
    {v : Measure X} {m : Measure (U a F)} [SFinite m]
    (hv : BaseLaw π s v) (hm : Law m) (g : (M a F)ˣ) :
    Measure.map (liftAct π s g) (v.prod m) = v.prod m ∧
    Measure.map (ad g) (Measure.map (project s) (v.prod m)) =
      Measure.map (project s) (v.prod m) := by
  have ht := (contLift p q g).measurable
  have inv : Measure.map (liftAct π s g) (v.prod m) = v.prod m := by
    apply balance (act π s g) (fun x => (R (step π s g x)).mulVec)
      (fun x => ENNReal.ofReal ‖(L (step π s g x)).det‖) ht _ (hv g)
    · intro x
      let b := step π s g x
      obtain ⟨l,r⟩ := stepUpper π s hs hp g x
      have hd : (L b).det * (R b).det = 1 := det_duality l r
      have hn : (R b).det ≠ 0 := right_ne_zero_of_mul_eq_one hd
      have ed : (L b).det = (R b).det⁻¹ := eq_inv_of_mul_eq_one_left hd
      change Measure.map (R b).mulVec m = ENNReal.ofReal ‖(L b).det‖ • m
      rw [hm _ hn, ed, norm_inv]
    · intro x
      exact (continuous_const.matrix_mulVec continuous_id).measurable
  refine ⟨inv,?_⟩
  have cg : Continuous (ad g) := contAd continuous_const continuous_id
  simpa only [one_smul] using descendLaw (c := 1) (m := v.prod m)
    (contProject q).measurable ht cg.measurable (equivariance π s hs hp g)
    (inv.trans (one_smul _ _).symm)

theorem finiteProjection {v : Measure X} {m : Measure (U a F)} [m.IsAddHaarMeasure]
    (hs : Continuous s) (hv : v Set.univ < ⊤) {K : Set (M a F)} (hk : IsCompact K) :
    Measure.map (project s) (v.prod m) K < ⊤ := by
  let : IsFiniteMeasure v := ⟨hv⟩
  rw [Measure.map_apply (contProject hs).measurable hk.measurableSet]
  exact (properProject hs hk).measure_lt_top

omit [CompactSpace X] [T2Space X] [SecondCountableTopology X] in
theorem positiveProjection {v : Measure X} {m : Measure (U a F)} [m.IsAddHaarMeasure]
    (q : Continuous s)
    (hs : ∀ x, π (s x) = x) (hp : ∀ g h, π g = π h ↔ Upper (g⁻¹*h))
    (hv : ∀ A : Set X, IsOpen A → A.Nonempty → 0 < v A)
    {A : Set (M a F)} (ha : IsOpen A) (hne : (A ∩ O a F).Nonempty) :
    0 < Measure.map (project s) (v.prod m) A := by
  let : v.IsOpenPosMeasure := ⟨fun B o ne => (hv B o ne).ne'⟩
  rw [Measure.map_apply (contProject q).measurable ha.measurableSet]
  obtain ⟨Z,hz,hO⟩ := hne
  obtain ⟨z,rfl⟩ := covers π s hs hp hO
  exact (ha.preimage (contProject q)).measure_pos _ ⟨z,hz⟩

end Measures

end OrbitFlags

open OrbitFlags

/-- A product of functions has zero diagonal if either factor does.
This addresses the pointwise expression in the untyped product. -/
theorem OrbitFlags.pointwiseObstruction {a : ℕ} {F : Type} [Field F] (i : I a) :
    let A := fun x y : Fin a => if h : x < y then
      (Pi.single i (1:F) : U a F) ⟨(x,y),h⟩ else 0
    let B := fun x y : Fin a => A y x
    Matrix.trace (A * B) ≠
      ∑ j : I a, (Pi.single i (1:F) : U a F) j * (Pi.single i (1:F) : U a F) j := by
  intro A B
  change (∑ x : Fin a, A x x * B x x) ≠ _
  simp [A, Pi.single_apply]

theorem OrbitFlags.matrixVersion : (by
  classical
  exact (∀ (F : Type) [NontriviallyNormedField F] [ProperSpace F] [IsUltrametricDist F]
      (a p : ℕ) [Fact p.Prime] [CharP F p], 3 ≤ a → p ∣ a →
    let M := Matrix (Fin a) (Fin a) F
    letI : MeasurableSpace M := borel M
    let I := {ij : Fin a × Fin a // ij.1 < ij.2}
    let U := I → F
    letI : MeasurableSpace U := borel U
    letI : BorelSpace U := ⟨rfl⟩
    let N := a*(a-1)/2
    let J : M := fun i j => if j.val = i.val+1 then 1 else 0
    let Ad := fun (g : Mˣ) (Z : M) => (g : M) * Z * ((g⁻¹ : Mˣ) : M)
    let O := Set.range (fun g => Ad g J)
    let up : U → M := fun (x : U) => (fun i j => if h : i < j then x ⟨(i,j),h⟩ else 0 : M)
    let tr : M → M := fun (Z : M) i j => Z j i
    let upper := fun g : Mˣ => ∀ i j, j < i → (g : M) i j = 0
    ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
      [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
      (π : Mˣ → X) (s : X → Mˣ),
      Continuous π → Continuous s → (∀ x, π (s x) = x) →
      (∀ g h, π g = π h ↔ upper (g⁻¹*h)) →
    let act := fun (g : Mˣ) x => π (g*s x)
    let b := fun g x => (s (act g x))⁻¹ * g * s x
    let L : Mˣ → X → Matrix I I F := fun g x => (fun (i j : I) =>
      Ad (b g x) (tr (up (Pi.single j 1))) i.val.2 i.val.1 : Matrix I I F)
    let R : Mˣ → X → Matrix I I F := fun g x => (fun (i j : I) =>
      Ad (b g x) (up (Pi.single j 1)) i.val.1 i.val.2 : Matrix I I F)
    let project := fun z : X × U => Ad (s z.1) (up z.2)
    let lowers := fun (x : X) (Z : M) =>
      ∀ i j, j ≤ i → Ad (s x)⁻¹ Z i j = 0
    ∀ (v : MeasureTheory.Measure X) (m : MeasureTheory.Measure U),
      v Set.univ < ⊤ →
      (∀ A : Set X, IsOpen A → A.Nonempty → 0 < v A) →
      m.IsAddHaarMeasure →
      (∀ T : Matrix I I F, T.det ≠ 0 →
        MeasureTheory.Measure.map T.mulVec m = ENNReal.ofReal (‖T.det‖⁻¹) • m) →
      (∀ (g : Mˣ) (f : X → ENNReal), Measurable f →
        MeasureTheory.lintegral v (fun x => f (act g x)*ENNReal.ofReal ‖(L g x).det‖) =
        MeasureTheory.lintegral v f) →
    let μ := MeasureTheory.Measure.map project (v.prod m)
    Fintype.card I = N ∧
    (∀ (x : X) (Z : M), lowers x Z ↔ ∃! u : U, project (x,u) = Z) ∧
    IsClosed {z : X × M | lowers z.1 z.2} ∧
    (∀ (u w : U), Matrix.trace (up u * tr (up w)) = ∑ i, u i*w i) ∧
    (∀ (x : X) (u : U), (project (x,u) ∈ O ↔
      (∀ i : I, i.val.2.val = i.val.1.val+1 → u i ≠ 0))) ∧
    (∀ g x, upper (b g x) ∧
      (L g x).transpose * R g x = 1 ∧
      (L g x).det * (R g x).det = 1 ∧
      ∀ u, project (act g x, (R g x).mulVec u) = Ad g (project (x,u))) ∧
    (∀ K : Set M, IsCompact K → IsCompact (project ⁻¹' K) ∧ μ K < ⊤) ∧
    (∀ g, MeasureTheory.Measure.map
      (fun z : X × U => (act g z.1,(R g z.1).mulVec z.2)) (v.prod m) = v.prod m ∧
      MeasureTheory.Measure.map (Ad g) μ = μ) ∧
    μ Oᶜ = 0 ∧
    (∀ A : Set M, IsOpen A → (A ∩ O).Nonempty → 0 < μ A) ∧
    ∀ c : Fˣ, MeasureTheory.Measure.map (fun Z : M => (c : F) • Z) μ =
      ENNReal.ofReal (‖(c : F)‖ ^ (-(N : ℤ))) • μ)) := by
  classical
  intro F _ _ _ a p _ _ ha _ M₀ I₀ U₀ N₀ J₀ Ad₀ O₀ up₀ tr₀ upper₀
    X _ _ _ _ _ _ π s cp cs hs hp act₀ b₀ L₀ R₀ project₀ lowers₀
    v m hv pos hm mLaw bLaw μ
  let : MeasurableSpace (M a F) := borel (M a F)
  let : BorelSpace (M a F) := ⟨rfl⟩
  let : MeasurableSpace (U a F) := borel (U a F)
  let : BorelSpace (U a F) := ⟨rfl⟩
  have hπ : ∀ g h, π g = π h ↔ Upper (g⁻¹*h) := hp
  have hL : Law m := mLaw
  have hB : BaseLaw π s v := bLaw
  refine ⟨OrbitFlags.card a, ?_, closedFlag cs, dual_pair, ?_, ?_, ?_, ?_,
    fullOrbit (by omega) cs v hL, ?_, ?_⟩
  · intro x Z
    exact Lowered
  · intro x u
    exact orbit_up (by omega) (s x) u
  · intro g x
    obtain ⟨l,r⟩ := stepUpper π s hs hπ g x
    exact ⟨l,duality l r,det_duality l r,fun u => equivariance π s hs hπ g (x,u)⟩
  · intro K hk
    exact ⟨properProject cs hk, finiteProjection cs hv hk⟩
  · exact invariant cp cs hs hπ hB hL
  · intro A hA ne
    exact positiveProjection (m := m) cs hs hπ pos hA ne
  · exact scalarProject (v := v) cs hL

end

/-!
# The ternary Laurent field and its normalized Haar measure

The absolute value is fixed by the three residue classes, so no change of
exponent is implicit in the determinant factors.
-/

noncomputable section

namespace FlagField

open scoped NNReal ENNReal
open MeasureTheory WithZero WithZeroMulInt

abbrev k := ZMod 3
abbrev F := LaurentSeries k

def t : F := HahnSeries.ofPowerSeries ℤ k PowerSeries.X

theorem v_t : Valued.v t = exp (-1 : ℤ) := by
  simpa [t] using LaurentSeries.valuation_X_pow k 1

theorem large : (1 : ℝ≥0) < 3 := by norm_num

scoped instance ternaryRank : (Valued.v : Valuation F ℤᵐ⁰).RankOne where
  hom' := (toNNReal large.ne_zero).comp MonoidWithZeroHom.ValueGroup₀.embedding
  strictMono' := (toNNReal_strictMono large).comp
    MonoidWithZeroHom.ValueGroup₀.embedding_strictMono
  exists_val_nontrivial := by
    refine ⟨t, ?_, ?_⟩
    · rw [v_t]
      exact exp_ne_zero
    · rw [v_t]
      exact ne_of_lt (by rw [← exp_zero (M := ℤ), exp_lt_exp]; norm_num)

open scoped Valued

theorem value (x : F) (hx : x ≠ 0) :
    ‖x‖ = (3 : ℝ) ^ log (Valued.v x) := by
  change ((toNNReal large.ne_zero (MonoidWithZeroHom.ValueGroup₀.embedding
    (Valued.v.restrict x))) : ℝ) = _
  rw [Valuation.embedding_restrict, toNNReal_neg_apply _ ((map_ne_zero _).mpr hx)]
  simp

theorem t_ne : t ≠ 0 := by
  intro h
  have e := v_t
  rw [h,map_zero] at e
  exact exp_ne_zero e.symm

theorem norm_t : ‖t‖ = (3 : ℝ)⁻¹ := by
  rw [value t t_ne, v_t, log_exp]
  simp

def seriesIso : PowerSeries k ≃+* Valued.integer F := by
  let f := (HahnSeries.ofPowerSeries ℤ k).codRestrict (Valued.integer F)
    (fun x => (LaurentSeries.val_le_one_iff_eq_coe k _).mpr ⟨x,rfl⟩)
  apply RingEquiv.ofBijective f
  constructor
  · intro x y h
    exact HahnSeries.ofPowerSeries_injective (congrArg Subtype.val h)
  · intro x
    obtain ⟨u,e⟩ := (LaurentSeries.val_le_one_iff_eq_coe k x.val).mp x.property
    exact ⟨u,Subtype.ext e⟩

scoped instance ternaryProper : ProperSpace F := by
  rw [Valued.integer.properSpace_iff_completeSpace_and_isDiscreteValuationRing_integer_and_finite_residueField]
  refine ⟨inferInstance, IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing
    seriesIso, ?_⟩
  let e := (IsLocalRing.ResidueField.mapEquiv seriesIso.symm).trans
    PowerSeries.residueFieldOfPowerSeries
  exact Finite.of_injective e e.injective

open scoped Pointwise

def ball : Set F := Metric.closedBall 0 1

theorem mem_ball {x : F} : x ∈ ball ↔ ‖x‖ ≤ 1 := by
  simp [ball,Metric.mem_closedBall]

theorem in_ball (x : F) : x ∈ ball ↔ ∃ u : PowerSeries k, HahnSeries.ofPowerSeries ℤ k u = x := by
  rw [mem_ball, Valued.toNormedField.norm_le_one_iff]
  exact LaurentSeries.val_le_one_iff_eq_coe k x

def shift : Fˣ := Units.mk0 t t_ne

def digit (i : k) : F := HahnSeries.ofPowerSeries ℤ k (PowerSeries.C i)

def cell (i : k) : Set F := (fun y => -digit i + y) ⁻¹' (shift • ball)

theorem digit_iff (x : F) (i : k) :
    x ∈ cell i ↔ ∃ u : PowerSeries k, HahnSeries.ofPowerSeries ℤ k u = x ∧
      PowerSeries.constantCoeff u = i := by
  constructor
  · rintro ⟨y,hy,e⟩
    obtain ⟨v,rfl⟩ := (in_ball y).mp hy
    change t * HahnSeries.ofPowerSeries ℤ k v = -digit i + x at e
    refine ⟨PowerSeries.C i + PowerSeries.X * v,?_,by simp⟩
    rw [map_add, map_mul]
    change digit i + t * HahnSeries.ofPowerSeries ℤ k v = x
    rw [e, add_neg_cancel_left]
  · rintro ⟨u,rfl,e⟩
    have d : PowerSeries.X ∣ u - PowerSeries.C i := by
      rw [PowerSeries.X_dvd_iff]
      simp [e]
    obtain ⟨v,hv⟩ := d
    refine ⟨HahnSeries.ofPowerSeries ℤ k v, (in_ball _).mpr ⟨v,rfl⟩,?_⟩
    change HahnSeries.ofPowerSeries ℤ k PowerSeries.X * _ = -digit i + _
    rw [← map_mul, ← hv, map_sub, sub_eq_neg_add]
    rfl

theorem cells : (⋃ i, cell i) = ball := by
  ext x
  simp only [Set.mem_iUnion, digit_iff, in_ball]
  constructor
  · rintro ⟨i,u,e,_⟩
    exact ⟨u,e⟩
  · rintro ⟨u,e⟩
    exact ⟨_,u,e,rfl⟩

theorem separate : Pairwise (Function.onFun Disjoint cell) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hi hj
  obtain ⟨u,e,eu⟩ := (digit_iff x i).mp hi
  obtain ⟨v,f,ev⟩ := (digit_iff x j).mp hj
  obtain rfl := HahnSeries.ofPowerSeries_injective (e.trans f.symm)
  exact hij (eu.symm.trans ev)

theorem ballCompact : IsCompact ball := isCompact_closedBall _ _

scoped instance fieldMeas : MeasurableSpace F := borel F
scoped instance fieldBorel : BorelSpace F := ⟨rfl⟩

theorem ballPos (m : Measure F) [m.IsAddHaarMeasure] :
    m ball ≠ 0 := (Metric.measure_closedBall_pos m 0 zero_lt_one).ne'

theorem splitMass (m : Measure F) [m.IsAddHaarMeasure] :
    m ball = 3 * m (shift • ball) := by
  have ms : MeasurableSet (shift • ball) :=
    (ballCompact.image (continuous_const_smul shift)).measurableSet
  have cm (i : k) : MeasurableSet (cell i) :=
    (measurable_const.add measurable_id) ms
  have eq (i : k) : m (cell i) = m (shift • ball) :=
    measure_preimage_add m (-digit i) _
  calc
    m ball = ∑' i : k, m (cell i) := by rw [← measure_iUnion separate cm, cells]
    _ = _ := by rw [tsum_fintype]; simp [eq,k,ZMod.card]

theorem shiftChar : distribHaarChar F shift = ‖(shift : F)‖₊ := by
  let m : Measure F := Measure.addHaar
  have hm : m ball ≠ ⊤ := ballCompact.measure_lt_top.ne
  have h : ((3 * distribHaarChar F shift : ℝ≥0) : ℝ≥0∞) = 1 := by
    apply (ENNReal.mul_left_inj (ballPos m) hm).mp
    rw [one_mul, ENNReal.coe_mul, mul_assoc, distribHaarChar_mul m]
    norm_num
    exact (splitMass m).symm
  have p : (3 : ℝ≥0) * distribHaarChar F shift = 1 := by exact_mod_cast h
  rw [← inv_eq_of_mul_eq_one_right p]
  apply NNReal.eq
  change ((3 : ℝ≥0)⁻¹ : ℝ≥0) = ‖(shift : F)‖
  change ((3 : ℝ≥0)⁻¹ : ℝ≥0) = ‖t‖
  simp [norm_t]

theorem unitChar (u : Fˣ) (h : ‖(u : F)‖ = 1) : distribHaarChar F u = 1 := by
  let m : Measure F := Measure.addHaar
  have hm : m ball ≠ ⊤ := ballCompact.measure_lt_top.ne
  have h' : u • ball = ball := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      change (u : F) * y ∈ ball
      rwa [mem_ball, norm_mul, h,one_mul,← mem_ball]
    · intro hx
      refine ⟨u⁻¹ • x,?_,smul_inv_smul u x⟩
      simpa [mem_ball,Units.smul_def,norm_mul,h] using hx
  apply distribHaarChar_eq_of_measure_smul_eq_mul (ballPos m) hm
  rw [h']
  simp

theorem char (u : Fˣ) : distribHaarChar F u = ‖(u : F)‖₊ := by
  let z := -log (Valued.v (u : F))
  have h : ‖(↑(shift ^ z) : F)‖ = ‖(u : F)‖ := by
    rw [Units.val_zpow_eq_zpow_val, norm_zpow, value _ u.ne_zero]
    change ‖t‖ ^ z = _
    rw [norm_t]
    simp [z]
  have e : ‖(↑(u * (shift^z)⁻¹) : F)‖ = 1 := by
    rw [Units.val_mul, norm_mul, Units.val_inv_eq_inv_val, norm_inv, h,
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr u.ne_zero)]
  have ht := unitChar _ e
  have inv : ∀ x : Fˣ, distribHaarChar F x⁻¹ = (distribHaarChar F x)⁻¹ := by
    intro x
    apply eq_inv_of_mul_eq_one_left
    rw [← map_mul, inv_mul_cancel, map_one]
  rw [map_mul, inv, ← div_eq_mul_inv, div_eq_one_iff_eq
    (distribHaarChar_pos (g := shift ^ z)).ne'] at ht
  rw [ht, map_zpow' _ inv, shiftChar, ← nnNorm_zpow, ← Units.val_zpow_eq_zpow_val]
  exact NNReal.eq h

theorem scalar (μ : Measure F) [μ.IsAddHaarMeasure] (c : F) (hc : c ≠ 0) (s : Set F) :
    μ ((fun x => c*x) ⁻¹' s) = ENNReal.ofReal (‖c‖⁻¹) * μ s := by
  let u := Units.mk0 c hc
  have e : (fun x => c*x) ⁻¹' s = u⁻¹ • s := by
    ext y
    constructor
    · intro hy
      exact ⟨u • y,hy,inv_smul_smul u y⟩
    · rintro ⟨x,hx,rfl⟩
      change u • u⁻¹ • x ∈ s
      rwa [smul_inv_smul]
  rw [e, ← distribHaarChar_mul μ, char, ← ENNReal.ofReal_coe_nnreal]
  simp [u]

theorem ternaryChar : CharP F 3 := by
  constructor
  intro n
  rw [← CharP.cast_eq_zero_iff k 3 n, ← (algebraMap k F).injective.eq_iff,
    map_natCast, map_zero]

end FlagField
end

/-! A compact-set test for Jacobians. -/

noncomputable section

namespace FlagChange

open MeasureTheory Matrix TopologicalSpace
open scoped ENNReal

variable {E : Type} [NontriviallyNormedField E] [ProperSpace E]
  [MeasurableSpace E] [BorelSpace E] {ι : Type} [Fintype ι] [DecidableEq ι]

def jac (c : E) : ℝ≥0∞ := ENNReal.ofReal (‖c‖⁻¹)

omit [ProperSpace E] [MeasurableSpace E] [BorelSpace E] in
theorem jac_mul (x y : E) : jac (x*y) = jac x * jac y := by
  simp only [jac, norm_mul, mul_inv, ENNReal.ofReal_mul (inv_nonneg.mpr (norm_nonneg _))]

omit [ProperSpace E] [MeasurableSpace E] [BorelSpace E] [DecidableEq ι] in
theorem cont (T : Matrix ι ι E) : Continuous T.mulVec :=
  continuous_const.matrix_mulVec continuous_id

theorem test (μ : Measure (ι → E)) [μ.IsAddHaarMeasure] (T : Matrix ι ι E)
    (h : T.det ≠ 0) {K : Set (ι → E)} (hc : IsCompact K) (hn : (interior K).Nonempty)
    {c : ℝ≥0∞} (ht : μ (T.mulVec ⁻¹' K) = c * μ K) :
    Measure.map T.mulVec μ = c • μ := by
  have hu := isUnit_iff_ne_zero.mpr h
  let e : (ι → E) ≃ₜ (ι → E) :=
    { toFun := T.mulVec
      invFun := (T⁻¹).mulVec
      left_inv := fun x => by rw [mulVec_mulVec, nonsing_inv_mul T hu, one_mulVec]
      right_inv := fun x => by rw [mulVec_mulVec, mul_nonsing_inv T hu, one_mulVec]
      continuous_toFun := cont T
      continuous_invFun := cont T⁻¹ }
  have hm : (Measure.map T.mulVec μ).IsAddHaarMeasure :=
    Measure.isAddHaarMeasure_map μ T.mulVecLin.toAddMonoidHom (cont T)
      e.surjective e.map_cocompact.le
  let C : PositiveCompacts (ι → E) := ⟨⟨K,hc⟩,hn⟩
  calc
    Measure.map T.mulVec μ = (Measure.map T.mulVec μ) K • Measure.addHaarMeasure C :=
      Measure.addHaarMeasure_unique _ C
    _ = c • (μ K • Measure.addHaarMeasure C) := by
      rw [Measure.map_apply (cont T).measurable hc.measurableSet, ht, mul_smul]
    _ = c • μ := congrArg (c • ·) (Measure.addHaarMeasure_unique μ C).symm

def volume (ι : Type) [Fintype ι] (ν : Measure E) [ν.IsAddHaarMeasure] :
    Measure (ι → E) := Measure.pi (fun _ : ι => ν)

omit [DecidableEq ι] in
theorem volHaar (ν : Measure E) [ν.IsAddHaarMeasure] : (volume ι ν).IsAddHaarMeasure := by
  unfold volume
  infer_instance

def FieldLaw (ν : Measure E) : Prop :=
  ∀ c : E, c ≠ 0 → ∀ A : Set E, ν ((fun y => c*y) ⁻¹' A) = jac c * ν A

theorem diag (ν : Measure E) [ν.IsAddHaarMeasure] (hs : FieldLaw ν)
    (d : ι → E) (hd : (diagonal d).det ≠ 0) :
    Measure.map (diagonal d).mulVec (volume ι ν) =
    jac (diagonal d).det • volume ι ν := by
  have h : ∀ i, d i ≠ 0 := by
    rw [det_diagonal, Finset.prod_ne_zero_iff] at hd
    exact fun i => hd i (Finset.mem_univ _)
  let B : Set E := Metric.closedBall 0 1
  let Q := Set.univ.pi (fun _ : ι => B)
  have cq : IsCompact Q := isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have nq : (interior Q).Nonempty := by
    unfold Q
    rw [interior_pi_set Set.finite_univ]
    exact ⟨0,fun _ _ => mem_interior_iff_mem_nhds.mpr
      (Metric.closedBall_mem_nhds 0 zero_lt_one)⟩
  have : (volume ι ν).IsAddHaarMeasure := volHaar ν
  apply test _ _ hd cq nq
  have ep : (diagonal d).mulVec ⁻¹' Q =
      Set.univ.pi (fun i => (fun y => d i * y) ⁻¹' B) := by
    ext x
    simp [Q,Set.mem_pi,Matrix.mulVec_diagonal]
  rw [ep]
  unfold volume Q
  rw [Measure.pi_pi, Measure.pi_pi, det_diagonal]
  simp_rw [hs _ (h _)]
  rw [Finset.prod_mul_distrib]
  congr 1
  unfold jac
  rw [norm_prod, ← Finset.prod_inv_distrib, ENNReal.ofReal_prod_of_nonneg]
  exact fun _ _ => inv_nonneg.mpr (norm_nonneg _)

variable [CharP E 3]

omit [ProperSpace E] [MeasurableSpace E] [BorelSpace E] in
theorem cube (t : TransvectionStruct ι E) : t.toMatrix ^ 3 = 1 := by
  rcases t with ⟨i, j, hij, c⟩
  have z : c+c+c = 0 := by
    rw [← two_mul, ← add_one_mul, show (2:E) + 1 = 0 by
      simpa [show (2:E) + 1 = 3 by norm_num] using CharP.cast_eq_zero E 3, zero_mul]
  rw [pow_succ,pow_two]
  simp only [TransvectionStruct.toMatrix, transvection_mul_transvection_same i j hij,
    z, transvection_zero]

theorem trans (μ : Measure (ι → E)) [μ.IsAddHaarMeasure] (t : TransvectionStruct ι E) :
    Measure.map t.toMatrix.mulVec μ = jac t.toMatrix.det • μ := by
  let A := t.toMatrix
  let B : Set (ι → E) := Metric.closedBall 0 1
  let K := B ∩ (A.mulVec ⁻¹' B ∩ (A^2).mulVec ⁻¹' B)
  have hb : IsClosed B := Metric.isClosed_closedBall
  have hk : IsCompact K :=
    (isCompact_closedBall _ _).inter_right
      ((hb.preimage (cont A)).inter (hb.preimage (cont (A^2))))
  have hn : (interior K).Nonempty := by
    have h : B ∈ nhds (0 : ι → E) := Metric.closedBall_mem_nhds _ zero_lt_one
    have u (T : Matrix ι ι E) : T.mulVec ⁻¹' B ∈ nhds (0 : ι → E) :=
      (cont T).continuousAt.preimage_mem_nhds (by rwa [mulVec_zero])
    exact ⟨0, mem_interior_iff_mem_nhds.mpr
      (Filter.inter_mem h (Filter.inter_mem (u _) (u _)))⟩
  have hp : A.mulVec ⁻¹' K = K := by
    ext x
    change (A.mulVec x ∈ B ∧ A.mulVec (A.mulVec x) ∈ B ∧
      (A^2).mulVec (A.mulVec x) ∈ B) ↔
      x ∈ B ∧ A.mulVec x ∈ B ∧ (A^2).mulVec x ∈ B
    rw [mulVec_mulVec, ← pow_two, mulVec_mulVec, ← pow_succ, cube, one_mulVec]
    tauto
  apply test _ _ (by rw [t.det]; exact one_ne_zero) hk hn
  rw [hp, t.det]
  simp [jac]

theorem changeLaw (ν : Measure E) [ν.IsAddHaarMeasure] (hs : FieldLaw ν)
    (T : Matrix ι ι E) (h : T.det ≠ 0) :
    Measure.map T.mulVec (volume ι ν) = jac T.det • volume ι ν := by
  have : (volume ι ν).IsAddHaarMeasure := volHaar ν
  refine diagonal_transvection_induction_of_det_ne_zero
    (fun Z => Measure.map Z.mulVec (volume ι ν) = jac Z.det • volume ι ν)
    T h (diag ν hs) (trans _) ?_
  intro A B _ _ ha hb
  have e : (A * B).mulVec = A.mulVec ∘ B.mulVec :=
    funext fun x => (mulVec_mulVec x A B).symm
  rw [e, ← Measure.map_map (cont A).measurable (cont B).measurable, hb,
    Measure.map_smul _ (cont A).measurable.aemeasurable, ha, det_mul,
    jac_mul, smul_smul, mul_comm]

end FlagChange
end

namespace FlagField

open scoped Valued ENNReal
open MeasureTheory FlagChange

theorem model (ι : Type) [Fintype ι] [DecidableEq ι] :
    letI : MeasurableSpace (ι → F) := borel (ι → F)
    ∃ m : Measure (ι → F), m.IsAddHaarMeasure ∧
      ∀ T : Matrix ι ι F, T.det ≠ 0 → Measure.map T.mulVec m = jac T.det • m := by
  have : CharP F 3 := ternaryChar
  let ν : Measure F := Measure.addHaar
  have e : borel (ι → F) = inferInstanceAs (MeasurableSpace (ι → F)) := BorelSpace.measurable_eq.symm
  rw [e]
  exact ⟨volume ι ν, volHaar ν, changeLaw ν (scalar ν)⟩

end FlagField

/-!
# Continuous representatives of complete flags in dimension three

For nonzero vectors the set of maximal coordinates is locally constant.
This gives compact representative sets for both the line and its annihilating
normal. A cross product then supplies a second column without another division.
-/

noncomputable section

namespace FlagSection

open Matrix Filter Topology Finset

abbrev D := Fin 3
abbrev V (E : Type) := D → E
abbrev M (E : Type) := Matrix D D E

variable {E : Type} [NontriviallyNormedField E]

def peaks (x : V E) := {i | ‖x i‖ = ‖x‖}

def choose (s : Set D) : D := by
  classical
  exact if h : s.Nonempty then h.choose else 0

def pivot (x : V E) := choose (peaks x)

theorem maxNorm (x : V E) : ‖x (pivot x)‖ = ‖x‖ := by
  have hn : (peaks x).Nonempty := by
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup univ univ_nonempty (fun j => ‖x j‖₊)
    exact ⟨i, by change ‖x i‖ = ‖x‖; rw [Pi.norm_def, hi]; rfl⟩
  change choose (peaks x) ∈ peaks x
  rw [choose,dite_eq_left hn]
  exact hn.choose_spec

theorem peak_ne {x : V E} (hx : x ≠ 0) : x (pivot x) ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [maxNorm]; exact norm_ne_zero_iff.mpr hx)

theorem pivot_smul (x : V E) {c : E} (hc : c ≠ 0) : pivot (c • x) = pivot x := by
  unfold pivot
  apply congrArg choose
  ext i
  change ‖c * x i‖ = ‖c • x‖ ↔ ‖x i‖ = ‖x‖
  rw [norm_mul,norm_smul,mul_right_inj' (norm_ne_zero_iff.mpr hc)]

def rep (x : V E) : V E := (x (pivot x))⁻¹ • x

theorem rep_smul (x : V E) {c : E} (hc : c ≠ 0) : rep (c • x) = rep x := by
  rw [rep, pivot_smul x hc, Pi.smul_apply, smul_eq_mul, smul_smul,
    mul_inv, mul_comm (c⁻¹), mul_assoc, inv_mul_cancel₀ hc, mul_one]
  rfl

theorem scale_rep {x : V E} (hx : x ≠ 0) : x (pivot x) • rep x = x :=
  smul_inv_smul₀ (peak_ne hx) x

theorem rep_norm {x : V E} (hx : x ≠ 0) : ‖rep x‖ = 1 := by
  rw [rep, norm_smul, norm_inv, maxNorm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

variable [IsUltrametricDist E]

theorem locally {x : V E} (hx : x ≠ 0) : ∀ᶠ y in 𝓝 x, pivot y = pivot x := by
  have hn := norm_ne_zero_iff.mpr hx
  have h : ∀ᶠ y in 𝓝 x, ‖y‖ = ‖x‖ := by
    simpa only [Filter.Eventually, Metric.mem_sphere, dist_zero_right]
      using (IsUltrametricDist.isOpen_sphere (0 : V E) hn).eventually_mem
        (show x ∈ Metric.sphere 0 ‖x‖ by simp)
  have he : ∀ᶠ y in 𝓝 x, ∀ i, ‖y i‖ = ‖x‖ ↔ ‖x i‖ = ‖x‖ := by
    rw [eventually_all]
    intro i
    have hc := IsUltrametricDist.isClopen_sphere (0 : E) hn
    by_cases p : x i ∈ Metric.sphere 0 ‖x‖
    · filter_upwards [((continuous_apply i).continuousAt.tendsto.eventually
        (hc.isOpen.eventually_mem p))] with y hy
      simp at hy p
      simp [hy,p]
    · filter_upwards [((continuous_apply i).continuousAt.tendsto.eventually
        (hc.isClosed.isOpen_compl.eventually_mem (Set.mem_compl p)))] with y hy
      simp at hy p
      simp [hy,p]
  filter_upwards [h,he] with y hy ei
  unfold pivot
  exact congrArg choose (Set.ext fun i => by simp [peaks, hy, ei i])

theorem rep_cont {x : V E} (hx : x ≠ 0) : ContinuousAt rep x := by
  have ha : ContinuousAt (fun y : V E => y (pivot y)) x := by
    apply (continuous_apply (pivot x)).continuousAt.congr_of_eventuallyEq
    filter_upwards [locally hx] with y hy
    exact congrArg y hy
  exact (ha.inv₀ (peak_ne hx)).smul continuousAt_id

def lines (E : Type) [NontriviallyNormedField E] : Set (V E) :=
  {x | x ≠ 0 ∧ rep x = x}

omit [IsUltrametricDist E] in
theorem rep_mem {x : V E} (hx : x ≠ 0) : rep x ∈ lines E := by
  have hn : rep x ≠ 0 := norm_ne_zero_iff.mp (by rw [rep_norm hx]; exact one_ne_zero)
  exact ⟨hn,rep_smul x (inv_ne_zero (peak_ne hx))⟩

theorem compactLines [ProperSpace E] : IsCompact (lines E) := by
  have h : lines E = rep '' Metric.sphere 0 1 := by
    ext x
    constructor
    · rintro ⟨hn,he⟩
      have hp := rep_norm hn
      rw [he] at hp
      exact ⟨x, by simp [hp], he⟩
    · rintro ⟨y,hy,rfl⟩
      apply rep_mem
      rintro rfl
      simp at hy
  rw [h]
  apply (isCompact_sphere _ _).image_of_continuousOn
  intro x hx
  exact (rep_cont (x := x) (by rintro rfl; simp at hx)).continuousWithinAt

def space (E : Type) [NontriviallyNormedField E] : Set (V E × V E) :=
  (lines E ×ˢ lines E) ∩ {z | z.2 ⬝ᵥ z.1 = 0}

abbrev X (E : Type) [NontriviallyNormedField E] := ↥(space E)

theorem compactFlags [ProperSpace E] : CompactSpace (X E) := by
  rw [← isCompact_iff_compactSpace]
  exact (compactLines.prod compactLines).inter_right
    (isClosed_eq (continuous_snd.dotProduct continuous_fst) continuous_const)

def p (g : (M E)ˣ) : V E := fun i => (g : M E) i 0
def q (g : (M E)ˣ) : V E := fun i => (↑g⁻¹ : M E) 2 i

omit [IsUltrametricDist E] in
theorem pairing (g : (M E)ˣ) : q g ⬝ᵥ p g = 0 := by
  change ((↑g⁻¹ : M E) * ↑g) 2 0 = 0
  rw [Units.inv_mul]
  simp

omit [IsUltrametricDist E] in
theorem p_ne (g : (M E)ˣ) : p g ≠ 0 := by
  intro h
  have e : (fun i => (↑g⁻¹ : M E) 0 i) ⬝ᵥ p g = 1 := by
    change ((↑g⁻¹ : M E) * ↑g) 0 0 = 1
    rw [Units.inv_mul]
    simp
  simp [h] at e

omit [IsUltrametricDist E] in
theorem q_ne (g : (M E)ˣ) : q g ≠ 0 := by
  intro h
  have e : q g ⬝ᵥ (fun i => (↑g : M E) i 2) = 1 := by
    change ((↑g⁻¹ : M E) * ↑g) 2 2 = 1
    rw [Units.inv_mul]
    simp
  simp [h] at e

def proj (g : (M E)ˣ) : X E :=
  ⟨(rep (p g),rep (q g)), ⟨rep_mem (p_ne g), rep_mem (q_ne g)⟩, by
    change rep (q g) ⬝ᵥ rep (p g) = 0
    rw [rep,rep, smul_dotProduct, dotProduct_smul, pairing, smul_zero, smul_zero]⟩

theorem proj_cont : Continuous (proj (E := E)) := by
  have hp : Continuous (p (E := E)) := by unfold p; fun_prop
  have hq : Continuous (q (E := E)) := by unfold q; fun_prop
  apply Continuous.subtype_mk
  exact continuous_iff_continuousAt.mpr fun g =>
    ((rep_cont (p_ne g)).comp hp.continuousAt).prodMk
      ((rep_cont (q_ne g)).comp hq.continuousAt)

omit [IsUltrametricDist E] in
theorem prop_rep {x y : V E} (hy : y ≠ 0) (e : rep x = rep y) :
    ∃ c : E, y = c • x := by
  refine ⟨y (pivot y) * (x (pivot x))⁻¹, ?_⟩
  rw [mul_smul]
  change y = y (pivot y) • rep x
  rw [e, scale_rep hy]

omit [IsUltrametricDist E] in
theorem same_rep {x y : V E} (hy : y ≠ 0) (c : E) (e : y = c • x) :
    rep x = rep y := by
  have hc : c ≠ 0 := by rintro rfl; simp [e] at hy
  rw [e, rep_smul x hc]

omit [IsUltrametricDist E] in
theorem fibres (g h : (M E)ˣ) :
    proj g = proj h ↔ ∀ i j, j < i → (↑(g⁻¹*h) : M E) i j = 0 := by
  let A := (↑(g⁻¹*h) : M E)
  have ec : A.col 0 = (↑g⁻¹ : M E).mulVec (p h) := rfl
  have er : A.row 2 = vecMul (q g) (h : M E) := rfl
  constructor
  · intro e
    have ep : rep (p g) = rep (p h) := congrArg (fun x : X E => x.val.1) e
    have eq : rep (q g) = rep (q h) := congrArg (fun x : X E => x.val.2) e
    obtain ⟨c,hc⟩ := prop_rep (p_ne h) ep
    obtain ⟨d,hd⟩ := prop_rep (q_ne g) eq.symm
    have cp : (↑g⁻¹ : M E).mulVec (p g) = (1 : M E).col 0 :=
      congrArg (fun Z : M E => Z.col 0) g.inv_mul
    have rq : vecMul (q h) (h : M E) = (1 : M E).row 2 :=
      congrArg (fun Z : M E => Z.row 2) h.inv_mul
    rw [hc, mulVec_smul, cp] at ec
    rw [hd, smul_vecMul, rq] at er
    intro i j hij
    by_cases hj : j = 0
    · subst j
      change A.col 0 i = 0
      rw [ec, Pi.smul_apply, col_apply, Matrix.one_apply, ite_eq_right hij.ne', smul_zero]
    have hi : i = 2 := (show ∀ i j : D, j < i → j ≠ 0 → i = 2 by decide) i j hij hj
    subst i
    change A.row 2 j = 0
    rw [er, Pi.smul_apply, row_apply, Matrix.one_apply, ite_eq_right hij.ne', smul_zero]
  · intro hu
    have hc : A.col 0 = A 0 0 • Pi.single 0 1 := by
      ext i
      by_cases he : i = 0
      · subst i; simp
      · simp [he,show A i 0 = 0 from hu i 0 ((show ∀ i : D, i ≠ 0 → 0 < i by decide) i he)]
    have hr : A.row 2 = A 2 2 • Pi.single 2 1 := by
      ext j
      by_cases he : j = 2
      · subst j; simp
      · simp [he,show A 2 j = 0 from hu 2 j ((show ∀ j : D, j ≠ 2 → j < 2 by decide) j he)]
    apply Subtype.ext
    apply Prod.ext
    · apply same_rep (p_ne h) (A 0 0)
      have t := congrArg (g : M E).mulVec (ec.symm.trans hc)
      rw [mulVec_mulVec, Units.mul_inv, one_mulVec, mulVec_smul, mulVec_single] at t
      simpa only [MulOpposite.op_one,one_smul] using! t
    · symm
      apply same_rep (q_ne g) (A 2 2)
      have t := congrArg (fun y => vecMul y (↑h⁻¹ : M E)) (er.symm.trans hr)
      simp only [vecMul_vecMul, Units.mul_inv, vecMul_one, smul_vecMul, single_vecMul,
        one_smul] at t
      exact t

def axis (x : V E) : V E := Pi.single (pivot x) (x (pivot x))⁻¹

omit [IsUltrametricDist E] in
theorem dot_axis {x : V E} (hx : x ≠ 0) : x ⬝ᵥ axis x = 1 := by
  rw [axis, dotProduct_single, mul_inv_cancel₀ (peak_ne hx)]

theorem axis_cont {x : V E} (hx : x ≠ 0) : ContinuousAt axis x := by
  have h : ContinuousAt (fun y : V E => (y (pivot x))⁻¹ •
      (Pi.single (pivot x) 1 : V E)) x :=
    ((continuous_apply _).continuousAt.inv₀ (peak_ne hx)).smul continuousAt_const
  apply h.congr_of_eventuallyEq
  filter_upwards [locally hx] with y hy
  ext i
  simp [axis, hy, Pi.single_apply]

def frame (x : X E) : M E :=
  (Matrix.of ![x.val.1, crossProduct x.val.2 (axis x.val.1), axis x.val.2])ᵀ

omit [IsUltrametricDist E] in
theorem frame_det (x : X E) : (frame x).det = 1 := by
  have h : x.val.2 ⬝ᵥ x.val.1 = 0 := x.property.2
  rw [frame,det_transpose]
  change Matrix.det ![x.val.1, crossProduct x.val.2 (axis x.val.1), axis x.val.2] = 1
  rw [← triple_product_eq_det, cross_cross_eq_smul_sub_smul,
    dot_axis x.property.1.2.1, one_smul, dotProduct_sub,
    dot_axis x.property.1.1.1, dotProduct_smul, dotProduct_comm x.val.1, h, smul_zero, sub_zero]

def lift (x : X E) : (M E)ˣ :=
  ⟨frame x, (frame x).adjugate,
    by rw [mul_adjugate, frame_det,one_smul],
    by rw [adjugate_mul, frame_det,one_smul]⟩

omit [IsUltrametricDist E] in
theorem row_frame (x : X E) : vecMul x.val.2 (frame x) = Pi.single 2 1 := by
  funext j
  change x.val.2 ⬝ᵥ (fun i => frame x i j) = _
  fin_cases j
  · change x.val.2 ⬝ᵥ x.val.1 = (Pi.single 2 1 : V E) 0
    rw [show x.val.2 ⬝ᵥ x.val.1 = 0 from x.property.2]
    simp
  · change x.val.2 ⬝ᵥ crossProduct x.val.2 (axis x.val.1) = (Pi.single 2 1 : V E) 1
    simp [dot_self_cross]
  · change x.val.2 ⬝ᵥ axis x.val.2 = (Pi.single 2 1 : V E) 2
    simp [dot_axis x.property.1.2.1]

omit [IsUltrametricDist E] in
theorem section_eq (x : X E) : proj (lift x) = x := by
  have hr : vecMul x.val.2 (↑(lift x) : M E) = Pi.single 2 1 := row_frame x
  have h := congrArg (fun y => vecMul y (↑(lift x)⁻¹ : M E)) hr
  simp only [vecMul_vecMul, Units.mul_inv, vecMul_one, single_vecMul, one_smul] at h
  have eq : q (lift x) = x.val.2 := h.symm
  apply Subtype.ext
  apply Prod.ext
  · exact x.property.1.1.2
  · change rep (q (lift x)) = _
    rw [eq]
    exact x.property.1.2.2

theorem frame_cont : Continuous (frame (E := E)) := by
  have cp : Continuous (fun x : X E => x.val.1) := continuous_subtype_val.fst
  have cq : Continuous (fun x : X E => x.val.2) := continuous_subtype_val.snd
  have ca : Continuous (fun x : X E => axis x.val.1) :=
    continuous_iff_continuousAt.mpr fun x =>
      (axis_cont x.property.1.1.1).comp (f := fun z : X E => z.val.1) cp.continuousAt
  have cb : Continuous (fun x : X E => axis x.val.2) :=
    continuous_iff_continuousAt.mpr fun x =>
      (axis_cont x.property.1.2.1).comp (f := fun z : X E => z.val.2) cq.continuousAt
  apply continuous_matrix
  intro i j
  fin_cases j
  · exact (continuous_apply i).comp cp
  · change Continuous (fun x : X E => crossProduct x.val.2 (axis x.val.1) i)
    fin_cases i <;> simp only [cross_apply,Fin.reduceFinMk] <;> fun_prop
  · exact (continuous_apply i).comp cb

theorem lift_cont : Continuous (lift (E := E)) :=
  Units.continuous_iff.mpr ⟨frame_cont, frame_cont.matrix_adjugate⟩

end FlagSection
end

/-!
# Both translations preserve Haar on the three-dimensional general linear group

A cyclic row permutation converts a diagonal matrix into one whose cube
is scalar. This argument avoids a local integration formula on the group.
-/

noncomputable section

namespace FlagGroup

open Matrix MeasureTheory MeasureTheory.Measure
open scoped NNReal

section Character

variable {G : Type} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  [LocallyCompactSpace G]

theorem central (u : G) (h : ∀ x, x * u = u * x) : modularCharacter u = 1 := by
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let μ : Measure G := haar
  have e : Measure.map (fun x => x*u) μ = μ := by
    rw [show (fun x => x*u) = (fun x => u*x) from funext h]
    exact (measurePreserving_mul_left μ u).map_eq
  have r (ν : Measure G) [ν.IsHaarMeasure] (he : ν = μ) : haarScalarFactor ν μ = 1 := by
    subst ν
    exact haarScalarFactor_self μ
  exact (modularCharacterFun_eq_haarScalarFactor μ u).trans (r _ e)

theorem ofCube (u : G) (h : ∀ x, x * u^3 = u^3 * x) : modularCharacter u = 1 := by
  apply (pow_left_inj₀ (by exact zero_le) (by exact zero_le) (by decide : 3 ≠ 0)).mp
  rw [one_pow, ← map_pow]
  exact central _ h

end Character

abbrev D := Fin 3
abbrev M (E : Type) := Matrix D D E
abbrev G (E : Type) [NontriviallyNormedField E] := (M E)ˣ

variable {E : Type} [NontriviallyNormedField E] [ProperSpace E]

theorem countable : SecondCountableTopology (G E) := by
  let : SecondCountableTopology (M E) :=
    inferInstanceAs (SecondCountableTopology (D → D → E))
  let : SecondCountableTopology (M E)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.isEmbedding.secondCountableTopology
  exact Units.isEmbedding_embedProduct.secondCountableTopology

theorem lc : LocallyCompactSpace (G E) := by
  let : LocallyCompactSpace (M E) := inferInstanceAs (LocallyCompactSpace (D → D → E))
  let : LocallyCompactSpace (M E)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.isClosedEmbedding.locallyCompactSpace
  exact Units.isClosedEmbedding_embedProduct.locallyCompactSpace

def rot (E : Type) [NontriviallyNormedField E] : M E := !![0,1,0; 0,0,1; 1,0,0]

omit [ProperSpace E] in
theorem rot_cube (d : D → E) : (rot E * diagonal d)^3 =
    diagonal (fun _ : D => d 0 * d 1 * d 2) := by
  rw [pow_succ,pow_two]
  ext i j
  simp only [Matrix.mul_apply,Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp [rot] <;> ring

omit [ProperSpace E] in
theorem rot_det : (rot E).det ≠ 0 := by simp [rot,Matrix.det_fin_three]

def cycle (E : Type) [NontriviallyNormedField E] : G E :=
  GeneralLinearGroup.mkOfDetNeZero (rot E) rot_det

section Invariance

variable [LocallyCompactSpace (G E)]

omit [ProperSpace E] in
theorem onRot {u : G E} {d : D → E} (h : (u : M E) = rot E * diagonal d) :
    modularCharacter u = 1 := by
  apply ofCube
  intro x
  apply Units.ext
  rw [Units.val_mul,Units.val_mul,Units.val_pow_eq_pow_val,h,rot_cube]
  ext i j
  rw [mul_diagonal, diagonal_mul,mul_comm]

omit [ProperSpace E] in
theorem onDiag {g : G E} {d : D → E} (hg : (g : M E) = diagonal d) :
    modularCharacter g = 1 := by
  have h : modularCharacter (cycle E) = 1 := by
    apply onRot (d := fun _ => 1)
    rw [diagonal_one,mul_one]
    rfl
  have t : modularCharacter (cycle E * g) = 1 := by
    apply onRot (d := d)
    rw [Units.val_mul,hg]
    rfl
  rwa [map_mul,h,one_mul] at t

omit [ProperSpace E] in
theorem trivialChar (hc : ∀ t : TransvectionStruct D E, t.toMatrix ^ 3 = 1)
    (g : G E) : modularCharacter g = 1 := by
  have h : (g : M E).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit).ne_zero
  refine diagonal_transvection_induction_of_det_ne_zero
    (fun A => ∀ u : G E, (u : M E) = A → modularCharacter u = 1) _ h
    (fun _ _ _ hu => onDiag hu) ?_ ?_ g rfl
  · intro t u hu
    have h3 : u^3 = 1 := by
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, hu, hc]
      rfl
    apply ofCube
    intro x
    rw [h3,mul_one,one_mul]
  · intro A B ha hb ia ib u hu
    let x : G E := GeneralLinearGroup.mkOfDetNeZero A ha
    let y : G E := GeneralLinearGroup.mkOfDetNeZero B hb
    have e : u = x * y := Units.ext hu
    rw [e,map_mul,ia x rfl, ib y rfl,mul_one]

omit [ProperSpace E] in
theorem right [SecondCountableTopology (G E)] [MeasurableSpace (G E)] [BorelSpace (G E)]
    (hc : ∀ t : TransvectionStruct D E, t.toMatrix ^ 3 = 1)
    (μ : Measure (G E)) [μ.IsHaarMeasure] (g : G E) :
    Measure.map (fun x => x*g) μ = μ := by
  have e : modularCharacterFun g = 1 := trivialChar hc g
  rw [map_right_mul_eq_modularCharacterFun_smul, e, one_smul]

end Invariance
end FlagGroup
end

/-!
# The Jacobian of triangular change of frames

Both sides of the transformation law can be read off from one family of
matrices. Ordering the row index increasingly and the column index decreasingly
triangularizes them all, in any dimension.
-/

noncomputable section

namespace FlagUpper

open Matrix Finset OrbitFlags

variable {a : ℕ} {F : Type} [Field F]

abbrev Jx (a : ℕ) := {p : Fin a × Fin a // p.1 ≤ p.2}
abbrev H (a : ℕ) (F : Type) := Jx a → F

def mat (u : H a F) : M a F :=
  fun i j => if h : i ≤ j then u ⟨(i,j),h⟩ else 0

def read (A : M a F) : H a F := fun i => A i.val.1 i.val.2

def Tri (A : M a F) : Prop := ∀ i j, j < i → A i j = 0

theorem read_mat (u : H a F) : read (mat u) = u := by
  funext i
  exact dite_eq_left i.property

theorem mat_read {A : M a F} (h : Tri A) : mat (read A) = A := by
  ext i j
  by_cases p : i ≤ j
  · exact dite_eq_left p
  · simp [mat, p, h _ _ (not_le.mp p)]

theorem tri_mat (u : H a F) : Tri (mat u) :=
  fun _ _ h => dite_eq_right (not_le.mpr h)

theorem Tri.mul {A B : M a F} (h : Tri A) (k : Tri B) : Tri (A * B) :=
  Matrix.BlockTriangular.mul (b := id) h k

theorem tri_one : Tri (1 : M a F) :=
  fun _ _ h => Matrix.one_apply_ne h.ne'

theorem Tri.diag {A B : M a F} (h : Tri A) (k : Tri B) (i : Fin a) :
    (A*B) i i = A i i * B i i := by
  rw [Matrix.mul_apply, sum_eq_single i]
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with e|e
    · rw [h _ _ e,zero_mul]
    · rw [k _ _ e,mul_zero]
  · simp

theorem diag_inv {b : (M a F)ˣ} (h : Upper b) (k : Upper b⁻¹) (i : Fin a) :
    (b : M a F) i i * (↑b⁻¹ : M a F) i i = 1 := by
  rw [← Tri.diag h k, Units.mul_inv,Matrix.one_apply_eq]

def two {P : Fin a × Fin a → Prop} (B C : M a F) : Matrix (Subtype P) (Subtype P) F :=
  fun i j => B i.val.1 j.val.1 * C j.val.2 i.val.2

theorem two_det {P : Fin a × Fin a → Prop} [DecidablePred P]
    {B C : M a F} (h : Tri B) (k : Tri C) :
    (two (P := P) B C).det = ∏ i : Subtype P, B i.val.1 i.val.1 * C i.val.2 i.val.2 := by
  let key (i : Subtype P) : Lex (Fin a × (Fin a)ᵒᵈ) :=
    toLex (i.val.1, OrderDual.toDual i.val.2)
  have hi : Function.Injective key := by
    intro i j hij
    have e : (i.val.1, OrderDual.toDual i.val.2) =
        (j.val.1, OrderDual.toDual j.val.2) := congrArg ofLex hij
    exact Subtype.ext (Prod.ext (congrArg Prod.fst e) (congrArg Prod.snd e))
  let : LinearOrder (Subtype P) := LinearOrder.lift' key hi
  apply Matrix.det_of_isUpperTriangular
  intro i j hij
  change key j < key i at hij
  rcases Prod.Lex.lt_iff.mp hij with e|⟨_, e⟩
  · exact mul_eq_zero_of_left (h _ _ e) _
  · exact mul_eq_zero_of_right _ (k _ _ e)

theorem elementary (i : I a) :
    up (Pi.single i (1 : F)) = Matrix.single i.val.1 i.val.2 1 := by
  ext j k
  rw [up,Matrix.single_apply]
  by_cases h : j < k
  · rw [dite_eq_left h,Pi.single_apply]
    simp [Subtype.ext_iff, Prod.ext_iff,eq_comm]
  · rw [dite_eq_right h,ite_eq_right]
    rintro ⟨rfl,rfl⟩
    exact h i.property

theorem lower (b : (M a F)ˣ) :
    L b = (two (↑b⁻¹ : M a F) (b : M a F))ᵀ := by
  ext i j
  rw [L, ad, elementary, Matrix.transpose_single, Matrix.mul_apply,
    sum_eq_single j.val.1]
  · rw [Matrix.mul_single_apply_same,mul_one,mul_comm]
    rfl
  · intro k _ hk
    rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hk,zero_mul]
  · simp

theorem sumWeak (f : Fin a → Fin a → F) (h : ∀ i j, j < i → f i j = 0) :
    ∑ i, ∑ j, f i j = ∑ t : Jx a, f t.val.1 t.val.2 := by
  have e := Fintype.sum_subtype_add_sum_subtype
    (fun p : Fin a × Fin a => p.1 ≤ p.2) (fun p => f p.1 p.2)
  rw [Fintype.sum_prod_type] at e
  have hz : ∑ t : {p : Fin a × Fin a // ¬p.1 ≤ p.2}, f t.val.1 t.val.2 = 0 :=
    sum_eq_zero fun t _ => h _ _ (not_le.mp t.property)
  rw [hz, add_zero] at e
  exact e.symm

def both (B C : M a F) : Matrix (Jx a) (Jx a) F := two B C

theorem both_apply {B C : M a F} (h : Tri B) (k : Tri C) (u : H a F) :
    mat ((both B C).mulVec u) = B * mat u * C := by
  rw [← mat_read ((h.mul (tri_mat u)).mul k)]
  apply congrArg mat
  funext i
  rw [read,mul_assoc,Matrix.mul_apply]
  simp only [Matrix.mul_apply, Finset.mul_sum]
  rw [sumWeak (fun r s => B i.val.1 r * (mat u r s * C s i.val.2))
    (fun r s e => by rw [tri_mat u r s e,zero_mul,mul_zero])]
  apply sum_congr rfl
  intro j _
  change B i.val.1 j.val.1 * C j.val.2 i.val.2 * u j =
    B i.val.1 j.val.1 * (mat u j.val.1 j.val.2 * C j.val.2 i.val.2)
  rw [show mat u j.val.1 j.val.2 = u j from congrFun (read_mat u) j,
    mul_assoc,mul_comm (u j)]

def left (B : M a F) := ∏ i : Jx a, B i.val.1 i.val.1
def right (B : M a F) := ∏ i : Jx a, B i.val.2 i.val.2

theorem both_det {B C : M a F} (h : Tri B) (k : Tri C) :
    (both B C).det = left B * right C :=
  (two_det h k).trans Finset.prod_mul_distrib

theorem left_one : left (1 : M a F) = 1 := by simp [left]
theorem right_one : right (1 : M a F) = 1 := by simp [right]

theorem left_mul {B C : M a F} (h : Tri B) (k : Tri C) :
    left (B*C) = left B * left C := by
  simp only [left,Tri.diag h k,prod_mul_distrib]

theorem right_mul {B C : M a F} (h : Tri B) (k : Tri C) :
    right (B*C) = right B * right C := by
  simp only [right,Tri.diag h k,prod_mul_distrib]

theorem splitProd (f : Fin a → Fin a → F) :
    (∏ i : Jx a, f i.val.1 i.val.2) = (∏ i : I a, f i.val.1 i.val.2) * ∏ i, f i i := by
  let z : I a ⊕ Fin a → Jx a :=
    Sum.elim (fun i => ⟨i.val,i.property.le⟩) (fun i => ⟨(i,i),le_rfl⟩)
  have hz : Function.Bijective z := by
    constructor
    · rintro (i|i) (j|j) e
      · exact congrArg Sum.inl (Subtype.ext (congrArg (fun t : Jx a => t.val) e))
      · have h : i.val = (j,j) := congrArg Subtype.val e
        have t := i.property
        simp [h] at t
      · have h : j.val = (i,i) := congrArg Subtype.val e.symm
        have t := j.property
        simp [h] at t
      · exact congrArg Sum.inr (congrArg (fun p : Jx a => p.val.1) e)
    · rintro ⟨⟨i,j⟩,e⟩
      change i ≤ j at e
      rcases e.eq_or_lt with rfl|h
      · exact ⟨Sum.inr i,rfl⟩
      · exact ⟨Sum.inl ⟨(i,j),h⟩,rfl⟩
  rw [← Fintype.prod_bijective z hz (fun w => f (z w).val.1 (z w).val.2)
    (fun i => f i.val.1 i.val.2) (fun _ => rfl),Fintype.prod_sum_type]
  rfl

theorem ratio {b : (M a F)ˣ} (h : Upper b) (k : Upper b⁻¹) :
    (L b).det = left (↑b⁻¹ : M a F) * right (b : M a F) := by
  rw [lower,det_transpose,two_det k h, left,right, ← prod_mul_distrib,
    splitProd (fun i j => (↑b⁻¹ : M a F) i i * (b : M a F) j j)]
  have ht : (∏ i, (↑b⁻¹ : M a F) i i * (b : M a F) i i) = 1 := by
    apply prod_eq_one
    intro i _
    rw [mul_comm,diag_inv h k]
  rw [ht,mul_one]

theorem leftInv {b : (M a F)ˣ} (h : Upper b) (k : Upper b⁻¹) :
    left (↑b⁻¹ : M a F) * left (b : M a F) = 1 := by
  rw [← left_mul k h,Units.inv_mul,left_one]

theorem rightInv {b : (M a F)ˣ} (h : Upper b) (k : Upper b⁻¹) :
    right (↑b⁻¹ : M a F) * right (b : M a F) = 1 := by
  rw [← right_mul k h,Units.inv_mul,right_one]

theorem left_ne {b : (M a F)ˣ} (h : Upper b) (k : Upper b⁻¹) :
    left (b : M a F) ≠ 0 := right_ne_zero_of_mul_eq_one (leftInv h k)

theorem right_ne {b : (M a F)ˣ} (h : Upper b) (k : Upper b⁻¹) :
    right (b : M a F) ≠ 0 := right_ne_zero_of_mul_eq_one (rightInv h k)

end FlagUpper

namespace FlagUpper

open Matrix Finset OrbitFlags

variable {a : ℕ} {F : Type} [NontriviallyNormedField F]

theorem cont_mat : Continuous (mat (a := a) (F := F)) := by
  apply continuous_matrix
  intro i j
  by_cases h : i ≤ j
  · simp only [mat,dite_eq_left h]
    exact continuous_apply _
  · simp only [mat,dite_eq_right h]
    exact continuous_const

theorem cont_read : Continuous (read (a := a) (F := F)) := by
  apply continuous_pi
  intro i
  unfold read
  fun_prop

theorem cont_left : Continuous (left (a := a) (F := F)) := by unfold left; fun_prop
theorem cont_right : Continuous (right (a := a) (F := F)) := by unfold right; fun_prop

def box (a : ℕ) (F : Type) [NontriviallyNormedField F] : Set (M a F) :=
  {A | ∀ i j, ‖A i j‖ ≤ 1}

def small (a : ℕ) (F : Type) [NontriviallyNormedField F] : Set (M a F)ˣ :=
  {g | (g : M a F) ∈ box a F ∧ (↑g⁻¹ : M a F) ∈ box a F}

def good (a : ℕ) (F : Type) [NontriviallyNormedField F] : Set (M a F) :=
  Units.val '' small a F

def patch (a : ℕ) (F : Type) [NontriviallyNormedField F] : Set (H a F) :=
  mat ⁻¹' good a F

theorem in_good (g : (M a F)ˣ) : (g : M a F) ∈ good a F ↔ g ∈ small a F :=
  show g ∈ Units.val ⁻¹' (Units.val '' small a F) ↔ _ by
    rw [Set.preimage_image_eq _ Units.val_injective]

theorem good_inv (g : (M a F)ˣ) :
    (↑g⁻¹ : M a F) ∈ good a F ↔ (g : M a F) ∈ good a F := by
  simp only [in_good, small, Set.mem_ofPred_eq,inv_inv, and_comm]

theorem box_one : (1 : M a F) ∈ box a F := by
  intro i j
  rw [Matrix.one_apply]
  split <;> simp

theorem good_one : (1 : M a F) ∈ good a F := by
  apply (in_good (1 : (M a F)ˣ)).mpr
  exact ⟨box_one,by rw [inv_one]; exact box_one⟩

theorem compact_box [ProperSpace F] : IsCompact (box a F) := by
  let B : Set (Fin a → Fin a → F) :=
    Set.univ.pi (fun _ => Set.univ.pi (fun _ => Metric.closedBall 0 1))
  have e : box a F = B := by
    ext x
    constructor
    · intro h i _ j _
      exact Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact h i j)
    · intro h i j
      simpa using h i (Set.mem_univ _) j (Set.mem_univ _)
  rw [e]
  exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _

theorem compact_small [ProperSpace F] : IsCompact (small a F) := by
  let e : M a F ≃ₜ (M a F)ᵐᵒᵖ := MulOpposite.opHomeomorph
  have h : small a F =
      Units.embedProduct (M a F) ⁻¹' (box a F ×ˢ (e '' box a F)) := by
    ext x
    change (_ ∧ _) ↔ ((x : M a F) ∈ box a F ∧ e (↑x⁻¹ : M a F) ∈ e '' box a F)
    rw [e.injective.mem_set_image]
  rw [h]
  exact Units.isClosedEmbedding_embedProduct.isCompact_preimage
    (compact_box.prod (compact_box.image e.continuous))

theorem compact_good [ProperSpace F] : IsCompact (good a F) :=
  compact_small.image Units.continuous_val

theorem compact_patch [ProperSpace F] : IsCompact (patch a F) := by
  have c : IsClosed (patch a F) := compact_good.isClosed.preimage cont_mat
  exact (compact_good.image cont_read).of_isClosed_subset c
    fun x hx => ⟨mat x,hx,read_mat x⟩

theorem open_box [IsUltrametricDist F] : IsOpen (box a F) := by
  have e : box a F = ⋂ i, ⋂ j, (fun A : M a F => A i j) ⁻¹'
      Metric.closedBall 0 1 := by
    ext x
    simp [box,Metric.mem_closedBall]
  rw [e]
  exact isOpen_iInter_of_finite fun _ => isOpen_iInter_of_finite fun _ =>
    (IsUltrametricDist.isOpen_closedBall _ one_ne_zero).preimage (by fun_prop)

theorem open_good [IsUltrametricDist F] : IsOpen (good a F) := by
  have hg (A : M a F) : A ∈ good a F ↔
      A.det ≠ 0 ∧ A ∈ box a F ∧ A⁻¹ ∈ box a F := by
    constructor
    · rintro ⟨g,⟨h,k⟩,rfl⟩
      rw [Matrix.inv_eq_left_inv g.inv_mul]
      exact ⟨((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit).ne_zero,h,k⟩
    · rintro ⟨hd,h,k⟩
      let u : (M a F)ˣ := GeneralLinearGroup.mkOfDetNeZero A hd
      rw [show A⁻¹ = (↑u⁻¹ : M a F) from Matrix.inv_eq_left_inv u.inv_mul] at k
      exact ⟨u,⟨h,k⟩,rfl⟩
  apply isOpen_iff_mem_nhds.mpr
  intro A hA
  obtain ⟨hd,h,k⟩ := (hg A).mp hA
  have hi : ContinuousAt Inv.inv A := by
    apply continuousAt_matrix_inv
    rw [show (Ring.inverse : F → F) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ hd
  have d : Continuous (fun Z : M a F => Z.det) := continuous_id.matrix_det
  filter_upwards [d.continuousAt.eventually_ne hd, open_box.mem_nhds h,
    hi.preimage_mem_nhds (open_box.mem_nhds k)] with Z hz h1 h2
  exact (hg Z).mpr ⟨hz,h1,h2⟩

theorem open_patch [IsUltrametricDist F] : IsOpen (patch a F) :=
  open_good.preimage cont_mat

theorem patch_ne : (patch a F).Nonempty :=
  ⟨read 1,show mat (read 1 : H a F) ∈ good a F by rw [mat_read tri_one]; exact good_one⟩

theorem good_unit {A : M a F} (h : A ∈ good a F) : IsUnit A := by
  obtain ⟨u,_,rfl⟩ := h
  exact u.isUnit

theorem diag_norm {b : (M a F)ˣ} (h : Upper b) (k : Upper b⁻¹)
    (e : (b : M a F) ∈ good a F) (i : Fin a) : ‖(b : M a F) i i‖ = 1 := by
  obtain ⟨f,t⟩ := (in_good b).mp e
  refine le_antisymm (f i i) ?_
  have p := mul_le_mul_of_nonneg_left (t i i) (norm_nonneg ((b : M a F) i i))
  rwa [← norm_mul, diag_inv h k, norm_one,mul_one] at p

theorem left_norm {b : (M a F)ˣ} (h : Upper b) (k : Upper b⁻¹)
    (e : (b : M a F) ∈ good a F) : ‖left (b : M a F)‖ = 1 := by
  rw [left,norm_prod]
  exact prod_eq_one fun _ _ => diag_norm h k e _

theorem right_norm {b : (M a F)ˣ} (h : Upper b) (k : Upper b⁻¹)
    (e : (b : M a F) ∈ good a F) : ‖right (b : M a F)‖ = 1 := by
  rw [right,norm_prod]
  exact prod_eq_one fun _ _ => diag_norm h k e _

end FlagUpper
end

/-!
# Integrating on a compact choice of flags

We use two equal iterated integrals. With A and C the triangular remainders
of z and gz, one tests C and Ah on one side and A and hC⁻¹ on the other.
The equality uses only the right translation z ↦ zh, inverse symmetry
of the test set, and Tonelli. The additive Jacobians of the two tests
yield the required base law without assuming a quotient measure formula.
-/

noncomputable section

namespace FlagBalance

open MeasureTheory OrbitFlags FlagUpper
open scoped ENNReal

variable {a : ℕ} {F : Type} [NontriviallyNormedField F]

def w (A : M a F) : ℝ≥0∞ := (good a F).indicator 1 A
def j (x : F) := ENNReal.ofReal (‖x‖⁻¹)

theorem w_yes {A : M a F} (h : A ∈ good a F) : w A = 1 :=
  Set.indicator_of_mem h _

theorem w_no {A : M a F} (h : A ∉ good a F) : w A = 0 :=
  Set.indicator_of_notMem h _

theorem w_sym (b : (M a F)ˣ) : w (↑b⁻¹ : M a F) = w (b : M a F) := by
  by_cases h : (b : M a F) ∈ good a F
  · rw [w_yes h,w_yes ((good_inv _).mpr h)]
  · rw [w_no h,w_no (mt (good_inv _).mp h)]

theorem w_pre {Y : Type} (A : Y → M a F) :
    (fun y => w (A y)) = (A ⁻¹' good a F).indicator 1 := by
  funext y
  by_cases h : A y ∈ good a F
  · rw [w_yes h, Set.indicator_of_mem (show y ∈ A ⁻¹' good a F from h)]
    rfl
  · rw [w_no h, Set.indicator_of_notMem (show y ∉ A ⁻¹' good a F from h)]

theorem j_mul (s t : F) : j (s*t) = j s * j t := by
  rw [j,norm_mul, mul_inv, ENNReal.ofReal_mul (inv_nonneg.mpr (norm_nonneg _))]
  rfl

theorem cancel_left {b d : (M a F)ˣ} (h : Upper b) (k : Upper b⁻¹)
    (p : Upper d) (q : Upper d⁻¹) :
    j (left (b : M a F)) * w (↑(b*d) : M a F) * j (left (d : M a F)) =
      w (↑(b*d) : M a F) := by
  by_cases e : (↑(b*d) : M a F) ∈ good a F
  · rw [w_yes e, mul_one, ← j_mul, ← left_mul h p]
    have t : Upper ((b*d)⁻¹) := by
      rw [mul_inv_rev]
      exact Tri.mul q k
    rw [j, ← Units.val_mul, left_norm (b := b*d) (Tri.mul h p) t e]
    simp
  · rw [w_no e,mul_zero,zero_mul]

theorem cancel_right {b d : (M a F)ˣ} (h : Upper b) (k : Upper b⁻¹)
    (p : Upper d) (q : Upper d⁻¹) :
    j (left (b : M a F)) * w (d : M a F) * j (right (↑(b*d)⁻¹ : M a F)) =
      ENNReal.ofReal ‖(L b).det‖ * w (d : M a F) := by
  by_cases e : (d : M a F) ∈ good a F
  · have u : Upper ((b*d)⁻¹) := by
      rw [mul_inv_rev]
      exact Tri.mul q k
    have hr := inv_eq_of_mul_eq_one_right (rightInv (b := b*d) (Tri.mul h p) u)
    have hl := inv_eq_of_mul_eq_one_left (leftInv h k)
    rw [w_yes e, mul_one,mul_one,j,j, ← norm_inv, ← norm_inv, hr,
      hl,ratio h k,Units.val_mul,right_mul h p,norm_mul (right _),right_norm p q e,
      mul_one,norm_mul,ENNReal.ofReal_mul (norm_nonneg _)]
  · rw [w_no e,mul_zero,zero_mul,mul_zero]

variable [IsUltrametricDist F]

theorem w_meas {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {A : Y → M a F} (h : Continuous A) : Measurable fun y => w (A y) := by
  rw [w_pre]
  exact measurable_one.indicator (open_good.preimage h).measurableSet

variable [MeasurableSpace (H a F)] [BorelSpace (H a F)]

def LinLaw (m : Measure (H a F)) : Prop :=
  ∀ T : Matrix (Jx a) (Jx a) F, T.det ≠ 0 → Measure.map T.mulVec m = j T.det • m

theorem testIntegral {m : Measure (H a F)} (hm : LinLaw m)
    {B C : M a F} (h : Tri B) (k : Tri C) (hb : left B ≠ 0) (hc : right C ≠ 0) :
    (∫⁻ u, w (B * mat u * C) ∂m) = j (left B * right C) * m (patch a F) := by
  have c : Continuous (both B C).mulVec := continuous_const.matrix_mulVec continuous_id
  have e : (both B C).det ≠ 0 := by rw [both_det h k]; exact mul_ne_zero hb hc
  have eq : (fun u => B * mat u * C) ⁻¹' good a F =
      (both B C).mulVec ⁻¹' patch a F := by
    ext u
    change _ ∈ good a F ↔ mat ((both B C).mulVec u) ∈ good a F
    rw [both_apply h k]
  rw [w_pre,eq,lintegral_indicator_one (c.measurable open_patch.measurableSet),
    ← Measure.map_apply c.measurable open_patch.measurableSet, hm _ e,
    both_det h k, smul_apply, smul_eq_mul]

theorem colLeft {m : Measure (H a F)} (hm : LinLaw m)
    {b d : (M a F)ˣ} (h : Upper b) (k : Upper b⁻¹)
    (p : Upper d) (q : Upper d⁻¹) (c : ℝ≥0∞) :
    (∫⁻ u, c * j (left (b : M a F)) * w (↑(b*d) : M a F) *
      w ((d : M a F) * mat u) ∂m) =
      c * w (↑(b*d) : M a F) * m (patch a F) := by
  have hi := testIntegral hm p tri_one (left_ne p q) (by rw [right_one]; exact one_ne_zero)
  simp only [mul_one,right_one] at hi
  rw [lintegral_const_mul _ (w_meas (A := fun u => (d : M a F) * mat u)
    (continuous_const.mul cont_mat)),hi,
    ← mul_assoc, mul_assoc c, mul_assoc c, cancel_left h k p q]

theorem colRight {m : Measure (H a F)} (hm : LinLaw m)
    {b d : (M a F)ˣ} (h : Upper b) (k : Upper b⁻¹)
    (p : Upper d) (q : Upper d⁻¹) (c : ℝ≥0∞) :
    (∫⁻ u, c * j (left (b : M a F)) * w (d : M a F) *
      w (mat u * (↑(b*d)⁻¹ : M a F)) ∂m) =
      c * ENNReal.ofReal ‖(L b).det‖ * w (d : M a F) * m (patch a F) := by
  have t : Upper ((b*d)⁻¹) := by
    rw [mul_inv_rev]
    exact Tri.mul q k
  have u : Upper ((b*d)⁻¹)⁻¹ := by
    rw [inv_inv]
    exact Tri.mul h p
  have hi := testIntegral hm tri_one t (by rw [left_one]; exact one_ne_zero)
    (right_ne t u)
  simp only [one_mul,left_one] at hi
  rw [lintegral_const_mul _ (w_meas (A := fun u => mat u * (↑(b*d)⁻¹ : M a F))
    (cont_mat.mul continuous_const)),hi,
    ← mul_assoc, mul_assoc c, mul_assoc c, cancel_right h k p q, ← mul_assoc c]

end FlagBalance

namespace FlagBalance

open MeasureTheory OrbitFlags FlagUpper
open scoped ENNReal

variable {a : ℕ} {F X : Type} [NontriviallyNormedField F] [TopologicalSpace X]

structure Chart (a : ℕ) (F X : Type) [NontriviallyNormedField F] [TopologicalSpace X] where
  π : (M a F)ˣ → X
  s : X → (M a F)ˣ
  cp : Continuous π
  cs : Continuous s
  hs : ∀ x, π (s x) = x
  hp : ∀ g h, π g = π h ↔ Upper (g⁻¹*h)

namespace Chart

variable (r : Chart a F X)

def rem (z : (M a F)ˣ) := (r.s (r.π z))⁻¹ * z
def jump (g z : (M a F)ˣ) := step r.π r.s g (r.π z)

theorem rem_upper (z : (M a F)ˣ) : Upper (r.rem z) ∧ Upper (r.rem z)⁻¹ :=
  upperPair r.π r.s r.hs r.hp z

theorem jump_upper (g z : (M a F)ˣ) : Upper (r.jump g z) ∧ Upper (r.jump g z)⁻¹ :=
  stepUpper r.π r.s r.hs r.hp _ _

theorem cr : Continuous r.rem := (r.cs.comp r.cp).inv.mul continuous_id

theorem ca (g : (M a F)ˣ) : Continuous (act r.π r.s g) :=
  r.cp.comp (continuous_const.mul r.cs)

theorem cj (g : (M a F)ˣ) : Continuous (r.jump g) :=
  (((r.cs.comp (r.ca g)).inv.mul continuous_const).mul r.cs).comp r.cp

theorem right_proj (z : (M a F)ˣ) {u : (M a F)ˣ} (hu : Upper u) :
    r.π (z*u) = r.π z := by
  symm
  rw [r.hp, inv_mul_cancel_left]
  exact hu

theorem right_rem (z : (M a F)ˣ) {u : (M a F)ˣ} (hu : Upper u) :
    r.rem (z*u) = r.rem z * u := by
  rw [rem, r.right_proj z hu, rem, mul_assoc]

theorem left_proj (g z : (M a F)ˣ) :
    r.π (g*z) = act r.π r.s g (r.π z) := by
  symm
  rw [act, r.hp, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  exact (r.rem_upper z).1

theorem factor (g z : (M a F)ˣ) : r.rem (g*z) = r.jump g z * r.rem z := by
  rw [rem, r.left_proj, jump,step, rem]
  group

def src (g : (M a F)ˣ) (D : X → ℝ≥0∞) (z : (M a F)ˣ) (u : H a F) : ℝ≥0∞ :=
  D (r.π z) * w (↑(r.rem (g*z)) : M a F) * w ((r.rem z : M a F) * mat u)

def dst (g : (M a F)ˣ) (D : X → ℝ≥0∞) (z : (M a F)ˣ) (u : H a F) : ℝ≥0∞ :=
  D (r.π z) * w (r.rem z : M a F) * w (mat u * (↑(r.rem (g*z))⁻¹ : M a F))

theorem translate (g z : (M a F)ˣ) (D : X → ℝ≥0∞) (u : H a F)
    (t : (M a F)ˣ) (ht : (t : M a F) = mat u) :
    r.src g D z u = r.dst g D (z*t) u := by
  have hp : Upper t := by
    change Tri (t : M a F)
    rw [ht]
    exact tri_mat u
  rw [src,dst,r.right_proj z hp,r.right_rem z hp,← mul_assoc g,r.right_rem _ hp,
    mul_inv_rev,← ht, ← Units.val_mul, ← Units.val_mul, mul_inv_cancel_left, w_sym]
  ac_rfl

theorem singular (g z : (M a F)ˣ) (D : X → ℝ≥0∞) (u : H a F)
    (hu : ¬IsUnit (mat u)) : r.src g D z u = r.dst g D z u := by
  have l : (r.rem z : M a F) * mat u ∉ good a F := by
    intro h
    apply hu
    rw [Matrix.isUnit_iff_isUnit_det]
    have hh := (Matrix.isUnit_iff_isUnit_det _).mp (good_unit h)
    rw [Matrix.det_mul] at hh
    exact isUnit_of_mul_isUnit_right hh
  have v : mat u * (↑(r.rem (g*z))⁻¹ : M a F) ∉ good a F := by
    intro h
    apply hu
    rw [Matrix.isUnit_iff_isUnit_det]
    have hh := (Matrix.isUnit_iff_isUnit_det _).mp (good_unit h)
    rw [Matrix.det_mul] at hh
    exact isUnit_of_mul_isUnit_left hh
  rw [src,dst,w_no l, w_no v,mul_zero,mul_zero]

variable [IsUltrametricDist F] [MeasurableSpace X] [BorelSpace X]
  [MeasurableSpace (M a F)ˣ] [BorelSpace (M a F)ˣ]
  [MeasurableSpace (H a F)] [BorelSpace (H a F)] [ProperSpace F]

theorem src_meas (g : (M a F)ˣ) {D : X → ℝ≥0∞} (hd : Measurable D) :
    Measurable (Function.uncurry (r.src g D)) := by
  have h := r.cr
  unfold Function.uncurry src
  apply Measurable.mul
  · exact ((hd.comp r.cp.measurable).comp measurable_fst).mul (w_meas (by fun_prop))
  · apply w_meas
    exact (Units.continuous_val.comp (h.comp continuous_fst)).mul (cont_mat.comp continuous_snd)

theorem dst_meas (g : (M a F)ˣ) {D : X → ℝ≥0∞} (hd : Measurable D) :
    Measurable (Function.uncurry (r.dst g D)) := by
  have h := r.cr
  unfold Function.uncurry dst
  apply Measurable.mul
  · exact ((hd.comp r.cp.measurable).comp measurable_fst).mul (w_meas (by fun_prop))
  · apply w_meas
    exact (cont_mat.comp continuous_snd).mul
      (Units.continuous_val.comp (h.comp (continuous_const.mul continuous_fst)).inv)

def Bilateral (ν : Measure (M a F)ˣ) : Prop :=
  ∀ t : (M a F)ˣ, Measure.map (fun z => z*t) ν = ν

theorem exchange (ν : Measure (M a F)ˣ) [SFinite ν] (hr : Bilateral ν)
    (m : Measure (H a F)) [SFinite m]
    (g : (M a F)ˣ) {D : X → ℝ≥0∞} (hd : Measurable D) :
    (∫⁻ z, ∫⁻ u, r.src g D z u ∂m ∂ν) = ∫⁻ z, ∫⁻ u, r.dst g D z u ∂m ∂ν := by
  rw [lintegral_lintegral_swap (r.src_meas g hd).aemeasurable,
    lintegral_lintegral_swap (r.dst_meas g hd).aemeasurable]
  apply lintegral_congr
  intro u
  by_cases hu : IsUnit (mat u)
  · obtain ⟨t,ht⟩ := hu
    have f : Measurable (fun z => r.dst g D z u) :=
      (r.dst_meas g hd).comp measurable_prodMk_right
    calc
      _ = ∫⁻ z, r.dst g D (z*t) u ∂ν := lintegral_congr fun z => r.translate g z D u t ht
      _ = ∫⁻ z, r.dst g D z u ∂Measure.map (fun z => z*t) ν :=
        (lintegral_map f (continuous_id.mul continuous_const).measurable).symm
      _ = _ := by rw [hr t]
  · exact lintegral_congr fun z => r.singular g z D u hu

def domain : Set (M a F)ˣ := {z | (r.rem z : M a F) ∈ good a F}

def base (ν : Measure (M a F)ˣ) : Measure X :=
  Measure.map r.π (ν.restrict r.domain)

def pull (f : X → ℝ≥0∞) (z : (M a F)ˣ) := f (r.π z) * w (r.rem z : M a F)

omit [ProperSpace F] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace (M a F)ˣ] [BorelSpace (M a F)ˣ]
    [MeasurableSpace (H a F)] [BorelSpace (H a F)] in
theorem open_domain : IsOpen r.domain :=
  open_good.preimage (Units.continuous_val.comp r.cr)

omit [ProperSpace F] [MeasurableSpace (H a F)] [BorelSpace (H a F)] in
theorem pull_meas {f : X → ℝ≥0∞} (hf : Measurable f) : Measurable (r.pull f) :=
  (hf.comp r.cp.measurable).mul (w_meas (Units.continuous_val.comp r.cr))

omit [ProperSpace F] [MeasurableSpace (H a F)] [BorelSpace (H a F)] in
theorem base_integral (ν : Measure (M a F)ˣ) {f : X → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x ∂r.base ν) = ∫⁻ z, r.pull f z ∂ν := by
  rw [base,lintegral_map hf r.cp.measurable,
    ← lintegral_indicator r.open_domain.measurableSet]
  apply lintegral_congr
  intro z
  by_cases hz : z ∈ r.domain
  · rw [Set.indicator_of_mem hz,pull,w_yes hz,mul_one]
  · rw [Set.indicator_of_notMem hz,pull,w_no hz,mul_zero]

omit [MeasurableSpace (H a F)] [BorelSpace (H a F)] [IsUltrametricDist F] in
theorem finite [CompactSpace X] (ν : Measure (M a F)ˣ) [IsFiniteMeasureOnCompacts ν] :
    r.base ν Set.univ < ⊤ := by
  rw [base,Measure.map_apply r.cp.measurable MeasurableSet.univ,Set.preimage_univ,
    Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
  have c := ((isCompact_univ (X := X)).image r.cs).mul (compact_small (a := a) (F := F))
  refine (measure_mono ?_).trans_lt (c.measure_lt_top (μ := ν))
  intro z hz
  exact ⟨r.s (r.π z),⟨_,Set.mem_univ _,rfl⟩,r.rem z,(in_good _).mp hz,
    mul_inv_cancel_left _ _⟩

omit [MeasurableSpace (H a F)] [BorelSpace (H a F)] [ProperSpace F] in
theorem positive (ν : Measure (M a F)ˣ) [ν.IsOpenPosMeasure]
    (A : Set X) (ha : IsOpen A) (hn : A.Nonempty) : 0 < r.base ν A := by
  rw [base,Measure.map_apply r.cp.measurable ha.measurableSet,
    Measure.restrict_apply (ha.preimage r.cp).measurableSet]
  apply ((ha.preimage r.cp).inter r.open_domain).measure_pos ν
  obtain ⟨x,hx⟩ := hn
  refine ⟨r.s x, Set.mem_preimage.mpr (by rwa [r.hs]), ?_⟩
  change (r.rem (r.s x) : M a F) ∈ good a F
  rw [rem, r.hs, inv_mul_cancel,Units.val_one]
  exact good_one

theorem law (ν : Measure (M a F)ˣ) [ν.IsHaarMeasure] [SFinite ν] (hr : Bilateral ν)
    (m : Measure (H a F)) [m.IsAddHaarMeasure] (hm : LinLaw m) :
    BaseLaw r.π r.s (r.base ν) := by
  intro g f hf
  let b := step r.π r.s g
  have cb : Continuous b :=
    ((r.cs.comp (r.ca g)).inv.mul continuous_const).mul r.cs
  let D (x : X) := f (act r.π r.s g x) * j (left (b x : M a F))
  let E (x : X) := f (act r.π r.s g x) * ENNReal.ofReal ‖(L (b x)).det‖
  have hd : Measurable D := by
    have h := cont_left.comp (Units.continuous_val.comp cb)
    exact (hf.comp (r.ca g).measurable).mul h.norm.measurable.inv.ennreal_ofReal
  have he : Measurable E := by
    have h : Continuous (fun x => (L (b x)).det) := by
      apply Continuous.matrix_det
      apply continuous_matrix
      intro i k
      unfold L ad
      fun_prop
    exact (hf.comp (r.ca g).measurable).mul h.norm.measurable.ennreal_ofReal
  have hs (z : (M a F)ˣ) :
      (∫⁻ u, r.src g D z u ∂m) = r.pull f (g*z) * m (patch a F) := by
    obtain ⟨l,k⟩ := r.jump_upper g z
    obtain ⟨p,q⟩ := r.rem_upper z
    unfold src pull
    rw [r.factor, r.left_proj]
    exact colLeft hm l k p q _
  have ht (z : (M a F)ˣ) :
      (∫⁻ u, r.dst g D z u ∂m) = r.pull E z * m (patch a F) := by
    obtain ⟨l,k⟩ := r.jump_upper g z
    obtain ⟨p,q⟩ := r.rem_upper z
    unfold dst pull
    rw [r.factor]
    exact colRight hm l k p q _
  have e := r.exchange ν hr m g hd
  simp_rw [hs,ht] at e
  have cg : Measurable (fun z => g*z) := (continuous_const.mul continuous_id).measurable
  rw [lintegral_mul_const (f := fun z => r.pull f (g*z)) _ ((r.pull_meas hf).comp cg),
    lintegral_mul_const _ (r.pull_meas he),
    ← lintegral_map (r.pull_meas hf) cg,
    (measurePreserving_mul_left ν g).map_eq] at e
  change (∫⁻ x, E x ∂r.base ν) = _
  rw [r.base_integral ν he,r.base_integral ν hf]
  exact (ENNReal.mul_left_inj (open_patch.measure_pos m patch_ne).ne'
    compact_patch.measure_lt_top.ne).mp e.symm

end Chart
end FlagBalance
end

noncomputable section

namespace FlagWitness

open MeasureTheory OrbitFlags FlagUpper FlagBalance
open scoped ENNReal

def Scaled (E : Type) [NontriviallyNormedField E] : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι],
    letI : MeasurableSpace (ι → E) := borel (ι → E)
    ∃ m : Measure (ι → E), m.IsAddHaarMeasure ∧
      ∀ T : Matrix ι ι E, T.det ≠ 0 →
        Measure.map T.mulVec m = ENNReal.ofReal (‖T.det‖⁻¹) • m

open scoped FlagField Valued in
theorem realised :
    ∃ (E : Type) (_ : NontriviallyNormedField E) (_ : ProperSpace E)
      (_ : IsUltrametricDist E) (_ : CharP E 3), Scaled E :=
  ⟨FlagField.F, inferInstance, inferInstance, inferInstance, FlagField.ternaryChar,
    fun ι _ _ => FlagField.model ι⟩

abbrev Space (E : Type) [NontriviallyNormedField E] := FlagSection.X E

variable {E : Type} [NontriviallyNormedField E] [ProperSpace E]
  [IsUltrametricDist E] [CharP E 3]

theorem supply (h : Scaled E) :
    letI : MeasurableSpace (Space E) := borel (Space E)
    letI : MeasurableSpace (U 3 E) := borel (U 3 E)
    ∃ (v : Measure (Space E)) (m : Measure (U 3 E)),
      v Set.univ < ⊤ ∧ (∀ A : Set (Space E), IsOpen A → A.Nonempty → 0 < v A) ∧
      m.IsAddHaarMeasure ∧ Law m ∧ BaseLaw FlagSection.proj FlagSection.lift v := by
  let : CompactSpace (Space E) := FlagSection.compactFlags
  let : MeasurableSpace (Space E) := borel (Space E)
  let : BorelSpace (Space E) := ⟨rfl⟩
  let : MeasurableSpace (U 3 E) := borel (U 3 E)
  let : MeasurableSpace (H 3 E) := borel (H 3 E)
  let : BorelSpace (H 3 E) := ⟨rfl⟩
  let : MeasurableSpace (M 3 E)ˣ := borel (M 3 E)ˣ
  let : BorelSpace (M 3 E)ˣ := ⟨rfl⟩
  let : LocallyCompactSpace (M 3 E)ˣ := FlagGroup.lc
  let : SecondCountableTopology (M 3 E)ˣ := FlagGroup.countable
  let r : Chart 3 E (Space E) := ⟨FlagSection.proj,FlagSection.lift,
    FlagSection.proj_cont,FlagSection.lift_cont,FlagSection.section_eq,FlagSection.fibres⟩
  let ν : Measure (M 3 E)ˣ := Measure.haar
  have hr : Chart.Bilateral ν := FlagGroup.right FlagChange.cube ν
  obtain ⟨m,hm,tm⟩ := h (I 3)
  obtain ⟨l,hl,tl⟩ := h (Jx 3)
  exact ⟨r.base ν,m,r.finite ν,r.positive ν,hm,tm,r.law ν hr l tl⟩

end FlagWitness
end

theorem Conjectures.Cuts.Refuted0a2132b3ce4f3465c82013a : ¬ (by
  classical
  exact (∀ (F : Type) [NontriviallyNormedField F] [ProperSpace F] [IsUltrametricDist F]
      (a p : ℕ) [Fact p.Prime] [CharP F p], 3 ≤ a → p ∣ a →
    let M := Matrix (Fin a) (Fin a) F
    letI : MeasurableSpace M := borel M
    let I := {ij : Fin a × Fin a // ij.1 < ij.2}
    let U := I → F
    letI : MeasurableSpace U := borel U
    letI : BorelSpace U := ⟨rfl⟩
    let N := a*(a-1)/2
    let J : M := fun i j => if j.val = i.val+1 then 1 else 0
    let Ad := fun (g : Mˣ) (Z : M) => (g : M) * Z * ((g⁻¹ : Mˣ) : M)
    let O := Set.range (fun g => Ad g J)
    let up := fun (x : U) => (fun i j => if h : i < j then x ⟨(i,j),h⟩ else 0 : M)
    let tr := fun (Z : M) i j => Z j i
    let upper := fun g : Mˣ => ∀ i j, j < i → (g : M) i j = 0
    ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
      [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
      (π : Mˣ → X) (s : X → Mˣ),
      Continuous π → Continuous s → (∀ x, π (s x) = x) →
      (∀ g h, π g = π h ↔ upper (g⁻¹*h)) →
    let act := fun (g : Mˣ) x => π (g*s x)
    let b := fun g x => (s (act g x))⁻¹ * g * s x
    let L : Mˣ → X → Matrix I I F := fun g x => (fun (i j : I) =>
      Ad (b g x) (tr (up (Pi.single j 1))) i.val.2 i.val.1 : Matrix I I F)
    let R : Mˣ → X → Matrix I I F := fun g x => (fun (i j : I) =>
      Ad (b g x) (up (Pi.single j 1)) i.val.1 i.val.2 : Matrix I I F)
    let project := fun z : X × U => Ad (s z.1) (up z.2)
    let lowers := fun (x : X) (Z : M) =>
      ∀ i j, j ≤ i → Ad (s x)⁻¹ Z i j = 0
    ∀ (v : MeasureTheory.Measure X) (m : MeasureTheory.Measure U),
      v Set.univ < ⊤ →
      (∀ A : Set X, IsOpen A → A.Nonempty → 0 < v A) →
      m.IsAddHaarMeasure →
      (∀ T : Matrix I I F, T.det ≠ 0 →
        MeasureTheory.Measure.map T.mulVec m = ENNReal.ofReal (‖T.det‖⁻¹) • m) →
      (∀ (g : Mˣ) (f : X → ENNReal), Measurable f →
        MeasureTheory.lintegral v (fun x => f (act g x)*ENNReal.ofReal ‖(L g x).det‖) =
        MeasureTheory.lintegral v f) →
    let μ := MeasureTheory.Measure.map project (v.prod m)
    Fintype.card I = N ∧
    (∀ (x : X) (Z : M), lowers x Z ↔ ∃! u : U, project (x,u) = Z) ∧
    IsClosed {z : X × M | lowers z.1 z.2} ∧
    (∀ (u w : U), Matrix.trace (up u * tr (up w)) = ∑ i, u i*w i) ∧
    (∀ (x : X) (u : U), (project (x,u) ∈ O ↔
      (∀ i : I, i.val.2.val = i.val.1.val+1 → u i ≠ 0))) ∧
    (∀ g x, upper (b g x) ∧
      (L g x).transpose * R g x = 1 ∧
      (L g x).det * (R g x).det = 1 ∧
      ∀ u, project (act g x, (R g x).mulVec u) = Ad g (project (x,u))) ∧
    (∀ K : Set M, IsCompact K → IsCompact (project ⁻¹' K) ∧ μ K < ⊤) ∧
    (∀ g, MeasureTheory.Measure.map
      (fun z : X × U => (act g z.1,(R g z.1).mulVec z.2)) (v.prod m) = v.prod m ∧
      MeasureTheory.Measure.map (Ad g) μ = μ) ∧
    μ Oᶜ = 0 ∧
    (∀ A : Set M, IsOpen A → (A ∩ O).Nonempty → 0 < μ A) ∧
    ∀ c : Fˣ, MeasureTheory.Measure.map (fun Z : M => (c : F) • Z) μ =
      ENNReal.ofReal (‖(c : F)‖ ^ (-(N : ℤ))) • μ)) := by
  classical
  intro claim
  obtain ⟨E,normed,proper,ultra,ternary,scaled⟩ := FlagWitness.realised
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let : CompactSpace (FlagWitness.Space E) := FlagSection.compactFlags
  let : MeasurableSpace (FlagWitness.Space E) := borel (FlagWitness.Space E)
  let : BorelSpace (FlagWitness.Space E) := ⟨rfl⟩
  let : MeasurableSpace (OrbitFlags.U 3 E) := borel (OrbitFlags.U 3 E)
  obtain ⟨v,m,hv,positive,hm,change,base⟩ := FlagWitness.supply scaled
  have bad := claim E 3 3 le_rfl (dvd_refl _)
    (FlagWitness.Space E) FlagSection.proj FlagSection.lift
    FlagSection.proj_cont FlagSection.lift_cont FlagSection.section_eq FlagSection.fibres
    v m hv positive hm change base
  let i : OrbitFlags.I 3 := ⟨(0,1),by decide⟩
  exact OrbitFlags.pointwiseObstruction (F := E) i
    (bad.2.2.2.1 (Pi.single i 1) (Pi.single i 1))
