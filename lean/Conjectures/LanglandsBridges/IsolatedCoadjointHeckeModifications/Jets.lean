import Conjectures.LanglandsBridges.IsolatedCoadjointHeckeModifications.RootWords
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Pi
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.Basic

/- Adapted from rtchou67's WhittakerJetSphericalStratum, Apache-2.0,
https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/c336ed267e9c13f3ab0fc7085cb8d9ea80d6b754/lean/Conjectures/LanglandsBridges/WhittakerJetSphericalStratum
See repository LICENSE. Root and integral splitting lemmas have been
grouped and applied to the full flag problem, with either root sign. -/

noncomputable section
open scoped Classical
namespace WJS.Data
variable {D : Data} {R k : Type} [CommRing R] [Field k]
    [IsDomain R] [CharZero R] {φ : R →+* k}

theorem lower_strict {g : D.Mat R} (hg : D.Lower g) (i j : D.J)
    (hn : φ.mapMatrix g i j ≠ 0) (hne : i ≠ j) : D.ht (D.root i) < D.ht (D.root j) :=
  ((hg.mapped φ 0 (by simp [deg]) i j hn).resolve_left hne).1

theorem lower_vanish {g : D.Mat R} (hg : D.Lower g) (f : D.J → k)
    (hz : ∀ j, D.ht (D.root j) < 0 → Matrix.vecMul f (φ.mapMatrix g) j = 0)
    (j : D.J) (hj : D.ht (D.root j) < 0) : f j = 0 := by
  by_contra hn
  let t := Finset.univ.filter (fun i => D.ht (D.root i) < 0 ∧ f i ≠ 0)
  have ht : t.Nonempty := ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj,hn⟩⟩
  obtain ⟨u,hu,hmin⟩ := Finset.exists_min_image t (fun i => D.ht (D.root i)) ht
  obtain ⟨hl,hne⟩ := (Finset.mem_filter.mp hu).2
  apply hne
  rw [← hz u hl]
  symm
  apply hg.action
  intro v hv h
  have hlt := lower_strict hg v u h hv
  by_contra he
  exact hlt.not_ge (hmin v (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hlt.trans hl,he⟩))

theorem support_flag {g : D.Mat k} (hg : D.Split φ g)
    (f : D.J → k) (hf : ∀ j, f j ≠ 0 ↔ D.ht (D.root j) = 1)
    (h : ∀ j, D.ht (D.root j) < 0 → Matrix.vecMul f g j = 0)
    (i j : D.J) (hi : 0 < D.ht (D.root i)) (hj : D.ht (D.root j) ≤ 0) :
    g i j = 0 := by
  obtain ⟨a,ha,n,⟨ψ,hw,hψ⟩,b,hb,rfl⟩ := hg
  let μ : D.V →+ ℤ := {toFun := fun x => D.ht (ψ x),
                        map_zero' := by simp [ht],
                        map_add' := by intro x y; rw [map_add,ht_add] }
  have hp (q : D.H) : 0 ≤ μ (D.e q) := by
    change 0 ≤ D.ht (ψ (D.e q))
    by_contra! hn
    obtain ⟨t,ht,hk,_⟩ := hψ (D.sm q)
    rw [root_sm] at ht
    have hz := lower_vanish (φ := φ) hb (Matrix.vecMul f (φ.mapMatrix a * n))
      (fun v hv => by rw [Matrix.vecMul_vecMul];exact h v hv) (.inr t) (ht.symm ▸ hn)
    rw [← Matrix.vecMul_vecMul] at hz
    have he := hk _ hz
    rw [ha.action φ f] at he
    · exact (hf _).mpr (by simp) he
    intro v hv hnz
    have hl := lower_strict ha v (.inr (D.sm q)) hnz hv
    rw [root_sm,ht_e] at hl
    exact not_ne_iff.mp (fun hh => hl.ne ((hf v).mp hh))
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun u _ => ?_
  rw [Matrix.mul_apply,Finset.sum_mul]
  refine Finset.sum_eq_zero fun v _ => ?_
  by_contra hn
  have hv : 0 < D.ht (D.root v) := by
    by_cases he : i = v
    · rwa [← he]
    exact hi.trans (lower_strict ha i v (left_ne_zero_of_mul (left_ne_zero_of_mul hn)) he)
  have hu : D.ht (D.root u) ≤ 0 := by
    by_cases he : u = j
    · rwa [he]
    exact (lower_strict hb u j (right_ne_zero_of_mul hn) he).le.trans hj
  have he := hw v u (right_ne_zero_of_mul (left_ne_zero_of_mul hn))
  have hwv : D.Rt (D.root v) := by
    cases v with
    | inl => simp at hv
    | inr i => exact D.rt_root i
  have hrt : D.Rt (ψ (D.root v)) := by
    obtain ⟨l,hl⟩ := D.root_exists hwv
    obtain ⟨t,ht,_⟩ := hψ l
    rw [← hl,← ht]
    exact D.rt_root t
  rw [he] at hu
  exact D.ht_ne hrt (le_antisymm hu (D.positive_hom μ hp hwv hv))

variable (D)
abbrev Word (k : Type) := List (Bool × D.I × k)
def evalWord (w : D.Word k) : D.Mat k :=
  (w.map fun z => D.x (z.1,z.2.1) z.2.2).prod

theorem whittaker_support (law : D.Jacobi) (w : D.Word k) (f : D.J → k)
    (hf : ∀ j, f j ≠ 0 ↔ D.ht (D.root j) = 1)
    (h : ∀ j, D.ht (D.root j) < 0 → Matrix.vecMul f (D.evalWord w) j = 0)
    (i j : D.J) (hi : 0 < D.ht (D.root i)) (hj : D.ht (D.root j) ≤ 0) :
    D.evalWord w i j = 0 := by
  let A := MvPolynomial k ℤ
  let ev : A →+* k := MvPolynomial.eval₂Hom (Int.castRingHom k) id
  let P := RingHom.ker ev
  let : P.IsPrime := RingHom.ker_isPrime ev
  let R := Localization.AtPrime P
  let : CharZero R := by
    constructor
    intro m n he
    have he' : (m : A) = n :=
      IsLocalization.injective R P.primeCompl_le_nonZeroDivisors (by simpa using he)
    have hc := congrArg (MvPolynomial.eval (0 : k → ℤ)) he'
    simpa using hc
  have hunit : ∀ y : P.primeCompl, IsUnit (ev y.val) :=
    fun y => isUnit_iff_ne_zero.mpr (show ev y.val ≠ 0 from y.prop)
  let φ : R →+* k := IsLocalization.lift hunit
  have hinv : HasInverses φ := by
    intro w hw
    obtain ⟨⟨x,y⟩,rfl⟩ := IsLocalization.mk'_surjective P.primeCompl w
    apply isUnit_iff_exists_inv.mp
    apply (IsLocalization.AtPrime.isUnit_mk'_iff R P x y).mpr
    change ev x ≠ 0
    intro he
    apply hw
    change IsLocalization.lift hunit (IsLocalization.mk' R x y) = 0
    rw [IsLocalization.lift_mk',he,zero_mul]
  let F := fun z : k => algebraMap A R (MvPolynomial.X z)
  have hev (z : k) : φ (F z) = z := by
    dsimp only [φ,F]
    rw [IsLocalization.lift_eq]
    exact MvPolynomial.eval₂_X _ _ _
  have all (v : D.Word k) : D.Split φ (D.evalWord v) := by
    induction v with
    | nil => exact D.split_one φ
    | cons z v ih =>
      have hs := D.split_root φ law hinv (z.1,z.2.1) (F z.2.2) ih
      rw [D.map_x,hev] at hs
      exact hs
  exact support_flag (all w) f hf h i j hi hj

end WJS.Data
end

noncomputable section
open scoped Classical
namespace WJS.Data
variable (D : Data) {k : Type} [Field k]

def plane (w : D.Word k) : Submodule k (D.J → k) :=
  Submodule.span k (Set.range fun j : {j : D.J // D.ht (D.root j) ≤ 0} =>
    fun i : D.J => D.evalWord w i j.val)
def incident (f : D.J → k) : Set (Submodule k (D.J → k)) :=
  {P | ∃ w : D.Word k, D.plane w = P ∧
    ∀ j, D.ht (D.root j) < 0 → Matrix.vecMul f (D.evalWord w) j = 0}

theorem word_append (g h : D.Word k) :
    D.evalWord (g ++ h) = D.evalWord g * D.evalWord h := by simp [evalWord]

theorem universal_inv (i : D.T) (t : k) : D.x i (-t) * D.x i t = 1 := by
  let φ := MvPolynomial.eval₂Hom (Int.castRingHom k) (fun _ : Unit => t)
  letI : CharZero (MvPolynomial Unit ℤ) := by
    constructor
    intro x y he
    have := congrArg (MvPolynomial.eval (0 : Unit → ℤ)) he
    simpa using this
  have h := congrArg φ.mapMatrix (D.x_inv i (MvPolynomial.X () : MvPolynomial Unit ℤ))
  rw [map_mul, D.map_x, D.map_x, map_neg, map_one] at h
  have ht : φ (MvPolynomial.X ()) = t := MvPolynomial.eval₂_X _ _ _
  rw [ht] at h
  exact h

theorem universal_inv' (i : D.T) (t : k) : D.x i t * D.x i (-t) = 1 := by
  simpa using D.universal_inv i (-t)

theorem invert_word (g : D.Word k) :
    ∃ h : D.Word k, D.evalWord g * D.evalWord h = 1 ∧ D.evalWord h * D.evalWord g = 1 := by
  induction g with
  | nil => exact ⟨[],one_mul _,one_mul _⟩
  | cons z g ih =>
    obtain ⟨h,h₁,h₂⟩ := ih
    refine ⟨h ++ [(z.1,z.2.1,-z.2.2)],?_⟩
    rw [word_append]
    let i : D.T := (z.1,z.2.1)
    have he : D.evalWord [(z.1,z.2.1,-z.2.2)] = D.x i (-z.2.2) := by simp [evalWord,i]
    have hc : D.evalWord (z :: g) = D.x i z.2.2 * D.evalWord g := rfl
    rw [he,hc]
    constructor
    · rw [mul_assoc,← mul_assoc (D.evalWord g),h₁,one_mul,universal_inv']
    · rw [mul_assoc,← mul_assoc (D.x i (-z.2.2)),universal_inv,one_mul,h₂]

theorem inject_word (g : D.Word k) : Function.Injective (D.evalWord g).mulVecLin := by
  obtain ⟨h,_,he⟩ := D.invert_word g
  intro v w hvw
  have hh := congrArg (D.evalWord h).mulVec hvw
  simpa only [Matrix.mulVecLin_apply,Matrix.mulVec_mulVec,he,Matrix.one_mulVec] using hh

theorem plane_append (g h : D.Word k) :
    D.plane (g ++ h) = (D.plane h).map (D.evalWord g).mulVecLin := by
  unfold plane
  rw [Submodule.map_span, ← Set.range_comp, word_append]
  rfl

theorem preserve (f : D.J → k) (g : D.Word k) (s : kˣ) (hf : (D.incident f).Finite) :
    (D.incident ((s : k) • Matrix.vecMul f (D.evalWord g))).Finite := by
  let L := (D.evalWord g).mulVecLin
  have hinj : Function.Injective (Submodule.map L) :=
    Submodule.map_injective_of_injective (D.inject_word g)
  apply Set.Finite.of_injOn (f := Submodule.map L) _ hinj.injOn hf
  rintro _ ⟨v,rfl,hv⟩
  refine ⟨g ++ v,D.plane_append g v,?_⟩
  intro j hj
  have hz := hv j hj
  rw [Matrix.smul_vecMul,Matrix.vecMul_vecMul,Pi.smul_apply,smul_eq_mul] at hz
  rw [word_append]
  exact (mul_eq_zero.mp hz).resolve_left s.ne_zero

theorem stable (f : D.J → k) (g : D.Word k) (s : kˣ) :
    (D.incident ((s : k) • Matrix.vecMul f (D.evalWord g))).Finite ↔ (D.incident f).Finite := by
  refine ⟨?_,D.preserve f g s⟩
  intro hx
  obtain ⟨h,he,_⟩ := D.invert_word g
  have h' := D.preserve _ h (s⁻¹) hx
  rw [Matrix.smul_vecMul,Matrix.vecMul_vecMul,he,Matrix.vecMul_one,smul_smul] at h'
  simpa using h'

theorem lower_basis (x : D.J → k) (h : ∀ i, 0 < D.ht (D.root i) → x i = 0) :
    x ∈ D.plane ([] : D.Word k) := by
  have he : x = ∑ j : D.J, x j • (Pi.single j 1 : D.J → k) := by
    ext i
    simp [Finset.sum_apply,Pi.single_apply]
  rw [he]
  apply Submodule.sum_mem
  intro i _
  by_cases hi : D.ht (D.root i) ≤ 0
  · apply Submodule.smul_mem
    apply Submodule.subset_span
    refine ⟨⟨i,hi⟩,?_⟩
    funext j
    simp [evalWord,Matrix.one_apply,Pi.single_apply]
  rw [h i (lt_of_not_ge hi),zero_smul]
  exact Submodule.zero_mem _

theorem rigid (law : D.Jacobi) (f : D.J → k)
    (hf : ∀ j, f j ≠ 0 ↔ D.ht (D.root j) = 1) :
    D.incident f = {D.plane ([] : D.Word k)} := by
  ext P
  constructor
  · rintro ⟨g,rfl,hg⟩
    apply Set.mem_singleton_iff.mpr
    apply Submodule.eq_of_le_of_finrank_le
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨j,rfl⟩
      apply D.lower_basis
      exact fun i hi => D.whittaker_support law g f hf hg i j hi j.property
    have he := (Submodule.equivMapOfInjective _ (D.inject_word g)
      (D.plane ([] : D.Word k))).finrank_eq
    rw [← D.plane_append, List.append_nil] at he
    exact he.le
  · rintro rfl
    refine ⟨[],rfl,fun j hj => ?_⟩
    have hx : f j = 0 := by
      by_contra hn
      have := (hf j).mp hn
      omega
    simpa [evalWord] using hx

end WJS.Data
end

noncomputable section
namespace WJS.Data
variable (D : Data)

def mass : ℤ := ∏ i, D.B (D.e i) (D.e i)
def scaled (u : D.V) : D.V := fun i => u i * (D.mass / D.B (D.e i) (D.e i))
def energy (u : D.V) := D.B (D.scaled u) (D.scaled u)

theorem mass_pos : 0 < D.mass := Finset.prod_pos fun i _ => D.rt_pos (D.rt_e i)
theorem ratio (i : D.H) :
    D.mass / D.B (D.e i) (D.e i) * D.B (D.e i) (D.e i) = D.mass :=
  Int.ediv_mul_cancel (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))

theorem scaled_inj : Function.Injective D.scaled := by
  intro u v he
  ext i
  have hp : 0 < D.mass / D.B (D.e i) (D.e i) :=
    pos_of_mul_pos_left (by rw [ratio]; exact D.mass_pos) (D.rt_pos (D.rt_e i)).le
  exact mul_right_cancel₀ hp.ne' (congrFun he i)

theorem energy_pos {u : D.V} (hu : u ≠ 0) : 0 < D.energy u := by
  refine D.pos _ (fun h => hu (D.scaled_inj ?_))
  rw [h]; ext i; simp [scaled]

theorem energy_finite (r : ℤ) : {x : D.V | D.energy x ≤ r}.Finite := by
  let f := fun x i => D.B (D.scaled x) (D.e i)
  have inj : Function.Injective f := by
    intro x y he
    apply D.scaled_inj
    apply D.w_inj
    intro q
    unfold w pair
    rw [show D.B (D.scaled x) (D.e q) = D.B (D.scaled y) (D.e q) from congrFun he q]
  let C := fun i => r * D.B (D.e i) (D.e i)
  have hf : {z : D.V | ∀ i, z i ∈ Set.Icc (-C i) (C i)}.Finite :=
    Set.Finite.pi' (fun i => Set.finite_Icc _ _)
  apply Set.Finite.of_injOn (f := f) _ inj.injOn hf
  intro x hx i
  have hs : f x i ^ 2 ≤ C i :=
    (D.cs _ _ (D.rt_pos (D.rt_e i))).trans (mul_le_mul_of_nonneg_right
      (show D.energy x ≤ r from hx) (D.rt_pos (D.rt_e i)).le)
  refine ⟨?_,?_⟩
  · by_cases h : f x i < 0
    · have h1 : f x i ≤ -1 := by omega
      nlinarith
    · nlinarith [sq_nonneg (f x i)]
  · by_cases h : 0 < f x i
    · have h1 : 1 ≤ f x i := by omega
      nlinarith
    · nlinarith [sq_nonneg (f x i)]

theorem degree_energy (u v : D.V) :
    D.deg u v * D.mass = 2 * D.B v (D.scaled u) := by
  rw [deg,Finset.sum_mul,D.B_sum' v,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  calc
    _ = u i * (D.mass / D.B (D.e i) (D.e i)) * (D.w v i * D.B (D.e i) (D.e i)) := by
      conv_lhs => rhs; rw [← D.ratio i]
      ring
    _ = _ := by rw [D.w_eq]; unfold scaled;ring

theorem scaled_cor {v : D.V} (hv : D.Rt v) :
    D.B v v • D.scaled (D.cor v) = D.mass • v := by
  ext i
  change D.B v v * (D.cor v i * _) = D.mass * v i
  rw [← mul_assoc,mul_comm (D.B v v),D.cor_eq hv,mul_assoc,mul_comm (D.B (D.e i) _),
    D.ratio,mul_comm]

theorem twice_cross (u : D.V) {v : D.V} (hv : D.Rt v) :
    2 * D.B (D.scaled (D.cor v)) (D.scaled u) * D.B v v =
      D.mass^2 * D.deg u v := by
  rw [mul_right_comm, mul_assoc,← D.B_mul,D.scaled_cor hv,D.B_mul]
  linear_combination -D.mass * D.degree_energy u v

theorem energy_shift (u : D.V) {v : D.V} (hv : D.Rt v) (t : ℤ) :
    D.energy (u - t • D.cor v) = D.energy u + (t^2 - t * D.deg u v) * D.energy (D.cor v) := by
  have cross : 2 * D.B (D.scaled (D.cor v)) (D.scaled u) = D.deg u v * D.energy (D.cor v) := by
    have h := D.twice_cross (D.cor v) hv
    rw [show D.deg (D.cor v) v = 2 from D.cor_w hv] at h
    apply mul_right_cancel₀ (D.rt_pos hv).ne'
    rw [D.twice_cross u hv]
    unfold energy
    nlinarith only [congrArg (fun z : ℤ => D.deg u v * z) h]
  have he : D.scaled (u-t • D.cor v) = D.scaled u - t • D.scaled (D.cor v) := by
    ext i; simp [scaled,sub_mul,mul_assoc]
  unfold energy at *
  rw [he,D.B_sub,D.B_comm (D.scaled u),D.B_sub,D.B_mul,D.B_comm (t • _),
      D.B_sub,D.B_sq,D.B_comm (D.scaled u) (t • _),D.B_mul]
  linear_combination -t * cross

theorem least_energy (P : D.V → Prop) (hp : ∃ u, P u) :
    ∃ u, P u ∧ ∀ v, P v → D.energy u ≤ D.energy v ∧
      (D.energy v = D.energy u → D.ht v ≤ D.ht u) := by
  obtain ⟨x,hx⟩ := hp
  let A := {u | D.energy u ≤ D.energy x ∧ P u}
  have ha : A.Finite := (D.energy_finite _).subset fun _ h => h.1
  obtain ⟨v,hv,hmin⟩ := Set.exists_min_image A D.energy ha ⟨x,le_rfl,hx⟩
  let B := {u | D.energy u = D.energy v ∧ P u}
  have hb : B.Finite := (D.energy_finite _).subset fun _ h => h.1.le
  obtain ⟨u,hu,hmax⟩ := Set.exists_max_image B D.ht hb ⟨v,rfl,hv.2⟩
  refine ⟨u,hu.2,fun y hy => ?_⟩
  rw [hu.1]
  refine ⟨?_,fun h => hmax _ ⟨h,hy⟩⟩
  rcases le_total (D.energy y) (D.energy x) with h|h
  · exact hmin y ⟨h,hy⟩
  · exact hv.1.trans h

end WJS.Data
end

noncomputable section
open scoped Classical
namespace WJS.Data
variable (D : Data) {k : Type} [Field k]

def kills (x : D.J → k) := ∀ j, D.ht (D.root j) < 0 → x j = 0
def reading (x : D.J → k) (u : D.V) : k := ∑ i, (u i : k) * x (.inl i)
def move (x : D.J → k) (w : D.Word k) := Matrix.vecMul x (D.evalWord w)

theorem move_join (x : D.J → k) (w v : D.Word k) :
    D.move x (w ++ v) = D.move (D.move x w) v := by
  rw [move,word_append,← Matrix.vecMul_vecMul]; rfl

theorem down (x : D.J → k) (hx : D.kills x) (q : D.H) (t : k) :
    let y := Matrix.vecMul x (D.x (D.dn q) t)
    D.kills y ∧ (∀ p, y (.inl p) = x (.inl p)) ∧
      y (.inr (D.sm q)) = x (.inr (D.sm q)) - x (.inl q) * t := by
  intro y
  have hn : x (.inr (D.dn q)) = 0 := hx _ (by simp)
  refine ⟨?_,?_,?_⟩
  · intro j hj
    unfold y Matrix.vecMul dotProduct
    apply Finset.sum_eq_zero
    intro i _
    by_cases he : D.x (D.dn q) t i j = (1 : D.Mat k) i j
    · by_cases hi : i = j
      · subst i; exact mul_eq_zero_of_left (hx _ hj) _
      exact mul_eq_zero_of_right _ (he.trans (by simp [hi]))
    obtain ⟨n,hm,hs⟩ := D.x_support he
    apply mul_eq_zero_of_left
    apply hx
    rw [hs,ht_add,ht_nmul,root_dn,ht_neg,ht_e]
    omega
  · intro p
    simp only [y,Matrix.vecMul,dotProduct,x_cart,mul_sub,Finset.sum_sub_distrib,mul_ite,
      mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true,hn,zero_mul,sub_zero]
  · have hc (p : D.H) : D.cor (D.root (.inr (D.dn q))) p = if q = p then -1 else 0 := by
      rw [root_dn,D.cor_neg (D.rt_e q),D.cor_e]
      split <;> simp
    have ho := D.x_opp q (D.dn q) (-1) hc t
    have hu : D.op (D.dn q) = D.sm q := D.op_op _
    rw [hu] at ho
    simp only [y,Matrix.vecMul,dotProduct,ho,mul_sub,mul_add,Finset.sum_sub_distrib,
      Finset.sum_add_distrib,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,
      ite_true,hn,zero_mul,sub_zero]
    ring

def letter (i : D.T) (t : k) : Bool × D.I × k := (i.1,i.2,t)

def turn (q : D.H) (k : Type) [Field k] : D.Word k :=
  [D.letter (D.dn q) 1,D.letter (D.sm q) (-1),D.letter (D.dn q) 1]

theorem turn_eq (q : D.H) :
    D.evalWord (D.turn q k) = (Int.castRingHom k).mapMatrix (D.rep q (1 : ℤ) 1) := by
  rw [rep,map_mul,map_mul,map_x,map_x,map_neg,map_one]
  simp [turn,letter,evalWord,mul_assoc]

theorem panel_turn (law : D.Jacobi) (q : D.H) (x : D.J → k)
    (hx : D.kills x) (hq : x (.inr (D.sm q)) = 0) :
    D.kills (D.move x (D.turn q k)) ∧
      ∀ p, D.move x (D.turn q k) (.inl p) = x (.inl p) - (D.w (D.e q) p : k) * x (.inl q) := by
  have h := D.rep_flip law q (show (1:ℤ)*1=1 from one_mul _)
  unfold move
  rw [turn_eq]
  constructor
  · intro j hj
    unfold Matrix.vecMul dotProduct
    apply Finset.sum_eq_zero
    intro i _
    by_cases hz : D.rep q (1 : ℤ) 1 i j = 0
    · exact mul_eq_zero_of_right _ (by simp [hz])
    have he := h.weight hz
    apply mul_eq_zero_of_left
    cases i with
    | inl p => rw [he,root_cart,refl_zero,ht_zero] at hj; omega
    | inr i =>
      by_cases hs : D.root (.inr i) = D.e q
      · have hh : i = D.sm q := D.root_inj (hs.trans (D.root_sm q).symm)
        rw [hh]; exact hq
      rcases lt_or_gt_of_ne (D.ht_ne (D.rt_root i)) with hlt|hgt
      · exact hx _ hlt
      · rw [he] at hj
        exact False.elim (hj.asymm (D.refl_positive q (D.rt_root i) hgt hs))
  · intro p
    simp only [Matrix.vecMul,dotProduct,RingHom.mapMatrix_apply,Matrix.map_apply,h.cart,
      map_sub,apply_ite (Int.castRingHom k),map_one,map_zero,map_intCast,mul_sub,Finset.sum_sub_distrib,
      mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    ring

theorem change_panel (law : D.Jacobi) (q : D.H) (x : D.J → k) (hx : D.kills x) :
    ∃ w : D.Word k, D.kills (D.move x w) ∧
      ∀ p, D.move x w (.inl p) = x (.inl p) - (D.w (D.e q) p : k) * x (.inl q) := by
  by_cases h : x (.inl q) = 0
  · refine ⟨[],?_,fun p => ?_⟩
    · simpa [move,evalWord] using hx
    · simp [move,evalWord,h]
  let t := x (.inr (D.sm q)) / x (.inl q)
  let y := Matrix.vecMul x (D.x (D.dn q) t)
  obtain ⟨hy,he,hz⟩ := D.down x hx q t
  have hr : y (.inr (D.sm q)) = 0 := by rw [show y _ = _ from hz]; unfold t; field_simp; ring
  obtain ⟨hs,hf⟩ := D.panel_turn law q y hy hr
  refine ⟨[D.letter (D.dn q) t] ++ D.turn q k,?_⟩
  rw [D.move_join,show D.move x [D.letter (D.dn q) t] = y by simp [move,evalWord,letter,y]]
  refine ⟨hs,fun p => ?_⟩
  rw [hf]
  unfold y
  rw [he,he]

end WJS.Data
end

noncomputable section
open scoped Classical
namespace WJS.Data
variable (D : Data) {k : Type} [Field k]

theorem reading_sub (x : D.J → k) (u v : D.V) (t : ℤ) :
    D.reading x (u-t • v) = D.reading x u - (t:k)*D.reading x v := by
  simp [reading,sub_mul,mul_assoc,Finset.mul_sum,Finset.sum_sub_distrib]

theorem panel_reflect (law : D.Jacobi) (x : D.J → k) (hx : D.kills x) (u : D.V)
    (q : D.H) : ∃ v : D.Word k, D.kills (D.move x v) ∧
      D.reading (D.move x v) (u-D.deg u (D.e q) • D.e q) = D.reading x u := by
  obtain ⟨v,hv,he⟩ := D.change_panel law q x hx
  refine ⟨v,hv,?_⟩
  have h : D.reading (D.move x v) u =
      D.reading x u - (D.deg u (D.e q) : k) * x (.inl q) := by
    simp only [reading,he,deg,Int.cast_sum,Int.cast_mul,Finset.sum_mul,
      mul_sub,Finset.sum_sub_distrib,mul_assoc]
  have hh : D.reading (D.move x v) (D.e q) = -x (.inl q) := by
    simp [reading,e,unitVec,he,ite_mul]
    <;> ring
  rw [reading_sub,h,hh]
  ring

theorem choose_dominant (law : D.Jacobi) (x : D.J → k)
    (hf : ∃ w, D.kills (D.move x w))
    (hn : ¬∃ w, ∀ j, D.ht (D.root j) ≤ 0 → D.move x w j = 0) :
    ∃ (w : D.Word k) (u : D.V), u ≠ 0 ∧ D.kills (D.move x w) ∧
      D.reading (D.move x w) u ≠ 0 ∧ (∀ q, 0 ≤ D.deg u (D.e q)) ∧
      ∀ i, 1 < D.deg u (D.a i) → D.reading (D.move x w) (D.cor (D.a i)) ≠ 0 := by
  let P := fun u => ∃ w, D.kills (D.move x w) ∧ D.reading (D.move x w) u ≠ 0
  have hp : ∃ u, P u := by
    obtain ⟨w,hw⟩ := hf
    have hq : ∃ q, D.move x w (.inl q) ≠ 0 := by
      by_contra! he
      apply hn
      refine ⟨w,?_⟩
      rintro (q|i) h
      · exact he q
      exact hw _ (lt_of_le_of_ne h (D.ht_ne (D.rt_root i)))
    obtain ⟨q,hq'⟩ := hq
    exact ⟨D.e q,w,hw,by simpa [reading,e,unitVec,ite_mul] using hq'⟩
  obtain ⟨u,⟨w,hw,hu⟩,hmin⟩ := D.least_energy P hp
  refine ⟨w,u,?_,hw,hu,?_,?_⟩
  · intro he
    rw [he] at hu
    simp [reading] at hu
  · intro q
    obtain ⟨v,hv,he⟩ := D.panel_reflect law (D.move x w) hw u q
    let t := D.deg u (D.e q)
    have hp' : P (u-t • D.e q) := by
      refine ⟨w ++ v,?_⟩
      rw [D.move_join]
      exact ⟨hv,fun h => hu (he.symm.trans h)⟩
    have heq : D.energy (u-t • D.e q) = D.energy u := by
      have hh : D.cor (D.e q) = D.e q := funext (D.cor_e q)
      have h := D.energy_shift u (D.rt_e q) t
      rw [hh,show D.deg u (D.e q) = t from rfl,pow_two,sub_self,zero_mul,add_zero] at h
      exact h
    have h := (hmin _ hp').2 heq
    rw [ht_sub,ht_mul,ht_e] at h
    change 0 ≤ t
    omega
  · intro i hi hz
    have hp' : P (u-(1:ℤ) • D.cor (D.a i)) := by
      refine ⟨w,hw,?_⟩
      rw [reading_sub,hz,mul_zero,sub_zero]; exact hu
    have h := (hmin _ hp').1
    rw [D.energy_shift u (D.rt_a i)] at h
    have ne : D.cor (D.a i) ≠ 0 := by
      intro he
      have h := D.cor_w (D.rt_a i)
      simp [he] at h
    have h' := mul_neg_of_neg_of_pos (show (1:ℤ)^2 - 1 * D.deg u (D.a i) < 0 by omega)
      (D.energy_pos ne)
    omega

end WJS.Data
end

/- The height ordering for the linear systems follows kanfanle233's
   CocharacterJetPivots, Apache-2.0, commit
   58c9d25f10ea80642e62f0f9054a3989681e20aa. Here the functionals,
   and all matrix entries, are derived from the given Lie bracket. -/

noncomputable section
open scoped Classical
namespace WJS.Data
variable (D : Data) {k : Type} [Field k]

def pivot (x : D.J → k) (i l : D.I) :=
  ∑ b : D.J, (D.br (.inr (true,l)) (.inr (false,i)) b : k) * x b

theorem pivot_same (x : D.J → k) (i : D.I) :
    D.pivot x i i = D.reading x (D.cor (D.a i)) := by
  unfold pivot reading
  rw [Fintype.sum_sum_type]
  have he (j : D.T) : D.br (.inr (true,i)) (.inr (false,i)) (.inr j) = 0 := by
    simp [br]
  simp only [he,Int.cast_zero,zero_mul,Finset.sum_const_zero,add_zero]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [D.br_opp (by simp),root_pos]

theorem pivot_order (x : D.J → k) (hx : D.kills x) (i l : D.I)
    (hne : i ≠ l) (hp : D.pivot x i l ≠ 0) : D.ht (D.a i) < D.ht (D.a l) := by
  obtain ⟨b,_,hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
  have hx' := right_ne_zero_of_mul hb
  have he : D.root b = D.a l + -D.a i := by
    exact D.br_ht (.inr (true,l)) (.inr (false,i)) b
      (fun h => left_ne_zero_of_mul hb (by rw [h,Int.cast_zero]))
  have hr : D.root b ≠ 0 := by
    rw [he,← sub_eq_add_neg]
    exact sub_ne_zero.mpr (D.inj.ne hne.symm)
  have hz : D.ht (D.root b) ≠ 0 := by
    cases b with
    | inl => simp at hr
    | inr j => exact D.ht_ne (D.rt_root j)
  have ht : 0 < D.ht (D.root b) :=
    lt_of_le_of_ne (le_of_not_gt (fun h => hx' (hx b h))) hz.symm
  rw [he,ht_add,ht_neg] at ht
  omega

theorem pivot_bijective (x : D.J → k) (hx : D.kills x) (u : D.V)
    (h : ∀ i, 1 < D.deg u (D.a i) → D.reading x (D.cor (D.a i)) ≠ 0)
    (j : ℕ) (hj : 1 ≤ j) :
    let S := {i : D.I // (j:ℤ) < D.deg u (D.a i)}
    Function.Bijective (fun z : S → k => fun i : S => ∑ l : S, D.pivot x i l * z l) := by
  intro S
  let T : Module.End k (S → k) := Matrix.mulVecLin (Matrix.of fun i l : S => D.pivot x i l)
  have hi : Function.Injective T := by
    apply (injective_iff_map_eq_zero T).mpr
    intro z hz
    by_contra hn
    have hm : {l | z l ≠ 0}.Nonempty := by
      by_contra h0
      apply hn
      ext l
      exact by_contra (fun h => h0 ⟨l,h⟩)
    obtain ⟨i,hi,ht⟩ := Set.exists_max_image _ (fun l : S => D.ht (D.a l)) (Set.toFinite _) hm
    have he : (∑ l : S, D.pivot x i l * z l) = 0 := congrFun hz i
    rw [Finset.sum_eq_single i] at he
    · rw [D.pivot_same] at he
      have hpi : 1 < D.deg u (D.a i) := by have := i.property; omega
      exact (mul_ne_zero (h _ hpi) hi) he
    · intro l _ hne
      by_contra hnl
      have hlt := D.pivot_order x hx i l (fun hg => hne (Subtype.ext hg.symm))
        (left_ne_zero_of_mul hnl)
      exact hlt.not_ge (ht l (right_ne_zero_of_mul hnl))
    · simp
  exact ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩

theorem dominant_pivots (law : D.Jacobi) (x : D.J → k)
    (hf : ∃ w, D.kills (D.move x w))
    (hn : ¬∃ w, ∀ j, D.ht (D.root j) ≤ 0 → D.move x w j = 0) :
    ∃ (w : D.Word k) (u : D.V) (M : ℕ), u ≠ 0 ∧ (∀ q, 0 ≤ D.deg u (D.e q)) ∧
      (∀ i, D.deg u (D.a i) ≤ (M:ℤ)) ∧ D.kills (D.move x w) ∧
      D.reading (D.move x w) u ≠ 0 ∧
      ∀ j : ℕ, 1 ≤ j →
        let S := {i : D.I // (j:ℤ) < D.deg u (D.a i)}
        Function.Bijective (fun z : S → k => fun i : S => ∑ l : S, D.pivot (D.move x w) i l * z l) := by
  obtain ⟨w,u,hu,hw,hr,hp,h⟩ := D.choose_dominant law x hf hn
  obtain ⟨m,hm⟩ := (Set.finite_range (fun i => D.deg u (D.a i))).bddAbove
  refine ⟨w,u,m.toNat,hu,hp,fun i => ?_,hw,hr,D.pivot_bijective _ hw u h⟩
  exact le_trans (hm ⟨i,rfl⟩) (by omega)

end WJS.Data
end

/- Adapted from Series, Tower and Jets by rtchou67, Apache-2.0.
https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/c336ed267e9c13f3ab0fc7085cb8d9ea80d6b754/lean/Conjectures/LanglandsBridges/WhittakerJetSphericalStratum
Only the first variation of the ordered product is needed. -/

noncomputable section
open scoped Classical
open PowerSeries
namespace WJS
abbrev Grid (M : ℕ) (I : Type) := Fin M × I
variable {M : ℕ} {I k : Type} [Field k]

def row (x : Grid M I → k) (j : Fin M) := fun i => x (j,i)
def cut (x : Grid M I → k) (j : ℕ) := fun w : Grid M I => if w.1.val < j then x w else 0
def put (x : Grid M I → k) (j : ℕ) (u : I → k) :=
  fun w : Grid M I => if w.1.val = j then u w.2 else x w
end WJS
end

noncomputable section
open scoped Classical
open PowerSeries
namespace WJS

variable {k U I : Type} [Field k]

def Shift (n : ℕ) (f g : PowerSeries k) (a : k) : Prop :=
  ∃ e : PowerSeries k, f = g + X^n * e ∧ constantCoeff e = a

variable {n : ℕ} {a b : k} {f g p q : PowerSeries k}

lemma shift_same (n : ℕ) (f : PowerSeries k) : Shift n f f 0 := ⟨0, by simp⟩

lemma Shift.coeff_eq (h : Shift n f g a) : coeff n f = coeff n g + a := by
  obtain ⟨e,he,rfl⟩ := h
  rw [he,map_add]
  have hc := coeff_X_pow_mul e n 0
  rw [zero_add,coeff_zero_eq_constantCoeff_apply] at hc
  rw [hc]

lemma Shift.mul (hf : Shift n f g a) (hp : Shift n p q b) :
    Shift n (f*p) (g*q) (a * constantCoeff p + constantCoeff g * b) := by
  obtain ⟨e,he,rfl⟩ := hf
  obtain ⟨d,hd,rfl⟩ := hp
  refine ⟨e*p + g*d, ?_, by rw [map_add,map_mul,map_mul]⟩
  rw [he,hd]
  ring

lemma Shift.const_mul (h : Shift n f g a) (c : PowerSeries k) :
    Shift n (c*f) (c*g) (constantCoeff c * a) := by
  simpa only [zero_mul,zero_add] using (shift_same n c).mul h

lemma Shift.pow (h : Shift n f g a) (hf : constantCoeff f = 0)
    (hg : constantCoeff g = 0) (d : ℕ) :
    Shift n (f^d) (g^d) (if d = 1 then a else 0) := by
  induction d with
  | zero => simpa using shift_same n (1 : PowerSeries k)
  | succ d ih =>
    cases d with
    | zero => simpa using h
    | succ d =>
      rw [pow_succ,pow_succ g]
      simpa [hf,hg] using ih.mul h

lemma shift_sum (s : Finset I) (f g : I → PowerSeries k) (a : I → k)
    (h : ∀ i, Shift n (f i) (g i) (a i)) :
    Shift n (∑ i ∈ s, f i) (∑ i ∈ s, g i) (∑ i ∈ s, a i) := by
  unfold Shift at h
  choose e he hc using h
  exact ⟨∑ i ∈ s, e i, by simp only [he,Finset.sum_add_distrib,Finset.mul_sum],
    by simp only [map_sum,hc]⟩

lemma shift_scalar (n j : ℕ) (a : k) :
    Shift n (C a * X^j) (C (if j < n then a else 0) * X^j)
      (if j = n then a else 0) := by
  rcases lt_trichotomy j n with hj|rfl|hj
  · rw [ite_eq_left hj,ite_eq_right hj.ne]
    exact shift_same _ _
  · rw [ite_eq_right (lt_irrefl _),ite_eq_left rfl]
    exact ⟨C a,by simp [mul_comm],by simp⟩
  · rw [ite_eq_right hj.not_gt,ite_eq_right hj.ne']
    refine ⟨C a * X^(j-n),?_,?_⟩
    · rw [map_zero,zero_mul,zero_add,mul_left_comm,← pow_add,Nat.add_sub_of_le hj.le]
    · rw [map_mul,map_pow,constantCoeff_X,zero_pow (by omega),mul_zero]

variable {J : Type} [Fintype J] [DecidableEq J]

abbrev Sq (J k : Type) := Matrix J J k

def MShift (n : ℕ) (f g : Sq J (PowerSeries k)) (a : Sq J k) :=
  ∀ s j, Shift n (f s j) (g s j) (a s j)

lemma MShift.mul {f g p q : Sq J (PowerSeries k)} {a b : Sq J k}
    (hf : MShift n f g a) (hp : MShift n p q b)
    (hg : constantCoeff.mapMatrix g = 1) (hp' : constantCoeff.mapMatrix p = 1) :
    MShift n (f*p) (g*q) (a+b) := by
  intro s j
  rw [Matrix.mul_apply,Matrix.mul_apply]
  have he : (a+b) s j = ∑ i, (a s i * constantCoeff (p i j) + constantCoeff (g s i) * b i j) := by
    rw [Finset.sum_add_distrib]
    change (a+b) s j = (a * constantCoeff.mapMatrix p) s j + (constantCoeff.mapMatrix g * b) s j
    rw [hp',hg,one_mul,mul_one,Matrix.add_apply]
  rw [he]
  exact shift_sum _ _ _ _ fun i => (hf s i).mul (hp i j)

lemma const_list (F : I → Sq J (PowerSeries k)) (l : List I)
    (h : ∀ i, constantCoeff.mapMatrix (F i) = 1) :
    constantCoeff.mapMatrix (l.map F).prod = 1 := by
  induction l with
  | nil => rw [List.map_nil,List.prod_nil,map_one]
  | cons i l ih => rw [List.map_cons,List.prod_cons,map_mul,h,ih,one_mul]

lemma mshift_list (l : List I) (F G : I → Sq J (PowerSeries k)) (A : I → Sq J k)
    (hs : ∀ i, MShift n (F i) (G i) (A i))
    (hf : ∀ i, constantCoeff.mapMatrix (F i) = 1)
    (hg : ∀ i, constantCoeff.mapMatrix (G i) = 1) :
    MShift n (l.map F).prod (l.map G).prod (l.map A).sum := by
  induction l with
  | nil => exact fun s j => shift_same n ((1 : Sq J (PowerSeries k)) s j)
  | cons i l ih =>
    rw [List.map_cons,List.map_cons,List.map_cons,List.prod_cons,List.prod_cons,List.sum_cons]
    exact (hs i).mul ih (hg i) (const_list F l hf)

end WJS
end

noncomputable section
open scoped Classical
open PowerSeries
namespace WJS.Data

variable (D : Data) {k : Type} [Field k] {M : ℕ}

def step (x : Grid M D.I → k) (j : Fin M) (i : D.I) :=
  D.x (true,i) (C (x (j,i)) * X ^ j.val : PowerSeries k)
def level (x : Grid M D.I → k) (j : Fin M) := (List.ofFn (D.step x j)).prod
def g (x : Grid M D.I → k) := (List.ofFn (D.level x)).prod
def value (A : D.J → PowerSeries k) (x : Grid M D.I → k) (i : D.I) :=
  ∑ l, A l * D.g x l (.inr (false,i))
def test (A : D.J → PowerSeries k) (u : D.I → k) (i : D.I) :=
  ∑ l : D.I, ∑ b : D.J, u l * (D.E (true,l) b (.inr (false,i)) : k) * coeff 0 (A b)
def firstZero (x : Grid M D.I → k) := ∀ w, w.1.val = 0 → x w = 0

lemma cc_value (A : D.J → PowerSeries k) (x : Grid M D.I → k) (i : D.I) :
    coeff 0 (D.value A x i) =
      Matrix.vecMul (fun l => coeff 0 (A l)) (constantCoeff.mapMatrix (D.g x)) (.inr (false,i)) := by
  simp only [value,coeff_zero_eq_constantCoeff_apply,map_sum,map_mul,Matrix.vecMul,dotProduct]
  rfl

lemma cc_first {x : Grid M D.I → k} (hx : D.firstZero x) (j : Fin M) (i : D.I) :
    constantCoeff (C (x (j,i)) * X ^ j.val : PowerSeries k) = 0 := by
  rw [map_mul,map_pow,constantCoeff_C,constantCoeff_X]
  by_cases h : j.val = 0
  · rw [hx (j,i) h,zero_mul]
  · rw [zero_pow h,mul_zero]

lemma cc_level {x : Grid M D.I → k} (hx : D.firstZero x) (j : Fin M) :
    constantCoeff.mapMatrix (D.level x j) = 1 := by
  rw [level,List.ofFn_eq_map]
  apply const_list
  intro i
  rw [step,D.map_x,D.cc_first hx,x_zero]

lemma cc_g_zero {x : Grid M D.I → k} (hx : D.firstZero x) :
    constantCoeff.mapMatrix (D.g x) = 1 := by
  rw [g,List.ofFn_eq_map]
  exact const_list _ _ (D.cc_level hx)

lemma cut_zero {x : Grid M D.I → k} (hx : D.firstZero x) (n : ℕ) :
    D.firstZero (cut x n) := by
  intro w hw
  simp [cut,hx w hw]

lemma mshift_step {x : Grid M D.I → k} (hx : D.firstZero x)
    (n : ℕ) (j : Fin M) (i : D.I) :
    MShift n (D.step x j i) (D.step (cut x n) j i)
      (if j.val = n then x (j,i) • D.ad k (.inr (true,i)) else 0) := by
  intro s b
  let f := C (x (j,i)) * X ^ j.val
  let g := C (cut x n (j,i)) * X ^ j.val
  let a := if j.val = n then x (j,i) else 0
  have h : Shift n f g a := shift_scalar _ _ _
  let r := fun d : ℕ => ((D.E (true,i) ^ d) s b / (Nat.factorial d : ℤ) : ℤ)
  have hp (d : ℕ) := (h.pow (D.cc_first hx j i) (D.cc_first (D.cut_zero hx n) j i) d).const_mul
    (r d : PowerSeries k)
  rw [step,step,D.x_apply,D.x_apply]
  have he : (if j.val = n then x (j,i) • D.ad k (.inr (true,i)) else (0 : D.Mat k)) s b =
      ∑ d ∈ Finset.range 4, constantCoeff (r d : PowerSeries k) * (if d = 1 then a else 0) := by
    rw [Finset.sum_eq_single 1]
    · by_cases h' : j.val = n <;> simp [h',a,r,mul_comm]
    · intro d _ hd; rw [ite_eq_right hd,mul_zero]
    · simp
  rw [he]
  exact shift_sum _ _ _ _ hp

def tangent (u : D.I → k) := ∑ i, u i • D.ad k (.inr (true,i))

lemma mshift_level {x : Grid M D.I → k} (hx : D.firstZero x) (n : ℕ) (j : Fin M) :
    MShift n (D.level x j) (D.level (cut x n) j)
      (if j.val = n then D.tangent (row x j) else 0) := by
  have hc {y : Grid M D.I → k} (hy : D.firstZero y) (i : D.I) :
      constantCoeff.mapMatrix (D.step y j i) = 1 := by
    rw [step,D.map_x,D.cc_first hy,x_zero]
  have h := mshift_list (List.finRange D.n) _ _ _ (D.mshift_step hx n j)
    (hc hx) (hc (D.cut_zero hx n))
  rw [← List.ofFn_eq_map,← List.ofFn_eq_map,← List.ofFn_eq_map,Fin.sum_ofFn] at h
  by_cases hj : j.val = n
  · simpa only [ite_eq_left hj,level,tangent,row] using h
  · simpa only [ite_eq_right hj,level,Finset.sum_const_zero] using h

lemma mshift_g {x : Grid M D.I → k} (hx : D.firstZero x) (n : Fin M) :
    MShift n.val (D.g x) (D.g (cut x n.val)) (D.tangent (row x n)) := by
  have h := mshift_list (List.finRange M) _ _ _ (D.mshift_level hx n.val)
    (D.cc_level hx) (D.cc_level (D.cut_zero hx n.val))
  rw [← List.ofFn_eq_map,← List.ofFn_eq_map,← List.ofFn_eq_map,Fin.sum_ofFn,
    Finset.sum_eq_single n] at h
  · simpa only [ite_true,g] using h
  · intro j _ hj; exact ite_eq_right (mt Fin.ext hj)
  · simp

lemma coeff_value (A : D.J → PowerSeries k) {x : Grid M D.I → k} (hx : D.firstZero x)
    (n : Fin M) (i : D.I) :
    coeff n.val (D.value A x i) =
    coeff n.val (D.value A (cut x n.val) i) + D.test A (row x n) i := by
  have hf (b : D.J) :=
    ((D.mshift_g hx n) b (.inr (false,i))).const_mul (A b)
  have he := (shift_sum Finset.univ _ _ _ hf).coeff_eq
  rw [value,value,he]
  congr 1
  simp only [tangent,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,ad_apply,Finset.mul_sum,
    test,E_apply,coeff_zero_eq_constantCoeff_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun b _ => mul_comm _ _

end WJS.Data
end

noncomputable section
open scoped Classical
open PowerSeries
namespace WJS.Data
variable (D : Data) {k : Type} [Field k] {M : ℕ}

def reduction (A : D.J → PowerSeries k) : D.J → k := fun j => coeff 0 (A j)
def actives (u : D.V) (j : ℕ) (i : D.I) := (j:ℤ) < D.deg u (D.a i)

theorem linear_row (A : D.J → PowerSeries k) (u : D.V) (j : ℕ) (z : D.I → k)
    (hz : ∀ i, ¬ D.actives u j i → z i = 0) (i : D.I) :
    D.test A z i = ∑ l : {l // D.actives u j l}, D.pivot (D.reduction A) i l * z l := by
  unfold test
  rw [← Fintype.sum_subtype_add_sum_subtype (D.actives u j)]
  have he : (∑ l : {l // ¬D.actives u j l}, ∑ b : D.J,
      z l * (D.E (true,l.val) b (.inr (false,i)) : k) * coeff 0 (A b)) = 0 :=
    Finset.sum_eq_zero fun l _ => by simp [hz l l.property]
  rw [he,add_zero]
  apply Finset.sum_congr rfl
  intro l _
  simp only [pivot,reduction,Finset.sum_mul,E_apply]
  exact Finset.sum_congr rfl fun b _ => by ring

def pivots (u : D.V) (x : D.J → k) := ∀ j : ℕ, 1 ≤ j →
    let S := {i // D.actives u j i}
    Function.Bijective (fun z : S → k => fun i : S => ∑ l : S, D.pivot x i l * z l)

theorem row_solve (A : D.J → PowerSeries k) (u : D.V) (hp : D.pivots u (D.reduction A))
    (j : ℕ) (hj : 1 ≤ j) (b : D.I → k) :
    ∃ z : D.I → k, (∀ i, ¬ D.actives u j i → z i = 0) ∧
      ∀ i, D.actives u j i → D.test A z i = b i := by
  let S := {i // D.actives u j i}
  obtain ⟨t,ht⟩ := (hp j hj).2 (fun i : S => b i)
  let z := fun i => if h : D.actives u j i then t ⟨i,h⟩ else 0
  have hz (i) (h : ¬ D.actives u j i) : z i = 0 := by simp [z,h]
  refine ⟨z,hz,fun i hi => ?_⟩
  rw [D.linear_row A u j z hz i]
  refine Eq.trans ?_ (congrFun ht ⟨i,hi⟩)
  apply Finset.sum_congr rfl
  intro l _
  simp [z,l.property]

theorem row_injective (A : D.J → PowerSeries k) (u : D.V) (hp : D.pivots u (D.reduction A))
    (j : ℕ) (hj : 1 ≤ j) (z : D.I → k)
    (hz : ∀ i, ¬D.actives u j i → z i = 0)
    (hh : ∀ i, D.actives u j i → D.test A z i = 0) : z = 0 := by
  let S := {i // D.actives u j i}
  have he : (fun i : S => z i) = 0 := by
    apply (hp j hj).1
    ext i
    have hv := hh i i.property
    rw [D.linear_row A u j z hz i] at hv
    simpa using hv
  ext i
  by_cases hi : D.actives u j i
  · exact congrFun he ⟨i,hi⟩
  exact hz _ hi

theorem solve_to (A : D.J → PowerSeries k) (u : D.V) (hp : D.pivots u (D.reduction A))
    (hA : D.kills (D.reduction A)) (r : ℕ) (hr : r ≤ M) :
    ∃ x : Grid M D.I → k, D.firstZero x ∧ ∀ j : Fin M, j.val < r →
      ∀ i, D.actives u j.val i → coeff j.val (D.value A x i) = 0 := by
  induction r with
  | zero => exact ⟨0,fun _ _ => rfl,fun j hj => by omega⟩
  | succ r ih =>
    obtain ⟨x,hx,he⟩ := ih (by omega)
    by_cases hr0 : r = 0
    · subst r
      refine ⟨x,hx,fun j hj i _ => ?_⟩
      rw [show j.val = 0 by omega,D.cc_value,D.cc_g_zero hx,Matrix.vecMul_one]
      exact hA (.inr (false,i)) (by simpa using D.ht_a i)
    obtain ⟨z,_,hz⟩ := D.row_solve A u hp r (by omega)
      (fun i => -coeff r (D.value A (cut x r) i))
    let y := put x r z
    have hy : D.firstZero y := by
      intro w hw
      simp [y,put,hw,Ne.symm hr0,hx w hw]
    have hc (n : ℕ) (hn : n ≤ r) : cut y n = cut x n := by
      ext w
      by_cases hw : w.1.val < n
      · simp [cut,y,put,hw,show w.1.val ≠ r by omega]
      · simp [cut,hw]
    refine ⟨y,hy,fun j hj i hi => ?_⟩
    rw [D.coeff_value A hy,hc _ (by omega)]
    by_cases h : j.val = r
    · rw [show row y j = z by ext i; simp [y,row,put,h],h]
      rw [hz _ (h ▸ hi),add_neg_cancel]
    · rw [show row y j = row x j by ext i; simp [y,row,put,h],← D.coeff_value A hx]
      exact he j (by omega) _ hi

def divides (A : D.J → PowerSeries k) (u : D.V) :=
  ∀ i, (X : PowerSeries k) ^ (D.deg u (D.a i)).toNat ∣ A (.inr (false,i))

theorem solve_jet (A : D.J → PowerSeries k) (u : D.V) (hp : D.pivots u (D.reduction A))
    (hA : D.kills (D.reduction A)) (hM : ∀ i, D.deg u (D.a i) ≤ (M:ℤ)) :
    ∃ x : Grid M D.I → k, D.firstZero x ∧ D.divides (Matrix.vecMul A (D.g x)) u ∧
      D.reduction (Matrix.vecMul A (D.g x)) = D.reduction A := by
  obtain ⟨x,hx,he⟩ := D.solve_to (M := M) A u hp hA M le_rfl
  refine ⟨x,hx,?_,?_⟩
  · intro i
    rw [X_pow_dvd_iff]
    intro n hn
    have h := hM i
    exact he ⟨n,by omega⟩ (by dsimp; omega) i (by dsimp [actives];omega)
  · ext i
    have h : D.reduction (Matrix.vecMul A (D.g x)) i =
        Matrix.vecMul (D.reduction A) (constantCoeff.mapMatrix (D.g x)) i := by
      simp only [reduction,coeff_zero_eq_constantCoeff_apply,map_sum,map_mul,Matrix.vecMul,dotProduct]
      rfl
    rw [h,D.cc_g_zero hx,Matrix.vecMul_one]

theorem rigid_jet (A : D.J → PowerSeries k) (u : D.V) (hp : D.pivots u (D.reduction A))
    (hA : D.divides A u) (x : Grid M D.I → k) (hx : D.firstZero x)
    (hz : ∀ w : Grid M D.I, ¬ D.actives u w.1.val w.2 → x w = 0)
    (he : ∀ i, (X : PowerSeries k) ^ (D.deg u (D.a i)).toNat ∣ D.value A x i) :
    x = 0 := by
  have h0 (i) : D.value A (0 : Grid M D.I → k) i = A (.inr (false,i)) := by
    have hg : D.g (0 : Grid M D.I → k) = 1 := by
      have hprod {m : ℕ} (f : Fin m → D.Mat (PowerSeries k)) (hf : ∀ i, f i = 1) :
          (List.ofFn f).prod = 1 := by
        rw [List.ofFn_eq_map]
        induction List.finRange m with
        | nil => rfl
        | cons i l ih => simp [hf,ih]
      apply hprod
      intro j
      apply hprod
      intro i
      simp [step,x_zero]
    change Matrix.vecMul A (D.g (0 : Grid M D.I → k)) _ = _
    rw [hg,Matrix.vecMul_one]
  suffices h : ∀ n : ℕ, ∀ w : Grid M D.I, w.1.val < n → x w = 0 from
    funext (fun w => h M w w.1.isLt)
  intro n
  induction n with
  | zero => intro w hw; omega
  | succ n ih =>
    rintro ⟨j,l⟩ hj
    change j.val < n+1 at hj
    by_cases h : j.val < n
    · exact ih (j,l) h
    have hn : j.val = n := by omega
    by_cases h₁ : j.val = 0
    · exact hx (j,l) h₁
    have hc : cut x j.val = 0 := by
      ext w
      simp only [cut,Pi.zero_apply]
      split
      · exact ih w (by omega)
      · rfl
    have hr : row x j = 0 := by
      apply D.row_injective A u hp j.val (by omega) _ (fun i => hz (j,i))
      intro i hi
      have ha : j.val < (D.deg u (D.a i)).toNat := by unfold actives at hi; omega
      have h := X_pow_dvd_iff.mp (he i) j.val ha
      rw [D.coeff_value A hx,hc,h0,X_pow_dvd_iff.mp (hA i) j.val ha,zero_add] at h
      exact h
    exact congrFun hr l

end WJS.Data
end

noncomputable section
open scoped Classical
open PowerSeries
namespace WJS.Data
variable (D : Data) {k S : Type} [CommRing k] [CommRing S]

abbrev Loop (k : Type) := List (Bool × D.I × k)
def loop (w : D.Loop k) : D.Mat k := (w.map fun z => D.x (z.1,z.2.1) z.2.2).prod
def transfer (φ : k →+* S) (w : D.Loop k) : D.Loop S :=
  w.map fun z => (z.1,z.2.1,φ z.2.2)

theorem loop_append (g h : D.Loop k) : D.loop (g ++ h) = D.loop g * D.loop h := by
  simp [loop]
theorem map_root (φ : k →+* S) (i : D.T) (z : k) :
    φ.mapMatrix (D.x i z) = D.x i (φ z) := by
  ext s j
  simp only [RingHom.mapMatrix_apply,Matrix.map_apply,x_apply,map_sum,map_mul,map_intCast,map_pow]
theorem loop_map (φ : k →+* S) (w : D.Loop k) :
    φ.mapMatrix (D.loop w) = D.loop (D.transfer φ w) := by
  induction w with
  | nil => exact map_one _
  | cons z w ih =>
    change φ.mapMatrix (D.x (z.1,z.2.1) z.2.2 * D.loop w) =
      D.x (z.1,z.2.1) (φ z.2.2) * D.loop (D.transfer φ w)
    rw [map_mul,map_root,ih]

theorem vec_map (φ : k →+* S) (y : D.J → k) (w : D.Loop k) :
    φ ∘ Matrix.vecMul y (D.loop w) = Matrix.vecMul (φ ∘ y) (D.loop (D.transfer φ w)) := by
  rw [← loop_map]
  exact funext (RingHom.map_vecMul φ _ y)

theorem ring_inv (i : D.T) (t : k) : D.x i (-t) * D.x i t = 1 := by
  let φ := MvPolynomial.eval₂Hom (Int.castRingHom k) (fun _ : Unit => t)
  let : CharZero (MvPolynomial Unit ℤ) := by
    constructor
    intro x y he
    have := congrArg (MvPolynomial.eval (0 : Unit → ℤ)) he
    simpa using this
  have h := congrArg φ.mapMatrix (D.x_inv i (MvPolynomial.X () : MvPolynomial Unit ℤ))
  rw [map_mul, D.map_root, D.map_root, map_neg, map_one] at h
  have ht : φ (MvPolynomial.X ()) = t := MvPolynomial.eval₂_X _ _ _
  rw [ht] at h
  exact h

theorem ring_inv' (i : D.T) (t : k) : D.x i t * D.x i (-t) = 1 := by
  simpa using D.ring_inv i (-t)

theorem invert_loop (g : D.Loop k) :
    ∃ h : D.Loop k, D.loop g * D.loop h = 1 ∧ D.loop h * D.loop g = 1 := by
  induction g with
  | nil => exact ⟨[],one_mul _,one_mul _⟩
  | cons z g ih =>
    obtain ⟨h,h₁,h₂⟩ := ih
    refine ⟨h ++ [(z.1,z.2.1,-z.2.2)],?_⟩
    rw [loop_append]
    let i : D.T := (z.1,z.2.1)
    have he : D.loop [(z.1,z.2.1,-z.2.2)] = D.x i (-z.2.2) := by simp [loop,i]
    have hc : D.loop (z :: g) = D.x i z.2.2 * D.loop g := rfl
    rw [he,hc]
    constructor
    · rw [mul_assoc,← mul_assoc (D.loop g),h₁,one_mul,ring_inv']
    · rw [mul_assoc,← mul_assoc (D.x i (-z.2.2)),ring_inv,one_mul,h₂]


variable {F : Type} [Field F] {M : ℕ}

def jets (x : Grid M D.I → F) : D.Loop (PowerSeries F) :=
  (List.ofFn (fun j : Fin M => List.ofFn (fun i : D.I =>
    (true,i,C (x (j,i)) * X ^ j.val)))).flatten

theorem jets_eval (x : Grid M D.I → F) : D.loop (D.jets x) = D.g x := by
  simp only [loop,jets,List.map_flatten,List.map_ofFn,List.prod_flatten,Function.comp_def,g]
  rfl

theorem lift_move (A : D.J → PowerSeries F) (w : D.Word F) :
    D.reduction (Matrix.vecMul A (D.loop (D.transfer C w))) = D.move (D.reduction A) w := by
  have hh : D.transfer constantCoeff (D.transfer C w) = w := by
    simp [transfer,List.map_map,Function.comp_def]
  have hv := D.vec_map constantCoeff A (D.transfer C w)
  rw [hh] at hv
  have hr (z : D.J → PowerSeries F) : D.reduction z = constantCoeff ∘ z := by
    funext i
    exact coeff_zero_eq_constantCoeff_apply _
  rw [hr,hr]
  exact hv

end WJS.Data
end

noncomputable section
open scoped Classical
open PowerSeries
namespace WJS.Data
variable (D : Data) {k : Type} [Field k] [CharZero k] {M : ℕ}

def initial : D.J → k :=
  Sum.elim (fun q => ((D.B (D.e q) (D.e q) : ℤ) : k)⁻¹) (fun _ => 0)

theorem initial_nonzero (i : D.I) :
    D.reading (D.initial : D.J → k) (D.cor (D.a i)) ≠ 0 := by
  have h : D.reading (D.initial : D.J → k) (D.cor (D.a i)) * (D.B (D.a i) (D.a i) : k) =
      (D.ht (D.a i) : k) := by
    rw [reading,ht,Finset.sum_mul,Int.cast_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    have he := congrArg (Int.cast (R := k)) (D.cor_eq (D.rt_a i) q)
    simp only [Int.cast_mul] at he
    have hn : (D.B (D.e q) (D.e q) : k) ≠ 0 :=
      Int.cast_ne_zero.mpr (D.rt_pos (D.rt_e q)).ne'
    dsimp only [initial,Sum.elim_inl]
    rw [mul_right_comm,he,mul_inv_cancel_right₀ hn]
  exact left_ne_zero_of_mul (h ▸ (Int.cast_ne_zero.mpr (D.ht_a i).ne'))

theorem flat_row (A : D.J → PowerSeries k) (hA : D.reduction A = D.initial)
    (b : D.I → k) : ∃ z : D.I → k, ∀ i, D.test A z i = b i := by
  let z := fun i => b i / D.reading (D.initial : D.J → k) (D.cor (D.a i))
  refine ⟨z,fun i => ?_⟩
  have he : D.test A z i = ∑ l, z l * D.pivot D.initial i l := by
    rw [← hA]
    unfold test
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [pivot,reduction,Finset.mul_sum,E_apply,mul_assoc]
  rw [he,Finset.sum_eq_single i]
  · rw [pivot_same]
    exact div_mul_cancel₀ _ (D.initial_nonzero i)
  · intro l _ hli
    apply mul_eq_zero_of_right
    unfold pivot
    apply Finset.sum_eq_zero
    intro j _
    cases j with
    | inr => exact mul_zero _
    | inl q =>
      have h : D.br (.inr (true,l)) (.inr (false,i)) (.inl q) = 0 := by
        by_contra hn
        have hv := D.br_ht _ _ _ hn
        rw [root_cart,root_pos,root_neg,← sub_eq_add_neg] at hv
        exact hli (D.inj (sub_eq_zero.mp hv.symm))
      rw [h,Int.cast_zero,zero_mul]
  · simp

theorem flat_to (A : D.J → PowerSeries k) (hA : D.reduction A = D.initial) (r : ℕ) (hr : r ≤ M) :
    ∃ x : Grid M D.I → k, D.firstZero x ∧ ∀ j : Fin M, j.val < r →
      ∀ i, coeff j.val (D.value A x i) = 0 := by
  induction r with
  | zero => exact ⟨0,fun _ _ => rfl,fun j hj => by omega⟩
  | succ r ih =>
    obtain ⟨x,hx,he⟩ := ih (by omega)
    by_cases hr0 : r = 0
    · subst r
      refine ⟨x,hx,fun j hj i => ?_⟩
      rw [show j.val = 0 by omega,D.cc_value,D.cc_g_zero hx,Matrix.vecMul_one]
      exact (congrFun hA (.inr (false,i))).trans rfl
    obtain ⟨z,hz⟩ := D.flat_row A hA
      (fun i => -coeff r (D.value A (cut x r) i))
    let y := put x r z
    have hy : D.firstZero y := by
      intro w hw
      simp [y,put,hw,Ne.symm hr0,hx w hw]
    have hc (n : ℕ) (hn : n ≤ r) : cut y n = cut x n := by
      ext w
      by_cases hw : w.1.val < n
      · simp [cut,y,put,hw,show w.1.val ≠ r by omega]
      · simp [cut,hw]
    refine ⟨y,hy,fun j hj i => ?_⟩
    rw [D.coeff_value A hy,hc _ (by omega)]
    by_cases h : j.val = r
    · rw [show row y j = z by ext i; simp [y,row,put,h],h]
      rw [hz i,add_neg_cancel]
    · rw [show row y j = row x j by ext i; simp [y,row,put,h],← D.coeff_value A hx]
      exact he j (by omega) i


theorem flat_word (A : D.J → PowerSeries k) (ha : D.reduction A = D.initial) (m : ℕ) :
    ∃ w : D.Loop (PowerSeries k), ∀ j, D.ht (D.root j) < 0 →
      (X : PowerSeries k)^m ∣ Matrix.vecMul A (D.loop w) j := by
  obtain ⟨x,hx,h⟩ := D.flat_to (M := m) A ha m le_rfl
  refine ⟨D.jets x,?_⟩
  rw [jets_eval]
  rintro (q|⟨b,i⟩) hj
  · simp at hj
  cases b
  · rw [X_pow_dvd_iff]
    exact fun n hn => h ⟨n,hn⟩ hn i
  · exact False.elim (hj.asymm (D.ht_a i))

end WJS.Data
end
