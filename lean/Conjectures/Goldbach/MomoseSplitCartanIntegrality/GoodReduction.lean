import Conjectures.CenterManuscripts.PlaneMazurBound.Coordinates

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Conjectures.CenterManuscripts.MazurIsogenyOddIntegrality.GoodReduction in the Goldbach archive (Apache-2.0).

section OrbitCore

/-!
SPDX-License-Identifier: Apache-2.0
Adapted group lemmas from CGandGameEngineLearner/goldbach-proofs
c5da554a9fe50e81035c99b22e0c75c63a87eb54, CenterManuscripts.
MazurFivePotentialGood (carl-joseph-lee) and MazurPrimePoleMultiplicity.
Only the finite orbit argument is extracted, so the two fibres use
a common definition of an affine change of variables.
-/

namespace FiveOrbit
section Group
variable {G : Type} [AddCommGroup G] {H : AddSubgroup G}
def Long (H : AddSubgroup G) : Prop := ∀ P ∈ H, P ≠ 0 → 11 ≤ addOrderOf P

lemma alive {P : G} (hp : 11 ≤ addOrderOf P) {i : ℕ} (hi : 1 ≤ i) (h : i ≤ 10) :
    i • P ≠ 0 := by
  intro e
  have := Nat.le_of_dvd hi (addOrderOf_dvd_iff_nsmul_eq_zero.mpr e)
  omega
end Group
end FiveOrbit

namespace NodalSpectrum
open WeierstrassCurve WeierstrassCurve.Affine FiveOrbit
open scoped Classical
noncomputable section

section Cyclic

variable {G : Type} [AddCommGroup G] {H : AddSubgroup G}

def orbit (H : AddSubgroup G) [Finite H] : Finset G :=
  (Set.toFinite (H : Set G)).toFinset.erase 0

@[simp] lemma mem_orbit [Finite H] {P : G} : P ∈ orbit H ↔ P ≠ 0 ∧ P ∈ H := by
  simp [orbit]

lemma orbit_card [Finite H] : (orbit H).card + 1 = Nat.card H := by
  let := Fintype.ofFinite ↥H
  unfold orbit
  rw [Finset.card_erase_add_one (by simp), Set.Finite.card_toFinset, Nat.card_eq_fintype_card]
  rfl

lemma negative_pair {P : G} (h : 11 ≤ addOrderOf P) : P ≠ -P := by
  intro he
  apply FiveOrbit.alive h (i := 2) (by decide) (by decide)
  rw [two_smul, ← eq_neg_iff_add_eq_zero]
  exact he

/-- Counting an invariant that separates pairs up to sign. -/
lemma count [Finite H] (hl : FiveOrbit.Long H) {B : Type} [DecidableEq B] (f : G → B)
    (sym : ∀ x ∈ orbit H, f (-x) = f x)
    (sep : ∀ x ∈ orbit H, ∀ y ∈ orbit H, f x = f y → x = y ∨ x = -y) :
    Nat.card H = ((orbit H).image f).card * 2 + 1 := by
  have card (b : B) (hb : b ∈ (orbit H).image f) :
      ((orbit H).filter (fun x => f x = b)).card = 2 := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨ne,h⟩ := mem_orbit.mp hx
    have eq : (orbit H).filter (fun y => f y = f x) = {x,-x} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun t => sep y t.1 x hx t.2, ?_⟩
      rintro (rfl|rfl)
      · exact ⟨hx,rfl⟩
      · exact ⟨mem_orbit.mpr ⟨neg_ne_zero.mpr ne,H.neg_mem h⟩,sym x hx⟩
    rw [eq,Finset.card_pair (negative_pair (hl x h ne))]
  rw [← orbit_card, Finset.card_eq_sum_card_image f (orbit H)]
  simp [Finset.sum_congr rfl card]

lemma same_subgroup [Finite H] (hp : (Nat.card H).Prime) {Q : G} (hQ : Q ∈ orbit H) :
    AddSubgroup.zmultiples Q = H := by
  let := Fintype.ofFinite ↥H
  have : Fact (Nat.card H).Prime := ⟨hp⟩
  apply AddSubgroup.eq_of_le_of_card_ge (AddSubgroup.zmultiples_le.mpr (mem_orbit.mp hQ).2)
  rw [Nat.card_zmultiples]
  apply le_of_eq
  symm
  apply addOrderOf_eq_prime _ (mem_orbit.mp hQ).1
  rw [Nat.card_eq_fintype_card]
  exact congrArg H.subtype (show Fintype.card H • (⟨Q,(mem_orbit.mp hQ).2⟩ : H) = 0 from card_nsmul_eq_zero)

lemma orbit_pair [Finite H] {P Q : G} (p : P ∈ orbit H) (q : Q ∈ orbit H)
    (neq : P ≠ Q) (opp : P ≠ -Q) : P + Q ∈ orbit H ∧ P - Q ∈ orbit H := by
  have a := (mem_orbit.mp p).2
  have b := (mem_orbit.mp q).2
  exact ⟨mem_orbit.mpr ⟨fun h => opp (eq_neg_of_add_eq_zero_left h), H.add_mem a b⟩,
    mem_orbit.mpr ⟨sub_ne_zero.mpr neq, H.sub_mem a b⟩⟩

lemma orbit_double [Finite H] (hl : FiveOrbit.Long H) {P : G} (h : P ∈ orbit H) :
    2 • P ∈ orbit H := by
  obtain ⟨ne,hi⟩ := mem_orbit.mp h
  exact mem_orbit.mpr ⟨FiveOrbit.alive (hl _ hi ne) (by decide) (by decide),H.nsmul_mem hi 2⟩

end Cyclic
/-- A nonempty subset of the nonzero orbit cannot be stable under
translation by a generator in both directions. -/
lemma propagate {G : Type} [AddCommGroup G] {H : AddSubgroup G} [Finite H]
    (hp : (Nat.card H).Prime) {B : Type} (f : G → B) (sym : ∀ x ∈ orbit H, f (-x) = f x)
    {r : B} {x : G} (hx : x ∈ orbit H) (he : f x = r)
    (move : ∀ a ∈ orbit H, ∀ b ∈ orbit H, f a = r → f b ≠ r → f (a+b) = r) :
    ∀ y ∈ orbit H, f y = r := by
  intro y hy
  by_contra ne
  have step (z : G) (hz : z ∈ orbit H) (h : f z ≠ r) (k : ℕ) :
      x + k • z ∈ orbit H ∧ f (x + k • z) = r := by
    induction k with
    | zero => simpa only [zero_smul,add_zero] using And.intro hx he
    | succ k ih =>
      rw [succ_nsmul, ← add_assoc]
      have b := (orbit_pair ih.1 hz (fun e => h (e ▸ ih.2))
        (fun e => h ((sym _ hz).symm.trans (e ▸ ih.2)))).1
      exact ⟨b, move _ ih.1 _ hz ih.2 h⟩
  have hmem : -x ∈ AddSubgroup.zmultiples y := by
    rw [same_subgroup hp hy]
    exact H.neg_mem (mem_orbit.mp hx).2
  obtain ⟨n,hn⟩ := AddSubgroup.mem_zmultiples_iff.mp hmem
  have kill (u : G) (e : u = -x) (h : x + u ∈ orbit H) : False :=
    (mem_orbit.mp h).1 (by rw [e,add_neg_cancel])
  cases n with
  | ofNat k => exact kill _ (by simpa using hn) (step y hy ne k).1
  | negSucc k =>
    obtain ⟨nz,hi⟩ := mem_orbit.mp hy
    have b := step (-y) (mem_orbit.mpr ⟨neg_ne_zero.mpr nz,H.neg_mem hi⟩)
      (by rwa [sym _ hy]) (k+1)
    exact kill _ (by simpa only [show Int.negSucc k = -(↑(k+1 : ℕ) : ℤ) by omega,
      neg_smul, natCast_zsmul, smul_neg] using hn) b.1

end
end NodalSpectrum

end OrbitCore

section KummerOrbit

/-!
Kummer-coordinate equations on a cyclic orbit, including the two small
residue characteristics. The product formula is useful here because it
does not require cancellation of 2. We use the indexing and pair-count
lemmas of the verified MazurPrimePoleMultiplicity module.
-/

open scoped Classical
open NodalSpectrum WeierstrassCurve WeierstrassCurve.Affine
noncomputable section
namespace MazurLocal

structure Coeff (R : Type) where
  b₂ : R
  b₄ : R
  b₆ : R
  b₈ : R

variable {R S : Type} [CommRing R] [CommRing S]

def data (E : WeierstrassCurve R) : Coeff R := ⟨E.b₂,E.b₄,E.b₆,E.b₈⟩

def Coeff.prod (B : Coeff R) (x y : R) :=
  (x*y)^2 - B.b₄*(x*y) - B.b₆*(x+y) - B.b₈

def Coeff.sum (B : Coeff R) (x y : R) :=
  2*(x+y)*(x*y) + B.b₂*(x*y) + B.b₄*(x+y) + B.b₆

def Coeff.disc (B : Coeff R) :=
  -B.b₂^2*B.b₈ - 8*B.b₄^3 - 27*B.b₆^2 + 9*B.b₂*B.b₄*B.b₆

def Coeff.map (B : Coeff R) (f : R →+* S) : Coeff S :=
  ⟨f B.b₂, f B.b₄, f B.b₆, f B.b₈⟩

variable {G : Type} [AddCommGroup G] {H : AddSubgroup G} [Finite H]

structure Table (H : AddSubgroup G) [Finite H] (B : Coeff R) (x : G → R) : Prop where
  sym : ∀ i ∈ orbit H, x (-i) = x i
  dbl : ∀ i ∈ orbit H, B.prod (x i) (x i) = B.sum (x i) (x i) * x (2 • i)
  pair : ∀ i ∈ orbit H, ∀ j ∈ orbit H, i ≠ j → i ≠ -j →
    B.prod (x i) (x j) = (x i - x j)^2 * (x (i+j) * x (i-j)) ∧
    B.sum (x i) (x j) = (x i - x j)^2 * (x (i+j) + x (i-j))

variable {B : Coeff R} {x : G → R}

theorem Table.map (h : Table H B x) (f : R →+* S) :
    Table H (B.map f) (fun i => f (x i)) := by
  refine ⟨fun i hi => congrArg f (h.sym i hi),fun i hi => ?_,fun i hi j hj hn ho => ?_⟩
  · simpa [Coeff.prod,Coeff.sum,Coeff.map,map_ofNat] using congrArg f (h.dbl i hi)
  · obtain ⟨a,b⟩ := h.pair i hi j hj hn ho
    simpa [Coeff.prod,Coeff.sum,Coeff.map,map_ofNat] using And.intro (congrArg f a) (congrArg f b)

theorem Table.of_map (f : R →+* S) (hf : Function.Injective f)
    (h : Table H (B.map f) (fun i => f (x i))) : Table H B x := by
  refine ⟨fun i hi => hf (h.sym i hi),fun i hi => hf ?_,fun i hi j hj hn ho => ?_⟩
  · simpa [Coeff.prod,Coeff.sum,Coeff.map,map_ofNat] using h.dbl i hi
  · obtain ⟨a,b⟩ := h.pair i hi j hj hn ho
    exact ⟨hf (by simpa [Coeff.prod,Coeff.map] using a),
      hf (by simpa [Coeff.sum,Coeff.map,map_ofNat] using b)⟩

def Coeff.scale (B : Coeff R) (t : R) : Coeff R :=
  ⟨B.b₂*t,B.b₄*t^2,B.b₆*t^3,B.b₈*t^4⟩

theorem Table.scale (h : Table H B x) (t : R) :
    Table H (B.scale t) (fun i => x i * t) := by
  refine ⟨fun i hi => by rw [h.sym i hi],fun i hi => ?_,fun i hi j hj hn ho => ?_⟩
  · have e := h.dbl i hi
    unfold Coeff.prod Coeff.sum at e
    simp only [Coeff.prod,Coeff.sum,Coeff.scale]
    linear_combination t^4 * e
  · obtain ⟨e,f⟩ := h.pair i hi j hj hn ho
    unfold Coeff.prod at e
    unfold Coeff.sum at f
    simp only [Coeff.prod,Coeff.sum,Coeff.scale]
    constructor
    · linear_combination t^4 * e
    · linear_combination t^3 * f

theorem Table.congr {y : G → R} (h : Table H B x) (hl : FiveOrbit.Long H)
    (he : ∀ i ∈ orbit H, y i = x i) : Table H B y := by
  refine ⟨fun i hi => ?_,fun i hi => ?_,fun i hi j hj hn ho => ?_⟩
  · obtain ⟨hn,hm⟩ := mem_orbit.mp hi
    rw [he _ (mem_orbit.mpr ⟨neg_ne_zero.mpr hn,H.neg_mem hm⟩),he _ hi,h.sym i hi]
  · rw [he _ hi,he _ (orbit_double hl hi)]
    exact h.dbl i hi
  · obtain ⟨ha,hs⟩ := orbit_pair hi hj hn ho
    rw [he _ hi,he _ hj,he _ ha,he _ hs]
    exact h.pair i hi j hj hn ho

section Point
variable {F : Type} [Field F] [DecidableEq F] {E : WeierstrassCurve F}

omit [DecidableEq F] in
theorem repX (P : E.toAffine.Point) (h : P ≠ 0) :
    P.xRep 0 = FiveOrbit.X P ∧ P.xRep 1 = 1 := by
  cases P with
  | zero => exact (h rfl).elim
  | some => exact ⟨rfl,rfl⟩

theorem pair_eq (P Q : E.toAffine.Point) (hP : P ≠ 0) (hQ : Q ≠ 0) :
    ∃ t : F, t ≠ 0 ∧
      t • (P+Q).sym2x (P-Q) =
        ![(data E).prod (FiveOrbit.X P) (FiveOrbit.X Q),
          (data E).sum (FiveOrbit.X P) (FiveOrbit.X Q),
          (FiveOrbit.X P - FiveOrbit.X Q)^2] := by
  obtain ⟨t,ht,e⟩ := Point.sym2x_add_sub_eq_addSubMap_sym2x P Q
  refine ⟨t,ht,e.trans ?_⟩
  cases P with
  | zero => exact (hP rfl).elim
  | some x y h =>
    cases Q with
    | zero => exact (hQ rfl).elim
    | some z w k => exact Point.addSubMap_sym2x_some_some h k

theorem point_table (A : AddSubgroup E.toAffine.Point) [Finite A] (hl : FiveOrbit.Long A) :
    Table A (data E) FiveOrbit.X := by
  refine ⟨fun i _ => by cases i <;> rfl,fun i hi => ?_,fun i hi j hj hn ho => ?_⟩
  · have ne := (mem_orbit.mp hi).1
    obtain ⟨t,_,e⟩ := pair_eq i i ne ne
    rw [sub_self,← two_smul ℕ i] at e
    obtain ⟨hx,hz⟩ := repX _ (mem_orbit.mp (orbit_double hl hi)).1
    have h₀ := congrFun e 0
    have h₁ := congrFun e 1
    change t * ((2 • i).xRep 0 * 1) = _ at h₀
    change t * ((2 • i).xRep 0 * 0 + (2 • i).xRep 1 * 1) = _ at h₁
    rw [hx,mul_one] at h₀
    rw [hz,mul_zero,zero_add,mul_one,mul_one] at h₁
    exact h₀.symm.trans (congrArg (fun z => z * FiveOrbit.X (2 • i)) h₁)
  · obtain ⟨ha,hs⟩ := orbit_pair hi hj hn ho
    obtain ⟨ra,ua⟩ := repX _ (mem_orbit.mp ha).1
    obtain ⟨rs,us⟩ := repX _ (mem_orbit.mp hs).1
    obtain ⟨t,_,e⟩ := pair_eq i j (mem_orbit.mp hi).1 (mem_orbit.mp hj).1
    have h₀ := congrFun e 0
    have h₁ := congrFun e 1
    have h₂ := congrFun e 2
    change t * ((i+j).xRep 1 * (i-j).xRep 1) = (FiveOrbit.X i - FiveOrbit.X j)^2 at h₂
    rw [ua,us,mul_one,mul_one] at h₂
    change t * ((i+j).xRep 0 * (i-j).xRep 0) = _ at h₀
    change t * ((i+j).xRep 0 * (i-j).xRep 1 + (i+j).xRep 1 * (i-j).xRep 0) = _ at h₁
    rw [h₂,ra,rs] at h₀
    rw [h₂,ra,rs,ua,us,mul_one,one_mul] at h₁
    exact ⟨h₀.symm,h₁.symm⟩

end Point
end MazurLocal

end
end KummerOrbit

section KummerSingular

/-! Collision detection and exclusion of the scaled cuspidal fibre. -/

open scoped Classical
open NodalSpectrum
noncomputable section
namespace MazurLocal

variable {G F : Type} [AddCommGroup G] [Field F]
  {H : AddSubgroup G} [Finite H] {B : Coeff F} {x : G → F}

theorem common_root (h : B.b₂*B.b₆ = B.b₄^2 + 4*B.b₈) (z : F)
    (hp : B.prod z z = 0) (hs : B.sum z z = 0) : B.disc = 0 := by
  let u := B.b₂ + 12*z
  let v := B.b₄ + B.b₂*z + 6*z^2
  let w := B.sum z z
  let t := z*w - B.prod z z
  have ht : t = 0 := by simp only [t,w,hp,hs,mul_zero,sub_zero]
  have hw : w = 0 := hs
  have he : u*w = v^2 + 4*t := by
    unfold t w u v Coeff.sum Coeff.prod
    linear_combination h
  have hv : v = 0 := by
    rw [ht,hw,mul_zero,mul_zero,add_zero] at he
    exact sq_eq_zero_iff.mp he.symm
  have d : B.disc = -u^2*t - 8*v^3 - 27*w^2 + 9*u*v*w := by
    unfold t w u v Coeff.sum Coeff.prod Coeff.disc
    linear_combination (-6*B.b₂*z-36*z^2) * h
  rw [d,hv,hw,ht]
  ring

theorem Table.separates (h : Table H B x) (rel : B.b₂*B.b₆ = B.b₄^2 + 4*B.b₈)
    (hd : B.disc ≠ 0) {i j : G} (hi : i ∈ orbit H) (hj : j ∈ orbit H)
    (e : x i = x j) : i = j ∨ i = -j := by
  by_contra! ne
  obtain ⟨a,b⟩ := h.pair i hi j hj ne.1 ne.2
  rw [e,sub_self,zero_pow (by decide : 2 ≠ 0),zero_mul] at a b
  exact hd (common_root rel (x j) a b)

def cusp (R : Type) [CommRing R] : Coeff R := ⟨0,0,0,0⟩

theorem cusp_nonzero (hp : (Nat.card H).Prime) (ht : Table H (cusp F) x)
    (h1 : ∃ z ∈ orbit H, x z ≠ 0) (i : G) (hi : i ∈ orbit H) : x i ≠ 0 := by
  intro he
  obtain ⟨z,hz,hne⟩ := h1
  apply hne
  refine propagate hp x ht.sym hi he ?_ z hz
  intro a ha b hb h k
  have ne : a ≠ b := fun u => k (u ▸ h)
  have op : a ≠ -b := fun u => k ((ht.sym b hb).symm.trans (u ▸ h))
  obtain ⟨h₀,h₁⟩ := ht.pair a ha b hb ne op
  simp only [Coeff.prod,Coeff.sum,cusp,h,zero_mul,mul_zero,zero_pow (by decide : 2 ≠ 0),
    sub_zero,zero_sub,neg_sq,add_zero] at h₀ h₁
  have e := (mul_eq_zero.mp h₀.symm).resolve_left (pow_ne_zero 2 k)
  have d := (mul_eq_zero.mp h₁.symm).resolve_left (pow_ne_zero 2 k)
  rcases mul_eq_zero.mp e with a|a
  · exact a
  rwa [a,add_zero] at d

section Para

variable {R : Type} [CommRing R]

def Para (H : AddSubgroup G) (f : G → R) : Prop :=
  f 0 = 0 ∧ ∀ i ∈ H, ∀ j ∈ H, f (i+j) + f (i-j) = 2*(f i + f j)

theorem para_of_pairs (f : G → R) (hf : f 0 = 0)
    (neg : ∀ i ∈ H, f (-i) = f i)
    (dbl : ∀ i ∈ orbit H, f (2 • i) = 4*f i)
    (pair : ∀ i ∈ orbit H, ∀ j ∈ orbit H, i ≠ j → i ≠ -j →
      f (i+j) + f (i-j) = 2*(f i + f j)) : Para H f := by
  refine ⟨hf,fun i hi j hj => ?_⟩
  by_cases ij : j = 0
  · rw [ij,hf,add_zero,sub_zero]
    ring
  have ju := mem_orbit.mpr ⟨ij,hj⟩
  by_cases iz : i = 0
  · rw [iz,hf,zero_add,zero_sub,neg _ hj]
    ring
  have iu := mem_orbit.mpr ⟨iz,hi⟩
  by_cases e : i = j
  · rw [e,sub_self,hf,← two_smul ℕ j,dbl _ ju]
    ring
  by_cases a : i = -j
  · rw [a,neg_add_cancel,neg _ hj,hf,show -j-j = -(2 • j) by rw [two_smul]; abel,neg _ (H.nsmul_mem hj 2),dbl _ ju]
    ring
  exact pair _ iu _ ju e a

theorem Para.squares {f : G → R} (h : Para H f) (i : G) (hi : i ∈ H) (n : ℕ) :
    f (n • i) = (n : R)^2 * f i := by
  induction n using Nat.twoStepInduction with
  | zero => simp [h.1]
  | one => simp
  | more n h₀ h₁ =>
    have e := h.2 _ (H.nsmul_mem hi (n+1)) _ hi
    rw [← succ_nsmul,show (n+1) • i - i = n • i by rw [succ_nsmul,add_sub_cancel_right],h₀,h₁] at e
    push_cast at e ⊢
    linear_combination e

theorem Para.period {f : G → R} (h : Para H f) (i : G) (hi : i ∈ H)
    (n : ℕ) (hn : n • i = 0) : (n:R)^2 * f i = 0 ∧ 2*(n:R)*f i = 0 := by
  have a := h.squares i hi n
  have b := h.squares i hi (n+1)
  rw [hn,h.1] at a
  rw [succ_nsmul,hn,zero_add,Nat.cast_add,Nat.cast_one] at b
  exact ⟨a.symm,by linear_combination a - b⟩

end Para
end MazurLocal

end
end KummerSingular

section KummerInverse

/-!
Reciprocal coordinates work uniformly on a fibre whose nonzero elements
avoid x = 0. The formulas also hold on thickened fibres with nilpotents.
-/

open scoped Classical
open NodalSpectrum
noncomputable section
namespace MazurLocal

variable {R : Type} [CommRing R]

def coeffD (B : Coeff R) (r s : R) :=
  1 - B.b₄*(r*s) - B.b₆*(r+s)*(r*s) - B.b₈*(r*s)^2

def coeffL (B : Coeff R) (r s : R) :=
  2*(r+s) + B.b₂*(r*s) + B.b₄*(r+s)*(r*s) + B.b₆*(r*s)^2

theorem mul_prod (B : Coeff R) {x y r s : R} (hr : x*r = 1) (hs : y*s = 1) :
    B.prod x y * (r*s)^2 = coeffD B r s := by
  calc
    _ = (x*r*(y*s))^2 - B.b₄*(x*r*(y*s))*(r*s) -
        B.b₆*(x*r*s+y*s*r)*(r*s) - B.b₈*(r*s)^2 := by unfold Coeff.prod; ring
    _ = _ := by rw [hr,hs]; unfold coeffD; ring

theorem mul_sum (B : Coeff R) {x y r s : R} (hr : x*r = 1) (hs : y*s = 1) :
    B.sum x y * (r*s)^2 = coeffL B r s := by
  calc
    _ = 2*(x*r*s+y*s*r)*(x*r*(y*s)) + B.b₂*(x*r*(y*s))*(r*s) +
        B.b₄*(x*r*s+y*s*r)*(r*s) + B.b₆*(r*s)^2 := by unfold Coeff.sum; ring
    _ = _ := by rw [hr,hs]; unfold coeffL; ring

theorem inverse_rel {B : Coeff R} {x y r s u v : R} (hr : x*r = 1) (hs : y*s = 1)
    (h₁ : B.prod x y * (u+v) = B.sum x y) (h₀ : B.prod x y * (u*v) = (x-y)^2) :
    coeffD B r s * (u+v) = coeffL B r s ∧ coeffD B r s * (u*v) = (r-s)^2 := by
  rw [← mul_prod B hr hs, ← mul_sum B hr hs]
  constructor
  · rw [mul_right_comm,h₁]
  rw [mul_right_comm,h₀,← mul_pow]
  calc
    _ = (x*r*s-y*s*r)^2 := by ring
    _ = _ := by rw [hr,hs]; ring

variable {G : Type} [AddCommGroup G] {H : AddSubgroup G} [Finite H]
  {B : Coeff R} {x : G → R}

theorem Table.inverse_para (h : Table H B x) (hl : FiveOrbit.Long H)
    (r : G → R) (hr : ∀ i ∈ orbit H, x i * r i = 1) (hz : r 0 = 0)
    (T : R → R) (t0 : T 0 = 0)
    (eqn : ∀ a b u v : R, coeffD B a b * (u+v) = coeffL B a b →
      coeffD B a b * (u*v) = (a-b)^2 → T u + T v = 2*(T a + T b)) :
    Para H (fun i => T (r i)) := by
  apply para_of_pairs
  · rw [hz,t0]
  · intro i hi
    by_cases e : i = 0
    · rw [e,neg_zero]
    have a := mem_orbit.mpr ⟨e,hi⟩
    have b := mem_orbit.mpr ⟨neg_ne_zero.mpr e,H.neg_mem hi⟩
    have hr' := hr _ b
    rw [h.sym _ a] at hr'
    rw [show r (-i) = r i by
      calc
        _ = (x i*r i) * r (-i) := by rw [hr _ a,one_mul]
        _ = (x i*r (-i)) * r i := mul_right_comm _ _ _
        _ = _ := by rw [hr',one_mul]]
  · intro i hi
    have e := h.dbl _ hi
    have a : B.prod (x i) (x i) * (r (2 • i) + 0) = B.sum (x i) (x i) := by
      rw [e,add_zero,mul_assoc,hr _ (orbit_double hl hi),mul_one]
    have b : B.prod (x i) (x i) * (r (2 • i)*0) = (x i-x i)^2 := by simp
    obtain ⟨d,l⟩ := inverse_rel (hr _ hi) (hr _ hi) a b
    have E := eqn _ _ _ _ d l
    rw [t0] at E
    linear_combination E
  · intro i hi j hj hn ho
    obtain ⟨u,v⟩ := orbit_pair hi hj hn ho
    obtain ⟨p,s⟩ := h.pair i hi j hj hn ho
    have a : B.prod (x i) (x j) * (r (i+j) + r (i-j)) = B.sum (x i) (x j) := by
      rw [p,s,mul_assoc]
      congr 1
      calc
        _ = x (i-j)*(x (i+j)*r (i+j)) + x (i+j)*(x (i-j)*r (i-j)) := by ring
        _ = _ := by rw [hr _ u,hr _ v]; ring
    have b : B.prod (x i) (x j) * (r (i+j)*r (i-j)) = (x i-x j)^2 := by
      rw [p,mul_assoc,mul_mul_mul_comm (x (i+j)),hr _ u,hr _ v,mul_one,mul_one]
    obtain ⟨d,l⟩ := inverse_rel (hr _ hi) (hr _ hj) a b
    exact eqn _ _ _ _ d l

theorem cusp_impossible {F : Type} [Field F] {f : G → F}
    (hl : FiveOrbit.Long H) (hp : (Nat.card H).Prime) (hn : (Nat.card H : F) ≠ 0)
    (h : Table H (cusp F) f) (h1 : ∃ z ∈ orbit H, f z ≠ 0) : False := by
  let r (i : G) := if i = 0 then (0:F) else (f i)⁻¹
  have hr (i) (hi : i ∈ orbit H) : f i*r i = 1 := by
    rw [show r i = (f i)⁻¹ by simp [r,(mem_orbit.mp hi).1]]
    exact mul_inv_cancel₀ (cusp_nonzero hp h h1 i hi)
  have l := h.inverse_para hl r hr (by simp [r]) id rfl (by
    intro a b u v e _
    simpa [coeffD,coeffL,cusp] using e)
  obtain ⟨z,hz,_⟩ := h1
  have hcard : Nat.card H = addOrderOf z := by
    rw [← same_subgroup hp hz, Nat.card_zmultiples]
  have hzero := (l.period z (mem_orbit.mp hz).2 (Nat.card H)
    (by rw [hcard]; exact addOrderOf_nsmul_eq_zero _)).1
  have he : r z = 0 := (mul_eq_zero.mp hzero).resolve_left (pow_ne_zero 2 hn)
  have ht := hr z hz
  rw [he,mul_zero] at ht
  exact zero_ne_one ht

end MazurLocal

end
end KummerInverse

section PotentialGood

/-!
Potential good models over an algebraically closed valued field.
The two families cover the dyadic and odd cases including residue
characteristics 2 and 3. No criterion for semistable reduction is used.
-/

open WeierstrassCurve Polynomial
noncomputable section
namespace MazurLocal

variable {K Γ : Type} [Field K] [CharZero K] [IsAlgClosed K]
  [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)

def Bounded (B : Coeff K) : Prop :=
  v B.b₂ ≤ 1 ∧ v B.b₄ ≤ 1 ∧ v B.b₆ ≤ 1 ∧ v B.b₈ ≤ 1

structure Good (E : WeierstrassCurve K) : Prop where
  coeff : Bounded v (data E)
  disc : v E.Δ = 1

theorem root_two (j : K) : ∃ y : K, y*(y-24)^3 = j*(y-27) := by
  let f : K[X] := X*(X-24)^3 - C j*(X-27)
  have hd : f.degree ≠ 0 := by
    intro h
    have e := eq_C_of_natDegree_eq_zero (show f.natDegree = 0 by rw [natDegree,h]; rfl)
    have h₁ : f.eval 0 = f.eval 24 := by rw [e,eval_C,eval_C]
    have h₂ : f.eval 0 = f.eval 27 := by rw [e,eval_C,eval_C]
    simp only [f,eval_sub,eval_mul,eval_X,eval_pow,eval_C,eval_ofNat] at h₁ h₂
    have : (5832:K) = 0 := by linear_combination 9*h₁ - 8*h₂
    norm_num at this
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_root f hd
  refine ⟨y,sub_eq_zero.mp ?_⟩
  simpa only [IsRoot.def,f,eval_sub,eval_mul,eval_X,eval_pow,eval_C,eval_ofNat] using hy

theorem root_odd (j : K) : ∃ y : K, 256*(y+3)^3 = j*(y+4) := by
  let f : K[X] := 256*(X+3)^3 - C j*(X+4)
  have hd : f.degree ≠ 0 := by
    intro h
    have e := eq_C_of_natDegree_eq_zero (show f.natDegree = 0 by rw [natDegree,h]; rfl)
    have h₁ : f.eval (-3) = f.eval (-4) := by rw [e,eval_C,eval_C]
    have h₂ : f.eval 0 = f.eval (-4) := by rw [e,eval_C,eval_C]
    simp only [f,eval_add,eval_sub,eval_mul,eval_X,eval_pow,eval_C,eval_ofNat] at h₁ h₂
    have : (6144:K) = 0 := by linear_combination h₂ - 4*h₁
    norm_num at this
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_root f hd
  refine ⟨y,sub_eq_zero.mp ?_⟩
  simpa only [IsRoot.def,f,eval_add,eval_sub,eval_mul,eval_X,eval_pow,eval_C,eval_ofNat] using hy

omit [IsAlgClosed K] [CharZero K] in
theorem nat_bound (n : ℕ) : v (n : K) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact v.map_add_le ih (map_one v).le

omit [IsAlgClosed K] [CharZero K] in
theorem le_of_pow {x : K} {n : ℕ} (h : v (x^n) ≤ 1) (hn : n ≠ 0) : v x ≤ 1 := by
  rw [map_pow] at h
  exact le_of_not_gt fun he => (one_lt_pow₀ he hn).not_ge h

theorem good_two {j : K} (hj : v j ≤ 1) (h2 : v 2 < 1) :
    ∃ E : WeierstrassCurve K, Good v E ∧ E.c₄^3 = j * E.Δ := by
  obtain ⟨y,he⟩ := root_two j
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq y (n := 3) (by decide)
  have h3 : v 3 = 1 := by
    rw [show (3:K) = 1 + 2 by norm_num, v.map_add_eq_of_lt_left (by rwa [map_one]),map_one]
  have h24 : v 24 < 1 := by
    rw [show (24:K) = 2 * 12 by norm_num,map_mul]
    exact (mul_le_of_le_one_right zero_le (by simpa using nat_bound v 12)).trans_lt h2
  have h27 : v 27 = 1 := by rw [show (27:K) = 3^3 by norm_num,map_pow,h3,one_pow]
  have hy : v y ≤ 1 := by
    by_contra! ht
    have hv := congrArg v he
    rw [map_mul,map_pow,v.map_sub_eq_of_lt_left (h24.trans ht),map_mul,
      v.map_sub_eq_of_lt_left (h27.trans_lt ht)] at hv
    exact (mul_lt_mul_of_pos_left (one_lt_pow₀ ht (by decide : 3 ≠ 0))
      (zero_lt_one.trans ht) |>.trans_le hv.le).not_ge
        (by rw [mul_one];exact mul_le_of_le_one_left zero_le hj)
  have hΔ : v (y-27) = 1 := by
    refine (v.map_sub_le hy h27.le).eq_or_lt.resolve_right fun h => ?_
    have uy : v y = 1 := by
      rw [show y = (y-27)+27 by ring,v.map_add_eq_of_lt_right (h.trans_eq h27.symm),h27]
    have hv := congrArg v he
    rw [map_mul,map_pow,v.map_sub_eq_of_lt_left (h24.trans_eq uy.symm),uy,one_pow,one_mul,
      map_mul] at hv
    exact ((mul_le_of_le_one_left zero_le hj).trans_lt h).ne hv.symm
  have ux : v x ≤ 1 := le_of_pow v (hx.symm ▸ hy : v (x^3) ≤ 1) (by decide : 3 ≠ 0)
  let E : WeierstrassCurve K := ⟨x,0,1,0,0⟩
  have hd : E.Δ = y-27 := by
    rw [← hx]
    simp [E,Δ,b₂,b₄,b₆,b₈]
    <;> ring
  have hc : E.c₄ = x*(y-24) := by
    rw [← hx]
    simp [E,c₄,b₂,b₄]
    <;> ring
  refine ⟨E,⟨?_,by rwa [hd]⟩,by rw [hc,hd,mul_pow,hx,he]⟩
  simp [Bounded,data,E,b₂,b₄,b₆,b₈,map_pow,ux,pow_le_one₀ zero_le ux]

theorem good_odd {j : K} (hj : v j ≤ 1) (h2 : v 2 = 1) :
    ∃ E : WeierstrassCurve K, Good v E ∧ E.c₄^3 = j * E.Δ := by
  obtain ⟨y,he⟩ := root_odd j
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq y (n := 2) (by decide)
  have h3 : v 3 ≤ 1 := by simpa using nat_bound v 3
  have h4 : v 4 = 1 := by rw [show (4:K) = 2^2 by norm_num,map_pow,h2,one_pow]
  have h16 : v 16 = 1 := by rw [show (16:K) = 2^4 by norm_num,map_pow,h2,one_pow]
  have h256 : v 256 = 1 := by rw [show (256:K) = 2^8 by norm_num,map_pow,h2,one_pow]
  have hy : v y ≤ 1 := by
    by_contra! ht
    have hv := congrArg v he
    rw [map_mul,h256,one_mul,map_pow,v.map_add_eq_of_lt_left (h3.trans_lt ht),map_mul,
      v.map_add_eq_of_lt_left (h4.trans_lt ht)] at hv
    have hh : v y < v y ^ 3 := by
      rw [show 3 = (1:ℕ)+2 by decide,pow_add,pow_one]
      exact lt_mul_of_one_lt_right (zero_lt_one.trans ht) (one_lt_pow₀ ht (by decide))
    exact hh.not_ge (hv.le.trans (mul_le_of_le_one_left zero_le hj))
  have hΔ : v (y+4) = 1 := by
    refine (v.map_add_le hy h4.le).eq_or_lt.resolve_right fun h => ?_
    have uy : v (y+3) = 1 := by
      rw [show y+3 = (y+4)-1 by ring,v.map_sub_eq_of_lt_right (by rwa [map_one]),map_one]
    have hv := congrArg v he
    rw [map_mul,h256,one_mul,map_pow,uy,one_pow,map_mul] at hv
    exact ((mul_le_of_le_one_left zero_le hj).trans_lt h).ne hv.symm
  have ux : v x ≤ 1 := le_of_pow v (hx.symm ▸ hy : v (x^2) ≤ 1) (by decide : 2 ≠ 0)
  let E : WeierstrassCurve K := ⟨0,x,0,-1,0⟩
  have hd : E.Δ = 16*(y+4) := by
    rw [← hx]
    simp [E,Δ,b₂,b₄,b₆,b₈]
    <;> ring
  have hc : E.c₄ = 16*(y+3) := by
    rw [← hx]
    simp [E,c₄,b₂,b₄]
    <;> ring
  refine ⟨E,⟨?_,by rw [hd,map_mul,h16,hΔ,one_mul]⟩,?_⟩
  · simp [Bounded,data,E,b₂,b₄,b₆,b₈,map_mul,h4,h2,ux]
  rw [hc,hd]
  linear_combination 16 * he

theorem good_model {j : K} (hj : v j ≤ 1) :
    ∃ E : WeierstrassCurve K, ∃ _ : E.IsElliptic, Good v E ∧ E.j = j := by
  have t : v 2 ≤ 1 := by simpa using nat_bound v 2
  obtain ⟨E,hg,hc⟩ := t.eq_or_lt.elim (good_odd v hj) (good_two v hj)
  have hn : E.Δ ≠ 0 := fun h => zero_ne_one ((by rw [← v.map_zero,← h] : 0 = v E.Δ).trans hg.disc)
  let hE := (E.isElliptic_iff).mpr (isUnit_iff_ne_zero.mpr hn)
  refine ⟨E,hE,hg,?_⟩
  rw [E.j_eq,hc]
  field_simp

end MazurLocal

end
end PotentialGood

section OrbitReduction

/-!
On a good model the abscissae in a cyclic prime-to-residue-characteristic
orbit are integral and pairwise separated up to sign. This argument
works over a nondiscrete valuation and in residue characteristic two.
-/

open scoped Classical
open IsLocalRing NodalSpectrum
noncomputable section
namespace MazurLocal

variable {K Γ G : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
  (v : Valuation K Γ) [AddCommGroup G] {H : AddSubgroup G} [Finite H]

theorem reduction_zero (x : v.integer) : residue _ x = 0 ↔ v x.val < 1 := by
  rw [residue_eq_zero_iff,mem_maximalIdeal,mem_nonunits_iff,
    Valuation.Integer.not_isUnit_iff_valuation_lt_one]

theorem unit_reduction (x : v.integer) (h : v x.val = 1) : residue _ x ≠ 0 :=
  fun e => (reduction_zero v x |>.mp e).ne h

theorem lift_table {B : Coeff K} {x : G → K} (h : Table H B x)
    (hL : FiveOrbit.Long H) (hb : Bounded v B) (hx : ∀ i ∈ orbit H, v (x i) ≤ 1) :
    ∃ D : Coeff v.integer, ∃ y : G → v.integer,
      D.map v.integer.subtype = B ∧ (∀ i ∈ orbit H, (y i).val = x i) ∧ Table H D y := by
  let D : Coeff v.integer := ⟨⟨B.b₂,hb.1⟩,⟨B.b₄,hb.2.1⟩,⟨B.b₆,hb.2.2.1⟩,⟨B.b₈,hb.2.2.2⟩⟩
  let y (i : G) : v.integer := if hi : i ∈ orbit H then ⟨x i,hx i hi⟩ else 0
  have he (i : G) (hi : i ∈ orbit H) : (y i).val = x i := by simp only [y, dite_eq_left hi]
  refine ⟨D,y,rfl,he,Table.of_map v.integer.subtype (fun _ _ e => Subtype.ext e) ?_⟩
  exact h.congr hL he

theorem small_coeff {B : Coeff K} (hb : Bounded v B) {z : K} (hz : v z < 1) :
    v (B.scale z).b₂ < 1 ∧ v (B.scale z).b₄ < 1 ∧
      v (B.scale z).b₆ < 1 ∧ v (B.scale z).b₈ < 1 := by
  have aux {x : K} (hx : v x ≤ 1) {n : ℕ} (hn : n ≠ 0) : v (x*z^n) < 1 := by
    rw [map_mul,map_pow]
    exact (mul_le_of_le_one_left zero_le hx).trans_lt (pow_lt_one₀ zero_le hz hn)
  refine ⟨?_,aux hb.2.1 (by decide),aux hb.2.2.1 (by decide),aux hb.2.2.2 (by decide)⟩
  change v (B.b₂*z) < 1
  rw [map_mul]
  exact (mul_le_of_le_one_left zero_le hb.1).trans_lt hz

theorem good_integral {B : Coeff K} {x : G → K} (h : Table H B x)
    (hL : FiveOrbit.Long H) (hp : (Nat.card H).Prime) (hu : v (Nat.card H : K) = 1)
    (hb : Bounded v B) (i : G) (hi : i ∈ orbit H) : v (x i) ≤ 1 := by
  by_contra! high
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image (orbit H) (fun j => v (x j)) ⟨i,hi⟩
  have ht := high.trans_le (hmax i hi)
  let z := (x j)⁻¹
  have hz : v z < 1 := by rw [show z = (x j)⁻¹ from rfl,map_inv₀];exact inv_lt_one_of_one_lt₀ ht
  have hxx (k : G) (hk : k ∈ orbit H) : v (x k*z) ≤ 1 := by
    rw [map_mul,show z = (x j)⁻¹ from rfl,map_inv₀,← div_eq_mul_inv]
    exact (div_le_one₀ (zero_lt_one.trans ht)).mpr (hmax k hk)
  obtain ⟨h₂,h₄,h₆,h₈⟩ := small_coeff v hb hz
  obtain ⟨D,y,hD,hy,hT⟩ := lift_table v (h.scale z) hL ⟨h₂.le,h₄.le,h₆.le,h₈.le⟩ hxx
  let π := residue v.integer
  have hD' : D.map π = cusp (ResidueField v.integer) := by
    rw [← hD] at h₂ h₄ h₆ h₈
    unfold Coeff.map π cusp
    rw [(reduction_zero v D.b₂).mpr h₂,(reduction_zero v D.b₄).mpr h₄,
      (reduction_zero v D.b₆).mpr h₆,(reduction_zero v D.b₈).mpr h₈]
  have hm := hT.map π
  rw [hD'] at hm
  have hn : (Nat.card H : ResidueField v.integer) ≠ 0 := by
    rw [← map_natCast π]
    apply unit_reduction
    change v (v.integer.subtype (Nat.card H : v.integer)) = 1
    rwa [map_natCast]
  refine cusp_impossible hL hp hn hm ⟨j,hj,unit_reduction v _ ?_⟩
  rw [hy j hj,map_mul,show z = (x j)⁻¹ from rfl,map_inv₀,mul_inv_cancel₀ (zero_lt_one.trans ht).ne']

theorem good_apart {E : WeierstrassCurve K} {x : G → K} (h : Table H (data E) x)
    (hL : FiveOrbit.Long H) (hp : (Nat.card H).Prime) (hu : v (Nat.card H : K) = 1)
    (hg : Good v E) (i : G) (hi : i ∈ orbit H) (j : G) (hj : j ∈ orbit H)
    (hn : i ≠ j) (ho : i ≠ -j) : v (x i - x j) = 1 := by
  have hx := good_integral v h hL hp hu hg.coeff
  obtain ⟨D,y,hD,hy,hT⟩ := lift_table v h hL hg.coeff hx
  let π := residue v.integer
  have hd : D.disc.val = E.Δ := by
    change v.integer.subtype D.disc = _
    rw [show v.integer.subtype D.disc = (D.map v.integer.subtype).disc by
      simp only [Coeff.disc,Coeff.map,map_ofNat,map_mul,map_pow,map_sub,map_add,map_neg],hD]
    rfl
  have hrel : D.b₂*D.b₆ = D.b₄^2 + 4*D.b₈ := by
    apply Subtype.ext
    change v.integer.subtype (D.b₂*D.b₆) = v.integer.subtype (D.b₄^2 + 4*D.b₈)
    rw [map_mul,map_add,map_pow,map_mul,map_ofNat]
    change (D.map v.integer.subtype).b₂ * (D.map v.integer.subtype).b₆ =
      (D.map v.integer.subtype).b₄^2 + 4*(D.map v.integer.subtype).b₈
    rw [hD]
    exact (sub_eq_iff_eq_add'.mp E.b_relation.symm)
  have hd' : (D.map π).disc ≠ 0 := by
    have e := unit_reduction v D.disc (hd.symm ▸ hg.disc)
    simpa [Coeff.disc,Coeff.map,map_ofNat,π] using e
  have hr : (D.map π).b₂*(D.map π).b₆ = (D.map π).b₄^2 + 4*(D.map π).b₈ := by
    simpa [Coeff.map,map_ofNat] using congrArg π hrel
  apply le_antisymm (v.map_sub_le (hx i hi) (hx j hj))
  by_contra! hl
  have e : π (y i - y j) = 0 := by
    apply (reduction_zero v _).mpr
    change v ((y i).val - (y j).val) < 1
    rwa [hy _ hi,hy _ hj]
  rw [map_sub,sub_eq_zero] at e
  exact ((hT.map π).separates hr hd' hi hj e).elim hn ho

end MazurLocal

end
end OrbitReduction

section FullOrbit

/-!
The nonzero values of a cuspidal table propagate on the subgroup generated
by a witness. The order of the whole finite group is a period on this
subgroup, so no restriction on the prime factors of that order is needed
beyond invertibility in the residue field and the long-orbit hypothesis.
-/

open scoped Classical
open IsLocalRing NodalSpectrum
noncomputable section
namespace MazurLocal

section Cuspidal

variable {G F : Type} [AddCommGroup G] [Field F]
    {H : AddSubgroup G} [Finite H] {f : G → F}

private theorem cusp_prod_ne {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    (cusp F).prod a b ≠ 0 := by
  simp only [Coeff.prod, cusp, zero_mul, sub_zero]
  exact pow_ne_zero 2 (mul_ne_zero ha hb)

/-- The support of a cuspidal table, with zero adjoined, contains every
multiple of each of its elements. -/
theorem cusp_nonzero_full (h : Table H (cusp F) f) {z : G} (hz : z ∈ orbit H)
    (hf : f z ≠ 0) {i : G} (hi : i ∈ AddSubgroup.zmultiples z) (hi0 : i ≠ 0) :
    f i ≠ 0 := by
  let S : AddSubgroup G :=
    { carrier := {a | a ∈ H ∧ (a ≠ 0 → f a ≠ 0)}, add_mem' := by
        rintro a b ⟨ha, fa⟩ ⟨hb, fb⟩
        refine ⟨H.add_mem ha hb, fun hn => ?_⟩
        by_cases na : a = 0
        · rw [na, zero_add] at hn ⊢
          exact fb hn
        by_cases nb : b = 0
        · rw [nb, add_zero] at hn ⊢
          exact fa hn
        have ha' := mem_orbit.mpr ⟨na, ha⟩
        have hb' := mem_orbit.mpr ⟨nb, hb⟩
        by_cases e : a = b
        · subst b
          intro he
          have hd := h.dbl a ha'
          rw [two_smul, he, mul_zero] at hd
          exact cusp_prod_ne (fa na) (fa na) hd
        have opp : a ≠ -b := fun eq => hn (by rw [eq, neg_add_cancel])
        intro he
        have hp := (h.pair a ha' b hb' e opp).1
        rw [he, zero_mul, mul_zero] at hp
        exact cusp_prod_ne (fa na) (fb nb) hp
      zero_mem' := ⟨H.zero_mem, fun hn => (hn rfl).elim⟩
      neg_mem' := by
        rintro a ⟨ha, fa⟩
        refine ⟨H.neg_mem ha, fun hn => ?_⟩
        have na := neg_ne_zero.mp hn
        rw [h.sym a (mem_orbit.mpr ⟨na, ha⟩)]
        exact fa na }
  have hzS : z ∈ S := ⟨(mem_orbit.mp hz).2, fun _ => hf⟩
  have hS : AddSubgroup.zmultiples z ≤ S := AddSubgroup.zmultiples_le.mpr hzS
  have hmem : i ∈ H ∧ (i ≠ 0 → f i ≠ 0) := hS hi
  exact hmem.2 hi0

theorem cusp_impossible_full (hl : FiveOrbit.Long H) (hn : (Nat.card H : F) ≠ 0)
    (h : Table H (cusp F) f) (h1 : ∃ z ∈ orbit H, f z ≠ 0) : False := by
  obtain ⟨z, hz, hf⟩ := h1
  obtain ⟨hz0, hzH⟩ := mem_orbit.mp hz
  let C := AddSubgroup.zmultiples z
  have hC : C ≤ H := AddSubgroup.zmultiples_le.mpr hzH
  have hpos : 0 < addOrderOf z := lt_of_lt_of_le (by decide : 0 < 11) (hl z hzH hz0)
  let : Finite C := (addOrderOf_pos_iff.mp hpos).finite_zmultiples
  have hlC : FiveOrbit.Long C := fun i hi => hl i (hC hi)
  have inc (i : G) (hi : i ∈ orbit C) : i ∈ orbit H :=
    mem_orbit.mpr ⟨(mem_orbit.mp hi).1, hC (mem_orbit.mp hi).2⟩
  have ht : Table C (cusp F) f :=
    ⟨fun i hi => h.sym i (inc i hi), fun i hi => h.dbl i (inc i hi),
      fun i hi j hj => h.pair i (inc i hi) j (inc j hj)⟩
  let r (i : G) := if i = 0 then (0 : F) else (f i)⁻¹
  have hr (i : G) (hi : i ∈ orbit C) : f i * r i = 1 := by
    obtain ⟨ni, mi⟩ := mem_orbit.mp hi
    rw [show r i = (f i)⁻¹ by simp [r, ni]]
    exact mul_inv_cancel₀ (cusp_nonzero_full h hz hf mi ni)
  have para := ht.inverse_para hlC r hr (by simp [r]) id rfl (by
    intro a b u v e _
    simpa [coeffD, coeffL, cusp] using e)
  have hzC : z ∈ C := AddSubgroup.mem_zmultiples z
  have hkill : Nat.card H • z = 0 :=
    congrArg H.subtype (show Nat.card H • (⟨z, hzH⟩ : H) = 0 from card_nsmul_eq_zero')
  have hzero := (para.period z hzC (Nat.card H) hkill).1
  have he : r z = 0 := (mul_eq_zero.mp hzero).resolve_left (pow_ne_zero 2 hn)
  have hu := hr z (mem_orbit.mpr ⟨hz0, hzC⟩)
  rw [he, mul_zero] at hu
  exact zero_ne_one hu

end Cuspidal

variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)

section Reduction

variable {G : Type} [AddCommGroup G] {H : AddSubgroup G} [Finite H]

theorem good_integral_full {B : Coeff K} {x : G → K} (h : Table H B x)
    (hL : FiveOrbit.Long H) (hu : v (Nat.card H : K) = 1)
    (hb : Bounded v B) (i : G) (hi : i ∈ orbit H) : v (x i) ≤ 1 := by
  by_contra! high
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image (orbit H) (fun j => v (x j)) ⟨i,hi⟩
  have ht := high.trans_le (hmax i hi)
  let z := (x j)⁻¹
  have hz : v z < 1 := by rw [show z = (x j)⁻¹ from rfl,map_inv₀];exact inv_lt_one_of_one_lt₀ ht
  have hxx (k : G) (hk : k ∈ orbit H) : v (x k*z) ≤ 1 := by
    rw [map_mul,show z = (x j)⁻¹ from rfl,map_inv₀,← div_eq_mul_inv]
    exact (div_le_one₀ (zero_lt_one.trans ht)).mpr (hmax k hk)
  obtain ⟨h₂,h₄,h₆,h₈⟩ := small_coeff v hb hz
  obtain ⟨D,y,hD,hy,hT⟩ := lift_table v (h.scale z) hL ⟨h₂.le,h₄.le,h₆.le,h₈.le⟩ hxx
  let π := residue v.integer
  have hD' : D.map π = cusp (ResidueField v.integer) := by
    rw [← hD] at h₂ h₄ h₆ h₈
    unfold Coeff.map π cusp
    rw [(reduction_zero v D.b₂).mpr h₂,(reduction_zero v D.b₄).mpr h₄,
      (reduction_zero v D.b₆).mpr h₆,(reduction_zero v D.b₈).mpr h₈]
  have hm := hT.map π
  rw [hD'] at hm
  have hn : (Nat.card H : ResidueField v.integer) ≠ 0 := by
    rw [← map_natCast π]
    apply unit_reduction
    change v (v.integer.subtype (Nat.card H : v.integer)) = 1
    rwa [map_natCast]
  refine cusp_impossible_full hL hn hm ⟨j,hj,unit_reduction v _ ?_⟩
  rw [hy j hj,map_mul,show z = (x j)⁻¹ from rfl,map_inv₀,mul_inv_cancel₀ (zero_lt_one.trans ht).ne']

theorem good_apart_full {E : WeierstrassCurve K} {x : G → K} (h : Table H (data E) x)
    (hL : FiveOrbit.Long H) (hu : v (Nat.card H : K) = 1)
    (hg : Good v E) (i : G) (hi : i ∈ orbit H) (j : G) (hj : j ∈ orbit H)
    (hn : i ≠ j) (ho : i ≠ -j) : v (x i - x j) = 1 := by
  have hx := good_integral_full v h hL hu hg.coeff
  obtain ⟨D,y,hD,hy,hT⟩ := lift_table v h hL hg.coeff hx
  let π := residue v.integer
  have hd : D.disc.val = E.Δ := by
    change v.integer.subtype D.disc = _
    rw [show v.integer.subtype D.disc = (D.map v.integer.subtype).disc by
      simp only [Coeff.disc,Coeff.map,map_ofNat,map_mul,map_pow,map_sub,map_add,map_neg],hD]
    rfl
  have hrel : D.b₂*D.b₆ = D.b₄^2 + 4*D.b₈ := by
    apply Subtype.ext
    change v.integer.subtype (D.b₂*D.b₆) = v.integer.subtype (D.b₄^2 + 4*D.b₈)
    rw [map_mul,map_add,map_pow,map_mul,map_ofNat]
    change (D.map v.integer.subtype).b₂ * (D.map v.integer.subtype).b₆ =
      (D.map v.integer.subtype).b₄^2 + 4*(D.map v.integer.subtype).b₈
    rw [hD]
    exact (sub_eq_iff_eq_add'.mp E.b_relation.symm)
  have hd' : (D.map π).disc ≠ 0 := by
    have e := unit_reduction v D.disc (hd.symm ▸ hg.disc)
    simpa [Coeff.disc,Coeff.map,map_ofNat,π] using e
  have hr : (D.map π).b₂*(D.map π).b₆ = (D.map π).b₄^2 + 4*(D.map π).b₈ := by
    simpa [Coeff.map,map_ofNat] using congrArg π hrel
  apply le_antisymm (v.map_sub_le (hx i hi) (hx j hj))
  by_contra! hl
  have e : π (y i - y j) = 0 := by
    apply (reduction_zero v _).mpr
    change v ((y i).val - (y j).val) < 1
    rwa [hy _ hi,hy _ hj]
  rw [map_sub,sub_eq_zero] at e
  exact ((hT.map π).separates hr hd' hi hj e).elim hn ho

end Reduction

section Coordinates

open WeierstrassCurve WeierstrassCurve.Affine

variable {E : WeierstrassCurve K}

/-- An integral Weierstrass equation has integral Kummer coefficients. -/
theorem bounded_of_integral (h₁ : v E.a₁ ≤ 1) (h₂ : v E.a₂ ≤ 1) (h₃ : v E.a₃ ≤ 1)
    (h₄ : v E.a₄ ≤ 1) (h₆ : v E.a₆ ≤ 1) : Bounded v (data E) := by
  let W : WeierstrassCurve v.integer :=
    ⟨⟨E.a₁, h₁⟩, ⟨E.a₂, h₂⟩, ⟨E.a₃, h₃⟩, ⟨E.a₄, h₄⟩, ⟨E.a₆, h₆⟩⟩
  have he : (data W).map v.integer.subtype = data E := by
    simp only [data, Coeff.map, b₂, b₄, b₆, b₈, map_add, map_sub, map_mul, map_pow,
      map_ofNat, map_neg, W] <;> rfl
  rw [← he]
  exact ⟨W.b₂.property, W.b₄.property, W.b₆.property, W.b₈.property⟩

/-- For an integral equation the ordinate is integral whenever the abscissa is. -/
theorem Y_integral_of_X (h₁ : v E.a₁ ≤ 1) (h₂ : v E.a₂ ≤ 1) (h₃ : v E.a₃ ≤ 1)
    (h₄ : v E.a₄ ≤ 1) (h₆ : v E.a₆ ≤ 1) (P : E.toAffine.Point)
    (hx : v (FiveOrbit.X P) ≤ 1) : v (FiveOrbit.Y P) ≤ 1 := by
  cases P with
  | zero => simp [FiveOrbit.Y]
  | some x y he =>
    change v x ≤ 1 at hx
    change v y ≤ 1
    have lin : v (E.a₁ * x + E.a₃) ≤ 1 := by
      refine v.map_add_le ?_ h₃
      rw [map_mul]
      exact (mul_le_of_le_one_left zero_le h₁).trans hx
    have rhs : v (x^3 + E.a₂ * x^2 + E.a₄ * x + E.a₆) ≤ 1 := by
      refine v.map_add_le (v.map_add_le (v.map_add_le ?_ ?_) ?_) h₆
      · rw [map_pow]
        exact pow_le_one₀ zero_le hx
      · rw [map_mul, map_pow]
        exact (mul_le_of_le_one_left zero_le h₂).trans (pow_le_one₀ zero_le hx)
      · rw [map_mul]
        exact (mul_le_of_le_one_left zero_le h₄).trans hx
    have eq : y * (y + (E.a₁ * x + E.a₃)) = x^3 + E.a₂ * x^2 + E.a₄ * x + E.a₆ := by
      have e : y^2 + E.a₁ * x * y + E.a₃ * y = x^3 + E.a₂ * x^2 + E.a₄ * x + E.a₆ :=
        (equation_iff x y).mp he.1
      rw [← e]
      ring
    by_contra! high
    rw [← eq, map_mul, v.map_add_eq_of_lt_left (lin.trans_lt high), ← sq] at rhs
    exact (one_lt_pow₀ high (by decide : 2 ≠ 0)).not_ge rhs

variable [DecidableEq K]

theorem good_X_integral [E.IsElliptic] (H : AddSubgroup E.toAffine.Point) [Finite H]
    (hL : FiveOrbit.Long H) (hu : v (Nat.card H : K) = 1) (hb : Bounded v (data E))
    (P : E.toAffine.Point) (hP : P ∈ H) (hp : P ≠ 0) : v (FiveOrbit.X P) ≤ 1 :=
  good_integral_full v (point_table H hL) hL hu hb P (mem_orbit.mpr ⟨hp, hP⟩)

theorem good_X_apart [E.IsElliptic] (H : AddSubgroup E.toAffine.Point) [Finite H]
    (hL : FiveOrbit.Long H) (hu : v (Nat.card H : K) = 1) (hg : Good v E)
    (P : E.toAffine.Point) (hP : P ∈ H) (Q : E.toAffine.Point) (hQ : Q ∈ H)
    (hp : P ≠ 0) (hq : Q ≠ 0) (hn : P ≠ Q) (ho : P ≠ -Q) :
    v (FiveOrbit.X P - FiveOrbit.X Q) = 1 :=
  good_apart_full v (point_table H hL) hL hu hg P (mem_orbit.mpr ⟨hp, hP⟩)
    Q (mem_orbit.mpr ⟨hq, hQ⟩) hn ho

theorem good_Y_integral [E.IsElliptic] (H : AddSubgroup E.toAffine.Point) [Finite H]
    (hL : FiveOrbit.Long H) (hu : v (Nat.card H : K) = 1)
    (h₁ : v E.a₁ ≤ 1) (h₂ : v E.a₂ ≤ 1) (h₃ : v E.a₃ ≤ 1)
    (h₄ : v E.a₄ ≤ 1) (h₆ : v E.a₆ ≤ 1)
    (P : E.toAffine.Point) (hP : P ∈ H) (hp : P ≠ 0) : v (FiveOrbit.Y P) ≤ 1 :=
  Y_integral_of_X v h₁ h₂ h₃ h₄ h₆ P
    (good_X_integral v H hL hu (bounded_of_integral v h₁ h₂ h₃ h₄ h₆) P hP hp)

end Coordinates
end MazurLocal

end
end FullOrbit
