import Conjectures.CenterManuscripts.HqqPairedTwists.Twists.Descent
import Conjectures.CenterManuscripts.HqqDenominatorGuard.GaloisAction
import Conjectures.CenterManuscripts.HqqDenominatorGuard.ModularTransport
import Conjectures.CenterManuscripts.HqqPairedTwists.Twists.Definite
import Conjectures.CenterManuscripts.HqqDenominatorGuard.OddPrimes
import Conjectures.CenterManuscripts.HqqDenominatorGuard.GoodReduction

-- Twists.Untwist.Defs
section

/-! Signed square roots, their characters and the predicates used for descent. -/

namespace HqqPT.Untwist

noncomputable section
open HqqTwin

abbrev Aut := ℂ ≃+* ℂ

def star (p : ℕ) : ℤ := if p % 4 = 3 then -(p : ℤ) else (p : ℤ)

def ρ (p : ℕ) : ℂ :=
  Classical.choose (IsAlgClosed.exists_pow_nat_eq (star p : ℂ) zero_lt_two)

@[simp] theorem rho_sq (p : ℕ) : ρ p ^ 2 = (star p : ℂ) := by
  exact Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (star p : ℂ) zero_lt_two)

def roots (U : Finset ℕ) : ℂ := ∏ p ∈ U, ρ p

open scoped Classical in
def χ (U : Finset ℕ) (g : Aut) : ℤ := if g (roots U) = roots U then 1 else -1

def Signs (S : Finset ℕ) (g : Aut) (ε : ℕ → ℤ) : Prop :=
  ∀ p ∈ S, g (ρ p) = (ε p : ℂ) * ρ p

def Fixes (S : Finset ℕ) (g : Aut) : Prop := ∀ p ∈ S, g (ρ p) = ρ p

def Defined (S : Finset ℕ) (P : APt) : Prop :=
  ∀ g : Aut, Fixes S g → action g P = P

def Anti (U : Finset ℕ) (P : APt) : Prop :=
  ∀ g : Aut, action g P = χ U g • P

def hSign (p : ℕ) : ℤ := if negBit p = bit p 2 then 1 else -1

def Flip (S : Finset ℕ) (r : ℕ) (τ : Aut) : Prop :=
  Fixes S τ ∧ τ (ρ r) = -ρ r

structure Auxiliary (N r : ℕ) : Prop where
  prime : r.Prime
  mod8 : r % 8 = 3
  one : ∀ p ∈ N.primeFactors, r % p = 1

end

end HqqPT.Untwist

end

-- Twists.Genus.Defs
section

/-!
The oriented CM packet of discriminant −s, RankTheory/Flow.md, step 1.
The j-invariants, the direction at 2 and the path to y² = x³ + 4x are
those of HqqDenominatorGuard.OrientedPaths and RationalTrace. The
genus coordinates below use every ramified prime, including 3 mod 4.
-/

namespace HqqPT.Genus

open HqqTwin HqqTwin.CM HqqPT.Untwist UpperHalfPlane Modular Modular.HqqCM
open scoped Classical MatrixGroups
noncomputable section

theorem orbits : TwinReal.Orbits jInvariant := jInvariant_eq_iff

theorem finite {s : ℕ} (hs : 0 < s) : (values jInvariant s).Finite := by
  refine (TwinReal.finite hs orbits).subset ?_
  rintro _ ⟨z,X,hx,rfl⟩
  obtain ⟨a,b,c,hf⟩ := obtained_form hs hx
  exact ⟨z,a,b,c,hf,rfl⟩

def packet (s : ℕ) : Finset ℂ :=
  if h : 0 < s then (finite h).toFinset else ∅

theorem mem_packet {s : ℕ} (h : 0 < s) {x : ℂ} :
    x ∈ packet s ↔ x ∈ values jInvariant s := by
  rw [packet, dite_eq_left h, Set.Finite.mem_toFinset]

/-- The sign of a unit represented by the form attached to a mark.
Independence of the mark and of the represented unit is proved in Genus.Area. -/
def nu (s p : ℕ) (j : ℂ) : ℤ :=
  if ∃ (z : ℍ) (X : IM) (v : vec p), Mark s z X ∧ jInvariant z = j ∧
      area (red p X) v ≠ 0 ∧ IsSquare (area (red p X) v) then 1 else -1

def step (s : ℕ) := CM.next jInvariant s
def level (s : ℕ) := CM.coord jInvariant HqqTwin.cross s
def pt (s : ℕ) (j : ℂ) : APt := PathData.path (step s) (level s) j

def principal (s : ℕ) : Finset ℂ :=
  (packet s).filter fun j => ∀ p ∈ s.primeFactors, nu s p j = 1

def Z (s : ℕ) : APt := ∑ j ∈ principal s, pt s j

def H (u v : ℕ) : APt :=
  ∑ j ∈ packet (u*v), (∏ p ∈ u.primeFactors, nu (u*v) p j) • pt (u*v) j

def turn (s : ℕ) (g : Aut) (j : ℂ) : ℂ :=
  if χ s.primeFactors g = 1 then g j else g (step s (step s (step s j)))

theorem nu_sign {s : ℕ} (_hs : Squarefree s) (_h8 : s % 8 = 7)
    {p : ℕ} (_hp : p ∈ s.primeFactors) {j : ℂ} (_hj : j ∈ packet s) :
    nu s p j = 1 ∨ nu s p j = -1 := by
  unfold nu
  split <;> simp

theorem prime_odd {s p : ℕ} (h8 : s % 8 = 7) (hp : p ∈ s.primeFactors) :
    Nat.Prime p ∧ p ≠ 2 := by
  obtain ⟨pr,hd,_⟩ := Nat.mem_primeFactors.mp hp
  exact ⟨pr, fun he => by subst p; omega⟩

end
end HqqPT.Genus

end

-- Twists.Genus.Area
section

/-!
The determinant calculation for genus labels. Adapted from the marked
matrix and polarization arguments of HqqDenominatorGuard.MarkedLattices.
An orientation change introduces a factor (−1/p), which can be negative.
-/

namespace HqqPT.Genus

open HqqTwin HqqTwin.CM Matrix UpperHalfPlane Modular Modular.HqqCM
open scoped Classical MatrixGroups
noncomputable section

variable {s p : ℕ} {X Y : IM} {z w : ℍ}

theorem unit_exists (hs : Squarefree s) (hp : p ∈ s.primeFactors) (hx : Mark s z X) :
    ∃ v : vec p, area (red p X) v ≠ 0 := by
  by_contra! hz
  have e₁ := hz ![1,0]
  have e₂ := hz ![0,1]
  have e₃ := hz ![1,1]
  simp [area_eq] at e₁ e₂ e₃
  have e : ((X 1 1 - X 0 0 : ℤ) : ZMod p) = 0 := by
    rw [Int.cast_sub]
    simpa [e₁,e₂] using e₃
  obtain ⟨a,ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp e₁
  obtain ⟨b,hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp e₂
  obtain ⟨c,hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp e
  have hd := (mark_shape (Nat.pos_of_ne_zero hs.ne_zero) hx).2.1
  rw [ha,hb,hc] at hd
  have hd' : (p : ℤ) * p ∣ (s : ℤ) := by
    refine ⟨-(c^2 + 4*a*b),?_⟩
    linear_combination -hd
  have hdiv : p * p ∣ s := by exact_mod_cast hd'
  exact (Nat.prime_of_mem_primeFactors hp).ne_one (Nat.isUnit_iff.mp (hs p hdiv))

theorem polar (hp : p ∈ s.primeFactors) (hx : Mark s z X) (u v : vec p) :
    IsSquare ((2 : ZMod p)^2 * area (red p X) u * area (red p X) v) := by
  let R := red p X
  have he : (X 1 1 - X 0 0)^2 + 4 * X 1 0 * X 0 1 = -(s : ℤ) := by
    linear_combination -(mark_shape (Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp hp).2.2) hx).2.1
  have hd : (R 1 1 - R 0 0)^2 + 4 * R 1 0 * R 0 1 = 0 := by
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mem_primeFactors hp)
    simpa [R,hz] using congrArg (Int.castRingHom (ZMod p)) he
  rw [area_eq, area_eq]
  refine ⟨2 * R 1 0 * u 0 * v 0 + (R 1 1 - R 0 0) * (u 0*v 1 + u 1*v 0) -
    2 * R 0 1 * u 1 * v 1, ?_⟩
  change 2^2 * (R 1 0 * u 0 ^ 2 + (R 1 1 - R 0 0) * u 0 * u 1 - R 0 1 * u 1 ^ 2) *
    (R 1 0 * v 0 ^ 2 + (R 1 1 - R 0 0) * v 0 * v 1 - R 0 1 * v 1 ^ 2) = _
  linear_combination -(u 0 * v 1 - u 1 * v 0)^2 * hd

theorem two_unit (h8 : s % 8 = 7) (hp : p ∈ s.primeFactors) : (2 : ZMod p) ≠ 0 := by
  obtain ⟨h,hn⟩ := prime_odd h8 hp
  have hnd : ¬p ∣ 2 := fun e => hn ((Nat.prime_dvd_prime_iff_eq h Nat.prime_two).mp e)
  simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp hnd

variable [Fact p.Prime]

/-- The value is unchanged when we replace one nonzero represented
residue by any other or change the basis by a matrix of determinant one. -/
theorem nu_at (h8 : s % 8 = 7) (hp : p ∈ s.primeFactors) (hx : Mark s z X)
    {v : vec p} (hv : area (red p X) v ≠ 0) :
    nu s p (jInvariant z) = quadraticChar (ZMod p) (area (red p X) v) := by
  unfold nu
  split
  · rename_i h
    obtain ⟨w,Y,u,hy,he,hu,hq⟩ := h
    obtain ⟨g,hg⟩ := orbits.mp he
    have hm := move_sl g w
    rw [hg] at hm
    have eq := hy.intertwine hx hm
    have det : (red p g).det = 1 := by rw [red_det,g.property,Int.cast_one]
    have hi : area (red p X) (red p g *ᵥ u) = area (red p Y) u := by
      rw [area_change (U := red p Y) (V := red p X) (R := red p g)
        (by rw [← map_mul,eq,map_mul]), det, one_mul]
    have ht := polar hp hx (red p g *ᵥ u) v
    rw [hi] at ht
    have hn := two_unit h8 hp
    have ha := (quadraticChar_one_iff_isSquare
      (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hn) hu) hv)).mpr ht
    rw [map_mul,map_mul,quadraticChar_sq_one' hn,
      (quadraticChar_one_iff_isSquare hu).mpr hq, one_mul, one_mul] at ha
    exact ha.symm
  · rename_i h
    exact ((quadraticChar_dichotomy hv).resolve_left fun e =>
      h ⟨z,X,v,hx,rfl,hv,(quadraticChar_one_iff_isSquare hv).mp e⟩).symm

theorem nu_change (hs : Squarefree s) (h8 : s % 8 = 7) (hp : p ∈ s.primeFactors)
    (hx : Mark s z X) (hy : Mark s w Y) (f : vec p → vec p) {k : ZMod p} (hk : k ≠ 0)
    (he : ∀ v, area (red p Y) (f v) = k * area (red p X) v) :
    nu s p (jInvariant w) = quadraticChar (ZMod p) k * nu s p (jInvariant z) := by
  obtain ⟨v,hv⟩ := unit_exists hs hp hx
  have hn : area (red p Y) (f v) ≠ 0 := by rw [he]; exact mul_ne_zero hk hv
  rw [nu_at h8 hp hx hv, nu_at h8 hp hy hn, he, map_mul]

theorem nu_mirror (hs : Squarefree s) (h8 : s % 8 = 7) (hp : p ∈ s.primeFactors)
    (hx : Mark s z X) : nu s p (jInvariant (UpperHalfPlane.J • z)) = nu s p (jInvariant z) := by
  have hy := mirror_mark (Nat.pos_of_ne_zero hs.ne_zero) hx
  have h := nu_change hs h8 hp hx hy (fun v => ![v 0,-v 1]) one_ne_zero (by
    intro v
    simp [area_eq,mirror]
    ring)
  rwa [map_one,one_mul] at h

theorem of_form (h8 : s % 8 = 7) {a b c : ℤ} (hf : TwinReal.Form s z a b c) :
    Mark s z (formMatrix a b c) := by
  obtain ⟨ha,he,hr⟩ := hf
  refine mark_of_form ha ?_ he hr
  rw [mul_assoc] at he
  have ho : b^2 % 2 = 1 := by omega
  rw [sq,Int.mul_emod] at ho
  by_contra hn
  rw [show b % 2 = 0 by omega] at ho
  contradiction

theorem nu_form (h8 : s % 8 = 7) (hp : p ∈ s.primeFactors) {a b c : ℤ}
    (hf : TwinReal.Form s z a b c) (u v : ZMod p)
    (hne : a * u^2 + b * u * v + c * v^2 ≠ 0) :
    nu s p (jInvariant z) = quadraticChar (ZMod p) (a * u^2 + b * u * v + c * v^2) := by
  have he : area (red p (formMatrix a b c)) ![u,v] = a * u^2 + b * u * v + c * v^2 := by
    have eq : (1+b)/2 - (1-b)/2 = b := by omega
    rw [area_eq]
    change (a : ZMod p) * u^2 + (((↑((1+b)/2 : ℤ)) : ZMod p) - ↑((1-b)/2 : ℤ)) * u * v - ↑(-c) * v^2 = _
    rw [← Int.cast_sub, eq, Int.cast_neg, neg_mul, sub_neg_eq_add]
  rw [← he] at hne ⊢
  exact nu_at h8 hp (of_form h8 hf) hne

end
end HqqPT.Genus

end

-- Twists.Genus.Charts
section

/-!
Adapted from HqqDenominatorGuard.RealClasses, Differentials,
ModularTransport, MarkedLattices and OrientedPaths. Here the exceptional
elliptic points are excluded using squarefreeness and s > 4. The
normalization at 2 uses only s ≡ 7 mod 8.
-/

namespace HqqPT.Genus

open HqqTwin HqqTwin.CM Matrix UpperHalfPlane Modular Modular.HqqCM ModularForm
open scoped Classical MatrixGroups
noncomputable section

private theorem unequal_square_factors {s m A K : ℕ} (hs : Squarefree s)
    (hm : 0 < m) (hlt : m < s) (ha : 0 < A) :
    s*K^2 ≠ m*A^2 := by
  obtain ⟨p,hp,hnd⟩ : ∃ p ∈ s.primeFactors, ¬p ∣ m := by
    by_contra! h
    have hdiv : (∏ p ∈ s.primeFactors, p) ∣ m :=
      Finset.prod_primes_dvd _ (fun _ e => Nat.prime_iff.mp (Nat.prime_of_mem_primeFactors e)) h
    rw [Nat.prod_primeFactors_of_squarefree hs] at hdiv
    exact hlt.not_ge (Nat.le_of_dvd hm hdiv)
  intro he
  have hk : K^2 ≠ 0 :=
    right_ne_zero_of_mul (show 0 < s*K^2 from he.symm ▸ mul_pos hm (pow_pos ha 2)).ne'
  have hv := congrArg (fun n : ℕ => n.factorization p) he
  simp only [Nat.factorization_mul hs.ne_zero hk,
    Nat.factorization_mul hm.ne' (pow_ne_zero 2 ha.ne'), Nat.factorization_pow,
    Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
    Nat.factorization_eq_one_of_squarefree hs (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp), Nat.factorization_eq_zero_of_not_dvd hnd] at hv
  omega

/-- Neither exceptional elliptic point can be an integral linear combination of z and 1. -/
private theorem exclude_elliptic {s : ℕ} (hs : Squarefree s) (h8 : s % 8 = 7) {z : ℍ} {a b : ℤ}
    (ha : 0 < a) (hr : 2 * (a : ℂ) * z + b = Complex.I * ↑(Real.sqrt (s : ℕ)))
    (k l : ℤ) :
    (k : ℂ)*z + l ≠ Complex.I ∧ (k : ℂ)*z + l ≠ (UpperHalfPlane.ρ : ℂ) := by
  have hi : 2 * (a : ℝ) * z.im = Real.sqrt (s : ℕ) := by
    simpa using congrArg Complex.im hr
  have avoid (u : ℂ) (m : ℕ) (hm : 0 < m) (hlt : m < s)
      (hu : (2 * u.im)^2 = m) : (k : ℂ)*z + l ≠ u := by
    intro he
    have hk : (k : ℝ) * z.im = u.im := by simpa using congrArg Complex.im he
    have hsq : (↑(s : ℕ) : ℝ) * (k : ℝ)^2 = (m : ℝ) * (a : ℝ)^2 := by
      calc
        _ = (Real.sqrt (s : ℕ))^2 * (k : ℝ)^2 := by rw [Real.sq_sqrt (by positivity)]
        _ = (2 * u.im)^2 * (a : ℝ)^2 := by rw [← hi, ← hk]; ring
        _ = _ := by rw [hu]
    have hz : (↑(s : ℕ) : ℤ) * k^2 = (m : ℤ) * a^2 := by exact_mod_cast hsq
    have hn := congrArg Int.natAbs hz
    simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at hn
    exact unequal_square_factors hs hm hlt (show 0 < a.natAbs by omega) hn
  constructor
  · exact avoid Complex.I 4 (by decide) (by omega) (by norm_num)
  · refine avoid (UpperHalfPlane.ρ : ℂ) 3 (by decide) (by omega) ?_
    change (2 * (Real.sqrt 3 / 2))^2 = (↑(3 : ℕ) : ℝ)
    rw [show 2 * (Real.sqrt 3 / 2) = Real.sqrt 3 by ring, Real.sq_sqrt (by norm_num)]
    norm_num

variable {s : ℕ} {X : IM} {z : ℍ} {x : ℂ}

theorem regular (hs : Squarefree s) (h8 : s % 8 = 7) (hx : Mark s z X) : Regular z := by
  intro he
  obtain ⟨c,h₄,h₆,hc⟩ : ∃ c : ℍ, c ^ 4 * E₄ z = E₄ z ∧ c ^ 6 * E₆ z = E₆ z ∧
      (c = ρ ∨ c = UpperHalfPlane.I) := by
    rcases mul_eq_zero.mp he with h4|h6
    · refine ⟨ρ,by simp [h4],?_,Or.inl rfl⟩
      have hp : (ρ : ℂ)^3 = 1 := by linear_combination ((ρ : ℂ)-1) * ρ_sq
      rw [show (6 : ℕ) = 3*2 by decide,pow_mul,hp,one_pow,one_mul]
    · exact ⟨UpperHalfPlane.I,by simp,by simp [h6],Or.inr rfl⟩
  obtain ⟨γ,_,hden⟩ := exists_smul_eq_and_denom_eq h₄ h₆
  obtain ⟨ha,_,hr⟩ := mark_shape (Nat.pos_of_ne_zero hs.ne_zero) hx
  obtain ⟨hI,hρ⟩ := exclude_elliptic hs h8 ha hr (γ 1 0) (γ 1 1)
  rw [ModularGroup.denom_apply] at hden
  rcases hc with rfl|rfl
  · exact hρ hden
  · exact hI hden

theorem charts (hs : Squarefree s) (h8 : s % 8 = 7) : Charts s jInvariant HqqTwin.cross where
  orbit := jInvariant_eq_iff
  same γ z X hx he := by
    have hm := sl_matrix γ z
    rw [he] at hm
    have hb := map_both hm (regular hs h8 hx)
    exact ⟨hb.1.symm,hb.2.symm⟩
  flip _ _ hx := rotated (regular hs h8 hx)
  good z _ hx := cross_good z (mul_ne_zero_iff.mp (regular hs h8 hx)).2
  link z := cross_link (twice_coe z)

/-- A rank-one idempotent over the field of two elements has two
different eigenlines. Give integral changes of basis for the six cases. -/
private lemma diagonal_2 (U : FM 2) (ht : U.trace = 1) (hd : U.det = 0) :
    ∃ g : SL(2,ℤ), red 2 g * U = D * red 2 g := by
  let shear : SL(2,ℤ) := ⟨!![1,1;0,1], by simp [det_fin_two]⟩
  let other : SL(2,ℤ) := ⟨!![1,0;1,1], by simp [det_fin_two]⟩
  have small : ∀ a b c e : ZMod 2, a+e=1 → a*e-b*c=0 →
      !![a,b;c,e] = D ∨
      CM.E * !![a,b;c,e] = D * CM.E ∨
      !![1,1;0,1] * !![a,b;c,e] = D * !![1,1;0,1] ∨
      !![1,0;1,1] * !![a,b;c,e] = D * !![1,0;1,1] ∨
      (CM.E * !![1,1;0,1]) * !![a,b;c,e] = D * (CM.E * !![1,1;0,1]) ∨
      (CM.E * !![1,0;1,1]) * !![a,b;c,e] = D * (CM.E * !![1,0;1,1]) := by
    intro a b c e
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases e <;> decide
  rw [trace_fin_two] at ht
  rw [det_fin_two] at hd
  have h := small _ _ _ _ ht hd
  have hmat : !![U 0 0, U 0 1; U 1 0, U 1 1] = U := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have ht' : red 2 shear = !![1,1;0,1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [shear]
  have ho' : red 2 other = !![1,0;1,1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [other]
  rw [hmat] at h
  rcases h with h|h|h|h|h|h
  · exact ⟨1,by simp [h]⟩
  · exact ⟨Rot,by rwa [red_rot]⟩
  · exact ⟨shear,by rwa [ht']⟩
  · exact ⟨other,by rwa [ho']⟩
  · exact ⟨Rot*shear,by rwa [sl_mul, map_mul,red_rot,ht']⟩
  · exact ⟨Rot*other,by rwa [sl_mul, map_mul,red_rot,ho']⟩

theorem normalize_mark (h8 : s % 8 = 7) (hx : Mark s z X) :
    ∃ (g : SL(2,ℤ)) (Y : IM), Normal s (g • z) Y := by
  obtain ⟨ht,hd⟩ := trace_det (d := s) (by omega) hx
  have ht' : (red 2 X).trace = 1 := by
    rw [trace_fin_two] at ht ⊢
    simpa using congrArg (Int.castRingHom (ZMod 2)) ht
  have hd' : (red 2 X).det = 0 := by
    rw [red_det, ZMod.intCast_zmod_eq_zero_iff_dvd]
    omega
  obtain ⟨g,hg⟩ := diagonal_2 _ ht' hd'
  obtain ⟨Y,hy,he⟩ := sl_mark hx g
  refine ⟨g,Y,hy,(red_unit g 2).mul_right_cancel ?_⟩
  rw [← hg,← map_mul,← he,map_mul]

theorem j_sl (g : SL(2,ℤ)) (z : ℍ) : jInvariant (g • z) = jInvariant z :=
  (orbits.mpr ⟨g,rfl⟩).symm

theorem ready (h8 : s % 8 = 7) (hm : x ∈ packet s) :
    ∃ z X, Normal s z X ∧ jInvariant z = x ∧ 4 ∣ X 1 0 := by
  obtain ⟨v,Z,hZ,rfl⟩ := (mem_packet (s := s) (by omega)).mp hm
  obtain ⟨g,V,hV⟩ := normalize_mark h8 hZ
  obtain ⟨g',W,_,hW,h4⟩ := normal_ready hV
  exact ⟨_,W,hW,(j_sl _ _).trans (j_sl _ _),h4⟩

theorem coordinates (hs : Squarefree s) (h8 : s % 8 = 7) (hx : Normal s z X) :
    step s (jInvariant z) = jInvariant (twice z) ∧ level s (jInvariant z) = HqqTwin.cross z ∧
    prev jInvariant s (jInvariant z) = jInvariant (twice (Rot • z)) := by
  have a : Charts (s*1) jInvariant HqqTwin.cross := by simpa using charts hs h8
  have n : Normal (s*1) z X := by simpa using hx
  simpa only [Nat.mul_one, step, level] using a.regular n

theorem progress (hs : Squarefree s) (h8 : s % 8 = 7) (hm : x ∈ packet s) :
    step s x ∈ packet s ∧ prev jInvariant s (step s x) = x ∧
    Good (level s x) ∧ Link (level s x) (level s (step s x)) := by
  obtain ⟨z,X,hx,rfl,h4⟩ := ready h8 hm
  obtain ⟨Y,hy,_⟩ := ready_next hx h4
  obtain ⟨h₁,h₂,_⟩ := coordinates hs h8 hx
  obtain ⟨_,h₃,h₄⟩ := coordinates hs h8 hy
  rw [h₁,h₂,h₃,h₄,rot_twice,j_sl]
  exact ⟨(mem_packet (Nat.pos_of_ne_zero hs.ne_zero)).mpr ⟨_,_,hy.1,rfl⟩,rfl,
    (charts hs h8).good _ _ hx.1,(charts hs h8).link _⟩

theorem step_bij (hs : Squarefree s) (h8 : s % 8 = 7) :
    Set.BijOn (step s) (↑(packet s) : Set ℂ) (↑(packet s) : Set ℂ) := by
  refine ((packet s).finite_toSet.injOn_iff_bijOn_of_mapsTo
    (f := step s) (fun _ h => (progress hs h8 h).1)).mp ?_
  intro x hx y hy e
  exact (progress hs h8 hx).2.1.symm.trans
    ((congrArg _ e).trans (progress hs h8 hy).2.1)

end
end HqqPT.Genus

end

-- Twists.Genus.Real
section

/-!
Real classes for general s ≡ 7 (mod 8). The reduction, reflection and
complementary-divisor transformations are those of the trusted
HqqDenominatorGuard.RealClasses. For injectivity we compare the
least odd positive values of the forms at two equivalent centers.
-/

namespace HqqPT.Genus

open HqqTwin HqqTwin.CM HqqTwin.TwinReal Matrix UpperHalfPlane Modular Modular.HqqCM
open scoped Classical MatrixGroups
noncomputable section

variable {s k l m n : ℕ} {z : ℍ} {X : IM}

def center (s k : ℕ) : ℂ := jInvariant (TwinReal.point s k)

def reflect (s : ℕ) (x : ℂ) : ℂ := jInvariant (UpperHalfPlane.J • rep jInvariant s x)

theorem reflect_at (h8 : s % 8 = 7) (hx : Mark s z X) :
    reflect s (jInvariant z) = jInvariant (UpperHalfPlane.J • z) := by
  obtain ⟨g,V,hV⟩ := normalize_mark h8 hx
  have hm : ∃ y, ∃ Y, Normal s y Y ∧ jInvariant y = jInvariant z := ⟨_,V,hV,j_sl _ _⟩
  unfold reflect rep
  rw [dite_eq_left hm]
  obtain ⟨_,_,he⟩ := hm.choose_spec
  exact reflect_eq (make (show 0 < s by omega) orbits) he

theorem reflect_mem (hs : Squarefree s) (h8 : s % 8 = 7) {x : ℂ} (hx : x ∈ principal s) :
    reflect s x ∈ principal s := by
  have hpos := Nat.pos_of_ne_zero hs.ne_zero
  obtain ⟨h,hν⟩ := Finset.mem_filter.mp hx
  obtain ⟨z,X,hz,rfl⟩ := (mem_packet hpos).mp h
  rw [reflect_at h8 hz]
  refine Finset.mem_filter.mpr ⟨(mem_packet hpos).mpr ⟨_,_,mirror_mark hpos hz,rfl⟩,?_⟩
  intro p hp
  let _ : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  exact (nu_mirror hs h8 hp hz).trans (hν p hp)

theorem reflect_twice (h8 : s % 8 = 7) {x : ℂ} (hx : x ∈ principal s) :
    reflect s (reflect s x) = x := by
  have hpos : 0 < s := by omega
  obtain ⟨z,X,hz,rfl⟩ := (mem_packet hpos).mp (Finset.mem_filter.mp hx).1
  rw [reflect_at h8 hz,reflect_at h8 (mirror_mark hpos hz),← mul_smul,← sq,J_sq,one_smul]

theorem factor_mod (h8 : s % 8 = 7) (e : k*l = s) :
    k % 2 = 1 ∧ l % 2 = 1 ∧ (k+l) % 8 = 0 := by
  rw [← e,Nat.mul_mod] at h8
  have hk : k % 8 = 0 ∨ k % 8 = 1 ∨ k % 8 = 2 ∨ k % 8 = 3 ∨
      k % 8 = 4 ∨ k % 8 = 5 ∨ k % 8 = 6 ∨ k % 8 = 7 := by omega
  rcases hk with h|h|h|h|h|h|h|h <;> rw [h] at h8 <;> omega

private theorem coeff (h8 : s % 8 = 7) (e : k*l = s) :
    4 * (((k : ℤ)+l)/4) = (k : ℤ)+l ∧ ((k : ℤ)+l)/4 % 2 = 0 := by
  have := (factor_mod h8 e).2.2
  omega

theorem center_form (h8 : s % 8 = 7) (e : k*l = s) :
    Form s (TwinReal.point s k) k k (((k : ℤ)+l)/4) := by
  have hk := (factor_mod h8 e).1
  refine (make (show 0 < s by omega) orbits).formPoint (by omega) ?_
  rw [← e,Nat.cast_mul]
  linear_combination (k : ℤ) * (coeff h8 e).1

theorem center_mem (h8 : s % 8 = 7) (e : k*l = s) : center s k ∈ packet s :=
  (mem_packet (show 0 < s by omega)).mpr ⟨_,_,of_form h8 (center_form h8 e),rfl⟩

private theorem center_of {c : ℤ} (hf : Form s z k k c) : Center s k z := by
  have he := hf.2.2
  rw [Int.cast_natCast] at he
  unfold Center
  linear_combination he

theorem center_swap (h8 : s % 8 = 7) (e : k*l = s) : center s k = center s l :=
  TwinReal.complement (make (show 0 < s by omega) orbits) (by omega) e
    (center_of (center_form h8 e)) (center_of (center_form h8 ((Nat.mul_comm _ _).trans e)))

theorem center_real (h8 : s % 8 = 7) (e : k*l = s) : reflect s (center s k) = center s k := by
  have hf := center_form h8 e
  rw [center,reflect_at h8 (of_form h8 hf),eq_comm]
  exact center_fixed (make (show 0 < s by omega) orbits)
    (show 0 < k by have := (factor_mod h8 e).1; omega) (center_of hf)

theorem real_center (h8 : s % 8 = 7) {x : ℂ} (hx : x ∈ packet s) (hr : reflect s x = x) :
    ∃ k l, k*l = s ∧ x = center s k := by
  have hpos : 0 < s := by omega
  let M := make hpos orbits
  obtain ⟨z,X,hz,rfl⟩ := (mem_packet hpos).mp hx
  obtain ⟨a,b,c,hform⟩ := obtained_form hpos hz
  rw [reflect_at h8 hz] at hr
  obtain ⟨u,k,t,hu,eu⟩ := diagonalize M (by omega) (z := z) (a := a) (b := b) (c := c)
    hform hr.symm
  have hk := M.pos hu
  lift k to ℕ using hk.le
  have hd : (k : ℤ) ∣ (s : ℤ) := by
    refine ⟨4*t-k, ?_⟩
    linear_combination -(M.disc hu)
  obtain ⟨l,e⟩ := (show k ∣ s by exact_mod_cast hd)
  refine ⟨k,l,e.symm,eu.trans (congrArg jInvariant ?_)⟩
  have h₁ := center_of (k := k) (s := s) (z := u) (c := t) hu
  have h₂ := center_of (center_form h8 e.symm)
  apply UpperHalfPlane.ext
  have hkp : 0 < k := by omega
  apply mul_left_cancel₀ (show 2 * (k : ℂ) ≠ 0 by simp [hkp.ne'])
  unfold Center at h₁ h₂
  linear_combination h₁ - h₂

/-- The first column of a unimodular change of basis represents the
old leading coefficient in the new form. -/
private theorem represent (h8 : s % 8 = 7) (e : k*l = s) (f : m*n = s)
    (h : center s k = center s m) :
    ∃ a b : ℤ, (m : ℤ) = k*a^2 + k*a*b + (((k : ℤ)+l)/4)*b^2 := by
  obtain ⟨g,hg⟩ := orbits.mp (show jInvariant (TwinReal.point s m) = jInvariant (TwinReal.point s k) from h.symm)
  have hm := move_sl g (TwinReal.point s m)
  rw [hg] at hm
  have eq := (of_form h8 (center_form h8 f)).intertwine (of_form h8 (center_form h8 e)) hm
  have h₀ := congrArg (fun A : IM => A 0 0) eq
  have h₁ := congrArg (fun A : IM => A 1 0) eq
  simp [Matrix.mul_apply,Fin.sum_univ_two,formMatrix] at h₀ h₁
  have hd := g.property
  rw [det_fin_two] at hd
  have he : (1+(k : ℤ))/2 - (1-k)/2 = k := by omega
  refine ⟨g 0 0,g 1 0,?_⟩
  linear_combination g 0 0 * h₁ - g 1 0 * h₀ - (m : ℤ) * hd + g 0 0 * g 1 0 * he

/-- Here (k+l)/4 is even, so every odd value is kx²+ly². -/
private theorem min_bound (h8 : s % 8 = 7) (e : k*l = s) (f : m*n = s)
    (h : center s k = center s m) : min k l ≤ m := by
  obtain ⟨a,b,hab⟩ := represent h8 e f h
  obtain ⟨h₄,h₂⟩ := coeff h8 e
  have hk := (factor_mod h8 e).1
  have hl := (factor_mod h8 e).2.1
  have hm := (factor_mod h8 f).1
  have hb : b % 2 = 0 := by
    by_contra! hb
    have hd : (2 : ℤ) ∣ k*a*(a+b) := by
      by_cases h : 2 ∣ a
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _
      · exact dvd_mul_of_dvd_right (by omega) _
    have hd' : (2 : ℤ) ∣ (((k : ℤ)+l)/4)*b^2 :=
      dvd_mul_of_dvd_left (show (2 : ℤ) ∣ ((k : ℤ)+l)/4 by omega) _
    have hm' : (2 : ℤ) ∣ m := by
      rw [hab,show (k:ℤ)*a^2 + k*a*b = k*a*(a+b) by ring]
      exact dvd_add hd hd'
    omega
  obtain ⟨y,hy⟩ := (show (2 : ℤ) ∣ b by omega)
  rw [hy] at hab
  have hv : (m : ℤ) = k*(a+y)^2 + l*y^2 := by linear_combination hab + y^2 * h₄
  have hk' : 0 < (k : ℤ) := by omega
  have hl' : 0 < (l : ℤ) := by omega
  by_cases ha : a+y = 0
  · rw [ha] at hv
    have hy' : y ≠ 0 := by rintro rfl; norm_num at hv; omega
    have hy₁ : 1 ≤ y^2 := by have := sq_pos_of_ne_zero hy'; omega
    have hle := mul_le_mul_of_nonneg_left hy₁ hl'.le
    norm_num at hv hle
    omega
  · have ha₁ : 1 ≤ (a+y)^2 := by have := sq_pos_of_ne_zero ha; omega
    have hle := mul_le_mul_of_nonneg_left ha₁ hk'.le
    have hnon := mul_nonneg hl'.le (sq_nonneg y)
    rw [mul_one] at hle
    omega

theorem center_eq (h8 : s % 8 = 7) (e : k*l = s) (f : m*n = s)
    (h : center s k = center s m) : k = m ∨ k = n := by
  have hm := min_bound h8 e f h
  have hn := min_bound h8 e ((Nat.mul_comm _ _).trans f) (h.trans (center_swap h8 f))
  have hk := min_bound h8 f e h.symm
  have hl := min_bound h8 f ((Nat.mul_comm _ _).trans e) (h.symm.trans (center_swap h8 e))
  have hmin : min k l = min m n := by omega
  have hpos : 0 < min k l := by
    obtain ⟨h₁,h₂,_⟩ := factor_mod h8 e
    omega
  have hmax : max k l = max m n := by
    apply Nat.eq_of_mul_eq_mul_left hpos
    have pairs (a b : ℕ) : min a b * max a b = a*b := by
      rcases le_total a b with h'|h'
      · rw [min_eq_left h',max_eq_right h']
      · rw [min_eq_right h',max_eq_left h',Nat.mul_comm]
    rw [pairs,hmin,pairs,e,f]
  omega

end
end HqqPT.Genus

end

-- Twists.Genus.Parity
section

/-!
Real genus labels and the Rédei matrix, as in RankTheory/Flow.md.
Index complementary divisors by binary vectors modulo the constant
vector and fix one coordinate to zero. On the real classes nu at p
is the symbol of the divisor opposite p. This gives exactly the row
of Smith.lap, in the convention of HqqPairedTwists.Descent.
-/

namespace HqqPT.Genus

open HqqPT.Smith Matrix Finset
open scoped Classical
noncomputable section

variable {s k l p : ℕ}

private theorem binary : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide

/-- A natural lift of any unit represented modulo p gives the additive
Legendre bit used in the descent matrix. -/
theorem nu_form_bit (h8 : s % 8 = 7) (hp : p ∈ s.primeFactors)
    {z : UpperHalfPlane} {a b c : ℤ} (hf : HqqTwin.TwinReal.Form s z a b c)
    (u v : ZMod p) {n : ℕ} (h : a*u^2 + b*u*v + c*v^2 = (n : ZMod p)) (hn : ¬ p ∣ n) :
    nu s p (Modular.jInvariant z) = 1 ↔ bit p n = 0 := by
  let _ : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  have he : (n : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp hn
  rw [nu_form h8 hp hf u v (by rw [h]; exact he),
    h,quadraticChar_one_iff_isSquare he,bit]
  by_cases hq : IsSquare (n : ZMod p) <;> simp [hq]

/-- In this orientation p ∤ k. The other case follows by center_swap. -/
theorem nu_center (h8 : s % 8 = 7) (e : k*l = s) (hp : p ∈ s.primeFactors)
    (hn : ¬ p ∣ k) : nu s p (center s k) = 1 ↔ bit p k = 0 :=
  nu_form_bit h8 hp (center_form h8 e) 1 0 (n := k) (by simp) hn

section Divisors

/-- The divisor supported on the coordinates with value one. -/
def side {S : Finset ℕ} (x : S → Bit) : ℕ :=
  ∏ q ∈ S.filter (fun q => Smith.extend x q = 1), q

variable {x y : s.primeFactors → Bit}

private theorem side_factors (x : s.primeFactors → Bit) :
    (side x).primeFactors = s.primeFactors.filter (fun q => Smith.extend x q = 1) :=
  Nat.primeFactors_prod (fun _ h => Nat.prime_of_mem_primeFactors (mem_filter.mp h).1)

private theorem side_at (x : s.primeFactors → Bit) (p : s.primeFactors) :
    p.val ∈ (side x).primeFactors ↔ x p = 1 := by
  rw [side_factors,mem_filter,Smith.extend_apply,and_iff_right p.property]

private theorem side_inj (he : side x = side y) : x = y := by
  funext p
  have h : x p = 1 ↔ y p = 1 := by rw [← side_at,← side_at,he]
  rcases binary (x p) with hx|hx
  · have hy := (binary (y p)).resolve_right fun e => zero_ne_one (hx.symm.trans (h.mpr e))
    exact hx.trans hy.symm
  · exact hx.trans (h.mp hx).symm

private theorem side_prod (hs : Squarefree s) (x : s.primeFactors → Bit) :
    side x * side (x+1) = s := by
  have h : s.primeFactors.filter (fun q => Smith.extend (x+1) q = 1) =
      s.primeFactors.filter (fun q => ¬ Smith.extend x q = 1) := by
    refine filter_congr fun q hq => ?_
    simp only [Smith.extend,dite_eq_left hq,Pi.add_apply,Pi.one_apply]
    rcases binary (x ⟨q,hq⟩) with h|h <;> rw [h] <;> decide
  rw [side,side,h,prod_filter_mul_prod_filter_not,Nat.prod_primeFactors_of_squarefree hs]

private theorem side_surj (hs : Squarefree s) (hk : k ∣ s) :
    ∃ x : s.primeFactors → Bit, side x = k := by
  let x : s.primeFactors → Bit := fun q => if q.val ∈ k.primeFactors then 1 else 0
  have h : s.primeFactors.filter (fun q => Smith.extend x q = 1) = k.primeFactors := by
    ext q
    by_cases hq : q ∈ s.primeFactors
    · rw [mem_filter,and_iff_right hq,Smith.extend,dite_eq_left hq]
      change (if q ∈ k.primeFactors then (1 : Bit) else 0) = 1 ↔ q ∈ k.primeFactors
      by_cases h : q ∈ k.primeFactors
      · rw [ite_eq_left h]
        exact iff_of_true rfl h
      · rw [ite_eq_right h]
        exact iff_of_false zero_ne_one h
    · have hn : q ∉ k.primeFactors := fun e => hq (Nat.primeFactors_mono hk hs.ne_zero e)
      simp [hq,hn]
  exact ⟨x,by rw [side,h,Nat.prod_primeFactors_of_squarefree (hs.squarefree_of_dvd hk)]⟩

private theorem side_row (hs : Squarefree s) (p : s.primeFactors) (hx : x p = 0) :
    ¬ p.val ∣ side x ∧ (lap s.primeFactors *ᵥ x) p = bit p (side x) := by
  have hd : side x ∣ s := ⟨_,(side_prod hs x).symm⟩
  have hk := hs.squarefree_of_dvd hd
  have hp := Nat.prime_of_mem_primeFactors p.property
  have hn : ¬ p.val ∣ side x := fun h =>
    zero_ne_one (hx.symm.trans ((side_at x p).mp (Nat.mem_primeFactors.mpr ⟨hp,h,hk.ne_zero⟩)))
  refine ⟨hn,?_⟩
  rw [lap_apply,row,Smith.extend_apply,hx,← bit_factor_sum hp hk hn,side_factors,sum_filter]
  refine sum_congr rfl fun q hq => ?_
  rcases binary (Smith.extend x q) with h|h <;> simp [h]

theorem center_row (hs : Squarefree s) (h8 : s % 8 = 7)
    (x : s.primeFactors → Bit) (p : s.primeFactors) :
    nu s p (center s (side x)) = 1 ↔ (lap s.primeFactors *ᵥ x) p = 0 := by
  rcases binary (x p) with hx|hx
  · obtain ⟨hn,he⟩ := side_row hs p hx
    rw [nu_center h8 (side_prod hs x) p.property hn,he]
  · have hx' : (x+1) p = 0 := by rw [Pi.add_apply,Pi.one_apply,hx,Smith.twice]
    obtain ⟨hn,he⟩ := side_row hs p hx'
    rw [mulVec_add,lap_rows,add_zero] at he
    rw [center_swap h8 (side_prod hs x),nu_center h8 (side_prod hs (x+1)) p.property hn,he]

private theorem center_principal (hs : Squarefree s) (h8 : s % 8 = 7) (x : s.primeFactors → Bit) :
    center s (side x) ∈ principal s ↔ lap s.primeFactors *ᵥ x = 0 := by
  rw [principal,mem_filter,and_iff_right (center_mem h8 (side_prod hs x))]
  constructor
  · intro h
    funext p
    exact (center_row hs h8 x p).mp (h p p.property)
  · intro h p hp
    exact (center_row hs h8 x ⟨p,hp⟩).mpr (congrFun h _)

end Divisors

/-- Fix a representative of each complementary pair of divisors. -/
def reduced (S : Finset ℕ) (o : S) : Finset (S → Bit) :=
  univ.filter fun x => lap S *ᵥ x = 0 ∧ x o = 0

private theorem mem_reduced {S : Finset ℕ} {o : S} {x : S → Bit} :
    x ∈ reduced S o ↔ lap S *ᵥ x = 0 ∧ x o = 0 := by simp only [reduced,mem_filter,mem_univ,true_and]

theorem real_count (hs : Squarefree s) (h8 : s % 8 = 7) (o : s.primeFactors) :
    (reduced s.primeFactors o).card = ((principal s).filter fun j => reflect s j = j).card := by
  refine card_bij (fun x _ => center s (side x)) ?_ ?_ ?_
  · intro x hx
    exact mem_filter.mpr ⟨(center_principal hs h8 x).mpr (mem_reduced.mp hx).1,
      center_real h8 (side_prod hs x)⟩
  · intro x hx y hy he
    rcases center_eq h8 (side_prod hs x) (side_prod hs y) he with h|h
    · exact side_inj h
    · have eq := congrFun (side_inj h) o
      rw [Pi.add_apply,Pi.one_apply,(mem_reduced.mp hx).2,(mem_reduced.mp hy).2,zero_add] at eq
      exact (zero_ne_one eq).elim
  · intro j hj
    obtain ⟨hm,hr⟩ := mem_filter.mp hj
    obtain ⟨k,l,e,rfl⟩ := real_center h8 (mem_filter.mp hm).1 hr
    obtain ⟨x,rfl⟩ := side_surj hs (show k ∣ s from ⟨l,e.symm⟩)
    have hx := (center_principal hs h8 x).mp hm
    rcases binary (x o) with ho|ho
    · exact ⟨x,mem_reduced.mpr ⟨hx,ho⟩,rfl⟩
    · refine ⟨x+1,mem_reduced.mpr ⟨?_,?_⟩,(center_swap h8 (side_prod hs x)).symm⟩
      · rw [mulVec_add,lap_rows,hx,add_zero]
      · rw [Pi.add_apply,Pi.one_apply,ho,Smith.twice]

private theorem odd_reduced (o : s.primeFactors) :
    Odd (reduced s.primeFactors o).card ↔ Definite.Full s := by
  constructor
  · intro ho v hv
    have hz (w : s.primeFactors → Bit) (hw : lap s.primeFactors *ᵥ w = 0) (he : w o = 0) :
        w = 0 := by
      by_contra hn
      have h : ∑ _x ∈ reduced s.primeFactors o, (1 : Bit) = 0 := by
        refine sum_involution (fun x _ => x+w) (fun _ _ => by decide) ?_ ?_ ?_
        · intro x _ _ e
          exact hn (add_left_cancel (e.trans (add_zero x).symm))
        · intro x hx
          obtain ⟨hx₁,hx₂⟩ := mem_reduced.mp hx
          refine mem_reduced.mpr ⟨?_,?_⟩
          · rw [mulVec_add,hx₁,hw,add_zero]
          · rw [Pi.add_apply,hx₂,he,add_zero]
        · intro x hx
          funext p
          rw [Pi.add_apply,Pi.add_apply,add_assoc,Smith.twice,add_zero]
      rw [sum_const,nsmul_eq_mul,mul_one,ZMod.natCast_eq_one_iff_odd.mpr ho] at h
      exact one_ne_zero h
    rcases binary (v o) with h|h
    · exact Or.inl (hz v hv h)
    · refine Or.inr ((Smith.add_eq_zero_iff v 1).mp (hz (v+1) ?_ ?_))
      · rw [mulVec_add,hv,lap_rows,add_zero]
      · rw [Pi.add_apply,Pi.one_apply,h,Smith.twice]
  · intro h
    have hset : reduced s.primeFactors o = {0} := by
      ext x
      rw [mem_reduced,mem_singleton]
      constructor
      · rintro ⟨hx,ho⟩
        exact (h x hx).resolve_right fun e => by rw [e,Pi.one_apply] at ho; exact one_ne_zero ho
      · rintro rfl
        exact ⟨mulVec_zero _,rfl⟩
    rw [hset,card_singleton]
    exact odd_one

/-- Reflection pairs all non-real classes within the principal genus.
The fixed classes are precisely the normalized kernel vectors. -/
theorem principal_odd (hs : Squarefree s) (h8 : s % 8 = 7) :
    Odd (principal s).card ↔ Definite.Full s := by
  obtain ⟨p,hp⟩ := Nat.nonempty_primeFactors.mpr (show 1 < s by omega)
  let o : s.primeFactors := ⟨p,hp⟩
  have hn : ∑ _j ∈ (principal s).filter (fun j => ¬ reflect s j = j), (1 : ZMod 2) = 0 := by
    refine sum_involution (fun x _ => reflect s x) (fun _ _ => by decide) ?_ ?_ ?_
    · exact fun _ h _ => (mem_filter.mp h).2
    · intro x hx
      obtain ⟨hx,hne⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨reflect_mem hs h8 hx,by rw [reflect_twice h8 hx]; exact Ne.symm hne⟩
    · exact fun _ h => reflect_twice h8 (mem_filter.mp h).1
  have h := sum_filter_add_sum_filter_not (principal s) (fun j => reflect s j = j)
    (fun _ => (1 : ZMod 2))
  rw [hn,add_zero] at h
  simp only [sum_const,nsmul_eq_mul,mul_one] at h
  rw [← real_count hs h8 o] at h
  rw [← odd_reduced o,← ZMod.natCast_eq_one_iff_odd,← ZMod.natCast_eq_one_iff_odd,h]

end
end HqqPT.Genus

end

-- Twists.Untwist.Roots
section

namespace HqqPT.Untwist

noncomputable section

variable {N p r : ℕ} {U S : Finset ℕ}

theorem rho_ne_zero (hp : p ≠ 0) : ρ p ≠ 0 := by
  intro h
  have e : (star p : ℂ) ≠ 0 := by unfold star; split <;> simp [hp]
  exact e (by rw [← rho_sq,h,zero_pow two_ne_zero])

theorem map_rho (g : Aut) (p : ℕ) : g (ρ p) = ρ p ∨ g (ρ p) = -ρ p := by
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [← map_pow, rho_sq, map_intCast]

theorem roots_sq (U : Finset ℕ) : roots U ^ 2 = ∏ p ∈ U, (star p : ℂ) := by
  simp [roots, ← Finset.prod_pow]

theorem roots_ne_zero (hu : ∀ p ∈ U, p ≠ 0) : roots U ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun p hp => rho_ne_zero (hu p hp)

theorem chi_cases (U : Finset ℕ) (g : Aut) : χ U g = 1 ∨ χ U g = -1 := by
  unfold χ
  split <;> simp

theorem map_roots (U : Finset ℕ) (g : Aut) :
    g (roots U) = (χ U g : ℂ) * roots U := by
  have h : g (roots U) = roots U ∨ g (roots U) = -roots U := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    rw [← map_pow, roots_sq, map_prod]
    simp only [map_intCast]
  unfold χ
  split
  · simpa
  · rename_i hne
    simpa using h.resolve_left hne

theorem chi_ratio (hu : ∀ p ∈ U, p ≠ 0) (g : Aut) :
    (χ U g : ℂ) = g (roots U) / roots U := by
  rw [eq_div_iff (roots_ne_zero hu), ← map_roots]

theorem Signs.chi_eq {g : Aut} {ε : ℕ → ℤ} (hg : Signs S g ε)
    (hu : U ⊆ S) (hn : ∀ p ∈ U, p ≠ 0) : χ U g = ∏ p ∈ U, ε p := by
  suffices (χ U g : ℂ) = ((∏ p ∈ U, ε p : ℤ) : ℂ) by exact_mod_cast this
  apply mul_right_cancel₀ (roots_ne_zero hn)
  rw [← map_roots, roots, map_prod, Int.cast_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun p hp => hg p (hu hp)

theorem primes_odd (hn : N % 8 = 5) : ∀ p ∈ N.primeFactors, p.Prime ∧ p ≠ 2 := by
  intro p hp
  exact ⟨Nat.prime_of_mem_primeFactors hp,
    (Nat.odd_iff.mpr (show N % 2 = 1 by omega)).ne_two_of_dvd_nat
      (Nat.dvd_of_mem_primeFactors hp)⟩

theorem roots_sq_primeFactors (hs : Squarefree N) (ho : N % 2 = 1) :
    roots N.primeFactors ^ 2 = (star N : ℂ) := by
  have aux {a : ℕ} (ha : a % 2 = 1) :
      (star a : ℂ) = (ZMod.χ₄ a : ℂ) * (a : ℂ) := by
    rw [ZMod.χ₄_nat_eq_if_mod_four]
    unfold star
    split_ifs <;> first | omega | simp
  rw [roots_sq, aux ho]
  calc
    _ = ∏ p ∈ N.primeFactors, (ZMod.χ₄ p : ℂ) * (p : ℂ) := by
      refine Finset.prod_congr rfl fun p hp => aux ?_
      exact (Nat.prime_of_mem_primeFactors hp).mod_two_eq_one_iff_ne_two.mpr
        ((Nat.odd_iff.mpr ho).ne_two_of_dvd_nat (Nat.dvd_of_mem_primeFactors hp))
    _ = _ := by
      rw [Finset.prod_mul_distrib, ← Int.cast_prod, ← map_prod,
        ← Nat.cast_prod, ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hs]

theorem roots_sq_five (hs : Squarefree N) (hn : N % 8 = 5) :
    roots N.primeFactors ^ 2 = (N : ℂ) := by
  rw [roots_sq_primeFactors hs (by omega), star, ite_eq_right (by omega), Int.cast_natCast]

theorem Auxiliary.not_mem (hr : Auxiliary N r) : r ∉ N.primeFactors := by
  intro h
  simpa using hr.one r h

theorem Auxiliary.rho_sq_neg (hr : Auxiliary N r) : ρ r ^ 2 = -(r : ℂ) := by
  have h := hr.mod8
  rw [rho_sq, star, ite_eq_left (by omega), Int.cast_neg, Int.cast_natCast]

theorem exists_auxiliary (hn : N % 8 = 5) : ∃ r, Auxiliary N r := by
  have hc : Nat.Coprime 8 N := by
    have h : Nat.Coprime 2 N := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega))
    exact h.pow_left 3
  obtain ⟨c, hc8, hcn⟩ := Nat.chineseRemainder hc 3 1
  have hcop : c.Coprime (8*N) := by
    apply Nat.Coprime.mul_right
    · rw [Nat.coprime_iff_gcd_eq_one, hc8.gcd_eq]
      decide
    · rw [Nat.coprime_iff_gcd_eq_one, hcn.gcd_eq, Nat.gcd_one_left]
  obtain ⟨r, _, hp, hr⟩ := Nat.forall_exists_prime_gt_and_modEq N
    (show 8*N ≠ 0 by omega) hcop
  refine ⟨r, hp, (hr.of_dvd (dvd_mul_right 8 N)).trans hc8, ?_⟩
  intro p hp
  have e : r ≡ 1 [MOD p] :=
    ((hr.of_dvd (dvd_mul_left N 8)).trans hcn).of_dvd (Nat.dvd_of_mem_primeFactors hp)
  exact Eq.trans e (Nat.mod_eq_of_lt (Nat.prime_of_mem_primeFactors hp).one_lt)

end

end HqqPT.Untwist

end

-- Twists.Genus.Transport
section

/-!
Galois transport of an oriented CM class. Adapted from
HqqDenominatorGuard.ModularTransport.transport and OrientedPaths.
We use the signed Gauss sum separately at every ramified prime.
For a reversed endomorphism the new label has the extra factor (−1/p).
-/

namespace HqqPT.Genus

open HqqTwin HqqTwin.CM HqqPT.Untwist Matrix UpperHalfPlane Modular Modular.HqqCM
open scoped Classical MatrixGroups
noncomputable section

variable {s p : ℕ} {X Y : IM} {z w : ℍ} {x : ℂ}

private theorem send [Fact p.Prime] (hs : Squarefree s) (h8 : s % 8 = 7) (hp : p ∈ s.primeFactors)
    (g : Aut) (hx : Mark s z X) (hj : g (jInvariant z) = jInvariant w) :
    ∃ (Y : IM) (U : FM 2) (V : FM p),
      Move Y w w (g (alpha s)) ∧
      IsUnit U ∧ U*red 2 X = red 2 Y*U ∧
      V.det ≠ 0 ∧ (V*red p X = red p Y*V ∨ V*red p X = -(red p Y*V)) ∧
      (∀ v : ZMod p, g (ZMod.stdAddChar v) = ZMod.stdAddChar (V.det*v)) ∧
      (U = 1 → g (jInvariant (twice z)) = jInvariant (twice w) ∧ g (HqqTwin.cross z) = HqqTwin.cross w) ∧
      (CM.E*U = 1 → g (jInvariant (twice z)) = jInvariant (twice (Rot • w)) ∧ g (HqqTwin.cross z) = HqqTwin.cross (Rot • w)) := by
  let N := 2 * p * X.det.natAbs
  have hm : 0 < X.det.natAbs :=
    Int.natAbs_pos.mpr (iso_of_move hx (alpha_ne (Nat.pos_of_ne_zero hs.ne_zero))).1.ne'
  have : NeZero N := ⟨(Nat.mul_pos (Nat.mul_pos (by decide) (Nat.prime_of_mem_primeFactors hp).pos) hm).ne'⟩
  have d₂ : 2 ∣ N := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have dp : p ∣ N := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have dm : X.det.natAbs ∣ N := dvd_mul_left _ _
  obtain ⟨M,hM⟩ := exists_isGaloisMatrix hj N
  have hz := regular hs h8 hx
  obtain ⟨Y,hy,he⟩ := target_sign hM hz hx (Nat.pos_of_ne_zero hs.ne_zero) dm
  have hU := lower_galois hM d₂
  have hV := lower_galois hM dp
  refine ⟨Y,lower d₂ M,lower dp M,hy,hU.isUnit,?_,?_,?_,?_,?_,?_⟩
  · rcases he with he|he
    · exact lower_comm d₂ he
    · simpa only [level_two_neg] using lower_comm d₂ he
  · exact ((lower dp M).isUnit_iff_isUnit_det.mp hV.isUnit).ne_zero
  · rcases he with he|he
    · exact Or.inl (lower_comm dp he)
    · exact Or.inr (drop_sign (lower_comm dp he))
  · intro v
    rw [hV.det_eq,map_stdAddChar]
  · intro hu
    rw [hu] at hU
    exact map_both hU hz
  · intro hu
    have hs := hU.smul Rot
    change IsGaloisMatrix g z (Rot • w) (red 2 Rot * lower d₂ M) at hs
    rw [red_rot,hu] at hs
    exact map_both hs hz

theorem rad_action (hs : Squarefree s) (h8 : s % 8 = 7) (g : Aut) :
    g (rad s) = (χ s.primeFactors g : ℂ) * rad s := by
  have h : Untwist.roots s.primeFactors ^ 2 = rad s ^ 2 := by
    rw [rad_sq,roots_sq_primeFactors hs (by omega),Untwist.star,ite_eq_left (by omega),
      Int.cast_neg,Int.cast_natCast]
  have he := map_roots s.primeFactors g
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h
  · rwa [h] at he
  · rwa [h,map_neg,mul_neg,neg_inj] at he

theorem alpha_fixed (hs : Squarefree s) (h8 : s % 8 = 7) {g : Aut}
    (hg : χ s.primeFactors g = 1) : g (alpha s) = alpha s := by
  simp [alpha,rad_action hs h8 g,hg,map_ofNat]

theorem alpha_flip (hs : Squarefree s) (h8 : s % 8 = 7) {g : Aut}
    (hg : χ s.primeFactors g = -1) : g (alpha s) = 1 - alpha s := by
  simp [alpha,rad_action hs h8 g,hg,map_ofNat]
  ring

theorem stable (hs : Squarefree s) (h8 : s % 8 = 7) (g : Aut) (hm : x ∈ packet s) :
    g x ∈ packet s := by
  have hpos := Nat.pos_of_ne_zero hs.ne_zero
  obtain ⟨p,hp⟩ := Nat.nonempty_primeFactors.mpr (show 1 < s by omega)
  let _ : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  obtain ⟨z,X,hx,rfl⟩ := (mem_packet hpos).mp hm
  obtain ⟨w,hw⟩ := Modular.HqqCM.jInvariant_surjective (g (jInvariant z))
  obtain ⟨Y,_,_,hy,_⟩ := send hs h8 hp g hx hw.symm
  apply (mem_packet hpos).mpr
  rcases chi_cases s.primeFactors g with h|h
  · rw [alpha_fixed hs h8 h] at hy
    exact ⟨w,Y,hy,hw⟩
  · rw [alpha_flip hs h8 h] at hy
    exact ⟨w,1-Y,hy.complement,hw⟩

variable [Fact p.Prime]

private theorem unsign (h8 : s % 8 = 7) (hp : p ∈ s.primeFactors) (hx : Mark s z X)
    (hy : Move Y w w (alpha s) ∨ Move Y w w (1-alpha s)) {R : FM p}
    (hn : R.det ≠ 0)
    (he : R*red p X = red p Y*R ∨ R*red p X = -(red p Y*R)) :
    R*red p X = red p Y*R := by
  refine he.resolve_right ?_
  intro bad
  have h₁ : X.trace = 1 := (trace_det (d := s) (by omega) hx).1
  have h₂ : Y.trace = 1 := by
    rcases hy with h0|h0
    · exact (trace_det (d := s) (by omega) h0).1
    · have ht := (trace_det (d := s) (by omega) h0.complement).1
      rw [Matrix.trace_sub, Matrix.trace_one] at ht
      simp at ht
      omega
  have tr (A : IM) (hA : A.trace = 1) : (red p A).trace = 1 := by
    rw [trace_fin_two] at hA ⊢
    simpa using congrArg (Int.castRingHom (ZMod p)) hA
  have e := congrArg (fun Q : FM p => (R.adjugate * Q).trace) bad
  rw [← Matrix.mul_assoc, adjugate_mul, smul_mul_assoc, one_mul, trace_smul, tr X h₁,
    mul_neg, trace_neg, trace_mul_comm _ (red p Y * R), Matrix.mul_assoc, mul_adjugate,
    mul_smul_comm, mul_one, trace_smul, tr Y h₂,smul_eq_mul,mul_one] at e
  apply mul_ne_zero (two_unit h8 hp) hn
  linear_combination e

open ZMod in
private theorem det_character (hp : p.Prime) (hp2 : p ≠ 2) (g : Aut)
    {k : ZMod p} (hk : k ≠ 0)
    (hact : ∀ t : ZMod p, g (ZMod.stdAddChar t) = ZMod.stdAddChar (k * t)) :
    quadraticChar (ZMod p) k = χ {p} g := by
  let a := Untwist.ρ p
  have ha : a^2 = (Untwist.star p : ℂ) := rho_sq p
  have hroot : g a = (χ {p} g : ℂ) * a := by simpa [Untwist.roots,a] using map_roots {p} g
  let χ : MulChar (ZMod p) ℂ := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)
  have hχ (t : ZMod p) : χ t = (quadraticChar (ZMod p) t : ℂ) := rfl
  have hquad : χ.IsQuadratic :=
    (quadraticChar_isQuadratic (ZMod p)).comp (Int.castRingHom ℂ)
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    omega
  have hnon : χ ≠ 1 :=
    (MulChar.ringHomComp_ne_one_iff (f := Int.castRingHom ℂ) Int.cast_injective).mpr
      (quadraticChar_ne_one hchar)
  have hsq : gaussSum χ ZMod.stdAddChar ^ 2 = (Untwist.star p : ℂ) := by
    rw [gaussSum_sq hnon hquad (ZMod.isPrimitive_stdAddChar p), hχ, ZMod.card]
    have ht : quadraticChar (ZMod p) (-1) = if p % 4 = 3 then -1 else 1 := by
      rw [← show legendreSym p (-1) = quadraticChar (ZMod p) (-1) by
        simp [legendreSym], legendreSym.at_neg_one hp2, ZMod.χ₄_nat_eq_if_mod_four]
      have := hp.mod_two_eq_one_iff_ne_two.mpr hp2
      split_ifs <;> first | rfl | omega
    rw [ht,Untwist.star]
    split <;> simp
  have hshift : g (gaussSum χ ZMod.stdAddChar) = χ k * gaussSum χ ZMod.stdAddChar := by
    calc
      _ = gaussSum χ (ZMod.stdAddChar.mulShift k) := by
        simp only [gaussSum, map_sum, map_mul, hχ, map_intCast, hact, AddChar.mulShift_apply]
      _ = _ := by
        have he := gaussSum_mulShift_eq χ ZMod.stdAddChar (Units.mk0 k hk)
        rw [hquad.inv] at he
        exact he
  have hsign : g a = χ k * a := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (ha.trans hsq.symm) with h | h
    · rw [h, hshift]
    · rw [h, map_neg, hshift, mul_neg]
  rw [hsign,hχ] at hroot
  exact Int.cast_injective (α := ℂ) (mul_right_cancel₀ (rho_ne_zero hp.ne_zero) hroot)

omit [Fact p.Prime] in
theorem direct (hs : Squarefree s) (h8 : s % 8 = 7) (g : Aut)
    (hg : χ s.primeFactors g = 1) (hm : x ∈ packet s) {p : ℕ} (hp : p ∈ s.primeFactors) :
    step s (g x) = g (step s x) ∧ level s (g x) = g (level s x) ∧
      nu s p (g x) = χ {p} g * nu s p x := by
  obtain ⟨pr,hn⟩ := prime_odd h8 hp
  let _ : Fact p.Prime := ⟨pr⟩
  obtain ⟨w,W,hw,ew,_⟩ := ready h8 (stable hs h8 g hm)
  obtain ⟨z,X,hx,rfl,_⟩ := ready h8 hm
  obtain ⟨Y,U,V,hy,hu,hux,hv,hvx,hχ,h₁,_⟩ := send hs h8 hp g hx.1 ew.symm
  rw [alpha_fixed hs h8 hg] at hy
  have eq := unsign h8 hp hx.1 (.inl hy) hv hvx
  have hY := hy.unique hw.1
  subst Y
  have hu' : U = 1 := by
    rw [hw.2,hx.2] at hux
    exact central_2 _ hux hu
  obtain ⟨e₁,e₂⟩ := h₁ hu'
  obtain ⟨r₁,r₂,_⟩ := coordinates hs h8 hx
  obtain ⟨s₁,s₂,_⟩ := coordinates hs h8 hw
  rw [← ew,r₁,r₂,s₁,s₂]
  refine ⟨e₁.symm,e₂.symm,?_⟩
  rw [← det_character pr hn g hv hχ]
  exact nu_change hs h8 hp hx.1 hw.1 (fun v => V *ᵥ v) hv (area_change eq)

theorem reverse_step (hs : Squarefree s) (h8 : s % 8 = 7) (g : Aut)
    (hg : χ s.primeFactors g = -1) (hm : x ∈ packet s) (hp : p ∈ s.primeFactors) :
    step s (g (step s x)) = g x ∧ g (level s x) = 1 - level s (g x) ∧
      nu s p (g x) = quadraticChar (ZMod p) (-1) * χ {p} g * nu s p x := by
  obtain ⟨pr,hn⟩ := prime_odd h8 hp
  obtain ⟨w,W,hw,ew,_⟩ := ready h8 (stable hs h8 g hm)
  obtain ⟨z,X,hx,rfl,_⟩ := ready h8 hm
  obtain ⟨Y,U,V,hy,hu,hux,hv,hvx,hχ,_,h₁⟩ := send hs h8 hp g hx.1 ew.symm
  rw [alpha_flip hs h8 hg] at hy
  have eq := unsign h8 hp hx.1 (.inr hy) hv hvx
  have hY : Y = 1-W := by rw [← hy.complement.unique hw.1, sub_sub_cancel]
  subst Y
  rw [map_sub,map_one,hw.2,hx.2] at hux
  rw [map_sub,map_one] at eq
  obtain ⟨e₁,e₂⟩ := h₁ (interchange_2 U hux hu)
  obtain ⟨r₁,r₂,_⟩ := coordinates hs h8 hx
  obtain ⟨_,s₂,s₃⟩ := coordinates hs h8 hw
  have back : step s (prev jInvariant s (jInvariant w)) = jInvariant w := by
    obtain ⟨u,hu',eu⟩ := (step_bij hs h8).2.2
      (show jInvariant w ∈ packet s by rw [ew]; exact stable hs h8 g hm)
    rw [← eu,(progress hs h8 hu').2.1]
  rw [← ew,r₁,r₂,s₂,e₁,e₂,← s₃,back,(charts hs h8).flip w W hw.1]
  refine ⟨rfl,rfl,?_⟩
  rw [← det_character pr hn g hv hχ, ← map_mul]
  apply nu_change hs h8 hp hx.1 hw.1 (fun v => V *ᵥ v) (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) hv)
  intro v
  have hv' := area_change eq v
  rw [area_complement] at hv'
  rw [neg_one_mul,neg_mul,← hv',neg_neg]

end
end HqqPT.Genus

end

-- Twists.Genus.Action
section

/-!
Pointwise permutation and reversal on X₀(32). The four-term path
calculation follows HqqDenominatorGuard.RationalTrace. Keeping all the
genus labels gives an exact permutation of the principal subset for h.
-/

namespace HqqPT.Genus

open HqqTwin HqqTwin.CM HqqPT.Untwist Finset Matrix
open scoped Classical MatrixGroups
noncomputable section

variable {s p : ℕ}

private theorem hSign_chars (pr : Nat.Prime p) (hn : p ≠ 2) :
    hSign p = ZMod.χ₄ p * ZMod.χ₈ p := by
  have ho := pr.mod_two_eq_one_iff_ne_two.mpr hn
  have h₄ : ZMod.χ₄ p = if p % 4 = 3 then -1 else 1 := by
    rw [ZMod.χ₄_nat_eq_if_mod_four]
    split_ifs <;> first | rfl | omega
  have h₈ : ZMod.χ₈ p = if p % 8 = 3 ∨ p % 8 = 5 then -1 else 1 := by
    rw [ZMod.χ₈_nat_eq_if_mod_eight]
    split_ifs <;> first | rfl | omega
  rw [hSign,negBit_mod pr hn,bit_two_mod pr hn,h₄,h₈]
  split_ifs <;> first | decide | contradiction

private theorem hSign_prod (hs : Squarefree s) (h8 : s % 8 = 7) :
    (∏ p ∈ s.primeFactors, hSign p) = -1 := by
  calc
    _ = ∏ p ∈ s.primeFactors, ZMod.χ₄ p * ZMod.χ₈ p := by
      exact prod_congr rfl fun p hp => hSign_chars (prime_odd h8 hp).1 (prime_odd h8 hp).2
    _ = ZMod.χ₄ s * ZMod.χ₈ s := by
      rw [prod_mul_distrib,← map_prod,← map_prod,← Nat.cast_prod,← Nat.cast_prod,
        Nat.prod_primeFactors_of_squarefree hs]
    _ = -1 := by
      rw [ZMod.χ₄_nat_eq_if_mod_four,ZMod.χ₈_nat_eq_if_mod_eight]
      split_ifs <;> first | decide | omega

variable (hs : Squarefree s) (h8 : s % 8 = 7)
include hs h8

theorem step_nu [Fact p.Prime] (hp : p ∈ s.primeFactors) {j : ℂ} (hj : j ∈ packet s) :
    nu s p (step s j) = quadraticChar (ZMod p) 2 * nu s p j := by
  obtain ⟨z,X,hx,rfl,h4⟩ := ready h8 hj
  obtain ⟨Y,hy,he⟩ := ready_next hx h4
  rw [(coordinates hs h8 hx).1]
  apply nu_change hs h8 hp hx.1 hy.1 (fun v => red p double *ᵥ v) (two_unit h8 hp)
  intro v
  have he' : red p double * red p X = red p Y * red p double := by
    rw [← map_mul,he,map_mul]
  rw [area_change he',red_det,double_det]
  norm_num

theorem turn_bij (g : Aut) :
    Set.BijOn (turn s g) (↑(packet s) : Set ℂ) (↑(packet s) : Set ℂ) := by
  have hg : Set.BijOn g (↑(packet s) : Set ℂ) (↑(packet s) : Set ℂ) :=
    ((packet s).finite_toSet.injOn_iff_bijOn_of_mapsTo (f := g)
      (fun _ h => stable hs h8 g h)).mp g.injective.injOn
  have hd := step_bij hs h8
  by_cases he : χ s.primeFactors g = 1
  · have eq : turn s g = ⇑g := funext fun _ => ite_eq_left he
    rw [eq]
    exact hg
  · have eq : turn s g = g ∘ (step s ∘ (step s ∘ step s)) := funext fun _ => ite_eq_right he
    rw [eq]
    exact hg.comp (hd.comp (hd.comp hd))

theorem turn_pos (g : Aut) (hg : χ s.primeFactors g = 1) {j : ℂ} (hj : j ∈ packet s) :
    action g (pt s j) = pt s (turn s g j) ∧
    ∀ p ∈ s.primeFactors, nu s p (turn s g j) = χ {p} g * nu s p j := by
  rw [turn,ite_eq_left hg]
  refine ⟨?_,fun p hp => (direct hs h8 g hg hj hp).2.2⟩
  obtain ⟨p,hp⟩ := Nat.nonempty_primeFactors.mpr (show 1 < s by omega)
  have h₁ := (progress hs h8 hj).1
  have h₂ := (progress hs h8 h₁).1
  have h₃ := (progress hs h8 h₂).1
  have eq := fun {x : ℂ} (hx : x ∈ packet s) => direct hs h8 g hg hx hp
  unfold pt PathData.path
  rw [imagePoint_action,(eq hj).1,(eq h₁).1,(eq h₂).1,
    (eq hj).2.1,(eq h₁).2.1,(eq h₂).2.1,(eq h₃).2.1]

theorem turn_neg (g : Aut) (hg : χ s.primeFactors g = -1) {j : ℂ} (hj : j ∈ packet s) :
    pt s (turn s g j) + action g (pt s j) = -cusp ∧
    ∀ p ∈ s.primeFactors, nu s p (turn s g j) = hSign p * χ {p} g * nu s p j := by
  rw [turn,ite_eq_right (show χ s.primeFactors g ≠ 1 by omega)]
  have h₁ := (progress hs h8 hj).1
  have h₂ := (progress hs h8 h₁).1
  have h₃ := (progress hs h8 h₂).1
  constructor
  · obtain ⟨p,hp⟩ := Nat.nonempty_primeFactors.mpr (show 1 < s by omega)
    let _ : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
    have eq := fun {x : ℂ} (hx : x ∈ packet s) => reverse_step hs h8 g hg hx hp
    have ha := progress hs h8 (stable hs h8 g h₃)
    have hb := progress hs h8 ha.1
    have hc := progress hs h8 hb.1
    have hd := progress hs h8 hc.1
    have hw := imagePoint_flip ha.2.2.1 hb.2.2.1 hc.2.2.1 hd.2.2.1
      ha.2.2.2 hb.2.2.2 hc.2.2.2
    unfold pt PathData.path
    rw [imagePoint_action,(eq hj).2.1,(eq h₁).2.1,(eq h₂).2.1,(eq h₃).2.1]
    rw [(eq h₂).1,(eq h₁).1,(eq hj).1] at hw ⊢
    exact hw
  · intro p hp
    obtain ⟨pr,hn⟩ := prime_odd h8 hp
    let _ : Fact p.Prime := ⟨pr⟩
    have hn' : quadraticChar (ZMod p) (-1) = ZMod.χ₄ p := by
      simpa [legendreSym] using legendreSym.at_neg_one (p := p) hn
    have ht : quadraticChar (ZMod p) 2 = ZMod.χ₈ p := by
      simpa [legendreSym] using legendreSym.at_two (p := p) hn
    have he : quadraticChar (ZMod p) 2 * quadraticChar (ZMod p) 2 = 1 := by
      rw [← sq,quadraticChar_sq_one (two_unit h8 hp)]
    rw [(reverse_step hs h8 g hg h₃ hp).2.2,step_nu hs h8 hp h₂,step_nu hs h8 hp h₁,
      step_nu hs h8 hp hj,← mul_assoc (quadraticChar (ZMod p) 2),he,one_mul,
      hn',ht,hSign_chars pr hn]
    ring

private theorem principal_sum (g : Aut)
    (h : ∀ j ∈ packet s, ∀ p ∈ s.primeFactors, nu s p (turn s g j) = nu s p j) :
    (∑ j ∈ principal s, pt s (turn s g j)) = Z s := by
  have sub : principal s ⊆ packet s := filter_subset _ _
  have inj := (turn_bij hs h8 g).2.1.mono (show (↑(principal s) : Set ℂ) ⊆ ↑(packet s) from sub)
  have hm : ∀ j ∈ principal s, turn s g j ∈ principal s := by
    intro j hj
    obtain ⟨e,hj⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨(turn_bij hs h8 g).1 e,fun p hp => (h j e p hp).trans (hj p hp)⟩
  have he : (principal s).image (turn s g) = principal s :=
    eq_of_subset_of_card_le (image_subset_iff.mpr hm) (card_image_iff.mpr inj).ge
  rw [← sum_image inj,he,Z]

theorem Z_defined : Defined s.primeFactors (Z s) := by
  intro g hg
  have hχ (S : Finset ℕ) (hS : S ⊆ s.primeFactors) : χ S g = 1 := by
    have hv : g (Untwist.roots S) = Untwist.roots S := by
      rw [Untwist.roots,map_prod]
      exact prod_congr rfl fun _ e => hg _ (hS e)
    rw [χ,ite_eq_left hv]
  have act := fun {x : ℂ} (hx : x ∈ packet s) =>
    turn_pos hs h8 g (hχ _ (Subset.refl _)) hx
  have he := principal_sum hs h8 g (by
    intro j hj p hp
    rw [(act hj).2 p hp,hχ _ (singleton_subset_iff.mpr hp),one_mul])
  refine Eq.trans ?_ he
  rw [Z,map_sum]
  exact sum_congr rfl fun j hj => (act (mem_filter.mp hj).1).1

theorem Z_h {g : Aut} (hg : Signs s.primeFactors g hSign) :
    Z s + action g (Z s) = (principal s).card • (-cusp) := by
  have hn (p : ℕ) (hp : p ∈ s.primeFactors) := (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hχ := (hg.chi_eq (Subset.refl _) hn).trans (hSign_prod hs h8)
  have he := principal_sum hs h8 g (by
    intro j hj p hp
    have hsg := hg.chi_eq (singleton_subset_iff.mpr hp) (fun q hq =>
      hn q ((singleton_subset_iff.mpr hp) hq))
    rw [prod_singleton] at hsg
    rw [(turn_neg hs h8 g hχ hj).2 p hp,hsg]
    unfold hSign
    split <;> simp)
  calc
    _ = ∑ j ∈ principal s, (pt s (turn s g j) + action g (pt s j)) := by
      rw [sum_add_distrib,he,← map_sum,Z]
    _ = _ := by
      have eq (j : ℂ) (hj : j ∈ principal s) :=
        (turn_neg hs h8 g hχ (mem_filter.mp hj).1).1
      rw [sum_congr rfl eq,sum_const]

end
end HqqPT.Genus

end

-- Twists.Genus.Product
section

/-!
Product formula for the genus signs in RankTheory/Flow.md.
Choose a represented integer prime to s on the line (t,1). The identity
4a Q(t,1) = (2at+b)²+s gives the reciprocity law also for non-fundamental
represented integers. Powers of 2 contribute no sign since s ≡ 7 mod 8.
-/

namespace HqqPT.Genus

open HqqTwin HqqTwin.CM Finset UpperHalfPlane Modular Modular.HqqCM
open scoped Classical MatrixGroups
noncomputable section

variable {s n : ℕ}

private theorem represented_symbol (h8 : s % 8 = 7) (hn : 0 < n) (hc : s.Coprime n)
    (y : ℤ) (hy : (n : ℤ) ∣ y^2 + (s : ℤ)) : jacobiSym n s = 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have ho : s % 2 = 1 := by omega
    by_cases h : n % 2 = 1
    · have he : jacobiSym (n : ℤ) s = jacobiSym (-(s : ℤ)) n := by
        rw [← jacobiSym.quadratic_reciprocity_if h ho,← neg_one_mul (s : ℤ),
          jacobiSym.mul_left,jacobiSym.at_neg_one (Nat.odd_iff.mpr h),ZMod.χ₄_nat_eq_if_mod_four]
        split_ifs <;> first | omega | simp only [one_mul,neg_one_mul]
      rw [he]
      have hg : Int.gcd (-(s : ℤ)) n = 1 := by simpa [Int.gcd] using hc.gcd_eq_one
      refine (jacobiSym.eq_one_or_neg_one hg).resolve_right fun hneg =>
        ZMod.nonsquare_of_jacobiSym_eq_neg_one hneg ⟨(y : ZMod n),?_⟩
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mpr hy
      rw [Int.cast_add,Int.cast_pow] at hz
      rw [Int.cast_neg,← sq]
      linear_combination -hz
    · have hd : 2 ∣ n := by omega
      have hm : n / 2 ∣ n := ⟨2,by omega⟩
      have ht : jacobiSym 2 s = 1 := by
        rw [jacobiSym.at_two (Nat.odd_iff.mpr ho),ZMod.χ₈_nat_eq_if_mod_eight]
        split_ifs <;> first | rfl | omega
      have hi := ih (n/2) (by omega) (by omega) (hc.of_dvd_right hm)
        (dvd_trans (show ((n / 2 : ℕ) : ℤ) ∣ (n : ℤ) by exact_mod_cast hm) hy)
      conv_lhs => arg 1; rw [← Nat.mul_div_cancel' hd, Nat.cast_mul,Nat.cast_ofNat]
      rw [jacobiSym.mul_left,ht,hi,one_mul]

private theorem jacobi_prod (a : ℤ) (T : Finset ℕ) (hT : ∀ p ∈ T, p ≠ 0) :
    (∏ p ∈ T, jacobiSym a p) = jacobiSym a (∏ p ∈ T, p) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert p T hp ih =>
    have ht : ∀ q ∈ T, q ≠ 0 := fun q hq => hT q (mem_insert_of_mem hq)
    rw [prod_insert hp,prod_insert hp,ih ht,jacobiSym.mul_right' a (hT p (mem_insert_self _ _))
      (prod_ne_zero_iff.mpr ht)]

private theorem choose_t (hs : Squarefree s) (h8 : s % 8 = 7) {z : ℍ} {a b c : ℤ}
    (hf : TwinReal.Form s z a b c) :
    ∃ t : ℤ, ∀ p ∈ s.primeFactors, ((a*t^2+b*t+c : ℤ) : ZMod p) ≠ 0 := by
  let f := fun p : ℕ => if (c : ZMod p) = 0 then 1 else 0
  have hn : ∀ p ∈ s.primeFactors, p ≠ 0 := fun _ hp => (Nat.prime_of_mem_primeFactors hp).ne_zero
  obtain ⟨t,ht⟩ := Nat.chineseRemainderOfFinset f id s.primeFactors hn (by
    intro p hp q hq e
    exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr e)
  refine ⟨t,fun p hp => ?_⟩
  let _ : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  have ht' : (t : ZMod p) = f p := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (ht p hp)
  push_cast
  rw [ht']
  by_cases hc : (c : ZMod p) = 0
  · have hz := (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mem_primeFactors hp)
    have hb : (b : ZMod p) = 0 := by
      have hsq : (b : ZMod p)^2 = 0 := by
        simpa [hc,hz] using congrArg (Int.castRingHom (ZMod p)) hf.2.1.symm
      by_contra hb
      exact pow_ne_zero 2 hb hsq
    have ha : (a : ZMod p) ≠ 0 := by
      intro ha'
      obtain ⟨v,hv⟩ := unit_exists hs hp (of_form h8 hf)
      apply hv
      have e : (1+b)/2 - (1-b)/2 = b := by omega
      have eb : (((1+b)/2 : ℤ) : ZMod p) - ↑((1-b)/2 : ℤ) = 0 := by
        rw [← Int.cast_sub,e,hb]
      simp [area_eq,formMatrix,ha',hc,eb]
    simpa [f,hc,hb] using ha
  · simp [f,hc]

theorem nu_prod (hs : Squarefree s) (h8 : s % 8 = 7) {j : ℂ} (hj : j ∈ packet s) :
    (∏ p ∈ s.primeFactors, nu s p j) = 1 := by
  have hpos := Nat.pos_of_ne_zero hs.ne_zero
  obtain ⟨z,X,hx,rfl⟩ := (mem_packet hpos).mp hj
  obtain ⟨a,b,c,hf⟩ := obtained_form hpos hx
  obtain ⟨t,ht⟩ := choose_t hs h8 hf
  let n := (a*t^2+b*t+c).toNat
  have he : 4*a*(a*t^2+b*t+c) = (2*a*t+b)^2 + (s : ℤ) := by
    linear_combination hf.2.1
  have hp : 0 < a*t^2+b*t+c := by
    have hl : 0 < 4*a*(a*t^2+b*t+c) := by rw [he]; positivity
    exact pos_of_mul_pos_right hl (by have := hf.1; positivity)
  have en : (n : ℤ) = a*t^2+b*t+c := Int.toNat_of_nonneg hp.le
  have hn : 0 < n := by omega
  have hd : (n : ℤ) ∣ (2*a*t+b)^2 + (s : ℤ) := by rw [← he,en]; exact dvd_mul_left _ _
  have hc : s.Coprime n := by
    rw [Nat.coprime_comm,← Nat.prod_primeFactors_of_squarefree hs]
    refine Nat.coprime_prod_right_iff.mpr fun p h => ?_
    rw [Nat.coprime_comm]
    apply (Nat.prime_of_mem_primeFactors h).coprime_iff_not_dvd.mpr
    intro he'
    apply ht p h
    rw [← en,Int.cast_natCast]
    exact (ZMod.natCast_eq_zero_iff n p).mpr he'
  calc
    _ = ∏ p ∈ s.primeFactors, jacobiSym n p := by
      refine prod_congr rfl fun p h => ?_
      let _ : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors h⟩
      rw [← jacobiSym.legendreSym.to_jacobiSym,en]
      have hv := ht p h
      push_cast at hv
      simpa [legendreSym] using nu_form h8 h hf (t : ZMod p) 1 (by simpa using hv)
    _ = 1 := by
      rw [jacobi_prod _ _ (fun _ hp => (Nat.prime_of_mem_primeFactors hp).ne_zero),
        Nat.prod_primeFactors_of_squarefree hs]
      exact represented_symbol h8 hn hc _ hd

end
end HqqPT.Genus

end

-- Twists.Untwist.Over
section

/-! Descent through a finite set of signed roots. The proof uses fixed complex
numbers directly and does not require a theory of bases for multiquadratic fields. -/

namespace HqqPT.Untwist

noncomputable section
open HqqTwin
variable {S : Finset ℕ} {p : ℕ} {x y : ℂ}

def Over (S : Finset ℕ) (x : ℂ) : Prop := ∀ g : Aut, Fixes S g → g x = x

theorem Fixes.trans {g k : Aut} (hg : Fixes S g) (hk : Fixes S k) :
    Fixes S (g.trans k) := by
  intro p hp
  change k (g (ρ p)) = _
  rw [hg p hp, hk p hp]

theorem Fixes.insert {g : Aut} (hg : Fixes S g) (he : g (ρ p) = ρ p) :
    Fixes (insert p S) g := by
  intro q hq
  rcases Finset.mem_insert.mp hq with rfl | h
  · exact he
  · exact hg q h

theorem Over.add (hx : Over S x) (hy : Over S y) : Over S (x+y) := by
  intro g h
  rw [map_add, hx g h, hy g h]

theorem Over.sub (hx : Over S x) (hy : Over S y) : Over S (x-y) := by
  intro g h
  rw [map_sub, hx g h, hy g h]

theorem Over.mul (hx : Over S x) (hy : Over S y) : Over S (x*y) := by
  intro g h
  rw [map_mul, hx g h, hy g h]

theorem Over.div (hx : Over S x) (hy : Over S y) : Over S (x/y) := by
  intro g h
  rw [map_div₀, hx g h, hy g h]

theorem Over.pow (hx : Over S x) (n : ℕ) : Over S (x^n) := by
  intro g h
  rw [map_pow, hx g h]

theorem Over.rat (S : Finset ℕ) (q : ℚ) : Over S q := fun g _ => map_ratCast g q

theorem Over.mono {T : Finset ℕ} (hx : Over S x) (h : S ⊆ T) : Over T x :=
  fun g hg => hx g (fun i hi => hg i (h hi))

theorem Over.fixed_pair (hx : Over (insert p S) x) {τ : Aut} (ht : Flip S p τ)
    (g : Aut) (hg : Fixes S g) :
    (g x = x ∧ g (τ x) = τ x ∧ g (ρ p) = ρ p) ∨
    (g x = τ x ∧ g (τ x) = x ∧ g (ρ p) = -ρ p) := by
  have he : g (ρ p) = ρ p ∨ g (ρ p) = -ρ p := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    rw [← map_pow, rho_sq, map_intCast]
  have comm : g (τ x) = τ (g x) := by
    have hpair : Fixes (insert p S) ((τ.trans g).trans (g.trans τ).symm) := by
      intro i hi
      apply (g.trans τ).injective
      change (g.trans τ) ((g.trans τ).symm (g (τ (ρ i)))) = τ (g (ρ i))
      rw [RingEquiv.apply_symm_apply]
      rcases Finset.mem_insert.mp hi with rfl | h
      · rcases he with he | he <;> rw [ht.2, map_neg, he] <;> simp [ht.2]
      · rw [ht.1 i h, hg i h, ht.1 i h]
    have eq := congrArg (g.trans τ) (hx _ hpair)
    exact ((g.trans τ).apply_symm_apply (g (τ x))).symm.trans eq
  rcases he with he | he
  · have h := hx g (hg.insert he)
    exact .inl ⟨h, by rw [comm,h], he⟩
  · have h : g (τ x) = x := hx (τ.trans g) ((ht.1.trans hg).insert (by
      change g (τ (ρ p)) = _
      rw [ht.2, map_neg, he, neg_neg]))
    have h2 : τ (τ x) = x := hx (τ.trans τ) ((ht.1.trans ht.1).insert (by
      change τ (τ (ρ p)) = _
      rw [ht.2, map_neg, ht.2, neg_neg]))
    exact .inr ⟨τ.injective (by rw [← comm, h, h2]), h, he⟩

theorem Over.parts (hx : Over (insert p S) x) {τ : Aut} (ht : Flip S p τ) :
    Over S ((x + τ x)/2) ∧ Over S ((x - τ x)/(2*ρ p)) := by
  constructor
  · intro g hg
    rw [map_div₀, map_ofNat, map_add]
    rcases hx.fixed_pair ht g hg with ⟨a,b,_⟩ | ⟨a,b,_⟩ <;> rw [a,b]
    rw [add_comm]
  · intro g hg
    rw [map_div₀, map_mul, map_ofNat, map_sub]
    rcases hx.fixed_pair ht g hg with ⟨a,b,c⟩ | ⟨a,b,c⟩ <;> rw [a,b,c]
    rw [mul_neg, ← neg_sub x, neg_div_neg_eq]

theorem Over.noFlip (hx : Over (insert p S) x) (ht : ¬ ∃ τ, Flip S p τ) :
    Over S x := by
  intro g hg
  apply hx g (hg.insert ?_)
  have h : g (ρ p) = ρ p ∨ g (ρ p) = -ρ p := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    rw [← map_pow, rho_sq, map_intCast]
  exact h.resolve_right fun e => ht ⟨g,hg,e⟩

theorem Over.induction {P : ℂ → Prop} (hx : Over S x)
    (hq : ∀ q : ℚ, P q) (ha : ∀ a b, P a → P b → P (a+b))
    (hm : ∀ a b, P a → P b → P (a*b))
    (hr : ∀ p ∈ S, P (ρ p)) (hn : ∀ p ∈ S, ρ p ≠ 0) : P x := by
  induction S using Finset.induction_on generalizing x with
  | empty =>
    obtain ⟨q,rfl⟩ := Sum.rational (fun g => hx g (by simp [Fixes]))
    exact hq q
  | @insert p S hp ih =>
    have ih' {a : ℂ} (e : Over S a) : P a :=
      ih e (fun q h => hr q (Finset.mem_insert_of_mem h))
        (fun q h => hn q (Finset.mem_insert_of_mem h))
    by_cases h : ∃ τ, Flip S p τ
    · obtain ⟨τ,ht⟩ := h
      have hn' := hn p (Finset.mem_insert_self _ _)
      obtain ⟨h₁,h₂⟩ := hx.parts ht
      have e := ha _ _ (ih' h₁) (hm _ _ (ih' h₂) (hr p (Finset.mem_insert_self _ _)))
      convert e using 1
      field_simp
      ring
    · exact ih' (hx.noFlip h)

end

end HqqPT.Untwist

end

-- Twists.Untwist.Signs
section

/-! Independence follows by following a single odd valuation down the tower. -/

namespace HqqPT.Untwist

noncomputable section
open HqqTwin

variable {S : Finset ℕ} {p r N : ℕ}

private theorem star_val {q : ℕ} (hpq : ¬ p ∣ q) :
    padicValRat p (star q : ℚ) = 0 := by
  unfold star
  split <;> simp [padicValRat.neg, HqqGate.val_nat_unit hpq]

private theorem even_val [Fact p.Prime] (hp : p ∉ S)
    (hS : ∀ q ∈ S, q.Prime ∧ q ≠ 2) {x : ℂ} {a : ℚ}
    (hx : Over S x) (he : x^2 = (a : ℂ)) :
    Even (padicValRat p a) := by
  by_cases ha : a = 0
  · simp [ha]
  induction S using Finset.induction_on generalizing x a with
  | empty =>
    obtain ⟨t,rfl⟩ := Sum.rational (fun g => hx g (by simp [Fixes]))
    have ht : t^2 = a := by exact_mod_cast he
    rw [← ht, HqqGate.val_sq]
    exact even_two_mul _
  | @insert q T hq ih =>
    have hpq : p ≠ q := fun h => hp (by simp [h])
    have hpt : p ∉ T := fun h => hp (Finset.mem_insert_of_mem h)
    have hT : ∀ i ∈ T, i.Prime ∧ i ≠ 2 := fun i hi => hS i (Finset.mem_insert_of_mem hi)
    have hq' := (hS q (Finset.mem_insert_self _ _)).1
    by_cases h : ∃ τ, Flip T q τ
    · obtain ⟨τ,ht⟩ := h
      have hτ : τ x = x ∨ τ x = -x := by
        apply sq_eq_sq_iff_eq_or_eq_neg.mp
        rw [← map_pow, he, map_ratCast]
      rcases hτ with hτ | hτ
      · have ho : Over T x := by
          intro g hg
          rcases hx.fixed_pair ht g hg with ⟨e,_⟩ | ⟨e,_⟩
          · exact e
          · exact e.trans hτ
        exact ih hpt hT ho he ha
      · have ho : Over T (x * ρ q) := by
          intro g hg
          rw [map_mul]
          rcases hx.fixed_pair ht g hg with ⟨e,_,e'⟩ | ⟨e,_,e'⟩
          · rw [e,e']
          · rw [e,e',hτ,neg_mul_neg]
        have hsq : (x * ρ q)^2 = ((a * (star q : ℚ) : ℚ) : ℂ) := by
          rw [mul_pow, rho_sq, he, Rat.cast_mul, Rat.cast_intCast]
        have hn : (star q : ℚ) ≠ 0 := by unfold star; split <;> simp [hq'.ne_zero]
        have ev := ih hpt hT ho hsq (mul_ne_zero ha hn)
        have nd : ¬ p ∣ q := mt (Nat.prime_dvd_prime_iff_eq Fact.out hq').mp hpq
        rwa [padicValRat.mul ha hn, star_val nd, add_zero] at ev
    · exact ih hpt hT (hx.noFlip h) he ha

theorem exists_flip (hp : p.Prime) (hpS : p ∉ S)
    (hS : ∀ q ∈ S, q.Prime ∧ q ≠ 2) : ∃ τ, Flip S p τ := by
  let _ : Fact p.Prime := ⟨hp⟩
  by_contra h
  have hx : Over S (ρ p) := by
    intro g hg
    exact (map_rho g p).resolve_right fun e => h ⟨g,hg,e⟩
  have hsq : ρ p ^ 2 = ((star p : ℚ) : ℂ) := by rw [rho_sq, Rat.cast_intCast]
  have hev := even_val hpS hS hx hsq
  have he : padicValRat p (star p : ℚ) = 1 := by
    unfold star
    split <;> simp [padicValRat.neg, padicValRat.self hp.one_lt]
  rw [he] at hev
  obtain ⟨k,hk⟩ := hev
  omega

theorem exists_signs {ε : ℕ → ℤ} (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (hε : ∀ p ∈ S, ε p = 1 ∨ ε p = -1) : ∃ g, Signs S g ε := by
  induction S using Finset.induction_on with
  | empty => exact ⟨RingEquiv.refl _, by simp [Signs]⟩
  | @insert p S hp ih =>
    have hS' : ∀ i ∈ S, i.Prime ∧ i ≠ 2 :=
      fun i hi => hS i (Finset.mem_insert_of_mem hi)
    obtain ⟨g,hg⟩ := ih hS' (fun i hi => hε i (Finset.mem_insert_of_mem hi))
    by_cases he : g (ρ p) = (ε p : ℂ) * ρ p
    · refine ⟨g, fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact he
      · exact hg i hi
    obtain ⟨τ,ht⟩ := exists_flip (hS p (Finset.mem_insert_self _ _)).1 hp hS'
    refine ⟨τ.trans g, fun i hi => ?_⟩
    change g (τ (ρ i)) = _
    rcases Finset.mem_insert.mp hi with rfl | hi
    · rw [ht.2, map_neg]
      rcases hε i (Finset.mem_insert_self _ _) with h | h <;>
        rcases map_rho g i with e | e <;> simp [h,e] at he ⊢
    · rw [ht.1 i hi, hg i hi]

theorem Auxiliary.flip (hr : Auxiliary N r) (hn : N % 8 = 5) :
    ∃ τ, Flip N.primeFactors r τ :=
  exists_flip hr.prime hr.not_mem (primes_odd hn)

theorem Auxiliary.signs (hr : Auxiliary N r) (hn : N % 8 = 5) :
    ∃ h, Signs (insert r N.primeFactors) h hSign := by
  apply exists_signs
  · intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact ⟨hr.prime, by have := hr.mod8; omega⟩
    · exact primes_odd hn i hi
  · intro i _
    unfold hSign
    split <;> simp

end

end HqqPT.Untwist

end

-- Twists.Untwist.Local
section

/-! The auxiliary prime splits at every old signed root. Its ramified quadratic
extension does not represent 2 as a norm. -/

namespace HqqPT.Untwist

noncomputable section
open Polynomial HqqLocal

variable {N p r : ℕ}

theorem Auxiliary.mod4 (hr : Auxiliary N r) : r % 4 = 3 := by
  have := hr.mod8
  omega

theorem Auxiliary.ne_two (hr : Auxiliary N r) : r ≠ 2 := by
  have := hr.mod8
  omega

theorem Auxiliary.star_square (hr : Auxiliary N r) (hn : N % 8 = 5)
    (hp : p ∈ N.primeFactors) : IsSquare (star p : ZMod r) := by
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hp2 : p ≠ 2 := (Nat.odd_iff.mpr (show N % 2 = 1 by omega)).ne_two_of_dvd_nat
    (Nat.dvd_of_mem_primeFactors hp)
  have hpr : p ≠ r := by
    rintro rfl
    simpa using hr.one p hp
  have he : (r : ZMod p) = 1 := by
    rw [← Nat.cast_one (R := ZMod p)]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr
      (show r ≡ 1 [MOD p] from (hr.one p hp).trans (Nat.mod_eq_of_lt hp'.one_lt).symm)
  have hzero : bit p r = 0 := by simp [bit, he]
  have h := bit_recip hp' hr.prime hp2 hr.ne_two hpr
  rw [hzero, zero_add, negBit_mod hr.prime hr.ne_two, ite_eq_left hr.mod4,
    mul_one, negBit_mod hp' hp2] at h
  unfold star
  by_cases h4 : p % 4 = 3
  · rw [ite_eq_left h4] at h
    rw [ite_eq_left h4, Int.cast_neg, Int.cast_natCast]
    have hh : bit r (r-1) = 1 := by
      have e : ((r-1 : ℕ) : ZMod r) = -1 := by
        rw [Nat.cast_sub hr.prime.one_le, ZMod.natCast_self, Nat.cast_one, zero_sub]
      unfold bit
      rw [e]
      exact (show negBit r = 1 by rw [negBit_mod hr.prime hr.ne_two, ite_eq_left hr.mod4])
    have heq : bit r ((r-1)*p) = 0 := by
      rw [bit_mul hr.prime (Nat.not_dvd_of_pos_of_lt
        (show 0 < r-1 by have := hr.prime.one_lt; omega) (by have := hr.prime.pos; omega))
        (fun e => hpr ((Nat.prime_dvd_prime_iff_eq hr.prime hp').mp e).symm), hh, h]
      decide
    have e : (((r-1)*p : ℕ) : ZMod r) = -(p : ZMod r) := by
      rw [Nat.cast_mul, Nat.cast_sub hr.prime.one_le, ZMod.natCast_self, Nat.cast_one,
        zero_sub, neg_one_mul]
    by_contra hns
    simp [bit, e, hns] at heq
  · rw [ite_eq_right h4] at h
    rw [ite_eq_right h4, Int.cast_natCast]
    by_contra hns
    simp [bit,hns] at h

section
variable [Fact r.Prime]

theorem Auxiliary.padic_root (hr : Auxiliary N r) (hn : N % 8 = 5)
    (hp : p ∈ N.primeFactors) : ∃ z : ℚ_[r], z^2 = (star p : ℚ_[r]) := by
  obtain ⟨a,ha⟩ := (isSquare_iff_exists_sq _).mp (hr.star_square hn hp)
  have hpr : p ≠ r := by
    rintro rfl
    simpa using hr.one p hp
  have hp0 : (p : ZMod r) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff, Nat.prime_dvd_prime_iff_eq hr.prime
      (Nat.prime_of_mem_primeFactors hp)]
    exact Ne.symm hpr
  have ha0 : a ≠ 0 := by
    intro e
    have he : (star p : ZMod r) ≠ 0 := by unfold star; split <;> simp [hp0]
    apply he
    rw [ha,e,zero_pow two_ne_zero]
  let u : ℤ_[r] := a.val
  have hu : PadicInt.toZMod u = a := by
    rw [show u = (a.val : ℤ_[r]) by rfl, map_natCast, ZMod.natCast_zmod_val]
  have hunit : ‖u‖ = 1 := by
    exact (Res.unit_iff (x := (u : ℚ_[r])) ⟨u,rfl,hu⟩).mp ha0
  have he : ‖u^2 - (star p : ℤ_[r])‖ < 1 := by
    let t := u^2 - (star p : ℤ_[r])
    have ht : PadicInt.toZMod t = 0 := by
      unfold t
      rw [map_sub, map_pow, map_intCast, hu, ha, sub_self]
    exact (Res.zero_iff (x := (t : ℚ_[r])) ⟨t,rfl,ht⟩).mp rfl
  have htwo : ‖(2 : ℤ_[r])‖ = 1 := by
    have hcop := (Nat.coprime_primes Nat.prime_two hr.prime).mpr (Ne.symm hr.ne_two)
    simpa only [Nat.cast_ofNat] using (PadicInt.norm_natCast_eq_one_iff.mpr hcop.symm)
  let F : Polynomial ℤ := X^2 - C (star p)
  have heval (z : ℤ_[r]) : F.aeval z = z^2 - (star p : ℤ_[r]) := by simp [F]
  have hder : F.derivative.aeval u = 2 * u := by
    unfold F
    rw [derivative_sub, derivative_X_pow, derivative_C, sub_zero, map_mul, aeval_C,
      map_pow, aeval_X]
    norm_num
  have hsmall : ‖F.aeval u‖ < ‖F.derivative.aeval u‖^2 := by
    rw [heval, hder, norm_mul, htwo, hunit, mul_one, one_pow]
    exact he
  obtain ⟨z,hz,_⟩ := hensels_lemma hsmall
  rw [heval, sub_eq_zero] at hz
  exact ⟨z, by rw [← PadicInt.coe_pow, hz, PadicInt.coe_intCast]⟩

private theorem odd_norm_ne (x y : ℚ_[r]) (hy : y ≠ 0) :
    ‖(r : ℚ_[r]) * y^2‖ ≠ ‖x^2‖ := by
  have hp : r.Prime := Fact.out
  have hr : (r : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have ho : Odd (padicValRat r (r : ℚ)) := by rw [padicValRat.self hp.one_lt]; exact odd_one
  have h := HqqFilter.nonsquare_norm hr ho (x/y)
  rw [Rat.cast_natCast, div_pow, norm_div, ne_eq,
    eq_div_iff (norm_ne_zero_iff.mpr (pow_ne_zero 2 hy)), ← norm_mul] at h
  exact h

theorem Auxiliary.no_norm (hr : Auxiliary N r) (x y : ℚ_[r]) :
    x^2 + (r : ℚ_[r])*y^2 ≠ 2 := by
  intro he
  have htwo : ‖(2 : ℚ_[r])‖ = 1 := by
    have hc := (Nat.coprime_primes Nat.prime_two hr.prime).mpr (Ne.symm hr.ne_two)
    simpa using (Padic.norm_natCast_eq_one_iff (p := r)).mpr hc.symm
  have hmax : max ‖x^2‖ ‖(r : ℚ_[r])*y^2‖ = 1 := by
    by_cases hy : y = 0
    · rw [hy, zero_pow two_ne_zero, mul_zero, add_zero] at he
      rw [he, htwo, hy, zero_pow two_ne_zero, mul_zero, norm_zero, max_eq_left zero_le_one]
    rw [← IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (Ne.symm (odd_norm_ne x y hy)),
      he, htwo]
  have hx : ‖x‖ ≤ 1 := by
    have e := (max_le_iff.mp hmax.le).1
    rw [norm_pow] at e
    nlinarith
  have hy : ‖(r : ℚ_[r])*y^2‖ < 1 := by
    refine lt_of_le_of_ne (max_le_iff.mp hmax.le).2 ?_
    by_cases h : y = 0
    · simp [h]
    simpa using odd_norm_ne 1 y h
  obtain ⟨a,ha⟩ := Res.exists_of_le hx
  obtain ⟨b,hb⟩ := Res.exists_of_le hy.le
  have e := ((ha.pow 2).add hb).congr (Res.nat 2) (by simpa using he)
  rw [hb.zero_iff.mpr hy, add_zero, Nat.cast_ofNat] at e
  have ht := bit_two_mod hr.prime hr.ne_two
  have hs : IsSquare (2 : ZMod r) := (isSquare_iff_exists_sq _).mpr ⟨a,e.symm⟩
  simp [bit, hs, hr.mod8] at ht

theorem Auxiliary.no_i (hr : Auxiliary N r) (x : ℚ_[r]) : x^2 ≠ -1 := by
  intro he
  have hx : ‖x‖ ≤ 1 := by
    have e := congrArg norm he
    rw [norm_pow, norm_neg, norm_one] at e
    nlinarith
  obtain ⟨a,ha⟩ := Res.exists_of_le hx
  have e := (ha.pow 2).congr Res.one.neg he
  have hs : IsSquare (-1 : ZMod r) := (isSquare_iff_exists_sq _).mpr ⟨a,e.symm⟩
  have ht := negBit_mod hr.prime hr.ne_two
  simp [negBit, hs, hr.mod4] at ht

end
end
end HqqPT.Untwist

end

-- Twists.Untwist.Embedding
section

/-! Transport simultaneous equations along a single embedding of the
algebraic closure of the rationals. Each old signed root lands in ℚ_[r]. -/

namespace HqqPT.Untwist

noncomputable section

variable {N r : ℕ}

section
variable [Fact r.Prime]

private abbrev K := AlgebraicClosure ℚ
private abbrev L (r : ℕ) [Fact r.Prime] := AlgebraicClosure ℚ_[r]

private def Transport (a : K →ₐ[ℚ] ℂ) (b : K →ₐ[ℚ] L r) (x : ℂ) : Prop :=
  ∃ t : K, a t = x ∧ ∃ u : ℚ_[r], b t = algebraMap ℚ_[r] (L r) u

private theorem transport_root (a : K →ₐ[ℚ] ℂ) (b : K →ₐ[ℚ] L r)
    (p : ℕ) (hp : ∃ z : ℚ_[r], z^2 = (star p : ℚ_[r])) :
    Transport a b (ρ p) := by
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (star p : K) zero_lt_two
  have hat : a t = ρ p ∨ a t = -ρ p := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    rw [← map_pow, ht, map_intCast, rho_sq]
  obtain ⟨z,hz⟩ := hp
  let j := algebraMap ℚ_[r] (L r)
  have hbt : b t = j z ∨ b t = -j z := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    rw [← map_pow, ht, map_intCast, ← map_pow, hz, map_intCast]
  obtain ⟨w,hw⟩ : ∃ w : ℚ_[r], b t = j w := by
    rcases hbt with h | h
    · exact ⟨z,h⟩
    · exact ⟨-z, by rw [map_neg,h]⟩
  rcases hat with h | h
  · exact ⟨t,h,w,hw⟩
  · exact ⟨-t,by rw [map_neg,h,neg_neg],-w,by rw [map_neg,map_neg,hw]⟩

private theorem transport (a : K →ₐ[ℚ] ℂ) (b : K →ₐ[ℚ] L r)
    (hr : Auxiliary N r) (hn : N % 8 = 5) {x : ℂ} (hx : Over N.primeFactors x) :
    Transport a b x := by
  apply hx.induction
  · intro q
    exact ⟨q, map_ratCast _ _, q, by rw [map_ratCast, map_ratCast]⟩
  · rintro _ _ ⟨t,rfl,u,hu⟩ ⟨v,rfl,w,hw⟩
    exact ⟨t+v,map_add _ _ _,u+w,by rw [map_add,hu,hw,map_add]⟩
  · rintro _ _ ⟨t,rfl,u,hu⟩ ⟨v,rfl,w,hw⟩
    exact ⟨t*v,map_mul _ _ _,u*w,by rw [map_mul,hu,hw,map_mul]⟩
  · exact fun p hp => transport_root a b p (hr.padic_root hn hp)
  · exact fun _ hp => rho_ne_zero (Nat.prime_of_mem_primeFactors hp).ne_zero

end

theorem Auxiliary.conic (hr : Auxiliary N r) (hn : N % 8 = 5)
    {x y : ℂ} (hx : Over N.primeFactors x) (hy : Over N.primeFactors y) :
    x^2 + (r : ℂ)*y^2 ≠ 2 := by
  intro e
  let _ : Fact r.Prime := ⟨hr.prime⟩
  let a : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let b : K →ₐ[ℚ] L r := IsAlgClosed.lift
  obtain ⟨t,rfl,u,hu⟩ := transport a b hr hn hx
  obtain ⟨v,rfl,w,hw⟩ := transport a b hr hn hy
  have he : t^2 + (r : K)*v^2 = 2 := a.injective (by
    rw [map_add,map_pow,map_mul,map_natCast,map_pow,map_ofNat]
    exact e)
  apply hr.no_norm u w
  apply (algebraMap ℚ_[r] (L r)).injective
  rw [map_add,map_pow,map_mul,map_natCast,map_pow,map_ofNat,← hu,← hw]
  simpa only [map_add,map_pow,map_mul,map_natCast,map_ofNat] using congrArg b he

theorem Auxiliary.no_sqrt_two (hr : Auxiliary N r) (hn : N % 8 = 5)
    {x : ℂ} (hx : Over N.primeFactors x) : x^2 ≠ 2 := by
  simpa using hr.conic hn hx (y := 0) (by intro g _; exact map_zero g)

theorem Auxiliary.no_sqrt_neg_one (hr : Auxiliary N r) (hn : N % 8 = 5)
    {x : ℂ} (hx : Over N.primeFactors x) : x^2 ≠ -1 := by
  intro e
  let _ : Fact r.Prime := ⟨hr.prime⟩
  let a : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let b : K →ₐ[ℚ] L r := IsAlgClosed.lift
  obtain ⟨t,rfl,u,hu⟩ := transport a b hr hn hx
  have he : t^2 = -1 := a.injective (by rw [map_pow,map_neg,map_one]; exact e)
  apply hr.no_i u
  apply (algebraMap ℚ_[r] (L r)).injective
  rw [map_pow,← hu,map_neg,map_one]
  simpa only [map_pow,map_neg,map_one] using congrArg b he

end

end HqqPT.Untwist

end

-- Twists.Untwist.Cusp
section

/-! The two-dimensional norm obstruction on X₀(32). -/

namespace HqqPT.Untwist

noncomputable section

open HqqTwin WeierstrassCurve Affine

variable {N r : ℕ} {S : Finset ℕ} {X P : APt} {τ : Aut} {x y : ℂ}

private theorem rho_ne_neg (hr : r ≠ 0) : ρ r ≠ -ρ r := by
  intro e
  apply rho_ne_zero hr
  linear_combination (1/2 : ℂ) * e

theorem Defined.coords {h : A.Nonsingular x y} (hx : Defined S (.some x y h)) :
    Over S x ∧ Over S y := by
  have e (g : Aut) (hg : Fixes S g) : g x = x ∧ g y = y := by
    have h' := hx g hg
    rwa [action_some, Point.some.injEq] at h'
  exact ⟨fun g h => (e g h).1, fun g h => (e g h).2⟩

theorem Defined.norm (hx : Defined (insert r S) X) (ht : Flip S r τ) (hr : r ≠ 0) :
    Defined S (X + action τ X) := by
  intro g hg
  rw [map_add]
  cases X with
  | zero => rfl
  | some x y h =>
    obtain ⟨hx,hy⟩ := hx.coords
    have he := rho_ne_neg hr
    rw [action_some, action_some, action_some]
    rcases hx.fixed_pair ht g hg with ⟨a,b,c⟩ | ⟨a,b,c⟩ <;>
      rcases hy.fixed_pair ht g hg with ⟨d,e,f⟩ | ⟨d,e,f⟩
    · exact congrArg₂ (·+·) (by rw [Point.some.injEq]; exact ⟨a,d⟩)
        (by rw [Point.some.injEq]; exact ⟨b,e⟩)
    · exact (he (c.symm.trans f)).elim
    · exact (he (f.symm.trans c)).elim
    · rw [add_comm]
      exact congrArg₂ (·+·) (by rw [Point.some.injEq]; exact ⟨b,e⟩)
        (by rw [Point.some.injEq]; exact ⟨a,d⟩)

private theorem cusp_ne_zero {T : APt} (hT : T = cusp ∨ T = -cusp) : T ≠ 0 := by
  intro e
  have h := Sum.double_T hT
  rw [e,zero_add] at h
  exact Sum.S_ne h.symm

private theorem x_cusp {h : A.Nonsingular x y}
    (ht : Point.some x y h = cusp ∨ Point.some x y h = -cusp) : x = 2 :=
  (Point.X_eq_iff (h₁ := h) (h₂ := smooth_iff.mpr
    (show (4 : ℂ)^2 = (2 : ℂ)^3 + 4*2 by norm_num))).mpr ht

theorem Auxiliary.double_ne_cusp (hr : Auxiliary N r) (hn : N % 8 = 5)
    (hx : Defined N.primeFactors X) : ¬(X+X = cusp ∨ X+X = -cusp) := by
  intro hT
  have hd := cusp_ne_zero hT
  cases X with
  | zero => exact hd (zero_add _)
  | some x y h =>
    obtain ⟨w,hw,he⟩ := Sum.double_coords h hd
    rw [he] at hT
    apply hr.no_sqrt_two hn (x := Sum.root x y) _ (x_cusp hT)
    obtain ⟨a,b⟩ := hx.coords
    intro g hg
    simp only [Sum.root,map_div₀,map_sub,map_pow,map_ofNat,map_mul,a g hg,b g hg]

private theorem no_product (hr : Auxiliary N r) (hn : N % 8 = 5)
    (ht : Flip N.primeFactors r τ) (hx : Over (insert r N.primeFactors) x) :
    x * τ x ≠ 2 := by
  intro he
  obtain ⟨a,b⟩ := hx.parts ht
  apply hr.conic hn a b
  have h0 := rho_ne_zero hr.prime.ne_zero
  rw [show (r : ℂ) = -(ρ r ^ 2) by rw [hr.rho_sq_neg,neg_neg]]
  refine Eq.trans ?_ he
  field_simp
  ring

private theorem chord {u v : ℂ} (h : A.Nonsingular x y) (k : A.Nonsingular u v)
    (hne : x ≠ u)
    (ht : Point.some x y h + Point.some u v k = cusp ∨
      Point.some x y h + Point.some u v k = -cusp) :
    ((x*v-u*y)/(x-u))^2 = 2*x*u := by
  rw [Point.add_of_X_ne hne] at ht
  have he := x_cusp ht
  rw [slope_of_X_ne hne] at he
  simp [model_eq, addX] at he
  have e : (y-v)^2 = (x+u+2)*(x-u)^2 := by
    have hn := sub_ne_zero.mpr hne
    field_simp at he
    linear_combination he
  rw [div_pow,div_eq_iff (pow_ne_zero 2 (sub_ne_zero.mpr hne))]
  linear_combination x*u*e + x*(x-u)*(smooth_iff.mp k) - u*(x-u)*(smooth_iff.mp h)

theorem Auxiliary.norm_ne_cusp (hr : Auxiliary N r) (hn : N % 8 = 5)
    (ht : Flip N.primeFactors r τ) (hx : Defined (insert r N.primeFactors) X) :
    ¬(X+action τ X = cusp ∨ X+action τ X = -cusp) := by
  intro hT
  have hd := cusp_ne_zero hT
  have hX : X ≠ 0 := by
    intro e
    rw [e,map_zero,zero_add] at hd
    exact hd rfl
  have hS : X ≠ Sum.S := by
    intro e
    rw [e,Sum.act_S,Sum.S_double] at hd
    exact hd rfl
  obtain ⟨x,y,h,rfl,hx0⟩ := Sum.affine_ne_S hX hS
  obtain ⟨hx,hy⟩ := hx.coords
  rw [action_some] at hT hd
  by_cases he : x = τ x
  · rcases (Point.X_eq_iff (h₁ := h) (h₂ := smooth_iff.mpr
      (show τ y ^ 2 = (τ x)^3 + 4*τ x by
        simpa only [map_pow,map_mul,map_add,map_ofNat] using
          congrArg τ (smooth_iff.mp h)))).mp he with e | e
    · have hye := (Point.some.inj e).2
      rw [← e] at hT
      apply hr.double_ne_cusp hn _ hT
      intro g hg
      rw [action_some,Point.some.injEq]
      constructor
      · rcases hx.fixed_pair ht g hg with ⟨a,_⟩ | ⟨a,_⟩
        · exact a
        · exact a.trans he.symm
      · rcases hy.fixed_pair ht g hg with ⟨a,_⟩ | ⟨a,_⟩
        · exact a
        · exact a.trans hye.symm
    · exact hd (by rw [e,neg_add_cancel])
  let b := (x*τ y-τ x*y)/(x-τ x)
  have hb : b^2 = 2*x*τ x := chord h _ he hT
  have hb0 : b ≠ 0 := by
    intro e
    have hne : 2*x*τ x ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero hx0) (map_ne_zero_iff τ τ.injective |>.mpr hx0)
    exact hne (by rw [← hb,e,zero_pow two_ne_zero])
  have hbS : Over N.primeFactors b := by
    intro g hg
    unfold b
    rw [map_div₀,map_sub,map_mul,map_mul,map_sub]
    rcases hx.fixed_pair ht g hg with ⟨a,c,d⟩ | ⟨a,c,d⟩ <;>
      rcases hy.fixed_pair ht g hg with ⟨e,f,k⟩ | ⟨e,f,k⟩
    · rw [a,c,e,f]
    · exact (rho_ne_neg hr.prime.ne_zero (d.symm.trans k)).elim
    · exact (rho_ne_neg hr.prime.ne_zero (k.symm.trans d)).elim
    · rw [a,c,e,f,← neg_sub (x*τ y),← neg_sub x,neg_div_neg_eq]
  have h2 : Over (insert r N.primeFactors) 2 := by intro g _; rw [map_ofNat]
  apply no_product hr hn ht ((h2.mul hx).div (hbS.mono (Finset.subset_insert _ _)))
  rw [map_div₀,map_mul,map_ofNat,hbS τ ht.1]
  rw [div_mul_div_comm, div_eq_iff (mul_ne_zero hb0 hb0), ← sq b, hb]
  ring

end
end HqqPT.Untwist

end

-- Twists.Untwist.Extract
section

/-! Extract a rational triangle from a character point on y² = x³ + 4x.
Only the rational functions of the dual two-isogeny are needed. -/

namespace HqqPT.Untwist

noncomputable section

open HqqTwin WeierstrassCurve Affine

variable {N : ℕ}

private theorem triangle_of_quartic (hn : 0 < N) {u v : ℚ} (hu : u ≠ 0)
    (hv : v ≠ 0) (he : u^4 = v^2 + (N : ℚ)^2) : Triangle N := by
  have hnq : (0 : ℚ) < N := by exact_mod_cast hn
  let a := v/u
  let b := 2*N*u/v
  let c := (u^4 + (N : ℚ)^2)/(u*v)
  have hab : a*b = 2*N := by
    unfold a b
    field_simp
  have hc : a^2+b^2 = c^2 := by
    unfold a b c
    field_simp
    linear_combination -(u^4 + v^2 - (N : ℚ)^2) * he
  refine ⟨|a|, |b|, |c|, abs_pos.mpr ?_, abs_pos.mpr ?_, abs_pos.mpr ?_, ?_, ?_⟩
  · exact div_ne_zero hv hu
  · unfold b
    positivity
  · unfold c
    positivity
  · simpa only [sq_abs] using hc
  · rw [← abs_mul, hab, abs_of_pos (by positivity)]

private theorem triangle_of_coords (hn : 0 < N) {x y : ℚ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hne : x^2 ≠ 4) (he : y^2 = N*(x^3+4*x)) : Triangle N := by
  have hN : (N : ℚ) ≠ 0 := by positivity
  refine triangle_of_quartic hn (u := y/(2*x)) (v := N*(x^2-4)/(4*x))
    (div_ne_zero hy (mul_ne_zero two_ne_zero hx))
    (div_ne_zero (mul_ne_zero hN (sub_ne_zero.mpr hne)) (mul_ne_zero (by norm_num) hx)) ?_
  field_simp
  linear_combination 16 * (y^2 + N*(x^3 + 4*x)) * he

private theorem coords_anti {x y : ℂ} (h : A.Nonsingular x y)
    (ha : Anti N.primeFactors (.some x y h)) :
    (∀ g : Aut, g x = x) ∧ ∀ g : Aut, g (roots N.primeFactors * y) =
      roots N.primeFactors * y := by
  suffices h' : ∀ g : Aut, g x = x ∧
      g (roots N.primeFactors*y) = roots N.primeFactors*y from
    ⟨fun g => (h' g).1, fun g => (h' g).2⟩
  intro g
  have e := ha g
  rw [action_some] at e
  rw [map_mul, map_roots]
  rcases chi_cases N.primeFactors g with hχ | hχ
  · rw [hχ, one_smul, Point.some.injEq] at e
    simp [hχ, e.1, e.2]
  · rw [hχ, neg_one_smul, Point.neg_some, Point.some.injEq, Sum.neg_y] at e
    simp [hχ, e.1, e.2]

theorem Anti.triangle {P : APt} (ha : Anti N.primeFactors P)
    (hs : Squarefree N) (hn : N % 8 = 5) (h4 : P+P+(P+P) ≠ 0) : Triangle N := by
  have h2 : P+P ≠ 0 := fun e => h4 (by rw [e, zero_add])
  have hp : P ≠ 0 := fun e => h2 (by rw [e, zero_add])
  have ht : P ≠ Sum.S := fun e => h2 (by rw [e, Sum.S_double])
  obtain ⟨x,y,h,rfl,hx⟩ := Sum.affine_ne_S hp ht
  have hy : y ≠ 0 := by
    intro e
    exact h2 (Point.add_self_of_Y_eq (by rw [Sum.neg_y, e, neg_zero]))
  have hn4 : x^2 ≠ 4 := by
    intro hx4
    obtain ⟨w,hw,he⟩ := Sum.double_coords h h2
    have hz : Sum.root x y = 0 := by simp [Sum.root, hx4]
    have hw0 : w = 0 := by
      have eq := smooth_iff.mp hw
      apply sq_eq_zero_iff.mp
      simpa [hz] using eq
    apply h4
    rw [he]
    exact Point.add_self_of_Y_eq (by rw [Sum.neg_y, hw0, neg_zero])
  obtain ⟨fx,fy⟩ := coords_anti h ha
  obtain ⟨u,hu⟩ := Sum.rational fx
  obtain ⟨v,hv⟩ := Sum.rational fy
  have hroot := roots_sq_five hs hn
  have hr : roots N.primeFactors ≠ 0 := roots_ne_zero fun _ h =>
    (Nat.prime_of_mem_primeFactors h).ne_zero
  apply triangle_of_coords (N := N) (x := u) (y := v) (by omega)
  · exact_mod_cast (show (u : ℂ) ≠ 0 by rwa [hu])
  · exact_mod_cast (show (v : ℂ) ≠ 0 by rw [hv]; exact mul_ne_zero hr hy)
  · exact_mod_cast (show (u : ℂ)^2 ≠ 4 by rwa [hu])
  · have e : (v : ℂ)^2 = N*((u : ℂ)^3+4*u) := by
      rw [hv, mul_pow, hroot, hu, smooth_iff.mp h]
    exact_mod_cast e

end

end HqqPT.Untwist

end

-- Twists.Untwist
section

/-! Nonvanishing of a norm with nonzero inversion term and descent to a triangle. -/

namespace HqqPT.Untwist

noncomputable section

open HqqTwin WeierstrassCurve Affine

variable {N r : ℕ} {τ h : Aut} {X P : APt}

private theorem two_torsion (hn : N % 8 = 5) (hr : Auxiliary N r)
    (hp : Defined N.primeFactors P) (h2 : P+P = 0) : P = 0 ∨ P = Sum.S := by
  by_contra! h
  obtain ⟨x,y,hs,rfl,hx⟩ := Sum.affine_ne_S h.1 h.2
  have he := neg_eq_of_add_eq_zero_left h2
  rw [Point.neg_some,Point.some.injEq,Sum.neg_y] at he
  have hy : y = 0 := by linear_combination (-1/2 : ℂ) * he.2
  have e := smooth_iff.mp hs
  rw [hy,zero_pow two_ne_zero] at e
  have h2' : Over N.primeFactors 2 := by intro g _; rw [map_ofNat]
  apply hr.no_sqrt_neg_one hn (hp.coords.1.div h2')
  have ex : x^2 = -4 := by
    apply mul_left_cancel₀ hx
    linear_combination -e
  rw [div_pow, ex]
  norm_num

private theorem half_S (hn : N % 8 = 5) (hr : Auxiliary N r)
    (hp : Defined N.primeFactors P) (h2 : P+P = Sum.S) :
    P = cusp ∨ P = -cusp := by
  have he : Defined N.primeFactors (P-cusp) := by
    intro g hg
    rw [map_sub,hp g hg,Sum.act_cusp]
  have h0 : (P-cusp)+(P-cusp) = 0 := by
    rw [sub_add_sub_comm,h2,Sum.cusp_double,sub_self]
  rcases two_torsion hn hr he h0 with e | e
  · exact Or.inl (sub_eq_zero.mp e)
  · right
    rw [sub_eq_iff_eq_add.mp e, ← Sum.S_neg, ← Sum.cusp_double]
    abel

private theorem even_of_fixed_multiple (hinv : P + action h P = Sum.S)
    {k : ℕ} (hk : k • P = 0 ∨ k • P = Sum.S) : Even k := by
  have hz : k • Sum.S = 0 := by
    calc
      _ = k • P + action h (k • P) := by rw [← hinv,nsmul_add,map_nsmul]
      _ = 0 := by
        rcases hk with e | e
        · rw [e,map_zero,zero_add]
        · rw [e,Sum.act_S,Sum.S_double]
  rcases Nat.even_or_odd k with e | ⟨j,hj⟩
  · exact e
  · rw [hj,add_smul,one_smul,mul_comm 2,mul_smul,two_smul,Sum.S_double,nsmul_zero,
      zero_add] at hz
    exact (Sum.S_ne hz).elim

theorem norm_nontorsion (hn : N % 8 = 5) (hr : Auxiliary N r)
    (ht : Flip N.primeFactors r τ) (hx : Defined (insert r N.primeFactors) X)
    (hp : P = X + action τ X) (hinv : P + action h P = Sum.S)
    {n : ℕ} (hnz : n ≠ 0) : n • P ≠ 0 := by
  have hdef : Defined N.primeFactors P := hp.symm ▸ hx.norm ht hr.prime.ne_zero
  have hm (k : ℕ) : Defined N.primeFactors (k • P) := by
    intro g hg
    rw [map_nsmul,hdef g hg]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro e
    obtain ⟨k,hk⟩ := even_of_fixed_multiple hinv (Or.inl e)
    rw [hk,add_smul] at e
    rcases two_torsion hn hr (hm k) e with h0 | hS
    · exact ih k (by omega) (by omega) h0
    obtain ⟨j,hj⟩ := even_of_fixed_multiple hinv (Or.inr hS)
    rw [hj,add_smul] at hS
    have hC := half_S hn hr (hm j) hS
    have hX : Defined (insert r N.primeFactors) (j • X) := by
      intro g hg
      rw [map_nsmul,hx g hg]
    rw [hp,nsmul_add,← map_nsmul] at hC
    exact hr.norm_ne_cusp hn ht hX hC

theorem triangle {N r : ℕ} (hs : Squarefree N) (hn : N % 8 = 5)
    (hr : Auxiliary N r) {τ h : Aut} (ht : Flip N.primeFactors r τ)
    {X P : APt} (hx : Defined (insert r N.primeFactors) X)
    (hp : P = X + action τ X) (hinv : P + action h P = Sum.S)
    {m : ℕ} (hm : m ≠ 0) (ha : Anti N.primeFactors (m • P)) :
    HqqPT.Triangle N := by
  apply ha.triangle hs hn
  rw [← add_smul,← add_smul]
  exact norm_nontorsion hn hr ht hx hp hinv (by omega)

end

end HqqPT.Untwist

end
