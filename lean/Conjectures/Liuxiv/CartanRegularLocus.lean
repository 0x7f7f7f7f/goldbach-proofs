import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Ring


private theorem cartan_generic (k : Type) [Field k] [IsAlgClosed k]
    {I R : Type} [Fintype I] [Fintype R] [DecidableEq R] (w : I → R → ℤ) :
    ∃ a : R → kˣ, ∀ i j, w i ≠ w j →
      (∏ r, a r ^ w i r) ≠ (∏ r, a r ^ w j r) := by
  classical
  have aux (s : Finset R) : ∃ a : R → kˣ, ∀ i j,
      (∏ r ∈ s, a r ^ w i r) = (∏ r ∈ s, a r ^ w j r) →
      ∀ r ∈ s, w i r = w j r := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨fun _ => 1, fun _ _ _ _ hr => (Finset.notMem_empty _ hr).elim⟩
    | @insert r s hr ih =>
      obtain ⟨a, ha⟩ := ih
      let b (i : I) : kˣ := ∏ v ∈ s, a v ^ w i v
      let bad (ij : I × I) : Finset k :=
        Polynomial.nthRootsFinset (w ij.1 r - w ij.2 r).toNat
          ((b ij.2 / b ij.1 : kˣ) : k)
      obtain ⟨x, hx⟩ := (insert (0 : k) (Finset.univ.biUnion bad)).exists_notMem
      have hx0 : x ≠ 0 := fun h => hx (Finset.mem_insert.mpr (.inl h))
      let u : kˣ := Units.mk0 x hx0
      have avoid (i j : I) (hlt : w j r < w i r) :
          u ^ w i r * b i ≠ u ^ w j r * b j := by
        intro he
        have hp : 0 < (w i r - w j r).toNat := by omega
        have hz : u ^ (w i r - w j r).toNat = b j / b i := by
          rw [← zpow_natCast, Int.toNat_of_nonneg (by omega : 0 ≤ w i r - w j r),
            zpow_sub, ← div_eq_mul_inv, div_eq_div_iff_mul_eq_mul]
          exact he.trans (mul_comm _ _)
        apply hx
        refine Finset.mem_insert.mpr (.inr (Finset.mem_biUnion.mpr
          ⟨(i,j), Finset.mem_univ _, ?_⟩))
        exact (Polynomial.mem_nthRootsFinset hp ((b j / b i : kˣ) : k)).mpr
          (congrArg (fun z : kˣ => (z : k)) hz)
      let a' := Function.update a r u
      have step (i : I) : (∏ v ∈ insert r s, a' v ^ w i v) = u ^ w i r * b i := by
        rw [Finset.prod_insert hr, show a' r = u from Function.update_self _ _ _]
        congr 1
        apply Finset.prod_congr rfl
        intro v hv
        have hvr : v ≠ r := fun h => hr (h ▸ hv)
        rw [show a' v = a v from Function.update_of_ne hvr _ _]
      refine ⟨a', ?_⟩
      intro i j he
      rw [step, step] at he
      have hij : w i r = w j r := by
        rcases lt_trichotomy (w i r) (w j r) with h | h | h
        · exact (avoid j i h he.symm).elim
        · exact h
        · exact (avoid i j h he).elim
      rw [hij] at he
      intro v hv
      rcases Finset.mem_insert.mp hv with hv | hv
      · exact hv.symm ▸ hij
      · exact ha i j (mul_left_cancel he) v hv
  obtain ⟨a, ha⟩ := aux Finset.univ
  refine ⟨a, ?_⟩
  intro i j hij he
  exact hij (funext fun r => ha i j he r (Finset.mem_univ r))

private theorem cartan_left_poly {k I : Type} [Field k] [Fintype I] [DecidableEq I]
    {G : Subgroup (Matrix.GeneralLinearGroup I k)} (a : G)
    (p : MvPolynomial (I × I) k) :
    ∃ q : MvPolynomial (I × I) k, ∀ g : G,
      MvPolynomial.eval (fun ij => g.val.val ij.1 ij.2) q =
      MvPolynomial.eval (fun ij => (a * g).val.val ij.1 ij.2) p := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨MvPolynomial.C c, fun g => by simp⟩
  | add p q hp hq =>
    obtain ⟨p', hp'⟩ := hp
    obtain ⟨q', hq'⟩ := hq
    exact ⟨p' + q', fun g => by rw [map_add, map_add, hp', hq']⟩
  | mul_X p ij hp =>
    obtain ⟨p', hp'⟩ := hp
    refine ⟨p' * (∑ l : I, MvPolynomial.C (a.val.val ij.1 l) *
        MvPolynomial.X (l, ij.2)), fun g => ?_⟩
    rw [map_mul, map_mul, hp', MvPolynomial.eval_X]
    congr 1
    change _ = (a.val.val * g.val.val) ij.1 ij.2
    simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.mul_apply]

private theorem cartan_orbit_eq {G : Type} [Group G] (H : Subgroup G) (a x : G)
    (he : H.map (MulAut.conj x).toMonoidHom = H.map (MulAut.conj a).toMonoidHom) :
    H.map (MulAut.conj (a⁻¹ * x)).toMonoidHom = H := by
  have h := congrArg (fun J : Subgroup G => J.map (MulAut.conj a⁻¹).toMonoidHom) he
  have hcomp (y : G) :
      (MulAut.conj a⁻¹).toMonoidHom.comp (MulAut.conj y).toMonoidHom =
      (MulAut.conj (a⁻¹ * y)).toMonoidHom := by
    ext z
    change (MulAut.conj a⁻¹) (MulAut.conj y z) = MulAut.conj (a⁻¹ * y) z
    rw [map_mul]
    rfl
  have hid : (MulAut.conj (1 : G)).toMonoidHom = MonoidHom.id G := by
    ext z
    change MulAut.conj (1 : G) z = z
    simp
  simp only [Subgroup.map_map, hcomp, inv_mul_cancel, hid, Subgroup.map_id] at h
  exact h

private theorem cartan_central (k I R : Type) [Field k] [Fintype I] [DecidableEq I]
    (G : Subgroup (Matrix.GeneralLinearGroup I k)) (t : (R → kˣ) →* G) :
    let T := t.range
    let C := Subgroup.centralizer (T : Set G)
    let ev := fun (p : MvPolynomial (I × I) k) (g : G) =>
      MvPolynomial.eval (fun ij => g.val.val ij.1 ij.2) p
    let irr := fun (H : Subgroup G) =>
      ∀ p q, (∀ g ∈ H, ev p g * ev q g = 0) →
        (∀ g ∈ H, ev p g = 0) ∨ (∀ g ∈ H, ev q g = 0)
    irr C →
    ∀ (B : Set (Subgroup G)),
      {H ∈ B | T ≤ H}.Finite →
      (∀ H ∈ B, ∀ g : G, H.map (MulAut.conj g).toMonoidHom ∈ B) →
      (∀ H ∈ B, ∀ g : G, H.map (MulAut.conj g).toMonoidHom = H → g ∈ H) →
      (∀ H ∈ B, ∀ x ∉ H, ∃ p, ev p x ≠ 0 ∧ ∀ y ∈ H, ev p y = 0) →
      (∃ H ∈ B, ∃ J ∈ B, H ⊓ J = T) →
      C = T := by
  classical
  intro T C ev irr hC B hfin hmap hnorm hclosed hinter
  have sub (H : Subgroup G) (hH : H ∈ B) (hT : T ≤ H) : C ≤ H := by
    intro x hx
    by_contra hnot
    obtain ⟨p, hp, hpH⟩ := hclosed H hH x hnot
    let orb (g : G) := H.map (MulAut.conj g).toMonoidHom
    have ho (g : G) (hg : g ∈ C) : orb g ∈ {J ∈ B | T ≤ J} := by
      refine ⟨hmap H hH g, ?_⟩
      intro y hy
      refine Subgroup.mem_map.mpr ⟨y, hT hy, ?_⟩
      have hgy := Subgroup.mem_centralizer_iff.mp hg y hy
      change g * y * g⁻¹ = y
      rw [← hgy, mul_inv_cancel_right]
    have aux (F : Set (Subgroup G)) (hF : F.Finite) :
        ∃ q, (¬ ∀ g ∈ C, ev q g = 0) ∧ ∀ g ∈ C, orb g ∈ F → ev q g = 0 := by
      induction F, hF using Set.Finite.induction_on with
      | empty =>
        refine ⟨1, fun h => ?_, fun g _ hg => False.elim hg⟩
        have he := h 1 C.one_mem
        simp [ev] at he
      | @insert J F _ _ ih =>
        obtain ⟨q, hq, hqF⟩ := ih
        by_cases ha : ∃ a ∈ C, orb a = J
        · obtain ⟨a, ha, rfl⟩ := ha
          obtain ⟨r, hr⟩ := cartan_left_poly a⁻¹ p
          have hr' (g : G) : ev r g = ev p (a⁻¹ * g) := hr g
          refine ⟨q * r, ?_, ?_⟩
          · intro h
            have hh : ∀ g ∈ C, ev q g * ev r g = 0 := by
              intro g hg
              simpa only [ev, map_mul] using h g hg
            have hzero := (hC q r hh).resolve_left hq
            have hax := hzero (a * x) (C.mul_mem ha hx)
            rw [hr', inv_mul_cancel_left] at hax
            exact hp hax
          · intro g hg he
            rcases Set.mem_insert_iff.mp he with he | he
            · have hm := hnorm H hH _ (cartan_orbit_eq H a g he)
              have hz := (hr' g).trans (hpH _ hm)
              simpa only [ev, map_mul] using
                (show ev q g * ev r g = 0 by rw [hz, mul_zero])
            · simpa only [ev, map_mul] using
                (show ev q g * ev r g = 0 by rw [hqF g hg he, zero_mul])
        · refine ⟨q, hq, fun g hg he => hqF g hg ?_⟩
          exact (Set.mem_insert_iff.mp he).resolve_left (fun he => ha ⟨g, hg, he⟩)
    obtain ⟨q, hn, hz⟩ := aux _ hfin
    exact hn (fun g hg => hz g hg (ho g hg))
  obtain ⟨H, hH, J, hJ, he⟩ := hinter
  refine le_antisymm ?_ ?_
  · have h1 : T ≤ H := he ▸ inf_le_left
    have h2 : T ≤ J := he ▸ inf_le_right
    exact (le_inf (sub H hH h1) (sub J hJ h2)).trans he.le
  · intro g hg
    obtain ⟨a, rfl⟩ := hg
    apply Subgroup.mem_centralizer_iff.mpr
    intro y hy
    obtain ⟨b, rfl⟩ := hy
    rw [← map_mul, ← map_mul, mul_comm b a]

private theorem cartan_finish {k I R : Type} [Field k] [Fintype I] [DecidableEq I]
    [Fintype R] {G : Subgroup (Matrix.GeneralLinearGroup I k)}
    (w : I → R → ℤ) (t : (R → kˣ) →* G)
    (ht : ∀ a, (t a).val.val = Matrix.diagonal (fun i => (∏ r, a r ^ w i r).val))
    (hCT : Subgroup.centralizer (t.range : Set G) = t.range)
    (x g u : G) (a : R → kˣ) (hx : x = g * (t a * u) * g⁻¹)
    (hc : Commute (t a) u) (hu : IsNilpotent (u.val.val - 1))
    (hreg : ∀ i j, w i ≠ w j → (t a).val.val i i ≠ (t a).val.val j j) :
    x = g * t a * g⁻¹ ∧
      Subgroup.centralizer ({x} : Set G) = t.range.map (MulAut.conj g).toMonoidHom := by
  let d (b : R → kˣ) (i : I) : k := (∏ r, b r ^ w i r).val
  have hd (b : R → kˣ) : (t b).val.val = Matrix.diagonal (d b) := ht b
  have cent (y : G) : t a * y = y * t a ↔ y ∈ t.range := by
    constructor
    · intro hy
      have hm := congrArg (fun z : G => z.val.val) hy
      change (t a).val.val * y.val.val = y.val.val * (t a).val.val at hm
      rw [hd] at hm
      rw [← hCT]
      apply Subgroup.mem_centralizer_iff.mpr
      rintro _ ⟨b, rfl⟩
      apply Subtype.ext
      apply Units.ext
      change (t b).val.val * y.val.val = y.val.val * (t b).val.val
      rw [hd]
      apply Matrix.ext
      intro i j
      rw [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm (y.val.val i j)]
      by_cases hw : w i = w j
      · have he : d b i = d b j := by simp only [d, hw]
        rw [he]
      · have hne := hreg i j hw
        rw [hd, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq] at hne
        have hij := congrArg (fun z : Matrix I I k => z i j) hm
        change (Matrix.diagonal (d a) * y.val.val) i j =
          (y.val.val * Matrix.diagonal (d a)) i j at hij
        rw [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm (y.val.val i j)] at hij
        have hz : y.val.val i j = 0 := by
          by_contra h
          exact hne (mul_right_cancel₀ h hij)
        rw [hz, mul_zero, mul_zero]
    · intro hy
      have he : y ∈ Subgroup.centralizer (t.range : Set G) := hCT.symm ▸ hy
      exact Subgroup.mem_centralizer_iff.mp he (t a) ⟨a, rfl⟩
  have hu1 : u = 1 := by
    obtain ⟨b, hb⟩ := (cent u).mp hc.eq
    obtain ⟨m, hm⟩ := hu
    have hdiag : u.val.val = Matrix.diagonal (d b) := by rw [← hb, hd]
    have hone : (1 : Matrix I I k) = Matrix.diagonal (fun _ => 1) :=
      Matrix.diagonal_one.symm
    rw [hdiag, hone, Matrix.diagonal_sub, Matrix.diagonal_pow] at hm
    apply Subtype.ext
    apply Units.ext
    change u.val.val = (1 : Matrix I I k)
    rw [hdiag, hone]
    apply congrArg Matrix.diagonal
    funext i
    have hi := congrArg (fun z : Matrix I I k => z i i) hm
    simp only [Matrix.diagonal_apply_eq, Matrix.zero_apply, Pi.pow_apply] at hi
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hi)
  rw [hu1, mul_one] at hx
  refine ⟨hx, ?_⟩
  let e := MulAut.conj g
  have hx' : x = e (t a) := hx
  rw [hx']
  ext y
  constructor
  · intro hy
    have h := Subgroup.mem_centralizer_iff.mp hy (e (t a)) (Set.mem_singleton _)
    refine ⟨e.symm y, (cent _).mp ?_, e.apply_symm_apply y⟩
    apply e.injective
    rw [map_mul, map_mul, e.apply_symm_apply]
    exact h
  · rintro ⟨z, hz, rfl⟩
    apply Subgroup.mem_centralizer_iff.mpr
    intro b hb
    rw [Set.mem_singleton_iff] at hb
    subst b
    change e (t a) * e z = e z * e (t a)
    rw [← map_mul, ← map_mul, (cent z).mpr hz]

namespace RegularOpen
open Matrix
open scoped Kronecker

variable {I k : Type} [Fintype I] [DecidableEq I] [Field k]

private def gap {K : Type} [CommRing K] (m : Matrix I I K) :=
  m ⊗ₖ (1 : Matrix I I K) - (1 : Matrix I I K) ⊗ₖ m

private lemma commute_gap {a b : Matrix I I k} (h : Commute a b) :
    Commute (gap a) (gap b) := by
  apply Commute.sub_left
  · apply Commute.sub_right
    · simp only [Commute,SemiconjBy,← mul_kronecker_mul,h.eq]
    · simp only [Commute,SemiconjBy,← mul_kronecker_mul,one_mul,mul_one]
  · apply Commute.sub_right
    · simp only [Commute,SemiconjBy,← mul_kronecker_mul,one_mul,mul_one]
    · simp only [Commute,SemiconjBy,← mul_kronecker_mul,h.eq]

private lemma nil_gap {a : Matrix I I k} (h : IsNilpotent a) :
    IsNilpotent (gap a) := by
  obtain ⟨n,hn⟩ := h
  have l (j : ℕ) : (a ⊗ₖ (1 : Matrix I I k)) ^ j = (a ^ j) ⊗ₖ (1 : Matrix I I k) := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ,ih,← mul_kronecker_mul,one_mul,pow_succ]
  have r (j : ℕ) : ((1 : Matrix I I k) ⊗ₖ a) ^ j = (1 : Matrix I I k) ⊗ₖ (a ^ j) := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ,ih,← mul_kronecker_mul,one_mul,pow_succ]
  apply Commute.isNilpotent_sub
  · simp only [Commute,SemiconjBy,← mul_kronecker_mul,one_mul,mul_one]
  · exact ⟨n,by rw [l,hn,zero_kronecker]⟩
  · exact ⟨n,by rw [r,hn,kronecker_zero]⟩

private lemma nil_card {a : Matrix I I k} (h : IsNilpotent a) :
    a ^ Fintype.card I = 0 := by
  have he := Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent h
  have hx := sub_eq_zero.mp (isNilpotent_iff_eq_zero.mp he)
  have hy := Matrix.aeval_self_charpoly a
  rw [hx,map_pow,Polynomial.aeval_X] at hy
  exact hy

private theorem rankBound (g gi a u : Matrix I I k)
    (hr : g * gi = 1) (hl : gi * g = 1)
    (h : Commute a u) (hu : IsNilpotent (u-1)) :
    ((gap (g * (a * u) * gi)) ^ Fintype.card (I × I)).rank ≤ (gap a).rank := by
  let n := Fintype.card (I × I)
  have comm : Commute (a * u) (a * u - a) :=
    (Commute.refl _).sub_right ((Commute.refl a).mul_left h.symm)
  have nil : IsNilpotent (a*u-a) := by
    have p : a*u-a = a*(u-1) := by rw [mul_sub,mul_one]
    rw [p]
    exact (h.sub_right (Commute.one_right a)).isNilpotent_mul_left hu
  have sub : gap (a*u-a) = gap (a*u) - gap a := by
    ext ⟨i,j⟩ ⟨l,m⟩
    change ((a*u) i l - a i l) * (1 : Matrix I I k) j m - (1 : Matrix I I k) i l * ((a*u) j m - a j m)
        = ((a*u) i l * (1 : Matrix I I k) j m - (1 : Matrix I I k) i l * (a*u) j m) -
          (a i l * (1 : Matrix I I k) j m - (1 : Matrix I I k) i l * a j m)
    ring
  have dvd := (commute_gap comm).sub_dvd_pow_sub_pow n
  rw [nil_card (nil_gap nil),sub_zero,sub,sub_sub_cancel] at dvd
  obtain ⟨c,hc⟩ := dvd
  have conj (m : ℕ) :
      gap (g * (a*u) * gi) ^ m =
        (g ⊗ₖ g) * gap (a*u) ^ m * (gi ⊗ₖ gi) := by
    have eq : gap (g * (a*u) * gi) =
        (g ⊗ₖ g) * gap (a*u) * (gi ⊗ₖ gi) := by
      simp only [gap,mul_sub,sub_mul,← mul_kronecker_mul,mul_one,hr]
    induction m with
    | zero => rw [pow_zero,pow_zero,mul_one,← mul_kronecker_mul,hr,one_kronecker_one]
    | succ m ih =>
      rw [pow_succ,ih,eq,pow_succ,Matrix.mul_assoc _ (gi ⊗ₖ gi),
        ← Matrix.mul_assoc (gi ⊗ₖ gi),← Matrix.mul_assoc (gi ⊗ₖ gi),
        ← mul_kronecker_mul gi g gi g,hl,one_kronecker_one,one_mul]
      simp only [Matrix.mul_assoc]
  rw [conj,hc]
  exact (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans (rank_mul_le_left _ _))


omit [Fintype I] in
private theorem diag_gap (d : I → k) :
    gap (Matrix.diagonal d) =
      Matrix.diagonal (fun z : I × I => d z.1 - d z.2) := by
  ext ⟨i,j⟩ ⟨l,m⟩
  change ((Matrix.diagonal d) i l * (1 : Matrix I I k) j m -
    (1 : Matrix I I k) i l * (Matrix.diagonal d) j m) = _
  by_cases h : i = l <;> by_cases h' : j = m <;>
    simp [Matrix.one_apply,h,h']

private theorem cert {D : Type} [Fintype D] [DecidableEq D]
    (f : D → I × I) (k : Type) [Field k] :
    ∃ p : MvPolynomial (I × I) k, ∀ A : Matrix I I k,
      MvPolynomial.eval (fun z => A z.1 z.2) p =
        (((gap A) ^ Fintype.card (I × I)).submatrix f f).det := by
  let X : Matrix I I (MvPolynomial (I × I) k) := Matrix.of (fun i j => MvPolynomial.X (i,j))
  refine ⟨((gap X ^ Fintype.card (I × I)).submatrix f f).det, fun A => ?_⟩
  let e := MvPolynomial.eval (fun z : I × I => A z.1 z.2)
  have em : (gap X).map e = gap A := by
    ext ⟨i,j⟩ ⟨l,m⟩
    change e (X i l * (1 : Matrix I I _) j m - (1 : Matrix I I _) i l * X j m) =
      A i l * (1 : Matrix I I k) j m - (1 : Matrix I I k) i l * A j m
    by_cases h : i = l <;> by_cases h' : j = m <;> simp [Matrix.one_apply, X, e,h,h']
  rw [RingHom.map_det]
  apply congrArg Matrix.det
  change (((gap X) ^ Fintype.card (I × I)).map e).submatrix f f = _
  rw [Matrix.map_pow,em]

private theorem separate {R : Type} (w : I → R → ℤ) (d : I → k)
    (hd : ∀ i j, w i = w j → d i = d j)
    [DecidableEq (R → ℤ)]
    (le : Fintype.card {z : I × I // w z.1 ≠ w z.2} ≤
      (gap (Matrix.diagonal d)).rank) :
    ∀ i j, w i ≠ w j → d i ≠ d j := by
  classical
  rw [diag_gap,Matrix.rank_diagonal] at le
  intro i j hij he
  let f : {z : I × I // d z.1 - d z.2 ≠ 0} → {z : I × I // w z.1 ≠ w z.2} :=
    fun z => ⟨z.val, fun h => z.property (sub_eq_zero.mpr (hd _ _ h))⟩
  have inj : Function.Injective f := fun _ _ h => Subtype.ext (congrArg (fun z : {z : I × I // w z.1 ≠ w z.2} => z.val) h)
  refine (Nat.not_lt_of_ge le) (Fintype.card_lt_of_injective_not_surjective f inj ?_)
  intro sur
  obtain ⟨⟨⟨l,m⟩,hl⟩,hh⟩ := sur ⟨(i,j),hij⟩
  have hh' : (l,m) = (i,j) := congrArg Subtype.val hh
  cases hh'
  exact hl (sub_eq_zero.mpr he)


end RegularOpen

theorem Conjectures.Liuxiv.CartanRegularLocus : (∀ (k I R : Type) [Field k] [IsAlgClosed k] [Fintype I] [DecidableEq I]
    [Fintype R] [DecidableEq R] (G : Subgroup (Matrix.GeneralLinearGroup I k))
    (w : I → R → ℤ) (t : (R → kˣ) →* G),
    Function.Injective t →
    (∀ a, (t a).val.val = Matrix.diagonal (fun i => (∏ r, a r ^ w i r).val)) →
    let T := t.range
    let C := Subgroup.centralizer (T : Set G)
    let ev := fun (p : MvPolynomial (I × I) k) (g : G) =>
      MvPolynomial.eval (fun ij => g.val.val ij.1 ij.2) p
    let irr := fun (H : Subgroup G) =>
      ∀ p q, (∀ g ∈ H, ev p g * ev q g = 0) →
        (∀ g ∈ H, ev p g = 0) ∨ (∀ g ∈ H, ev q g = 0)
    irr ⊤ → irr C →
    ∀ (B : Set (Subgroup G)),
      {H ∈ B | T ≤ H}.Finite →
      (∀ H ∈ B, ∀ g : G, H.map (MulAut.conj g).toMonoidHom ∈ B) →
      (∀ H ∈ B, ∀ g : G, H.map (MulAut.conj g).toMonoidHom = H → g ∈ H) →
      (∀ H ∈ B, ∀ x ∉ H, ∃ p, ev p x ≠ 0 ∧ ∀ y ∈ H, ev p y = 0) →
      (∃ H ∈ B, ∃ J ∈ B, H ⊓ J = T) →
      (∀ x : G, ∃ (g u : G) (a : R → kˣ), x = g * (t a * u) * g⁻¹ ∧
        Commute (t a) u ∧ IsNilpotent (u.val.val - 1)) →
      C = T ∧ (∀ H : Subgroup G, T ≤ H → (∀ x ∈ H, ∀ y ∈ H, Commute x y) → H = T) ∧
      ∃ p, (∀ q, (∃ x, ev q x ≠ 0) → ∃ x, ev q x ≠ 0 ∧ ev p x ≠ 0) ∧
        ∀ x, ev p x ≠ 0 → ∃ (g : G) (a : R → kˣ), x = g * t a * g⁻¹ ∧
          (∀ i j, w i ≠ w j → (t a).val.val i i ≠ (t a).val.val j j) ∧
          Subgroup.centralizer ({x} : Set G) = T.map (MulAut.conj g).toMonoidHom) := by
  classical
  intro k I R _ _ _ _ _ _ G w t _ ht T C ev irr htop hC B hfin hmap hnorm hclosed hinter hdecomp
  have hCT : C = T := cartan_central k I R G t hC B hfin hmap hnorm hclosed hinter
  refine ⟨hCT,?_,?_⟩
  · intro H hm hs
    refine le_antisymm ?_ hm
    intro x hx
    rw [← hCT]
    exact Subgroup.mem_centralizer_iff.mpr fun y hy => (hs y (hm hy) x hx).eq
  let D := {z : I × I // w z.1 ≠ w z.2}
  let f : D → I × I := Subtype.val
  have fi : Function.Injective f := Subtype.val_injective
  obtain ⟨p,hp⟩ := RegularOpen.cert f k
  let d (a : R → kˣ) (i : I) : k := (∏ r, a r ^ w i r).val
  have hne : ∃ x, ev p x ≠ 0 := by
    obtain ⟨a,ha⟩ := cartan_generic k w
    refine ⟨t a,?_⟩
    have he : ev p (t a) = (((RegularOpen.gap (Matrix.diagonal (d a))) ^
        Fintype.card (I × I)).submatrix f f).det := by
      change MvPolynomial.eval (fun ij => (t a).val.val ij.1 ij.2) p = _
      rw [hp (t a).val.val,ht]
    rw [he,RegularOpen.diag_gap,Matrix.diagonal_pow,Matrix.submatrix_diagonal _ _ fi,
      Matrix.det_diagonal]
    apply Finset.prod_ne_zero_iff.mpr
    intro z _
    exact pow_ne_zero _ (sub_ne_zero.mpr (fun h => ha z.val.1 z.val.2 z.property (Units.ext h)))
  refine ⟨p,?_,?_⟩
  · rintro q ⟨x,hx⟩
    by_contra no
    have he : ∀ y ∈ (⊤ : Subgroup G), ev q y * ev p y = 0 := by
      intro y _
      by_cases a : ev q y = 0
      · rw [a,zero_mul]
      · rw [show ev p y = 0 from Classical.byContradiction fun b => no ⟨y,a,b⟩, mul_zero]
    obtain ⟨y,hy⟩ := hne
    exact hy (((htop q p he).resolve_left (fun h => hx (h x (Subgroup.mem_top _)))) y (Subgroup.mem_top _))
  intro x hx
  obtain ⟨g,u,a,he,hc,hu⟩ := hdecomp x
  have lo : Fintype.card D ≤
      ((RegularOpen.gap x.val.val) ^ Fintype.card (I × I)).rank := by
    let A := RegularOpen.gap x.val.val ^ Fintype.card (I × I)
    have hd : (A.submatrix f f).det ≠ 0 := fun h => hx ((hp x.val.val).trans h)
    have hunit := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd)
    exact (Matrix.rank_of_isUnit _ hunit).symm.le.trans (Matrix.rank_submatrix_le A f f)
  have hi : ((RegularOpen.gap x.val.val) ^ Fintype.card (I × I)).rank ≤
        (RegularOpen.gap (Matrix.diagonal (d a))).rank := by
    rw [he,show Matrix.diagonal (d a) = (t a).val.val from (ht a).symm]
    exact RegularOpen.rankBound g.val.val (g⁻¹).val.val (t a).val.val u.val.val
      (Units.val_inv g.val) (Units.inv_val g.val)
      (congrArg (fun y : G => y.val.val) hc.eq) hu
  have reg : ∀ i j, w i ≠ w j → (t a).val.val i i ≠ (t a).val.val j j := by
    intro i j hij
    rw [ht,Matrix.diagonal_apply_eq,Matrix.diagonal_apply_eq]
    exact RegularOpen.separate w (d a) (fun l m h => by simp only [d,h]) (lo.trans hi) i j hij
  obtain ⟨h1,h2⟩ := cartan_finish w t ht hCT x g u a he hc hu reg
  exact ⟨g,a,h1,reg,h2⟩
