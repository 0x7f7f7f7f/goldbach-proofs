import Conjectures.TwinPrimes.OddtwinCuspFiniteHermite.Core

/- Uses quietsmile's DSWBlock weighted shapes and edge calculus and
wuyichao71's CGU principal congruence condition over rational functions. -/
noncomputable section
open Polynomial DSWBlock DSWBlock.Plane
namespace Herm

variable {K : Type} [Field K] {u v : ℕ}

private def Below (n : ℕ) (q : RatFunc K) : Prop := q = 0 ∨ q.intDegree < (n : ℤ)

private theorem below_add {r s : RatFunc K} (hr : Below u r) (hs : Below u s) :
    Below u (r+s) := by
  rcases hr with h|h
  · simpa [h] using hs
  rcases hs with g|g
  · simpa [g] using (show Below u r from .inr h)
  by_cases hz : r+s = 0
  · exact .inl hz
  exact .inr ((RatFunc.intDegree_add_le hz).trans_lt (max_lt h g))

private theorem below_mul {p : K[X]} {r : RatFunc K} (hp : Slot u 0 p) (hr : Below v r) :
    Below (u+v) (algebraMap K[X] (RatFunc K) p * r) := by
  by_cases h : p = 0
  · exact .inl (by simp [h])
  by_cases g : r = 0
  · exact .inl (by simp [g])
  have hd := hp.resolve_left h
  have he := hr.resolve_left g
  right
  rw [RatFunc.intDegree_mul (CGU.ed_rat_ne p h) g, RatFunc.intDegree_polynomial]
  omega

private theorem below_diff {p b : K[X]} (hp : Slot u 0 p) :
    Below u (algebraMap K[X] (RatFunc K) b - algebraMap K[X] (RatFunc K) p) ↔
      Slot u 0 b ∧ rim u 0 b = rim u 0 p := by
  rw [← map_sub, Below, RatFunc.intDegree_polynomial]
  constructor
  · intro h
    have h' : b-p = 0 ∨ (b-p).natDegree + 0 < u := by
      by_cases hz : b-p = 0
      · exact .inl hz
      have := h.resolve_left (CGU.ed_rat_ne _ hz)
      exact .inr (by omega)
    have hs : Slot u 0 (b-p) := h'.imp_right Nat.le_of_lt
    refine ⟨by simpa using hs.add hp, sub_eq_zero.mp ?_⟩
    rw [← rim_sub]
    exact h'.elim (fun he => by simp [he]) rim_lt
  · rintro ⟨hb,he⟩
    have hl := (hb.sub hp).low (by rw [rim_sub,he,sub_self])
    exact hl.imp (fun hz => by rw [hz,map_zero]) (fun hd => by omega)

private theorem below_inv {d : K[X]} {r : RatFunc K} (hd : d ≠ 0) (hn : d.natDegree = u)
    (hr : Below u r) : CGU.qsm ((algebraMap K[X] (RatFunc K) d)⁻¹ * r) := by
  by_cases hz : r = 0
  · exact .inl (by simp [hz])
  have := hr.resolve_left hz
  right
  rw [RatFunc.intDegree_mul (inv_ne_zero (CGU.ed_rat_ne _ hd)) hz,
    RatFunc.intDegree_inv, RatFunc.intDegree_polynomial, hn]
  omega

private theorem row_criterion {A N : Arr K[X]} (ha : Tight u v 0 0 A) :
    CGU.qK ((rat A)⁻¹ * rat N) ↔
    Shape u v 0 0 N ∧ edge u v 0 0 N = edge u v 0 0 A := by
  obtain ⟨hd, hn⟩ := ha.deg
  have hu : IsUnit (rat A).det := by
    rw [rat_det]
    exact isUnit_iff_ne_zero.mpr (CGU.ed_rat_ne _ hd)
  let P := rat N - rat A
  let R := (rat A)⁻¹ * rat N - 1
  have hr : R = (rat A)⁻¹ * P := by
    unfold P R
    rw [mul_sub, Matrix.nonsing_inv_mul _ hu]
  have hp : P = rat A * R := by
    rw [hr, ← mul_assoc, Matrix.mul_nonsing_inv _ hu, one_mul]
  have criterion :
      ((∀ j, Below u (P 0 j)) ∧ (∀ j, Below v (P 1 j))) ↔
        Shape u v 0 0 N ∧ edge u v 0 0 N = edge u v 0 0 A := by
    constructor
    · rintro ⟨h,g⟩
      obtain ⟨sa,ea⟩ := (below_diff (b := N.a) ha.a).mp (h 0)
      obtain ⟨sb,eb⟩ := (below_diff (b := N.b) ha.b).mp (h 1)
      obtain ⟨sc,ec⟩ := (below_diff (b := N.c) ha.c).mp (g 0)
      obtain ⟨sd,ed⟩ := (below_diff (b := N.d) ha.d).mp (g 1)
      exact ⟨⟨sa,sb,sc,sd⟩, Arr.ext ea eb ec ed⟩
    · rintro ⟨s,e⟩
      obtain ⟨ea,eb,ec,ed⟩ := Arr.ext_iff.mp e
      constructor
      · intro j
        fin_cases j
        · exact (below_diff (b := N.a) ha.a).mpr ⟨s.a,ea⟩
        · exact (below_diff (b := N.b) ha.b).mpr ⟨s.b,eb⟩
      · intro j
        fin_cases j
        · exact (below_diff (b := N.c) ha.c).mpr ⟨s.c,ec⟩
        · exact (below_diff (b := N.d) ha.d).mpr ⟨s.d,ed⟩
  rw [← criterion]
  change (∀ i j, CGU.qsm (R i j)) ↔ _
  constructor
  · intro h
    have h' : ∀ i j, Below 0 (R i j) := fun i j => by
      simpa [Below, CGU.qsm] using h i j
    constructor
    · intro j
      rw [hp, Matrix.mul_apply, Fin.sum_univ_two]
      exact below_add (below_mul ha.a (h' 0 j)) (below_mul ha.b (h' 1 j))
    · intro j
      rw [hp, Matrix.mul_apply, Fin.sum_univ_two]
      exact below_add (below_mul ha.c (h' 0 j)) (below_mul ha.d (h' 1 j))
  · rintro ⟨h,g⟩ i j
    rw [hr, Matrix.inv_def, Ring.inverse_eq_inv', rat_det, Matrix.smul_mul,
      Matrix.smul_apply, smul_eq_mul]
    apply below_inv hd (show A.det.natDegree = u+v by simpa using hn)
    rw [Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i
    · have hc := below_mul ha.d (h j)
      rw [Nat.add_comm v u] at hc
      have hb := below_mul ha.b.neg (g j)
      rw [map_neg] at hb
      exact below_add hc hb
    · have hc := below_mul ha.c.neg (h j)
      rw [Nat.add_comm v u,map_neg] at hc
      exact below_add hc (below_mul ha.a (g j))

theorem geo {K : Type} [Field K] {u v x y : ℕ} {A B M : Arr K[X]}
    (ha : Tight u v 0 0 A) (hb : Tight x y 0 0 B) :
    Meets (rat A) (rat B) (mat M) ↔
    Shape u v x y M ∧ edge u v x y M * edge x y 0 0 B = edge u v 0 0 A := by
  change CGU.qK ((rat A)⁻¹ * rat M * rat B) ↔ _
  rw [mul_assoc, ← rat_mul, row_criterion ha]
  constructor
  · rintro ⟨s,e⟩
    have h := s.reflect hb
    exact ⟨h, (edge_mul h hb.toShape).symm.trans e⟩
  · rintro ⟨s,e⟩
    exact ⟨s.mul hb.toShape, (edge_mul s hb.toShape).trans e⟩

end Herm
end
