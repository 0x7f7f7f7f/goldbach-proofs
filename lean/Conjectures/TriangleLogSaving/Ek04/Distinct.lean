import Conjectures.TriangleLogSaving.Ek04.Label

namespace EK04

variable {U R Y Z d P z u v : ℕ}

theorem Frame.factors {X : ℕ} (f : Frame X Z z u v) (a : Params U R Y Z d P) :
    z ≤ R ∧ z+2 ≤ R ∧ 3*(z+2) ≤ R ∧ z*(z+2) ≤ R := by
  have hb := a.zR
  have hl := f.zmin
  have hu := f.zhi
  refine ⟨by omega,by omega,by omega,?_⟩
  have hu' : z+2 ≤ 3*Z := by omega
  calc
    _ ≤ 2*Z*(3*Z) := Nat.mul_le_mul hu hu'
    _ = 6*Z^2 := by ring
    _ ≤ 10000*Z^3 := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right a.sc.zpos (by decide))
    _ ≤ R := a.rmin

private theorem root_lt {m k : ℕ} (h : Y^m < k) (hm : m ≠ 0) : Y < k :=
  (Nat.le_self_pow hm Y).trans_lt h

theorem distinct_primes (a : Params U R Y Z d P) (f : Frame (Y^2000) Z z u v)
    (A : Part R Y d (-1) 1456 u) (B : Part R Y d (-1) 1376 v)
    (C : Part R Y d 1 1456 (third z u v)) (E : Part R Y d 1 1376 (fourth z u v)) :
    A.p ≠ C.p ∧ B.p ≠ E.p := by
  have hba : B.p < A.p := (powUp B.upper a.sc.hy (by decide : 1376+4 ≤ 1456)).trans_lt A.lower
  have ha : Y < A.p := root_lt A.lower (by decide)
  have hb : 2 < B.p := a.sc.hy.trans_lt (root_lt B.lower (by decide))
  constructor
  · intro he
    have hc := C.divides
    rw [← he,third] at hc
    have hd := (Nat.dvd_add_right (dvd_mul_of_dvd_right A.divides 3)).mp hc
    rcases A.prime.dvd_mul.mp hd with hz | hv
    · have h1 : 0 < z-1 := by have := f.zlo; have := f.zmin; omega
      have h2 : z ≤ Y := (f.factors a).1.trans
        ((Nat.le_self_pow (by decide : 20 ≠ 0) R).trans a.rmax)
      exact ha.not_ge ((Nat.le_of_dvd h1 hz).trans ((Nat.sub_le z 1).trans h2))
    exact B.other a A.prime (powBelow A.lower a.sc.hy (by decide)) hba.ne' hv
  · intro he
    have he' := E.divides
    rw [← he,fourth] at he'
    have hd := (Nat.dvd_add_left (dvd_mul_of_dvd_right B.divides z)).mp he'
    rcases B.prime.dvd_mul.mp hd with h2 | hu
    · exact hb.not_ge (Nat.le_of_dvd Nat.zero_lt_two h2)
    exact A.other a B.prime B.lower hba.ne hu

end EK04
