import Conjectures.TriangleLogSaving.Ek01.Part
import Conjectures.TriangleLogSaving.Ek01.SeedWeight
import Conjectures.TriangleLogSaving.Ek01.CubeEdge

open Finset Filter Real
noncomputable section
namespace EK01


variable {Y Z d P z u v n a b c : ℕ} {D S : Finset ℕ}

namespace Part
variable (A : Part Y D a b u)

/-- The coefficient obtained by multiplying the small factors, with the common factor 35. -/
def label (m : ℕ) : ℕ := 35*m*A.seed

theorem label_mul (m : ℕ) : A.label m * A.p = 35*m*u := by
  rw [label, mul_assoc, A.seed_mul]

theorem residue (hu : Nat.ModEq Q u 1) : A.h.Coprime Q := by
  rw [← A.value,mul_comm] at hu
  exact Nat.coprime_of_mul_modEq_one _ hu

theorem label_good (s : Scale Y Z d P) (w : Thin Y d D) (hd : 140*Z*Y^2000 ≤ n)
    (hn : n ≤ 250*Z*Y^2000) (hu : Nat.ModEq Q u 1) {m : ℕ}
    (hm : Nat.ModEq Q m 15) (hl : 0 < m) (h : 35*m ≤ Y) : wt n (A.label m) = -1 :=
  seed_good s w A.ht A.pkt hd hn (by omega : 1 < 35*m) h rfl (hm.mul_left 35) (A.residue hu)

theorem label_blank (s : Scale Y Z d P) (w : Thin Y d D) (hd : 140*Z*Y^2000 ≤ n)
    (hn : n ≤ 250*Z*Y^2000) (hu : Nat.ModEq Q u 1) {m : ℕ}
    (hm : Nat.ModEq Q m 5) (hl : 0 < m) (h : 35*m ≤ Y) : wt n (A.label m) = 0 :=
  seed_blank s w A.ht A.pkt hd hn (by omega : 1 < 35*m) h rfl (hm.mul_left 35) (A.residue hu)

theorem label_zero (B : Part Y {1} a b u) (s : Scale Y Z d P) (hd : 140*Z*Y^2000 ≤ n)
    (hn : n ≤ 250*Z*Y^2000) {m : ℕ} (hl : 0 < m) (h : 35*m ≤ Y) :
    wt n (B.label m) = 0 := by
  have hp := B.pkt
  have he : B.t = 1 := mem_singleton.mp B.ht
  rw [he] at hp
  exact seed_zero s hp hd hn (by omega : 1 < 35*m) h (by rw [label,seed,he])

theorem visible (B : Part Y S c 1376 v) (s : Scale Y Z d P) (hn : n ≤ 250*Z*Y^2000) :
    n^11 < B.p^16 := by
  have h := Nat.pow_le_pow_left (Cube.edge_top s hn) 11
  rw [← pow_mul] at h
  exact Cube.large_power s h B.lower.le (by decide)

theorem edge (A : Part Y D a 1456 u) (B : Part Y S c 1376 v)
    (s : Scale Y Z d P) (hn : n ≤ 250*Z*Y^2000) (i j : ℕ)
    (h : 35*i*u + 35*j*v = n) (hl : Y^2000 ≤ 35*i*u) (hr : Y^2000 ≤ 35*j*v) :
    ((A.label i,B.label j),(A.p,B.p)) ∈ edges n := by
  refine edge_pass s _ _ _ _ _ ?_ ?_ ?_ hn A.prime B.prime A.lower
    (powUp A.upper s.hy (by decide)) B.lower (powUp B.upper s.hy (by decide))
  · rwa [A.label_mul,B.label_mul]
  · rwa [A.label_mul]
  · rwa [B.label_mul]

end Part

theorem Frame.factors {X : ℕ} (f : Frame X Z z u v) (s : Scale Y Z d P) :
    z ≤ Y ∧ 35*(z+2) ≤ Y ∧ 35*(3*(z+2)) ≤ Y ∧ 35*(z*(z+2)) ≤ Y := by
  have hb := s.scaleZ
  have hl := f.zmin
  have hu := f.zhi
  refine ⟨by omega,by omega,by omega,?_⟩
  have hu' : z+2 ≤ 3*Z := by omega
  calc
    _ ≤ 35*(2*Z*(3*Z)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hu hu')
    _ = 210*Z^2 := by ring
    _ ≤ 10000*Z^3 := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right s.zpos (by decide))
    _ ≤ Y := s.big

private theorem root_lt {m k : ℕ} (h : Y^m < k) (hm : m ≠ 0) : Y < k :=
  (Nat.le_self_pow hm Y).trans_lt h

theorem distinct_primes (s : Scale Y Z d P) (f : Frame (Y^2000) Z z u v)
    (A : Part Y D 400 1456 u) (B : Part Y D 480 1376 v)
    (C : Part Y {1} 520 1456 (third z u v)) (E : Part Y {1} 600 1376 (fourth z u v)) :
    A.p ≠ C.p ∧ B.p ≠ E.p := by
  have hba : B.p < A.p := (powUp B.upper s.hy (by decide : 1376+4 ≤ 1456)).trans_lt A.lower
  have ha : Y < A.p := root_lt A.pkt.plo (by decide)
  have hb : 2 < B.p := s.hy.trans_lt (root_lt B.pkt.plo (by decide))
  constructor
  · intro he
    have hc := C.divides
    rw [← he,third] at hc
    have hd := (Nat.dvd_add_right (dvd_mul_of_dvd_right A.divides 3)).mp hc
    rcases A.prime.dvd_mul.mp hd with hz | hv
    · have h1 : 0 < z-1 := by have := f.zlo; have := f.zmin; omega
      exact ha.not_ge ((Nat.le_of_dvd h1 hz).trans ((Nat.sub_le z 1).trans (f.factors s).1))
    exact B.other s.hy A.prime A.pkt.plo hba.ne' hv
  · intro he
    have he' := E.divides
    rw [← he,fourth] at he'
    have hd := (Nat.dvd_add_left (dvd_mul_of_dvd_right B.divides z)).mp he'
    rcases B.prime.dvd_mul.mp hd with h2 | hu
    · exact hb.not_ge (Nat.le_of_dvd Nat.zero_lt_two h2)
    exact A.other s.hy B.prime B.pkt.plo hba.ne hu

end EK01
