import Conjectures.LanglandsBridges.E7RegularLegIntegralLattices.DriftRows
import Conjectures.LanglandsBridges.E7RegularLegIntegralLattices.Valuation

noncomputable section
namespace ERL.Saturation

variable {K k : Type} [Field K] [Field k]

def shifts : Fin 3 → J → ℤ :=
  ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![-2, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, 0, -1, -1, 0, -1, 0, -1, 0, -1, 0, 0, 0, 0, 0, 0],
    ![-2, -2, -2, -2, -2, -2, -1, -2, -1, -2, -2, -1, -2, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, 0]]

theorem shifts_eq (r : Fin 3) (i : J) : shifts r i = -ip (eps r.val) (key i) := by
  revert r i
  decide +kernel

def bounded (r : Fin 3) (q : ℤ) (v : J → F k) : Prop :=
  ∀ i, Level (q + shifts r i) (v i)

def lift0 (c : K) (v : J → K) : J → K :=
  ![0,
    v 0,
    v 1,
    v 2,
    0,
    -(v 3),
    -(v 4) + v 5,
    -(v 5),
    -(v 6),
    v 6 + -(v 7),
    v 8 + -(v 9),
    -(v 8),
    -(v 10),
    0,
    -(v 11),
    -(v 12),
    -(v 14),
    -(v 15),
    -(v 15) + v 16,
    v 17,
    v 17 + v 18,
    -(v 19) + -(v 20),
    -(v 20),
    v 21,
    -(c * v 1) + -(v 23),
    -(c * v 2) + v 24,
    v 25]

set_option maxHeartbeats 2500000 in
theorem image0 {c : K} (_hc : c ≠ 0) (n : J → K) :
    mat c (lift0 c (mat c n)) = mat c n := by
  funext i
  fin_cases i <;> simp [mat, lift0] <;> field_simp <;> ring

set_option maxHeartbeats 3500000 in
theorem bound0 {c : F k} (hc : Exact 1 c) (q : ℤ) (v : J → F k)
    (hv : bounded 0 q v) : bounded 0 q (lift0 c v) := by
  intro i
  fin_cases i
  · exact level_zero _
  · exact (hv 0).mono (by change q + (0 : ℤ) ≤ (q + (0 : ℤ)); omega)
  · exact (hv 1).mono (by change q + (0 : ℤ) ≤ (q + (0 : ℤ)); omega)
  · exact (hv 2).mono (by change q + (0 : ℤ) ≤ (q + (0 : ℤ)); omega)
  · exact level_zero _
  · exact ((hv 3).mono (by change q + (0 : ℤ) ≤ (q + (0 : ℤ)); omega)).neg
  · exact Level.add (((hv 4).mono (by change q + (0 : ℤ) ≤ (q + (0 : ℤ)); omega)).neg) ((hv 5).mono (by change q + (0 : ℤ) ≤ (q + (0 : ℤ)); omega))
  · exact ((hv 5).mono (by change q + (0 : ℤ) ≤ (q + (0 : ℤ)); omega)).neg
  · exact ((hv 6).mono (by change q + (0 : ℤ) ≤ (q + (0 : ℤ)); omega)).neg
  · exact Level.add ((hv 6).mono (by change q + (0 : ℤ) ≤ (q + (0 : ℤ)); omega)) (((hv 7).mono (by change q + (0 : ℤ) ≤ (q + (0 : ℤ)); omega)).neg)
  · exact Level.add ((hv 8).mono (by change q + (0 : ℤ) ≤ (q + (0 : ℤ)); omega)) (((hv 9).mono (by change q + (0 : ℤ) ≤ (q + (0 : ℤ)); omega)).neg)
  · exact ((hv 8).mono (by change q + (0 : ℤ) ≤ (q + (0 : ℤ)); omega)).neg
  · exact ((hv 10).mono (by change q + (0 : ℤ) ≤ (q + (0 : ℤ)); omega)).neg
  · exact level_zero _
  · exact ((hv 11).mono (by change q + (0 : ℤ) ≤ (q + (0 : ℤ)); omega)).neg
  · exact ((hv 12).mono (by change q + (0 : ℤ) ≤ (q + (0 : ℤ)); omega)).neg
  · exact ((hv 14).mono (by change q + (0 : ℤ) ≤ (q + (0 : ℤ)); omega)).neg
  · exact ((hv 15).mono (by change q + (0 : ℤ) ≤ (q + (0 : ℤ)); omega)).neg
  · exact Level.add (((hv 15).mono (by change q + (0 : ℤ) ≤ (q + (0 : ℤ)); omega)).neg) ((hv 16).mono (by change q + (0 : ℤ) ≤ (q + (0 : ℤ)); omega))
  · exact (hv 17).mono (by change q + (0 : ℤ) ≤ (q + (0 : ℤ)); omega)
  · exact Level.add ((hv 17).mono (by change q + (0 : ℤ) ≤ (q + (0 : ℤ)); omega)) ((hv 18).mono (by change q + (0 : ℤ) ≤ (q + (0 : ℤ)); omega))
  · exact Level.add (((hv 19).mono (by change q + (0 : ℤ) ≤ (q + (0 : ℤ)); omega)).neg) (((hv 20).mono (by change q + (0 : ℤ) ≤ (q + (0 : ℤ)); omega)).neg)
  · exact ((hv 20).mono (by change q + (0 : ℤ) ≤ (q + (0 : ℤ)); omega)).neg
  · exact (hv 21).mono (by change q + (0 : ℤ) ≤ (q + (0 : ℤ)); omega)
  · exact Level.add (((hc.level.mul (hv 1)).mono (by change q + (0 : ℤ) ≤ 1 + (q + (0 : ℤ)); omega)).neg) (((hv 23).mono (by change q + (0 : ℤ) ≤ (q + (0 : ℤ)); omega)).neg)
  · exact Level.add (((hc.level.mul (hv 2)).mono (by change q + (0 : ℤ) ≤ 1 + (q + (0 : ℤ)); omega)).neg) ((hv 24).mono (by change q + (0 : ℤ) ≤ (q + (0 : ℤ)); omega))
  · exact (hv 25).mono (by change q + (0 : ℤ) ≤ (q + (0 : ℤ)); omega)

def lift1 (c : K) (v : J → K) : J → K :=
  ![-(c⁻¹ * v 20),
    c⁻¹ * v 21 + c⁻¹ * v 22,
    v 1,
    v 2,
    0,
    -(v 3),
    -(v 4) + v 5,
    -(v 5),
    -(v 6),
    v 6 + -(v 7),
    v 8 + -(v 9),
    -(v 8),
    0,
    -(v 10),
    v 10 + -(v 11),
    -(v 12),
    -(v 14),
    -(v 15),
    -(v 15) + v 16,
    v 17,
    v 17 + v 18,
    -(v 19),
    0,
    v 21,
    -(c * v 1) + -(v 23),
    -(c * v 2) + v 24,
    v 25]

set_option maxHeartbeats 2500000 in
theorem image1 {c : K} (hc : c ≠ 0) (n : J → K) :
    mat c (lift1 c (mat c n)) = mat c n := by
  funext i
  fin_cases i <;> simp [mat, lift1, hc] <;> field_simp <;> ring

set_option maxHeartbeats 3500000 in
theorem bound1 {c : F k} (hc : Exact 1 c) (q : ℤ) (v : J → F k)
    (hv : bounded 1 q v) : bounded 1 q (lift1 c v) := by
  intro i
  fin_cases i
  · exact ((hc.inv.level.mul (hv 20)).mono (by change q + (-2 : ℤ) ≤ -(1:ℤ) + (q + (-1 : ℤ)); omega)).neg
  · exact Level.add ((hc.inv.level.mul (hv 21)).mono (by change q + (-1 : ℤ) ≤ -(1:ℤ) + (q + (0 : ℤ)); omega)) ((hc.inv.level.mul (hv 22)).mono (by change q + (-1 : ℤ) ≤ -(1:ℤ) + (q + (0 : ℤ)); omega))
  · exact (hv 1).mono (by change q + (-1 : ℤ) ≤ (q + (-1 : ℤ)); omega)
  · exact (hv 2).mono (by change q + (-1 : ℤ) ≤ (q + (-1 : ℤ)); omega)
  · exact level_zero _
  · exact ((hv 3).mono (by change q + (-1 : ℤ) ≤ (q + (-1 : ℤ)); omega)).neg
  · exact Level.add (((hv 4).mono (by change q + (-1 : ℤ) ≤ (q + (-1 : ℤ)); omega)).neg) ((hv 5).mono (by change q + (-1 : ℤ) ≤ (q + (-1 : ℤ)); omega))
  · exact ((hv 5).mono (by change q + (-1 : ℤ) ≤ (q + (-1 : ℤ)); omega)).neg
  · exact ((hv 6).mono (by change q + (-1 : ℤ) ≤ (q + (-1 : ℤ)); omega)).neg
  · exact Level.add ((hv 6).mono (by change q + (-1 : ℤ) ≤ (q + (-1 : ℤ)); omega)) (((hv 7).mono (by change q + (-1 : ℤ) ≤ (q + (-1 : ℤ)); omega)).neg)
  · exact Level.add ((hv 8).mono (by change q + (-1 : ℤ) ≤ (q + (-1 : ℤ)); omega)) (((hv 9).mono (by change q + (-1 : ℤ) ≤ (q + (-1 : ℤ)); omega)).neg)
  · exact ((hv 8).mono (by change q + (-1 : ℤ) ≤ (q + (-1 : ℤ)); omega)).neg
  · exact level_zero _
  · exact ((hv 10).mono (by change q + (-1 : ℤ) ≤ (q + (-1 : ℤ)); omega)).neg
  · exact Level.add ((hv 10).mono (by change q + (-1 : ℤ) ≤ (q + (-1 : ℤ)); omega)) (((hv 11).mono (by change q + (-1 : ℤ) ≤ (q + (-1 : ℤ)); omega)).neg)
  · exact ((hv 12).mono (by change q + (0 : ℤ) ≤ (q + (0 : ℤ)); omega)).neg
  · exact ((hv 14).mono (by change q + (-1 : ℤ) ≤ (q + (-1 : ℤ)); omega)).neg
  · exact ((hv 15).mono (by change q + (0 : ℤ) ≤ (q + (0 : ℤ)); omega)).neg
  · exact Level.add (((hv 15).mono (by change q + (-1 : ℤ) ≤ (q + (0 : ℤ)); omega)).neg) ((hv 16).mono (by change q + (-1 : ℤ) ≤ (q + (-1 : ℤ)); omega))
  · exact (hv 17).mono (by change q + (0 : ℤ) ≤ (q + (0 : ℤ)); omega)
  · exact Level.add ((hv 17).mono (by change q + (-1 : ℤ) ≤ (q + (0 : ℤ)); omega)) ((hv 18).mono (by change q + (-1 : ℤ) ≤ (q + (-1 : ℤ)); omega))
  · exact ((hv 19).mono (by change q + (0 : ℤ) ≤ (q + (0 : ℤ)); omega)).neg
  · exact level_zero _
  · exact (hv 21).mono (by change q + (0 : ℤ) ≤ (q + (0 : ℤ)); omega)
  · exact Level.add (((hc.level.mul (hv 1)).mono (by change q + (0 : ℤ) ≤ 1 + (q + (-1 : ℤ)); omega)).neg) (((hv 23).mono (by change q + (0 : ℤ) ≤ (q + (0 : ℤ)); omega)).neg)
  · exact Level.add (((hc.level.mul (hv 2)).mono (by change q + (0 : ℤ) ≤ 1 + (q + (-1 : ℤ)); omega)).neg) ((hv 24).mono (by change q + (0 : ℤ) ≤ (q + (0 : ℤ)); omega))
  · exact (hv 25).mono (by change q + (0 : ℤ) ≤ (q + (0 : ℤ)); omega)

def lift2 (c : K) (v : J → K) : J → K :=
  ![-(c⁻¹ * v 20),
    v 0,
    v 1,
    v 2,
    -(c⁻¹ * v 25),
    -(v 3) + c⁻¹ * v 25,
    c⁻¹ * v 26,
    -(v 5),
    -(v 6),
    v 6 + -(v 7),
    v 8 + -(v 9),
    -(v 8),
    -(v 10),
    0,
    -(v 11),
    -(v 13) + v 14,
    -(v 14),
    -(v 15),
    -(v 15) + v 16,
    v 17,
    v 17 + v 18,
    -(v 19),
    0,
    v 21,
    -(c * v 1) + -(v 23),
    -(c * v 2) + v 24,
    0]

set_option maxHeartbeats 2500000 in
theorem image2 {c : K} (hc : c ≠ 0) (n : J → K) :
    mat c (lift2 c (mat c n)) = mat c n := by
  funext i
  fin_cases i <;> simp [mat, lift2, hc] <;> field_simp <;> ring

set_option maxHeartbeats 3500000 in
theorem bound2 {c : F k} (hc : Exact 1 c) (q : ℤ) (v : J → F k)
    (hv : bounded 2 q v) : bounded 2 q (lift2 c v) := by
  intro i
  fin_cases i
  · exact ((hc.inv.level.mul (hv 20)).mono (by change q + (-2 : ℤ) ≤ -(1:ℤ) + (q + (-1 : ℤ)); omega)).neg
  · exact (hv 0).mono (by change q + (-2 : ℤ) ≤ (q + (-2 : ℤ)); omega)
  · exact (hv 1).mono (by change q + (-2 : ℤ) ≤ (q + (-2 : ℤ)); omega)
  · exact (hv 2).mono (by change q + (-2 : ℤ) ≤ (q + (-2 : ℤ)); omega)
  · exact ((hc.inv.level.mul (hv 25)).mono (by change q + (-2 : ℤ) ≤ -(1:ℤ) + (q + (-1 : ℤ)); omega)).neg
  · exact Level.add (((hv 3).mono (by change q + (-2 : ℤ) ≤ (q + (-2 : ℤ)); omega)).neg) ((hc.inv.level.mul (hv 25)).mono (by change q + (-2 : ℤ) ≤ -(1:ℤ) + (q + (-1 : ℤ)); omega))
  · exact (hc.inv.level.mul (hv 26)).mono (by change q + (-1 : ℤ) ≤ -(1:ℤ) + (q + (0 : ℤ)); omega)
  · exact ((hv 5).mono (by change q + (-2 : ℤ) ≤ (q + (-2 : ℤ)); omega)).neg
  · exact ((hv 6).mono (by change q + (-1 : ℤ) ≤ (q + (-1 : ℤ)); omega)).neg
  · exact Level.add ((hv 6).mono (by change q + (-2 : ℤ) ≤ (q + (-1 : ℤ)); omega)) (((hv 7).mono (by change q + (-2 : ℤ) ≤ (q + (-2 : ℤ)); omega)).neg)
  · exact Level.add ((hv 8).mono (by change q + (-2 : ℤ) ≤ (q + (-1 : ℤ)); omega)) (((hv 9).mono (by change q + (-2 : ℤ) ≤ (q + (-2 : ℤ)); omega)).neg)
  · exact ((hv 8).mono (by change q + (-1 : ℤ) ≤ (q + (-1 : ℤ)); omega)).neg
  · exact ((hv 10).mono (by change q + (-2 : ℤ) ≤ (q + (-2 : ℤ)); omega)).neg
  · exact level_zero _
  · exact ((hv 11).mono (by change q + (-1 : ℤ) ≤ (q + (-1 : ℤ)); omega)).neg
  · exact Level.add (((hv 13).mono (by change q + (-1 : ℤ) ≤ (q + (-1 : ℤ)); omega)).neg) ((hv 14).mono (by change q + (-1 : ℤ) ≤ (q + (-1 : ℤ)); omega))
  · exact ((hv 14).mono (by change q + (-1 : ℤ) ≤ (q + (-1 : ℤ)); omega)).neg
  · exact ((hv 15).mono (by change q + (-1 : ℤ) ≤ (q + (-1 : ℤ)); omega)).neg
  · exact Level.add (((hv 15).mono (by change q + (-1 : ℤ) ≤ (q + (-1 : ℤ)); omega)).neg) ((hv 16).mono (by change q + (-1 : ℤ) ≤ (q + (-1 : ℤ)); omega))
  · exact (hv 17).mono (by change q + (-1 : ℤ) ≤ (q + (-1 : ℤ)); omega)
  · exact Level.add ((hv 17).mono (by change q + (-1 : ℤ) ≤ (q + (-1 : ℤ)); omega)) ((hv 18).mono (by change q + (-1 : ℤ) ≤ (q + (-1 : ℤ)); omega))
  · exact ((hv 19).mono (by change q + (-1 : ℤ) ≤ (q + (-1 : ℤ)); omega)).neg
  · exact level_zero _
  · exact (hv 21).mono (by change q + (-1 : ℤ) ≤ (q + (-1 : ℤ)); omega)
  · exact Level.add (((hc.level.mul (hv 1)).mono (by change q + (-1 : ℤ) ≤ 1 + (q + (-2 : ℤ)); omega)).neg) (((hv 23).mono (by change q + (-1 : ℤ) ≤ (q + (-1 : ℤ)); omega)).neg)
  · exact Level.add (((hc.level.mul (hv 2)).mono (by change q + (-1 : ℤ) ≤ 1 + (q + (-2 : ℤ)); omega)).neg) ((hv 24).mono (by change q + (-1 : ℤ) ≤ (q + (-1 : ℤ)); omega))
  · exact level_zero _

end ERL.Saturation
