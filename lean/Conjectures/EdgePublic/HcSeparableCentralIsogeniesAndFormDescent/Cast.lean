import Mathlib

namespace IsoDesc

theorem cast : (∀ (F:Type) [Field F] (p r:ℕ) [Fact p.Prime] [CharP F p]
 (A:Matrix (Fin r) (Fin r) ℤ),
 Matrix.det (A.map (Int.castRingHom (ZMod p)))≠0 →
 Matrix.det (A.map (Int.castRingHom F))≠0) := by
  intro F _ p r _ _ A h e
  apply h
  have hF : (A.det : F) = 0 := (Int.cast_det A).trans e
  exact (Int.cast_det A).symm.trans ((CharP.intCast_eq_zero_iff (ZMod p) p A.det).mpr
    ((CharP.intCast_eq_zero_iff F p A.det).mp hF))

end IsoDesc
