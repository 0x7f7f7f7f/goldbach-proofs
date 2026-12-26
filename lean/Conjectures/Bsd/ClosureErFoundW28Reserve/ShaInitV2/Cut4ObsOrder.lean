import Conjectures.Bsd.ClosureShaInitialV2.W2cHxCore

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/- Adapted from openai/math, RankCircuits/HX/{Obs,ObsOrder}.lean,
   25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0). -/

namespace Conjectures.Bsd.ShaInitialV2.W2.HX

variable {G : W1.Scale}

theorem Obs.q_mod (s : Obs G) : G.Mod s.q.v := s.le
theorem Obs.top_q : (⊤ : Obs G).q = G := rfl
theorem Obs.top_unit : (⊤ : Obs G).unit = 1 := rfl

variable {L : Type*} [PartialOrder L] [ObsOrder L G]
variable {s : Obs G} {u v w : L}

theorem leAt_top : LeAt (⊤ : Obs G) u v ↔ u ≤ v :=
  ObsOrder.holdsTop u v

theorem eqAt_top : EqAt (⊤ : Obs G) u v ↔ u = v :=
  ⟨fun h => le_antisymm (leAt_top.mp h.1) (leAt_top.mp h.2),
    fun h => ⟨leAt_top.mpr h.le, leAt_top.mpr h.ge⟩⟩

theorem LeAt.of_le (h : u ≤ v) : LeAt s u v := ObsOrder.spec s h
theorem LeAt.refl (u : L) : LeAt s u u := .of_le le_rfl
theorem LeAt.trans (h : LeAt s u v) (g : LeAt s v w) : LeAt s u w :=
  ObsOrder.transitive s h g
theorem LeAt.antisymm (h : LeAt s u v) (g : LeAt s v u) : EqAt s u v := ⟨h,g⟩

theorem EqAt.refl (u : L) : EqAt s u u := ⟨.refl _, .refl _⟩
theorem EqAt.symm (h : EqAt s u v) : EqAt s v u := ⟨h.2,h.1⟩
theorem EqAt.trans (h : EqAt s u v) (g : EqAt s v w) : EqAt s u w :=
  ⟨h.1.trans g.1,g.2.trans h.2⟩

instance : Trans (LeAt s) (LeAt s) (LeAt (L := L) s) := ⟨LeAt.trans⟩
instance : Trans (EqAt s) (EqAt s) (EqAt (L := L) s) := ⟨EqAt.trans⟩
instance : Trans (LeAt s) (EqAt s) (LeAt (L := L) s) := ⟨fun h g => h.trans g.1⟩
instance : Trans (EqAt s) (LeAt s) (LeAt (L := L) s) := ⟨fun h g => h.1.trans g⟩
instance : Trans (LeAt s) (· ≤ ·) (LeAt (L := L) s) := ⟨fun h g => h.trans (.of_le g)⟩
instance : Trans (· ≤ ·) (LeAt s) (LeAt (L := L) s) := ⟨fun h g => (LeAt.of_le h).trans g⟩

end Conjectures.Bsd.ShaInitialV2.W2.HX
