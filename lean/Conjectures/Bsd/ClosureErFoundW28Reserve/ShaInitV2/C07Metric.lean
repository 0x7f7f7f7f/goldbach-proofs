import Conjectures.Bsd.ClosureShaInitialV2.W2cHxCore

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/- Adapted from openai/math, Apache-2.0, 25d68c071b4859f800ddbe07a3d51f37830104d2.
   OAI/NumberTheory/RankCircuits/HX/{Sub,Leak}.lean and Square/WC/Delta.lean.
   The proofs below work directly with the W2c subquotient and its zone operations. -/

noncomputable section

namespace Conjectures.Bsd.ShaInitialV2.W2.HX.HXSys

variable {G : W1.Scale} {κ : Sig G} {C : HXSys G κ}

namespace Obj.Sub

variable {X : C.Obj} {U V W : X.Sub}

theorem c07_view {s : Obs G} {x : C.Pin s X.wire} {hx : x ∈ C.repr s X.num} :
    U.contains (X.view x hx) ↔ x ∈ C.repr s U.zone := by
  constructor
  · rintro ⟨y, hy, he⟩
    simpa using (C.repr s U.zone).add_mem (U.lo s (view_eq_iff.mp he)) hy
  · exact fun h => ⟨x, h, rfl⟩

theorem c07_le : U ≤ V ↔ U.zone ≤ V.zone := by
  constructor
  · intro h s x hx
    exact c07_view.mp (h (⟨x, hx, rfl⟩ : U.contains (X.view x (U.hi s hx))))
  · rintro h s x ⟨p,hp,rfl⟩
    exact ⟨p, h s hp, rfl⟩

theorem c07_dim_mono (h : U ≤ V) : U.dim ≤ V.dim :=
  sub_le_sub (C.length_mono _ _ (c07_le.mp h ⊤)) le_rfl

theorem c07_eq_of_dim (h : U ≤ V) (hd : V.dim ≤ U.dim) : U = V := by
  have hz := c07_le.mp h ⊤
  have he : C.length U.zone = C.length V.zone :=
    le_antisymm (C.length_mono _ _ hz) (by unfold dim at hd; linarith only [hd])
  have hd' : (⊤ : Obs G).Vanish (C.length V.zone - C.length U.zone) := by
    rw [he, sub_self]
    change G.Tiny (0 : Conjectures.Bsd.ShaAvArenaV2.NSA.Hy ℝ)
    exact ScaleExt.tiny_iff.mpr (fun n => by
      rw [abs_zero]
      exact inv_pos.mpr (pow_pos (ScaleExt.v_pos G) n))
  have eq := C.ext U.zone V.zone (le_antisymm hz ((C.detect ⊤ _ _ hz).mpr hd'))
  cases U
  cases V
  cases eq
  rfl

theorem c07_inf_left (U V : X.Sub) : U.inf V ≤ U :=
  c07_le.mpr (C.zoneInf_le_left _ _)

theorem c07_inf_right (U V : X.Sub) : U.inf V ≤ V :=
  c07_le.mpr (fun s x hx => ((C.repr_zoneInf _ _ s x).mp hx).2)

theorem c07_le_inf (hu : W ≤ U) (hv : W ≤ V) : W ≤ U.inf V :=
  c07_le.mpr (C.le_zoneInf (c07_le.mp hu) (c07_le.mp hv))

theorem c07_sup_left (U V : X.Sub) : U ≤ U.sup V :=
  c07_le.mpr (C.le_zoneSup_left _ _)

theorem c07_sup_right (U V : X.Sub) : V ≤ U.sup V :=
  c07_le.mpr (C.le_zoneSup_right _ _)

theorem c07_sup_le (hu : U ≤ W) (hv : V ≤ W) : U.sup V ≤ W :=
  c07_le.mpr (C.zoneSup_le (c07_le.mp hu) (c07_le.mp hv))

theorem c07_inf_comm (U V : X.Sub) : U.inf V = V.inf U :=
  le_antisymm (c07_le_inf (c07_inf_right ..) (c07_inf_left ..))
    (c07_le_inf (c07_inf_right ..) (c07_inf_left ..))

theorem c07_inf_of_le (h : U ≤ V) : U.inf V = U :=
  le_antisymm (c07_inf_left ..) (c07_le_inf le_rfl h)

theorem c07_bot (U : X.Sub) : (⊥ : X.Sub) ≤ U := c07_le.mpr U.lo
theorem c07_top (U : X.Sub) : U ≤ ⊤ := c07_le.mpr U.hi

theorem c07_dim_bot : (⊥ : X.Sub).dim = 0 := sub_self _

theorem c07_dim_nonneg (U : X.Sub) : 0 ≤ U.dim :=
  c07_dim_bot (X := X) ▸ c07_dim_mono (c07_bot U)

theorem c07_dim_zero : U.dim = 0 ↔ U = ⊥ := by
  constructor
  · intro h
    exact (c07_eq_of_dim (c07_bot U) (by rw [h, c07_dim_bot])).symm
  · rintro rfl
    exact c07_dim_bot

theorem c07_leak_nonneg (U V : X.Sub) : 0 ≤ U.leak V :=
  sub_nonneg.mpr (c07_dim_mono (c07_inf_left U V))

theorem c07_leak_zero : U.leak V = 0 ↔ U ≤ V := by
  constructor
  · intro h
    have he := c07_eq_of_dim (c07_inf_left U V) (sub_eq_zero.mp h).le
    exact le_trans he.ge (c07_inf_right U V)
  · intro h
    rw [leak, c07_inf_of_le h, sub_self]

theorem delta_comm (U V : X.Sub) : U.delta V = V.delta U := add_comm ..

theorem delta_nonneg (U V : X.Sub) : 0 ≤ U.delta V :=
  (c07_leak_nonneg U V).trans (le_add_of_nonneg_right (c07_leak_nonneg V U))

@[simp] theorem delta_self (U : X.Sub) : U.delta U = 0 := by
  rw [delta, c07_leak_zero.mpr le_rfl, add_zero]

@[simp] theorem delta_bot (U : X.Sub) : U.delta ⊥ = U.dim := by
  rw [delta, c07_leak_zero.mpr (c07_bot U), add_zero, leak, c07_inf_comm,
    c07_inf_of_le (c07_bot U), c07_dim_bot, sub_zero]

@[simp] theorem bot_delta (U : X.Sub) : (⊥ : X.Sub).delta U = U.dim := by
  rw [delta_comm, delta_bot]

theorem leak_le_delta (U V : X.Sub) : U.leak V ≤ U.delta V :=
  le_add_of_nonneg_right (c07_leak_nonneg ..)

@[simp] theorem delta_eq_zero (U V : X.Sub) : U.delta V = 0 ↔ U = V := by
  rw [delta, add_eq_zero_iff_of_nonneg (c07_leak_nonneg ..) (c07_leak_nonneg ..),
    c07_leak_zero, c07_leak_zero]
  exact le_antisymm_iff.symm

end Obj.Sub
end Conjectures.Bsd.ShaInitialV2.W2.HX.HXSys
