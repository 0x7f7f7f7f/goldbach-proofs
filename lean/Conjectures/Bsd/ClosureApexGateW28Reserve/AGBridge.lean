import Conjectures.Bsd.ClosureApexGateW28Reserve.AGWind
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGActivation

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/- SPDX-License-Identifier: Apache-2.0
   Link the merged prism witnesses and W7a certificates to the original
   structures used by the pressure and inventory proofs. -/

noncomputable section
namespace Conjectures.Bsd.ShaInitialV2.AG

open OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.EllipticRank
open Conjectures.Bsd

variable {ι : Type} [Fintype ι]

def sector (s : W7a.Wind.Sector ι) : Wind.Sector ι :=
  ⟨s.carrier, s.poly, s.compact, s.solid⟩

theorem sector_cone (s : W7a.Wind.Sector ι) : (sector s).cone = s.cone := rfl
theorem sector_mass (s : W7a.Wind.Sector ι) : (sector s).mass = s.mass := rfl

def problem (P : W7a.Apex.Problem ι) : Apex.Problem ι :=
  ⟨P.X, P.Y, P.Z, fun x => sector (P.sx x),
    fun y => sector (P.sy y), fun z => sector (P.sz z), P.edge⟩

variable {P : W7a.Apex.Problem ι} {M c : ℝ}

def groups (G : W7a.Apex.Grouping P) : Apex.Grouping (problem P) :=
  ⟨G.X, G.Y, G.Z, G.gx, G.gy, G.gz, G.E⟩

def spec (s : W7a.Apex.ACT.Spec ι) : Apex.ACT.Spec ι :=
  ⟨s.q, s.h, s.δ, s.P, s.axes⟩

def block {G : W7a.Apex.Grouping P} (b : W7a.Apex.ACT.Block G) :
    Apex.ACT.Block (groups G) :=
  ⟨b.I, b.R, b.J, b.x, b.y, b.z, b.t, b.C, b.D,
    b.w, b.Rx, b.Ry, b.χ, b.fx, b.fy, b.fz⟩

def cert (T : W7a.Apex.ACT.Cert P) : Apex.ACT.Cert (problem P) :=
  ⟨groups T.G, spec T.s, T.Key, fun k => block (T.B k)⟩

theorem valid_spec {s : W7a.Apex.ACT.Spec ι} (a : s.Valid) : (spec s).Valid :=
  ⟨a.q_pos, a.q_le, a.h_pos, a.h_le, a.δ_pos, a.δ_le, a.P_ge, a.axes_card, a.axes_none⟩

set_option maxRecDepth 2048 in
theorem valid_block {s : W7a.Apex.ACT.Spec ι} {G : W7a.Apex.Grouping P}
    {b : W7a.Apex.ACT.Block G} (a : b.Valid s M) : (block b).Valid (spec s) M :=
  ⟨a.match_edge, a.t_pos, a.t_le, a.w_pos, a.C_none, a.D_none, a.w_none,
    a.Rx_pos, a.Ry_pos, a.radius_x, a.radius_y, a.χ_y, a.vert_y, a.cover_x,
    a.cover_y, a.cover_z, a.cols, a.rows, a.fx_cont, a.fy_cont, a.fz_cont, a.score_eq⟩

theorem act (h : W7a.Apex.ACT.Activates P M c) :
    Apex.ACT.Activates (problem P) M c := by
  obtain ⟨T, v, hc⟩ := h
  exact ⟨cert T, ⟨v.range, valid_spec v.spec, v.grouping,
    fun k => valid_block (v.block k), v.chi, v.select⟩, hc⟩

theorem hop (h : W7a.Apex.Hop.Activates P M c) :
    Apex.Hop.Activates (problem P) M c := by
  obtain ⟨T, v, hc⟩ := h
  let U : Apex.Hop.Cert (problem P) :=
    ⟨T.q, T.δ, T.I, T.x, T.y, T.z, fun i => sector (T.K i)⟩
  exact ⟨U, ⟨v.δ_pos, v.δ_le, v.q_le, v.range, v.match_edge, v.diagonal, v.subset,
    v.mix, v.load⟩, hc⟩

theorem light (h : W7a.Apex.ACT.Activates P 1 c) : Apex.Light (problem P) c :=
  (act h).light

theorem crowd [Spectrum.WAPI] {E : ANG.Studio ι}
    {v : W1.FinEmb E.K Apex.Beacon.two} {R : Spectrum.Arena E.C v}
    (bank : Apex.Bank R) (x : Apex.Ping.Crowd E (problem P))
    (h : W7a.Apex.ACT.Activates P 1 c) :
    c * (E.D / E.Z) ≤ Apex.Ping.activation x :=
  Apex.call (E := E) bank x (light h)

end Conjectures.Bsd.ShaInitialV2.AG
end
