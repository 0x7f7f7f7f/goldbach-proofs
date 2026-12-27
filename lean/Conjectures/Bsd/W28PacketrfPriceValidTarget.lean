import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureRadcomJoinVocabW28Reserve.SpineFixed_01_Det
import Conjectures.Bsd.W28PacketrfBasicFixed

open Conjectures.Bsd

namespace E133Aux

theorem spanFixed_eq (A : SeedC03.HMat ℕ) (s : Finset ℕ) (v : SeedC03.QRow ℕ) :
    SpineP677.hmatSpanFixed A s v = RadcomMegaC04C06.hmatSpan A s v := rfl

theorem detPFixed_eq (A : SeedC03.HMat ℕ) (s : Finset ℕ) :
    SpineP677.hmatDetPFixed A s = (A.restr s).detP := rfl

theorem bound_eq {ι : Type*} (B : SeedC04.Box) (K : ℝ) (a : ι → ℝ)
    (I : Finset ι) (n : ℕ) :
    RadcomMegaC07C08.PacketGrid.bound B K a I n =
      RadcomMegaC04C06.gridBound B K a I n := rfl

theorem frac_eq {α : Type*} (B : SeedC04.Box) (a c u t : ℝ)
    (s : Finset α) (d : α → ℝ) :
    RadcomMegaC07C08.DiagBound.frac B a c u t s d =
      RadcomMegaC04C06.diagFrac B a c u t s d := rfl

theorem diagValid04 {α : Type*} {B : SeedC04.Box} {a c u t : ℝ}
    {s : Finset α} {d : α → ℝ}
    (h : RadcomMegaC07C08.DiagBound.Valid B a c u t s d) :
    RadcomMegaC04C06.DiagValid B a c u t s d :=
  ⟨h.h_pos, h.u_nonneg, h.u_le, h.t_nonneg, h.d_nonneg, h.sum_le⟩

theorem diagAllowed04 {α : Type*} {B : SeedC04.Box} {u t : ℝ}
    {s : Finset α} {d : α → ℝ} {x : RadcomMegaC07C08.DiagBound.Test α}
    (h : RadcomMegaC07C08.DiagBound.Allowed B (fun _ => True) u t s d x) :
    RadcomMegaC04C06.DiagAllowed B (fun _ => True) u t s d
      ⟨x.h, x.g, x.y, x.z⟩ :=
  ⟨h.h_nonneg, h.h_le, h.y_nonneg, h.z_nonneg, h.depth_ok, h.small⟩

end E133Aux

theorem Conjectures.Bsd.W28PacketrfPriceValidTarget : (∀ {E : Conjectures.Bsd.SeedEcTower.Curve} {s : Finset ℕ} {K : ℝ}, (∀ g : Conjectures.Bsd.RadcomMegaC07C08.GridTest E, Conjectures.Bsd.SpineP677.PRValidFixed (.grid g) s → Conjectures.Bsd.RadcomMegaC04C06.PRTestValid (.grid ⟨g.A, g.B, g.I, g.v, g.n, g.cells⟩) s ∧ Conjectures.Bsd.SpineP677.priceTargetFixed (.grid g) s K = Conjectures.Bsd.RadcomMegaC04C06.PRTestTarget (.grid ⟨g.A, g.B, g.I, g.v, g.n, g.cells⟩) s K) ∧ (∀ d : Conjectures.Bsd.RadcomMegaC07C08.DBTest E, Conjectures.Bsd.SpineP677.PRValidFixed (.db d) s → ∃ tests : Finset (Conjectures.Bsd.RadcomMegaC04C06.DiagTest (Conjectures.Bsd.RadcomC06Faithful.curveDyadic E)), (∀ x ∈ tests, ∃ y ∈ d.tests, x = ⟨y.h, y.g, y.y, y.z⟩) ∧ (∀ y ∈ d.tests, (⟨y.h, y.g, y.y, y.z⟩ : Conjectures.Bsd.RadcomMegaC04C06.DiagTest (Conjectures.Bsd.RadcomC06Faithful.curveDyadic E)) ∈ tests) ∧ Conjectures.Bsd.RadcomMegaC04C06.PRTestValid (.db ⟨d.A, d.B, d.w, d.v, d.c, d.u, d.t, d.anchors, d.d, tests⟩) s ∧ Conjectures.Bsd.SpineP677.priceTargetFixed (.db d) s K = Conjectures.Bsd.RadcomMegaC04C06.PRTestTarget (.db ⟨d.A, d.B, d.w, d.v, d.c, d.u, d.t, d.anchors, d.d, tests⟩) s K)) := by
  intro E s K
  constructor
  · intro g h
    have h' : g.Valid s := h
    refine ⟨?_, ?_⟩
    · refine ⟨h'.valid, E132Aux.posDefOn04 h'.pd,
        fun i hi => E132Aux.packetRow04 (h'.row i hi), ?_, h'.pos⟩
      rcases h'.shape with hcard | ⟨hdiag, f, hmaps, hinj, hv⟩
      · exact Or.inl hcard
      · exact Or.inr ⟨fun {i j} hij => hdiag i j hij, f, hmaps, hinj, hv⟩
    · show SpineP677.hmatDetPFixed g.A s * g.B.mass *
          RadcomMegaC07C08.PacketGrid.bound g.B K (SpineP677.gridAFixed g s) g.I g.n =
        (g.A.restr s).detP * g.B.mass *
          RadcomMegaC04C06.gridBound g.B K
            (fun i => RadcomMegaC04C06.hmatSpan g.A s (g.v i)) g.I g.n
      rw [E133Aux.detPFixed_eq, E133Aux.bound_eq]
      congr 2
  · intro d h
    have h' : SpineP677.DBValidFixed d s := h
    classical
    refine ⟨d.tests.image fun x => (⟨x.h, x.g, x.y, x.z⟩ :
      RadcomMegaC04C06.DiagTest (RadcomC06Faithful.curveDyadic E)), ?_, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      exact ⟨y, hy, rfl⟩
    · intro y hy
      exact Finset.mem_image.mpr ⟨y, hy, rfl⟩
    · refine ⟨h'.valid, E132Aux.posDefOn04 h'.pd,
        E132Aux.packetRow04 h'.row, h'.pos, E132Aux.ratReal04 h'.rat, ?_, ?_⟩
      · rw [← E133Aux.spanFixed_eq d.A s d.v]
        exact E133Aux.diagValid04 h'.diag
      · intro x hx
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
        exact E133Aux.diagAllowed04 (h'.allowed y hy)
    · show SpineP677.hmatDetPFixed d.A s * d.B.mass * d.c *
          RadcomMegaC07C08.DiagBound.frac d.B (SpineP677.hmatSpanFixed d.A s d.v)
            d.c d.u d.t d.anchors d.d =
        (d.A.restr s).detP * d.B.mass * d.c *
          RadcomMegaC04C06.diagFrac d.B (RadcomMegaC04C06.hmatSpan d.A s d.v)
            d.c d.u d.t d.anchors d.d
      rw [E133Aux.detPFixed_eq, E133Aux.spanFixed_eq, E133Aux.frac_eq]
