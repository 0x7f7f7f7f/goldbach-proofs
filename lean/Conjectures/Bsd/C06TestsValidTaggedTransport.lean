import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08

private lemma c06_penFine_to_ext
    {T : Conjectures.Bsd.SeedEcTower.Tower} {C : Conjectures.Bsd.SeedC03.Sheet}
    [C.Tensor] [C.Linear Conjectures.Bsd.SeedC03.KB]
    {F : Conjectures.Bsd.TowerUnified.Pen T C}
    (h : Conjectures.Bsd.RadcomMegaC04C06.PenFine F) :
    Conjectures.Bsd.RadcomMegaC07C08.PenExt.Fine F := by
  exact
    { width := h.width
      upper := h.upper
      lower := h.lower
      map_one := h.map_one
      map_add := h.map_add
      map_comp := h.map_comp
      lexAt := fun hu hd hs hp =>
        let q := h.lexAt hu hd hs hp
        { mono := q.mono, exact := q.exact }
      epi := h.epi
      map_sca := h.map_sca
      nonempty := h.nonempty }

private lemma c06_penIsOne_to_ext
    {T : Conjectures.Bsd.SeedEcTower.Tower} {C : Conjectures.Bsd.SeedC03.Sheet}
    [C.Tensor] [C.Linear Conjectures.Bsd.SeedC03.KB]
    {F : Conjectures.Bsd.TowerUnified.Pen T C}
    (h : Conjectures.Bsd.RadcomMegaC04C06.PenIsOne F) :
    Conjectures.Bsd.RadcomMegaC07C08.PenExt.IsOne F := by
  exact
    { width := h.width
      upper := h.upper
      lower := h.lower
      map_one := h.map_one
      map_add := h.map_add
      map_comp := h.map_comp
      lexAt := fun hu hd hs hp =>
        let q := h.lexAt hu hd hs hp
        { mono := q.mono, exact := q.exact }
      epi := h.epi
      map_sca := h.map_sca
      supp := h.supp
      dom := h.dom
      obj := h.obj }

private lemma c06_penProduct_to_ext
    {T : Conjectures.Bsd.SeedEcTower.Tower} {C : Conjectures.Bsd.SeedC03.Sheet}
    [C.Tensor]
    {H F G : Conjectures.Bsd.TowerUnified.Pen T C}
    (h : Conjectures.Bsd.RadcomMegaC04C06.PenProduct H F G) :
    Conjectures.Bsd.RadcomMegaC07C08.PenExt.Product H F G := by
  exact
    { supp := h.supp
      disjoint := h.disjoint
      mem := h.mem
      obj := h.obj
      map := h.map
      dom := h.dom }

private lemma c06_obColors_to_ext
    {C : Conjectures.Bsd.SeedC03.Sheet} [C.Tensor] [C.Tag]
    {X : C.Ob} {s : Set ℝ}
    (h : Conjectures.Bsd.RadcomMegaC04C06.ObColors X s) :
    Conjectures.Bsd.RadcomMegaC07C08.ObColors X s := by
  induction h with
  | tag X hr => exact .tag X hr
  | one s => exact .one s
  | of_zero hz s => exact .of_zero hz s
  | mul _ _ ihx ihy => exact .mul ihx ihy

theorem Conjectures.Bsd.C06TestsValidTaggedTransport : ((∀ {T : Conjectures.Bsd.SeedEcTower.Tower} {C : Conjectures.Bsd.SeedC03.Sheet} [C.Tensor] [C.Linear Conjectures.Bsd.SeedC03.KB] {Y : Conjectures.Bsd.TowerUnified.Tests T C}, Conjectures.Bsd.RadcomMegaC04C06.TestsValid Y → Conjectures.Bsd.RadcomMegaC07C08.TestsExt.Valid Y) ∧ (∀ {T : Conjectures.Bsd.SeedEcTower.Tower} {C : Conjectures.Bsd.SeedC03.Sheet} [C.Tensor] [C.Tag] {Y : Conjectures.Bsd.TowerUnified.Tests T C}, Conjectures.Bsd.RadcomMegaC04C06.TestsTagged Y → Conjectures.Bsd.RadcomMegaC07C08.TestsExt.Tagged Y)) := by
  constructor
  · intro T C _ _ Y h
    exact
      { fine := fun hS => c06_penFine_to_ext (h.fine hS)
        supp := h.supp
        diag := h.diag
        product := fun hS hS' hd => c06_penProduct_to_ext (h.product hS hS' hd)
        emp := c06_penIsOne_to_ext h.emp }
  · intro T C _ _ Y h S hS u hu
    exact c06_obColors_to_ext (h hS hu)
