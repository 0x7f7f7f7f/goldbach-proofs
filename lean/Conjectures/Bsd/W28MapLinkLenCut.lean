import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08.SplitSpine

private theorem lengthAcrossLink {X Y : Type*} [Lattice X] [Lattice Y]
    (w : X → ℝ) (v : Y → ℝ) (cut : X → Y) (move : Y → Y)
    (x u : X) (y : Y) (h : u ≤ x) (hs : cut (u ⊔ x) = cut u ⊔ cut x)
    (hf : cut x = y) (hc : v (cut u) = w u)
    (hm : ∀ t, t ≤ y → v (move t) = v t) :
    v (move (cut (u ⊓ x))) = w u := by
  have ht : cut u ≤ y := by
    rw [← hf, ← sup_eq_right, ← hs, sup_eq_right.mpr h]
  rw [inf_eq_left.mpr h, hm _ ht, hc]

theorem Conjectures.Bsd.W28MapLinkLenCut : (∀ {C D : Conjectures.Bsd.SeedC03.Sheet} [C.Length] [D.Length] {F : C.Map D} [F.PP] [F.LengthPreserving] (l : F.Link) {U : C.Cut}, U ≤ l.src.full → Conjectures.Bsd.SeedC03.HeckeWeil.AR.len (l.cut U) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len U) := by
  intro C D _ _ F _ _ l U h
  refine lengthAcrossLink
    Conjectures.Bsd.SeedC03.HeckeWeil.AR.len
    Conjectures.Bsd.SeedC03.HeckeWeil.AR.len
    F.cut l.iso.map l.src.full U l.iso.src.full h
    ((inferInstance : F.PP).sup U l.src.full) ?_
    ((inferInstance : F.LengthPreserving).len_cut l.dom h) ?_
  · rw [l.iso_on.src]
    exact (inferInstance : F.PP).full _ l.dom
  · intro t ht
    exact Conjectures.Bsd.SeedC03.Sheet.Arr.Mono.len_map
      (f := l.iso) l.isIso.1 ht
