import Conjectures.FiveFlow.ElevenCutCanonicalBalance.Bounds
import Conjectures.FiveFlow.ElevenCutCanonicalBalance.Safe
import Conjectures.FiveFlow.ElevenCutCanonicalBalance.Single
import Conjectures.FiveFlow.ElevenCutCanonicalBalance.Select
import Conjectures.FiveFlow.ElevenCutCanonicalBalance.Switch
import Conjectures.FiveFlow.ElevenCutCanonicalBalance.Circuits

theorem Conjectures.FiveFlow.ElevenCutCanonicalBalance : (by
  classical
  exact ∀ (Vertex Edge : Type) [Fintype Vertex] [Fintype Edge]
      [DecidableEq Vertex] [DecidableEq Edge]
      (tail head : Edge → Vertex) (color : Edge → Fin 4) (defect : Finset Vertex),
    let edges := (Finset.univ : Finset Edge)
    let between := fun (shore : Finset Vertex) (a : Edge) =>
      ¬ (tail a ∈ shore ↔ head a ∈ shore)
    let boundary := fun shore => edges.filter (between shore)
    let cycleInside := fun (shore : Finset Vertex) =>
      ∃ mark : Edge → ZMod 2, (∃ a, mark a ≠ 0) ∧
        (∀ a, mark a ≠ 0 → tail a ∈ shore ∧ head a ∈ shore) ∧
        ∀ u, (∑ a : Edge, ((if tail a = u then mark a else 0) +
          (if head a = u then mark a else 0))) = 0
    let incidence := fun (endpoint : Edge → Vertex) (u : Vertex) =>
      (edges.filter fun a => endpoint a = u).card
    let byColor := fun (shade : Fin 4) (u : Vertex) =>
      let count := fun (endpoint : Edge → Vertex) =>
        (edges.filter fun a => color a = shade ∧ endpoint a = u).card
      count tail + count head
    let nextOnFactor := fun (u v : Vertex) =>
      ∃ a, color a ≠ 1 ∧ ((tail a = u ∧ head a = v) ∨ (head a = u ∧ tail a = v))
    let canonical :=
      (∀ u, byColor 1 u = 1) ∧
      (∀ u, u ∉ defect → byColor 2 u = 1 ∧ byColor 0 u + byColor 3 u = 1) ∧
      (∀ u ∈ defect, byColor 2 u = 0 ∧ byColor 0 u = 1 ∧ byColor 3 u = 1) ∧
      (∀ a, color a = 0 → between defect a) ∧
      (∀ u ∈ defect, ∀ v ∈ defect, Relation.ReflTransGen nextOnFactor u v → u = v)
    let compatible := fun (side : Finset Vertex) =>
      ∀ a, (color a = 1 ∨ color a = 2) → between side a
    let balanced := fun (side : Finset Vertex) =>
      ∀ shore : Finset Vertex,
        5 * |((shore ∩ side).card : ℤ) - ((shore \ side).card : ℤ)| ≤
          3 * ((boundary shore).card : ℤ)
    let net := fun (flow : Edge → ZMod 5) (u : Vertex) =>
      ∑ a : Edge, ((if tail a = u then flow a else 0) - (if head a = u then flow a else 0))
    (∀ u, incidence tail u + incidence head u = 3) →
    (∀ shore, cycleInside shore → cycleInside (Finset.univ \ shore) →
      11 ≤ (boundary shore).card) →
    canonical → defect.card ≤ 6 →
    (∃ side, compatible side ∧ balanced side) ∧
    (∃ flow : Edge → ZMod 5, (∀ u, net flow u = 0) ∧ ∀ a, flow a ≠ 0)) := by
  classical
  intro V E _ _ _ _ t h c Z edges between boundary cycleInside incidence byColor nextOnFactor
    canonical compatible balanced net hd hc hcan hz
  have H : FourShore.Hyp t h c Z := ⟨hd, hc, hcan⟩
  have hh : ∃ A, CanonicalFlowPartitionSwitchingAux.FlowPart t h c A ∧ FourShore.bal t h A := by
    by_contra bad
    obtain ⟨m,s,W⟩ := FourShore.config t h c Z H hz bad
    obtain ⟨F,D,fl,fm,fr,fd,ds,hfix⟩ := FourShore.circuits t h c Z H W
    have G : FourShore.World t h c Z m s F D := ⟨H,W,fl,fm,fr,fd,ds,hfix⟩
    obtain ⟨f,hf,sm⟩ := FourShore.select G
    exact FourShore.finish G hf sm
      (fun i j ij => FourShore.noDiag G ij (hf.double i j ij) (sm i j ij))
      (fun i j ij => FourShore.oneDiag G ij (hf.double i j ij))
  obtain ⟨A,hA,ha⟩ := hh
  exact ⟨⟨A, hA, ha⟩, (Conjectures.FiveFlow.JaegerBalancedValuation V E t h hd).mpr ⟨A, ha⟩⟩
