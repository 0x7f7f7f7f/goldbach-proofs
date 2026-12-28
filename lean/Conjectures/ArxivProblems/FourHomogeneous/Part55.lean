import Conjectures.ArxivProblems.FourHomogeneous.Part53

/-! Cubic graph colourings. Original proofs by the Codex team. -/

/- OctCoarseBlocked -/
section
namespace Chroma.Oct.Coarse
namespace GeoRow

private def checkedAt (k : ℕ) : Bool := (tables k).all (valid k)

private theorem checked0 : (List.range' 0 15).all checkedAt = true := by decide +kernel
private theorem checked15 : (List.range' 15 3).all checkedAt = true := by decide +kernel
private theorem checked18 : (List.range' 18 7).all checkedAt = true := by decide +kernel
private theorem checked25 : (List.range' 25 20).all checkedAt = true := by decide +kernel
private theorem checked45 : (List.range' 45 11).all checkedAt = true := by decide +kernel
private theorem checked56 : (List.range' 56 8).all checkedAt = true := by decide +kernel
private theorem checked64 : (List.range' 64 7).all checkedAt = true := by decide +kernel
private theorem checked71 : (List.range' 71 3).all checkedAt = true := by decide +kernel
private theorem checked74 : (List.range' 74 6).all checkedAt = true := by decide +kernel
private theorem checked80 : (List.range' 80 1).all checkedAt = true := by decide +kernel
private theorem checked81 : (List.range' 81 1).all checkedAt = true := by decide +kernel
private theorem checked82 : (List.range' 82 2).all checkedAt = true := by decide +kernel

private theorem checkedTable : (List.range 84).all checkedAt = true := by
  have split : List.range 84 =
      List.range' 0 15 ++
      List.range' 15 3 ++
      List.range' 18 7 ++
      List.range' 25 20 ++
      List.range' 45 11 ++
      List.range' 56 8 ++
      List.range' 64 7 ++
      List.range' 71 3 ++
      List.range' 74 6 ++
      List.range' 80 1 ++
      List.range' 81 1 ++
      List.range' 82 2 := by decide +kernel
  rw [split]
  simp only [List.all_append,checked0,checked15,checked18,checked25,checked45,
    checked56,checked64,checked71,checked74,checked80,checked81,
    checked82,Bool.and_true]

end GeoRow

theorem blocks_sound {V : Type} [DecidableEq V] {G : Frame V} {f : ℕ → V}
    {k y q : ℕ} {h : Bool} {N : List ℕ} {D : Links}
    (H : G.LongStage) (pr : Prior G k)
    (c : G.Copy (join (sheet k).rows y q h N D) f) :
    ∀ E ∈ blocks k y q h N, ¬ E ⊆ D := by
  unfold blocks
  split
  · rename_i hk
    have ok := List.all_eq_true.mp GeoRow.checkedTable k (List.mem_range.mpr hk)
    exact GeoRow.lookup_sound ok H pr c
  simp

end Chroma.Oct.Coarse
end
