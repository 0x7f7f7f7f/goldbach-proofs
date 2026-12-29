import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.TrackW
import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.WordRun
import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.Indices

noncomputable section
open scoped Classical
open Polynomial
namespace ETS
namespace Chain

variable {k : Type} [Field k] [CharP k 2] (x w z : Vec k)

omit [CharP k 2] in
private theorem check8 (f : D → Pol k) (d : Fin 8 → D) (p : Vec k)
    (h0 : f (d 0) = p 0)
    (h1 : f (d 1) = p 1)
    (h2 : f (d 2) = p 2)
    (h3 : f (d 3) = p 3)
    (h4 : f (d 4) = p 4)
    (h5 : f (d 5) = p 5)
    (h6 : f (d 6) = p 6)
    (h7 : f (d 7) = p 7) (i : Fin 8) : f (d i) = p i := by
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7

set_option maxHeartbeats 2000000 in
theorem read_xR (i : Fin 8) :
    (run x w z 24).1 (xR i) = arm x w i := by
  refine check8 (run x w z 24).1 xR (arm x w) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ i
  · refine (trace000100t24 x w z).trans ?_
    simp [arm]
    ring
  · refine (trace001100t24 x w z).trans ?_
    simp [arm]
  · refine (trace101100t24 x w z).trans ?_
    simp [arm]
  · refine (trace101110t24 x w z).trans ?_
    simp [arm]
  · refine (trace111100t24 x w z).trans ?_
    simp [arm]
  · refine (trace111110t24 x w z).trans ?_
    simp [arm]
  · refine (trace211110t24 x w z).trans ?_
    simp [arm]
  · refine (trace212110t24 x w z).trans ?_
    simp [arm]

set_option maxHeartbeats 2000000 in
theorem read_wR (i : Fin 8) :
    (run x w z 24).1 (wR i) = joint x w z i := by
  refine check8 (run x w z 24).1 wR (joint x w z) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ i
  · refine (trace101111t24 x w z).trans ?_
    simp [joint, middle, br, arm]
    ring
  · refine (trace111111t24 x w z).trans ?_
    simp [joint, middle, br, arm]
    ring
  · refine (trace211111t24 x w z).trans ?_
    simp [joint, middle, br, arm]
    ring
  · refine (trace211121t24 x w z).trans ?_
    simp [joint, middle, br, arm]
    ring
  · refine (trace212111t24 x w z).trans ?_
    simp [joint, middle, br, arm]
    ring
  · refine (trace212121t24 x w z).trans ?_
    simp [joint, middle, br, arm]
    ring
  · refine (trace312121t24 x w z).trans ?_
    simp [joint, middle, br, arm]
    ring
  · refine (trace322121t24 x w z).trans ?_
    simp [joint, middle, br, arm]
    ring

set_option maxHeartbeats 2000000 in
theorem read_zR (i : Fin 8) :
    (run x w z 24).1 (zR i) = arm z (other x w z) i := by
  refine check8 (run x w z 24).1 zR (arm z (other x w z)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ i
  · refine (trace000001t24 x w z).trans ?_
    simp [arm, other, br, sw]
    ring
  · refine (trace000011t24 x w z).trans ?_
    simp [arm, other, br, sw]
  · refine (trace100011t24 x w z).trans ?_
    simp [arm, other, br, sw]
  · refine (trace101011t24 x w z).trans ?_
    simp [arm, other, br, sw]
    ring
  · refine (trace110011t24 x w z).trans ?_
    simp [arm, other, br, sw]
  · refine (trace111011t24 x w z).trans ?_
    simp [arm, other, br, sw]
    ring
  · refine (trace211011t24 x w z).trans ?_
    simp [arm, other, br, sw]
    ring
  · refine (trace211021t24 x w z).trans ?_
    simp [arm, other, br, sw]
    ring

end Chain

variable {k : Type} [Field k] [CharP k 2]

theorem word_iff (a b : ℕ) (len : D → ℕ) (f : Coord k) :
    (∀ p ∈ roots, X ^ short a b p ∣ (word len f).1 p) ↔
      good a b (coX len f) (coW len f) (coZ len f) := by
  rw [word_run]
  constructor
  · intro h
    refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩
    · have he := h (xR i) ((mem_roots _).mpr (.inl ⟨i,rfl⟩))
      rwa [short_xR, Chain.read_xR] at he
    · have he := h (wR i) ((mem_roots _).mpr (.inr (.inl ⟨i,rfl⟩)))
      rwa [short_wR, Chain.read_wR] at he
    · have he := h (zR i) ((mem_roots _).mpr (.inr (.inr (.inl ⟨i,rfl⟩))))
      rwa [short_zR, Chain.read_zR] at he
  · rintro ⟨hx,hw,hz⟩ p hp
    rcases (mem_roots p).mp hp with ⟨i,rfl⟩ | ⟨i,rfl⟩ | ⟨i,rfl⟩ | hi
    · rw [short_xR, Chain.read_xR]; exact hx i
    · rw [short_wR, Chain.read_wR]; exact hw i
    · rw [short_zR, Chain.read_zR]; exact hz i
    · rw [short_core a b hi, pow_zero]; exact one_dvd _

end ETS
