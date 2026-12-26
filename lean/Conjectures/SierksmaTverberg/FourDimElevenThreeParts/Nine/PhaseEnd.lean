import Conjectures.SierksmaTverberg.FourDimElevenThreeParts.Nine.PhasePart53

open scoped Classical
noncomputable section
namespace ElevenGeom.Phase

theorem all_nine_cases : Interval 0 2754 :=
  through53

theorem nine_final {C : Type} [Fintype C] {e : Pairing (Fin 9) X}
    {v : C → Word} (hv : OddLaw (fun _ => 1) v) (he : Nearest e v) (hn : (e.active v).card = 9)
    (hc : Fintype.card C ≤ 15) (hb : boundedColors v) (k : ℕ) (hk : k < 2754)
    {g : Fin 9 ≃ ↥(e.active v)}
    (hg : ∀ j, ∃ a b : K, a ≠ 0 ∧
      ∀ i, e.column v (g j) i = a * Inventory.raw 9 (Inventory.fetch 9 k) j i + b) :
    False := finish_nine all_nine_cases hv he hn hc hb k hk hg

end ElevenGeom.Phase
end
