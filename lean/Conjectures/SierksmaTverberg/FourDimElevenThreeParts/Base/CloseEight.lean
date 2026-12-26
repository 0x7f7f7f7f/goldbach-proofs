import Conjectures.SierksmaTverberg.FourDimElevenThreeParts.Base.Restoration
import Conjectures.SierksmaTverberg.FourDimElevenThreeParts.Eight.Result

namespace ElevenGeom.Assembly

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma matchesEight : ∀ k : Fin 79, Inventory.fetch 8 k.val ∈ Packed.Eight.words := by
  decide +kernel

theorem dischargeEight : EightEnd := by
  intro D inst w d f h k hk ra
  exact Packed.Eight.bound (g:=Inventory.fetch 8 k) (matchesEight ⟨k,hk⟩)
    d (f:=f) h (fun _ => .inl rfl) ra

end ElevenGeom.Assembly
