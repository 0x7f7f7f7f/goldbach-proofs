import Conjectures.SierksmaTverberg.FourDimElevenThreeParts.Base.Restoration
import Conjectures.SierksmaTverberg.FourDimElevenThreeParts.Nine.PhaseEnd

namespace ElevenGeom.Assembly

theorem dischargeNine : NineEnd := by
  intro D inst w d f hv he hn hc hb k hk ra
  exact Phase.nine_final (e := d) (allPositive hv) he hn hc hb k hk (g := f) ra

end ElevenGeom.Assembly
