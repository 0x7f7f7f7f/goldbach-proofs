import Conjectures.Cuts.Refute00d052e310529964f4462881.Repair.Supply
import Conjectures.Cuts.Refute00d052e310529964f4462881.Repair.Interface
import Conjectures.Cuts.Refute00d052e310529964f4462881.Signs.Result
import Conjectures.Cuts.Refute00d052e310529964f4462881.AxisSign.Result
import Conjectures.Cuts.Refute00d052e310529964f4462881.Ends.Result
import Conjectures.Cuts.Refute00d052e310529964f4462881.Rescue.Result
import Conjectures.Cuts.Refute00d052e310529964f4462881.Eta.Result
import Conjectures.Cuts.Refute00d052e310529964f4462881.Faber.Result
import Conjectures.Cuts.Refute00d052e310529964f4462881.Contour.Result

noncomputable section
open Set MeasureTheory Filter
open scoped Real Topology
namespace Mesh

/- The signs at the centre and at both ends are uniform on the same
   tail of the grid. The original nodes handle the finite part. -/
open Repair

theorem corrector_system : ∃ b, Correctors b := by
  obtain ⟨_,_,hc⟩ := has_chart
  obtain ⟨_,hp⟩ := has_principal hc
  exact has_correctors hp

theorem long_read {κ : ℝ} (hk : 1/100 ≤ κ) (hu : κ ≤ 1/50)
    {M : ℝ → ℝ} (hm : Mix.Tame M) : LongRead κ M := by
  intro C ε δ hC he he' hd
  obtain ⟨X,hX⟩ := central hk hu hm hC hd
  obtain ⟨Y,hY⟩ := endpoints hm hC he he' hd
  refine ⟨max X Y, fun T N f hl hT hf n hn => ?_⟩
  obtain ⟨hh,h0⟩ := hX T N f ((le_max_left _ _).trans hl) hT hf n hn
  exact ⟨highShift M T (Real.sqrt n), hh,
    hY T N f ((le_max_right _ _).trans hl) hT hf n hn, h0⟩

theorem displaced : perturbed := by
  obtain ⟨b,hb⟩ := corrector_system
  refine signs (fun κ hk hu => ?_)
  obtain ⟨M,hm,hc⟩ := produce (show 0 < κ by linarith)
  exact exhaustion (supplied hb hm hc) (long_read hk hu hm)

end Mesh

end
