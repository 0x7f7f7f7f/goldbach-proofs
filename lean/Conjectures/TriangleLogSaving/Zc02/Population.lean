import Conjectures.TriangleLogSaving.Zc02.Pairs
import Conjectures.TriangleLogSaving.Zc02.Sharp
import Conjectures.TriangleLogSaving.Zc02.Volume
import Conjectures.TriangleLogSaving.Zc02.Isolated

open Filter Finset
open scoped Classical
noncomputable section
namespace ZDensityWindow

theorem population (hrh : RiemannHypothesis) :
    ∀ᶠ T : ℝ in atTop, ∃ Z U H : Finset ℝ, full (3*T) Z ∧ (∀ y ∈ Z, 0 < mu y) ∧
     U ⊆ Z ∧ H ⊆ Z ∧
     (3/1000:ℝ)*T*Real.log T ≤ U.card ∧
     (∑ y ∈ H, (mu y:ℝ)) ≤ T*Real.log T/100000 ∧
     (∀ g ∈ U, T ≤ g ∧ g ≤ 2*T ∧ ∀ y ∈ Z.erase g, 1 ≤ |100*Real.log (3*T)*g - 100*Real.log (3*T)*y|) ∧
     ∀ g ∈ Z \ H, (∑ y ∈ Z.filter (fun y => |g-y| ≤ 1/(100*Real.log (3*T))), (mu y:ℝ)) ≤ 100000 := by
  have hp := ZDen.pairs hrh (ZDen.sharp hrh)
  obtain ⟨A,hA⟩ := eventually_atTop.1 hp
  filter_upwards [volumes hrh, eventually_ge_atTop A, eventually_ge_atTop (Real.exp 1000),
    eventually_ge_atTop 1000] with T hv hTA ht ht'
  obtain ⟨Z,hZ,hm,h₁,h₂⟩ := hv
  have hT : 0 < T := by linarith
  have hL : 1000 ≤ Real.log T := (Real.le_log_iff_exp_le hT).mpr ht
  have hf : full (2*T) (Z.filter fun y => y ≤ 2*T) := by
    intro y
    rw [mem_filter, hZ]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,by linarith [h.2]⟩,h.2⟩⟩
  have h₂' := hA (2*T) (by linarith) _ hf
  have h₃' := hA (3*T) (by linarith) _ hZ
  have aux (a : ℝ) (ha : 0 < a) (ha' : a ≤ 3) : Real.log (a*T) ≤ 2 + Real.log T := by
    rw [Real.log_mul ha.ne' hT.ne']
    linarith [Real.log_le_sub_one_of_pos ha]
  refine (fun hh => ?_) (isolation Z T ht' hm h₁ h₂ (h₂'.trans ?_) (h₃'.trans ?_))
  · obtain ⟨U,H,h⟩ := hh
    exact ⟨Z,U,H,hZ,hm,h⟩
  · linarith only [mul_le_mul_of_nonneg_left (aux 2 (by norm_num) (by norm_num)) hT.le,
      mul_le_mul_of_nonneg_left hL hT.le, hT]
  · linarith only [mul_le_mul_of_nonneg_left (aux 3 (by norm_num) le_rfl) hT.le,
      mul_le_mul_of_nonneg_left hL hT.le, hT]

end ZDensityWindow
