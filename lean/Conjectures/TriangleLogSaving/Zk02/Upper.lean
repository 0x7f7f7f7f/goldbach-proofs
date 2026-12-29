import Conjectures.TriangleLogSaving.Zk02.UpperSpread
import Conjectures.TriangleLogSaving.Zk02.Scale
import Conjectures.TriangleLogSaving.Zk02.Repair
import Conjectures.TriangleLogSaving.Zk02.Lift

/- Adapted from our ZK01 Primal and Upper arguments (allezgavin).
   We keep the error quantitative as the bandwidth approaches one half. -/
noncomputable section
open MeasureTheory Filter ZE
open scoped Real
namespace StableZ

private lemma band_loss {b x : ℝ} (hx : 0 < x) (hb : 1/4 ≤ b)
    (he : b = 1/2 - x) :
    π^2/(32*b^2) ≤ π^2/8 * (1+16*x) := by
  have hb' : 0 < b := by linarith
  have h1 : 1/4 ≤ 4*b^2 := by nlinarith
  have h2 : 1-4*x ≤ 4*b^2 := by rw [he]; nlinarith [sq_nonneg x]
  have h3 : 1 ≤ (1+16*x)*(4*b^2) := by
    nlinarith [mul_le_mul_of_nonneg_left h1 hx.le]
  rw [div_le_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg π)]

private lemma mass_loss {b T L : ℝ} (hb : 1/4 ≤ b)
    (hT : 120 ≤ T) (hL : 0 < L) (hlt : L ≤ T) :
    π^2/(4*(b*T)^2) ≤ 1/L := by
  have ht : 0 < T := by linarith
  have hb' : 0 < b := by linarith
  have hp : π^2 ≤ 16 := by nlinarith [Real.pi_lt_four, Real.pi_pos]
  rw [div_le_div_iff₀ (by positivity) hL, one_mul]
  calc
    π^2 * L ≤ 16 * T := mul_le_mul hp hlt hL.le (by norm_num)
    _ ≤ 4 * (1/4*T)^2 := by nlinarith
    _ ≤ 4 * (b*T)^2 := by gcongr

private lemma primal (M H : ℝ) (hM : 0 < M) (hH : 0 < H) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, 0 < band T ∧ ∀ m y : ℝ,
    (1 - π^2/(4*(band T*T)^2))*(M/(band T*T)) ≤ m →
    0 < m ∧ (y*m ≤ π^2/(32*(band T*T)^2)*(M/(band T*T)) + H/T^4 →
      T^2*y ≤ π^2/8 + C/Real.log T) := by
  let p := π^2/8
  have hp : 0 < p := by unfold p; positivity
  let C := 2*(17*p + H/M)
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop (120:ℝ), UpperAux.large_log] with T hT hlog
  let L := Real.log T
  have ht : 0 < T := by linarith
  have hL : 120 ≤ L := hlog.1
  have hl : 0 < L := by linarith
  have hlt : L ≤ T := (Real.log_le_sub_one_of_pos ht).trans (by linarith)
  let x := 1/L
  let b := band T
  have hx : 0 < x := by unfold x; positivity
  have hx' : x ≤ 1/4 := by
    unfold x
    rw [div_le_iff₀ hl]
    linarith
  have he : b = 1/2 - x := by unfold b band x L; ring
  have hb : 1/4 ≤ b := by linarith
  have hb' : 0 < b := by linarith
  have hbx : b/T ≤ x := by
    calc
      _ ≤ 1/T := by gcongr; linarith
      _ ≤ 1/L := by gcongr
  let D := 1 - π^2/(4*(b*T)^2)
  have hd : 1-x ≤ D := sub_le_sub_left (mass_loss hb hT hl hlt) _
  have hd' : 1/2 ≤ D := by linarith
  have hdpos : 0 < D := by linarith
  have hu : π^2/(32*b^2) + (H/M)*(b/T) ≤ (p + C/L)*D := by
    calc
      _ ≤ p*(1+16*x) + (H/M)*x := by
        exact add_le_add (band_loss hx hb he) (mul_le_mul_of_nonneg_left hbx (by positivity))
      _ = p*(1-x) + (C*x)*(1/2) := by unfold C; ring
      _ ≤ p*D + (C*x)*D := add_le_add (mul_le_mul_of_nonneg_left hd hp.le)
        (mul_le_mul_of_nonneg_left hd' (by positivity))
      _ = _ := by unfold x; ring
  refine ⟨hb', fun m y hm => ?_⟩
  change D*(M/(b*T)) ≤ m at hm
  have hm' : 0 < m := lt_of_lt_of_le (mul_pos hdpos (by positivity)) hm
  refine ⟨hm', fun hy => (mul_le_mul_iff_left₀ hm').mp ?_⟩
  calc
    T^2 * y * m = T^2 * (y*m) := mul_assoc _ _ _
    _ ≤ T^2 * (π^2/(32*(b*T)^2)*(M/(b*T)) + H/T^4) :=
      mul_le_mul_of_nonneg_left hy (sq_nonneg T)
    _ = (π^2/(32*b^2) + (H/M)*(b/T)) * (M/(b*T)) := by field_simp
    _ ≤ (p+C/L) * D * (M/(b*T)) := mul_le_mul_of_nonneg_right hu (by positivity)
    _ = (p+C/L) * (D * (M/(b*T))) := mul_assoc _ _ _
    _ ≤ (p+C/L) * m := mul_le_mul_of_nonneg_left hm (by positivity)

theorem upper : ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∃ y ∈ levels T, y ≤ π^2/8 + C/Real.log T := by
  obtain ⟨C,hC,hs⟩ := UpperAux.spread
  obtain ⟨D,hD,hd⟩ := repair C hC
  obtain ⟨H,hH,hl⟩ := lift D hD
  have hM : 0 < (∫ x, K x) := mode.2.2.2.2.2.2.1
  obtain ⟨E,hE,hp⟩ := primal (∫ x, K x) H hM hH
  refine ⟨E,hE,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ),hs,hd,hp] with T ht hsT hdT htop
  have ht' : 0 < T := by linarith
  obtain ⟨hb,hbound⟩ := htop
  obtain ⟨hf,he,hn,hlo,hup⟩ := scale (band T*T) (mul_pos hb ht')
  obtain ⟨g,hg,hsym,habs,hkill⟩ := hdT _ hf he hsT
  have hpos := (hbound _ 0 hlo).1
  obtain ⟨k,hk,hc⟩ := hl T ht _ _ hf he hn hpos hg hsym habs hkill
  exact ⟨Y T k,⟨k,hk,rfl⟩,(hbound _ (cost k-1) hlo).2
    (hc.trans (add_le_add_left hup _))⟩

end StableZ
