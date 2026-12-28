import Conjectures.TriangleLogSaving.Rv01.CSpec
import Conjectures.TriangleLogSaving.Rv01.CDiff

noncomputable section
namespace TriangleRv01.Low
open Osc
variable {c : Case} {e : Setup c} {d : Room c} {x : Point c} {j : ℕ}

def center (c : Case) (j : ℕ) := peak c.t (c.E/c.K) j
def width (c : Case) := c.E/c.K*c.H
def rate (c : Case) := c.L/c.H

lemma frequency (h : Stock d) : rate c ≤ c.b.w 3000000 := by
  refine (div_le_iff₀ d.H_pos).mpr (d.legal.cap.trans ?_)
  rw [sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (c.b.mul_le (h.fund.toRich.num (by norm_num)) d.legal.scale.le d.H_pos.le
      (by decide)) d.H_pos.le

lemma Setup.Fit.hall (h : e.Fit d x) (hs : Stock d) (sv : c.SieveLaw)
    (hj : j < c.K) (hc : e.center = Low.center c j) :
    Rising.Hall (h.spec hs sv) c.b (width c) (Low.rate c) := by
  have p := e.legal.time
  have hr := h.armed hs sv
  have ht := mul_le_mul_of_nonneg_right p.dy p.hp.le
  have hl : c.b.w 2300000 ≤ width c :=
    (c.b.le (show 2300000 ≤ 2400000 by decide)).trans
      (d.legal.scale.ge.trans (le_mul_of_one_le_left p.hp.le (by linarith [p.dx])))
  refine ⟨hr,hs.fund,hs.reserve e sv,hl,ht,p.view.freq,frequency hs,?_⟩
  intro i hi u hu
  have hy (w : ℂ) (hw : w ∈ tile (i+u) 4) : Site c.K e.center w := by
    refine p.site (hc.symm ▸ p.peak_inside hj) ?_ hw.2
    have hw' := hw.1
    have hx : |w.re| ≤ |w.re-(i+u)|+|(i:ℝ)+u| := by
      simpa only [sub_add_cancel] using abs_add_le (w.re-(i+u)) (i+u)
    have hb : width c ≤ 16 * Real.log c.K := ht
    linarith only [hx,hw',hb,hu,indices_bound hi,abs_add_le (i:ℝ) u,p.log]
  exact ⟨⟨⟨p.large,p.log,fun w hw => (hy w hw).touch⟩,hy⟩,hy,hr,hs.fund,hs.reserve e sv⟩

lemma score_window (c : Case) (j : ℕ) (f : ℂ → ℂ) :
    c.score j f = oneWindow c.t c.E (c.E/c.K) c.L (center c j) f := rfl

end TriangleRv01.Low
