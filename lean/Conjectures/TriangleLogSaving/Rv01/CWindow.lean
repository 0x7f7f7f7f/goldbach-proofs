import Conjectures.TriangleLogSaving.Rv01.CPane

noncomputable section
namespace TriangleRv01.Low
open Osc Finset Complex
open PrimeRows (X)
open scoped Classical
variable {c : Case} {e : Setup c} {d : Room c} {x : Point c} {j : ℕ}

lemma cleared {T l a u : ℝ} {G F : ℂ → ℂ} (he : Clear T l a u)
    (hz : zeros (slab T l) G = zeros (slab T l) F)
    (ho : ∀ z ∈ slab T l, analyticOrderNatAt G z = analyticOrderNatAt F z)
    (hg : (zeros (slab T l) G).Finite) (hf : (zeros (slab T l) F).Finite) (f : ℂ → ℂ) :
    trace F (screen a u f) hf.toFinset = trace G f hg.toFinset := by
  have hm : hf.toFinset = hg.toFinset := by
    ext z
    rw [hf.mem_toFinset,hg.mem_toFinset,hz]
  refine sum_congr hm fun z hz' => ?_
  have hu := (hg.mem_toFinset.mp hz').1
  rw [ho _ hu,screen,ite_eq_left (he _ hu)]

lemma window_equal {t E L D u h : ℝ} {G F : ℂ → ℂ}
    (hv : View h E D L) (he : Clear (D*h) (L/h) (slopeAt h E) (shiftAt t E u))
    (hr : (roots t E L F).Finite)
    (hz : zeros (slab (D*h) (L/h)) G = zeros (slab (D*h) (L/h)) (F ∘ chart h u))
    (ho : ∀ z ∈ slab (D*h) (L/h), analyticOrderNatAt G z =
      analyticOrderNatAt F (chart h u z))
    (hg : (zeros (slab (D*h) (L/h)) G).Finite) :
    oneWindow t E D L u F =
      ‖trace G (window (D*h) (L/h)) hg.toFinset‖^2 -
      (trace G (fun z => (squareWindow (D*h) (L/h) z:ℂ)) hg.toFinset).re := by
  have hf : (zeros (slab (D*h) (L/h)) (F ∘ chart h u)).Finite := hz ▸ hg
  have hm := cleared he hz (fun z hs => (ho z hs).trans (chart_ord hv.pos F z).symm) hg hf
  rw [hv.one_eq hr hf,hm,hm]

lemma Setup.Fit.window (h : e.Fit d x) (hs : Stock d) (sv : c.SieveLaw)
    (hj : c.inside j) (hc : e.center = Low.center c j) (y : X c.K) :
    c.score j (c.wave e.q e.twist e.α (e.freeze x y)) =
      (h.spec hs sv).bill (width c) (Low.rate c) y := by
  have p := e.legal.time
  obtain ⟨hj,hk⟩ := hj
  have hh := h.hall hs sv (j:=j) (by omega) hc
  have ht := p.clear hj (by omega)
  change Clear (width c) (Low.rate c) (Osc.slopeAt c.H c.E)
    (shiftAt c.t c.E (Low.center c j)) at ht
  have hr : (roots c.t c.E c.L (c.wave e.q e.twist e.α (e.freeze x y))).Finite :=
    (e.field_finite x y p.comp (fun _ hz => (p.wall hz).inner.zone)).subset fun _ hz =>
      ⟨Pane.roots_mem hz,hz.2.2.2⟩
  rw [score_window,← hc,Rising.Spec.bill,score,hh.wave_eq,hh.diag_eq]
  rw [← hc] at ht
  exact window_equal p.view ht hr (e.zeros_eq x y d _) (fun z hz => e.order_eq x y d
    (hh.inside hz)) (hh.slab_finite y)

end TriangleRv01.Low
