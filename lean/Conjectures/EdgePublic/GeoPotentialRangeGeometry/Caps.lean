import Conjectures.EdgePublic.GeoPotentialRangeGeometry.CapBounds
import Conjectures.EdgePublic.GeoPotentialRangeGeometry.RayBounds

noncomputable section
open Finset Filter Topology
namespace PotentialRange
variable {d N : ℕ} {s l u h L a : ℝ} {x : Fin N → Point d} {o z y : Point d}

/-- Weighted estimates at every center from a single anchor. -/
theorem global_general (hd : 2 ≤ d) (hs : -2 < s) (hsd : s < (d:ℝ))
    (hl : 0 < l) (hu : 0 < u) : GlobalEstimate d s l u := by
  let m := d+4
  have hm : 3 ≤ m := by unfold m; omega
  have hm₁ : 1 ≤ m := by omega
  have hq : (d:ℝ) + 1 < s + (m:ℝ) := by unfold m; push_cast; linarith
  obtain ⟨ε,C,hε,hε1,hC,interp⟩ := rayInterpolate hm
  let L := 4/ε
  have hεL : 4 ≤ ε*L := by unfold L; rw [mul_div_cancel₀ _ hε.ne']
  have hL : 2 ≤ L := (le_div_iff₀ hε).mpr (by linarith)
  have hL₁ : 1 ≤ L := by linarith
  have hL₀ : 0 < L := by linarith
  obtain ⟨J,hJ,der⟩ := ray_derivatives hm₁ (ray_kernel d s m hm₁)
    (shell_bound hu hq) hL₁
  obtain ⟨E,hE,shift⟩ := ray_change (d := d) s hu hL₁
  obtain ⟨H,hH,site⟩ := anchor_samples hsd hL hl hu
  let D := E/16+C*J+H
  let M₀ := 4*D/3
  have hD : 0 < D := by unfold D; positivity
  have hm₀ : 0 < M₀ := by unfold M₀; positivity
  let V := M₀+2*C*(4*M₀+E+J)
  refine ⟨1/(34*L), L, V, by positivity, hL₁, by unfold V; positivity, ?_⟩
  intro n X r b p _ hx hc hsmall hb ha
  have hr := hc.1
  have hsz : 34*L*r ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < 34*L)).mp hsmall
  have hr₂ : 2*r ≤ 1 := by nlinarith
  have hcut := hsz.trans (by norm_num : (1:ℝ) ≤ 2)
  let W := budget s r L d n b
  let F := rayField s r L p X
  have hw (z : Point d) : 0 < W z := budget_pos s hL₁ hc b z
  have hw' (z : Point d) : (n:ℝ)*r^d ≤ W z := base_le_budget s hL₁ hr b z
  have control (M : ℝ) (hM : 0 ≤ M)
      (hbnd : ∀ z, sphere z → |F z z| ≤ M*W z) (z : Point d) (hz : sphere z)
      (v : Point d) (hv : dot z v = 0) (hv' : dot v v ≤ 1) :=
    interp (curve s r L p X z v) ((4*M+E)*W z) (J*W z)
      (mul_nonneg (by positivity) (hw z).le) (mul_nonneg hJ.le (hw z).le)
      (fun t ht => (der hc hx.1.1 z v hz hv hv' p t ht).1)
      (fun t ht =>
        have hzy := inner_ray hr hL₁ hz hv hv' ht
        transported_value hE hM hs hL₁ hc hzy (shift hc hcut p z _ hz hzy)
          (hbnd _ (ray_sphere hz hv _)))
      (fun t ht => (der hc hx.1.1 z v hz hv hv' p t ht).2.trans
        (mul_le_mul_of_nonneg_left (hw' z) hJ.le))
  have measure (M : ℝ) (hM : 0 ≤ M)
      (hbnd : ∀ z, sphere z → |F z z| ≤ M*W z) (z : Point d) (hz : sphere z)
      (y : Point d) (hy : sphere y) (hyz : chord z y / r ≤ 2) :=
    ray_capture (s := s) (a := p) (x := X) (C := C)
      (A := (4*M+E)*W z) (B := J*W z)
      hε1 hL₁ hεL hr hr₂ hC (mul_nonneg (by positivity) (hw z).le)
      (mul_nonneg hJ.le (hw z).le) hz hy hyz (fun v hv hv' => by
        have hray := control M hM hbnd z hz v hv hv'
        exact ⟨hray.1,hray.2.1⟩)
  have bound : ∀ z, sphere z → |F z z| ≤ M₀*W z := by
    refine weighted_contraction (S := {z | sphere z}) (w := W) (f := fun z => F z z)
      (B := D) ⟨b,hb⟩ (fun z _ => hc.2.2.1.trans (hw' z))
      (ray_majorant s p hL₁ hr hx.1.1) ?_
    intro M hM hbnd z hz
    obtain ⟨hupp,hlow⟩ := site hx.1.1 hc hcut ha hz
    have h := two_witnesses (g := F z) hupp hlow
      (fun y hy hyz => (measure M hM hbnd z hz y hy hyz).1)
    change |F z z| ≤ ((4*M+E)*W z)/16 + C*(J*W z) + H*W z at h
    refine h.trans_eq ?_
    unfold D
    ring
  intro z hz
  have hV : M₀ ≤ V := by unfold V; exact le_add_of_nonneg_right (by positivity)
  refine ⟨(bound z hz).trans (mul_le_mul_of_nonneg_right hV (hw z).le),?_,?_⟩
  · intro y hy ht
    have h := (measure M₀ hm₀.le bound z hz y hy (ht.trans (by norm_num))).2
    have hq' := div_nonneg (chord_nn z y) hr.le
    refine h.trans ?_
    change _ ≤ V * W z * (chord z y / r)
    apply mul_le_mul_of_nonneg_right _ hq'
    unfold V
    linarith only [mul_nonneg hm₀.le (hw z).le]
  · intro v hv hv'
    refine (control M₀ hm₀.le bound z hz v hv hv').2.2.trans ?_
    change _ ≤ V * W z
    have hd' : 0 ≤ C * ((4*M₀+E)*W z+J*W z) := by have := hw z; positivity
    unfold V
    linarith only [hd', mul_nonneg hm₀.le (hw z).le]

theorem cap_transport (hd : 2 ≤ d) (hs : -2 < s) (hsd : s < (d:ℝ))
    (hl : 0 < l) (hu : 0 < u) : CapTransport d s l u := by
  obtain ⟨h₀,R,C,hh,hr,hc,H⟩ := global_general hd hs hsd hl hu
  refine ⟨h₀,R,C,hh,hr,hc,?_⟩
  intro n X h o a hn hx hz hi ho ha z hzz
  obtain ⟨hvalue,hmove,_⟩ := H hn hx hz hi ho ha z hzz
  exact ⟨hvalue,hmove⟩

end PotentialRange
end
