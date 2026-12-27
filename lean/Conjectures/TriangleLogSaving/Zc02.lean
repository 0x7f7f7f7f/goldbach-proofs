import Conjectures.TriangleLogSaving.Zc02.Windows
import Conjectures.TriangleLogSaving.Zc02.Scale
import Conjectures.TriangleLogSaving.Zc02.Filler
import Conjectures.TriangleLogSaving.Zc02.Norm

/- The close-pair estimate sharpens lingfengalg's Pc04 analysis. The
   construction uses xiao-qiu-qiu's Zb01 window and lixiang90's analytic
   tools, with the separated layers from allezgavin's ZC01 work.
   The high-multiplicity part is removed by projection before synthesis. -/
open Filter ZDensityWindow

theorem Conjectures.TriangleLogSaving.Zc02 : (open MeasureTheory in
open scoped Classical in
RiemannHypothesis →
let rho := fun y : ℝ => (1/2:ℂ)+Complex.I*(y:ℂ)
let mu := fun y => analyticOrderNatAt riemannZeta (rho y)
let hit := fun y : ℝ => 0 < y ∧ riemannZeta (rho y) = 0
let J := fun (f : ℝ → ℝ) (y : ℝ) (j : ℕ) =>
  ∫ x : ℝ, (x:ℂ)^j * Complex.exp (Complex.I*(y*x:ℝ)) * f x
let kill := fun f y => 0 < mu y ∧ ∀ j : ℕ, j < mu y → J f y j = 0
let sym := fun f : ℝ → ℝ => ∀ x, f (-x) = f x
let prob := fun f : ℝ → ℝ =>
  (∀ x, 0 ≤ f x) ∧ Integrable f ∧ (∫ x : ℝ, f x) = 1
let win := fun (f : ℝ → ℝ) (w : ℝ) =>
  (∀ l : ℕ, ContDiff ℝ l f) ∧ sym f ∧ prob f ∧ ∀ x, w < 2*|x| → f x = 0
∃ C c T₀ : ℝ, 0 < C ∧ 0 < c ∧ 2 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
 ∃ U : Finset ℝ, c*T*Real.log T ≤ (U.card:ℝ) ∧
  ∀ g ∈ U, hit g ∧ T ≤ g ∧ g ≤ 2*T ∧ 0 < mu g ∧
   ∃ f, win f (C*Real.log T) ∧ c ≤ ‖J f g 0‖ ∧
     ∀ y, hit y → y ≤ 3*T → y ≠ g → kill f y) := by
  intro hrh rho mu hit J kill sym prob win
  obtain ⟨R,M,hR,hM,hw⟩ := windows hrh
  obtain ⟨B,hB,hs⟩ := scaled
  obtain ⟨T₀,_,hf⟩ := filler hrh
  have hR' : 0 < R := by linarith
  have hB' : 0 < B := by linarith
  let c := min (2/1000:ℝ) (1/(20*(R+1)*(B*M)))
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨A,hA⟩ := eventually_atTop.1 hw
  refine ⟨2000*(R+1),c,max 100 (max T₀ A),by positivity,hc,?_,?_⟩
  · exact le_trans (by norm_num : (2:ℝ) ≤ 100) (le_max_left ..)
  intro T ht
  have hh := (max_le_iff.mp ht).1
  have hht := max_le_iff.mp (max_le_iff.mp ht).2
  have hT : 0 < T := by linarith
  have hL : 1 ≤ Real.log T := by
    linarith [Real.log_three_gt_d9, Real.log_le_log (by norm_num : (0:ℝ)<3)
      (show 3 ≤ T by linarith)]
  have hL' : Real.log (3*T) ≤ 2*Real.log T := by
    rw [Real.log_mul (by norm_num) hT.ne']
    linarith [Real.log_le_log (by norm_num : (0:ℝ)<3) (show 3 ≤ T by linarith)]
  have hL₃ : 1 ≤ Real.log (3*T) := hL.trans (Real.log_le_log hT (by linarith))
  let b := 100*Real.log (3*T)
  have hb : 0 < b := by unfold b; linarith
  have hu : b ≤ 200*Real.log T := by unfold b; linarith
  have hr : Real.log (3*T)+8 ≤ b*(R+1) := by
    have := mul_le_mul_of_nonneg_left hR hb.le
    unfold b at *
    linarith
  obtain ⟨Z,G,hZ,hm,hcard,hg⟩ := hA T hht.2
  obtain ⟨q,hqs,hqt,hqe,hq₀,hq₁,hq₂,hq₃⟩ :=
    hf (3*T) (by linarith [hht.1]) (b*(R+1)) hr
  refine ⟨G, ?_, ?_⟩
  · refine le_trans ?_ hcard
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_left _ _) hT.le) (by linarith)
  intro g h
  obtain ⟨hgZ,hg₁,hg₂,hcan⟩ := hg g h
  have hz : ∀ y ∈ Z, 0 < y := fun y hy => ((hZ y).mp hy).1.1
  obtain ⟨r,hrs,hrt,hre,hrm,hrg,hrk⟩ :=
    hs g R M b Z hR'.le hM.le hb hz hgZ (hm g hgZ) hcan
  have hq y hy := hq₃ y ((hZ y).mp hy).1 ((hZ y).mp hy).2
  obtain ⟨f,hfs,hft,hfe,hfp,hfi,hfm,hfk,hfg⟩ :=
    normalize (by linarith : 1 ≤ b*(R+1)) (by positivity : 0 ≤ B*M/b)
      hrs hrt hre hrm hrg hrk hqs hqt hqe hq₀ hq₁ hq₂ hq hgZ (hm g hgZ)
  refine ⟨((hZ g).mp hgZ).1,hg₁,hg₂,hm g hgZ,f,⟨hfs,hft,⟨hfp,hfi,hfm⟩,?_⟩,?_,?_⟩
  · intro x hx
    apply hfe x
    linarith only [hx,mul_le_mul_of_nonneg_right hu (by linarith : 0 ≤ R + 1)]
  · refine (min_le_right _ _).trans (le_trans (le_of_eq ?_) hfg)
    field_simp
  · intro y hy hyT hyne
    have hyZ := (hZ y).mpr ⟨hy,hyT⟩
    exact ⟨hm y hyZ,hfk y (Finset.mem_erase.mpr ⟨hyne,hyZ⟩)⟩
