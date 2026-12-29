import Conjectures.LanglandsBridges.TenParameterContactChart.CritSlope

noncomputable section
open scoped Classical
open MvPolynomial
namespace TC.Crit

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

-- Isolate the linear argument over the test algebra. In particular z may
-- be a zero divisor, so it is carried in every equation until the last step.
private theorem point_aux (h l : I → S) (z : S) (H : A R) (M : Mat S)
    (V : N → S) (dx dy P : S) (dp : (I → S) → S)
    (W : (I → S) → N → S) (cx cy : (I → S) → S)
    (h2 : IsUnit (2 : S)) (hM : IsUnit M.det)
    (hval : aeval h H = (∑ i, ∑ j, M i j * V i * V j) + P)
    (hdt : ∀ w, dt h w H = slope M V dx dy (W w) (cx w) (cy w) + dp w)
    (hdp : ∀ w, Vertical w → dp w = 0)
    (hvel : ∀ (u : N → S) (x y : S), ∃ w, Vertical w ∧ (∀ j, W w j = u j) ∧ cx w = x ∧ cy w = y) :
    (aeval h H = 0 ∧ Stationary h H z ∧ z * dt h l H = 0) ↔
      aeval h H = 0 ∧ (∀ j, z * V j = 0) ∧ z * dx = 0 ∧ z * dy = 0 ∧
        z * dp l = 0 ∧ (IsUnit z → P = 0) := by
  have he : Stationary h H z ↔ ∀ u x y, z * slope M V dx dy u x y = 0 := by
    rw [stationary_iff]
    constructor
    · intro hs u x y
      obtain ⟨w,hw,hu,hx,hy⟩ := hvel u x y
      have ht := hs w hw
      rwa [hdt,hdp w hw,add_zero,funext hu,hx,hy] at ht
    intro hs w hw
    rw [hdt,hdp w hw,add_zero]
    exact hs _ _ _
  have hline := slope_iff M V dx dy z h2 hM
  constructor
  · rintro ⟨hh,hz,hl⟩
    have hs := he.mp hz
    obtain ⟨hu,hx,hy⟩ := hline.mp hs
    rw [hdt,mul_add,hs,zero_add] at hl
    refine ⟨hh,hu,hx,hy,hl,?_⟩
    intro hz'
    have hzero (j : N) : V j = 0 := hz'.mul_left_cancel (by rw [hu,mul_zero])
    rw [hval] at hh
    simpa [hzero] using hh
  rintro ⟨hh,hu,hx,hy,hl,_⟩
  have hs := hline.mpr ⟨hu,hx,hy⟩
  refine ⟨hh,he.mpr hs,?_⟩
  rw [hdt,mul_add,hs,hl,zero_add]

theorem point (h l : I → S) (z : S) (h2 : IsUnit (2 : S))
    {wt : I → ℕ} {H : A R} {f g : I → A R} (σ : Perm) (c : Fin 10 → Fin 128)
    (r s : R) (M : Mat R) (hf : weight wt f) (hg : weight wt g)
    (hM : IsUnit M.det) (hMs : M.transpose = M)
    (hfg : ∀ i, bind₁ f (g i) = X i ∧ bind₁ g (f i) = X i)
    (hH : H = quad M (tail f σ) + poly (C r) (C s) (pars f c) (first f σ) (second f σ)) :
    let Xv := aeval h (first f σ)
    let Yv := aeval h (second f σ)
    let V := fun j => aeval h (tail f σ j)
    let Q := fun j => aeval h (pars f c j)
    (aeval h H = 0 ∧ Stationary h H z ∧ z * dt h l H = 0) ↔
      aeval h H = 0 ∧ (∀ j, z * V j = 0) ∧
      z * Dx (algebraMap R S r) Q Xv Yv = 0 ∧
      z * Dy (algebraMap R S s) Q Xv Yv = 0 ∧
      z * poly 0 0 (fun j => dt h l (pars f c j)) Xv Yv = 0 ∧
      (IsUnit z → poly (algebraMap R S r) (algebraMap R S s) Q Xv Yv = 0) := by
  have hdet : IsUnit ((algebraMap R S).mapMatrix M).det := by
    rw [← RingHom.map_det]
    exact hM.map _
  let dp := fun w => poly 0 0 (fun j => dt h w (pars f c j))
    (aeval h (first f σ)) (aeval h (second f σ))
  dsimp only
  refine point_aux h l z H _ _ _ _ _ dp (fun w i => dt h w (tail f σ i))
    (fun w => dt h w (first f σ)) (fun w => dt h w (second f σ)) h2 hdet ?_
    (fun w => dt_split h w M hMs _ r s _ _ _ hH) ?_ (lift_coords h hg hfg σ)
  · rw [hH]
    simp [quad,poly]
  intro w hw
  have he (j : Fin 10) : dt h w (pars f c j) = 0 := fixed_dt h w hf hw _
  simp [dp,poly,he]

end TC.Crit
