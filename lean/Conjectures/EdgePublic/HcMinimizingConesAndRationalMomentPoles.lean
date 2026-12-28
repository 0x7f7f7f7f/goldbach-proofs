import Conjectures.EdgePublic.HcMinimizingConesAndRationalMomentPoles.Compare
import Conjectures.EdgePublic.HcMinimizingConesAndRationalMomentPoles.Moments
import Conjectures.EdgePublic.HcMinimizingConesAndRationalMomentPoles.Layer
import Conjectures.EdgePublic.HcMinimizingConesAndRationalMomentPoles.Special
import Conjectures.EdgePublic.HcMinimizingConesAndRationalMomentPoles.Geometry
import Conjectures.EdgePublic.HcMinimizingConesAndRationalMomentPoles.Pole
import Conjectures.EdgePublic.HcMinimizingConesAndRationalMomentPoles.ChangeVar

theorem Conjectures.EdgePublic.HcMinimizingConesAndRationalMomentPoles : (by
  classical
  exact (∀ (r p q K D : ℕ), 2 ≤ p → 2 ≤ q → 0 < K → 0 < D →
    ∀ (w : Fin r → ℕ), (∃ i, 0 < w i) →
    let X := fun (n : Fin r → ℕ) (i : Fin r) => (n i : ℝ)
    let Q := {x : Fin r → ℝ | ∀ i, 0 ≤ x i}
    let L := fun x : Fin r → ℝ => (∑ i, (w i : ℝ) * x i) / D
    let B := fun (x : Fin r → ℝ) (u : Fin r × Fin K) => x u.1 / (p:ℝ)^u.2.val
    let face := fun n : Fin r → ℕ => ∀ i, w i = 0 → n i = 0
    ∀ H : (Fin r → ℝ) → ℝ, ContinuousOn H Q →
    (∀ x ∈ Q, x ≠ 0 → 0 < H x) →
    (∀ x ∈ Q, ∃ v : Fin r → ℚ, ∀ y ∈ Q,
       (∀ i j, B x i ≤ B x j → B y i ≤ B y j) →
       H y = ∑ i, (v i : ℝ)*y i) →
    ∀ (m : (Fin r → ℕ) → ℤ) (μ : (Fin r → ℕ) → ℝ),
    m 0 = 0 → (∀ n, 0 ≤ μ n) → HasSum μ 1 →
    let V := fun n : Fin r → ℕ =>
      ((List.range (Finset.univ.sup n)).map (fun t => m (fun i =>
       ((List.range K).filter (fun a => decide ((t+1) * p^a < n i))).length))).sum
    let tail := fun n : Fin r → ℕ => ∑' y, if n ≤ y then μ y else 0
    (∀ n, tail n = (q : ℝ) ^ (-V n)) →
    (∃ C : ℝ, 0 ≤ C ∧ ∀ n, |(V n : ℝ) - H (X n)| ≤ C) →
    ∀ c : ℚ, 0 < c →
    (∀ x ∈ Q, (c : ℝ) * L x ≤ H x) →
    (∃ x ∈ Q, L x = 1 ∧ H x = (c : ℝ)) →
    let comb := fun {k : ℕ} (u : Fin k → Fin r → ℕ) (z : Fin k → ℝ) i =>
      ∑ j, z j * X (u j) i
    let flat := fun {k : ℕ} (u : Fin k → Fin r → ℕ) =>
      (∀ j, face (u j)) ∧ Function.Injective (comb u) ∧
      ∀ z : Fin k → ℝ, (∀ j, 0 ≤ z j) →
        H (comb u z) = (c : ℝ) * L (comb u z)
    let moment := fun (s : ℝ) (n : Fin r → ℕ) => μ n * (q : ℝ) ^ (s * L (X n))
    let R := (q : ℝ) ^ ((c : ℝ) / D)
    let mono := fun (z : Fin r → ℝ) (n : Fin r → ℕ) => ∏ i, (z i)^(n i)
    let poly := fun (S : Finset (Fin r → ℕ)) (b : (Fin r → ℕ) → ℚ) z =>
      ∑ n ∈ S, (b n : ℝ) * mono z n
    let univ := fun (d : ℕ) (b : ℕ → ℝ) (t : ℝ) =>
      ∑ i ∈ Finset.range d, b i * t^i
    ∃ a : ℕ, 0 < a ∧
    (∃ u : Fin a → Fin r → ℕ, flat u) ∧
    (∀ (k : ℕ) (u : Fin k → Fin r → ℕ), flat u → k ≤ a) ∧
    (∃ (b : ℕ) (k : Fin b → ℕ) (v : (j : Fin b) → Fin (k j) → Fin r → ℕ)
        (P : Fin b → Finset (Fin r → ℕ)),
      (∀ j, Function.Injective (comb (v j)) ∧ (∀ l, face (v j l)) ∧
        (∀ z : Fin (k j) → ℝ, (∀ l, 0 ≤ z l) →
          H (comb (v j) z) = ∑ l, z l * H (X (v j l))) ∧
        (∀ n, n ∈ P j ↔ (∃ z : Fin (k j) → ℝ,
          (∀ l, 0 ≤ z l ∧ z l < 1) ∧ X n = comb (v j) z))) ∧
      ∀ n, face n → ∃ j, ∃ e ∈ P j, ∃ z : Fin (k j) → ℕ,
        ∀ i, n i = e i + ∑ l, z l * v j l i) ∧
    (∃ C δ : ℝ, 1 ≤ C ∧ 0 < δ ∧ ∀ s : ℝ, (c:ℝ)-δ < s → s < (c:ℝ) →
      Summable (moment s) ∧
      ((∑' n, moment s n) * ((c:ℝ)-s)^a ≤ C) ∧
      1 ≤ C * (∑' n, moment s n) * ((c:ℝ)-s)^a) ∧
    (∀ n, μ n = ∑ A : Finset (Fin r), (-1 : ℝ)^A.card *
      tail (fun i => n i + if i ∈ A then 1 else 0)) ∧
    (∃ (S T : Finset (Fin r → ℕ)) (u v : (Fin r → ℕ) → ℚ),
      poly T v 0 ≠ 0 ∧ ∀ z : Fin r → ℝ, (∀ i, |z i| < 1) →
        Summable (fun n => μ n * mono z n) ∧
        poly T v z * (∑' n, μ n * mono z n) = poly S u z) ∧
    (∃ (d e f : ℕ) (u v : ℕ → ℚ) (B' : ℕ → ℝ),
      let U := univ d (fun i => (u i : ℝ))
      let W := univ e (fun i => (v i : ℝ))
      U R ≠ 0 ∧ univ f B' R ≠ 0 ∧
      (∀ t, W t = (R-t)^a * univ f B' t) ∧
      ∀ t : ℝ, 0 ≤ t → t < R →
        W t ≠ 0 ∧ HasSum (fun n => μ n * t^(∑ i, w i * n i)) (U t / W t)))) := by
  classical
  intro r p q K D hp hq hK hD w hw X Q L B face H hH hpos hpiece m μ hm hn hs V tail ht he
    c hc hmin hhit comb flat moment R mono poly univ
  obtain ⟨hmon,hcmp⟩ := ConeGF.compareT hq (p:=p) (K:=K) (H:=H) hpiece μ m hn hs ht he
  obtain ⟨hcov,a,ha,hflat,hmax⟩ :=
    ConeGF.geometry r p K D hp hK hD w H c hw hH hpos hpiece hmon hc hmin hhit
  have hbounds := ConeGF.moments r q D hq hD w H μ c hn hs hc hmin hcmp hcov a ha hflat hmax
  obtain ⟨hinv,hlaw⟩ := ConeGF.layer r p K q hp hK hq H hpiece m μ hm hn hs ht he
  obtain ⟨P,T,hgen⟩ := ConeGF.rational_series hp hK hlaw
  refine ⟨a,ha,hflat,hmax,hcov,hbounds,hinv,?_,?_⟩
  · refine ⟨P.coeff.support,T.coeff.support,P.coeff,T.coeff,?_,?_⟩
    · have h0 := ConeGF.unit_ok (H:=H) hq hpos hn hs 0 (by simp)
      have h := (hgen _ h0).1
      rw [ConeGF.ev_poly] at h
      exact h
    intro z hz
    have h0 := ConeGF.unit_ok (H:=H) hq hpos hn hs z hz
    have h := (hgen z h0).2
    rw [ConeGF.ev_poly, ConeGF.ev_poly] at h
    exact ⟨h0.1,h⟩
  obtain ⟨hsum,hub⟩ := ConeGF.changevar r D q a w μ c hD hq hc hn hs hbounds
  obtain ⟨U,W,hUW⟩ :=
    ConeGF.spec_rat (H:=H) (w:=w) (D:=D) (c:=c) hq hpos hmin hgen hsum
  have hR : 0 < R := by unfold R; positivity
  obtain ⟨d,e,f,u,v,y,hu,hy,hwy,hval⟩ := ConeGF.pole a R
    (fun t => ∑' n, μ n * t^(ConeGF.wt w n)) U W ha hR hUW hub
  refine ⟨d,e,f,u,v,y,hu,hy,hwy,fun t h0 hlt => ?_⟩
  exact ⟨(hval t h0 hlt).1, (hsum t h0 hlt).hasSum_iff.mpr (hval t h0 hlt).2⟩
