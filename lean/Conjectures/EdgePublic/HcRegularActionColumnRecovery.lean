import Conjectures.EdgePublic.HcRegularActionColumnRecovery.Dim
import Conjectures.EdgePublic.HcRegularActionColumnRecovery.ErrorBound
import Conjectures.EdgePublic.HcRegularActionColumnRecovery.Fourier
import Conjectures.EdgePublic.HcRegularActionColumnRecovery.Fusion
import Conjectures.EdgePublic.HcRegularActionColumnRecovery.Proj
import Conjectures.EdgePublic.HcRegularActionColumnRecovery.Round

theorem Conjectures.EdgePublic.HcRegularActionColumnRecovery : (by
  classical
  exact ((∀ (A C J : Type) [Fintype A] [Fintype C] [DecidableEq A] [DecidableEq C]
      [DecidableEq J] (e : A) (o : C) (dual : A → A) (d : A → ℕ) (w : C → ℕ)
      (χ : A → C → ℂ) (T : A → A → A → ℕ) (M : A → J → J →₀ ℕ),
      let N := ∑ c, w c
      Fintype.card A = Fintype.card C → w o = 1 → (∀ c, 0 < w c) →
      (∀ a, 0 < d a) → (∀ c, χ e c = 1) → (∀ a, χ a o = d a) →
      (∀ a c, χ (dual a) c = star (χ a c)) →
      (∀ a b, (∑ c, (w c : ℂ) * χ a c * star (χ b c)) =
        if a = b then (N : ℂ) else 0) →
      (∀ a b c, χ a c * χ b c = ∑ u, (T a b u : ℂ) * χ u c) →
      (∀ i, M e i = Finsupp.single i 1) →
      (∀ a i j, M (dual a) j i = M a i j) →
      (∀ a b i j, (M b i).sum (fun k n => n*M a k j) =
        ∑ u, T a b u*M u i j) →
      ∀ (i : J) (v b : A → ℕ) (D m : ℕ) (r : ℝ),
      let t := fun c => ∑ a, (v a : ℂ) * χ a c
      let F := fun j k => ∑ a, d a*M a k j
      let B := fun j k => ∑ a, b a*M a k j
      let K := Finset.univ.biUnion (fun a => (M a i).support)
      0 < D → t o = D → 0 ≤ r → r < 1 →
      (∀ c, c ≠ o → ‖t c‖ ≤ D*r) → 1 ≤ m → (N:ℝ)*r^m < 1/2 →
      (∀ c, t c ^ m = ∑ a, (b a : ℂ) * χ a c) →
      let R := fun a => Matrix.of fun j k : ↥K => (M a k.val j.val : ℂ)
      let FM := Matrix.of fun j k : ↥K => (F j.val k.val : ℂ)
      let BM := Matrix.of fun j k : ↥K => (B j.val k.val : ℂ)
      let L := fun f : C → ℂ => ∑ a,
        ((∑ c, (w c : ℂ) * f c * star (χ a c)) / N) • R a
      let P := fun c => L (fun u => if u = c then 1 else 0)
      let E := (((N:ℂ) / (D:ℂ)^m) • BM) - FM
      i ∈ K ∧ (∀ j, j ∈ K ↔ 0 < F j i) ∧
      (∀ a u, (∑ h, d h*T a h u) = d a*d u) ∧
      (∀ a k, k ∈ K → ∀ j, 0 < M a k j → j ∈ K) ∧
      (∀ a, L (χ a) = R a) ∧ L 1 = 1 ∧
      (∀ f g, L (f+g) = L f + L g ∧ L (f*g) = L f * L g) ∧
      (∀ z : ℂ, ∀ f, L (z • f) = z • L f) ∧
      (∀ f, L (star f) = (L f).conjTranspose) ∧
      (∑ c, P c) = 1 ∧
      (∀ c, (P c).conjTranspose = P c ∧
        ∀ h, P c * P h = if c = h then P c else 0) ∧
      P o = (N:ℂ)⁻¹ • FM ∧ L (fun c => t c ^ m) = BM ∧
      (∀ x : ↥K → ℂ, (∑ j, ‖(E.mulVec x) j‖^2) ≤
        ((N:ℝ)*r^m)^2 * ∑ j, ‖x j‖^2) ∧
      let δ := 1/2 - (N:ℝ)*r^m
      0 < δ ∧ ∀ j : J, let y := (N:ℝ)/(D:ℝ)^m * B j i
        |y-F j i| ≤ 1/2 - δ ∧
        ∀ z : ℤ, (|y-z| < 1/2 ↔ z = (F j i:ℤ))) ∧
    ∀ (H : Type) [AddCommGroup H] [Fintype H] [DecidableEq H],
      let act := fun a : H => Option.map (fun k => a+k)
      let reg := fun j i : Option H => ∑ a : H, if act a i = j then 1 else (0:ℕ)
      (∀ i, act 0 i = i) ∧ (∀ a b i, act (a+b) i = act a (act b i)) ∧
      reg (some 0) (some 0) = 1 ∧
      (∀ k, 0 < reg (some k) (some 0)) ∧ reg none (some 0) = 0)) := by
  classical
  refine ⟨?_, Reg.finalPart⟩
  intro A C J _ _ _ _ _ e o dual d w χ T M N hcard hwo hw hd he hdeg hstar ho ht hMe hMs hM
    i v b D m r t F B K hD hto hr _ htc _ hlt hpow R FM BM L P E
  have hN : 0 < N := Finset.sum_pos (fun c _ => hw c) ⟨o,Finset.mem_univ o⟩
  obtain ⟨hi,hK,hsupp,hRe,hRs,hRm⟩ := Reg.fusion e dual d T M hd hMe hMs hM i
  have hdim := Reg.dim o dual d N w χ T hN hdeg hstar ho ht
  obtain ⟨hchi,hl1,hop,hsm,hst⟩ := Reg.fourier e dual N w χ T R hcard hN he hstar ho ht hRe hRs hRm
  obtain ⟨hP,hp⟩ := Reg.basic L hl1 hop hsm hst
  obtain ⟨hF,hB⟩ := Reg.mat o N w d b χ
    (fun a (k j : ↥K) => M a k.val j.val) (fun c => t c ^ m)
    hwo hdeg hpow hchi (fun g h => (hop g h).1) hsm
  have hE := Reg.estimate L o t N D m r FM BM hl1 hop hsm hst hN hD hto hr htc hF hB
  refine ⟨hi,hK,hdim,hsupp,hchi,hl1,hop,hsm,hst,hP,hp,hF,hB,hE,?_⟩
  apply Reg.rounding K i F B N D m r hi hr hlt _ hE
  intro j hj
  have h0 (a) : M a i j = 0 := by
    by_contra h
    exact hj (Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,Finsupp.mem_support_iff.mpr h⟩)
  simp [B,F,h0]
