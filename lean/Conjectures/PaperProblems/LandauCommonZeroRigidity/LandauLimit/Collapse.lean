import Conjectures.PaperProblems.LandauCommonZeroRigidity.LandauLimit.Jet
import Conjectures.PaperProblems.LandauCommonZeroRigidity.LandauLimit.Scaling

/-! The affine change of variables and limiting jet together collapse every
outer face to a single distinct root. -/
noncomputable section
namespace LandauScale

open Polynomial ConfluentJet Filter Topology

variable {P : BiPoly} {f : ℂ → ℂ} {q N r L : ℕ} {α : ℂ}

lemma low_dvd {p : ℂ[X]} {d : ℕ} (hp : p.natDegree ≤ d) (hd : p.coeff d ≠ 0) :
    mono (low p d) ∣ p := by
  refine ⟨C (p.coeff d), ?_⟩
  rw [mono, normalization hp hd, mul_right_comm, ← C_mul, inv_mul_cancel₀ hd, C_1, one_mul]

lemma low_root {p : ℂ[X]} {d : ℕ} (hp : p.natDegree ≤ d) (hd : p.coeff d ≠ 0)
    {x : ℂ} (hx : p.eval x = 0) : (mono (low p d)).eval x = 0 := by
  rw [mono, normalization hp hd, eval_mul, hx, mul_zero]

lemma compose_factor {p g : ℂ[X]} (h : p ∣ g) (s : ℂ[X]) :
    p.comp s ∣ g.comp s := by
  obtain ⟨Q,rfl⟩ := h
  rw [mul_comp]
  exact dvd_mul_right _ _

lemma low_divisor {m : ℂ[X]} (hm : m.natDegree ≤ 1)
    (he : (P.comp (C m + X)).natDegree = P.natDegree)
    (hw : Within (P.comp (C m + X)) N r L)
    (hp : ∀ w : ℂ, P.leadingCoeff.eval w ≠ 0 →
      P.map (evalRingHom w) ∣ magnetic α q f w)
    {a : ℂ} (ha : a ≠ 0) {z : ℂ}
    (hz : (localPoly (P.comp (C m + X)) N r L α (m.coeff 1) a z).coeff P.natDegree ≠ 0) :
    mono (low (localPoly (P.comp (C m + X)) N r L α (m.coeff 1) a z) P.natDegree) ∣
      (magnetic α q f (a⁻¹^N + (α * a⁻¹^r)⁻¹ * z)).comp (C (m.eval (a⁻¹^N)) + C (a⁻¹^r) * X) := by
  refine (low_dvd (p:=localPoly (P.comp (C m + X)) N r L α (m.coeff 1) a z)
    ((deg_chart _ _ _ _ _ _ _).trans he.le) hz).trans ?_
  rw [local_eq hm ha hw] at hz ⊢
  have reg := regular_fiber P _ _ _ _ _ rfl hz
  apply dvd_trans _ (compose_factor (hp _ reg) _)
  refine ⟨C (a^L)⁻¹, ?_⟩
  rw [mul_right_comm, ← C_mul, mul_inv_cancel₀ (pow_ne_zero _ ha), C_1, one_mul]

/-- The top weighted face of a persistent divisor, after any admissible
recentering, has exactly one distinct zero. The base function may grow
arbitrarily fast. No global choice of holomorphic roots is required. -/
theorem collapse (hq : 0 < q) (hα : α ≠ 0) (hf : Differentiable ℂ f) (hn : f ≠ 0)
    (hd : 0 < P.natDegree)
    (hp : ∀ w : ℂ, P.leadingCoeff.eval w ≠ 0 →
      P.map (evalRingHom w) ∣ magnetic α q f w) :
    ∀ (m : ℂ[X]) (N r : ℕ), m.natDegree ≤ 1 → 0 < N →
      (0 < r ∨ m.coeff 1 = 0) →
      let J := P.comp (C m + X)
      J.natDegree = P.natDegree →
      let L := N * J.leadingCoeff.natDegree + r * J.natDegree
      Within J N r L → ∃ b : ℂ, ∀ x : ℂ, (face J N r L).eval x = 0 → x = b := by
  intro m N r hm hN hr J he L hw
  let H := face J N r L
  let R := localPoly J N r L α (m.coeff 1)
  have hH : H.natDegree = P.natDegree := (top_on_face hw hN).1.trans he
  have hd' : 0 < H.natDegree := hH ▸ hd
  have hH0 : H ≠ 0 := by intro e; simp [e] at hd'
  have hc : H.coeff P.natDegree ≠ 0 := by
    rw [← hH, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hH0
  obtain ⟨a,V,hV,h0,ha,hf0,hreg,hsm,hlim⟩ := family (α:=α) hN hr hc hf hn
  have huniq := blowup_roots hq hf hα
    (fun n => (a n)⁻¹^N) (fun n => m.eval ((a n)⁻¹^N)) (fun n => (a n)⁻¹^r)
    (fun n => pow_ne_zero _ (inv_ne_zero (ha n))) hf0 hV h0
    (fun n z => low (R (a n) z) P.natDegree) (low H P.natDegree) hsm hlim
    (fun n => (hV.eventually_mem h0).mono fun z hz =>
      low_divisor (P:=P) hm he hw hp (ha n) (hreg n z hz))
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_root H (by
    rw [degree_eq_natDegree hH0]
    exact_mod_cast hd'.ne')
  exact ⟨b, fun x hx => huniq x b (low_root hH.le hc hx) (low_root hH.le hc hb)⟩

end LandauScale
end
