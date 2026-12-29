import Conjectures.Liuxiv.EisensteinChannelResidue.Wave
import Conjectures.Liuxiv.EisensteinChannelResidue.Range
import Conjectures.Liuxiv.EisensteinChannelResidue.Invert
import Conjectures.Liuxiv.EisensteinChannelResidue.Analytic
import Conjectures.Liuxiv.EisensteinChannelResidue.Proj
import Conjectures.Liuxiv.EisensteinChannelResidue.Factor
import Conjectures.Liuxiv.EisensteinChannelResidue.Identity

theorem Conjectures.Liuxiv.EisensteinChannelResidue : (∀ (m d : ℕ) (H : Matrix (Fin m) (Fin m) ℂ) (C : Matrix (Fin m) (Fin d) ℂ),
    H.conjTranspose = H →
    (∀ (u : Fin m → ℂ) (x : ℂ), H.mulVec u = x • u → C.conjTranspose.mulVec u = 0 → u = 0) →
    let L := fun z : ℂ => z + z⁻¹
    let K := fun z : ℂ => L z • (1 : Matrix (Fin m) (Fin m) ℂ) - H - z • (C * C.conjTranspose)
    let B := fun u => C.conjTranspose.mulVec u
    let E := fun (z : ℂ) (a : Fin d → ℂ) =>
      (z⁻¹-z) • ((K z)⁻¹.mulVec (C.mulVec a))
    let ray := fun (z : ℂ) (a : Fin d → ℂ) (j : ℕ) =>
      (z⁻¹)^j • a + z^j • (B (E z a) - a)
    let pair := fun {n : ℕ} (u v : Fin n → ℂ) => ∑ i, u i * star (v i)
    (∀ (z w : ℂ), z ≠ 0 → w ≠ 0 → (K z).det ≠ 0 → (K w).det ≠ 0 →
      ∀ (a b : Fin d → ℂ) (N : ℕ),
      (L z - star (L w)) * (pair (E z a) (E w b) +
        ∑ j ∈ Finset.range N, pair (ray z a (j+1)) (ray w b (j+1))) =
      pair (ray z a (N+1)) (ray w b N) - pair (ray z a N) (ray w b (N+1))) ∧
    ∀ t : ℝ, 0 < t → t < 1 → (K (t : ℂ)).det = 0 →
    ∃ R : Matrix (Fin m) (Fin d) ℂ, R ≠ 0 ∧
      (∀ u, (K t).mulVec u = 0 ↔ ∃ a, R.mulVec a = u) ∧
      (∀ a, ∃ f : ℂ → Fin m → ℂ, AnalyticAt ℂ f (t : ℂ) ∧
        ∀ᶠ z in nhdsWithin (t : ℂ) {(t : ℂ)}ᶜ, (K z).det ≠ 0 ∧
          E z a = (z - (t : ℂ))⁻¹ • R.mulVec a + f z) ∧
      ∀ a u, (K t).mulVec u = 0 →
        pair (R.mulVec a) u + (t : ℂ)^2 / (1 - (t : ℂ)^2) * pair (B (R.mulVec a)) (B u) =
          -(t : ℂ) * pair a (B u)) := by
  classical
  intro m d H C hh hc L K B E ray pair
  refine ⟨EP.wave m d H C hh, ?_⟩
  intro t ht ht' hdet
  let A := K (t : ℂ)
  have ha : A.conjTranspose = A := by
    simp [A,K,L,Matrix.conjTranspose_smul,hh]
  have hi : ∀ u, A.mulVec u = 0 → C.conjTranspose.mulVec u = 0 → u = 0 := by
    intro u hu hcu
    apply hc u (L t) _ hcu
    unfold A K at hu
    rw [Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hcu, Matrix.mulVec_zero,
      smul_zero, sub_zero] at hu
    exact (sub_eq_zero.mp hu).symm
  obtain ⟨P,hp,hfix⟩ := EP.project A
  let D := fun z : ℂ => (1 - z⁻¹ * (t : ℂ)⁻¹) • (1 : Matrix (Fin m) (Fin m) ℂ) - C * C.conjTranspose
  let M := fun z : ℂ => (A + (z-(t:ℂ)) • D z) * (1-P) + D z * P
  let F := fun z : ℂ => (z⁻¹-z) • ((M z)⁻¹ * C)
  have hm : (A * (1-P) + D t * P).det ≠ 0 := EP.invert m d A C ha P hp hfix t ht ht'
  have hmt : M t = A * (1-P) + D t * P := by simp [M]
  have ht0 : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hct : (t:ℂ)⁻¹-t ≠ 0 := by
    intro he
    have hh'' : (t:ℂ) * t = 1 := by
      calc
        _ = (t:ℂ)⁻¹ * t := congrArg (fun y : ℂ => y * t) (sub_eq_zero.mp he).symm
        _ = 1 := inv_mul_cancel₀ ht0
    exact (show t*t ≠ 1 by nlinarith) (by exact_mod_cast hh'')
  have hr := EP.range_eq A P (D t) C hp hfix (EP.full m d A C ha hi) hdet _ hct hm
  refine ⟨P * F t, ?_, ?_, ?_, ?_⟩
  · unfold F
    rw [hmt]
    exact hr.1
  · unfold F
    rw [hmt]
    exact hr.2
  · intro a
    obtain ⟨f,hf,hev⟩ := EP.analytic m d A P C t ht (show (M t).det ≠ 0 by rw [hmt]; exact hm) a
    refine ⟨f, hf, ?_⟩
    filter_upwards [hev, self_mem_nhdsWithin] with z hz hzt
    have hw : z - (t:ℂ) ≠ 0 := sub_ne_zero.mpr hzt
    have hk : K z = A + (z-(t:ℂ)) • D z := by
      have hl : L z = L t + (z-t) * (1 - z⁻¹ * (t:ℂ)⁻¹) := by
        have hz0 := hz.2.1
        unfold L
        field_simp
        ring
      unfold A K D
      rw [hl, add_smul, smul_sub, ← mul_smul, sub_smul]
      abel
    have h := EP.factor A P (D z) C hp _ (z⁻¹-z) hw hz.1
    unfold E
    rw [hk]
    exact ⟨h.1,(h.2 a).trans hz.2.2⟩
  · unfold F
    rw [hmt]
    exact EP.identity A P C ha t ht ht' hm
