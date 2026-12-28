import Mathlib

theorem Conjectures.CenterManuscripts.RankCertifiedFromStagesCertificatesDet : ((∃ lo : (ℚ × ℚ × ℚ × ℚ × ℚ) × ℕ → ℕ, Computable lo ∧ ∀ a : (ℚ × ℚ × ℚ × ℚ × ℚ), (¬ (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ).IsElliptic → ∀ s : ℕ, lo (a, s) = 0) ∧ ∀ [h : (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ).IsElliptic], Monotone (fun s : ℕ => lo (a, s)) ∧ (∀ s : ℕ, lo (a, s) ≤ Module.finrank ℤ (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ).toAffine.Point) ∧ ∃ N : ℕ, ∀ s : ℕ, s ≥ N → lo (a, s) = Module.finrank ℤ (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ).toAffine.Point) → (∃ test : (ℚ × ℚ × ℚ × ℚ × ℚ) × ℕ × ℕ → Bool, Computable test ∧ ∀ a : (ℚ × ℚ × ℚ × ℚ × ℚ), ∀ [h : (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ).IsElliptic], ∀ L : ℂ → ℂ, Differentiable ℂ L → (∀ s : ℂ, 3 / 2 < s.re → L s = (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ).LSeries s) → ∀ k : ℕ, ((∃ s : ℕ, test (a, k, s) = true) ↔ analyticOrderAt L 1 ≤ (k : ℕ∞))) → (∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, Differentiable ℂ L ∧ (∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧ analyticOrderAt L 1 = (Module.finrank ℤ E.toAffine.Point : ℕ∞)) → (∃ det : (ℚ × ℚ × ℚ × ℚ × ℚ) → Bool, Computable det ∧ ∀ a : (ℚ × ℚ × ℚ × ℚ × ℚ), det a = true ↔ ¬ (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ).IsElliptic) → ((∃ r : (ℚ × ℚ × ℚ × ℚ × ℚ) → ℕ, Computable r ∧ ∀ a : (ℚ × ℚ × ℚ × ℚ × ℚ), (¬ (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ).IsElliptic → r a = 0) ∧ ∀ [h : (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ).IsElliptic], r a = Module.finrank ℤ (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ).toAffine.Point ∧ ∃ L : ℂ → ℂ, Differentiable ℂ L ∧ (∀ s : ℂ, 3 / 2 < s.re → L s = (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ).LSeries s) ∧ analyticOrderAt L 1 = (r a : ℕ∞)))) := by
  classical
  rintro ⟨lo,cl,hl⟩ ⟨test,ct,ht⟩ hL ⟨det,cd,hd⟩
  let A := ℚ × ℚ × ℚ × ℚ × ℚ
  let E (a : A) : WeierstrassCurve ℚ := ⟨a.1,a.2.1,a.2.2.1,a.2.2.2.1,a.2.2.2.2⟩
  let P (a : A) (n : ℕ) := det a = true ∨ test (a,lo (a,n.unpair.1),n.unpair.2) = true
  have hp : ComputablePred (fun p : A × ℕ => P p.1 p.2) := by
    refine ComputablePred.computable_iff.mpr ⟨fun p => cond (det p.1) true (test (p.1,lo (p.1,p.2.unpair.1),p.2.unpair.2)), ?_, ?_⟩
    · have cu : Computable (fun p : A × ℕ => p.2.unpair) := Computable.unpair.comp Computable.snd
      exact Computable.cond (cd.comp Computable.fst) (Computable.const true)
        (ct.comp (Computable.fst.pair ((cl.comp (Computable.fst.pair (Computable.fst.comp cu))).pair (Computable.snd.comp cu))))
    · funext p
      apply propext
      cases h : det p.1 <;> simp [P,h]
  have ex : ∀ a, ∃ n, P a n := by
    intro a
    by_cases h : (E a).IsElliptic
    · obtain ⟨L,hlm,hle,ho⟩ := hL (E a)
      obtain ⟨N,hN⟩ := (hl a).2.2.2
      obtain ⟨s,hs⟩ := (ht a L hlm hle (lo (a,N))).mpr (by rw [ho, hN N le_rfl])
      exact ⟨Nat.pair N s, Or.inr (by simp only [Nat.unpair_pair]; exact hs)⟩
    · exact ⟨0, Or.inl ((hd a).mpr h)⟩
  have cc := Computable.find (P := P) hp ex
  let r (a : A) := lo (a, (Nat.find (ex a)).unpair.1)
  refine ⟨r, cl.comp (Computable.id.pair (Computable.fst.comp (Computable.unpair.comp cc))), fun a => ⟨fun h => (hl a).1 h _, ?_⟩⟩
  intro h
  obtain ⟨L,hlm,hle,ho⟩ := hL (E a)
  have hs := (Nat.find_spec (ex a)).resolve_left (fun hh => (hd a).mp hh h)
  have hle' := (ht a L hlm hle (r a)).mp ⟨_,hs⟩
  rw [ho] at hle'
  have he : r a = Module.finrank ℤ (E a).toAffine.Point :=
    le_antisymm ((hl a).2.2.1 _) (by exact_mod_cast hle')
  exact ⟨he,L,hlm,hle,ho.trans (congrArg (fun k : ℕ => (k : ℕ∞)) he.symm)⟩
