import Mathlib
import Conjectures.CenterManuscripts.RankLowerStages
import Conjectures.CenterManuscripts.RankOrderCertificates
import Conjectures.Bsd.EntireContinuationRational

theorem Conjectures.CenterManuscripts.RankFromWeakBsd : (by
  classical
  exact (∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, (Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧ meromorphicOrderAt L 1 = Module.finrank ℤ E.toAffine.Point) → (let A := ℚ × ℚ × ℚ × ℚ × ℚ; let W := fun a : A => (⟨a.1,a.2.1,a.2.2.1,a.2.2.2.1,a.2.2.2.2⟩ : WeierstrassCurve ℚ); ∃ r : A → ℕ, Computable r ∧ ∀ a : A, (¬ (W a).IsElliptic → r a = 0) ∧ ∀ [h : (W a).IsElliptic], r a = Module.finrank ℤ (W a).toAffine.Point ∧ ∃ L : ℂ → ℂ, Differentiable ℂ L ∧ (∀ s : ℂ, 3 / 2 < s.re → L s = (W a).LSeries s) ∧ analyticOrderAt L 1 = (r a : ℕ∞))) := by
  -- Zhu v7.2, Proposition 3.2(2). The two search indices are independent.
  -- The discriminant calculation is adapted from RankLowerStages.
  classical
  intro hbsd A W
  obtain ⟨lo, clo, hlo⟩ := Conjectures.CenterManuscripts.RankLowerStages
  obtain ⟨test, ctest, htest⟩ := Conjectures.CenterManuscripts.RankOrderCertificates
  have discC : Computable (fun a : A => (W a).Δ) := by
    have c1 : Computable (fun a : A => a.1) := Computable.fst
    have c2 : Computable (fun a : A => a.2.1) := Computable.fst.comp Computable.snd
    have c3 : Computable (fun a : A => a.2.2.1) :=
      Computable.fst.comp (Computable.snd.comp Computable.snd)
    have c4 : Computable (fun a : A => a.2.2.2.1) :=
      Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
    have c6 : Computable (fun a : A => a.2.2.2.2) :=
      Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
    have negC : Computable (fun q : ℚ => -q) := by
      simpa using FieldSysCommon.qmul.comp (Computable.const (-1 : ℚ)) (Computable.id : Computable (fun x : ℚ => x))
    have subC : Computable₂ (fun a b : ℚ => a - b) := by
      simpa only [sub_eq_add_neg] using
        (FieldSysCommon.qadd.comp (Computable.fst : Computable (@Prod.fst ℚ ℚ))
          (negC.comp Computable.snd)).to₂
    have sqC : Computable (fun a : ℚ => a^2) := by
      simpa only [pow_two, id_eq] using FieldSysCommon.qmul.comp Computable.id Computable.id
    have cubeC : Computable (fun a : ℚ => a^3) := by
      simpa only [pow_succ _ 2, id_eq] using FieldSysCommon.qmul.comp sqC Computable.id
    have b2 : Computable (fun a => (W a).b₂) :=
      FieldSysCommon.qadd.comp (sqC.comp c1) (FieldSysCommon.qmul.comp (Computable.const 4) c2)
    have b4 : Computable (fun a => (W a).b₄) :=
      FieldSysCommon.qadd.comp (FieldSysCommon.qmul.comp (Computable.const 2) c4)
        (FieldSysCommon.qmul.comp c1 c3)
    have b6 : Computable (fun a => (W a).b₆) :=
      FieldSysCommon.qadd.comp (sqC.comp c3) (FieldSysCommon.qmul.comp (Computable.const 4) c6)
    have b8 : Computable (fun a => (W a).b₈) :=
      subC.comp (FieldSysCommon.qadd.comp
        (subC.comp (FieldSysCommon.qadd.comp (FieldSysCommon.qmul.comp (sqC.comp c1) c6)
          (FieldSysCommon.qmul.comp (FieldSysCommon.qmul.comp (Computable.const 4) c2) c6))
          (FieldSysCommon.qmul.comp (FieldSysCommon.qmul.comp c1 c3) c4))
        (FieldSysCommon.qmul.comp c2 (sqC.comp c3))) (sqC.comp c4)
    exact FieldSysCommon.qadd.comp
      (subC.comp (subC.comp (FieldSysCommon.qmul.comp (negC.comp (sqC.comp b2)) b8)
        (FieldSysCommon.qmul.comp (Computable.const 8) (cubeC.comp b4)))
        (FieldSysCommon.qmul.comp (Computable.const 27) (sqC.comp b6)))
      (FieldSysCommon.qmul.comp (FieldSysCommon.qmul.comp
        (FieldSysCommon.qmul.comp (Computable.const 9) b2) b4) b6)
  have entire (a : A) [h : (W a).IsElliptic] :
      ∃ L : ℂ → ℂ, Differentiable ℂ L ∧
        (∀ s : ℂ, 3 / 2 < s.re → L s = (W a).LSeries s) ∧
        analyticOrderAt L 1 = (Module.finrank ℤ (W a).toAffine.Point : ℕ∞) := by
    obtain ⟨f, ⟨hf, ef⟩, ofr⟩ := hbsd (W a)
    obtain ⟨L, hd, el⟩ := Conjectures.Bsd.EntireContinuationRational (W a).toAffine
    refine ⟨L,hd,el,?_⟩
    have hm : MeromorphicOn (f - L) Set.univ :=
      fun z _ => (hf z).sub (hd.analyticAt z).meromorphicAt
    have htwo : meromorphicOrderAt (f - L) 2 = ⊤ := by
      apply meromorphicOrderAt_eq_top_iff.mpr
      have hne : Filter.Eventually (fun z : ℂ => 3 / 2 < z.re) (nhdsWithin 2 ({2} : Set ℂ)ᶜ) :=
        (Complex.continuous_re.continuousAt.continuousWithinAt.eventually
          (Ioi_mem_nhds (show (3:ℝ)/2 < (2:ℂ).re by norm_num)))
      exact hne.mono fun z hz => sub_eq_zero.mpr ((ef z hz).trans (el z hz).symm)
    have hone := hm.meromorphicOrderAt_eq_top_of_isPreconnected
      isPreconnected_univ (Set.mem_univ _) (Set.mem_univ (1:ℂ)) htwo
    have heq : meromorphicOrderAt f 1 = meromorphicOrderAt L 1 :=
      meromorphicOrderAt_congr ((meromorphicOrderAt_eq_top_iff.mp hone).mono
        fun z hz => sub_eq_zero.mp hz)
    rw [heq, (hd.analyticAt 1).meromorphicOrderAt_eq] at ofr
    cases horder : analyticOrderAt L 1 with
    | top => simp [horder] at ofr
    | coe k =>
      rw [horder] at ofr
      simp at ofr
      exact_mod_cast ofr
  let check : A → ℕ → Option ℕ := fun a s =>
    let k := lo (a,(Nat.unpair s).1)
    bif decide ((W a).Δ = 0) then some 0
    else bif test (a,k,(Nat.unpair s).2) then some k else none
  have cc : Computable₂ check := by
    have disc : Computable (fun d : A × ℕ => decide ((W d.1).Δ = 0)) :=
      Primrec.eq.decide.to_comp.comp (discC.comp Computable.fst) (Computable.const 0)
    have eu : Computable (fun d : A × ℕ => Nat.unpair d.2) :=
      Computable.unpair.comp Computable.snd
    have ck : Computable (fun d : A × ℕ => lo (d.1,(Nat.unpair d.2).1)) :=
      clo.comp (Computable.fst.pair (Computable.fst.comp eu))
    exact (Computable.cond disc (Computable.const (some 0))
      (Computable.cond (ctest.comp (Computable.fst.pair (ck.pair (Computable.snd.comp eu))))
        (Computable.option_some.comp ck) (Computable.const none))).to₂
  have dom (a : A) : (Nat.rfindOpt (check a)).Dom := by
    apply Nat.rfindOpt_dom.mpr
    by_cases h : (W a).Δ = 0
    · exact ⟨0,0,by simp [check,h]⟩
    have ha : (W a).IsElliptic := (W a).isElliptic_iff.mpr (isUnit_iff_ne_zero.mpr h)
    obtain ⟨L,hL,el,hl⟩ := entire a
    obtain ⟨_,_,N,hN⟩ := (hlo a).2
    let k := Module.finrank ℤ (W a).toAffine.Point
    obtain ⟨j,hj⟩ := (htest a L hL el k).mpr hl.le
    have hn : lo (a,N) = k := hN N le_rfl
    exact ⟨Nat.pair N j,k,by simp [check,h,Nat.unpair_pair,hn,hj]⟩
  let r (a : A) := (Nat.rfindOpt (check a)).get (dom a)
  have hr (a : A) : r a ∈ Nat.rfindOpt (check a) := ⟨dom a,rfl⟩
  refine ⟨r,(Partrec.rfindOpt cc).of_eq_tot hr, fun a => ?_⟩
  obtain ⟨s,hs⟩ := Nat.rfindOpt_spec (hr a)
  constructor
  · intro hn
    have hz : (W a).Δ = 0 := by simpa [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero] using hn
    simp [check,hz] at hs
    exact hs.symm
  intro ha
  obtain ⟨L,hL,el,hl⟩ := entire a
  let k := lo (a,(Nat.unpair s).1)
  have he : test (a,k,(Nat.unpair s).2) = true ∧ r a = k := by
    change r a ∈ (bif decide ((W a).Δ = 0) then some 0 else bif test (a,k,(Nat.unpair s).2) then some k else none) at hs
    cases ht : test (a,k,(Nat.unpair s).2) <;> simp [(W a).isUnit_Δ.ne_zero,ht] at hs ⊢
    exact hs.symm
  have ht := (htest a L hL el k).mp ⟨_,he.1⟩
  rw [hl] at ht
  have hk : k = Module.finrank ℤ (W a).toAffine.Point :=
    le_antisymm ((hlo a).2.2.1 _) (by exact_mod_cast ht)
  refine ⟨he.2.trans hk,L,hL,el,?_⟩
  rw [he.2,hk,hl]
