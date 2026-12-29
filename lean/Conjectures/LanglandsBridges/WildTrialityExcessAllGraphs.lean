import Mathlib

theorem Conjectures.LanglandsBridges.WildTrialityExcessAllGraphs : (by
  classical
  exact
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k 3] (n l m : ℕ),
      let I := Fin n ⊕ Fin m
      let J := Fin (n+l) ⊕ Fin m
      let R := MvPowerSeries I k
      let S := MvPowerSeries J k
      let x : I → R := MvPowerSeries.X
      let y : J → S := MvPowerSeries.X
      let ε : S →+* k := MvPowerSeries.constantCoeff
      ∀ (pull : R →ₐ[k] S) (p : Fin n → S) (ω : I → R),
        (∀ i, ε (pull (x i)) = 0) →
        (∀ j, pull (x (Sum.inr j)) = y (Sum.inr j)) →
        let ξ : I → S := Sum.elim p (fun _ => 0)
        (∀ i, ε (pull (ω i)) = ε (ξ i)) →
        let graph := Ideal.span (Set.range (fun i => pull (ω i) - ξ i))
        let comp := fun P : Ideal S => P.IsPrime ∧ graph ≤ P ∧
          ∀ Q : Ideal S, (Q.IsPrime → graph ≤ Q → Q ≤ P → P ≤ Q)
        (∃ P, comp P) ∧
        (∀ P, (comp P → ∃ C : Fin (l+1) → Ideal S,
          StrictMono C ∧ C 0 = P ∧ (∀ j, (C j).IsPrime) ∧
          (∀ j, graph ≤ C j ∧ C j ≤ RingHom.ker ε))) ∧
        (0 < l → ∃ P : Ideal S, P.IsPrime ∧ graph ≤ P ∧ P < RingHom.ker ε)) := by
  classical
  intro k hk hac hchar n l m
  intro I J R S x Y ε
  intro pull p ω hx hy ξ hξ graph comp
  let M : Ideal S := RingHom.ker ε
  have hgraph : graph ≤ M := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change ε (pull (ω i) - ξ i) = 0
    rw [map_sub, hξ i, sub_self]
  have hMone : (1 : S) ∉ M := by
    change ε 1 ≠ 0
    rw [map_one]
    exact one_ne_zero
  have hMprime : M.IsPrime := by
    constructor
    · intro h
      apply hMone
      rw [h]
      simp
    · intro a b hab
      change ε (a * b) = 0 at hab
      rw [map_mul] at hab
      exact mul_eq_zero.mp hab
  have primeOne (P : Ideal S) (hP : P.IsPrime) : (1 : S) ∉ P := by
    intro h
    apply hP.ne_top
    apply le_antisymm le_top
    intro a _
    simpa only [mul_one] using P.mul_mem_left a h
  have unitCancel (A : Ideal S) (a b : S) (ha : IsUnit a)
      (hab : a * b ∈ A) : b ∈ A := by
    obtain ⟨u, rfl⟩ := ha
    simpa [← mul_assoc] using A.mul_mem_left (↑(u⁻¹) : S) hab
  have unitOut (a : S) (ha : a ∉ M) : IsUnit a := by
    change MvPowerSeries.constantCoeff a ≠ 0 at ha
    first
    | rw [MvPowerSeries.isUnit_iff_constantCoeff]
      exact isUnit_iff_ne_zero.mpr ha
    | rw [MvPowerSeries.isUnit_iff_constantCoeff_ne_zero]
      exact ha
    | exact MvPowerSeries.isUnit_of_constantCoeff (isUnit_iff_ne_zero.mpr ha)
  have primeLe (P : Ideal S) (hP : P.IsPrime) : P ≤ M := by
    intro a ha
    by_contra hn
    apply primeOne P hP
    exact unitCancel P a 1 (unitOut a hn) (by simpa only [mul_one] using ha)
  have hex : ∃ P, comp P := by
    have hproper : graph ≠ ⊤ := by
      intro h
      apply hMone
      apply hgraph
      rw [h]
      simp
    letI : M.IsPrime := hMprime
    have hn : graph.minimalPrimes.Nonempty := by
      first
      | exact Ideal.nonempty_minimalPrimes_iff.mpr hproper
      | exact Ideal.nonempty_minimalPrimes hproper
      | exact Ideal.minimalPrimes_nonempty hproper
      | obtain ⟨P, hP, _⟩ := Ideal.exists_minimalPrimes_le hgraph
        exact ⟨P, hP⟩
      | obtain ⟨P, hP, _⟩ := Ideal.exists_minimalPrimes_le graph hgraph
        exact ⟨P, hP⟩
    obtain ⟨P, hP⟩ := hn
    refine ⟨P, hP.1.1, hP.1.2, ?_⟩
    intro Q hQ hg hle
    first
    | exact hP.2 ⟨hQ, hg⟩ hle
    | exact hP.2 Q ⟨hQ, hg⟩ hle
  have wf : WellFounded ((· > ·) : Ideal S → Ideal S → Prop) := by
    first
    | exact wellFounded_gt
    | exact IsNoetherian.wf S S
    | exact (isNoetherian_iff_wellFounded (R := S) (M := S)).mp inferInstance
  have pickMax (T : Set (Ideal S)) (ht : T.Nonempty) :
      ∃ A ∈ T, ∀ B ∈ T, A ≤ B → B ≤ A := by
    obtain ⟨A, hA⟩ := ht
    revert hA
    apply wf.induction A
    intro X ih hX
    by_contra hn
    apply hn
    refine ⟨X, hX, ?_⟩
    intro Z hZ hXZ
    by_contra hZX
    exact hn (ih Z (lt_of_le_not_ge hXZ hZX) hZ)
  let step : Ideal S → S → Ideal S :=
    fun A a => A ⊔ Ideal.span ({a} : Set S)
  have leStep (A : Ideal S) (a : S) : A ≤ step A a :=
    le_sup_left
  have selfStep (A : Ideal S) (a : S) : a ∈ step A a := by
    have h : Ideal.span ({a} : Set S) ≤ step A a := le_sup_right
    exact h (Ideal.subset_span (by simp))
  have stepLe (A : Ideal S) (a : S) (B : Ideal S)
      (hA : A ≤ B) (ha : a ∈ B) : step A a ≤ B := by
    exact sup_le hA ((Ideal.span_singleton_le_iff_mem B).mpr ha)
  have stepMem (A : Ideal S) (a z : S) :
      z ∈ step A a ↔ ∃ b : S, z - b * a ∈ A := by
    constructor
    · intro hz
      change z ∈ A ⊔ Ideal.span ({a} : Set S) at hz
      obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hz
      obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp hv
      refine ⟨b, ?_⟩
      rw [← huv, hb, mul_comm b a]
      simpa using hu
    · rintro ⟨b, hb⟩
      have h₁ : z - b * a ∈ step A a := leStep A a hb
      have h₂ : b * a ∈ step A a :=
        (step A a).mul_mem_left b (selfStep A a)
      simpa only [sub_add_cancel] using (step A a).add_mem h₁ h₂
  have stepComm (A : Ideal S) (a b : S) :
      step (step A a) b = step (step A b) a := by
    dsimp only [step]
    rw [sup_assoc, sup_assoc,
      sup_comm (Ideal.span ({a} : Set S)) (Ideal.span ({b} : Set S))]
  let ann : Ideal S → S → Ideal S := fun A z =>
    { carrier := {a : S | a * z ∈ A}
      zero_mem' := by
        change (0 : S) * z ∈ A
        simp
      , add_mem' := by
        intro a b ha hb
        change (a + b) * z ∈ A
        rw [add_mul]
        exact A.add_mem ha hb
      smul_mem' := by
        intro a b hb
        change (a * b) * z ∈ A
        rw [mul_assoc]
        exact A.mul_mem_left a hb }
  have annMem (A : Ideal S) (z a : S) :
      a ∈ ann A z ↔ a * z ∈ A := Iff.rfl
  have annGrow (A : Ideal S) (z a : S) :
      ann A z ≤ ann A (a * z) := by
    intro b hb
    change b * (a * z) ∈ A
    rw [mul_left_comm]
    exact A.mul_mem_left a hb
  have annScale (A : Ideal S) (z a : S)
      (hp : (ann A z).IsPrime) (ha : a ∉ ann A z) :
      ann A (a * z) = ann A z := by
    apply le_antisymm
    · intro b hb
      have hba : b * a ∈ ann A z := by
        change b * a * z ∈ A
        rw [mul_assoc]
        exact hb
      exact (hp.mem_or_mem hba).resolve_right ha
    · exact annGrow A z a
  have annCongr (A : Ideal S) (u v : S) (huv : u - v ∈ A) :
      ann A u = ann A v := by
    apply SetLike.ext
    intro a
    change a * u ∈ A ↔ a * v ∈ A
    have h := A.mul_mem_left a huv
    rw [mul_sub] at h
    constructor
    · intro ha
      simpa only [sub_sub_cancel] using A.sub_mem ha h
    · intro ha
      simpa only [sub_add_cancel] using A.add_mem h ha
  let associated : Ideal S → Set (Ideal S) := fun A =>
    {Q | Q.IsPrime ∧ ∃ z : S, z ∉ A ∧ ann A z = Q}
  have finiteAssociated (A : Ideal S) : (associated A).Finite := by
    apply wf.induction A
    intro B ih
    by_cases hn : (associated B).Nonempty
    · obtain ⟨Q, hQ⟩ := hn
      rcases hQ with ⟨hq, z, hz, rfl⟩
      have hlt : B < step B z := by
        refine lt_of_le_not_ge (leStep B z) ?_
        intro h
        exact hz (h (selfStep B z))
      apply ((ih (step B z) hlt).insert (ann B z)).subset
      intro P hP
      rcases hP with ⟨hp, w, hw, rfl⟩
      by_cases he : ann B w = ann B z
      · exact Or.inl he
      · refine Or.inr ?_
        have hEq : ann (step B z) w = ann B w := by
          apply le_antisymm
          · intro a ha
            obtain ⟨b, hb⟩ := (stepMem B z (a * w)).mp ha
            by_contra haw
            have hbz : b ∉ ann B z := by
              intro h
              apply haw
              change a * w ∈ B
              have h' : b * z ∈ B := h
              simpa only [sub_add_cancel] using B.add_mem hb h'
            apply he
            exact ((annScale B w a hp haw).symm.trans
              (annCongr B (a * w) (b * z) hb)).trans
                (annScale B z b hq hbz)
          · intro a ha
            exact leStep B z (show a * w ∈ B from ha)
        have hw' : w ∉ step B z := by
          intro h
          have h1 : (1 : S) ∈ ann (step B z) w := by
            change (1 : S) * w ∈ step B z
            simpa only [one_mul] using h
          rw [hEq] at h1
          apply hw
          change (1 : S) * w ∈ B at h1
          simpa only [one_mul] using h1
        exact ⟨hp, w, hw', hEq⟩
    · apply (Set.finite_empty : (∅ : Set (Ideal S)).Finite).subset
      intro Q hQ
      exact (hn ⟨Q, hQ⟩).elim
  let apart : Submonoid S → Ideal S → Prop :=
    fun D Q => ∀ d : S, d ∈ D → d ∉ Q
  let bad : Submonoid S → Ideal S → Set (Ideal S) :=
    fun D A => {Q | Q ∈ associated A ∧ apart D Q}
  have finiteBad (D : Submonoid S) (A : Ideal S) :
      (bad D A).Finite := by
    apply (finiteAssociated A).subset
    intro Q hQ
    exact hQ.1
  have badContains (D : Submonoid S) (A Q : Ideal S)
      (hQ : Q ∈ bad D A) : A ≤ Q := by
    rcases hQ with ⟨⟨_, z, _, rfl⟩, _⟩
    intro a ha
    change a * z ∈ A
    rw [mul_comm]
    exact A.mul_mem_left z ha
  have enlarge (D : Submonoid S) (A : Ideal S) (z : S)
      (hz : apart D (ann A z)) :
      ∃ Q ∈ bad D A, ann A z ≤ Q := by
    let T : Set (Ideal S) :=
      {Q | ∃ w : S, ann A w = Q ∧ apart D Q ∧ ann A z ≤ Q}
    have ht : T.Nonempty := ⟨ann A z, z, rfl, hz, le_rfl⟩
    obtain ⟨Q, hQ, hm⟩ := pickMax T ht
    rcases hQ with ⟨w, rfl, hw, hzw⟩
    have down (a : S) (ha : apart D (ann A (a * w))) :
        ann A (a * w) ≤ ann A w := by
      have hle := annGrow A w a
      exact hm _ ⟨a * w, rfl, ha, hzw.trans hle⟩ hle
    have downD (d : S) (hd : d ∈ D) :
        ann A (d * w) ≤ ann A w := by
      apply down
      intro e he hew
      apply hw (e * d) (D.mul_mem he hd)
      change e * d * w ∈ A
      rw [mul_assoc]
      exact hew
    have hp : (ann A w).IsPrime := by
      constructor
      · intro h
        apply hw 1 D.one_mem
        rw [h]
        simp
      · intro a b hab
        by_cases ha : a ∈ ann A w
        · exact Or.inl ha
        · right
          have had : apart D (ann A (a * w)) := by
            intro d hd hdw
            apply ha
            apply downD d hd
            change a * (d * w) ∈ A
            rw [mul_left_comm]
            exact hdw
          apply down a had
          change b * (a * w) ∈ A
          rw [← mul_assoc, mul_comm b a]
          exact hab
    have hwA : w ∉ A := by
      intro h
      apply hw 1 D.one_mem
      change (1 : S) * w ∈ A
      simpa only [one_mul] using h
    exact ⟨ann A w, ⟨⟨hp, w, hwA, rfl⟩, hw⟩, hzw⟩
  let reg : Submonoid S → Ideal S → S → Prop :=
    fun D A a => ∀ z : S, a * z ∈ A → ∃ d ∈ D, d * z ∈ A
  have regIff (D : Submonoid S) (A : Ideal S) (a : S) :
      reg D A a ↔ ∀ Q ∈ bad D A, a ∉ Q := by
    constructor
    · intro h Q hQ ha
      rcases hQ with ⟨⟨_, z, _, rfl⟩, hd⟩
      obtain ⟨d, hdD, hdz⟩ := h z ha
      exact hd d hdD hdz
    · intro h z hz
      by_contra hn
      have hdis : apart D (ann A z) := by
        intro d hd hdz
        exact hn ⟨d, hd, hdz⟩
      obtain ⟨Q, hQ, hle⟩ := enlarge D A z hdis
      exact h Q hQ (hle hz)
  let E : Submonoid S := ⊥
  have eOne (d : S) (hd : d ∈ E) : d = 1 := by
    simpa [E] using hd
  have regOne (A : Ideal S) (a : S) (ha : reg E A a)
      (z : S) (hz : a * z ∈ A) : z ∈ A := by
    obtain ⟨d, hd, hdz⟩ := ha z hz
    rw [eOne d hd, one_mul] at hdz
    exact hdz
  have regAny (D : Submonoid S) (A : Ideal S) (a : S)
      (ha : reg E A a) : reg D A a := by
    intro z hz
    refine ⟨1, D.one_mem, ?_⟩
    simpa only [one_mul] using regOne A a ha z hz
  have apartOne (A : Ideal S) (z : S) (hz : z ∉ A) :
      apart E (ann A z) := by
    intro d hd hdz
    change d * z ∈ A at hdz
    rw [eOne d hd, one_mul] at hdz
    exact hz hdz
  have avoid (B : Ideal S) (u : S) (T : Set (Ideal S)) (ht : T.Finite) :
      (∀ Q ∈ T, u ∈ Q → ¬ B ≤ Q) →
      ∃ w : S, w - u ∈ B ∧ ∀ Q ∈ T, w ∉ Q := by
    induction T, ht using Set.Finite.induction_on with
    | empty =>
      intro _
      refine ⟨u, ?_, ?_⟩
      · simp
      · simp
    | @insert Q T _ ht ih =>
      intro h
      obtain ⟨w, hw, hwT⟩ := ih (fun L hL => h L (Or.inr hL))
      by_cases hwQ : w ∈ Q
      · have hn : ¬ B ≤ Q := by
          intro hle
          have hu : u ∈ Q := by
            simpa only [sub_sub_cancel] using Q.sub_mem hwQ (hle hw)
          exact h Q (Or.inl rfl) hu hle
        have hvex : ∃ v : S, v ∈ B ∧ v ∉ Q := by
          by_contra hne
          apply hn
          intro v hv
          by_contra hvQ
          exact hne ⟨v, hv, hvQ⟩
        obtain ⟨v, hv, hvQ⟩ := hvex
        let exc : Ideal S → Set k :=
          fun L => {t | w + algebraMap k S t * v ∈ L}
        have hsub (L : Ideal S) (hL : L ∈ insert Q T) :
            (exc L).Subsingleton := by
          intro a ha b hb
          change w + algebraMap k S a * v ∈ L at ha
          change w + algebraMap k S b * v ∈ L at hb
          by_contra hab
          have hdiff : algebraMap k S (a - b) * v ∈ L := by
            rw [map_sub]
            rw [show (algebraMap k S a - algebraMap k S b) * v =
              (w + algebraMap k S a * v) - (w + algebraMap k S b * v) by ring]
            exact L.sub_mem ha hb
          have hu : IsUnit (algebraMap k S (a - b)) :=
            (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hab)).map
              (algebraMap k S)
          have hvL : v ∈ L := unitCancel L _ _ hu hdiff
          have hwL : w ∈ L := by
            simpa using L.sub_mem ha (L.mul_mem_left (algebraMap k S a) hvL)
          rcases hL with he | hL
          · subst L
            exact hvQ hvL
          · exact hwT L hL hwL
        have hfin : (⋃ L ∈ insert Q T, exc L).Finite := by
          apply (ht.insert Q).biUnion
          intro L hL
          exact (hsub L hL).finite
        have ht' : ∃ t : k, t ∉ ⋃ L ∈ insert Q T, exc L := by
          by_contra hn'
          apply (Set.infinite_univ : (Set.univ : Set k).Infinite)
          apply hfin.subset
          intro t _
          by_contra ht'
          exact hn' ⟨t, ht'⟩
        obtain ⟨t, ht'⟩ := ht'
        refine ⟨w + algebraMap k S t * v, ?_, ?_⟩
        · rw [show w + algebraMap k S t * v - u =
            (w - u) + algebraMap k S t * v by ring]
          exact B.add_mem hw (B.mul_mem_left _ hv)
        · intro L hL hmem
          apply ht'
          exact Set.mem_iUnion.mpr
            ⟨L, Set.mem_iUnion.mpr ⟨hL, hmem⟩⟩
      · refine ⟨w, hw, ?_⟩
        intro L hL
        rcases hL with he | hL
        · subst L
          exact hwQ
        · exact hwT L hL
  let dep : Submonoid S → Ideal S → ℕ → Ideal S → Prop :=
    fun D B =>
      Nat.rec (motive := fun _ => Ideal S → Prop)
        (fun _ => True)
        (fun _ prev A =>
          ∃ a : S, a ∈ B ∧ reg D A a ∧ prev (step A a))
  have depZero (D : Submonoid S) (B A : Ideal S) :
      dep D B 0 A := True.intro
  have depSucc (D : Submonoid S) (B : Ideal S) (r : ℕ) (A : Ideal S) :
      dep D B (r + 1) A ↔
        ∃ a : S, a ∈ B ∧ reg D A a ∧ dep D B r (step A a) :=
    Iff.rfl
  have lower (D : Submonoid S) (B : Ideal S) :
      ∀ r t : ℕ, t ≤ r → ∀ A : Ideal S, dep D B r A → dep D B t A := by
    intro r
    induction r with
    | zero =>
      intro t ht A hd
      have he : t = 0 := by omega
      subst t
      exact hd
    | succ r ih =>
      intro t ht A hd
      cases t with
      | zero => exact depZero D B A
      | succ t =>
        obtain ⟨a, ha, hra, hda⟩ := (depSucc D B r A).mp hd
        exact (depSucc D B t A).mpr
          ⟨a, ha, hra, ih t (Nat.le_of_succ_le_succ ht) _ hda⟩
  have swapReg (D : Submonoid S) (A : Ideal S) (a b : S)
      (ha : reg D A a) (hb : reg D (step A a) b) :
      reg D (step A b) a := by
    intro z hz
    obtain ⟨c, hc⟩ := (stepMem A b (a * z)).mp hz
    have hbc : b * c ∈ step A a := by
      refine (stepMem A a _).mpr ⟨z, ?_⟩
      rw [show b * c - z * a = -(a * z - c * b) by ring]
      exact A.neg_mem hc
    obtain ⟨d, hd, hdc⟩ := hb c hbc
    obtain ⟨u, hu⟩ := (stepMem A a _).mp hdc
    have haux : a * (d * z - u * b) ∈ A := by
      rw [show a * (d * z - u * b) =
        d * (a * z - c * b) + b * (d * c - u * a) by ring]
      exact A.add_mem (A.mul_mem_left d hc) (A.mul_mem_left b hu)
    obtain ⟨e, he, he'⟩ := ha _ haux
    refine ⟨e * d, D.mul_mem he hd, (stepMem A b _).mpr ⟨e * u, ?_⟩⟩
    rw [show e * d * z - e * u * b = e * (d * z - u * b) by ring]
    exact he'
  have commonReg (D : Submonoid S) (B A : Ideal S) (a b c : S)
      (haB : a ∈ B) (hbB : b ∈ B)
      (ha : reg D A a) (hb : reg D (step A a) b)
      (hc : reg D A c) :
      ∃ y : S, y ∈ B ∧ reg D (step A a) y ∧ reg D (step A c) y := by
    let T := bad D (step A a) ∪ bad D (step A c)
    have hT : T.Finite :=
      (finiteBad D (step A a)).union (finiteBad D (step A c))
    have havoid : ∀ Q ∈ T, (0 : S) ∈ Q → ¬ B ≤ Q := by
      intro Q hQ _ hle
      rcases hQ with hQa | hQc
      · exact (regIff D (step A a) b).mp hb Q hQa (hle hbB)
      · rcases hQc with ⟨⟨_, z, _, hQz⟩, hdis⟩
        rw [← hQz] at hle hdis
        obtain ⟨u, hu⟩ := (stepMem A c (a * z)).mp (hle haB)
        obtain ⟨v, hv⟩ := (stepMem A c (b * z)).mp (hle hbB)
        have haux : c * (b * u - a * v) ∈ A := by
          rw [show c * (b * u - a * v) =
            a * (b * z - v * c) - b * (a * z - u * c) by ring]
          exact A.sub_mem (A.mul_mem_left a hv) (A.mul_mem_left b hu)
        obtain ⟨d, hd, hd'⟩ := hc _ haux
        have hbmem : b * (d * u) ∈ step A a := by
          refine (stepMem A a _).mpr ⟨d * v, ?_⟩
          rw [show b * (d * u) - d * v * a = d * (b * u - a * v) by ring]
          exact hd'
        obtain ⟨e, he, he'⟩ := hb _ hbmem
        obtain ⟨w, hw⟩ := (stepMem A a _).mp he'
        have hamem : a * (e * d * z - w * c) ∈ A := by
          rw [show a * (e * d * z - w * c) =
            e * d * (a * z - u * c) + c * (e * (d * u) - w * a) by ring]
          exact A.add_mem (A.mul_mem_left (e * d) hu) (A.mul_mem_left c hw)
        obtain ⟨t, ht, ht'⟩ := ha _ hamem
        apply hdis (t * (e * d)) (D.mul_mem ht (D.mul_mem he hd))
        change t * (e * d) * z ∈ step A c
        refine (stepMem A c _).mpr ⟨t * w, ?_⟩
        rw [show t * (e * d) * z - t * w * c =
          t * (e * d * z - w * c) by ring]
        exact ht'
    obtain ⟨y, hyB, hyT⟩ := avoid B 0 T hT havoid
    refine ⟨y, by simpa only [sub_zero] using hyB, ?_, ?_⟩
    · apply (regIff D (step A a) y).mpr
      exact fun Q hQ => hyT Q (Or.inl hQ)
    · apply (regIff D (step A c) y).mpr
      exact fun Q hQ => hyT Q (Or.inr hQ)
  have exchange (D : Submonoid S) (B : Ideal S) :
      ∀ r : ℕ, ∀ (A : Ideal S) (c : S),
        reg D A c → dep D B (r + 1) A → dep D B r (step A c) := by
    intro r
    induction r with
    | zero =>
      intro A c _ _
      exact depZero D B (step A c)
    | succ r ih =>
      intro A c hc hd
      obtain ⟨a, haB, ha, hda⟩ := (depSucc D B (r + 1) A).mp hd
      obtain ⟨b, hbB, hb, _⟩ := (depSucc D B r (step A a)).mp hda
      obtain ⟨y, hyB, hya, hyc⟩ :=
        commonReg D B A a b c haB hbB ha hb hc
      have hday := ih (step A a) y hya hda
      rw [stepComm A a y] at hday
      have hdy : dep D B (r + 1) (step A y) :=
        (depSucc D B r _).mpr
          ⟨a, haB, swapReg D A a y ha hya, hday⟩
      have hdyc := ih (step A y) c (swapReg D A c y hc hyc) hdy
      rw [stepComm A y c] at hdyc
      exact (depSucc D B r _).mpr ⟨y, hyB, hyc, hdyc⟩
  have bound (P : Ideal S) (D : Submonoid S)
      (hD : ∀ a : S, a ∈ D ↔ a ∉ P) :
      ∀ s : Finset S, ∀ A : Ideal S, A ≤ P →
        (∀ a ∈ s, a ∈ P) →
        (∀ Q : Ideal S, Q.IsPrime → A ≤ Q →
          (∀ a ∈ s, a ∈ Q) → Q ≤ P → P ≤ Q) →
        ¬ dep D P (s.card + 1) A := by
    have badLe (A Q : Ideal S) (hQ : Q ∈ bad D A) : Q ≤ P := by
      intro a ha
      by_contra hn
      exact hQ.2 a ((hD a).mpr hn) ha
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro A hAP _ hmin hd
      rw [Finset.card_empty] at hd
      obtain ⟨a, ha, hra, _⟩ := (depSucc D P 0 A).mp hd
      have hdis : apart D (ann A 1) := by
        intro d hd' hd1
        change d * 1 ∈ A at hd1
        rw [mul_one] at hd1
        exact (hD d).mp hd' (hAP hd1)
      obtain ⟨Q, hQ, _⟩ := enlarge D A 1 hdis
      have hPQ : P ≤ Q :=
        hmin Q hQ.1.1 (badContains D A Q hQ) (by simp) (badLe A Q hQ)
      exact (regIff D A a).mp hra Q hQ (hPQ ha)
    | @insert f s hf ih =>
      intro A hAP hs hmin hd
      have hcard : (insert f s).card = s.card + 1 := by simp [hf]
      rw [hcard] at hd
      have hfP : f ∈ P := hs f (Finset.mem_insert_self _ _)
      have hsP : ∀ a ∈ s, a ∈ P :=
        fun a ha => hs a (Finset.mem_insert_of_mem ha)
      let B : Ideal S := Ideal.span (↑s : Set S)
      have inB (a : S) (ha : a ∈ s) : a ∈ B :=
        Ideal.subset_span ha
      have Ble (Q : Ideal S) (hq : ∀ a ∈ s, a ∈ Q) : B ≤ Q := by
        apply Ideal.span_le.mpr
        intro a ha
        exact hq a ha
      obtain ⟨b, hbP, hrb, _⟩ := (depSucc D P (s.card + 1) A).mp hd
      have hav : ∀ Q ∈ bad D A, f ∈ Q → ¬ B ≤ Q := by
        intro Q hQ hfQ hBQ
        have hsQ : ∀ a ∈ insert f s, a ∈ Q := by
          intro a ha
          rcases Finset.mem_insert.mp ha with he | ha
          · subst a
            exact hfQ
          · exact hBQ (inB a ha)
        have hPQ :=
          hmin Q hQ.1.1 (badContains D A Q hQ) hsQ (badLe A Q hQ)
        exact (regIff D A b).mp hrb Q hQ (hPQ hbP)
      obtain ⟨c, hcB, hcQ⟩ := avoid B f (bad D A) (finiteBad D A) hav
      have hrc : reg D A c := (regIff D A c).mpr hcQ
      have hcP : c ∈ P := by
        simpa only [sub_add_cancel] using P.add_mem (Ble P hsP hcB) hfP
      have hcAP : step A c ≤ P := stepLe A c P hAP hcP
      have hmin' : ∀ Q : Ideal S, Q.IsPrime → step A c ≤ Q →
          (∀ a ∈ s, a ∈ Q) → Q ≤ P → P ≤ Q := by
        intro Q hQ hAQ hsQ hQP
        refine hmin Q hQ ((leStep A c).trans hAQ) ?_ hQP
        intro a ha
        rcases Finset.mem_insert.mp ha with he | ha
        · subst a
          have hcQ' : c ∈ Q := hAQ (selfStep A c)
          simpa only [sub_sub_cancel] using Q.sub_mem hcQ' (Ble Q hsQ hcB)
        · exact hsQ a ha
      exact ih (step A c) hcAP hsP hmin'
        (exchange D P (s.card + 1) A c hrc hd)
  let chain : ℕ → Ideal S → Prop := fun r P =>
    ∃ C : Fin (r + 1) → Ideal S,
      StrictMono C ∧ C 0 = P ∧ ∀ i, (C i).IsPrime
  have prepend (r : ℕ) (P Q : Ideal S)
      (hp : P.IsPrime) (hpq : P < Q) (hc : chain r Q) :
      chain (r + 1) P := by
    obtain ⟨C, hC, h0, hprime⟩ := hc
    let F : Fin (r + 1 + 1) → Ideal S :=
      Fin.cases (motive := fun _ => Ideal S) P C
    have F0 : F 0 = P := by simp [F]
    have Fs (i : Fin (r + 1)) : F i.succ = C i := by simp [F]
    refine ⟨F, ?_, F0, ?_⟩
    · intro i j hij
      cases j using Fin.cases with
      | zero =>
        exact (not_lt_of_ge (Fin.zero_le i) hij).elim
      | succ j =>
        rw [Fs]
        cases i using Fin.cases with
        | zero =>
          rw [F0]
          apply lt_of_lt_of_le hpq
          rw [← h0]
          exact hC.monotone (Fin.zero_le j)
        | succ i =>
          rw [Fs]
          apply hC
          exact Nat.lt_of_succ_lt_succ
            (show i.val.succ < j.val.succ from hij)
    · intro i
      cases i using Fin.cases with
      | zero =>
        rw [F0]
        exact hp
      | succ i =>
        rw [Fs]
        exact hprime i
  have liftWitness (A P : Ideal S) (a z : S)
      (haM : a ∈ M) (ha : reg E A a)
      (hz : z ∉ A) (hpz : P ≤ ann A z) :
      ∃ w : S, w ∉ step A a ∧ P ≤ ann (step A a) w := by
    let T : Set (Ideal S) :=
      {B | ∃ w : S, w ∉ A ∧ P ≤ ann A w ∧ step A w = B}
    have ht : T.Nonempty := ⟨step A z, z, hz, hpz, rfl⟩
    obtain ⟨B, hB, hmax⟩ := pickMax T ht
    rcases hB with ⟨w, hw, hpw, rfl⟩
    have hw' : w ∉ step A a := by
      intro hmem
      obtain ⟨t, ht⟩ := (stepMem A a w).mp hmem
      have htA : t ∉ A := by
        intro htA
        have hta : t * a ∈ A := by
          rw [mul_comm]
          exact A.mul_mem_left a htA
        apply hw
        simpa only [sub_add_cancel] using A.add_mem ht hta
      have hpt : P ≤ ann A t := by
        intro b hb
        change b * t ∈ A
        apply regOne A a ha
        rw [show a * (b * t) = b * w - b * (w - t * a) by ring]
        exact A.sub_mem (hpw hb) (A.mul_mem_left b ht)
      have hwT : w ∈ step A t := by
        refine (stepMem A t w).mpr ⟨a, ?_⟩
        rw [mul_comm a t]
        exact ht
      have hle : step A w ≤ step A t :=
        stepLe A w _ (leStep A t) hwT
      have htW : t ∈ step A w :=
        hmax (step A t) ⟨t, htA, hpt, rfl⟩ hle (selfStep A t)
      obtain ⟨u, hu⟩ := (stepMem A w t).mp htW
      have hunit : IsUnit (1 - u * a) := by
        apply unitOut
        intro hm
        apply hMone
        simpa only [sub_add_cancel] using
          M.add_mem hm (M.mul_mem_left u haM)
      apply htA
      apply unitCancel A (1 - u * a) t hunit
      rw [show (1 - u * a) * t = (t - u * w) + u * (w - t * a) by ring]
      exact A.add_mem hu (A.mul_mem_left u ht)
    refine ⟨w, hw', ?_⟩
    intro b hb
    exact leStep A a (show b * w ∈ A from hpw hb)
  have chainOfDepth :
      ∀ r : ℕ, ∀ A : Ideal S, dep E M r A →
      ∀ P : Ideal S, P.IsPrime →
      ∀ z : S, z ∉ A → P ≤ ann A z → chain r P := by
    intro r
    induction r with
    | zero =>
      intro A _ P hp z _ _
      refine ⟨fun _ => P, ?_, rfl, fun _ => hp⟩
      intro i j hij
      change i.val < j.val at hij
      have hj : j.val < 1 := j.isLt
      omega
    | succ r ih =>
      intro A hd P hp z hz hpz
      obtain ⟨a, haM, hra, hda⟩ := (depSucc E M r A).mp hd
      obtain ⟨w, hw, hpw⟩ := liftWitness A P a z haM hra hz hpz
      obtain ⟨Q, hQ, hle⟩ :=
        enlarge E (step A a) w (apartOne _ _ hw)
      have hpq : P < Q := by
        refine lt_of_le_not_ge (hpw.trans hle) ?_
        intro hqp
        have haQ : a ∈ Q :=
          badContains E (step A a) Q hQ (selfStep A a)
        exact hz (regOne A a hra z (hpz (hqp haQ)))
      rcases hQ with ⟨⟨hq, u, hu, huq⟩, _⟩
      apply prepend r P Q hp hpq
      exact ih (step A a) hda Q hq u hu (le_of_eq huq.symm)
  have chooseRegular (P : Ideal S) (hp : P.IsPrime)
      (hn : ¬ chain l P) (A : Ideal S) (hd : dep E M l A) :
      ∃ a : S, a ∈ P ∧ reg E A a := by
    have hav : ∀ Q ∈ bad E A, (0 : S) ∈ Q → ¬ P ≤ Q := by
      intro Q hQ _ hPQ
      rcases hQ with ⟨⟨_, z, hz, hzQ⟩, _⟩
      exact hn (chainOfDepth l A hd P hp z hz
        (hPQ.trans (le_of_eq hzQ.symm)))
    obtain ⟨a, ha, hra⟩ := avoid P 0 (bad E A) (finiteBad E A) hav
    exact ⟨a, by simpa only [sub_zero] using ha, (regIff E A a).mpr hra⟩
  have forceDepth (D : Submonoid S) (P : Ideal S)
      (hp : P.IsPrime) (hn : ¬ chain l P) :
      ∀ t : ℕ, ∀ A : Ideal S,
        dep E M (l + t) A → dep D P (t + 1) A := by
    intro t
    induction t with
    | zero =>
      intro A hd
      obtain ⟨a, ha, hra⟩ := chooseRegular P hp hn A hd
      exact (depSucc D P 0 A).mpr
        ⟨a, ha, regAny D A a hra, depZero D P (step A a)⟩
    | succ t ih =>
      intro A hd
      have hdl : dep E M l A :=
        lower E M (l + (t + 1)) l (by omega) A hd
      obtain ⟨a, ha, hra⟩ := chooseRegular P hp hn A hdl
      have hda : dep E M (l + t) (step A a) :=
        exchange E M (l + t) A a hra hd
      exact (depSucc D P (t + 1) A).mpr
        ⟨a, ha, regAny D A a hra, ih _ hda⟩
  have fullDepth : dep E M (Fintype.card J) ⊥ := by
    let e : J → J →₀ ℕ := fun i => Finsupp.single i 1
    let cf : (J →₀ ℕ) → S → k :=
      fun d f => (show (J →₀ ℕ) → k from f) d
    have cfExt (f g : S) (h : ∀ d : J →₀ ℕ, cf d f = cf d g) :
        f = g := by
      change (show (J →₀ ℕ) → k from f) = (show (J →₀ ℕ) → k from g)
      exact funext h
    have cfMul (d : J →₀ ℕ) (f g : S) :
        cf d (f * g) =
          (Finset.HasAntidiagonal.antidiagonal d).sum (fun q => cf q.1 f * cf q.2 g) := by
      first
      | rfl
      | exact MvPowerSeries.coeff_mul _ _ _
      | exact MvPowerSeries.coeff_mul _ _ _ _
      | apply MvPowerSeries.coeff_mul
    have cfVar (i : J) (d : J →₀ ℕ) :
        cf d (Y i) = if d = e i then (1 : k) else 0 := by
      first
      | change MvPowerSeries.coeff d
          (MvPowerSeries.X i : MvPowerSeries J k) = _
      | change MvPowerSeries.coeff k d
          (MvPowerSeries.X i : MvPowerSeries J k) = _
      by_cases hd : d = e i
      · subst d
        first
        | (simp [e, MvPowerSeries.coeff_X]; done)
        | (simp [e, MvPowerSeries.X, MvPowerSeries.coeff_monomial]; done)
        | (simp [e, MvPowerSeries.X]; done)
      · have hd' := Ne.symm hd
        dsimp only [e] at hd hd' ⊢
        first
        | (simp [MvPowerSeries.coeff_X, hd, hd']; done)
        | (simp [MvPowerSeries.X, MvPowerSeries.coeff_monomial, hd, hd']; done)
        | (simp [MvPowerSeries.X, hd, hd']; done)
    have cfGood (i : J) (d : J →₀ ℕ) (f : S) :
        cf (e i + d) (Y i * f) = cf d f := by
      rw [cfMul]
      rw [Finset.sum_eq_single (e i, d)]
      · change cf (e i) (Y i) * cf d f = cf d f
        rw [cfVar, if_pos rfl, one_mul]
      · intro q hq hne
        have hsum : q.1 + q.2 = e i + d :=
          Finset.HasAntidiagonal.mem_antidiagonal.mp hq
        have h₁ : q.1 ≠ e i := by
          intro he
          rw [he] at hsum
          apply hne
          exact Prod.ext he (add_left_cancel hsum)
        rw [cfVar, if_neg h₁, zero_mul]
      · intro h
        exact (h (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl)).elim
    have cfBad (i : J) (d : J →₀ ℕ) (f : S) (hd : d i = 0) :
        cf d (Y i * f) = 0 := by
      rw [cfMul]
      apply Finset.sum_eq_zero
      intro q hq
      have hsum : q.1 + q.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
      have h₁ : q.1 ≠ e i := by
        intro he
        have ht : (q.1 + q.2) i = 0 := by
          rw [hsum]
          exact hd
        have hei : e i i = 1 := by simp [e]
        rw [Finsupp.add_apply, he, hei] at ht
        omega
      rw [cfVar, if_neg h₁, zero_mul]
    let sh : J → S → S := fun i f =>
      (show (J →₀ ℕ) → k from fun d => cf (e i + d) f)
    have shZero (i : J) : sh i 0 = 0 := by
      rfl
    have shAdd (i : J) (f g : S) : sh i (f + g) = sh i f + sh i g := by
      rfl
    have shSelf (i : J) (f : S) : sh i (Y i * f) = f := by
      apply cfExt
      intro d
      exact cfGood i d f
    have shOther (j i : J) (hij : i ≠ j) (f : S) :
        sh j (Y i * f) = Y i * sh j f := by
      apply cfExt
      intro d
      change cf (e j + d) (Y i * f) = cf d (Y i * sh j f)
      by_cases hd : d i = 0
      · have hd' : (e j + d) i = 0 := by
          simp [e, Finsupp.single_apply, hij, Ne.symm hij, hd]
        rw [cfBad i _ _ hd', cfBad i _ _ hd]
      · have hle : e i ≤ d := by
          intro t
          by_cases ht : i = t
          · subst t
            simpa [e] using (Nat.one_le_iff_ne_zero.mpr hd)
          · simp [e, Finsupp.single_apply, ht, Ne.symm ht]
        obtain ⟨u, hu⟩ := exists_add_of_le hle
        rw [hu, add_left_comm (e j) (e i) u, cfGood, cfGood] <;> rfl
    let vars : Finset J → Ideal S :=
      fun s => Ideal.span (Y '' (↑s : Set J))
    have varMem (s : Finset J) (i : J) (hi : i ∈ s) : Y i ∈ vars s :=
      Ideal.subset_span ⟨i, hi, rfl⟩
    have varsLe (s : Finset J) (A : Ideal S)
        (h : ∀ i ∈ s, Y i ∈ A) : vars s ≤ A := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i, hi, rfl⟩
      exact h i hi
    have varsEmpty : vars ∅ = ⊥ := by
      apply le_antisymm _ bot_le
      apply varsLe
      simp
    have varsInsert (s : Finset J) (i : J) :
        vars (insert i s) = step (vars s) (Y i) := by
      apply le_antisymm
      · apply varsLe
        intro j hj
        rcases Finset.mem_insert.mp hj with he | hj
        · subst j
          exact selfStep _ _
        · exact leStep _ _ (varMem s j hj)
      · apply stepLe
        · apply varsLe
          intro j hj
          exact varMem _ _ (Finset.mem_insert_of_mem hj)
        · exact varMem _ _ (Finset.mem_insert_self _ _)
    have shMem (j : J) :
        ∀ s : Finset J, j ∉ s → ∀ f : S, f ∈ vars s → sh j f ∈ vars s := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro _ f hf
        rw [varsEmpty] at hf ⊢
        have he : f = 0 := by simpa using hf
        rw [he, shZero]
        exact (⊥ : Ideal S).zero_mem
      | @insert i s _ ih =>
        intro hj f hf
        have hij : i ≠ j := by
          intro he
          subst i
          exact hj (Finset.mem_insert_self _ _)
        have hjs : j ∉ s := by
          intro h
          exact hj (Finset.mem_insert_of_mem h)
        rw [varsInsert] at hf ⊢
        obtain ⟨b, hb⟩ := (stepMem (vars s) (Y i) f).mp hf
        have ht := ih hjs _ hb
        have heq : sh j f = sh j (f - b * Y i) + sh j (Y i * b) := by
          rw [← shAdd, mul_comm (Y i) b, sub_add_cancel]
        rw [heq, shOther j i hij b]
        apply (step (vars s) (Y i)).add_mem (leStep _ _ ht)
        rw [mul_comm]
        exact (step (vars s) (Y i)).mul_mem_left _ (selfStep _ _)
    have varReg (s : Finset J) (i : J) (hi : i ∉ s) :
        reg E (vars s) (Y i) := by
      intro f hf
      have h := shMem i s hi _ hf
      rw [shSelf] at h
      refine ⟨1, E.one_mem, ?_⟩
      simpa only [one_mul] using h
    have varM (i : J) : Y i ∈ M := by
      change MvPowerSeries.constantCoeff
        (MvPowerSeries.X i : MvPowerSeries J k) = 0
      simp
    have varDepth : ∀ t : Finset J, ∀ s : Finset J,
        (∀ i ∈ t, i ∉ s) → dep E M t.card (vars s) := by
      intro t
      induction t using Finset.induction_on with
      | empty =>
        intro s _
        rw [Finset.card_empty]
        exact depZero E M (vars s)
      | @insert i t hi ih =>
        intro s hdis
        have his : i ∉ s := hdis i (Finset.mem_insert_self _ _)
        have hcard : (insert i t).card = t.card + 1 := by simp [hi]
        rw [hcard]
        apply (depSucc E M t.card (vars s)).mpr
        refine ⟨Y i, varM i, varReg s i his, ?_⟩
        rw [← varsInsert]
        apply ih
        intro j hj hj'
        rcases Finset.mem_insert.mp hj' with he | hj'
        · subst j
          exact hi hj
        · exact hdis j (Finset.mem_insert_of_mem hj) hj'
    have hfull := varDepth Finset.univ ∅ (by simp)
    rw [Finset.card_univ, varsEmpty] at hfull
    exact hfull
  let f : I → S := fun i => pull (ω i) - ξ i
  let s : Finset S := Finset.univ.image f
  have hsGraph (a : S) (ha : a ∈ s) : a ∈ graph := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    exact Ideal.subset_span ⟨i, rfl⟩
  have hsCard : s.card ≤ Fintype.card I := by
    have h : (Finset.univ.image f).card ≤ (Finset.univ : Finset I).card :=
      Finset.card_image_le
    rw [Finset.card_univ] at h
    exact h
  have hdim : Fintype.card J = l + Fintype.card I := by
    simp only [J, I, Fintype.card_sum, Fintype.card_fin]
    omega
  have hroom : l + s.card ≤ Fintype.card J := by
    rw [hdim]
    exact add_le_add le_rfl hsCard
  have longChain (P : Ideal S) (hP : comp P) : chain l P := by
    by_contra hn
    have hp : P.IsPrime := hP.1
    let D : Submonoid S :=
      { carrier := {a : S | a ∉ P}
        one_mem' := primeOne P hp
        mul_mem' := by
          intro a b ha hb hab
          exact (hp.mem_or_mem hab).elim ha hb }
    have hD (a : S) : a ∈ D ↔ a ∉ P := Iff.rfl
    have hsP : ∀ a ∈ s, a ∈ P :=
      fun a ha => hP.2.1 (hsGraph a ha)
    have hmin : ∀ Q : Ideal S, Q.IsPrime → (⊥ : Ideal S) ≤ Q →
        (∀ a ∈ s, a ∈ Q) → Q ≤ P → P ≤ Q := by
      intro Q hQ _ hsQ hQP
      refine hP.2.2 Q hQ ?_ hQP
      apply Ideal.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact hsQ (f i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    have hd : dep E M (l + s.card) ⊥ :=
      lower E M (Fintype.card J) (l + s.card) hroom ⊥ fullDepth
    have hd' := forceDepth D P hp hn s.card ⊥ hd
    exact bound P D hD s ⊥ bot_le hsP hmin hd'
  refine ⟨hex, ?_, ?_⟩
  · intro P hP
    obtain ⟨C, hC, h0, hprime⟩ := longChain P hP
    refine ⟨C, hC, h0, hprime, ?_⟩
    intro j
    refine ⟨?_, primeLe _ (hprime j)⟩
    have hle : C 0 ≤ C j := hC.monotone (Fin.zero_le j)
    rw [h0] at hle
    exact hP.2.1.trans hle
  · intro hl
    obtain ⟨P, hP⟩ := hex
    obtain ⟨C, hC, h0, hprime⟩ := longChain P hP
    let j : Fin (l + 1) := ⟨l, Nat.lt_succ_self l⟩
    have hj : (0 : Fin (l + 1)) < j := by
      change (0 : Fin (l + 1)).val < j.val
      simpa [j] using hl
    have hlt : C 0 < M :=
      lt_of_lt_of_le (hC hj) (primeLe _ (hprime j))
    rw [h0] at hlt
    exact ⟨P, hP.1, hP.2.1, hlt⟩



