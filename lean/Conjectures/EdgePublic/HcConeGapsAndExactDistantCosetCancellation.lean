import Mathlib

namespace Distant22

theorem partOne : (∀ (d : ℕ) (A : Matrix (Fin d) (Fin d) ℤ),
      let ar := fun x : Fin d → ℝ => Matrix.mulVec (fun i j => (A i j:ℝ)) x
      Function.Injective ar → ∃ R : Finset (Fin d → ℤ),
      (∀ t ∈ R, ∃ c : Fin d → ℝ, (∀ i, 0 ≤ c i ∧ c i < 1) ∧ ar c=(fun i => (t i:ℝ))) ∧
      (∀ x : Fin d → ℤ, (∃ c : Fin d → ℝ, (∀ i, 0 ≤ c i) ∧ ar c=(fun i => (x i:ℝ))) →
        ∃ t ∈ R, ∃ n : Fin d → ℕ, ∀ i, x i=t i+∑ j, A i j*(n j:ℤ)) ∧
      ∀ gap : ℕ, 1 ≤ gap → ∃ b : ℝ, 1 ≤ b ∧ ∀ n : ℕ, ∀ x : Fin d → ℤ,
      (∃ c : Fin d → ℝ, (∀ i, 0 ≤ c i) ∧ ar c=(fun i => (x i:ℝ))) →
      b*(n+1) < ‖fun i => (x i:ℝ)‖ → ∃ t ∈ R, ∃ ns : Fin d → ℕ,
        (∀ i, x i=t i+∑ j, A i j*(ns j:ℤ)) ∧
        (gap+1)^d*(n+1) < Finset.univ.sup ns) := by
  classical
  intro d A ar har
  let L : ℤ := ∑ i, ∑ j, |A i j|
  have hL : 0 ≤ L := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
  have hL' : 0 ≤ (L:ℝ) := by exact_mod_cast hL
  have hbound (c : Fin d → ℝ) (C : ℝ) (hC : 0 ≤ C)
      (hc : ∀ i, 0 ≤ c i ∧ c i ≤ C) (i : Fin d) : |ar c i| ≤ (L:ℝ)*C := by
    change |∑ j, (A i j:ℝ)*c j| ≤ _
    calc
      _ ≤ ∑ j, |(A i j:ℝ)*c j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ (∑ j, |(A i j:ℝ)|)*C := by
        rw [Finset.sum_mul]
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul,abs_of_nonneg (hc j).1]
        exact mul_le_mul_of_nonneg_left (hc j).2 (abs_nonneg _)
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ hC
        have hh : (∑ j, |A i j|) ≤ L :=
          Finset.single_le_sum (f := fun i => ∑ j, |A i j|)
            (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ i)
        exact_mod_cast hh
  let nice := fun t : Fin d → ℤ => ∃ c : Fin d → ℝ, (∀ i, 0 ≤ c i ∧ c i < 1) ∧
    ar c=(fun i => (t i:ℝ))
  let R := (Fintype.piFinset (fun _ : Fin d => Finset.Icc (-L) L)).filter nice
  have decomp (x : Fin d → ℤ) (c : Fin d → ℝ) (hc : ∀ i, 0 ≤ c i)
      (he : ar c=(fun i => (x i:ℝ))) :
      ∃ t ∈ R, ∀ i, x i=t i+∑ j, A i j*(⌊c j⌋₊:ℤ) := by
    let t := fun i => x i - ∑ j, A i j*(⌊c j⌋₊:ℤ)
    let u := fun i => c i - (⌊c i⌋₊:ℝ)
    have hu (i) : 0 ≤ u i ∧ u i < 1 :=
      ⟨sub_nonneg.mpr (Nat.floor_le (hc i)), by unfold u; linarith [Nat.lt_floor_add_one (c i)]⟩
    have ht : ar u = (fun i => (t i:ℝ)) := by
      funext i
      have hxi : ∑ j, (A i j:ℝ)*c j = (x i:ℝ) := congrFun he i
      change (∑ j, (A i j:ℝ)*u j) = (t i:ℝ)
      simp only [u,t,mul_sub,Finset.sum_sub_distrib, hxi]
      push_cast
      rfl
    refine ⟨t,Finset.mem_filter.mpr ⟨?_,⟨u,hu,ht⟩⟩,?_⟩
    · apply Fintype.mem_piFinset.mpr
      intro i
      have hh := hbound u 1 zero_le_one (fun j => ⟨(hu j).1,(hu j).2.le⟩) i
      rw [ht,mul_one] at hh
      apply Finset.mem_Icc.mpr
      apply abs_le.mp
      change |(t i:ℝ)| ≤ (L:ℝ) at hh
      exact_mod_cast hh
    · intro i
      exact (sub_add_cancel _ _).symm
  refine ⟨R, fun t ht => (Finset.mem_filter.mp ht).2, ?_, ?_⟩
  · rintro x ⟨c,hc,he⟩
    obtain ⟨t,ht,hx⟩ := decomp x c hc he
    exact ⟨t,ht,fun i => ⌊c i⌋₊,hx⟩
  · intro gap hgap
    let G := (gap+1)^d
    let b := ((L:ℝ)+1)*((G:ℝ)+1)
    have hb : 1 ≤ b := one_le_mul_of_one_le_of_one_le
      (le_add_of_nonneg_left hL') (le_add_of_nonneg_left (Nat.cast_nonneg _))
    refine ⟨b,hb,?_⟩
    rintro n x ⟨c,hc,he⟩ hfar
    obtain ⟨t,ht,hx⟩ := decomp x c hc he
    let ns := fun i => ⌊c i⌋₊
    refine ⟨t,ht,ns,hx,?_⟩
    by_contra! hn
    let C := ((G:ℝ)+1)*((n:ℝ)+1)
    have hc' (i) : 0 ≤ c i ∧ c i ≤ C := by
      have hl : ns i ≤ G*(n+1) := (Finset.le_sup (f := ns) (Finset.mem_univ i)).trans hn
      have hll : (⌊c i⌋₊:ℝ) ≤ (G:ℝ)*(n+1:ℝ) := by exact_mod_cast hl
      refine ⟨hc i,?_⟩
      unfold C
      linarith [Nat.lt_floor_add_one (c i), Nat.cast_nonneg (α := ℝ) n]
    have hC : 0 ≤ C := by unfold C; positivity
    apply not_le_of_gt hfar
    rw [← he]
    apply (pi_norm_le_iff_of_nonneg (by have : 0 < b := lt_of_lt_of_le zero_lt_one hb; positivity)).mpr
    intro i
    rw [Real.norm_eq_abs]
    refine (hbound c C hC hc' i).trans ?_
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hC).trans_eq
      (by unfold b C; ring)

theorem partTwo : (∀ (r h : ℕ) (w : Fin h → Fin r → ℤ),
      (∀ j, (∀ i, 0 ≤ w j i) ∨ (∀ i, w j i ≤ 0)) →
      ∀ A n : ℕ, 1 ≤ A → ∀ ns : Fin r → ℕ,
      (A+1)^r*(n+1) < Finset.univ.sup ns →
      ∃ B : Finset (Fin r), ∃ hb : B.Nonempty,
        let L := B.inf' hb ns
        let s := (Finset.univ \ B).sup ns
        A*(n+s+1) < L ∧
        (∀ j, 0 < ∑ i ∈ B, w j i → (L:ℤ) ≤ ∑ i, w j i*(ns i:ℤ)) ∧
        ∀ j, (∑ i ∈ B, w j i)=0 →
          |∑ i, w j i*(ns i:ℤ)| ≤ (s:ℤ)*∑ i, |w j i|) := by
  classical
  intro r h w hsign A n hA ns hlarge
  have hgap : ∃ B : Finset (Fin r), ∃ hb : B.Nonempty,
      A*(n+(Finset.univ \ B).sup ns+1) < B.inf' hb ns := by
    by_contra! hnogap
    have hbuild (k : ℕ) (hk : k ≤ r) :
        ∃ S : Finset (Fin r), S.card = k ∧ n + S.sup ns + 1 ≤ (A+1)^k*(n+1) := by
      induction k with
      | zero => exact ⟨∅,by simp⟩
      | succ k ih =>
        obtain ⟨S,hcard,hbound⟩ := ih (by omega)
        let B := Finset.univ \ S
        have hb : B.Nonempty := by
          obtain ⟨i,hi,hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card
            (s := S) (t := Finset.univ) (by simp [hcard]; omega)
          exact ⟨i,Finset.mem_sdiff.mpr ⟨hi,hnot⟩⟩
        obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_inf' hb ns
        have hnot := (Finset.mem_sdiff.mp hi).2
        have hsmall := hnogap B hb
        rw [he, show Finset.univ \ B = S from Finset.sdiff_sdiff_eq_self (Finset.subset_univ S)]
          at hsmall
        refine ⟨insert i S, by rw [Finset.card_insert_of_notMem hnot, hcard], ?_⟩
        rw [Finset.sup_insert]
        calc
          _ ≤ (A+1)*(n+S.sup ns+1) := by
            rw [Nat.add_mul, one_mul]
            change n + max (ns i) (S.sup ns) + 1 ≤ _
            omega
          _ ≤ (A+1)*((A+1)^k*(n+1)) := Nat.mul_le_mul_left _ hbound
          _ = _ := by ring
    obtain ⟨S,hcard,hbound⟩ := hbuild r le_rfl
    rw [Finset.eq_univ_of_card S (by simpa using hcard)] at hbound
    omega
  obtain ⟨B,hb,hgap⟩ := hgap
  let L := B.inf' hb ns
  let s := (Finset.univ \ B).sup ns
  refine ⟨B,hb,hgap,?_,?_⟩
  · intro j hj
    have hp : ∀ i, 0 ≤ w j i := by
      rcases hsign j with hp | hn
      · exact hp
      · exact (not_le_of_gt hj (Finset.sum_nonpos fun i _ => hn i)).elim
    have h1 : (1:ℤ) ≤ ∑ i ∈ B, w j i := by omega
    calc
      (L:ℤ) ≤ (∑ i ∈ B, w j i)*(L:ℤ) :=
        le_mul_of_one_le_left (Int.natCast_nonneg _) h1
      _ ≤ ∑ i ∈ B, w j i*(ns i:ℤ) := by
        rw [Finset.sum_mul]
        apply Finset.sum_le_sum
        intro i hi
        exact mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (Finset.inf'_le ns hi)) (hp i)
      _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun i =>
        mul_nonneg (hp i) (Int.natCast_nonneg _)
  · intro j hj
    have hzero : ∀ i ∈ B, w j i = 0 := by
      rcases hsign j with hp | hn
      · exact (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hp i).mp hj
      · exact (Finset.sum_eq_zero_iff_of_nonpos fun i _ => hn i).mp hj
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    by_cases h : i ∈ B
    · simp [hzero i h]
    · have hle : ns i ≤ s := Finset.le_sup (f := ns) (Finset.mem_sdiff.mpr ⟨hi,h⟩)
      rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _), mul_comm]
      exact mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hle) (abs_nonneg _)

end Distant22

namespace Distant22

theorem continuousCharCoeff {F : Type} [NontriviallyNormedField F] {ι : Type}
    [Fintype ι] [DecidableEq ι] (r : ℕ) :
    Continuous (fun A : Matrix ι ι F => A.charpoly.coeff r) := by
  classical
  by_cases h : r ≤ Fintype.card ι
  · let k := Fintype.card ι - r
    have hk : k ≤ Fintype.card ι := Nat.sub_le _ _
    have he : Fintype.card ι - k = r := Nat.sub_sub_self h
    have hcoeff (A : Matrix ι ι F) := A.charpoly_coeff_eq_sum_minors k hk
    simp_rw [he] at hcoeff
    simp_rw [hcoeff]
    apply continuous_const.mul
    apply continuous_finsetSum
    intro s _
    exact (continuous_id.matrix_submatrix _ _).matrix_det
  · have hzero (A : Matrix ι ι F) : A.charpoly.coeff r = 0 := by
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      rw [A.charpoly_natDegree_eq_dim]
      exact lt_of_not_ge h
    simp_rw [hzero]
    exact continuous_const

theorem partFour : (∀ (F : Type) [NontriviallyNormedField F] (a z b r : ℕ)
      (K : Set (Matrix (Fin a ⊕ Fin z) (Fin a ⊕ Fin z) F)),
      IsCompact K → ∃ M : ℝ, 1 ≤ M ∧
      ∀ A ∈ K, ∀ (Levi : Matrix (Fin a) (Fin a) F)
        (B₀ : Matrix (Fin a) (Fin z) F) (Rad : Matrix (Fin z) (Fin z) F),
      A=Matrix.fromBlocks Levi B₀ 0 Rad →
      r ≤ Module.finrank F (LinearMap.ker (Matrix.toLin' Levi)) →
      ∀ (B : Matrix (Fin a ⊕ Fin z) (Fin b) F) (D : Matrix (Fin b) (Fin b) F),
      let full := Matrix.fromBlocks A B 0 D
      let delta := full.charpoly.coeff r
      (∀ i < r, A.charpoly.coeff i=0) ∧
      delta=A.charpoly.coeff r*D.charpoly.coeff 0 ∧
      ‖A.charpoly.coeff r‖ ≤ M ∧
      ∀ (conj : (Fin b → F) → (((Fin a ⊕ Fin z) → F) × (Fin b → F)))
        (pr : (((Fin a ⊕ Fin z) → F) × (Fin b → F)) → (Fin b → F))
        (T : (Fin b → F) →L[F] (((Fin a ⊕ Fin z) → F) × (Fin b → F))),
      (∀ v, T v=(B.mulVec v,D.mulVec v)) → HasFDerivAt conj T 0 →
      HasFDerivAt pr (ContinuousLinearMap.snd F ((Fin a ⊕ Fin z) → F) (Fin b → F)) (conj 0) →
      (∀ v, fderiv F (pr ∘ conj) 0 v=D.mulVec v) ∧
      ∀ q : ℝ, 1 < q → ∀ n : ℕ, q^(-(n:ℝ)) ≤ ‖delta‖ →
        q^(-(n:ℝ))/M ≤ ‖LinearMap.det (fderiv F (pr ∘ conj) 0).toLinearMap‖) := by
  classical
  intro F _ a z b r K hK
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (continuousCharCoeff r).continuousOn
  let M := max C 1
  have hM : 1 ≤ M := le_max_right _ _
  refine ⟨M, hM, ?_⟩
  intro A hA Levi B₀ Rad hblock hker B D full delta
  have hbound : ‖A.charpoly.coeff r‖ ≤ M := (hC A hA).trans (le_max_left _ _)
  have hr := LinearMap.finrank_eigenspace_le Levi.toLin' 0
  rw [Module.End.eigenspace_zero, Matrix.charpoly_toLin'] at hr
  have hdivL : Polynomial.X^r ∣ Levi.charpoly := by
    have hd := Levi.charpoly.pow_rootMultiplicity_dvd 0
    rw [map_zero, sub_zero] at hd
    exact (pow_dvd_pow _ (hker.trans hr)).trans hd
  have hdiv : Polynomial.X^r ∣ A.charpoly := by
    rw [hblock, Matrix.charpoly_fromBlocks_zero₂₁]
    exact dvd_mul_of_dvd_left hdivL _
  have hdelta : delta = A.charpoly.coeff r * D.charpoly.coeff 0 := by
    obtain ⟨p, hp⟩ := hdiv
    unfold delta full
    rw [Matrix.charpoly_fromBlocks_zero₂₁, hp, mul_assoc]
    simp [Polynomial.coeff_X_pow_mul', Polynomial.coeff_zero_eq_eval_zero]
  refine ⟨Polynomial.X_pow_dvd_iff.mp hdiv, hdelta, hbound, ?_⟩
  intro conj pr T ht hconj hpr
  have hdiff (v) : fderiv F (pr ∘ conj) 0 v = D.mulVec v := by
    rw [(hpr.comp 0 hconj).fderiv, ContinuousLinearMap.comp_apply, ht]
    rfl
  refine ⟨hdiff, ?_⟩
  intro q _hq n hn
  have heq : (fderiv F (pr ∘ conj) 0).toLinearMap = D.toLin' := LinearMap.ext hdiff
  rw [heq, LinearMap.det_toLin', Matrix.det_eq_sign_charpoly_coeff, norm_mul, norm_pow,
    norm_neg, norm_one, one_pow, one_mul]
  apply (div_le_iff₀ (zero_lt_one.trans_le hM)).mpr
  rw [hdelta, norm_mul] at hn
  exact hn.trans ((mul_le_mul_of_nonneg_right hbound (norm_nonneg _)).trans_eq (mul_comm _ _))

theorem partThree : (∀ (d h : ℕ) (R : Finset (Fin d → ℤ)) (wt : Fin h → (Fin d → ℤ) → ℤ)
      (B : ℕ), ∃ C₄ : ℕ, B ≤ C₄ ∧
        ∀ x ∈ R, ∀ L s : ℕ, ∀ j : Fin h, ∀ a : ℤ,
          ((L:ℤ) ≤ a → (L:ℤ)-C₄ ≤ a+wt j x) ∧
          (|a| ≤ (B:ℤ)*s → |a+wt j x| ≤ (C₄:ℤ)*(s+1))) := by
  classical
  intro d h R wt B
  let D := R.sup (fun x => Finset.univ.sup (fun j => (wt j x).natAbs))
  refine ⟨B + D, Nat.le_add_right _ _, ?_⟩
  intro x hx L s j a
  have hw : (wt j x).natAbs ≤ D := by
    exact (Finset.le_sup (f := fun j => (wt j x).natAbs) (Finset.mem_univ j)).trans
      (Finset.le_sup (f := fun x => Finset.univ.sup (fun j => (wt j x).natAbs)) hx)
  constructor
  · intro ha
    omega
  · intro ha
    have hmul : (B:ℤ)*s ≤ ((B+D:ℕ):ℤ)*s := by
      apply mul_le_mul_of_nonneg_right _ (Int.natCast_nonneg _)
      omega
    have habs : |wt j x| ≤ (D:ℤ) := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast hw
    apply (abs_add_le _ _).trans
    rw [mul_add, mul_one]
    omega

theorem partFive : (∀ (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F]
      (q M C : ℝ), 1 < q → 1 ≤ M → 0 ≤ C →
      ∃ loss : ℕ, ∀ n : ℕ, ∀ delta₀ delta₁ j₀ j₁ : F,
      q^(-(n:ℝ)) ≤ ‖delta₀‖ →
      ‖delta₁-delta₀‖ ≤ C*q^(-((n+loss:ℕ):ℝ)) →
      ‖delta₁‖/M ≤ ‖j₀‖ → ‖j₁-j₀‖ ≤ C*q^(-((n+loss:ℕ):ℝ)) →
      ‖delta₁‖=‖delta₀‖ ∧ ‖j₁‖=‖j₀‖ ∧ q^(-(n:ℝ))/M ≤ ‖j₁‖) := by
  intro F _ _ q M C hq hM _hc
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hM0 : 0 < M := zero_lt_one.trans_le hM
  obtain ⟨loss, hloss⟩ := pow_unbounded_of_one_lt (C*M) hq
  refine ⟨loss, ?_⟩
  intro n delta₀ delta₁ j₀ j₁ hdelta hd hj hjdiff
  have hsmall : C*q^(-((n+loss:ℕ):ℝ)) < q^(-(n:ℝ))/M := by
    rw [Real.rpow_neg hq0.le, Real.rpow_neg hq0.le, Real.rpow_natCast,
      Real.rpow_natCast, pow_add]
    field_simp
    exact hloss
  have heq (x y : F) (h : ‖x-y‖ < ‖y‖) : ‖x‖ = ‖y‖ := by
    have haux := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne
    rwa [sub_add_cancel, max_eq_right h.le] at haux
  have hd' : ‖delta₁‖ = ‖delta₀‖ :=
    heq _ _ ((hd.trans_lt hsmall).trans_le
      ((div_le_self (by positivity) hM).trans hdelta))
  have hlow : q^(-(n:ℝ))/M ≤ ‖j₀‖ := by
    rw [hd'] at hj
    exact (div_le_div_of_nonneg_right hdelta hM0.le).trans hj
  have hj' := heq j₁ j₀ ((hjdiff.trans_lt hsmall).trans_le hlow)
  exact ⟨hd', hj', hlow.trans_eq hj'.symm⟩

theorem partSeven : (∀ C₁ C₄ C₉ C₁₀ C₁₁ depth : ℕ, ∃ C₈ A : ℕ,
      C₁+1 ≤ C₈ ∧ C₈ < A ∧
      ∀ n s L : ℕ, A*(n+s+1) < L →
        let m := C₈*(n+s+1)
        n+C₁ ≤ m ∧ depth+C₁₀*(s+1) < m ∧
        m+n+C₉ < L-C₄-C₁₁*(s+1)) := by
  intro C₁ C₄ C₉ C₁₀ C₁₁ depth
  let C₈ := depth + C₁₀ + C₁ + 1
  let A := C₈ + C₄ + C₁₁ + C₉ + 2
  refine ⟨C₈, A, by omega, by omega, ?_⟩
  intro n s L hL m
  dsimp [m, A, C₈] at hL ⊢
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.succ_mul] at hL ⊢
  omega

end Distant22

namespace Distant22

open MeasureTheory

theorem partEight :
∀ (F G : Type) [Field F] [Group G] [TopologicalSpace G]
      [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
      (v : AddValuation F (WithTop ℝ)) (a : ℕ)
      (ρ : G →* (Matrix (Fin a) (Fin a) F)ˣ)
      (N K : Subgroup G) (ν : MeasureTheory.Measure N)
      [ν.IsHaarMeasure] (U : Set N) (φ : N → N) (θ : N ≃* N)
      (p t r : G) (pv : N → G) (f : G → ℂ) (π : Fˣ)
      (ell : Fin a → ℤ) (m n s L C₄ C₉ C₁₀ C₁₁ depth : ℕ) (c : NNReal),
    let Mat := Matrix (Fin a) (Fin a) F
    let mat := fun g : G => (↑(ρ g):Mat)
    let w := fun g : G => Finset.univ.inf
      (fun ij : Fin a × Fin a => v ((mat g-1) ij.1 ij.2))
    let Q := fun u : N => f (r⁻¹*(t⁻¹*p*t)*u.val*r)
    let ψ := θ ∘ φ
    let V := ψ '' U
    let raw := fun η : N => f (r⁻¹*t⁻¹*pv η*(φ η).val*t*r)
    C₄ < L → v (π:F)=1 → mat t=Matrix.diagonal (fun i => ((π^(ell i):Fˣ):F)) →
    (∀ u : N, ∀ i j, ell i-ell j < (L:ℤ)-C₄ → mat u.val i j=if i=j then 1 else 0) →
    (∀ u : N, (θ u).val=t⁻¹*u.val*t) →
    (∀ g, (depth:WithTop ℝ) ≤ w g → g ∈ K) →
    (∀ k ∈ K, ∀ g, f (k*g)=f g) →
    depth+C₁₀*(s+1) < m → m+n+C₉ < L-C₄-C₁₁*(s+1) →
    (∀ η ∈ U, (((m:ℝ)-(C₁₀:ℝ)*(s+1):ℝ):WithTop ℝ) ≤
      w (r⁻¹*t⁻¹*pv η*p⁻¹*t*r)) →
    {u : N | ((m+n+C₉:ℕ):WithTop ℝ) ≤ w u.val} ⊆ φ '' U →
    (∀ u : N, Q u ≠ 0 → ((-((C₁₁:ℝ)*(s+1)):ℝ):WithTop ℝ) ≤ w u.val) →
    MeasurableSet U → MeasurableSet V → Measurable ψ → 0 < c →
    MeasureTheory.Measure.map ψ (ν.restrict U)=c • ν.restrict V →
    MeasureTheory.Integrable Q ν → (∫ u, Q u ∂ν)=0 →
    (∀ u : N, w u.val+((L-C₄:ℕ):WithTop ℝ) ≤ w (θ.symm u).val) ∧
    Function.support Q ⊆ V ∧
    (∀ η ∈ U, raw η=Q (ψ η)) ∧
    MeasureTheory.IntegrableOn raw U ν ∧ (∫ η in U, raw η ∂ν)=0 := by
  classical
  intro F G _ _ _ _ _ _ v a ρ N K ν _ U φ θ p t r pv f π ell m n s L C₄ C₉ C₁₀ C₁₁ depth c
    Mat mat w Q ψ V raw hL hπ ht hgap hθ hdepth hf hm hmn hw hφ hQ hU _ hψ _ hmap hi hzero
  have hmul (g h : G) : mat (g*h) = mat g * mat h := by
    unfold mat
    rw [map_mul, Units.val_mul]
  have hshift (u : N) : w u.val + ((L-C₄ : ℕ) : WithTop ℝ) ≤ w (θ.symm u).val := by
    have he : (θ.symm u).val * t = t * u.val := by
      have h := hθ (θ.symm u)
      rw [θ.apply_symm_apply] at h
      rw [h]
      group
    have hmats : (mat (θ.symm u).val - 1) * mat t = mat t * (mat u.val - 1) := by
      rw [sub_mul, mul_sub, one_mul, mul_one, ← hmul, ← hmul, he]
    rw [ht] at hmats
    apply Finset.le_inf
    rintro ⟨i,j⟩ _
    change w u.val + ((L-C₄ : ℕ) : WithTop ℝ) ≤ v ((mat (θ.symm u).val - 1) i j)
    by_cases hlow : ell i - ell j < (L : ℤ) - C₄
    · rw [Matrix.sub_apply, hgap _ _ _ hlow, Matrix.one_apply, sub_self, v.map_zero]
      exact le_top
    let d : ℕ := (ell i - ell j).toNat
    have hd : L-C₄ ≤ d := by unfold d; omega
    have hdi : ell i = (d : ℤ) + ell j := by unfold d; omega
    have heq := congrArg (fun A : Matrix (Fin a) (Fin a) F => A i j) hmats
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at heq
    rw [hdi, zpow_add,
      zpow_natCast, Units.val_mul, Units.val_pow_eq_pow_val] at heq
    have he' : (mat (θ.symm u).val - 1) i j =
        (π : F)^d * (mat u.val - 1) i j := by
      apply mul_right_cancel₀ (π^(ell j)).ne_zero
      rw [heq]
      ring
    have hmin : w u.val ≤ v ((mat u.val - 1) i j) :=
      Finset.inf_le (Finset.mem_univ (i,j))
    rw [he', v.map_mul, v.map_pow, hπ, nsmul_one, add_comm (d : WithTop ℝ)]
    apply add_le_add hmin
    exact_mod_cast hd
  have hsupp : Function.support Q ⊆ V := by
    intro u hu
    have hn : m+n+C₉+C₁₁*(s+1) ≤ L-C₄ := by omega
    have hr : ((m+n+C₉ : ℕ) : ℝ) ≤ -((C₁₁:ℝ)*(s+1)) + ((L-C₄ : ℕ) : ℝ) := by
      rw [neg_add_eq_sub, le_sub_iff_add_le]
      exact_mod_cast hn
    have hcut : ((m+n+C₉ : ℕ) : WithTop ℝ) ≤ w (θ.symm u).val := by
      apply le_trans _ (hshift u)
      apply le_trans _ (add_le_add_left (hQ u hu) ((L-C₄ : ℕ) : WithTop ℝ))
      exact WithTop.coe_le_coe.mpr hr
    obtain ⟨η, hη, he⟩ := hφ (show θ.symm u ∈ {u : N | ((m+n+C₉ : ℕ) : WithTop ℝ) ≤ w u.val}
      from hcut)
    exact ⟨η, hη, (congrArg θ he).trans (θ.apply_symm_apply u)⟩
  have hraw (η : N) (hη : η ∈ U) : raw η = Q (ψ η) := by
    let k := r⁻¹*t⁻¹*pv η*p⁻¹*t*r
    have hr : (depth : ℝ) ≤ (m : ℝ) - (C₁₀ : ℝ) * (s+1) := by
      rw [le_sub_iff_add_le]
      exact_mod_cast hm.le
    have hk : k ∈ K := hdepth k ((WithTop.coe_le_coe.mpr hr).trans (hw η hη))
    unfold raw Q ψ
    rw [Function.comp_apply, hθ]
    symm
    rw [← hf k hk]
    congr 1
    unfold k
    group
  have hcomp : Integrable Q (Measure.map ψ (ν.restrict U)) := by
    rw [hmap]
    exact hi.restrict.smul_measure_nnreal
  have heq : Set.EqOn raw (Q ∘ ψ) U := fun η hη => hraw η hη
  refine ⟨hshift, hsupp, hraw, (integrableOn_congr_fun heq hU).mpr
    (hcomp.comp_measurable hψ), ?_⟩
  rw [setIntegral_congr_fun hU heq]
  change (∫ η in U, Q (ψ η) ∂ν) = 0
  rw [← integral_map hψ.aemeasurable hcomp.aestronglyMeasurable, hmap,
    integral_smul_nnreal_measure, setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun u hu => by_contra fun h => hu (hsupp h)), hzero, smul_zero]

end Distant22

namespace Distant22
open MeasureTheory Set
theorem preserveOnBall {E : Type} [NormedAddCommGroup E] [IsUltrametricDist E]
    [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (r : ℝ) (g : E → E)
    (D : Set E) (hd : D = Metric.closedBall (0:E) r)
    (hmap : MapsTo g D D) (hsur : SurjOn g D D)
    (hdis : ∀ x ∈ D, ∀ y ∈ D, dist (g x) (g y) = dist x y) :
    AEMeasurable g (μ.restrict D) ∧ (μ.restrict D).map g = μ.restrict D := by
  have hc : IsCompact D := hd.symm ▸ isCompact_closedBall _ _
  have hm := hc.measurableSet
  have : IsFiniteMeasure (μ.restrict D) := isFiniteMeasure_restrict.mpr hc.measure_lt_top.ne
  have hcont : ContinuousOn g D := Metric.continuousOn_iff.mpr
    fun x hx e he => ⟨e,he,fun y hy h => (hdis y hy x hx).trans_lt h⟩
  have mg : AEMeasurable g (μ.restrict D) := hcont.aemeasurable hm
  let U := {s : Set E | ∃ x t, s = Metric.ball x t}
  have hU : TopologicalSpace.IsTopologicalBasis U := by
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro _ ⟨x,t,rfl⟩
      exact Metric.isOpen_ball
    intro x s hx hs
    obtain ⟨t,ht,hsub⟩ := Metric.isOpen_iff.mp hs x hx
    exact ⟨_,⟨x,t,rfl⟩,Metric.mem_ball_self ht,hsub⟩
  have hpi : IsPiSystem U := by
    rintro _ ⟨x,t,rfl⟩ _ ⟨y,u,rfl⟩ h
    rcases IsUltrametricDist.ball_subset_trichotomy x y t u with hxy|hyx|he
    · exact ⟨x,t,inter_eq_self_of_subset_left hxy⟩
    · exact ⟨y,u,inter_eq_self_of_subset_right hyx⟩
    · exact (Set.disjoint_left.mp he h.some_mem.1 h.some_mem.2).elim
  have shift (x : E) (hx : x ∈ D) (t : ℝ) :
      μ (Metric.ball x t ∩ D) = μ (Metric.ball 0 t ∩ D) := by
    have heq : (fun y : E => x+y) ⁻¹' (Metric.ball x t ∩ D) = Metric.ball 0 t ∩ D := by
      have hc' : D = Metric.closedBall x r :=
        hd.trans (IsUltrametricDist.closedBall_eq_of_mem (hd ▸ hx))
      ext y
      change (x+y ∈ Metric.ball x t ∧ x+y ∈ D) ↔ (y ∈ Metric.ball 0 t ∧ y ∈ D)
      conv_lhs => rw [hc']
      conv_rhs => rw [hd]
      simp [Metric.mem_ball,Metric.mem_closedBall,dist_eq_norm]
    exact (measure_preimage_add μ x _).symm.trans (congrArg μ heq)
  refine ⟨mg,ext_of_generate_finite U (BorelSpace.measurable_eq.trans hU.borel_eq_generateFrom)
    hpi ?_ ?_⟩
  · rintro _ ⟨x,t,rfl⟩
    rw [Measure.map_apply_of_aemeasurable mg Metric.isOpen_ball.measurableSet,
      Measure.restrict_apply' hm,Measure.restrict_apply' hm]
    rcases (Metric.ball x t ∩ D).eq_empty_or_nonempty with he|⟨v,hv,hv'⟩
    · have hw : g ⁻¹' Metric.ball x t ∩ D = ∅ := by
        apply eq_empty_of_forall_notMem
        intro y hy
        have hy' : g y ∈ Metric.ball x t ∩ D := ⟨hy.1,hmap hy.2⟩
        simp [he] at hy'
      rw [he,hw]
    obtain ⟨z,hz,rfl⟩ := hsur hv'
    rw [IsUltrametricDist.ball_eq_of_mem hv]
    have hw : g ⁻¹' Metric.ball (g z) t ∩ D = Metric.ball z t ∩ D := by
      ext y
      by_cases hy : y ∈ D
      · simp only [mem_inter_iff,mem_preimage,Metric.mem_ball,hdis y hy z hz]
      · simp [hy]
    exact (congrArg μ hw).trans ((shift z hz t).trans (shift _ hv' t).symm)
  · rw [Measure.map_apply_of_aemeasurable mg MeasurableSet.univ,preimage_univ]

set_option maxHeartbeats 950000 in
theorem partSix : (∀ (F : Type) [NontriviallyNormedField F] [CompleteSpace F]
      [IsUltrametricDist F] [LocallyCompactSpace F] [MeasurableSpace F] [BorelSpace F]
      (a : ℕ) (f : (Fin a → F) → (Fin a → F))
      (B : (Fin a → F) ≃L[F] (Fin a → F)) (radius ε : ℝ),
      let ball := {z : Fin a → F | ‖z‖ ≤ radius}
      let image := (fun z => f 0+B z) '' ball
      0 < radius → 0 ≤ ε → ε < 1 →
      Set.BijOn f ball image →
      (∀ z ∈ ball, ∀ w ∈ ball,
        ‖B.symm (f z-f 0)-z-(B.symm (f w-f 0)-w)‖ ≤ ε*‖z-w‖) →
      ∀ (μ : MeasureTheory.Measure (Fin a → F)) [μ.IsAddHaarMeasure],
        ∃ c : NNReal, 0 < c ∧
          MeasureTheory.Measure.map f (μ.restrict ball)=c • μ.restrict image) := by
  classical
  intro F _ _ _ _ _ _ a f B r ε D V _ _ he hbij h μ _
  let E := Fin a → F
  have : ProperSpace F := .of_locallyCompactSpace F
  have : ProperSpace (Fin a → F) := .of_locallyCompactSpace F
  let g := fun x => B.symm (f x - f 0)
  let T := fun x => f 0 + B x
  have hD : D = Metric.closedBall (0:E) r := by ext; simp [D]
  have hmap : MapsTo g D D := by
    intro x hx
    obtain ⟨z,hz,hz'⟩ := hbij.mapsTo hx
    simpa [g,← hz'] using (show B.symm (f 0+B z-f 0) ∈ D by simpa using hz)
  have hsur : SurjOn g D D := by
    intro z hz
    obtain ⟨x,hx,hx'⟩ := hbij.surjOn (show T z ∈ V from ⟨z,hz,rfl⟩)
    exact ⟨x,hx,by simp [g,hx',T]⟩
  have hdis : ∀ x ∈ D, ∀ y ∈ D, dist (g x) (g y) = dist x y := by
    intro x hx y hy
    by_cases hxy : x = y
    · simp [hxy]
    rw [dist_eq_norm,dist_eq_norm]
    have hl : ‖g x - g y + -(x-y)‖ < ‖x-y‖ := by
      rw [show g x - g y + -(x-y) = g x-x-(g y-y) by abel]
      exact (h x hx y hy).trans_lt (mul_lt_of_lt_one_left (norm_pos_iff.mpr
        (sub_ne_zero.mpr hxy)) he)
    have ht := IsUltrametricDist.norm_eq_of_add_norm_lt_max (x:=g x-g y) (y:=-(x-y))
      (by rw [norm_neg (x-y)]; exact hl.trans_le (le_max_right _ _))
    simpa only [norm_neg] using ht
  obtain ⟨mg,pg⟩ := preserveOnBall μ r g D hD hmap hsur hdis
  have cT : Continuous T := continuous_const.add B.continuous
  have iT : Function.Injective T := fun _ _ ht => B.injective (add_left_cancel ht)
  have mV : MeasurableSet V := ((show IsCompact D by rw [hD]; exact isCompact_closedBall _ _).image cT).measurableSet
  have fact : f = T ∘ g := by ext x; simp [T,g]
  have hB : (μ.map B).IsAddHaarMeasure := B.isAddHaarMeasure_map μ
  let c := (μ.map B).addHaarScalarFactor μ
  have hT : μ.map T = c • μ := by
    change μ.map ((fun y => f 0 + y) ∘ B) = _
    rw [← Measure.map_map (show Measurable (fun y => f 0 + y) from measurable_const.add measurable_id) B.continuous.measurable,
      map_add_left_eq_self]
    exact Measure.isAddLeftInvariant_eq_smul _ _
  refine ⟨c,Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _,?_⟩
  have pre : T ⁻¹' V = D := Set.preimage_image_eq D iT
  rw [fact,← AEMeasurable.map_map_of_aemeasurable cT.measurable.aemeasurable mg,pg,
    ← Measure.restrict_smul,← hT,Measure.restrict_map cT.measurable mV,pre]
end Distant22

open Distant22

theorem Conjectures.EdgePublic.HcConeGapsAndExactDistantCosetCancellation : (by
  classical
  exact ((∀ (d : ℕ) (A : Matrix (Fin d) (Fin d) ℤ),
      let ar := fun x : Fin d → ℝ => Matrix.mulVec (fun i j => (A i j:ℝ)) x
      Function.Injective ar → ∃ R : Finset (Fin d → ℤ),
      (∀ t ∈ R, ∃ c : Fin d → ℝ, (∀ i, 0 ≤ c i ∧ c i < 1) ∧ ar c=(fun i => (t i:ℝ))) ∧
      (∀ x : Fin d → ℤ, (∃ c : Fin d → ℝ, (∀ i, 0 ≤ c i) ∧ ar c=(fun i => (x i:ℝ))) →
        ∃ t ∈ R, ∃ n : Fin d → ℕ, ∀ i, x i=t i+∑ j, A i j*(n j:ℤ)) ∧
      ∀ gap : ℕ, 1 ≤ gap → ∃ b : ℝ, 1 ≤ b ∧ ∀ n : ℕ, ∀ x : Fin d → ℤ,
      (∃ c : Fin d → ℝ, (∀ i, 0 ≤ c i) ∧ ar c=(fun i => (x i:ℝ))) →
      b*(n+1) < ‖fun i => (x i:ℝ)‖ → ∃ t ∈ R, ∃ ns : Fin d → ℕ,
        (∀ i, x i=t i+∑ j, A i j*(ns j:ℤ)) ∧
        (gap+1)^d*(n+1) < Finset.univ.sup ns) ∧
    (∀ (r h : ℕ) (w : Fin h → Fin r → ℤ),
      (∀ j, (∀ i, 0 ≤ w j i) ∨ (∀ i, w j i ≤ 0)) →
      ∀ A n : ℕ, 1 ≤ A → ∀ ns : Fin r → ℕ,
      (A+1)^r*(n+1) < Finset.univ.sup ns →
      ∃ B : Finset (Fin r), ∃ hb : B.Nonempty,
        let L := B.inf' hb ns
        let s := (Finset.univ \ B).sup ns
        A*(n+s+1) < L ∧
        (∀ j, 0 < ∑ i ∈ B, w j i → (L:ℤ) ≤ ∑ i, w j i*(ns i:ℤ)) ∧
        ∀ j, (∑ i ∈ B, w j i)=0 →
          |∑ i, w j i*(ns i:ℤ)| ≤ (s:ℤ)*∑ i, |w j i|) ∧
    (∀ (d h : ℕ) (R : Finset (Fin d → ℤ)) (wt : Fin h → (Fin d → ℤ) → ℤ)
      (B : ℕ), ∃ C₄ : ℕ, B ≤ C₄ ∧
        ∀ x ∈ R, ∀ L s : ℕ, ∀ j : Fin h, ∀ a : ℤ,
          ((L:ℤ) ≤ a → (L:ℤ)-C₄ ≤ a+wt j x) ∧
          (|a| ≤ (B:ℤ)*s → |a+wt j x| ≤ (C₄:ℤ)*(s+1))) ∧
    (∀ (F : Type) [NontriviallyNormedField F] (a z b r : ℕ)
      (K : Set (Matrix (Fin a ⊕ Fin z) (Fin a ⊕ Fin z) F)),
      IsCompact K → ∃ M : ℝ, 1 ≤ M ∧
      ∀ A ∈ K, ∀ (Levi : Matrix (Fin a) (Fin a) F)
        (B₀ : Matrix (Fin a) (Fin z) F) (Rad : Matrix (Fin z) (Fin z) F),
      A=Matrix.fromBlocks Levi B₀ 0 Rad →
      r ≤ Module.finrank F (LinearMap.ker (Matrix.toLin' Levi)) →
      ∀ (B : Matrix (Fin a ⊕ Fin z) (Fin b) F) (D : Matrix (Fin b) (Fin b) F),
      let full := Matrix.fromBlocks A B 0 D
      let delta := full.charpoly.coeff r
      (∀ i < r, A.charpoly.coeff i=0) ∧
      delta=A.charpoly.coeff r*D.charpoly.coeff 0 ∧
      ‖A.charpoly.coeff r‖ ≤ M ∧
      ∀ (conj : (Fin b → F) → (((Fin a ⊕ Fin z) → F) × (Fin b → F)))
        (pr : (((Fin a ⊕ Fin z) → F) × (Fin b → F)) → (Fin b → F))
        (T : (Fin b → F) →L[F] (((Fin a ⊕ Fin z) → F) × (Fin b → F))),
      (∀ v, T v=(B.mulVec v,D.mulVec v)) → HasFDerivAt conj T 0 →
      HasFDerivAt pr (ContinuousLinearMap.snd F ((Fin a ⊕ Fin z) → F) (Fin b → F)) (conj 0) →
      (∀ v, fderiv F (pr ∘ conj) 0 v=D.mulVec v) ∧
      ∀ q : ℝ, 1 < q → ∀ n : ℕ, q^(-(n:ℝ)) ≤ ‖delta‖ →
        q^(-(n:ℝ))/M ≤ ‖LinearMap.det (fderiv F (pr ∘ conj) 0).toLinearMap‖) ∧
    (∀ (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F]
      (q M C : ℝ), 1 < q → 1 ≤ M → 0 ≤ C →
      ∃ loss : ℕ, ∀ n : ℕ, ∀ delta₀ delta₁ j₀ j₁ : F,
      q^(-(n:ℝ)) ≤ ‖delta₀‖ →
      ‖delta₁-delta₀‖ ≤ C*q^(-((n+loss:ℕ):ℝ)) →
      ‖delta₁‖/M ≤ ‖j₀‖ → ‖j₁-j₀‖ ≤ C*q^(-((n+loss:ℕ):ℝ)) →
      ‖delta₁‖=‖delta₀‖ ∧ ‖j₁‖=‖j₀‖ ∧ q^(-(n:ℝ))/M ≤ ‖j₁‖) ∧
    (∀ (F : Type) [NontriviallyNormedField F] [CompleteSpace F]
      [IsUltrametricDist F] [LocallyCompactSpace F] [MeasurableSpace F] [BorelSpace F]
      (a : ℕ) (f : (Fin a → F) → (Fin a → F))
      (B : (Fin a → F) ≃L[F] (Fin a → F)) (radius ε : ℝ),
      let ball := {z : Fin a → F | ‖z‖ ≤ radius}
      let image := (fun z => f 0+B z) '' ball
      0 < radius → 0 ≤ ε → ε < 1 →
      Set.BijOn f ball image →
      (∀ z ∈ ball, ∀ w ∈ ball,
        ‖B.symm (f z-f 0)-z-(B.symm (f w-f 0)-w)‖ ≤ ε*‖z-w‖) →
      ∀ (μ : MeasureTheory.Measure (Fin a → F)) [μ.IsAddHaarMeasure],
        ∃ c : NNReal, 0 < c ∧
          MeasureTheory.Measure.map f (μ.restrict ball)=c • μ.restrict image) ∧
    (∀ C₁ C₄ C₉ C₁₀ C₁₁ depth : ℕ, ∃ C₈ A : ℕ,
      C₁+1 ≤ C₈ ∧ C₈ < A ∧
      ∀ n s L : ℕ, A*(n+s+1) < L →
        let m := C₈*(n+s+1)
        n+C₁ ≤ m ∧ depth+C₁₀*(s+1) < m ∧
        m+n+C₉ < L-C₄-C₁₁*(s+1)) ∧
    ∀ (F G : Type) [Field F] [Group G] [TopologicalSpace G]
      [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
      (v : AddValuation F (WithTop ℝ)) (a : ℕ)
      (ρ : G →* (Matrix (Fin a) (Fin a) F)ˣ)
      (N K : Subgroup G) (ν : MeasureTheory.Measure N)
      [ν.IsHaarMeasure] (U : Set N) (φ : N → N) (θ : N ≃* N)
      (p t r : G) (pv : N → G) (f : G → ℂ) (π : Fˣ)
      (ell : Fin a → ℤ) (m n s L C₄ C₉ C₁₀ C₁₁ depth : ℕ) (c : NNReal),
    let Mat := Matrix (Fin a) (Fin a) F
    let mat := fun g : G => (↑(ρ g):Mat)
    let w := fun g : G => Finset.univ.inf
      (fun ij : Fin a × Fin a => v ((mat g-1) ij.1 ij.2))
    let Q := fun u : N => f (r⁻¹*(t⁻¹*p*t)*u.val*r)
    let ψ := θ ∘ φ
    let V := ψ '' U
    let raw := fun η : N => f (r⁻¹*t⁻¹*pv η*(φ η).val*t*r)
    C₄ < L → v (π:F)=1 → mat t=Matrix.diagonal (fun i => ((π^(ell i):Fˣ):F)) →
    (∀ u : N, ∀ i j, ell i-ell j < (L:ℤ)-C₄ → mat u.val i j=if i=j then 1 else 0) →
    (∀ u : N, (θ u).val=t⁻¹*u.val*t) →
    (∀ g, (depth:WithTop ℝ) ≤ w g → g ∈ K) →
    (∀ k ∈ K, ∀ g, f (k*g)=f g) →
    depth+C₁₀*(s+1) < m → m+n+C₉ < L-C₄-C₁₁*(s+1) →
    (∀ η ∈ U, (((m:ℝ)-(C₁₀:ℝ)*(s+1):ℝ):WithTop ℝ) ≤
      w (r⁻¹*t⁻¹*pv η*p⁻¹*t*r)) →
    {u : N | ((m+n+C₉:ℕ):WithTop ℝ) ≤ w u.val} ⊆ φ '' U →
    (∀ u : N, Q u ≠ 0 → ((-((C₁₁:ℝ)*(s+1)):ℝ):WithTop ℝ) ≤ w u.val) →
    MeasurableSet U → MeasurableSet V → Measurable ψ → 0 < c →
    MeasureTheory.Measure.map ψ (ν.restrict U)=c • ν.restrict V →
    MeasureTheory.Integrable Q ν → (∫ u, Q u ∂ν)=0 →
    (∀ u : N, w u.val+((L-C₄:ℕ):WithTop ℝ) ≤ w (θ.symm u).val) ∧
    Function.support Q ⊆ V ∧
    (∀ η ∈ U, raw η=Q (ψ η)) ∧
    MeasureTheory.IntegrableOn raw U ν ∧ (∫ η in U, raw η ∂ν)=0)) := by
  exact ⟨partOne,partTwo,partThree,partFour,partFive,partSix,partSeven,partEight⟩
