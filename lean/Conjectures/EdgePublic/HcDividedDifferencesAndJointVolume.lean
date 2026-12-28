import Mathlib

section
open scoped Classical in
private theorem hc32p0 : ((∀ (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F]
      (d : ℕ) (P : MvPolynomial (Fin d) F),
      P≠0 → ∃ x, MvPolynomial.eval x P≠0)) := by
  classical
  intro F _ _ d P hp
  by_contra! h
  apply hp
  exact MvPolynomial.funext fun x => by rw [h,map_zero]
end

section
section
namespace DD
open Finset
noncomputable section
variable {F : Type} [Field F]

private def qsum {a : ℕ} (x : Fin (a+1) → F) (n : ℕ) : F :=
  ∑ i, (x i)^n/(∏ j ∈ univ.erase i, (x i-x j))

private lemma qzero {a : ℕ} (x : Fin (a+2) → F) (hx : Function.Injective x) :
    qsum x 0 = 0 := by
  have hh := Lagrange.coeff_eq_sum (s := univ) hx.injOn (P := (1 : Polynomial F)) (by rw [Polynomial.degree_one,Finset.card_univ,Fintype.card_fin];norm_cast;omega)
  simpa [qsum,Polynomial.coeff_one] using hh.symm

private lemma qstep {a : ℕ} (x : Fin (a+2) → F) (hx : Function.Injective x) (n : ℕ) :
    qsum x (n+1) = qsum (fun i : Fin (a+1) => x i.succ) n + x 0 * qsum x n := by
  have hd (i : Fin (a+1)) :
      (∏ j ∈ univ.erase i.succ, (x i.succ-x j)) =
        (x i.succ-x 0) * ∏ j ∈ univ.erase i, (x i.succ-x j.succ) := by
    rw [← Finset.filter_ne', Finset.prod_filter,Fin.prod_univ_succ,
      ← Finset.filter_ne', Finset.prod_filter]
    simp [Ne.symm i.succ_ne_zero]
  rw [← sub_eq_iff_eq_add]
  unfold qsum
  rw [Finset.mul_sum,← Finset.sum_sub_distrib,Fin.sum_univ_succ]
  have hz : (x 0)^(n+1)/(∏ j ∈ univ.erase (0 : Fin (a+2)), (x 0-x j)) -
      x 0 * ((x 0)^n/(∏ j ∈ univ.erase (0 : Fin (a+2)), (x 0-x j))) = 0 := by
    rw [pow_succ',mul_div_assoc,sub_self]
  rw [hz,zero_add]
  apply Finset.sum_congr rfl
  intro i _
  have hn : x i.succ - x 0 ≠ 0 := sub_ne_zero.mpr (hx.ne i.succ_ne_zero)
  rw [hd,← mul_div_assoc,← sub_div,pow_succ',← sub_mul,mul_div_mul_left _ _ hn]


private def hsum {a : ℕ} (N : ℕ) (x : Fin (a+1) → F) (n : ℕ) : F :=
  ∑ v : Fin (a+1) → Fin (N+1),
    if (∑ i, (v i).val) + a = n then ∏ i, x i^(v i).val else 0

private lemma hsingle (N : ℕ) (x : Fin 1 → F) (n : ℕ) (hn : n ≤ N) :
    hsum N x n = x 0 ^ n := by
  let u : Fin 1 → Fin (N+1) := fun _ => ⟨n,by omega⟩
  unfold hsum
  rw [Finset.sum_eq_single u]
  · simp [u]
  · intro v _ hne
    have hv : (v 0).val ≠ n := by
      intro h
      apply hne
      funext i
      rw [Subsingleton.elim i 0]
      exact Fin.ext h
    simp [hv]
  simp

private lemma hstep {a : ℕ} (N : ℕ) (x : Fin (a+2) → F) (n : ℕ) (hn : n < N) :
    hsum N x (n+1) = hsum N (fun i : Fin (a+1) => x i.succ) n + x 0 * hsum N x n := by
  let b := fun (k j : ℕ) => ∑ v : Fin (a+1) → Fin (N+1),
    if j + (∑ i, (v i).val) + (a+1) = k then x 0 ^ j * ∏ i, x i.succ ^ (v i).val else 0
  have he (k : ℕ) : hsum N x k = ∑ j : Fin (N+1), b k j.val := by
    let e := Fin.consEquiv (fun _ : Fin (a+2) => Fin (N+1))
    unfold hsum
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro v _
    rw [Fin.sum_univ_succ,Fin.prod_univ_succ]
    simp [e,Fin.consEquiv]
  have hb₀ : b (n+1) 0 = hsum N (fun i : Fin (a+1) => x i.succ) n := by
    simp [b,hsum,← Nat.add_assoc]
  have hb₁ (j : ℕ) : b (n+1) (j+1) = x 0 * b n j := by
    unfold b
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    split_ifs <;> first | omega | simp [pow_succ',mul_assoc]
  have hN : b n N = 0 := by
    apply Finset.sum_eq_zero
    intro v _
    exact ite_eq_right (by omega)
  rw [he (n+1),he n,Fin.sum_univ_succ,Fin.sum_univ_castSucc (fun j : Fin (N+1) => b n j.val)]
  simp only [Fin.val_zero,Fin.val_succ,Fin.val_castSucc,Fin.val_last,hb₀,hb₁,hN,add_zero,Finset.mul_sum]

private lemma calc_eq (N n : ℕ) (hn : n ≤ N) {a : ℕ} (x : Fin (a+1) → F)
    (hx : Function.Injective x) : qsum x n = hsum N x n := by
  induction n generalizing a with
  | zero =>
    cases a with
    | zero => rw [hsingle N x 0 hn]; simp [qsum,Finset.univ_unique]
    | succ a =>
      rw [qzero x hx]
      symm
      apply Finset.sum_eq_zero
      intro v _
      exact ite_eq_right (by omega)
  | succ n ih =>
    cases a with
    | zero => rw [hsingle N x (n+1) hn]; simp [qsum,Finset.univ_unique]
    | succ a =>
      rw [qstep x hx n,hstep N x n (by omega),ih (by omega) x hx,
        ih (by omega) (fun i : Fin (a+1) => x i.succ) (fun _ _ h => Fin.succ_inj.mp (hx h))]
end

theorem mono (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F]
    (a : ℕ) (x : Fin (a+1) → F) (hx : Function.Injective x)
    (n : ℕ) :
    (∑ i, (x i)^n/(∏ j ∈ Finset.univ.erase i, (x i-x j))) =
      if n<a then 0 else
        ∑ v : Fin (a+1) → Fin (n+1),
          if (∑ i, (v i).val)=n-a then ∏ i, x i^(v i).val else 0 := by
  classical
  change qsum x n = _
  rw [calc_eq n n le_rfl x hx]
  by_cases h : n < a
  · rw [ite_eq_left h]
    apply Finset.sum_eq_zero
    intro v _
    exact ite_eq_right (by omega)
  rw [ite_eq_right h]
  unfold hsum
  apply Finset.sum_congr rfl
  intro v _
  split_ifs <;> first | rfl | omega
end DD
end

section
open IsUltrametricDist Filter
set_option maxHeartbeats 1200000 in

open scoped Classical in
private theorem hc32p1 : ((∀ (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F]
      (a : ℕ) (b : ℕ → F) (f : F → F) (q c : ℝ),
      1 < q → ‖b a‖=q^(-c) → (∃ r : ℝ, r < ‖b a‖ ∧ ∀ i > a, ‖b i‖ ≤ r) →
      (∀ x : F, ‖x‖ ≤ 1 → HasSum (fun n => b n*x^n) (f x)) →
      let dd := fun (g : F → F) (x : Fin (a+1) → F) =>
        ∑ i, g (x i)/(∏ j ∈ Finset.univ.erase i, (x i-x j))
      (∀ x : Fin (a+1) → F, Function.Injective x → (∀ i, ‖x i‖ ≤ 1) →
        (∀ n : ℕ, dd (fun t => t^n) x =
          if n<a then 0 else
            ∑ v : Fin (a+1) → Fin (n+1),
              if (∑ i, (v i).val)=n-a then ∏ i, x i^(v i).val else 0) ∧
        ‖dd f x‖=‖b a‖) ∧
      ∀ n : ℕ, let S := {x : F | ‖x‖ ≤ 1 ∧ ‖f x‖ ≤ q^(-(n:ℝ))}
      (a=0 → c < n → S=∅) ∧ (0<a → ∃ C : Finset F,
        C.card ≤ a ∧ (C : Set F) ⊆ S ∧
        ∀ x ∈ S, ∃ y ∈ C, ‖x-y‖ ≤ q^(-((n:ℝ)-c)/a)))) := by
  classical
  intro F _ _ a b f q c hq hba hgap hf dd
  have hq' : 0 < q := by linarith
  obtain ⟨r,hr,ht⟩ := hgap
  have hr0 := (norm_nonneg _).trans (ht _ (Nat.lt_succ_self a))
  have he (x : Fin (a+1) → F) (hx : Function.Injective x) (hn : ∀ i, ‖x i‖ ≤ 1) :
      ‖dd f x‖ = ‖b a‖ := by
    let D := fun n : ℕ => dd (fun t => t^n) x
    have hD (n : ℕ) : D n = if n < a then 0 else
        ∑ v : Fin (a+1) → Fin (n+1),
          if (∑ i, (v i).val)=n-a then ∏ i, x i^(v i).val else 0 := DD.mono F a x hx n
    have h1 : D a = 1 := by
      rw [hD,ite_eq_right (lt_irrefl a),Nat.sub_self]
      rw [Finset.sum_eq_single (0 : Fin (a+1) → Fin (a+1))]
      · simp
      · intro v _ hv
        apply ite_eq_right
        intro hv'
        apply hv
        funext i
        exact Fin.ext ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hv'
          i (Finset.mem_univ i))
      · simp
    have hle (n : ℕ) : ‖D n‖ ≤ 1 := by
      rw [hD]
      split
      · simp
      apply norm_sum_le_of_forall_le_of_nonneg zero_le_one
      intro v _
      split
      · rw [norm_prod]
        exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
          (fun i _ => by rw [norm_pow];exact pow_le_one₀ (norm_nonneg _) (hn i))
      · simp
    have hsum : HasSum (fun n => b n * D n) (dd f x) := by
      let w := fun i => ∏ j ∈ Finset.univ.erase i, (x i-x j)
      have hs : HasSum (fun n => ∑ i, b n*x i^n / w i)
          (∑ i, f (x i) / w i) :=
        hasSum_sum (f := fun i n => b n*x i^n / w i)
          (fun i _ => (hf (x i) (hn i)).div_const _)
      apply hs.congr_fun
      intro n
      unfold D dd
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => (mul_div_assoc _ _ _).symm
    have htail := (hsum.sub (hasSum_ite_eq a (b a))).tendsto_sum_nat
    have hsmall : ‖dd f x - b a‖ ≤ r := by
      refine le_of_tendsto htail.norm (Eventually.of_forall ?_)
      intro k
      refine norm_sum_le_of_forall_le_of_nonneg hr0 ?_
      intro n _
      rcases lt_trichotomy n a with h|h|h
      · rw [hD,ite_eq_left h,ite_eq_right h.ne,mul_zero,sub_zero,norm_zero];exact hr0
      · subst n;rw [h1,mul_one,ite_eq_left rfl,sub_self,norm_zero];exact hr0
      · rw [ite_eq_right h.ne',sub_zero,norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) (hle n)).trans (ht n h)
    rw [sub_eq_add_neg] at hsmall
    have he' : ‖dd f x + -b a‖ < max ‖dd f x‖ ‖-b a‖ :=
      (hsmall.trans_lt hr).trans_le (by rw [norm_neg];exact le_max_right _ _)
    simpa only [norm_neg] using norm_eq_of_add_norm_lt_max he'
  refine ⟨fun x hx hn => ⟨DD.mono F a x hx,he x hx hn⟩,?_⟩
  intro n S
  constructor
  · intro ha hc
    subst a
    apply Set.eq_empty_of_forall_notMem
    intro x hx
    have hj : Function.Injective (fun _ : Fin (0+1) => x) :=
      fun i j _ => Fin.ext (by omega)
    have hh := he _ hj (fun _ => hx.1)
    simp [dd] at hh
    have hl : ‖f x‖ ≤ q^(-(n:ℝ)) := hx.2
    rw [hh,hba] at hl
    exact (not_lt_of_ge hl) (Real.rpow_lt_rpow_of_exponent_lt hq (neg_lt_neg hc))
  intro ha
  let δ := q^(-((n:ℝ)-c)/a)
  have hδ : 0 < δ := by unfold δ;positivity
  have hdp : q^(-(n:ℝ)) = ‖b a‖ * δ^a := by
    have ha' : (0:ℝ) < a := by exact_mod_cast ha
    unfold δ
    rw [hba,← Real.rpow_mul_natCast hq'.le,← Real.rpow_add hq']
    congr 1;field_simp;ring
  by_contra hcover
  have far (k : ℕ) (hk : k ≤ a+1) :
      ∃ x : Fin k → F, (∀ i, x i ∈ S) ∧ ∀ i j, i ≠ j → δ < ‖x i-x j‖ := by
    induction k with
    | zero =>
      exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
    | succ k ih =>
      obtain ⟨x,hx,hs⟩ := ih (by omega)
      have hh : ∃ y ∈ S, ∀ i, δ < ‖y-x i‖ := by
        by_contra! h
        apply hcover
        refine ⟨Finset.univ.image x,Finset.card_image_le.trans (by simp;omega),?_,?_⟩
        · intro y hy
          obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
          exact hx i
        · intro y hy
          obtain ⟨i,hi⟩ := h y hy
          exact ⟨x i,Finset.mem_image_of_mem _ (Finset.mem_univ _),hi⟩
      obtain ⟨y,hy,hfar⟩ := hh
      refine ⟨Fin.cons y x,?_,?_⟩
      · intro i
        cases i using Fin.cases with
        | zero => exact hy
        | succ i => simpa using hx i
      · intro i j hij
        cases i using Fin.cases <;> cases j using Fin.cases
        · exact False.elim (hij rfl)
        · simpa using hfar _
        · simp only [Fin.cons_zero,Fin.cons_succ,norm_sub_rev _ y]
          exact hfar _
        · simp only [Fin.cons_succ]
          exact hs _ _ fun h => hij (congrArg Fin.succ h)
  obtain ⟨x,hx,hfar⟩ := far (a+1) le_rfl
  have hinj : Function.Injective x := by
    intro i j hij
    by_contra h
    have := hδ.trans (hfar i j h)
    simp [hij] at this
  let w := fun i => ∏ j ∈ Finset.univ.erase i, (x i - x j)
  have hw (i) : δ^a < ‖w i‖ := by
    have hcard : (Finset.univ.erase i).card = a := by simp
    have hn : (Finset.univ.erase i).Nonempty := Finset.card_pos.mp (hcard.symm ▸ ha)
    unfold w
    rw [norm_prod]
    calc
      _ = ∏ _ ∈ Finset.univ.erase i, δ := by rw [Finset.prod_const,hcard]
      _ < _ := Finset.prod_lt_prod_of_nonempty₀ (fun _ _ => hδ)
        (fun j hj => hfar i j (Finset.mem_erase.mp hj).1.symm) hn
  have hsmall (i) : ‖f (x i) / w i‖ < ‖b a‖ := by
    rw [norm_div]
    have hwp := (pow_pos hδ a).trans (hw i)
    refine (div_lt_iff₀ hwp).mpr ((hx i).2.trans_lt ?_)
    rw [hdp]
    exact mul_lt_mul_of_pos_left (hw i) (by rw [hba]; positivity)
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ
    (fun i => ‖f (x i)/w i‖) Finset.univ_nonempty
  have hle : ‖dd f x‖ ≤ ‖f (x i) / w i‖ :=
    norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) hi
  rw [he x hinj (fun i => (hx i).1)] at hle
  exact (hsmall i).not_ge hle
end
end

section
open MeasureTheory Set in
open scoped Classical in
private theorem hc32p2 : ((∀ (Z H Y F : Type) [MeasurableSpace H] [MeasurableSpace Y]
      [NontriviallyNormedField F] [IsUltrametricDist F] [MeasurableSpace F] [BorelSpace F]
      (ν : MeasureTheory.Measure H) [MeasureTheory.IsProbabilityMeasure ν]
      (η : MeasureTheory.Measure Y) [MeasureTheory.IsProbabilityMeasure η]
      (μ : MeasureTheory.Measure F) [MeasureTheory.SigmaFinite μ]
      (E : Z → ℕ → Set H) (I : Type) [Fintype I] (a : I → ℕ) (c : I → ℝ)
      (q M : ℝ) (b : I → Z → Y → ℕ → F) (f : I → Z → Y → F → F)
      (good : I → Set Z),
      1<q → 0<M → (∀ x r, 0<r → μ (Metric.closedBall x r) ≤ ENNReal.ofReal (M*r)) →
      (∀ i, ∀ z ∈ good i, ∀ y, ‖b i z y (a i)‖=q^(-c i) ∧
        (∃ r : ℝ, r < ‖b i z y (a i)‖ ∧ ∀ k > a i, ‖b i z y k‖ ≤ r) ∧
        ∀ x : F, ‖x‖ ≤ 1 → HasSum (fun k => b i z y k*x^k) (f i z y x)) →
      let chart := fun i z (n : ℕ) => {p : Y × F | z ∈ good i ∧ ‖p.2‖ ≤ 1 ∧
        ‖f i z p.1 p.2‖ ≤ q^(-(n:ℝ))}
      (∀ i z n, MeasurableSet (chart i z n)) →
      (∀ z n, ν (E z n) ≤ ENNReal.ofReal M*(∑ i, (η.prod μ) (chart i z n))) →
      ∃ κ C : ℝ, 0<κ ∧ 0<C ∧ ∀ z n, ν (E z n) ≤ ENNReal.ofReal (C*q^(-κ*n)))) := by
  classical
  intro Z H Y F _ _ _ _ _ _ ν _ η _ μ _ E I _ a c q M b f good hq hM hball
    hseries chart hmeas hE
  let K := 1+∑ i,(a i:ℝ)
  let κ := 1/K
  let R := fun i => M*(1+(a i:ℝ))*q^|c i|
  have hq' : 0 < q := by linarith
  have hK : 1 ≤ K := le_add_of_nonneg_right (by positivity)
  have hK' : 0 < K := zero_lt_one.trans_le hK
  have hk : 0 < κ := by unfold κ; positivity
  have hk1 : κ ≤ 1 := (div_le_one hK').mpr hK
  have hR (i) : 0 ≤ R i := by unfold R; positivity
  have hslice (i : I) (z : Z) (n : ℕ) (y : Y) :
      μ (Prod.mk y ⁻¹' chart i z n) ≤ ENNReal.ofReal (R i*q^(-κ*n)) := by
    by_cases hz : z ∈ good i
    · obtain ⟨h1,h2,h3⟩ := hseries i z hz y
      obtain ⟨hzero,hcov⟩ := (hc32p1 F (a i) (b i z y) (f i z y) q (c i)
        hq h1 h2 h3).2 n
      rcases (Nat.zero_le (a i)).eq_or_lt with ha|ha
      · by_cases hc : c i < (n:ℝ)
        · have he : Prod.mk y ⁻¹' chart i z n = ∅ := by
            apply eq_empty_of_forall_notMem
            intro x hx
            have hm : x ∈ {x : F | ‖x‖ ≤ 1 ∧ ‖f i z y x‖ ≤ q^(-(n:ℝ))} := hx.2
            rw [hzero ha.symm hc] at hm
            exact hm
          simp [he]
        have hsub : Prod.mk y ⁻¹' chart i z n ⊆ Metric.closedBall (0:F) 1 := by
          intro x hx
          simpa only [Metric.mem_closedBall,dist_zero_right] using hx.2.1
        have hs : 0 ≤ |c i| + -κ*n := by
          linarith [le_abs_self (c i),mul_le_of_le_one_left (Nat.cast_nonneg n) hk1]
        apply ((measure_mono hsub).trans (hball _ _ one_pos)).trans
        apply ENNReal.ofReal_le_ofReal
        unfold R
        rw [← ha,Nat.cast_zero,add_zero,mul_one,mul_assoc,← Real.rpow_add hq']
        exact le_mul_of_one_le_right hM.le (Real.one_le_rpow hq.le hs)
      obtain ⟨S,hcard,_,hc⟩ := hcov ha
      let r := q^(-((n:ℝ)-c i)/(a i:ℝ))
      have hr : 0 < r := by unfold r; positivity
      have hs : Prod.mk y ⁻¹' chart i z n ⊆ ⋃ x ∈ S, Metric.closedBall x r := by
        intro x hx
        obtain ⟨v,hv,hxv⟩ := hc x hx.2
        exact mem_iUnion₂.mpr ⟨v,hv,by simpa only [Metric.mem_closedBall,dist_eq_norm] using hxv⟩
      have hc' : (S.card : ℝ) ≤ 1+(a i:ℝ) :=
        (show (S.card : ℝ) ≤ a i by exact_mod_cast hcard).trans (by linarith)
      have hapos : (1:ℝ) ≤ a i := by exact_mod_cast ha
      have hmax : (a i:ℝ) ≤ K := by
        have he := Finset.single_le_sum (f := fun a' => (a a':ℝ))
          (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ i)
        unfold K
        linarith
      have hks : κ*(a i:ℝ) ≤ 1 := by
        unfold κ
        rw [one_div,inv_mul_le_iff₀ hK',mul_one]
        exact hmax
      have he : -((n:ℝ)-c i)/(a i:ℝ) ≤ |c i| + -κ*n := by
        rw [div_le_iff₀ (by positivity : 0 < (a i:ℝ))]
        linarith only [mul_le_mul_of_nonneg_right hks (Nat.cast_nonneg n),
          le_abs_self (c i),le_mul_of_one_le_right (abs_nonneg (c i)) hapos]
      calc
        _ ≤ ∑ x ∈ S, μ (Metric.closedBall x r) :=
          (measure_mono hs).trans (measure_biUnion_finset_le S (fun x => Metric.closedBall x r))
        _ ≤ ∑ _x ∈ S, ENNReal.ofReal (M*r) := Finset.sum_le_sum fun x _ => hball x r hr
        _ = ENNReal.ofReal ((S.card:ℝ)*(M*r)) := by
          rw [Finset.sum_const,← ENNReal.ofReal_nsmul,nsmul_eq_mul]
        _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          unfold R
          rw [mul_assoc (M*(1+(a i:ℝ))),← Real.rpow_add hq',← mul_assoc (S.card:ℝ),mul_comm _ M]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hc' hM.le)
            (Real.rpow_le_rpow_of_exponent_le hq.le he) hr.le (by positivity)
    have he : Prod.mk y ⁻¹' chart i z n = ∅ :=
      eq_empty_of_forall_notMem fun _ hx => hz hx.1
    simp [he]
  refine ⟨κ,M*(1+∑ i,R i),hk,mul_pos hM (add_pos_of_pos_of_nonneg one_pos
    (Finset.sum_nonneg fun i _ => hR i)),fun z n => ?_⟩
  have hchart (i) : η.prod μ (chart i z n) ≤ ENNReal.ofReal (R i*q^(-κ*n)) := by
    rw [Measure.prod_apply (hmeas i z n)]
    apply (lintegral_mono (hslice i z n)).trans
    simp
  apply (hE z n).trans
  rw [mul_assoc,ENNReal.ofReal_mul hM.le]
  apply mul_le_mul_right
  apply (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hchart i)).trans
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (hR i) (by positivity)),
    ← Finset.sum_mul]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left one_pos.le)
    (by positivity))
end

section
open Filter in
open scoped Topology in

open scoped Classical in
private theorem hc32p3 : ((∀ (G I T F : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [T2Space G] [Fintype I] [NontriviallyNormedField F]
      (K : Set G) (H H₀ : I → Subgroup G) (Δ : G → F)
      (pos : I → G → ℝ) (h : ℕ → T → I) (Ω : T → Set G)
      (C q : ℝ),
      IsCompact K → Continuous Δ → 1<q →
      (∀ i, Continuous (pos i) ∧ H₀ i ≤ H i ∧ (∃ u ∈ H i, Δ u≠0) ∧
        (∀ x ∈ K, pos i x=0 → x∈H i) ∧ (∀ x, 0 ≤ pos i x)) →
      (∀ L t, ∀ x ∈ Ω t, ∀ u ∈ H₀ (h L t), x*u ∈ K ∧
        pos (h L t) (x*u) ≤ C*q^(-(L:ℝ))) →
      ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ i,
        ∀ z ∈ closure {z | ∃ t, h L t=i ∧ ∃ x ∈ Ω t, ∃ u ∈ H₀ i, z=x*u},
          ∃ u ∈ H i, Δ (z*u)≠0)) := by
  classical
  intro G I T F _ _ _ _ _ _ K H H₀ Δ pos h Ω C q hK hΔ hq hH hx
  have ht : Tendsto (fun L:ℕ => C*q^(-(L:ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using ((tendsto_rpow_atBot_of_base_gt_one q hq).comp
      (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))).const_mul C
  apply eventually_atTop.mp
  refine eventually_all.mpr fun i => ?_
  let S := {z:G | ∀ u ∈ H i, Δ (z*u) = 0}
  have hs : IsClosed S := by
    unfold S
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun u => isClosed_iInter fun _ =>
      isClosed_eq (hΔ.comp (continuous_mul_const u)) continuous_const
  obtain ⟨hpos,_,⟨u,hu,hu'⟩,hz,hn⟩ := hH i
  have hev : ∀ᶠ L:ℕ in atTop, ∀ z ∈ K ∩ S, C*q^(-(L:ℝ)) < pos i z := by
    by_cases hem : (K ∩ S).Nonempty
    · obtain ⟨z,hz',hmin⟩ := (hK.inter_right hs).exists_isMinOn hem hpos.continuousOn
      have hp : 0 < pos i z := by
        apply lt_of_le_of_ne (hn z)
        intro he
        have hh := hz z hz'.1 he.symm
        have hv := hz'.2 (z⁻¹*u) ((H i).mul_mem ((H i).inv_mem hh) hu)
        rw [mul_inv_cancel_left] at hv
        exact hu' hv
      exact (ht.eventually (gt_mem_nhds hp)).mono fun L hL x hxs => lt_of_lt_of_le hL (hmin hxs)
    · exact Eventually.of_forall fun L z hz' => (hem ⟨z,hz'⟩).elim
  filter_upwards [hev] with L hL
  intro z hz'
  have hh : z ∈ K ∩ {x | pos i x ≤ C*q^(-(L:ℝ))} := by
    refine closure_minimal ?_ (hK.isClosed.inter (isClosed_le hpos continuous_const)) hz'
    rintro y ⟨t,ht',x,hx',v,hv,rfl⟩
    subst i
    exact hx L t x hx' v hv
  by_contra! hbad
  exact (not_lt.mpr hh.2) (hL z ⟨hh.1,hbad⟩)
end

section
open MeasureTheory Set in
open scoped Classical in
private theorem hc32p4 : ((∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
      (μ : MeasureTheory.Measure G) [μ.IsHaarMeasure]
      (I H : Subgroup G) (ν : MeasureTheory.Measure H) [MeasureTheory.IsProbabilityMeasure ν]
      (Ω E : Set G) (t : G) (A B : Finset G) (c : ℝ),
      let orb := fun (x : G) (J : Subgroup G) => {y | ∃ u ∈ J, y=x*u}
      let conj := fun (g : G) => I.map (MulAut.conj g).toMonoidHom
      let J := I ⊓ conj t
      let sat := {y | ∃ x ∈ Ω, ∃ u : H, y=x*u.val}
      IsCompact (I:Set G) → IsCompact (H:Set G) → IsCompact Ω → MeasurableSet E →
      (∀ u : H, MeasureTheory.MeasurePreserving (fun x : G => x*u.val) μ μ) →
      0 ≤ c → (∀ z ∈ sat, ν {u : H | z*u.val∈E} ≤ ENNReal.ofReal c) →
      (∀ z ∈ sat, (∃ x ∈ A, z∈orb x I) ∧ (∃ y ∈ B, z∈orb y (conj t))) →
      (∀ x y z, z ∈ orb x I ∩ orb y (conj t) → orb x I ∩ orb y (conj t)=orb z J) ∧
      μ (Ω ∩ E) ≤ ENNReal.ofReal c*μ sat ∧
      μ (Ω ∩ E) ≤ ENNReal.ofReal c*A.card*B.card*μ (J:Set G))) := by
  classical
  intro G _ _ _ _ _ _ _ μ _ I H ν _ Ω E t A B c orb conj J sat _ hH hΩ hE hmp _ hb hc
  have horb (x z : G) (K : Subgroup G) (hz : z ∈ orb x K) : orb x K = orb z K := by
    obtain ⟨u,hu,rfl⟩ := hz
    ext w
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨u⁻¹*v,K.mul_mem (K.inv_mem hu) hv,by group⟩
    rintro ⟨v,hv,rfl⟩
    exact ⟨u*v,K.mul_mem hu hv,mul_assoc _ _ _⟩
  have inter (x y z : G) (hz : z ∈ orb x I ∩ orb y (conj t)) :
      orb x I ∩ orb y (conj t) = orb z J := by
    rw [horb _ _ _ hz.1,horb _ _ _ hz.2]
    ext w
    constructor
    · rintro ⟨⟨u,hu,rfl⟩,v,hv,h⟩
      obtain rfl := mul_left_cancel h
      exact ⟨u,⟨hu,hv⟩,rfl⟩
    rintro ⟨u,hu,rfl⟩
    exact ⟨⟨u,hu.1,rfl⟩,⟨u,hu.2,rfl⟩⟩
  have hsk : IsCompact sat := by
    have hs' : sat = (fun p : G × G => p.1*p.2) '' (Ω ×ˢ (H:Set G)) := by
      ext y
      constructor
      · rintro ⟨x,hx,u,rfl⟩
        exact ⟨(x,u),⟨hx,u.property⟩,rfl⟩
      rintro ⟨⟨x,u⟩,⟨hx,hu⟩,rfl⟩
      exact ⟨x,hx,⟨u,hu⟩,rfl⟩
    rw [hs']
    exact (hΩ.prod hH).image (continuous_fst.mul continuous_snd)
  have hs := hsk.measurableSet
  have : IsFiniteMeasure (μ.restrict sat) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hsk.measure_lt_top⟩
  have hsat : μ (Ω ∩ E) ≤ ENNReal.ofReal c * μ sat := by
    let S := (fun p : G × H => p.1*p.2.val) ⁻¹' (Ω ∩ E)
    have hm : MeasurableSet (Ω ∩ E) := hΩ.measurableSet.inter hE
    have hS : MeasurableSet S := hm.preimage
      (continuous_fst.mul continuous_snd.subtype_val).measurable
    have he (u : H) : μ.restrict sat ((fun x => (x,u)) ⁻¹' S) = μ (Ω ∩ E) := by
      have hsub : (fun x => (x,u)) ⁻¹' S ⊆ sat :=
        fun z hz => ⟨z*u.val,hz.1,u⁻¹,by simp⟩
      rw [Measure.restrict_apply' hs,inter_eq_left.mpr hsub]
      exact (hmp u).measure_preimage hm.nullMeasurableSet
    calc
      _ = ((μ.restrict sat).prod ν) S := by rw [Measure.prod_apply_symm hS]; simp [he]
      _ ≤ ∫⁻ _ in sat, ENNReal.ofReal c ∂μ := by
        rw [Measure.prod_apply hS]
        apply setLIntegral_mono' hs
        intro z hz
        apply le_trans _ (hb z hz)
        exact measure_mono fun u hu => hu.2
      _ = _ := setLIntegral_const sat _
  refine ⟨inter,hsat,hsat.trans ?_⟩
  let F := fun p : G × G => orb p.1 I ∩ orb p.2 (conj t)
  have hF (p : G × G) : μ (F p) ≤ μ (J:Set G) := by
    rcases (F p).eq_empty_or_nonempty with hz | ⟨z,hz⟩
    · simp [hz]
    have hj : orb z J = (fun u => z⁻¹*u) ⁻¹' (J:Set G) := by
      ext y
      constructor
      · rintro ⟨u,hu,rfl⟩
        simpa using hu
      intro hy
      exact ⟨z⁻¹*y,hy,by group⟩
    unfold F
    rw [inter _ _ _ hz,hj,measure_preimage_mul]
  have hsub : sat ⊆ ⋃ p ∈ A ×ˢ B, F p := by
    intro z hz
    obtain ⟨⟨x,hx,hzx⟩,⟨y,hy,hzy⟩⟩ := hc z hz
    exact mem_iUnion₂.mpr ⟨(x,y),Finset.mem_product.mpr ⟨hx,hy⟩,hzx,hzy⟩
  have hsum : μ sat ≤ A.card * (B.card:ENNReal) * μ (J:Set G) := by
    apply ((measure_mono hsub).trans (measure_biUnion_finset_le (A ×ˢ B) F)).trans
    simpa only [Finset.sum_const,Finset.card_product,nsmul_eq_mul,Nat.cast_mul] using
      Finset.sum_le_sum (s := A ×ˢ B) (fun p _ => hF p)
  simpa only [mul_assoc] using mul_le_mul_right hsum (ENNReal.ofReal c)
end

section
open MeasureTheory in
set_option maxHeartbeats 750000 in

open scoped Classical in
private theorem hc32p5 : (∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [T2Space G] [MeasurableSpace G] [BorelSpace G] (μ : MeasureTheory.Measure G)
      [μ.IsHaarMeasure] (I : Subgroup G) (R : Finset G),
    IsCompact (I:Set G) → IsOpen (I:Set G) →
    let J := fun g : G => I ⊓ I.map (MulAut.conj g).toMonoidHom
    ∃ D : ℕ, 0<D ∧ ∀ t : G, ∀ r ∈ R, ∀ i ∈ I, ∀ k ∈ I,
      μ (J t:Set G) ≤ D*μ (J (i*t*r*k):Set G) ∧
      μ (J (i*t*r*k):Set G) ≤ D*μ (J t:Set G)) := by
  classical
  intro G _ _ _ _ _ _ μ _ I R hI ho J
  have : DiscreteTopology (G ⧸ I) := QuotientGroup.discreteTopology ho
  let F := fun t x : G => (QuotientGroup.mk (x*t) : G ⧸ I)
  have hc (t:G) : Continuous (F t) :=
    QuotientGroup.continuous_mk.comp (continuous_mul_const t)
  have hfin (t:G) : (F t '' (I:Set G)).Finite :=
    (hI.image (hc t)).finite_of_discrete
  let S := fun t => (hfin t).toFinset
  have hmem (t:G) (a:G ⧸ I) : a ∈ S t ↔ ∃ x∈I, F t x = a := by
    rw [show S t = _ from rfl,Set.Finite.mem_toFinset]
    rfl
  have hpos (t:G) : 0 < (S t).card :=
    Finset.card_pos.mpr ⟨F t 1,(hmem _ _).mpr ⟨1,I.one_mem,rfl⟩⟩
  have hmul (t r:G) : (S (t*r)).card ≤ (S t).card * (S r).card := by
    let m := fun z : (G ⧸ I) × (G ⧸ I) => z.1.out • z.2
    have hs : S (t*r) ⊆ ((S t) ×ˢ (S r)).image m := by
      intro a ha
      obtain ⟨x,hx,rfl⟩ := (hmem _ _).mp ha
      let y := (F t x).out⁻¹ * (x*t)
      have hy : y ∈ I := QuotientGroup.eq.mp (QuotientGroup.out_eq' (F t x))
      refine Finset.mem_image.mpr ⟨(F t x,F r y),Finset.mem_product.mpr
        ⟨(hmem _ _).mpr ⟨x,hx,rfl⟩,(hmem _ _).mpr ⟨y,hy,rfl⟩⟩,?_⟩
      change (QuotientGroup.mk ((F t x).out * (y*r)) : G ⧸ I) = QuotientGroup.mk (x*(t*r))
      unfold y
      rw [← mul_assoc,mul_inv_cancel_left,mul_assoc]
    exact (Finset.card_le_card hs).trans (Finset.card_image_le.trans_eq (Finset.card_product _ _))
  have hmeasure (t:G) : μ I = (S t).card * μ (J t:Set G) := by
    let B := fun a:G ⧸ I => (I:Set G) ∩ {x | F t x = a}
    have hb (a) (_:a∈S t) : MeasurableSet (B a) :=
      ho.measurableSet.inter ((isOpen_discrete ({a}:Set (G ⧸ I))).preimage (hc t)).measurableSet
    have hd : Set.PairwiseDisjoint (S t : Set (G ⧸ I)) B := by
      intro a _ b _ hab
      exact Set.disjoint_left.mpr fun x hx hy => hab (hx.2.symm.trans hy.2)
    have hu : (I:Set G) = ⋃ a ∈ S t, B a := by
      ext x
      constructor
      · intro hx
        exact Set.mem_iUnion₂.mpr ⟨F t x,(hmem _ _).mpr ⟨x,hx,rfl⟩,hx,rfl⟩
      · intro hx
        obtain ⟨a,ha,h⟩ := Set.mem_iUnion₂.mp hx
        exact h.1
    have he (a) (ha:a∈S t) : μ (B a) = μ (J t:Set G) := by
      obtain ⟨x,hx,rfl⟩ := (hmem _ _).mp ha
      have hf : B (F t x) = (fun y => x⁻¹*y) ⁻¹' (J t:Set G) := by
        ext y
        change (y∈I ∧ F t y = F t x) ↔ (x⁻¹*y∈I ∧ x⁻¹*y ∈ I.map (MulAut.conj t).toMonoidHom)
        rw [eq_comm,show (F t x = F t y) ↔ (x*t)⁻¹*(y*t)∈I from QuotientGroup.eq]
        constructor
        · rintro ⟨hy,h⟩
          refine ⟨I.mul_mem (I.inv_mem hx) hy, (x*t)⁻¹*(y*t),h,?_⟩
          change t*((x*t)⁻¹*(y*t))*t⁻¹ = x⁻¹*y
          group
        · rintro ⟨hy,z,hz,he⟩
          change t*z*t⁻¹ = x⁻¹*y at he
          refine ⟨by simpa only [mul_inv_cancel_left] using I.mul_mem hx hy, ?_⟩
          rw [show (x*t)⁻¹*(y*t) = t⁻¹*(x⁻¹*y)*t by group,← he]
          rw [show t⁻¹*(t*z*t⁻¹)*t=z by group]
          exact hz
      rw [hf,measure_preimage_mul]
    calc
      μ I = μ (⋃ a∈S t, B a) := congrArg μ hu
      _ = _ := by rw [measure_biUnion_finset hd hb, Finset.sum_congr rfl he,
          Finset.sum_const,nsmul_eq_mul]
  have hs (a b:G) (D:ℕ) (h:(S b).card ≤ (S a).card * D) :
      μ (J a:Set G) ≤ D*μ (J b:Set G) := by
    have hn : ((S a).card:ENNReal) ≠ 0 := by exact_mod_cast (hpos a).ne'
    apply (ENNReal.mul_le_mul_iff_right hn (by finiteness)).mp
    rw [← hmeasure a, hmeasure b,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) bot_le
  have hshift (t i k:G) (hi:i∈I) (hk:k∈I) : S (i*t*k) = S t := by
    have he (x:G) : F (i*t*k) x = F t (x*i) := by
      unfold F
      rw [← mul_assoc,QuotientGroup.mk_mul_of_mem _ hk,← mul_assoc]
    ext a
    rw [hmem,hmem]
    constructor
    · rintro ⟨x,hx,hxa⟩
      exact ⟨x*i,I.mul_mem hx hi,(he x).symm.trans hxa⟩
    · rintro ⟨x,hx,hxa⟩
      exact ⟨x*i⁻¹,I.mul_mem hx (I.inv_mem hi),by rw [he,inv_mul_cancel_right,hxa]⟩
  let d (r:G) := max (S r).card (S r⁻¹).card
  let D := R.sup d + 1
  refine ⟨D,Nat.succ_pos _,?_⟩
  intro t r hr i hi k hk
  have hD : d r ≤ D := (Finset.le_sup hr).trans (Nat.le_succ _)
  have he : S (i*t*r*k) = S (t*r) := by rw [mul_assoc i t r,hshift _ _ _ hi hk]
  constructor
  · apply hs
    rw [he]
    exact (hmul t r).trans (Nat.mul_le_mul_left _ ((le_max_left _ _).trans hD))
  · apply hs
    rw [he]
    have ht := hmul (t*r) r⁻¹
    rw [mul_inv_cancel_right] at ht
    exact ht.trans (Nat.mul_le_mul_left _ ((le_max_right _ _).trans hD))
end

theorem Conjectures.EdgePublic.HcDividedDifferencesAndJointVolume : (by
  classical
  exact ((∀ (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F]
      (d : ℕ) (P : MvPolynomial (Fin d) F),
      P≠0 → ∃ x, MvPolynomial.eval x P≠0) ∧
    (∀ (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F]
      (a : ℕ) (b : ℕ → F) (f : F → F) (q c : ℝ),
      1 < q → ‖b a‖=q^(-c) → (∃ r : ℝ, r < ‖b a‖ ∧ ∀ i > a, ‖b i‖ ≤ r) →
      (∀ x : F, ‖x‖ ≤ 1 → HasSum (fun n => b n*x^n) (f x)) →
      let dd := fun (g : F → F) (x : Fin (a+1) → F) =>
        ∑ i, g (x i)/(∏ j ∈ Finset.univ.erase i, (x i-x j))
      (∀ x : Fin (a+1) → F, Function.Injective x → (∀ i, ‖x i‖ ≤ 1) →
        (∀ n : ℕ, dd (fun t => t^n) x =
          if n<a then 0 else
            ∑ v : Fin (a+1) → Fin (n+1),
              if (∑ i, (v i).val)=n-a then ∏ i, x i^(v i).val else 0) ∧
        ‖dd f x‖=‖b a‖) ∧
      ∀ n : ℕ, let S := {x : F | ‖x‖ ≤ 1 ∧ ‖f x‖ ≤ q^(-(n:ℝ))}
      (a=0 → c < n → S=∅) ∧ (0<a → ∃ C : Finset F,
        C.card ≤ a ∧ (C : Set F) ⊆ S ∧
        ∀ x ∈ S, ∃ y ∈ C, ‖x-y‖ ≤ q^(-((n:ℝ)-c)/a))) ∧
    (∀ (Z H Y F : Type) [MeasurableSpace H] [MeasurableSpace Y]
      [NontriviallyNormedField F] [IsUltrametricDist F] [MeasurableSpace F] [BorelSpace F]
      (ν : MeasureTheory.Measure H) [MeasureTheory.IsProbabilityMeasure ν]
      (η : MeasureTheory.Measure Y) [MeasureTheory.IsProbabilityMeasure η]
      (μ : MeasureTheory.Measure F) [MeasureTheory.SigmaFinite μ]
      (E : Z → ℕ → Set H) (I : Type) [Fintype I] (a : I → ℕ) (c : I → ℝ)
      (q M : ℝ) (b : I → Z → Y → ℕ → F) (f : I → Z → Y → F → F)
      (good : I → Set Z),
      1<q → 0<M → (∀ x r, 0<r → μ (Metric.closedBall x r) ≤ ENNReal.ofReal (M*r)) →
      (∀ i, ∀ z ∈ good i, ∀ y, ‖b i z y (a i)‖=q^(-c i) ∧
        (∃ r : ℝ, r < ‖b i z y (a i)‖ ∧ ∀ k > a i, ‖b i z y k‖ ≤ r) ∧
        ∀ x : F, ‖x‖ ≤ 1 → HasSum (fun k => b i z y k*x^k) (f i z y x)) →
      let chart := fun i z (n : ℕ) => {p : Y × F | z ∈ good i ∧ ‖p.2‖ ≤ 1 ∧
        ‖f i z p.1 p.2‖ ≤ q^(-(n:ℝ))}
      (∀ i z n, MeasurableSet (chart i z n)) →
      (∀ z n, ν (E z n) ≤ ENNReal.ofReal M*(∑ i, (η.prod μ) (chart i z n))) →
      ∃ κ C : ℝ, 0<κ ∧ 0<C ∧ ∀ z n, ν (E z n) ≤ ENNReal.ofReal (C*q^(-κ*n))) ∧
    (∀ (G I T F : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [T2Space G] [Fintype I] [NontriviallyNormedField F]
      (K : Set G) (H H₀ : I → Subgroup G) (Δ : G → F)
      (pos : I → G → ℝ) (h : ℕ → T → I) (Ω : T → Set G)
      (C q : ℝ),
      IsCompact K → Continuous Δ → 1<q →
      (∀ i, Continuous (pos i) ∧ H₀ i ≤ H i ∧ (∃ u ∈ H i, Δ u≠0) ∧
        (∀ x ∈ K, pos i x=0 → x∈H i) ∧ (∀ x, 0 ≤ pos i x)) →
      (∀ L t, ∀ x ∈ Ω t, ∀ u ∈ H₀ (h L t), x*u ∈ K ∧
        pos (h L t) (x*u) ≤ C*q^(-(L:ℝ))) →
      ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ i,
        ∀ z ∈ closure {z | ∃ t, h L t=i ∧ ∃ x ∈ Ω t, ∃ u ∈ H₀ i, z=x*u},
          ∃ u ∈ H i, Δ (z*u)≠0) ∧
    (∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
      (μ : MeasureTheory.Measure G) [μ.IsHaarMeasure]
      (I H : Subgroup G) (ν : MeasureTheory.Measure H) [MeasureTheory.IsProbabilityMeasure ν]
      (Ω E : Set G) (t : G) (A B : Finset G) (c : ℝ),
      let orb := fun (x : G) (J : Subgroup G) => {y | ∃ u ∈ J, y=x*u}
      let conj := fun (g : G) => I.map (MulAut.conj g).toMonoidHom
      let J := I ⊓ conj t
      let sat := {y | ∃ x ∈ Ω, ∃ u : H, y=x*u.val}
      IsCompact (I:Set G) → IsCompact (H:Set G) → IsCompact Ω → MeasurableSet E →
      (∀ u : H, MeasureTheory.MeasurePreserving (fun x : G => x*u.val) μ μ) →
      0 ≤ c → (∀ z ∈ sat, ν {u : H | z*u.val∈E} ≤ ENNReal.ofReal c) →
      (∀ z ∈ sat, (∃ x ∈ A, z∈orb x I) ∧ (∃ y ∈ B, z∈orb y (conj t))) →
      (∀ x y z, z ∈ orb x I ∩ orb y (conj t) → orb x I ∩ orb y (conj t)=orb z J) ∧
      μ (Ω ∩ E) ≤ ENNReal.ofReal c*μ sat ∧
      μ (Ω ∩ E) ≤ ENNReal.ofReal c*A.card*B.card*μ (J:Set G)) ∧
    ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [T2Space G] [MeasurableSpace G] [BorelSpace G] (μ : MeasureTheory.Measure G)
      [μ.IsHaarMeasure] (I : Subgroup G) (R : Finset G),
    IsCompact (I:Set G) → IsOpen (I:Set G) →
    let J := fun g : G => I ⊓ I.map (MulAut.conj g).toMonoidHom
    ∃ D : ℕ, 0<D ∧ ∀ t : G, ∀ r ∈ R, ∀ i ∈ I, ∀ k ∈ I,
      μ (J t:Set G) ≤ D*μ (J (i*t*r*k):Set G) ∧
      μ (J (i*t*r*k):Set G) ≤ D*μ (J t:Set G))) := by
  exact ⟨hc32p0, hc32p1, hc32p2, hc32p3, hc32p4, hc32p5⟩
