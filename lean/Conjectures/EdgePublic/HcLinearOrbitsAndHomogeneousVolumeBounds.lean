import Mathlib

import Conjectures.EdgePublic.HcWeightedShellTailsAndCutoffConvergence

namespace Linear67

open MeasureTheory

theorem firstFive : (∀ (F:Type) [NontriviallyNormedField F] [IsUltrametricDist F]
    [MeasurableSpace F] [BorelSpace F] (d b:ℕ)
    (μ:MeasureTheory.Measure (Fin d → F)) [μ.IsAddHaarMeasure] [MeasureTheory.SigmaFinite μ]
    (ν:MeasureTheory.Measure F) [MeasureTheory.IsProbabilityMeasure ν]
    (T:Type) (A B:T → Set (Fin d → F)) (w:T → ℝ) (v:Fin d → F)
    (ρ:(Fin d → F) → F) (a:F) (q C:ℝ),
    Measurable ρ → 0<b → a≠0 → 1<q → 0<C →
    (∀ t, MeasurableSet (A t) ∧ MeasurableSet (B t) ∧ 0<w t ∧
    μ (B t) ≤ ENNReal.ofReal (C*w t)) →
    (∀ z:F, ∀ r:ℝ, 0<r → ν (Metric.closedBall z r) ≤ ENNReal.ofReal (C*r)) →
    ν {z | ‖z‖≤1}=1 →
    (∀ t, ∀ y ∈ A t, ∀ z:F, ‖z‖≤1 → y+z • v ∈ B t) →
    (∀ y, ∀ x:Fin (b+1) → F, Function.Injective x →
    (∑ i, ρ (y+x i • v)/(∏ j ∈ Finset.univ.erase i, (x i-x j)))=a) →
    ∃ M:ℝ, 0<M ∧ ∀ n:ℕ, (∀ y, ν {z:F | ‖ρ (y+z • v)‖ ≤ q^(-(n:ℝ))} ≤
    ENNReal.ofReal (M*q^(-(n:ℝ)/b)))) := by
  classical
  intro F _ _ _ _ d b μ _ _ ν _ T A B w v ρ a q C hρ hb ha hq hC hAB hν hunit himage hint
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  have ha0 := norm_pos_iff.mpr ha
  let R := max 1 (((b:ℝ) + 1) / ‖a‖) + 1
  have hR1 : 1 ≤ R := (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have hsmall : ((b:ℝ) + 1) / R ^ b < ‖a‖ := by
    have hr : ((b:ℝ) + 1) / ‖a‖ < R ^ b := by
      refine lt_of_lt_of_le ?_ (le_self_pow₀ hR1 hb.ne')
      exact lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
    rw [div_lt_iff₀ (by positivity : 0 < R ^ b), mul_comm]
    exact (div_lt_iff₀ ha0).mp hr
  refine ⟨(b:ℝ) * C * R, by positivity, ?_⟩
  intro n y
  let S := {z:F | ‖ρ (y+z • v)‖ ≤ q^(-(n:ℝ))}
  let r := R * q ^ (-(n:ℝ) / b)
  have hr : 0 < r := by unfold r; positivity
  have hrpow : r^b = R^b * q^(-(n:ℝ)) := by
    unfold r
    rw [mul_pow, ← Real.rpow_mul_natCast hq0.le, div_mul_cancel₀ _ (by positivity : (b:ℝ) ≠ 0)]
  by_contra hfail
  have hout (L : Finset F) (hl : L.card ≤ b) :
      ∃ z ∈ S, ∀ x ∈ L, r < dist z x := by
    by_contra! hn
    have hsub : S ⊆ ⋃ x ∈ L, Metric.closedBall x r := by
      intro z hz
      obtain ⟨x,hx,he⟩ := hn z hz
      exact Set.mem_iUnion₂.mpr ⟨x,hx,Metric.mem_closedBall.mpr he⟩
    apply hfail
    calc
      ν S ≤ ν (⋃ x ∈ L, Metric.closedBall x r) := measure_mono hsub
      _ ≤ ∑ x ∈ L, ν (Metric.closedBall x r) :=
        measure_biUnion_finset_le L (fun x => Metric.closedBall x r)
      _ ≤ ∑ _x ∈ L, ENNReal.ofReal (C*r) := Finset.sum_le_sum fun x _ => hν x r hr
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        refine (mul_le_mul_of_nonneg_right (show (L.card:ℝ) ≤ b by exact_mod_cast hl)
          (by positivity : 0 ≤ C*r)).trans ?_
        unfold r
        exact le_of_eq (by ring)
  have hpack (k : ℕ) (hk : k ≤ b + 1) :
      ∃ L : Finset F, L.card = k ∧ (∀ x ∈ L, x ∈ S) ∧
        ∀ x ∈ L, ∀ z ∈ L, x ≠ z → r < dist x z := by
    induction k with
    | zero => exact ⟨∅, by simp⟩
    | succ k ih =>
      obtain ⟨L,hcard,hs,hsep⟩ := ih (by omega)
      obtain ⟨a',ha',hfar⟩ := hout L (by omega)
      have hnot : a' ∉ L := by
        intro h
        have hx := hfar a' h
        rw [dist_self] at hx
        exact not_lt_of_ge hr.le hx
      refine ⟨insert a' L, by rw [Finset.card_insert_of_notMem hnot, hcard], ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact ha'
        · exact hs x hx
      · intro x hx z hz hne
        rcases Finset.mem_insert.mp hx with rfl | hxl <;>
          rcases Finset.mem_insert.mp hz with rfl | hz
        · exact (hne rfl).elim
        · exact hfar z hz
        · rw [dist_comm]; exact hfar x hxl
        · exact hsep x hxl z hz hne
  obtain ⟨L,hcard,hs,hsep⟩ := hpack (b+1) le_rfl
  let e := (Finset.equivFinOfCardEq hcard).symm
  let x := fun i => (e i).val
  have hx : Function.Injective x := Subtype.val_injective.comp e.injective
  have hden (i : Fin (b+1)) : r^b ≤ ‖∏ j ∈ Finset.univ.erase i, (x i - x j)‖ := by
    rw [norm_prod]
    calc
      r^b = ∏ _j ∈ Finset.univ.erase i, r := by simp
      _ ≤ _ := by
        apply Finset.prod_le_prod₀ (fun _ _ => hr.le)
        intro j hj
        rw [← dist_eq_norm]
        exact (hsep (x i) (e i).property (x j) (e j).property
          (hx.ne (Ne.symm (Finset.ne_of_mem_erase hj)))).le
  apply (not_lt_of_ge (show ‖a‖ ≤ ((b:ℝ)+1) / R^b from ?_)) hsmall
  calc
    ‖a‖ = ‖∑ i, ρ (y+x i • v)/(∏ j ∈ Finset.univ.erase i, (x i-x j))‖ := by
      rw [hint y x hx]
    _ ≤ ∑ i, ‖ρ (y+x i • v)/(∏ j ∈ Finset.univ.erase i, (x i-x j))‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin (b+1), 1 / R^b := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_div]
      refine (div_le_div₀ (by positivity : 0 ≤ q^(-(n:ℝ))) (hs (x i) (e i).property)
        (pow_pos hr b) (hden i)).trans ?_
      rw [hrpow]
      exact le_of_eq (by field_simp)
    _ = _ := by simp [nsmul_eq_mul, div_eq_mul_inv]

end Linear67

namespace Linear67

open Polynomial

theorem partFour : (∀ (F:Type) [NontriviallyNormedField F] [IsUltrametricDist F]
    (d b:ℕ) (P:MvPolynomial (Fin d) F)
    (Y:Set (Fin d → F)) (T:Type) (t:T → (Fin d → F) ≃ₗ[F] (Fin d → F)),
    let f := fun y => MvPolynomial.eval y P
    0<b → (∃ y ∈ Y, f y ≠ 0) → (∀ a, ∀ y ∈ Y, t a y=y) →
    (∀ c:F, ∀ y, f (c • y)=c^b*f y) → (∀ a y, f (t a y)=f y) →
    ∃ v ∈ Y, f v≠0 ∧ (∀ a, t a v=v) ∧ ∀ y,
    (∃ R:Polynomial F, R.natDegree=b ∧ R.coeff b=f v ∧ ∀ z:F, f (y+z • v)=R.eval z) ∧
    ∀ x:Fin (b+1) → F, Function.Injective x →
      (∑ i, f (y+x i • v)/(∏ j ∈ Finset.univ.erase i, (x i-x j)))=f v) := by
  classical
  intro F _ _ d b P Y T t f _hb hY ht hhom _hinv
  obtain ⟨v, hv, hfv⟩ := hY
  refine ⟨v, hv, hfv, fun a => ht a v hv, ?_⟩
  intro y
  let line (u w : Fin d → F) : Polynomial F :=
    MvPolynomial.eval₂Hom C (fun i => C (u i) + X * C (w i)) P
  have heval (u w : Fin d → F) (z : F) : f (u + z • w) = (line u w).eval z := by
    have he : MvPolynomial.eval (u + z • w) =
        (evalRingHom z).comp (MvPolynomial.eval₂Hom C (fun i => C (u i) + X * C (w i))) := by
      ext <;> simp [Pi.add_apply, Pi.smul_apply]
      exact mul_comm _ _
    exact DFunLike.congr_fun he P
  let R := line y v
  let S := line v y
  have hR (z : F) : f (y + z • v) = R.eval z := heval y v z
  have hS (z : F) : f (v + z • y) = S.eval z := heval v y z
  have hzero : S.coeff 0 = f v := by
    rw [coeff_zero_eq_eval_zero, ← hS]
    simp
  have hS0 : S.coeff 0 ≠ 0 := by rwa [hzero]
  have heq : R * X^(S.natDegree+1) = S.reverse * X^(b+1) := by
    apply Polynomial.funext
    intro z
    rw [eval_mul, eval_mul, eval_pow, eval_pow, eval_X]
    by_cases hz : z = 0
    · simp [hz]
    have hrel : R.eval z = z^b * S.eval z⁻¹ := by
      rw [← hR, ← hS, ← hhom, smul_add, smul_inv_smul₀ hz, add_comm]
    let : Invertible z⁻¹ := invertibleOfNonzero (inv_ne_zero hz)
    have hrev := eval₂_reverse_mul_pow (RingHom.id F) z⁻¹ S
    rw [invOf_eq_inv, inv_inv, eval₂_id, eval₂_id, inv_pow] at hrev
    rw [hrel, ← hrev, pow_succ, pow_succ]
    have hp : z^S.natDegree ≠ 0 := pow_ne_zero _ hz
    field_simp
  have hlead : R.leadingCoeff = f v := by
    have h := congrArg Polynomial.leadingCoeff heq
    rwa [leadingCoeff_mul_X_pow, leadingCoeff_mul_X_pow, reverse_leadingCoeff,
      trailingCoeff_eq_coeff_zero hS0, hzero] at h
  have hRne : R ≠ 0 := leadingCoeff_ne_zero.mp (hlead.trans_ne hfv)
  have hSne : S.reverse ≠ 0 := by
    intro h
    have hz := reverse_eq_zero.mp h
    exact hS0 (by simp [hz])
  have hdeg : R.natDegree = b := by
    have he := congrArg Polynomial.natDegree heq
    rw [natDegree_mul_X_pow _ hRne, natDegree_mul_X_pow _ hSne, reverse_natDegree,
      natTrailingDegree_eq_zero.mpr (.inr hS0)] at he
    omega
  have hcoeff : R.coeff b = f v := by rw [← hdeg]; exact hlead
  refine ⟨⟨R, hdeg, hcoeff, hR⟩, ?_⟩
  intro x hx
  have hlt : R.degree < (Finset.univ : Finset (Fin (b+1))).card := by
    apply lt_of_le_of_lt degree_le_natDegree
    rw [hdeg, Finset.card_univ, Fintype.card_fin]
    exact_mod_cast Nat.lt_succ_self b
  have hlag := Lagrange.coeff_eq_sum (s := Finset.univ) hx.injOn hlt
  simpa only [Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, hcoeff, hR] using hlag.symm

end Linear67

namespace Linear67

open Filter
open scoped Topology

theorem partOne :
(∀ (F:Type) [Field F] (r:ℕ) (m u:Matrix (Fin r) (Fin r) F),
    (m*u-u*m)= -(u*m-m*u) ∧
    (∀ t:F, (1-t • u)*m*(1+t • u)=m+t • (m*u-u*m)-t^2 • (u*m*u)) ∧
    ∀ t:F, (1+t • u)*m*(1-t • u)=m-t • (m*u-u*m)-t^2 • (u*m*u)) := by
  intro F _ r m u
  refine ⟨(neg_sub _ _).symm, ?_, ?_⟩
  all_goals
    intro t
    simp only [sub_mul, add_mul, mul_add, mul_sub, one_mul, mul_one, smul_mul_assoc,
      mul_smul_comm, smul_sub, smul_add, smul_smul, sq, mul_assoc]
    abel

theorem partTwo :
(∀ (G V E:Type) [Group G] [AddCommGroup V] [DistribMulAction G V]
    [NormedAddCommGroup E] [CompleteSpace E]
    (z:V) (m:E → V) (e b:E → G) (pr:V → E) (i:E →+ V)
    (U:Set G) (T inv err:E → E) (rev:E → E → E) (B r:ℝ),
    let X:={u:E | ‖u‖≤1}
    let Y:={u:E | ‖u‖≤r}
    0<B → 0≤r → B*r<1 →
    (∀ y∈Y, inv y∈X ∧ T (inv y)=y ∧
    ∀ t∈Y, ‖inv y-inv t‖≤B*‖y-t‖) →
    (∀ u∈X, ‖err u‖≤r ∧ (∀ w∈X, ‖err u-err w‖≤r*‖u-w‖) ∧
    pr ((e u)⁻¹ • z)=T u+err u ∧
    (pr ((e u)⁻¹ • z)=0 → ∃ v∈Y, (e u)⁻¹ • z=i v+m u) ∧
    (∀ v∈Y, b (rev u v) • m u-m u=i v ∧ e u*b (rev u v)∈U)) →
    ∃ u∈X, ∃ v∈Y, pr ((e u)⁻¹ • z)=0 ∧
    let h:=e u*b (rev u v)
    h∈U ∧ h⁻¹ • z=m u ∧ ∀ s:G, s • m u=m u → (h*s⁻¹*h⁻¹) • z=z) := by
  intro G V E _ _ _ _ _ z m e b pr i U T inv err rev B r X Y hB hr hBr hi hu
  have he (u : X) : -err u.val ∈ Y := by
    change ‖-err u.val‖ ≤ r
    rw [norm_neg]
    exact (hu _ u.property).1
  let R : X → X := fun u => ⟨inv (-err u.val), (hi _ (he u)).1⟩
  let κ : NNReal := ⟨B * r, mul_nonneg hB.le hr⟩
  have hR : ContractingWith κ R := by
    refine ⟨NNReal.coe_lt_one.mp hBr, lipschitzWith_iff_dist_le_mul.mpr ?_⟩
    intro u w
    change dist (inv (-err u.val)) (inv (-err w.val)) ≤ B * r * dist u.val w.val
    rw [dist_eq_norm, dist_eq_norm, mul_assoc]
    apply ((hi _ (he u)).2.2 _ (he w)).trans
    rw [neg_sub_neg, norm_sub_rev]
    exact mul_le_mul_of_nonneg_left ((hu _ u.property).2.1 _ w.property) hB.le
  have hclosed : IsClosed X := isClosed_le continuous_norm continuous_const
  let : CompleteSpace X := hclosed.isComplete.completeSpace_coe
  let : Nonempty X := ⟨⟨0, by simp [X]⟩⟩
  let u := ContractingWith.fixedPoint R hR
  have hfix : inv (-err u.val) = u.val :=
    congrArg Subtype.val (show R u = u from hR.fixedPoint_isFixedPt)
  have hT := (hi _ (he u)).2.1
  rw [hfix] at hT
  have hp : pr ((e u.val)⁻¹ • z) = 0 := by
    rw [(hu _ u.property).2.2.1, hT, neg_add_cancel]
  obtain ⟨v, hv, hz⟩ := (hu _ u.property).2.2.2.1 hp
  obtain ⟨hb, hU⟩ := (hu _ u.property).2.2.2.2 v hv
  let h := e u.val * b (rev u.val v)
  have hh : h⁻¹ • z = m u.val := by
    unfold h
    rw [mul_inv_rev, mul_smul, hz, ← hb, sub_add_cancel, inv_smul_smul]
  refine ⟨u.val, u.property, v, hv, hp, hU, hh, ?_⟩
  intro s hs
  change (h * s⁻¹ * h⁻¹) • z = z
  rw [mul_smul, hh, mul_smul, inv_smul_eq_iff.mpr hs.symm]
  exact (inv_smul_eq_iff.mp hh).symm

theorem partThree :
(∀ (N V:Type) [AddCommGroup N] [AddCommGroup V] [MeasurableSpace N]
    (ν:MeasureTheory.Measure N) (i:N →+ V) (f:V → ℂ) (M:V) (U:Set N),
    (∀ y, (∫ x, f (y+i x) ∂ν)=0) → MeasurableSet U →
    Function.support (fun x => f (M+i x)) ⊆ U → (∫ x in U, f (M+i x) ∂ν)=0) := by
  intro N V _ _ _ ν i f M U h _ hs
  rw [MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x hx => by_contra fun hne => hx (hs hne))]
  exact h M

theorem partSix :
(∀ (G V J:Type) [Group G] [MulAction G V] (Λ:Subgroup G)
    (Y:V) (K:Set V) (cell:J → Set G) (hgt:J → ℕ) (short:Set J),
    (∀ c ∈ Λ, c • Y=Y) → (∀ h:G, ∃ j, h ∈ cell j) →
    (∀ j, j ∉ short → ∀ h ∈ cell j, h⁻¹ • Y ∈ K →
    ∃ c ∈ Λ, ∃ i, c*h ∈ cell i ∧ hgt i<hgt j) →
    ∀ h:G, h⁻¹ • Y ∈ K → ∃ c ∈ Λ, ∃ j ∈ short, c*h ∈ cell j ∧
    (c*h)⁻¹ • Y=h⁻¹ • Y) := by
  classical
  intro G V J _ _ Λ Y K cell hgt short hY hcov hdown h hh
  let P := fun n : ℕ => ∃ c ∈ Λ, ∃ j, c * h ∈ cell j ∧ hgt j = n
  obtain ⟨j₀, hj₀⟩ := hcov h
  have hex : ∃ n, P n := ⟨hgt j₀, 1, Λ.one_mem, j₀, by simpa using hj₀, rfl⟩
  obtain ⟨c, hc, j, hj, he⟩ := Nat.find_spec hex
  have heq : (c*h)⁻¹ • Y = h⁻¹ • Y := by
    rw [mul_inv_rev, mul_smul, hY _ (Λ.inv_mem hc)]
  refine ⟨c, hc, j, ?_, hj, heq⟩
  by_contra hn
  obtain ⟨d, hd, i, hi, hlt⟩ := hdown j hn _ hj (heq.symm ▸ hh)
  apply Nat.find_min hex (hlt.trans_eq he)
  exact ⟨d*c, Λ.mul_mem hd hc, i, by rwa [mul_assoc], rfl⟩

theorem partSeven :
(∀ (V I:Type) [TopologicalSpace V] (x:V) (u:I → V → ℂ)
    (H:ℕ → Finset I) (S:Finset I) (O:Set V),
    Monotone H → (∀ i, ∃ n, i ∈ H n) → IsOpen O → x ∈ O →
    (∀ y ∈ O, ∀ i, i ∉ S → u i y=0) →
    (∀ i ∈ S, ∃ K:Set V, IsOpen K ∧ x ∈ K ∧ ∀ y ∈ K, u i y=u i x) →
    ∃ n:ℕ, ∃ K:Set V, IsOpen K ∧ x ∈ K ∧ ∀ k≥n, ∀ y ∈ K,
    (∑ i ∈ H k, u i y)=(∑ i ∈ S, u i x)) := by
  classical
  intro V I _ x u H S O hmono hcov hO hx hout hloc
  have hlarge : ∀ᶠ k in atTop, ∀ i ∈ S, i ∈ H k := by
    apply (eventually_all_finset S).mpr
    intro i _
    obtain ⟨n, hn⟩ := hcov i
    exact (eventually_ge_atTop n).mono fun k hk => hmono hk hn
  obtain ⟨n, hn⟩ := eventually_atTop.mp hlarge
  have hlocal : ∀ᶠ y in 𝓝 x, ∀ i ∈ S, u i y = u i x := by
    apply (eventually_all_finset S).mpr
    intro i hi
    obtain ⟨K, hK, hxK, h⟩ := hloc i hi
    exact (hK.eventually_mem hxK).mono h
  obtain ⟨K, hsub, hK, hxK⟩ := mem_nhds_iff.mp ((hO.eventually_mem hx).and hlocal)
  refine ⟨n, K, hK, hxK, ?_⟩
  intro k hk y hy
  have hS : S ⊆ H k := fun _ hi => hn k hk _ hi
  have hm : y ∈ O ∧ ∀ i ∈ S, u i y = u i x := hsub hy
  exact (Finset.sum_subset hS (fun i _ hi => hout y hm.1 i hi)).symm.trans
    (Finset.sum_congr rfl hm.2)

end Linear67

namespace Linear67
open MeasureTheory Set TopologicalSpace

theorem fieldBasis {F:Type} [NontriviallyNormedField F] [IsUltrametricDist F]
    [MeasurableSpace F] [BorelSpace F] {d:ℕ}
    (μ:Measure (Fin d → F)) [μ.IsAddHaarMeasure] [SigmaFinite μ] (i:Fin d) :
    SecondCountableTopology F := by
  classical
  let R := fun n : ℕ => (1:ℝ) / (n+1)
  have hR (n) : 0 < R n := by unfold R; positivity
  let S := fun n => Set.range (fun x : F => Metric.ball x (R n))
  have cr (n:ℕ) : (S n).Countable := by
    let A := fun s : S n => (fun x : Fin d → F => x i) ⁻¹' s.val
    have hA (s:S n) : MeasurableSet (A s) := by
      obtain ⟨s,x,rfl⟩ := s
      exact (measurable_pi_apply i) Metric.isOpen_ball.measurableSet
    have hd : Pairwise (Function.onFun Disjoint A) := by
      rintro ⟨u,x,rfl⟩ ⟨v,y,rfl⟩ h
      have hd := (IsUltrametricDist.ball_eq_or_disjoint x y (R n)).resolve_left
        (fun he => h (Subtype.ext he))
      exact Disjoint.preimage _ hd
    have hp (s:S n) : 0 < μ (A s) := by
      obtain ⟨s,x,rfl⟩ := s
      exact (Metric.isOpen_ball.preimage (continuous_apply i)).measure_pos μ
        ⟨fun _ => x, Metric.mem_ball_self (hR n)⟩
    have hc := Measure.countable_meas_pos_of_disjoint_iUnion (μ:=μ) hA hd
    rw [show {s | 0 < μ (A s)} = univ from Set.eq_univ_of_forall hp] at hc
    exact Set.countable_coe_iff.mp (Set.countable_univ_iff.mp hc)
  have hb : IsTopologicalBasis (⋃ n, S n) := by
    apply isTopologicalBasis_of_isOpen_of_nhds
    · intro U h
      obtain ⟨n,x,rfl⟩ := mem_iUnion.mp h
      exact Metric.isOpen_ball
    intro x U hx hu
    obtain ⟨n,_,hn⟩ := Metric.nhds_basis_ball_inv_nat_succ.mem_iff.mp (hu.mem_nhds hx)
    exact ⟨Metric.ball x (R n),mem_iUnion.mpr ⟨n,x,rfl⟩,
      Metric.mem_ball_self (hR n),hn⟩
  exact hb.secondCountableTopology (Set.countable_iUnion cr)
end Linear67

namespace Linear67
open MeasureTheory Set
open scoped ENNReal

set_option maxHeartbeats 800000 in
theorem partFive : (∀ (F:Type) [NontriviallyNormedField F] [IsUltrametricDist F]
    [MeasurableSpace F] [BorelSpace F] (d b:ℕ)
    (μ:MeasureTheory.Measure (Fin d → F)) [μ.IsAddHaarMeasure] [MeasureTheory.SigmaFinite μ]
    (ν:MeasureTheory.Measure F) [MeasureTheory.IsProbabilityMeasure ν]
    (T:Type) (A B:T → Set (Fin d → F)) (w:T → ℝ) (v:Fin d → F)
    (ρ:(Fin d → F) → F) (a:F) (q C:ℝ),
    Measurable ρ → 0<b → a≠0 → 1<q → 0<C →
    (∀ t, MeasurableSet (A t) ∧ MeasurableSet (B t) ∧ 0<w t ∧
    μ (B t) ≤ ENNReal.ofReal (C*w t)) →
    (∀ z:F, ∀ r:ℝ, 0<r → ν (Metric.closedBall z r) ≤ ENNReal.ofReal (C*r)) →
    ν {z | ‖z‖≤1}=1 →
    (∀ t, ∀ y ∈ A t, ∀ z:F, ‖z‖≤1 → y+z • v ∈ B t) →
    (∀ y, ∀ x:Fin (b+1) → F, Function.Injective x →
    (∑ i, ρ (y+x i • v)/(∏ j ∈ Finset.univ.erase i, (x i-x j)))=a) →
    ∃ M:ℝ, 0<M ∧ ∀ n:ℕ, (∀ y, ν {z:F | ‖ρ (y+z • v)‖ ≤ q^(-(n:ℝ))} ≤
    ENNReal.ofReal (M*q^(-(n:ℝ)/b))) ∧
    ∀ t, μ {y | y ∈ A t ∧ ‖ρ y‖ ≤ q^(-(n:ℝ))} ≤
      ENNReal.ofReal (M*q^(-(n:ℝ)/b)*w t)) := by
  classical
  intro F _ _ _ _ d b μ _ _ ν _ T A B w v ρ a q C hm hb ha hq hC hAB hν hball hadd hpoly
  obtain ⟨M,hM,hsmall⟩ := firstFive F d b μ ν T A B w v ρ a q C hm hb ha hq hC hAB hν hball hadd hpoly
  have qp : 0 < q := zero_lt_one.trans hq
  have htrans : Measurable (fun p : (Fin d → F) × F => p.1 + p.2 • v) := by
    apply measurable_pi_iff.mpr
    intro i
    let : SecondCountableTopology F := fieldBasis μ i
    exact (((measurable_pi_apply i).comp measurable_fst).add (measurable_snd.mul_const (v i)))
  refine ⟨M*(1+C),by positivity,?_⟩
  intro n
  let L := q^(-(n:ℝ)/b)
  have hL : 0 < L := by unfold L; positivity
  constructor
  · intro y
    refine (hsmall n y).trans (ENNReal.ofReal_le_ofReal ?_)
    gcongr
    nlinarith
  intro t
  obtain ⟨hA,hB,hw,hvol⟩ := hAB t
  let W := {y | y ∈ A t ∧ ‖ρ y‖ ≤ q^(-(n:ℝ))}
  let D := {z : F | ‖z‖ ≤ 1}
  let S := {p : (Fin d → F) × F | p.1 + p.2 • v ∈ W ∧ p.2 ∈ D}
  have hW : MeasurableSet W := hA.inter (measurableSet_le hm.norm measurable_const)
  have hD : MeasurableSet D := measurableSet_le measurable_id.norm measurable_const
  have hS : MeasurableSet S := (htrans hW).inter (measurable_snd hD)
  have hbase : μ W = (μ.prod ν) S := by
    rw [Measure.prod_apply_symm hS]
    have he (z : F) : μ ((fun y => (y,z)) ⁻¹' S) = D.indicator (fun _ => μ W) z := by
      by_cases hz : z ∈ D
      · rw [indicator_of_mem hz]
        simp only [S,preimage_ofPred_eq,hz,and_true]
        exact measure_preimage_add_right μ (z • v) W
      · simp [S,hz]
    simp_rw [he]
    rw [lintegral_indicator hD,setLIntegral_const]
    exact (show μ W * ν D = μ W by rw [show ν D = 1 from hball,mul_one]).symm
  have hsec (y : Fin d → F) :
      ν (Prod.mk y ⁻¹' S) ≤ (B t).indicator (fun _ => ENNReal.ofReal (M*L)) y := by
    by_cases hy : y ∈ B t
    · rw [indicator_of_mem hy]
      refine le_trans (measure_mono ?_) (hsmall n y)
      exact fun _ hz => hz.1.2
    · have hnone : Prod.mk y ⁻¹' S = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro z hz
        have ht := hadd t (y+z • v) hz.1.1 (-z) (by rw [norm_neg]; exact hz.2)
        exact hy (by simpa [neg_smul] using ht)
      rw [hnone,measure_empty]
      exact bot_le
  calc
    μ W = (μ.prod ν) S := hbase
    _ ≤ ∫⁻ y, (B t).indicator (fun _ => ENNReal.ofReal (M*L)) y ∂μ := by
      rw [Measure.prod_apply hS]; exact lintegral_mono hsec
    _ = ENNReal.ofReal (M*L)*μ (B t) := by rw [lintegral_indicator hB,setLIntegral_const]
    _ ≤ ENNReal.ofReal (M*L)*ENNReal.ofReal (C*w t) := by gcongr
    _ ≤ _ := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      change M * L * (C * w t) ≤ M * (1+C) * L * w t
      nlinarith [mul_pos (mul_pos hM hL) hw]
end Linear67

namespace Linear67
open Filter
theorem partEight : ∀ (X Y:Type*) [MeasurableSpace X] [MeasurableSpace Y]
    (μ:MeasureTheory.Measure X) [MeasureTheory.IsFiniteMeasure μ]
    (η:MeasureTheory.Measure Y) [MeasureTheory.IsProbabilityMeasure η]
    (v:X → WithTop ℤ) (d D:ℕ) (orbital:Bool)
    (q σ b B δ ε:ℝ)
    (F:Option NNReal → X → ℂ) (cut:NNReal → Finset ℕ)
    (term:ℕ → X → ℂ) (Z:Type) [MeasurableSpace Z] (ν:MeasureTheory.Measure Z)
    (f:ℕ → X → Z → ℂ)
    (A:ℕ → Finset ℕ) (w:ℕ → ℕ → ℝ)
    (g:Option NNReal → ℕ → ℕ → Y × X → ℂ),
  let κ:ℝ := 1/D
  let deg := if orbital then 2*d else d
  0<D → 1 < q → 0 ≤ σ → 0 ≤ δ → 0 ≤ ε → δ+σ*ε<κ → 0 < b → 0 < B →
  (∀ n:ℤ, MeasurableSet {x:X | v x ≤ (n:WithTop ℤ)}) →
  (∀ τ, Measurable (F τ)) →
  (∀ τ n a, Measurable (g τ n a)) →
  (∀ n:ℕ,
    μ {x:X | ((n:ℤ):WithTop ℤ) ≤ v x} ≤
    ENNReal.ofReal (B * q ^ (-κ * (n:ℝ)))) →
  (∀ n:ℕ, ((A n).card:ℝ) ≤ B * (1 + (n:ℝ)) ^ deg) →
  (∀ n a, a ∈ A n → 0 < w n a) →
  (∀ τ n a, a ∈ A n → ∀ y x,
    v x = ((n:ℤ):WithTop ℤ) → ‖g τ n a (y,x)‖ ≤ B / w n a) →
  (∀ τ n a, a ∈ A n → ∀ y,
    μ {x:X | v x = ((n:ℤ):WithTop ℤ) ∧ g τ n a (y,x) ≠ 0} ≤
    ENNReal.ofReal (B * q ^ (-κ * (n:ℝ)) * w n a)) →
  (∀ τ (n:ℕ) x, v x = ((n:ℤ):WithTop ℤ) →
    ENNReal.ofReal ‖F τ x‖ ≤
    ∑ a ∈ A n, MeasureTheory.lintegral η (fun y => ENNReal.ofReal ‖g τ n a (y,x)‖)) →
  (∀ τ (n:ℕ) x, v x ≤ ((n:ℤ):WithTop ℤ) →
    ‖F τ x‖ ≤ B * (1+(n:ℝ))^deg * q ^ (σ*(n:ℝ))) →
  Monotone cut → (∀ H x, F (some H) x=∑ i∈cut H, term i x) →
  (∀ x, v x≠⊤ → Filter.Tendsto (fun H => F (some H) x) Filter.atTop (nhds (F none x))) →
  (∀ i x, (∫ z, f i x z ∂ν)=0) →
  (∀ (n:ℕ) x, v x≤((n:ℤ):WithTop ℤ) →
    ∀ i, i∉cut (Real.toNNReal (b*((n:ℝ)+1))) →
    ∃ c:ℂ, term i x=c*(∫ z, f i x z ∂ν)) →
  ∀ (sing:X → ENNReal),
  let weight := fun x => if v x = ⊤ then sing x else
    ENNReal.ofReal (q^(δ*(((v x).untopD (0:ℤ):ℤ):ℝ)))
  let p := 1+ε
  let gap := κ-δ-σ*ε
  let shell := fun n:ℕ => {x:X | ((n:ℤ):WithTop ℤ) ≤ v x}
  let tail := fun τ n => MeasureTheory.lintegral (μ.restrict (shell n))
    (fun x => (ENNReal.ofReal ‖F τ x‖)^p * weight x)
  (∀ (H:NNReal) (n:ℕ), b*((n:ℝ)+1)≤(H:ℝ) →
    ∀ x, v x≤((n:ℤ):WithTop ℤ) → F (some H) x=F none x) ∧
  μ {x:X | v x=⊤}=0 ∧
  ∃ C:ℝ, 0<C ∧
    (∀ τ (n:ℕ),
    MeasureTheory.lintegral (μ.restrict {x:X | v x=((n:ℤ):WithTop ℤ)})
      (fun x => ENNReal.ofReal ‖F τ x‖) ≤
      ENNReal.ofReal (C*(1+(n:ℝ))^deg*q^(-κ*(n:ℝ)))) ∧
    (∀ τ (n:ℕ), tail τ n ≤
    ENNReal.ofReal (C*(1+(n:ℝ))^((deg:ℝ)*p)*q^(-gap*(n:ℝ)))) ∧
    (∀ τ, MeasureTheory.lintegral μ
    (fun x => (ENNReal.ofReal ‖F τ x‖)^p * weight x) < ⊤) ∧
    (∀ H:NNReal, MeasureTheory.lintegral μ
    (fun x => (ENNReal.ofReal ‖F (some H) x-F none x‖)^p * weight x) ≤
      ENNReal.ofReal (C*q^(-(gap/(2*b))*(H:ℝ)))) ∧
    (δ=0 → (1+σ)*ε<κ → ∀ n:ℕ, ∀ H:NNReal,
    tail (some H) n + tail none n ≤ ENNReal.ofReal (C*q^(-ε*(n:ℝ)))) := by
  classical
  intro X Y _ _ μ _ η _ v d D orbital q σ b B δ ε F cut term Z _ ν f A w g κ deg
    hD hq hσ hδ hε hgap hb hB hv hF hg hmass hA hw hgB hgS hdom hpoint hmono hsum hlim hz hvan sing
  have hk : 0 < κ := by unfold κ; positivity
  have hstab (H : NNReal) (n:ℕ) (hh : b*((n:ℝ)+1) ≤ (H:ℝ)) (x : X)
      (hx:v x≤((n:ℤ):WithTop ℤ)) : F (some H) x = F none x := by
    have hnt : v x ≠ ⊤ := ne_of_lt (hx.trans_lt (WithTop.coe_lt_top _))
    refine tendsto_nhds_unique (f := fun L : NNReal => F (some L) x)
      (tendsto_const_nhds.congr' ?_) (hlim x hnt)
    filter_upwards [eventually_ge_atTop H] with L hL
    rw [hsum,hsum]
    apply Finset.sum_subset (hmono hL)
    intro i _ hi
    obtain ⟨c,hc⟩ := hvan n x hx i (fun hm => hi (hmono (Real.toNNReal_le_iff_le_coe.mpr hh) hm))
    rw [hc,hz,mul_zero]
  refine ⟨hstab,?_⟩
  exact Conjectures.EdgePublic.HcWeightedShellTailsAndCutoffConvergence.2.2
    X Y μ η v deg q κ σ b B δ ε F A w g hq hk hσ hδ hε hgap hb hB hv hF hg hmass hA hw hgB hgS
      hdom hpoint hstab sing
end Linear67

open Linear67

theorem Conjectures.EdgePublic.HcLinearOrbitsAndHomogeneousVolumeBounds : (by
  classical
  exact ((∀ (F:Type) [Field F] (r:ℕ) (m u:Matrix (Fin r) (Fin r) F),
    (m*u-u*m)= -(u*m-m*u) ∧
    (∀ t:F, (1-t • u)*m*(1+t • u)=m+t • (m*u-u*m)-t^2 • (u*m*u)) ∧
    ∀ t:F, (1+t • u)*m*(1-t • u)=m-t • (m*u-u*m)-t^2 • (u*m*u)) ∧
  (∀ (G V E:Type) [Group G] [AddCommGroup V] [DistribMulAction G V]
    [NormedAddCommGroup E] [CompleteSpace E]
    (z:V) (m:E → V) (e b:E → G) (pr:V → E) (i:E →+ V)
    (U:Set G) (T inv err:E → E) (rev:E → E → E) (B r:ℝ),
    let X:={u:E | ‖u‖≤1}
    let Y:={u:E | ‖u‖≤r}
    0<B → 0≤r → B*r<1 →
    (∀ y∈Y, inv y∈X ∧ T (inv y)=y ∧
    ∀ t∈Y, ‖inv y-inv t‖≤B*‖y-t‖) →
    (∀ u∈X, ‖err u‖≤r ∧ (∀ w∈X, ‖err u-err w‖≤r*‖u-w‖) ∧
    pr ((e u)⁻¹ • z)=T u+err u ∧
    (pr ((e u)⁻¹ • z)=0 → ∃ v∈Y, (e u)⁻¹ • z=i v+m u) ∧
    (∀ v∈Y, b (rev u v) • m u-m u=i v ∧ e u*b (rev u v)∈U)) →
    ∃ u∈X, ∃ v∈Y, pr ((e u)⁻¹ • z)=0 ∧
    let h:=e u*b (rev u v)
    h∈U ∧ h⁻¹ • z=m u ∧ ∀ s:G, s • m u=m u → (h*s⁻¹*h⁻¹) • z=z) ∧
  (∀ (N V:Type) [AddCommGroup N] [AddCommGroup V] [MeasurableSpace N]
    (ν:MeasureTheory.Measure N) (i:N →+ V) (f:V → ℂ) (M:V) (U:Set N),
    (∀ y, (∫ x, f (y+i x) ∂ν)=0) → MeasurableSet U →
    Function.support (fun x => f (M+i x)) ⊆ U → (∫ x in U, f (M+i x) ∂ν)=0) ∧
  (∀ (F:Type) [NontriviallyNormedField F] [IsUltrametricDist F]
    (d b:ℕ) (P:MvPolynomial (Fin d) F)
    (Y:Set (Fin d → F)) (T:Type) (t:T → (Fin d → F) ≃ₗ[F] (Fin d → F)),
    let f := fun y => MvPolynomial.eval y P
    0<b → (∃ y ∈ Y, f y ≠ 0) → (∀ a, ∀ y ∈ Y, t a y=y) →
    (∀ c:F, ∀ y, f (c • y)=c^b*f y) → (∀ a y, f (t a y)=f y) →
    ∃ v ∈ Y, f v≠0 ∧ (∀ a, t a v=v) ∧ ∀ y,
    (∃ R:Polynomial F, R.natDegree=b ∧ R.coeff b=f v ∧ ∀ z:F, f (y+z • v)=R.eval z) ∧
    ∀ x:Fin (b+1) → F, Function.Injective x →
      (∑ i, f (y+x i • v)/(∏ j ∈ Finset.univ.erase i, (x i-x j)))=f v) ∧
  (∀ (F:Type) [NontriviallyNormedField F] [IsUltrametricDist F]
    [MeasurableSpace F] [BorelSpace F] (d b:ℕ)
    (μ:MeasureTheory.Measure (Fin d → F)) [μ.IsAddHaarMeasure] [MeasureTheory.SigmaFinite μ]
    (ν:MeasureTheory.Measure F) [MeasureTheory.IsProbabilityMeasure ν]
    (T:Type) (A B:T → Set (Fin d → F)) (w:T → ℝ) (v:Fin d → F)
    (ρ:(Fin d → F) → F) (a:F) (q C:ℝ),
    Measurable ρ → 0<b → a≠0 → 1<q → 0<C →
    (∀ t, MeasurableSet (A t) ∧ MeasurableSet (B t) ∧ 0<w t ∧
    μ (B t) ≤ ENNReal.ofReal (C*w t)) →
    (∀ z:F, ∀ r:ℝ, 0<r → ν (Metric.closedBall z r) ≤ ENNReal.ofReal (C*r)) →
    ν {z | ‖z‖≤1}=1 →
    (∀ t, ∀ y ∈ A t, ∀ z:F, ‖z‖≤1 → y+z • v ∈ B t) →
    (∀ y, ∀ x:Fin (b+1) → F, Function.Injective x →
    (∑ i, ρ (y+x i • v)/(∏ j ∈ Finset.univ.erase i, (x i-x j)))=a) →
    ∃ M:ℝ, 0<M ∧ ∀ n:ℕ, (∀ y, ν {z:F | ‖ρ (y+z • v)‖ ≤ q^(-(n:ℝ))} ≤
    ENNReal.ofReal (M*q^(-(n:ℝ)/b))) ∧
    ∀ t, μ {y | y ∈ A t ∧ ‖ρ y‖ ≤ q^(-(n:ℝ))} ≤
      ENNReal.ofReal (M*q^(-(n:ℝ)/b)*w t)) ∧
  (∀ (G V J:Type) [Group G] [MulAction G V] (Λ:Subgroup G)
    (Y:V) (K:Set V) (cell:J → Set G) (hgt:J → ℕ) (short:Set J),
    (∀ c ∈ Λ, c • Y=Y) → (∀ h:G, ∃ j, h ∈ cell j) →
    (∀ j, j ∉ short → ∀ h ∈ cell j, h⁻¹ • Y ∈ K →
    ∃ c ∈ Λ, ∃ i, c*h ∈ cell i ∧ hgt i<hgt j) →
    ∀ h:G, h⁻¹ • Y ∈ K → ∃ c ∈ Λ, ∃ j ∈ short, c*h ∈ cell j ∧
    (c*h)⁻¹ • Y=h⁻¹ • Y) ∧
  (∀ (V I:Type) [TopologicalSpace V] (x:V) (u:I → V → ℂ)
    (H:ℕ → Finset I) (S:Finset I) (O:Set V),
    Monotone H → (∀ i, ∃ n, i ∈ H n) → IsOpen O → x ∈ O →
    (∀ y ∈ O, ∀ i, i ∉ S → u i y=0) →
    (∀ i ∈ S, ∃ K:Set V, IsOpen K ∧ x ∈ K ∧ ∀ y ∈ K, u i y=u i x) →
    ∃ n:ℕ, ∃ K:Set V, IsOpen K ∧ x ∈ K ∧ ∀ k≥n, ∀ y ∈ K,
    (∑ i ∈ H k, u i y)=(∑ i ∈ S, u i x)) ∧
  ∀ (X Y:Type*) [MeasurableSpace X] [MeasurableSpace Y]
    (μ:MeasureTheory.Measure X) [MeasureTheory.IsFiniteMeasure μ]
    (η:MeasureTheory.Measure Y) [MeasureTheory.IsProbabilityMeasure η]
    (v:X → WithTop ℤ) (d D:ℕ) (orbital:Bool)
    (q σ b B δ ε:ℝ)
    (F:Option NNReal → X → ℂ) (cut:NNReal → Finset ℕ)
    (term:ℕ → X → ℂ) (Z:Type) [MeasurableSpace Z] (ν:MeasureTheory.Measure Z)
    (f:ℕ → X → Z → ℂ)
    (A:ℕ → Finset ℕ) (w:ℕ → ℕ → ℝ)
    (g:Option NNReal → ℕ → ℕ → Y × X → ℂ),
  let κ:ℝ := 1/D
  let deg := if orbital then 2*d else d
  0<D → 1 < q → 0 ≤ σ → 0 ≤ δ → 0 ≤ ε → δ+σ*ε<κ → 0 < b → 0 < B →
  (∀ n:ℤ, MeasurableSet {x:X | v x ≤ (n:WithTop ℤ)}) →
  (∀ τ, Measurable (F τ)) →
  (∀ τ n a, Measurable (g τ n a)) →
  (∀ n:ℕ,
    μ {x:X | ((n:ℤ):WithTop ℤ) ≤ v x} ≤
    ENNReal.ofReal (B * q ^ (-κ * (n:ℝ)))) →
  (∀ n:ℕ, ((A n).card:ℝ) ≤ B * (1 + (n:ℝ)) ^ deg) →
  (∀ n a, a ∈ A n → 0 < w n a) →
  (∀ τ n a, a ∈ A n → ∀ y x,
    v x = ((n:ℤ):WithTop ℤ) → ‖g τ n a (y,x)‖ ≤ B / w n a) →
  (∀ τ n a, a ∈ A n → ∀ y,
    μ {x:X | v x = ((n:ℤ):WithTop ℤ) ∧ g τ n a (y,x) ≠ 0} ≤
    ENNReal.ofReal (B * q ^ (-κ * (n:ℝ)) * w n a)) →
  (∀ τ (n:ℕ) x, v x = ((n:ℤ):WithTop ℤ) →
    ENNReal.ofReal ‖F τ x‖ ≤
    ∑ a ∈ A n, MeasureTheory.lintegral η (fun y => ENNReal.ofReal ‖g τ n a (y,x)‖)) →
  (∀ τ (n:ℕ) x, v x ≤ ((n:ℤ):WithTop ℤ) →
    ‖F τ x‖ ≤ B * (1+(n:ℝ))^deg * q ^ (σ*(n:ℝ))) →
  Monotone cut → (∀ H x, F (some H) x=∑ i∈cut H, term i x) →
  (∀ x, v x≠⊤ → Filter.Tendsto (fun H => F (some H) x) Filter.atTop (nhds (F none x))) →
  (∀ i x, (∫ z, f i x z ∂ν)=0) →
  (∀ (n:ℕ) x, v x≤((n:ℤ):WithTop ℤ) →
    ∀ i, i∉cut (Real.toNNReal (b*((n:ℝ)+1))) →
    ∃ c:ℂ, term i x=c*(∫ z, f i x z ∂ν)) →
  ∀ (sing:X → ENNReal),
  let weight := fun x => if v x = ⊤ then sing x else
    ENNReal.ofReal (q^(δ*(((v x).untopD (0:ℤ):ℤ):ℝ)))
  let p := 1+ε
  let gap := κ-δ-σ*ε
  let shell := fun n:ℕ => {x:X | ((n:ℤ):WithTop ℤ) ≤ v x}
  let tail := fun τ n => MeasureTheory.lintegral (μ.restrict (shell n))
    (fun x => (ENNReal.ofReal ‖F τ x‖)^p * weight x)
  (∀ (H:NNReal) (n:ℕ), b*((n:ℝ)+1)≤(H:ℝ) →
    ∀ x, v x≤((n:ℤ):WithTop ℤ) → F (some H) x=F none x) ∧
  μ {x:X | v x=⊤}=0 ∧
  ∃ C:ℝ, 0<C ∧
    (∀ τ (n:ℕ),
    MeasureTheory.lintegral (μ.restrict {x:X | v x=((n:ℤ):WithTop ℤ)})
      (fun x => ENNReal.ofReal ‖F τ x‖) ≤
      ENNReal.ofReal (C*(1+(n:ℝ))^deg*q^(-κ*(n:ℝ)))) ∧
    (∀ τ (n:ℕ), tail τ n ≤
    ENNReal.ofReal (C*(1+(n:ℝ))^((deg:ℝ)*p)*q^(-gap*(n:ℝ)))) ∧
    (∀ τ, MeasureTheory.lintegral μ
    (fun x => (ENNReal.ofReal ‖F τ x‖)^p * weight x) < ⊤) ∧
    (∀ H:NNReal, MeasureTheory.lintegral μ
    (fun x => (ENNReal.ofReal ‖F (some H) x-F none x‖)^p * weight x) ≤
      ENNReal.ofReal (C*q^(-(gap/(2*b))*(H:ℝ)))) ∧
    (δ=0 → (1+σ)*ε<κ → ∀ n:ℕ, ∀ H:NNReal,
    tail (some H) n + tail none n ≤ ENNReal.ofReal (C*q^(-ε*(n:ℝ)))))) := by
  exact ⟨partOne,partTwo,partThree,partFour,partFive,partSix,partSeven,partEight⟩
