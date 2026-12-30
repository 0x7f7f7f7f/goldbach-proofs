import Conjectures.Bsd.PortErStripZeroFree.L018
import Conjectures.Bsd.PortErStripZeroFree.L036
import Conjectures.Bsd.PortErStripZeroFree.L039
import Conjectures.Bsd.PortErStripZeroFree.L045

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- Theta/Marks/Bits.lean
section
noncomputable section
namespace GaussianFoundations.Theta.Marks
open GaussianFoundations.Flag Equiv Function Finset
open scoped Classical
variable {L : Lin} [World L] {C : ℝ}

variable (L) in
structure Witness (S : Set Site) (c ε B s : ℝ) where
  (Q R : Flag (L.Sub Unit))
  (Φ t : ℝ)
  on_Q (t) : On S (Q t)
  on_R (t) : On S (R t)
  mean_Q : Q.mean = 0
  mean_R : R.mean = 0
  norm_Q : ‖Q‖ ^ 2 ≤ B
  norm_R : ‖R‖ ^ 2 ≤ B
  abs_le : |Φ| ≤ 1
  tangent (V) : Q.meanOn V + R.meanOn V ≤ Φ + t * (rk V - s)
  strict (V) : Q.meanOn V + R.meanOn V ≤ Φ + t * (rk V - s) + ε * (rk V - (s - c))

variable (L) in
structure Bits (S : Set Site) (Ω G : Type) [AddCommGroup G] (c ε δ : ℝ) where
  Y : (Ω → G) → L.Sub Unit
  s : ℝ
  off (f) : On S (Y f)
  neutral (f) : Neutral (Y f)
  rk_eq (f) : rk (Y f) = s
  lt_one : s < 1
  carry {f g} (A : Finset G) : (∀ ω, f ω - g ω ∈ A) → dist (Y f) (Y g) ≤ #A * δ
  add (f) {g} : Uniform g → 6 * c ≤ dist (Y (f + g)) (Y f)
  charge {κ : Type} [Fintype κ] (f) {g : Ω → κ ⊕ κ → G} : Uniform g → ∃ W : Witness L S c ε (1 + Fintype.card κ) s, ∀ h : (κ → G) → G,
    W.Φ ≤ W.Q.meanOn (Y (f + fun ω => h (g ω ∘ .inl))) ∧ W.R.meanOn (Y (f + fun ω => h (g ω ∘ .inr))) = 0

theorem meanOn_q {β : Type} [Fintype β] {site : β → Site} (𝒞 : Charges L site C) (inj : Injective site) {I ξ} {V : L.Sub Unit}
    (h : On (site '' I) V) (k : ∀ b ∈ I, ξ b = 0) : (𝒞.q ξ).meanOn V = 0 :=
  meanOn_eq_zero (𝒞.mean_q ξ) fun t =>
    (On.indep (𝒞.on_q ξ t) h ((Set.disjoint_image_iff inj).2 (Set.disjoint_left.2 fun b n m => n (k b m)))).rk_inf

theorem exists_split {R P G κ : Type} [Fintype R] [Fintype P] [Fintype κ] (e : (R → Bool) ≃ G) {site : R ⊕ P → Site} (𝒞 : Charges L site C)
    (inj : Injective site) {a : ℝ} (n : Fintype.card R * a ^ 2 = 1) (t) {g : (P → Bool) → κ ⊕ κ → G} (u : Uniform g) :
    ∃ (σ : _) (η : P → ℝ), ∑ p, η p ^ 2 = Fintype.card κ ∧ ∀ h : (κ → G) → Perm G, let Y := 𝒞.q (vec a 0) t
      (𝒞.q (vec a 0)).meanOn Y ≤ (move 𝒞 (side σ) (𝒞.q (vec a η))).meanOn (𝒞.gate (act e fun x => h (g x ∘ .inl)) Y) ∧
        (move 𝒞 (side σ) (𝒞.q (vec 0 (-η)))).meanOn (𝒞.gate (act e fun x => h (g x ∘ .inr)) Y) = 0 := by
  obtain ⟨j, σ, k⟩ := ((uniform_equiv ((piCongrRight fun _ => e.symm).trans (Equiv.curry (κ ⊕ κ) R Bool).symm)).comp u).exists_register
  replace k x i : g (σ x) i = e fun b => x (j (i, b)) := e.symm_apply_eq.1 (funext fun b => congrFun (k x) (i, b))
  let J := univ.image fun p : κ × R => j (.inl p.1, p.2)
  let η p := if p ∈ J then a else 0
  refine ⟨σ, η, ?_, fun h => ?_⟩
  · have : #J = Fintype.card κ * Fintype.card R := (card_image_of_injective _ fun _ _ => by simp [Prod.ext_iff]).trans (by simp)
    simp [η, this, mul_assoc, n]
  dsimp only; constructor <;> rw [← gate_side_gate_act_comp e _ σ, meanOn_move]
  · have : move 𝒞 (act e fun x => h (g (σ x) ∘ .inl)) (𝒞.q (vec a η)) = 𝒞.q (vec a η) := Flag.ext fun t =>
      gate_act_eq_self_of_dependsOn e 𝒞 t (J := J) (fun x y m => by simp only [comp_def, k]; congr! 4; exact m _ (by simp [J])) (by simp +contextual [η])
    rw [← this, meanOn_move, show vec (R := R) a η = vec a 0 + vec 0 η by ext (_ | _) <;> simp, q_add]
    refine le_trans ?_ (le_meanOn_add ..)
    rw [meanOn_q 𝒞 inj (ξ := vec 0 η) (𝒞.on_q ..) (by simp), add_zero]
  · refine meanOn_q 𝒞 inj (𝒞.on_gate (isGate_act_of_dependsOn e (J := (↑J)ᶜ) fun x y m => ?_) le_rfl (On.mono (𝒞.on_q ..) (Set.image_mono ?_))) ?_
    · simp only [comp_def, k]; congr! 4; exact m _ (by simp [J])
    · rintro (_ | _) <;> simp
    · simp +contextual [η]

variable (L C) in
def HasCharges : Prop := ∀ (β : Type) [Fintype β] (site : β → Site), site.Injective → Nonempty (Charges L site C)

theorem exists_bits (H : HasCharges L C) (s : Site) :
    ∃ c > 0, ∃ ε > 0, ∀ δ > 0, ∃ T : ℕ, ∀ (P : Type) [Fintype P], Nonempty (Bits L {s}ᶜ (P → Bool) (ZMod (2 ^ T)) c ε δ) := by
  obtain ⟨B, pB, l⟩ : ∃ B > (0 : ℝ), C ≤ B ^ 2 / 16 := ⟨4 * |C| + 4, by positivity, by nlinarith [le_abs_self C, abs_nonneg C]⟩
  obtain ⟨c, pc, level⟩ := exists_level L (a := B⁻¹ / 3) (by positivity)
  obtain ⟨ε, pε, hε⟩ : ∃ ε > 0, (c / 6)⁻¹ * ε = c / 2 := ⟨c / 6 * (c / 2), by positivity, by field_simp⟩
  refine ⟨c / 6, by positivity, ε, pε, fun δ pδ => ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show 0 < δ / 8 * (c / 2) by positivity)
  refine ⟨(N + 1) ^ 2, fun P _ => ?_⟩
  have n : Fintype.card (Fin ((N + 1) ^ 2)) * (1 / (N + 1) : ℝ) ^ 2 = 1 := by simp; field_simp
  generalize (N + 1) ^ 2 = T at n ⊢
  have e : (Fin T → Bool) ≃ ZMod (2 ^ T) := Fintype.equivOfCardEq (by simp)
  obtain ⟨site, inj, new⟩ := Site.exists_new (Fin T ⊕ Fin T ⊕ Option P) (Set.countable_singleton s)
  obtain ⟨𝒞⟩ := H _ site inj
  obtain ⟨a, ha, far⟩ := exists_sign e 𝒞 n pB l
  rw [← ha] at n
  obtain ⟨r', near, carry⟩ : ∃ r' : Flag (L.Sub Unit), dist (𝒞.q (vec a 0)) r' ≤ 1 / (N + 1) ∧ ∀ t (f : (P → Bool) → _) (A : Finset _), (∀ ω, f ω ∈ A) →
      cost e (fun x => .addLeft (f fun p => x (.inr (some p)))) 𝒞 a t ≤ #A * (8 * dist (𝒞.q (vec a 0) t) (r' t)) := by
    refine ⟨_, ?_, fun t f A m => le_trans (by simp [m])
      (cost_carry_le_card_mul_eight_mul_dist e 𝒞 a t (.inr none) (f := fun x => f fun p => x (.inr (some p))) (by simp) A)⟩
    refine le_of_sq_le_sq ((dist_sq_le ..).trans ?_) (by positivity)
    rw [← ha]; simp [d2_sq, norm_q, 𝒞.pair_q, Pi.single_apply]; linarith
  set r := 𝒞.q (vec a 0)
  have nr : ‖r‖ ^ 2 = 1 := by simpa [r, norm_q] using n
  have anti t : 0 ≤ rk (r t) - rk (r.shift (-ε) t) := sub_nonneg.2 (rk_mono (by simpa using r.step_le (by linarith)))
  obtain ⟨t, far, g⟩ := level _ r (by simpa only [norm_move]) nr far _ _
    (((integrates_rk_sub r (r.shift (-ε))).mul (c / 6)⁻¹).add ((integrates_dist r r').mul (δ / 8)⁻¹)) (fun t => by have := anti t; positivity)
    ((add_le_add (hε.le.trans' (by simp)) ((inv_mul_le_iff₀ (by positivity)).2 (near.trans hN.le))).trans (by simp))
  have thin := (inv_mul_le_one₀ (by positivity)).1 (le_of_add_le_of_nonneg_left g (by positivity))
  have cheap := (inv_mul_le_one₀ (by positivity)).1 (le_of_add_le_of_nonneg_right g (by have := anti t; positivity))
  let γ (f : (P → Bool) → ZMod (2 ^ T)) := act e fun x : Fin T ⊕ Option P → Bool => .addLeft (f fun p => x (.inr (some p)))
  have add f g : 𝒞.gate (γ (f + g)) (r t) = 𝒞.gate (γ f) (𝒞.gate (γ g) (r t)) := by
    rw [← 𝒞.gate_mul]; simp only [γ, ← map_mul, Pi.add_apply, Equiv.addLeft_add]; rfl
  have res := uniform_restrict (j := fun p : P => (.inr (some p) : Fin T ⊕ _)) fun _ _ => by simp
  have sub I : site '' I ⊆ {s}ᶜ := Set.image_subset_iff.2 fun b _ => new b
  have off γ ξ t : On {s}ᶜ (𝒞.gate γ (𝒞.q ξ t)) :=
    𝒞.on_gate (I := .univ) ⟨by simp, fun x y h => by simp [show x = y from funext fun b => h b trivial]⟩ (sub _) (On.mono (𝒞.on_q ..) (sub _))
  refine ⟨fun f => 𝒞.gate (γ f) (r t), rk (r t), fun _ => off .., fun _ => ⟨𝒞.isBundle_gate _ (𝒞.isBundle_family ..), (𝒞.height_gate _ (𝒞.isBundle_family ..)).trans (𝒞.ht_q ..)⟩,
    by simp, ?_, fun {f g} A m => ?_, fun f g u => ?_, fun {κ} _ f g u => ?_⟩
  · refine (rk_strictMono (lt_top_iff_ne_top.2 fun h => ?_)).trans_eq (by simp)
    simp [h] at far; linarith
  · rw [← add_sub_cancel g f, add, Emb.dist_eq]; exact (carry t (f - g) A m).trans (by gcongr; linarith)
  · obtain ⟨σ, h⟩ := (u.comp res).exists_perm ((uniform_equiv (e.trans (.neg _))).comp (uniform_restrict Sum.inl_injective))
    rw [add, Emb.dist_eq]; refine le_trans ?_ (cost_functional_comp_eq e _ σ 𝒞 a t).le
    simp only [h]; exact le_trans (by linarith) far
  obtain ⟨σ, η, hη, h⟩ := exists_split e 𝒞 inj n t (u.comp res)
  let q ξ := move 𝒞 (γ f * side σ) (𝒞.q ξ)
  have hq τ : q (vec a 0) τ = 𝒞.gate (γ f * side σ) (r τ) := rfl
  have tangent V τ : (q (vec a η)).meanOn V + (q (vec 0 (-η))).meanOn V ≤ r.meanOn (r τ) + τ * (rk V - rk (r τ)) := by
    refine (le_meanOn_add ..).trans ?_
    rw [← move_add, ← q_add, show vec (R := Fin T) a η + vec 0 (-η) = vec a 0 by ext (_ | _) <;> simp]
    exact (meanOn_le_step _ V τ).trans (by simp [r])
  refine ⟨⟨q (vec a η), q (vec 0 (-η)), r.meanOn (r t), t, off _ _, off _ _, by simp [q, 𝒞.mean_q], by simp [q, 𝒞.mean_q], ?_, ?_, ?_,
    fun V => tangent V t, fun V => ?_⟩, fun k => ?_⟩
  · rw [norm_move, norm_q, Fintype.sum_sum_type]; exact add_le_add (by simpa using n.le) hη.le
  · rw [norm_move, norm_q, Fintype.sum_sum_type, ← hη]; simp
  · exact (r.abs_meanOn_le _).trans (mul_le_one₀ (by nlinarith) (by positivity) (Real.sqrt_le_one.2 (rk_le_one _)))
  · rw [shift_apply, sub_neg_eq_add] at thin
    linarith [tangent V (t + ε), meanOn_le_step r (r (t + ε)) t, mul_le_mul_of_nonneg_left thin pε.le]
  · simp only [add, q, move_mul, meanOn_move]; exact h fun x => .addLeft (k x)

end GaussianFoundations.Theta.Marks
end
end

-- Theta/Marks/Weyl.lean
section
noncomputable section
namespace GaussianFoundations.Theta.Marks
open Finset Filter Topology MeasureTheory UnitAddTorus
open ZMod (toAddCircle)
open scoped Classical BigOperators
variable {κ : Type} [Fintype κ] (M : ℕ) [NeZero M]

def digit (θ : UnitAddCircle) : ZMod M := round (M * θ.out)

omit [NeZero M] in
theorem digit_coe (x : ℝ) : digit M x = round (M * x) := by
  obtain ⟨⟨_, k, rfl⟩, h⟩ := QuotientAddGroup.mk_out_eq_add (.zmultiples (1 : ℝ)) x
  rw [digit, h, show M * (x + k • 1) = M * x + (M * k : ℤ) by simp [mul_add], round_add_intCast]; simp

theorem dist_digit (θ) : dist θ (toAddCircle (digit M θ)) ≤ 2⁻¹ / M := by
  induction θ using QuotientAddGroup.induction_on with | H x
  have := NeZero.pos M
  rw [digit_coe, ZMod.toAddCircle_intCast, dist_eq_norm, ← AddCircle.coe_sub]
  refine QuotientAddGroup.norm_mk_le_norm.trans ?_
  rw [sub_div' (by positivity), norm_div, Real.norm_natCast, mul_comm]; gcongr; simpa using abs_sub_round (M * x)

theorem exists_carries (k : ℕ) : ∃ A : Finset (ZMod M), #A ≤ 2 * k + 1 ∧ ∀ a, ‖toAddCircle a‖ ≤ k / M → a ∈ A := by
  refine ⟨(Icc (-k : ℤ) k).image (↑), card_image_le.trans (by simp; omega), fun a h => ?_⟩
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective a
  have : (0 : ℝ) < M := mod_cast NeZero.pos M
  rw [ZMod.toAddCircle_intCast, UnitAddCircle.norm_eq, div_sub' this.ne', abs_div, Nat.abs_cast, div_le_div_iff_of_pos_right this] at h
  refine Finset.mem_image.mpr ⟨a - (M : ℤ) * round (a / M : ℝ), Finset.mem_Icc.mpr ?_, ?_⟩
  · apply abs_le.mp
    exact_mod_cast h
  · simp

instance instIsProbabilityMeasureUnitAddCircleVolume_gaussianModel : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨by simp⟩

section
variable {ι : Type} {l : Filter ι} {Ω : ι → Type} [∀ i, Fintype (Ω i)] [∀ i, Nonempty (Ω i)] {φ : ∀ i, Ω i → UnitAddTorus κ}
  (H : ∀ h ≠ 0, Tendsto (fun i => 𝔼 ω, mFourier h (φ i ω)) l (𝓝 0))
include H

theorem weyl (f : C(UnitAddTorus κ, ℂ)) : Tendsto (fun i => 𝔼 ω, f (φ i ω)) l (𝓝 (∫ x, f x)) := by
  have int (f : C(UnitAddTorus κ, ℂ)) : Integrable f := f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have closed : IsClosed {f : C(UnitAddTorus κ, ℂ) | Tendsto (fun i => 𝔼 ω, f (φ i ω)) l (𝓝 (∫ x, f x))} := by
    refine (LipschitzWith.uniformEquicontinuous _ 1 fun i => .mk_one fun f g => ?_).equicontinuous.isClosed_setOfPred_tendsto
      (LipschitzWith.mk_one fun f g => ?_).continuous <;> simp only [dist_eq_norm]
    · rw [← expect_sub_distrib]
      exact (RCLike.norm_expect_le (K := ℂ)).trans (expect_le univ_nonempty fun _ _ => (f - g).norm_coe_le_norm _)
    · simpa [integral_sub (int f) (int g)] using norm_integral_le_of_norm_le_const (μ := volume) (.of_forall (f - g).norm_coe_le_norm)
  refine closure_minimal (fun f m => ?_) closed (span_mFourier_closure_eq_top.ge (Submodule.mem_top (x := f)))
  induction m using Submodule.span_induction with
  | zero => simp [tendsto_const_nhds]
  | add f g _ _ a b => simpa [expect_add_distrib, integral_add (int f) (int g)] using Tendsto.add a b
  | smul c f _ a => simpa [← mul_expect, integral_const_mul] using Tendsto.const_mul c a
  | mem f m =>
    obtain ⟨h, rfl⟩ := m
    obtain rfl | n := eq_or_ne h 0
    · simp [mFourier_zero, tendsto_const_nhds]
    obtain ⟨j, k⟩ := Function.ne_iff.1 n
    have : ∫ x, mFourier h x = 0 := (integral_fintype_prod_volume_eq_prod _).trans
      (prod_eq_zero (mem_univ j) (integral_eq_zero_of_add_right_eq_neg (fourier_add_half_inv_index k one_pos)))
    simpa [this] using H h n

theorem eventually_cell (a : κ → ZMod M) {c : ℝ} (h : (Fintype.card (κ → ZMod M) : ℝ)⁻¹ < c) :
    ∀ᶠ i in l, #{ω | (fun j => digit M (φ i ω j)) = a} ≤ c * Fintype.card (Ω i) := by
  have : volume (Metric.closedBall (fun j => toAddCircle (a j)) (2⁻¹ / M)) < .ofReal c := by
    rw [volume_pi_closedBall _ (by positivity)]
    simp only [AddCircle.volume_closedBall, prod_const]
    rw [← ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)]
    simpa [← mul_div_assoc, Nat.cast_inv_le_one] using h
  simp only [(isCompact_closedBall ..).measure_eq_biInf_integral_hasCompactSupport, iInf_lt_iff] at this
  obtain ⟨f, cf, -, one, pos, lt⟩ := this
  have t : Tendsto (fun i => 𝔼 ω, f (φ i ω)) l (𝓝 (∫ x, f x)) :=
    tendsto_ofReal_iff.1 (by push_cast [← integral_complex_ofReal]; exact weyl H ⟨fun x => f x, by fun_prop⟩)
  filter_upwards [t.eventually_le_const (ENNReal.ofReal_lt_ofReal_iff'.1 lt).1] with i k
  rw [Fintype.expect_eq_sum_div_card, div_le_iff₀ (by positivity)] at k
  rw [natCast_card_filter]; refine (sum_le_sum fun ω _ => ?_).trans k
  split_ifs with e
  exacts [(one ((dist_pi_le_iff (by positivity)).2 fun j => e ▸ dist_digit M _)).ge, pos _]

theorem eventually_uniform (d : ∀ᶠ i in l, Fintype.card (κ → ZMod M) ∣ Fintype.card (Ω i)) :
    ∀ᶠ i in l, ∃ g : Ω i → κ → ZMod M, Uniform g ∧ ∀ ω j, dist (φ i ω j) (toAddCircle (g ω j)) ≤ 2 / M := by
  filter_upwards [d, eventually_all.2 fun a => eventually_cell M H a (lt_add_of_pos_right _ (pow_pos (a := (Fintype.card (κ → ZMod M) : ℝ)⁻¹)
    (by positivity) 2))] with i d h
  have gen : AddSubmonoid.closure {a : κ → ZMod M | ∀ j, ‖toAddCircle (a j)‖ ≤ 1 / M} = ⊤ := top_unique fun a _ => by
    rw [← univ_sum_single a]; refine sum_mem fun j _ => ?_
    rw [← (a j).natCast_zmod_val, ← nsmul_one (a j).val, Pi.single_smul]
    refine nsmul_mem (AddSubmonoid.subset_closure fun k => ?_) _
    rw [Pi.single_apply]; split
    · rw [← Nat.cast_one (R := ZMod M), ZMod.toAddCircle_natCast]; exact QuotientAddGroup.norm_mk_le_norm.trans (by simp)
    · simp
  obtain ⟨g, u, m⟩ := exists_uniform (by simp) gen d (fun ω j => digit M (φ i ω j)) (by convert h)
  refine ⟨g, u, fun ω j => (dist_triangle_right _ _ (toAddCircle (digit M (φ i ω j)))).trans ?_⟩
  refine (add_le_add (dist_digit M _) (d := (1 / M : ℝ)) (by simpa [dist_eq_norm] using m ω j)).trans ?_
  rw [← add_div]; gcongr; norm_num

end

variable {A : Type} [AddCommGroup A] {Ψ : AddSubmonoid (A →+ UnitAddCircle)}

def list (S : Finset (Ψ × ℕ)) (ω : S → Bool) : Ψ := ∑ i, if ω i then i.1.1 else 0

theorem expect_list (S : Finset (Ψ × ℕ)) (z : A) :
    𝔼 ω, (((list S ω).1 z).toCircle : ℂ) = ∏ i ∈ S, (((i.1.1 z).toCircle : ℂ) + 1) / 2 := by
  have e (s : Finset S) (f : S → Ψ) : (((∑ i ∈ s, f i).1 z).toCircle : ℂ) = ∏ i ∈ s, (((f i).1 z).toCircle : ℂ) := by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons i s _ h => rw [sum_cons, prod_cons, ← h]; simp [AddCircle.toCircle_add]
  simp only [list, e, Fintype.expect_eq_sum_div_card]
  rw [← Fintype.prod_sum fun (i : S) (b : Bool) => (((if b then i.1.1 else 0).1 z).toCircle : ℂ), ← S.prod_coe_sort]
  simp

variable [TopologicalSpace A] (cont : ∀ ψ ∈ Ψ, Continuous ψ) (sep : ∀ z ≠ 0, ∃ ψ ∈ Ψ, ψ z ≠ 0)
include cont sep

theorem eventually_list {W : Set A} (c : IsCompact W) (n : 0 ∉ W) {δ : ℝ} (p : 0 < δ) :
    ∀ᶠ S : Finset (Ψ × ℕ) in atTop, ∀ z ∈ W, ‖𝔼 ω, (((list S ω).1 z).toCircle : ℂ)‖ < δ := by
  let f (ψ : Ψ) z := ‖(((ψ.1 z).toCircle : ℂ) + 1) / 2‖
  have le ψ z : f ψ z ≤ 1 := by simpa [f, div_le_one, one_add_one_eq_two] using norm_add_le ((ψ.1 z).toCircle : ℂ) 1
  have mono : Monotone fun S : Finset (Ψ × ℕ) => {z | ∏ i ∈ S, f i.1 z < δ} := fun S T h z k =>
    (prod_le_prod_of_subset_of_le_one₀ h (fun _ _ => norm_nonneg _) fun _ _ _ => le ..).trans_lt k
  obtain ⟨S, h⟩ := c.elim_directed_cover _ (fun S => isOpen_lt (continuous_finsetProd _ fun i _ => by
    have := AddCircle.continuous_toCircle.comp (cont _ i.1.2)
    exact (((continuous_subtype_val.comp this).add continuous_const).div_const _).norm) continuous_const) (fun z m => by
      obtain ⟨ψ, k, e⟩ := sep z fun e => n (e ▸ m)
      have : f ⟨ψ, k⟩ z < 1 := by
        have := (norm_midpoint_lt_iff (x := ((ψ z).toCircle : ℂ)) (y := 1) (by simp)).2 fun h =>
          e (AddCircle.injective_toCircle one_ne_zero (Circle.ext (by simpa using h)))
        rw [norm_smul] at this; simpa [f, div_eq_inv_mul] using this
      obtain ⟨N, h⟩ := exists_pow_lt_of_lt_one p this
      exact Set.mem_iUnion.2 ⟨{⟨ψ, k⟩} ×ˢ range N, by simpa⟩) mono.directed_le
  filter_upwards [eventually_ge_atTop S] with T l z m
  rw [expect_list, norm_prod]; exact mono l (h m)

theorem eventually_registers [IsTopologicalAddGroup A] {X : Type} [TopologicalSpace X] {W : Set X} (c : IsCompact W) {w : X → κ → A}
    (cw : ∀ j, Continuous (w · j)) (free : ∀ x (h : κ → ℤ), ∑ j, h j • w x j = 0 → h = 0) (T : ℕ) :
    ∀ᶠ S : Finset (Ψ × ℕ) in atTop, ∀ x ∈ W, ∃ g : (S → Bool) → κ → ZMod (2 ^ T), Uniform g ∧
      ∀ ω j, dist ((list S ω).1 (w x j)) (toAddCircle (g ω j)) ≤ 2 / (2 ^ T : ℕ) := by
  refine eventually_prod_principal_iff.1 (eventually_uniform (2 ^ T) (l := atTop ×ˢ 𝓟 W)
    (φ := fun (i : Finset (Ψ × ℕ) × X) ω j => (list i.1 ω).1 (w i.2 j)) (fun h n => ?_) ?_)
  · refine Metric.tendsto_nhds.2 fun δ p => eventually_prod_principal_iff.2 ?_
    filter_upwards [eventually_list cont sep (c.image (continuous_finsetSum univ fun j _ => (cw j).zsmul (h j)))
      (fun ⟨x, _, e⟩ => n (free x h e)) p] with S k x m
    rw [dist_zero_right]; convert k _ ⟨x, m, rfl⟩ with ω
    simp only [mFourier, ContinuousMap.coe_mk]
    induction (univ : Finset κ) using Finset.cons_induction with
    | empty => simp
    | cons i s _ h => rw [sum_cons, prod_cons, h]; simp [AddCircle.toCircle_add]
  · filter_upwards [(tendsto_card_atTop_atTop.comp tendsto_fst).eventually_ge_atTop (T * Fintype.card κ)] with i h
    simpa [← pow_mul] using pow_dvd_pow 2 h

end GaussianFoundations.Theta.Marks
end
end

-- Graphs/RatiosOfOrders.lean
section
noncomputable section
namespace GaussianFoundations.Graphs
open Lin.Sub Sheaf Places MeasureTheory Filter Topology
open scoped ENNReal
variable {L : Lin} [World L] [Sheaves L] {ι κ : Type} [Finite ι] [Finite κ] {P : Class L}

structure IsShift (τ : PartialRankEmbedding P L) : Prop where
  bdl {ι : Type} [Finite ι] {X : L.Sub ι} : P X → Bdl X
  isBundleCondition {ι : Type} [Finite ι] {X : L.Sub ι} : P X → Bdl (τ X)
  copy {ι : Type} [Finite ι] (g) {X : L.Sub ι} : P X → P (perm g X) ∧ τ (perm g X) = perm g (τ X)
  packing (ι : Type) [Finite ι] [Nonempty ι] : ∃ Φ : L.Sub (ι ⊕ Unit), IsPacking Φ ∧ Neutral Φ ∧ P Φ ∧ τ Φ = Φ

def Twin (τ : PartialRankEmbedding P L) (F F' : L.Sheaf ι) : Prop :=
  ∃ (κ : Type) (_ : Finite κ) (X : L.Sub κ) (f : Mat κ ι), P X ∧ (sheaf X).map f = F ∧ (sheaf (τ X)).map f = F'

variable {τ : PartialRankEmbedding P L} {F F' G G' : L.Sheaf ι}

theorem twin_sheaf {X : L.Sub ι} (h : P X) : Twin τ (sheaf X) (sheaf (τ X)) := ⟨ι, ‹_›, X, 1, h, by simp⟩

namespace Twin

theorem top : Twin τ (⊤ : L.Sheaf ι) ⊤ := by simpa using twin_sheaf (τ := τ) (P.top (ι := ι))
theorem bot : Twin τ (⊥ : L.Sheaf ι) ⊥ := by simpa using twin_sheaf (τ := τ) (P.bot (ι := ι))

theorem map (g : Mat ι κ) : Twin τ F F' → Twin τ (F.map g) (F'.map g) := by
  rintro ⟨_, _, X, f, h, rfl, rfl⟩; exact ⟨_, _, X, g.comp f, h, by simp only [Lin.Sub.map_map, and_self]⟩

variable (s : IsShift τ)
include s

theorem fibre (g : Mat ι κ) {G G'} : Twin τ F F' → Twin τ G G' → Twin τ (F ⊓ G.comap g) (F' ⊓ G'.comap g) := by
  rintro ⟨α, _, X, f, h, rfl, rfl⟩ ⟨β, _, Y, f', h', rfl, rfl⟩
  have e {X : L.Sub α} {Y : L.Sub β} (b : Bdl X) (b' : Bdl Y) :
      (sheaf (X.prod Y ⊓ ker (f'.comp .snd - (g.comp f).comp .fst))).map (f.comp .fst) = (sheaf X).map f ⊓ ((sheaf Y).map f').comap g := by
    rw [sheaf_inf (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))), sheaf_prod b b', sheaf_ker]
    apply GaussianFoundations.Lin.Sub.ext; intro x; simp only [Lin.Sub.mem_map, mem_inf, mem_prod, Lin.Sub.mem_comap, Lin.Sub.mem_bot, Mat.sub_app, Mat.comp_app, Mat.pull_app, sub_eq_zero]
    exact ⟨fun ⟨z, h, e⟩ => ⟨⟨_, h.1.1, e⟩, _, h.1.2, e ▸ h.2⟩, fun ⟨⟨y, h, e⟩, z, h', e'⟩ => ⟨Sum.elim y z, by simp [*]⟩⟩
  refine ⟨_, inferInstance, _, _, by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))), e (s.bdl h) (s.bdl h'), ?_⟩
  rw [← e (s.isBundleCondition h) (s.isBundleCondition h')]; simp (disch := (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))))

theorem inf (h : Twin τ F F') (h' : Twin τ G G') : Twin τ (F ⊓ G) (F' ⊓ G') := by simpa using fibre s 1 h h'
theorem comap (g : Mat κ ι) (h : Twin τ F F') : Twin τ (F.comap g) (F'.comap g) := by simpa using fibre s g top h

theorem sup (h : Twin τ F F') (h' : Twin τ G G') : Twin τ (F ⊔ G) (F' ⊔ G') := by
  simp only [Lin.Sub.sup_eq_map]; exact ((h.comap s _).inf s (h'.comap s _)).map _

theorem move (g) : Twin τ F F' → Twin τ (move g F) (move g F') := by
  rintro ⟨_, _, X, f, h, rfl, rfl⟩; exact ⟨_, _, _, f, (s.copy g h).1, by simp [(s.copy g h).2]⟩

theorem exists_product {G G' : L.Sheaf κ} : Twin τ F F' → Twin τ G G' →
    ∃ g, Sheaf.Apart F (Sheaf.Moves.move g G) ∧ Sheaf.Apart F' (Sheaf.Moves.move g G') ∧ Twin τ (Sheaves.product F (Sheaf.Moves.move g G)) (Sheaves.product F' (Sheaf.Moves.move g G')) := by
  rintro ⟨α, _, X, f, h, rfl, rfl⟩ ⟨β, _, Y, f', h', rfl, rfl⟩
  obtain ⟨S, hS, o, o'⟩ := Site.exists_large ((eventually_on X).and (eventually_on (τ X)))
  obtain ⟨T, hT, p, p'⟩ := Site.exists_large ((eventually_on Y).and (eventually_on (τ Y)))
  obtain ⟨g, d⟩ := Site.exists_disjoint hT hS
  have e {X : L.Sub α} {Y : L.Sub β} (b : Bdl X) (b' : Bdl Y) (o : On S X) (p : On T Y) :
      Sheaf.Apart ((sheaf X).map f) (Sheaf.Moves.move g ((sheaf Y).map f')) ∧
      (sheaf (X.tens (perm g Y))).map (f.tens f') = Sheaves.product ((sheaf X).map f) (Sheaf.Moves.move g ((sheaf Y).map f')) := by
    have a := Lies.apart (lies_sheaf o) (lies_sheaf (On.image p g)) d
    rw [Hom.map_map, move_sheaf, map_product_map _ _ a, sheaf_product a, sheaf_tens b (Invariant.bdl_perm g b')]
    exact ⟨by (first | (with_reducible assumption) | (apply Sheaf.Apart.of_mem <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Sheaf.Apart.mem <;> (first | (with_reducible solve_by_elim (maxDepth := 2) [Sheaf.Apart.ideal_left]) | (apply Sheaf.Apart.symm <;> apply Sheaf.Apart.of_mem <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Sheaf.Apart.mem <;> apply Sheaf.Apart.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2) [Sheaf.Apart.ideal_right]) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [Sheaf.Lies.apart_compl, Sheaf.Lies.apart, Sheaf.lies_sheaf, disjoint_compl_left]))))))), rfl⟩
  have e1 := e (s.bdl h) (s.bdl h') o p
  have e2 := e (s.isBundleCondition h) (s.isBundleCondition h') o' p'
  exact ⟨g, e1.1, e2.1, _, inferInstance, _, _, P.tens h (s.copy g h').1, e1.2, by rw [τ.map_tens h (s.copy g h').1, (s.copy g h').2, e2.2]⟩

end Twin

variable [Places L]

theorem corank_tail_map {f : Mat ι κ} {N : L.Sub ι} (n : Neutral N) (i : N ⊓ ker f = ⊥) (l : F ≤ sheaf N) (v a) :
    Nat.card κ - tail (F.map f) v a = Nat.card ι - tail F v a := by
  have h := tail_map_of_neutral f n l (by rw [← sheaf_ker, ← sheaf_inf n.1 (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))), i]; simp) v a
  have i' : sat F ⊓ ker f = ⊥ := le_bot_iff.1 (i ▸ inf_le_inf_right _ ((le_sheaf_iff n.1).1 l))
  have := rk_exact f (sat F)
  simp only [sheafCorank, Hom.map_map, i', rk_bot] at h this; linarith

theorem tail_packed {Φ : L.Sub (ι ⊕ Unit)} (p : IsPacking Φ) (n : Neutral Φ) {S} (o : On S Φ) (hF : Lies Sᶜ F) (v a) :
    tail F v a = Nat.card ι * tail ((sheaf Φ ⊓ F.comap .fst).map .snd) v a := by
  have h1 := corank_tail_map n p.functional (inf_le_left (b := F.comap .fst)) v a
  have h2 := corank_tail_map n p.injective (inf_le_left (b := F.comap .fst)) v a
  obtain ⟨Q, q⟩ := p.source
  have r : Nat.card ι * rk Q = 1 := by
    simpa [p.functional, p.injective, q, p.target] using (rk_exact .fst Φ).trans (rk_exact .snd Φ).symm
  obtain ⟨i⟩ : Nonempty ι := (Nat.card_ne_zero.1 fun h => by simp [h] at r).1
  have e : Q = (Φ.map .fst).map (.pull fun _ => i) := by
    rw [q]; apply GaussianFoundations.Lin.Sub.ext; intro x
    exact ⟨fun h => ⟨fun _ => x (), mem_pow.2 fun _ => h, by simp⟩, by rintro ⟨y, h, rfl⟩; simpa using mem_pow.1 h i⟩
  have b : Bdl Q := e ▸ Bdl.map (Bdl.map n.1)
  have h3 := tail_sup_inf (lies_sheaf (show On S Q by rw [e]; (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))))) (Class.bot _) hF bot_le v a
  have h4 := tail_sheaf (⊥ : L.Sub ι) v a
  rw [map_inf_comap, ← sheaf_map _ n, q, sheaf_pow b, inf_comm _ F] at h1
  simp only [sheaf_bot, sheafCorank, Lax.map_bot, rk_bot, sub_zero] at h4
  simp only [bot_sup_eq, tail_sheaf, sheafCorank, sat_sheaf b, h4, Nat.card_unique, Nat.cast_one] at h3 h2
  linear_combination (Nat.card ι : ℝ) * (h2 - h1 - h3) + (Nat.card ι - tail F v a) * r

theorem exists_continuous_monotone_tail_le_integral {a b : ℝ} (ha : 0 ≤ a) (l : a < b) : ∃ g : ℝ≥0∞ → ℝ, Continuous g ∧ Monotone g ∧ (∀ x, 0 ≤ g x ∧ g x ≤ 1) ∧
    ∀ (I : L.Sheaf Unit) v, tail I v b ≤ ∫ x, g x ∂law I v ∧ ∫ x, g x ∂law I v ≤ tail I v a := by
  let T := ENNReal.truncateToReal (.ofReal b)
  have c : Continuous T := ENNReal.continuous_truncateToReal (by simp)
  have m : Monotone T := ENNReal.monotone_truncateToReal (by simp)
  have e {x} (h : 0 ≤ x) (h' : x ≤ b) : T (.ofReal x) = x := by
    simp [T, ENNReal.truncateToReal_eq_toReal, ENNReal.ofReal_le_ofReal h', h]
  have d := sub_pos.2 l
  let g x := max 0 ((T x - a) / (b - a))
  have cg : Continuous g := by fun_prop
  have g1 x : g x ≤ 1 := max_le zero_le_one ((div_le_one d).2 (by
    have := ENNReal.truncateToReal_le (t := .ofReal b) (by simp) (x := x)
    rw [ENNReal.toReal_ofReal (by linarith)] at this; linarith))
  refine ⟨g, cg, fun x y h => by have := m h; simp only [g]; gcongr, fun x => ⟨le_max_left .., g1 x⟩, fun I v => ?_⟩
  have i : Integrable g (law I v) := cg.integrable_of_hasCompactSupport (.of_compactSpace _)
  simp only [tail, ← integral_indicator_one measurableSet_Ioi]
  refine ⟨integral_mono ((integrable_const 1).indicator measurableSet_Ioi) i (Set.indicator_le' (fun x h => ?_) fun _ _ => le_max_left ..),
    integral_mono i ((integrable_const 1).indicator measurableSet_Ioi) (Set.le_indicator (fun x _ => g1 x) fun x h => ?_)⟩
  · exact le_max_of_le_right ((one_le_div d).2 (by linarith [m (le_of_lt h), e (by linarith) le_rfl]))
  · exact max_le le_rfl (div_nonpos_of_nonpos_of_nonneg (by linarith [m (not_lt.1 h), e ha l.le]) d.le)

theorem integral_sub_le_share (f : Mat ι Unit) {Y : L.Sub ι} {J : L.Sheaf Unit} (b : Bdl Y) (h : Sheaf.Apart J (sheaf Y)) {g : ℝ≥0∞ → ℝ}
    (c : Continuous g) (m : Monotone g) (r : ∀ x, 0 ≤ g x ∧ g x ≤ 1) (v : L.Place) :
    share (sheaf Y ⊓ J.comap f) v - (Nat.card ι - rk Y) - (∫ x, g x ∂law J v - ∫ x, g x ∂law ((sheaf Y).map f) v) ∈ Set.Icc (0 : ℝ) 1 := by
  have c1 := continuous_law J c
  have c2 := continuous_law ((sheaf Y).map f) c
  revert v
  refine (Measure.dense_of_ae (μ := volume) ((tail_inf_comap f b h).and (ae_tail_zero (sheaf Y ⊓ J.comap f)))).induction
    (fun v e => ?_) (isClosed_Icc.preimage (by (have mathRule0 := @GaussianFoundations.Places.continuous_share; fun_prop)))
  set p := law ((sheaf Y).map f) v
  have ms : MeasurableSet {e : ℝ≥0∞ × ℝ≥0∞ | e.1 < e.2} := measurableSet_lt measurable_fst measurable_snd
  have i : ∀ {k : ℝ≥0∞ × ℝ≥0∞ → ℝ}, Continuous k → Integrable k (p.prod (law J v)) := fun c => c.integrable_of_hasCompactSupport (.of_compactSpace _)
  have i1 : Integrable ({e : ℝ≥0∞ × ℝ≥0∞ | e.1 < e.2}.indicator (1 : ℝ≥0∞ × ℝ≥0∞ → ℝ)) (p.prod (law J v)) := (integrable_const 1).indicator ms
  have : ∫ x, g x ∂law J v - ∫ x, g x ∂p = ∫ e, g e.2 - g e.1 ∂p.prod (law J v) := by
    rw [integral_sub (i (by fun_prop)) (i (by fun_prop)), integral_fun_snd, integral_fun_fst]; simp [p]
  rw [← e.2, e.1, add_sub_cancel_left, this, ← integral_indicator_one ms, ← integral_sub i1 (i (by fun_prop))]
  refine (convex_Icc 0 1).integral_mem isClosed_Icc (.of_forall fun e => ?_) (i1.sub (i (by fun_prop)))
  have := r e.1; have := r e.2
  obtain l | l := lt_or_ge e.1 e.2
  · have := m l.le; simp only [Set.indicator_apply, Set.mem_ofPred, l, Pi.one_apply]; grind
  · have := m l; simp only [Set.indicator_apply, Set.mem_ofPred, l.not_gt]; grind

variable (s : IsShift τ) {v v' : L.Place}
include s

theorem IsShift.amplifies : Amplifies (Twin τ) where
  sorted {I I'} r m k := by
    obtain ⟨S, hS, o, o'⟩ := Site.exists_large ((eventually_lies I).and (eventually_lies I'))
    obtain ⟨g, c, -⟩ := exists_copies ℕ Set.countable_empty hS hS (by simp)
    have e {I : L.Sheaf Unit} (o : Lies S I) v a : tail (sorted (fun i => move (g i) I) m k) v a = 1 - binTail (1 - tail I v a) m k :=
      tail_sorted ⟨_, fun i _ => Lies.image o (g i), fun _ _ _ l => c.pairwise l.ne⟩ (fun _ _ => by simp [tail]) k
    exact ⟨_, _, sorted_rel (Twin τ) .top .bot (Twin.sup s) (Twin.inf s) (fun i _ => r.move s (g i)) k, fun v a => ⟨e o v a, e o' v a⟩⟩
  mul r r' := by
    obtain ⟨g, a, a', t⟩ := r.exists_product s r'
    exact ⟨reindex (.punitProd _) _, reindex (.punitProd _) _, t.comap s _, by simp [law_product a, law_product a']⟩

theorem IsShift.concordant (H : ∀ {ι : Type} [Finite ι] {F F' : L.Sheaf ι}, Twin τ F F' → share F v = share F' v') : Concordant (Twin τ) v v' := by
  rintro _ _ J J' ⟨α, _, Y, f, h, rfl, rfl⟩ r a a' b b' ha la hb lb
  obtain ⟨S, hS, o, o'⟩ := Site.exists_large ((eventually_on Y).and (eventually_on (τ Y)))
  obtain ⟨T, hT, p, p'⟩ := Site.exists_large ((eventually_lies J).and (eventually_lies J'))
  obtain ⟨k, d⟩ := Site.exists_disjoint hT hS
  obtain ⟨g, c, m, u, e⟩ := exists_continuous_monotone_tail_le_integral (L := L) ha la
  obtain ⟨g', c', m', u', e'⟩ := exists_continuous_monotone_tail_le_integral (L := L) hb lb
  have h1 := (integral_sub_le_share f (s.bdl h) (Lies.apart (Lies.image p k) (lies_sheaf o) d.symm) c m u v).1
  have h2 := (integral_sub_le_share f (s.isBundleCondition h) (Lies.apart (Lies.image p' k) (lies_sheaf o') d.symm) c' m' u' v').2
  rw [law_move] at h1 h2
  linarith [H ((twin_sheaf h).fibre s f (r.move s k)), τ.rk_eq h, (e J v).1, (e ((sheaf Y).map f) v).2, (e' J' v').2, (e' ((sheaf (τ Y)).map f) v').1]

theorem IsShift.exists_ratio (H : ∀ {ι : Type} [Finite ι] {F F' : L.Sheaf ι}, Twin τ F F' → share F v = share F' v')
    {J J'} (r : Twin τ J J') {t : ℝ} (x : Crosses J t v) (x' : Crosses J' t v') :
    ∃ c > 0, ∀ {ι : Type} [Finite ι] {F F' : L.Sheaf ι}, Twin τ F F' → ∀ b, tail F v (c * b) = tail F' v' b := by
  obtain ⟨c, hc, e⟩ := (s.concordant H).exists_ratio s.amplifies r x x'
  refine ⟨c, hc, fun {ι} _ F F' r b => ?_⟩
  cases isEmpty_or_nonempty ι
  · have z (F : L.Sheaf ι) (v : L.Place) : law F v = 0 := Measure.measure_univ_eq_zero.1 (by simp)
    simp [tail, z]
  obtain ⟨Φ, p, n, h, f⟩ := s.packing ι
  obtain ⟨S, hS, o⟩ := exists_on Φ
  obtain ⟨T, hT, l, l'⟩ := Site.exists_large ((eventually_lies F).and (eventually_lies F'))
  obtain ⟨k, d⟩ := Site.exists_disjoint hT hS
  have h1 := tail_packed p n o (Lies.compl (Lies.image l k) d) v (c * b)
  have h2 := tail_packed p n o (Lies.compl (Lies.image l' k) d) v' b
  rw [e _ _ (((twin_sheaf h).fibre s .fst (r.move s k)).map .snd), f, ← h2] at h1
  simpa [tail] using h1

end GaussianFoundations.Graphs
end
end

-- Graphs/SingleSheet.lean
section
noncomputable section
namespace GaussianFoundations
open Lin.Sub Sheaf Places Graphs Filter Topology MeasureTheory
variable {L : Lin} {ι κ α : Type} [Finite ι] [Finite κ] [Finite α]

theorem Graphs.excess_map_layer [Tensor L] {S} {A A' : L.Sub α} {X : L.Sub ι} {M : L.Sub (α × ι)} (o : On S A) (o' : On S A') (oX : On Sᶜ X)
    (l : A ≤ A') (m : M ≤ A'.left ι) {δ δ' : ℝ} (p : 0 ≤ δ') (h : exc M (A.left ι ⊔ X.right α) ≤ δ)
    (h' : (rk A' - rk A) * rk X - δ' ≤ exc M (A.left ι)) (f : Mat ι κ) :
    |(rk A' - rk A) * rk (X.map f) - exc (M.map (f.right α)) (A.left κ)| ≤ δ + δ' := by
  have r {ι : Type} [Finite ι] {X : L.Sub ι} (oX : On Sᶜ X) : exc (A'.tens X) (A.left ι) = (rk A' - rk A) * rk X := by
    have := left_mono (κ := ι) l
    rw [excess_eq_rank_sub_rank_inf₂, show A'.tens X ⊓ A.left ι = A.tens X by unfold tens; order, rk_tens ⟨S, o, oX⟩, rk_tens ⟨S, o', oX⟩, sub_mul]
  have h1 : exc M (A'.tens X ⊔ A.left ι) ≤ δ := by
    rwa [tens, inf_sup_assoc_of_le _ (left_mono l), excess_eq_rank_sub_rank_inf₂, ← inf_assoc, inf_eq_left.2 m, ← excess_eq_rank_sub_rank_inf₂, sup_comm]
  have h2 : exc (A'.tens X) (M ⊔ A.left ι) ≤ δ + δ' := by
    have := r oX; unfold exc at *; rw [sup_left_comm]; linarith
  have k (U V : L.Sub (α × ι)) : exc (U.map (f.right α)) (A.left κ) ≤ exc (V.map (f.right α)) (A.left κ) + exc U (V ⊔ A.left ι) := by
    have a := excess_triangle₄ (U.map (f.right α)) ((V ⊔ A.left ι).map (f.right α)) (A.left κ)
    have b := excess_sup_le₂ (V.map (f.right α)) ((A.left ι).map (f.right α)) (A.left κ)
    rw [← Lin.Sub.map_sup, show exc ((A.left ι).map (f.right α)) (A.left κ) = 0 from
      excess_eq_zero₂.2 (map_le_iff.2 (left_le_comap A f))] at b
    linarith [excess_map_le₃ (f.right α) U (V ⊔ A.left ι)]
  rw [← r ((On _).map oX), tens_map ⟨S, o', oX⟩, abs_le]
  constructor <;> linarith [k M (A'.tens X), k (A'.tens X) M]

namespace Curve
variable [World L] [Sheaves L] [Places L] {Z : Flow} (c : Curve L Z)

abbrev trExpr (u : Z) : PartialRankEmbedding c.Expr L := (c.tr u).restrict fun _ _ _ => c.alg_of_expr

theorem isShift (u : Z) : IsShift (c.trExpr u) where
  bdl := c.isBundle_of_expr
  isBundleCondition h := c.isBundle_of_expr (c.expr_tr u h)
  copy g _ h := ⟨Constants.expr_perm g h, by simp⟩
  packing ι _ _ := let ⟨Φ, p, h⟩ := c.C.ample.packing ι; ⟨Φ, p, c.C.neutral h, Constants.expr_const h, c.tr_const h⟩

variable [RegularDivisors L] [MovingDivisors c] [PurePlaces c]

theorem Point.Pure.rk_map_near {c : Curve L Z} [MovingDivisors c] {y : c.Point} {v s} (p : y.Pure v s) {𝒟 : Set c.Div} (good : ∀ u : Z, ∀ D ∈ 𝒟, D.Good (u • y))
    {D' D} (m' : D' ∈ 𝒟) (m : D ∈ 𝒟) (l : D' ≤ D) {Y : L.Sub ι} (a : c.Alg Y) (b : Bdl Y) (o : On c.σ.sitesᶜ Y) {k : ℕ} {δ} (δ0 : 0 < δ)
    (hk : D.mass ≤ k) (h1 : H1 ⊥ (sheaf Y) (k - D.mass) < δ) (h2 : H1 ⊥ (sheaf Y) (k - D'.mass) < δ) (thin : D'.layer D Y Y k ≤ δ) (f : Mat ι κ) (u) :
    |(D.mass - D'.mass) * rk ((val v (c.tr u Y)).map f) -
      exc ((c.σ.Γ k (sheaf Y) ⊓ (y (c.tr (u * s) (D'.K k))).left ι).map (f.right _)) ((y (c.tr (u * s) (D.K k))).left κ)| ≤ 3 * δ := by
  set N := c.σ.Γ k (sheaf Y)
  have cN : c.C N := c.σ.const_Γ ..
  have nN := c.C.neutral cN
  have aN := c.alg_of_const cN
  let V (D : c.Div) (τ : Z) := y (c.tr τ (D.K k))
  have nV D τ : Neutral (V D τ) := y.neutral _
  have dom := c.σ.dom_sheaf (c.reg_of_alg a) o
  have rr {D} (m : D ∈ 𝒟) τ : exc N ((V D τ).left ι) ∈ Set.Icc (rk Y * D.mass - H1 ⊥ (sheaf Y) (k - D.mass)) (rk Y * D.mass) := by
    have h := c.σ.vanLaws.excess_le_lenMod dom (D.regular (τ • y)) k
    have h' := c.σ.vanLaws.lenMod_le dom (D.regular (τ • y)) k
    rw [← (good τ D m).apply_K, lenMod_sheaf (.of_forall (D.nonneg _)) b, (good τ D m).mass_eq] at h h'
    exact ⟨sub_le_iff_le_add.2 h', h⟩
  have d {D} (m : D ∈ 𝒟) : y.Dom (D.K k) := (good 1 D m).dom k
  have ex {ι : Type} [Finite ι] {X Y : L.Sub ι} (h : Neutral X) (h' : Neutral Y) : exc (val v X) (val v Y) = exc X Y := by
    simp only [exc, ← val_sup v h h', Spec.rk_eq]
  have le : V D (u * s) ≤ V D' (u * s) := y.emb.mono (y.dom_tr _ (d m)) (y.dom_tr _ (d m')) ((c.tr _).mono (D.alg_K k) (D'.alg_K k) (Div.K_anti l k))
  have r : rk (val v (V D' (u * s))) - rk (val v (V D (u * s))) = D.mass - D'.mass := by
    simp [V, d m, d m', Div.rk_K, hk, (Div.mass_mono l).trans hk]
  have := nV D (u * s); have := nV D' (u * s); have := D.alg_K k; have := D'.alg_K k
  have := excess_map_layer (M := val v (N ⊓ (V D' (u * s)).left ι)) (δ := 2 * δ)
    (on_val v (y.on (c.on_tr (u * s) (D.on_K k)))) (on_val v (y.on (c.on_tr (u * s) (D'.on_K k)))) (on_val v (c.on_tr u o))
    ((val v).mono le) (by rw [← Lax.map_left]; exact (val v).mono inf_le_right) δ0.le ?_ ?_ f
  · rw [r, ← val_map v _ (X := N ⊓ _) (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))), ← Lax.map_left, ex (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) (Neutral.left (nV ..))] at this; linarith
  ·
    have h3 : exc (N ⊓ (c.tr u (D'.K k)).left ι) ((c.tr u (D.K k)).left ι ⊔ (c.tr u Y).right _) ≤ δ := by
      refine le_of_eq_of_le (.trans ?_ ((c.tr u).exc_apply_apply (X := N ⊓ (D'.K k).left ι) (Y := (D.K k).left ι ⊔ Y.right _) (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))))) thin
      simp (disch := (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) only [PHom.map_inf, PHom.map_sup, PHom.map_left, PHom.map_right, c.tr_const cN]
    have h4 := ((val v).excess_spec_le _ _).trans h3
    rw [val_left_sup_right v ⟨_, c.on_tr u (D.on_K k), c.on_tr u o⟩, p.val_tr u (d m)] at h4
    have h5 : val v (N ⊓ (c.tr u (D'.K k)).left ι) ≤ val v (N ⊓ (V D' (u * s)).left ι) := by
      rw [val_inf v nN (Neutral.left (nV ..)), Lax.map_left, ← p.val_tr u (d m'), ← Lax.map_left]; exact Lax.inf_le ..
    have h6 := ((D'.tr u).exc_sections_mem_Icc₂ (c.reg_of_alg a) b o k).2
    have h7 := (rr m' (u * s)).1
    rw [Div.K_tr, Div.mass_tr] at h6; rw [excess_eq_rank_sub_rank_inf₂] at h6 h7
    refine (excess_triangle₄ _ (val v (N ⊓ (c.tr u (D'.K k)).left ι)) _).trans ?_
    rw [excess_of_ge₂ h5, Spec.rk_eq, Spec.rk_eq]; linarith
  · have h3 := (rr m (u * s)).1
    have h4 := (rr m' (u * s)).2
    rw [excess_eq_rank_sub_rank_inf₂] at h3 h4
    rw [r, ← Lax.map_left, ex (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) (Neutral.left (nV ..)), excess_eq_rank_sub_rank_inf₂, inf_assoc, inf_eq_right.2 (left_mono (κ := ι) le),
      Spec.rk_eq, rk_tr]; linarith

theorem one_sheet : ∀ᶠ y : c.Point in c.generic, ∀ {v v' s u}, y.Pure v (u * s) → y.Pure v' s →
    ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {Y : L.Sub ι}, c.Expr Y → rk ((val v Y).map f) = rk ((val v' (c.tr u Y)).map f) := by
  obtain ⟨𝒟, n, layer⟩ := c.exists_layer
  filter_upwards [c.eventually_smul ((eventually_countable_ball n).2 fun D _ => D.good)] with y good v v' s u p p' ι κ _ _ f Y e
  wlog o : On c.σ.sitesᶜ Y generalizing Y
  · obtain ⟨g, o⟩ := exists_on_compl c.σ.countable Y
    simpa only [tr_perm, val_perm, ← Hom.map_map, Emb.rk_eq] using this (Constants.expr_perm g e) o
  have a := c.alg_of_expr e
  have b := c.isBundle_of_expr e
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨D', m', D, m, l, lt, thin⟩ := layer a b o (ε := ε / 6) (by positivity)
  have μ0 := sub_pos.2 lt
  have δ0 : 0 < ε / 6 * (D.mass - D'.mass) := by positivity
  have t (D : c.Div) := ((tendsto_H1 (bot_le (a := sheaf Y))).comp (tendsto_natCast_atTop_atTop.atTop_add
    (tendsto_const_nhds (x := -D.mass)))).eventually_lt_const δ0
  obtain ⟨k, h1, h2, hk⟩ := ((t D).and ((t D').and (tendsto_natCast_atTop_atTop.eventually_ge_atTop D.mass))).exists
  simp only [Function.comp, ← sub_eq_add_neg] at h1 h2
  have k1 := p.rk_map_near good m' m l a b o δ0 hk h1 h2 (thin k) f 1
  have k2 := p'.rk_map_near good m' m l a b o δ0 hk h1 h2 (thin k) f u
  rw [one_mul, tr_one] at k1
  rw [abs_le] at k1 k2
  rw [Real.dist_eq, abs_le]
  constructor <;> refine le_of_mul_le_mul_left ?_ μ0 <;> linarith [k1.1, k1.2, k2.1, k2.2]

theorem one_ratio : ∀ᶠ y : c.Point in c.generic, ∀ {v v' s u}, y.Pure v (u * s) → y.Pure v' s → ∀ {J J' t}, Twin (c.trExpr u) J J' →
    Crosses J t v → Crosses J' t v' → ∃ r > 0, (∀ b, tail J v (r * b) = tail J' v' b) ∧
      ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X : L.Sub ι}, c.Alg X → ∀ b, tailOf f X v (r * b) = tailOf f (c.tr u X) v' b := by
  filter_upwards [c.one_sheet] with y h v v' s u p p' J J' t w x x'
  obtain ⟨r, r0, e⟩ := (c.isShift u).exists_ratio (by
    rintro _ _ _ _ ⟨_, _, Y, f, e, rfl, rfl⟩
    rw [share_map _ _ (c.isBundle_of_expr e), share_map _ _ ((c.isShift u).isBundleCondition e), h p p' f e]; rfl) w x x'
  refine ⟨r, r0, e w, fun f X a b => ?_⟩
  obtain ⟨Y, m, l⟩ := Class.closure_iff_seq.1 a
  refine tendsto_nhds_unique ((((continuous_tailOf f v _).tendsto _).comp l).congr fun n => ?_)
    (((continuous_tailOf f v' _).tendsto _).comp (((c.tr u).tendsto_iff (.of_forall fun n => c.alg_of_expr (m n)) a).2 l))
  simp only [Function.comp, tailOf_eq f (c.isBundle_of_expr (m n)), tailOf_eq f (c.isBundle_of_expr (c.expr_tr u (m n)))]
  exact e ⟨_, _, _, f, m n, rfl, rfl⟩ b

end Curve
end GaussianFoundations
end
end

-- Graphs/OrderScale.lean
section
noncomputable section
namespace GaussianFoundations.Graphs
open Lin.Sub Sheaf Places Filter Topology MeasureTheory Curve Set
open scoped ENNReal
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {ι : Type} [Finite ι] {c : Curve L Z} {v v' : L.Place} {t : ℝ}

theorem quantile_of_ratio {F F' : L.Sheaf ι} {r : ℝ} (p : 0 < r) (h : ∀ b, tail F v (r * b) = tail F' v' b) (t) :
    quantile F t v = r * quantile F' t v' := by
  rw [quantile, quantile, ← smul_eq_mul, ← Real.sInf_smul_of_nonneg p.le]; congr 1; ext a
  simp [mem_smul_set_iff_inv_smul_mem₀ p.ne', ← h, p, p.ne']

namespace Isolated
variable (I : Isolated c) {y : c.Point}

theorem alg : c.Alg I.B := c.alg_of_expr I.expr
theorem isBundle_translate (z) : Bdl (c.tr z I.B) := c.isBundle_of_expr (c.expr_tr z I.expr)

def meet (y : c.Point) (z z' : Z) : L.Sheaf Unit := sheaf (c.tr z I.B) ⊔ sheaf (y (c.tr z' I.B))

theorem meet_smul (u z z' : Z) : I.meet (u • y) z z' = I.meet y z (z' * u) := by simp [meet]

theorem tail_meet (y : c.Point) (z z' v a) : tail (I.meet y z z') v a = 1 - rk (y (c.tr z' I.B)) - excessAtDepth (c.tr z I.B) (y (c.tr z' I.B)) v a := by
  rw [excAt_eq (I.isBundle_translate z) (y.isBundle_point_apply _)]; simp [meet]

theorem twin_meet (y z z' u) : Twin (c.trExpr u) (I.meet y z z') (I.meet y (z * u) z') := by
  simpa [meet, c.tr_const (y.const _)] using
    (twin_sheaf (c.expr_tr z I.expr)).sup (c.isShift u) (twin_sheaf (Constants.expr_const (y.const (c.tr z' I.B))))

theorem moving_meet (z z') : c.Moving fun y => I.meet y z z' :=
  (MovingIn.const (Constants.sheaves_sheaf (c.reg_of_alg (c.alg_tr z I.alg)))).sup (.value (c.alg_tr z' I.alg))

theorem corank_meet_le₂ (d : y.Dom I.B) (z z') : sheafCorank (I.meet y z z') ≤ I.t₁ := I.cork_le z (y.const _) (by simp [d])

theorem height_meet (y z z') : height (I.meet y z z') - hid (I.meet y z z') ≤ I.C₀ * Z.exp z := by
  have := height_sup_le (sheaf (c.tr z I.B)) (sheaf (y (c.tr z' I.B)))
  rw [height_neutral (y.neutral _), height_sheaf (I.isBundle_translate z), ← meet] at this
  linarith [I.ht_le z, hiddenDegree_nonneg (I.meet y z z')]

theorem movingDiv_quantile [MovingDivisors c] (l : I.t₁ < t) (z z') : c.MovingDiv fun y => quantile (I.meet y z z') t :=
  MovingIn.quantile (I.moving_meet z z') ((c.eventually_dom I.alg).mono fun _ d => (I.corank_meet_le₂ d z z').trans_lt l)

theorem tail_near {ε} (hε : 0 < ε) : ∃ δ > 0, ∀ z w, dist z w < δ → ∀ y z' v a, tail (I.meet y z z') v a < tail (I.meet y w z') v a + ε := by
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.1 (c.uniformContinuous_tr I.B) ε hε
  refine ⟨δ, hδ, fun z w d y z' v a => ?_⟩
  rw [tail_meet, tail_meet]
  linarith [Graphs.excessAtDepth_le (c.tr w I.B) (y (c.tr z' I.B)) (c.tr z I.B) (y (c.tr z' I.B)) v a, excess_self₃ (y (c.tr z' I.B)),
    excess_le_dist₂ (c.tr w I.B) (c.tr z I.B), h (dist_comm z w ▸ d)]

theorem exists_sound (y : c.Point) : ∃ E ∈ ae (volume : Measure L.Place), MeasurableSet E ∧ ∀ v ∈ E, y.Dom I.B → ∀ z,
    excessAtDepth (c.tr z I.B) (y I.B) v 0 = exc (val v (c.tr z I.B)) (val v (y I.B)) ∧ ∀ t > I.t₁, ∃ n : ℕ, tail (I.meet y z 1) v n < t := by
  obtain ⟨s, ds⟩ := TopologicalSpace.exists_dense_seq Z
  apply Eventually.exists_measurable_mem
  filter_upwards [ae_all_iff.2 fun n => ae_excAt_zero (c.tr (s n) I.B) (y I.B), ae_all_iff.2 fun n => ae_tendsto_tail (I.meet y (s n) 1)] with v h h' d z
  have k := c.continuous_tr I.B
  refine ⟨ds.induction_on z (isClosed_eq (continuous_excAt k continuous_const v 0) (continuous_excess₃ ((val v).continuous.comp k) continuous_const)) h, fun t l => ?_⟩
  obtain ⟨δ, hδ, e⟩ := I.tail_near (half_pos (sub_pos.2 l))
  obtain ⟨m, hm⟩ := ds.exists_dist_lt z hδ
  obtain ⟨n, hn⟩ := (((h' m).comp tendsto_natCast_atTop_atTop).eventually_lt_const (u := (t + I.t₁) / 2) (by linarith [I.corank_meet_le₂ d (s m) 1])).exists
  exact ⟨n, by dsimp only [Function.comp] at hn; linarith [e _ _ hm y 1 v n]⟩

def sound (y : c.Point) : Set L.Place := y.Ω univ ∩ (I.exists_sound y).choose

theorem measurableSet_sound (y) : MeasurableSet (I.sound y) := (y.measurableSet_Ω .univ).inter (I.exists_sound y).choose_spec.2.1
theorem ae_sound (y) : ∀ᵐ v, v ∈ y.Ω univ → v ∈ I.sound y := mem_of_superset (I.exists_sound y).choose_spec.1 fun _ h m => ⟨m, h⟩

def level : ℝ := (I.t₁ + (1 - rk I.B)) / 2

theorem lt_level : I.t₁ < I.level := left_lt_add_div_two.2 I.t₁_lt

def scale (y : c.Point) : L.Place → ℝ := (I.sound y).indicator fun v => quantile (I.meet y (y.offset v)⁻¹ 1) I.level v

theorem scale_nonneg (y v) : 0 ≤ I.scale y v := indicator_nonneg (by simp) v
theorem scale_eq (s : v ∈ I.sound y) : I.scale y v = quantile (I.meet y (y.offset v)⁻¹ 1) I.level v := indicator_of_mem s _

def spread (y : c.Point) : Measure Z := (volume.withDensity fun v => .ofReal (I.scale y v)).map y.offset

theorem spread_apply (y : c.Point) {S} (m : MeasurableSet S) : I.spread y S = ∫⁻ v in y.Ω S, .ofReal (I.scale y v) := by
  rw [spread, Measure.map_apply y.measurable_offset m, withDensity_apply _ (y.measurable_offset m), y.Ω_eq, ← Measure.restrict_restrict (y.measurableSet_Ω .univ)]
  exact (setLIntegral_eq_of_support_subset fun v h => (mem_of_indicator_ne_zero (s := I.sound y) fun (e : I.scale y v = 0) => by simp [e] at h).1).symm

section
variable (d : y.Dom I.B)
include d

theorem exists_tail_lt (s : v ∈ I.sound y) (l : I.t₁ < t) (z) : ∃ n : ℕ, tail (I.meet y z 1) v n < t :=
  ((I.exists_sound y).choose_spec.2.2 v s.2 d z).2 t l

theorem lt_quantile_iff (s : v ∈ I.sound y) (l : I.t₁ < t) {z a} (ha : 0 ≤ a) : a < quantile (I.meet y z 1) t v ↔ t < tail (I.meet y z 1) v a :=
  let ⟨_, h⟩ := I.exists_tail_lt d s l z; Places.lt_quantile_iff ⟨_, h.le⟩ ha

theorem tail_quantile (s : v ∈ I.sound y) (l : I.t₁ < t) (z) : tail (I.meet y z 1) v (quantile (I.meet y z 1) t v) ≤ t :=
  not_lt.1 fun h => lt_irrefl _ ((I.lt_quantile_iff d s l (by simp)).2 h)

theorem crosses (s : v ∈ I.sound y) : Crosses (I.meet y (y.offset v)⁻¹ 1) I.level v := by
  refine ⟨?_, I.exists_tail_lt d s I.lt_level _⟩
  rw [tail_meet, Curve.tr_one, ((I.exists_sound y).choose_spec.2.2 v s.2 d _).1, (Point.pure_offset s.1).val_tr _ d]
  simpa [d, level] using add_div_two_lt_right.2 I.t₁_lt

theorem scale_pos : 0 < I.scale y v ↔ v ∈ I.sound y :=
  ⟨fun h => mem_of_indicator_ne_zero h.ne', fun s => I.scale_eq s ▸ (I.lt_quantile_iff d s I.lt_level le_rfl).2 (I.crosses d s).1⟩

omit d in
theorem continuous_tail (y z' v a) : Continuous fun z => tail (I.meet y z z') v a := by simp only [tail_meet]; exact continuous_const.sub (continuous_excAt (c.continuous_tr _) continuous_const _ _)

theorem measurable_scale : Measurable (I.scale y) := by
  refine measurable_of_Ioi fun a => ?_
  obtain ha | ha := lt_or_ge a 0
  · exact (eq_univ_of_forall fun v => ha.trans_le (I.scale_nonneg y v) : I.scale y ⁻¹' Ioi a = univ) ▸ .univ
  have m := (measurable_uncurry_of_continuous_of_measurable (fun v => I.continuous_tail y 1 v a) fun _ => by (have mathRule0 := @Measurable.tail; fun_prop)).comp
    (y.measurable_offset.inv.prodMk measurable_id)
  convert (I.measurableSet_sound y).inter (m (measurableSet_Ioi (a := I.level))) using 1
  ext v
  by_cases s : v ∈ I.sound y
  · simp [s, I.scale_eq s, I.lt_quantile_iff d s I.lt_level ha]
  · simp [s, scale, ha]

theorem spread_ball_le : ∃ δ > 0, ∃ C, ∀ z, I.spread y (Metric.ball z δ) ≤ .ofReal (C * Z.exp z⁻¹) := by
  obtain ⟨t, l, l'⟩ := exists_between I.lt_level
  obtain ⟨δ, hδ, e⟩ := I.tail_near (sub_pos.2 l')
  refine ⟨δ, hδ, I.C₀ / (t - I.t₁), fun z => ?_⟩
  have k := I.corank_meet_le₂ d z⁻¹ 1
  rw [I.spread_apply y measurableSet_ball]
  calc _ ≤ ∫⁻ v, .ofReal (quantile (I.meet y z⁻¹ 1) t v) := by
        refine le_trans (setLIntegral_mono_ae' (y.measurableSet_Ω measurableSet_ball) ?_) (setLIntegral_le_lintegral ..)
        filter_upwards [I.ae_sound y] with v s m
        have s := s (y.Ω_mono (subset_univ _) m)
        rw [I.scale_eq s]
        exact ENNReal.ofReal_le_ofReal (quantile_le (by simp) ((e _ z⁻¹ (by rw [dist_inv_inv]; exact Point.offset_mem m) ..).le.trans
          (by linarith [I.tail_quantile d s l z⁻¹])))
    _ ≤ _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal (integrable_quantile (k.trans_lt l)) (.of_forall (by simp)), div_mul_eq_mul_div]
      exact ENNReal.ofReal_le_ofReal ((integral_quantile_le (k.trans_lt l)).trans
        (div_le_div₀ (mul_pos I.C₀_pos (Z.exp_pos _)).le (I.height_meet ..) (sub_pos.2 l) (by linarith)))

end

variable [RegularDivisors L] [MovingDivisors c] [PurePlaces c]

theorem tailOf_scale : ∀ᶠ y in c.generic, ∀ v ∈ I.sound y, ∀ v' ∈ I.sound y, ∀ {u}, y.offset v = u * y.offset v' →
    ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X : L.Sub ι}, c.Alg X → ∀ b,
      tailOf f X v (I.scale y v * b) = tailOf f (c.tr u X) v' (I.scale y v' * b) := by
  filter_upwards [c.one_ratio, c.eventually_dom I.alg] with y h d v s v' s' u e ι κ _ _ f X a b
  obtain ⟨r, p, k, h⟩ := h (e ▸ Point.pure_offset s.1) (Point.pure_offset s'.1)
    (by simpa [e] using I.twin_meet y (y.offset v)⁻¹ 1 u) (I.crosses d s) (I.crosses d s')
  rw [← h f a, I.scale_eq s, I.scale_eq s', quantile_of_ratio p k, mul_assoc]

theorem tail_scale : ∀ᶠ y in c.generic, ∀ v ∈ I.sound y, ∀ v' ∈ I.sound y, ∀ z z' b,
    tail (I.meet y (z * (y.offset v)⁻¹) z') v (I.scale y v * b) = tail (I.meet y (z * (y.offset v')⁻¹) z') v' (I.scale y v' * b) := by
  filter_upwards [I.tailOf_scale] with y h v s v' s' z z' b
  obtain ⟨_, _, X, f, x, e, e'⟩ := I.twin_meet y (z * (y.offset v)⁻¹) z' (y.offset v * (y.offset v')⁻¹)
  rw [mul_assoc, inv_mul_cancel_left] at e'
  rw [← e, ← e', ← tailOf_eq f (c.isBundle_of_expr x), ← tailOf_eq f ((c.isShift _).isBundleCondition x)]
  exact h v s v' s' (by simp) f (c.alg_of_expr x) b

theorem exists_spread : ∃ m, ∀ᶠ y in c.generic, I.spread y = m := by
  obtain ⟨s, ds⟩ := TopologicalSpace.exists_dense_seq Z
  have ex (n) (t : {t : ℚ // I.t₁ < t}) : ∃ ν : Set Z → ℝ≥0∞, ∀ᶠ y in c.generic, ∀ S, MeasurableSet S →
      ∫⁻ v in y.Ω S, .ofReal (quantile (I.meet y (s n)⁻¹ 1) t.1 v) = ν S := by
    let D : c.Div := .of fun y => quantile (I.meet y (s n)⁻¹ 1) t.1
    refine ⟨fun S => .ofReal (D.part S).mass, ?_⟩
    filter_upwards [D.mass_part, Div.coe_of (I.movingDiv_quantile t.2 (s n)⁻¹ 1)] with y h e S m
    rw [h S m, ofReal_integral_eq_lintegral_ofReal (D.integrable y).restrict (.of_forall (D.nonneg y))]
    exact lintegral_congr_ae (e.symm.fun_comp ENNReal.ofReal).restrict
  choose ν hν using ex
  have all := (c.eventually_dom I.alg).and (I.tail_scale.and (eventually_countable_forall.2 fun n => eventually_countable_forall.2 (hν n)))
  obtain ⟨G, hG, all⟩ := all.exists_mem
  suffices le : ∀ y ∈ G, ∀ y' ∈ G, I.spread y ≤ I.spread y' from
    let ⟨y, h⟩ := Filter.nonempty_of_mem hG; ⟨_, mem_of_superset hG fun y' h' => (le _ h' y h).antisymm (le y h _ h')⟩
  intro y h y' h'
  obtain ⟨d, e, q⟩ := all y h
  obtain ⟨d', -, q'⟩ := all y' h'
  refine Measure.le_iff.2 fun S m => ENNReal.le_of_forall_lt_one_mul_le fun ρ hρ => ?_
  lift ρ to NNReal using hρ.ne_top
  obtain ⟨t', l', low⟩ : ∃ t' > I.level, ∀ v ∈ I.sound y, tail (I.meet y (y.offset v)⁻¹ 1) v (I.scale y v * ρ) = t' := by
    obtain n | ⟨w, hw⟩ := (I.sound y).eq_empty_or_nonempty
    · exact ⟨I.level + 1, by simp [n]⟩
    refine ⟨_, (I.lt_quantile_iff d hw I.lt_level (mul_nonneg (I.scale_nonneg y w) ρ.2)).1 ?_, fun v hv => by simpa using e v hv w hw 1 1 ρ⟩
    rw [← I.scale_eq hw]; exact mul_lt_of_lt_one_right ((I.scale_pos d).2 hw) (by exact_mod_cast hρ)
  obtain ⟨t, l1, l2⟩ := exists_rat_btwn l'
  have l := I.lt_level.trans l1
  obtain ⟨δ, hδ, near⟩ := I.tail_near (lt_min (sub_pos.2 l1) (sub_pos.2 l2))
  have small n S (m : MeasurableSet S) (b : S ⊆ Metric.ball (s n) δ) : ρ * I.spread y S ≤ I.spread y' S := by
    rw [I.spread_apply _ m, I.spread_apply _ m, ← lintegral_const_mul' _ _ (by simp)]
    refine le_trans (setLIntegral_mono_ae' (y.measurableSet_Ω m) ?_) (((q n ⟨t, l⟩ S m).trans (q' n ⟨t, l⟩ S m).symm).trans_le
      (setLIntegral_mono_ae' (y'.measurableSet_Ω m) ?_))
    · filter_upwards [I.ae_sound y] with v k m
      have k := k (y.Ω_mono (subset_univ _) m)
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul ρ.coe_nonneg, mul_comm]
      refine ENNReal.ofReal_le_ofReal ((I.lt_quantile_iff d k l (mul_nonneg (I.scale_nonneg ..) ρ.coe_nonneg)).2 ?_).le
      linarith [near (y.offset v)⁻¹ (s n)⁻¹ (by rw [dist_inv_inv]; exact b (Point.offset_mem m)) y 1 v (I.scale y v * ρ), low v k,
        min_le_right (t - I.level) (t' - t)]
    · filter_upwards [I.ae_sound y'] with v k m
      have k := k (y'.Ω_mono (subset_univ _) m)
      refine ENNReal.ofReal_le_ofReal (quantile_le (I.scale_nonneg ..) ?_)
      have := I.tail_quantile d' k I.lt_level (y'.offset v)⁻¹
      rw [← I.scale_eq k] at this
      linarith [near (s n)⁻¹ (y'.offset v)⁻¹ (by rw [dist_inv_inv, dist_comm]; exact b (Point.offset_mem m)) y' 1 v (I.scale y' v),
        min_le_left (t - I.level) (t' - t)]
  let U n := S ∩ Metric.ball (s n) δ
  have mU := MeasurableSet.disjointed fun n => show MeasurableSet (U n) from m.inter measurableSet_ball
  have : S = ⋃ n, disjointed U n := by
    rw [iUnion_disjointed, ← inter_iUnion]; exact (inter_eq_left.2 fun z _ => mem_iUnion.2 (ds.exists_dist_lt z hδ)).symm
  rw [this, measure_iUnion (disjoint_disjointed U) mU, measure_iUnion (disjoint_disjointed U) mU, ← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum fun n => small n _ (mU n) ((disjointed_subset U n).trans inter_subset_right)

end Isolated
end GaussianFoundations.Graphs
end
end

-- Graphs/Normalisation.lean
section
noncomputable section
namespace GaussianFoundations.Graphs.Isolated
open Lin.Sub Sheaf Places Filter Topology MeasureTheory Curve Set
open scoped ENNReal Pointwise
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} (I : Isolated c)

theorem spread_smul {y : c.Point} {τ : Z} {g : ℝ} (g0 : 0 ≤ g) (h : ∀ᵐ v, I.scale (τ • y) v = g * I.scale y v) :
    I.spread (τ • y) = ENNReal.ofReal g • (I.spread y).map (· * τ⁻¹) := by
  ext S m
  rw [Measure.smul_apply, Measure.map_apply (by fun_prop) m, I.spread_apply _ m, I.spread_apply _ (measurable_mul_const _ m), Point.Ω_smul,
    image_mul_right, smul_eq_mul, ← lintegral_const_mul' _ _ (by simp)]
  exact lintegral_congr_ae (ae_restrict_of_ae (h.mono fun v e => by simp only [e, ENNReal.ofReal_mul g0]))

theorem spread_ne_zero {m} (h : ∀ᶠ y in c.generic, I.spread y = m) : m ≠ 0 := by
  rintro rfl
  obtain ⟨y, n, d, e⟩ := (c.frequently_pure.and_eventually ((c.eventually_dom I.alg).and h)).exists
  rw [spread, Measure.map_eq_zero_iff (by (have mathRule0 := y.measurable_offset; have mexp := Z.measurable_exp; fun_prop)), withDensity_eq_zero_iff (I.measurable_scale d).ennreal_ofReal.aemeasurable] at e
  refine n (measure_eq_zero_iff_ae_notMem.2 ?_)
  filter_upwards [e, I.ae_sound y] with v e s m using ((I.scale_pos d).2 (s m)).not_ge (by simpa using e)

theorem le_exp {F : Z → ℝ} {C g : ℝ} {z τ : Z} (p : 0 < F z) (b : ∀ z, F z ≤ C * Z.exp z⁻¹) (h : ∀ z, F z = g * F (z * τ)) : g ≤ Z.exp τ := by
  have x := Z.exp_pos τ
  have (n : ℕ) : ∀ z, (g / Z.exp τ) ^ n * (F z * Z.exp z) ≤ C := by
    induction n with
    | zero => intro z; simpa [le_mul_inv_iff₀ (Z.exp_pos z)] using b z
    | succ n ih => intro z; convert ih (z * τ⁻¹) using 1; rw [h (z * τ⁻¹), pow_succ]; simp; ring
  refine not_lt.1 fun l => ?_
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (C / (F z * Z.exp z)) ((one_lt_div x).2 l)
  exact (this n z).not_gt ((div_lt_iff₀ (mul_pos p (Z.exp_pos z))).1 hn)

variable [RegularDivisors L] [MovingDivisors c] [PurePlaces c]

theorem exists_scale_smul : ∀ᶠ y in c.generic, ∀ τ : Z, ∃ g ≥ 0, ∀ᵐ v, I.scale (τ • y) v = g * I.scale y v := by
  filter_upwards [c.eventually_dom I.alg, I.tail_scale] with y d e τ
  obtain ⟨g, g0, h⟩ : ∃ g ≥ 0, ∀ v ∈ I.sound y, quantile (I.meet y (τ * (y.offset v)⁻¹) τ) I.level v = g * I.scale y v := by
    obtain n | ⟨w, hw⟩ := (I.sound y).eq_empty_or_nonempty
    · exact ⟨0, by simp [n]⟩
    have p := (I.scale_pos d).2 hw
    refine ⟨quantile (I.meet y (τ * (y.offset w)⁻¹) τ) I.level w / I.scale y w, div_nonneg (by simp) p.le, fun v hv => ?_⟩
    refine (quantile_of_ratio (F' := I.meet y (τ * (y.offset w)⁻¹) τ) (v' := w) (div_pos ((I.scale_pos d).2 hv) p) (fun b => ?_) _).trans (by ring)
    rw [mul_comm_div, e v hv w hw, mul_div_cancel₀ _ p.ne']
  refine ⟨g, g0, ?_⟩
  have o : (τ • y).Ω univ = y.Ω univ := by simp [(mul_right_surjective τ).range_eq]
  filter_upwards [I.ae_sound y, I.ae_sound (τ • y)] with v s s'
  by_cases m : v ∈ y.Ω univ
  · simp [I.scale_eq (s' (o ▸ m)), meet_smul, Point.offset_smul m, h v (s m)]
  · rw [scale, scale, indicator_of_notMem (show v ∉ I.sound (τ • y) from fun h => m (o ▸ h.1)), indicator_of_notMem (show v ∉ I.sound y from fun h => m h.1), mul_zero]

theorem scale_smul : ∀ᶠ y in c.generic, ∀ τ : Z, ∀ᵐ v, I.scale (τ • y) v = Z.exp τ * I.scale y v := by
  obtain ⟨m, hm⟩ := I.exists_spread
  filter_upwards [c.eventually_dom I.alg, I.exists_scale_smul, hm, c.eventually_smul hm] with y d h e e' τ
  choose g g0 h using h
  obtain ⟨δ, hδ, C, b⟩ := I.spread_ball_le d
  rw [e] at b
  let F z := m.real (Metric.ball z δ)
  have k τ z : F z = g τ * F (z * τ) := by
    have := I.spread_smul (g0 τ) (h τ)
    rw [e', e] at this
    conv_lhs => unfold F; rw [this]
    simp [F, map_measureReal_apply (measurable_mul_const _) measurableSet_ball, g0 τ]
  obtain ⟨z, p⟩ := Measure.nonempty_support (I.spread_ne_zero hm)
  have p : 0 < F z := ENNReal.toReal_pos ((Measure.mem_support_iff_forall z).1 p _ (Metric.ball_mem_nhds z hδ)).ne' (ne_top_of_le_ne_top (by simp) (b z))
  have l τ := le_exp (C := |C|) p (fun z => by
    have := Z.exp_pos z⁻¹
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) ((b z).trans (by gcongr; apply le_abs_self))) (k τ)
  have one : g τ * g τ⁻¹ = 1 := mul_right_cancel₀ p.ne' (by simpa [← k, mul_assoc] using congrArg (g τ * ·) (k τ⁻¹ (z * τ)).symm)
  have := mul_le_mul_of_nonneg_left (l τ⁻¹) (g0 τ)
  rw [one, Z.exp_inv, le_mul_inv_iff₀ (Z.exp_pos τ), one_mul] at this
  exact (l τ).antisymm this ▸ h τ

theorem exists_preserving : ∃ k > 0, ∀ᶠ y in c.generic,
    MeasurePreserving y.offset (volume.withDensity fun v => .ofReal (I.scale y v * (k * Z.exp (y.offset v)))) volume := by
  obtain ⟨m, hm⟩ := I.exists_spread
  obtain ⟨y, d, h, e, e'⟩ := ((c.eventually_dom I.alg).and (I.scale_smul.and (hm.and (c.eventually_smul hm)))).exists
  obtain ⟨δ, hδ, C, b⟩ := I.spread_ball_le d
  have : IsLocallyFiniteMeasure m := ⟨fun z => ⟨_, Metric.ball_mem_nhds z hδ, (e ▸ b z).trans_lt (by simp)⟩⟩
  let μ := m.withDensity fun σ => .ofReal (Z.exp σ)
  have int {f : Z → ℝ≥0∞} (h : Measurable f) : ∫⁻ σ, f σ ∂μ = ∫⁻ σ, .ofReal (Z.exp σ) * f σ ∂m :=
    lintegral_withDensity_eq_lintegral_mul _ (by (have mathRule0 := Z.measurable_exp; have moff := y.measurable_offset; fun_prop)) h
  have : IsLocallyFiniteMeasure μ := .withDensity_ofReal Z.continuous_exp
  have : μ.IsMulRightInvariant := ⟨fun τ => Measure.ext_of_lintegral _ fun f hf => by
    have := I.spread_smul (Z.exp_pos _).le (h τ⁻¹)
    rw [e', e, inv_inv] at this
    rw [lintegral_map hf (by fun_prop), int (by fun_prop), int hf]
    conv_rhs => rw [this, lintegral_smul_measure, lintegral_map (by (have mathRule0 := Z.measurable_exp; have moff := y.measurable_offset; fun_prop)) (by (have mathRule0 := Z.measurable_exp; have moff := y.measurable_offset; fun_prop)), smul_eq_mul, ← lintegral_const_mul' _ _ (by simp)]
    refine lintegral_congr fun σ => ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Z.exp_pos _).le, mul_comm (Z.exp τ⁻¹), ← Z.exp_mul, mul_inv_cancel_right]⟩
  obtain ⟨r, hr⟩ : ∃ r : NNReal, μ = r • volume := ⟨μ.inv.haarScalarFactor volume, by
    ext S; simpa using congrArg (· S⁻¹) (Measure.isMulLeftInvariant_eq_smul μ.inv volume)⟩
  have r0 : r ≠ 0 := by
    rintro rfl
    have := ae_neBot.2 (I.spread_ne_zero hm)
    rw [zero_smul, withDensity_eq_zero_iff (by (have mathRule0 := Z.measurable_exp; have moff := y.measurable_offset; fun_prop))] at hr
    obtain ⟨σ, h⟩ := hr.exists
    exact (Z.exp_pos σ).not_ge (by simpa using h)
  refine ⟨(r⁻¹ : NNReal), by positivity, ?_⟩
  filter_upwards [c.eventually_dom I.alg, hm] with y d e
  refine ⟨y.measurable_offset, Measure.ext_of_lintegral _ fun f hf => ?_⟩
  have := I.measurable_scale d
  rw [← (inv_smul_eq_iff₀ r0).2 hr, lintegral_smul_measure, int hf, ← e, spread, lintegral_map hf (by (have mathRule0 := y.measurable_offset; have mexp := Z.measurable_exp; fun_prop)), lintegral_map (by (have mathRule0 := y.measurable_offset; have mexp := Z.measurable_exp; fun_prop)) (by (have mathRule0 := y.measurable_offset; have mexp := Z.measurable_exp; fun_prop)),
    lintegral_withDensity_eq_lintegral_mul _ (by (have mathRule0 := Z.measurable_exp; have moff := y.measurable_offset; fun_prop)) (by (have mathRule0 := Z.measurable_exp; have moff := y.measurable_offset; fun_prop)), lintegral_withDensity_eq_lintegral_mul _ (by (have mathRule0 := Z.measurable_exp; have moff := y.measurable_offset; fun_prop)) (by (have mathRule0 := Z.measurable_exp; have moff := y.measurable_offset; fun_prop)),
    ENNReal.smul_def, smul_eq_mul, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  refine lintegral_congr fun v => ?_
  simp only [Pi.mul_apply, ENNReal.ofReal_mul (I.scale_nonneg y v), ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]; ring

include I in
theorem normalised : Nonempty (Normalised c) := by
  classical
  obtain ⟨k, k0, pres⟩ := I.exists_preserving
  let _ : Units c := ⟨fun y => if y.Dom I.B then fun v => I.scale y v * (k * Z.exp (y.offset v)) else 0⟩
  have yes {y : c.Point} (d : y.Dom I.B) : y.unit = fun v => I.scale y v * (k * Z.exp (y.offset v)) := ite_eq_left d
  have no {y : c.Point} (d : ¬y.Dom I.B) : y.unit = 0 := ite_eq_right d
  have kp σ := mul_pos k0 (Z.exp_pos σ)
  have pos {y : c.Point} {v} : 0 < y.unit v ↔ y.Dom I.B ∧ v ∈ I.sound y := by
    by_cases d : y.Dom I.B
    · simp [yes d, d, mul_pos_iff_of_pos_right (kp _), I.scale_pos d]
    · simp [no d, d]
  refine ⟨{ unit_nonneg y v := ?_, measurable_unit y := ?_, pure_of_unit h := Point.pure_offset (pos.1 h).2.1, normal := ?_ }⟩
  · by_cases d : y.Dom I.B
    exacts [yes d ▸ mul_nonneg (I.scale_nonneg y v) (kp _).le, by simp [no d]]
  · by_cases d : y.Dom I.B
    exacts [yes d ▸ (I.measurable_scale d).mul (by (have mathRule0 := Z.measurable_exp; have moff := y.measurable_offset; fun_prop)), no d ▸ measurable_const]
  filter_upwards [c.eventually_dom I.alg, pres, I.scale_smul, I.tailOf_scale] with y d pres s e
  refine ⟨(I.ae_sound y).mono fun v h m => pos.2 ⟨d, h m⟩, by rwa [yes d], fun u => (s u).mono fun v h => ?_, fun {v v' u} p p' o ι κ _ _ f X a b => ?_⟩
  · simp only [yes d, yes (y := u • y) d, h]
    by_cases m : v ∈ I.sound y
    · have := Z.exp_pos u; rw [Point.offset_smul m.1, Z.exp_mul, Z.exp_inv]; field_simp
    · simp [scale, m]
  · simp only [yes d, mul_assoc]
    rw [e v (pos.1 p).2 v' (pos.1 p').2 o f a, o, Z.exp_mul]; ring_nf

end GaussianFoundations.Graphs.Isolated
end
end

-- Theta/Stack.lean
section
noncomputable section
namespace GaussianFoundations.Theta
open Lin.Sub Finset
open scoped BigOperators
variable {L : Lin} [World L] {ι κ : Type} [Finite ι] [Fintype κ] {V : L.Div}

theorem dist_le_one (X Y : L.Sub Unit) : dist X Y ≤ 1 := by rw [dist_eq_rk]; linarith [rk_le_one (X ⊔ Y), rk_nonneg (X ⊓ Y)]

theorem exists_move {A : Set Site} (c : A.Countable) :
    ∃ f : L.Sub ι → L.Sub ι, (∀ X, On Aᶜ (f X)) ∧ ∀ X Y, ∃ g, f X = perm g X ∧ f Y = perm g Y := by
  obtain ⟨e⟩ := Cardinal.eq.1 (Cardinal.mk_compl_of_infinite A (c.le_aleph0.trans_lt Cardinal.aleph0_lt_mk)).symm
  have ext {S : Set Site} (h : S.Countable) := Site.exists_extend h (Subtype.val_injective.comp e.injective).injOn
  choose S c o using exists_on (L := L) (ι := ι)
  choose g h using fun X => ext (c X)
  refine ⟨fun X => perm (g X) X, fun X => on_perm.2 (On.mono (o X) fun s m => ?_), fun X Y => ?_⟩
  · rw [Set.mem_preimage, h X s m]; exact (e s).2
  obtain ⟨k, p⟩ := ext ((c X).union (c Y))
  exact ⟨k, On.congr (o X) fun s m => by rw [h X s m, p s (.inl m)], On.congr (o Y) fun s m => by rw [h Y s m, p s (.inr m)]⟩

variable [Reductions L]

theorem dist_red_of_not (h : ¬PosDiv V) (X Y : L.Sub ι) : dist (red V X) (red V Y) = dist X Y := by
  have := rk_map_red_of_not h (.fst + .snd) (X.prod Y)
  rw [Lax.map_prod, ← Lin.Sub.sup_eq_map, ← Lin.Sub.sup_eq_map] at this
  simp [dist_eq_two_mul_excess, exc, this]

@[simp] theorem dist_red_zero (X Y : L.Sub ι) : dist (red 0 X) (red 0 Y) = dist X Y :=
  dist_red_of_not (fun h => by simpa using h.pos) X Y

variable (L κ) in
theorem exists_avg : ∃ f : (κ → L.Sub Unit) → L.Sub Unit, (∀ X, (∀ k, Bdl (X k)) → Bdl (f X) ∧ ht (f X) ≤ 𝔼 k, ht (X k)) ∧
    ∀ V X Y, dist (red V (f X)) (red V (f Y)) = 𝔼 k, dist (red V (X k)) (red V (Y k)) := by
  cases isEmpty_or_nonempty κ
  · exact ⟨fun _ => ⊥, by simp⟩
  obtain ⟨Φ, h, n⟩ := World.exists_packing (L := L) (κ × Unit)
  obtain ⟨A, c, o⟩ := exists_on (packBase Φ)
  obtain ⟨f, off, e⟩ := exists_move (L := L) (ι := κ × Unit) c
  have i X : Indep (f X) (packBase Φ) := ⟨Aᶜ, off X, by simpa⟩
  have q : Neutral (packBase Φ) := Neutral.packBase n
  refine ⟨fun X => pack Φ (f (pi X) ⊓ (packBase Φ).pow _), fun X b => ?_, fun V X Y => ?_⟩
  · obtain ⟨g, e, -⟩ := e (pi X) ⊥
    have b' : Bdl (f (pi X)) := e ▸ Invariant.bdl_perm g (Bdl.pi b)
    have b'' := Bdl.inf b' (Bdl.pow q.1)
    refine ⟨Bdl.pack n.1 b'', (ht_map_le _ (Bdl.inf n.1 (Bdl.comap b''))).trans ?_⟩
    grw [ht_inf_le n.1 (Bdl.comap b''), ht_comap_le _ b'', ht_inf_pow b' q.1 (i _), e, ht_perm g (Bdl.pi b)]
    simp [n.2, q.2, h.rk_base, ht_pi b, Fintype.expect_eq_sum_div_card, inv_mul_eq_div]
  obtain ⟨g, x, y⟩ := e (pi X) (pi Y)
  by_cases p : PosDiv V
  · have m (Z : L.Sub (κ × Unit)) : Z ⊓ (packBase Φ).pow _ ∈ Set.Icc (Φ.comap .inl) (Φ.map .fst) :=
      ⟨fun z m => (h.packs.zero_iff (x := z) (y := 0) (by simpa using m)).2 rfl ▸ zero_mem _, h.packs.map_fst ▸ inf_le_right⟩
    have e Z : pack Φ Z = Φ.relImage Z := by apply GaussianFoundations.Lin.Sub.ext; intro; simp [mem_pack, mem_relImage, Lin.Sub.Rel]
    simp only [← distAt_eq p, e]
    rw [distAt_relImage p n (m _) (m _), distAt_inf_pow p (i _) (i _), x, y, distAt_perm]
    simp [distAt_pi p, h.rk_base, Fintype.expect_eq_sum_div_card, div_eq_mul_inv]
  · simp only [dist_red_of_not p, h.packs.pack_inf_base, h.packs.dist_pack (i _) (i _)]
    simp [x, y, h.rk_base, Fintype.expect_eq_sum_div_card, div_eq_mul_inv]

def avg : (κ → L.Sub Unit) → L.Sub Unit := (exists_avg L κ).choose

section
variable {X Y : κ → L.Sub Unit}
theorem bundle_avg (h : ∀ k, Bdl (X k)) : Bdl (avg X) := ((exists_avg L κ).choose_spec.1 X h).1
theorem ht_avg (h : ∀ k, Bdl (X k)) : ht (avg X) ≤ 𝔼 k, ht (X k) := ((exists_avg L κ).choose_spec.1 X h).2
theorem dist_red_avg : dist (red V (avg X)) (red V (avg Y)) = 𝔼 k, dist (red V (X k)) (red V (Y k)) := (exists_avg L κ).choose_spec.2 ..
theorem dist_avg : dist (avg X) (avg Y) = 𝔼 k, dist (X k) (Y k) := by simpa using dist_red_avg (V := 0) (X := X) (Y := Y)
end

def stack (m : ℕ) (X : ℕ → L.Sub Unit) : L.Sub Unit := avg fun i : Fin m => X i

variable {X Y : ℕ → L.Sub Unit} {m c : ℕ}

theorem isBundle_stack (h : ∀ i, Bdl (X i)) : Bdl (stack m X) := bundle_avg fun _ => h _
theorem ht_stack (h : ∀ i, Bdl (X i)) : ht (stack m X) ≤ (∑ i ∈ range m, ht (X i)) / m :=
  (ht_avg fun _ => h _).trans (by simp [expect_eq_sum_div_card, sum_range])
theorem dist_red_stack : dist (red V (stack m X)) (red V (stack m Y)) = 𝔼 i ∈ range m, dist (red V (X i)) (red V (Y i)) := by
  simp [stack, dist_red_avg, expect_eq_sum_div_card, sum_range]
theorem dist_stack : dist (stack m X) (stack m Y) = (∑ i ∈ range m, dist (X i) (Y i)) / m := by
  simpa [expect_eq_sum_div_card] using dist_red_stack (V := 0) (X := X) (Y := Y) (m := m)

theorem dist_stack_le {a : ℝ} (h : ∑ i ∈ range m, exc (X i) (Y i) ≤ a) (h' : ∑ i ∈ range m, exc (Y i) (X i) ≤ a) :
    dist (stack m X) (stack m Y) ≤ 2 * a / m := by
  rw [dist_stack]; gcongr; simp only [dist_eq_excess_add_excess, sum_add_distrib]; linarith

omit [Reductions L]

theorem sum_exc_le_of_le_shift (mono : Monotone Y) (h : ∀ i < m, X i ≤ Y (i + c)) : ∑ i ∈ range m, exc (X i) (Y i) ≤ c := by
  induction c generalizing X with
  | zero => simpa using sum_nonpos fun i l => (excess_eq_zero₂.2 (h i (mem_range.1 l))).le
  | succ c ih =>
    have := sum_le_sum (s := range m) fun i l => (excess_mono₃ (h i (mem_range.1 l)) le_rfl).trans (excess_triangle₄ _ (Y (i + c)) (Y i))
    have e i : exc (Y (i + (c + 1))) (Y (i + c)) = rk (Y (i + 1 + c)) - rk (Y (i + c)) := by
      rw [excess_of_ge₂ (mono (by omega))]; ring_nf
    simp only [sum_add_distrib, e, sum_range_sub fun i => rk (Y (i + c))] at this
    push_cast; linarith [ih fun _ _ => le_rfl, rk_le_one (Y (m + c)), rk_nonneg (Y (0 + c))]

theorem mul_sum_exc_le_sum_add_rank (hX : Monotone X) (hY : Monotone Y) (n : ℕ) :
    n * ∑ i ∈ range m, exc (X (i * n)) (Y (i * n)) ≤ ∑ j ∈ range (m * n), exc (X j) (Y j) + n * rk (Y (m * n)) := by
  induction m with
  | zero => simp [mul_nonneg]
  | succ m ih =>
    have := card_nsmul_le_sum (range n) (fun j => exc (X (m * n + j)) (Y (m * n + j)))
      (exc (X (m * n)) (Y (m * n)) - exc (Y (m * n + n)) (Y (m * n))) fun j l => sub_le_iff_le_add.2 <|
        (excess_triangle₄ _ (Y (m * n + n)) _).trans (add_le_add (excess_mono₃ (hX (by omega)) (hY (by simpa using (mem_range.1 l).le))) le_rfl)
    rw [excess_of_ge₂ (hY (by omega)), card_range, nsmul_eq_mul] at this
    rw [sum_range_succ, add_one_mul, sum_range_add]; linarith

end GaussianFoundations.Theta
end
end

-- Graphs/ProfileDivisors.lean
section
noncomputable section
namespace GaussianFoundations.Graphs
open Lin.Sub Sheaf Places Filter Topology MeasureTheory Curve Set
variable {L : Lin} [World L] [Sheaves L] [Places L] [RegularDivisors L] {Z : Flow} {c : Curve L Z} [MovingDivisors c] [PurePlaces c] [Normalised c]
  {φ ψ : Z → ℝ}

variable (c) in
structure Realised (φ : Z → ℝ) : Prop where
  measurable : Measurable φ
  out : ∃ D : c.Div, ∀ᶠ y in c.generic, D y =ᵐ[volume] y.graph φ

namespace Realised

theorem sup : Realised c φ → Realised c ψ → Realised c (φ ⊔ ψ) := fun ⟨m, D, h⟩ ⟨m', D', h'⟩ => ⟨m.sup m', D ⊔ D', by
  filter_upwards [h, h', D.coe_sup D'] with y e e' k using y.graph_sup ▸ k.trans (e.sup e')⟩

theorem shift (u : Z) : Realised c φ → Realised c (Z.shift u φ) := fun ⟨m, D, h⟩ => ⟨m.comp (measurable_mul_const _), D.tr u, by
  filter_upwards [c.eventually_smul h, c.normal] with y e n
  rw [Div.coe_tr]; exact (e u).trans (n.graph_shift u φ)⟩

theorem graph_indicator (y : c.Point) (S : Set Z) (φ : Z → ℝ) : y.graph (S.indicator φ) = (y.Ω S).indicator (y.graph φ) := by
  ext v; rw [y.Ω_eq]
  by_cases m : v ∈ y.Ω univ
  · by_cases s : y.offset v ∈ S <;> simp [Point.graph, m, s]
  · simp [Point.graph, m, y.unit_eq_zero m]

theorem indicator {S : Set Z} (s : MeasurableSet S) : Realised c φ → Realised c (S.indicator φ) := fun ⟨m, D, h⟩ => ⟨m.indicator s, D.part S, by
  filter_upwards [h, D.coe_part s] with y e k using graph_indicator y S φ ▸ k.trans e.indicator⟩

theorem of_tendsto {f : ℕ → Z → ℝ} (r : ∀ n, Realised c (f n)) (m : Measurable φ) (i : Integrable φ) (b : ∀ n σ, |f n σ| ≤ φ σ)
    (l : ∀ σ, Tendsto (f · σ) atTop (𝓝 (φ σ))) : Realised c φ := by
  choose D h using fun n => (r n).out
  let J (y : c.Point) (D : c.Div) := (D.integrable y).toL1 _
  have d (D D' : c.Div) : ∀ᶠ y in c.generic, dist (J y D) (J y D') = dist D D' := (D.dist_eq D').mono fun y e => by
    rw [e, dist_eq_norm, ← Integrable.toL1_sub, L1.norm_of_fun_eq_integral_norm]; rfl
  have t : ∀ᶠ y in c.generic, ∃ i : Integrable (y.graph φ), Tendsto (fun n => J y (D n)) atTop (𝓝 (i.toL1 _)) := by
    filter_upwards [c.normal, eventually_countable_forall.2 h] with y n e
    refine ⟨n.integrable_graph i, tendsto_iff_edist_tendsto_0.2 ?_⟩
    simp only [J, Integrable.edist_toL1_toL1]; simp only [edist_dist, dist_eq_norm]
    refine tendsto_lintegral_norm_of_dominated_convergence (fun k => ((D k).integrable y).1) (n.integrable_graph i).2
      (fun k => (e k).mono fun v e => ?_) ((ae_all_iff.2 e).mono fun v e => ((l _).const_mul _).congr fun k => (e k).symm)
    rw [e, Point.graph, norm_mul, Real.norm_of_nonneg (y.unit_nonneg v)]; exact mul_le_mul_of_nonneg_left (b ..) (y.unit_nonneg v)
  obtain ⟨E, lim⟩ := cauchySeq_tendsto_of_complete (u := D) <| by
    obtain ⟨y, ⟨_, t⟩, e⟩ := (t.and (eventually_countable_forall.2 fun m => eventually_countable_forall.2 fun n => d (D m) (D n))).exists
    simpa only [Metric.cauchySeq_iff, e] using t.cauchySeq
  refine ⟨m, E, ?_⟩
  filter_upwards [t, eventually_countable_forall.2 fun n => d (D n) E] with y ⟨_, t⟩ e
  refine (Integrable.toL1_eq_toL1_iff ..).1 (tendsto_nhds_unique (a := J y E) ?_ t)
  rw [tendsto_iff_dist_tendsto_zero] at lim ⊢; simpa only [e] using lim

theorem eventually (D : c.Div) (h : ∀ᶠ y in c.generic, ∃ φ, Measurable φ ∧ D y =ᵐ[volume] y.graph φ) :
    ∃ φ, Measurable φ ∧ ∀ᶠ y in c.generic, ∀ ψ, Measurable ψ → D y =ᵐ[volume] y.graph ψ → ψ =ᵐ[volume] φ := by
  have k : ∀ᶠ y in c.generic, ∀ ψ, Measurable ψ → D y =ᵐ[volume] y.graph ψ → Integrable ψ ∧ ∀ S, MeasurableSet S → ∫ σ in S, ψ σ = (D.part S).mass := by
    filter_upwards [c.normal, D.mass_part] with y n p ψ m e
    refine ⟨?_, fun S s => ?_⟩
    · rw [← n.preserving.integrable_comp m.aestronglyMeasurable, integrable_withDensity_iff_integrable_smul' y.measurable_unit.ennreal_ofReal (by simp)]
      exact (D.integrable y).congr (e.mono fun v e => by simp [e, Point.graph, y.unit_nonneg])
    · rw [p S s, ← integral_indicator s, ← n.integral_graph (m.indicator s).aestronglyMeasurable, graph_indicator,
        integral_indicator (y.measurableSet_Ω s), integral_congr_ae e.restrict]
  obtain ⟨y, ⟨φ, m, e⟩, p⟩ := (h.and k).exists
  exact ⟨φ, m, k.mono fun _ p' ψ m' e' => Integrable.ae_eq_of_forall_setIntegral_eq _ _ (p' ψ m' e').1 (p φ m e).1 fun S s _ =>
    ((p' ψ m' e').2 S s).trans ((p φ m e).2 S s).symm⟩

end Realised

namespace Isolated
variable (I : Isolated c)

theorem exists_profile : ∀ᶠ y in c.generic, ∃ q, Measurable q ∧ (∀ᶠ σ in 𝓝 1, 0 < q σ) ∧
    ∀ z, quantile (I.meet y z 1) I.level =ᵐ[volume] y.graph (Z.pullback z q) := by
  filter_upwards [c.normal, c.eventually_dom I.alg, I.pure] with y n d pure
  obtain ⟨w, p, s⟩ := n.exists_place (I.ae_sound y)
  have s := s ⟨_, trivial, Point.pure_of_unit p⟩
  let Q σ := quantile (I.meet y (σ * (y.offset w)⁻¹) 1) I.level w
  have lsc : LowerSemicontinuous Q := fun σ a l => by
    obtain ha | ha := lt_or_ge a 0
    · exact .of_forall fun _ => ha.trans_le (quantile_nonneg ..)
    · exact ((((I.continuous_tail y 1 w a).comp (continuous_mul_const (y.offset w)⁻¹)).tendsto σ).eventually_const_lt
        ((I.lt_quantile_iff d s I.lt_level ha).1 l)).mono fun _ => (I.lt_quantile_iff d s I.lt_level ha).2
  have k σ := mul_pos p (Z.exp_pos σ)
  refine ⟨fun σ => Q σ / (y.unit w * Z.exp (σ * (y.offset w)⁻¹)), lsc.measurable.div (by (have mathRule0 := @GaussianFoundations.Flow.continuous_exp; fun_prop)),
    (lsc 1 0 (by simpa [Q, I.scale_eq s] using (I.scale_pos d).2 s)).mono fun σ h => div_pos h (k _), fun z => n.ae_unit_pos.mono fun v u => ?_⟩
  by_cases m : v ∈ y.Ω univ
  · obtain ⟨_, _, X, f, x, e, e'⟩ := I.twin_meet y z 1 (y.offset v * (y.offset w)⁻¹)
    have := Z.exp_pos z; have := Z.exp_pos (y.offset v * (y.offset w)⁻¹)
    rw [quantile_of_ratio (F' := I.meet y (z * (y.offset v * (y.offset w)⁻¹)) 1) (v' := w) (div_pos (u m) (k (y.offset v * (y.offset w)⁻¹))) fun b => ?_]
    · simp only [Point.graph, Flow.pullback, Q, mul_assoc z, Z.exp_mul z]; field_simp
    rw [← e, ← e', ← tailOf_eq f (c.isBundle_of_expr x), ← tailOf_eq f ((c.isShift _).isBundleCondition x), mul_comm_div,
      ← n.tailOf_tr (u m) p (inv_mul_cancel_right ..).symm f (c.alg_of_expr x), ← mul_assoc, mul_div_cancel₀ _ (k _).ne']; rfl
  · rw [Point.graph, y.unit_eq_zero m, zero_mul]
    refine (quantile_le le_rfl ((tail_le_share ..).trans (not_lt.1 fun l => m ?_))).antisymm (by simp)
    exact (pure v z 1 (I.lt_level.trans l)).imp fun _ h => ⟨trivial, h.1⟩

include I

theorem exists_realised : ∃ q, (∀ᶠ σ in 𝓝 1, 0 < q σ) ∧ ∀ z, Realised c (Z.pullback z q) := by
  have N z := Div.coe_of (I.movingDiv_quantile I.lt_level z 1)
  have one (q : Z → ℝ) : Z.pullback 1 q = q := by ext; simp [Flow.pullback]
  obtain ⟨φ, -, h⟩ := Realised.eventually _ (((N 1).and I.exists_profile).mono fun y ⟨e, q, m, _, k⟩ => ⟨q, m, e.trans (one q ▸ k 1)⟩)
  obtain ⟨y, e, ⟨q, m, p, k⟩, u⟩ := ((N 1).and (I.exists_profile.and h)).exists
  refine ⟨q, p, fun z => ⟨(m.comp (measurable_const_mul z)).const_mul _, .of fun y => quantile (I.meet y z 1) I.level, ?_⟩⟩
  filter_upwards [N 1, N z, I.exists_profile, h, c.normal] with y' e' ez ⟨q', m', _, k'⟩ u' n
  have := (u' q' m' (e'.trans (one q' ▸ k' 1))).trans (u q m (e.trans (one q ▸ k 1))).symm
  refine (ez.trans (k' z)).trans ((n.ae_offset ((measurePreserving_mul_left volume z).quasiMeasurePreserving.ae this)).mono fun v h => ?_)
  obtain o | o := (y'.unit_nonneg v).eq_or_lt
  · simp [Point.graph, ← o]
  · simp [Point.graph, Flow.pullback, h o]

theorem realised (m : Measurable φ) (i : Integrable φ) (n : ∀ σ, 0 ≤ φ σ) : Realised c φ := by
  obtain ⟨q, pos, r⟩ := I.exists_realised
  obtain ⟨p, r, dense⟩ : ∃ p : ℕ → Z → ℝ, (∀ k, Realised c (p k)) ∧ ∀ σ a b, 0 < a → a < b → ∃ k, p k σ ∈ Ioo a b := by
    obtain ⟨s, ds⟩ := TopologicalSpace.exists_dense_seq Z
    obtain ⟨e, he⟩ := exists_surjective_nat (ℚ × ℕ)
    refine ⟨fun k => Z.shift (s (e k).2 * Z.real (e k).1) (Z.pullback (Z.real (e k).1) q), fun k => (r _).shift _, fun σ a b ha l => ?_⟩
    obtain ⟨j, (h : 0 < q (σ * (s j)⁻¹))⟩ := ds.mem_nhds (Continuous.tendsto' (f := (σ * ·⁻¹)) (by fun_prop) σ 1 (by simp) pos)
    obtain ⟨x, h1, h2⟩ := exists_rat_btwn (Real.log_lt_log (div_pos ha h) (div_lt_div_of_pos_right l h))
    obtain ⟨k, hk⟩ := he (x, j)
    rw [Real.log_lt_iff_lt_exp (div_pos ha h), div_lt_iff₀ h] at h1
    rw [Real.lt_log_iff_exp_lt (div_pos (ha.trans l) h), lt_div_iff₀ h] at h2
    refine ⟨k, ?_⟩
    simp only [hk, Flow.shift, Flow.pullback, ← Z.real_comm _ (s j)]
    rw [Z.real_comm]; simpa [mul_assoc] using ⟨h1, h2⟩
  let g k := {σ | p k σ ∈ Icc 0 (φ σ)}.indicator (p k)
  have b k σ : g k σ ∈ Icc 0 (φ σ) := by
    classical
    simp only [g, indicator_apply]; split_ifs with h
    exacts [h, ⟨le_rfl, n σ⟩]
  have rg k : Realised c (g k) := (r k).indicator ((measurableSet_le measurable_const (r k).1).inter (measurableSet_le (r k).1 m))
  have lo k σ : 0 ≤ partialSups g k σ := (b k σ).1.trans (le_partialSups g k σ)
  have up k : partialSups g k ≤ φ := partialSups_le _ _ _ fun j _ σ => (b j σ).2
  refine .of_tendsto (f := partialSups g) (fun k => ?_) m i (fun k σ => (abs_of_nonneg (lo k σ)).trans_le (up k σ))
    fun σ => tendsto_order.2 ⟨fun a l => ?_, fun a l => .of_forall fun k => (up k σ).trans_lt l⟩
  · exact Finset.sup'_induction Finset.nonempty_Iic _ (fun _ h _ => h.sup) fun j _ => rg j
  obtain ha | ha := lt_or_ge a 0
  · exact .of_forall fun k => ha.trans_le (lo k σ)
  obtain ⟨a', l, l'⟩ := exists_between l
  obtain ⟨k, h⟩ := dense σ a' _ (ha.trans_lt l) l'
  have : g k σ = p k σ := indicator_of_mem (by exact ⟨by linarith [h.1], h.2.le⟩) _
  exact eventually_atTop.2 ⟨k, fun j hj => (this ▸ l.trans h.1).trans_le (le_partialSups_of_le g hj σ)⟩

theorem movingDiv_graph (h : IsProfile φ) : c.MovingDiv fun y => y.graph φ := by
  obtain ⟨ψ, m, p, e⟩ := h.integrable.aemeasurable.exists_measurable_nonneg (.of_forall h.nonneg)
  obtain ⟨D, k⟩ := (I.realised m (h.integrable.congr e) p).out
  refine D.moving.congr ?_
  filter_upwards [k, c.normal] with y k n
  refine .trans ((n.ae_offset e).mono fun v h => ?_) k.symm
  obtain o | o := (y.unit_nonneg v).eq_or_lt
  · simp [Point.graph, ← o]
  · simp [Point.graph, h o]

end Isolated
end GaussianFoundations.Graphs
end
end

-- Graphs/CodeModulus.lean
section
noncomputable section
namespace GaussianFoundations.Graphs
open Lin.Sub Sheaf Places Filter Topology MeasureTheory Curve Set
variable {L : Lin} [World L] [Sheaves L] [Places L] [RegularDivisors L] {Z : Flow} {c : Curve L Z} [MovingDivisors c] [Graphs.Core c]

theorem drift_code_le (lip : c.Lipschitz) : ∃ C, ∀ h > 0, c.drift (c.A 1) (c.A 1) h ≤ C * h := by
  have a := c.alg_code
  obtain ⟨y, ⟨J, J0, mJ, iJ, pos, pure, C, hC⟩, n, e⟩ := (Frequently.and_eventually lip (c.normal.and (c.eventually_drift (a 1) (a 1)))).exists
  let E (k : ℕ) := {v | 0 < y.unit v ∧ y.unit v ≤ (k + 1) * J v}
  have mE k : MeasurableSet (E k) := by have := y.measurable_unit; unfold E; measurability
  obtain ⟨k, hk⟩ : ∃ k, 0 < ∫ v, (E k).indicator J v := by
    by_contra! h
    have z k := (integral_eq_zero_iff_of_nonneg (indicator_nonneg fun v _ => J0 v) (iJ.indicator (mE k))).1
      ((h k).antisymm (integral_nonneg (indicator_nonneg fun v _ => J0 v)))
    refine pos.ne' (integral_eq_zero_of_ae ?_)
    filter_upwards [ae_all_iff.2 z, pure, n.ae_unit_pos] with v z p u
    by_contra j
    obtain ⟨k, hk⟩ := exists_nat_ge (y.unit v / J v)
    exact j ((indicator_of_mem (s := E k) ⟨u ((p j).imp fun _ h => ⟨trivial, h⟩), (div_le_iff₀ ((J0 v).lt_of_ne' j)).1 (by linarith)⟩ J).symm.trans (z k))
  refine ⟨8 * C * (k + 1) / ∫ v, (E k).indicator J v, fun h hh => ?_⟩
  have r0 : 0 < (k + 1) * h := by positivity
  obtain ⟨s, hs⟩ := hC (2 * ((k + 1) * h)) (by positivity)
  have J1 v : 0 ≤ 2 * ((k + 1) * h) * J v := mul_nonneg (by positivity) (J0 v)
  let F v := excessUpToDepth (c.A 1) (y (c.A (s v))) v (2 * ((k + 1) * h) * J v)
  have hs : ∫ v, F v ≤ _ := le_of_eq_of_le (by simp only [F, excTo_eq (c.bdl 1) (y.isBundle_point_apply _) _ (J1 _), y.rk_code]) hs
  have iF : Integrable F := (iJ.const_mul (2 * ((k + 1) * h))).mono'
    (s.measurable_bind (fun z v => excessUpToDepth (c.A 1) (y (c.A z)) v (2 * ((k + 1) * h) * J v)) fun _ => by (have mathRule0 := @GaussianFoundations.Graphs.measurable_excessUpToDepth.{0}; fun_prop)).aestronglyMeasurable
    (.of_forall fun v => (Real.norm_of_nonneg (excessUpToDepth_nonneg ..)).trans_le ((excessUpToDepth_le_mul _ _ v (J1 v)).trans
      (mul_le_of_le_one_right (J1 v) ((excessAt_le_excess ..).trans ((excess_le_rk₂ ..).trans (rk_le_one _))))))
  have low v : (k + 1) * h * c.drift (c.A 1) (c.A 1) h / 2 * (E k).indicator J v ≤ F v := by
    by_cases m : v ∈ E k
    swap; simp [m, F]
    have j := mul_nonneg r0.le (J0 v)
    have h1 := le_lenTo_sub (sheaf (c.A 1) ⊔ sheaf (y (c.A (s v)))) v j (b := 2 * ((k + 1) * h) * J v) (by linarith)
    have h2 := excessUpToDepth_nonneg (c.A 1) (y (c.A (s v))) v ((k + 1) * h * J v)
    have h3 : c.drift (c.A 1) (c.A 1) h / 2 ≤ excessAtDepth (c.A 1) (y (c.A (s v))) v ((k + 1) * h * J v) := by
      refine le_trans ?_ (monotone_excAt _ _ v (a := y.unit v * h) (by nlinarith [m.2]))
      have := e v m.1 1 (s v) h
      simp only [tr_code, one_mul, Flow.exp_one] at this
      rw [this]; generalize (y.offset v * (s v)⁻¹)⁻¹ = τ
      linarith [c.drift_le (a 1) (a 1) (a 1) (a τ) h, excess_self₃ (c.A 1), excess_swap₂ (c.A 1) (c.A τ), c.rk_code τ,
        c.drift_zero (a 1) (a τ), c.monotone_drift (a 1) (a τ) hh.le]
    rw [excAt_eq (c.bdl 1) (y.isBundle_point_apply _)] at h3
    simp only [F, indicator_of_mem m, excTo_eq (c.bdl 1) (y.isBundle_point_apply _) _ (J1 _), excTo_eq (c.bdl 1) (y.isBundle_point_apply _) _ j] at h2 ⊢
    linarith [mul_le_mul_of_nonneg_left h3 j]
  have := (integral_mono ((iJ.indicator (mE k)).const_mul _) iF low).trans hs
  rw [integral_const_mul] at this
  rw [div_mul_eq_mul_div, le_div_iff₀ hk]
  exact le_of_mul_le_mul_left (by linarith) r0

namespace Isolated
variable (I : Isolated c)

theorem drift_le_mul (lip : c.Lipschitz) : ∃ C, ∀ h > 0, c.drift I.B I.B h ≤ C * h := by
  obtain ⟨C, hC⟩ := drift_code_le lip
  obtain ⟨U, hU⟩ := I.excAt_le
  obtain ⟨y, v, ⟨l, e⟩, p, k⟩ := c.exists_drift I.alg I.alg (hU.and (c.eventually_drift (c.alg_code 1) (c.alg_code 1)))
  refine ⟨∑ u ∈ U, C / Z.exp u, fun h hh => ?_⟩
  rw [k, Finset.sum_mul]; refine (l ..).trans (Finset.sum_le_sum fun u _ => ?_)
  rw [mul_comm_div]; refine le_of_eq_of_le ?_ (hC _ (div_pos hh (Z.exp_pos u)))
  simpa only [tr_code, one_mul, mul_inv_cancel, inv_one, mul_div_cancel₀ _ (Z.exp_pos u).ne'] using e v p u (u * y.offset v) (h / Z.exp u)

def s (σ : Z) (h : ℝ) : ℝ := 1 - rk I.B - c.drift I.B (c.tr σ⁻¹ I.B) h

theorem tail_eq_s : ∀ᶠ y in c.generic, ∀ v, 0 < y.unit v → ∀ z z' h,
    tail (I.meet y z z') v (y.unit v * (Z.exp z * h)) = I.s (z * y.offset v * z'⁻¹) h := by
  filter_upwards [c.eventually_dom I.alg, c.eventually_drift I.alg I.alg] with y d e v p z z' h
  rw [tail_meet, e v p, y.emb.rk_eq (y.dom_tr _ d), rk_tr, s]

theorem s_zero (σ : Z) : I.s σ 0 = 1 - rk I.B - exc I.B (c.tr σ⁻¹ I.B) := by rw [s, c.drift_zero I.alg (c.alg_tr _ I.alg)]

def agreement : Agreement Z where
  s := I.s
  γ := 1 - rk I.B
  t₁ := I.t₁
  C₀ := I.C₀
  t₁_pos := I.t₁_pos
  t₁_lt := I.t₁_lt
  γ_le_one := by simp
  C₀_pos := I.C₀_pos
  s_nonneg σ h := by simpa [s] using (c.drift_le_rk I.alg (c.alg_tr σ⁻¹ I.alg) h).2
  s_le σ h := sub_le_self _ (c.drift_nonneg I.alg (c.alg_tr _ I.alg) h)
  antitone_s σ _ _ l := sub_le_sub_left (c.monotone_drift I.alg (c.alg_tr _ I.alg) l) _
  exists_lt_s {σ t h} l :=
    (eventually_mem_nhdsWithin.and ((((c.continuousWithinAt_drift I.alg (c.alg_tr σ⁻¹ I.alg) h).mono Ioi_subset_Ici_self).tendsto.const_sub _).eventually_const_lt l)).exists
  s_eq_iff {σ} := by
    rw [s_zero, sub_eq_self, excess_eq_zero₂]
    exact ⟨fun l => inv_eq_one.1 (I.faithful (eq_of_le_of_rk_le l (by simp)).symm), by simp +contextual⟩
  dist_le_one {σ} l := not_lt.1 fun d => by
    obtain ⟨y, n, e, pure⟩ := (c.normal.and (I.tail_eq_s.and I.pure)).exists
    have k : Continuous (I.s · 0) := by
      simp only [s_zero]; exact continuous_const.sub (continuous_excess₃ continuous_const ((c.continuous_tr I.B).comp continuous_inv))
    have o : IsOpen {σ | I.t₁ < I.s σ 0 ∧ 1 < dist σ 1} := (isOpen_lt continuous_const k).and (isOpen_lt continuous_const (by fun_prop))
    obtain ⟨v, p, l, d⟩ := (n.frequently o.measurableSet (o.measure_ne_zero _ ⟨σ, l, d⟩)).exists
    obtain ⟨s, q, d'⟩ := pure v 1 1 (l.trans_le (le_of_eq_of_le (by simpa [meet] using (e v p 1 1 0).symm) (tail_le_share _ v 0)))
    exact d.not_gt (by simpa [q.offset_eq] using d')
  s_near ε hε := by
    obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.1 (c.uniformContinuous_tr I.B) ε hε
    refine ⟨δ, hδ, fun σ σ' d a => ?_⟩
    unfold s
    linarith [c.drift_le I.alg (c.alg_tr σ'⁻¹ I.alg) I.alg (c.alg_tr σ⁻¹ I.alg) a, excess_self₃ I.B, excess_le_dist₂ (c.tr σ⁻¹ I.B) (c.tr σ'⁻¹ I.B),
      h ((dist_inv_inv σ σ').trans_lt d)]
  lintegral_le := by
    obtain ⟨y, n, e, d⟩ := (c.normal.and (I.tail_eq_s.and (c.eventually_dom I.alg))).exists
    have m : Measurable fun p : Z × ℝ => I.s p.1 p.2 :=
      (((c.measurable_drift I.alg I.alg).comp (measurable_fst.inv.prodMk measurable_snd)).const_sub (1 - rk I.B) :)
    have h := ENNReal.ofReal_le_ofReal (I.height_meet y 1 1)
    rw [← lintegral_tail, Z.exp_one, mul_one] at h
    rw [← n.lintegral_eq (m.sub_const I.t₁).ennreal_ofReal.lintegral_prod_right']
    refine le_trans (lintegral_mono fun v => ?_) h
    obtain z | p := (y.unit_nonneg v).eq_or_lt
    · simp [← z]
    conv_rhs => rw [← Real.smul_map_volume_mul_left p.ne', Measure.restrict_smul, lintegral_smul_measure,
      setLIntegral_map measurableSet_Ioi (by have mt := @Measurable.tail.{0}; fun_prop) (by fun_prop), preimage_const_mul_Ioi₀ _ p, zero_div, abs_of_pos p, smul_eq_mul]
    gcongr with a
    exacts [by simpa using (e v p 1 1 a).ge, I.corank_meet_le₂ d 1 1]

abbrev graphs : Graphs c :=
  letI : Data c := ⟨I.B, I.agreement⟩
  { fine := by
      filter_upwards [c.normal, c.eventually_dom I.alg, I.tail_eq_s, I.pure, c.eventually_graph] with y n d e p g
      exact ⟨n, d, e _, fun m z z' => not_lt.1 fun l => m ((p _ z z' l).imp fun _ h => ⟨trivial, h.1⟩), I.corank_meet_le₂ d,
        fun h => c.C.regularLaws.congr (Div.regular _ y) (g _ h).2, fun h => (g _ h).1.dom,
        fun h k => ((g _ h).1.apply_K k).trans (c.σ.vanLaws.congr (g _ h).2 k)⟩
    excessAt_eq_drift := c.eventually_drift
    expr_B := I.expr
    off_B := I.off
    rk_B := (sub_sub_cancel ..).symm
    ht_B := I.ht_le
    s_eq _ _ := rfl
    drift_le_mul := I.drift_le_mul }

end Isolated
end GaussianFoundations.Graphs
end
end

-- Graphs/Thickness.lean
section
namespace GaussianFoundations
variable {L : Lin} [World L] [Sheaves L] [Places L] [RegularDivisors L] {Z : Flow} (c : Curve L Z) [MovingDivisors c] [PurePlaces c] [Fibres c]

theorem Graphs.nonempty : Nonempty (Graphs c) := by
  obtain ⟨I⟩ : Nonempty (Isolated c) := inferInstance
  obtain ⟨_⟩ := I.normalised
  let _ : Graphs.Core c := ⟨I.movingDiv_graph⟩
  exact ⟨I.graphs⟩

end GaussianFoundations
end

-- Graphs/Heights/KernelHeight.lean
section
noncomputable section
namespace GaussianFoundations.Heights
open Finset Lin.Sub Sheaf Places Filter Topology MeasureTheory
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} {k : ℕ} {a a' t μ μ' w : ℝ}

structure IsKernel (c : Curve L Z) (B B' : ℕ → L.Sub Unit) (t : ℝ) (K : ∀ k, L.Sub (Fin k)) (μ : ℝ) : Prop where
  alg : ∀ k, c.Alg (K k)
  cuts : ∀ᶠ y : c.Point in c.generic, ∃ J, (∀ k, y (K k) = c.σ.van k J) ∧ ∫ v, J v = μ ∧ CutsOut (fun m => sheaf (B m) ⊔ sheaf (y (B' m))) t J

theorem apply_span (y : c.Point) {B : ℕ → L.Sub Unit} {P : Finset ℕ → L.Sub Unit} (h : ∀ i, y.Dom (B i)) (s : ∀ S, y.Dom (sec c.σ k w (sheaf (P S))))
    (m j) : y.Dom (span c.σ k w P (·.inf B) m j) ∧ y (span c.σ k w P (·.inf B) m j) = span c.σ k w P (·.inf fun i => y (B i)) m j := by
  unfold span
  exact ⟨by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))), by simp (disch := (intros; (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))))) [y.map_const (const_sec ..)]⟩

theorem tendsto_sec {I : ℕ → L.Sheaf Unit} {V : L.Sub (Fin k)} (h : Tendsto (fun n => c.σ.Γ k (I n)) atTop (𝓝 (V.left Unit))) :
    Tendsto (fun n => sec c.σ k w (I n)) atTop (𝓝 (V ⊓ c.σ.T k w)) := by
  rw [show V ⊓ c.σ.T k w = (V.left Unit ⊓ (c.σ.T k w).left Unit).reindex (.prodPUnit _) by apply GaussianFoundations.Lin.Sub.ext; intro; simp]
  exact ((continuous_comap _).tendsto _).comp (h.inf_nhds tendsto_const_nhds)

variable [RegularDivisors L] {B B' : ℕ → L.Sub Unit} {K K' : ∀ k, L.Sub (Fin k)}

theorem IsKernel.tendsto (H : IsKernel c B B' t K μ) {U} {g : ℕ → Equiv.Perm Site} (h : ∀ m, Alphabet c.σ U fun i => perm (g i) (B m))
    (h' : ∀ m, Alphabet c.σ U fun i => perm (g i) (B' m)) (alg : ∀ m, c.Alg (B' m)) (a0 : 0 < a) (a0' : 0 < a')
    (ha : ∀ m > 0, ht (B m) ≤ a / m) (ha' : ∀ m > 0, ht (B' m) ≤ a' / m) {m d j : ℕ → ℕ} {r : ℕ → ℝ} (hm : Tendsto m atTop atTop)
    (hd : Tendsto (fun n => (d n : ℝ) / m n) atTop (𝓝 0)) (hr : Tendsto r atTop (𝓝 0)) (P : ∀ n, Prunes (m n) (d n) (r n))
    (hj : Tendsto (fun n => (j n : ℝ) / m n) atTop (𝓝 (1 - t))) (l : 30 * a ≤ w) (hk : w ≤ k) :
    w - μ ≤ rk (K k ⊓ c.σ.T k w) ∧ Tendsto (fun n => univ.sup fun b => span c.σ k w (pruned (half b fun i => perm (g i) (B (m n))) (15 * a))
      (pruned (half b fun i => perm (g i) (B' (m n))) (15 * a')) (m n) (j n)) atTop (𝓝 (K k ⊓ c.σ.T k w)) := by
  let Q n b := pruned (half b fun i => perm (g i) (B (m n))) (15 * a)
  have G : ∀ᶠ y : c.Point in c.generic, (∀ n i, y.Dom (perm (g i) (B' (m n)))) ∧ (∀ n b S, y.Dom (sec c.σ k w (sheaf (Q n b S)))) ∧
      y.Dom (K k) ∧ y.Dom (c.σ.T k w) := by
    simp only [eventually_and, eventually_countable_forall]
    exact ⟨fun _ _ => c.eventually_dom (c.alg_perm.2 (alg _)), fun _ _ _ => c.eventually_dom (c.alg_of_const (const_sec ..)),
      c.eventually_dom (H.alg k), c.eventually_dom (c.alg_of_const (c.σ.const_T ..))⟩
  obtain ⟨y, ⟨dB, dS, dK, dT⟩, J, e, rfl, cut⟩ := (G.and H.cuts).exists
  have hY n : Alphabet c.σ U fun i => y (perm (g i) (B' (m n))) :=
    ⟨⟨(h 0).disjoint, fun i => y.on ((h' _).on i), fun _ => y.isBundle_point_apply _⟩, (h 0).off, fun _ => c.C.regular_const (y.const _)⟩
  let I n b := mixed (half b fun i => perm (g i) (B (m n))) (half b fun i => y (perm (g i) (B' (m n)))) (m n)
  have lim b {j : ℕ → ℕ} (hj : Tendsto (fun n => (j n : ℝ) / m n) atTop (𝓝 (1 - t))) : TendsTo (fun n => I n b (j n)) J := by
    have := cut m j (fun _ => half b g) hm hj
    simp only [Hom.map_sup, move_sheaf, ← y.map_perm] at this
    exact this fun n => ⟨half b U, fun i _ => (Lies _).sup (lies_sheaf ((h _).on _)) (lies_sheaf ((hY n).on _)),
      fun _ _ _ l => ((h 0).half b).disjoint l.ne⟩
  have lim' b := lim b (j := fun n => j n + d n + d n) (by simpa [add_div] using (hj.add hd).add hd)
  have dom n : c.σ.Dom (I n true (j n)) := ((h _).half _).dom_mixed ((hY n).half _)
  have dV := y.Dom.inf dK dT
  have eV : y (K k ⊓ c.σ.T k w) = c.σ.van k J ⊓ c.σ.T k w := by rw [y.emb.map_inf dK dT, e, y.map_const (c.σ.const_T ..)]
  generalize K k ⊓ c.σ.T k w = V at dV eV ⊢
  have rV : rk V = max (w - ∫ v, J v) 0 := by rw [← y.emb.rk_eq dV, eV, c.σ.vanLaws.rk_inf_T ⟨_, fun n => (dom n).1, lim true hj⟩ hk]
  refine ⟨rV ▸ le_max_left .., ?_⟩
  let 𝒦 n b := span c.σ k w (Q n b) (pruned (half b fun i => perm (g i) (B' (m n))) (15 * a')) (m n) (j n)
  let ℒ n b := span c.σ k w (Q n b) (·.inf (half b fun i => perm (g i) (B' (m n)))) (m n)
  have val n b j := apply_span y (B := half b fun i => perm (g i) (B' (m n))) (fun _ => dB n _) (dS n b) (m n) j
  have hts {B : ℕ → L.Sub Unit} {a : ℝ} (h : ∀ m, Alphabet c.σ U fun i => perm (g i) (B m)) (ha : ∀ m > 0, ht (B m) ≤ a / m) n i :
      ht (perm (g i) (B (m n))) ≤ a / m n := (ht_perm _ ((subbundle_perm_iff _).1 ((h _).bdl 0))).trans_le (ha _ (P n).pos)
  have upper b : Tendsto (fun n => exc (𝒦 n b) V) atTop (𝓝 0) := by
    have s : Tendsto (fun n => sec c.σ k w (I n b (j n))) atTop (𝓝 (y V)) := by
      have := c.σ.vanLaws.tendsto (I := fun n => I n b (j n)) (fun n => ((h _).half b).dom_mixed ((hY n).half b)) (lim b hj) k
      exact eV ▸ tendsto_sec this
    refine squeeze_zero (by simp) (fun n => ?_) (tendsto_iff_dist_tendsto_zero.1 s)
    refine (excess_mono₃ (((h' _).half b).span_pruned_le _) le_rfl).trans ?_
    rw [← y.emb.exc_apply_apply (val n b _).1 dV, (val n b _).2]
    exact (excess_mono₃ (((h _).half b).span_le_sec ((hY n).half b) fun _ => y.const _) le_rfl).trans (excess_le_dist₂ ..)
  let I' n b := I n b (j n + d n + d n)
  have lower n : w - height (I' n true) - 3 * (sheafCorank (I' n true) + sheafCorank (I' n false) + r n) * w - r n * (2 * k) ≤ rk (𝒦 n true ⊔ 𝒦 n false) := by
    have x b : exc (ℒ n b (j n + d n)) (𝒦 n b) ≤ r n * k := ((h _).half b).exc_span_pruned_le ((h' _).half b) (P n) a0' fun _ => hts h' ha' n _
    have z := (h (m n)).le_rk_span (j := j n + d n) (ε := sheafCorank (I' n true) + sheafCorank (I' n false)) (hY n) (fun _ => y.const _) (P n) a0 (hts h ha n)
      (Bool.forall_bool.2 ⟨le_add_of_nonneg_left (sheafCorank_nonneg _), le_add_of_nonneg_right (sheafCorank_nonneg _)⟩) l hk
    have z : w - height (I' n true) - _ ≤ rk (ℒ n true (j n + d n) ⊔ ℒ n false (j n + d n)) := z.trans_eq <| by
      rw [← y.emb.rk_eq (y.Dom.sup (val ..).1 (val ..).1), y.emb.map_sup (val ..).1 (val ..).1, (val ..).2, (val ..).2, Fintype.univ_bool,
        sup_insert, sup_singleton]; rfl
    linarith [x true, x false, (rk_le_rk_add_excess _ _).trans (add_le_add_right (excess_sup_sup (ℒ n true (j n + d n)) (ℒ n false (j n + d n)) (𝒦 n true) (𝒦 n false)) _)]
  have T := (((upper true).add (upper false)).const_mul 2).add (((((((lim' true).height.const_sub w).sub
    (((((lim' true).cork.add (lim' false).cork).add hr).const_mul 3).mul_const w)).sub (hr.mul_const (2 * k : ℝ))).max
      (tendsto_const_nhds (x := 0)))).const_sub (rk V))
  simp only [add_zero, mul_zero, zero_mul, sub_zero, ← rV, sub_self] at T
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (by simp) (fun n => ?_) T)
  rw [Fintype.univ_bool, sup_insert, sup_singleton, dist_eq_two_mul_excess, add_sub_assoc]
  gcongr 2 * ?_ + (_ - ?_)
  exacts [excess_sup_le₂ .., max_le (lower n) (rk_nonneg _)]

theorem IsKernel.comap_widen (H : IsKernel c B B' t K μ) {j : ℕ} (h : j ≤ k) : (K k).comap (.widen h) = K j := by
  obtain ⟨y, d, d', J, e, -⟩ := ((c.eventually_dom (H.alg k)).and ((c.eventually_dom (H.alg j)).and H.cuts)).exists
  rw [← y.emb.eq_iff (y.Dom.comap d) d', y.emb.map_comap _ d, e, e, c.σ.vanLaws.comap_widen]

theorem IsKernel.ht_le (H : IsKernel c B B' t K μ) (H' : IsKernel c B' B t K' μ') (t1 : t ≤ 1) (μ0 : 0 ≤ μ') (b : ∀ m, Bdl (B m)) (b' : ∀ m, Bdl (B' m))
    (alg : ∀ m, c.Alg (B m)) (alg' : ∀ m, c.Alg (B' m)) (a0 : 0 < a) (a0' : 0 < a') (ha : ∀ m > 0, ht (B m) ≤ a / m)
    (ha' : ∀ m > 0, ht (B' m) ≤ a' / m) (w0 : 0 ≤ w) (hk : w ≤ k) : Bdl (K k ⊓ c.σ.T k w) ∧ ht (K k ⊓ c.σ.T k w) ≤ μ' * w + 450 * a * a' := by
  obtain ⟨S, cS, o⟩ := exists_on_family (Sum.elim B B')
  obtain ⟨g, cp, off⟩ := exists_copies ℕ Set.countable_empty cS c.σ.countable (by simp)
  have A {B : L.Sub Unit} (o : On S B) (b : Bdl B) (h : c.Alg B) : Alphabet c.σ (g · '' S) fun i => perm (g i) B :=
    ⟨⟨cp.pairwise, fun _ => On.image o _, by simpa⟩, fun i => (off i).subset_compl_left, fun _ => c.reg_of_alg (by simpa)⟩
  have h m := A (B := B m) (o (.inl m)) (b m) (alg m)
  have h' m := A (B := B' m) (o (.inr m)) (b' m) (alg' m)
  obtain ⟨m, d, r, hm, hd, hr, P⟩ := exists_prunes
  obtain ⟨j, hj⟩ : ∃ j : ℕ → ℕ, Tendsto (fun n => (j n : ℝ) / m n) atTop (𝓝 (1 - t)) := ⟨_, (tendsto_level t1).comp hm⟩
  obtain ⟨k', hk'⟩ := exists_nat_ge (30 * a')
  have lim {k : ℕ} {w} (l : 30 * a ≤ w) (hk : w ≤ k) := (H.tendsto h h' alg' a0 a0' ha ha' hm hd hr P hj l hk).2
  have rK {k : ℕ} {w : ℝ} (w0 : 0 ≤ w) (hk : w ≤ k) : rk (K k ⊓ c.σ.T k w) ≤ w := (rk_mono inf_le_right).trans (c.σ.rk_T w0 hk).le
  obtain l | l := le_total (30 * a) w
  · obtain ⟨r', lim'⟩ := H'.tendsto h' h alg a0' a0 ha' ha hm hd hr P hj le_rfl hk'
    refine (bdl_and_height_le_of_tendsto (lim l hk) ((((continuous_rk.tendsto _).comp (lim l hk)).const_mul (30 * a')).sub
      (((continuous_rk.tendsto _).comp lim').const_mul (w - 15 * a))) (.of_forall fun n =>
        (h (m n)).ht_span (h' (m n)) (by positivity) (by linarith) hk (by positivity) (by linarith) hk' ..)).imp_right fun e => ?_
    linarith [mul_le_mul_of_nonneg_left r' (show 0 ≤ w - 15 * a by linarith), mul_le_mul_of_nonneg_left (rK w0 hk) a0'.le, mul_nonneg a0.le μ0]
  · obtain ⟨n, hn⟩ := exists_nat_ge (max (30 * a) k)
    rw [max_le_iff, Nat.cast_le] at hn
    obtain ⟨bK, e⟩ := bdl_and_height_le_of_tendsto (lim le_rfl hn.1) (((continuous_rk.tendsto _).comp (lim le_rfl hn.1)).const_mul (15 * a')) (.of_forall fun n =>
      ((h (m n)).ht_span (k' := k') (h' (m n)) (by positivity) (by linarith) hn.1 (by positivity) le_rfl (by linarith) ..).imp_right
        fun e => e.trans (sub_le_self _ (mul_nonneg (by linarith) (rk_nonneg _))))
    have E : K k ⊓ c.σ.T k w = (K n ⊓ c.σ.T n (30 * a)).comap (.widen hn.2) ⊓ c.σ.T k w := by
      rw [Lin.Sub.comap_inf, H.comap_widen, inf_assoc, inf_eq_right.2 (map_le_iff.1 ((c.σ.map_T hn.2 hk).trans_le (c.σ.T_mono n l)))]
    have N := c.C.neutral (c.σ.const_T k w)
    rw [E]
    exact ⟨Bdl.inf (Bdl.comap bK) N.1, (ht_inf_neutral (Bdl.comap bK) N).trans ((ht_comap_le _ bK).trans (by
      linarith [mul_le_mul_of_nonneg_left (rK (by positivity) hn.1) a0'.le, mul_nonneg μ0 w0]))⟩

end GaussianFoundations.Heights
end
end

-- Graphs/Heights/Main.lean
section
noncomputable section
namespace GaussianFoundations.Heights
open MeasureTheory
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [MovingDivisors c] [Graphs c]

theorem isKernel_graph {φ : Z → ℝ} {z z' : Z} {t : ℝ} (p : IsProfile φ)
    (h : ∀ y : c.Point, y.Fine → CutsOut (fun m => y.meet (low z m) (low z' m)) t (y.graph φ)) :
    IsKernel c (fun m => c.tr (low z m) c.B) (fun m => c.tr (low z' m) c.B) t (c.K · φ) (∫ σ, φ σ) := by
  refine ⟨fun k => Curve.Div.alg_K (c.graph φ) k, c.fine.mono fun y F => ⟨_, F.apply_K p, ?_, h y F⟩⟩
  rw [← F.preserving.map_eq, integral_map F.preserving.aemeasurable (F.preserving.map_eq ▸ p.integrable.1),
    integral_withDensity_eq_integral_toReal_smul y.measurable_unit.ennreal_ofReal (by simp)]
  simp [Curve.Point.graph, y.unit_nonneg]

instance [RegularDivisors L] : GraphHeights c where
  out {t h w k} z l l' p w0 hk := by
    have P := c.S.isProfile_bump l
    have E u := c.expr_tr u c.expr_B
    have H (z : Z) m (p : m > 0) : ht (c.tr (low z m) c.B) ≤ c.S.C₀ * Z.exp z / m := by rw [mul_div_assoc, ← exp_low z p]; exact c.ht_B _
    have C z := mul_pos c.S.C₀_pos (Z.exp_pos z)
    have P' := (P.pullback z).smul p.le
    refine ((isKernel_graph ((P.shift z).smul p.le) fun _ F => F.cutsOut_shift l p z).ht_le (isKernel_graph P' fun _ F => F.cutsOut_pullback l p z)
      (l'.le.trans c.S.γ_le_one) (integral_nonneg P'.nonneg) (fun _ => c.isBundle_of_expr (E _)) (fun _ => c.isBundle_of_expr (E _))
      (fun _ => c.alg_of_expr (E _)) (fun _ => c.alg_of_expr (E _)) (C _) (C _) (H _) (H _) w0 hk).imp_right fun e => e.trans_eq ?_
    simp only [Pi.smul_apply, Flow.pullback, smul_eq_mul, integral_const_mul, integral_mul_left_eq_self, Z.exp_mul, Z.exp_real, Real.exp_log p]
    ring

end GaussianFoundations.Heights
end
end

-- Theta/Continuity.lean
section
noncomputable section
namespace GaussianFoundations.Theta
open Finset Filter Topology
open Ideles hiding Class
open scoped Classical BigOperators
variable {K : Type} [Field K] [NumberField K] {L : Lin} [World L] {𝓜 : LargeMatrices K L} {X X' : Line 𝓜} {E : Finset K} {δ ε : ℝ}

theorem Line.rk_sections_le (X : Line 𝓜) {m α : ℕ} (h : α ∈ range m) (t) : rk (X.sections m (α * #X.pts - t)) ≤ m * #X.pts :=
  (rk_le_card _).trans (by rw [Nat.card_fin]; exact_mod_cast (Nat.sub_le ..).trans (Nat.mul_le_mul_right _ (mem_range.1 h).le))

theorem Line.count_nonneg (X : Line 𝓜) (g k) : 0 ≤ X.count g k :=
  expect_nonneg fun _ _ => expect_nonneg fun _ _ => div_nonneg (rk_nonneg _) (by positivity)

def Differ (X X' : Line 𝓜) (E : Finset K) : Prop := ∀ b ∉ E, (b ∈ X.pts ↔ b ∈ X'.pts) ∧ X.mark b = X'.mark b

namespace Differ
variable (h : Differ X X' E)
include h

theorem symm : Differ X' X E := fun b n => ⟨(h b n).1.symm, (h b n).2.symm⟩
theorem card_le : #X.pts ≤ #X'.pts + #E := (card_le_card fun b _ => by have := h b; grind).trans (card_union_le ..)
theorem card_unmarkedPoints_le : #X.unmarkedPoints ≤ #X'.unmarkedPoints + #E :=
  (card_le_card fun b _ => by have := h b; by_cases b ∈ E <;> simp_all).trans (card_union_le ..)

theorem sum_le (S : Finset K) : ∑ b ∈ S, dist (X.mark b) (X'.mark b) ≤ #E := by
  grw [sum_le_sum_of_subset_of_nonneg (subset_union_left (s₂ := E)) fun _ _ _ => dist_nonneg,
    ← sum_subset subset_union_right fun b _ n => by simp [(h b n).2]]
  simpa using sum_le_card_nsmul E _ (1 : ℝ) fun b _ => dist_le_one (X.mark b) (X'.mark b)

variable [Lines 𝓜]

theorem sum_excess_step_le_card {a} (u : X.mark a = ⊤) (u' : X'.mark a = ⊤) (m D) : ∑ j ∈ range D, exc (X.step m a j) (X'.step m a j) ≤ m * #E := by
  grw [← h.sum_le (X.pts ∪ X'.pts), ← Lines.sum_dist_step X X' m D u u']
  exact sum_le_sum fun _ _ => excess_le_dist₂ ..

theorem sum_excess_value_le {a} (r : a ∈ X.unmarkedPoints) (u : X'.mark a = ⊤) (p : 0 ≤ δ) (e : #E ≤ δ * #X.pts) (e' : #E ≤ δ * #X'.pts) (m) :
    ∑ i ∈ range m, exc (X.value m a i) (X'.value m a i) ≤ 2 * δ * m + 2 := by
  have n : (0 : ℝ) < #X.pts := mod_cast card_pos.2 ⟨a, X.unmarkedPoints_subset r⟩
  have h1 : ∑ i ∈ range m, exc (X.value m a i) (X'.step m a (i * #X.pts)) ≤ δ * m + 1 := le_of_mul_le_mul_left (by
    unfold Line.value
    grw [mul_sum_exc_le_sum_add_rank (Lines.step_mono X m a) (Lines.step_mono X' m a), h.sum_excess_step_le_card (X.mem_unmarkedPoints.1 r).2 u, e, rk_le_one]
    linarith) n
  have h2 := sum_exc_le_of_le_shift (X := fun i => X'.step m a (i * #X.pts)) (Y := X'.value m a) (m := m) (c := ⌈δ * m⌉₊)
    (fun i j l => Lines.step_mono X' m a (by gcongr)) fun i l => Lines.step_mono X' m a <| by
      grw [h.card_le, mul_add, add_mul, add_le_add_iff_left, l.le]
      rify; grw [e', ← Nat.le_ceil]; linarith
  have := sum_le_sum (s := range m) fun i _ => excess_triangle₄ (X.value m a i) (X'.step m a (i * #X.pts)) (X'.value m a i)
  rw [sum_add_distrib] at this
  linarith [Nat.ceil_lt_add_one (a := δ * m) (by positivity)]

theorem rk_sections_le (m) {D D' t : ℕ} (l : D ≤ D' + t) : rk (X.sections m D) ≤ rk (X'.sections m D') + t + m * #E := by
  obtain ⟨a, n⟩ := (X.pts ∪ X'.pts).exists_notMem
  rw [notMem_union] at n
  have u := X.mark_eq_top n.1
  have u' := X'.mark_eq_top n.2
  grw [← Lines.sum_rk_step X m D u, ← Lines.sum_rk_step X' m D' u', ← h.sum_excess_step_le_card u u' m D,
    sum_le_sum fun j _ => rk_le_rk_add_excess (X.step m a j) (X'.step m a j), sum_add_distrib, add_le_add_iff_right,
    sum_le_sum_of_subset_of_nonneg (range_mono l) fun _ _ _ => rk_nonneg _, sum_range_add]
  simpa using sum_le_card_nsmul (range t) _ (1 : ℝ) fun j _ => rk_le_one (X'.step m a (D' + j))

theorem count_le (n : X.pts.Nonempty) (n' : X'.pts.Nonempty) (p : 0 ≤ δ) (e : #E ≤ δ * #X.pts) (g k) :
    X.count g k ≤ X'.count g k + 4 * δ := by
  obtain z | z := (g * k).eq_zero_or_pos
  · simpa [Line.count, z]
  simp only [Line.count, ← sub_le_iff_le_add', ← expect_sub_distrib, ← Nat.cast_mul g k]
  refine expect_le (nonempty_range_iff.2 z.ne') fun α a => expect_le nonempty_range_add_one fun l b => ?_
  have b : l * k ≤ g * k := Nat.mul_le_mul_right _ (mem_range_succ_iff.1 b)
  generalize g * k = m at *
  have := h.rk_sections_le m (D := α * #X.pts - l * k * #X.unmarkedPoints) (D' := α * #X'.pts - l * k * #X'.unmarkedPoints) (t := 2 * (m * #E)) (by
    have : α * #X.pts ≤ α * #X'.pts + m * #E := by grw [h.card_le, mul_add, ← (mem_range.1 a).le]
    have : l * k * #X'.unmarkedPoints ≤ l * k * #X.unmarkedPoints + m * #E := by grw [h.symm.card_unmarkedPoints_le, mul_add, ← b]
    omega)
  have n := n.card_pos
  have n' := n'.card_pos
  have c : (#X'.pts : ℝ) ≤ #X.pts + #E := mod_cast h.symm.card_le
  obtain ⟨r, r0, r1, q⟩ : ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ rk (X'.sections m (α * #X'.pts - l * k * #X'.unmarkedPoints)) = r * (m * #X'.pts) :=
    ⟨_, div_nonneg (rk_nonneg _) (by positivity), div_le_one_of_le₀ (X'.rk_sections_le a _) (by positivity), (div_mul_cancel₀ _ (by positivity)).symm⟩
  grw [this, q, mul_div_cancel_right₀ _ (by positivity), sub_le_iff_le_add, div_le_iff₀ (by positivity), c]
  push_cast; grw [e]
  nlinarith [mul_nonneg (sub_nonneg.2 r1) (by positivity : (0 : ℝ) ≤ m * δ * #X.pts)]

end Differ

def Similar (X X' : Line 𝓜) (a c : K) : Prop := c ≠ 0 ∧ ∀ b, (b ∈ X'.pts ↔ a + c * b ∈ X.pts) ∧ X'.mark b = X.mark (a + c * b)

namespace Similar
variable {a c : K} (h : Similar X X' a c)
include h

theorem card_eq : #X'.pts = #X.pts := card_equiv ((Equiv.mulLeft₀ c h.1).trans (.addLeft a)) fun b => (h.2 b).1
theorem card_unmarkedPoints_eq : #X'.unmarkedPoints = #X.unmarkedPoints := card_equiv ((Equiv.mulLeft₀ c h.1).trans (.addLeft a)) fun b => by simp [h.2 b]
theorem share_eq : X'.share = X.share := by simp only [Line.share, h.card_eq, h.card_unmarkedPoints_eq]
theorem count_eq [Lines 𝓜] (g k) : X'.count g k = X.count g k := by
  unfold Line.count
  simp only [fun m D => Lines.rk_sections_affine X X' m D h.1 fun b => (h.2 b).2]
  rw! [h.card_eq, h.card_unmarkedPoints_eq]; rfl

omit h in
theorem value_eq [Lines 𝓜] (h : Similar X X' a 1) (m) : X'.value m 0 = X.value m a := by
  unfold Line.value; rw [h.card_eq, Lines.step_translate X X' (a := a) m fun b => by rw [(h.2 b).2, one_mul]]

end Similar

namespace Test
variable (T : Test 𝓜) {x : Idele K} {z : Adele K}

theorem mem_unmarkedPoints_line {a} : a ∈ (T.line x z).unmarkedPoints ↔ a ∈ Ideles.box x z ∧ 2⁻¹ < ‖arch (site x z a)‖ := by
  rw [Line.mem_unmarkedPoints]; exact and_congr_right fun (h : a ∈ Ideles.box x z) => by simp [h, T.eq_top]

theorem zero_mem (m : z ∈ cube K 1) (r : 2⁻¹ < ‖arch z‖) (x) : 0 ∈ (T.line x z).unmarkedPoints := T.mem_unmarkedPoints_line.2 (by simp [m, r])

theorem similar_diag (x z) (b : Kˣ) : Similar (T.line x z) (T.line (x * Ideles.diag b) z) 0 b :=
  ⟨b.ne_zero, fun a => by simp only [line_pts, line_mark, zero_add, mem_box_diag, site_mul_diag, and_self]⟩

variable [Reductions L]

def val (m : ℕ) (x : Idele K) (z : Adele K) : L.Sub Unit := if 2⁻¹ < ‖arch z‖ then stack m ((T.line x z).value m 0) else ⊥

variable [Lines 𝓜]

theorem dist_val_diag (h : z ∈ cube K 1) (m x) (b : Kˣ) : dist (T.val m (x * Ideles.diag b) z) (T.val m x z) ≤ 2 / m := by
  unfold val; split_ifs with r
  · have (x) (b : Kˣ) := sum_exc_le_of_le_shift (X := (T.line (x * Ideles.diag b) z).value m 0) (Y := (T.line x z).value m 0) (m := m) (c := 1)
      (fun i j l => Lines.step_mono _ m _ (by gcongr)) fun i _ => by
        have s := T.similar_diag x z b
        rw [Line.value, Line.value, s.card_eq, add_one_mul]
        exact Lines.step_dilate _ _ m _ s.1 (fun a => by rw [(s.2 a).2, zero_add]) (T.zero_mem h r x)
    simpa using dist_stack_le (this x b) (by simpa using this (x * Ideles.diag b) b⁻¹)
  · rw [dist_self]; positivity

theorem dist_val_le {x'} (D : Differ (T.line x' z) (T.line x z) E) (h : z ∈ cube K 1) (p : 0 ≤ δ) (e : #E ≤ δ * #(Ideles.box x z))
    (e' : #E ≤ δ * #(Ideles.box x' z)) (m) : dist (T.val m x' z) (T.val m x z) ≤ 4 * δ + 4 / m := by
  unfold val; split_ifs with r
  · have a := T.zero_mem h r
    have b x := ((Line.mem_unmarkedPoints _).1 (a x)).2
    rw [← T.line_pts] at e e'
    grw [dist_stack_le (D.sum_excess_value_le (a _) (b _) p e' e m) (D.symm.sum_excess_value_le (a _) (b _) p e e' m)]
    linear_combination 4 * mul_le_of_le_one_right p (div_self_le_one (m : ℝ))
  · rw [dist_self]; positivity

theorem differ (x x' z) : Differ (T.line x' z) (T.line x z) (exceptions T.y x z x' z) := fun a h => by
  rw [mem_exceptions, not_and, not_not] at h
  simp only [line_pts, line_mark]
  by_cases k : a ∈ Ideles.box x z ∨ a ∈ Ideles.box x' z
  exacts [by simp [h k], by simp [not_or.1 k]]

theorem exists_near (p : 0 < ε) : ∃ V ∈ 𝓝 (1 : Ideles.Class K), ↑(U K T.N) ⊆ V ∧ ∀ᶠ x in fine K, ∀ x' : Idele K, ↑(x' / x) ∈ V → ∀ z ∈ cube K 1,
    (∀ m : ℕ, dist (T.val m x' z) (T.val m x z) ≤ ε + 6 / m) ∧ ∀ g k, (T.line x' z).count g k ≤ (T.line x z).count g k + ε := by
  obtain ⟨C, c, H⟩ := T.isTest.card_exceptions
  obtain ⟨δ, ⟨d1, d2, d3⟩, d⟩ : ∃ δ : ℝ, (δ < 1 ∧ C * δ < 2⁻¹ ∧ C * δ < ε / 8) ∧ 0 < δ := by
    have t := (continuous_const_mul C).tendsto' 0 0 (mul_zero C)
    exact ((((eventually_lt_nhds one_pos).and ((t.eventually_lt_const (by positivity)).and
      (t.eventually_lt_const (by positivity)))).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi 0))).exists
  have n : ∀ᶠ u : Idele K in 𝓝 1, u.1 - 1 ∈ small K T.N δ :=
    (Units.continuous_val.sub continuous_const).tendsto' 1 0 (sub_self _) (small_mem_nhds T.isTest.ne_zero d)
  have l {u} (h : u ∈ level K T.N) := small_mono dvd_rfl d.le (sub_one_of_level h)
  refine ⟨_, QuotientGroup.isOpenMap_coe.image_mem_nhds (n.and (continuous_inv.tendsto' 1 1 inv_one n)),
    fun _ ⟨u, h, e⟩ => ⟨u, ⟨l h, l (inv_mem h)⟩, e⟩, (H δ d d1.le).mono fun x H x' ⟨u, k, e⟩ z m => ?_⟩
  obtain ⟨b, e⟩ := QuotientGroup.eq.1 e
  obtain rfl : x' = u * x * Ideles.diag b := by rw [e, mul_right_comm]; simp
  specialize H z m z m u (by simpa using l (one_mem _)) k.1 k.2
  have D := T.differ x (u * x) z
  generalize exceptions T.y x z (u * x) z = E at *
  have c : (#(Ideles.box x z) : ℝ) ≤ #(Ideles.box (u * x) z) + #E := by rw [← T.line_pts, ← T.line_pts]; exact_mod_cast D.symm.card_le
  have n0 := (#(Ideles.box x z)).cast_nonneg (α := ℝ)
  have c : (#(Ideles.box x z) : ℝ) ≤ 2 * #(Ideles.box (u * x) z) := by nlinarith
  have e : #E ≤ ε / 4 * #(Ideles.box x z) := by nlinarith
  have e' : #E ≤ ε / 4 * #(Ideles.box (u * x) z) := by nlinarith
  have q : 0 ≤ ε / 4 := by positivity
  refine ⟨fun n => ?_, fun g k => ?_⟩
  · have := T.dist_val_le D m q e e' n
    linear_combination dist_triangle (T.val n (u * x * Ideles.diag b) z) (T.val n (u * x) z) (T.val n x z) + T.dist_val_diag m n (u * x) b + this
  · rw [(T.similar_diag ..).count_eq]
    linarith [D.count_le ⟨0, by simpa⟩ ⟨0, by simpa⟩ q (by rwa [line_pts]) g k]

end Test
end GaussianFoundations.Theta
end
end

-- Integers/FinitenessCriterion/SiteShift.lean
section
noncomputable section
namespace GaussianFoundations.Integers.Criterion
open Galois Lin.Sub Equiv
variable {L N : Lin} [Sited L] [Sited N] {ι : Type} [Finite ι] {S T : Set Site} (e : Site ↪ Site) {X : L.Sub ι}

theorem exists_missing (h : T.Countable) : ∃ e : Site ↪ Site, Disjoint T (.range e) := by
  obtain ⟨f⟩ := Cardinal.eq.1 (Cardinal.mk_compl_of_infinite T (h.le_aleph0.trans_lt Cardinal.aleph0_lt_mk)).symm
  exact ⟨f.toEmbedding.trans (.subtype _), Set.disjoint_right.2 fun _ ⟨a, h⟩ => h ▸ (f a).2⟩

variable (L) in
theorem exists_shift : ∃ s : Emb L L, ∀ {ι : Type} [Finite ι] {S} {X : L.Sub ι} {g : Perm Site}, On S X → (∀ a ∈ S, g a = e a) → s X = perm g X := by
  have (ι : Type) [Finite ι] (X : L.Sub ι) : ∃ Y, ∀ {S} {g : Perm Site}, On S X → (∀ a ∈ S, g a = e a) → Y = perm g X := by
    obtain ⟨T, c, o⟩ := exists_on X
    obtain ⟨g, h⟩ := Site.exists_extend c e.injective.injOn
    exact ⟨perm g X, fun o' h' => On.congr (On.inter o o') fun a m => (h a m.1).trans (h' a m.2).symm⟩
  choose f h using this
  have k {ι : Type} [Finite ι] (X Y : L.Sub ι) : ∃ (P : Class L) (φ : Emb L L), P X ∧ P Y ∧ ∀ {κ : Type} [Finite κ] {Z : L.Sub κ}, P Z → f κ Z = φ Z := by
    obtain ⟨S, c, x, y⟩ := Site.exists_large ((eventually_on X).and (eventually_on Y))
    obtain ⟨g, a⟩ := Site.exists_extend c e.injective.injOn
    exact ⟨On S, perm g, x, y, fun o => h _ _ o a⟩
  refine ⟨⟨.mk' (f _) (fun X Y => ?_) (fun m X => ?_) fun m X => ?_, fun X => ?_⟩, h _ _⟩
  · obtain ⟨P, φ, x, y, k⟩ := k X Y; rw [k (P.inf x y), k x, k y, φ.map_inf]
  · obtain ⟨P, φ, x, -, k⟩ := k X X; rw [k (P.map x), k x, φ.map_map]
  · obtain ⟨P, φ, x, -, k⟩ := k X X; rw [k (P.comap x), k x, φ.map_comap]
  · obtain ⟨P, φ, x, -, k⟩ := k X X; exact (congrArg rk (k x)).trans (φ.rk_eq X)

def shift : Emb L L := (exists_shift L e).choose

theorem shift_eq {e : Site ↪ Site} {g : Perm Site} (o : On S X) (h : ∀ a ∈ S, g a = e a) : shift e X = perm g X :=
  (exists_shift L e).choose_spec o h

theorem on_shift (o : On S X) : On (e '' S) (shift e X) := by
  obtain ⟨T, l, c, o⟩ := On.exists_countable o
  obtain ⟨g, h⟩ := Site.exists_extend c e.injective.injOn
  exact shift_eq o h ▸ On.mono (On.image o g) (Set.image_congr h ▸ Set.image_mono l)

theorem map_shift (σ : SitedFieldEmbedding L N) : σ (shift e X) = shift e (σ X) := by
  obtain ⟨T, c, o⟩ := exists_on X
  obtain ⟨g, h⟩ := Site.exists_extend c e.injective.injOn
  rw [shift_eq o h, shift_eq (σ.on o) h, σ.map_perm]

theorem shift_perm (g : Perm Site) : shift e (perm g X) = perm (g.viaEmbedding e) (shift e X) := by
  obtain ⟨T, c, o⟩ := exists_on X
  obtain ⟨k, h⟩ := Site.exists_extend (c.union (c.image g)) e.injective.injOn
  rw [shift_eq (On.inl o) h, shift_eq (On.inr (On.image o g)) h, ← perm_mul, ← perm_mul]
  exact On.congr o fun a m => by simp [h a (.inl m), h _ (.inr ⟨a, m, rfl⟩), Perm.viaEmbedding_apply]

theorem perm_via {e : Site ↪ Site} (d : Disjoint T (.range e)) (o : On T X) (g : Perm Site) : perm (g.viaEmbedding e) X = X :=
  On.fixed o fun _ m => g.viaEmbedding_apply_of_notMem e _ (d.notMem_of_mem_left m)

variable (L) in
theorem exists_absorb : ∃ (N : Lin) (_ : Sited N) (j : Emb L N), ∀ {ι : Type} [Finite ι] (g) (X : L.Sub ι), perm g (j X) = j (perm (g.viaEmbedding e) X) :=
  ⟨L, ⟨fun g => perm (Perm.viaEmbeddingHom e g), by simp, by simp [perm_mul], fun X => by
    obtain ⟨S, c, o⟩ := exists_on X
    refine ⟨e ⁻¹' S, c.preimage e.injective, fun g f => On.fixed o fun s m => ?_⟩
    obtain ⟨a, rfl⟩ | n := em (s ∈ Set.range e)
    exacts [(g.viaEmbedding_apply e a).trans (congrArg e (f a m)), g.viaEmbedding_apply_of_notMem e s n]⟩, .id L, fun _ _ => rfl⟩

end GaussianFoundations.Integers.Criterion
end
end

