import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D007
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Momentum
open MeasureTheory ProbabilityTheory Set Real Filter
open scoped ENNReal RealInnerProductSpace Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {x : E} {a t : ℝ}
omit [FiniteDimensional ℝ E] in
lemma measurableSet_halfspace (x : E) (a : ℝ) :
  MeasurableSet {z | a < ⟪x,z⟫} :=
 measurableSet_lt measurable_const (by fun_prop)
private lemma radius_halfspace (hx : x ≠ 0) (ha : 0 < a) (ht : 0 < t) (n) :
   blend E (intervalLaw.map (radius t n)) {z | a < ⟪x,z⟫} =
    ENNReal.ofReal (1/2 * exp (-(a/(t*‖x‖))) ^ (n+1)) := by
 have hsub : {z | a < ⟪x,z⟫} ⊆ {0}ᶜ := by
   rintro z (hz : a < ⟪x,z⟫) (h : z = 0)
   rw [h, inner_zero_right] at hz
   exact ha.not_gt hz
 rw [blend_map E _ (measurable_radius t n), Measure.restrict_apply (measurableSet_halfspace ..),
   inter_eq_self_of_subset_left hsub,
   Measure.map_apply (by unfold radius rayleigh; fun_prop) (measurableSet_halfspace ..)]
 have he : radius t n = fun u => t / (n+1:ℝ) * rayleigh u := by
   ext u; rw [radius]; ring
 rw [he]
 convert! congrArg (fun μ : Measure ℝ => μ (Ioi a)) (rayleigh_laplace x (t / (n+1:ℝ))) using 1
 · rw [Measure.map_apply (by unfold rayleigh; fun_prop) measurableSet_Ioi]; rfl
 · rw [laplace_tail ha (by positivity), ← exp_nat_mul]
   congr 3
   push_cast; field_simp
lemma blend_sum (μ : ℕ → Measure ℝ) [∀ n, SFinite (μ n)] :
  blend E (Measure.sum μ) = Measure.sum fun n => blend E (μ n) := by
 unfold blend
 rw [Measure.prod_sum_right, Measure.map_sum (by fun_prop),
  Measure.restrict_sum _ (measurableSet_singleton _).compl]
lemma ν_halfspace (x : E) (ha : 0 < a) (ht : 0 < t) :
   ν E t {z | a < ⟪x,z⟫} =
    ENNReal.ofReal (exp (-(a/(t*‖x‖))) / (t * (1 - exp (-(a/(t*‖x‖)))))) := by
 by_cases hx : x = 0
 · simp [hx,ha.not_gt]
 rw [ν, radialLaw_eq, blend_smul, blend_sum, Measure.smul_apply,
   Measure.sum_apply _ (measurableSet_halfspace ..), smul_eq_mul]
 simp_rw [radius_halfspace hx ha ht, pow_succ]
 set q := exp (-(a/(t*‖x‖)))
 have qp : 0 < q := exp_pos _
 have q1 : q < 1 := exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity))
 have h := ((hasSum_geometric_of_lt_one qp.le q1).mul_right q).mul_left (1/2)
 rw [← ENNReal.ofReal_tsum_of_nonneg (by intros; positivity) h.summable, h.tsum_eq,
   ← ENNReal.ofReal_mul (by positivity)]
 congr 1
 simp only [div_eq_mul_inv, mul_inv_rev]; ring
private lemma exp_bounds {b : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
   let q := exp (-(a/(t*b)))
   0 ≤ q / (t * (1-q)) ∧ q / (t * (1-q)) ≤ b / a ∧ b / a ≤ q / (t * (1-q)) + t⁻¹ := by
 intro q
 have qp : 0 < q := exp_pos _
 have h1 : 0 < 1 - q :=
   sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity)))
 refine ⟨by positivity, ?_, ?_⟩
 · have h : a/(t*b) + 1 ≤ q⁻¹ := by
    unfold q
    rw [exp_neg, inv_inv]
    exact add_one_le_exp _
   field_simp at h ⊢
   linarith
 · have h : -(a/(t*b)) + 1 ≤ q := add_one_le_exp _
   field_simp at h ⊢
   linarith
lemma Λ_halfspace (x : E) (ha : 0 < a) :
   Λ E {z | a < ⟪x,z⟫} = ENNReal.ofReal (‖x‖ / a) := by
 by_cases hx : x = 0
 · simp [hx,ha.not_gt]
 apply le_antisymm <;>
   refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_ <;>
   let t := (ε:ℝ)⁻¹ <;>
   have ht : 0 < t := by unfold t; positivity
 all_goals
   obtain ⟨hp,hl,hr⟩ := exp_bounds ha (norm_pos_iff.mpr hx) ht
   have eq : (ε:ℝ≥0∞) = ENNReal.ofReal t⁻¹ := by simp [t]
   rw [eq]
 · rw [Λ_eq E ht, Measure.add_apply, ν_halfspace x ha ht]
   exact add_le_add (ENNReal.ofReal_le_ofReal hl)
    ((measure_mono (subset_univ _)).trans (defect_univ_le ..))
 · apply le_trans (ENNReal.ofReal_le_ofReal hr)
   rw [ENNReal.ofReal_add hp (by positivity), ← ν_halfspace x ha ht]
   exact add_le_add (ν_le_Λ E t _) le_rfl
private lemma log_formula {b : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
  let q := fun u => exp (-((u+a)/(t*b)))
  (∫⁻ u in Ioi 0, ENNReal.ofReal (q u / (t * (1-q u)))) =
   ENNReal.ofReal (0 - b * log (1 - q 0)) := by
 intro q
 let g := fun u => b * log (1 - q u)
 let g' := fun u => q u / (t * (1 - q u))
 have hd (u) (hu : u ∈ Ici 0) : HasDerivAt g (g' u) u := by
  have h : 0 < 1 - q u := sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos
   (div_pos (add_pos_of_nonneg_of_pos hu ha) (mul_pos ht hb))))
  convert! ((((((hasDerivAt_id' u).add_const a).div_const (t*b)).neg.exp.const_sub 1).log
   h.ne').const_mul b) using 1
  change g' u = b * (- (q u * -(1/(t*b))) / (1 - q u))
  unfold g'
  field_simp
 have hp (u) (hu : u ∈ Ioi 0) : 0 ≤ g' u := (exp_bounds (add_pos hu ha) hb ht).1
 have hg : Tendsto g atTop (𝓝 0) := by
  have hq : Tendsto q atTop (𝓝 0) := tendsto_exp_neg_atTop_nhds_zero.comp
   ((tendsto_atTop_add_const_right _ a tendsto_id).atTop_div_const (mul_pos ht hb))
  simpa [g] using (((tendsto_const_nhds (x := 1)).sub hq).log (by norm_num)).const_mul b
 change (∫⁻ u in Ioi 0, ENNReal.ofReal (g' u)) = ENNReal.ofReal (0 - g 0)
 rw [← integral_Ioi_of_hasDerivAt_of_nonneg' hd hp hg, ofReal_integral_eq_lintegral_ofReal
  (integrableOn_Ioi_deriv_of_nonneg' hd hp hg)]
 filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu using hp u hu
lemma lintegral_hinge_ν (x : E) (ha : 0 < a) (ht : 0 < t) :
   (∫⁻ z, ENNReal.ofReal (max 0 (⟪x,z⟫ - a)) ∂ν E t) =
    ENNReal.ofReal (‖x‖ * -log (1 - exp (-(a / (t*‖x‖))))) := by
 by_cases hx : x = 0
 · simp [hx,ha.le]
 rw [lintegral_eq_lintegral_meas_lt _ (f := fun z => max 0 (⟪x,z⟫ - a))
   (Eventually.of_forall fun _ => le_max_left _ _) (by fun_prop)]
 have h := log_formula ha (norm_pos_iff.mpr hx) ht
 dsimp only at h
 rw [zero_add, zero_sub] at h
 rw [mul_neg, ← h]
 apply lintegral_congr_ae
 filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
 rw [← ν_halfspace x (add_pos hu ha) ht]
 congr 1
 ext z
 simp [(mem_Ioi.mp hu).not_gt, lt_sub_iff_add_lt]
lemma integrable_hinge_ν (x : E) (ha : 0 < a) (ht : 0 < t) :
   Integrable (fun z => max 0 (⟪x,z⟫ - a)) (ν E t) := by
 refine ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal ?_).mpr ?_⟩
 · exact Eventually.of_forall fun _ => le_max_left _ _
 · rw [lintegral_hinge_ν x ha ht]; exact ENNReal.ofReal_lt_top
lemma integral_hinge_ν (x : E) (ha : 0 < a) (ht : 0 < t) :
   (∫ z, max 0 (⟪x,z⟫ - a) ∂ν E t) =
     ‖x‖ * -log (1 - exp (-(a / (t*‖x‖)))) := by
 rw [integral_eq_lintegral_of_nonneg_ae _ (by fun_prop), lintegral_hinge_ν x ha ht,
   ENNReal.toReal_ofReal]
 · refine mul_nonneg (norm_nonneg _) (neg_nonneg.mpr (log_nonpos ?_ ?_))
   · exact sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
   · exact sub_le_self _ (exp_pos _).le
 · exact Eventually.of_forall fun _ => le_max_left _ _
end OAI.NumberTheory.RankCircuits.Momentum
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
open Spectrum
structure Stage (K : Type) [Field K] where
 S : Scene
 T : Tripods S
 A : Type 1
 [ring : CommRing A]
 [alg : Algebra K A]
 p : Action S K A
 I : Type
 Tot : (I → A) → A → Prop
 zero : Tot (fun _ => 0) 0
 add {f x g y} : Tot f x → Tot g y → Tot (fun i => f i + g i) (x+y)
 unique {f x y} : Tot f x → Tot f y → x = y
 right {f x} : Tot f x → ∀ y, Tot (fun i => f i*y) (x*y)
 cell {f x} : Tot f x → ∀ F U, Tot (fun i => p.e F U (f i)) (p.e F U x)
 slice : I → A →ₗ[K] A
 slices x : Tot (fun i => slice i x) x
 slice_tot {f x} : Tot f x → ∀ j, Tot (fun i => slice j (f i)) (slice j x)
 slice_comm i F U : IsCell U → Function.Commute (slice i) (p.e F U)
 slice_id i x : slice i (slice i x) = slice i x
 decides i (c : ℝ) (hc : c ≠ 0) :
  (∀ x, Below (hdir S) p c (slice i x)) ∨
  (∀ x, Below (-hdir S) p (-c) (slice i x))
 high : Line → ℝ → A →ₗ[K] A
 high_tot {f x} : Tot f x → ∀ l t, Tot (fun i => high l t (f i)) (high l t x)
 high_slice l t i : Function.Commute (high l t) (slice i)
 high_cut l t {n : Normal S} :
  (l.tilt T t).Compatible n → ∀ {c}, c ≠ 0 → Function.Commute (high l t) (n.cut p c)
 high_high {l m : Line} : l.Compatible m →
  ∀ t u, Function.Commute (high l t) (high m u)
 high_split l t x : high l t x + high (-l) (-t) x = x
 high_bound l t x : Ceiling (l.tilt T t) p 0 (high l t x)
instance cabLaunchInst0670x1 : (fun {t : Sort _} (_ : t) => t) (@Stage.ring) := @Stage.ring
instance cabLaunchInst0670x2 : (fun {t : Sort _} (_ : t) => t) (@Stage.alg) := @Stage.alg
namespace Stage
variable {K : Type} [Field K] {R : Stage K} {x y : R.A} {f g : R.I → R.A}
def Regular (R : Stage K) (j : R.A → R.A) : Prop :=
 ∀ ⦃f x⦄, R.Tot f x → R.Tot (fun i => j (f i)) (j x)
lemma Tot.map (h : R.Tot f x) {j} (hj : R.Regular j) : R.Tot (fun i => j (f i)) (j x) :=
 hj h
namespace Tot
lemma eq_of (h : R.Tot f x) (h' : R.Tot g y) (e : ∀ i, f i = g i) : x = y :=
 R.unique h ((funext e).symm ▸ h')
lemma eq_zero (h : R.Tot f x) (e : ∀ i, f i = 0) : x = 0 :=
 h.eq_of R.zero e
lemma add (h : R.Tot f x) (h' : R.Tot g y) : R.Tot (fun i => f i + g i) (x+y) :=
 R.add h h'
lemma right (h : R.Tot f x) (y) : R.Tot (fun i => f i*y) (x*y) := R.right h y
lemma left (h : R.Tot f x) (y) : R.Tot (fun i => y*f i) (y*x) := by
 simpa only [mul_comm _ y] using R.right h y
lemma neg (h : R.Tot f x) : R.Tot (fun i => -f i) (-x) := by
 simpa only [mul_neg_one] using R.right h (-1)
lemma sub (h : R.Tot f x) (h' : R.Tot g y) : R.Tot (fun i => f i - g i) (x-y) := by
 simpa only [sub_eq_add_neg] using h.add h'.neg
lemma smul (h : R.Tot f x) (c : K) : R.Tot (fun i => c • f i) (c • x) := by
 simpa only [Algebra.smul_def] using h.left (algebraMap K R.A c)
lemma slice (h : R.Tot f x) (j) :
  R.Tot (fun i => R.slice j (f i)) (R.slice j x) :=
 R.slice_tot h j
lemma high (h : R.Tot f x) (l t) :
  R.Tot (fun i => R.high l t (f i)) (R.high l t x) :=
 R.high_tot h l t
lemma cell (h : R.Tot f x) (F U) :
  R.Tot (fun i => R.p.e F U (f i)) (R.p.e F U x) :=
 R.cell h F U
lemma cut (h : R.Tot f x) (n : Normal R.S) (c : ℝ) :
  R.Tot (fun i => n.cut R.p c (f i)) (n.cut R.p c x) :=
 h.cell _ _
lemma sum {J : Type*} {f : J → R.I → R.A} {x : J → R.A} {s : Finset J}
  (h : ∀ j ∈ s, R.Tot (f j) (x j)) :
  R.Tot (fun i => ∑ j ∈ s, f j i) (∑ j ∈ s, x j) := by
 classical
 induction s using Finset.induction with
 | empty => simpa only [Finset.sum_empty] using R.zero
 | @insert a s ha ih =>
  simp only [Finset.sum_insert ha]
  exact R.add (h a (Finset.mem_insert_self ..))
   (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))
end Tot
structure Port (R : Stage K) where
 ok : R.A → Prop
 zero : ok 0
 addition {x y : _} : ok x → ok y → ok (x+y)
 negative {x : _} : ok x → ok (-x)
 total {f : _} {x : _} : R.Tot f x → (∀ i, ok (f i)) → ok x
 slicing {x : _} : ok x → ∀ i, ok (R.slice i x)
 cutting {x : _} {n : _} : ok x → Normal.Horizontal n → ∀ ⦃c⦄, c ≠ 0 → ok (n.cut R.p c x)
instance : CoeFun R.Port (fun _ => R.A → Prop) := ⟨Port.ok⟩
variable {P Q V : R.Port}
namespace Port
def Safe (P : R.Port) (l : Line) :=
 ∀ ⦃x⦄, P x → ∀ t, P (R.high l t x)
def All (P : R.Port) := ∀ l, P.Safe l
def Scalar (P : R.Port) := ∀ ⦃x⦄, P x → ∀ (c : K), P (c • x)
def Ideal (P : R.Port) := ∀ ⦃x⦄, P x → ∀ y, P (x*y)
def Product (P Q V : R.Port) :=
 ∀ ⦃x y⦄, P x → Q y → V (x*y)
def subgroup (P : R.Port) : AddSubgroup R.A := {
 carrier := {x | P x}
 zero_mem' := P.zero
, add_mem' := P.addition
 neg_mem' := P.negative }
namespace ok
lemma add (h : P x) (h' : P y) : P (x+y) := P.addition h h'
lemma neg (h : P x) : P (-x) := P.negative h
lemma sub (h : P x) (h' : P y) : P (x-y) := P.subgroup.sub_mem h h'
lemma slice (h : P x) (i) : P (R.slice i x) := P.slicing h i
lemma cut (h : P x) {n : Normal R.S} (hn : n.Horizontal) {c : ℝ} (hc : c ≠ 0) :
  P (n.cut R.p c x) :=
 P.cutting h hn hc
lemma high (h : P x) {l} (hl : P.Safe l) (t) :
  P (R.high l t x) :=
 hl h t
end ok
lemma sum (P : R.Port) {J : Type*} {f : J → R.A} {s : Finset J}
  (h : ∀ j ∈ s, P (f j)) : P (∑ j ∈ s, f j) :=
 P.subgroup.sum_mem h
lemma of_slice (P : R.Port) {x : R.A} (h : ∀ i, P (R.slice i x)) : P x :=
 P.total (R.slices x) h
lemma Safe.neg {l} (h : P.Safe l) : P.Safe (-l) := by
 intro x hx t
 have e : R.high l (-t) x + R.high (-l) t x = x := by simpa using R.high_split l (-t) x
 rw [eq_sub_of_add_eq' e]
 exact hx.sub (h hx _)
lemma Product.symm (h : P.Product Q V) : Q.Product P V := by
 intro x y hx hy
 rw [mul_comm]
 exact h hy hx
lemma Ideal.scalar (h : P.Ideal) : P.Scalar := by
 intro x hx c
 rw [Algebra.smul_def,mul_comm]
 exact h hx _
instance : Preorder R.Port where
 le P Q := ∀ ⦃x⦄, P x → Q x
 le_refl _ := fun _ => id
 le_trans _ _ _ h g := fun _ hx => g (h hx)
lemma le_def : P ≤ Q ↔ ∀ ⦃x⦄, P x → Q x := Iff.rfl
instance : OrderTop R.Port where
 top :=
  ⟨fun _ => True, trivial, by intros; trivial, by intros; trivial,
    by intros; trivial, by intros; trivial, by intros; trivial⟩
 le_top _ := fun _ _ => trivial
lemma top_all : (⊤ : R.Port).All := fun _ _ _ _ => trivial
lemma top_ideal : (⊤ : R.Port).Ideal := fun _ _ _ => trivial
lemma Ideal.product_top (h : P.Ideal) : P.Product ⊤ P := fun _ y hx _ => h hx y
def nil (R : Stage K) : R.Port where
 ok x := x = 0
 zero := rfl
 addition := by rintro _ _ rfl rfl; exact add_zero _
 negative := by rintro _ rfl; exact neg_zero
 total := Tot.eq_zero
 slicing := by rintro _ rfl i; exact map_zero _
 cutting := by rintro _ _ rfl _ _ _; exact map_zero _
instance : OrderBot R.Port where
 bot := nil R
 bot_le P := fun _ (h : _ = (0:R.A)) => h.symm ▸ P.zero
lemma bot_iff : (⊥ : R.Port) x ↔ x = 0 := Iff.rfl
lemma bot_all : (⊥ : R.Port).All := by
 intro _ x hx t
 rw [bot_iff.mp hx,map_zero]
 exact zero _
lemma bot_ideal : (⊥ : R.Port).Ideal := by
 intro x hx y
 rw [bot_iff.mp hx,zero_mul]
 exact zero _
def meet {J : Sort*} (P : J → R.Port) : R.Port where
 ok x := ∀ j, P j x
 zero j := (P j).zero
 addition hx hy j := (hx j).add (hy j)
 negative hx j := (hx j).neg
 total hf h j := (P j).total hf (fun i => h i j)
 slicing hx i j := (hx j).slice i
 cutting hx hn _ hc j := (hx j).cut hn hc
end Port
lemma Tot.port (hf : R.Tot f x) (h : ∀ i, P (f i)) : P x := P.total hf h
variable {n : Normal R.S} {c d a b t : ℝ} {l m : Line}
def under (R : Stage K) (n : Normal R.S) (c : ℝ) : R.Port where
 ok x := c ≠ 0 → n.cut R.p c x = x
 zero _ := map_zero _
 addition h g hc := by rw [map_add,h hc,g hc]
 negative h hc := by rw [map_neg,h hc]
 total hf h hc := (hf.cut n c).eq_of hf (fun i => h i hc)
 slicing h i hc := by
  unfold Normal.cut at *
  rw [← R.slice_comm _ _ _ (isCell_half _ hc) _,h hc]
 cutting h hn _ hd hc := by rw [← (hn.compat n).comm hd hc _,h hc]
lemma under_iff (hc : c ≠ 0) : R.under n c x ↔ Below n R.p c x :=
 ⟨fun h => ⟨hc,h hc⟩,fun h _ => h.eq⟩
lemma under_prod (hc : c ≠ 0) (hd : d ≠ 0) :
  (R.under n c).Product (R.under n d) (R.under n (c+d)) :=
 fun _ _ h g h0 =>
  (((under_iff hc).mp h).mul ((under_iff hd).mp g) le_rfl h0).eq
lemma under_scalar : (R.under n c).Scalar := by
 intro x h t hc
 rw [map_smul,h hc]
lemma under_safe (hm : ∀ t, (m.tilt R.T t).Compatible n) : (R.under n c).Safe m := by
 intro x h t hc
 rw [← R.high_cut _ _ (hm t) hc _, h hc]
lemma under_all (hn : n.Horizontal) : (R.under n c).All :=
 fun _ => under_safe (fun _ => (hn.compat _).symm)
def cap (R : Stage K) (n : Normal R.S) (c : ℝ) : R.Port where
 ok := Ceiling n R.p c
 zero _ _ hd := ⟨hd,map_zero _⟩
 addition h g _ e hd := ⟨hd,by rw [map_add,(h e hd).eq,(g e hd).eq]⟩
 negative h _ e hd := ⟨hd,by rw [map_neg,(h e hd).eq]⟩
 total hf h _ e hd :=
  ⟨hd,(hf.cut _ _).eq_of hf (fun i => (h i e hd).eq)⟩
 slicing h i _ e hd :=
  (h e hd).map _ (R.slice_comm _ _ _ (isCell_half _ hd)).symm
 cutting h hn _ hc _ e hd :=
  (h e hd).map _ ((hn.compat n).comm hc hd).symm
lemma cap_prod : (R.cap n c).Product (R.cap n d) (R.cap n (c+d)) :=
 fun _ _ h g => Ceiling.mul h g
lemma cap_scalar : (R.cap n c).Scalar := by
 intro x h t _ e hd
 exact ⟨hd,by rw [map_smul,(h e hd).eq]⟩
lemma cap_safe (hm : ∀ t, (m.tilt R.T t).Compatible n) : (R.cap n c).Safe m :=
 fun _ h t _ e hd => (h e hd).map _ (R.high_cut _ _ (hm t) hd).symm
lemma cap_all (hn : n.Horizontal) : (R.cap n c).All :=
 fun _ => cap_safe (fun _ => (hn.compat _).symm)
end Stage
end OAI.NumberTheory.RankCircuits.Sharp
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Spectrum
open Set Filter Topology
open NumberField
open scoped RealInnerProductSpace
def EnvelopeStable (S : Scene) (L : Type) [NormedField L] : Prop :=
 ∀ {β : Type} {N : Word S L β → ℝ}
  {F : Frame S} {U : Set F.M}, F.Window U →
  ∀ {g : ℝ → ℝ}, Continuous g →
    ∀ {w}, Meets N w F U g → ∀ ε : ℝ, 0 < ε →
     ∀ᶠ N' in 𝓝 N, Realizable.{1} N' → Meets N' w F U (fun r => g r - ε)
def Slabs {S : Scene} {L α : Type} (N : Word S L α → ℝ)
  (w : Word S L α) (F : Frame S) (a b : ℝ) (g : ℝ → ℝ) : Prop :=
 ∀ (i : Band), a ≤ i.a → i.b ≤ b → ∀ t : ℝ, (∀ r ∈ Ioo i.a i.b, t ≤ g r) →
  N (w.cut F (F.slab i) (F.slab_cell i)) ≤ Real.exp (-t)
variable {S : Scene} {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
structure Arena (C : Config.Costs S K) (v : FinEmb K p) where
 cost {α : Type} [Finite α] [Nonempty α] (c : Config S K α) (ts : Multiset (ATest S (Cp p) α)) : ℝ
 N {α : Type} [Finite α] [Nonempty α] (c : Config S K α) (ts : Multiset (ATest S (Cp p) α)) (center : ℝ) :
  Word S (Cp p) α → ℝ
 compact : ModelCompact S (Cp p)
 stable : EnvelopeStable S (Cp p)
 base {α : Type} [Finite α] [Nonempty α] {c : Config S K α} (hc : c.Valid) :
  cost c 0 = C.cost (.fin ⟨p,v⟩) c
 prod {α β : Type} [Finite α] [Nonempty α] [Finite β] [Nonempty β]
  {c : Config S K α} {ts} (hc : Valid c ts)
  {d : Config S K β} {us} (hd : Valid d us) :
  cost (c.prod d) (ts.map (ATest.pull Prod.fst) + us.map (ATest.pull Prod.snd)) =
    cost c ts + cost d us
 pull {α β : Type} [Finite α] [Nonempty α] [Finite β] [Nonempty β]
  {c : Config S K α} {ts} (hc : Valid c ts) (e : β ≃ α) :
  cost (Config.pull e c) (ts.map (ATest.pull e)) = cost c ts
 mono {α : Type} [Finite α] [Nonempty α]
  {c : Config S K α} {ts} (hc : Valid c ts)
  {d : Config S K α} {us} (hd : Valid (c+d) (ts+us)) :
  cost c ts ≤ cost (c+d) (ts+us)
 free {α : Type} [Finite α] [Nonempty α]
  {c : Config S K α} {ts} (hc : Valid c ts)
  {x : S.Site} {B : Type} {f : α → B} (h : c.Holds x f) :
  cost (c + Config.record x f) ts = cost c ts
 convex {α : Type} [Finite α] [Nonempty α]
  {c : Config S K α} {ts} (hc : Valid c ts)
  {d e : Config S K α} {us ws} (hd : Valid d us) (he : Valid e ws)
  {t : ℝ} (ht : t ∈ Set.Icc 0 1) (hm : Config.Mix t c d e) (hw : ATest.Mix t ts us ws) :
  cost e ws ≤ (1-t)*cost c ts + t*cost d us
 move {α : Type} [Finite α] [Nonempty α] {c : Config S K α} {ts}
  {x y : S.Site} {d} (h : Scene.Step x y d) {B : Type} {f : α → B}
  (hx : Valid (c + Config.record x f) ts) (hy : Valid (c + Config.record y f) ts) :
  cost (c + Config.record y f) ts ≤ cost (c + Config.record x f) ts + d * Config.rangeLog f
 copy {α : Type} [Finite α] [Nonempty α]
  {c : Config S K α} {ts} (hc : Valid c ts)
  (F : Frame S) {s r : Finset F.M} (hs : s.Nonempty) (hr : s ⊆ r)
  {B : Type} {f : α → B} (h : ∀ x ∈ s, c.Holds (F.site x) f) :
  cost (c + ∑ x ∈ r, Config.record (F.site x) f) ts ≤
    cost c ts + (gwidth r - gwidth s) * Config.rangeLog f
 mask_zero {α : Type} [Finite α] [Nonempty α]
  {c : Config S K α} {ts} (hc : Valid c ts) (b f x) :
  cost (c + Config.mask b f x 0) ts = cost (c + Config.record (S.core x) f) ts
 model {α : Type} [Finite α] [Nonempty α]
  {c : Config S K α} {ts} (hc : Valid c ts)
  {x : ℝ} {B : Type} {f : α → B} (h : c.Holds (S.core x) f) :
  Realizable.{1} (N c ts x ∘ Word.map f)
 extend {α β : Type} [Finite α] [Nonempty α] [Finite β] [Nonempty β]
  {c : Config S K α} {ts} (hc : Valid c ts) (m : ℝ)
  {f : β → α} (hf : Function.Surjective f)
  {x : ℝ} {w} (hw : Word.All (c.Holds (S.core x)) w)
  {d : Config S K β} {us}
  (hd : Valid (Config.pull f (Config.shift m c) + d)
        ((ts.map (ATest.shift m)).map (ATest.pull f) + us)) :
  N (Config.pull f (Config.shift m c) + d)
    ((ts.map (ATest.shift m)).map (ATest.pull f) + us) (x + m) (w.map f)
  ≤ N c ts x w
 transport {α : Type} [Finite α] [Nonempty α]
  {c : Config S K α} {ts} (hc : Valid c ts)
  {x y : ℝ} {w} (hx : Word.All (c.Holds (S.core x)) w)
  (hy : Word.All (c.Holds (S.core y)) w)
  (F : Frame S) {U : Set F.M} (h : IsCell U)
  (d : ℝ) (hd : ∀ k ∈ U, (y-x)*k.fst ≤ d) :
  N c ts y (w.cut F U h) ≤ Real.exp d * N c ts x (w.cut F U h)
 wall {α : Type} [Finite α] [Nonempty α]
  {c : Config S K α} {ts} (hc : Valid c ts)
  (x : ℝ) (F : Frame S) (z : F.M) (f : α → Cp p)
  (hx : c.Holds (S.core x) f) (hz : c.Holds (Scene.shift x (F.site z)) f)
  (hf : ∀ a, ‖f a‖ ≤ 1)
  {U : Set F.M} (h : IsCell U) (b : ℝ) (hb : ∀ k ∈ U, b ≤ ⟪z,k⟫) :
  N c ts x ((Word.leaf f).cut F U h) ≤ Real.exp (-b)
 test {α : Type} [Finite α] [Nonempty α]
  {c : Config S K α} {ts} (hc : Valid c ts)
  {t} (ht : t ∈ ts) :
  Meets (N c ts t.center) t.word t.F t.U (fun r => t.h+t.d*r)
 (add_test {α : Type} [Finite α] [Nonempty α]
  {c : Config S K α} {ts} (hc : Valid c ts)
  {t : ATest S (Cp p) α} (ht : t.Held c)
  (a b : ℝ) (hab : ∀ k ∈ t.U, 0 ≤ a+b*k.fst)
  (hm : Meets (N c ts t.center) t.word t.F t.U (fun r => (t.h-a)+(t.d-b)*r)) :
  cost c (ts + {t}) ≤ cost c ts + (t.F.mass t.U * a + t.F.moment t.U * b))
 sensor {α : Type} [Finite α] [Nonempty α]
  {c : Config S K α} {ts} (hc : Valid c ts)
  {z} (hz : z ∈ c.sensors)
  {x} (hx : x ∈ Ioo z.minus z.plus) (hr : c.Holds (S.core x) z.read)
  (F : Frame S) (i : Band) (t : ℝ) (ht : ∀ r ∈ Ioo i.a i.b, t ≤ z.tent x r) :
  N c ts x ((Word.leaf (fun j => v (z.read j))).cut F (F.slab i) (F.slab_cell i)) ≤
    Real.exp (-t)
 (add_sensor {α : Type} [Finite α] [Nonempty α]
  {c : Config S K α} {ts} (hc : Valid c ts) (z : Sensor K α)
  {x} (hx : x ∈ Ioo z.minus z.plus) (hr : c.Holds (S.core x) z.read)
  (F : Frame S)
  (hm : Slabs (N c ts x) (Word.leaf (fun j => v (z.read j))) F (z.lo x) (z.hi x)
         (z.tent x)) :
  cost (c + Config.sensor z) ts = cost c ts)
 (add_shift_sensor {α : Type} [Finite α] [Nonempty α]
  {c : Config S K α} {ts} (hc : Valid c ts)
  {z} (hz : z ∈ c.sensors)
  {x} (hx : x ∈ Ioo z.minus z.plus) (hr : c.Holds (S.core x) z.read)
  {d : ℝ} (hd : 0 ≤ d) :
  let y := { z with center := z.center + d }
  x ∈ Ioo y.minus y.plus →
    cost (c + Config.sensor y) ts ≤
      cost c ts + d * max 0 (Real.log (y.hi x / y.lo x)))
 copy_bit (F : Frame S) (d ε : ℝ) (hd : 0 < d) (hε : 0 < ε) :
  ∃ bs : Finset Band, ∀ {α : Type} [Finite α] [Nonempty α]
    {c : Config S K α} {ts}, Valid c ts →
    ∀ {x} {z : α → Bool}, c.Holds (S.core x) z →
    (∀ i ∈ bs,
      N c ts x
       ((Word.leaf (fun j => if z j then 1 else 0)).cut F (F.slab i) (F.slab_cell i)) ≤
       Real.exp (ε - d*i.a)) →
    cost (c + Config.record (S.core (x+d)) z) ts ≤ cost c ts + ε
def Arenas (C : Config.Costs S K) := ∀ (p : Nat.Primes) (v : FinEmb K p), Arena C v
end OAI.NumberTheory.RankCircuits.Spectrum
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Spectrum
open Set
variable {S : Scene} {p : Nat.Primes} {α β γ : Type}
section
variable {E : Type}
def strip (a b : ℝ) : Set (FloorSpace E) := {q | q.fst ∈ Ioo a b}
def HBd (U : Set (FloorSpace E)) : Prop := ∃ a b, U ⊆ strip a b
def PosBand (U : Set (FloorSpace E)) : Prop := ∃ a b, 0 < a ∧ U ⊆ strip a b
lemma PosBand.hBd {U : Set (FloorSpace E)} : PosBand U → HBd U := by
 rintro ⟨a,b,_,h⟩; exact ⟨a,b,h⟩
end
structure World (S : Scene) (p : Nat.Primes) (α : Type) where
 M : Model.{1} S (Cp p)
 x : M.Symbol α
structure WLabel (S : Scene) where
 F : Frame S
 U : Set F.M
 cell : IsCell U
 pos : PosBand U
 k : ℕ
namespace Model
def Clears (M : Model S (Cp p)) (F : Frame S) (U : Set F.M)
  (k : ℕ) (h d : ℝ) (x : W p M.A) : Prop :=
 ∀ V : Set F.M, IsCell V → V ⊆ U → ∀ b, (∀ q ∈ V, b ≤ h + q.fst * d) →
  W.Deep k b (M.wact.e F V x)
end Model
namespace World
variable (w : World S p α)
def map (f : α → β) : World S p β := ⟨w.M, w.x.map f⟩
def N (v : Word S (Cp p) α) : ℝ := ‖w.x.eval v‖
lemma N_map (f : α → β) (v) : (w.map f).N v = w.N (v.map f) := by
 exact congrArg _ (w.x.eval_map f v)
def proj (F : Frame S) (U : Set F.M) : (α → Ainf p) →ₗ[Ainf p] W p w.M.A :=
 (w.M.wact.e F U).comp w.x.wval.toLinearMap
lemma proj_map (f : α → β) (F : Frame S) (U : Set F.M) (g) :
  (w.map f).proj F U g = w.proj F U (g ∘ f) :=
 congrArg (w.M.wact.e F U) (w.x.wval_map f g)
def Forward : Prop :=
 ∀ (F : Frame S) (U : Set F.M), IsCell U →
  (∃ a < 0, ∀ q ∈ U, q.fst < a) → ∀ f, w.proj F U f = 0
def Hit (l : WLabel S) (h d : ℝ) (f : α → Ainf p) : Prop :=
 w.M.Clears l.F l.U l.k h d (w.x.wval f)
def QuietThrough (f : α → Ainf p) (k : ℕ) : Prop :=
 ∀ (F : Frame S) (U : Set F.M), IsCell U → PosBand U →
  ∃ h > 0, W.Deep k h (w.proj F U f)
def Quiet {X : Type*} (f : α → X) : Prop :=
 ∀ (l : X → Ainf p) (k : ℕ), w.QuietThrough (l ∘ f) k
def Xi (n : ℕ) (F : Frame S) (U : Set F.M) (f : α → Ainf p) : Prop :=
 W.scalar w.M.A (W.xi p) ^ n ∣ w.proj F U f
variable {X Y : Type*}
structure Carries (f : α → X) (w' : World S p β) (g : β → X) : Prop where
 zero (F : Frame S) (U : Set F.M) : IsCell U → HBd U → ∀ (l : X → Ainf p),
  w.proj F U (l ∘ f) = 0 → w'.proj F U (l ∘ g) = 0
 xi (n : ℕ) (F : Frame S) (U : Set F.M) : IsCell U → HBd U → ∀ (l : X → Ainf p),
  w.Xi n F U (l ∘ f) → w'.Xi n F U (l ∘ g)
lemma Carries.refl (f : α → X) : w.Carries f w f :=
 ⟨fun _ _ _ _ _ => id, fun _ _ _ _ _ _ => id⟩
variable {w} {w' : World S p β} {w'' : World S p γ}
 {f : α → X} {g : β → X} {h : γ → X}
lemma Carries.trans (h₁ : w.Carries f w' g) (h₂ : w'.Carries g w'' h) :
  w.Carries f w'' h where
 zero F U a b l := (h₂.zero F U a b l) ∘ h₁.zero F U a b l
 xi n F U a b l := (h₂.xi n F U a b l) ∘ h₁.xi n F U a b l
lemma Carries.comp (h : w.Carries f w' g) (t : X → Y) :
  w.Carries (t ∘ f) w' (t ∘ g) where
 zero F U a b l := h.zero F U a b (l ∘ t)
 xi n F U a b l := h.xi n F U a b (l ∘ t)
end World
end OAI.NumberTheory.RankCircuits.Spectrum
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
-- proof adaptations from cadamcat 7f684fc5d47bc2c0db67b59a84d9485c237994bf
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Glaze
open Real Classical
variable {I C J D K: Type*} [Fintype I] [Fintype J] [Fintype D] [RCLike K]
variable (bin: I → J) (label: J → C) (bad: Finset I) (A: Matrix I I K)
lemma bin_rank {ε: ℝ}
   (apx: ∀ j,∃ (u v: D → I → K),
      ∀ i k,bin i=j → i ∉ bad → label j ≠ label (bin k) →
        ‖A i k - ∑ d,u d i*v d k‖ ≤ exp ε) :
   ∃ B R: Matrix I I K,
     (∀ i k,B i k=0 ∨ B i k=A i k) ∧
     (∀ i k,label (bin i) ≠ label (bin k) → B i k=0) ∧
     Noise ε (A-B-R) ∧ R.rank≤bad.card+Nat.card J*Nat.card D:= by
 choose u v hu using apx
 let B:= Matrix.of fun i k => if label (bin i)=label (bin k) then A i k else 0
 let U:= Matrix.of fun (i: I) (d: bad ⊕ J × D) =>
   d.elim (fun k: bad => if i=k then 1 else 0)
     (fun c => if bin i=c.1 ∧ i ∉ bad then u c.1 c.2 i else 0)
 let V:= Matrix.of fun (d: bad ⊕ J × D) k =>
   d.elim (fun i: bad => (A-B) i k)
     (fun c => if label c.1=label (bin k) then 0 else v c.1 c.2 k)
 refine ⟨B,U*V,?_,fun i k h => by simp [B,h],?_,?_⟩
 · intro i k; simp only [B,Matrix.of_apply]; split <;> simp
 · intro i k
   rw [Matrix.sub_apply,Matrix.mul_apply,Fintype.sum_sum_type,Fintype.sum_prod_type]
   simp only [U,V,Matrix.of_apply,Sum.elim_inl,Sum.elim_inr]
   rw [Finset.sum_eq_single (bin i) _ (by simp)]
   · by_cases h: i ∈ bad
     · rw [Finset.sum_eq_single (⟨i,h⟩ : bad) _ (by simp)]
       · simp [h,(exp_pos ε).le]
       · intro i' _ hi'
         have w: i ≠ i'.val:= fun he => hi' (Subtype.ext he.symm)
         simp [w]
     rw [Finset.sum_eq_zero]
     · by_cases e: label (bin i)=label (bin k)
       · simp [B,e,(exp_pos ε).le]
       simpa [B,h,e] using hu (bin i) i k rfl h e
     · intro i' _
       have w: i ≠ i'.val:= by rintro rfl; exact h i'.prop
       simp [w]
   intro j _ hj; simp [hj.symm]
 · simpa [Nat.card_eq_fintype_card] using
     (Matrix.rank_mul_le_left U V).trans U.rank_le_card_width
end OAI.NumberTheory.RankCircuits.Glaze
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Apex
open Wind Set
variable {ι : Type} [Fintype ι] {A : Problem ι}
open OAI.NumberTheory.RankCircuits
abbrev Problem.Wire (A : Problem ι) := A.X ⊕ A.Y
def Problem.color (A : Problem ι) : A.Wire → Sector ι := Sum.elim A.sx A.sy
namespace Grouping
variable (G : Grouping A)
abbrev Port := G.X ⊕ G.Y
def mark : A.Wire → G.Port := Sum.map G.gx G.gy
def parses (z : G.Z) : G.Port → G.Port → Prop
 | .inl x, .inr y => G.E x y z
 | _,_ => False
end Grouping
variable {S : Scene}
def beat := Real.log 2 / 8
lemma beat_pos : 0 < beat := by unfold beat; positivity
def Tint.minima (T : Tint) : A.Wire → ℝ := Sum.elim (fun _ => 1) (fun _ => T.δ)
structure Beacon (A : Problem ι) (a : Chart S ι) where
 T : Tint
 G : Grouping A
 F : Fleet
 J : Stencil (frame a) F G.Port
 point : F.Entry → G.Z
namespace Beacon
variable {a : Chart S ι} (B : Beacon A a)
structure Good : Prop where
 tint : B.T.Good
 range : A.Range ((1-B.T.q)*B.T.δ) ((1+B.T.q)*B.T.δ)
 groups : B.G.Valid
 bank : B.J.Good
 edge (j) : B.J.edge j = B.G.parses (B.point j)
 cover : ∀ s, ∀ p ∈ closure (B.J.D s), ∃ i : A.Wire, B.J.tag s = B.G.mark i ∧
  mom ι p ∈ (A.color i).cone ∧ p.fst ∈ Ioo (B.T.minima i) (2 * B.T.minima i)
 low k : B.J.h k ≤ 2 * beat
 level : ∀ j, ∀ p ∈ B.J.Z j, B.J.h j.1 ≤ beat * p.fst
 margin : ∀ j, ∀ p ∈ closure (B.J.Z j),
  mom ι p ∈ interior {q | B.G.CoverZ (B.point j) q} ∧
  p.fst ∈ Ioo (1+10*B.T.q) (2-10*B.T.q)
end Beacon
end OAI.NumberTheory.EllipticRank.Apex
end
end
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Apex
abbrev Tone := ℝ × ℝ × ℝ
namespace Tone
def Up (x : Tone) :=
 x.1 ≤ 0 → x.1 = 0 ∧ (x.2.1 ≤ 0 → x.2.1 = 0 ∧ 0 < x.2.2)
lemma boost {K : Set Tone} (cp : IsCompact K) (f g : Tone → ℝ)
   (cf : Continuous f) (cg : Continuous g)
   (h : ∀ x ∈ K, f x ≤ 0 → f x = 0 ∧ 1 < g x) :
   ∃ a : ℝ, ∀ x ∈ K, 1 < a*f x + g x := by
 have hp (x) (hx : x ∈ K) (hg : g x ≤ 1) : 0 < f x :=
   lt_of_not_ge fun he => hg.not_gt (h x hx he).2
 obtain ⟨b,hb⟩ := (cp.inter_right (isClosed_le cg continuous_const)).bddAbove_image
   (f := fun x => (1-g x)/f x)
   ((continuous_const.sub cg).continuousOn.div cf.continuousOn
    (fun x e => (hp x e.1 e.2).ne'))
 refine ⟨max (b+1) 0,fun x hx => ?_⟩
 rcases le_or_gt (g x) 1 with hg|hg
 · rw [← sub_lt_iff_lt_add, ← div_lt_iff₀ (hp _ hx hg)]
   exact lt_of_le_of_lt (hb ⟨x,⟨hx,hg⟩,rfl⟩)
    (lt_of_lt_of_le (lt_add_one _) (le_max_left ..))
 · have hf : 0 ≤ f x := le_of_not_gt fun hn => hn.ne (h _ hx hn.le).1
   exact hg.trans_le (le_add_of_nonneg_left (mul_nonneg (le_max_right ..) hf))
lemma shift {K : Set Tone} (cp : IsCompact K) (h : ∀ x ∈ K, Up x) :
  ∃ f : Tone →L[ℝ] ℝ, ∀ x ∈ K, 1 ≤ f x := by
 have cp' := cp.inter_right (isClosed_le continuous_fst (continuous_const (y := 0)))
 have cp'' := cp'.inter_right
  (isClosed_le continuous_snd.fst (continuous_const (y := 0)))
 obtain ⟨c,hc⟩ := boost cp'' (fun x => x.2.2) (fun _ => 0)
  (by fun_prop) (by fun_prop) (fun x m u =>
   False.elim (u.not_gt (((h x m.1.1 m.1.2).2 m.2).2)))
 simp only [add_zero] at hc
 obtain ⟨b,hb⟩ := boost cp' (fun x => x.2.1) (fun x => c*x.2.2)
  (by fun_prop) (by fun_prop)
  (fun x m u => ⟨((h x m.1 m.2).2 u).1,hc x ⟨m,u⟩⟩)
 obtain ⟨a,ha⟩ := boost cp Prod.fst (fun x => b*x.2.1 + c*x.2.2)
  (by fun_prop) (by fun_prop) (fun x m u => ⟨(h x m u).1,hb x ⟨m,u⟩⟩)
 exact ⟨{ toFun := fun x => a*x.1 + (b*x.2.1 + c*x.2.2)
          map_add' := by intros; simp; ring
          map_smul' := by intros; simp; ring
          cont := by fun_prop },
  fun x hx => (ha x hx).le⟩
end Tone
namespace Stencil
open OAI.NumberTheory.RankCircuits Spectrum Set
variable {S : Scene} {C : Frame S} {F : Fleet} {G : Type}
lemma tunes {J : Stencil C F G}
   (cp : ∀ s, IsCompact (closure (J.D s)))
   (a : F.Slot → C.M → Tone) (b : F.Entry → C.M → Tone)
   (ca : ∀ s, Continuous (a s)) (cb : ∀ j, Continuous (b j))
   (agree : ∀ j s t, Fleet.kept j s t → ∀ p r,
     p ∈ J.D s → r ∈ J.D t → a s p + a t r = b j (p+r))
   (gap : ∀ j s t, J.has j s t → ¬ Fleet.kept j s t →
     ∀ p ∈ closure (J.D s), ∀ r ∈ closure (J.D t), p+r ∈ closure (J.Z j) →
      Tone.Up (a s p + a t r - b j (p+r))) :
   Nonempty J.Scores := by
 let D j s t := (closure (J.D s) ×ˢ closure (J.D t)) ∩
   {x | x.1+x.2 ∈ closure (J.Z j)}
 let f j s t (x : C.M × C.M) := a s x.1 + a t x.2 - b j (x.1+x.2)
 let K := ⋃ j, ⋃ s, ⋃ t, ⋃ (_ : J.has j s t ∧ ¬ Fleet.kept j s t), f j s t '' D j s t
 have h : IsCompact K := isCompact_iUnion fun j => isCompact_iUnion fun s =>
   isCompact_iUnion fun t => isCompact_iUnion fun _ =>
     (((cp s).prod (cp t)).inter_right
      (isClosed_closure.preimage (continuous_fst.add continuous_snd))).image
       (by unfold f; fun_prop)
 obtain ⟨l,hl⟩ := Tone.shift h (by
   intro u hu
   simp only [K,mem_iUnion] at hu
   obtain ⟨j,s,t,⟨m,n⟩,x,hx,rfl⟩ := hu
   exact gap j s t m n _ hx.1.1 _ hx.1.2 hx.2)
 refine ⟨fun s p => l (a s p),fun j q => l (b j q),
   by fun_prop,by fun_prop,?_,?_⟩
 · intro j s t m p hp r hr
   rw [← map_add,agree _ _ _ m p r hp hr]
 · intro j s t m n p hp r hr hz
   rw [add_comm _ 1, ← le_sub_iff_add_le, ← map_add, ← map_sub]
   apply hl
   simp only [K,mem_iUnion]
   exact ⟨j,s,t,⟨m,n⟩,(p,r),⟨⟨subset_closure hp,subset_closure hr⟩,subset_closure hz⟩,rfl⟩
end Stencil
end OAI.NumberTheory.EllipticRank.Apex
end
end
section
noncomputable section
open scoped Classical
def OAI.NumberTheory.EllipticRank.Apex.over {I : Type} [Fintype I] {B : Type} (f : I → B) (b : B) := Finset.univ.filter (f · = b)
namespace OAI.NumberTheory.EllipticRank.Apex
open OAI.NumberTheory.RankCircuits Spectrum Set
open scoped Pointwise RealInnerProductSpace
variable {S : Scene} {C : Frame S} {U V W : Set C.M}
variable {F : Fleet} {G I : Type} [Fintype I]
variable {J : Stencil C F G} {L : Desk C I G}
@[simp] lemma mem_over {B : Type} {f : I → B} {b i} : i ∈ Apex.over f b ↔ f i = b := by simp [Apex.over]
def pairs (e : I → I → Prop) := Finset.univ.filter (fun p : I × I => e p.1 p.2)
@[simp] lemma mem_pairs {e : I → I → Prop} {p} : p ∈ pairs e ↔ e p.1 p.2 := by simp [pairs]
variable {A : Type*} [CommRing A]
def chord (e : I → I → Prop) (x : I → A) :=
 ∑ p ∈ pairs e, x p.1 * x p.2
lemma chord_pull {B : Type} [Fintype B]
  (f : I → B) {e : I → I → Prop} {e' : B → B → Prop}
  (pull : ∀ i j, e i j ↔ e' (f i) (f j))
  {x : I → A} {y : B → A}
  (share : ∀ b, y b = ∑ i ∈ Apex.over f b, x i) :
  chord e' y = chord e x := by
 let g (p : I × I) := (f p.1,f p.2)
 have map : ∀ p ∈ pairs e, g p ∈ pairs e' := by simp [g,pull]
 unfold chord
 rw [←Finset.sum_fiberwise_of_maps_to map]
 refine Finset.sum_congr rfl fun ⟨a,b⟩ h => ?_
 have fiber : {p ∈ pairs e | g p = (a,b)} = Apex.over f a ×ˢ Apex.over f b := by
  ext
  simp [g,pull]
  rintro rfl rfl
  exact mem_pairs.mp h
 rw [fiber,Finset.sum_product,share,share,Finset.sum_mul_sum]
lemma chord_part {e t : I → I → Prop} (incl : ∀ i j, t i j → e i j)
  (x : I → A) :
  chord t x + chord (fun i j => e i j ∧ ¬ t i j) x = chord e x := by
 have d : Disjoint (pairs t) (pairs (fun i j => e i j ∧ ¬t i j)) := by
  simp [Finset.disjoint_left]
  exact fun _ _ h _ => h
 rw [chord,chord,chord,←Finset.sum_union d]
 refine Finset.sum_congr ?_ (fun _ _ => rfl)
 ext p
 simp only [Finset.mem_union,mem_pairs]
 specialize incl p.1 p.2
 tauto
lemma over_sigma {B : I → Type} [∀ i, Fintype (B i)] (i : I) (x : Sigma B → A) :
  ∑ s ∈ Apex.over Sigma.fst i, x s = ∑ b, x ⟨i,b⟩ := by
 symm
 refine Finset.sum_bij (fun b _ => ⟨i,b⟩) (fun _ _ => by simp) (by simp) ?_ (fun _ _ => rfl)
 rintro ⟨i,b⟩ h
 obtain rfl := mem_over.mp h
 exact ⟨b,Finset.mem_univ _,rfl⟩
end OAI.NumberTheory.EllipticRank.Apex
end
end
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Wind
open MeasureTheory Set ProbabilityTheory OAI.NumberTheory.RankCircuits.Momentum
open scoped ENNReal
variable {ι : Type} [Fintype ι]
theorem lambda_blend {f : Mom ι → ℝ≥0∞} (hf : Measurable f) (h : f 0 = 0) :
  ∫⁻ p, f (mom ι p) ∂Λ (Space ι) =
   ∫⁻ p, ∫⁻ r in Ioi (0:ℝ), f ((rootTau/r) • mom ι p) ∂volume
    ∂stdGaussian (Space ι) := by
 rw [Λ, ← lintegral_indicator (measurableSet_singleton _).compl,
  show ({0}ᶜ : Set (Space ι)).indicator (fun p => f (mom ι p)) = _ from
   Set.indicator_eq_self.2 (by simpa [Function.support_subset_iff] using h),
  lintegral_map (by fun_prop) (by unfold scaleInv; fun_prop),
  lintegral_prod _ (by unfold scaleInv; fun_prop)]
 simp_rw [map_smul]; rfl
theorem at_scale {f : Mom ι → ℝ≥0∞} (hf : Measurable f)
   {r : ℝ} (hr : 0 < r) :
   ∫⁻ p, f ((rootTau/r) • mom ι p) ∂stdGaussian (Space ι)
     = ∫⁻ p, radial (dim ι) (radius p) r * f p := by
 have h : 0 < rootTau := rootTau_pos
 let g (p : Mom ι) := ENNReal.ofReal (fog (dim ι) ((r/rootTau)*radius p)) * f p
 have mg : Measurable g := by unfold g fog radius; fun_prop
 rw [← lintegral_map (f := fun p => f ((rootTau/r) • p)) (by fun_prop) (by fun_prop),
   gaussian_mom, lintegral_withDensity_eq_lintegral_mul _ (by unfold fog radius; fun_prop) (by fun_prop)]
 trans ∫⁻ p, g ((rootTau/r) • p)
 · refine lintegral_congr fun p => ?_
   dsimp only [g, Pi.mul_apply]
   rw [radius_smul, abs_of_pos (by positivity), ← mul_assoc, div_mul_div_cancel₀ h.ne',
     div_self hr.ne', one_mul]
 rw [← lintegral_map mg (by fun_prop), Measure.map_addHaar_smul _ (by positivity),
   lintegral_smul_measure, smul_eq_mul, ← lintegral_const_mul _ mg]
 have e : Module.finrank ℝ (Mom ι) = dim ι := by simp [Mom, dim]
 rw [e, abs_of_pos (by positivity), ← inv_pow, inv_div]
 simp only [g, radial, ENNReal.ofReal_mul (show 0 ≤ (r / rootTau) ^ dim ι by positivity),
   mul_assoc]
set_option maxHeartbeats 1200000 in
theorem lambda_density {f : Mom ι → ℝ≥0∞} (hf : Measurable f) (h : f 0 = 0) :
   ∫⁻ p, f (mom ι p) ∂Λ (Space ι) =
    ∫⁻ p, ENNReal.ofReal (dens ι (radius p)) * f p := by
 rw [lambda_blend hf h, lintegral_lintegral_swap (by fun_prop)]
 trans ∫⁻ r in Ioi (0:ℝ), ∫⁻ p, radial (dim ι) (radius p) r * f p
 · exact setLIntegral_congr_fun measurableSet_Ioi (fun r hr => at_scale hf hr)
 rw [lintegral_lintegral_swap (by unfold radial fog; (try unfold radius); fun_prop)]
 refine lintegral_congr fun p => ?_
 rw [lintegral_mul_const _ (by unfold radial fog; (try unfold radius); fun_prop)]
 by_cases hp : p = 0
 · simp [hp, h]
 rw [radial_eq _ (by simpa [radius, norm_pos_iff] using hp)]
 rfl
theorem lambda_set {s : Set (Mom ι)} (hs : MeasurableSet s) (h : 0 ∉ s) :
  Λ (Space ι) (mom ι ⁻¹' s) = ∫⁻ p in s, ENNReal.ofReal (dens ι (radius p)) := by
 have pre := hs.preimage (mom ι).continuous.measurable
 rw [← lintegral_indicator_one pre, ← lintegral_indicator hs]
 change ∫⁻ p, s.indicator (fun _ => 1) (mom ι p) ∂Λ (Space ι) = _
 rw [lambda_density (by fun_prop) (by simp [h])]
 refine lintegral_congr fun p => ?_
 by_cases hp : p ∈ s <;> simp [hp]
end OAI.NumberTheory.EllipticRank.Wind
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Spectrum.Frame
open MeasureTheory Momentum Set
open scoped RealInnerProductSpace
variable {S : Scene} (F : Frame S)
private theorem meas : Measurable (fun q : F.M => q.fst) := by
 simp_rw [← F.inner_H]
 fun_prop
theorem marginal_pos :
   ((Λ F.M).map (fun q => q.fst)).restrict (Ioi 0) =
    (volume.restrict (Ioi 0)).map (fun t : ℝ => t⁻¹) := by
 have unit : ‖F.H‖ = 1 := by
   have sq : ‖F.H‖ ^ 2 = 1 := (real_inner_self_eq_norm_sq _).symm.trans (F.inner_H _)
   nlinarith only [sq,norm_nonneg F.H]
 have tail (s : ℝ) (hs : 0 < s) :
    ((Λ F.M).map (fun q => q.fst)).restrict (Ioi 0) (Ioi s) = ENNReal.ofReal s⁻¹ := by
   rw [Measure.restrict_apply measurableSet_Ioi, inter_eq_self_of_subset_left
    (Ioi_subset_Ioi hs.le), Measure.map_apply F.meas measurableSet_Ioi]
   simp_rw [← F.inner_H]
   exact (Λ_halfspace F.H hs).trans (by rw [unit,one_div])
 apply Momentum.eq_of_tail
 · exact ae_restrict_mem measurableSet_Ioi
 · exact (ae_map_iff measurable_inv.aemeasurable measurableSet_Ioi).mpr
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ h => inv_pos.mpr h)
 · intro s hs
   rw [tail s hs]
   exact ENNReal.ofReal_lt_top
 · intro s hs
   have e : (fun t : ℝ => t⁻¹) ⁻¹' Ioi s ∩ Ioi 0 = Ioo 0 s⁻¹ := by
    ext t
    constructor
    · rintro ⟨h,g⟩
      exact ⟨g,(lt_inv_comm₀ hs g).mp h⟩
    · rintro ⟨g,h⟩
      exact ⟨(lt_inv_comm₀ hs g).mpr h,g⟩
   rw [tail s hs, Measure.map_apply measurable_inv measurableSet_Ioi,
    Measure.restrict_apply (measurableSet_Ioi.preimage measurable_inv),
    e, Real.volume_Ioo, sub_zero]
theorem marginal_slab (b : Band) :
  ((Λ F.M).restrict (F.slab b)).map (fun q => q.fst) =
    (volume.restrict (Ioo b.b⁻¹ b.a⁻¹)).map (fun t => t⁻¹) := by
 have g := congrArg (fun m => Measure.restrict m (Ioo b.a b.b)) F.marginal_pos
 have z := b.pos.trans b.lt
 have e : (fun t : ℝ => t⁻¹) ⁻¹' Ioo b.a b.b ∩ Ioi 0 = Ioo b.b⁻¹ b.a⁻¹ := by
  ext t
  constructor
  · rintro ⟨⟨l,r⟩,p⟩
    exact ⟨(inv_lt_comm₀ z p).mpr r,(lt_inv_comm₀ p b.pos).mpr l⟩
  · rintro ⟨r,l⟩
    have p := (inv_pos.mpr z).trans r
    exact ⟨⟨(lt_inv_comm₀ b.pos p).mpr l,(inv_lt_comm₀ p z).mpr r⟩,p⟩
 rw [Measure.restrict_restrict measurableSet_Ioo,
  inter_eq_self_of_subset_left (show Ioo b.a b.b ⊆ Ioi 0 from fun _ h => b.pos.trans h.1),
  Measure.restrict_map F.meas measurableSet_Ioo,
  Measure.restrict_map measurable_inv measurableSet_Ioo,
  Measure.restrict_restrict (measurableSet_Ioo.preimage measurable_inv), e] at g
 exact g
theorem measure_slab (b : Band) : Λ F.M (F.slab b) = ENNReal.ofReal b.mu := by
 have g := congrArg (fun m : Measure ℝ => m univ) (F.marginal_slab b)
 simpa only [Measure.map_apply F.meas MeasurableSet.univ,
  Measure.map_apply measurable_inv MeasurableSet.univ,
  preimage_univ, Measure.restrict_apply_univ, Real.volume_Ioo, Band.mu] using g
theorem mass_slab (b : Band) : F.mass (F.slab b) = b.mu := by
 rw [mass, Measure.real, measure_slab, ENNReal.toReal_ofReal b.mu_pos.le]
theorem moment_slab (b : Band) : F.moment (F.slab b) = b.ell := by
 have le : b.b⁻¹ ≤ b.a⁻¹ := sub_nonneg.mp b.mu_pos.le
 have pos : 0 < b.b⁻¹ := inv_pos.mpr (b.pos.trans b.lt)
 rw [moment, ← integral_map (f := fun s : ℝ => s)
  F.meas.aemeasurable measurable_id'.aestronglyMeasurable,
  marginal_slab, integral_map measurable_inv.aemeasurable measurable_id'.aestronglyMeasurable,
  ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le le, integral_inv,
  Band.ell, div_eq_mul_inv, inv_inv, div_eq_mul_inv, mul_comm]
 rw [uIcc_of_le le]
 exact fun h => pos.not_ge h.1
end OAI.NumberTheory.RankCircuits.Spectrum.Frame
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof
open Config Clock Filter
open scoped Topology NumberField
variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}
namespace Reel
def rename (y : Reel C Ω' β) (e : α ≃ β) (E : Ω ≃ Ω') : Reel C Ω α where
 shot s := Shot.pull E (y.shot s)
 port := e.symm ∘ y.port ∘ E
structure Iso (x : Reel C Ω α) (y : Reel C Ω' β) (e : α ≃ β) (E : Ω ≃ Ω') : Prop where
 shot (s) : x.shot s = Shot.pull E (y.shot s)
 port : e ∘ x.port = y.port ∘ E
variable {x : Reel C Ω α} {y : Reel C Ω' β} {e : α ≃ β} {E : Ω ≃ Ω'}
lemma Iso.comm (h : x.Iso y e E) (i) : e (x.port i) = y.port (E i) :=
 congrFun h.port i
lemma rename_iso (y : Reel C Ω' β) (e : α ≃ β) (E : Ω ≃ Ω') :
   (y.rename e E).Iso y e E :=
 ⟨fun _ => rfl, funext fun _ => Equiv.apply_symm_apply ..⟩
lemma Iso.eq_rename (h : x.Iso y e E) : x = y.rename e E :=
 Reel.ext (funext h.shot) (funext fun i => e.eq_symm_apply.mpr (h.comm i))
lemma Iso.refl (x : Reel C Ω α) : x.Iso x (.refl _) (.refl _) :=
 ⟨fun _ => Eq.symm Shot.pull_id, rfl⟩
lemma Iso.symm (h : x.Iso y e E) : y.Iso x e.symm E.symm := by
 refine ⟨fun s => ?_, funext fun j => ?_⟩
 · rw [h.shot,Shot.pull_pull]; simp
 · apply e.injective; simp [h.comm]
lemma Iso.trans {Ω'' γ : Type} {z : Reel C Ω'' γ} {d : β ≃ γ} {D : Ω' ≃ Ω''}
   (h : x.Iso y e E) (g : y.Iso z d D) :
   x.Iso z (e.trans d) (E.trans D) := by
 refine ⟨fun s => ?_, funext fun i => ?_⟩
 · rw [h.shot,g.shot,Shot.pull_pull]; rfl
 · simp [h.comm,g.comm]
lemma Iso.onto (h : x.Iso y e E) (hy : Function.Surjective y.port) :
  Function.Surjective x.port := by
 intro a
 obtain ⟨i,hi⟩ := (hy.comp E.surjective) (e a)
 exact ⟨i,e.injective ((h.comm i).trans hi)⟩
lemma Iso.trial (h : x.Iso y e E) (T : Config S K β) (s : Clock) :
  x.trial (pull e T) s = Shot.pull E (y.trial T s) := by
 apply Shot.ext <;> simp [h.shot,pull_pull,h.port]
lemma Iso.ported (h : x.Iso y e E) (hy : y.Ported) : x.Ported := by
 rw [h.eq_rename]
 exact fun _ hs => ((hy hs).pull E).comp _
lemma Iso.port_eq {a : Reel C Ω α} {b : Reel C Ω' β}
  (h : x.Iso y e E) (g : a.Iso b e E) (p : y.port = b.port) :
  x.port = a.port :=
 e.injective.comp_left (by simp only [h.port,g.port,p])
lemma Iso.joined {x₂ x₃ : Reel C Ω α} {y₂ y₃ : Reel C Ω' β}
   (i : x.Iso y e E) (j : x₂.Iso y₂ e E) (k : x₃.Iso y₃ e E)
   (h : Joined y y₂ y₃) : Joined x x₂ x₃ :=
 ⟨i.port_eq k h.left,j.port_eq k h.right,fun hs ht => by
   rw [i.shot,j.shot,k.shot]
   exact (h.adv hs ht).pull _⟩
lemma Iso.scaled {a : Reel C Ω α} {b : Reel C Ω' β}
   (h : x.Iso y e E) (g : a.Iso b e E)
   {r : ℝ} (p : Scaled y b r) :
   Scaled x a r :=
 ⟨g.port_eq h p.port,fun hs => by rw [g.shot,h.shot,p.eq hs,Shot.pull_scale]⟩
lemma Iso.hom (h : x.Iso y e E) (hy : y.Hom) : x.Hom :=
 fun _ hr _ hs => (h.scaled h (hy.scaled hr)).eq hs
variable [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']
lemma Iso.pulse (h : x.Iso y e E) (hy : y.Pulse) : x.Pulse := by
 constructor
 · rw [funext h.shot]
   exact hy.light.map _
 · intro s hs
   rw [h.shot]
   exact (hy.valid hs).pull E.injective
 · intro a
   refine (hy.capture a).congr' ?_
   filter_upwards [eventually_ge a] with s hs
   rw [h.shot,Shot.pull_bill _ (hy.valid (sub_nonneg.mpr hs))]
lemma Iso.reaches {a : Reel C Ω α} {b : Reel C Ω' β}
  (h : x.Iso y e E) (g : a.Iso b e E)
  (p : y.Reaches b) : x.Reaches a := by
 obtain ⟨u,m,n,j⟩ := p
 have k := rename_iso u e E
 exact ⟨_,k.pulse m,k.ported n,h.joined k g j⟩
lemma Iso.roll (h : x.Iso y e E) (hy : y.Roll) : x.Roll :=
 ⟨h.pulse hy.toPulse,h.reaches h hy.reaches⟩
lemma Iso.stock (h : x.Iso y e E) (hy : y.Stock) : x.Stock :=
 ⟨h.pulse hy.toPulse,h.onto hy.onto,h.ported hy.ported,
   h.joined h h hy.joined,h.hom hy.hom⟩
lemma Iso.price (h : x.Iso y e E) (hy : y.Roll) (v : Flavor K)
  {T : Config S K β} (hT : T.Good) :
  x.price v (pull e T) = y.price v T := by
 apply tendsto_nhds_unique ((h.roll hy).tendsto v ((good_pull _).mpr hT))
 refine (hy.tendsto v hT).congr' ?_
 filter_upwards [eventually_ge 0] with s hs
 rw [h.trial, Shot.pull_bill _ (hy.trial_valid hT hs)]
end Reel
end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
namespace Stage
variable {K : Type} [Field K] {R : Stage K}
 {x y : R.A} {a b c d r s t : ℝ} {i : R.I}
 {P Q V : R.Port}
section
variable (R : Stage K)
def below (c : ℝ) := (hdir R.S).cut R.p c
def above (c : ℝ) := (-hdir R.S).cut R.p (-c)
def Lt (c : ℝ) := R.under (hdir R.S) c
def Gt (c : ℝ) := R.under (-hdir R.S) (-c)
def Le (c : ℝ) := R.cap (hdir R.S) c
def Ge (c : ℝ) := R.cap (-hdir R.S) (-c)
structure Rate (r : ℝ) (x : R.A) : Prop where
 ge : R.Ge r x
 le : R.Le r x
def At (i : R.I) (r : ℝ) : Prop :=
 ∀ x, R.Rate r (R.slice i x)
abbrev Pos := R.Ge 0
lemma split (hc : c ≠ 0) (x) : R.below c x + R.above c x = x :=
 (hdir _).split _ hc x
end
lemma lt_all : (R.Lt c).All := under_all Normal.horiz_pos
lemma gt_all : (R.Gt c).All := under_all Normal.horiz_neg
lemma le_all : (R.Le c).All := cap_all Normal.horiz_pos
lemma ge_all : (R.Ge c).All := cap_all Normal.horiz_neg
lemma lt_scalar : (R.Lt c).Scalar := under_scalar
lemma gt_scalar : (R.Gt c).Scalar := under_scalar
lemma le_scalar : (R.Le c).Scalar := cap_scalar
lemma ge_scalar : (R.Ge c).Scalar := cap_scalar
lemma lt_prod (hc : c ≠ 0) (hd : d ≠ 0) : (R.Lt c).Product (R.Lt d) (R.Lt (c+d)) :=
 under_prod hc hd
lemma gt_prod (hc : c ≠ 0) (hd : d ≠ 0) : (R.Gt c).Product (R.Gt d) (R.Gt (c+d)) := by
 unfold Gt
 rw [neg_add]
 exact under_prod (neg_ne_zero.mpr hc) (neg_ne_zero.mpr hd)
lemma le_prod : (R.Le c).Product (R.Le d) (R.Le (c+d)) := cap_prod
lemma ge_prod : (R.Ge c).Product (R.Ge d) (R.Ge (c+d)) := by
 unfold Ge
 rw [neg_add]
 exact cap_prod
lemma pos_prod : R.Pos.Product R.Pos R.Pos := by
 simpa only [add_zero] using (ge_prod (R := R) (c := 0) (d := 0))
lemma rate_one (R : Stage K) : R.Rate 0 1 := by
 refine ⟨?_, Ceiling.one⟩
 unfold Ge
 rw [neg_zero]
 exact Ceiling.one
lemma Tot.below {f} (h : R.Tot f x) (c) :
  R.Tot (fun i => R.below c (f i)) (R.below c x) :=
 h.cut _ _
lemma Tot.above {f} (h : R.Tot f x) (c) :
  R.Tot (fun i => R.above c (f i)) (R.above c x) :=
 h.cut _ _
lemma below_lt (R : Stage K) (c : ℝ) (x) : R.Lt c (R.below c x) :=
 fun hc => (Normal.below _ _ hc x).eq
lemma above_gt (R : Stage K) (c : ℝ) (x) : R.Gt c (R.above c x) :=
 fun hc => (Normal.below _ _ hc x).eq
lemma slice_below (R : Stage K) (i) (hc : c ≠ 0) :
  Function.Commute (R.slice i) (R.below c) :=
 R.slice_comm _ _ _ (Spectrum.isCell_half _ hc)
lemma slice_above (R : Stage K) (i) (hc : c ≠ 0) :
  Function.Commute (R.slice i) (R.above c) :=
 R.slice_comm _ _ _ (Spectrum.isCell_half _ (neg_ne_zero.mpr hc))
namespace Port.ok
lemma below (h : P x) (hc : c ≠ 0) : P (R.below c x) :=
 h.cut Normal.horiz_pos hc
lemma above (h : P x) (hc : c ≠ 0) : P (R.above c x) :=
 h.cut Normal.horiz_neg (neg_ne_zero.mpr hc)
lemma below_eq (h : R.Lt c x) (hc : c ≠ 0) : R.below c x = x := h hc
lemma above_eq (h : R.Gt c x) (hc : c ≠ 0) : R.above c x = x := h (neg_ne_zero.mpr hc)
lemma above_zero (h : R.Lt c x) (hc : c ≠ 0) : R.above c x = 0 := by
 simpa only [h.below_eq hc,add_eq_left] using R.split hc x
lemma below_zero (h : R.Gt c x) (hc : c ≠ 0) : R.below c x = 0 := by
 simpa only [h.above_eq hc,add_eq_right] using R.split hc x
lemma le (h : R.Lt c x) (hc : c ≠ 0) : R.Le c x :=
 ((under_iff hc).mp h).closure
lemma ge (h : R.Gt c x) (hc : c ≠ 0) : R.Ge c x :=
 ((under_iff (neg_ne_zero.mpr hc)).mp h).closure
lemma lt (h : R.Le c x) (e : c < d) : R.Lt d x :=
 fun hd => (h e hd).eq
lemma gt (h : R.Ge c x) (e : d < c) : R.Gt d x :=
 fun hd => (h (neg_lt_neg e) hd).eq
lemma le_mono (h : R.Le c x) (e : c ≤ d) : R.Le d x := Ceiling.mono h e
lemma ge_mono (h : R.Ge c x) (e : d ≤ c) : R.Ge d x := Ceiling.mono h (neg_le_neg e)
lemma conflict (h : R.Ge c x) (g : R.Le d x) (e : d < c) : x = 0 :=
 Ceiling.zero g h (by linarith only [e])
lemma gap (h : R.Ge c x) (g : R.Le d x) (ne : x ≠ 0) : c ≤ d :=
 le_of_not_gt (fun e => ne (h.conflict g e))
end Port.ok
namespace Rate
lemma unique (h : R.Rate r x) (g : R.Rate s x) (ne : x ≠ 0) : r = s :=
 le_antisymm (h.ge.gap g.le ne) (g.ge.gap h.le ne)
lemma slice (h : R.Rate r x) (i) : R.Rate r (R.slice i x) :=
 ⟨h.ge.slice i,h.le.slice i⟩
lemma high (h : R.Rate r x) (l t) : R.Rate r (R.high l t x) :=
 ⟨h.ge.high (ge_all l) _,h.le.high (le_all l) _⟩
lemma mul (h : R.Rate r x) (g : R.Rate s y) : R.Rate (r+s) (x*y) :=
 ⟨ge_prod h.ge g.ge, le_prod h.le g.le⟩
end Rate
lemma At.ge (h : R.At i r) (x : R.A) : R.Ge r (R.slice i x) := (h x).ge
lemma At.le (h : R.At i r) (x : R.A) : R.Le r (R.slice i x) := (h x).le
lemma locate
  (hl : ∀ c, (∀ x, R.Le c (R.slice i x)) → a ≤ c)
  (hh : ∀ c, (∀ x, R.Ge c (R.slice i x)) → c ≤ b) :
  ∃ r, a ≤ r ∧ r ≤ b ∧ R.At i r := by
 let S := {c | ∀ x, R.Le c (R.slice i x)}
 have alt (c : ℝ) (hc : c ≠ 0) : c ∈ S ∨ ∀ x, R.Ge c (R.slice i x) := by
  rcases R.decides i c hc with g|g
  · exact Or.inl (fun x => (g x).closure)
  · exact Or.inr (fun x => (g x).closure)
 have hne : S.Nonempty := by
  let c := |b|+1
  have h : b < c := by dsimp [c]; linarith only [le_abs_self b]
  exact ⟨c, (alt c (by dsimp [c]; positivity)).resolve_right (fun g => h.not_ge (hh c g))⟩
 let r := sInf S
 have hb : BddBelow S := ⟨a,fun c => hl c⟩
 have le (x) : R.Le r (R.slice i x) := by
  intro d hd hd0
  obtain ⟨c,hc,hcd⟩ := exists_lt_of_csInf_lt hne hd
  exact hc x hcd hd0
 have ge (x) : R.Ge r (R.slice i x) := by
  intro d hd hd0
  obtain ⟨c,hc,hcr,hc0⟩ := nonzero_between (show -d < r by linarith only [hd])
  have := (alt c hc0).resolve_left (fun h => hcr.not_ge (csInf_le hb h))
  exact this x (by linarith only [hc] : -c < d) hd0
 exact ⟨r,hl r le,hh r ge,fun x => ⟨ge x,le x⟩⟩
lemma bounded_slice (hl : R.Ge a (R.slice i x)) (hh : R.Le b (R.slice i x))
  (ne : R.slice i x ≠ 0) : ∃ r, a ≤ r ∧ r ≤ b ∧ R.At i r :=
 locate (fun _ h => hl.gap (h x) ne) (fun _ h => (h x).gap hh ne)
def slab (R : Stage K) (a b : ℝ) : R.A →ₗ[K] R.A :=
 (R.above a).comp (R.below b)
lemma slab_gt (R : Stage K) (a b) (x) : R.Gt a (R.slab a b x) :=
 R.above_gt _ _
lemma slab_lt (R : Stage K) (ha : a ≠ 0) (b) (x) : R.Lt b (R.slab a b x) :=
 (R.below_lt _ _).above ha
lemma slice_slab (R : Stage K) (i) (ha : a ≠ 0) (hb : b ≠ 0) :
  Function.Commute (R.slice i) (R.slab a b) :=
 (R.slice_above i ha).comp_right (R.slice_below i hb)
lemma Rate.slab_eq (h : R.Rate r x) (ha : a ≠ 0) (hb : b ≠ 0) (l : a < r) (u : r < b) :
  R.slab a b x = x := by
 unfold Stage.slab
 rw [LinearMap.comp_apply,(h.le.lt u).below_eq hb,(h.ge.gt l).above_eq ha]
lemma Port.ok.slab (h : P x) (ha : a ≠ 0) (hb : b ≠ 0) :
  P (R.slab a b x) :=
 (h.below hb).above ha
lemma Port.ok.of_slab (h : P (R.slab a b x)) (ha : a ≠ 0) (hb : b ≠ 0)
  (l : a < r) (u : r < b) (hi : R.At i r) : P (R.slice i x) := by
 have := h.slice i
 rw [R.slice_slab i ha hb x,(hi x).slab_eq ha hb l u] at this
 exact this
lemma Port.slab (P : R.Port) (ha : a ≠ 0) (hb : b ≠ 0)
   (h : ∀ i r, a ≤ r → r ≤ b → R.At i r → P (R.slice i x)) :
   P (R.slab a b x) := by
 apply P.of_slice
 intro i
 by_cases hz : R.slice i (R.slab a b x) = 0
 · rw [hz]; exact P.zero
 obtain ⟨r,l,u,hr⟩ := bounded_slice
   (((R.slab_gt a b x).ge ha).slice i)
   (((R.slab_lt ha b x).le hb).slice i) hz
 rw [R.slice_slab i ha hb x]
 exact (h i r l u hr).slab ha hb
structure Point (R : Stage K) where
 i : R.I
 r : ℝ
 pos : 0 < r
 loc : R.At i r
abbrev Point.e (p : R.Point) := R.slice p.i
lemma Point.one (p : R.Point) : p.e 1 = 0 :=
 (p.loc 1).ge.conflict ((R.rate_one.slice p.i).le) p.pos
namespace Port
def On (P : R.Port) (x : R.A) :=
 ∀ p : R.Point, P (p.e x)
namespace On
lemma slab (h : P.On x) (ha : 0 < a) (hb : 0 < b) :
  P (R.slab a b x) :=
 P.slab ha.ne' hb.ne' (fun i r l _ hr => h ⟨i,r,ha.trans_le l,hr⟩)
lemma zero : P.On 0 := by intro p; rw [map_zero]; exact P.zero
lemma one : P.On 1 := by intro p; rw [p.one]; exact P.zero
lemma add (h : P.On x) (g : P.On y) : P.On (x+y) := by
 intro p; rw [map_add]; exact (h p).add (g p)
lemma neg (h : P.On x) : P.On (-x) := by
 intro p; rw [map_neg]; exact (h p).neg
lemma sub (h : P.On x) (g : P.On y) : P.On (x-y) := by
 intro p; rw [map_sub]; exact (h p).sub (g p)
lemma sum {J : Type*} {f : J → R.A} {s : Finset J} (h : ∀ j ∈ s, P.On (f j)) :
  P.On (∑ j ∈ s, f j) := by
 intro p; rw [map_sum]; exact P.sum (fun j hj => h j hj p)
lemma smul (h : P.On x) (hp : P.Scalar) (s : K) : P.On (s • x) := by
 intro p; rw [map_smul]; exact hp (h p) s
end On
lemma ok.on (h : P x) : P.On x := fun _ => h.slice _
lemma on_of_slab (h : ∀ a b, 0 < a → a < b → P (R.slab a b x)) :
  P.On x := by
 intro p
 obtain ⟨a,ha,l⟩ := exists_between p.pos
 obtain ⟨b,u⟩ := exists_gt p.r
 exact (h a b ha (l.trans u)).of_slab ha.ne' (p.pos.trans u).ne' l u p.loc
end Port
variable {l m : Line}
def Mark (R : Stage K) (l : Line) (a : ℝ) :=
 R.cap (l.tilt R.T 0) (-a)
lemma mark_safe (e : l.Compatible m) : (R.Mark l a).Safe m :=
 cap_safe (fun _ => e.symm.tilt _ _ _)
lemma mark_scalar : (R.Mark l a).Scalar := cap_scalar
lemma mark_prod :
  (R.Mark l a).Product (R.Mark l b) (R.Mark l (a+b)) := by
 unfold Mark; rw [neg_add]; exact cap_prod
lemma Port.ok.lower (h : R.Mark l b x) (e : a ≤ b) : R.Mark l a x :=
 Ceiling.mono h (neg_le_neg e)
lemma Port.ok.fork (h : R.Mark l a x) (e : l.Fork m) : R.Mark m a x :=
 Ceiling.cross h (e.site _ _)
lemma Port.ok.clash (h : R.Mark l a x) (g : R.Mark (-l) b x) (e : 0 < a+b) : x = 0 := by
 have eq := (l.flip R.T 0).1
 rw [neg_zero] at eq
 exact Ceiling.zero h (Ceiling.cross g eq) (by linarith only [e])
lemma Rate.untilt (h : R.Rate r x) (g : Ceiling (l.tilt R.T t) R.p 0 x) :
  R.Mark l (t*r) x := by
 have := g.tilt h.le h.ge 0
 rw [zero_sub,neg_mul,zero_add] at this
 exact this
lemma Rate.mark_high (h : R.Rate r x) (l t) :
  R.Mark l (t*r) (R.high l t x) :=
 (h.high _ _).untilt (R.high_bound ..)
lemma Rate.high_eq (h : R.Rate r x) (g : R.Mark l a x) (e : t*r < a) :
  R.high l t x = x := by
 have g' := g.high (mark_safe ((Line.Compatible.refl l).neg.symm)) (-t)
 have z := g'.clash (h.mark_high _ _) (by linarith only [e])
 simpa only [z,add_zero] using R.high_split l t x
lemma Rate.high_zero (h : R.Rate r x) (g : R.Mark (-l) b x) (e : -b < t*r) :
  R.high l t x = 0 :=
 (h.mark_high _ _).clash (g.high (mark_safe ((Line.Compatible.refl l).neg)) _) (by linarith only [e])
end Stage
end OAI.NumberTheory.RankCircuits.Sharp
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Virtual
open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)
variable {S : Scene} {L : Type} [NormedField L]
universe u
structure Room (S : Scene) (L : Type) (A : Type u) [NormedField L]
  [SeminormedCommRing A] [NormedAlgebra L A] where
 act : Action S L A
 contraction (F : Frame S) {U : Set F.M} (h : IsCell U) (a : A) : ‖act.e F U a‖ ≤ ‖a‖
 unit : ‖(1 : A)‖ ≤ 1
 power (a : A) (n : ℕ) (hn : 0 < n) : ‖a ^ n‖ = ‖a‖ ^ n
 ultra (a b : A) : ‖a+b‖ ≤ max ‖a‖ ‖b‖
namespace Room
open UniformSpace Completion
variable {A : Type u} [SeminormedCommRing A] [NormedAlgebra L A]
 (P : Room S L A) {F : Frame S} {U : Set F.M}
def cut (F : Frame S) (U : Set F.M) : Completion A →L[L] Completion A :=
 if h : IsCell U then
  ((P.act.e F U).mkContinuous 1 (fun a => by rw [one_mul]; exact P.contraction F h a)).completion
 else 0
lemma cut_coe (h : IsCell U) (a : A) :
  P.cut F U a = ↑(P.act.e F U a) := by
 rw [cut, dite_eq_left h, ContinuousLinearMap.completion_apply_coe]
 rfl
lemma cut_univ (F : Frame S) (a : Completion A) : P.cut F univ a = a := by
 refine induction_on a (isClosed_eq (by fun_prop) (by fun_prop)) ?_
 intro a; rw [P.cut_coe .univ, P.act.univ]
lemma cut_empty (F : Frame S) (a : Completion A) : P.cut F ∅ a = 0 := by
 refine induction_on a (isClosed_eq (by fun_prop) (by fun_prop)) ?_
 intro a; rw [P.cut_coe .empty, P.act.empty, coe_zero]
lemma cut_add {x b} (h : IsCut U x b) (a) :
  P.cut F (U ∩ half x b) a + P.cut F (U ∩ half (-x) (-b)) a = P.cut F U a := by
 refine induction_on a (isClosed_eq (by fun_prop) (by fun_prop)) ?_
 intro a; rw [P.cut_coe h.left,P.cut_coe h.flip.left, P.cut_coe h.cell, ← coe_add, P.act.cut F h]
lemma cut_inter {V} (h : IsCell U) (g : IsCell V) (a) :
  P.cut F U (P.cut F V a) = P.cut F (U ∩ V) a := by
 refine induction_on a (isClosed_eq (by fun_prop) (by fun_prop)) ?_
 intro a; rw [P.cut_coe g,P.cut_coe h, P.cut_coe (h.inter g), P.act.inter F h g]
open scoped Pointwise in
lemma cut_mul {V W} (h : IsCell U) (g : IsCell V) (i : IsCell W) (j : U + V ⊆ W) (a b) :
  P.cut F W (P.cut F U a * P.cut F V b) = P.cut F U a * P.cut F V b := by
 refine induction_on₂ a b (isClosed_eq (by fun_prop) (by fun_prop)) ?_
 intro a b
 rw [P.cut_coe h, P.cut_coe g, ← coe_mul, P.cut_coe i, P.act.mul F h g i j
  (P.act.idempotent F h a) (P.act.idempotent F g b)]
lemma cut_cross {G V} (h : Tandem false F G U V) (a) :
  P.cut G V (P.cut F U a) = P.cut F U a := by
 refine induction_on a (isClosed_eq (by fun_prop) (by fun_prop)) ?_
 intro a
 rw [P.cut_coe h.cell, P.cut_coe h.symm.cell, P.act.cross h (P.act.idempotent F h.cell a)]
def action : Action S L (Completion A) where
 e F U := (P.cut F U).toLinearMap
 univ := P.cut_univ
 empty := P.cut_empty
 cut _ _ _ _ h a := P.cut_add h a
 inter _ _ _ h g a := P.cut_inter h g a
 one F U h g := by
  change P.cut F U _ = _
  rw [← coe_one, P.cut_coe h, P.act.one F h g]
 one_zero F U h g := by
  change P.cut F U _ = _
  rw [← coe_one, P.cut_coe h, P.act.one_zero F h g, coe_zero]
 mul _ _ _ _ h g i j _ _ ha hb := by rw [← ha, ← hb]; exact P.cut_mul h g i j _ _
 cross h _ ha := by rw [← ha]; exact P.cut_cross h _
include P in
lemma ultra_complete (a b : Completion A) : ‖a+b‖ ≤ max ‖a‖ ‖b‖ := by
 refine induction_on₂ a b (isClosed_le (by fun_prop) (by fun_prop)) ?_
 intro a b; rw [← coe_add, norm_coe,norm_coe,norm_coe]; exact P.ultra a b
include P in
lemma power_complete (a : Completion A) (n : ℕ) (hn : 0 < n) : ‖a ^ n‖ = ‖a‖ ^ n := by
 refine induction_on a (isClosed_eq (by fun_prop) (by fun_prop)) ?_
 intro a
 have h : ((a^n:A):Completion A) = (a:Completion A)^n := map_pow coeRingHom a n
 rw [← h,norm_coe,norm_coe,P.power a n hn]
lemma norm_cut (h : IsCell U) (a : Completion A) : ‖P.cut F U a‖ ≤ ‖a‖ := by
 refine induction_on a (isClosed_le (by fun_prop) (by fun_prop)) ?_
 intro a; rw [P.cut_coe h,norm_coe,norm_coe]; exact P.contraction F h a
def model : Model S L where
 A := Completion A
 ultra := ⟨by
  intro a b c
  rw [dist_eq_norm,dist_eq_norm,dist_eq_norm]
  simpa using P.ultra_complete (a-b) (b-c)⟩
 unit := by rw [← coe_one,norm_coe]; exact P.unit
 power := P.power_complete
 act := P.action
 contraction _ _ h a := P.norm_cut h a
variable {α : Type} (x : (α → L) →ₐ[L] A)
def eval : Word S L α → A
| .leaf f => x f
| .add v w => eval v + eval w
| .mul v w => eval v * eval w
| .cut F U _ w => P.act.e F U (eval w)
theorem realizes
  (hx : ∀ f c, 0 ≤ c → (∀ i, ‖f i‖ ≤ c) → ‖x f‖ ≤ c) :
  Realizable.{u} (fun w => ‖P.eval x w‖) := by
 let i : A →ₐ[L] Completion A :=
  { coeRingHom with commutes' := fun r => (algebraMap_def _ _ r).symm }
 let y : P.model.Symbol α :=
  ⟨i.comp x, fun f c hc hf => (norm_coe (x f)).le.trans (hx f c hc hf)⟩
 have h (w : Word S L α) : y.eval w = ((P.eval x w): Completion A) := by
  induction w with
  | leaf => rfl
  | add _ _ hv hw => rw [Model.Symbol.eval,hv,hw,eval,coe_add]; rfl
  | mul _ _ hv hw => rw [Model.Symbol.eval,hv,hw,eval,coe_mul]; rfl
  | cut _ _ hU _ hw => rw [Model.Symbol.eval,hw,eval]; exact P.cut_coe hU _
 exact ⟨_,y,fun w => by rw [h]; exact norm_coe _⟩
end Room
end OAI.NumberTheory.RankCircuits.Virtual
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Spectrum
open Set
open scoped Pointwise
section
variable {E : Type} {U V : Set (FloorSpace E)}
lemma HBd.mono (hU : HBd U) (h : V ⊆ U) : HBd V :=
 let ⟨a,b,g⟩ := hU; ⟨a,b,h.trans g⟩
lemma PosBand.mono (hU : PosBand U) (h : V ⊆ U) : PosBand V :=
 let ⟨a,b,ha,g⟩ := hU; ⟨a,b,ha,h.trans g⟩
lemma PosBand.fst_pos (hU : PosBand U) {q} (hq : q ∈ U) : 0 < q.fst :=
 let ⟨_,_,ha,g⟩ := hU; ha.trans (g hq).1
variable [NormedAddCommGroup E]
lemma PosBand.zero_notMem (hU : PosBand U) : 0 ∉ U := fun h => lt_irrefl 0 (hU.fst_pos h)
variable [InnerProductSpace ℝ E]
lemma HBd.smul (hU : HBd U) {t : ℝ} (ht : 0 < t) : HBd (t • U) := by
 obtain ⟨a,b,h⟩ := hU
 refine ⟨t*a,t*b,?_⟩
 rintro _ ⟨q,hq,rfl⟩
 exact ⟨mul_lt_mul_of_pos_left (h hq).1 ht, mul_lt_mul_of_pos_left (h hq).2 ht⟩
end
variable {S : Scene}
namespace Frame
variable (F : Frame S)
def below (a : ℝ) : Set F.M := {q | q.fst < a}
def above (a : ℝ) : Set F.M := {q | a < q.fst}
lemma below_eq (a : ℝ) : F.below a = half F.H a := by ext; rw [mem_half,F.inner_H]; rfl
lemma above_eq (a : ℝ) : F.above a = half (-F.H) (-a) := by ext; rw [mem_half,inner_neg_left,F.inner_H,neg_lt_neg_iff]; rfl
lemma below_cell {a : ℝ} (ha : a ≠ 0) : IsCell (F.below a) :=
 F.below_eq a ▸ isCell_half _ ha
lemma above_cell {a : ℝ} (ha : a ≠ 0) : IsCell (F.above a) :=
 F.above_eq a ▸ isCell_half _ (neg_ne_zero.mpr ha)
lemma strip_cell {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
 IsCell (strip a b : Set F.M) := (F.above_cell ha).inter (F.below_cell hb)
end Frame
lemma exists_level {a b : ℝ} (h : a < b) : ∃ c ≠ 0, a < c ∧ c < b := by
 obtain ⟨c,hc,hc'⟩ := exists_between h
 by_cases h : c = 0
 · subst c
   obtain ⟨d,g,g'⟩ := exists_between hc
   exact ⟨d,g'.ne,g,g'.trans hc'⟩
 · exact ⟨c,h,hc,hc'⟩
namespace Action
variable {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
 (p : Action S K A) (F : Frame S) {U V : Set F.M} {x y : A}
 {a b ε : ℝ}
lemma e_subset (hU : IsCell U) (hV : IsCell V) (h : U ⊆ V) (x) :
 p.e F U (p.e F V x) = p.e F U x := by rw [p.inter F hU hV, inter_eq_left.mpr h]
lemma support_mono (hU : IsCell U) (hV : IsCell V) (h : U ⊆ V)
  (hx : p.e F U x = x) : p.e F V x = x := by
 rw [← hx,p.inter F hV hU,inter_eq_right.mpr h]
lemma project_support (hU : IsCell U) (hV : IsCell V) (hx : p.e F U x = x) :
  p.e F U (p.e F V x) = p.e F V x := by
 rw [p.inter F hU hV, inter_comm, ← p.inter F hV hU, hx]
lemma hcut (hU : IsCell U) (ha : a ≠ 0) (x) :
  p.e F (U ∩ F.below a) x + p.e F (U ∩ F.above a) x = p.e F U x := by
 rw [F.above_eq,F.below_eq]
 exact p.cut F ⟨hU,F.H_ne_zero,fun _ => ha⟩ x
lemma hsplit (ha : a ≠ 0) (x) : p.e F (F.below a) x + p.e F (F.above a) x = x := by
 simpa [p.univ] using p.hcut F IsCell.univ ha x
def Forward (x : A) : Prop := ∀ a < 0, p.e F (F.above a) x = x
variable {p F}
lemma Forward.add (hx : p.Forward F x) (hy : p.Forward F y) : p.Forward F (x+y) := by
 intro a ha; rw [map_add,hx a ha,hy a ha]
lemma Forward.project (hx : p.Forward F x) (hU : IsCell U) :
  p.Forward F (p.e F U x) :=
 fun a ha => p.project_support F (F.above_cell ha.ne) hU (hx a ha)
lemma Forward.mul (hx : p.Forward F x) (hy : p.Forward F y) : p.Forward F (x*y) := by
 intro a ha
 have g : a/2 < 0 := by linarith
 apply p.mul F (F.above_cell g.ne) (F.above_cell g.ne) (F.above_cell ha.ne)
  _ (hx _ g) (hy _ g)
 rintro _ ⟨q,hq,r,hr,rfl⟩
 change a < q.fst + r.fst
 simpa using add_lt_add (show a/2 < q.fst from hq) (show a/2 < r.fst from hr)
lemma forward_pos (hU : IsCell U) (h : PosBand U) (hx : p.e F U x = x) :
  p.Forward F x :=
 fun _ ha => p.support_mono F hU (F.above_cell ha.ne) (fun _ g => ha.trans (h.fst_pos g)) hx
lemma trunc_left (hy : p.Forward F y) (hU : IsCell U) (ha : 0 < a) (h : U ⊆ F.below a)
  (hb : a < b) :
  p.e F U (p.e F (F.below b) x * y) = p.e F U (x*y) := by
 have gd : a-b < 0 := sub_neg.mpr hb
 have gb := (ha.trans hb).ne'
 have eq : p.e F U (p.e F (F.above b) x * y) = 0 := by
  apply p.disjoint_range F hU (F.above_cell ha.ne')
   (disjoint_left.mpr fun q hq => (show q.fst < a from h hq).not_gt)
  apply p.mul F (F.above_cell gb) (F.above_cell gd.ne) (F.above_cell ha.ne')
   _ (p.idempotent F (F.above_cell gb) _) (hy _ gd)
  rintro _ ⟨q,hq,r,hr,rfl⟩
  change a < q.fst + r.fst
  simpa using add_lt_add (show b < q.fst from hq) (show a-b < r.fst from hr)
 conv => rhs; rw [← p.hsplit F gb x,add_mul,map_add,eq,add_zero]
variable (p F)
lemma mesh (hU : IsCell U) (hb : HBd U) (x : A) (hε : 0 < ε)
  (P : A → Prop) (P0 : P 0) (add : ∀ x y, P x → P y → P (x+y))
  (thin : ∀ (V : Set F.M), IsCell V → V ⊆ U → V.Nonempty →
    ∀ c : ℝ, (∀ q ∈ V, |q.fst-c| < ε) → P (p.e F V x)) :
  P (p.e F U x) := by
 obtain ⟨a,b,h⟩ := hb
 suffices aux : ∀ (n : ℕ) (V : Set F.M), IsCell V → V ⊆ U →
    ∀ a, V ⊆ strip a b → b-a < (n:ℝ)*ε → P (p.e F V x) by
  obtain ⟨n,hn⟩ := exists_nat_gt ((b-a)/ε)
  exact aux n U hU Subset.rfl a h ((div_lt_iff₀ hε).mp hn)
 intro n
 induction n with
 | zero =>
  intro V _ _ c g h
  push_cast at h
  rw [show V = ∅ from not_nonempty_iff_eq_empty.mp (by
    rintro ⟨q,hq⟩; linarith [(g hq).1,(g hq).2]), p.empty]
  exact P0
 | succ n ih =>
  intro V hV hVU a g h
  obtain ⟨c,hc,c1,c2⟩ := exists_level (show a+ε < a+2*ε by linarith)
  rw [← p.hcut F hV hc]
  apply add
  · rcases (V ∩ F.below c).eq_empty_or_nonempty with e|e
    · rwa [e,p.empty]
    apply thin _ (hV.inter (F.below_cell hc)) (inter_subset_left.trans hVU) e (a+ε)
    rintro q ⟨qv,qc⟩
    rw [abs_lt]
    change q.fst < c at qc
    constructor <;> linarith [(g qv).1]
  · apply ih _ (hV.inter (F.above_cell hc)) (inter_subset_left.trans hVU) c
      (fun _ hq => ⟨hq.2,(g hq.1).2⟩)
    push_cast at h
    linarith
lemma mesh_mul (hx : p.Forward F x) (hy : p.Forward F y)
   (hU : IsCell U) (hb : HBd U) (hε : 0 < ε)
   (P : A → Prop) (P0 : P 0) (add : ∀ x y, P x → P y → P (x+y))
   (thin : ∀ (V W : Set F.M), IsCell V → IsCell W → HBd V → HBd W →
    ∀ c d : ℝ, (∀ q ∈ V, |q.fst-c| < ε) → (∀ q ∈ W, |q.fst-d| < ε) →
    (∃ q ∈ U, |q.fst-(c+d)| < ε) → P (p.e F U (p.e F V x * p.e F W y))) :
   P (p.e F U (x*y)) := by
 obtain ⟨a,ha⟩ : ∃ a > 0, U ⊆ F.below a := by
   obtain ⟨_,b,h⟩ := hb
   exact ⟨max 1 b, lt_of_lt_of_le one_pos (le_max_left 1 b),
    fun _ g => (h g).2.trans_le (le_max_right 1 b)⟩
 obtain ⟨ha,h⟩ := ha
 obtain ⟨b,gb⟩ := exists_gt a
 have bh := (ha.trans gb).ne'
 rw [← trunc_left hy hU ha h gb,mul_comm,
   ← trunc_left (hx.project (F.below_cell bh)) hU ha h gb,mul_comm,
   ← hx (-1) (by norm_num),← hy (-1) (by norm_num)]
 have mn : (-1 : ℝ) ≠ 0 := by norm_num
 rw [p.inter F (F.below_cell bh) (F.above_cell mn),p.inter F (F.below_cell bh) (F.above_cell mn),
   inter_comm]
 have hS : HBd (strip (-1) b : Set F.M) := ⟨_,_,Subset.rfl⟩
 have t : 0 < ε/4 := by positivity
 refine p.mesh F (F.strip_cell mn bh) hS x t (fun z =>
   P (p.e F U (z * p.e F (strip (-1) b) y))) (by simpa)
   (by intros; rw [add_mul,map_add]; exact add _ _ (by assumption) (by assumption)) ?_
 intro V hV v _ c hc
 refine p.mesh F (F.strip_cell mn bh) hS y t (fun z =>
   P (p.e F U (p.e F V x * z))) (by simpa)
   (by intros; rw [mul_add,map_add]; exact add _ _ (by assumption) (by assumption)) ?_
 intro W hW w _ d hd
 obtain ⟨l,hl,hl1,hl2⟩ := exists_level (show c+d-ε < c+d-ε/2 by linarith)
 obtain ⟨r,hr,hr1,hr2⟩ := exists_level (show c+d+ε/2 < c+d+ε by linarith)
 by_cases g : Disjoint U (strip l r)
 · have m : V + W ⊆ strip l r := by
    rintro _ ⟨q,hq,s,hs,rfl⟩
    change q.fst + s.fst ∈ Ioo l r
    constructor <;> linarith [abs_lt.mp (hc _ hq),abs_lt.mp (hd _ hs)]
   have hs := F.strip_cell hl hr
   rwa [p.disjoint_range F hU hs g (p.mul F hV hW hs m (p.idempotent F hV x)
    (p.idempotent F hW y))]
 · obtain ⟨q,hq,hs⟩ := not_disjoint_iff.mp g
   have t' : ε/4 < ε := by linarith
   refine thin _ _ hV hW (hS.mono v) (hS.mono w) c d (fun q h => (hc q h).trans t')
    (fun q h => (hd q h).trans t') ⟨q,hq,abs_lt.mpr ?_⟩
   constructor <;> linarith [hs.1,hs.2]
end Action
lemma mul_cont (d : ℝ) {t : ℝ} (ht : 0 < t) :
  ∃ ε > 0, ∀ a b : ℝ, |a-b| < ε → |a*d-b*d| < t := by
 have h : 0 < |d| + 1 := by positivity
 refine ⟨t / (|d|+1), by positivity, fun a b g => ?_⟩
 rw [← sub_mul, abs_mul]
 exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
  (abs_nonneg _)) ((lt_div_iff₀ h).mp g)
end OAI.NumberTheory.RankCircuits.Spectrum
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Spectrum
open scoped Pointwise
open Set
variable {S : Scene} {p : Nat.Primes} {α β : Type}
lemma PosBand.smul {F : Frame S} {U : Set F.M} (h : PosBand U) {t : ℝ}
  (ht : 0 < t) : PosBand (t • U) := by
 obtain ⟨a,b,ha,hb⟩ := h
 refine ⟨t*a,t*b,mul_pos ht ha, ?_⟩
 rintro _ ⟨q,hq,rfl⟩
 exact ⟨mul_lt_mul_of_pos_left (hb hq).1 ht,
  mul_lt_mul_of_pos_left (hb hq).2 ht⟩
lemma PosBand.window {F : Frame S} {U : Set F.M} (h : PosBand U) (hu : IsCell U) :
  F.Window U := by
 obtain ⟨a,b,ha,hb⟩ := h
 exact ⟨hu, ⟨a, max (a+1) b, ha,
  lt_of_lt_of_le (by linarith) (le_max_left _ _)⟩,
  fun _ hx => ⟨(hb hx).1,lt_of_lt_of_le (hb hx).2 (le_max_right _ _)⟩⟩
namespace WLabel
variable (p : Nat.Primes)
private def con (c : Cp p) : Word S (Cp p) α := .leaf fun _ => c
private def power (w : Word S (Cp p) α) : ℕ → Word S (Cp p) α
 | 0 => con p 1
 | n+1 => .mul (power w n) w
private lemma eval_con (X : World S p α) (c) :
  X.x.eval (con p c) = algebraMap (Cp p) X.M.A c :=
 X.x.val.commutes c
private lemma eval_power (X : World S p α) (w) (n : ℕ) :
  X.x.eval (power p w n) = X.x.eval w ^ n := by
 induction n <;> simp_all [power,pow_succ,Model.Symbol.eval, eval_con]
def sensorWord (F : Frame S) (U : Set F.M) (h : IsCell U) :
  ℕ → ℤ → Word S (Cp p) (Ainf p)
 | 0, j => .cut F (((p.val : ℝ)^j) • U)
   (h.smul (Model.scale_pos p j)) (.leaf (W.ghost j))
 | n+1, j => .mul (con p (p.val : Cp p)⁻¹)
   (.add (sensorWord F U h n j)
    (.mul (con p (-1)) (power p (sensorWord F U h n (j + -1)) p.val)))
lemma eval_word (X : World S p (Ainf p)) (F : Frame S) (U : Set F.M) (h : IsCell U)
  (n : ℕ) (j : ℤ) :
  X.x.eval (sensorWord p F U h n j) =
   W.ghost j (W.D^[n] (X.proj F U id)) := by
 induction n generalizing j with
 | zero =>
  simp [sensorWord,Model.Symbol.eval,World.proj, X.M.ghost_e F h, X.x.ghost_wval]
 | succ n ih =>
  simp [sensorWord,Model.Symbol.eval,eval_con,eval_power,ih,Function.iterate_succ_apply']
  rw [W.ghost_eq _ (W.D _),W.seq_D,W.ghost_eq,W.ghost_eq]
  simp [W.delta, W.shift,Algebra.smul_def,sub_eq_add_neg]
variable (l : WLabel S)
def Ready (j : ℤ) (h d : ℝ) :=
 ∀ q ∈ l.U, (p.val : ℝ)^j * (h + q.fst * d) ≤ Real.log p.val
variable {p}
def test (f : α → Ainf p) (j : ℤ) (c h d : ℝ) (n : ℕ) :
  ATest S (Cp p) α where
 F := l.F
 U := ((p.val : ℝ)^j) • l.U
 window := (l.pos.smul (Model.scale_pos p j)).window (l.cell.smul (Model.scale_pos p j))
 center := c
 word := (sensorWord p l.F l.U l.cell n j).map f
 h := (p.val : ℝ)^j * h
 d := d
def compile (f : α → Ainf p) (j : ℤ) (c h d : ℝ) : Multiset (ATest S (Cp p) α) :=
 (Multiset.range l.k).map (l.test f j c h d)
variable (f : α → Ainf p) (j : ℤ) (c h d : ℝ)
lemma mem_compile (t) : t ∈ l.compile f j c h d ↔ ∃ n < l.k, t = l.test f j c h d n := by
 simp [compile,eq_comm]
lemma compile_pull (x : β → α) :
  (l.compile f j c h d).map (ATest.pull x) = l.compile (f ∘ x) j c h d := by
 unfold compile
 rw [Multiset.map_map]
 congr 1
 ext n
 simp [ATest.pull,test,Word.map_map]
lemma compile_shift (a : ℝ) :
  (l.compile f j c h d).map (ATest.shift a) = l.compile f j (c+a) h d := by
 unfold compile
 rw [Multiset.map_map]
 rfl
lemma compile_held {K : Type} [Field K] (C : Config S K α)
  (hf : C.Holds (S.core c) f) :
  ∀ t ∈ l.compile f j c h d, t.Held C := by
 intro t ht
 obtain ⟨n,_,rfl⟩ := (mem_compile ..).mp ht
 simp only [test,ATest.Held,Word.all_map]
 exact Word.all_of_forall (fun g _ _ h => congrArg g (hf h)) _
lemma compile_mix (t h₀ h₁ d₀ d₁ : ℝ) :
  ATest.Mix t (l.compile f j c h₀ d₀) (l.compile f j c h₁ d₁)
   (l.compile f j c ((1-t)*h₀+t*h₁) ((1-t)*d₀+t*d₁)) := by
 unfold compile
 generalize Multiset.range l.k = ns
 induction ns using Multiset.induction_on with
 | empty => simpa using ATest.Mix.refl _
 | @cons n ns ih =>
  simp only [Multiset.map_add, Multiset.map_singleton, ← Multiset.singleton_add]
  refine ATest.Mix.add ?_ ih
  unfold test
  rw [show (p.val : ℝ)^j * ((1-t)*h₀+t*h₁) =
   (1-t)*((p.val : ℝ)^j*h₀)+t*((p.val : ℝ)^j*h₁) by ring]
  exact .test
open Filter Topology
lemma eventually_ready (p : Nat.Primes) (l : WLabel S) (h d : ℝ) :
   ∀ᶠ j in atBot, l.Ready p j h d := by
 obtain ⟨a,b,_,hb⟩ := l.pos
 have hp : 1 < (p.val : ℝ) := by exact_mod_cast p.property.one_lt
 have g : Tendsto (fun j : ℤ => (p.val : ℝ)^j) atBot (𝓝 0) := by
   simp_rw [← Real.rpow_intCast]
   exact (tendsto_rpow_atBot_of_base_gt_one _ hp).comp (tendsto_intCast_atBot_iff.mpr tendsto_id)
 have e (x : ℝ) : ∀ᶠ j : ℤ in atBot, (p.val : ℝ)^j * (h + x*d) ≤ Real.log p.val :=
   (g.mul_const (h+x*d)).eventually (ge_mem_nhds (by simpa using Real.log_pos hp))
 filter_upwards [e a,e b] with j ja jb
 intro q hq
 rcases le_total d 0 with hd|hd
 · apply le_trans _ ja
   gcongr 2
   exact mul_le_mul_of_nonpos_right (hb hq).1.le hd
 · apply le_trans _ jb
   gcongr
   exact (hb hq).2.le
end WLabel
end OAI.NumberTheory.RankCircuits.Spectrum
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
section
open OAI.NumberTheory.RankCircuits.NSA.ShelfModel
universe w₁ w₂
private structure CapturePack (Γ: Type w₁) where
 data: Env Γ
 holds: (j: Stage) → (Sample → Γ) → Prop
 valid: ∃ j s,Models j data s ∧ holds j s
 move: ∀ {j s},holds j s → ∀ r: Reidx j,holds r.stage (fun i => s (r i))
private abbrev wdBase: CapturePack Unit where
 data:= empty
 holds _ _:= True
 valid:= ⟨.first,_,models_empty,trivial⟩
 move _ _:= trivial
private noncomputable abbrev wdPush {Γ: Type w₁} (b: CapturePack Γ) (F: Γ → Type w₂)
  {I: Obj.{w₂}} (x: I)
  (hr: ∀ j s,b.holds j s → Rep j I (fun i => F (s i)) := by
    intro j s h
    try casesm* _ ∧ _
    solve_by_elim (maxDepth:= 32) [rep_std,rep_readType,models_push,models_empty,rep_read]) :
  CapturePack (Sigma F) where
 data:= push _ F _ b.data x
 holds j u:= b.holds j (fun i => (u i).1) ∧ Rep j x (fun i => (u i).2)
 valid:= by
  obtain ⟨j,s,m,h⟩ := b.valid
  obtain ⟨r,y,k⟩ := (hr j s h).exists_rep x
  exact ⟨_,_,models_push _ _ _ _ _ _ _ (m.reidx r) k,b.move h r,k⟩
 move h r:= ⟨b.move h.1 r,h.2.reidx r⟩
private noncomputable abbrev wdRead {Γ: Type w₁} (b: CapturePack Γ) (F: Γ → Type w₂)
 (f: ∀ u,F u) {I: Obj.{w₂}}
 (hr: ∀ j s,b.holds j s → Rep j I (fun i => F (s i)) := by
  intro j s h
  try casesm* _ ∧ _
  solve_by_elim (maxDepth:= 32) [rep_std,rep_readType,models_push,models_empty,rep_read]) :
 I:= read _ F f b.data I (by
  obtain ⟨j,s,m,h⟩ := b.valid
  exact fits _ _ _ _ _ _ m (hr j s h))
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.Curve.Bundle
open NSA Growth HX HX.Obj
open scoped HX.Sizes
variable {G g: Scale} {κC: HX.Sig G} {C: HX G κC} {κH: HX.Sig G} {H: HX G κH} {t: Roof G} {W: Curve C H t}
variable [C.Compact]
variable {X Y: C.Obj} {X' Y' : HPrime → H.Obj} (a: W.Bundle X X') (b: W.Bundle Y Y')
private lemma change25 {a b:G.R} (e:g≤G) :
  Grow (G.res g.v) a b ↔ Grow g.v a.val b.val:=by
 have q: AlmostEq g.v g.v (G.res g.v).val:=Scale.Tiny.mono (Scale.res_approx (show G.Mod g.v from e)) e
 have v:g.Mod g.v:=show g≤g from le_rfl
 have m:=B35.subeq q v
 have r:Grow (G.res g.v).val g.v 1:=by
  have h:Grow (G.res g.v).val (g.v-(G.res g.v).val) 1:=
   OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.of_abs_le
    (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much.abs_lt q).le
  have t:=OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.add h
   (Grow.base_of_le (le_refl |(G.res g.v).val|))
  rwa [sub_add_cancel] at t
 change Grow (G.res g.v).val a.val b.val ↔ _
 exact ⟨fun h => Grow.change h m,fun h => Grow.change h r⟩
private lemma resLe25 {a b:G.R} (e:g≤G):
  AlmostLE (G.res g.v) a b ↔ AlmostLE g.v a.val b.val:=
 not_congr (change25 (a:=(1:G.R)) (b:=max (a-b) 0) e)
private lemma resEq25 {a b:G.R} (e:g≤G):
  AlmostEq (G.res g.v) a b ↔ AlmostEq g.v a.val b.val:=
 not_congr (change25 (a:=(1:G.R)) (b:=a-b) e)
private lemma step25 {K:Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {a b c d q:K} (h:AlmostLE q a b) (e:c-d≤a-b): AlmostLE q c d:=by
 refine OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.trans_much
  (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.of_abs_le ?_) h
 rw [abs_of_nonneg (le_max_right ..),abs_of_nonneg (le_max_right ..)]
 exact max_le_max e le_rfl
def pressure (F: X.Flag) (c w: G.R) (U: X.Sub) :=
 a.d U+2*c*F.moment U - w*U.dim
theorem legal_pressure: Legal (@pressure G _ C _ H t W) := by
 refine legal_fun fun _ _ x => plot_fun fun _ r _ y => plot_fun fun _ q _ a =>
  plot_fun fun _ u _ f => plot_fun fun _ v _ c => plot_fun fun _ p _ w => plot_fun fun I s _ b => ?_
 have X:=(((((x.reindex r).reindex q).reindex u).reindex v).reindex p).reindex s
 have Y:=((((y.reindex q).reindex u).reindex v).reindex p).reindex s
 have A:=(((a.reindex u).reindex v).reindex p).reindex s
 have F:=((f.reindex v).reindex p).reindex s
 have m:=(((legal_d.map X).app Y).app A).app b
 exact (Scale.legal_sub.map ((Scale.legal_add.map (m.app (legal_auto t.fast I))).app
  ((Scale.legal_mul.map ((Scale.legal_mul.map (legal_auto 2 I)).app ((c.reindex p).reindex s))).app
   (((Flag.legal_moment.map X).app F).app b)))).app
    ((Scale.legal_mul.map (w.reindex s)).app ((Obj.Sub.legal_dim.map X).app b))
private lemma reward25 {I:NSA.Obj} [Testable I] {Z:I → C.Obj} {L:I → HPrime → H.Obj}
  {A:∀ i,W.Bundle (Z i) (L i)} {D:∀ i,(Z i).Flag} {c w:I → G.R}
  (x:Legal Z) (y:Legal L) (l:Legal A) (f:Legal D) (k:Legal c) (b:Legal w):
  RewardOn (fun i => (A i).pressure (D i) (c i) (w i)):=by
 intro J r hr U h
 have z:=x.petit.pull r hr
 have d:=reward_d z (y.petit.pull r hr) (l.petit.pull r hr) h
  ((show Legal (fun _:I => t.fast) from legalK _).petit.pull r hr)
 have m:=Flag.twoway_moment (Flag.rich_petit z (f.petit.pull r hr)) h
 have c2:Legal (fun i => 2*c i):=legal_bin Scale.legal_mul (legalK _) k
 exact (d.add (m.mul_left (c2.petit.pull r hr).global).reward).sub_penalty
  ((Obj.Sub.twoway_dim z h).mul_left (b.petit.pull r hr).global).penalty
variable (F: X.Flag) (c w: G.R)
omit [C.Compact] in
@[simp] theorem pressure_bot: a.pressure F c w ⊥ = 0:= by simp [pressure]
omit [C.Compact] in
@[simp] theorem pressure_top :
 a.pressure F c w ⊤ = a.vol+2*c*F.tr - w*X.dim:= by simp [pressure]
theorem pressure_max: ∃ U,∀ V,a.pressure F c w V≤a.pressure F c w U:= by
 have: Legal X' := a.legal_hot
 obtain ⟨x,_,h⟩ := (stocked_sub (fun _: fixed Unit => X) (legalK _)).max (fun _ => a.pressure F c w)
  (reward25 (legalK _) (legal_fun fun J _ _ => this J) (legalK _) (legalK _) (legalK _) (legalK _))
 exact ⟨_,h (std ())⟩
def peak:= a.pressure F c w (a.pressure_max F c w).choose
theorem peak_attain: ∃ U,a.pressure F c w U=a.peak F c w:= ⟨_,rfl⟩
theorem pressure_le (U: X.Sub) : a.pressure F c w U≤a.peak F c w :=
 (a.pressure_max F c w).choose_spec _
theorem peak_nonneg: 0≤a.peak F c w:= by
 simpa using a.pressure_le F c w ⊥
theorem legal_peak: Legal (@peak G _ C _ H t W _) := by
 refine legal_fun fun _ _ x => plot_fun fun _ r _ y => plot_fun fun _ q _ p =>
  plot_fun fun _ u _ f => plot_fun fun _ v _ z => plot_fun fun I s w hw => ?_
 let Xp:=((((x.reindex r).reindex q).reindex u).reindex v).reindex s
 let Yp:=(((y.reindex q).reindex u).reindex v).reindex s
 let Ap:=((p.reindex u).reindex v).reindex s
 let Fp:=(f.reindex v).reindex s
 let Cp:=z.reindex s
 have act:=(((((legal_pressure.map Xp).app Yp).app Ap).app Fp).app Cp).app hw
 have pick:=reward25 Xp.asLegal Yp.asLegal Ap.asLegal Fp.asLegal Cp.asLegal hw.asLegal
 obtain ⟨U,hU,m⟩:=(stocked_sub _ Xp.asLegal).max _ pick
 apply plot_iff_legal.mpr
 convert (act.app (plot_iff_legal.mpr hU)).asLegal using 1
 funext i
 exact le_antisymm (m i _) (pressure_le ..)
set_option maxHeartbeats 350000 in
omit [C.Compact] in
theorem moment_grade (D: Y.Flag) (f: Hom X Y) (U V) :
  F.moment U+D.moment V≤F.moment (f.stop U V)+D.moment (f.pass U V)+F.leak f D:= by
 unfold Flag.moment
 simp only [Flag.lift_layer _ _ (Flag.legal_dim_at _),Flag.leak_layer,← Piece.integral_add]
 apply Piece.integral_le
 intro r
 simp only [Piece.add_val,Flag.density_val,Flag.leakDensity_val]
 have e:= f.leak_stop_pass U (F.cut r) V (D.cut r)
 have s:= Obj.Sub.leak_anti_right (f.stop U V)
  (show f.stop (F.cut r) (D.cut r)≤F.cut r from inf_le_left)
 have p:= (f.pass U V).leak_triangle (f.pass (F.cut r) (D.cut r)) (D.cut r)
 rw [show (f.pass (F.cut r) (D.cut r)).leak (D.cut r) =
  (f.image (F.cut r)).leak (D.cut r) from by simp [Hom.pass,Obj.Sub.leak_eq]] at p
 have k:(f.stop U V).leak (F.cut r)+(f.pass U V).leak (D.cut r) ≤
   U.leak (F.cut r)+V.leak (D.cut r)+(f.image (F.cut r)).leak (D.cut r) := by
  exact (add_le_add s p).trans ((add_assoc ..).symm.le.trans (add_le_add e le_rfl))
 unfold Obj.Sub.leak at k ⊢
 simp only [Flag.cut_zero]
 split <;> simp only [inf_top_eq,inf_bot_eq,Obj.Sub.dim_bot] <;>
  linarith only [k,f.dim_stop_pass U V]
theorem pressure_grade [W.Graded] (D: Y.Flag) (f: Hom X Y) (U V) (hc: 0≤c) :
  AlmostLE (G.res t.h.v) (a.pressure F c w U+b.pressure D c w V)
  (a.pressure F c w (f.stop U V)+b.pressure D c w (f.pass U V) +
   a.pole b f+2*c*F.leak f D):= by
 have e :
   2*c*(F.moment U+D.moment V) - w*(U.dim+V.dim) ≤
   2*c*(F.moment (f.stop U V)+D.moment (f.pass U V)+F.leak f D)
   - w*((f.stop U V).dim+(f.pass U V).dim) := by
  rw [f.dim_stop_pass]
  gcongr ?_ * ?_ - ?_
  exact moment_grade ..
 have d :
   AlmostLE (G.res t.h.v) (a.d U+b.d V) (a.d (f.stop U V)+b.d (f.pass U V)+a.pole b f):= by
  exact (resLe25 t.gaps.2.2.le).mpr (a.grade b f U V)
 unfold pressure
 apply step25 d; linarith only [e]
omit [C.Compact] in
theorem pressure_shift (v: G.R) (U: X.Sub) :
 a.pressure F c v U - a.pressure F c w U=(w-v)*U.dim:= by unfold pressure; ring
omit [C.Compact] in
theorem moment_delta {b: (fixed ℝ)} (box: F.box b) (mb: G.Mod b) (U V: X.Sub) :
  |F.moment U - F.moment V| ≤ G.res b*U.delta V:= by
 have i:= box.moment_slope (inf_le_left (a:=U) (b:=V)) mb
 have j:= box.moment_slope (inf_le_right (a:=U) (b:=V)) mb
 unfold Obj.Sub.delta Obj.Sub.leak
 rw [inf_comm V]
 rw [abs_le] at i j ⊢; constructor <;> linarith only [i.1,i.2,j.1,j.2]
private lemma slope25 {K:Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {x y u v m n c b w d:K} (hc:0≤c) (h:|u-v|≤d) (e:|m-n|≤b*d):
  |x+2*c*m-w*u-(y+2*c*n-w*v)-(x-y)|≤(2*c*b+|w|)*d:=by
 rw [show x+2*c*m-w*u-(y+2*c*n-w*v)-(x-y)=2*c*(m-n)-w*(u-v) by ring,add_mul,mul_assoc (2*c)]
 apply (abs_sub ..).trans
 rw [abs_mul,abs_mul w,abs_of_nonneg (show 0≤2*c by positivity)]
 exact add_le_add (mul_le_mul_of_nonneg_left e (by positivity)) (mul_le_mul_of_nonneg_left h (abs_nonneg w))
set_option maxHeartbeats 350000 in
omit [C.Compact] in
theorem pressure_slope (hc: 0≤c) {b: (fixed ℝ)} (box: F.box b) (mb: G.Mod b) (U V: X.Sub) :
  |a.pressure F c w U - a.pressure F c w V - (a.d U - a.d V)| ≤
   (2*c*G.res b + |w|)*U.delta V:= by
 have d: |U.dim - V.dim| ≤ U.delta V:= by
  have p:= U.leak_nonneg V
  have q:= V.leak_nonneg U
  unfold Obj.Sub.delta
  unfold Obj.Sub.leak at p q ⊢
  rw [inf_comm V] at q ⊢
  rw [abs_le]; constructor <;> linarith only [p,q]
 unfold pressure
 exact slope25 hc d (moment_delta F box mb U V)
theorem pressure_super [W.Graded] (hc: 0≤c) (U V: X.Sub) :
  AlmostLE (G.res t.h.v) (a.pressure F c w U+a.pressure F c w V)
   (a.pressure F c w (U ⊓ V)+a.pressure F c w (U ⊔ V)) := by
 have e: 2*c*F.moment U - w*U.dim+(2*c*F.moment V - w*V.dim) ≤
   2*c*F.moment (U ⊓ V) - w*(U ⊓ V).dim +
   (2*c*F.moment (U ⊔ V) - w*(U ⊔ V).dim) := by
  linarith only [mul_le_mul_of_nonneg_left (F.supermodular_moment U V) (show 0≤2*c by positivity),congrArg (fun z => w*z) (U.dim_inf_add_sup V)]
 have d: AlmostLE (G.res t.h.v) (a.d U+a.d V) (a.d (U ⊓ V)+a.d (U ⊔ V)) := by
  exact (resLe25 t.gaps.2.2.le).mpr (a.super U V)
 unfold pressure
 exact step25 d (by linarith only [e])
theorem pressure_order [W.Graded] (hc: 0≤c) {u v: G.R} {U V: X.Sub}
  (hu: a.pressure F c u U=a.peak F c u)
  (hv: a.pressure F c v V=a.peak F c v) :
  AlmostLE (G.res t.h.v) ((u-v)*U.leak V) (0: G.R) := by
 have h:= a.pressure_super F c v hc U V
 have j:= a.pressure_le F c v (U ⊔ V)
 have i:= a.pressure_le F c u (U ⊓ V)
 have e:= a.pressure_shift F c u v (U ⊓ V)
 have d:= a.pressure_shift F c u v U
 unfold Obj.Sub.leak
 rw [mul_sub]
 exact step25 h (by linarith only [j,i,e,d,hu,hv])
private lemma up25 (e:g≤G) {u:Hy ℝ} (h:g.Mod u):Grow (G.res g.v).val u 1:=by
 have q: AlmostEq g.v g.v (G.res g.v).val:=Scale.Tiny.mono (Scale.res_approx (show G.Mod g.v from e)) e
 have v:Grow (G.res g.v).val (g.v-(G.res g.v).val) 1:=
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.of_abs_le
   (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much.abs_lt q).le
 have t:=OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.add v
  (Grow.base_of_le (le_refl |(G.res g.v).val|))
 rw [sub_add_cancel] at t
 exact Grow.change h t
private lemma weak25 {s:Scale} {x y:G.R} (e:g≤ s) (q:s≤G)
  (h:AlmostLE (G.res s.v) x y):AlmostLE (G.res g.v) x y :=
 (resLe25 (e.trans q)).mpr (B35.weaken e ((resLe25 q).mp h))
private lemma tiny25 {x:G.R} (e:g≤G): AlmostEq (G.res g.v) x 0 ↔ g.Tiny x.val:=by
 rw [resEq25 e,Scale.R.val_zero]
 unfold AlmostEq
 rw [sub_zero]
 rfl
private lemma two25 (g:Scale):g.Mod 2:=by
 rw [show (2:Hy ℝ)=1+1 by norm_num]
 exact g.mod_one.add g.mod_one
end OAI.NumberTheory.RankCircuits.Square.Curve.Bundle
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.Station
open NSA Growth HX Glaze
variable (z: Station)
structure Scope where
 w: (fixed ℝ)
 bounds: z.Width w ∧ 0<w ∧ z.G.Mod w⁻¹
end OAI.NumberTheory.RankCircuits.Square.Station
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX Glaze
open NSA.ShelfModel NSA.Lift Filter Classical Params
open OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow renaming of_abs_le → s25le, trans_much → s25tm, trans → s25tr
open OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much renaming add → s25add, abs_lt → s25lt
private lemma guard25 {I:NSA.Obj.{0}} {u:Hy ℝ} {A:gridAt ℝ I} {j:Stage}
  {D:Sample → Type} {x:Sample → ℝ} {a:∀ i,Matrix (D i) (D i) ℝ}
  (r:Rep j I D) (b:Rep j u x) (c:Rep j A a):
  Tr j (gridGuard u A) (fun i => Guard (x i) (a i)):=by
 unfold gridGuard
 exact tr_readProp _ _ _ _ (models_push _ _ _ _ _ _ _
  (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty r) b) c)
private lemma big25 {z:Station}:Much z.sharp.v 1 (z.n:Hy ℝ):=by
 have t:= s25lt z.bounds.1
 rw [abs_one] at t
 exact s25tm (s25le (by rw [abs_one,abs_pow]; exact one_le_pow₀ t.le)) z.bounds.2
private lemma dG25 {z:Station}: z.d≤z.G:=by
 have r:z.d < z.r:=lt_of_not_ge fun h => z.gaps_d.2 (z.on_r.2.mono h)
 exact (r.trans z.rG).le
lemma Params.Scoped.mono {z: Params} {A: z.realGrid} {u v: (fixed ℝ)} (h: z.Scoped u A) (e: u≤v) : z.Scoped v A:= by
 obtain ⟨j,D,r⟩:=exists_rep_hy z.coords
 obtain ⟨q,a,ra⟩:=(rep_gridAt (α:=ℝ) r).exists_rep A
 obtain ⟨f,x,rx⟩:=(rep_std q.stage ℝ).exists_rep u
 obtain ⟨g,y,ry⟩:=(rep_std f.stage ℝ).exists_rep v
 have rt:=((r.reidx q).reidx f).reidx g
 have c:=(ra.reidx f).reidx g
 apply (guard25 rt ry c).mpr
 filter_upwards [(guard25 rt (rx.reidx g) c).mp h,(ple (rx.reidx g) ry).mp e] with i a b
 exact a.mono b
namespace Station.Scope
variable {z: Station} {A B: z.realGrid} {u v: (fixed ℝ)}
variable (p: z.Scope)
theorem width: z.Width p.w:= p.bounds.1
abbrev pay: (fixed ℝ) := z.n*p.w
def Focused (A: z.realGrid) := z.Scoped (p.pay / 2) A
theorem focused_legal: Legal p.Focused:=by
 unfold Focused Scoped gridGuard
 refine legal_fun fun I A h => ?_
 exact plot_readProp _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty I)
  (legal_auto z.coords I)) (legal_auto (p.pay/2) I)) h)
private lemma pay_pos25 : 0<p.pay:=mul_pos z.on_n.1 p.bounds.2.1
private lemma pay_big25 (o:Obs z.G): Much o.q.v 1 p.pay:=by
 intro h
 have m:z.sharp.Mod p.pay:=Scale.Mod.mono h (o.le.trans z.sharp_ge)
 have e:=m.mul (p.bounds.2.2.mono z.sharp_ge)
 rw [pay,mul_inv_cancel_right₀ p.bounds.2.1.ne'] at e
 exact big25 (z:=z) e
private lemma finite25 (z:Station): IsHFinite z.coords:= (inferInstance:HFinite z.coords).out
def Tender (o: Obs z.G) (A: z.realGrid) :=
 ∃ u: (fixed ℝ),0≤u ∧ Much o.q.v u p.pay ∧ z.Scoped u A
variable {p} {o: Obs z.G}
namespace Tender
lemma focused (h: p.Tender o A) : p.Focused A:= by
 obtain ⟨u,e,g,a⟩ := h
 have b:=s25lt (s25add g g)
 rw [abs_of_nonneg (add_nonneg e e), abs_of_pos p.pay_pos25] at b
 exact a.mono (by linarith only [b])
lemma zero: p.Tender o 0 :=
 ⟨0,le_rfl,fun e => p.pay_pos25.ne' (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.eq_zero e),by
   obtain ⟨j,D,r⟩:=exists_rep_hy z.coords
   have k:Rep j (0:z.realGrid) (fun i => (0:Matrix (D i) (D i) ℝ)):=
    rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty r)
   exact (guard25 r (pz _) k).mpr (Eventually.of_forall fun i => Guard.zero)⟩
open Classical in
lemma one: p.Tender o 1 :=
 ⟨0,le_rfl,fun e => p.pay_pos25.ne' (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.eq_zero e),by
   obtain ⟨j,D,r⟩:=exists_rep_hy z.coords
   have k:Rep j (1:z.realGrid) (fun i => (1:Matrix (D i) (D i) ℝ)):=
    rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty r)
   apply (guard25 r (pz _) k).mpr
   filter_upwards [(rep_finite r).mp (finite25 z)] with i f
   exact Guard.one⟩
lemma coarsen (h: p.Tender ⊤ A) : p.Tender o A:= by
 obtain ⟨u,e,g,a⟩ := h
 rw [Obs.top_q] at g
 exact ⟨u,e,fun h => g (Grow.change h o.le),a⟩
lemma neg (h: p.Tender o A) : p.Tender o (-A) := by
 obtain ⟨u,e,g,a⟩ := h
 refine ⟨u,e,g,?_⟩
 obtain ⟨j,D,r⟩:=exists_rep_hy z.coords
 obtain ⟨q,M,k⟩:=(rep_gridAt (α:=ℝ) r).exists_rep A
 have r:=r.reidx q
 obtain ⟨l,x,m⟩:=(rep_std q.stage ℝ).exists_rep u
 have r:=r.reidx l
 have k:=k.reidx l
 apply (guard25 r m (A:= -A) (rep_read _ _ _ _ _ _ _
  (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty r) k))).mpr
 filter_upwards [(guard25 r m k).mp a] with i ai
 exact ai.neg
lemma add (h: p.Tender o A) (g: p.Tender o B) : p.Tender o (A+B) := by
 obtain ⟨u,hu,gu,a⟩ := h; obtain ⟨v,hv,gv,b⟩ := g
 have s:Much o.q.v (max u v) p.pay:=by
  rcases le_total u v with h|h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]
 refine ⟨max u v+1,add_nonneg (hu.trans (le_max_left ..)) zero_le_one,s25add s (p.pay_big25 o),?_⟩
 obtain ⟨j,D,r⟩:=exists_rep_hy z.coords
 obtain ⟨q,M,k⟩:=(rep_gridAt (α:=ℝ) r).exists_rep A
 have r:=r.reidx q
 obtain ⟨l,x,m⟩:=(rep_std q.stage ℝ).exists_rep u
 have r:=r.reidx l
 have k:=k.reidx l
 obtain ⟨p',N,t⟩:=(rep_gridAt (α:=ℝ) r).exists_rep B
 obtain ⟨s,y,n⟩:=(rep_std p'.stage ℝ).exists_rep v
 have r:=(r.reidx p').reidx s
 have k:=(k.reidx p').reidx s
 have m:=(m.reidx p').reidx s
 have t:=t.reidx s
 apply (guard25 r (pa (pmax m n) (po _)) (A:=A+B) (rep_read _ _ _ _ _ _ _
  (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty r) k) t))).mpr
 filter_upwards [(rep_finite r).mp (finite25 z),(guard25 r m k).mp a,(guard25 r n t).mp b] with i f ai bi
 exact ai.add bi
lemma sub (h: p.Tender o A) (g: p.Tender o B) : p.Tender o (A-B) := by
 have sub25: A-B=A + -B:=by
  obtain ⟨j,D,r⟩:=exists_rep_hy z.coords
  obtain ⟨q,M,k⟩:=(rep_gridAt (α:=ℝ) r).exists_rep A
  obtain ⟨s,N,t⟩:=(rep_gridAt (α:=ℝ) (r.reidx q)).exists_rep B
  have r:=(r.reidx q).reidx s
  have k:=k.reidx s
  have a:=models_push _ (fun _ => Type) _ _ z.coords _ _ models_empty r
  have b:=models_push _ (fun η => Matrix η.2 η.2 ℝ) _ _ A _ _ a k
  have c:Rep s.stage (-B) (fun i => -N i):=rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ a t)
  have e:Rep s.stage (A-B) (fun i => M (s i)-N i):=rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ b t)
  have d:Rep s.stage (A + -B) (fun i => M (s i)+ -N i):=rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ b c)
  exact (e.eq_iff d).mpr (Eventually.of_forall fun _ => sub_eq_add_neg ..)
 rw [sub25]
 exact h.add g.neg
lemma mul (h: p.Tender o A) (g: p.Tender o B) : p.Tender o (A*B) := by
 obtain ⟨u,hu,gu,a⟩ := h; obtain ⟨v,hv,gv,b⟩ := g
 refine ⟨u+v,add_nonneg hu hv,s25add gu gv,?_⟩
 obtain ⟨j,D,r⟩:=exists_rep_hy z.coords
 obtain ⟨q,M,k⟩:=(rep_gridAt (α:=ℝ) r).exists_rep A
 have r:=r.reidx q
 obtain ⟨l,x,m⟩:=(rep_std q.stage ℝ).exists_rep u
 have r:=r.reidx l
 have k:=k.reidx l
 obtain ⟨p',N,t⟩:=(rep_gridAt (α:=ℝ) r).exists_rep B
 obtain ⟨s,y,n⟩:=(rep_std p'.stage ℝ).exists_rep v
 have r:=(r.reidx p').reidx s
 have k:=(k.reidx p').reidx s
 have m:=(m.reidx p').reidx s
 have t:=t.reidx s
 obtain ⟨f,_,ff⟩:=reindex_of_eventually ((rep_finite r).mp (finite25 z))
 have r:=r.reidx f
 have k:=k.reidx f
 have t:=t.reidx f
 have m:=m.reidx f
 have n:=n.reidx f
 apply (guard25 r (pa m n) (A:=A*B) (rep_read _ _ _ _ _ _ _
  (models_assumeProof _ _ _ _ (finite25 z) _ (by exact ff) (models_push _ _ _ _ _ _ _
   (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty r) k) t)))).mpr
 filter_upwards [(guard25 r m k).mp a,(guard25 r n t).mp b] with i ai bi
 letI:=ff i
 letI:=@Fintype.ofFinite _ (ff i)
 exact ai.mul bi
end Tender
variable (p)
def Reads (o: Obs z.G) := Grow o.q.v p.w o.unit.val
lemma readsTop: p.Reads ⊤ := p.width.2.mono dG25
def bits: (fixed ℕ) := (hmap (fun w => ⌈w / Real.log 2⌉₊) p.pay)
def radix: (fixed ℕ) := (hmap (fun n => 2^n) p.bits)
lemma radix_pos: 0<p.radix:=by
 obtain ⟨j,a,r⟩:=exists_rep_hy p.bits
 exact (plt (pz _) (rep_map (fun n:ℕ => (2:ℕ)^n) r)).mpr (Eventually.of_forall fun _ => by positivity)
open Real in
lemma log_bounds :
  (1: (fixed ℝ))≤p.radix ∧ p.pay≤hlog p.radix ∧ hlog p.radix≤p.pay+1:= by
 obtain ⟨j,w,r⟩:=exists_rep_hy p.pay
 have b:=rep_map (fun x:ℝ => ⌈x / Real.log 2⌉₊) r
 have c:=phnat (α:=ℝ) (rep_map (fun n:ℕ => (2:ℕ)^n) b)
 have e:=rep_map Real.log c
 apply (tr_and _ _ _ _ (ple (po _) c) (tr_and _ _ _ _ (ple r e) (ple e (pa r (po _))))).mpr
 filter_upwards [(ple (pz _) r).mp p.pay_pos25.le] with i nn
 let x:=w i
 change 0≤x at nn
 change (1:ℝ)≤ ↑((2:ℕ)^⌈x/log 2⌉₊) ∧ x≤ log ↑((2:ℕ)^⌈x/log 2⌉₊) ∧ log ↑((2:ℕ)^⌈x/log 2⌉₊)≤x+1
 have ep: 0<log 2:= log_pos (by norm_num)
 push_cast
 rw [Real.log_pow]
 refine ⟨one_le_pow₀ (by norm_num),(div_le_iff₀ ep).mp (Nat.le_ceil _),?_⟩
 calc
  _≤(x / log 2+1)*log 2 :=
   mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (div_nonneg nn ep.le)).le ep.le
  _≤x+1:= by
   rw [add_mul,div_mul_cancel₀ _ ep.ne',one_mul]
   gcongr
   exact (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
lemma radix_fine: AlmostEq z.sharp.v (z.logSize p.radix) p.w:= by
 have lo:= div_le_div_of_nonneg_right p.log_bounds.2.1 z.on_n.1.le
 have hi:= div_le_div_of_nonneg_right p.log_bounds.2.2 z.on_n.1.le
 rw [add_div] at hi
 rw [pay,mul_div_cancel_left₀ _ z.on_n.1.ne'] at lo hi
 have q:=z.on_n.1
 have k:z.sharp.Tiny (1/(z.n:Hy ℝ)):= by
  rintro ⟨i,m⟩
  apply big25 (z:=z)
  refine ⟨i,?_⟩
  rw [abs_one,abs_div,abs_one,← mul_div_assoc,mul_one,le_div_iff₀ (abs_pos.mpr q.ne'),one_mul] at m
  simpa using m
 unfold logSize
 apply s25tm _ k
 apply s25le
 rw [abs_of_nonneg (sub_nonneg.mpr lo),abs_of_nonneg (one_div_nonneg.mpr q.le)]
 exact sub_le_iff_le_add'.mpr hi
lemma radix_width: AlmostEq z.G.v (z.logSize p.radix) p.w:= by
 exact Scale.Tiny.mono p.radix_fine z.sharp_ge
def snap (A: z.realGrid) : z.intGrid :=
 (wdRead (wdPush (wdPush (wdPush wdBase (fun _ => Type) z.coords) (fun _ => ℕ) p.radix) (fun η => Matrix η.1.2 η.1.2 ℝ) A (by intro j s h; exact rep_gridAt h.1.2)) (fun η => Matrix η.1.1.2 η.1.1.2 ℤ) (fun η => trim η.1.2 η.2) (by intro j s h; exact rep_gridAt h.1.1.2))
lemma snapcost (h: z.Scoped u A) :
  z.Scoped (hlog p.radix+u+1) (z.gloss (p.snap A)) := by
 have r:= p.log_bounds.1
 obtain ⟨j,D,t⟩:=exists_rep_hy z.coords
 obtain ⟨f,N,k⟩:=(rep_std j ℕ).exists_rep p.radix
 obtain ⟨q,M,c⟩:=(rep_gridAt (α:=ℝ) (t.reidx f)).exists_rep A
 obtain ⟨l,x,m⟩:=(rep_std q.stage ℝ).exists_rep u
 have t:=((t.reidx f).reidx q).reidx l
 have k:=(k.reidx q).reidx l
 have c:=c.reidx l
 have e:=models_push _ (fun _ => Type) _ _ z.coords _ _ models_empty t
 have a:Rep l.stage (p.snap A) (fun i => trim (N (q (l i))) (M (l i))):=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ e k) c)
 have n:=phnat (α:=ℝ) k
 apply (guard25 t (pa (pa (rep_map Real.log n) m) (po _)) (A:=z.gloss (p.snap A))
  (rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ e a))).mpr
 filter_upwards [(rep_finite t).mp (finite25 z),(guard25 t m c).mp h,(ple (po _) n).mp r] with i f h r
 exact h.snap r
end OAI.NumberTheory.RankCircuits.Square.Station.Scope
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.Curve.Bundle
open NSA Growth HX HX.Obj
open scoped HX.Sizes
variable {G g: Scale} {κC: HX.Sig G} {C: HX G κC} {κH: HX.Sig G} {H: HX G κH} {t: Roof G} {W: Curve C H t}
variable [C.Compact]
variable {X Y: C.Obj} {X' Y' : HPrime → H.Obj} (a: W.Bundle X X') (b: W.Bundle Y Y')
open Tally
private lemma modres25 {x:Hy ℝ} (e:g≤G) (h:g.Mod x):g.Mod (G.res x).val:=
 AlmostEq.bounded (AlmostEq.symm (show AlmostEq g.v x (G.res x).val from
  Scale.Tiny.mono (Scale.res_approx (h.mono e)) e)) h
private lemma down25 {x y:Hy ℝ} (h:g.Tiny y) (a:0≤x) (b:x≤y):g.Tiny x:=
 OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.trans_much
  (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.of_abs_le
   ((abs_of_nonneg a).le.trans (b.trans (le_abs_self _)))) h
private lemma abs25 {x y:Hy ℝ} (h:g.Tiny y) (b:|x|≤y):g.Tiny x:=
 OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.trans_much
  (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.of_abs_le (b.trans (le_abs_self _))) h
private lemma right25 (s:Grain G):Legal s.right:=
 legal_fun fun _ _ h => s.legal_weight.map (HMeasure.legal_ival.map h)
private lemma sumUpper25 {I:NSA.Obj.{0}} [G.Small I] [Nonempty I] (f:I→G.R) (lq:Legal f):
  ∃ k,Scale.sum f≤G.res (hcard I)*f k:=by
 letI:Testable I:=Scale.Small.testable G I
 obtain ⟨k,ub⟩:=lq.exists_max
 exact ⟨k,(Scale.sum_mono lq (legalK (f k)) ub).trans_eq (Scale.sum_const _)⟩
private lemma coeff25 {x:Hy ℝ} (a:g.Mod x):g.Mod (G.res x).val:=by
 rcases le_total g G with h|h
 · exact modres25 h a
 · exact (G.res x).mod.mono h
private lemma factor25 {a b x:G.R} (h:g.Tiny a.val) (m:g.Mod b.val) (n:0≤x)
  (p:x≤b*a):g.Tiny x.val:=by
 have r:=Scale.R.val_le.mpr p
 rw [Scale.R.val_mul,mul_comm] at r
 have z:=Scale.R.val_le.mpr n
 rw [Scale.R.val_zero] at z
 exact down25 (h.mul_mod m) z r
private lemma sum25 {I:NSA.Obj.{0}} [G.Small I] [g.Small I] [Nonempty I]
  (f:I→G.R) (lq:Legal f) (tiny:∀ i,g.Tiny (f i).val) (x:G.R)
  (hx:0≤x) (q:x≤Scale.sum f):g.Tiny x.val:=by
 obtain ⟨k,u⟩:=sumUpper25 f lq
 exact factor25 (a:=f k) (b:=G.res (hcard I)) (tiny k)
  (coeff25 (G:=G) (g.small_mod I)) hx (q.trans u)
omit [C.Compact] in
private lemma join25 (s:Grain G) [g.Small s.cell] [Nonempty s.cell] (P:s.cell→X.Sub) (Z:X.Sub)
  (li:Legal P) (tiny:∀ j,g.Tiny ((P j).leak Z).val):
  g.Tiny ((Obj.Sub.join P).leak Z).val:=by
 have lq:Legal (fun j => (P j).leak Z):=by
  refine legal_fun fun J _ h => ?_
  exact ((Obj.Sub.legal_leak.map (legal_auto X J)).app (li.map h)).app (legal_auto Z J)
 exact sum25 _ lq tiny _ ((Obj.Sub.join P).leak_nonneg Z) (Obj.Sub.join_leak P Z li)
variable [W.Graded]
omit [C.Compact] in
theorem nestify (s: Grain G) [g.Small s.cell] (U: s.cell → X.Sub)
  (l: Legal U)
  (h: ∀ i j,s.right i<s.right j → g.Tiny ((U j).leak (U i)).val) :
  ∃ D: X.Flag,D.On s ∧
    ∀ (i: s.cell) u,s.Has i u → g.Tiny ((D.cut u).delta (U i)).val:= by
 let f (i j: s.cell) := if s.right i≤ s.right j then U j else (⊥ : X.Sub)
 have lf:Legal f:=by
  refine legal_fun fun _ _ a => plot_fun fun J q _ b => ?_
  exact plot_ite (legal_truth.map (Lift.plot_map₂ (fun x y:ℝ => x≤y)
    ((right25 s).map (a.reindex q)) ((right25 s).map b))) (l.map b) (legal_auto ⊥ J)
 let V (i) := Obj.Sub.join (f i)
 have v: Legal V:=by
  refine legal_fun fun I _ a => ?_
  exact (((Obj.Sub.legal_join.map (legal_auto s.cell I)).app (legal_auto (inferInstance:G.Small s.cell) I)).app
    (legal_auto X I)).app (lf.map a)
 have n: Flag.Nested V:= by
  intro i j lt
  have lk:Legal (f j):=lf.app (legal_auto j)
  refine Obj.Sub.join_mono (fun k => ?_) lk
  unfold f
  split
  · rename_i a; rw [ite_eq_left (lt.le.trans a)]
  · exact bot_le
 refine ⟨Flag.steps s V n v,Flag.steps_on ..,fun i u q => ?_⟩
 have li:Legal (f i):=lf.app (legal_auto i)
 rw [Flag.steps_cell _ _ q]
 unfold Obj.Sub.delta
 rw [Obj.Sub.leak_eq_zero.mpr (show U i≤V i from
  le_trans (show U i≤f i i by simp [f]) (Obj.Sub.le_join (f i) i)),add_zero]
 have tiny (j:s.cell): g.Tiny ((f i j).leak (U i)).val:=by
  unfold f; split
  · rename_i le
    rcases le.lt_or_eq with lt|eq
    · exact h i j lt
    rw [s.right_injective eq,Obj.Sub.leak_self]; exact g.tiny_zero
  · rw [Obj.Sub.leak_eq_zero.mpr bot_le]
    exact g.tiny_zero
 letI:Nonempty s.cell:=⟨i⟩
 exact join25 s (f i) (U i) li tiny
private lemma inv25 {x:Hy ℝ} (p:0<x) (h:g.Mod x⁻¹): ¬g.Tiny x:=by
 intro v
 have k:=v.mul_mod h
 rw [mul_inv_cancel₀ p.ne'] at k
 exact k g.mod_one
private lemma tinyInv25 {s:Scale} (e:g< s):g.Tiny s.v⁻¹:=by
 intro h
 have a:=Scale.mod_inv_of_nontiny (G:=g) (x:=s.v⁻¹) (fun k => k h)
 rw [inv_inv] at a
 exact e.not_ge a
private lemma reslow25 {x:Hy ℝ} {y:G.R} (e:g≤G) (p:0<x) (m:g.Mod x) (a:g.Mod x⁻¹)
  (h:G.res x≤y):0<y ∧ g.Mod y.val⁻¹:=by
 have j:AlmostEq g.v x (G.res x).val:=Scale.Tiny.mono (Scale.res_approx (m.mono e)) e
 have b:0≤G.res x:=by
  rw [← G.res_zero]
  exact (Scale.res_le_iff G.mod_zero (m.mono e)).mpr (AlmostLE.of_le p.le)
 have n:¬g.Tiny y.val:=by
  intro u
  have v:=down25 u (x:=(G.res x).val) b h
  have w:=Scale.Tiny.add (G:=g) (x:=x-(G.res x).val) j v
  rw [sub_add_cancel] at w
  exact inv25 p a w
 refine ⟨lt_of_le_of_ne (b.trans h) ?_,Scale.mod_inv_of_nontiny n⟩
 rintro rfl
 exact n g.tiny_zero
private lemma box25 {x b:Hy ℝ} (m:g.Mod b) (l:-b≤x) (r:x≤b):g.Mod x:=
 OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.trans
  (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.of_abs_le ((abs_le.mpr ⟨l,r⟩).trans (le_abs_self _))) m
private lemma resdiff25 {x y:Hy ℝ} (e:g≤G) (m:g.Mod x) (n:g.Mod y) (h:g.Tiny (x-y)):
  AlmostEq (G.res g.v) (G.res x) (G.res y):=by
 have a:AlmostEq g.v x (G.res x).val:=Scale.Tiny.mono (Scale.res_approx (m.mono e)) e
 have b:AlmostEq g.v y (G.res y).val:=Scale.Tiny.mono (Scale.res_approx (n.mono e)) e
 exact (resEq25 e).mpr ((a.symm.trans h).trans b)
omit [C.Compact] in
private theorem pressure_mesh (g: Scale) (gh: g<t.h)
   (c: G.R) (c0: 0≤c) (cm: g.Mod c.val)
   (b: (fixed ℝ)) (b0: 0≤b) (bm: g.Mod b) :
   ∃ s: Grain G,t.h.Small s.cell ∧ s.lo = -b ∧ s.hi=b ∧
    ∃ w: s.cell → G.R,Legal w ∧
    (∀ i j,s.right i<s.right j →
      0<w j - w i ∧ t.h.Mod ((w j-w i).val)⁻¹) ∧
    ∀ i u,s.Has i u → AlmostEq (G.res g.v) (w i) (2*c*G.res u):= by
 let e:= t.h.v⁻¹
 have ep: 0<e:=inv_pos.mpr t.h.v_pos
 have ht:=t.gaps.2.2.le
 have gg:=gh.le.trans ht
 have em: t.h.Mod e⁻¹:= by
   rw [show e⁻¹=t.h.v from inv_inv _]
   exact Scale.le_def.mp le_rfl
 have et: g.Tiny e:=tinyInv25 gh
 let s:= Grain.mesh G (-b) b e (neg_le_self b0) ep (bm.neg.mono gg) (bm.mono gg) (em.mono ht)
 have m: s.HasMesh (-b) b (min (b- -b) (e/2)) e:= Grain.mesh_spec
 refine ⟨s,?_,m.lo,m.hi,fun i => (2*c+G.res e)*G.res' _ (s.right_mod i),?_,?_,?_⟩
 · let: t.h.Small s.index:= by
    have: (s.card: (fixed ℝ))≤(b- -b)/e+2:= Grain.mesh_card
    refine ⟨?_,?_⟩
    · exact (inferInstance: G.Small s.index).finite
    · change t.h.Mod (s.card: (fixed ℝ))
      have w:=((bm.sub bm.neg).mono gh.le).mul em
      rw [← div_eq_mul_inv] at w
      exact (w.add (two25 _)).of_between (Cash.NSARules.nat_nonneg _) this
   unfold Grain.cell
   infer_instance
 · exact legal_bin Scale.legal_mul (legalK _) (Scale.legal_res_of_mod (right25 s) s.right_mod)
 · intro i j lt
   have lb:= m.lower j
   have li:= Grain.le_left (s.right_mem i) lt
   have dif: e/2≤ s.right j - s.right i:=by
    have l:=s.lo_lt_right i
    have q:=s.right_le_hi j
    rw [m.lo] at l
    rw [m.hi] at q
    unfold Grain.width at lb
    rcases min_le_iff.mp lb with a|a <;> linarith only [l,q,li,a]
   simp only [Scale.res']
   rw [← mul_sub]
   have a:=reslow25 ht ep (et.mod.mono gh.le) em
    (show G.res e≤2*c+G.res e from le_add_of_nonneg_left (by positivity))
   have half: t.h.Mod (e/2):=(et.mod.mono gh.le).of_between (by positivity) (half_le_self ep.le)
   have ih:t.h.Mod (e/2)⁻¹:=by
    rw [inv_div,div_eq_mul_inv]
    exact (two25 t.h).mul em
   have d:=reslow25 ht (show 0<e/2 by positivity) half ih
    (show G.res (e/2)≤G.res (s.right j)-G.res (s.right i) from by
      rw [← Scale.res_sub (s.right_mod _) (s.right_mod _)]
      exact (Scale.res_le_iff (half.mono ht) ((s.right_mod j).sub (s.right_mod i))).mpr (AlmostLE.of_le dif))
   refine ⟨mul_pos a.1 d.1,?_⟩
   rw [Scale.R.val_mul,mul_inv]
   exact a.2.mul d.2
 · intro i u hu
   simp only [Scale.res']
   have l:=hu.inside.1
   have r:=s.right_le_hi i
   rw [m.lo] at l
   rw [m.hi] at r
   have mr:=box25 bm (l.le.trans hu.2) r
   have mu:=box25 bm l.le (hu.2.trans r)
   have y:=m.upper i
   unfold Grain.width at y
   have du:=down25 et (sub_nonneg.mpr hu.2) ((sub_le_sub_left hu.1.le _).trans y)
   have di:=resdiff25 gg mr mu du
   rw [add_mul]
   have eq: 2*c*G.res (s.right i) - 2*c*G.res u=2*c*(G.res (s.right i)-G.res u) :=
    (mul_sub ..).symm
   have mc: Grow (G.res g.v) (2*c) 1:=(change25 gg).mpr ((two25 _).mul cm)
   have t0:AlmostEq (G.res g.v) (G.res e) 0:=by
    rw [← G.res_zero]
    exact resdiff25 gg et.mod g.mod_zero (by rw [sub_zero];exact et)
   have me:=t0.mul_right ((change25 (a:=G.res (s.right i)) (b:=1) gg).mpr (modres25 gg mr))
   simpa only [zero_mul,add_zero] using (di.mul_left mc).add me
theorem pressure_flag (g: Scale) (gh: g<t.h)
   (c: G.R) (c0: 0≤c) (cm: g.Mod c.val)
   (b: (fixed ℝ)) (b0: 0≤b) (bm: g.Mod b)
   (dm: g.Mod X.dim.val)
   (F: X.Flag) (fit: F.Fits t.h) :
   ∃ D: X.Flag,D.box b ∧ ∀ u,-b<u → u≤b →
    AlmostEq (G.res g.v) (a.pressure F c (2*c*G.res u) (D.cut u)) (a.peak F c (2*c*G.res u)) := by
 have: Legal X' := a.legal_hot
 obtain ⟨s,_,lo,hi,w,wl,inc,p⟩ := pressure_mesh g gh c c0 cm b b0 bm
 have ht:=t.gaps.2.2.le
 have gg:=gh.le.trans ht
 letI:Testable s.cell:=Scale.Small.testable G _
 obtain ⟨U,l,mx⟩ := (stocked_sub (fun _: s.cell => X) (legalK _)).max
   (fun i => a.pressure F c (w i)) (reward25 (legalK _) (legal_fun fun J _ _ => a.legal_hot J)
    (legalK _) (legalK _) (legalK _) wl)
 have order (i j) (h: s.right i<s.right j) : t.h.Tiny ((U j).leak (U i)).val:= by
   have eq (i) : a.pressure F c (w i) (U i)=a.peak F c (w i) :=
    le_antisymm (a.pressure_le ..) (mx i _)
   obtain ⟨a0,a1⟩:=inc i j h
   have z:=a.pressure_order F c c0 (eq j) (eq i)
   have m:Grow (G.res t.h.v) (w j-w i)⁻¹ 1:=(change25 ht).mpr a1
   have y:=z.mul_left_nonneg (inv_pos.mpr a0).le m
   rw [inv_mul_cancel_left₀ a0.ne',mul_zero] at y
   exact (tiny25 ht).mp (y.antisymm (AlmostLE.of_le ((U j).leak_nonneg (U i))))
 obtain ⟨D,ds,d⟩ := nestify s U l order
 refine ⟨D,?_,fun u ub bu => ?_⟩
 · have:= ds.within
   rwa [lo,hi] at this
 obtain ⟨i,qi⟩ := (show s.Inside u by unfold Grain.Inside; rw [lo,hi]; exact ⟨ub,bu⟩).exists_has
 have pi:= p i u qi
 obtain ⟨V,v⟩ := a.peak_attain F c (2*c*G.res u)
 have r (Z:X.Sub) : AlmostEq (G.res g.v) (a.pressure F c (w i) Z) (a.pressure F c (2*c*G.res u) Z):= by
   have n:g.Mod Z.dim.val:=dm.of_between Z.dim_nonneg Z.dim_le
   have e:Grow (G.res g.v) Z.dim 1:=(change25 gg).mpr n
   unfold AlmostEq
   rw [pressure_shift]
   have k:=pi.symm.mul_right e
   unfold AlmostEq at k
   rw [← sub_mul] at k
   exact k
 have j: AlmostEq (G.res g.v) (a.pressure F c (w i) (D.cut u)) (a.pressure F c (w i) (U i)) := by
   obtain ⟨y,ym,yf⟩ := fit
   have ms:g.Mod ((2*c*G.res u).val):=((two25 g).mul cm).mul (modres25 gg (box25 bm ub.le bu))
   have mw:g.Mod (w i).val:=AlmostEq.bounded ((resEq25 gg).mp pi) ms
   have mp:t.h.Mod (2*c*G.res y + |w i|).val:=
    ((((two25 g).mul cm).mono gh.le).mul (modres25 ht ym)).add (mw.abs.mono gh.le)
   have mr:t.h.Mod t.fast.rate.val:=modres25 ht (Scale.le_def.mp le_rfl)
   have slope:=a.pressure_slope F c (w i) c0 yf (ym.mono ht) (D.cut u) (U i)
   have lip:=a.d_lip (D.cut u) (U i)
   have z:=d i u qi
   have x:=z.mul_mod mp
   have e:=z.mul_mod mr
   rw [mul_comm] at x e
   have m:=abs25 x (x:=(a.pressure F c (w i) (D.cut u)-a.pressure F c (w i) (U i)-
    (a.d (D.cut u)-a.d (U i))).val) slope
   have n:=abs25 e (x:=(a.d (D.cut u)-a.d (U i)).val) lip
   have k:=m.add n
   rw [Scale.R.val_sub,sub_add_cancel] at k
   exact (resEq25 gg).mpr (k.mono gh.le)
 apply AlmostLE.antisymm (AlmostLE.of_le (a.pressure_le ..))
 rw [← v]
 exact (r V).symm.le.trans ((AlmostLE.of_le (mx i V)).trans (j.symm.trans (r (D.cut u))).le)
end OAI.NumberTheory.RankCircuits.Square.Curve.Bundle
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.Curve.Bundle
open NSA Growth HX HX.Obj
open scoped HX.Sizes
variable {G g: Scale} {κC: HX.Sig G} {C: HX G κC} {κH: HX.Sig G} {H: HX G κH} {t: Roof G} {W: Curve C H t}
variable [C.Compact]
variable {X Y: C.Obj} {X' Y' : HPrime → H.Obj} (a: W.Bundle X X') (b: W.Bundle Y Y')
variable {Z: C.Obj} {Z' : HPrime → H.Obj}
def Duct (g: Scale) (A: X.Flag) (B: Y.Flag) (c w: G.R) (f: Hom X Y) : Prop :=
 ∀ U V,AlmostLE (G.res g.v) (a.pressure A c w U+b.pressure B c w V)
  (a.pressure A c w (f.stop U V)+b.pressure B c w (f.pass U V))
theorem duct [W.Graded] {A: X.Flag} {B: Y.Flag} {c: G.R} (w: G.R)
  {f: Hom X Y}
  (gh: g≤t.h) (c0: 0≤c) (cm: g.Mod c.val)
  (fits: A.Fits g) (fits' : B.Fits g)
  (land: ∀ u,g.Tiny ((f.image (A.cut u)).leak (B.cut u)).val)
  (pole: AlmostLE g.v (a.pole b f).val 0) : a.Duct b g A B c w f:= by
 intro U V
 have gg:=gh.trans t.gaps.2.2.le
 have leak: AlmostEq (G.res g.v) (A.leak f B) (0:G.R):=by
  rw [Flag.leak_layer]
  apply Piece.Layer.left (R:=OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (G.res g.v))
  intro u
  rw [Flag.leakDensity_val,Piece.zero_val]
  change _ = _ ∨ _ ∧ _
  by_cases m: g.Mod u
  · right; constructor
    · exact (tiny25 gg).mpr (land u)
    · exact up25 gg m
  · left
    rw [fits.far m,fits'.far m,Flag.cut_zero,Flag.cut_zero]
    split <;> simp
 have p:AlmostLE (G.res g.v) (a.pole b f) (0:G.R):=(resLe25 gg).mpr pole
 have cs:Grow (G.res g.v) (2*c) 1:=by
  apply (change25 gg).mpr
  exact (two25 g).mul cm
 have l:=AlmostEq.le (AlmostEq.mul_left leak cs)
 have k:=weak25 gh t.gaps.2.2.le (a.pressure_grade b A c w B f U V c0)
 exact step25 (k.add (p.add l)) (by linarith only)
theorem peak_add (d: W.Bundle Z Z') (A: X.Flag) (B: Y.Flag) (D: Z.Flag)
   (c w: G.R) (i: Hom X Z) (j: Hom Y Z)
   (h: (i.copair j).Bijective)
   (m: X.dim+Y.dim=Z.dim)
   (hi: a.Duct d g A D c w i)
   (hj: b.Duct d g B D c w j)
   (top: AlmostEq (G.res g.v) (a.pressure A c w ⊤ + b.pressure B c w ⊤)
    (d.pressure D c w ⊤)) :
   AlmostEq (G.res g.v) (a.peak A c w+b.peak B c w) (d.peak D c w):= by
 have full (S) : i.pass ⊤ (j.pass ⊤ S) = ⊤ := by
   apply top_unique
   intro s z _
   obtain ⟨q,eq⟩ := h.2 z
   rw [Hom.copair_apply] at eq
   refine Obj.Sub.mem_sup.mpr ⟨_,Hom.mem_image.mpr ⟨q.fst,by simp,rfl⟩,_,?_,eq⟩
   exact (show j.image ⊤ ≤ j.pass ⊤ S from le_sup_left)
    (Hom.mem_image.mpr ⟨q.snd,by simp,rfl⟩)
 apply AlmostLE.antisymm
 · have no: i.stop ⊤ (j.pass ⊤ ⊥) = ⊥ ∧ j.stop ⊤ ⊥ = ⊥ := by
    have p:= i.dim_stop_pass ⊤ (j.pass ⊤ ⊥)
    have q:= j.dim_stop_pass ⊤ ⊥
    rw [full,Obj.Sub.dim_top,Obj.Sub.dim_top] at p
    rw [Obj.Sub.dim_top,Obj.Sub.dim_bot] at q
    rw [← Obj.Sub.dim_eq_zero,← Obj.Sub.dim_eq_zero]
    constructor <;> linarith only [p,q,m,(i.stop ⊤ (j.pass ⊤ ⊥)).dim_nonneg,(j.stop ⊤ ⊥).dim_nonneg]
   obtain ⟨U,u⟩ := a.peak_attain A c w
   obtain ⟨V,v⟩ := b.peak_attain B c w
   have hj:= hj V ⊥
   have hi:= hi U (j.pass V ⊥)
   rw [show j.stop V ⊥ = ⊥ from bot_unique ((j.stop_mono le_top le_rfl).trans no.2.le),
    pressure_bot,pressure_bot] at hj
   rw [show i.stop U (j.pass V ⊥) = ⊥ from bot_unique
    ((i.stop_mono le_top (j.pass_mono le_top le_rfl)).trans no.1.le),
    pressure_bot] at hi
   exact step25 (hi.add hj) (by linarith only [u,v,d.pressure_le D c w (i.pass U (j.pass V ⊥))])
 · obtain ⟨S,s⟩ := d.peak_attain D c w
   have hi:= hi ⊤ (j.pass ⊤ S)
   rw [full] at hi
   exact step25 ((hi.add (hj ⊤ S)).add top.symm.le)
    (by linarith only [s,a.pressure_le A c w (i.stop ⊤ (j.pass ⊤ S)),b.pressure_le B c w (j.stop ⊤ S)])
end OAI.NumberTheory.RankCircuits.Square.Curve.Bundle
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.Curve.Bundle
open NSA Growth HX HX.Obj
open scoped HX.Sizes
variable {G g: Scale} {κC: HX.Sig G} {C: HX G κC} {κH: HX.Sig G} {H: HX G κH} {t: Roof G} {W: Curve C H t}
variable [C.Compact]
variable {X Y: C.Obj} {X' Y' : HPrime → H.Obj} (a: W.Bundle X X') (b: W.Bundle Y Y')
def Crest (F: X.Flag) (c w r: G.R) (U: X.Sub) : Prop :=
 ∀ V,a.pressure F c w V+r*(V.dim-U.dim)^2≤a.pressure F c w U
private lemma square25 {K:Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {r x q:K} (hr:0<r) (rm:Grow q r⁻¹ 1) (j:AlmostLE q (r*x^2) 0):
  Much q x 1:=by
 have h:=j.mul_left_nonneg (inv_pos.mpr hr).le rm
 rw [inv_mul_cancel_left₀ hr.ne',mul_zero] at h
 change Much q (max (x^2-0) 0) 1 at h
 rw [sub_zero,max_eq_left (sq_nonneg x)] at h
 intro a
 apply h
 rw [sq]
 simpa only [one_mul] using OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.mul a a
theorem crest (F: X.Flag) (c v: G.R) {r: G.R} (hr: 0≤r) :
   ∃ w,|w-v| ≤ 2*r*X.dim ∧ ∃ U,a.Crest F c w r U:= by
 have: Legal X' := a.legal_hot
 have hh:=reward25 (t:=t) (W:=W) (Z:=fun _:fixed Unit => X) (L:=fun _ => X')
   (A:=fun _ => a) (D:=fun _ => F) (c:=fun _ => c) (w:=fun _ => v)
   (legalK _) (legal_fun fun J _ _ => this J) (legalK _) (legalK _) (legalK _) (legalK _)
 obtain ⟨x,_,h⟩ := (stocked_sub (fun _: fixed Unit => X) (legalK _)).max
   (fun _ U => a.pressure F c v U+r*U.dim^2) (by
    intro J u m U h
    have z:=Obj.Sub.twoway_dim (X:=fun _ :J => X) ((show Legal (fun _:fixed Unit => X) from legalK _).petit.pull u m) h
    exact (hh J u m U h).add ((TwoWay.reward_pow even_two z).mul_left (.const r) (fun _ => hr)))
 refine ⟨v - 2*r*(x (std ())).dim,?_,x (std ()),fun V => ?_⟩
 · have nn:0≤2*r:=by positivity
   rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_nonneg (mul_nonneg nn (x (std ())).dim_nonneg)]
   exact mul_le_mul_of_nonneg_left (x (std ())).dim_le nn
 unfold pressure at *
 linarith only [h (std ()) V]
namespace Crest
variable {a} {F: X.Flag} {c w r: G.R} {U: X.Sub}
variable (h: a.Crest F c w r U)
include h
theorem high (hr: 0≤r) : a.pressure F c w U=a.peak F c w:= by
 obtain ⟨V,v⟩ := a.peak_attain F c w
 linarith only [v,h V,mul_nonneg hr (sq_nonneg (V.dim-U.dim)),a.pressure_le F c w U]
theorem support (hr: 0≤r) (v: G.R) :
  a.peak F c (w-2*r*v)≤a.peak F c w+r*v^2+2*r*v*U.dim:= by
 obtain ⟨Z,z⟩ := a.peak_attain F c (w-2*r*v)
 linarith only [h.high hr,h Z,z,a.pressure_shift F c w (w-2*r*v) Z,
  show 0≤r*(Z.dim-U.dim-v)^2 by positivity]
theorem land {D: Y.Flag} (hr: 0<r)
  (rm: Grow (G.res g.v) (r⁻¹) 1)
  {V} (v: b.pressure D c w V=b.peak D c w)
  {f} (duct: b.Duct a g D F c w f) :
  AlmostEq (G.res g.v) ((f.image V).leak U) (0: G.R) := by
 rw [Obj.Sub.leak_eq]
 change AlmostEq (G.res g.v) ((f.pass V U).dim - U.dim) 0
 unfold AlmostEq
 rw [sub_zero]
 apply square25 hr rm
 exact step25 (duct V U) (by linarith only [v,h (f.pass V U),b.pressure_le D c w (f.stop V U)])
theorem land' {b: W.Bundle Y Y'} {D: Y.Flag} (gg: g≤G) (hr: 0<r) (rm: g.Mod (r⁻¹).val)
  {V} (v: b.pressure D c w V=b.peak D c w)
  {f} (duct: b.Duct a g D F c w f) :
  g.Tiny ((f.image V).leak U).val:= by
 exact (tiny25 gg).mp (h.land b hr ((change25 gg).mpr rm) v duct)
theorem proportion {D: Y.Flag}
  (hr: 0<r) (rm: Grow (G.res g.v) (r⁻¹) 1) {k: G.R} (k0: 0≤k)
  (comp: ∀ u,AlmostEq (G.res g.v) (a.peak F c u) (k*b.peak D c u))
  {V} (v: b.pressure D c w V=b.peak D c w) :
  AlmostEq (G.res g.v) (k*V.dim) U.dim:= by
 let x:= k*V.dim - U.dim
 have i: k*b.peak D c w+2*r*x*(k*V.dim)≤k*b.peak D c (w-2*r*x) := by
  have l:=b.pressure_le D c (w-2*r*x) V
  have e:=b.pressure_shift D c w (w-2*r*x) V
  rw [v] at e
  linarith only [mul_le_mul_of_nonneg_left l k0,congrArg (fun t => k*t) e]
 rw [show 2*r*x*(k*V.dim)=r*x^2+r*x^2+2*r*x*U.dim by unfold x; ring] at i
 have j: AlmostLE (G.res g.v) (r*x^2) (0: G.R) := by
  exact step25 ((comp w).le.add (comp (w-2*r*x)).symm.le) (by linarith only [i,h.support hr.le x])
 unfold x at j
 exact square25 hr rm j
end Crest
end OAI.NumberTheory.RankCircuits.Square.Curve.Bundle
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.Curve.Bundle
open NSA Growth HX HX.Obj
open scoped HX.Sizes
variable {G g: Scale} {κC: HX.Sig G} {C: HX G κC} {κH: HX.Sig G} {H: HX G κH} {t: Roof G} {W: Curve C H t}
variable [C.Compact]
variable {X Y: C.Obj} {X' Y' : HPrime → H.Obj} (a: W.Bundle X X') (b: W.Bundle Y Y')
private lemma lpress25 (F D:X.Flag) (c:G.R) {b:Hy ℝ} (bm:G.Mod b):
  Legal (fun u => a.pressure F c (2*c*G.windowRes b bm u) (D.cut u)):=by
 refine legal_fun fun I _ h => ?_
 have z:=(((Scale.legal_windowRes.map (legal_auto b I)).app (plot_proof fun _ => bm)).app h)
 have e:=((Flag.legal_cut.map (legal_auto X I)).app (legal_auto D I)).app h
 exact ((((((legal_pressure.map (legal_auto X I)).app (a.legal_hot I)).app (legal_auto a I)).app
   (legal_auto F I)).app (legal_auto c I)).app ((Scale.legal_mul.map (legal_auto (2*c) I)).app z)).app e
private lemma ldim25 (D:X.Flag) {b:Hy ℝ} (bm:G.Mod b):
  Legal (fun t => 2*G.windowRes b bm t*(D.cut t).dim):=by
 refine legal_fun fun I _ h => ?_
 have z:=(((Scale.legal_windowRes.map (legal_auto b I)).app (plot_proof fun _ => bm)).app h)
 have e:=((Flag.legal_cut.map (legal_auto X I)).app (legal_auto D I)).app h
 exact (Scale.legal_mul.map ((Scale.legal_mul.map (legal_auto 2 I)).app z)).app
  ((Obj.Sub.legal_dim.map (legal_auto X I)).app e)
private lemma lmom25 (F D:X.Flag): Legal (fun t => F.moment (D.cut t)):=
 legal_fun fun I _ h => F.legal_moment_at.map (((Flag.legal_cut.map (legal_auto X I)).app (legal_auto D I)).app h)
theorem integrate_pressure (F: X.Flag) (c: G.R)
  {b: (fixed ℝ)} (b0: 0≤b) (bm: G.Mod b)
  (D: X.Flag) (db: D.box b) :
  a.dg D+G.res b*a.vol
    + 2*c*(D.pair F+G.res b*F.tr) - c*(D.pair D - G.res b ^ 2*X.dim) =
    lineInt (-b) b (fun u => a.pressure F c (2*c*G.windowRes b bm u) (D.cut u)) bm.neg bm := by
 have: Legal X' := a.legal_hot
 have h:= a.dg_window db (neg_le_self b0) t.fast bm.neg bm
 have j:= Obj.Flag.Within.window db (neg_le_self b0) F.moment (by simp) bm.neg bm F.legal_moment_at
 rw [Scale.res_neg,neg_mul,sub_neg_eq_add] at h j
 rw [F.moment_top] at j
 rw [h,db.second b0 bm,Flag.pair,j]
 simp (disch:=first | exact a.lc38 D t.fast | exact lmom25 F D | exact ldim25 D bm |
    exact a.lpress25 F D c bm) only [lineInt_layer,← Piece.integral_add,← Piece.integral_sub,← Piece.integral_smul]
 apply congrArg Piece.integral
 apply Piece.ext
 intro u
 simp only [Piece.window_val,Piece.add_val,Piece.sub_val,Piece.smul_val]
 unfold pressure; split <;> ring
def prologue (F: X.Flag) (c: G.R) (b: G.R) :=
 b*(a.vol / X.volumeUnit)+2*c*b*F.ntr+c*F.nnorm^2+c*b^2*(X.dim / X.volumeUnit)
theorem integrate_npressure (F: X.Flag) (c: G.R)
  {b: (fixed ℝ)} (b0: 0≤b) (bm: G.Mod b)
  (D: X.Flag) (db: D.box b) :
  a.prologue F c (G.res b) - (-a.dg D / X.volumeUnit+c*D.nd F ^ 2) =
    lineInt (-b) b (fun u => a.pressure F c (2*c*G.windowRes b bm u) (D.cut u)) bm.neg bm
     * X.volumeUnit⁻¹:= by
 rw [← a.integrate_pressure _ _ b0 bm D db,prologue,← F.npair_self,D.nd_sq_npair]
 simp only [Flag.npair_eq,Flag.ntr_eq]
 ring
variable {r: Roof G} {W' : Curve C H r}
theorem peak_transfer [W.Graded]
  (b: W'.Bundle Y Y')
  (gh: g<t.h)
  (F: X.Flag) (D: Y.Flag)
  (c: G.R) (c0: 0≤c) (cm: g.Mod c.val)
  (s: (fixed ℝ)) (s0: 0≤ s) (sm: g.Mod s)
  (dm: g.Mod X.dim.val) (im: g.Mod (X.volumeUnit⁻¹).val)
  (fit: F.Fits t.h)
  (fee: G.R)
  (comp: ∀ w: G.R,g.Mod w.val →
   AlmostLE (G.res g.v) (b.peak D c w / Y.volumeUnit) (a.peak F c w / X.volumeUnit+fee))
  (E: Y.Flag) (es: E.box s) :
  ∃ Z: X.Flag,Z.box s ∧
   AlmostLE (G.res g.v) (-a.dg Z / X.volumeUnit+c*Z.nd F^2)
    (-b.dg E / Y.volumeUnit+c*E.nd D^2 +
     (a.prologue F c (G.res s) - b.prologue D c (G.res s))+2*G.res s*fee):= by
 obtain ⟨Z,zs,z⟩ := a.pressure_flag g gh c c0 cm s s0 sm dm F fit
 refine ⟨Z,zs,?_⟩
 have: Legal X' := a.legal_hot
 have: Legal Y' := b.legal_hot
 have gg:=gh.le.trans t.gaps.2.2.le
 have sg:G.Mod s:=sm.mono gg
 suffices AlmostLE (G.res g.v) (b.prologue D c (G.res s) - (-b.dg E / Y.volumeUnit+c*E.nd D ^ 2))
   (a.prologue F c (G.res s) - (-a.dg Z / X.volumeUnit+c*Z.nd F^2)+2*G.res s*fee) by exact step25 this (by linarith only)
 have fee_eq: 2*G.res s*fee=lineInt (-s) s (fun _ => fee) sg.neg sg := by
  rw [lineInt_const (neg_le_self s0),Scale.res_neg]
  ring
 rw [b.integrate_npressure D c s0 sg E es,a.integrate_npressure F c s0 sg Z zs,fee_eq]
 have k:=b.lpress25 D E c sg
 have l:=a.lpress25 F Z c sg
 have r:Legal (fun _:Hy ℝ => fee):= legalK _
 simp (disch:=first | exact k | exact l | exact r) only [lineInt_layer,← Piece.integral_add,← Piece.integral_mulRight]
 apply Piece.Layer.both (R:=OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (G.res g.v))
 intro u
 simp only [Piece.Layer.Rule.Goal,Piece.window_val,Piece.add_val,Piece.mulRight_val]
 split
 swap; · exact .inl (by simp)
 rename_i h
 rw [Scale.windowRes_eq _ h.1.le h.2]
 have mu:=box25 sm h.1.le h.2
 refine .inr ⟨?_,up25 gg mu⟩
 have w: g.Mod (2*c*G.res u).val:= ((two25 g).mul cm).mul (modres25 gg mu)
 have e:= mul_le_mul_of_nonneg_right (b.pressure_le D c (2*c*G.res u) (E.cut u))
   (inv_pos.mpr Y.volumeUnit_pos).le
 have p:= comp _ w
 rw [div_eq_mul_inv,div_eq_mul_inv] at p
 have i:= (z u h.1 h.2).mul_right
  (show Grow (G.res g.v) X.volumeUnit⁻¹ 1 from (change25 gg).mpr im)
 exact step25 (p.add i.symm.le) (by linarith only [e])
end OAI.NumberTheory.RankCircuits.Square.Curve.Bundle
end
end
end
