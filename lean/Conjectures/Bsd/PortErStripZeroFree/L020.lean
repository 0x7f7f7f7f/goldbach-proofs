import Conjectures.Bsd.PortErStripZeroFree.L010
import Conjectures.Bsd.PortErStripZeroFree.L019

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- Flow/Constructions.lean
section
noncomputable section
namespace GaussianFoundations.Flow
open Filter Topology Set Metric
open scoped Pointwise

structure Pre (Z : Type) [Group Z] [TopologicalSpace Z] where
  pos : Z → ℝ
  pos_mul : ∀ z z', pos (z * z') = pos z + pos z'
  continuous_pos : Continuous pos
  isCompact_ker : IsCompact {z | pos z = 0}
  real : ℝ → Z
  real_add : ∀ s t, real (s + t) = real s * real t
  pos_real : ∀ t, pos (real t) = t
  real_comm : ∀ t z, real t * z = z * real t
  continuous_real : Continuous real

namespace Pre
variable {Z : Type} [Group Z] [TopologicalSpace Z] (P : Pre Z)

theorem pos_one : P.pos 1 = 0 := by simpa using P.pos_mul 1 1
theorem pos_inv (z : Z) : P.pos z⁻¹ = -P.pos z := eq_neg_of_add_eq_zero_left (by simp [← P.pos_mul, P.pos_one])
theorem real_zero : P.real 0 = 1 := by simpa using P.real_add 0 0
theorem real_neg (t : ℝ) : P.real (-t) = (P.real t)⁻¹ := eq_inv_of_mul_eq_one_left (by simp [← P.real_add, P.real_zero])

def phase : Z →* Z := .mk' (fun z => P.real (-P.pos z) * z) fun z z' => by
  rw [P.pos_mul, neg_add, P.real_add, mul_assoc, mul_assoc, ← mul_assoc z, ← P.real_comm _ z, mul_assoc]

theorem phase_apply (z : Z) : P.phase z = P.real (-P.pos z) * z := rfl
theorem pos_phase (z : Z) : P.pos (P.phase z) = 0 := by simp [phase_apply, P.pos_mul, P.pos_real]

structure IsNorm (ν : GroupNorm Z) : Prop where
  comm : ∀ a b, ν (a * b) = ν (b * a)
  continuous : Continuous ν
  abs_pos_le : ∀ z, |P.pos z| ≤ ν z
  real_le : ∀ t, ν (P.real t) ≤ |t|

variable [IsTopologicalGroup Z]

theorem isCompact_setOf_abs_pos_le₂ (r : ℝ) : IsCompact {z | |P.pos z| ≤ r} :=
  (((isCompact_Icc (a := -r) (b := r)).image P.continuous_real).mul P.isCompact_ker).of_isClosed_subset
    (isClosed_le P.continuous_pos.abs continuous_const)
    fun z m => ⟨_, ⟨_, abs_le.1 m, rfl⟩, _, P.pos_phase z, by simp [phase_apply, P.real_neg]⟩

variable {P} {ν : GroupNorm Z}

theorem IsNorm.exists_ball (h : P.IsNorm ν) {V : Set Z} (o : IsOpen V) (m : 1 ∈ V) : ∃ ε > 0, ∀ z, ν z < ε → z ∈ V := by
  obtain ⟨ε, p, k⟩ := ((P.isCompact_setOf_abs_pos_le₂ 1).diff o).exists_forall_le' (a := 0) h.continuous.continuousOn
    fun z n => map_pos_of_ne_one ν (ne_of_mem_of_not_mem m n.2).symm
  refine ⟨min ε 1, by positivity, fun z l => by_contra fun n => ?_⟩
  rw [lt_min_iff] at l
  exact (k z ⟨(h.abs_pos_le z).trans l.2.le, n⟩).not_gt l.1

abbrev IsNorm.metric (h : P.IsNorm ν) : MetricSpace Z :=
  .ofDistTopology (fun a b => ν (a⁻¹ * b)) (by simp) (fun a b => by rw [← map_inv_eq_map]; simp)
    (fun a b c => by simpa [mul_assoc] using map_mul_le_add ν (a⁻¹ * b) (b⁻¹ * c))
    (fun s => ⟨fun o x m => by
      obtain ⟨ε, p, k⟩ := h.exists_ball (o.preimage (continuous_const_mul x)) (by simpa)
      exact ⟨ε, p, fun y l => by simpa using k _ l⟩, fun k => isOpen_iff_forall_mem_open.2 fun x m => by
      obtain ⟨ε, p, k⟩ := k x m
      exact ⟨{y | ν (x⁻¹ * y) < ε}, k, isOpen_lt (h.continuous.comp (by fun_prop)) continuous_const, by simpa⟩⟩)
    fun a b e => inv_mul_eq_one.1 ((map_eq_zero_iff_eq_one ν).1 e)

def IsNorm.flow (h : P.IsNorm ν) : Flow :=
  letI := h.metric
  have d (a b : Z) : dist a b = ν (a⁻¹ * b) := rfl
  have le (a b : Z) : |P.pos a - P.pos b| ≤ dist a b := by
    simpa [P.pos_mul, P.pos_inv, neg_add_eq_sub, abs_sub_comm, d] using h.abs_pos_le (a⁻¹ * b)
  { P with
    carrier := Z
    proper := ⟨fun x r => (P.isCompact_setOf_abs_pos_le₂ (|P.pos x| + r)).of_isClosed_subset isClosed_closedBall fun z m => by
      have := (le z x).trans m
      change |P.pos z| ≤ _
      linarith [abs_sub_abs_le_abs_sub (P.pos z) (P.pos x)]⟩
    left := ⟨fun c => .of_dist_eq fun a b => by simp [d, mul_assoc]⟩
    right := ⟨fun c => .of_dist_eq fun a b => by
      simpa [d, mul_assoc] using h.comm c.unop⁻¹ (a⁻¹ * b * c.unop)⟩
    abs_pos_sub_le := le
    dist_real := fun s t => le_antisymm (by
      rw [d, ← P.real_neg, ← P.real_add, neg_add_eq_sub, abs_sub_comm]; exact h.real_le _)
      (by simpa [P.pos_real] using le (P.real s) (P.real t)) }

variable (P)

def supNorm (ν : GroupSeminorm Z) (h : ∀ z, P.pos z = 0 → ν z = 0 → z = 1) : GroupNorm Z where
  toFun z := max |P.pos z| (ν (P.phase z))
  map_one' := by simp [P.pos_one]
  mul_le' a b := by
    rw [P.pos_mul, map_mul]
    exact (max_le_max (abs_add_le _ _) (map_mul_le_add ν _ _)).trans max_add_add_le_max_add_max
  inv' := by simp [P.pos_inv]
  eq_one_of_map_eq_zero' z e := by
    obtain ⟨a, b⟩ := max_le_iff.1 e.le
    rw [abs_nonpos_iff] at a
    exact h z a (le_antisymm (by simpa [phase_apply, a, P.real_zero] using b) (apply_nonneg ν z))

theorem isNorm_supNorm (ν : GroupSeminorm Z) (h) (comm : ∀ a b, ν (a * b) = ν (b * a)) (c : Continuous ν) : P.IsNorm (P.supNorm ν h) where
  comm a b := by
    change max |P.pos (a * b)| (ν (P.phase (a * b))) = max |P.pos (b * a)| (ν (P.phase (b * a)))
    rw [P.pos_mul, P.pos_mul, add_comm, P.phase.map_mul, P.phase.map_mul, comm]
  continuous := P.continuous_pos.abs.max (c.comp ((P.continuous_real.comp P.continuous_pos.neg).mul continuous_id))
  abs_pos_le _ := le_max_left ..
  real_le t := max_le (by change |P.pos (P.real t)| ≤ |t|; rw [P.pos_real]) (by simp [phase_apply, P.pos_real, P.real_neg])

end Pre

section
variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TopologicalSpace.MetrizableSpace G]

theorem exists_groupNorm : ∃ ν : GroupNorm G, (∀ a b, ν (a * b) = ν (b * a)) ∧ Continuous ν := by
  let := TopologicalSpace.metrizableSpaceMetric G
  let F : C(G, C(G × G, G)) := .curry ⟨fun p => p.2.1 * p.1 * p.2.2, by fun_prop⟩
  have le (a b x y : G) : dist (F (a * x * b)) (F (a * y * b)) ≤ dist (F x) (F y) :=
    (ContinuousMap.dist_le dist_nonneg).2 fun p => by
      simpa [F, mul_assoc] using ContinuousMap.dist_apply_le_dist (f := F x) (g := F y) (p.1 * a, b * p.2)
  have eq (a b x y : G) := le_antisymm (le a b x y) (by simpa [mul_assoc] using le a⁻¹ b⁻¹ (a * x * b) (a * y * b))
  refine ⟨⟨⟨fun g => dist (F g) (F 1), dist_self _, fun a b => ?_, fun a => ?_⟩, fun a h => ?_⟩, fun a b => ?_,
    F.continuous.dist continuous_const⟩
  · have := eq a 1 b 1
    simp only [mul_one] at this
    linarith [dist_triangle (F (a * b)) (F a) (F 1)]
  · simpa [dist_comm] using eq a⁻¹ 1 a 1
  · simpa [F] using DFunLike.congr_fun (dist_eq_zero.1 h) (1, 1)
  · change dist (F _) _ = dist (F _) _
    simpa [mul_assoc] using eq a a⁻¹ (b * a) 1

def preProd : Pre (Multiplicative ℝ × G) where
  pos z := z.1.toAdd
  pos_mul _ _ := rfl
  continuous_pos := continuous_toAdd.comp continuous_fst
  isCompact_ker := by convert (isCompact_singleton (x := (1 : Multiplicative ℝ))).prod (isCompact_univ (X := G)) using 1; ext; simp
  real t := (.ofAdd t, 1)
  real_add := by simp
  pos_real _ := rfl
  real_comm t z := Prod.ext (mul_comm ..) (by simp)
  continuous_real := continuous_ofAdd.prodMk continuous_const

def prod : Flow :=
  ((preProd G).isNorm_supNorm ((exists_groupNorm G).choose.toGroupSeminorm.comp (.snd ..))
    (fun _ a b => Prod.ext a ((exists_groupNorm G).choose.eq_one_of_map_eq_zero' _ b))
    (fun _ _ => (exists_groupNorm G).choose_spec.1 ..) ((exists_groupNorm G).choose_spec.2.comp continuous_snd)).flow

def prodEquiv : prod G ≃ₜ* Multiplicative ℝ × G := .refl _

def snd : prod G →ₜ* G := .snd (Multiplicative ℝ) G

def inr : G →ₜ* prod G := .inr (Multiplicative ℝ) G

variable {G}

theorem prod_pos (z : prod G) : (prod G).pos z = (prodEquiv G z).1.toAdd := rfl
@[simp] theorem prodEquiv_real (t : ℝ) : prodEquiv G ((prod G).real t) = (.ofAdd t, 1) := rfl
@[simp] theorem pos_inr (g : G) : (prod G).pos (inr G g) = 0 := rfl
@[simp] theorem snd_inr (g : G) : snd G (inr G g) = g := rfl
@[simp] theorem snd_real (t : ℝ) : snd G ((prod G).real t) = 1 := rfl
theorem prod_ext {z z' : prod G} (a : (prod G).pos z = (prod G).pos z') (b : snd G z = snd G z') : z = z' := Prod.ext a b
theorem real_mul_inr (z : prod G) : (prod G).real ((prod G).pos z) * inr G (snd G z) = z := by apply prod_ext <;> simp

instance [IsMulCommutative G] : IsMulCommutative (prod G) :=
  ⟨⟨fun a b => prod_ext (by simp [add_comm]) (by simpa using mul_comm' _ _)⟩⟩

end

variable (Z : Flow) (S : Subgroup Z) [S.Normal] (closed : IsClosed (S : Set Z)) (le : S ≤ Z.ker)

def preQuotient : Pre (Z ⧸ S) where
  pos c := (QuotientGroup.lift S Z.posHom le c).toAdd
  pos_mul := by simp
  continuous_pos := (QuotientGroup.isQuotientMap_mk S).continuous_iff.2 Z.continuous_pos
  isCompact_ker := by
    convert Z.isCompact_ker.image (QuotientGroup.continuous_mk (N := S)) using 1
    exact (image_preimage_eq _ QuotientGroup.mk_surjective).symm
  real t := Z.real t
  real_add := by simp [Z.real_add]
  pos_real := Z.pos_real
  real_comm t := QuotientGroup.forall_mk.2 fun z => congrArg _ (Z.real_comm t z)
  continuous_real := QuotientGroup.continuous_mk.comp Z.continuous_real

theorem infDist_map {f : Z → Z} (i : Isometry f) (s : Function.Surjective f) (h : ∀ z, f z ∈ S ↔ z ∈ S) (z : Z) :
    infDist (f z) S = infDist z S := by
  rw [← infDist_image i (x := z)]
  congr 1
  exact (image_preimage_eq _ s).symm.trans (congrArg _ (Set.ext h))

include closed in
theorem exists_infDist (z : Z) : ∃ s ∈ S, infDist z S = dist z s := closed.exists_infDist_eq_dist ⟨1, S.one_mem⟩ z

def quotientNorm : GroupNorm (Z ⧸ S) where
  toFun := Quotient.lift (infDist · S) fun a b h => by
    have h : a⁻¹ * b ∈ S := QuotientGroup.leftRel_apply.1 h
    simpa using (Z.infDist_map S (isometry_mul_right (a⁻¹ * b)) (mul_right_surjective _) (fun _ => S.mul_mem_cancel_right h) a).symm
  map_one' := infDist_zero_of_mem S.one_mem
  mul_le' := by
    rintro ⟨a⟩ ⟨b⟩
    obtain ⟨s, m, p⟩ := Z.exists_infDist S closed a
    obtain ⟨t, n, q⟩ := Z.exists_infDist S closed b
    change infDist (a * b) S ≤ infDist a S + infDist b S
    rw [p, q]
    exact (infDist_le_dist_of_mem (S.mul_mem m n)).trans (Z.dist_mul_mul_le ..)
  inv' := by rintro ⟨a⟩; exact Z.infDist_map S isometry_inv inv_surjective (fun _ => S.inv_mem_iff) a
  eq_one_of_map_eq_zero' := by
    rintro ⟨a⟩ h; exact (QuotientGroup.eq_one_iff a).2 ((closed.mem_iff_infDist_zero ⟨1, S.one_mem⟩).2 h)

theorem isNorm_quotientNorm : (Z.preQuotient S le).IsNorm (Z.quotientNorm S closed) where
  comm := by
    rintro ⟨a⟩ ⟨b⟩
    change infDist (a * b) S = infDist (b * a) S
    simpa [mul_assoc] using Z.infDist_map S ((isometry_mul_right a⁻¹).comp (isometry_mul_left a))
      ((mul_right_surjective _).comp (mul_left_surjective _)) (fun z => (‹S.Normal›.mem_comm_iff).trans (by simp)) (b * a)
  continuous := (QuotientGroup.isQuotientMap_mk S).continuous_iff.2 (continuous_infDist_pt (S : Set Z))
  abs_pos_le := by
    rintro ⟨a⟩
    obtain ⟨s, m, p⟩ := Z.exists_infDist S closed a
    change |Z.pos a| ≤ infDist a S
    simpa [p, Z.mem_ker.1 (le m)] using Z.abs_pos_sub_le a s
  real_le t := (infDist_le_dist_of_mem (x := Z.real t) S.one_mem).trans (by simpa using (Z.dist_real t 0).le)

def quotient : Flow := (Z.isNorm_quotientNorm S closed le).flow

def toQuotient : Hom Z (Z.quotient S closed le) :=
  ⟨⟨QuotientGroup.mk' S, QuotientGroup.continuous_mk⟩, QuotientGroup.mk_surjective, fun _ => rfl, fun _ => rfl⟩

variable {Z S closed le}

@[simp] theorem toQuotient_eq_one {z : Z} : Z.toQuotient S closed le z = 1 ↔ z ∈ S := QuotientGroup.eq_one_iff z
theorem toQuotient_eq {z z' : Z} : Z.toQuotient S closed le z = Z.toQuotient S closed le z' ↔ z⁻¹ * z' ∈ S := QuotientGroup.eq

theorem dist_toQuotient_le (z z' : Z) : dist (Z.toQuotient S closed le z) (Z.toQuotient S closed le z') ≤ dist z z' :=
  (infDist_le_dist_of_mem (x := z⁻¹ * z') S.one_mem).trans (by rw [← dist_mul_left z, dist_comm]; simp)

theorem exists_lift (z : Z) (c : Z.quotient S closed le) :
    ∃ z', Z.toQuotient S closed le z' = c ∧ dist z z' = dist (Z.toQuotient S closed le z) c := by
  obtain ⟨y, rfl⟩ := (Z.toQuotient S closed le).surjective c
  obtain ⟨s, m, p⟩ := Z.exists_infDist S closed (z⁻¹ * y)
  refine ⟨y * s⁻¹, by simpa, Eq.trans ?_ p.symm⟩
  rw [← dist_mul_left z _ s, ← dist_mul_right z _ s, dist_comm]; simp

theorem Hom.isMulCommutative {Z' : Flow} [IsMulCommutative Z] (f : Hom Z Z') : IsMulCommutative Z' :=
  ⟨⟨f.surjective.forall₂.2 fun a b => by rw [← map_mul, mul_comm', map_mul]⟩⟩

instance [IsMulCommutative Z] : IsMulCommutative (Z.quotient S closed le) := (Z.toQuotient S closed le).isMulCommutative

end GaussianFoundations.Flow
end
end

-- Flow/LieNoSmallSubgroups.lean
section
noncomputable section
namespace GaussianFoundations.Flow
open Filter Topology Set Metric

variable {Z Z' : Flow}

theorem lie_of_open {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (φ : AddChar E Z) (c : Continuous φ)
    (o : 𝓝 1 ≤ map φ (𝓝 0)) : Z.Lie := by
  by_contra h
  simp only [Lie, not_exists, not_and, not_forall, Subgroup.eq_bot_iff_forall] at h
  have (n : ℕ) : ∃ w, w ≠ 0 ∧ ‖w‖ ≤ 1 / (n + 1) ∧ (∀ k : ℤ, dist (φ (k • w)) 1 ≤ 1 / (n + 1)) ∧ ∀ w', φ w' = φ w → ‖w‖ ≤ ‖w'‖ := by
    have p : (0 : ℝ) < 1 / (n + 1) := by positivity
    obtain ⟨S, sub, z, m, ne⟩ := h _ (inter_mem (closedBall_mem_nhds _ p) (o (image_mem_map (closedBall_mem_nhds _ p))))
    obtain ⟨y, l, rfl⟩ := (sub m).2
    obtain ⟨w, e : φ w = φ y, d⟩ := (isClosed_eq c continuous_const).exists_infDist_eq_dist ⟨y, rfl⟩ 0
    have min (w') (e : φ w' = φ y) : ‖w‖ ≤ ‖w'‖ := by simpa using d.symm.trans_le (infDist_le_dist_of_mem e)
    refine ⟨w, by rintro rfl; simp [← e] at ne, (min y rfl).trans (by simpa using l), fun k => ?_, e ▸ min⟩
    rw [φ.map_zsmul_eq_zpow, e]; exact (sub (S.zpow_mem m k)).1
  choose w ne le near min using this
  obtain ⟨u, -, s, mono, lim⟩ := (isCompact_sphere (0 : E) 1).tendsto_subseq (x := fun n => ‖w n‖⁻¹ • w n) (by simp [norm_smul, ne])
  have zero := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp mono.tendsto_atTop
  have line (t : ℝ) : φ (t • u) = 1 := by
    have a : Tendsto (fun n => ⌊t / ‖w (s n)‖⌋ * ‖w (s n)‖) atTop (𝓝 t) := by
      simpa using (squeeze_zero (fun n => Int.sub_floor_div_mul_nonneg t (norm_pos_iff.2 (ne (s n))))
        (fun n => (Int.sub_floor_div_mul_lt t (norm_pos_iff.2 (ne _))).le.trans (le _)) zero).const_sub t
    refine tendsto_nhds_unique ((c.tendsto _).comp (a.smul lim)) (tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) zero))
    simpa [smul_smul, ne, Int.cast_smul_eq_zsmul] using near (s n) ⌊t / ‖w (s n)‖⌋
  obtain ⟨n, l⟩ := (Metric.tendsto_nhds.1 lim 1 one_pos).exists
  refine (min (s n) (‖w (s n)‖ • (‖w (s n)‖⁻¹ • w (s n) + -u)) ?_).not_gt ?_
  · rw [smul_add, φ.map_add_eq_mul, smul_neg, ← neg_smul, line]; simp [ne]
  · rw [norm_smul, norm_norm, ← sub_eq_add_neg, ← dist_eq_norm]; exact mul_lt_of_lt_one_right (norm_pos_iff.2 (ne _)) l

theorem Lie.exists_finset (lie : Z'.Lie) (f : Hom Z Z') {ι : Type*} (S : ι → Subgroup Z) (closed : ∀ i, IsClosed (S i : Set Z))
    (h : ∀ u, Z.pos u = 0 → (∀ i, u ∈ S i) → f u = 1) : ∃ T : Finset ι, ∀ u, Z.pos u = 0 → (∀ i ∈ T, u ∈ S i) → f u = 1 := by
  obtain ⟨V, n, k⟩ := lie
  rw [← mem_interior_iff_mem_nhds] at n
  obtain ⟨T, cover⟩ := (Z.isCompact_ker.diff ((isOpen_interior (s := V)).preimage (map_continuous f))).elim_finite_subcover
    (fun i => (S i : Set Z)ᶜ) (fun i => (closed i).isOpen_compl) fun u m => by
      by_contra a
      exact m.2 (by rwa [mem_preimage, h u m.1 (by simpa using a)])
  refine ⟨T, fun u p m => (k ((Z.ker ⊓ ⨅ i ∈ T, S i).map f.toMonoidHom) ?_).le ⟨u, ⟨p, by simpa⟩, rfl⟩⟩
  rintro _ ⟨u, ⟨p, m⟩, rfl⟩
  refine interior_subset (by_contra fun a => absurd (cover ⟨p, a⟩) (by simpa using m))

end GaussianFoundations.Flow
end
end

-- ChargedBits/LexicographicMaximum.lean
section
noncomputable section
namespace GaussianFoundations.TestsBoundedBy
open Filter
variable {Ω J : Type*}

theorem neBot_chain {H : Filter Ω} [H.NeBot] {K : J → Filter Ω} (h : ∀ i, (H ⊓ K i).NeBot) (t : ∀ i j, K i ≤ K j ∨ K j ≤ K i) :
    (H ⊓ ⨅ i, K i).NeBot := by
  cases isEmpty_or_nonempty J; simpa [iInf_of_empty]
  rw [inf_iInf]
  exact iInf_neBot_of_directed' (fun i j => (t i j).elim (⟨i, le_rfl, inf_le_inf_left _ ·⟩) (⟨j, inf_le_inf_left _ ·, le_rfl⟩)) h

section
variable [LinearOrder J] (F : Filter Ω) (f : J → Ω → ℝ)

def lexNearMaxFilter (x : Ω) (j : J) : Filter Ω := F ⊓ ⨅ i < j, ⨅ c < f i x, 𝓟 {y | c ≤ f i y}

def Optimal (x : Ω) : Prop := ∀ j, ∀ c > f j x, ∀ᶠ y in lexNearMaxFilter F f x j, f j y ≤ c

theorem tendsto_lexNearMaxFilter {u : Ω → Ω} (x j) (t : Tendsto u F F) (h : ∀ i < j, ∀ y, f i (u y) = f i y) :
    Tendsto u (lexNearMaxFilter F f x j) (lexNearMaxFilter F f x j) := by
  rw [tendsto_iff_comap] at *
  simp +contextual only [lexNearMaxFilter, comap_inf, comap_iInf, comap_principal, Set.preimage_ofPred_eq, h]; gcongr

theorem exists_optimal [WellFoundedLT J] [F.NeBot] : ∃ G ≤ F, G.NeBot ∧
    (∀ j (u : Ω → Ω) c, Tendsto u F F → (∀ i < j, ∀ y, f i (u y) = f i y) → (∀ y, c ≤ f j (u y)) → ∀ d < c, ∀ᶠ y in G, d ≤ f j y) ∧
    ∀ x, (∀ j c, (∀ᶠ y in G, c ≤ f j y) → c ≤ f j x) → Optimal F f x := by
  let step (H : Filter Ω) (j : J) := H ⊓ ⨅ d : {d // ∃ c > d, ∃ᶠ y in H, c ≤ f j y}, 𝓟 {y | d.1 ≤ f j y}
  obtain ⟨G, e⟩ : ∃ G : J → Filter Ω, ∀ j, G j = step (F ⊓ ⨅ i : Set.Iio j, G i) j :=
    ⟨(wellFounded_lt (α := J)).fix (C := fun _ => Filter Ω) fun j G => step (F ⊓ ⨅ i : Set.Iio j, G i.1 i.2) j, WellFounded.fix_eq _ _⟩
  let H (j : J) := F ⊓ ⨅ i : Set.Iio j, G i
  have le j : G j ≤ H j := (e j).trans_le inf_le_left
  have anti : Antitone G := antitone_iff_forall_lt.2 fun i j l => (le j).trans (inf_le_of_right_le (iInf_le_of_le ⟨i, l⟩ le_rfl))
  have total i j := (le_total j i).imp (@anti _ _) (@anti _ _)
  have ne j : (H j).NeBot ∧ (F ⊓ G j).NeBot := by
    induction j using WellFoundedLT.induction with | _ j ih
    have : (H j).NeBot := neBot_chain (fun i => (ih i i.2).2) fun _ _ => total ..
    rw [inf_eq_right.2 ((le j).trans inf_le_left), e]
    exact ⟨this, neBot_chain (fun ⟨d, c, l, h⟩ => frequently_iff_neBot.1 (h.mono fun _ => l.le.trans)) fun a b =>
      (le_total b.1 a.1).imp (fun l => principal_mono.2 fun _ => l.trans) fun l => principal_mono.2 fun _ => l.trans⟩
  have ev {j c d} (l : d < c) (h : ∃ᶠ y in H j, c ≤ f j y) : ∀ᶠ y in F ⊓ ⨅ j, G j, d ≤ f j y :=
    mem_inf_of_right (mem_iInf_of_mem j (e j ▸ mem_inf_of_right (mem_iInf_of_mem ⟨d, c, l, h⟩ (mem_principal_self _))))
  refine ⟨F ⊓ ⨅ j, G j, inf_le_left, neBot_chain (ne · |>.2) total, fun j u c t h l d lt => ev lt ?_, fun x h j c l => ?_⟩
  · suffices Tendsto u (H j) (H j) from have := (ne j).1; ‹Tendsto u (H j) (H j)›.frequently (.of_forall l)
    clear l
    induction j using WellFoundedLT.induction with | _ j ih
    refine t.inf (tendsto_iInf_iInf fun i => ?_)
    rw [e]
    exact (ih i i.2 fun k l => h k (l.trans i.2)).inf (tendsto_iInf_iInf fun d => by simp [h i i.2])
  · suffices s : lexNearMaxFilter F f x j ≤ H j by
      obtain ⟨d, a, b⟩ := exists_between l
      exact s ((not_frequently.1 fun r => a.not_ge (h _ _ (ev b r))).mono fun _ => le_of_not_ge)
    clear l
    induction j using WellFoundedLT.induction with | _ j ih
    refine le_inf inf_le_left (le_iInf fun i => ?_)
    rw [e]
    refine le_inf (le_trans (inf_le_inf_left _ (biInf_mono fun k l => l.trans i.2)) (ih i i.2)) (le_iInf fun ⟨d, c, l, r⟩ => ?_)
    obtain ⟨m, a, b⟩ := exists_between l
    exact inf_le_of_right_le (iInf₂_le_of_le i.1 i.2 (iInf₂_le_of_le d (a.trans_le (h _ _ (ev b r))) le_rfl))

end

variable {C : Type*} {T : C → Type*} [∀ c, Fintype (T c)] (l : Filter C) (w : ∀ c, T c → ℝ) (B : ∀ c, T c → Ω) (hw : ∀ c j, 0 ≤ w c j)

open Classical in
def likely : Filter Ω where
  sets := {A | ∀ γ > 0, ∀ᶠ c in l, ∑ j, w c j * (if B c j ∈ A then 0 else 1) ≤ γ}
  univ_sets γ p := by simp [p.le]
  sets_of_superset h s γ p := (h γ p).mono fun c => le_trans <| Finset.sum_le_sum fun j _ => by
    have := hw c j; have := @s (B c j); split_ifs <;> simp_all
  inter_sets h h' γ p := by
    filter_upwards [h _ (half_pos p), h' _ (half_pos p)] with c a b
    grw [← add_halves γ, ← add_le_add a b, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => by have := hw c j; split_ifs <;> simp_all

variable {l w B hw} {m : ℝ} (mass : ∀ c, ∑ j, w c j = m)
include mass

theorem likely_mean {A : ℝ → Set Ω} (h : ∀ δ > 0, A δ ∈ likely l w B hw) (M : ℝ) {γ : ℝ} (p : 0 < γ) :
    ∃ δ > 0, ∀ᶠ c in l, ∀ x : T c → ℝ, (∀ j, x j ≤ M) → (∀ j, B c j ∈ A δ → x j ≤ δ) → ∑ j, w c j * x j ≤ γ := by
  classical
  obtain ⟨δ, q, lt⟩ := exists_pos_mul_lt p (m + |M|)
  refine ⟨δ, q, (h δ q δ q).mono fun c s x a b => ?_⟩
  calc _ ≤ ∑ j, (w c j * δ + |M| * (w c j * if B c j ∈ A δ then 0 else 1)) := Finset.sum_le_sum fun j _ => by
        have := hw c j; split_ifs with k; exacts [by nlinarith [b j k], by nlinarith [a j, le_abs_self M]]
    _ ≤ γ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, mass]; grw [s]; linarith

variable {f : Ω → ℝ} {M v : ℝ} (bdd : ∀ᶠ c in l, ∀ j, f (B c j) ≤ M) (h : ∀ d > v, ∀ᶠ y in likely l w B hw, f y ≤ d)
include bdd h

theorem likely_excess {γ : ℝ} (p : 0 < γ) : ∀ᶠ c in l, ∑ j, w c j * max (f (B c j) - v) 0 ≤ γ := by
  obtain ⟨δ, q, e⟩ := likely_mean mass (fun δ p => h (v + δ) (by linarith)) (max (M - v) 0) p
  filter_upwards [e, bdd] with c e b
  exact e _ (fun j => by grw [b j]) fun j m => max_le (sub_le_iff_le_add'.2 m) q.le

theorem likely_ge (mean : ∀ γ > 0, ∀ᶠ c in l, -γ ≤ ∑ j, w c j * (f (B c j) - v)) : ∀ d < v, ∀ᶠ y in likely l w B hw, d ≤ f y := by
  intro d lt γ p
  have q := half_pos (mul_pos (sub_pos.2 lt) p)
  filter_upwards [mean _ q, likely_excess mass bdd h q] with c a b
  refine le_of_mul_le_mul_left (le_trans (b := ∑ j, (w c j * max (f (B c j) - v) 0 - w c j * (f (B c j) - v))) ?_ ?_) (sub_pos.2 lt)
  · rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ => ?_
    have := hw c j; split_ifs with k
    exacts [by nlinarith [le_max_left (f (B c j) - v) 0], by nlinarith [le_max_right (f (B c j) - v) 0, not_le.1 (show ¬d ≤ _ from k)]]
  · rw [Finset.sum_sub_distrib]; linarith

end GaussianFoundations.TestsBoundedBy
end
end

-- ChargedBits/NearlyNonpositiveDegrees.lean
section
noncomputable section
namespace GaussianFoundations.TestsBoundedBy
open Lin.Sub Filter Topology

class Deg (𝒟 : outParam Divisors) (L : Lin) [Ranked L] where
  Bd : Class L
  dg {ι : Type} [Finite ι] : (ι → 𝒟.group) → L.Sub ι → ℝ
  degree_bot₂ {ι : Type} [Finite ι] (D) : dg D (⊥ : L.Sub ι) = 0
  degreeUnit : dg (fun _ => 0) (⊤ : L.Sub Unit) = 0
  degree_fibre {ι κ : Type} [Finite ι] [Finite κ] {f : Mat ι κ} {D E X Z} : f.Integral D E → Bd X → Bd Z →
    dg D X + dg E Z ≤ dg D (X ⊓ Z.comap f) + dg E (X.map f ⊔ Z)
  degreeAdd {ι : Type} [Finite ι] (D E) {X : L.Sub ι} : Bd X → dg (fun i => D i + E) X = dg D X + rk X * 𝒟.degree E
  degree_local {ι : Type} [Finite ι] (F) {D E : ι → 𝒟.group} {U V} {X : L.Sub ι} : (∀ i, |D i| ≤ U) → (∀ i, |E i| ≤ V) → U ⊓ V = 0 → Bd X →
    dg (fun i => D i + (E i + F i)) X + dg F X = dg (fun i => D i + F i) X + dg (fun i => E i + F i) X

export Deg (Bd dg degree_bot₂ degreeUnit degree_fibre degreeAdd degree_local)
@[simp] alias fgx513_1 := degree_bot₂

variable {𝒟 : Divisors} {L L' : Lin} [Ranked L] [Ranked L'] {ι κ : Type} [Finite ι] [Finite κ] {X Y : L.Sub ι}
  {D D' : ι → 𝒟.group} {E : κ → 𝒟.group} {f : Mat ι κ} {ε : ℝ}

theorem rank_fibre (f : Mat ι κ) (X : L.Sub ι) (Z) : rk (X ⊓ Z.comap f) + rk (X.map f ⊔ Z) = rk X + rk Z := by
  have h := rk_exact f (X ⊓ Z.comap f)
  rw [map_inf_comap, inf_assoc, inf_eq_right.2 (comap_mono f bot_le)] at h
  linarith [rk_exact f X, rk_sup_add_inf (X.map f) Z]

theorem tilt_fibre {A : L.Sub ι} {B} (h : A ≤ B.comap f) (X Z) :
    rk (X ⊓ A) + rk (Z ⊓ B) ≤ rk (X ⊓ Z.comap f ⊓ A) + rk ((X.map f ⊔ Z) ⊓ B) := by
  rw [← rank_fibre f]
  refine add_le_add (rk_mono fun x m => ⟨⟨m.1.1, m.2.1⟩, m.1.2⟩) (rk_mono (sup_le (le_inf ?_ ?_) (by order)))
  · exact le_sup_of_le_left (map_mono f inf_le_left)
  · exact map_le_iff.2 (inf_le_right.trans h)

variable [Deg 𝒟 L]

theorem subDegree_supermodular (D) (h : Bd X) (h' : Bd Y) : dg D X + dg D Y ≤ dg D (X ⊓ Y) + dg D (X ⊔ Y) := by
  simpa using degree_fibre (.refl D) h h'

theorem subDegree_le_map_of_injective (i : f.Integral D E) (h : Bd X) (inj : ∀ x ∈ X, f.app x = 0 → x = 0) : dg D X ≤ dg E (X.map f) := by
  have : X ⊓ ker f = ⊥ := le_bot_iff.1 fun x m => inj x m.1 m.2
  simpa [this] using degree_fibre i h Bd.bot

theorem degree_map_of_integral {g : Mat κ ι} (i : f.Integral D E) (j : g.Integral E D) (h : Bd X) (e : ∀ x ∈ X, g.app (f.app x) = x) :
    dg E (X.map f) = dg D X := by
  refine le_antisymm ?_ (subDegree_le_map_of_injective i h fun x m z => by rw [← e x m, z, map_zero])
  convert subDegree_le_map_of_injective j (Bd.map (f := f) h) ?_
  · apply GaussianFoundations.Lin.Sub.ext; intro; aesop
  · rintro _ ⟨x, m, rfl⟩ z; rw [e x m] at z; simp [z]

theorem subDegree_reindex (e : ι ≃ κ) (E) (h : Bd X) : dg E (X.reindex e) = dg (fun i => E (e i)) X := by
  rw [reindex_eq_map]; exact degree_map_of_integral (g := .pull e) (.pull (by simp)) (.pull (by simp)) h (by simp)

theorem degree_prod_sumElim (D E) {Y : L.Sub κ} (h : Bd X) (h' : Bd Y) : dg (Sum.elim D E) (X.prod Y) = dg D X + dg E Y := by
  have a := degree_map_of_integral (f := .inl) (E := Sum.elim D E) (.pair (.refl D) .zero) .fst h (by simp)
  have b := degree_map_of_integral (f := .inr) (E := Sum.elim D E) (.pair .zero (.refl E)) .snd h' (by simp)
  rw [map_inl] at a; rw [map_inr] at b
  have c := subDegree_supermodular (Sum.elim D E) (Bd.prod h Bd.bot) (Bd.prod Bd.bot h')
  have d := degree_fibre (.fst (D := D) (E := E)) (Bd.prod h h') Bd.bot
  rw [← Lin.Sub.prod_inf, ← Lin.Sub.prod_sup] at c; rw [comap_fst, ← Lin.Sub.prod_inf] at d
  simp at c d; linarith

theorem degree_pi_eq_sum [Fintype κ] (D) {X : κ → L.Sub ι} (h : ∀ k, Bd (X k)) : dg D (.pi X) = ∑ k, dg (fun i => D (k, i)) (X k) := by
  rw [pi_eq_sigma, subDegree_reindex _ _ (Bd.sigma h)]
  exact sigma_sum Bd dg degree_bot₂ (fun e D _ => subDegree_reindex e D) (fun D E _ _ => degree_prod_sumElim D E) _ _ h

theorem degree_top_eq_sum [Fintype κ] (E) : dg E (⊤ : L.Sub κ) = ∑ k, 𝒟.degree (E k) := by
  rw [← reindex_top (.prodPUnit κ), subDegree_reindex _ _ Bd.top, ← Lin.Sub.pi_top, degree_pi_eq_sum _ fun _ => Bd.top]
  refine Finset.sum_congr rfl fun k _ => ?_
  simpa [degreeUnit] using degreeAdd (fun _ : Unit => 0) (E k) (Bd (L := L)).top

@[simp] theorem subDegree_zero_top : dg (fun _ => 0) (⊤ : L.Sub κ) = 0 := by have := Fintype.ofFinite κ; simp [degree_top_eq_sum]

theorem degree_right_eq (E : κ → 𝒟.group) (D) (h : Bd X) :
    dg (fun p => E p.1 + D p.2) (X.right κ) = Nat.card κ * dg D X + rk X * dg E (⊤ : L.Sub κ) := by
  have := Fintype.ofFinite κ
  rw [right, degree_pi_eq_sum _ fun _ => h]
  simp [add_comm (E _), degreeAdd _ _ h, Finset.sum_add_distrib, degree_top_eq_sum, Finset.mul_sum]

theorem subDegree_left (D) (E : κ → 𝒟.group) (h : Bd X) :
    dg (fun p => D p.1 + E p.2) (X.left κ) = Nat.card κ * dg D X + rk X * dg E (⊤ : L.Sub κ) := by
  rw [left_eq_right, subDegree_reindex _ _ (Bd.right h), ← degree_right_eq E D h]; simp [add_comm]

theorem subDegree_sub_mono (l : ∀ i, D i ≤ D' i) (h : Bd X) (h' : Bd Y) (le : X ≤ Y) : dg D' X - dg D X ≤ dg D' Y - dg D Y := by
  have := degree_fibre (.one l) h' h
  simp [le] at this; linarith

theorem exists_bound (D : ι → 𝒟.group) : ∃ V : 𝒟.group, 0 ≤ V ∧ ∀ i, -V ≤ D i ∧ D i ≤ V := by
  obtain ⟨V, h⟩ := Finite.exists_le fun i => D i ⊔ -D i
  exact ⟨V ⊔ 0, le_sup_right, fun i => ⟨neg_le.1 (le_sup_of_le_left (le_sup_right.trans (h i))), le_sup_of_le_left (le_sup_left.trans (h i))⟩⟩

def spread (D : ι → 𝒟.group) : ℝ := 𝒟.degree (exists_bound D).choose

theorem spread_nonneg (D : ι → 𝒟.group) : 0 ≤ spread D := 𝒟.degree_nonneg _ (exists_bound D).choose_spec.1

theorem subDegree_lipschitz (D) (h : Bd X) (h' : Bd Y) : |dg D X - dg (fun _ => 0) X - (dg D Y - dg (fun _ => 0) Y)| ≤ spread D * dist X Y := by
  have key {X Y : L.Sub ι} (h : Bd X) (h' : Bd Y) (le : X ≤ Y) :
      |dg D X - dg (fun _ => 0) X - (dg D Y - dg (fun _ => 0) Y)| ≤ spread D * (rk Y - rk X) := by
    have s := (exists_bound D).choose_spec.2
    have a := subDegree_sub_mono (fun i => (s i).2.trans (zero_add _).ge) h h' le
    have b := subDegree_sub_mono (fun i => (zero_add _).trans_le (s i).1) h h' le
    rw [degreeAdd _ _ h, degreeAdd _ _ h'] at a b
    rw [map_neg] at b; rw [abs_le, spread]; constructor <;> linarith
  have a := key (Bd.inf h h') h inf_le_left
  have b := key (Bd.inf h h') h' inf_le_right
  rw [dist_eq_excess_add_excess, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, inf_comm Y]
  rw [abs_le] at *; constructor <;> linarith [a.1, a.2, b.1, b.2]

variable (L) in
def Err (ε : ℝ) : Prop := ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, Bd X → dg (fun _ => 0) X ≤ ε * rk X

theorem Err.mono {δ : ℝ} (h : Err L ε) (l : ε ≤ δ) : Err L δ := fun b => (h b).trans (by gcongr; simp)

theorem Err.of_unit (H : ∀ X : L.Sub Unit, Bd X → dg (fun _ => 0) X ≤ ε * rk X) : Err L ε := by
  intro ι _ X h
  have := Fintype.ofFinite ι
  obtain ⟨s, z⟩ : ∃ s : Finset ι, ∀ x ∈ X, ∀ i ∉ s, x i = 0 := ⟨.univ, by simp⟩
  induction s using Finset.cons_induction generalizing X with
  | empty => simp [show X = ⊥ from le_bot_iff.1 fun x m => funext fun i => z x m i (by simp)]
  | cons i s _ ih =>
    have a := degree_fibre (.const (.pull fun _ : Unit => i) 0) h Bd.bot
    have b := ih (X := X ⊓ ker (.pull fun _ : Unit => i)) (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) fun x m j hj => by
      obtain rfl | e := eq_or_ne j i
      · simpa [funext_iff] using (mem_inf.1 m).2
      · exact z x m.1 j (by simp [e, hj])
    rw [← rk_exact (.pull fun _ : Unit => i) X]
    simp at a; linarith [H (X.map (.pull fun _ : Unit => i)) (Bd.map h)]

theorem Err.dg_le_spread_add_mul_rk (e : Err L ε) (D) (h : Bd X) : dg D X ≤ (spread D + ε) * rk X := by
  have := (abs_le.1 (subDegree_lipschitz D h Bd.bot)).2
  simp at this; linarith [e h]

theorem Err.subDegree_le_spread_mul_card (e : Err L 1) (D) (h : Bd X) : dg D X ≤ (spread D + 1) * Nat.card ι :=
  (e.dg_le_spread_add_mul_rk D h).trans (mul_le_mul_of_nonneg_left (rk_le_card X) (by linarith [spread_nonneg D]))

theorem Err.subDegree_le_top_add_spread (e : Err L 0) (D) (h : Bd X) : dg D X ≤ dg D (⊤ : L.Sub ι) + spread D * (Nat.card ι - rk X) := by
  have := (abs_le.1 (subDegree_lipschitz D h Bd.top)).2
  simp [dist_of_le] at this; linarith [e h]

variable (L) in
class Exact : Prop extends Complete L where
  err : Err L 0
  closed {ι : Type} [Finite ι] (c : ℝ) : IsClosed {X : L.Sub ι | Bd X ∧ c ≤ dg (fun _ => 0) X}

abbrev Deg.comap (φ : Emb L' L) : Deg 𝒟 L' where
  Bd := ⟨fun X => Bd (φ X), by simp, fun h h' => by simpa using Bd.inf h h', fun h => by simpa using Bd.map h, fun h => by simpa using Bd.comap h⟩
  dg D X := dg D (φ X)
  degree_bot₂ := by simp
  degreeUnit := by simp
  degree_fibre i h h' := by simpa using degree_fibre (L := L) i h h'
  degreeAdd D E _ h := by simpa using degreeAdd (L := L) D E h
  degree_local F _ _ _ _ _ := degree_local (L := L) F

end GaussianFoundations.TestsBoundedBy
end
end

-- ChargedBits/Covariances.lean
section
noncomputable section
namespace GaussianFoundations.TestsBoundedBy
open Lin.Sub Equiv
variable {L : Lin} {ι κ α : Type} [Finite ι] [Finite κ] [Finite α]

theorem exists_emb [Ranked L] {I : Type} {l : Filter I} [l.NeBot] (π : I → Emb L L)
    (h : ∀ {ι : Type} [Finite ι] (X : L.Sub ι), ∃ Y, ∀ᶠ i in l, π i X = Y) :
    ∃ ψ : Emb L L, ∀ {ι : Type} [Finite ι] (X : L.Sub ι), ∀ᶠ i in l, π i X = ψ X := by
  choose F h using @h
  refine ⟨⟨.mk' F (fun X Y => ?_) (fun f X => ?_) fun f X => ?_, fun X => ?_⟩, h⟩
  · obtain ⟨i, a, b, c⟩ := ((h X).and ((h Y).and (h (X ⊓ Y)))).exists; simp [← a, ← b, ← c]
  · obtain ⟨i, a, b⟩ := ((h X).and (h (X.map f))).exists; simp [← a, ← b]
  · obtain ⟨i, a, b⟩ := ((h X).and (h (X.comap f))).exists; simp [← a, ← b]
  · obtain ⟨i, a⟩ := (h X).exists; show rk (F X) = _; simp [← a]

def halves : Site ⊕ Site ≃ Site := (Cardinal.eq.1 (by simp)).some
def even : Site ↪ Site := .trans .inl halves.toEmbedding
def odd : Site ↪ Site := .trans .inr halves.toEmbedding

def spare : Perm Site →* Perm Site := .mk' (fun g => halves.permCongr (g.sumCongr 1)) fun g h => by ext; simp [Sum.map_map]

@[simp] theorem spare_even (g s) : spare g (even s) = even (g s) := by simp [spare, even]
@[simp] theorem spare_odd (g s) : spare g (odd s) = odd s := by simp [spare, odd]
@[simp] theorem even_ne_odd (s t) : even s ≠ odd t := by simp [even, odd]
@[simp] theorem odd_ne_even (s t) : odd s ≠ even t := (even_ne_odd t s).symm

theorem even_or_odd (s : Site) : (∃ t, even t = s) ∨ ∃ t, odd t = s := Sum.exists.1 (halves.surjective s)

theorem spare_swap (s t) : spare (swap s t) = swap (even s) (even t) := by
  ext u; obtain ⟨u, rfl⟩ | ⟨u, rfl⟩ := even_or_odd u
  · simp [even.injective.swap_apply]
  · rw [spare_odd, swap_apply_of_ne_of_ne (odd_ne_even _ _) (odd_ne_even _ _)]

variable [Sited L] {S : Set Site} {e e' : Site ↪ Site} {g h : Perm Site} {X : L.Sub ι} {Z : L.Sub α}

theorem exists_move (e : Site ↪ Site) : ∃ ψ : Emb L L,
    ∀ {ι : Type} [Finite ι] {X : L.Sub ι} {S} {g : Perm Site}, On S X → (∀ s ∈ S, g s = e s) → ψ X = perm g X := by
  choose! k hk using fun (S : Set Site) (c : S.Countable) => Site.exists_extend c e.injective.injOn
  have : Site.large.NeBot := ⟨fun h => by simpa using Site.exists_large (p := fun _ => False) (h ▸ Filter.eventually_bot)⟩
  have key {ι : Type} [Finite ι] {X : L.Sub ι} {S} {g : Perm Site} (o : On S X) (h : ∀ s ∈ S, g s = e s) :
      ∀ᶠ T in Site.large, perm (k T) X = perm g X := by
    obtain ⟨A, l, c, o⟩ := On.exists_countable o
    exact ⟨A, c, fun T m c => On.congr o fun s hs => by rw [hk T c s (m hs), h s (l hs)]⟩
  obtain ⟨ψ, H⟩ := exists_emb (L := L) (l := Site.large) (fun T => perm (k T)) fun X => let ⟨S, c, o⟩ := exists_on X; ⟨_, key o (hk S c)⟩
  exact ⟨ψ, fun o h => let ⟨_, a, b⟩ := ((H _).and (key o h)).exists; a.symm.trans b⟩

def move (e : Site ↪ Site) : Emb L L := (exists_move e).choose

theorem move_eq (o : On S X) (h : ∀ s ∈ S, g s = e s) : move e X = perm g X := (exists_move e).choose_spec o h

theorem exists_move_eq (e) (X : L.Sub ι) : ∃ g, move e X = perm g X :=
  let ⟨_, c, o⟩ := exists_on X; (Site.exists_extend c e.injective.injOn).imp fun _ => move_eq o

theorem perm_move (o : On S X) (H : ∀ s ∈ S, h (e s) = e' (g s)) : perm h (move e X) = move e' (perm g X) := by
  obtain ⟨T, l, c, o⟩ := On.exists_countable o
  obtain ⟨k, hk⟩ := Site.exists_extend c e.injective.injOn
  rw [move_eq o hk, move_eq (On.image o g) (g := h * k * g⁻¹) (Set.forall_mem_image.2 fun s m => by simp [hk s m, H s (l m)])]
  simp [perm_mul]

@[simp] theorem perm_even (g) (X : L.Sub ι) : perm (spare g) (move even X) = move even (perm g X) := perm_move (on_univ X) (by simp)
@[simp] theorem perm_odd (g) (X : L.Sub ι) : perm (spare g) (move odd X) = move odd X := by
  simpa using perm_move (h := spare g) (e := odd) (e' := odd) (g := 1) (on_univ X) (by simp)

theorem exists_apart (S : Set Site) (g h : Perm Site) : ∃ e, ∀ {ι : Type} [Finite ι] {X : L.Sub ι},
    (On S (perm g X) → move e (perm g X) = move even X) ∧ (On Sᶜ (perm h X) → move e (perm h X) = move odd X) := by
  classical
  refine ⟨⟨fun s => if s ∈ S then even (g⁻¹ s) else odd (h⁻¹ s), fun s t => ?_⟩, ⟨fun o => ?_, fun o => ?_⟩⟩
  · dsimp only; split_ifs <;> simp
  all_goals rw [← perm_one (move _ _ : L.Sub _), eq_comm]; conv_lhs => rw [← perm_one (move _ _ : L.Sub _)]
  all_goals conv_rhs => rw [perm_one]
  all_goals exact perm_move (on_perm.1 o) (by simp +contextual)

def cov (X : L.Sub ι) (Z : L.Sub α) : ℝ := rk ((move even X).tens (move odd Z)) - rk X * rk Z

theorem cov_eq_perm (o : On S (perm g X)) (o' : On Sᶜ (perm h Z)) : cov X Z = rk ((perm g X).tens (perm h Z)) - rk X * rk Z := by
  obtain ⟨e, H⟩ := exists_apart (L := L) S g h
  rw [← (move e).rk_eq (tens _ _), cov, ← H.1 o, ← H.2 o']; simp only [tens, Hom.map_inf, Lax.map_left, Lax.map_right]

theorem cov_eq (o : On S X) (o' : On Sᶜ Z) : cov X Z = rk (X.tens Z) - rk X * rk Z := by
  simpa using cov_eq_perm (g := 1) (h := 1) (X := X) (Z := Z) (S := S) (by simpa) (by simpa)

@[simp] theorem cov_perm (g) (X : L.Sub ι) (Z : L.Sub α) : cov X (perm g Z) = cov X Z := by
  obtain ⟨S, c, o⟩ := exists_on (perm 1 X)
  obtain ⟨h, o'⟩ := exists_on_compl c (perm g Z)
  rw [cov_eq_perm o o', cov_eq_perm o (perm_mul h g Z ▸ o'), perm_mul, Emb.rk_eq]

theorem cov_comm (X : L.Sub ι) (Z : L.Sub α) : cov X Z = cov Z X := by
  obtain ⟨S, c, o⟩ := exists_on (perm 1 X)
  obtain ⟨h, o'⟩ := exists_on_compl c Z
  rw [cov_eq_perm o o', cov_eq_perm o' ((compl_compl S).symm ▸ o), ← tens_comm, rk_reindex, mul_comm]

@[simp] theorem cov_top (X : L.Sub ι) : cov X (⊤ : L.Sub α) = 0 := by simp [cov, mul_comm]
@[simp] theorem cov_bot (X : L.Sub ι) : cov X (⊥ : L.Sub α) = 0 := by simp [cov]

theorem cov_fibre (X : L.Sub ι) (f : Mat α κ) (Z Z') : cov X Z + cov X Z' ≤ cov X (Z ⊓ comap f Z') + cov X (Z.map f ⊔ Z') := by
  have a := tilt_fibre (left_le_comap (move even X) f) ((move odd Z).right ι) ((move odd Z').right ι)
  simp only [← right_comap, ← right_map, ← right_inf, ← right_sup, inf_comm (right ι _) (left _ _)] at a
  simp only [cov, tens, Hom.map_inf, Hom.map_sup, Hom.map_map, Hom.map_comap]
  linear_combination a + rk X * rank_fibre f Z Z'

theorem continuous_cov (X : L.Sub ι) : Continuous fun Z : L.Sub α => cov X Z := by unfold cov; (have mathRule0 := @GaussianFoundations.continuous_rk.{0}; (have mathRule0 := @GaussianFoundations.Lin.Sub.continuous_tens; (have mathRule0 := @GaussianFoundations.Emb.continuous; fun_prop)))

end GaussianFoundations.TestsBoundedBy
end
end

-- ChargedBits/Tilt.lean
section
noncomputable section
namespace GaussianFoundations.TestsBoundedBy
open Lin.Sub Filter Topology
variable {𝒟 : Divisors} {L : Lin} [Ranked L] [Deg 𝒟 L] {ι κ α : Type} [Finite ι] [Finite κ] [Finite α] {ε R : ℝ}

theorem exists_vol (D : ι → 𝒟.group) : ∃ v : L.Sub ι → ℝ, Continuous v ∧ ∀ X, Bd X → v X = dg D X - dg (fun _ => 0) X := by
  obtain ⟨v, l, e⟩ := (LipschitzOnWith.of_dist_le' (s := {X : L.Sub ι | Bd X}) (f := fun X => dg D X - dg (fun _ => 0) X)
    fun _ h _ h' => subDegree_lipschitz D h h').extend_real
  exact ⟨v, l.continuous, fun X h => (e h).symm⟩

theorem exists_stable [Exact L] (D) {Y : L.Sub ι} (h : Bd Y) (p : 0 < ε) : ∃ A ≥ 0, ∀ Z, Bd Z → dg D Z ≤ dg D Y + ε + A * dist Z Y := by
  obtain ⟨δ, q, H⟩ := Metric.isOpen_iff.1 (Exact.closed (L := L) (ι := ι) (dg (fun _ => 0) Y + ε)).isOpen_compl Y fun h => by linarith [h.2]
  have n {Z : L.Sub ι} (h : Bd Z) : dg (fun _ => 0) Z ≤ 0 := by simpa using Exact.err h
  have m := div_nonneg (neg_nonneg.2 (n h)) q.le
  refine ⟨_, add_nonneg (spread_nonneg D) m, fun Z b => ?_⟩
  have := (abs_le.1 (subDegree_lipschitz D b h)).2
  obtain l | l := lt_or_ge (dist Z Y) δ
  · linarith [not_le.1 fun x => H l ⟨b, x⟩, mul_nonneg m (dist_nonneg (x := Z) (y := Y))]
  · linarith [mul_le_mul_of_nonneg_left l m, div_mul_cancel₀ (-dg (fun _ => 0) Y) q.ne', n b]

variable (𝒟 L α) in
structure Tilt where
  D : α → 𝒟.group
  Z : Bool → L.Sub α
  a : NNReal
  w : ℝ

namespace Tilt
variable (t : Tilt 𝒟 L α) {X Y : L.Sub α}

def val (X : L.Sub α) : ℝ := dg t.D X + t.a * ∑ b, rk (X ⊓ t.Z b) + t.w * rk X

@[simp] theorem val_bot : t.val ⊥ = 0 := by simp [val]

def right (E : κ → 𝒟.group) : Tilt 𝒟 L (κ × α) := ⟨fun p => E p.1 + t.D p.2, fun b => (t.Z b).right κ, t.a, t.w⟩

theorem val_fibre {f : Mat α κ} {E Z} (i : f.Integral t.D E) (l : ∀ b, t.Z b ≤ comap f (Z b)) {Y} (h : Bd X) (h' : Bd Y) :
    t.val X + val ⟨E, Z, t.a, t.w⟩ Y ≤ t.val (X ⊓ Y.comap f) + val ⟨E, Z, t.a, t.w⟩ (X.map f ⊔ Y) := by
  simp only [val, Fintype.sum_bool]
  linear_combination degree_fibre i h h' + (t.a : ℝ) * (tilt_fibre (l true) X Y + tilt_fibre (l false) X Y) - t.w * rank_fibre f X Y

theorem val_super (h : Bd X) (h' : Bd Y) : t.val X + t.val Y ≤ t.val (X ⊓ Y) + t.val (X ⊔ Y) := by
  simpa using t.val_fibre (.refl t.D) (Z := t.Z) (by simp) h h'

theorem val_right (E : κ → 𝒟.group) (h : Bd X) : (t.right E).val (X.right κ) = Nat.card κ * t.val X + rk X * dg E (⊤ : L.Sub κ) := by
  simp only [val, right, degree_right_eq _ _ h, ← right_inf, rk_right, Fintype.sum_bool]; ring

theorem val_left (E : κ → 𝒟.group) {X : L.Sub κ} (h : Bd X) : (t.right E).val (X.left α) =
    Nat.card α * dg E X + rk X * t.val ⊤ + t.a * ∑ b, (rk (X.tens (t.Z b)) - rk X * rk (t.Z b)) := by
  simp only [val, right, subDegree_left _ _ h, tens, rk_left, Fintype.sum_bool, top_inf_eq, rk_top]; ring

def Max (s : ℝ) (X : L.Sub α) : Prop := Bd X ∧ ∀ Y, Bd Y → t.val Y - s * rk Y ≤ t.val X - s * rk X

theorem exists_max [Exact L] (s) : ∃ X, t.Max s X := by
  let H : HarderNarasimhanLattice (fun X : L.Sub α => Bd X) rk t.val :=
    .ofRank (fun h h' => ⟨Bd.sup h h', Bd.inf h h', by linarith [t.val_super h h']⟩)
      ⟨(spread t.D + 0) * Nat.card α + t.a * ∑ _ : Bool, (Nat.card α : ℝ) + |t.w| * Nat.card α, fun X h => by
        have := spread_nonneg t.D
        unfold val; grw [Exact.err.dg_le_spread_add_mul_rk t.D h]; gcongr <;> simp [rk_le_card, le_abs_self]⟩
  have := H.isComplete_of_closed fun c => isClosed_of_closure_subset fun X m => by
    obtain ⟨v, cv, e⟩ := exists_vol (L := L) t.D
    let u (X : L.Sub α) := v X + t.a * ∑ b, rk (X ⊓ t.Z b) + t.w * rk X
    have cu : Continuous u := by (have mathRule0 := @GaussianFoundations.continuous_rk.{0}; fun_prop)
    have eq {X} (h : Bd X) : t.val X = dg (fun _ => 0) X + u X := by simp only [val, u, e X h]; ring
    have key (d) (l : u X < d) : Bd X ∧ c - d ≤ dg (fun _ => 0) X :=
      closure_minimal (s := {X | u X < d} ∩ {X | Bd X ∧ c ≤ t.val X}) (t := {X | Bd X ∧ c - d ≤ dg (fun _ => 0) X})
        (fun Y ⟨l, b, h⟩ => ⟨b, by linarith [eq b, l.out]⟩) (Exact.closed (c - d))
        ((isOpen_lt cu continuous_const).inter_closure ⟨l, m⟩)
    have b := (key _ (lt_add_one _)).1
    exact ⟨b, le_of_forall_pos_le_add fun ε p => by linarith [eq b, (key (u X + ε) (by linarith)).2]⟩
  have p : HarderNarasimhanLattice.Pair (fun X : L.Sub α => Bd X) ⊥ ⊤ := ⟨Bd.bot, Bd.top, bot_le⟩
  exact ⟨_, H.step_mem p s, fun Y y => by linarith [H.le_h0 p y bot_le le_top (-s), H.h0_step p s]⟩

theorem Max.le {s s'} {t : Tilt 𝒟 L α} (h : t.Max s X) (h' : t.Max s' Y) (l : s < s') : Y ≤ X := by
  refine inf_eq_right.1 (eq_of_le_of_rk_le inf_le_right (le_of_mul_le_mul_left ?_ (sub_pos.2 l)))
  linear_combination t.val_super h.1 h'.1 + h.2 _ (Bd.sup h.1 h'.1) + h'.2 _ (Bd.inf h.1 h'.1) + s * rk_sup_add_inf X Y

def bound : ℝ := spread t.D + 2 * t.a + |t.w|

def Bounded (R : ℝ) : Prop := ∀ X, Bd X → t.val X ≤ R * rk X ∧ t.val X ≤ t.val ⊤ + R * (Nat.card α - rk X)

theorem bounded_of (H : ∀ X : L.Sub α, Bd X → dg t.D X ≤ R * rk X ∧ dg t.D X ≤ dg t.D (⊤ : L.Sub α) + R * (Nat.card α - rk X)) :
    t.Bounded (R + 2 * t.a + |t.w|) := fun X h => by
  have a b := rk_mono (inf_le_left : X ⊓ t.Z b ≤ _)
  have b b := rk_mono (inf_le_right : X ⊓ t.Z b ≤ _)
  have := rk_nonneg X
  have := sub_nonneg.2 (rk_le_card X)
  simp only [val, Fintype.sum_bool, top_inf_eq, rk_top]; constructor
  · linear_combination (H X h).1 + (t.a : ℝ) * (a true + a false) + rk X * le_abs_self t.w
  · linear_combination (H X h).2 + (t.a : ℝ) * (b true + b false + 2 * rk_le_card X) + (Nat.card α - rk X) * neg_le_abs t.w

theorem bounded [Exact L] : t.Bounded t.bound :=
  t.bounded_of fun X h => ⟨by simpa using Exact.err.dg_le_spread_add_mul_rk t.D h, Exact.err.subDegree_le_top_add_spread t.D h⟩

end Tilt

structure Cut (t : Tilt 𝒟 L α) where
  ε : ℝ
  pos : 0 < ε
  s : ℝ
  n : ℕ
  P : ℕ → L.Sub α
  max (k : ℕ) : t.Max (s + k * ε) (P k)
  first : P 0 = ⊤
  last : P n = ⊥

variable {t : Tilt 𝒟 L α}

theorem Tilt.Max.exists_cut [Exact L] {s X} (h : t.Max s X) (p : 0 < ε) : ∃ c : Cut t, c.ε = ε ∧ ∃ k, c.P k = X := by
  classical
  obtain ⟨P, m, e⟩ : ∃ P : ℝ → L.Sub α, (∀ s, t.Max s (P s)) ∧ P s = X := by
    choose P m using t.exists_max
    exact ⟨fun u => if u = s then X else P u, fun u => by dsimp only; split <;> simp [*], by simp⟩
  obtain ⟨n, l⟩ := exists_nat_gt ((t.bound + |s|) / ε)
  rw [div_lt_iff₀ p] at l
  refine ⟨⟨ε, p, s - n * ε, 2 * n, fun k => P (s - n * ε + k * ε), fun _ => m _, ?_, ?_⟩, rfl, n, by simpa⟩
  · refine eq_of_le_of_rk_le le_top (le_of_mul_le_mul_left (a := n * ε - s - t.bound) ?_ (by linarith [le_abs_self s]))
    have := (m (s - n * ε)).2 ⊤ Bd.top
    simp only [rk_top, Nat.cast_zero, zero_mul, add_zero] at this ⊢; linarith [(t.bounded _ (m (s - n * ε)).1).2]
  · rw [show s - n * ε + ↑(2 * n) * ε = s + n * ε by push_cast; ring]
    refine (eq_of_le_of_rk_le bot_le (le_of_mul_le_mul_left (a := n * ε + s - t.bound) ?_ (by linarith [neg_le_abs s]))).symm
    have := (m (s + n * ε)).2 ⊥ Bd.bot
    simp only [rk_bot, t.val_bot] at this ⊢; linarith [(t.bounded _ (m (s + n * ε)).1).1]

namespace Cut
variable (c : Cut t)

theorem anti : Antitone c.P := antitone_nat_of_succ_le fun k => (c.max k).le (c.max _) (by simp [c.pos])

def J : Type := {k : Fin c.n // c.P (k + 1) < c.P k}

instance : Fintype c.J := by classical exact Subtype.fintype _

variable {c} (j : c.J)

def J.top : L.Sub α := c.P j.1
def J.bot : L.Sub α := c.P (j.1 + 1)
def J.wt : ℝ := rk j.top - rk j.bot
def J.s : ℝ := c.s + j.1 * c.ε
def J.μ : ℝ := (t.val j.top - t.val j.bot) / j.wt

theorem J.wt_pos : 0 < j.wt := sub_pos.2 (rk_strictMono j.2)
theorem J.wt_mul : j.wt * j.μ = t.val j.top - t.val j.bot := mul_div_cancel₀ _ j.wt_pos.ne'
theorem J.max_top : t.Max j.s j.top := c.max _
theorem J.max_bot : t.Max (j.s + c.ε) j.bot := by simpa [J.s, J.bot, add_mul, add_assoc] using c.max (j.1 + 1)

theorem J.le_μ : j.s ≤ j.μ := (le_div_iff₀ j.wt_pos).2 (by unfold J.wt; linarith [j.max_top.2 _ j.max_bot.1])
theorem J.μ_le : j.μ ≤ j.s + c.ε := (div_le_iff₀ j.wt_pos).2 (by unfold J.wt; linarith [j.max_bot.2 _ j.max_top.1])

theorem J.abs_μ (b : t.Bounded R) : |j.μ| ≤ R + c.ε := by
  have p := j.wt_pos
  have x := j.max_top.2 _ Bd.bot
  have y := j.max_bot.2 _ Bd.top
  simp only [J.wt, rk_top, rk_bot, t.val_bot] at p x y
  have u : j.s ≤ R := le_of_mul_le_mul_left (a := rk j.top) (by linarith [(b _ j.max_top.1).1]) (by linarith [rk_nonneg j.bot])
  have v : -R ≤ j.s + c.ε :=
    le_of_mul_le_mul_left (a := Nat.card α - rk j.bot) (by linarith [(b _ j.max_bot.1).2]) (by linarith [rk_le_card j.top])
  rw [abs_le]; constructor <;> linarith [j.le_μ, j.μ_le]

variable (c)

theorem sum_eq (F : ℕ → ℝ) (h : ∀ k, c.P (k + 1) = c.P k → F k = 0) : ∑ j : c.J, F j.1 = ∑ k ∈ .range c.n, F k := by
  rw [Finset.sum_range]
  exact Fintype.sum_of_injective (fun j : c.J => j.1) Subtype.val_injective _ _
    (fun k m => h k ((c.anti (Nat.le_succ _)).eq_of_not_lt fun l => m ⟨⟨k, l⟩, rfl⟩)) fun _ => rfl

theorem telescope (F : L.Sub α → ℝ) : ∑ j : c.J, (F j.top - F j.bot) = F ⊤ - F ⊥ :=
  (c.sum_eq (fun k => F (c.P k) - F (c.P (k + 1))) (by simp +contextual)).trans (by rw [Finset.sum_range_sub', c.first, c.last])

theorem sum_wt : ∑ j : c.J, j.wt = Nat.card α := (c.telescope rk).trans (by simp)
theorem sum_μ : ∑ j : c.J, j.wt * j.μ = t.val ⊤ := by simp only [J.wt_mul, c.telescope t.val]; simp

theorem sum_nonpos {F : L.Sub α → ℝ} (top : F ⊤ = 0) (bot : F ⊥ = 0) (h : ∀ k, F (c.P k) ≤ 0) : ∑ j : c.J, j.s * (F j.top - F j.bot) ≤ 0 := by
  refine (c.sum_eq (fun k => (c.s + k * c.ε) * (F (c.P k) - F (c.P (k + 1)))) (by simp +contextual)).trans_le ?_
  refine (Finset.sum_le_sum fun k _ => ?_).trans ((Finset.sum_range_sub' (fun k => (c.s + k * c.ε) * F (c.P k)) c.n).trans_le ?_)
  · push_cast; nlinarith [h (k + 1), c.pos]
  · simp [c.first, c.last, top, bot]

theorem abs_le_sum (F : L.Sub α → ℝ) (k) : |F (c.P k) - F ⊥| ≤ ∑ j : c.J, |F j.top - F j.bot| := by
  have := c.telescope fun X => F (X ⊓ c.P k)
  rw [top_inf_eq, bot_inf_eq] at this; rw [← this]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j _ => ?_)
  obtain l | l := le_or_gt k j.1
  · simp [J.top, J.bot, c.anti l, c.anti (Nat.le_succ_of_le l)]
  · simp [J.top, J.bot, c.anti l.le, c.anti l]

theorem exists_sum_posPart_le_val_sub (s : ℝ) : ∃ X, Bd X ∧ ∑ j : c.J, j.wt * Max.max (j.μ - s) 0 ≤ t.val X - s * rk X := by
  let d k := t.val (c.P k) - s * rk (c.P k)
  have key (n) : ∃ m, ∑ k ∈ .range n, Max.max (d k - d (k + 1)) 0 ≤ d m - d n := by
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      rw [Finset.sum_range_succ]
      obtain l | l := le_or_gt 0 (d n - d (n + 1))
      · exact ih.imp fun m h => by rw [max_eq_left l]; linarith
      have : c.s + n * c.ε ≤ s := by
        by_contra! x; simp only [d] at l; nlinarith [(c.max n).2 _ (c.max (n + 1)).1, rk_mono (c.anti n.le_succ)]
      refine ⟨n + 1, ?_⟩
      rw [max_eq_right l.le, Finset.sum_eq_zero fun k m => max_eq_right ?_]; simp
      have x : c.s + ↑(k + 1) * c.ε ≤ s := le_trans (by have := c.pos; gcongr; simpa using m) this
      simp only [d]; nlinarith [(c.max (k + 1)).2 _ (c.max k).1, rk_mono (c.anti k.le_succ)]
  obtain ⟨m, h⟩ := key c.n
  rw [← c.sum_eq _ (by simp +contextual [d]), show d c.n = 0 by simp [d, c.last], sub_zero] at h
  refine ⟨_, (c.max m).1, le_trans (Finset.sum_le_sum fun j _ => le_of_eq ?_) h⟩
  rw [mul_max_of_nonneg _ _ j.wt_pos.le, mul_sub, j.wt_mul]; simp only [d, J.wt, J.top, J.bot]; congr 1 <;> ring

end Cut
end GaussianFoundations.TestsBoundedBy
end
end

-- CostComplexityMeasures/ComplexityCalculus/ModerateNumbers.lean
section
noncomputable section
namespace GaussianFoundations.Cost
open Filter Topology
open Fintype (card)
open Real (log exp)

structure Base where
  U : Filter ℕ
  Λ : ℕ → ℝ
  κ : ℕ → ℝ
  one_le (n) : 1 ≤ Λ n
  nonneg (n) : 0 ≤ κ n
  tendsto : Tendsto (fun n => κ n * Λ n) U (𝓝 0)

lemma Base.slight (Q : Base) (C : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ n in Q.U, Q.κ n * (C * Q.Λ n) ≤ δ := by
  have := Q.tendsto.const_mul C
  filter_upwards [this.eventually_le_const (by simpa using hδ)] with n h
  linarith

structure Scale (Q : Base) (Ω : Type) where
  F : Filter Ω
  n : Ω → ℕ
  k : Ω → ℕ
  ev {p : ℕ → ℕ → Prop} : (∀ᶠ n in Q.U, ∀ᶠ k in atTop, p n k) → ∀ᶠ ω in F, p (n ω) (k ω)

def Base.std (Q : Base) : Scale Q (ℕ × ℕ) := ⟨Q.U.curry atTop, Prod.fst, Prod.snd, id⟩

variable {Q : Base} {Ω J : Type} (S : Scale Q Ω)

abbrev Scale.over (s : Ω → Finset J) : Scale Q (Ω × J) :=
  ⟨S.F.comap Prod.fst ⊓ 𝓟 {p | p.2 ∈ s p.1}, fun p => S.n p.1, fun p => S.k p.1,
    fun h => ((S.ev h).comap _).filter_mono inf_le_left⟩

lemma Scale.ev_over {s : Ω → Finset J} {p : Ω × J → Prop} :
    (∀ᶠ w in (S.over s).F, p w) ↔ ∀ᶠ ω in S.F, ∀ u ∈ s ω, p (ω, u) := by
  simp only [eventually_inf_principal, eventually_comap]
  exact eventually_congr (.of_forall fun ω => ⟨fun h u => h (ω, u) rfl, by rintro h a rfl; exact h a.2⟩)

def Scale.sz (ω : Ω) : ℝ := Q.Λ (S.n ω) * S.k ω

lemma Scale.le_sz (ω : Ω) : S.k ω ≤ S.sz ω := le_mul_of_one_le_left (by simp) (Q.one_le _)

lemma Scale.sz_nonneg (ω : Ω) : 0 ≤ S.sz ω := le_trans (by simp) (S.le_sz ω)

lemma Scale.base {p : ℕ → Prop} (h : ∀ᶠ n in Q.U, p n) : ∀ᶠ ω in S.F, p (S.n ω) :=
  S.ev (p := fun n _ => p n) (h.mono fun _ h => .of_forall fun _ => h)

lemma Scale.large (c : ℕ → ℝ) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ ω in S.F, c (S.n ω) ≤ δ * S.k ω :=
  S.ev (p := fun n k => c n ≤ δ * k) (.of_forall fun _ =>
    (tendsto_natCast_atTop_atTop.const_mul_atTop hδ).eventually_ge_atTop _)

lemma Scale.slight (C : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ ω in S.F, Q.κ (S.n ω) * (C * S.sz ω) ≤ δ * S.k ω := by
  filter_upwards [S.base (Q.slight C hδ)] with ω h
  simpa only [Scale.sz, mul_assoc] using mul_le_mul_of_nonneg_right h (S.k ω).cast_nonneg

def Poly (f : Ω → ℝ) : Prop := ∃ C, ∀ᶠ ω in S.F, |f ω| ≤ exp (C * S.sz ω)

def IsSubexponential (f : Ω → ℕ) : Prop := ∀ δ > (0 : ℝ), ∀ᶠ ω in S.F, f ω ≤ exp (δ * S.k ω)

class Linear (j : Ω → ℕ) : Prop where
  out : ∃ c : ℕ, ∀ᶠ ω in S.F, j ω ≤ c * S.k ω

instance : Linear S S.k := ⟨1, by simp⟩

class Moderate (A : Ω → Type) : Prop where
  out : Poly S fun ω => Nat.card (A ω)

class Low (Q : Base) (A : ℕ → Type) : Prop where
  out : ∃ C, ∀ᶠ n in Q.U, Nat.card (A n) ≤ exp (C * Q.Λ n)

variable {S}

lemma Linear.of_le {j j' : Ω → ℕ} (h : Linear S j) (m : ℕ) (h' : ∀ᶠ ω in S.F, j' ω ≤ m * j ω) :
    Linear S j' :=
  let ⟨c, h⟩ := h.out
  ⟨m * c, by filter_upwards [h, h'] with ω a b; rw [mul_assoc]; exact b.trans (by gcongr)⟩

lemma Linear.over {j : Ω → ℕ} (h : Linear S j) (s : Ω → Finset J) :
    Linear (S.over s) fun p => j p.1 :=
  let ⟨c, h⟩ := h.out
  ⟨c, S.ev_over.2 (h.mono fun _ h _ _ => h)⟩

namespace Poly
variable {f g : Ω → ℝ}

lemma const (c : ℝ) : Poly S fun _ => c := ⟨1, by
  filter_upwards [S.large (fun _ => |c|) one_pos] with ω h
  linarith [S.le_sz ω, Real.add_one_le_exp (1 * S.sz ω)]⟩

protected lemma exp (C : ℝ) : Poly S fun ω => exp (C * S.sz ω) := ⟨C, by simp⟩

lemma mul (h : Poly S f) (h' : Poly S g) : Poly S fun ω => f ω * g ω := by
  obtain ⟨C, h⟩ := h
  obtain ⟨C', h'⟩ := h'
  refine ⟨C + C', ?_⟩
  filter_upwards [h, h'] with ω a b
  rw [abs_mul, add_mul, Real.exp_add]; gcongr

lemma pow (h : Poly S f) (n : ℕ) : Poly S fun ω => f ω ^ n := by
  induction n with
  | zero => simpa using const 1
  | succ n ih => exact ih.mul h

lemma mono (h : Poly S f) (h' : ∀ᶠ ω in S.F, |g ω| ≤ f ω) : Poly S g :=
  let ⟨C, h⟩ := h
  ⟨C, by filter_upwards [h, h'] with ω a b using b.trans ((le_abs_self _).trans a)⟩

lemma ev (h : Poly S f) : ∀ᶠ C in atTop, ∀ᶠ ω in S.F, f ω ≤ exp (C * S.sz ω) := by
  obtain ⟨C, h⟩ := h
  filter_upwards [eventually_ge_atTop C] with C' hC
  filter_upwards [h] with ω a
  have := S.sz_nonneg ω
  exact (le_abs_self _).trans (a.trans (by gcongr))

end Poly

variable (S) in
lemma Scale.poly (A : Ω → Type) [∀ ω, Fintype (A ω)] [h : Moderate S A] :
    Poly S fun ω => card (A ω) := by simpa using h.out

instance (A : Type) : Moderate S fun _ => A := ⟨.const _⟩

instance Moderate.prod (A B : Ω → Type) [h : Moderate S A] [h' : Moderate S B] :
    Moderate S fun ω => A ω × B ω := ⟨by simpa using h.out.mul h'.out⟩

instance (A : Type) : Low Q fun _ => A := ⟨Nat.card A, .of_forall fun n => by
  nlinarith [Real.add_one_le_exp (Nat.card A * Q.Λ n), Q.one_le n, (Nat.card A).cast_nonneg (α := ℝ)]⟩

instance Low.prod (A B : ℕ → Type) [h : Low Q A] [h' : Low Q B] : Low Q fun n => A n × B n := by
  obtain ⟨C, h⟩ := h
  obtain ⟨C', h'⟩ := h'
  refine ⟨C + C', ?_⟩
  filter_upwards [h, h'] with n a b
  rw [Nat.card_prod, Nat.cast_mul, add_mul, Real.exp_add]; gcongr

instance Low.pi (A : ℕ → Type) [h : Low Q A] (m : ℕ) : Low Q fun n => Fin m → A n := by
  obtain ⟨C, h⟩ := h
  refine ⟨m * C, h.mono fun n a => ?_⟩
  rw [Nat.card_fun, Nat.card_fin, Nat.cast_pow, mul_assoc, Real.exp_nat_mul]; gcongr

variable (S) in
instance Moderate.pi (j : Ω → ℕ) (A : ℕ → Type) [h : Low Q A] [h' : Linear S j] :
    Moderate S fun ω => Fin (j ω) → A (S.n ω) := by
  obtain ⟨C, h⟩ := h
  obtain ⟨c, h'⟩ := h'
  refine ⟨c * |C|, ?_⟩
  filter_upwards [S.base h, h'] with ω a b
  have := Q.one_le (S.n ω)
  rw [Nat.abs_cast, Nat.card_fun, Nat.card_fin, Nat.cast_pow]
  calc _ ≤ exp (|C| * Q.Λ (S.n ω)) ^ j ω := by gcongr; exact a.trans (by gcongr; exact le_abs_self _)
    _ ≤ exp (|C| * Q.Λ (S.n ω)) ^ (c * S.k ω) := pow_le_pow_right₀ (Real.one_le_exp (by positivity)) b
    _ = _ := by rw [← Real.exp_nat_mul, Scale.sz]; push_cast; ring_nf

variable (S) in
def Scale.sp (C : ℝ) (ω : Ω) : ℕ := ⌊exp (C * S.sz ω)⌋₊ + 1

instance (C : ℝ) (ω : Ω) : NeZero (S.sp C ω) := ⟨Nat.succ_ne_zero _⟩

lemma Scale.le_sp_of_le_exp {C : ℝ} {ω : Ω} {m : ℕ} (h : m ≤ exp (C * S.sz ω)) : m ≤ S.sp C ω :=
  (Nat.le_floor h).trans (Nat.le_succ _)

variable (S) in
lemma Scale.poly_auxiliarySize (C : ℝ) : Poly S fun ω => S.sp C ω := by
  refine ((Poly.const 2).mul (.exp |C|)).mono (.of_forall fun ω => ?_)
  have := S.sz_nonneg ω
  have h1 : exp (C * S.sz ω) ≤ exp (|C| * S.sz ω) := by gcongr; exact le_abs_self _
  have h2 : 1 ≤ exp (|C| * S.sz ω) := Real.one_le_exp (by positivity)
  rw [Nat.abs_cast, Scale.sp]; push_cast
  linarith [Nat.floor_le (Real.exp_nonneg (C * S.sz ω))]

instance (C : ℝ) : Moderate S fun ω => Fin (S.sp C ω) := ⟨by simpa using S.poly_auxiliarySize C⟩

lemma IsSubexponential.of_le {j f : Ω → ℕ} (h : Linear S j) (m : ℕ → ℕ) (hf : ∀ ω, f ω ≤ (j ω + 1) ^ m (S.n ω)) :
    IsSubexponential S f := by
  intro δ hδ
  obtain ⟨c, h⟩ := h
  have key (n) : ∀ᶠ k : ℕ in atTop, (((c * k + 1) ^ m n : ℕ) : ℝ) ≤ exp (δ * k) := by
    have := tendsto_natCast_atTop_atTop.eventually
      ((isLittleO_pow_exp_pos_mul_atTop (2 * m n) hδ).bound one_pos)
    filter_upwards [this, eventually_gt_atTop c] with k a b
    refine le_trans ?_ (by simpa using a : (k : ℝ) ^ (2 * m n) ≤ _)
    norm_cast; rw [pow_mul]; gcongr; nlinarith
  filter_upwards [h, S.ev (.of_forall key)] with ω a b
  exact le_trans (Nat.cast_le.2 ((hf ω).trans (by gcongr))) b

lemma card_prods_le {M : Type} [CommMonoid M] [DecidableEq M] [Fintype J] (f : J → M) (k : ℕ) :
    (Finset.univ.image fun w : Fin k → J => ∏ t, f (w t)).card ≤ (k + 1) ^ card J := by
  classical
  refine le_trans (Finset.card_le_card (t := Finset.univ.image fun c : J → Fin (k + 1) =>
    ∏ u, f u ^ (c u : ℕ)) ?_) (Finset.card_image_le.trans (by simp))
  refine Finset.image_subset_iff.2 fun w _ => Finset.mem_image.2 ⟨fun u =>
    ⟨(Finset.univ.filter (w · = u)).card, Nat.lt_succ_of_le (card_finset_fin_le _)⟩, by simp, ?_⟩
  rw [← Finset.prod_fiberwise' _ w f]
  simp only [Finset.prod_const]

end GaussianFoundations.Cost
end
end

-- CostComplexityMeasures/SupportingFunctionalsPrice/ZeroOneArrays.lean
section
noncomputable section
namespace GaussianFoundations.Cost.MonotoneAdditiveFunctionalsPrice

structure Rel (P : Type) where
  L : Type
  [fin : Fintype L]
  [inh : Nonempty L]
  r : (P → L) → Prop
  ex : ∃ x, r x

instance fgx456_1 : FoundationFieldType (@Rel.fin) := @Rel.fin
instance fgx456_2 : FoundationFieldType (@Rel.inh) := @Rel.inh

variable {P Q : Type}

namespace Rel

instance : Preorder (Rel P) where
  le T R := ∃ (m : P → T.L → Prop) (f : P → T.L → R.L),
    ∀ x, T.r x ↔ (∀ p, m p (x p)) ∧ R.r fun p => f p (x p)
  le_refl T := ⟨fun _ _ => True, fun _ x => x, by simp⟩
  le_trans := fun _ _ _ ⟨m, f, h⟩ ⟨n, g, k⟩ => ⟨fun p x => m p x ∧ n p (f p x), fun p x => g p (f p x),
    fun x => by simp only [h, k, forall_and, and_assoc]⟩

abbrev one : Rel P := ⟨Unit, fun _ => True, ⟨fun _ => (), trivial⟩⟩

abbrev mul (T R : Rel P) : Rel P := ⟨T.L × R.L, fun x => T.r (fun p => (x p).1) ∧ R.r fun p => (x p).2,
  let ⟨x, h⟩ := T.ex; let ⟨y, k⟩ := R.ex; ⟨fun p => (x p, y p), h, k⟩⟩

abbrev pi {ι : Type} [Fintype ι] [DecidableEq ι] (T : ι → Rel P) : Rel P :=
  ⟨∀ i, (T i).L, fun x => ∀ i, (T i).r fun p => x p i,
    ⟨fun p i => (T i).ex.choose p, fun i => (T i).ex.choose_spec⟩⟩

abbrev push [Fintype P] [DecidableEq P] (g : P → Q) (T : Rel P) : Rel Q :=
  ⟨P → T.L, fun x => T.r fun p => x (g p) p, let ⟨x, h⟩ := T.ex; ⟨fun _ => x, h⟩⟩

abbrev equalityWire (a b : P) (X : Type) [Fintype X] [Nonempty X] : Rel P :=
  ⟨X, fun x => x a = x b, ⟨fun _ => Classical.arbitrary X, rfl⟩⟩

lemma mul_le {T T' R R' : Rel P} : T ≤ T' → R ≤ R' → T.mul R ≤ T'.mul R' :=
  fun ⟨m, f, h⟩ ⟨n, g, k⟩ => ⟨fun p x => m p x.1 ∧ n p x.2, fun p x => (f p x.1, g p x.2), fun _ => by
    simp only [h, k, forall_and]; tauto⟩

lemma push_le [Fintype P] [DecidableEq P] (g : P → Q) {T R : Rel P} : T ≤ R → T.push g ≤ R.push g :=
  fun ⟨m, f, h⟩ => ⟨fun q x => ∀ p, g p = q → m p (x p), fun _ x p => f p (x p), fun _ =>
    (h _).trans (and_congr_left' ⟨fun k _ p e => e ▸ k p, fun k p => k _ p rfl⟩)⟩

end Rel

def Stock (P : Type) := Antisymmetrization (Rel P) (· ≤ ·)

instance : PartialOrder (Stock P) := inferInstanceAs (PartialOrder (Antisymmetrization _ _))

def Rel.st (T : Rel P) : Stock P := Quotient.mk _ T

lemma st_surj (t : Stock P) : ∃ T : Rel P, T.st = t := Quotient.exists_rep t

lemma st_le {T R : Rel P} (f : P → T.L → R.L) (h : ∀ x, T.r x ↔ R.r fun p => f p (x p)) :
    T.st ≤ R.st := ⟨fun _ _ => True, f, by simpa using h⟩

lemma st_eq {T R : Rel P} (f : T.L → R.L) (hf : f.Surjective) (h : ∀ x, T.r x ↔ R.r fun p => f (x p)) :
    T.st = R.st :=
  le_antisymm (st_le (fun _ => f) h)
    (st_le (fun _ => Function.surjInv hf) fun x => by simp [h, Function.surjInv_eq])

instance : Mul (Stock P) :=
  ⟨Quotient.map₂ Rel.mul fun _ _ h _ _ k => ⟨Rel.mul_le h.1 k.1, Rel.mul_le h.2 k.2⟩⟩

instance : One (Stock P) := ⟨Rel.one.st⟩

lemma st_mul (T R : Rel P) : T.st * R.st = (T.mul R).st := rfl

lemma st_one : (1 : Stock P) = Rel.one.st := rfl

instance : CommMonoid (Stock P) where
  mul_assoc := by
    rintro ⟨T⟩ ⟨R⟩ ⟨S⟩
    exact st_eq (T := (T.mul R).mul S) (R := T.mul (R.mul S)) _ (Equiv.prodAssoc _ _ _).surjective
      fun _ => and_assoc
  one_mul := by
    rintro ⟨T⟩; exact st_eq (T := Rel.one.mul T) (R := T) _ Prod.snd_surjective fun _ => by simp
  mul_one := by
    rintro ⟨T⟩; exact st_eq (T := T.mul Rel.one) (R := T) _ Prod.fst_surjective fun _ => by simp
  mul_comm := by
    rintro ⟨T⟩ ⟨R⟩; exact st_eq (T := T.mul R) (R := R.mul T) _ Prod.swap_surjective fun _ => and_comm

instance : IsOrderedMonoid (Stock P) where
  mul_le_mul_left := by rintro ⟨T⟩ ⟨R⟩ h ⟨S⟩; exact Rel.mul_le h le_rfl

lemma Stock.one_le (t : Stock P) : 1 ≤ t := by
  obtain ⟨T, rfl⟩ := st_surj t
  obtain ⟨x, h⟩ := T.ex
  exact st_le (T := Rel.one) (fun p _ => x p) fun _ => by simpa using h

lemma Stock.pow_le (t : Stock P) {m n : ℕ} (h : m ≤ n) : t ^ m ≤ t ^ n := pow_le_pow_right' t.one_le h

lemma st_prod {ι : Type} [Fintype ι] [DecidableEq ι] (T : ι → Rel P) :
    ∏ i, (T i).st = (Rel.pi T).st := by
  let R (s : Finset ι) : Rel P := ⟨∀ i, (T i).L, fun x => ∀ i ∈ s, (T i).r fun p => x p i,
    let ⟨x, h⟩ := (Rel.pi T).ex; ⟨x, fun i _ => h i⟩⟩
  have (s : Finset ι) : ∏ i ∈ s, (T i).st = (R s).st := by
    induction s using Finset.induction with
    | empty => exact le_antisymm (Stock.one_le _) (st_le (R := Rel.one) (fun _ _ => ()) (by simp [R]))
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, ih, st_mul]
      refine st_eq (fun x : (T a).L × ∀ i, (T i).L => Function.update x.2 a x.1)
        (fun (x : ∀ i, (T i).L) => ⟨(x a, x), Function.update_eq_self a x⟩) fun x => ?_
      simp only [R, Finset.forall_mem_insert, Function.update_self]
      exact and_congr_right' (forall₂_congr fun i hi => by
        simp [Function.update_of_ne (ne_of_mem_of_not_mem hi ha)])
  rw [this]
  exact st_eq id Function.surjective_id (by simp [R])

lemma st_pow (T : Rel P) (k : ℕ) : T.st ^ k = (Rel.pi fun _ : Fin k => T).st := by
  simp [← st_prod]

def push [Fintype P] [DecidableEq P] (g : P → Q) : Stock P →* Stock Q where
  toFun := Quotient.map (Rel.push g) fun _ _ h => ⟨Rel.push_le g h.1, Rel.push_le g h.2⟩
  map_one' := st_eq (T := Rel.one.push g) (R := Rel.one) (fun _ => ()) (fun _ => ⟨fun _ => (), rfl⟩)
    fun _ => Iff.rfl
  map_mul' := by
    rintro ⟨T⟩ ⟨R⟩
    exact st_eq (T := (T.mul R).push g) (R := (T.push g).mul (R.push g)) _
      (Equiv.arrowProdEquivProdArrow _ _ _).surjective fun _ => Iff.rfl

lemma push_st [Fintype P] [DecidableEq P] (g : P → Q) (T : Rel P) : push g T.st = (T.push g).st := rfl

variable (a b : P) (X Y : Type) [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]

def link : Stock P := (Rel.equalityWire a b X).st

abbrev bitWire : Stock P := link a b Bool

@[simp] lemma push_link [Fintype P] [DecidableEq P] (g : P → Q) :
    push g (link a b X) = link (g a) (g b) X := by
  classical
  refine le_antisymm (show (Rel.equalityWire a b X).push g ≤ Rel.equalityWire (g a) (g b) X from ?_)
    (st_le (T := Rel.equalityWire _ _ X) (R := (Rel.equalityWire a b X).push g) (fun _ x _ => x) fun _ => Iff.rfl)
  refine ⟨fun q x => q = g a → q = g b → x a = x b, fun q x => if q = g a then x a else x b, fun x => ?_⟩
  by_cases h : g a = g b
  · simp [h]
  · simp [h, Ne.symm h]

@[simp] lemma link_self : link a a X = 1 :=
  le_antisymm (st_le (T := Rel.equalityWire a a X) (R := Rel.one) (fun _ _ => ()) (by simp)) (Stock.one_le _)

lemma link_comm : link a b X = link b a X := st_eq id Function.surjective_id fun _ => eq_comm

lemma link_le (h : Fintype.card X ≤ Fintype.card Y) : link a b X ≤ link a b Y :=
  let ⟨f⟩ := Function.Embedding.nonempty_of_card_le h
  st_le (T := Rel.equalityWire a b X) (R := Rel.equalityWire a b Y) (fun _ => f) (by simp)

lemma link_pow (k : ℕ) : link a b X ^ k = link a b (Fin k → X) := by
  rw [link, st_pow]
  exact st_eq id Function.surjective_id fun _ => funext_iff.symm

lemma link_le_bitWire_pow {k : ℕ} (h : Fintype.card X ≤ 2 ^ k) : link a b X ≤ bitWire a b ^ k := by
  rw [link_pow]; exact link_le _ _ _ _ (by simpa)

lemma bitWire_pow_le_link {k : ℕ} (h : 2 ^ k ≤ Fintype.card X) : bitWire a b ^ k ≤ link a b X := by
  rw [link_pow]; exact link_le _ _ _ _ (by simpa)

end GaussianFoundations.Cost.MonotoneAdditiveFunctionalsPrice
end
end

-- CostComplexityMeasures/SupportingFunctionalsPrice/ArrayNetworks.lean
section
noncomputable section
namespace GaussianFoundations.Cost.MonotoneAdditiveFunctionalsPrice
open Finset

open Classical in
def ind (p : Prop) : ℤ := if p then 1 else 0

lemma ind_eq (p : Prop) [Decidable p] : ind p = if p then 1 else 0 := by unfold ind; congr

lemma ind_and (p q : Prop) : ind (p ∧ q) = ind p * ind q := by
  by_cases p <;> by_cases q <;> simp [ind, *]

lemma abs_ind (p : Prop) : |(ind p : ℝ)| ≤ 1 := by by_cases p <;> simp [ind, *]

lemma ind_forall {ι : Type} [Fintype ι] (p : ι → Prop) : ind (∀ i, p i) = ∏ i, ind (p i) := by
  classical simp [ind_eq, Finset.prod_boole]

section Weights
variable {α β : Type} [Fintype α] [Fintype β]

def mass (m : α → ℤ) : ℝ := ∑ a, |(m a : ℝ)|

lemma mass_nonneg (m : α → ℤ) : 0 ≤ mass m := sum_nonneg fun _ _ => abs_nonneg _

lemma abs_le_mass (m : α → ℤ) (a : α) : |(m a : ℝ)| ≤ mass m :=
  single_le_sum (f := fun a => |(m a : ℝ)|) (fun _ _ => abs_nonneg _) (mem_univ a)

lemma mass_le {m : α → ℤ} {b : ℝ} (h : ∀ a, |(m a : ℝ)| ≤ b) : mass m ≤ Fintype.card α * b := by
  simpa [mass] using sum_le_sum (s := univ) fun a _ => h a

lemma mass_comp {m : α → ℤ} {M : α → β → ℤ} {b : ℝ} (h : ∀ a, mass (M a) ≤ b) :
    mass (fun c => ∑ a, m a * M a c) ≤ mass m * b := by
  unfold mass at *
  push_cast
  refine (sum_le_sum fun c _ => abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_comm, sum_mul]
  exact sum_le_sum fun a _ => by simp only [abs_mul, ← mul_sum]; gcongr; exact h a

lemma mass_ind (a : α) : mass (fun b => ind (a = b)) = 1 := by
  classical simp [mass, ind_eq, apply_ite]

def pushforwardWeight (f : α → β) (m : α → ℤ) (b : β) : ℤ := ∑ a, m a * ind (f a = b)

lemma mass_pushforwardWeight_le (f : α → β) (m : α → ℤ) : mass (pushforwardWeight f m) ≤ mass m :=
  (mass_comp fun a => (mass_ind (f a)).le).trans (mul_one _).le

@[simp] lemma sum_pushforwardWeight_mul (f : α → β) (m : α → ℤ) (g : β → ℤ) :
    ∑ b, pushforwardWeight f m b * g b = ∑ a, m a * g (f a) := by
  classical
  simp only [pushforwardWeight, sum_mul]; rw [sum_comm]; simp [ind_eq]

variable {P : Type} [Fintype P] [DecidableEq P]

def contr (m : P → α → ℤ) (G : (P → α) → ℤ) : ℤ := ∑ y : P → α, (∏ p, m p (y p)) * G y

lemma contr_comp (m : P → α → ℤ) (M : P → α → β → ℤ) (G : (P → β) → ℤ) :
    contr (fun p c => ∑ a, m p a * M p a c) G = contr m fun y => contr (fun p => M p (y p)) G := by
  simp only [contr, Fintype.prod_sum, prod_mul_distrib, sum_mul, mul_sum, mul_assoc]
  exact sum_comm

lemma contr_ind (x : P → α) (G : (P → α) → ℤ) : contr (fun p a => ind (x p = a)) G = G x := by
  classical
  simp only [contr, ← ind_forall, ← funext_iff]; simp [ind_eq]

lemma contr_pushforwardWeight (f : P → α → β) (m : P → α → ℤ) (G : (P → β) → ℤ) :
    contr (fun p => pushforwardWeight (f p) (m p)) G = contr m fun y => G fun p => f p (y p) := by
  unfold pushforwardWeight
  simp only [contr_comp m (fun p a c => ind (f p a = c)), contr_ind]

lemma contr_mul (m : P → α → ℤ) (n : P → β → ℤ) (G : (P → α) → ℤ) (H : (P → β) → ℤ) :
    contr (fun p (c : α × β) => m p c.1 * n p c.2)
      (fun y => (G fun p => (y p).1) * H fun p => (y p).2) = contr m G * contr n H := by
  simp only [contr, sum_mul_sum, ← Fintype.sum_prod_type', prod_mul_distrib]
  exact Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow _ _ _) _ _ fun y => by simp; ring

lemma mass_prod (m : P → α → ℤ) : mass (fun y : P → α => ∏ p, m p (y p)) = ∏ p, mass (m p) := by
  simp [mass, Fintype.prod_sum, abs_prod]

lemma mass_prod_le {m : P → α → ℤ} {b : ℝ} (h : ∀ p, mass (m p) ≤ b) :
    mass (fun y : P → α => ∏ p, m p (y p)) ≤ b ^ Fintype.card P := by
  rw [mass_prod, ← card_univ, ← prod_const]
  gcongr with p
  exacts [fun _ _ => mass_nonneg _, h p]

end Weights

variable {P Q α β γ : Type} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q] [Fintype α]
  [Fintype β] [Fintype γ] {b b' : ℝ}

def Rel.val (T : Rel P) (x : P → T.L) : ℤ := ind (T.r x)

def Res (b : ℝ) (f : (P → α) → ℤ) (g : (P → β) → ℤ) : Prop :=
  ∃ M : P → α → β → ℤ, (∀ p a, mass (M p a) ≤ b) ∧ ∀ x, f x = contr (fun p => M p (x p)) g

variable {f : (P → α) → ℤ} {g : (P → β) → ℤ} {h : (P → γ) → ℤ}

lemma Res.mono (H : Res b f g) (hb : b ≤ b') : Res b' f g :=
  let ⟨M, h, e⟩ := H; ⟨M, fun p a => (h p a).trans hb, e⟩

lemma Res.trans (H : Res b f g) (H' : Res b' g h) (hb : 0 ≤ b') : Res (b * b') f h := by
  obtain ⟨M, hM, e⟩ := H
  obtain ⟨N, hN, e'⟩ := H'
  refine ⟨fun p a c => ∑ d, M p a d * N p d c, fun p a => (mass_comp (hN p)).trans ?_, fun x => ?_⟩
  · gcongr; exact hM p a
  · rw [contr_comp (fun p => M p (x p)), e, funext e']

lemma res_pull (u : P → α → β) (g : (P → β) → ℤ) : Res 1 (fun x => g fun p => u p (x p)) g :=
  ⟨fun p a c => ind (u p a = c), fun _ _ => (mass_ind _).le, fun _ => (contr_ind _ _).symm⟩

lemma res_of_le {T R : Rel P} (H : T.st ≤ R.st) : Res 1 T.val R.val := by
  obtain ⟨m, u, H⟩ := H
  refine ⟨fun p a => pushforwardWeight (fun _ : Unit => u p a) fun _ => ind (m p a),
    fun p a => (mass_pushforwardWeight_le _ _).trans (by simpa [mass] using abs_ind _), fun x => ?_⟩
  rw [contr_pushforwardWeight]
  simp [contr, Rel.val, H, ind_and, ind_forall]

lemma Res.mul (H : Res b f g) (u : (P → γ) → ℤ) :
    Res b (fun x : P → γ × α => (u fun p => (x p).1) * f fun p => (x p).2)
      (fun x : P → γ × β => (u fun p => (x p).1) * g fun p => (x p).2) := by
  obtain ⟨M, hM, e⟩ := H
  refine ⟨fun p a => pushforwardWeight (fun c => (a.1, c)) (M p a.2), fun p a => (mass_pushforwardWeight_le _ _).trans (hM _ _),
    fun x => ?_⟩
  rw [contr_pushforwardWeight]
  simp only [e, contr, mul_sum, mul_left_comm]

lemma Res.push [Nonempty β] (H : Res b f g) (hb : 1 ≤ b) (π : P → Q) (u : P → γ → α) :
    Res (b ^ Fintype.card P) (fun x : Q → γ => f fun p => u p (x (π p)))
      (fun x : Q → P → β => g fun p => x (π p) p) := by
  obtain ⟨M, hM, e⟩ := H
  obtain ⟨d⟩ := ‹Nonempty β›
  let N (q : Q) (a : γ) (p : P) : β → ℤ := if π p = q then M p (u p a) else fun c => ind (d = c)
  refine ⟨fun q a y => ∏ p, N q a p (y p), fun q a => mass_prod_le fun p => ?_, fun x => ?_⟩
  · simp only [N]; split_ifs
    exacts [hM _ _, (mass_ind d).trans_le hb]
  dsimp only
  rw [e]
  refine Fintype.sum_of_injective (fun y q p => if π p = q then y p else d)
    (fun y z h => funext fun p => by simpa using congrFun₂ h (π p) p) _ _ (fun y hy => ?_) fun y => ?_
  · obtain ⟨q, p, h, k⟩ : ∃ q p, π p ≠ q ∧ d ≠ y q p := by
      by_contra! h
      refine hy ⟨fun p => y (π p) p, funext₂ fun q p => ?_⟩
      by_cases k : π p = q <;> simp [k]
      exact h q p k
    exact mul_eq_zero_of_left (prod_eq_zero (mem_univ q) (prod_eq_zero (mem_univ p)
      (by simp [N, h, ind, k]))) _
  · simp only [ite_true]
    rw [prod_comm]
    congr 1
    refine prod_congr rfl fun p _ => ?_
    rw [Fintype.prod_eq_single (π p) fun q h => by simp [N, h.symm, ind]]
    simp [N]

lemma res_single {Y : Type} [Fintype Y] [Nonempty Y] (a : P) (u : P → α → β) (v : α → Y → β)
    (c : α → Y → Prop) (g : (P → β) → ℤ) : Res (Fintype.card Y)
      (fun x : P → α => ∑ y, ind (c (x a) y) * g fun p => if p = a then v (x a) y else u p (x p)) g := by
  obtain ⟨d⟩ := ‹Nonempty Y›
  refine ⟨fun p z => pushforwardWeight (fun y => if p = a then v z y else u p z)
    fun y => ind (if p = a then c z y else y = d),
    fun p z => (mass_pushforwardWeight_le _ _).trans ((mass_le fun _ => abs_ind _).trans (by simp)), fun x => ?_⟩
  rw [contr_pushforwardWeight]
  refine Fintype.sum_of_injective (fun y p => if p = a then y else d)
    (fun y z h => by simpa using congrFun h a) _ _ (fun y hy => ?_) fun y => ?_
  · obtain ⟨p, h, k⟩ : ∃ p, p ≠ a ∧ y p ≠ d := by
      by_contra! h
      exact hy ⟨y a, funext fun p => by by_cases k : p = a <;> simp [k, h]⟩
    exact mul_eq_zero_of_left (prod_eq_zero (mem_univ p) (by simp [h, ind, k])) _
  · rw [Fintype.prod_eq_single a fun q h => by simp [h, ind]]
    simp only [ite_true]
    congr 2; ext p
    by_cases k : p = a <;> simp [k]

end GaussianFoundations.Cost.MonotoneAdditiveFunctionalsPrice
end
end

-- CostComplexityMeasures/SupportingFunctionalsPrice/CycleNetworks.lean
section
noncomputable section
namespace GaussianFoundations.Cost.MonotoneAdditiveFunctionalsPrice
open Finset Fintype

variable (I J S S' : Type) [Fintype I] [Fintype J] [Fintype S] [Fintype S'] [Nonempty I] [Nonempty J]
  [Nonempty S] [Nonempty S'] {A B C D α : Type} {N : ℝ}

abbrev cycRel : Rel (Fin 4) :=
  (Rel.equalityWire 0 3 I).mul ((Rel.equalityWire 1 2 J).mul ((Rel.equalityWire 0 1 S).mul (.equalityWire 3 2 S')))

def cyc (a b s s' : ℕ) : Stock (Fin 4) :=
  bitWire 0 3 ^ a * (bitWire 1 2 ^ b * (bitWire 0 1 ^ s * bitWire 3 2 ^ s'))

lemma cyc_mul (a b s s' c d t t' : ℕ) :
    cyc a b s s' * cyc c d t t' = cyc (a + c) (b + d) (s + t) (s' + t') := by
  simp only [cyc, pow_add]; ac_rfl

lemma cyc_pow (a b s s' k : ℕ) : cyc a b s s' ^ k = cyc (a * k) (b * k) (s * k) (s' * k) := by
  simp only [cyc, mul_pow, pow_mul]

lemma cyc_le (a b s s' : ℕ) :
    cyc a b s s' ≤ (cycRel (Fin (2 ^ a)) (Fin (2 ^ b)) (Fin (2 ^ s)) (Fin (2 ^ s'))).st := by
  simp only [cyc, ← st_mul]
  gcongr <;> exact bitWire_pow_le_link _ _ _ (by simp)

def Cyc (N : ℝ) (f : A → B → C → D → ℤ) : Prop :=
  ∃ (m₀ : A → I × S → ℤ) (m₁ : B → J × S → ℤ) (m₂ : C → J × S' → ℤ) (m₃ : D → I × S' → ℤ),
    (∀ x y, |(m₀ x y : ℝ)| ≤ N) ∧ (∀ x y, |(m₁ x y : ℝ)| ≤ N) ∧ (∀ x y, |(m₂ x y : ℝ)| ≤ N) ∧
    (∀ x y, |(m₃ x y : ℝ)| ≤ N) ∧
    ∀ a b c d, f a b c d = ∑ i, ∑ s, m₀ a (i, s) * ∑ j, m₁ b (j, s) * ∑ t, m₂ c (j, t) * m₃ d (i, t)

variable {I J S S'}

lemma contr_succ [Fintype α] {n : ℕ} (m : Fin (n + 1) → α → ℤ) (G : (Fin (n + 1) → α) → ℤ) :
    contr m G = ∑ a, m 0 a * contr (fun p => m p.succ) fun y => G (Matrix.vecCons a y) := by
  unfold contr
  rw [← (Fin.consEquiv fun _ => α).sum_comp, sum_prod_type]
  simp only [mul_sum, Fin.prod_univ_succ, mul_assoc]; rfl

lemma contr_four [Fintype α] (m : Fin 4 → α → ℤ) (G : (Fin 4 → α) → ℤ) :
    contr m G = ∑ a, m 0 a * ∑ b, m 1 b * ∑ c, m 2 c * ∑ d, m 3 d * G ![a, b, c, d] := by
  simp only [contr_succ]
  simp [contr, Matrix.empty_eq]

lemma contr_cyc (m : Fin 4 → I × J × S × S' → ℤ) : contr m (cycRel I J S S').val =
    ∑ i, ∑ s, pushforwardWeight (fun x => (x.1, x.2.2.1)) (m 0) (i, s) *
      ∑ j, pushforwardWeight (fun x => (x.2.1, x.2.2.1)) (m 1) (j, s) *
      ∑ t, pushforwardWeight (fun x => (x.2.1, x.2.2.2)) (m 2) (j, t) * pushforwardWeight (fun x => (x.1, x.2.2.2)) (m 3) (i, t) := by
  classical
  have (m₀ : I × S → ℤ) (m₁ : J × S → ℤ) (m₂ : J × S' → ℤ) (m₃ : I × S' → ℤ) :
      ∑ i, ∑ s, m₀ (i, s) * ∑ j, m₁ (j, s) * ∑ t, m₂ (j, t) * m₃ (i, t) = ∑ a, m₀ a * ∑ b, m₁ b *
        ∑ c, m₂ c * ∑ d, m₃ d * ind (a.1 = d.1 ∧ b.1 = c.1 ∧ a.2 = b.2 ∧ d.2 = c.2) := by
    simp [sum_prod_type, ind_eq, ite_and]
  rw [this, contr_four]
  simp only [sum_pushforwardWeight_mul]; rfl

lemma Res.cyc [Fintype α] {f : (Fin 4 → α) → ℤ} (h : Res N f (cycRel I J S S').val) :
    Cyc I J S S' N fun a b c d => f ![a, b, c, d] := by
  obtain ⟨M, hM, e⟩ := h
  have k {β : Type} [Fintype β] (u : I × J × S × S' → β) (p a y) : |(pushforwardWeight u (M p a) y : ℝ)| ≤ N :=
    (abs_le_mass (pushforwardWeight u (M p a)) y).trans ((mass_pushforwardWeight_le u (M p a)).trans (hM p a))
  refine ⟨_, _, _, _, k (fun x => (x.1, x.2.2.1)) 0, k (fun x => (x.2.1, x.2.2.1)) 1,
    k (fun x => (x.2.1, x.2.2.2)) 2, k (fun x => (x.1, x.2.2.2)) 3, fun a b c d => ?_⟩
  beta_reduce
  rw [e, contr_cyc]
  simp only [Matrix.cons_val]

lemma pushforwardWeight_pushforwardWeight_of_leftInverse {β : Type} [Fintype α] [Fintype β] {f : α → β} {g : β → α} (m : α → ℤ)
    (h : ∀ a, g (f a) = a) : pushforwardWeight g (pushforwardWeight f m) = m := by
  classical
  ext a
  rw [pushforwardWeight, sum_pushforwardWeight_mul]; simp [h, ind_eq]

lemma Cyc.res [Fintype α] {f : A → B → C → D → ℤ} (h : Cyc I J S S' N f) (hI : card I ≤ N)
    (hJ : card J ≤ N) (hS : card S ≤ N) (hS' : card S' ≤ N) (a : α → A) (b : α → B) (c : α → C)
    (d : α → D) :
    Res (N ^ 3) (fun x : Fin 4 → α => f (a (x 0)) (b (x 1)) (c (x 2)) (d (x 3))) (cycRel I J S S').val := by
  obtain ⟨m₀, m₁, m₂, m₃, h₀, h₁, h₂, h₃, e⟩ := h
  obtain ⟨i, j, s, t⟩ : I × J × S × S' := Classical.arbitrary _
  have hN : 0 ≤ N := le_trans (by positivity) hI
  have key {X Y : Type} [Fintype X] [Fintype Y] (hX : card X ≤ N) (hY : card Y ≤ N) {m : X × Y → ℤ}
      (h : ∀ y, |(m y : ℝ)| ≤ N) (u : X × Y → I × J × S × S') : mass (pushforwardWeight u m) ≤ N ^ 3 :=
    (mass_pushforwardWeight_le _ _).trans ((mass_le h).trans (by rw [card_prod, pow_three']; push_cast; gcongr))
  refine ⟨![fun z => pushforwardWeight (fun x => (x.1, j, x.2, t)) (m₀ (a z)),
    fun z => pushforwardWeight (fun x => (i, x.1, x.2, t)) (m₁ (b z)), fun z => pushforwardWeight (fun x => (i, x.1, s, x.2)) (m₂ (c z)),
    fun z => pushforwardWeight (fun x => (x.1, j, s, x.2)) (m₃ (d z))], fun p z => ?_, fun x => ?_⟩
  · fin_cases p <;> simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Matrix.cons_val]
    exacts [key hI hS (h₀ _) _, key hJ hS (h₁ _) _, key hJ hS' (h₂ _) _, key hI hS' (h₃ _) _]
  · rw [contr_cyc]
    simp only [Matrix.cons_val]
    rw [pushforwardWeight_pushforwardWeight_of_leftInverse, pushforwardWeight_pushforwardWeight_of_leftInverse, pushforwardWeight_pushforwardWeight_of_leftInverse, pushforwardWeight_pushforwardWeight_of_leftInverse, e] <;> exact fun _ => rfl

lemma Cyc.flip {f : A → B → C → D → ℤ} (h : Cyc I J S S' N f) :
    Cyc J I S S' N fun b a d c => f a b c d := by
  obtain ⟨m₀, m₁, m₂, m₃, h₀, h₁, h₂, h₃, e⟩ := h
  refine ⟨m₁, m₀, m₃, m₂, h₁, h₀, h₃, h₂, fun b a d c => ?_⟩
  simp only [e, mul_sum, ← sum_prod_type']
  exact Fintype.sum_equiv ⟨fun x => (x.2.2.1, x.2.1, x.1, x.2.2.2), fun x => (x.2.2.1, x.2.1, x.1, x.2.2.2),
    fun _ => rfl, fun _ => rfl⟩ _ _ fun x => by simp only [Equiv.coe_fn_mk]; ring

lemma Cyc.narrow [Fintype A] [Nonempty A] {f : A → B → C → D → ℤ} (h : Cyc I J S S' N f) (hI : card I ≤ N) :
    ∃ (I' : Type) (_ : Fintype I') (_ : Nonempty I'), card I' ≤ card I ∧ card I' ≤ card A * card S ∧
      Cyc I' J S S' (N ^ 3) f := by
  classical
  have h1 : 1 ≤ N := le_trans (Nat.one_le_cast.2 Fintype.card_pos) hI
  have h3 : N ≤ N ^ 3 := le_self_pow₀ h1 (by simp)
  obtain ⟨m₀, m₁, m₂, m₃, h₀, h₁, h₂, h₃, e⟩ := h
  rcases le_total (card I) (card A * card S) with k | k
  · exact ⟨I, ‹_›, ‹_›, le_rfl, k, m₀, m₁, m₂, m₃, fun _ _ => (h₀ _ _).trans h3, fun _ _ => (h₁ _ _).trans h3,
      fun _ _ => (h₂ _ _).trans h3, fun _ _ => (h₃ _ _).trans h3, e⟩
  refine ⟨A × S, inferInstance, inferInstance, by simpa, by simp, fun a y => ind (y.1 = (a, y.2)), m₁, m₂,
    fun d y => ∑ i, m₀ y.1.1 (i, y.1.2) * m₃ d (i, y.2), fun _ _ => (abs_ind _).trans (h1.trans h3),
    fun _ _ => (h₁ _ _).trans h3, fun _ _ => (h₂ _ _).trans h3, fun d y => ?_, fun a b c d => ?_⟩
  · push_cast
    calc _ ≤ ∑ _i : I, N * N := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => by
          rw [abs_mul]; gcongr; exacts [h₀ _ _, h₃ _ _])
      _ ≤ _ := by rw [sum_const, nsmul_eq_mul, pow_three]; gcongr; exact hI
  · rw [e, sum_comm, sum_comm (γ := A × S)]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [ind_eq, ite_mul, one_mul, zero_mul, Fintype.sum_ite_eq']
    simp only [mul_sum]
    rw [sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [sum_comm]; congr! 2; ring

lemma Cyc.of_ladder {p q s s' : ℕ} {T : Arr A B D C ℤ} (h : Ladder N p q s s' T) :
    Cyc (Fin p) (Fin q) (Fin s) (Fin s') N fun a b c d => T (d, c) (a, b) := by
  obtain ⟨U, O, ⟨f, g, hf, hg, e⟩, ⟨f', g', hf', hg', e'⟩, rfl⟩ := h
  refine ⟨fun a y => f y.2 y.1 a, fun a y => g y.2 y.1 a, fun a y => g' y.2 a y.1, fun a y => f' y.2 a y.1,
    fun _ _ => hf .., fun _ _ => hg .., fun _ _ => hg' .., fun _ _ => hf' .., fun a b c d => ?_⟩
  simp only [Matrix.mul_apply, sum_prod_type, e, e', mul_sum, sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_comm]; congr! 3; ring

lemma Cyc.ladder {p q s s' : ℕ} {f : α → α → α → α → ℤ} (h : Cyc (Fin p) (Fin q) (Fin s) (Fin s') N f)
    (a : A → α) (b : B → α) (c : C → α) (d : D → α) :
    Ladder N p q s s' (.of fun i j => f (a j.1) (b j.2) (c i.2) (d i.1) : Arr A B D C ℤ) := by
  obtain ⟨m₀, m₁, m₂, m₃, h₀, h₁, h₂, h₃, e⟩ := h
  refine ⟨.of fun i j => ∑ t, m₀ (a j.1) (i.1, t) * m₁ (b j.2) (i.2, t),
    .of fun i j => ∑ t, m₃ (d i.1) (j.1, t) * m₂ (c i.2) (j.2, t),
    ⟨fun t => .of fun i j => m₀ (a j) (i, t), fun t => .of fun i j => m₁ (b j) (i, t), fun _ _ _ => h₀ ..,
      fun _ _ _ => h₁ .., fun _ _ => rfl⟩,
    ⟨fun t => .of fun i j => m₃ (d i) (j, t), fun t => .of fun i j => m₂ (c i) (j, t), fun _ _ _ => h₃ ..,
      fun _ _ _ => h₂ .., fun _ _ => rfl⟩, ?_⟩
  ext i j
  simp only [Matrix.mul_apply, Matrix.of_apply, sum_prod_type, e, mul_sum, sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_comm]; congr! 3; ring

def lg (X : Type) [Fintype X] : ℝ := Real.logb 2 (card X)

lemma logCard_nonneg₂ (X : Type) [Fintype X] : 0 ≤ lg X := by unfold lg Real.logb; positivity

lemma exists_bits (X : Type) [Fintype X] [Nonempty X] :
    ∃ a : ℕ, card X ≤ 2 ^ a ∧ lg X ≤ a ∧ ∀ y : ℝ, card X ≤ y → a ≤ Real.logb 2 y + 1 := by
  have h0 : (0 : ℝ) < card X := by exact_mod_cast Fintype.card_pos
  refine ⟨⌈lg X⌉₊, ?_, Nat.le_ceil _, fun y hy => (Nat.ceil_lt_add_one (logCard_nonneg₂ X)).le.trans ?_⟩
  · exact_mod_cast (Real.logb_le_iff_le_rpow one_lt_two h0).1 (Nat.le_ceil (lg X))
  · gcongr; exact Real.logb_le_logb_of_le one_lt_two h0 hy

def lift {R : Type} (T : D × C → A × B → R) (x : Fin 4 → A × B × C × D) : R :=
  T ((x 3).2.2.2, (x 2).2.2.1) ((x 0).1, (x 1).2.1)

lemma res_of_net [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Nonempty A] [Nonempty B] {ρ ρ' x : ℝ}
    {T : Arr A B D C ℤ} (h : Net 1 ρ ρ' N x T) (hρ : 0 ≤ ρ) (hρ' : 0 ≤ ρ') :
    ∃ (a b s s' : ℕ) (R : Rel (Fin 4)), R.st ≤ cyc a b s s' ∧ Res (N ^ 27) (lift T) R.val ∧
      a + b + s + s' ≤ 4 * (Real.logb 2 N + 1) ∧ a ≤ lg A + s + 1 ∧ b ≤ lg B + s + 1 ∧
      a + b + ρ * s + ρ' * s' ≤ x / Real.log 2 + (2 + ρ + ρ') := by
  obtain ⟨p, q, s, s', hp, hq, hs, hs', hN, h, hx⟩ := h
  have := NeZero.of_pos hp; have := NeZero.of_pos hq; have := NeZero.of_pos hs; have := NeZero.of_pos hs'
  have dv {n : ℕ} (h : n ∣ p * q * s * s') : (card (Fin n) : ℝ) ≤ N :=
    le_trans (by rw [Fintype.card_fin]; exact_mod_cast Nat.le_of_dvd (by positivity) h) hN
  have p1 := dv (n := p) ⟨q * s * s', by ring⟩; have q1 := dv (n := q) ⟨p * s * s', by ring⟩
  have s1 := dv (n := s) ⟨p * q * s', by ring⟩; have s1' := dv (n := s') ⟨p * q * s, by ring⟩
  have h1 : 1 ≤ N := le_trans (Nat.one_le_cast.2 Fintype.card_pos) p1
  obtain ⟨I, _, _, i1, i2, h⟩ := (Cyc.of_ladder h).narrow p1
  obtain ⟨J, _, _, j1, j2, h⟩ := h.flip.narrow (q1.trans (le_self_pow₀ h1 (by simp)))
  have i3 := (Nat.cast_le.2 i1).trans p1; have j3 := (Nat.cast_le.2 j1).trans q1
  have h9 : N ≤ (N ^ 3) ^ 3 := by rw [← pow_mul]; exact le_self_pow₀ h1 (by simp)
  obtain ⟨a, a1, -, a2⟩ := exists_bits I
  obtain ⟨b, b1, -, b2⟩ := exists_bits J
  obtain ⟨c, c1, c3, c2⟩ := exists_bits (Fin s)
  obtain ⟨d, d1, -, d2⟩ := exists_bits (Fin s')
  refine ⟨a, b, c, d, cycRel I J (Fin s) (Fin s'), ?_,
    (h.flip.res (α := A × B × C × D) (i3.trans h9) (j3.trans h9) (s1.trans h9) (s1'.trans h9) (·.1) (·.2.1)
      (·.2.2.1) (·.2.2.2)).mono (le_of_eq (by ring)), by linarith [a2 _ i3, b2 _ j3, c2 _ s1, d2 _ s1'], ?_, ?_, ?_⟩
  · simp only [cyc, ← st_mul]
    gcongr <;> exact link_le_bitWire_pow _ _ _ ‹_›
  · have := a2 _ (Nat.cast_le.2 i2)
    rw [Nat.cast_mul, Real.logb_mul (by positivity) (by positivity)] at this
    unfold lg at *; linarith
  · have := b2 _ (Nat.cast_le.2 j2)
    rw [Nat.cast_mul, Real.logb_mul (by positivity) (by positivity)] at this
    unfold lg at *; linarith
  · grw [a2 p (by simpa using i1), b2 q (by simpa using j1), c2 s (by simp), d2 s' (by simp), ← hx]
    unfold Real.logb; apply le_of_eq; ring

end GaussianFoundations.Cost.MonotoneAdditiveFunctionalsPrice
end
end

-- CostComplexityMeasures/SupportingFunctionalsPrice/FunctionalExistence.lean
section
noncomputable section
namespace GaussianFoundations.Cost.MonotoneAdditiveFunctionalsPrice
open Filter Nat

variable {M : Type*} [CommMonoid M]

structure Rules (B : M → Set M → Prop) : Prop where
  refl {T 𝓗} : T ∈ 𝓗 → B T 𝓗
  cut {T 𝓗 𝓖} : B T 𝓗 → (∀ R ∈ 𝓗, B R 𝓖) → B T 𝓖
  mul {T 𝓗} (U) : B T 𝓗 → B (U * T) ((U * ·) '' 𝓗)
  pow {T 𝓗} {n : ℕ} : 0 < n → B T 𝓗 → B (T ^ n) ((· ^ n) '' 𝓗)
  one (T) : B 1 {T}
  fin {T 𝓗} : B T 𝓗 → ∃ 𝓕 ⊆ 𝓗, 𝓕.Finite ∧ B T 𝓕

structure Good (B : M → Set M → Prop) (f : M → ℝ) : Prop where
  nonneg (T) : 0 ≤ f T
  mul (T U) : f (T * U) ≤ f T + f U
  pow (T) (n : ℕ) : f (T ^ n) = n * f T
  le {T 𝓗 U x} : 0 ≤ x → B T 𝓗 → (∀ R ∈ 𝓗, f (U * R) ≤ x) → f (U * T) ≤ x

structure IsMonotoneAdditiveFunctionalOfPrice (B : M → Set M → Prop) (p : M → ℝ) : Prop where
  nonneg (T) : 0 ≤ p T
  mul (T U) : p (T * U) = p T + p U
  le {T 𝓗 x} : 0 ≤ x → B T 𝓗 → (∀ R ∈ 𝓗, p R ≤ x) → p T ≤ x

variable {B : M → Set M → Prop} {f : M → ℝ}

def marginal (f : M → ℝ) (V T : M) : ℝ := ⨅ n : ℕ, f (T * V ^ n) - n * f V

lemma Good.anti (h : Good B f) (V T : M) : Antitone fun n : ℕ => f (T * V ^ n) - n * f V :=
  antitone_nat_of_succ_le fun n => by
    have := h.mul (T * V ^ n) V
    rw [pow_succ, ← mul_assoc]; push_cast; linarith

lemma Good.term_nonneg (h : Good B f) (r : Rules B) (V T : M) (n : ℕ) :
    0 ≤ f (T * V ^ n) - n * f V := by
  have := h.le (U := V ^ n) (h.nonneg (T * V ^ n)) (r.one T) (by simp [mul_comm])
  rw [mul_one, h.pow] at this; linarith

lemma Good.tendsto (h : Good B f) (r : Rules B) (V T : M) :
    Tendsto (fun n : ℕ => f (T * V ^ n) - n * f V) atTop (nhds (marginal f V T)) :=
  tendsto_atTop_ciInf (h.anti V T) ⟨0, by rintro _ ⟨n, rfl⟩; exact h.term_nonneg r V T n⟩

lemma Good.marginal_le (h : Good B f) (r : Rules B) (V T : M) : marginal f V T ≤ f T := by
  simpa using (h.anti V T).le_of_tendsto (h.tendsto r V T) 0

lemma Good.marginal_self (h : Good B f) (r : Rules B) (V U : M) :
    marginal f V (U * V) = marginal f V U + f V :=
  tendsto_nhds_unique (h.tendsto r V _) <|
    (((h.tendsto r V U).comp (tendsto_add_atTop_nat 1)).add_const (f V)).congr fun n => by
      simp only [Function.comp, pow_succ', pow_add, mul_assoc]; push_cast; rw [pow_one, ← pow_succ, pow_succ' V n]; ring

lemma Good.marginal_along (h : Good B f) (r : Rules B) (V : M) {W : M} {c : ℝ}
    (hW : ∀ U, f (U * W) = f U + c) (U : M) : marginal f V (U * W) = marginal f V U + c :=
  tendsto_nhds_unique (h.tendsto r V _) <| ((h.tendsto r V U).add_const c).congr fun n => by
    rw [mul_right_comm, hW]; ring

lemma Good.one (h : Good B f) : f 1 = 0 := by simpa using h.pow 1 0

lemma Good.marginal (h : Good B f) (r : Rules B) (V : M) : Good B (marginal f V) := by
  have hm (T : M) {m : ℕ} (hm : 0 < m) :=
    (h.tendsto r V T).comp (tendsto_id.atTop_mul_const' hm)
  refine ⟨fun T => le_ciInf (h.term_nonneg r V T), fun T U => ?_, fun T m => ?_, ?_⟩
  · refine le_of_tendsto_of_tendsto' (hm (T * U) two_pos) ((h.tendsto r V T).add (h.tendsto r V U))
      fun n => ?_
    have := h.mul (T * V ^ n) (U * V ^ n)
    rw [mul_mul_mul_comm, ← pow_add] at this
    simp only [Function.comp, id, mul_two]; push_cast; linarith
  · rcases m.eq_zero_or_pos with rfl | h0
    · simp [MonotoneAdditiveFunctionalsPrice.marginal, h.pow]
    refine tendsto_nhds_unique (hm (T ^ m) h0) (((h.tendsto r V T).const_mul (m : ℝ)).congr fun n => ?_)
    simp only [Function.comp, id]
    rw [pow_mul, ← mul_pow, h.pow]; push_cast; ring
  · intro T 𝓗 U x hx hB hR
    obtain ⟨𝓕, h1, h2, h3⟩ := r.fin hB
    refine le_of_forall_gt_imp_ge_of_dense fun y hy => le_of_tendsto (h.tendsto r V _) ?_
    filter_upwards [h2.eventually_all.2 fun R hr =>
      (h.tendsto r V (U * R)).eventually_le_const ((hR R (h1 hr)).trans_lt hy)] with n hn
    rw [sub_le_iff_le_add, mul_right_comm]
    refine h.le (add_nonneg (by linarith) (mul_nonneg n.cast_nonneg (h.nonneg V))) h3 fun R hr => ?_
    rw [mul_right_comm]; linarith [hn R hr]

lemma Good.iInf {ι : Type*} [Nonempty ι] {g : ι → M → ℝ} (h : ∀ i, Good B (g i)) (r : Rules B)
    (hd : Directed (· ≥ ·) g) : Good B fun T => ⨅ i, g i T := by
  have hl (i T) : ⨅ i, g i T ≤ g i T := ciInf_le ⟨0, by rintro _ ⟨i, rfl⟩; exact (h i).nonneg T⟩ i
  refine ⟨fun T => le_ciInf fun i => (h i).nonneg T, fun T U => le_ciInf_add_ciInf fun i j => ?_,
    fun T n => by simp [(h _).pow, Real.mul_iInf_of_nonneg], ?_⟩
  · obtain ⟨k, h1, h2⟩ := hd i j
    linarith [hl k (T * U), (h k).mul T U, h1 T, h2 U]
  · intro T 𝓗 U x hx hB hR
    obtain ⟨𝓕, h1, h2, h3⟩ := r.fin hB
    refine le_of_forall_gt_imp_ge_of_dense fun y hy => ?_
    choose i hi using fun R : 𝓕 => exists_lt_of_ciInf_lt ((hR R (h1 R.2)).trans_lt hy)
    have := h2.to_subtype
    obtain ⟨k, hk⟩ := hd.finite_le i
    exact (hl k _).trans ((h k).le (by linarith) h3 fun R hr => (hk ⟨R, hr⟩ _).trans (hi ⟨R, hr⟩).le)

theorem Good.exists_functional_le_and_eq_of_mul (h : Good B f) (r : Rules B) : ∃ p, IsMonotoneAdditiveFunctionalOfPrice B p ∧ p ≤ f ∧
    ∀ W c, (∀ U, f (U * W) = f U + c) → p W = c := by
  let S : Set (M → ℝ) := {q | Good B q ∧ ∀ W c, (∀ U, f (U * W) = f U + c) → ∀ U, q (U * W) = q U + c}
  have key (c : Set (M → ℝ)) (hc : c ⊆ S) (ch : IsChain (· ≥ ·) c) (y) (hy : y ∈ c) :
      ∃ q ∈ S, ∀ z ∈ c, q ≤ z := by
    have : Nonempty c := ⟨⟨y, hy⟩⟩
    have hb (T) : BddBelow (Set.range fun q : c => q.1 T) :=
      ⟨0, by rintro _ ⟨i, rfl⟩; exact (hc i.2).1.nonneg T⟩
    refine ⟨fun T => ⨅ q : c, q.1 T, ⟨Good.iInf (fun q => (hc q.2).1) r ch.directedOn.directed_val,
      fun W a hW U => ?_⟩, fun z hz T => ciInf_le (hb T) ⟨z, hz⟩⟩
    dsimp only
    rw [ciInf_add (hb U)]
    exact iInf_congr fun q => (hc q.2).2 W a hW U
  obtain ⟨p, hp, ⟨hg, hl⟩, hm⟩ : ∃ p ≤ f, Minimal (· ∈ S) p :=
    zorn_le_nonempty₀ (α := (M → ℝ)ᵒᵈ) S key f ⟨h, fun _ _ h => h⟩
  refine ⟨p, ⟨hg.nonneg, fun T V => ?_, fun hx hB hR => ?_⟩, hp, fun W c hW => ?_⟩
  · have e : MonotoneAdditiveFunctionalsPrice.marginal p V = p := le_antisymm (hg.marginal_le r V)
      (hm ⟨hg.marginal r V, fun W c hW => hg.marginal_along r V (hl W c hW)⟩ (hg.marginal_le r V))
    simpa only [e] using hg.marginal_self r V T
  · simpa using hg.le (U := 1) hx hB (by simpa using hR)
  · simpa [hg.one] using hl W c hW 1

structure Tariff (Ψ : M → ℝ → Prop) : Prop where
  one : Ψ 1 0
  mul {R S x y} : Ψ R x → Ψ S y → Ψ (R * S) (x + y)
  mono {R x y} : Ψ R x → x ≤ y → Ψ R y
  total (R) : ∃ x, Ψ R x

variable {Ψ : M → ℝ → Prop}

lemma Tariff.pow (t : Tariff Ψ) {R x} (h : Ψ R x) (n : ℕ) : Ψ (R ^ n) (n * x) := by
  induction n with
  | zero => simpa using t.one
  | succ n ih => simpa [pow_succ, add_mul] using t.mul ih h

def Affords (B : M → Set M → Prop) (Ψ : M → ℝ → Prop) (T : M) (x : ℝ) : Prop :=
  ∃ n : ℕ, 0 < n ∧ B (T ^ n) {R | Ψ R (n * x)}

lemma Affords.eventually {T x y} (h : Affords B Ψ T x) (r : Rules B) (t : Tariff Ψ) (hy : x ≤ y) :
    ∀ᶠ j : ℕ in atTop, ∀ m : ℕ, 0 < m → B (T ^ (m * j !)) {R | Ψ R (m * j ! * y)} := by
  obtain ⟨n, hn, h⟩ := h
  filter_upwards [eventually_ge_atTop n] with j hj m hm
  obtain ⟨d, hd⟩ := (Nat.dvd_factorial hn hj).mul_left m
  have h0 : 0 < d := Nat.pos_of_mul_pos_left (hd ▸ Nat.mul_pos hm j.factorial_pos)
  rw [← Nat.cast_mul, hd, pow_mul]
  refine r.cut (r.pow h0 h) ?_
  rintro _ ⟨R, hR, rfl⟩
  refine r.refl (t.mono (t.pow hR d) ?_)
  rw [← mul_assoc, mul_comm (d : ℝ)]; push_cast; gcongr

theorem exists_good (r : Rules B) (t : Tariff Ψ) : ∃ f, Good B f ∧ (∀ R x, 0 ≤ x → Ψ R x → f R ≤ x) ∧
    ∀ T x, f T < x → Affords B Ψ T x := by
  let f (T : M) := sInf {x | 0 ≤ x ∧ Affords B Ψ T x}
  have h0 (T) : 0 ≤ f T := Real.sInf_nonneg fun _ h => h.1
  have h1 {T x} (hx : 0 ≤ x) (h : Affords B Ψ T x) : f T ≤ x := csInf_le ⟨0, fun _ h => h.1⟩ ⟨hx, h⟩
  have h2 {R x} (h : Ψ R x) : Affords B Ψ R x := ⟨1, one_pos, r.refl (by simpa using h)⟩
  have h3 {T y} (h : f T < y) :
      ∀ᶠ j : ℕ in atTop, ∀ m : ℕ, 0 < m → B (T ^ (m * j !)) {R | Ψ R (m * j ! * y)} := by
    obtain ⟨z, hz⟩ := t.total T
    obtain ⟨x, hx, h⟩ := exists_lt_of_csInf_lt (s := {x | 0 ≤ x ∧ Affords B Ψ T x})
      ⟨|z|, abs_nonneg z, h2 (t.mono hz (le_abs_self z))⟩ h
    exact hx.2.eventually r t h.le
  have h4 {T y} (h : f T < y) : ∀ᶠ j : ℕ in atTop, B (T ^ j !) {R | Ψ R (j ! * y)} :=
    (h3 h).mono fun j h => by simpa using h 1 one_pos
  refine ⟨f, ⟨h0, fun T U => ?_, fun T n => ?_, ?_⟩, fun R x hx h => h1 hx (h2 h), fun T x h => ?_⟩
  · refine le_add_of_forall_lt_add' fun x hx y hy => ?_
    obtain ⟨j, a, b⟩ := ((h4 hx).and (h4 hy)).exists
    refine h1 (by linarith [h0 T, h0 U]) ⟨j !, j.factorial_pos, ?_⟩
    rw [mul_pow]
    refine r.cut (r.mul _ b) ?_
    rintro _ ⟨R, hR, rfl⟩
    dsimp only; rw [mul_comm]
    refine r.cut (r.mul _ a) ?_
    rintro _ ⟨S, hS, rfl⟩
    exact r.refl (t.mono (t.mul hR hS) (by linarith))
  · rcases n.eq_zero_or_pos with rfl | hn
    · simpa using le_antisymm (h1 le_rfl (h2 t.one)) (h0 1)
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    apply le_antisymm
    · rw [← div_le_iff₀' hn']
      refine le_of_forall_gt_imp_ge_of_dense fun y hy => ?_
      obtain ⟨j, a⟩ := (h3 hy).exists
      rw [div_le_iff₀' hn']
      refine h1 (mul_nonneg hn'.le ((h0 _).trans hy.le)) ⟨j !, j.factorial_pos, ?_⟩
      rw [← pow_mul, ← mul_assoc, mul_comm (j ! : ℝ)]; exact a n hn
    · refine le_of_forall_gt_imp_ge_of_dense fun y hy => ?_
      obtain ⟨j, a⟩ := (h4 hy).exists
      rw [← le_div_iff₀' hn']
      refine h1 (div_nonneg ((h0 _).trans hy.le) hn'.le) ⟨n * j !, by positivity, ?_⟩
      rw [pow_mul, show ((n * j ! : ℕ) : ℝ) * (y / n) = j ! * y by push_cast; field_simp]
      exact a
  · intro T 𝓗 U x hx hB hR
    obtain ⟨𝓕, a, b, c⟩ := r.fin hB
    refine le_of_forall_gt_imp_ge_of_dense fun y hy => ?_
    obtain ⟨j, hj⟩ := (b.eventually_all.2 fun R hr => h4 ((hR R (a hr)).trans_lt hy)).exists
    refine h1 (by linarith) ⟨j !, j.factorial_pos, r.cut (r.pow j.factorial_pos (r.mul U c)) ?_⟩
    rintro _ ⟨_, ⟨R, hr, rfl⟩, rfl⟩
    exact hj R hr
  · obtain ⟨j, a⟩ := (h4 h).exists
    exact ⟨j !, j.factorial_pos, a⟩
where
  le_add_of_forall_lt_add' {a b c : ℝ} (h : ∀ x, b < x → ∀ y, c < y → a ≤ x + y) : a ≤ b + c :=
    le_of_forall_pos_le_add fun ε hε => by
      linarith [h (b + ε / 2) (by linarith) (c + ε / 2) (by linarith)]

theorem affords (r : Rules B) (t : Tariff Ψ) {V T : M} {c x : ℝ}
    (h : ∀ p, IsMonotoneAdditiveFunctionalOfPrice B p → (∀ R y, 0 ≤ y → Ψ R y → p R ≤ y) → c ≤ p V → p T < x) (hc : 0 ≤ c)
    (hV : Ψ V c) : ∃ l : ℕ, Affords B Ψ (T * V ^ l) (x + l * c) := by
  obtain ⟨f, hf, h1, h2⟩ := exists_good r t
  suffices ∃ l : ℕ, f (T * V ^ l) < x + l * c from this.imp fun l => h2 _ _
  rcases (h1 V c hc hV).lt_or_eq with hlt | he
  · obtain ⟨l, hl⟩ := exists_lt_nsmul (sub_pos.2 hlt) (f T - x)
    rw [nsmul_eq_mul] at hl
    exact ⟨l, by linarith [hf.mul T (V ^ l), hf.pow V l]⟩
  have g := hf.marginal r V
  obtain ⟨p, hp, hle, hl⟩ := (g.marginal r T).exists_functional_le_and_eq_of_mul r
  have := h p hp (fun R y hy hR => (hle R).trans ((g.marginal_le r T R).trans
    ((hf.marginal_le r V R).trans (h1 R y hy hR))))
    (by rw [hl V _ (g.marginal_along r T (hf.marginal_self r V)), he])
  rw [hl T _ (g.marginal_self r T)] at this
  obtain ⟨l, hl⟩ := exists_lt_of_ciInf_lt this
  exact ⟨l, by rw [he] at hl; linarith⟩

end GaussianFoundations.Cost.MonotoneAdditiveFunctionalsPrice
end
end

-- CostComplexityMeasures/SupportingFunctionalsPrice/Constructions.lean
section
noncomputable section
namespace GaussianFoundations.Cost.MonotoneAdditiveFunctionalsPrice
open Finset Filter

section Spans
variable {I J : Type} [Fintype I] [Fintype J] {H H' M M' c : ℝ} {𝒩 𝒩' : (I → ℤ) → Prop} {T : I → ℤ}

def Spans (H M : ℝ) (𝒩 : (I → ℤ) → Prop) (T : I → ℤ) : Prop :=
  ∃ F : Finset (I → ℤ), F.card ≤ M ∧ (∀ f ∈ F, 𝒩 f) ∧
    ∀ ℓ, mass ℓ ≤ H → (∀ f ∈ F, ℓ ⬝ᵥ f = 0) → ℓ ⬝ᵥ T = 0

lemma Spans.self (h : 𝒩 T) (hM : 1 ≤ M) : Spans H M 𝒩 T := ⟨{T}, by simpa, by simpa, by simp⟩

lemma Spans.mono (h : Spans H M 𝒩 T) (hH : H' ≤ H) (hM : M ≤ M') (hN : ∀ f, 𝒩 f → 𝒩' f) :
    Spans H' M' 𝒩' T :=
  let ⟨F, a, b, c⟩ := h; ⟨F, a.trans hM, fun f h => hN f (b f h), fun ℓ h => c ℓ (h.trans hH)⟩

lemma Spans.trans (h : Spans H M 𝒩 T) (h' : ∀ f, 𝒩 f → Spans H M' 𝒩' f) (hM : 0 ≤ M') :
    Spans H (M * M') 𝒩' T := by
  classical
  obtain ⟨F, a, b, c⟩ := h
  choose! G a' b' c' using h'
  refine ⟨F.biUnion G, ?_, fun f hf => ?_, fun ℓ h k => c ℓ h fun f hf => c' f (b f hf) ℓ h fun g hg =>
    k g (mem_biUnion.2 ⟨f, hf, hg⟩)⟩
  · calc ((F.biUnion G).card : ℝ) ≤ ∑ f ∈ F, ((G f).card : ℝ) := by exact_mod_cast card_biUnion_le
      _ ≤ F.card * M' := by simpa using sum_le_sum fun f hf => a' f (b f hf)
      _ ≤ _ := by gcongr
  · obtain ⟨g, hg, hf⟩ := mem_biUnion.1 hf
    exact b' g (b g hg) f hf

lemma Spans.map {𝒩' : (J → ℤ) → Prop} (h : Spans (H * c) M 𝒩 T) (hc : 0 ≤ c) (Φ : (I → ℤ) → J → ℤ)
    (hΦ : ∀ j, ∃ m, mass m ≤ c ∧ ∀ f, Φ f j = ∑ i, m i * f i) (hN : ∀ f, 𝒩 f → 𝒩' (Φ f)) :
    Spans H M 𝒩' (Φ T) := by
  classical
  obtain ⟨F, a, b, d⟩ := h
  choose m hm e using hΦ
  refine ⟨F.image Φ, le_trans (by exact_mod_cast card_image_le) a, forall_mem_image.2 fun f h => hN f (b f h),
    fun ℓ h k => ?_⟩
  have (f : I → ℤ) : ℓ ⬝ᵥ Φ f = (fun i => ∑ j, ℓ j * m j i) ⬝ᵥ f := by
    simp only [dotProduct, e, mul_sum, sum_mul, mul_assoc]; exact sum_comm
  rw [this]
  exact d _ ((mass_comp hm).trans (by gcongr)) fun f hf => this f ▸ k _ (mem_image_of_mem _ hf)

lemma Spans.mask {𝒩' : (J → ℤ) → Prop} (h : Spans H M 𝒩 T) (m : J → Prop) (u : J → I)
    (hN : ∀ f, 𝒩 f → 𝒩' fun j => ind (m j) * f (u j)) : Spans H M 𝒩' fun j => ind (m j) * T (u j) :=
  Spans.map (c := 1) (by rwa [mul_one]) zero_le_one (fun f j => ind (m j) * f (u j))
    (fun j => ⟨pushforwardWeight (fun _ : Unit => u j) fun _ => ind (m j),
      (mass_pushforwardWeight_le _ _).trans (by simpa [mass] using abs_ind _), by simp⟩) hN

lemma Spans.pull {𝒩' : (J → ℤ) → Prop} (h : Spans H M 𝒩 T) (u : J → I)
    (hN : ∀ f, 𝒩 f → 𝒩' fun j => f (u j)) : Spans H M 𝒩' fun j => T (u j) := by
  simpa [ind] using h.mask (𝒩' := 𝒩') (fun _ => True) u (by simpa [ind] using hN)

end Spans

variable {P Q α β : Type} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q] [Fintype α]
  [Fintype β] {b b' H M : ℝ} {𝓡 𝓖 𝓗 : Set (Stock P)} {s t : Stock P}

def IsNetworkOn (b : ℝ) (𝓡 : Set (Stock P)) (f : (P → α) → ℤ) : Prop := ∃ R : Rel P, R.st ∈ 𝓡 ∧ Res b f R.val

lemma Res.right {f : (P → α) → ℤ} {R S : Rel P} (h : Res b f R.val) (k : R.st ≤ S.st) : Res b f S.val := by
  simpa using h.trans (res_of_le k) zero_le_one

lemma Res.spans {f : (P → α) → ℤ} {g : (P → β) → ℤ} (h : Res b f g) (hb : 0 ≤ b) (hb' : 0 ≤ b')
    (k : Spans (H * b ^ Fintype.card P) M (IsNetworkOn b' 𝓡) g) : Spans H M (IsNetworkOn (b * b') 𝓡) f := by
  obtain ⟨N, hN, e⟩ := h
  rw [funext e]
  exact k.map (by positivity) (fun g (x : P → α) => contr (fun p => N p (x p)) g)
    (fun x => ⟨_, mass_prod_le fun p => hN p (x p), fun _ => rfl⟩)
    fun g ⟨R, a, c⟩ => ⟨R, a, Res.trans ⟨N, hN, fun _ => rfl⟩ c hb'⟩

def Made (b H M : ℝ) (t : Stock P) (𝓡 : Set (Stock P)) : Prop :=
  ∀ T : Rel P, T.st ≤ t → Spans H M (IsNetworkOn b 𝓡) T.val

lemma Spans.made {T : Rel P} (h : Spans H M (IsNetworkOn b 𝓡) T.val) (hb : 0 ≤ b) : Made b H M T.st 𝓡 :=
  fun S k => by simpa using (res_of_le k).spans (H := H) zero_le_one hb (by simpa using h)

lemma val_mul (U T : Rel P) :
    (U.mul T).val = fun x => (U.val fun p => (x p).1) * T.val fun p => (x p).2 :=
  funext fun _ => ind_and _ _

lemma Made.mul (h : Made b H M t 𝓡) (hb : 0 ≤ b) (u : Stock P) : Made b H M (u * t) ((u * ·) '' 𝓡) := by
  obtain ⟨T, rfl⟩ := st_surj t
  obtain ⟨U, rfl⟩ := st_surj u
  refine Spans.made (T := U.mul T) ?_ hb
  rw [val_mul]
  exact (h T le_rfl).mask _ _ fun f ⟨R, a, c⟩ => ⟨U.mul R, ⟨_, a, rfl⟩, val_mul U R ▸ c.mul U.val⟩

lemma Made.mono (h : Made b H M t 𝓡) (hb : b ≤ b') (hs : s ≤ t) (hR : ∀ r ∈ 𝓡, ∃ g ∈ 𝓖, r ≤ g) :
    Made b' H M s 𝓖 := fun T k => (h T (k.trans hs)).mono le_rfl le_rfl fun f ⟨R, a, c⟩ => by
  obtain ⟨g, h1, h2⟩ := hR _ a
  obtain ⟨G, rfl⟩ := st_surj g
  exact ⟨G, h1, (c.right h2).mono hb⟩

def Builds (t : Stock P) (𝓗 : Set (Stock P)) : Prop :=
  ∃ 𝓕 ⊆ 𝓗, 𝓕.Finite ∧ ∃ b ≥ (1 : ℝ), ∀ H : ℝ, ∀ M > (1 : ℝ), ∀ᶠ k : ℕ in atTop,
    Made (b ^ k) (H ^ k) (M ^ k) (t ^ k) ((· ^ k) '' 𝓕)

abbrev From (s t : Stock P) : Prop := Builds s {t}

lemma from_of_le (h : s ≤ t) : From s t := by
  refine ⟨_, le_rfl, by simp, 1, le_rfl, fun H M hM => .of_forall fun k T hT => ?_⟩
  obtain ⟨R, e⟩ := st_surj (t ^ k)
  exact .self ⟨R, by simp [e], by simpa using res_of_le (hT.trans (e ▸ pow_le_pow_left' h k))⟩
    (one_le_pow₀ hM.le)

lemma Builds.mono (h : Builds t 𝓗) (k : 𝓗 ⊆ 𝓖) : Builds t 𝓖 := let ⟨F, a, b⟩ := h; ⟨F, a.trans k, b⟩

lemma Builds.cut (h : Builds t 𝓗) (h' : ∀ r ∈ 𝓗, Builds r 𝓖) : Builds t 𝓖 := by
  obtain ⟨F, h1, h2, b, hb, h⟩ := h
  have := h2.to_subtype
  choose G g1 g2 c hc g using fun r : F => h' r (h1 r.2)
  obtain ⟨d, hd⟩ := Finite.exists_le c
  refine ⟨⋃ r, G r, Set.iUnion_subset g1, Set.finite_iUnion g2, b * max d 1,
    one_le_mul_of_one_le_of_one_le hb (le_max_right _ _), fun H M hM => ?_⟩
  have hs : 1 < √M := by rw [Real.lt_sqrt] <;> simp [hM.lt]
  filter_upwards [h H _ hs, eventually_all.2 fun r => g r (H * b ^ Fintype.card P) _ hs] with k h g T hT
  rw [← Real.mul_self_sqrt (by linarith : 0 ≤ M), mul_pow, mul_pow]
  refine (h T hT).trans ?_ (by positivity)
  rintro f ⟨R, ⟨r, hr, e⟩, a⟩
  refine a.spans (by positivity) (by positivity) ?_
  rw [pow_right_comm, ← mul_pow]
  refine (g ⟨r, hr⟩).mono (pow_le_pow_left₀ (by linarith [hc ⟨r, hr⟩]) (le_max_of_le_left (hd _)) k)
    le_rfl (fun x hx => ⟨x, Set.image_mono (Set.subset_iUnion G _) hx, le_rfl⟩) R e.ge

lemma Builds.mul (u : Stock P) (h : Builds t 𝓗) : Builds (u * t) ((u * ·) '' 𝓗) := by
  obtain ⟨F, h1, h2, b, hb, h⟩ := h
  refine ⟨_, Set.image_mono h1, h2.image _, b, hb, fun H M hM => (h H M hM).mono fun k h => ?_⟩
  simpa only [Set.image_image, mul_pow] using h.mul (by positivity) (u ^ k)

lemma Builds.pow {n : ℕ} (hn : 0 < n) (h : Builds t 𝓗) : Builds (t ^ n) ((· ^ n) '' 𝓗) := by
  obtain ⟨F, h1, h2, b, hb, h⟩ := h
  refine ⟨_, Set.image_mono h1, h2.image _, b ^ n, one_le_pow₀ hb, fun H M hM => ?_⟩
  have hs : 1 < M ^ (n : ℝ)⁻¹ := Real.one_lt_rpow hM (by positivity)
  filter_upwards [(tendsto_id.const_mul_atTop' hn).eventually (h (max |H| 1) _ hs)] with k h T hT
  simp only [id, pow_mul, Real.rpow_inv_natCast_pow (by linarith : 0 ≤ M) hn.ne'] at h
  rw [Set.image_image]
  refine (h T hT).mono ((le_abs_self _).trans ?_) le_rfl fun _ h => h
  rw [abs_pow]; gcongr
  exact (le_max_left _ _).trans (le_self_pow₀ (le_max_right _ _) hn.ne')

theorem rules : Rules (Builds (P := P)) where
  refl h := (from_of_le le_rfl).mono (by simpa)
  cut := .cut
  mul := .mul
  pow := .pow
  one t := from_of_le t.one_le
  fin := fun ⟨F, a, b, c⟩ => ⟨F, a, b, F, le_rfl, b, c⟩

lemma From.trans (h : From s t) (k : Builds t 𝓗) : Builds s 𝓗 := h.cut (by simpa)

lemma From.mul {s' t' : Stock P} (h : From s t) (k : From s' t') : From (s * s') (t * t') :=
  From.trans (t := s * t') (by simpa using Builds.mul s k) (by simpa [mul_comm] using Builds.mul t' h)

lemma From.pow (h : From s t) (n : ℕ) : From (s ^ n) (t ^ n) := by
  induction n with
  | zero => exact from_of_le le_rfl
  | succ n ih => exact ih.mul h

lemma from_of_res {S T : Rel P} (h : Res b S.val T.val) (hb : 1 ≤ b) : From S.st T.st := by
  have (k : ℕ) : ∃ S' T' : Rel P, S'.st = S.st ^ k ∧ T'.st = T.st ^ k ∧ Res (b ^ k) S'.val T'.val := by
    induction k with
    | zero => exact ⟨.one, .one, rfl, rfl, res_of_le le_rfl⟩
    | succ k ih =>
      obtain ⟨S', T', e, e', ih⟩ := ih
      refine ⟨S.mul S', T'.mul T, by rw [← st_mul, e, pow_succ'], by rw [← st_mul, e', pow_succ], ?_⟩
      refine Res.trans (g := (T'.mul S).val) (Res.right (R := S.mul T') ?_ (mul_comm S.st T'.st).le) ?_
        (by linarith) <;> rw [val_mul, val_mul]
      exacts [ih.mul _, h.mul _]
  refine ⟨_, le_rfl, by simp, b, hb, fun H M hM => .of_forall fun k => ?_⟩
  obtain ⟨S', T', e, e', h⟩ := this k
  exact e ▸ Spans.made (.self ⟨T', by simp [e'], h⟩ (one_le_pow₀ hM.le)) (by positivity)

lemma from_guess {S T : Rel P} {Y : Type} [Fintype Y] [Nonempty Y] (a : P) (u : P → S.L → T.L)
    (v : S.L → Y → T.L) (c : S.L → Y → Prop) (y : (P → S.L) → Y)
    (h : ∀ x z, (c (x a) z ∧ T.r fun p => if p = a then v (x a) z else u p (x p)) ↔ z = y x ∧ S.r x) :
    From S.st T.st := by
  classical
  refine from_of_res (b := Fintype.card Y) ?_ (Nat.one_le_cast.2 Fintype.card_pos)
  convert res_single a u v c T.val with x
  simp only [Rel.val, ← ind_and, h]
  simp [ind_eq, ite_and]

lemma Builds.round {T : Rel P} {S : Rel Q} {𝓖 : Set (Stock Q)} (h : Builds T.st 𝓗)
    (E : (Q → S.L) → P → T.L) (hE : ∀ x, S.r x ↔ T.r (E x))
    (k : ∀ r ∈ 𝓗, ∃ (g : P → Q) (u : P → S.L → T.L), push g r ∈ 𝓖 ∧ ∀ x p, E x p = u p (x (g p))) :
    Builds S.st 𝓖 := by
  obtain ⟨F, h1, h2, b, hb, h⟩ := h
  have := h2.to_subtype
  choose g u hg hu using fun r : F => k r (h1 r.2)
  refine ⟨_, Set.range_subset_iff.2 hg, Set.finite_range _, b ^ Fintype.card P, one_le_pow₀ hb,
    fun H M hM => (h H M hM).mono fun n h => ?_⟩
  rw [st_pow] at h ⊢
  refine Spans.made ?_ (by positivity)
  have e : (Rel.pi fun _ : Fin n => S).val =
      fun x => (Rel.pi fun _ : Fin n => T).val fun p i => E (fun q => x q i) p := by
    ext x; simp [Rel.val, hE]
  rw [e]
  refine (h _ le_rfl).pull _ ?_
  rintro f ⟨R, ⟨r, hr, e⟩, a⟩
  refine ⟨R.push (g ⟨r, hr⟩), ⟨_, ⟨⟨r, hr⟩, rfl⟩, by simp [← push_st, ← e]⟩, ?_⟩
  simp only [hu ⟨r, hr⟩]
  rw [pow_right_comm]
  exact a.push (one_le_pow₀ hb) (g ⟨r, hr⟩) fun p (z : Fin n → S.L) i => u ⟨r, hr⟩ p (z i)

lemma Builds.push (h : Builds t 𝓗) (g : P → Q) : Builds (push g t) (push g '' 𝓗) := by
  obtain ⟨T, rfl⟩ := st_surj t
  exact h.round (S := T.push g) (fun x p => x (g p) p) (fun _ => Iff.rfl)
    fun r hr => ⟨g, fun p z => z p, ⟨r, hr, rfl⟩, fun _ _ => rfl⟩

lemma wire_from_wire_mul_wire (a b c : P) : From (bitWire a c) (bitWire a b * bitWire b c) := by
  by_cases h : a = b
  · exact from_of_le (by simp [h])
  by_cases k : c = b
  · exact from_of_le (by simp [k])
  exact from_guess (S := .equalityWire a c Bool) (T := (Rel.equalityWire a b Bool).mul (.equalityWire b c Bool)) b
    (fun _ x => (x, x)) (fun _ y => (y, y)) (fun _ _ => True) (fun x => x a) fun x z => by
      simp only [h, k, ite_true, ite_false]; grind

lemma from_star (t : Stock P) (a : P) : ∃ n : ℕ, From t (∏ p, bitWire p a ^ n) := by
  obtain ⟨T, rfl⟩ := st_surj t
  refine ⟨Fintype.card T.L, From.trans (t := ∏ p, link p a T.L) ?_
    (from_of_le (by gcongr; exact link_le_bitWire_pow _ _ _ Nat.lt_two_pow_self.le))⟩
  simp only [link, st_prod]
  refine from_guess (Y := P → T.L) a (fun _ x _ => x) (fun _ y => y) (fun x y => y a = x ∧ T.r y) id
    fun x z => ⟨fun ⟨⟨h, h'⟩, k⟩ => ?_, ?_⟩
  · obtain rfl : z = x := funext fun p => by
      by_cases e : p = a
      · rwa [e]
      · simpa [e] using (k p).symm
    exact ⟨rfl, h'⟩
  · rintro ⟨rfl, h⟩
    exact ⟨⟨rfl, h⟩, fun p => by by_cases e : p = a <;> simp [e]⟩

abbrev IsMonotoneAdditiveOnArrays (p : Stock P → ℝ) : Prop := IsMonotoneAdditiveFunctionalOfPrice Builds p

namespace IsMonotoneAdditiveFunctionalOfPrice
variable {p : Stock P → ℝ} (hp : IsMonotoneAdditiveOnArrays p)
include hp

lemma one : p 1 = 0 := by simpa using hp.mul 1 1

lemma pow (t : Stock P) (n : ℕ) : p (t ^ n) = n * p t := by
  induction n with
  | zero => simp [hp.one]
  | succ n ih => simp [pow_succ, hp.mul, ih, add_mul]

lemma of_from (h : From s t) : p s ≤ p t := hp.le (hp.nonneg t) h (by simp)

lemma mono (h : s ≤ t) : p s ≤ p t := hp.of_from (from_of_le h)

lemma triangle (a b c : P) : p (bitWire a c) ≤ p (bitWire a b) + p (bitWire b c) :=
  hp.mul _ _ ▸ hp.of_from (wire_from_wire_mul_wire a b c)

lemma push (g : Q → P) : IsMonotoneAdditiveOnArrays fun t => p (push g t) :=
  ⟨fun _ => hp.nonneg _, by simp [hp.mul], fun hx h k => hp.le hx (h.push g) (by simpa using k)⟩

lemma link (a b : P) (X : Type) [Fintype X] [Nonempty X] :
    p (link a b X) = Real.logb 2 (Fintype.card X) * p (bitWire a b) := by
  have key (k : ℕ) : k * |p (MonotoneAdditiveFunctionalsPrice.link a b X) - Real.logb 2 (Fintype.card X) * p (bitWire a b)| ≤
      p (bitWire a b) := by
    have h1 := hp.mono (bitWire_pow_le_link a b (Fin k → X) (Nat.pow_log_le_self 2 Fintype.card_ne_zero))
    have h2 := hp.mono (link_le_bitWire_pow a b (Fin k → X) (Nat.lt_pow_succ_log_self one_lt_two _).le)
    have h3 := Real.natLog_le_logb (Fintype.card (Fin k → X)) 2
    have h4 := Nat.lt_floor_add_one (Real.logb (2 : ℕ) (Fintype.card (Fin k → X)))
    rw [Real.natFloor_logb_natCast] at h4
    rw [← link_pow, hp.pow, hp.pow] at h1 h2
    generalize Nat.log 2 (Fintype.card (Fin k → X)) = n at *
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.logb_pow, Nat.cast_ofNat,
      Nat.cast_succ] at h2 h3 h4
    have := hp.nonneg (bitWire a b)
    rw [← abs_of_nonneg (k.cast_nonneg (α := ℝ)), ← abs_mul, abs_le]
    constructor <;> nlinarith
  by_contra h
  obtain ⟨k, hk⟩ := exists_lt_nsmul (abs_pos.2 (sub_ne_zero.2 h)) (p (bitWire a b))
  exact (key k).not_gt (by simpa using hk)

end IsMonotoneAdditiveFunctionalOfPrice

end GaussianFoundations.Cost.MonotoneAdditiveFunctionalsPrice
end
end

-- Theta/Marks/UniformFunctions.lean
section
noncomputable section
namespace GaussianFoundations.Theta.Marks
open Function Equiv Finset
open scoped Classical
variable {X A B : Type} {f g : X → A}

def Uniform (f : X → A) : Prop := ∃ (M : Type) (e : X ≃ A × M), ∀ x, (e x).1 = f x

theorem uniform_equiv (e : X ≃ A) : Uniform e := ⟨Unit, e.trans (prodPUnit A).symm, fun _ => rfl⟩

theorem Uniform.comp {g : A → B} (k : Uniform g) (h : Uniform f) : Uniform fun x => g (f x) := by
  obtain ⟨⟨M, e, h⟩, N, e', k⟩ := And.intro h k
  exact ⟨N × M, (e.trans (e'.prodCongr (.refl _))).trans (prodAssoc ..), by simp [h, k]⟩

theorem uniform_restrict {j : A → B} (h : Injective j) : Uniform fun (x : B → Bool) a => x (j a) :=
  (uniform_equiv ((ofInjective j h).symm.arrowCongr (.refl Bool))).comp
    (f := fun (x : B → Bool) (a : Set.range j) => x a) ⟨_, piEquivPiSubtypeProd (· ∈ Set.range j) _, fun _ => rfl⟩

theorem Uniform.surjective [Nonempty X] (h : Uniform f) : Surjective f := fun a => by
  obtain ⟨M, e, h⟩ := h
  exact ⟨e.symm (a, (e Classical.ofNonempty).2), by simp [← h]⟩

theorem Uniform.exists_perm [Finite X] [Nonempty X] (h : Uniform f) (k : Uniform g) : ∃ σ : Perm X, ∀ x, f (σ x) = g x := by
  obtain ⟨⟨M, e, h⟩, N, e', k⟩ := And.intro h k
  have a := Nat.card_congr e; have b := Nat.card_congr e'
  rw [Nat.card_prod] at a b
  have p := (Nat.card_pos (α := X)).ne'
  have := Nat.finite_of_card_ne_zero (right_ne_zero_of_mul (a ▸ p))
  have := Nat.finite_of_card_ne_zero (right_ne_zero_of_mul (b ▸ p))
  obtain ⟨m⟩ := Finite.card_eq.1 (mul_left_cancel₀ (left_ne_zero_of_mul (a ▸ p)) (b.symm.trans a))
  exact ⟨(e'.trans ((Equiv.refl _).prodCongr m)).trans e.symm, by simp [← h, ← k]⟩

theorem Uniform.exists_register [Fintype A] [Fintype B] {f : (B → Bool) → A → Bool} (h : Uniform f) :
    ∃ (j : A ↪ B) (σ : Perm (B → Bool)), ∀ x, f (σ x) = fun a => x (j a) := by
  obtain ⟨j⟩ : Nonempty (A ↪ B) :=
    Embedding.nonempty_of_card_le (by simpa [Nat.pow_le_pow_iff_right] using Fintype.card_le_of_surjective _ h.surjective)
  exact ⟨j, h.exists_perm (uniform_restrict j.injective)⟩

theorem exists_uniform [Fintype X] [Fintype A] [AddCommGroup A] {E : Set A} (z : 0 ∈ E) (gen : AddSubmonoid.closure E = ⊤)
    (d : Fintype.card A ∣ Fintype.card X) (f : X → A)
    (h : ∀ a, #{x | f x = a} ≤ ((Fintype.card A : ℝ)⁻¹ + (Fintype.card A : ℝ)⁻¹ ^ 2) * Fintype.card X) :
    ∃ g : X → A, Uniform g ∧ ∀ x, g x - f x ∈ E := by
  obtain ⟨M, e⟩ := d
  have p : (0 : ℝ) < Fintype.card A := by positivity
  obtain ⟨g, inj, m⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective fun x (a : A × Fin M) => a.1 - f x ∈ E).1 fun S => by
    let N : Finset A := {a | ∃ x ∈ S, a - f x ∈ E}
    suffices #S ≤ #N * M from this.trans (le_trans (by simp) (card_le_card (s := N ×ˢ univ) fun a => by simp [N]))
    obtain rfl | ⟨x, hx⟩ := S.eq_empty_or_nonempty
    · simp
    have sub : S.image f ⊆ N := image_subset_iff.2 fun x h => by simpa [N] using ⟨x, h, by simpa⟩
    obtain eq | lt := sub.eq_or_ssubset
    · have k a : a + f x ∈ N := by
        induction a using AddSubmonoid.induction_of_closure_eq_top_left gen with
        | zero => simpa using sub (mem_image_of_mem f hx)
        | add_left b hb a ih =>
          obtain ⟨y, hy, e⟩ := mem_image.1 (eq ▸ ih)
          simpa [N] using ⟨y, hy, by simpa [e]⟩
      simpa [eq_univ_of_forall (s := N) fun a => by simpa using k (a - f x), e] using S.card_le_univ
    have a : (#(S.image f) : ℝ) + 1 ≤ #N := mod_cast card_lt_card lt
    have b : (#(S.image f) : ℝ) / Fintype.card A ≤ 1 := (div_le_one p).2 (mod_cast card_le_univ _)
    rify; rw [card_eq_sum_card_image f S, Nat.cast_sum]
    refine (sum_le_card_nsmul _ _ _ fun a _ => le_trans (by gcongr; simp) (h a)).trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right ((add_le_add le_rfl b).trans a) M.cast_nonneg)
    rw [e, nsmul_eq_mul]; push_cast; field_simp
  exact ⟨fun x => (g x).1, ⟨_, .ofBijective g ((Fintype.bijective_iff_injective_and_card g).2 ⟨inj, by simp [e]⟩), fun _ => rfl⟩, m⟩

end GaussianFoundations.Theta.Marks
end
end

-- Theta/Bubble/DirectSums.lean
section
noncomputable section
namespace GaussianFoundations.Theta.Bubble
open Lin.Sub
variable {K β ι : Type} {T : Finset K} {F : β → Finset K} {L L' : Lin}

structure Parts (T : Finset K) (F : β → Finset K) : Prop where
  subset (b) : F b ⊆ T
  unique : ∀ a ∈ T, ∃! b, a ∈ F b

namespace Parts
variable (h : Parts T F)

abbrev incl (b : β) (p : F b × ι) : T × ι := (⟨p.1, h.subset b p.1.2⟩, p.2)

theorem bijective : Function.Bijective fun x : Σ b, F b × ι => h.incl x.1 x.2 := by
  refine ⟨?_, fun p => let ⟨b, m, _⟩ := h.unique _ p.1.2; ⟨⟨b, ⟨_, m⟩, p.2⟩, rfl⟩⟩
  rintro ⟨b, ⟨a, m⟩, i⟩ ⟨b', ⟨a', m'⟩, i'⟩ ⟨⟩
  obtain rfl := (h.unique _ (h.subset _ m)).unique m m'; rfl

include h in
theorem sum [Fintype β] (f : K → ℝ) : ∑ a ∈ T, f a = ∑ b, ∑ a ∈ F b, f a := by
  simpa [Fintype.sum_sigma, Fintype.sum_prod_type, Finset.sum_attach] using ((h.bijective (ι := Unit)).sum_comp fun p => f p.1).symm

variable [Finite β] [Finite ι] (Y Z : ∀ b, L.Sub (F b × ι))

def glue : L.Sub (T × ι) := (sigma Y).reindex (.ofBijective _ h.bijective)

@[simp] theorem mem_glue {x} : x ∈ h.glue Y ↔ ∀ b, (fun p => x (h.incl b p)) ∈ Y b := by simp [glue]
theorem glue_inf : (h.glue fun b => Y b ⊓ Z b) = h.glue Y ⊓ h.glue Z := by simp [glue, sigma_inf, reindex_inf]
theorem lax_glue (φ : Lax L L') : φ (h.glue Y) = h.glue fun b => φ (Y b) := by simp [glue]
theorem rk_glue [Ranked L] [Fintype β] : rk (h.glue Y) = ∑ b, rk (Y b) := by simp [glue]
theorem dist_glue [Ranked L] [Fintype β] : dist (h.glue Y) (h.glue Z) = ∑ b, dist (Y b) (Z b) := by simp [glue]

theorem glue_pi (Y : β → K → L.Sub ι) (Z : K → L.Sub ι) (e : ∀ b, ∀ a ∈ F b, Y b a = Z a) :
    (h.glue fun b => pi fun a => Y b a) = pi fun a : T => Z a := by
  apply GaussianFoundations.Lin.Sub.ext; intro x
  simp only [mem_glue, mem_pi, e _ _ (Subtype.prop _)]
  exact ⟨fun H a => let ⟨b, m, _⟩ := h.unique _ a.2; H b ⟨a, m⟩, fun H b a => H ⟨a, h.subset b a.2⟩⟩

theorem map_glue {T' : Finset K} {F' : β → Finset K} (h' : Parts T' F') {κ : Type} [Finite κ] (f : T' × κ → T × ι)
    (g : ∀ b, F' b × κ → F b × ι) (e : ∀ b p, f (h'.incl b p) = h.incl b (g b p)) :
    (h.glue Y).map (.pull f) = h'.glue fun b => (Y b).map (.pull (g b)) := by
  refine le_antisymm (map_le_iff.2 fun x m => (h'.mem_glue _).2 fun b => ⟨_, (h.mem_glue _).1 m b, by simp [e]⟩) fun y m => ?_
  choose x m q using fun b => mem_map.1 ((h'.mem_glue _).1 m b)
  obtain ⟨z, hz⟩ := (h.bijective (ι := ι)).1.surjective_comp_right fun p => x p.1 p.2
  replace hz b p : z (h.incl b p) = x b p := congrFun hz ⟨b, p⟩
  refine mem_map.2 ⟨z, by simpa [hz], funext (h'.bijective.2.forall.2 fun p => ?_)⟩
  simpa [e, hz] using congrFun (q p.1) p.2

end GaussianFoundations.Theta.Bubble.Parts
end
end

-- RiemannRoch/Stage/Defs.lean
section
noncomputable section
namespace GaussianFoundations.RiemannRochFamily
variable {L : Lin} [World L] {ι : Type} [Finite ι]

def hull (a : ℝ) (R : L.Sub ι) : ℝ := sInf ((fun K => Nat.card ι - rk K + a * exc K R) '' {K | Neutral K})

structure Stage (L : Lin) [World L] (c ε : ℝ) (m : ℕ) where
  (s D M u price : ℝ)
  le_s : m + 1 ≤ s
  D_pos : 0 < D
  D_le : D ≤ ε
  le_M : s / D ≤ M
  u_pos : 0 < u
  price_pos : 0 < price
  (sites base : Set Site)
  point : ℕ → Set Site
  countable : sites.Countable
  base_subset : base ⊆ sites
  point_subset (i) : point i ⊆ sites
  disjoint (i) : Disjoint base (point i)
  pairwise : Pairwise fun i j => Disjoint (point i) (point j)
  R : L.Sub Unit
  isBundle_R : Bdl R
  on_R : On base R
  slopes_R : SlopesLe 0 R ⊤ (c * s)
  I : ℕ → L.Sub Unit
  isBundle_I (i) : Bdl (I i)
  on_I (i) : On (point i) (I i)
  slopes_I (i) : SlopesLe 0 (I i) ⊤ (c * M)
  ht_I (i) : ht (I i) ≤ c * (2 * D)
  alike (i j) : ∃ g : Equiv.Perm Site, g '' point i = point j ∧ perm g (I i) = I j
  block (d : Finset ℕ) : d.card * D ≤ 2 * s → s * rk (step ⊥ (d.inf I) (c * (ε - d.card * D))) ≤ ε
  K₀ : L.Sub Unit
  neutral_K₀ : Neutral K₀
  on_K₀ : On sites K₀
  rk_K₀ : 1 - rk K₀ ≤ u * (s + ε)
  mul_excess_K0_le : M ^ m * price * exc K₀ R ≤ u
  K : ℕ → L.Sub Unit
  neutral_K (i) : Neutral (K i)
  on_K (i) : On sites (K i)
  K₀_le (i) : K₀ ≤ K i
  K_ne_top (i) : K i ≠ ⊤
  rk_K (i) : 1 - rk (K i) ≤ u * D * (1 + ε / s)
  exc_K (i) : M ^ m * price * exc (K i) (R ⊔ I i) ≤ u
  le_hull : u * (s - ε) ≤ hull price R
  le_hull_I (i) : u * D * (1 - ε) ≤ hull price (R ⊔ I i)

def Stage.Resolves {c ε : ℝ} {m : ℕ} (P : Stage L c ε m) (A : L.Sub Unit) : Prop :=
  ∀ g, On P.sitesᶜ (perm g A) → ∃ B X : L.Sub Unit, Bdl B ∧ (∀ S, On S (perm g A) → On S B) ∧ dist B (perm g A) ≤ ε ∧ ht B ≤ ht A ∧
    Neutral X ∧ 1 - rk X ≤ P.u * P.D * (1 - rk A + ε) ∧ P.M ^ m * P.price * exc X (P.R ⊔ P.I 0 ⊔ B) ≤ P.u

end GaussianFoundations.RiemannRochFamily
end
end

-- Statement/CriticalLine.lean
section
noncomputable section
namespace GaussianFoundations.Statement
open NumberField Complex ComplexConjugate
variable {K : Type} [Field K] [NumberField K]

def Hecke.ComesFrom (ψ φ : Hecke K) : Prop := ψ.𝔪 ≤ φ.𝔪 ∧ ∀ 𝔞, IsCoprime 𝔞 ψ.𝔪 → φ.χ 𝔞 = ψ.χ 𝔞

def Hecke.IsPrimitive (ψ : Hecke K) : Prop := ∀ φ, ψ.ComesFrom φ → φ.𝔪 = ψ.𝔪

open Classical in
def Hecke.completed (ψ : Hecke K) (s : ℂ) : ℂ := (((discr K).natAbs * ψ.𝔪.absNorm : ℕ) : ℂ) ^ (s / 2) *
  (∏ v : InfinitePlace K, if v.IsReal then Gammaℝ (s + ((ψ.n v).natAbs % 2 : ℕ) - ψ.t v * I) else Gammaℂ (s + ((ψ.n v).natAbs - ψ.t v * I) / 2)) *
    ∑' 𝔞 : Ideal (𝓞 K), ψ.χ 𝔞 / (𝔞.absNorm : ℂ) ^ s

structure CriticalLine (K : Type) [Field K] [NumberField K] : Prop where
  primitive (ψ : Hecke K) : ∃ φ, ψ.ComesFrom φ ∧ φ.IsPrimitive
  completed (ψ : Hecke K) : ψ.IsPrimitive → ∃ (ξ : ℂ → ℂ) (ε : ℂ), Differentiable ℂ ξ ∧
    ((∀ s, 1 < s.re → ξ s = ψ.completed s) ∨ ∃ a, ψ.IsPower a ∧ ∀ s, 1 < s.re → ξ s = (s - a) * (s - a - 1) * ψ.completed s) ∧
    (∀ s, ξ s = ε * conj (ξ (1 - conj s))) ∧ ∀ s, ξ s = 0 → s.re = 1 / 2
  strip (ψ : Hecke K) : ∃ L, ψ.IsHeckeLFunction L ∧ ∀ s : ℂ, 0 < s.re → ¬ψ.IsPower (s - 1) → L s = 0 → s.re = 1 / 2

end GaussianFoundations.Statement
end
end

