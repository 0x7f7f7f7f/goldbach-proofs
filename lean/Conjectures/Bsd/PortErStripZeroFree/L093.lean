import Conjectures.Bsd.PortErStripZeroFree.L071
import Conjectures.Bsd.PortErStripZeroFree.L082
import Conjectures.Bsd.PortErStripZeroFree.L087
import Conjectures.Bsd.PortErStripZeroFree.L088
import Conjectures.Bsd.PortErStripZeroFree.L089
import Conjectures.Bsd.PortErStripZeroFree.L090

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- Integers/PrimitiveElement.lean
section
noncomputable section
namespace GaussianFoundations.Integers
open Lin.Sub Filter Topology Galois Set
variable {L : Lin} [World L] {ι : Type} [Finite ι] {Z : Flow} {F : SubField L}

namespace Acts
variable (ρ : Acts Z F)

theorem exists_unit {X : L.Sub ι} (m : F X) : ∃ Y : L.Sub Unit, F Y ∧ ∀ u, ρ u Y = Y ↔ ρ u X = X := by
  cases isEmpty_or_nonempty ι
  · exact ⟨⊥, by simp, fun u => iff_of_true (by simp) (Lin.Sub.ext fun x => by simp [Subsingleton.elim x 0])⟩
  obtain ⟨S, c, o⟩ := exists_on X
  obtain ⟨Φ, p, n, k⟩ := (ample (le_refl (constants L))).exists_packing ι c
  have f := ρ.constants_le n
  refine ⟨pack Φ X, F.pack f m, fun u => ?_⟩
  have := p.nonempty
  rw [show ρ u (pack Φ X) = pack Φ (ρ u X) by simp (disch := (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) [pack, ρ.const u n], ← dist_eq_zero,
    p.dist_pack (On.indep_compl (ρ.on u m o) k) (On.indep_compl o k)]
  simp [Nat.card_pos.ne']

private theorem exists_small_rank_height_le {X : L.Sub Unit} (m : F X) (h : FiniteHeight (ρ · X)) {η : ℝ} (p : 0 < η) :
    ∃ Y : L.Sub Unit, F Y ∧ rk Y ≤ η ∧ ∀ u, Bdl (ρ u Y) ∧ ht (ρ u Y) ≤ η * Z.exp u ∧ (ρ u Y = Y → ρ u X = X) := by
  obtain ⟨C, h⟩ := h
  obtain ⟨S, c, o⟩ := exists_on X
  obtain ⟨t, ⟨t1, tη, tC⟩, t0⟩ := ((((eventually_le_nhds one_pos).and ((eventually_le_nhds p).and
    (((continuous_const_mul C).tendsto' 0 0 (by simp)).eventually_le_const p))).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi 0))).exists
  obtain ⟨Q, n, k, rfl⟩ := (ample (le_refl (constants L))).exists_rk c (le_of_lt t0) t1
  have f := ρ.constants_le n
  refine ⟨X ⊓ Q.pow _, by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))), (rk_mono inf_le_right).trans (by simpa), fun u => ?_⟩
  have i := On.indep_compl (ρ.on u m o) k
  rw [PHom.map_inf _ m (F.pow f), ρ.const u (Neutral.pow n), ht_inf_pow (h u).1 n.1 i, n.2]
  exact ⟨Bdl.inf (h u).1 (Bdl.pow n.1), by nlinarith [(h u).2, Z.exp_pos u, rk_nonneg Q],
    (inf_pow_inj i (On.indep_compl o k) (rk_eq_zero.not.1 (ne_of_gt t0))).1⟩

theorem exists_sum {X : ℕ → L.Sub Unit} (m : ∀ n, F (X n)) (h : ∀ n, FiniteHeight (ρ · (X n))) :
    ∃ A : L.Sub Unit, F A ∧ FiniteHeight (ρ · A) ∧ ∀ u, ρ u A = A → ∀ n, ρ u (X n) = X n := by
  choose Y y r b t e using fun n => ρ.exists_small_rank_height_le (m n) (h n) (η := 1 / 2 / 2 / 2 ^ n) (by positivity)
  obtain ⟨S, c, o⟩ := exists_on_family Y
  obtain ⟨g, copies, -⟩ := exists_copies ℕ countable_empty c countable_empty (by simp)
  have sum (s : Finset ℕ) := sum_le_hasSum s (fun _ _ => by positivity) (hasSum_geometric_two' (1 / 2))
  let B (s : Finset ℕ) := s.sup fun n => perm (g n) (Y n)
  have f s : F (B s) := F.finsetSup (by simp [y])
  have mono : Monotone B := fun _ _ => Finset.sup_mono
  obtain ⟨A, lim⟩ : ∃ A, Tendsto (fun n => B (.range n)) atTop (𝓝 A) := cauchySeq_tendsto_of_complete <|
    cauchySeq_of_le_geometric_two fun n => le_trans (by
      rw [dist_of_le (mono (by simp)), sub_le_iff_le_add]; simpa [B, Finset.range_add_one] using rk_sup_le (perm (g n) (Y n)) _) (r n)
  have a := F.closed.of_tendsto lim (.of_forall fun _ => f _)
  refine ⟨A, a, ⟨1 / 2, fun u => (Degrees.closed _).mem_of_tendsto (((ρ u).tendsto_iff (.of_forall fun _ => f _) a).2 lim) (.of_forall fun n => ?_)⟩,
    fun u fix n => e n u ?_⟩
  · rw [mem_ofPred_eq, PHom.map_finsetSup _ (by simp [y])]
    simp only [PartialFieldEmb.map_perm _ _ (y _)]
    have b' n := Invariant.bdl_perm (g n) (b n u)
    refine ⟨Bdl.finsetSup fun n _ => b' n, (ht_finsetSup_le fun n _ => b' n).trans ?_⟩
    have := Z.exp_pos u
    grw [← sum (.range n), Finset.sum_mul]
    exact Finset.sum_le_sum fun n _ => (Invariant.ht_perm _ (b n u)).trans_le (t n u)
  have le : perm (g n) (ρ u (Y n)) ≤ A := by
    rw [← PartialFieldEmb.map_perm _ _ (y n), ← fix]
    exact (ρ u).mono (by simp [y]) a (ge_of_tendsto lim ((eventually_gt_atTop n).mono fun k l => by simpa [B] using mono (a := {n}) (b := .range k) (by simpa)))
  have : exc (ρ u (Y n)) (Y n) / 2 ≤ exc (perm (g n) (ρ u (Y n))) A := by
    refine ge_of_tendsto' (((continuous_excess₃ continuous_const continuous_id).tendsto _).comp lim) fun k => ?_
    set R := B ((Finset.range k).erase n)
    have i {X : L.Sub Unit} (x : On S X) : Indep (perm (g n) X) R := On.indep_compl (On.image x _)
      ((On _).finsetSup fun j m => On.compl (On.image (o j) _) (copies.pairwise (Finset.ne_of_mem_erase m).symm))
    have small : rk R ≤ 1 / 2 := (Finset.apply_sup_le_sum (f := rk) rk_bot (rk_sup_le _ _) _).trans ((Finset.sum_le_sum fun n _ => by simpa using r n).trans (sum _))
    have := excess_sup_pow₂ (i (ρ.on u (y n) (o n))) (i (o n))
    rw [Emb.excess_hom_eq, pow_unit] at this
    have l := excess_mono₃ (le_refl (perm (g n) (ρ u (Y n)))) ((mono (Finset.insert_erase_subset n (.range k))).trans_eq Finset.sup_insert)
    have s := excess_sup_le₂ (perm (g n) (ρ u (Y n))) R (perm (g n) (Y n) ⊔ R)
    rw [excess_eq_zero₂.2 (le_sup_right (b := R))] at s
    exact le_trans (by nlinarith [exc_nonneg (ρ u (Y n)) (Y n)]) l
  exact eq_of_le_of_rk_le (excess_eq_zero₂.1 (le_antisymm (by linarith [excess_eq_zero₂.2 le]) (exc_nonneg ..))) (by simp [y])

end Acts

theorem Cover.exists_primitive [LowTwists] [HasCopies L] {Θ : Theta L} (N : Cover Θ Z) :
    ∃ A : L.Sub Unit, N.field A ∧ FiniteHeight (N.act · A) ∧ Function.Injective (N.act · A) := by
  have h (u : Z) (ne : u ≠ 1) : ∃ A : L.Sub Unit, (N.field A ∧ FiniteHeight (N.act · A)) ∧ N.act u A ≠ A := by
    by_contra! h
    have all (ι : Type) [Finite ι] (X : L.Sub ι) (m : N.field X) : N.act u X = X := by
      obtain ⟨Y, y, e⟩ := N.act.exists_unit m
      refine (e u).1 ((agree (N.act u) ((SitedFieldEmbedding.id L).toPartialFieldEmb ⊤)).closed.of_dist fun ε p => ?_).2
      obtain ⟨A, a, l, f⟩ := LowTwists.heights N y p
      exact ⟨A, ⟨⟨a, trivial⟩, h A ⟨a, f⟩⟩, l⟩
    exact ne (N.faithful u (N.injective_theta (by simpa [N.act_theta] using all _ _ (N.le (Θ.mem 0)))) all)
  let I := {A : L.Sub Unit // N.field A ∧ FiniteHeight (N.act · A)}
  have : Nonempty I := ⟨⊤, by simp, 0, by simp [Degrees.ht_top]⟩
  obtain ⟨X, cover⟩ := (HereditarilyLindelofSpace.isLindelof {u : Z | u ≠ 1}).indexed_countable_subcover (fun A : I => {u | N.act u A.1 ≠ A.1})
    (fun A => isOpen_ne_fun (N.act.continuous A.2.1) continuous_const) fun u ne => by simpa [I] using h u ne
  obtain ⟨A, a, f, k⟩ := N.act.exists_sum (fun n => (X n).2.1) fun n => (X n).2.2
  refine ⟨A, a, f, fun u u' e => mul_inv_eq_one.1 (by_contra fun ne => ?_)⟩
  obtain ⟨n, m⟩ := mem_iUnion.1 (cover ne)
  exact m (k _ (by simpa [a] using congrArg (N.act u'⁻¹ ·) e) n)

end GaussianFoundations.Integers
end
end

-- Integers/Algebraic.lean
section
noncomputable section
namespace GaussianFoundations.Integers
open Lin.Sub Filter Topology Galois Set
variable {L : Lin} [World L] {Θ : Theta L} {Z : Flow} {ι : Type} [Finite ι] {K F M Ω : SubField L} {X : L.Sub ι}

theorem le_closure_of_galois (cl : IsClosure K Ω) (h : IsGaloisExt K F) : F ≤ Ω := fun _ _ X m => by
  simpa using cl.2 L (.id L) _ (h.image (.id L)) ⟨X, m, rfl⟩

theorem Cover.isGaloisExt (N : Cover Θ Z) : IsGaloisExt Θ.field N.field := ⟨_, _, _, inferInstance, inferInstance, inferInstance, ⟨N.galExt⟩⟩

namespace Acts
variable (ρ : Acts Z F)

def action : Action Z.ker F.lin where
  toFun g := (F.toLin.comp (ρ g) fun _ _ _ => ρ.mem g).toSitedFieldEmbedding
  one_apply := by simp
  mul_apply := by simp
  continuous X := F.toLin.continuous (fun _ => ρ.mem _ (F.incl_mem X)) ((ρ.continuous (F.incl_mem X)).comp continuous_subtype_val)

theorem incl_action (g) (X : F.lin.Sub ι) : F.incl (ρ.action g X) = ρ g (F.incl X) := F.incl_toLin (ρ.mem _ (F.incl_mem X))

theorem fixed_action : ρ.action.fixed = ρ.fixed.preimage F.incl := by
  apply SubField.ext; intro _ _ _; simp only [Action.fixed_apply, ← F.incl.eq_iff, incl_action]; simp [fixed_apply]

theorem isGaloisExt : IsGaloisExt ρ.fixed F := isGaloisExt_iff.2 ⟨ρ.fixed_le, ρ.fixed_action ▸ ρ.action.isGalois⟩

theorem neutral_of_fixed (h : ρ.fixed ≤ constants L) (m : F X) (cheap : SubspaceFamilyCondition (ρ · X)) : Neutral X := cheap.neutral fun ε e t => by
  obtain ⟨g, k⟩ := ρ.action.conjugate F.incl.toPoint (ρ (Z.real t)).toSitedFieldEmbedding.toPoint fun _ _ _ m => ρ.const _ (h (ρ.fixed_action.le m))
  have := k (F.toLin (ρ g.1⁻¹ X))
  simp [incl_action, m] at this
  exact ⟨g.1⁻¹ * Z.real t, by simp [Z.mem_ker.1 g.2], by simp [this, e.le]⟩

end Acts

variable [Theory] [HasCopies L]

theorem Cover.flow_eq [Finite Z.ker] (N : Cover Θ Z) (F : Above Θ .line) (le : F.field ≤ N.field) (m : F.field X) (t) :
    F.act t X = N.act (Z.ofLine t) X := by
  let σ (t : Flow.line) := (N.act (Z.ofLine t)⁻¹).comp (F.act t) fun _ _ _ m => le (F.act.mem t m)
  let H : Subgroup Z.ker := N.galExt.action.fixing (F.field.preimage N.field.incl)
  have mem {g} : g ∈ H ↔ ∀ (ι : Type) [Finite ι] (X : L.Sub ι), F.field X → N.galExt g X = X :=
    ⟨fun h _ _ X m => by obtain ⟨X, rfl⟩ := N.field.exists_incl (le m); rw [← N.galExt.incl_action, h m],
      fun h _ _ X m => N.field.incl.eq_iff.1 ((N.galExt.incl_action ..).trans (h _ _ m))⟩
  have e : fixedBy N.galExt H = F.field := SubField.ext fun _ _ X => (fixedBy_apply ..).trans
    ⟨fun h => N.facts.intermediate F.le le h.1 fun g k => h.2 g (mem.2 k), fun m => ⟨le m, fun _ h => mem.1 h _ _ m⟩⟩
  have : CompactSpace H := isCompact_iff_compactSpace.1 (N.galExt.action.isClosed_fixing _).isCompact
  have conj t : σ t X ∈ range (N.galExt · X) := by
    obtain ⟨Ω, _, _, j, τ, ext⟩ := (Integers.facts (e ▸ subExt N.galExt H) F.act.constants_le).extend (σ t)
    obtain ⟨g, k⟩ := N.galExt.conjugate (j.toPartialFieldEmb _) τ fun _ _ Y y => by
      rw [ext (F.le y)]; simp [σ, F.apply_eq N.toAbove (Z.pos_real _).symm y, N.le y]
    exact ⟨g, j.eq_iff.1 ((k (le m)).symm.trans (ext m))⟩
  have c : Continuous (σ · X) := continuous_iff_continuousAt.2 fun s =>
    (((N.act.continuous (le (F.act.mem s m))).comp (map_continuous Z.ofLine).inv).tendsto s).congr_dist (by
      simpa [σ, le (F.act.mem _ m)] using (tendsto_const_nhds (x := F.act s X)).dist ((F.act.continuous m).tendsto s))
  have : σ t X = σ 1 X := (isPreconnected_univ (α := ℝ)).constant_of_mapsTo (finite_range _).isDiscrete c.continuousOn (fun t _ => conj t) trivial trivial
  simpa [σ, le (F.act.mem t m), m, le m] using congrArg (N.act (Z.ofLine t) ·) this

variable [PrimeNumbers] (cl : IsClosure Θ.field Ω)
include cl

theorem isClosure_of_le (l : Θ.field ≤ F) (l' : F ≤ Ω) : IsClosure F Ω :=
  ((Theory.out L).isClosure_iff (rich Θ.constants_le) ⟨l, L, _, inferInstance, .id L, _, cl.1.image _, (SubField.gc _).monotone_l l'⟩).2 cl

theorem FiniteOver.exists_cover (h : FiniteOver Θ.field F) : ∃ (Z : Flow) (N : Cover Θ Z), Finite Z.ker ∧ F ≤ N.field := by
  obtain ⟨Ω', _, _, j, N, G, _, _, _, _, ⟨E⟩, le⟩ := h
  have sub := cl.2 _ j N ⟨G, _, _, inferInstance, inferInstance, inferInstance, ⟨E⟩⟩
  obtain ⟨i, e⟩ := j.exists_lift N.incl fun _ _ X => (sub (N.incl_mem X)).imp fun _ => .imp_left fun _ => trivial
  let σ := i.compPartialFieldEmb N.toLin
  have inv {ι : Type} [Finite ι] {X : L.Sub ι} (m : N (j X)) : σ (j X) = X := j.eq_iff.1 ((e _).trans (N.incl_toLin m))
  obtain ⟨E', -⟩ := E.exists_map σ (F' := Θ.field) (SubField.ext fun _ _ X => ⟨by
    rintro ⟨_, ⟨X, m, rfl⟩, rfl⟩; exact (congrArg (Θ.field ·) (inv (E.le ⟨X, m, rfl⟩))).mpr m, fun m => ⟨_, ⟨X, m, rfl⟩, inv (E.le ⟨X, m, rfl⟩)⟩⟩) rfl
  obtain ⟨M, e, -⟩ := Integers.exists_cover Θ.cover.toAbove E'
  exact ⟨_, M, .of_injective (fun g => Flow.snd G g.1) fun a b h => Subtype.ext (Flow.prod_ext (Eq.trans a.2 (Eq.symm b.2)) h),
    e ▸ fun _ _ X m => ⟨_, le ⟨X, m, rfl⟩, inv (le ⟨X, m, rfl⟩)⟩⟩

variable [Rigidity]

theorem exists_translation (τ : PartialFieldEmb Θ.field L) (const : ∀ (ι : Type) [Finite ι] (X : L.Sub ι), Neutral X → τ X = X) (m : ∀ t, Ω (τ (Θ.A t))) :
    ∃ s, ∀ t, τ (Θ.A t) = Θ.A (t + s) := by
  obtain ⟨G, _, _, _, _, _, ⟨E⟩⟩ := cl.1
  obtain ⟨Z, N, -, h⟩ := exists_cover_mem Θ.cover.toAbove E fun q : ℚ => m q
  exact Rigidity.out N τ const fun t => Rat.denseRange_cast.induction_on t ((N.field.closed _).preimage (τ.continuous Θ.mem Θ.uniformContinuous.continuous)) h

theorem compact_fixes {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G] (σ : G → PartialFieldEmb F L) (le : Θ.field ≤ F)
    (const : ∀ g (ι : Type) [Finite ι] (X : L.Sub ι), Neutral X → σ g X = X) (m : ∀ g t, Ω (σ g (Θ.A t)))
    (mul : ∀ g h, σ (g * h) (Θ.A 0) = σ h (σ g (Θ.A 0))) (c : Continuous (σ · (Θ.A 0))) (g t) : σ g (Θ.A t) = Θ.A t := by
  choose s e using fun g => exists_translation cl ((σ g).restrict le) (const g) (m g)
  simp only [PartialFieldEmb.restrict_apply] at e
  simp only [e, zero_add] at c mul
  have inj := Θ.cover.injective_theta
  let f : G →* Flow.line := .mk' (fun g => Flow.line.real (s g)) fun g h => inj (mul g h)
  suffices s g = 0 by simp [e, this]
  by_contra ne
  have low (t : ℝ) : ∃ h, s h ≤ t := by
    obtain ⟨n, l⟩ := exists_nat_ge (-t / |s g|)
    rw [div_le_iff₀ (abs_pos.2 ne)] at l
    have pow (k : ℤ) : s (g ^ k) = k * s g := (congrArg Flow.line.pos (map_zpow f g k)).trans (Flow.line.pos_zpow ..)
    obtain h | h := abs_choice (s g) <;> rw [h] at l
    exacts [⟨g ^ (-n : ℤ), by rw [pow]; push_cast; linarith⟩, ⟨g ^ (n : ℤ), by rw [pow]; push_cast; linarith⟩]
  choose h low using low
  obtain ⟨k, -, cluster⟩ := isCompact_univ.exists_mapClusterPt (f := atBot) (u := h) (by simp)
  have n : Neutral (Θ.A (s k)) := (FiniteHeight.auxCondition_of_finiteHeight (A := Θ.code.A) Θ.ht_le).neutral fun ε p t => by
    obtain ⟨u, near, l⟩ := ((cluster.frequently (Metric.tendsto_nhds.1 (c.tendsto k) ε p)).and_eventually (eventually_le_atBot t)).exists
    exact ⟨f (h u), (low u).trans l, near.le⟩
  exact ne (by simpa using inj ((e g _).symm.trans (const g _ _ n)))

theorem Cover.theta_le [RationalDivisors] [FinitenessCriterion] [Finite Z.ker] (N : Cover Θ Z) (lt : constants L < F) (le : F ≤ N.field)
    (flow : ∀ (ι : Type) [Finite ι] (t) (X : L.Sub ι), F X → F (N.act (Z.real t) X)) : Θ.field ≤ F := by
  obtain ⟨a, b⟩ := RationalDivisors.out N lt le flow
  obtain ⟨⟨G, _, _, _, _, _, ⟨E⟩⟩, -⟩ := ((Theory.out L).isClosure_iff (rich lt.le)
    ((FinitenessCriterion.out le (hasPackings lt.le) (rich N.act.constants_le).swaps a b).isAlgebraicExt le)).1
    (isClosure_of_le cl N.le (le_closure_of_galois cl N.isGaloisExt))
  have m t := cl.1.le (Θ.mem t)
  exact fieldOf_le.2 ⟨lt.le, fun t => E.fixed_iff.2 ⟨m t, fun g => compact_fixes cl E.toFun cl.1.le (fun g _ _ _ n => (E.fixed_iff.1 (lt.le n)).2 g)
    (fun g t => E.mem g (m t)) (fun g h => E.mul_apply g h (m 0)) (E.continuous (m 0)) g t⟩⟩

end GaussianFoundations.Integers
end
end

-- Integers/FaithfulCodes.lean
section
noncomputable section
namespace GaussianFoundations.Integers
open Lin.Sub Filter Topology Galois Places Set
variable {L : Lin} [World L] {Θ : Theta L} {Z : Flow} {ι κ : Type} [Finite ι] [Finite κ] {F Ω : SubField L}

theorem prod_mem_iff {X : L.Sub ι} {Y : L.Sub κ} : F (X.prod Y) ↔ F X ∧ F Y :=
  ⟨fun h => ⟨by convert F.comap (f := .inl) h; apply GaussianFoundations.Lin.Sub.ext; intro; simp, by convert F.comap (f := .inr) h; apply GaussianFoundations.Lin.Sub.ext; intro; simp⟩, fun h => F.prod h.1 h.2⟩

theorem prod_eq_prod {X X' : L.Sub ι} {Y Y' : L.Sub κ} : X.prod Y = X'.prod Y' ↔ X = X' ∧ Y = Y' := by
  rw [← dist_eq_zero, dist_prod, add_eq_zero_iff_of_nonneg dist_nonneg dist_nonneg, dist_eq_zero, dist_eq_zero]

theorem fieldOf_prod {I : Type} (A : I → L.Sub ι) (B : I → L.Sub κ) : (fieldOf fun z => (A z).prod (B z)) = fieldOf A ⊔ fieldOf B :=
  eq_of_forall_ge_iff fun F => by simp only [sup_le_iff, fieldOf_le, prod_mem_iff, forall_and]; tauto

variable [Sheaves L] [Places L] [HasCopies L] [Theory] [ThetaPeriods] [HasFrobenius]

theorem Classes.IsCode.tendsto_full {θ : Classes Θ.primes Z} {A : Z → L.Sub ι} (h : θ.IsCode A) (full : θ.Full) :
    Tendsto (fun x : PrimePlace L => dist (val x.2 (A 1)) (val x.2 (A (θ.cls x)⁻¹))) (most Θ.primes) (𝓝 0) := by
  simpa using (h.tendsto_val 1).mono_left (le_inf le_rfl (le_principal_iff.2 (most_iff.1 full)))

theorem Cover.mem_of_split [Finite Z.ker] (N : Cover Θ Z) {B : L.Sub ι} (m : N.field B)
    (h : Tendsto (fun x : PrimePlace L => dist (val x.2 B) (val x.2 (N.act (Z.real (-Real.log x.1)) B))) (most Θ.primes) (𝓝 0)) : Θ.field B := by
  let H : Subgroup Z.ker := .ofDiv {g | N.act g B = B} ⟨1, N.act.one_apply m⟩ fun a (ha : _ = _) b (hb : _ = _) =>
    show N.act (a * b.1⁻¹) B = B by rw [N.act.mul_apply _ _ m, ha.trans hb.symm]; simp [m]
  have lie : Z.Lie := lie_iff.2 ⟨{1}, by simp, fun S s => S.eq_bot_iff_forall.2 s⟩
  have split (g : Z.ker) : ∀ᶠ x in most Θ.primes, ∀ u ∈ N.act.periods x.2, Z.pos u = Real.log x.1 → Z.phase u = g → g ∈ H := by
    by_cases k : g ∈ H; · simp [k]
    have d := half_pos (dist_pos.2 (Ne.symm k : B ≠ N.act g B))
    filter_upwards [most_le_likely (N.dist_period m d), h.eventually_lt_const d] with x h l u per pos e
    have := h u per _ (Z.pos_phase u)
    rw [← Z.phase_apply, e, pos] at this; linarith
  suffices H = ⊤ from N.fixed m fun g p => this.ge (x := ⟨g, p⟩) trivial
  refine eq_top_of_isConj fun g => ?_
  obtain ⟨δ, d, disc⟩ := Metric.mem_uniformity_dist.1 (DiscreteUniformity.relId_mem_uniformity (X := Z.ker))
  obtain ⟨r, r0, near⟩ := Metric.uniformContinuous_iff.1 (uniformContinuous_of_continuousAt_one Z.phase Z.continuous_phase.continuousAt) δ d
  obtain ⟨t, u, w, q, c, l⟩ := (N.dense_periods lie (Q := fun u => ⟨_, Z.pos_phase u⟩ ∈ H)
    ((eventually_all.2 split).mono fun x h u per pos => h _ u per pos rfl) g r0).exists
  let ph : Z →* Z.ker := Z.phase.codRestrict _ Z.pos_phase
  have e : ph u = ph w := disc (show dist (Z.phase u) (Z.phase w) < δ by simpa [Flow.phase_apply _ (Z.real _), ← Z.real_add] using near l)
  exact ⟨ph u, q, e ▸ (show ph g = g from Subtype.ext (show Z.phase g = g by simp [Flow.phase_apply, Z.mem_ker.1 g.2])) ▸ (ph.map_isConj c).symm⟩

variable [PrimeNumbers] [CodeSymmetries] [LowTwists] [Rigidity] [Interpolation] [RationalDivisors] [FinitenessCriterion]

namespace Classes.IsCode
variable {θ : Classes Θ.primes Z} {A : Z → L.Sub ι} (h : θ.IsCode A) (ne : ∃ z, ¬Neutral (A z))
include h ne

theorem exists_above (cl : IsClosure Θ.field Ω) : ∃ (Z' : Flow) (i : Z' →ₜ* Z) (M : Above Θ Z'), M.field = fieldOf A ∧ fieldOf A ≤ Ω ∧
    (∀ u, Z.pos (i u) = Z'.pos u) ∧ (∀ u z, M.act u (A z) = A (z * i u)) ∧ (θ.Full → M.act.fixed = Θ.field) := by
  obtain ⟨Z', i, ρ, θ', -, pos, -, act, givenSet, -, -, code⟩ := CodeSymmetries.out θ (h.sum θ.isCode_theta)
  obtain ⟨lA, lΘ⟩ := sup_le_iff.1 (fieldOf_prod A fun z => Θ.A (Z.pos z)).ge
  generalize hM : (fieldOf fun z => (A z).prod (Θ.A (Z.pos z))) = M at ρ act code lA lΘ
  have a z := lA (fieldOf_self A z)
  have t s : M (Θ.A s) := by simpa using lΘ (fieldOf_self _ (Z.real s))
  simp only [PHom.map_prod _ (a _) (t _), prod_eq_prod, forall_and] at act
  let U : Above Θ Z' := ⟨M, ρ, fieldOf_le.2 ⟨ρ.constants_le, t⟩, fun u s => by simpa [pos] using act.2 u (Z.real s)⟩
  let F : Above Θ .line := ⟨ρ.fixed, ρ.flow, U.le_fixed, fun u s => (U.act_theta _ s).trans (by simp)⟩
  have flow (κ : Type) [Finite κ] (B : L.Sub κ) (m : F.field B) : θ'.toLine.IsCode (F.act · B) :=
    (code _ B (ρ.fixed_le m)).of_pos (θ := θ') (θ' := θ'.toLine) rfl rfl fun z z' e => (ρ.apply_of_fixed z m).trans (e ▸ rfl)
  obtain ⟨condA, condB⟩ := Interpolation.out F θ'.toLine flow
  obtain ⟨Z₁, N, _, le⟩ := (FinitenessCriterion.out F.le (hasPackings Θ.constants_le) (rich F.act.constants_le).swaps condA condB).exists_cover cl
  have lt : constants L < fieldOf A ⊓ ρ.fixed ∧ ∀ ⦃κ : Type⦄ [Finite κ] (u) ⦃X : L.Sub κ⦄, fieldOf A X → fieldOf A (ρ u X) := by
    have stable ⦃κ : Type⦄ [Finite κ] u ⦃X : L.Sub κ⦄ (m : fieldOf A X) : fieldOf A (ρ u X) :=
      (fieldOf_le (F := into (ρ u) (fieldOf A)) |>.2 ⟨fun _ _ X n => by simp [ρ.const u n, ρ.constants_le n, constants_le_fieldOf A n], by simp [a, act.1]⟩ m).2
    refine ⟨(le_inf (constants_le_fieldOf A) F.act.constants_le).lt_of_not_ge fun k => ne.elim fun z n => n ?_, stable⟩
    refine (ρ.restrict (constants_le_fieldOf A) lA stable).neutral_of_fixed (fun _ _ X m => ?_) (fieldOf_self A z) (code _ _ (a z)).cheap
    rw [Acts.fixed_apply] at m
    exact k ⟨m.1, ρ.fixed_apply.2 ⟨lA m.1, m.2⟩⟩
  have k : Θ.field ≤ fieldOf A := inf_le_left.trans' <| N.theta_le cl lt.1 (inf_le_right.trans le) fun κ _ s X m =>
    (N.flow_eq F le m.2 (Flow.line.real s)) ▸ ⟨lt.2 _ m.1, F.act.mem _ m.2⟩
  refine ⟨Z', i, U, le_antisymm (hM.ge.trans (fieldOf_le.2 ⟨constants_le_fieldOf A, fun z => prod_mem_iff.2 ⟨by simp, k (Θ.mem _)⟩⟩)) lA,
    lA.trans (le_closure_of_galois (isClosure_of_le cl F.le (le.trans (le_closure_of_galois cl N.isGaloisExt))) ρ.isGaloisExt), pos, act.1,
    fun full => le_antisymm ?_ F.le⟩
  refine fun κ _ B m => N.mem_of_split (le m) ?_
  have := (flow _ B m).tendsto_full (show HoldsForMostPlaces _ (· ∈ θ'.givenSet) from givenSet ▸ full)
  simpa [N.flow_eq F le m, le m, pos_cls] using this

theorem isGaloisExt (full : θ.Full) : IsGaloisExt Θ.field (fieldOf A) := by
  obtain ⟨Ω, cl⟩ := LowTwists.closure Θ Θ.cover.toAbove
  obtain ⟨_, _, M, e, -, -, -, k⟩ := h.exists_above ne cl
  exact e ▸ k full ▸ M.act.isGaloisExt

theorem exists_cover (full : θ.Full) (faithful : Faithful A) : ∃ (Z' : Flow) (i : Z' →ₜ* Z) (N : Cover Θ Z'), Function.Injective i ∧
    (∀ u, Z.pos (i u) = Z'.pos u) ∧ range i = symmetries A ∧ N.field = fieldOf A ∧ (∀ u z, N.act u (A z) = A (z * i u)) ∧
      ∀ ε > 0, ∀ᶠ x in most Θ.primes, ∀ u ∈ N.act.periods x.2, Z'.pos u = Real.log x.1 → dist (i u) (θ.cls x) ≤ ε := by
  obtain ⟨Ω, cl⟩ := LowTwists.closure Θ Θ.cover.toAbove
  obtain ⟨Z₁, j, M, e, le, pos₁, act₁, fixed⟩ := h.exists_above ne cl
  obtain ⟨Z', i, ρ, θ', inj, pos, sym, act, givenSet, -, near, code⟩ := CodeSymmetries.out θ h
  have k := M.le.trans e.le
  have t s := k (Θ.mem s)
  have lift u : ∃ u', Z'.pos u' = Z₁.pos u ∧ ∀ {κ : Type} [Finite κ] {X : L.Sub κ}, fieldOf A X → ρ u' X = M.act u X := by
    obtain ⟨u', h⟩ := sym.ge ⟨(M.act u).restrict e.ge, fun _ _ _ => M.act.const u, act₁ u⟩
    exact ⟨u', by rw [← pos, h, pos₁], fieldOf_ext _ _ le_rfl e.ge (fun n => by simp [n]) (by simp [act, act₁, h])⟩
  have fix := compact_fixes cl (fun g : Z'.ker => ρ g) k (fun _ _ _ _ => ρ.const _) (fun _ s => le (ρ.mem _ (t s))) (fun _ _ => ρ.mul_apply _ _ (t 0))
    ((ρ.continuous (t 0)).comp continuous_subtype_val)
  let N : Cover Θ Z' := ⟨⟨_, ρ, k, fun u s => by
      obtain ⟨u', p, e⟩ := lift (Z₁.real (Z'.pos u))
      conv_lhs => rw [← inv_mul_cancel_right u u', ρ.mul_apply _ _ (t s), fix ⟨u * u'⁻¹, by simp [p]⟩, e (t s), M.act_theta, Z₁.pos_real]⟩,
    fun g p h => (injective_iff_map_eq_one i).1 inj _ (faithful _ (by rwa [pos]) fun z => (act g z).symm.trans (h _ _ (fieldOf_self A z))),
    fun m h => (fixed full).le (M.act.fixed_apply.2 ⟨e.ge m, fun g p => let ⟨u, q, e⟩ := lift g; (e m).symm.trans (h u (q.trans p))⟩)⟩
  refine ⟨Z', i, N, inj, pos, sym, rfl, act, fun ε p => ?_⟩
  obtain ⟨B, b, -, prim⟩ := N.exists_primitive
  have lim := (code _ B b).tendsto_full (show HoldsForMostPlaces _ (· ∈ θ'.givenSet) from givenSet ▸ full)
  rw [ρ.one_apply b] at lim
  filter_upwards [most_iff.1 full, most_iff.1 (near _ (half_pos p)),
    N.asymptotic b prim most_le_likely lim (Metric.tendsto_nhds.1 ((map_continuous i).tendsto 1) _ (half_pos p))] with x m near h u per e
  have : dist (i ((θ'.cls x)⁻¹ * u)) (i 1) < ε / 2 := h u per (e.trans (θ'.pos_cls x).symm)
  rw [← dist_mul_left (i (θ'.cls x)), ← map_mul, ← map_mul, mul_inv_cancel_left, mul_one] at this
  linarith [near m, dist_triangle (i u) (i (θ'.cls x)) (θ.cls x)]

theorem le_of_faithful (full : θ.Full) (faithful : Faithful A) {B : Z → L.Sub κ} (b : θ.IsCode B) : fieldOf B ≤ fieldOf A := by
  obtain ⟨Ω, cl⟩ := LowTwists.closure Θ Θ.cover.toAbove
  obtain ⟨_, _, M, k, -⟩ := h.exists_above ne cl
  obtain ⟨Z', i, N, inj, pos, -, e, act, -⟩ := (h.sum b).exists_cover (ne.imp fun z => mt fun n => ((prod_mem_iff (F := constants L)).1 n).1) full
    fun g p e => faithful g p fun z => (prod_eq_prod.1 (e z)).1
  obtain ⟨lA, lB⟩ := sup_le_iff.1 (e.trans (fieldOf_prod A B)).ge
  simp only [PHom.map_prod _ (lA (fieldOf_self A _)) (lB (fieldOf_self B _)), prod_eq_prod] at act
  refine fun _ _ X m => N.facts.intermediate (M.le.trans k.le) lA (lB m) fun g h => ?_
  rw [N.galExt_apply, (injective_iff_map_eq_one i).1 inj g (faithful _ ((pos _).trans g.2) fun z => (act g z).1.symm.trans (h _ _ (fieldOf_self A z))),
    N.act.one_apply (lB m)]

end Classes.IsCode
end GaussianFoundations.Integers
end
end

-- Integers/AbsoluteGalois/FrobeniusSubgroup.lean
section
noncomputable section
namespace GaussianFoundations.Integers
open Filter Topology Galois Places Set
variable {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Theta L} {Z Z' : Flow}

theorem Absolute.exists_near_classes {D : PrimeDivisors L Nat.Primes} (θ : Classes D Z) (i : Z' →ₜ* Z) (pos : ∀ u, Z.pos (i u) = Z'.pos u)
    (h : ∀ ε > 0, ∀ᶠ x in most D, ∃ u, dist (i u) (θ.cls x) < ε) :
    ∃ θ' : Classes D Z', θ'.givenSet = θ.givenSet ∧ ∀ ε > 0, ∀ᶠ x in most D, dist (i (θ'.cls x)) (θ.cls x) < ε := by
  classical
  obtain ⟨k, dense⟩ := TopologicalSpace.exists_dense_seq Z'
  let f u (x : PrimePlace L) : Z' := Z'.real (Real.log x.1 - Z'.pos u) * u
  let d n x := dist (i (f (k n) x)) (θ.cls x)
  have ml : Measurable fun x : PrimePlace L => Real.log x.1 := (Measurable.of_discrete (f := fun p : Nat.Primes => Real.log p)).comp measurable_fst
  have mf n : Measurable (f (k n)) := (Z'.continuous_real.measurable.comp (ml.sub_const _)).mul_const _
  have md n : Measurable (d n) := (i.continuous.measurable.comp (mf n)).dist θ.measurable
  have ex x : ∃ n, d n x < (⨅ n, d n x) + (Real.log x.1)⁻¹ := exists_lt_of_ciInf_lt (lt_add_of_pos_right _ (inv_pos.2 (log_prime_pos _)))
  refine ⟨⟨θ.givenSet, fun x => f (k (Nat.find (ex x))) x, θ.measurableSet,
    .find mf (fun n => measurableSet_lt (md n) ((Measurable.iInf md).add ml.inv)) ex, by simp [f], θ.length, θ.heavy⟩, rfl, fun ε e => ?_⟩
  have e3 : 0 < ε / 3 := by positivity
  obtain ⟨δ, d0, small⟩ := Metric.continuous_iff.1 ((map_continuous i).comp Z'.continuous_real) 0 _ e3
  filter_upwards [h _ (lt_min d0 e3), most_le_likely ((tendsto_log_prime.comp tendsto_fst_likely).inv_tendsto_atTop.eventually_lt_const e3)]
    with x ⟨u, l⟩ (far : (Real.log x.1)⁻¹ < _)
  rw [lt_min_iff] at l
  have s := small (Real.log x.1 - Z'.pos u) (by simpa [pos, θ.pos_cls, abs_sub_comm] using (Z.abs_pos_sub_le ..).trans_lt l.1)
  obtain ⟨n, (m : d n x < ε / 3 + ε / 3)⟩ := dense.exists_mem_open (s := {u | dist (i (f u x)) (θ.cls x) < ε / 3 + ε / 3}) (isOpen_lt (by (have mathRule0 := @GaussianFoundations.Flow.continuous_real; have cr := @Flow.continuous_pos; unfold f; fun_prop)) continuous_const)
    ⟨u, by simpa [f] using (Z.dist_mul_mul_le ..).trans_lt (add_lt_add s l.2)⟩
  exact (Nat.find_spec (ex x)).trans (by linarith [ciInf_le (f := (d · x)) ⟨0, forall_mem_range.2 fun _ => dist_nonneg⟩ n])

variable [HasCopies L] [Theory] [ThetaPeriods] [HasFrobenius] [PrimeNumbers] [CodeSymmetries] [LowTwists] [Rigidity] [Interpolation] [RationalDivisors]
  [FinitenessCriterion]

theorem Cover.eq_top_of_periods (N : Cover Θ Z) {S : Subgroup Z} (closed : IsClosed (S : Set Z)) (onto : ∀ t, ∃ u ∈ S, Z.pos u = t)
    (h : ∀ ε > 0, HoldsForMostPlaces Θ.primes fun x => ∃ u ∈ N.act.periods x.2, Z.pos u = Real.log x.1 ∧ ∃ z ∈ S, dist z u ≤ ε) : S = ⊤ := by
  obtain ⟨Z', i, inj, pos, range⟩ := Symmetry.exists_subflow S closed onto
  obtain ⟨A, a, fin, prim⟩ := N.exists_primitive
  obtain ⟨θ, givenSet, code⟩ := N.exists_classes a prim
  have full : θ.Full := most_iff.2 (by simp [givenSet])
  have near ε (e : 0 < ε) : ∀ᶠ x in most Θ.primes, ∀ u ∈ N.act.periods x.2, Z.pos u = Real.log x.1 → dist u (θ.cls x) < ε := by
    filter_upwards [N.asymptotic a prim most_le_likely (θ := θ.cls) (by simpa [a] using (code a fin).tendsto_full full) (Metric.ball_mem_nhds _ e)]
      with x h u per p
    simpa [← dist_mul_left (θ.cls x) _ 1] using h u per (p.trans (θ.pos_cls x).symm)
  obtain ⟨θ', givenSet', moved⟩ := Absolute.exists_near_classes θ i pos fun ε e => by
    filter_upwards [most_iff.1 (h _ (half_pos e)), near _ (half_pos e)] with x ⟨u, per, p, z, m, l⟩ near
    obtain ⟨z, rfl⟩ := range.ge m
    exact ⟨z, by linarith [near u per p, dist_triangle (i z) u (θ.cls x)]⟩
  have cross := N.crosses { θ' with cls x := i (θ'.cls x), measurable := i.continuous.measurable.comp θ'.measurable, pos_cls := by simp [pos, θ'.pos_cls] }
    a fun V n => by
      obtain ⟨ε, e, sub⟩ := Metric.mem_nhds_iff.1 n
      filter_upwards [most_le_likely N.exists_period, near _ (half_pos e), moved _ (half_pos e)] with x ⟨u, per, p⟩ near l
      refine ⟨u, per, p, sub ?_⟩
      rw [Metric.mem_ball, ← dist_mul_left (i (θ'.cls x)), mul_inv_cancel_left, mul_one]
      linarith [near u per p, dist_triangle_right u (i (θ'.cls x)) (θ.cls x)]
  have exp u : Z.exp (i u) = Z'.exp u := congrArg Real.exp (pos u)
  have code : θ'.IsCode fun u => N.act (i u) A := ⟨(N.act.comp i).uniformContinuous a, FiniteHeight.auxCondition_of_finiteHeight (fin.imp fun _ h u => exp u ▸ h (i u)),
    fun ε e => (cross ε e).imp fun _ => .imp_right fun h u => by simpa [exp] using h (i u)⟩
  obtain ⟨_, j, M, -, -, -, e, act, -⟩ := code.exists_cover
    ⟨1, fun n => by simpa using congrArg Z.pos (@prim (Z.real 1) 1 (by simpa [a] using N.act.const (Z.real 1) n))⟩
    (show HoldsForMostPlaces _ (· ∈ θ'.givenSet) from givenSet' ▸ full) fun g _ h => inj (prim (by simpa using h 1))
  have le : M.field ≤ N.field := e.le.trans (fieldOf_le.2 ⟨N.act.constants_le, fun _ => N.act.mem _ a⟩)
  refine eq_top_iff.2 fun z _ => ?_
  obtain ⟨u, m, p⟩ := onto (-Z.pos z)
  obtain ⟨g, k⟩ := M.galExt.conjugate ((N.act 1).restrict le) ((N.act (z * u)).restrict le) fun _ _ _ => N.apply_eq N.toAbove (by simp [p])
  replace k := k (e.ge (fieldOf_self _ 1))
  rw [M.galExt_apply, act] at k
  exact (S.mul_mem_cancel_right m).1 (range.le ⟨j g, prim (by simpa [a] using k.symm)⟩)

end GaussianFoundations.Integers
end
end

-- Integers/FinitenessCriterion/Conjugates.lean
section
noncomputable section
namespace GaussianFoundations.Integers.Criterion
open Galois Lin.Sub Equiv Finset
variable {L Ω : Lin} [Tensor L] [Tensor Ω] {ι : Type} [Finite ι] {K : SubField L} {c : ℝ} {S T : Set Site} {E Y : L.Sub Unit}
  {σ τ : SitedFieldEmbedding L Ω} {s : Finset (SitedFieldEmbedding L Ω)} {B : L.Sub ι}

def Agree (K : SubField L) (σ τ : SitedFieldEmbedding L Ω) : Prop := ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, K X → σ X = τ X

theorem le_or_le {A A' B B' : L.Sub Unit} (d : Disjoint S T) (a : On S A) (a' : On S A') (b : On T B) (b' : On T B') (l : B ⊓ A ≤ A' ⊔ B') :
    A ≤ A' ∨ B ≤ B' := by
  have s := (On T).sup b b'
  rw [← excess_eq_zero₂, ← excess_eq_zero₂ (a := B), ← mul_eq_zero, exc.eq_1 B,
    ← isProduct_inf.excess_layer₂ (On.indep a s d) (On.indep a b' d) (On.indep a' s d) (On.indep a' b' d) le_sup_right, excess_eq_zero₂, top_inf_eq,
    ← sup_inf_assoc_of_le A' le_sup_right, (On.indep a b d).inf_sup (On.indep a b' d)]
  order

variable [Complete L]

namespace Split
variable (h : Split K c T E Y)
include h

theorem le_of_ne (a : Agree K τ σ) (n : τ ≠ σ) : τ E ≤ σ Y := by
  obtain ⟨g, d⟩ := Site.exists_disjoint h.countable h.countable
  have o := On.image h.on g
  refine (le_or_le d (τ.on h.on) (σ.on h.on') (τ.on o) (σ.on o) ?_).resolve_right fun l => n (SitedFieldEmbedding.ext fun ι _ B => ?_)
  · simpa using (τ.mono le_tilde).trans ((a tilde_mem).trans_le (σ.mono (h.le d)))
  have e : τ E = σ E := eq_of_le_of_rk_le (by simpa using l) (by simp)
  obtain ⟨g, o⟩ := exists_on_compl h.countable B
  have : τ (perm g B ⊓ E.pow ι) = σ (perm g B ⊓ E.pow ι) := by rw [← h.tilde_inf_pow o]; simp [a tilde_mem, e]
  simpa using (inf_pow_inj (On.indep_compl (σ.on h.on) (τ.on o)).symm (On.indep_compl (σ.on h.on) (σ.on o)).symm
    (rk_eq_zero.not.1 (by rw [σ.rk_eq, h.rk_eq]; exact h.pos.ne'))).1 (by simpa [e] using this)

variable (a : ∀ τ ∈ s, Agree K τ σ)
include a

theorem rk_sup : rk (s.sup (· E)) = #s * c := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons ρ s n i =>
    rw [forall_mem_cons] at a
    have l : s.sup (· E) ≤ ρ Y := Finset.sup_le fun τ m => h.le_of_ne (fun _ _ _ k => (a.2 τ m k).trans (a.1 k).symm) (ne_of_mem_of_not_mem m n)
    have z : ρ E ⊓ s.sup (· E) = ⊥ := le_bot_iff.1 ((inf_le_inf_left _ l).trans (by simpa using ρ.mono h.disjoint.le_bot))
    simpa [z, i a.2, h.rk_eq, add_mul, add_comm] using rk_sup_add_inf (ρ E) (s.sup (· E))

theorem card_le : #s * c ≤ 1 := h.rk_sup a ▸ rk_le_one _

omit h in
theorem integral_le : (s.sup fun τ => τ (B ⊓ E.pow ι)) ≤ σ (tilde K E B) := Finset.sup_le fun τ m => a τ m (tilde_mem (B := B)) ▸ τ.mono le_tilde

theorem le_rk_integral (o : On Tᶜ B) : rk B * (#s * c) ≤ rk (s.sup fun τ => τ (B ⊓ E.pow ι)) := by
  have := (rk_le_rk_add_excess _ _).trans (add_le_add_right (exc_finsetSup_le_sum s (fun τ => τ (E.pow ι)) fun τ => τ (B ⊓ E.pow ι)) _)
  simp only [Emb.excess_hom_eq, excess_of_ge₂ inf_le_right, rk_inf_pow (h.indep o), sum_const, nsmul_eq_mul] at this
  simp only [Lax.map_pow, ← pow_finsetSup, rk_pow, h.rk_sup a, h.rk_eq] at this
  linarith

theorem integral_eq (all : #s * c = 1) (o : On Tᶜ B) : (s.sup fun τ => τ (B ⊓ E.pow ι)) = σ (tilde K E B) :=
  eq_of_le_of_rk_le (integral_le a) (by simpa [all, h.rk_tilde o] using h.le_rk_integral a o)

theorem tight (co : HasComplements L) (φ : Emb L L) (o : ∀ B : L.Sub ι, On Tᶜ (φ B)) (B : L.Sub ι) :
    rk (σ (tilde K E (φ B)) ⊓ (s.sup (· E)).pow ι) = rk B * (#s * c) := by
  set X := (s.sup (· E)).pow ι
  have low (B : L.Sub ι) : rk B * (#s * c) ≤ rk (σ (tilde K E (φ B)) ⊓ X) := φ.rk_eq B ▸ (h.le_rk_integral a (o B)).trans <| rk_mono <|
    le_inf (integral_le a) (by simp only [X, pow_finsetSup]; exact sup_mono_fun (by simp))
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (low B)
  obtain ⟨V, v, v'⟩ := co B _ (half_pos hε)
  have r : rk (σ (tilde K E (φ B)) ⊓ σ (tilde K E (φ V))) = rk (B ⊓ V) := by
    rw [← σ.map_inf, ← h.tilde_inf (o B) (o V), ← φ.map_inf, σ.rk_eq, h.rk_tilde (o _), φ.rk_eq]
  have l := low V
  generalize σ (tilde K E (φ B)) = P, σ (tilde K E (φ V)) = Q at r l
  have x : rk X = rk (⊤ : L.Sub ι) * (#s * c) := by simp [X, h.rk_sup a]
  have t : rk (⊤ : L.Sub ι) ≤ rk B + rk V + ε / 2 := by linarith [rk_le_rk_add_excess ⊤ (B ⊔ V), rk_sup_le B V]
  nlinarith [rk_sup_add_inf (P ⊓ X) (Q ⊓ X), rk_mono (sup_le inf_le_right inf_le_right : P ⊓ X ⊔ Q ⊓ X ≤ X), h.card_le a,
    rk_mono (inf_le_inf inf_le_left inf_le_left : P ⊓ X ⊓ (Q ⊓ X) ≤ P ⊓ Q), mul_le_mul_of_nonneg_right t (mul_nonneg (#s).cast_nonneg h.pos.le)]

variable [Theory]

theorem exists_new (co : HasComplements L) (l : #s * c ≠ 1) :
    ∃ (Ω' : Lin) (_ : Tensor Ω') (_ : Complete Ω') (j : SitedFieldEmbedding Ω Ω') (ρ : SitedFieldEmbedding L Ω'), Agree K ρ (j.comp σ) ∧ ∀ τ ∈ s, j.comp τ ≠ ρ := by
  obtain ⟨e, d⟩ := exists_missing h.countable
  obtain ⟨N, _, i, hi⟩ := exists_absorb Ω e
  have off {L : Lin} [Sited L] {ι : Type} [Finite ι] (X : L.Sub ι) : On Tᶜ (shift e X) := On.compl (on_shift e (on_univ X)) (by simpa using d)
  obtain ⟨α, hα⟩ : ∃ α : SitedFieldEmbedding Ω N, ∀ {ι : Type} [Finite ι] (X : Ω.Sub ι), α X = i (shift e X) :=
    ⟨⟨i.comp (shift e), by simp [hi, shift_perm]⟩, fun _ => rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : SitedFieldEmbedding L N, ∀ {ι : Type} [Finite ι] (X : L.Sub ι), β X = i (σ (tilde K E (shift e X))) :=
    ⟨⟨i.comp (σ.toEmb.comp (h.emb.compEmb (shift e) fun _ _ => off)),
      by simp [hi, shift_perm, ← σ.map_perm, -SitedFieldEmbedding.map_perm, perm_tilde, perm_via d h.on]⟩, fun _ => rfl⟩
  have o : On T (s.sup (· E)) := (On T).finsetSup fun τ _ => τ.on h.on
  obtain ⟨Ω', _, _, j, ρ, H⟩ := Theory.specialise α β (Z := i (s.sup (· E))) ((on_iff Set.countable_empty).2 fun g _ => by rw [hi, perm_via d o])
    (fun t => l (by rw [← h.rk_sup a, ← i.rk_eq, t]; simp))
    (fun ι κ _ _ S X B x b => by
      have := rk_tens (On.indep (on_shift e x) (σ.on (on_tilde (K := K) h.on (on_shift e b))) <| Set.disjoint_union_right.2
        ⟨d.symm.mono_left (Set.image_subset_range ..), Set.disjoint_image_of_injective e.injective disjoint_compl_right⟩)
      rw [← i.rk_eq, tens, i.map_inf] at this
      simpa [hα, hβ, tens, h.rk_tilde (off B)] using this)
    (fun ι _ X => by rw [hα, ← i.map_pow, ← i.map_inf, i.rk_eq, rk_inf_pow (On.indep_compl o (off X)).symm, i.rk_eq, Emb.rk_eq])
    fun ι _ B => by rw [hβ, ← i.map_pow, ← i.map_inf, i.rk_eq, i.rk_eq, h.tight a co _ off, h.rk_sup a]
  refine ⟨Ω', _, ‹_›, j, ρ, fun ι _ X k => eq_of_le_of_rk_le ((H _ _).2 (le_sup_of_le_left ?_)) (by simp), fun τ m q => ?_⟩
  · obtain ⟨S, cS, o⟩ := exists_on X
    obtain ⟨g, f⟩ := Site.exists_extend cS e.injective.injOn
    rw [hα, hβ, h.tilde_of_mem (off X) (shift_eq o f ▸ K.perm_mem g k), map_shift]
  obtain ⟨g, f⟩ := Site.exists_extend h.countable e.injective.injOn
  have : ρ E ≤ j (τ Y) := (H _ _).2 <| by
    rw [hα, hβ, ← a τ m tilde_mem, ← map_shift, shift_eq h.on f, shift_eq h.on' f]
    refine (i.mono (τ.mono (h.le' (d.mono_right (Set.image_congr f ▸ Set.image_subset_range ..))))).trans ?_
    rw [τ.map_sup, i.map_sup, pow_unit]; exact sup_le_sup_left (i.mono (le_sup (f := fun τ : SitedFieldEmbedding L Ω => τ E) m)) _
  exact h.pos.ne' (by rw [← h.rk_eq, h.disjoint.eq_bot_of_le (by simpa [← q] using this), rk_bot])

omit a in
theorem exists_conjugates [Complete Ω] (co : HasComplements L) (σ : SitedFieldEmbedding L Ω) :
    ∃ (Ω' : Lin) (_ : Tensor Ω') (_ : Complete Ω') (j : SitedFieldEmbedding Ω Ω') (s : Finset (SitedFieldEmbedding L Ω')), (∀ τ ∈ s, Agree K τ (j.comp σ)) ∧ #s * c = 1 := by
  classical
  by_contra! no
  have step (n : ℕ) : ∃ (Ω' : Lin) (_ : Tensor Ω') (_ : Complete Ω') (j : SitedFieldEmbedding Ω Ω') (s : Finset (SitedFieldEmbedding L Ω')),
      (∀ τ ∈ s, Agree K τ (j.comp σ)) ∧ #s = n := by
    induction n with
    | zero => exact ⟨Ω, _, ‹_›, .id Ω, ∅, by simp⟩
    | succ n i =>
      obtain ⟨Ω₁, _, _, j, s, a, rfl⟩ := i
      obtain ⟨Ω₂, _, _, k, ρ, b, n⟩ := h.exists_new a co (no _ _ ‹_› j s a)
      refine ⟨Ω₂, _, ‹_›, k.comp j, insert ρ (s.image k.comp), ?_, ?_⟩
      · rw [forall_mem_insert, forall_mem_image]; exact ⟨b, fun τ m _ _ _ x => by simp [a τ m x]⟩
      · rw [card_insert_of_notMem (by simpa using n), card_image_of_injective _ fun a b h => SitedFieldEmbedding.ext fun ι _ X => k.eq_iff.1 (congrArg (fun f => f X) h)]
  obtain ⟨n, l⟩ := exists_lt_nsmul h.pos 1
  obtain ⟨_, _, _, j, s, a, rfl⟩ := step n
  exact (h.card_le a).not_gt (by simpa using l)

end Split
end GaussianFoundations.Integers.Criterion
end
end

-- Integers/FinitenessCriterion/Descent.lean
section
noncomputable section
namespace GaussianFoundations.Integers.Criterion
open Galois Lin.Sub Finset Classical
variable {L L' Ω Ω' : Lin} [Tensor L] [Tensor L'] [Tensor Ω] [Tensor Ω'] {ι : Type} [Finite ι] {K : SubField L} {c : ℝ} {T : Set Site}

theorem exists_power (L : Lin) [Tensor L] : ∃ (L' : Lin) (_ : Tensor L') (_ : Complete L') (Λ : Power L L'), Λ.Termwise :=
  let ⟨L', _, Λ, t⟩ := Ultra.exists_tensor (Filter.hyperfilter ℕ) fun _ => L
  ⟨L', _, Λ.complete, Λ, t⟩

variable (Λ : Power L L') [Λ.Termwise] (Γ : Power Ω Ω') [Γ.Termwise] {σ τ : SitedFieldEmbedding L Ω} {s : Finset (SitedFieldEmbedding L Ω)}

def termwise (σ : SitedFieldEmbedding L Ω) : SitedFieldEmbedding L' Ω' := (exists_termwise Λ Γ σ).choose

@[simp] theorem termwise_lim (X : ℕ → L.Sub ι) : termwise Λ Γ σ (Λ.lim X) = Γ.lim fun m => σ (X m) := (exists_termwise Λ Γ σ).choose_spec X
@[simp] theorem termwise_diag (X : L.Sub ι) : termwise Λ Γ σ (diag Λ X) = diag Γ (σ X) := termwise_lim ..

theorem termwise_injective : (termwise Λ Γ).Injective := fun _ _ h => SitedFieldEmbedding.ext fun ι _ X => by simpa using congrArg (fun f : SitedFieldEmbedding L' Ω' => f (diag Λ X)) h

theorem Agree.termwise (a : Agree K τ σ) : Agree (star Λ K) (termwise Λ Γ τ) (termwise Λ Γ σ) := fun _ _ _ k => by
  obtain ⟨X, x, rfl⟩ := (star_apply Λ).1 k; simp [a (x _)]

variable [Complete L] [Complete L'] [Complete Ω] {E : ℕ → L.Sub Unit} {Y : L'.Sub Unit} {Λ}

structure Off (L : Lin) [Sited L] (T : Set Site) where
  {ι : Type}
  [finite : Finite ι]
  X : L.Sub ι
  on : On Tᶜ X

instance fgx926_1 : FoundationFieldType (@Off.finite) := @Off.finite

namespace Split
variable (h : Split (star Λ K) c T (Λ.lim E) Y)
include h

omit [Complete Ω] in
theorem eq_of_diag (deg : Degree K c) (o : ∀ m, On T (E m)) {σ τ : SitedFieldEmbedding L' Ω} (a : Agree (star Λ K) τ σ)
    (e : τ.comp (diag Λ) = σ.comp (diag Λ)) : τ = σ := by
  by_contra n
  obtain ⟨g, d⟩ := Site.exists_disjoint h.countable h.countable
  have b := On.image h.on g
  have r : rk (perm g (τ (Λ.lim E) ⊔ σ (Λ.lim E))) = 2 * c := by
    rw [Emb.rk_eq]; simpa [n] using h.rk_sup (s := {τ, σ}) (σ := σ) (by simpa using ⟨a, fun _ _ _ _ => rfl⟩)
  have key m : c * rk (E m) + c * rk (hull K (E m)) ≤ rk (E m) := by
    have x := (diag Λ).on (o m)
    have e : τ (diag Λ (E m)) = σ (diag Λ (E m)) := congrArg (fun f => f (E m)) e
    have h1 := h.rk_le (perm g (Λ.lim E) ⊓ diag Λ (E m))
    have l := le_inf (le_hull (star Λ K) (perm g (Λ.lim E) ⊓ diag Λ (E m))) inf_le_right
    have k := hull_mem (star Λ K) (perm g (Λ.lim E) ⊓ diag Λ (E m))
    have h2 := h.rk_inf_le (diag Λ (E m)) k
    have h3 := rk_mono (sup_le ((τ.mono l).trans_eq (by rw [τ.map_inf, σ.map_inf, a k, e])) (σ.mono l))
    rw [σ.rk_eq, τ.map_inf, σ.map_inf, e, ← (On.indep (τ.on b) (σ.on x) d.symm).sup_inf (On.indep (σ.on b) (σ.on x) d.symm),
      (On.indep ((On _).sup (τ.on b) (σ.on b)) (σ.on x) d.symm).rk_inf, τ.map_perm, σ.map_perm, ← Hom.map_sup, r] at h3
    rw [show hull _ (diag Λ (E m)) = diag Λ (hull K (E m)) from (deg.lim_hull Λ _).symm] at h2
    simp only [(On.indep b x d.symm).rk_inf, Emb.rk_eq, h.rk_eq] at h1 h2 h3
    linarith
  have := le_of_tendsto_of_tendsto' (((Λ.tendsto_rk E).const_mul c).add ((Λ.tendsto_rk _).const_mul c)) (Λ.tendsto_rk E) key
  exact (mul_pos h.pos h.pos).not_ge (by simpa [deg.lim_hull Λ, h.hull_eq, h.rk_eq] using this)

omit [Complete Ω] in
theorem exists_roots [Theory] (deg : Degree K c) (o : ∀ m, On T (E m)) (co : HasComplements L) (σ : SitedFieldEmbedding L Ω) :
    ∃ (Ω' : Lin) (_ : Tensor Ω') (_ : Complete Ω') (j : SitedFieldEmbedding Ω Ω') (s : Finset (SitedFieldEmbedding L Ω')), (∀ τ ∈ s, Agree K τ (j.comp σ)) ∧ #s * c = 1 := by
  obtain ⟨Ω₁, _, _, Γ, _⟩ := exists_power Ω
  obtain ⟨Ω₂, _, _, j, s, a, all⟩ := h.exists_conjugates (co.power Λ) (termwise Λ Γ σ)
  refine ⟨Ω₂, _, ‹_›, j.comp (diag Γ), s.image (·.comp (diag Λ)), forall_mem_image.2 fun τ m _ _ X k => ?_, ?_⟩
  · simpa using a τ m (X := diag Λ X) (star_lim Λ fun _ => k)
  · rwa [card_image_of_injOn fun τ m ρ n => h.eq_of_diag deg o fun _ _ _ k => (a τ m k).trans (a ρ n k).symm]

variable (a : ∀ τ ∈ s, Agree K τ σ) (all : #s * c = 1)
include a all

omit [Complete Ω] in
theorem mem_roots (b : Agree K τ σ) : τ ∈ s := by
  by_contra n
  obtain ⟨Ω', _, _, Γ, _⟩ := exists_power Ω
  have := h.card_le (s := (insert τ s).image (termwise Λ Γ)) (σ := termwise Λ Γ σ)
    (forall_mem_image.2 ((forall_mem_insert ..).2 ⟨b.termwise Λ Γ, fun τ m => (a τ m).termwise Λ Γ⟩))
  rw [card_image_of_injective _ (termwise_injective Λ Γ), card_insert_of_notMem n, Nat.cast_succ] at this
  linarith [h.pos]

theorem isGaloisExt [Theory] (p : K.HasPackings) : IsGaloisExt (K.image σ) (⨆ τ ∈ s, τ.range) := by
  obtain ⟨Ω', _, _, Γ, _⟩ := exists_power Ω
  have self := h.mem_roots a all fun _ _ _ _ => rfl
  obtain ⟨n, f, inj, rfl⟩ : ∃ (n : ℕ) (f : Fin n → SitedFieldEmbedding L Ω), f.Injective ∧ univ.image f = s :=
    let ⟨n, f, i, e⟩ := s.finite_toSet.fin_param; ⟨n, f, i, coe_injective (by simpa)⟩
  have b := (forall_mem_image (p := (Agree _ · _))).2 fun τ m => (a τ m).termwise Λ Γ
  have all' := card_image_of_injective (univ.image f) (termwise_injective Λ Γ) ▸ all
  convert (Theory.out Ω).splitting (diag Γ) (star Γ (K.image σ)) (fun (B : Off L T) t => f t B.X) (fun ι _ _ => ?_) (preimage_star Γ) (by simp)
    fun B => ⟨fun t => termwise Λ Γ (f t) (Λ.lim E), T, ?_, ?_, fun t => ⟨?_, SitedFieldEmbedding.on _ h.on, (f t).on B.on⟩, ?_⟩ using 1
  · refine le_antisymm (iSup₂_le (forall_mem_image.2 fun t _ => (f t).range_le.2 fun ι _ X => ?_))
      (sup_le (le_iSup₂_of_le σ self ((SubField.gc σ).monotone_l le_top)) (iSup₂_le fun B t => le_iSup₂_of_le (f t) (by simp) (by simp)))
    obtain ⟨g, o⟩ := exists_on_compl h.countable X
    exact (SubField.perm_iff g).1 (SubField.sup_right (SubField.mem_iSup ⟨_, o⟩ (SubField.mem_iSup t ((f t).map_perm g X ▸ SubField.single_self _))))
  · obtain ⟨Φ, q, k⟩ := p.image σ ι
    exact ⟨diag Γ Φ, q.hom _, star_lim Γ fun _ => k⟩
  · exact rk_eq_card.1 (by simpa [Function.comp_def] using (h.rk_sup b).trans all')
  · simpa [-termwise_lim, h.rk_eq, card_image_of_injective _ inj] using all
  · exact rk_eq_zero.not.1 (by rw [Emb.rk_eq, h.rk_eq]; exact h.pos.ne')
  · obtain ⟨U, k, e⟩ := (star_apply Λ).1 (tilde_mem (K := star Λ K) (E := Λ.lim E) (B := diag Λ B.X))
    exact (star_apply Γ).2 ⟨fun m => σ (U m), fun m => ⟨_, k m, rfl⟩, by
      simpa [Function.comp_def, ← e] using (h.integral_eq b all' ((diag Λ).on B.on)).symm⟩

end Split

theorem finite_group {G : Type} [Group G] [TopologicalSpace G] {N : SubField Ω} (A : GalExt (K.image σ) N G) (e : N = ⨆ τ ∈ s, τ.range)
    (a : ∀ τ, τ ∈ s ↔ Agree K τ σ) : Finite G := by
  choose ρ hρ using fun τ : s => N.incl.exists_lift τ.1 (τ.1.range_le.1 (by rw [N.range_incl, e]; exact le_iSup₂_of_le τ.1 τ.2 le_rfl))
  refine .of_injective (β := s → s) (fun g τ => ⟨N.incl.comp ((A.action g).comp (ρ τ)), (a _).2 fun _ _ X k => ?_⟩) fun g k q => ?_
  · simpa [hρ, (a τ).1 τ.2 k] using (A.fixed_iff.1 ⟨X, k, rfl⟩).2 g
  have : N ≤ (SubField.equalizer (A.action g) (A.action k)).image N.incl := e.trans_le <| iSup₂_le fun τ m => τ.range_le.2 fun ι _ X =>
    ⟨ρ ⟨τ, m⟩ X, N.incl.eq_iff.1 (congrArg (fun f => f X) (congrArg (·.1) (congrFun q ⟨τ, m⟩))), hρ ..⟩
  exact A.faithful_action.eq fun _ _ X => by simpa using this (N.incl_mem X)

end GaussianFoundations.Integers.Criterion
end
end

-- Integers/FinitenessCriterion/Main.lean
section
namespace GaussianFoundations.Integers
open Galois Criterion
variable {Ω : Lin} [Tensor Ω] {K F : SubField Ω}

theorem FiniteDegreeCondition.lin (l : K ≤ F) (h : FiniteDegreeCondition K F) : FiniteDegreeCondition (K.preimage F.incl) ⊤ := h.imp fun d h X _ η hη => by
  obtain ⟨U, k, u⟩ := h _ (F.incl_mem X) η hη
  obtain ⟨U, rfl⟩ := F.exists_incl (l k)
  exact ⟨U, k, by simpa using u⟩

theorem SeparabilityCondition.lin (l : K ≤ F) (h : SeparabilityCondition K F) : SeparabilityCondition (K.preimage F.incl) ⊤ := fun ε' p => (h ε' p).imp fun ε => .imp_right <| by
  intro h D Y X S d _ _ _ δ hδ c
  obtain ⟨U, k, u⟩ := h (F.incl D) _ _ _ d (F.incl_mem Y) (F.incl_mem X) (F.incl_mem S) δ hδ fun Ω' _ x P y s =>
    c Ω' ⟨⟨x.toLax.comp F.incl.toLax, by simp⟩, by simp⟩ (P.preimage F.incl.toHom) (y.comp (F.incl.toPartialRankEmbedding _) fun _ _ _ => id)
      fun g _ z => by have := s g z; rwa [← F.incl.map_perm] at this
  obtain ⟨U, rfl⟩ := F.exists_incl (l k)
  exact ⟨U, k, by simpa using u⟩

instance finitenessCriterion [Theory] : FinitenessCriterion where
  out {Ω _ _ K F} l p sw a b := by
    have co : HasComplements F.lin := fun U ε hε => by
      obtain ⟨V, v, h⟩ := (Theory.out Ω).complement le_rfl (p.mono l) sw (F.incl_mem U) hε
      obtain ⟨V, rfl⟩ := F.exists_incl v
      exact ⟨V, by rwa [← F.incl.rk_eq, ← F.incl.excess_hom_eq, Hom.map_inf, Hom.map_sup, Lax.map_top]⟩
    have e : (K.preimage F.incl).image F.incl = K :=
      ((SubField.gc _).l_u_le K).antisymm fun _ _ _ k => by obtain ⟨U, rfl⟩ := F.exists_incl (l k); exact ⟨U, k, rfl⟩
    replace p : (K.preimage F.incl).HasPackings := .of_image F.incl (by rwa [e])
    obtain ⟨L, _, _, Λ, _⟩ := exists_power F.lin
    obtain ⟨c, T, E, deg, o, h⟩ := exists_eigen Λ co p (a.lin l)
    obtain ⟨Y, h⟩ := exists_split Λ deg (b.lin l) o h
    obtain ⟨Ω', _, _, j, s, ag, all⟩ := h.exists_roots deg o co F.incl
    obtain ⟨G, _, _, _, _, _, ⟨A⟩⟩ := h.isGaloisExt ag all p
    have := finite_group A rfl fun τ => ⟨ag τ, h.mem_roots ag all⟩
    have im (N : SubField F.lin) : N.image (j.comp F.incl) = (N.image F.incl).image j := by apply SubField.ext; intro _ _ _; simp
    rw [im, e] at A
    exact ⟨Ω', _, ‹_›, j, _, G, _, _, inferInstance, this, ⟨A⟩, le_iSup₂_of_le _ (h.mem_roots ag all fun _ _ _ _ => rfl)
      ((im ⊤).trans (congrArg _ F.range_incl)).ge⟩

end GaussianFoundations.Integers
end

-- Motives/Recurrence/Conjugates.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Recurrence
open Galois Lin.Sub Finset Equiv Integers.Criterion
variable {L Ω : Lin} [Tensor L] [Tensor Ω] {K : SubField L} {R S W : Set Site} {A I O I' O' X Y Z : L.Sub Unit} {r r' : ℝ} {β : Type*}

namespace Ball

theorem mono (h : Ball R X Y r I O) (l : S ⊆ R) (i : On S I) (o : On S O) : Ball S X Y r I O :=
  have k {D t I} (h : IsStep R D t I) : IsStep S (L := L) D t I := fun ε e =>
    have ⟨g, J, k, f, h⟩ := h ε e; ⟨g, J, k, fun i s m => f i s (l m), h⟩
  ⟨h.1, h.2, k h.3, k h.4, ⟨⟨i, h.5.1.2⟩, o, h.5.2.2⟩, ⟨i, h.6.1.2⟩, o, h.6.2.2⟩

theorem triangle (h : Ball S X Y r I O) (k : Ball S X Z r' I' O') (x : Thin S X) (y : On Sᶜ Y) (z : On Sᶜ Z) :
    (2 * r + 2 * r' < dist Y Z → I ≤ O') ∧ (dist Y Z + 2 * r < 2 * r' → I ≤ I') := by
  have parts := le_parts k.isCompl.1 (h.commute k.isCompl k.left (k.left.imp (fun v => ⟨v.1, rk_inf_pow (On.indep_compl v.1 y).symm⟩)
    fun v => ⟨v.1, rk_inf_pow (On.indep_compl v.1 y).symm⟩)).1
  have e {V} (v : Even S X V) : Even S Y V ∧ Even S Z V ∧ dist (Y ⊓ V) (Z ⊓ V) = dist Y Z * rk V :=
    have a := (On.indep_compl v.1 y).symm; have b := (On.indep_compl v.1 z).symm
    ⟨⟨v.1, rk_inf_pow a⟩, ⟨v.1, rk_inf_pow b⟩, by simpa using dist_inf_pow a b⟩
  refine ⟨fun l => ?_, fun l => ?_⟩
  · have v := (x.even h.left.1 k.left.1).2
    obtain ⟨a, b, d⟩ := e v
    have : rk (I ⊓ I') = 0 := (rk_nonneg _).antisymm' <| by
      nlinarith [h.near v a inf_le_left, k.near v b inf_le_right, dist_triangle_left (Y ⊓ (I ⊓ I')) (Z ⊓ (I ⊓ I')) (X ⊓ (I ⊓ I'))]
    simpa [rk_eq_zero.1 this] using parts
  · have v := (x.even h.left.1 k.left.2).2
    obtain ⟨a, b, d⟩ := e v
    have : rk (I ⊓ O') = 0 := (rk_nonneg _).antisymm' <| by
      nlinarith [h.near v a inf_le_left, k.far v b inf_le_right, dist_triangle (X ⊓ (I ⊓ O')) (Y ⊓ (I ⊓ O')) (Z ⊓ (I ⊓ O'))]
    simpa [rk_eq_zero.1 this] using parts

theorem exists_partition {Y I O : β → L.Sub Unit} (h : ∀ b, Ball S X (Y b) r (I b) (O b)) (x : Thin S X) (y : ∀ b, On Sᶜ (Y b)) (s : Finset β) :
    ∃ (Q : β → L.Sub Unit) (C : L.Sub Unit), (∀ b, Q b ≤ I b ∧ Even S X (Q b)) ∧ s.sup Q = s.sup I ∧ ∑ b ∈ s, rk (Q b) = rk (s.sup I) ∧
      IsCompl (s.sup I) C ∧ Even S X (s.sup I) ∧ Even S X C := by
  classical
  induction s using Finset.cons_induction with
  | empty => exact ⟨⊥, ⊤, by simp [isCompl_bot_top]⟩
  | cons b s n ih =>
    obtain ⟨Q, C, q, e, sum, c, v⟩ := ih
    obtain ⟨i, o⟩ := (h b).commute c v (v.imp (fun v => ⟨v.1, rk_inf_pow (On.indep_compl v.1 (y b)).symm⟩)
      fun v => ⟨v.1, rk_inf_pow (On.indep_compl v.1 (y b)).symm⟩)
    replace i := le_parts c.1 i; replace o := le_parts c.1 o
    have old a (m : a ∈ s) : Function.update Q b (I b ⊓ C) a = Q a := Function.update_of_ne (ne_of_mem_of_not_mem m n) ..
    have eq : I b ⊓ C ⊔ s.sup I = I b ⊔ s.sup I := le_antisymm (by order) (sup_le (i.trans (by order)) le_sup_right)
    refine ⟨Function.update Q b (I b ⊓ C), O b ⊓ C, fun a => ?_, ?_⟩
    · obtain rfl | ne := eq_or_ne a b
      exacts [by simpa using (x.even (h a).left.1 v.2).2, by simpa [ne] using q a]
    simp only [sup_cons, sum_cons, Function.update_self, sup_congr rfl old, sum_congr rfl fun a m => congrArg rk (old a m), e, sum]
    refine ⟨eq, ?_, .of_le ?_ ((h b).isCompl.2.top_le.trans (sup_le (by order) (o.trans (by order)))), (x.even (h b).left.1 v.1).1, (x.even (h b).left.2 v.2).2⟩
    · rw [← rk_sup_add_inf, eq, inf_assoc, c.symm.inf_eq_bot]; simp
    · rw [← eq, inf_left_comm, sup_inf_assoc_of_le _ inf_le_right, c.inf_eq_bot]; exact (h b).isCompl.1.le_bot.trans' (by order)

end Ball

theorem Imitation.specialise (e : Imitation K S) (σ : SitedFieldEmbedding L Ω) {Z : Ω.Sub Unit} (n : Z ≠ ⊤)
    (z : ∀ {ι : Type} [Finite ι] {E : L.Sub ι}, On Sᶜ E → Even S (σ (e E)) Z) :
    ∃ (Ω' : Lin) (_ : Tensor Ω') (j : SitedFieldEmbedding Ω Ω') (τ : SitedFieldEmbedding L Ω'), Agree K τ (j.comp σ) ∧
      ∀ {X : L.Sub Unit} {Y}, On Sᶜ X → On Sᶜ Y → σ (e X) ≤ Y ⊔ Z → τ X ≤ j Y := by
  obtain ⟨u, d⟩ := exists_missing e.countable
  obtain ⟨N, _, i, hi⟩ := exists_absorb Ω u
  have off {L : Lin} [Sited L] {ι : Type} [Finite ι] (X : L.Sub ι) : On Sᶜ (shift u X) := On.compl (on_shift u (on_univ X)) (by simpa using d)
  obtain ⟨α, hα⟩ : ∃ α : SitedFieldEmbedding Ω N, ∀ {ι : Type} [Finite ι] (X : Ω.Sub ι), α X = i (shift u X) :=
    ⟨⟨i.comp (shift u), by simp [hi, shift_perm]⟩, fun _ => rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : SitedFieldEmbedding L N, ∀ {ι : Type} [Finite ι] (X : L.Sub ι), β X = i (σ (e (shift u X))) :=
    ⟨⟨i.comp (σ.toEmb.comp (e.compEmb (shift u) fun _ _ => off)), fun g X => by
      simp [hi, shift_perm, e.map_perm (off X) fun _ m => g.viaEmbedding_apply_of_notMem u _ (d.notMem_of_mem_left m)]⟩, fun _ => rfl⟩
  have o := (z (E := (⊤ : L.Sub Unit)) (by simp)).1
  obtain ⟨Ω', _, _, j, τ, H⟩ := Galois.specialise α β (Z := i Z) ((on_iff Set.countable_empty).2 fun g _ => by rw [hi, perm_via d o])
    (fun t => n (i.eq_iff.1 (t.trans i.map_top.symm)))
    (fun ι κ _ _ S X B x b => by
      have := rk_tens (On.indep (on_shift u x) (σ.on (e.on (off B) (on_shift u b))) <| Set.disjoint_union_right.2
        ⟨d.symm.mono_left (Set.image_subset_range ..), Set.disjoint_image_of_injective u.injective disjoint_compl_right⟩)
      rw [← i.rk_eq, tens, i.map_inf] at this
      simpa [hα, hβ, tens, e.rk_eq (off B)] using this)
    (fun ι _ X => by rw [hα, ← i.map_pow, ← i.map_inf, i.rk_eq, rk_inf_pow (On.indep_compl o (off X)).symm, i.rk_eq, Emb.rk_eq])
    fun ι _ B => by rw [hβ, ← i.map_pow, ← i.map_inf, i.rk_eq, (z (off B)).2]; simp [e.rk_eq (off B)]
  refine ⟨Ω', _, j, τ, fun ι _ X k => eq_of_le_of_rk_le ((H _ _).2 (le_sup_of_le_left ?_)) (by simp), fun {X Y} x y l => (H _ _).2 ?_⟩
  · obtain ⟨S, cS, o⟩ := exists_on X
    obtain ⟨g, f⟩ := Site.exists_extend cS u.injective.injOn
    rw [hα, hβ, e.fix (off X) (shift_eq o f ▸ K.perm_mem g k), map_shift]
  obtain ⟨T, t, cT, a⟩ := On.exists_countable x; obtain ⟨R, r, cR, b⟩ := On.exists_countable y
  obtain ⟨k, f⟩ := Site.exists_extend (cT.union cR) u.injective.injOn
  obtain ⟨g, fix, eq⟩ := Site.exists_glue₂ e.countable (cT.union cR) 1 k (Set.subset_compl_iff_disjoint_left.1 (Set.union_subset t r))
    (by simpa using d.mono_right (Set.image_congr f ▸ Set.image_subset_range ..))
  replace f s m := (eq s m).trans (f s m)
  simpa [hα, hβ, shift_eq (On.inl a) f, shift_eq (On.inr b) f, e.map_perm x fix, On.fixed o fix] using i.mono ((perm g).mono l)

structure Imitation.Mixed (e : Imitation K S) (W : Set Site) (A : L.Sub Unit) : Prop where
  countable : W.Countable
  disjoint : Disjoint S W
  on : On W A
  mixes : Mixes S W (e A) A 1 1
  near : ∀ η > 0, ∃ π > 0, Mixes S W (e A) A η π

namespace Imitation.Mixed
variable {e : Imitation K S} (h : e.Mixed W A) {σ τ : SitedFieldEmbedding L Ω}
include h

theorem off : On Sᶜ A := On.compl h.on h.disjoint

theorem triangle (a : Agree K σ τ) (b : Ball S (e A) A r I O) (b' : Ball S (e A) A r' I' O') :
    (2 * r + 2 * r' < dist (σ A) (τ A) → σ I ≤ τ O') ∧ (dist (σ A) (τ A) + 2 * r < 2 * r' → σ I ≤ τ I') :=
  (b.emb σ).triangle (a (e.mem h.off) ▸ b'.emb τ) (e.thin σ h.off h.off) (σ.on h.off) (τ.on h.off)

variable [Complete L] (pos : 0 < r)
include pos

theorem exists_ball' (small : r ≤ rk A) (l : S ⊆ R) (c : R.Countable) (d : Disjoint R W) :
    ∃ I O, Ball R (e A) A r I O ∧ On S I ∧ On S O ∧ 0 < rk I := by
  obtain ⟨π, p, near⟩ := h.near r pos
  obtain ⟨I, O, k, s, t, i, o, large⟩ := exists_steps h.mixes near (e.rk_eq h.off) (e.on h.off h.on) h.on l c h.countable d pos small
  have a {V} (v : On S V) : Even R A V := ⟨On.mono v l, rk_inf_pow (On.indep_compl v h.off).symm⟩
  exact ⟨I, O, ⟨e.rk_eq h.off, k, s, t, ⟨⟨(a i).1, (e.even h.off s l (.inr rfl) i h.off).2⟩, (a o).1, (e.even h.off t l (.inl rfl) o h.off).2⟩, a i, a o⟩,
    i, o, p.trans_le large⟩

theorem exists_ball (small : r ≤ rk A) : ∃ I O, Ball S (e A) A r I O ∧ 0 < rk I :=
  have ⟨I, O, b, _, _, p⟩ := h.exists_ball' pos small le_rfl e.countable h.disjoint; ⟨I, O, b, p⟩

theorem exists_bound (small : r ≤ rk A) : ∃ n : ℕ, ∀ {Ω : Lin} [Tensor Ω] (σ : ℕ → SitedFieldEmbedding L Ω), (∀ a b, Agree K (σ a) (σ b)) →
    ∃ b < n, ∃ a < b, dist (σ a A) (σ b A) ≤ 4 * r := by
  obtain ⟨I, O, b, p⟩ := h.exists_ball pos small
  obtain ⟨n, l⟩ := exists_lt_nsmul p 1
  refine ⟨n, fun σ a => ?_⟩
  by_contra! far
  suffices rk ((range n).sup (σ · I)) = n • rk I from l.not_ge (this ▸ rk_le_one _)
  clear l
  induction n with
  | zero => simp
  | succ n ih =>
    have := (b.emb (σ n)).isCompl.1.mono_right (Finset.sup_le (s := range n) fun i m =>
      (h.triangle (a i n) b b).1 (by linarith [far n n.lt_succ_self i (mem_range.1 m)]))
    simpa [this.eq_bot, range_add_one, ih fun b l => far b (by omega), add_mul, add_comm] using rk_sup_add_inf (σ n I) ((range n).sup (σ · I))

theorem exists_inclusion (small : 3 * r ≤ rk A) : ∃ (I O I₁ O₁ : L.Sub Unit) (k : Perm Site), Ball S (e A) A (3 * r) I O ∧ Ball S (e A) A r I₁ O₁ ∧
    On Sᶜ (perm k I₁) ∧ On Sᶜ (perm k O₁) ∧ e (perm k I₁) ≤ perm k O₁ ⊔ I := by
  obtain ⟨k, fix, d⟩ := exists_copy h.countable e.countable e.countable h.disjoint.symm
  have d' : Disjoint (k '' S) W := Site.image_of_fix fix ▸ Set.disjoint_image_of_injective k.injective h.disjoint
  have c := e.countable.union (e.countable.image k)
  have dR := h.disjoint.union_left d'
  have sub : S ⊆ k ⁻¹' (S ∪ k '' S) := fun s m => .inr ⟨s, m, rfl⟩
  obtain ⟨I, O, b, i, o, -⟩ := h.exists_ball' (by positivity) small Set.subset_union_left c dR
  obtain ⟨I₁, O₁, b₁, i₁, o₁, -⟩ := h.exists_ball' pos (by linarith) sub (c.preimage k.injective)
    (Set.disjoint_right.2 fun s m => by rw [Set.mem_preimage, fix s m]; exact dR.notMem_of_mem_right m)
  have i' := On.image i₁ k; have o' := On.image o₁ k
  have x : On Sᶜ (perm k (e A)) := On.compl (On.image (e.on h.off h.on) k) (by simp [Set.image_union, d, Site.image_of_fix fix, h.disjoint])
  refine ⟨I, O, I₁, O₁, k, b.mono Set.subset_union_left i o, b₁.mono sub i₁ o₁, On.compl i' d, On.compl o' d, ?_⟩
  have b' := b₁.copy k
  rw [k.image_preimage, On.fixed h.on fix] at b'
  have ex := e.fix x (K.perm_mem k (e.mem h.off))
  have tA : Thin (S ∪ k '' S) A := .of_on (On.compl h.on dR)
  have tB : Thin (S ∪ k '' S) (e A) := e.thin (.id L) h.off (On.compl h.on dR)
  have tX : Thin (S ∪ k '' S) (perm k (e A)) := fun V v => by
    simpa [← (perm k).rk_eq (e A ⊓ _)] using e.thin (.id L) h.off (T := Wᶜ) (by simpa using h.on)
      (on_compl_of_fix (g := k⁻¹) (On.compl v dR.symm) fun s m => Perm.inv_eq_iff_eq.2 (fix s m).symm)
  generalize perm k (e A) = X, perm k I₁ = I', perm k O₁ = O' at *
  have b₂ := b'.map e.toPartialRankEmbedding x h.off (On.compl i' d) (On.compl o' d) (fun v o => On.mono (e.on v o) (by simp))
    fun v g f => ⟨on_compl_of_fix v fun s m => f s (.inl m), e.map_perm v fun s m => f s (.inl m)⟩
  rw [ex] at b₂
  have vB {V} (v : On (k '' S) V) : Even (S ∪ k '' S) (e A) V := ⟨On.inr v, rk_inf_pow (On.indep (e.on h.off h.on) v (d.union_left d'.symm))⟩
  have vX {V} (v : On S V) : Even (S ∪ k '' S) X V := ⟨On.inl v, rk_inf_pow (On.indep_compl v x).symm⟩
  have vA {V} (v : Even (S ∪ k '' S) X V) : Even (S ∪ k '' S) A V := ⟨v.1, rk_inf_pow (On.indep h.on v.1 dR.symm)⟩
  have zero : e I' ⊓ I' ⊓ O = ⊥ := rk_eq_zero.1 <| (rk_nonneg _).antisymm' <| by
    have x := (tX.even (tX.even b₂.left.1 b'.left.1).2 (vX o)).2
    have y := (tB.even (tB.even b₂.right.1 (vB i')).2 b.left.2).2
    nlinarith [b₂.near x y (by order), b'.near x (vA x) (by order), b.far y (vA x) inf_le_right,
      dist_triangle_left (e A ⊓ (e I' ⊓ I' ⊓ O)) (A ⊓ (e I' ⊓ I' ⊓ O)) (X ⊓ (e I' ⊓ I' ⊓ O))]
  have p₁ := le_parts b'.isCompl.1 (b₂.commute b'.isCompl b'.left ⟨vB i', vB o'⟩).1
  have p₂ := le_parts b.isCompl.1 (b₂.commute b.isCompl ⟨vX i, vX o⟩ b.left).1
  have p₃ := le_parts b.isCompl.1 (b'.commute b.isCompl ⟨vX i, vX o⟩ b.right).1
  have cut {V} (p : V ≤ V ⊓ I ⊔ V ⊓ O) : (V ⊔ I) ⊓ O ≤ V := (inf_le_inf_right O (show V ⊔ I ≤ V ⊓ O ⊔ I from sup_le (p.trans (by order)) le_sup_right)).trans
    (by simp [sup_inf_assoc_of_le I (inf_le_right : V ⊓ O ≤ O), b.isCompl.inf_eq_bot])
  have : (I ⊔ O) ⊓ (e I' ⊓ I' ⊔ I) ≤ I := by
    rw [sup_inf_assoc_of_le O le_sup_right]
    exact sup_le le_rfl ((le_inf (le_inf ((cut p₂).trans' (by order)) ((cut p₃).trans' (by order))) inf_le_left).trans (zero.trans_le bot_le))
  rw [b.isCompl.sup_eq_top, top_inf_eq] at this
  exact p₁.trans (sup_le (le_sup_of_le_right (le_sup_left.trans this)) (le_sup_of_le_left inf_le_right))

theorem exists_cover (small : 3 * r ≤ rk A) {c : β → SitedFieldEmbedding L Ω} (a : ∀ b, Agree K (c b) σ) (s : Finset β)
    (all : ∀ (Ω' : Lin) [Tensor Ω'] (j : SitedFieldEmbedding Ω Ω') (τ : SitedFieldEmbedding L Ω'), Agree K τ (j.comp σ) → ∃ b ∈ s, dist (j (c b A)) (τ A) ≤ r) :
    ∃ I O, Ball S (e A) A (3 * r) I O ∧ s.sup (c · I) = ⊤ := by
  obtain ⟨I, O, I₁, O₁, k, b, b₁, i, o, l⟩ := h.exists_inclusion pos small
  obtain ⟨I₀, O₀, b₀, p⟩ := h.exists_ball (r := r / 3) (by positivity) (by linarith)
  refine ⟨I, O, b, by_contra fun n => ?_⟩
  obtain ⟨Ω', _, j, τ, same, H⟩ := e.specialise σ n fun o => sup_induction even_bot (fun _ u _ v => ((e.thin σ o o).even u v).1) fun t _ => by
    have v := e.even h.off b.inner le_rfl (.inr rfl) b.left.1.1 o
    exact ⟨(c t).on v.1, by simp only [← a t (e.mem o), ← Lax.map_pow, ← Hom.map_inf, Emb.rk_eq, v.2]⟩
  obtain ⟨t, m, near⟩ := all Ω' j τ same
  have far := H i ((c t).on o) (by
    rw [← a t (e.mem i)]; exact ((c t).mono l).trans ((Hom.map_sup ..).trans_le (sup_le_sup_left (le_sup (f := (c · I)) m) _)))
  simp only [SitedFieldEmbedding.map_perm, Emb.le_iff] at far
  have := (b₁.emb (j.comp (c t))).isCompl.1 ((h.triangle (σ := j.comp (c t)) (fun _ _ _ _ => rfl) b₀ b₁).2 (by rw [dist_self]; linarith))
    (((h.triangle (σ := j.comp (c t)) (τ := τ) (fun _ _ _ k => by simp [same k, a t k]) b₀ b₁).2 (by rw [SitedFieldEmbedding.comp_apply]; linarith)).trans far)
  exact p.not_ge (by simpa using rk_mono this)

end Imitation.Mixed
end GaussianFoundations.Motives.Recurrence
end
end

-- Motives/Recurrence/Roots.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Recurrence
open Galois Lin.Sub Filter Topology MeasureTheory Metric Set Integers.Criterion
variable {L Ω Ω' : Lin} [Tensor L] [Tensor Ω] [Tensor Ω'] [Complete L] [Complete Ω] [Complete Ω'] {K : SubField L} {S W : Set Site}
  {A : L.Sub Unit} {T : Type} [MetricSpace T] [CompactSpace T] [MeasurableSpace T] [BorelSpace T] {f : T → Ω.Sub Unit} {ε : ℝ}

omit [CompactSpace T] in
theorem exists_cell (μ : Measure T) [IsFiniteMeasure μ] (t : T) {r : ℝ} (l : r < ε) : ∃ V ∈ Label.cells μ, closedBall t r ⊆ V ∧ V ⊆ ball t ε := by
  obtain ⟨s, m, z⟩ := exists_null_frontier_thickening μ {t} l
  exact ⟨ball t s, ⟨measurableSet_ball, by simpa using z⟩, closedBall_subset_ball m.1, ball_subset_ball m.2.le⟩

theorem exists_rounding [Nonempty T] (μ : Measure T) [IsFiniteMeasure μ] (e : 0 < ε) :
    ∃ C : SimpleFunc T T, (∀ V, C ⁻¹' V ∈ Label.cells μ) ∧ ∀ t, dist t (C t) < ε := by
  classical
  have a := Label.isSetAlgebra_cells μ
  have const (t : T) V : SimpleFunc.const T t ⁻¹' V ∈ Label.cells μ := by
    show (fun _ => t) ⁻¹' V ∈ _
    rw [preimage_const]; split; exacts [a.univ_mem, a.empty_mem]
  obtain ⟨s, -, fin, cover⟩ := finite_cover_balls_of_compact (isCompact_univ (X := T)) (half_pos e)
  suffices ∃ C : SimpleFunc T T, (∀ V, C ⁻¹' V ∈ Label.cells μ) ∧ ∀ t ∈ ⋃ x ∈ s, ball x (ε / 2), dist t (C t) < ε from
    this.imp fun _ h => ⟨h.1, fun t => h.2 t (cover trivial)⟩
  clear cover
  induction s, fin using Set.Finite.induction_on with
  | empty => exact ⟨_, const (Classical.arbitrary T), by simp⟩
  | @insert x s _ _ ih =>
    obtain ⟨C, c, near⟩ := ih
    obtain ⟨V, v, l, l'⟩ := exists_cell μ x (half_lt_self e)
    refine ⟨.piecewise V v.1 (.const T x) C, fun U => ?_, fun t m => ?_⟩
    · rw [SimpleFunc.coe_piecewise, piecewise_preimage]; exact a.union_mem (a.inter_mem (const x U) v) (a.sdiff_mem (c U) v)
    rw [SimpleFunc.piecewise_apply]; rw [biUnion_insert] at m; split
    exacts [l' ‹_›, near t (m.resolve_left fun m => ‹t ∉ V› (l (ball_subset_closedBall m)))]

theorem isRoots_of_labels (Λ : Power Ω Ω') [Λ.Termwise] {K : SubField Ω} {B} (b : K B) (c : Continuous f) (off : ∀ t, On Sᶜ (f t))
    (r : ∀ t t', rk (f t) = rk (f t')) (v : ℕ → Label Ω T) (o : ∀ n, (v n).In (On S))
    (lim : Tendsto (fun n => dist ((v n).integral f) B) (hyperfilter ℕ) (𝓝 0))
    (full : ∀ t, ∀ ε > 0, ∃ c > 0, ∀ᶠ n in hyperfilter ℕ, c ≤ rk (v n (closedBall t ε))) : (star Λ K).IsRoots (range fun t => diag Λ (f t)) := by
  obtain ⟨μ, -, t⟩ := isCompact_univ.ultrafilter_le_nhds ((hyperfilter ℕ).map (β := ProbabilityMeasure T) fun n => ⟨(v n).law, (v n).prob⟩) (by simp)
  obtain ⟨u, law, cell⟩ := Label.exists_of_algebra μ.toMeasure (Label.isSetAlgebra_cells μ.toMeasure) (Label.generate_cells _) (fun V => Λ.lim (v · V))
    (fun V h W k => by simp [Label.union _ h.1 k.1]) fun V h => tendsto_nhds_unique ((Λ.tendsto_rk _).congr fun n => (v n).rk_eq h.1)
      ((ENNReal.tendsto_toReal (by simp)).comp (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' t h.2))
  have on : u.In (On S) := u.in_of_generators (Label.generate_cells μ.toMeasure) (On.closed S) fun V h => by
    rw [cell V h, cell _ ((Label.isSetAlgebra_cells _).compl_mem h)]; constructor <;> exact Λ.on_lim trivial (.of_forall fun n => o n _)
  have c' := (diag Λ).continuous.comp c
  have int := Label.hasIntegral_of_continuous c' on fun t => (diag Λ).on (off t)
  refine ⟨⟨u, ⟨fun U op ⟨t, m⟩ z => ?_⟩⟩, _, c', by simpa, .of_hasIntegral on (fun t => (diag Λ).on (off t)) int ?_, rfl⟩
  · obtain ⟨ε, e, l⟩ := Metric.isOpen_iff.1 op t m
    obtain ⟨V, h, sub, sub'⟩ := exists_cell μ.toMeasure t (half_lt_self e)
    obtain ⟨c, p, k⟩ := full t _ (half_pos e)
    have := ge_of_tendsto (Λ.tendsto_rk (v · V)) (k.mono fun n k => k.trans (rk_mono ((v n).mono h.1 sub)))
    rw [← cell V h, (u.eq_bot_iff h.1).2 (measure_mono_null (sub'.trans l) z), rk_bot] at this; linarith
  suffices u.integral _ = Λ.lim fun n => (v n).integral f from (this.trans (Λ.lim_eq_iff.2 lim)).symm ▸ star_lim Λ fun _ => b
  refine eq_of_forall_dist_le fun ε e => ?_
  have := u.nonempty
  obtain ⟨C, cells, near⟩ : ∃ C : SimpleFunc T T, (∀ V, C ⁻¹' V ∈ Label.cells μ.toMeasure) ∧ ∀ t, dist (f t) (f (C t)) < ε / 2 :=
    have ⟨δ, d, k⟩ := Metric.uniformContinuous_iff.1 (CompactSpace.uniformContinuous_of_continuous c) _ (half_pos e)
    (exists_rounding _ d).imp fun _ h => ⟨h.1, fun t => k (h.2 t)⟩
  have close {Ω : Lin} [Tensor Ω] [Complete Ω] {u : Label Ω T} {f : T → Ω.Sub Unit} (h : u.Integrand f) (l : ∀ t, dist (f t) (f (C t)) < ε / 2) :
      dist (u.integral f) (C.range.sup fun t => f t ⊓ u (C ⁻¹' {t})) ≤ ε / 2 := by
    classical
    have i : u.HasIntegral (fun t => C.range.sup fun s => f s ⊓ if t ∈ C ⁻¹' {s} then ⊤ else ⊥) (C.range.sup fun t => f t ⊓ u (C ⁻¹' {t})) := by
      induction C.range using Finset.cons_induction with
      | empty => exact .bot
      | cons t s _ i => simpa using ((Label.hasIntegral_const (h.apart t)).inf (u.hasIntegral_event (C.measurableSet_fiber t))).sup i
    rw [Label.HasIntegral.dist_eq ⟨h, rfl⟩ (i.congr (B := fun t => f (C t)) fun t => le_antisymm (Finset.sup_le fun s _ => by split <;> simp_all)
      (Finset.le_sup_of_le (C.mem_range_self t) (by simp)))]
    simpa using integral_mono_of_nonneg (μ := u.law) (.of_forall fun _ => dist_nonneg) (integrable_const _) (.of_forall fun t => (l t).le)
  refine (dist_triangle_right _ _ (Λ.lim fun n => C.range.sup fun t => f t ⊓ v n (C ⁻¹' {t}))).trans ((add_le_add ?_ ?_).trans_eq (add_halves ε))
  · simpa [cell _ (cells _), diag_apply] using close int.1 (by simpa)
  · exact le_of_tendsto' (Λ.tendsto_dist ..) fun n => close (Label.hasIntegral_of_continuous c (o n) off).1 near

theorem Imitation.Mixed.isRoots {e : Imitation K S} (h : e.Mixed W A) (pos : 0 < rk A) (Λ : Power Ω Ω') [Λ.Termwise] {β : Type*} {σ : SitedFieldEmbedding L Ω}
    {c : β → SitedFieldEmbedding L Ω} (a : ∀ b, Agree K (c b) σ) {x : β → T} (dense : DenseRange x) (iso : Isometry f) (eq : ∀ b, f (x b) = c b A)
    (all : ∀ (Ω' : Lin) [Tensor Ω'] (j : SitedFieldEmbedding Ω Ω') (τ : SitedFieldEmbedding L Ω'), Agree K τ (j.comp σ) → ∀ ε > 0, ∃ b, dist (j (c b A)) (τ A) < ε)
    {K' : SubField Ω} (k : K' (σ (e A))) : (star Λ K').IsRoots (range fun t => diag Λ (f t)) := by
  have off t : On Sᶜ (f t) := dense.induction_on t ((On.closed _ _).preimage iso.continuous) fun b => eq b ▸ (c b).on h.off
  have rank t : rk (f t) = rk A := dense.induction_on t (isClosed_eq (continuous_rk.comp iso.continuous) continuous_const) (by simp [eq])
  have label r (m : r ∈ Ioo 0 (rk A / 3)) : ∃ v : Label Ω T, v.In (On S) ∧ dist (v.integral f) (σ (e A)) ≤ 12 * r ∧
      ∀ b {ρ I O}, Ball S (e A) A ρ I O → 3 * r ≤ ρ → v (closedBall (x b) (4 * ρ))ᶜ ≤ c b O := by
    obtain ⟨s, net⟩ := isCompact_univ.elim_finite_subcover (fun b => ball (x b) (r / 2)) (fun _ => isOpen_ball)
      fun t _ => mem_iUnion.2 (dense.exists_dist_lt t (half_pos m.1))
    obtain ⟨I, O, b, top⟩ := h.exists_cover m.1 (by linarith [m.2]) a s fun Ω' _ j τ same => by
      obtain ⟨b, l⟩ := all Ω' j τ same _ (half_pos m.1)
      obtain ⟨b', m, l'⟩ := mem_iUnion₂.1 (net (mem_univ (x b)))
      rw [mem_ball', ← iso.dist_eq, eq, eq, ← j.dist_eq] at l'
      exact ⟨b', m, by linarith [dist_triangle (j (c b' A)) (j (c b A)) (τ A)]⟩
    have ball t : Ball S (σ (e A)) (c t A) (3 * r) (c t I) (c t O) := a t (e.mem h.off) ▸ b.emb (c t)
    obtain ⟨Q, -, q, sup, sum, -⟩ := Ball.exists_partition ball (e.thin σ h.off h.off) (fun t => (c t).on h.off) s
    let _ : MeasurableSpace s := ⊤
    replace sum : ∑ t : s, rk (Q t) = 1 := by rw [s.sum_coe_sort fun t => rk (Q t), sum, top]; simp
    obtain ⟨u, single⟩ := Label.exists_of_finite (fun t : s => Q t) ((s.sup_attach Q).trans (sup.trans top)) sum
    have on : u.In (On S) := Label.in_of_finite fun t => single t ▸ (q t).2.1
    have int := (Label.hasIntegral_map (f := fun t : s => x t) .of_discrete iso.continuous.stronglyMeasurable fun t V => (On.indep_compl (on V) (off t)).symm).2
      (Label.hasIntegral_finite fun t V => (On.indep_compl (on V) (off _)).symm)
    refine ⟨_, on.map (f := fun t : s => x t) (k := .of_discrete), ?_, fun t ρ I' O' b' l => ?_⟩
    · suffices exc (Finset.univ.sup fun t : s => f (x t) ⊓ (u {t}).pow Unit) (σ (e A)) ≤ ∑ t : s, 2 * (3 * r) * rk (Q t) by
        rw [← Finset.mul_sum, sum] at this
        rw [int.eq, dist_eq_two_mul_excess, int.rk_eq]; simp only [rank, integral_const, probReal_univ, one_smul, σ.rk_eq, e.rk_eq h.off]; linarith
      refine (excess_mono₃ le_rfl (Finset.sup_le fun _ _ => inf_le_left)).trans
        ((exc_finsetSup_le_sum _ _ fun t : s => σ (e A) ⊓ Q t).trans (Finset.sum_le_sum fun t _ => (excess_le_dist₂ ..).trans ?_))
      simpa [eq, single, dist_comm] using (ball t).near (q t).2 ⟨(q t).2.1, rk_inf_pow (On.indep_compl (q t).2.1 ((c t).on h.off)).symm⟩ (q t).1
    have le (V : Set s) : (∀ i ∈ V, Q i ≤ c t O') → u V ≤ c t O' := by
      induction V, V.toFinite using Set.Finite.induction_on with
      | empty => simp
      | insert _ _ i => rw [forall_mem_insert, insert_eq, u.union .of_discrete .of_discrete, single]; exact fun h => sup_le h.1 (i h.2)
    rw [Label.map_apply _ measurableSet_closedBall.compl]
    exact le _ fun i m => (q i).1.trans ((h.triangle (fun _ _ _ k => (a i k).trans (a t k).symm) b b').1 (by
      rw [← eq, ← eq, iso.dist_eq]; linarith [not_le.1 (mt mem_closedBall.2 m)]))
  obtain ⟨r, -, mem, lim⟩ := exists_seq_strictAnti_tendsto' (show 0 < rk A / 3 by positivity)
  replace lim (c : ℝ) := mul_zero c ▸ (lim.mono_left Nat.hyperfilter_le_atTop).const_mul c
  choose v on near far using fun n => label _ (mem n)
  refine isRoots_of_labels Λ k iso.continuous off (by simp [rank]) v on (squeeze_zero (fun _ => dist_nonneg) near (lim _)) fun t ε p => ?_
  obtain ⟨ρ, p, small, l⟩ := ((eventually_le_nhds pos).and (eventually_le_nhds (show 0 < ε / 5 by positivity))).exists_gt
  obtain ⟨b, d⟩ := dense.exists_dist_lt t p
  obtain ⟨I, O, ball, i⟩ := h.exists_ball p small
  refine ⟨_, i, ((lim 3).eventually_le_const p).mono fun n k => le_trans ?_
    (rk_mono ((v n).mono measurableSet_closedBall (closedBall_subset_closedBall' (x := x b) (ε₁ := 4 * ρ) (by rw [dist_comm]; linarith))))⟩
  have one {L : Lin} [Tensor L] {I O : L.Sub Unit} (c : IsCompl I O) : rk I + rk O = 1 := by simp [← rk_sup_add_inf, c.sup_eq_top, c.inf_eq_bot]
  linarith [rk_mono (far n b ball k), (c b).rk_eq O, one ball.isCompl, one ((v n).isCompl (measurableSet_closedBall (x := x b) (ε := 4 * ρ)))]

omit [Complete L] in
theorem exists_all_conjugates (h : ∀ ε > 0, ∀ {Ω : Lin} [Tensor Ω] (σ : ℕ → SitedFieldEmbedding L Ω), (∀ a b, Agree K (σ a) (σ b)) →
    ∃ a b, a ≠ b ∧ dist (σ a A) (σ b A) < ε) : ∃ (Ω : Lin) (_ : Tensor Ω) (_ : Complete Ω) (i : SitedFieldEmbedding L Ω),
      ∀ (Ω' : Lin) [Tensor Ω'] (j : SitedFieldEmbedding Ω Ω') (τ : SitedFieldEmbedding L Ω'), Agree K τ (j.comp i) → ∀ ε > 0, ∃ σ, Agree K σ i ∧ dist (j (σ A)) (τ A) < ε := by
  let F := {s : Set (ℕ × ℕ) | ∃ (Ω : Lin) (_ : Tensor Ω) (σ : ℕ × ℕ → SitedFieldEmbedding L Ω), (∀ p q, Agree K (σ p) (σ q)) ∧
    s.Pairwise fun p q => p.1 = q.1 → 1 / (p.1 + 1 : ℝ) ≤ dist (σ p A) (σ q A)}
  have fin : Order.IsOfFiniteCharacter F := fun s => ⟨fun ⟨Ω, _, σ, a, d⟩ t l _ => ⟨Ω, _, σ, a, d.mono l⟩, fun h => by
    choose Ω _ σ a d using fun n : ℕ => h (s ∩ Iic (n, n)) inter_subset_left ((finite_Iic _).inter_of_right s)
    obtain ⟨Ω', _, Λ, _⟩ := Ultra.exists_tensor (hyperfilter ℕ) Ω
    refine ⟨Ω', inferInstance, fun p => ⟨Λ.limEmb (fun n => (σ n p).toEmb) fun _ => trivial, by simp⟩,
      fun p q _ _ _ k => Λ.lim_congr (.of_forall fun n => a n p q k), fun p m q m' ne e => ge_of_tendsto (Λ.tendsto_dist ..) ?_⟩
    filter_upwards [(tendsto_atTop_diagonal.mono_left Nat.hyperfilter_le_atTop).eventually_ge_atTop (p ⊔ q)] with n l
    exact d n ⟨m, le_sup_left.trans l⟩ ⟨m', le_sup_right.trans l⟩ ne e⟩
  obtain ⟨s, -, ⟨Ω₀, _, σ, a, d⟩, max⟩ := fin.exists_maximal (x := ∅) ⟨L, _, fun _ => .id L, fun _ _ _ _ _ _ => rfl, by simp⟩
  obtain ⟨Ω, _, _, ⟨i⟩⟩ := exists_complete Ω₀
  refine ⟨Ω, _, ‹_›, i.comp (σ 0), fun Ω' _ j τ same ε e => ?_⟩
  obtain ⟨k, small⟩ := exists_nat_one_div_lt e
  obtain ⟨n, new⟩ : ∃ n, (k, n) ∉ s := by
    obtain ⟨m, n, ne, l⟩ := h (1 / (k + 1)) (by positivity) (fun n => σ (k, n)) fun _ _ => a _ _
    by_contra! all; exact l.not_ge (d (all m) (all n) (by simpa) rfl)
  by_contra! far
  replace far p := small.le.trans (far (i.comp (σ p)) fun _ _ _ k => congrArg (i ·) (a p 0 k))
  refine new (@max (insert (k, n) s) ⟨Ω', _, fun p => if p = (k, n) then τ else j.comp (i.comp (σ p)), fun p q _ _ X x => ?_, fun p m q m' ne e => ?_⟩
    (subset_insert ..) _ (mem_insert ..))
  · dsimp only; split_ifs <;> simp [same x, a p 0 x, a q 0 x]
  dsimp only; split_ifs with u v v
  exacts [(ne (u.trans v.symm)).elim, by rw [u, dist_comm]; exact far q, by rw [e, v]; exact far p, by simpa using d (m.resolve_left u) (m'.resolve_left v) ne e]

theorem exists_adjoin (K : SubField L) (A : L.Sub Unit) : ∃ (M : Lin) (_ : Tensor M) (_ : Complete M) (i : SitedFieldEmbedding M L) (A' : M.Sub Unit),
    i A' = A ∧ i.range = K ⊔ .single A ∧ K.preimage i ⊔ .single A' = ⊤ := by
  set F := K ⊔ .single A
  obtain ⟨A', e⟩ := F.exists_incl (SubField.sup_right (SubField.single_self A))
  refine ⟨_, _, inferInstance, F.incl, A', e, F.range_incl, top_unique fun _ _ X _ => (SubField.preimage_image F.incl).le ?_⟩
  refine SubField.mono (F := F) (F' := .image F.incl _) (sup_le ?_ (SubField.single_le.2 ⟨A', SubField.sup_right (by simp), e⟩)) (F.incl_mem X)
  intro ι _ X k
  obtain ⟨Y, rfl⟩ := F.exists_incl (SubField.sup_left k)
  exact ⟨Y, SubField.sup_left k, rfl⟩

omit [Complete Ω'] in
theorem hasPackings_star (Λ : Power Ω Ω') [Λ.Termwise] {K : SubField Ω} (p : K.HasPackings) : (star Λ K).HasPackings :=
  (p.image (diag Λ)).mono ((SubField.gc _ _ _).2 (preimage_star Λ).ge)

theorem exists_compact {β : Type*} {α : Type} [MetricSpace α] [CompleteSpace α] (c : β → α)
    (h : ∀ ε > 0, ∀ u : ℕ → β, ∃ a b, a ≠ b ∧ dist (c (u a)) (c (u b)) < ε) :
    ∃ (T : Type) (_ : MetricSpace T) (_ : CompactSpace T) (f : T → α) (x : β → T), Isometry f ∧ DenseRange x ∧ ∀ b, f (x b) = c b := by
  have bounded : TotallyBounded (range c) := Metric.totallyBounded_iff.2 fun ε p => by
    by_contra! no
    obtain ⟨u, -, far⟩ := exists_seq_of_forall_finset_exists (fun _ => True) (fun a b => ε ≤ dist (c a) (c b)) fun s _ => by
      obtain ⟨_, ⟨b, rfl⟩, n⟩ := not_subset.1 (no _ (s.finite_toSet.image c))
      exact ⟨b, trivial, fun a m => not_lt.1 fun l => n (mem_iUnion₂.2 ⟨_, ⟨a, m, rfl⟩, mem_ball'.2 l⟩)⟩
    obtain ⟨a, b, ne, l⟩ := h ε p u
    exact l.not_ge (ne.lt_or_gt.elim (far a b) fun l => (far b a l).trans_eq (dist_comm ..))
  exact ⟨closure (range c), inferInstance, isCompact_iff_compactSpace.1 (bounded.closure.isCompact_of_isClosed isClosed_closure), Subtype.val,
    fun b => ⟨c b, subset_closure ⟨b, rfl⟩⟩, isometry_subtype_coe, Subtype.dense_iff.2 (by rw [← range_comp]; rfl), fun _ => rfl⟩

theorem exists_galois (rich : K.Rich) (gen : K ⊔ .single A = ⊤) (pos : 0 < rk A) (sep : Interpolates K A 1 1)
    (near : ∀ η > 0, ∃ π > 0, Interpolates K A η π) :
    ∃ (Ω : Lin) (_ : Tensor Ω) (_ : Complete Ω) (i : SitedFieldEmbedding L Ω) (N : SubField Ω), IsGaloisExt (K.image i) N ∧ i.range ≤ N := by
  obtain ⟨W, cW, a⟩ := exists_on A
  obtain ⟨δ, -, mem, lim⟩ := exists_seq_strictAnti_tendsto' (show (0 : ℝ) < 1 / 4 by simp)
  replace lim := mul_zero (10 : ℝ) ▸ (lim.mono_left Nat.hyperfilter_le_atTop).const_mul 10
  choose G B f using fun n => exists_frame rich cW a pos near (mem n).1 (mem n).2.le
  obtain ⟨S, d, cS, o⟩ := On.exists_countable_family fun n => (f n).on
  rw [subset_compl_iff_disjoint_right] at d
  obtain ⟨L', _, _, Λ, _⟩ := exists_power L
  obtain ⟨M, _, _, i, A', ea, range, gen'⟩ := exists_adjoin (star Λ K) (diag Λ A)
  obtain ⟨e, eb⟩ := exists_imitation Λ f lim rich.1 cS d o a cW i ea (range ▸ le_sup_left) gen'
  have mixes {η π} (h : Interpolates K A η π) : Mixes S W (e A') A' η π := by
    simpa [← ea, ← eb, Mixes, Term.total, Term.eval_map] using h.mixes Λ f lim rich.1 cS d o a
  have h : e.Mixed W A' := ⟨cW, d, i.on_iff.1 (ea ▸ (diag Λ).on a), mixes sep, fun η p => (near η p).imp fun _ => .imp_right mixes⟩
  obtain ⟨k, ek⟩ := i.exists_lift (diag Λ) fun _ _ X => gen.ge.trans (c := i.range.preimage (diag Λ))
    (sup_le (fun _ _ _ k => range.ge (SubField.sup_left (star_lim Λ fun _ => k))) (SubField.single_le.2 ⟨A', trivial, ea⟩)) trivial
  have lift {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] (Γ : Power Ω Ω') [Γ.Termwise] : ∃ c : SitedFieldEmbedding L Ω → SitedFieldEmbedding M Ω', (∀ σ, c σ A' = diag Γ (σ A)) ∧
      (∀ {σ τ}, Agree K σ τ → Agree ((star Λ K).preimage i) (c σ) (c τ)) ∧ ∀ σ, (c σ).comp k = (diag Γ).comp σ ∧ star Γ (K.image σ) (c σ (e A')) := by
    choose c q using exists_termwise Λ Γ
    refine ⟨fun σ => (c σ).comp i, by simp [ea, diag_apply, q], fun a _ _ X k => ?_, fun σ => ⟨SitedFieldEmbedding.ext (by simp [ek, diag_apply, q]), ?_⟩⟩
    · obtain ⟨x, k, e⟩ := (star_apply Λ).1 k; simp [← e, q, a (k _)]
    · rw [SitedFieldEmbedding.comp_apply, eb, q]; exact star_lim Γ fun n => ⟨_, (f n).mem, rfl⟩
  replace pos : 0 < rk A' := by rwa [← i.rk_eq, ea, Emb.rk_eq]
  have bound ε (p : ε > 0) {Ω : Lin} [Tensor Ω] (σ : ℕ → SitedFieldEmbedding L Ω) (a : ∀ a b, Agree K (σ a) (σ b)) : ∃ a b, a ≠ b ∧ dist (σ a A) (σ b A) < ε := by
    obtain ⟨r, p, small, l⟩ := ((eventually_le_nhds pos).and (eventually_lt_nhds (show 0 < ε / 4 by positivity))).exists_gt
    obtain ⟨_, _, _, Γ, _⟩ := exists_power Ω
    obtain ⟨c, val, same, -⟩ := lift Γ
    obtain ⟨n, bound⟩ := h.exists_bound p small
    obtain ⟨b, -, a, lt, d⟩ := bound (fun n => c (σ n)) fun _ _ => same (a _ _)
    exact ⟨a, b, lt.ne, by simp [val] at d; linarith⟩
  obtain ⟨Ω, _, _, σ, all⟩ := exists_all_conjugates bound
  obtain ⟨Ω₁, _, _, Γ, _⟩ := exists_power Ω
  obtain ⟨Ω₂, _, _, Δ, _⟩ := exists_power Ω₁
  obtain ⟨c, val, same, rest⟩ := lift Γ
  obtain ⟨T, _, _, u, x, iso, dense, eq⟩ := exists_compact (fun τ : {τ // Agree K τ σ} => τ.1 A) fun ε p τ =>
    bound ε p (fun n => (τ n).1) fun a b _ _ _ k => ((τ a).2 k).trans ((τ b).2 k).symm
  borelize T
  have roots := h.isRoots pos Δ (c := fun τ : {τ // Agree K τ σ} => c τ.1) (fun τ => same τ.2) (f := fun t => diag Γ (u t)) dense
    (Isometry.of_dist_eq fun a b => by rw [Emb.dist_eq, iso.dist_eq]) (by simp [eq, val]) (fun Ω' _ j τ a ε p => by
      obtain ⟨ρ, b, l⟩ := all Ω' (j.comp (diag Γ)) (τ.comp k) (fun _ _ X x => (a (X := k X) (show star Λ K _ from ek X ▸ star_lim Λ fun _ => x)).trans
        (congrArg (fun σ : SitedFieldEmbedding L Ω₁ => j (σ X)) (rest σ).1)) ε p
      exact ⟨⟨ρ, b⟩, by rwa [val, i.eq_iff.1 (ea.trans (ek A).symm)]⟩) (rest σ).2
  have gal := isGaloisExt_of_roots ((diag Δ).comp (diag Γ)) (hasPackings_star Δ (hasPackings_star Γ (rich.1.image σ)))
    (fun _ : Unit => u) fun _ => roots
  rw [show SubField.preimage ((diag Δ).comp (diag Γ)) (star Δ (star Γ (K.image σ))) = K.image σ by
    apply SubField.ext; intro _ _ _; rw [SubField.preimage_apply, SitedFieldEmbedding.comp_apply, ← SubField.preimage_apply, preimage_star, ← SubField.preimage_apply, preimage_star]] at gal
  exact ⟨Ω, _, ‹_›, σ, _, gal, (SubField.gc _ _ _).2 (gen.ge.trans (sup_le (fun _ _ X k => SubField.sup_left ⟨X, k, rfl⟩) (SubField.single_le.2
    (SubField.sup_right (SubField.mem_iSup () (SubField.mem_iSup (x ⟨σ, fun _ _ _ _ => rfl⟩) (by simp [eq])))))))⟩

end GaussianFoundations.Motives.Recurrence
end
end

-- Integers/ThetaCodeExistence.lean
section
noncomputable section
namespace GaussianFoundations.Integers
open Lin.Sub Filter Topology Galois Set
variable {L : Lin} [World L] {Z : Flow} {π : Primes Z}

private theorem shift {d : PrimeDivisors L π.P} {B : Z → L.Sub Unit} (l : Orbits.Lipschitz d B) (z : Z) : Orbits.Lipschitz d fun u => B (z * u) := by
  obtain ⟨b, ⟨C, h⟩, C', k⟩ := l
  refine ⟨fun _ => b _, ⟨C * Z.exp z, fun u => by simpa [mul_assoc] using h (z * u)⟩, C' / Z.exp z, fun h p =>
    (k _ (div_pos p (Z.exp_pos z))).mono fun p k u j l => ?_⟩
  have := (Z.exp_pos z).ne'
  convert k (z * u) j l using 1
  · simp only [Z.exp_mul, mul_assoc z]; congr 2; field_simp
  · ring

theorem exists_invariant [Finite Z.ker] (c : Code L π) (lip : c.Lipschitz) : ∃ B : ℝ → L.Sub Unit, UniformContinuous B ∧
    Orbits.Lipschitz c.toPrimeDivisors (fun z => B (Z.pos z)) ∧ B 1 ≠ B 0 := by
  obtain ⟨ρ, act⟩ := exists_acts c.uniformContinuous.continuous (.id _) fun u => mem_symmetries fun _ g z _ n => c.rk_translate g z n u
  have comap {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) X (x : fieldOf c.A X) (h : Orbits.Lipschitz c.toPrimeDivisors (ρ · X)) :
      Orbits.Lipschitz c.toPrimeDivisors (ρ · (X.comap f)) := by
    simpa [x] using h.comap f fun z => (ρ z).map_comap f x ▸ (ρ z).rk_eq (Class.comap _ x)
  let P := (fieldOf c.A).sep (fun X => Orbits.Lipschitz c.toPrimeDivisors (ρ · X)) (by intros; simpa using Orbits.Lipschitz.const Neutral.top)
    (fun X Y x y h k => by
      rw [show X ⊓ Y = (X.prod Y).comap (.pair 1 1) by apply GaussianFoundations.Lin.Sub.ext; intro; simp]; exact comap _ _ (Class.prod _ x y) (by simpa [x, y] using h.prod k))
    (fun f X x h => by simpa [x] using h.map f fun z => (ρ z).map_map f x ▸ (ρ z).rk_eq (Class.map _ x)) comap
  have dense : (fieldOf c.A).toClass ≤ P.closure := (fieldOf_toClass _).trans_le (Class.closure_mono (Class.adjoin_le.2
    ⟨fun _ _ X n => ⟨ρ.constants_le n, by simpa [n] using Orbits.Lipschitz.const n⟩,
      fun ⟨g, z⟩ => ⟨by simp, by simpa [PartialFieldEmb.map_perm, act] using (shift lip.family z).perm g⟩⟩))
  have := Fintype.ofFinite Z.ker
  by_contra! h
  have unit (X : L.Sub Unit) (m : ρ.fixed X) : ρ (Z.real 1) X = X := by
    obtain ⟨Y, y, lim⟩ := Class.closure_iff_seq.1 (dense (ρ.fixed_le m))
    let B n := Finset.univ.sup fun g : Z.ker => ρ g (Y n)
    have b n : P (B n) := P.finsetSup fun g _ => ⟨ρ.mem _ (y n).1, by simpa [(y n).1] using shift (y n).2 g⟩
    have fixed n : ρ.fixed (B n) := ρ.fixed_apply.2 ⟨(b n).1, fun k p => eq_of_le_of_rk_le (by
      rw [PHom.map_finsetSup _ fun _ _ => ρ.mem _ (y n).1]
      exact Finset.sup_le fun g _ => Finset.le_sup_of_le (Finset.mem_univ (g * ⟨k, p⟩)) (by simp [(y n).1])) ((ρ k).rk_eq (b n).1).ge⟩
    have : Tendsto B atTop (𝓝 (Finset.univ.sup fun _ : Z.ker => X)) := .finset_sup_nhds_apply fun g _ => by
      simpa only [(ρ.fixed_apply.1 m).2 g g.2] using ((ρ g).tendsto_iff (.of_forall fun n => (y n).1) (ρ.fixed_le m)).2 lim
    rw [Finset.sup_const Finset.univ_nonempty] at this
    refine ((agree (ρ (Z.real 1)) ((SitedFieldEmbedding.id L).toPartialFieldEmb ⊤)).closed.of_tendsto this (.of_forall fun n => ⟨⟨(b n).1, trivial⟩, ?_⟩)).2
    simpa [(b n).1] using h (fun t => ρ (Z.real t) (B n)) ((ρ.uniformContinuous (b n).1).comp Z.isometry_real.uniformContinuous)
      (funext (ρ.apply_of_fixed · (fixed n)) ▸ (b n).2)
  obtain ⟨g, k⟩ := ρ.action.conjugate (SubField.incl _).toPoint (ρ (Z.real 1)).toSitedFieldEmbedding.toPoint fun _ _ _ m => by
    obtain ⟨m, fix⟩ := ρ.fixed_apply.1 (ρ.fixed_action.le m)
    obtain ⟨Y, y, e⟩ := ρ.exists_unit m
    exact (e _).1 (unit Y (ρ.fixed_apply.2 ⟨y, fun g p => (e g).2 (fix g p)⟩))
  have := k (SubField.toLin _ (c.A 1))
  simp [Acts.incl_action, act] at this
  simpa [Z.mem_ker.1 g.2] using c.pos_eq this

variable [ChargedBitModelsWithSwapsExist]

instance : PrimeNumbers where
  out f c s := by
    obtain ⟨L, _, 𝓜, C, H, -⟩ := ChargedBitModelsWithSwapsExist.out ℚ
    obtain ⟨-, -, -, -, Z, q, -⟩ := GaussianFoundations.Theta.exists_code_rat 𝓜 H
    convert ((GaussianFoundations.Theta.primes q GaussianFoundations.Theta.ratPrimes).equidistributed (f ∘ Z.pos) (c.comp Z.continuous_pos)
      (.of_support_subset_isCompact (Z.isCompact_preimage_pos s) fun _ m => subset_tsupport f m)).comp Probe.tendsto_real using 2
    · simp only [Function.comp, Flow.exp, Z.pos_mul, GaussianFoundations.Theta.pos_ratPrimes]; simp [Real.exp_log (prime_pos _), sub_eq_add_neg]
    · rw [← Z.measurePreserving_pos.map_eq]; exact MeasureTheory.integral_map Z.measurable_pos.aemeasurable c.aestronglyMeasurable

theorem exists_level {N : ℕ} (n : N ≠ 0) : ∃ (L : Lin) (_ : World L) (_ : Large L) (Θ : Theta L) (Z : Flow) (q : Ideles.Onto ℚ Z)
    (c : Code L (GaussianFoundations.Theta.primes q GaussianFoundations.Theta.ratPrimes)), c.toPrimeDivisors = Θ.primes ∧ Z.Lie ∧ c.Lipschitz ∧ c.Faithful ∧
      ∀ u, q.map u = 1 → u ∈ Ideles.U ℚ N := by
  obtain ⟨L₀, _, 𝓜, C, H, swaps⟩ := ChargedBitModelsWithSwapsExist.out ℚ
  obtain ⟨_, L, _, Λ, Z, q, c, lie, lip, faithful, -, ker⟩ := GaussianFoundations.Theta.exists_code 𝓜 H n GaussianFoundations.Theta.ratPrimes
  have := GaussianFoundations.Theta.finite_ker q lie
  obtain ⟨L', _, φ, -, large⟩ := GaussianFoundations.Large.exists_large (P := Nat.Primes) c.toPrimeDivisors (Λ.hasSwaps_neutral fun _ => swaps _ fun _ => id)
  obtain ⟨B, u, h, ne⟩ := exists_invariant c lip
  refine ⟨L', _, large, Theta.map ⟨c.toPrimeDivisors, B, u, h.ht_le.imp fun _ k t => by simpa using And.intro (h.bdl (Z.real t)) (k (Z.real t)),
      h.congruent.imp fun _ k h p => (k h p).mono fun p k t j l => ?_, _, _, ne⟩ φ.weak, Z, q,
    ⟨φ.weak.primes c.toPrimeDivisors, fun z => φ.weak (c.A z), fun z => φ.bdl_iff.2 (c.bdl z), φ.isometry.uniformContinuous.comp c.uniformContinuous,
      c.ht_le.imp fun _ h z => (φ.ht_eq (c.bdl z)).trans_le (h z), by simpa only [WeakExt.primes, ← map_smul, WeakExt.distAt_eq] using c.congruent,
      by simpa using c.exists_ne⟩, rfl, lie, by simpa only [Code.Lipschitz, WeakExt.primes, ← map_smul, WeakExt.distAt_eq] using lip,
    fun g p e => faithful g p fun z => φ.eq_iff.1 (e z), ker⟩
  have e := GaussianFoundations.Theta.pos_ratPrimes q p
  dsimp only at e
  simpa only [Z.pos_mul, Z.pos_pow, e, Z.pos_real, Z.exp_real] using k (Z.real t) j l

end GaussianFoundations.Integers
end
end

-- Integers/AbsoluteGalois/Main.lean
section
noncomputable section
namespace GaussianFoundations.Integers.Absolute
open Lin.Sub Filter Topology Galois Places MeasureTheory Set
variable {L L' : Lin} [World L] [World L'] {φ : Ext L L'} {Θ : Theta L} {Y Z : Flow} {ι : Type} [Finite ι] {Ω : SubField L} {X : L.Sub ι}
  {A : L'.Sub ι}

def domain (c : Copy L' L) : SubField L' := ⟨c.dom, c.closed, c.dom_perm⟩
def copyEmb (c : Copy L' L) : PartialFieldEmb (domain c) L := ⟨c.emb, c.map_perm⟩

@[simp] theorem domain_apply (c : Copy L' L) : domain c A ↔ c.dom A := .rfl
@[simp] theorem copyEmb_apply (c : Copy L' L) : copyEmb c A = c A := rfl

theorem theta_mem (h : Θ.field X) : (Θ.map φ.weak).field (φ X) :=
  (fieldOf_le (F := (Θ.map φ.weak).field.preimage φ.toFieldEmbedding)).2 ⟨fun _ _ _ n => Theta.constants_le _ (φ.neutral_iff.2 n), (Θ.map φ.weak).mem⟩ h

variable (φ) in
theorem eventually_mean [Sheaves L] [Places L] [Sheaves L'] [Places L'] (D : PrimeDivisors L Nat.Primes) (p) (A B : L'.Sub ι) :
    ∀ᶠ c : Copy L' L in φ.copies, ∫ v, dist (val v (c A)) (val v (c B)) ∂placesOver D p =
      ∫ v, dist (val v A) (val v B) ∂placesOver (φ.weak.primes D) p := by
  obtain ⟨t, l⟩ := (𝓝[>] (0 : ℝ)).exists_seq_tendsto
  have key (V : L.Div) : ∀ᶠ c : Copy L' L in φ.copies, distAt V (c A) (c B) = distAt (φ.div V) A B := by
    filter_upwards [φ.eventually_dom A, φ.eventually_dom B, φ.eventually_vol (Sum.elim (fun _ : ι ⊕ ι => 0) fun _ : ι => -V)] with c a b h
    simp only [distAt, lenAt, φ.divisorDegree_div, c.emb.rk_eq a, c.emb.rk_eq b]
    rw [← c.emb.map_prod a b, ← c.emb.map_map _ (c.dom.prod a b), h _ (c.dom.map (c.dom.prod a b))]
    congr; ext1 (i | i) <;> simp
  filter_upwards [eventually_countable_forall.2 fun n => key (t n • D.div p)] with c h
  simp only [integral_placesOver]
  refine tendsto_nhds_unique ((tendsto_distAt (D.div_nonneg p) _ _).comp l) (((tendsto_distAt ((φ.weak.primes D).div_nonneg p) A B).comp l).congr ?_)
  simp [h, WeakExt.primes, Ext.weak, φ.divisorDegree_div]

theorem equivariant_act [Theory] [HasCopies L] (N : Cover Θ Z) (m : N.field X) (i : Function.Injective (N.act · X)) : Equivariant Θ (N.act · X) := by
  refine ⟨N.act.continuous m, i, fun {Y} M mem w => ?_⟩
  have le : N.field ≤ N.field ⊓ M.field := fun _ _ B b => N.facts.intermediate (le_inf N.le M.le) inf_le_left b fun g h => by
    rw [N.galExt_apply, @i g 1 (by simpa [m] using h _ _ ⟨N.act.mem 1 m, mem 1⟩), N.act.one_apply b]
  obtain ⟨g, e⟩ := N.galExt.conjugate (N.act (Z.real (Y.pos w))) ((M.act w).restrict (le.trans inf_le_right))
    fun _ _ _ => M.apply_eq N.toAbove (by simp)
  exact ⟨g * Z.real (Y.pos w), by simp [Z.mem_ker.1 g.2], fun z => by simpa [m, mul_assoc] using e (N.act.mem z m)⟩

variable [PrimeNumbers]

theorem act_ext (M : Above (Θ.map φ.weak) Y) (w) (h : Θ.field X) : M.act w (φ X) = φ (Θ.cover.act (Y.toLine w) X) :=
  fieldOf_ext (A := Θ.A) ((M.act w).comp (φ.toFieldEmbedding.toPartialFieldEmb Θ.field) fun _ _ _ m => M.le (theta_mem m)) (φ.toFieldEmbedding.compPartialFieldEmb (Θ.cover.act _)) le_rfl le_rfl
    (fun n => (M.act.const w (φ.neutral_iff.2 n)).trans (congrArg (φ ·) (Θ.cover.act.const _ n).symm))
    (fun t => (M.act_theta w t).trans (congrArg (φ ·) (Θ.cover.act_theta (Y.toLine w) t).symm)) h

theorem eventually_act (N : Above (Θ.map φ.weak) Z) (m : (Θ.map φ.weak).field A) :
    ∀ᶠ c : Copy L' L in φ.copies, Θ.field (c A) ∧ ∀ u, c (N.act u A) = Θ.cover.act (Z.toLine u) (c A) := by
  let F (c : Copy L' L) := ⨅ u, agree (andThen (N.act u) (copyEmb c)) (andThen (copyEmb c) (Θ.cover.act (Z.toLine u)))
  refine Eventually.mono ((fieldOf_le (F := eventual φ.copies F)).2 ⟨fun _ _ X n => ?_, fun t => ?_⟩ m)
    fun c h => have h := SubField.iInf_apply.1 h; ⟨(h 1).1.2.2, fun u => (h u).2⟩
  · refine (φ.eventually_dom X).mono fun c d => ?_
    simp [F, N.act.const _ n, d, N.act.constants_le n, c.neutral d n, Θ.constants_le (c.neutral d n)]
    exact Θ.constants_le (c.neutral d n)
  · refine ((φ.eventually_forall_dom (Θ.map φ.weak).uniformContinuous.continuous).and
      (φ.eventually_forall_fix Θ.uniformContinuous.continuous)).mono fun c ⟨d, (e : ∀ t, c ((Θ.map φ.weak).A t) = _)⟩ => ?_
    simp [F, Above.act_theta, d, e, N.le (Theta.mem _ t)]
    exact Θ.mem t

variable [HasCopies L'] (cl : IsClosure Θ.field Ω) (N : Cover (Θ.map φ.weak) Z) (m : N.field A)
include cl m

theorem eventually_conjugate : ∀ᶠ c : Copy L' L in φ.copies, Ω (c A) ∧ ∀ (Y) (M : Above (Θ.map φ.weak) Y) w, M.field (φ (c A)) →
    ∃ u, Z.pos u = Y.pos w ∧ M.act w (φ (c A)) = φ (c (N.act u A)) := by
  obtain ⟨P, S, p, n, h⟩ := (N.galExt.action.isRoots (N.galExt.rich_action_fixed (rich (Theta.constants_le _))) (N.field.toLin A)).presents
  filter_upwards [eventually_act N.toAbove (N.galExt.fixed_action.le p),
    eventually_presents (Ω := L) (l := φ.copies) h (fun c => ⨅ u, (domain c).preimage (N.act u).toSitedFieldEmbedding) fun _ _ X =>
      (φ.eventually_forall_dom (N.act.continuous (N.field.incl_mem X))).mono (by simp)] with c ⟨k, e⟩ h
  replace h u : Presents (c (N.act u (N.field.incl P))) S (range fun g : Z.ker => c (N.act (g * u) A)) := by
    have : Presents (c (N.act u (N.field.incl P))) S ((fun X : N.field.lin.Sub ι => c (N.act u (N.field.incl X))) '' _) :=
      h ((copyEmb c).comp ((N.act u).toSitedFieldEmbedding.toPartialFieldEmb _) fun _ _ _ x => SubField.iInf_apply.1 x u)
    simpa [← range_comp', m] using this
  have one := h 1
  rw [N.act.one_apply (N.field.incl_mem P)] at one
  have root : c A ∈ range fun g : Z.ker => c (N.act (g * 1) A) := ⟨1, by simp [m]⟩
  refine ⟨root_algebraic cl (hasPackings Θ.constants_le) k one root, fun Y M w b => ?_⟩
  have two := presents_image φ.toFieldEmbedding (h (Z.real (Y.pos w)))
  rw [e, show Z.toLine (Z.real (Y.pos w)) = Y.toLine w by apply Flow.line.ext; simp, φ.femb_apply_eq_ext_apply, ← act_ext M w k] at two
  obtain ⟨_, ⟨g, rfl⟩, e⟩ := root_mem (hasPackings M.act.constants_le) (M.act w) n (M.le (theta_mem k)) b (presents_image φ.toFieldEmbedding one) two ⟨_, root, rfl⟩
  exact ⟨_, by simp [Z.mem_ker.1 g.2], e.symm⟩

theorem eventually_equivariant (i : Function.Injective (N.act · A)) :
    ∀ᶠ c : Copy L' L in φ.copies, (∀ z, Ω (c (N.act z A))) ∧ Equivariant (Θ.map φ.weak) fun z => φ (c (N.act z A)) := by
  obtain ⟨s, d⟩ := TopologicalSpace.exists_dense_seq Z
  have a z := N.act.mem z m
  filter_upwards [φ.eventually_forall_dom (N.act.continuous m), eventually_conjugate cl N (a 1), eventually_countable_forall.2 fun n =>
    (eventually_conjugate cl N (a (s n))).and (eventually_conjugate cl N (N.field.prod (a 1) (a (s n))))] with c dom one h
  have cont := c.emb.continuous dom (N.act.continuous m)
  have inj : Function.Injective fun z => φ (c (N.act z A)) := fun _ _ e => i ((c.emb.eq_iff (dom _) (dom _)).1 (φ.eq_iff.1 e))
  refine ⟨fun z => d.induction_on z ((Ω.closed ι).preimage cont) fun n => (h n).1.1, φ.continuous.comp cont, inj, fun M b w => ?_⟩
  obtain ⟨u, pos, e⟩ := one.2 _ M w (b 1)
  refine ⟨u, pos, fun z => d.induction_on z (isClosed_eq ((M.act w).continuous b (φ.continuous.comp cont))
    (φ.continuous.comp (cont.comp (continuous_mul_const u)))) fun n => ?_⟩
  obtain ⟨u', -, k⟩ := (h n).2.2 _ M w (by simpa only [PHom.map_prod _ (dom _) (dom _), Lax.map_prod] using M.field.prod (b 1) (b (s n)))
  simp only [PHom.map_prod _ (a _) (a _), N.act.apply_apply _ _ m, one_mul, PHom.map_prod _ (dom _) (dom _), Lax.map_prod, PHom.map_prod _ (b _) (b _)] at k e
  rw [← dist_eq_zero, dist_prod, add_eq_zero_iff_of_nonneg dist_nonneg dist_nonneg, dist_eq_zero, dist_eq_zero] at k
  rw [k.2, inj (e.symm.trans k.1)]

variable [Theory] [ThetaPeriods] [HasFrobenius] [LowTwists]

theorem mem_of_lie [HasCopies L] (k : φ.Keeps) (lie : Z.Lie) : ((Θ.map φ.weak).field ⊔ Ω.image φ.toFieldEmbedding) A := by
  obtain ⟨B, b, -, i⟩ := N.exists_primitive
  obtain ⟨Ω₁, cl₁⟩ := LowTwists.closure _ (Θ.map φ.weak).cover.toAbove
  have := φ.neBot_copies k HasCopies.swaps
  obtain ⟨c, ⟨alg, eqv⟩, mean⟩ := ((eventually_equivariant cl N b i).and (eventually_countable_forall.2 fun p : Nat.Primes =>
    eventually_mean φ Θ.primes p (N.act (Z.real (-Real.log p)) B) (N.act 1 B))).exists
  have le := cl₁.le ((cl.1.hasRoots (rich Θ.constants_le) (φ.toFieldEmbedding.toPartialFieldEmb Ω) fun _ _ _ => theta_mem).isGaloisExt (hasPackings (Theta.constants_le _)))
  have h := (equivariant_act N b i).mem_of_splitting eqv lie cl₁.1 (fun z => cl₁.le N.galExt.isGaloisExt (N.act.mem z b))
    (fun z => le (SubField.sup_right ⟨_, alg z, rfl⟩)) (funext fun p => ((integral_dist_ext φ.weak ..).trans (mean p)).symm) 1
  replace h := sup_le (c := (Θ.map φ.weak).field ⊔ Ω.image φ.toFieldEmbedding) le_sup_left
    (fieldOf_le.2 ⟨le_sup_of_le_left (Theta.constants_le _), fun z => SubField.sup_right ⟨_, alg z, rfl⟩⟩) h
  refine (N.facts.intermediate (F := _ ⊓ N.field) (le_inf le_sup_left N.le) inf_le_right m fun g k => ?_).1
  rw [N.galExt_apply, @i g 1 (by simpa [b] using k _ _ ⟨h, N.act.mem 1 b⟩), N.act.one_apply m]

end Absolute

open Galois Absolute in
theorem theorem6 [PrimeNumbers] [Theory] [ThetaPeriods] [HasFrobenius] [LowTwists] {L : Lin} [World L] [HasCopies L] (Θ : Theta L) : Statement.LargestGaloisExtensionBaseChange Θ := by
  intro Ω G _ _ _ _ _ E cl L' _ _ φ keeps K' Ω'
  replace keeps := keeps.keeps Θ.primes
  let Θ' := Θ.map φ.weak
  have eq : Θ'.field ⊔ Ω.image φ.toFieldEmbedding = Ω' :=
    (sup_le (fieldOf_le.2 ⟨le_sup_left, fun t => SubField.sup_right (F' := Ω.image φ.toFieldEmbedding) ⟨_, E.le (Θ.mem t), rfl⟩⟩) le_sup_right).antisymm
      (sup_le_sup_right Θ'.constants_le _)
  have gal : IsGaloisExt Θ'.field Ω' := eq ▸
    (cl.1.hasRoots (rich Θ.constants_le) (φ.toFieldEmbedding.toPartialFieldEmb Ω) fun _ _ _ => theta_mem).isGaloisExt (hasPackings Θ'.constants_le)
  constructor
  · obtain ⟨Ω₁, cl₁⟩ := LowTwists.closure _ Θ'.cover.toAbove
    obtain ⟨H, _, _, _, _, _, ⟨E₁⟩⟩ := cl₁.1
    suffices Ω₁ ≤ Ω' from this.antisymm (cl₁.le gal) ▸ cl₁
    refine fun ι _ X x => (Ω'.closed ι).closure_subset (Metric.mem_closure_iff.2 fun ε e => ?_)
    obtain ⟨_, N, -, m⟩ := exists_cover_mem Θ'.cover.toAbove E₁ fun _ : Unit => x
    obtain ⟨_, -, M, lie, -, -, A, a, l⟩ := N.exists_lie (m ()) e
    exact ⟨A, eq.le (mem_of_lie cl M a keeps lie), l⟩
  obtain ⟨H, _, _, _, _, _, ⟨E₁⟩⟩ := gal
  obtain ⟨f, c, s, e⟩ := E.exists_onto E₁ (φ.toFieldEmbedding.toPartialFieldEmb Ω) (fun _ _ X _ => ⟨theta_mem, fun m =>
    φ.mem_of_above keeps HasCopies.swaps ((eventually_act Θ'.cover.toAbove m).mono fun _ => And.left)⟩) le_sup_right
  have i : Function.Injective f := (injective_iff_map_eq_one f).2 fun h k => E₁.faithful h fun _ _ X x =>
    (sup_le (c := agree (E₁ h) ((SitedFieldEmbedding.id L').toPartialFieldEmb ⊤)) (by intro _ _ _ m; exact ⟨⟨E₁.le m, trivial⟩, E₁.fixes h m⟩)
      (by rintro _ _ _ ⟨X, m, rfl⟩; exact ⟨⟨SubField.sup_right ⟨X, m, rfl⟩, trivial⟩, (e h m).trans (by rw [k, E.one_apply m]; rfl)⟩) (eq.ge x)).2
  let j := MulEquiv.ofBijective f ⟨i, s⟩
  exact ⟨⟨fun g => E₁ (j.symm g), fun _ => E₁.mem _, fun m => by simp [E₁.one_apply m], fun _ _ _ m => by simp [E₁.mul_apply _ _ m],
    fun m => (E₁.continuous m).comp (Continuous.continuous_symm_of_equiv_compact_to_t2 (f := j.toEquiv) c), fun g h => by simpa using E₁.faithful _ h,
    E₁.fixed_iff.trans (and_congr_right' j.symm.surjective.forall)⟩, fun _ _ g X m => (e _ m).trans (congrArg (fun g => φ (E g X)) (j.apply_symm_apply g))⟩

end GaussianFoundations.Integers
end
end

-- Motives/GaloisCurves/HeightPreservingCopies.lean
section
noncomputable section
namespace GaussianFoundations.Motives.GaloisCurveConstruction
open Filter Topology Set Integers TopologicalSpace

structure Span (L' L : Lin) [World L'] [World L] where
  P : Lin
  [world : World P]
  i : Ext P L'
  j : Ext P L
  keeps : j.KeepsSlopes

instance fgx1122_1 : FoundationFieldType (@Span.world) := @Span.world
variable {L L' : Lin} [World L] [World L'] {ι κ : Type} [Finite ι] [Finite κ]

namespace Span
variable (s : Span L' L)

def inv (Y : L'.Sub ι) : s.P.Sub ι := Function.invFun (s.i ·) Y

@[simp] theorem inv_apply (X : s.P.Sub ι) : s.inv (s.i X) = X := Function.leftInverse_invFun s.i.isometry.injective X

def Rel (Y : L'.Sub ι) (X : L.Sub ι) : Prop := ∃ Z, s.i Z = Y ∧ s.j Z = X

variable {s} in
theorem Rel.eq {Y : L'.Sub ι} {X} : s.Rel Y X → s.j (s.inv Y) = X := by rintro ⟨Z, rfl, rfl⟩; simp

theorem isClosed_rel : IsClosed {x : L'.Sub ι × L.Sub ι | s.Rel x.1 x.2} := by
  have : Isometry fun Z : s.P.Sub ι => (s.i Z, s.j Z) := .of_dist_eq (by simp [Prod.dist_eq])
  simpa [Rel, range, Prod.ext_iff] using this.isClosedEmbedding.isClosed_range

end Span

def spans (φ : Ext L L') : Filter (Span L' L) := countableGenerate <| range fun r : (Σ n, L'.Sub (Fin n)) × L.Sub Unit × L.Div =>
  {s | (∃ Z, s.i Z = r.1.2) ∧ s.Rel (φ r.2.1) r.2.1 ∧ ∃ U, s.i.div U = φ.div r.2.2 ∧ s.j.div U = r.2.2}

instance (φ : Ext L L') : CountableInterFilter (spans φ) := inferInstanceAs (CountableInterFilter (countableGenerate _))

theorem eventually_spans (φ : Ext L L') (Y : Σ n, L'.Sub (Fin n)) (X : L.Sub Unit) (V) :
    ∀ᶠ s in spans φ, (∃ Z, s.i Z = Y.2) ∧ s.Rel (φ X) X ∧ ∃ U, s.i.div U = φ.div V ∧ s.j.div U = V := CountableGenerateSets.basic ⟨(Y, X, V), rfl⟩

theorem eventually_range (φ : Ext L L') (Y : L'.Sub ι) : ∀ᶠ s in spans φ, ∃ Z, s.i Z = Y :=
  (eventually_spans φ ⟨_, Y.reindex (Finite.equivFin ι)⟩ ⊥ 0).mono fun _ ⟨⟨Z, e⟩, _⟩ => ⟨Z.reindex (Finite.equivFin ι).symm, by apply GaussianFoundations.Lin.Sub.ext; intro; simp [e]⟩

theorem neBot_spans [Integers.Large L] (φ : Ext L L') (k : φ.Keeps) (sw : (Neutral : Class L').HasSwaps) : (spans φ).NeBot :=
  forall_mem_nonempty_iff_neBot.1 fun Q h => by
    obtain ⟨S, l, c, h⟩ := mem_countableGenerate_iff.1 h
    have := c.to_subtype
    choose r e using fun t : S => l t.2
    obtain ⟨f, m⟩ := countable_iff_exists_subset_range.1 (countable_range r)
    let T : ℕ ⊕ ℕ → Σ ι : {ι : Type // Finite ι}, L'.Sub ι × L.Sub ι × L.Div :=
      Sum.elim (fun n => ⟨⟨Fin (f n).1.1, inferInstance⟩, (f n).1.2, (⊥ : L.Sub (Fin _)), 0⟩) fun n => ⟨⟨Unit, inferInstance⟩, (⊥ : L'.Sub Unit), (f n).2⟩
    obtain ⟨g, onto⟩ := exists_surjective_nat (ℕ ⊕ ℕ)
    have (n : ℕ) : Finite (T (g n)).1 := (T (g n)).1.2
    obtain ⟨P, _, i, j, -, -, kj, H⟩ := Integers.Large.copy φ k.slopes sw (fun n => (T (g n)).2.2.1) (fun n => (T (g n)).2.2.2) fun n => (T (g n)).2.1
    replace H := (onto.forall (p := fun x => haveI := (T x).1.2; (∃ Z, i Z = (T x).2.1) ∧ (∃ Z, i Z = φ (T x).2.2.1 ∧ j Z = (T x).2.2.1) ∧
      ∃ U, i.div U = φ.div (T x).2.2.2 ∧ j.div U = (T x).2.2.2)).2 H
    refine ⟨⟨P, i, j, kj⟩, h fun t k => (e ⟨t, k⟩).subset ?_⟩
    obtain ⟨n, e⟩ := m ⟨⟨t, k⟩, rfl⟩
    rw [← e]; exact ⟨(H (.inl n)).1, (H (.inr n)).2⟩

variable [Sheaves L'] [Places L'] {Θ : Integers.Theta L} {Z : Flow} {N : Cover Θ Z} (R : Realisation N L')

def Span.algebraic (s : Span L' L) : Class L' where
  Mem Y := R.curve.Alg Y ∧ ∃ X, N.field X ∧ ∀ u, s.Rel (R.curve.tr u Y) (N.act u X)
  top := ⟨by simp, ⊤, by simp, fun u => ⟨⊤, by simp⟩⟩
  inf := fun ⟨a, _, m, h⟩ ⟨b, _, n, k⟩ => ⟨Class.inf _ a b, _, N.field.inf m n, fun u => by
    obtain ⟨A, h⟩ := h u; obtain ⟨B, k⟩ := k u
    exact ⟨A ⊓ B, by simp only [Hom.map_inf, h, k, PHom.map_inf _ a b, PHom.map_inf _ m n, and_self]⟩⟩
  map {_ _ _ _ f _} := fun ⟨a, _, m, h⟩ => ⟨Class.map _ a, _, N.field.map (f := f) m, fun u => by
    obtain ⟨A, h⟩ := h u
    exact ⟨A.map f, by simp only [Hom.map_map, h, PHom.map_map _ f a, PHom.map_map _ f m, and_self]⟩⟩
  comap {_ _ _ _ f _} := fun ⟨a, _, m, h⟩ => ⟨Class.comap _ a, _, N.field.comap (f := f) m, fun u => by
    obtain ⟨A, h⟩ := h u
    exact ⟨A.comap f, by simp only [Hom.map_comap, h, PHom.map_comap _ f a, PHom.map_comap _ f m, and_self]⟩⟩

theorem Span.closed_algebraic (s : Span L' L) : (s.algebraic R).Closed := fun ι _ => IsSeqClosed.isClosed fun Y Y₀ h t => by
  choose a X m h using h
  obtain ⟨A, rfl⟩ := (s.i.isometry (ι := ι)).isClosedEmbedding.isClosed_range.mem_of_tendsto t
    (.of_forall fun n => (h n 1).imp fun _ h => by simpa using h.1)
  have t' : Tendsto X atTop (𝓝 (s.j A)) := tendsto_iff_dist_tendsto_zero.2 <| (tendsto_iff_dist_tendsto_zero.1 t).congr fun n => by
    obtain ⟨B, p, q⟩ := h n 1
    rw [R.curve.tr_one] at p; rw [N.act.one_apply (m n)] at q; simp [← p, ← q]
  have alg : R.curve.Alg (s.i A) := (R.curve.closed_alg ι).mem_of_tendsto t (.of_forall a)
  have mem : N.field (s.j A) := (N.field.closed ι).mem_of_tendsto t' (.of_forall m)
  exact ⟨alg, _, mem, fun u => s.isClosed_rel.mem_of_tendsto (Tendsto.prodMk_nhds
    (((R.curve.tr u).continuousOn _ alg).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨t, .of_forall a⟩))
    (((N.act u).continuousOn _ mem).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨t', .of_forall m⟩))) (.of_forall (h · u))⟩

theorem eventually_algebraic {Y : L'.Sub ι} (a : R.curve.Alg Y) : ∀ᶠ s in spans R.ext, s.algebraic R Y := by
  let P : Class L' := {
    Mem Y := ∀ᶠ s in spans R.ext, Span.algebraic R s Y
    top := .of_forall fun _ => Class.top _
    inf h k := by filter_upwards [h, k] with s using Class.inf _
    map h := by filter_upwards [h] with s using Class.map _
    comap h := by filter_upwards [h] with s using Class.comap _ }
  refine R.curve.alg_le (P := P) (fun ι _ => IsSeqClosed.isClosed fun _ _ h t => by
      filter_upwards [(eventually_countable_forall (l := spans R.ext)).2 h] with s h using (s.closed_algebraic R ι).mem_of_tendsto t (.of_forall h)) (fun ι _ Y c => ?_) (fun g z => ?_) a
  · filter_upwards [eventually_range R.ext Y] with s ⟨A, e⟩
    have n : Neutral (s.j A) := s.j.neutral_iff.2 (s.i.neutral_iff.1 (e ▸ R.curve.C.neutral c))
    exact ⟨R.curve.alg_of_const c, _, N.act.constants_le n, fun u => ⟨A, e.trans (R.curve.tr_const c).symm, (N.act.const u n).symm⟩⟩
  · obtain ⟨A, m, e⟩ := R.code
    obtain ⟨f, d⟩ := exists_dense_seq Z
    filter_upwards [eventually_countable_forall.2 fun n => eventually_spans R.ext ⟨0, ⊥⟩ (N.act (f n) A) 0] with s h
    refine ⟨by simp, _, N.field.perm_mem g (N.act.mem z m), fun u => ?_⟩
    obtain ⟨B, p, q⟩ := d.induction_on (p := fun u => s.Rel (R.ext (N.act u A)) (N.act u A)) (z * u)
      (s.isClosed_rel.preimage ((R.ext.continuous.comp (N.act.continuous m)).prodMk (N.act.continuous m))) fun n => (h n).2.1
    exact ⟨perm g B, by rw [Ext.map_perm, p, R.curve.tr_perm, R.curve.tr_code, e], by rw [Ext.map_perm, q, (N.act u).map_perm g (N.act.mem z m), N.act.apply_apply _ _ m]⟩

theorem exists_span [Integers.Large L] {S : Set (L'.Sub ι)} (sep : IsSeparable S) {α : Type} [Countable α] (V : α → L.Div) : ∃ s : Span L' L,
    (∀ a, ∃ U, s.i.div U = R.ext.div (V a) ∧ s.j.div U = V a) ∧ (∀ Y ∈ S, s.i (s.inv Y) = Y) ∧
      ∀ Y ∈ S, R.curve.Alg Y → N.field (s.j (s.inv Y)) ∧ ∀ u, N.act u (s.j (s.inv Y)) = s.j (s.inv (R.curve.tr u Y)) := by
  obtain ⟨A, a, ca, da⟩ := (sep.mono (sep_subset S (R.curve.Alg ·))).exists_countable_dense_subset
  obtain ⟨B, cb, db⟩ := sep
  have := neBot_spans R.ext R.keeps R.swaps
  obtain ⟨s, div, hb, ha⟩ := ((eventually_countable_forall.2 fun a => eventually_spans R.ext ⟨0, ⊥⟩ ⊥ (V a)).and <|
    ((eventually_countable_ball cb).2 fun Y _ => eventually_range R.ext Y).and <| (eventually_countable_ball ca).2 fun Y m => eventually_algebraic R (a m).2).exists
  refine ⟨s, fun a => (div a).2.2, fun Y m => ?_, fun Y m alg => ?_⟩
  · obtain ⟨X, rfl⟩ := closure_minimal (s := B) (fun i m => hb i m) (s.i.isometry (ι := ι)).isClosedEmbedding.isClosed_range (db m); simp
  obtain ⟨-, X, x, h⟩ := closure_minimal (s := A) (fun i m => ha i m) (s.closed_algebraic R ι) (da ⟨m, alg⟩)
  obtain rfl : s.j (s.inv Y) = X := by simpa [x] using (h 1).eq
  exact ⟨x, fun u => (h u).eq.symm⟩

end GaussianFoundations.Motives.GaloisCurveConstruction
end
end

-- Motives/GaloisCurves/PlaceLimits.lean
section
noncomputable section
namespace GaussianFoundations.Motives.GaloisCurveConstruction
open Places MeasureTheory Filter Topology Set Graphs TopologicalSpace
open Integers (locDist placesOver)
variable {L L' : Lin} [World L] [Sheaves L] [Places L] [World L'] [Sheaves L'] [Places L']

theorem reductionLE_iff_excTo {v : L.Place} {a : ℝ} {X Y} (p : 0 < a) : ReductionLE v a X Y ↔ excessUpToDepth X Y v a = 0 := by
  have e : excessUpToDepth X Y v (a * 1) = a * ∫ t in Ioc 0 1, (Integers.sumRk v (a * t) X Y - rk Y) := excessUpToDepth_mul X Y v p 1
  simp only [mul_one, mul_comm a, ← intervalIntegral.integral_of_le zero_le_one] at e
  rw [intervalIntegral.integral_sub (Integers.integrable_sumRk ..) (by simp), ← Integers.locRk] at e
  rw [ReductionLE, Integers.locDist_eq, show excessUpToDepth X Y v a = (Integers.locRk v a X Y - rk Y) * a by simpa using e, mul_eq_zero]; grind

theorem reductionLE_of_rat {v : L.Place} {a Δ : ℝ} {X Y} (p : 0 ≤ a) (d : 0 < Δ) (h : ∀ q : ℚ, (q : ℝ) ∈ Ioo 0 Δ → ReductionLE v (q * a) X Y) : ReductionLE v (Δ * a) X Y := by
  obtain rfl | p := p.eq_or_lt
  · simpa using h _ (exists_rat_btwn d).choose_spec
  have c : IsClosed {t | excessUpToDepth X Y v (t * a) = 0} := isClosed_eq (by (have mathRule0 := @GaussianFoundations.Graphs.continuous_excessUpToDepth; fun_prop)) continuous_const
  refine (reductionLE_iff_excTo (mul_pos d p)).2 (closure_minimal (s := Ioo 0 Δ) ?_ c (by simp [closure_Ioo d.ne, d.le]))
  refine (Dense.open_subset_closure_inter Rat.denseRange_cast isOpen_Ioo).trans (closure_minimal ?_ c)
  rintro _ ⟨m, q, rfl⟩; exact (reductionLE_iff_excTo (mul_pos m.1 p)).1 (h q m)

theorem tendsto_of_closure {α β : Type*} [PseudoMetricSpace α] {l : Filter β} {d : β → α → α → ℝ} {d' : α → α → ℝ} {S : Set α}
    (lip : ∀ b X Y X' Y', d b X Y ≤ d b X' Y' + (dist X X' + dist Y Y')) (lip' : ∀ X Y X' Y', d' X Y ≤ d' X' Y' + (dist X X' + dist Y Y'))
    (h : ∀ X Y : S, Tendsto (d · X Y) l (𝓝 (d' X Y))) {X Y} (x : X ∈ closure S) (y : Y ∈ closure S) {F} (t : Tendsto F l (𝓝 X)) :
    Tendsto (fun b => d b (F b) Y) l (𝓝 (d' X Y)) := Metric.tendsto_nhds.2 fun ε e => by
  replace e : 0 < ε / 6 := by positivity
  obtain ⟨X', x', a⟩ := Metric.mem_closure_iff.1 x _ e
  obtain ⟨Y', y', c⟩ := Metric.mem_closure_iff.1 y _ e
  filter_upwards [Metric.tendsto_nhds.1 (h ⟨X', x'⟩ ⟨Y', y'⟩) _ e, Metric.tendsto_nhds.1 t _ e] with b h k
  rw [Real.dist_eq, abs_lt] at h ⊢
  constructor <;> linarith [lip b (F b) Y X' Y', lip b X' Y' (F b) Y, lip' X Y X' Y', lip' X' Y' X Y, dist_triangle (F b) X X', dist_comm X X', dist_comm Y Y',
    dist_comm (F b) X']

variable (s : Span L' L) (D' : PrimeDivisors L' Nat.Primes) (D : PrimeDivisors L Nat.Primes) (p : Nat.Primes) (S : Set (s.P.Sub Unit))

structure Approaches (l : Filter L'.Place) (v : L.Place) : Prop where
  redLE {X Y F} {Δ : ℝ} : X ∈ S → Y ∈ S → Tendsto F l (𝓝 X) → 0 < Δ → (∀ᶠ x in l, ReductionLE x (Δ * D'.ord p x) (s.i (F x)) (s.i Y)) →
    ReductionLE v (Δ * D.ord p v) (s.j X) (s.j Y)
  sup {X Y} : X ∈ S → Y ∈ S → (∀ᶠ x in l, val x (s.i X) ⊔ val x (s.i Y) = ⊤) → val v (s.j X) ⊔ val v (s.j Y) = ⊤

variable {s D' D p S} (sep : IsSeparable S) (div : ∃ U, s.i.div U = D'.div p ∧ s.j.div U = D.div p)
include sep div

theorem exists_approaches (G : Set L'.Place) : ∃ A, MeasurableSet A ∧ placesOver D' p G ≤ placesOver D p A ∧
    ∀ v ∈ A, ∃ l : Ultrafilter _, G ∈ l ∧ Approaches s D' D p S l v := by
  obtain ⟨C, c, sub⟩ := sep
  obtain ⟨U, e, e'⟩ := div
  have := c.to_subtype
  have h := SubspaceLimitRule.overSpan s.i s.j e e'
  let τ {L : Lin} [World L] [Sheaves L] [Places L] (j : Ext s.P L) (D : PrimeDivisors L Nat.Primes) (v : L.Place) (X Y : C) :=
    (fun q : {q : ℚ // (0 : ℝ) < q} => locDist v (q.1 * D.ord p v) (j X.1) (j Y.1), dist (val v (j X.1)) (val v (j Y.1)))
  have same : h.joint.Same (τ s.i D') (τ s.j D) := .pi fun X => .pi fun Y =>
    .prod (.pi fun q => h.same_locDist (SubspaceLimitRule.to_ofSpan ..) (SubspaceLimitRule.to_ofSpan ..) q.2) (h.same_dist_val (SubspaceLimitRule.to_ofSpan ..) (SubspaceLimitRule.to_ofSpan ..))
  have m := (isClosed_closure (s := τ s.i D' '' G)).measurableSet
  refine ⟨τ s.j D ⁻¹' _, m.preimage (measurable_pi_iff.2 fun X => measurable_pi_iff.2 fun Y => .prodMk (measurable_pi_iff.2 fun q =>
    Integers.measurable_locDist _ _ measurable_id ((measurable_order _).const_mul _)) (continuous_dist_val ..).measurable),
    (measure_mono (image_subset_iff.1 subset_closure)).trans (same.measure_eq m).le, fun v m => ?_⟩
  have : (comap (τ s.i D') (𝓝 (τ s.j D v)) ⊓ 𝓟 G).NeBot := by
    rw [← map_neBot_iff (τ s.i D'), Filter.push_pull', map_principal]; exact mem_closure_iff_clusterPt.1 m
  obtain ⟨l, k⟩ := Ultrafilter.exists_le (comap (τ s.i D') (𝓝 (τ s.j D v)) ⊓ 𝓟 G)
  rw [le_inf_iff, ← tendsto_iff_comap, le_principal_iff] at k
  have t X Y := tendsto_pi_nhds.1 (tendsto_pi_nhds.1 k.1 X) Y
  refine ⟨l, k.2, fun {X Y F Δ} x y f d h => reductionLE_of_rat (order_nonneg ..) d fun q m => ?_, fun {X Y} x y h => ?_⟩
  · have := tendsto_of_closure (d := fun x X Y => locDist x (q * D'.ord p x) (s.i X) (s.i Y)) (d' := fun X Y => locDist v (q * D.ord p v) (s.j X) (s.j Y))
      (fun x X Y X' Y' => by simpa using Integers.locDist_le_add x _ (s.i X) (s.i Y) (s.i X') (s.i Y'))
      (fun X Y X' Y' => by simpa using Integers.locDist_le_add v _ (s.j X) (s.j Y) (s.j X') (s.j Y'))
      (fun X Y => tendsto_pi_nhds.1 (t X Y).fst_nhds ⟨q, m.1⟩) (sub x) (sub y) f
    refine tendsto_nhds_unique this (Tendsto.congr' (h.mono fun x h => (ReductionLE.mono h (mul_le_mul_of_nonneg_right m.2.le (order_nonneg ..))).symm) ?_)
    simpa using ((continuous_rk.tendsto X).comp f).const_sub (rk Y)
  · have lip {L : Lin} [World L] [Sheaves L] [Places L] (j : Ext s.P L) (v : L.Place) (X Y X' Y' : s.P.Sub Unit) :
        dist (val v (j X)) (val v (j Y)) ≤ dist (val v (j X')) (val v (j Y')) + (dist X X' + dist Y Y') := by
      linarith [dist_triangle4_left (val v (j X')) (val v (j Y')) (val v (j X)) (val v (j Y)), (val v).dist_le (j X') (j X), (val v).dist_le (j Y') (j Y),
        j.dist_eq X' X, j.dist_eq Y' Y, dist_comm X X', dist_comm Y Y']
    have := tendsto_nhds_unique (tendsto_of_closure (lip s.i) (lip s.j v) (fun X Y => (t X Y).snd_nhds) (sub x) (sub y) tendsto_const_nhds)
      (tendsto_nhds_of_eventually_eq (x := 1 - rk Y + (1 - rk X)) (h.mono fun x h => by simp [dist_eq_excess_add_excess, exc, sup_comm (val x (s.i Y)), h]))
    simp only [dist_eq_excess_add_excess, exc, sup_comm (val v (s.j Y)), Spec.rk_eq, Emb.rk_eq] at this
    exact eq_of_le_of_rk_le le_top (by linarith [rk_le_one (⊤ : (Fib v).Sub Unit)])

theorem ae_approaches {G : L'.Place → Prop} (g : ∀ᵐ x ∂placesOver D' p, G x) :
    ∀ᵐ v ∂placesOver D p, ∃ l : Ultrafilter L'.Place, (∀ᶠ x in l, G x) ∧ Approaches s D' D p S l v := by
  obtain ⟨A, m, l, h⟩ := exists_approaches sep div {x | G x}
  rw [measure_congr (eventuallyEqSet_univ.2 g), measure_univ] at l
  exact mem_of_superset ((mem_ae_iff_prob_eq_one m).2 (l.antisymm' prob_le_one)) h

end GaussianFoundations.Motives.GaloisCurveConstruction
end
end

-- SlidingFunctions/SatoTate/CompactForms.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.SatoTate
open Set Module Matrix
variable {n : ℕ} {G K : Submonoid (Mat n)} {H H' : Subgroup (GL (Fin n) ℂ)} {g : GL (Fin n) ℂ}

def mats (H : Subgroup (GL (Fin n) ℂ)) : Submonoid (Mat n) := H.toSubmonoid.map (Units.coeHom _)

@[simp] theorem val_mem_mats : g.1 ∈ mats H ↔ g ∈ H := Units.val_injective.mem_set_image

theorem isCompact_mats : IsCompact (mats H : Set (Mat n)) ↔ IsCompact (H : Set (GL (Fin n) ℂ)) :=
  open scoped Matrix.Norms.Operator in (Units.isOpenEmbedding_val (R := Mat n)).isCompact_iff.symm

def inner (g : GL (Fin n) ℂ) : Mat n ≃ₐ[ℂ] Mat n := MulSemiringAction.toAlgEquiv ℂ _ (ConjAct.toConjAct g)

theorem inner_apply (x) : inner g x = g.1 * x * g⁻¹.1 := rfl

def IsMaximal (G : Submonoid (Mat n)) : Subgroup (GL (Fin n) ℂ) → Prop :=
  Maximal fun H => IsCompact (H : Set (GL (Fin n) ℂ)) ∧ ∀ g ∈ H, g.1 ∈ G

namespace IsForm

theorem compactSpace (f : IsForm G (mats H)) : CompactSpace H := isCompact_iff_compactSpace.1 (isCompact_mats.1 f.compact)

theorem mem (f : IsForm G (mats H)) (h : H) : h.1.1 ∈ G := f.le (val_mem_mats.2 h.2)

theorem small (f : IsForm G (mats H)) : IsCompact (H : Set (GL (Fin n) ℂ)) ∧ ∀ g ∈ H, g.1 ∈ G :=
  ⟨isCompact_mats.1 f.compact, fun g m => f.mem ⟨g, m⟩⟩

theorem mem_zariski (f : IsForm G (mats H)) {x} (m : x ∈ G) : x ∈ zariski (range fun h : H => h.1.1) :=
  zariski_mono (by rintro _ ⟨h, m, rfl⟩; exact ⟨⟨h, m⟩, rfl⟩) (f.dense m)

theorem exists_mats (f : IsForm G K) : ∃ H, IsForm G (mats H) := by
  refine ⟨K.units, le_antisymm (a := K) (b := mats K.units) (fun x m => ?_) (by rintro _ ⟨x, m, rfl⟩; exact m.1) ▸ f⟩
  obtain ⟨y, i, e⟩ := f.inv m
  exact ⟨⟨x, y, mul_eq_one_comm.1 e, e⟩, ⟨m, i⟩, rfl⟩

variable (f : IsForm G (mats H)) (a : Algebraic G)
include f a

theorem conj (m : g.1 ∈ G) : IsForm G (mats (H.map (MulAut.conj g))) := by
  convert f.map (inner g)
  · refine le_antisymm (fun x i => ⟨_, mul_mem (mul_mem (a.inv_mem m) i) m, by simp [inner_apply, mul_assoc]⟩) ?_
    rintro _ ⟨x, i, rfl⟩; exact mul_mem (mul_mem m i) (a.inv_mem m)
  · ext; simp [mats, inner_apply]

theorem exists_le (s : IsCompact (H' : Set (GL (Fin n) ℂ)) ∧ ∀ g ∈ H', g.1 ∈ G) : ∃ g : GL (Fin n) ℂ, g.1 ∈ G ∧ ∀ k ∈ H', g * k * g⁻¹ ∈ H := by
  obtain ⟨g, m, h⟩ := f.absorbs (K := mats H') (Submonoid.map_le_iff_le_comap.2 s.2) (isCompact_mats.2 s.1)
  obtain ⟨g, rfl⟩ := a.isUnit m
  refine ⟨g, m, fun k i => val_mem_mats.1 ?_⟩
  obtain ⟨h, j, e⟩ := h k (val_mem_mats.2 i)
  rwa [Units.val_mul, Units.val_mul, e, Units.mul_inv_cancel_right]

set_option maxHeartbeats 1000000 in
theorem maximal : IsMaximal G H := by
  refine ⟨f.small, fun K s l k i => ?_⟩
  obtain ⟨g, -, h⟩ := f.exists_le a s
  have : CompactSpace K := isCompact_iff_compactSpace.1 s.1
  have : Lie.IsLie K := open scoped Matrix.Norms.Operator in
    .of_rep ((Units.coeHom (Mat n)).comp K.subtype) (Units.continuous_val.comp continuous_subtype_val) (Units.val_injective.comp Subtype.val_injective)
  let c : K →* K := .mk' (fun k => ⟨_, l (h k k.2)⟩) (by simp)
  obtain ⟨x, -, ⟨⟩⟩ := (Lie.map_eq_of_le (S := ⊤) c (.subtype_mk (by fun_prop) _) (fun _ _ => by simp [c]) isClosed_univ le_top).ge (Subgroup.mem_top ⟨k, i⟩)
  exact h x x.2

theorem exists_eq (s : IsMaximal G H') : ∃ g : GL (Fin n) ℂ, g.1 ∈ G ∧ H' = H.map (MulAut.conj g) :=
  have ⟨g, m, h⟩ := f.exists_le a s.1
  ⟨g⁻¹, a.inv_mem m, s.eq_of_le (f.conj a (a.inv_mem m)).small fun k i => ⟨_, h k i, by simp [mul_assoc]⟩⟩

theorem of_maximal (s : IsMaximal G H') : IsForm G (mats H') := have ⟨_, m, e⟩ := f.exists_eq a s; e ▸ f.conj a m

theorem exists_conj {x s} (m : x ∈ G) (r : IsChevalleyReplica id x s) (u : ∀ z ∈ spectrum ℂ x, ‖z‖ = 1) :
    ∃ (g : GL (Fin n) ℂ) (h : H), g.1 ∈ G ∧ (g * h * g⁻¹).1 = s := by
  obtain ⟨K, c, b⟩ := r.bounded u
  have i : s ∈ G := a.closed (envelope.of_powers (subset_zariski m) (r.mem_zariski rfl fun _ _ => rfl))
  obtain ⟨g, m, h⟩ := f.absorbs ((Submonoid.powers s).topologicalClosure_minimal (Submonoid.powers_le.2 i) a.isClosed)
    (c.closure_of_subset (range_subset_iff.2 b))
  obtain ⟨g, rfl⟩ := a.isUnit m
  obtain ⟨_, ⟨h, j, rfl⟩, e⟩ := h s (subset_closure (Submonoid.mem_powers s))
  exact ⟨g⁻¹, ⟨h, j⟩, a.inv_mem m, by simpa [mul_assoc] using congr(g⁻¹.1 * $e).symm⟩

end GaussianFoundations.SlidingFunctions.SatoTate.IsForm
end
end

