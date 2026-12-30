import Conjectures.Bsd.PortErStripZeroFree.L104
import Conjectures.Bsd.PortErStripZeroFree.L109

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- Motives/Readings/Splitting/GradedLimits.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Split
open Filter Topology MeasureTheory ProbabilityTheory GaussianFoundations.Flag
variable {L L' : Lin} [World L] [World L'] {I H : Type} [Group H] {ℓ : ℕ} [NeZero ℓ]

structure Loose (L : Lin) [World L] (ℓ : ℕ) (I : Type) extends Gauss L I where
  gate : Gate I (Fin ℓ) →* Aut L
  gate_q {γ c c'} : Relates γ c c' → gate γ • q c = q c'

theorem exists_positive (swaps : (Neutral : Class L).HasSwaps) (Λ : Limit.Power L L') (R : Readings.Rough L ℓ) :
    ∃ (G : Gauss L' ℕ) (τ : Gate ℕ (Fin ℓ) →* Aut L'), ∀ γ (T T' : Finset ℕ), Takes γ T T' → τ γ • G.q (ones T) = G.q (ones T') := by
  have le := Nat.hyperfilter_le_atTop
  obtain ⟨τ, g⟩ := exists_hom Λ.toEquivariantLimit R.gate (fun γ δ => le (R.gate_mul γ δ)) fun _ => exists_on_family _
  choose y U t law ny oy using fun i => exists_tends_of_law Λ.toEquivariantLimit (y := (R.up · {i})) (memLp_id_gaussianReal 2)
    (fun C c b => (R.gaussian i C c b).mono_left le) (Set.countable_range _) (R.on · i) (R.neutral · _)
  obtain ⟨u, inj, new⟩ := Site.exists_new (ℕ × ℕ) (Set.countable_range R.site)
  obtain ⟨d, e⟩ := (R.site.injective.sumElim inj fun a b e => new b ⟨a, e⟩).surjective_comp_right (Sum.elim Prod.fst Prod.fst)
  have own i : (Set.range fun j => R.site (i, j)) ⊆ d ⁻¹' {i} := Set.range_subset_iff.2 fun j => congrFun e (.inl (i, j))
  have ex i : ∃ z, y i + z = 0 ∧ z.In (Neutral ·) ∧ z.In (On (d ⁻¹' {i}) ·) := by
    obtain ⟨z, o, n, S, s, k⟩ := exists_opposite swaps Λ (t i) (U i) (R.neutral · _)
    obtain ⟨g, fix, l⟩ := Limit.exists_into (F := d ⁻¹' {i}) (Set.countable_range fun j => R.site (i, j)) s
      (Set.infinite_of_injective_forall_mem (inj.comp (Prod.mk_right_injective i)) fun j => ⟨congrFun e (.inr (i, j)), fun ⟨_, h⟩ => new _ ⟨_, h⟩⟩)
    exact ⟨z.map (.ofEmb (perm g)), by rw [← (oy i).perm_eq fix, ← (Map.isEmb_ofEmb _).map_add, o, Flag.map_zero], fun t => (neutral_perm g).2 (n t),
      fun t => On.mono (On.image (k t) g) (l.trans (Set.union_subset (Set.inter_subset_right.trans (own i)) le_rfl))⟩
  choose z o nz oz using ex
  obtain ⟨G, h⟩ := exists_gauss d o law ny nz (fun i t => On.mono (oy i t) (own i)) oz
  have ex T : ∃ w : ℕ → L.SubspaceFlag, UnifSq (hyperfilter ℕ) w ∧ (∀ n, (w n).In (Neutral ·)) ∧ (toLim Λ.toEquivariantLimit).Tends w (G.q (ones T)) ∧
      Tendsto (fun n => d2 (w n) (R.up n T)) atTop (𝓝 0) := by
    induction T using Finset.induction with
    | empty =>
      refine ⟨_, unifSq_const 0, fun _ => (isLat_class _).zero, by simpa [G.additive.zero] using tends_const Λ 0,
        (R.add (T := ∅) (T' := ∅) (by simp)).congr fun n => ?_⟩
      have := d2_smul_smul (R.up n ∅) zero_le_two zero_le_one
      norm_num at this; simp [Flag.add_self, this, d2_comm 0]
    | insert i T m ih =>
      obtain ⟨w, V, k, a, b⟩ := ih
      have dis := Finset.disjoint_singleton_left.2 m
      have k n := (R.neutral n {i}).add (k n) (isLat_class _) (closed_neutral _)
      choose S s o using fun n => exists_sites (R.up n {i} + w n)
      obtain ⟨v, c, -⟩ := exists_tends Λ.toEquivariantLimit ((U i).add V) (Set.countable_iUnion s) (fun n t => On.mono (o n t) (Set.subset_iUnion S n)) k
      rw [Finset.insert_eq]
      refine ⟨_, (U i).add V, k, ?_, squeeze_zero (fun _ => d2_nonneg ..) (fun n => ?_) (by simpa only [add_zero] using b.add (R.add dis))⟩
      · rwa [ones_union dis, G.additive, show ones {i} = .single i 1 by ext; simp [ones_apply, Finsupp.single_apply, eq_comm], h,
          ← (t i).add a (U i) V c (by simp)]
      · grw [d2_triangle _ (R.up n {i} + R.up n T), d2_add_add_le]; simp
  choose w V _ a b using ex
  refine ⟨G, τ, fun γ T T' k => smul_eq_of_tends (g γ) (a T) (a T') (V T) (V T') (.mono_left ?_ le)⟩
  refine squeeze_zero (fun _ => d2_nonneg ..) (fun n => ?_) (by simpa only [add_zero] using ((b T).add (R.same k)).add (b T'))
  grw [d2_triangle _ (R.up n T'), d2_triangle _ (R.gate n γ • R.up n T), Aut.d2_smul, d2_comm (w T' n)]

namespace Gauss
variable (G : Gauss L I) {c₀ : I →₀ ℝ} (τ : H →* Aut L)

theorem smul_eq_of_mem {P : H → (I →₀ ℝ) → (I →₀ ℝ) → Prop} (inv : ∀ γ c c', P γ c c' → P γ⁻¹ c' c)
    (h : ∀ γ c c', P γ c c' → ∀ t, ∀ x ∈ G.q c t, (τ γ).1.1 x ∈ G.q c' t) {γ c c'} (p : P γ c c') : τ γ • G.q c = G.q c' :=
  Flag.ext fun t => Split.smul_eq (smul_le.2 (h _ _ _ p t)) (map_inv τ γ ▸ smul_le.2 (h _ _ _ (inv _ _ _ p) t))

theorem exists_blocks (h : ∀ γ, τ γ • G.q (-c₀) = G.q (-c₀)) (s : Finset ℝ) : ∃ g : H →* End L, (∀ γ, Neutral.HasMap (g γ)) ∧
    (∀ γ c c', τ γ • G.q c = G.q c' → ∀ t, ∀ x ∈ G.q c t, g γ x ∈ G.q c' t) ∧ ∀ t ∈ s, ∀ γ, ∀ x ∈ G.q c₀ t, g γ x ∈ G.q c₀ t := by
  induction s using Finset.induction with
  | empty => exact ⟨ofAut.comp τ, fun γ => (τ γ).2.1, fun γ c c' e t => smul_le.1 congr($e t).le, by simp⟩
  | insert t s _ ih =>
    obtain ⟨g, n, a, b⟩ := ih
    let e := G.proj c₀ t
    have k γ u : e (g γ (e u)) = e (g γ u) := (sub_eq_zero.1 (by
      rw [← map_sub, ← map_sub]; exact (G.proj_eq ..).2 ⟨zero_mem _, by rw [sub_zero]; exact G.mem_above _ (a γ _ _ (h γ)) (G.sub_mem ..)⟩)).symm
    have k₁ u : e (e u) = e u := by simpa using k 1 u
    have k₂ γ δ u : e (g γ (g δ (e u))) = e (g γ (g δ u)) := by simpa using k (γ * δ) u
    have keeps {γ c c' t} (h : ∀ x ∈ G.q c t, g γ x ∈ G.q c' t) x (m : x ∈ G.q c t) : (e * g γ + g γ * (1 - e)) x ∈ G.q c' t := add_mem (G.proj_keeps _ _ _ _ (h x m)) (h _ (by rw [sub_eq_add_neg]; exact add_mem m (neg_mem (G.proj_keeps _ _ _ _ m))))
    refine ⟨⟨⟨fun γ => e * g γ + g γ * (1 - e), by simp⟩, fun γ δ => Lin.Map.ext fun u => by simp [k, k₁, k₂]⟩,
      fun γ => ((G.neutral_proj ..).comp (n γ)).add ((n γ).comp (.sub .one (G.neutral_proj ..))), fun γ c c' p t => keeps (a γ c c' p t),
      (Finset.forall_mem_insert ..).2 ⟨fun γ x m => by simp [e, G.proj_fix _ _ m, G.proj_mem], fun t m γ => keeps (b t m γ)⟩⟩

theorem exists_graded (h : ∀ γ, τ γ • G.q (-c₀) = G.q (-c₀)) {ε : ℝ} (p : 0 < ε) : ∃ σ : H →* Aut L,
    (∀ γ c c', τ γ • G.q c = G.q c' → σ γ • G.q c = G.q c') ∧ ∀ γ, d2 (σ γ • G.q c₀) (G.q c₀) ≤ ε := by
  obtain ⟨z, f, d, -, -, k⟩ := exists_isFinite (G.q c₀) (half_pos p)
  let P (X : L.Sub Unit) (s : Finset ℝ) := ∀ σ : Aut L, (∀ t ∈ s, σ • G.q c₀ t = G.q c₀ t) → σ • X = X
  have := k (fun X => ∀ᶠ s in atTop, P X s) ⟨by simp [P], by simp [P],
    fun a b => (a.and b).mono fun _ h σ k => by simp [h.1 σ k, h.2 σ k], fun a b => (a.and b).mono fun _ h σ k => by simp [h.1 σ k, h.2 σ k]⟩
    fun t => (eventually_ge_atTop {t}).mono fun s l σ h => h t (by simpa using l)
  obtain ⟨s, fix⟩ := ((eventually_all_finite f (p := P)).2 (Set.forall_mem_range.2 this)).exists
  obtain ⟨g, n, a, b⟩ := G.exists_blocks τ h s
  refine ⟨toAut g n, fun γ c c' => G.smul_eq_of_mem (toAut g n) (P := fun γ c c' => τ γ • G.q c = G.q c') (fun γ c c' e => by simp [← e]) a, fun γ => ?_⟩
  have e : toAut g n γ • z = z := Flag.ext fun t => fix _ ⟨t, rfl⟩ _ fun t m => Split.smul_eq (smul_le.2 (b t m γ)) (smul_le.2 (b t m γ⁻¹))
  grw [d2_triangle _ (toAut g n γ • z), Aut.d2_smul, e, d2_comm]; linarith

end Gauss

theorem layers (R : Finset I) (c c' : I → ℝ) {P : (I →₀ ℝ) → (I →₀ ℝ) → Prop} (zero : P 0 0)
    (step : ∀ d d' τ, ∀ a ≥ (0 : ℝ), P d d' → P (d + a • ones {i ∈ R | τ ≤ c i}) (d' + a • ones {i ∈ R | τ ≤ c' i})) (τ : ℝ) :
    P (.indicator R fun i _ => max (c i - τ) 0) (.indicator R fun i _ => max (c' i - τ) 0) := by
  classical
  obtain ⟨V, h⟩ : ∃ V : Finset ℝ, ∀ i ∈ R, (c i ≤ τ ∨ c i ∈ V) ∧ (c' i ≤ τ ∨ c' i ∈ V) := ⟨R.image c ∪ R.image c', by grind⟩
  induction V using Finset.induction_on_min generalizing τ with
  | empty => convert zero <;> ext i <;> simp <;> grind
  | insert σ V lt ih =>
    obtain l | l := le_or_gt σ τ; exact ih τ (by grind)
    convert step _ _ σ (σ - τ) (by linarith) (ih σ (by grind)) using 1 <;> ext i <;> simp [ones_apply] <;> grind

def gatesOn (A : Type) (T : Set I) : Subgroup (Gate I A) := ⟨⟨⟨{γ | GateOn T γ.1}, GateOn.mul⟩, GateOn.one⟩, GateOn.inv⟩

theorem Gauss.exists_loose (G : Gauss L ℕ) (Λ : Limit.Power L L') (τ : Gate ℕ (Fin ℓ) →* Aut L)
    (h : ∀ γ (T T' : Finset ℕ), Takes γ T T' → τ γ • G.q (ones T) = G.q (ones T')) : Nonempty (Loose L' ℓ ℕ) := by
  classical
  have le := Nat.hyperfilter_le_atTop
  choose σ keep near using fun n => G.exists_graded (c₀ := -ones (.range n)) (τ.comp (gatesOn _ (Finset.range n : Set ℕ)).subtype)
    (fun γ => by rw [neg_neg]; exact h _ _ _ fun x y => (GateOn.eqOn γ.2).symm) (Nat.one_div_pos_of_nat (n := n))
  let ρ (n : ℕ) (γ : Gate ℕ (Fin ℓ)) := if m : GateOn (Finset.range n : Set ℕ) γ.1 then σ n ⟨γ, m⟩ else 1
  have eq {n : ℕ} {γ : Gate ℕ (Fin ℓ)} (m : GateOn (Finset.range n : Set ℕ) γ.1) : ρ n γ = σ n ⟨γ, m⟩ := dite_eq_left m
  have big (T : Finset ℕ) := tendsto_finset_range.eventually_ge_atTop T
  have ev (γ : Gate ℕ (Fin ℓ)) : ∀ᶠ n in atTop, GateOn (Finset.range n) γ.1 := let ⟨T, g⟩ := Gate.exists_finset γ; (big T).mono fun _ l => g.mono l
  obtain ⟨g, t⟩ := exists_hom Λ.toEquivariantLimit ρ (fun γ δ => le (((ev γ).and (ev δ)).mono fun n ⟨a, b⟩ => by
    rw [eq a, eq b, eq (γ := γ * δ) (a.mul b), ← map_mul]; rfl)) fun _ => exists_on_family _
  refine ⟨G.map Λ.emb, g, fun {γ c c'} r => smul_eq_of_tends (t γ) (tends_const Λ _) (tends_const Λ _) (unifSq_const _) (unifSq_const _) (.mono_left ?_ le)⟩
  have low (c : ℕ →₀ ℝ) : ∀ᶠ m in atTop, ∀ i, -c i ≤ m := by simpa using (eventually_all_finite c.finite_range).2 fun x _ => eventually_ge_atTop (-x)
  obtain ⟨m, p, a, a'⟩ := ((eventually_ge_atTop 0).and ((low c).and (low c'))).exists
  refine squeeze_zero' (.of_forall fun _ => d2_nonneg ..) ?_ (by simpa only [mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul m)
  filter_upwards [ev γ, big c.support, big c'.support] with n k s s'
  have e := layers (.range n) c c' (P := fun d d' => τ γ • G.q d = G.q d') (by simp [G.additive.zero]) (fun d d' t a p e => by
    rw [G.additive, G.additive, G.smul _ p, G.smul _ p, Aut.smul_add, e, smul_comm, h]
    convert (r t).inter k using 1 <;> ext <;> simp [and_comm]) (-m)
  have cut {c : ℕ →₀ ℝ} (s : c.support ≤ .range n) (a : ∀ i, -c i ≤ m) :
      G.q c = G.q (.indicator (.range n) fun i _ => max (c i - -m) 0) + m • G.q (-ones (.range n)) := by
    rw [← G.smul _ p, ← G.additive]; congr 1; ext i; have := @s i; have := a i; simp [ones_apply] at *; grind
  rw [eq k, cut s a, cut s' a', Aut.smul_add, keep n ⟨γ, k⟩ _ _ e, smul_comm]
  grw [d2_add_add_le, d2_smul _ _ p, near]; simp

theorem exists_loose (swaps : (Neutral : Class L).HasSwaps) :
    ∃ (L' : Lin) (_ : World L') (_ : Ext L L'), ∀ (ℓ) [NeZero ℓ], Readings.Rough L ℓ → Nonempty (Loose L' ℓ ℕ) := by
  obtain ⟨K, _, ⟨Λ⟩⟩ := Limit.exists_power L
  obtain ⟨M, w, ⟨Γ⟩⟩ := Limit.exists_power K
  exact ⟨M, w, Γ.emb.comp Λ.emb, fun ℓ _ R => let ⟨G, τ, h⟩ := exists_positive swaps Λ R; G.exists_loose Γ τ h⟩

end GaussianFoundations.Motives.Split
end
end

-- Motives/Readings/Splitting/Transport.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Split
open Filter Topology ProbabilityTheory GaussianFoundations.Flag
variable {L L' : Lin} [World L] [World L'] {ℓ : ℕ} {I I' : Type}

def restrict (R : SitedCharts L ℓ I') (e : I ↪ I') : SitedCharts L ℓ I where
  gate := R.gate.comp (pushHom e)
  q c := R.q (c.embDomain e)
  neutral_q _ := R.neutral_q _
  law_q c := by rw [R.law_q, Finsupp.sum_embDomain]
  pair_q c c' := by simp [R.pair_q, Finsupp.sum_embDomain]
  gate_q {γ _ _} r := by
    simp only [Finsupp.embDomain_eq_mapDomain]; exact R.gate_q ((moves_push e (gateOn_univ_of_gate γ)).relates e.injective.injOn le_top le_top r)
  site := e.trans R.site
  on_q c := by simpa [Set.image_image] using R.on_q (c.embDomain e)
  on_gate g := by simpa [Set.image_image, pushHom] using R.on_gate (moves_push e g).gateOn_image

def transport (R : SitedCharts L ℓ I) (φ : Emb L L') (u : I ↪ Site) (o : ∀ {ι : Type} [Finite ι] {T} {X : L.Sub ι}, On (R.site '' T) X → On (u '' T) (φ X))
    (n : ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, Neutral X → Neutral (φ X)) : SitedCharts L' ℓ I where
  gate := toAut ((φ.onEnd Unit).toMonoidHom.comp (ofAut.comp R.gate)) fun γ => by have := n (R.gate γ).2.1; rwa [Hom.map_graph] at this
  q c := (R.q c).map (.ofEmb φ)
  neutral_q c t := n (R.neutral_q c t)
  law_q c := ((Map.isEmb_ofEmb φ).law _).trans (R.law_q c)
  pair_q c c' := ((Map.isEmb_ofEmb φ).pair ..).trans (R.pair_q c c')
  gate_q r := Flag.ext fun t => φ.map_image.symm.trans (let hCongr1 := R.gate_q r; congr(φ (($hCongr1) t)))
  site := u
  on_q c t := o (R.on_q c t)
  on_gate g := by have := o (R.on_gate g); rwa [Hom.map_graph] at this

theorem exists_limit {J : Type} {𝒰 : Ultrafilter J} {L : J → Lin} {a : J → ℝ} [∀ n, World (L n)] [Countable I] [NeZero ℓ] (Λ : EquivariantLimit 𝒰 L a L')
    (R : ∀ n, SitedCharts (L n) ℓ I) : Nonempty (SitedCharts L' ℓ I) := by
  obtain ⟨u, inj, -⟩ := Site.exists_new I Set.countable_empty
  have ex n : ∃ R : SitedCharts (L n) ℓ I, R.site = ⟨u, inj⟩ := by
    obtain ⟨g, e⟩ := Site.exists_perm (u := (R n).site) (v := u) (by simp [inj.eq_iff])
    exact ⟨transport (R n) (perm g) ⟨u, inj⟩ (fun h => by simpa [Set.image_image, e] using On.image h g) (neutral_perm g).2, rfl⟩
  choose R e using ex
  obtain ⟨τ, g⟩ := exists_hom Λ (fun n => (R n).gate) (by simp) fun γ =>
    ⟨u '' .univ, Set.countable_univ.image _, fun n => by simpa [e] using (R n).on_gate (gateOn_univ_of_gate γ)⟩
  choose q U t law n o using fun c : I →₀ ℝ => exists_tends_of_law Λ (y := fun n => (R n).q c) (S := u '' c.support)
    (memLp_id_gaussianReal (μ := 0) (v := (c.sum fun _ a => a ^ 2).toNNReal) 2) (by simp [Charts.law_q]) ((Set.to_countable _).image _)
    (fun n => by simpa [e] using (R n).on_q c) fun n => (R n).neutral_q c
  exact ⟨⟨τ, q, n, law, fun c c' => tendsto_nhds_unique ((t c).pair (t c') (U c) (U c')) (by simp [Charts.pair_q]),
    fun r => smul_eq_of_tends (g _) (t _) (t _) (U _) (U _) (by simp [Charts.gate_q _ r])⟩, ⟨u, inj⟩, o,
    fun k => Λ.on_of_to (g _) fun n => e n ▸ (R n).on_gate k⟩

theorem hasReadings [h : Readings.HasEntropy] (k : ∀ (ℓ) [Fact (1 < ℓ)] (I : Type) [Countable I] [Infinite I], Nonempty (SitedCharts L ℓ I)) : HasReadings L :=
  ⟨fun ℓ _ I _ _ => (k ℓ I).elim fun R => ⟨R, h.out R⟩⟩

end GaussianFoundations.Motives.Split
end
end

-- Motives/Readings/Splitting/Reconstruction.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Split
open Filter Topology MeasureTheory ProbabilityTheory GaussianFoundations.Flag Finsupp
variable {L K : Lin} [World L] [World K] {ℓ : ℕ}

structure Even (L : Lin) [World L] (ℓ : ℕ) extends SitedCharts L ℓ Site where
  site_eq : site = .refl _
  perm_q (g : Equiv.Perm Site) (ξ t) : perm g (q ξ t) = q (ξ.equivMapDomain g) t
  perm_graph_gate {γ δ : Gate Site (Fin ℓ)} (g : Equiv.Perm Site) : (∀ x, δ.1 x ∘ g = γ.1 (x ∘ g)) → perm g (Aut.graph (gate γ)) = Aut.graph (gate δ)

def tail (t : ℝ) : ℝ := (gaussianReal 0 1).real (.Ici t)

theorem tail_neg (t) : tail (-t) = 1 - tail t := by
  have := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
  rw [tail, tail, ← probReal_compl_eq_one_sub measurableSet_Ici, Set.compl_Ici, measureReal_congr Iio_ae_eq_Iic]
  simpa [gaussianReal_map_neg] using map_measureReal_apply (μ := gaussianReal 0 1) measurable_neg (measurableSet_Ici (a := -t))

theorem tail_pos (t) : 0 < tail t := ENNReal.toReal_pos (fun h => by simpa using gaussianReal_absolutelyContinuous' 0 one_ne_zero h) (by simp)

theorem tendsto_tail (t) : Tendsto tail (𝓝[<] t) (𝓝 (tail t)) := (tail_left _ t).mono_left (nhdsWithin_mono _ Set.Iio_subset_Iic_self)

theorem integrable_fourth : Integrable (fun x => x ^ 4) (gaussianReal 0 1) := by
  simpa [(show ∀ x : ℝ, |x|^4 = x^4 from fun x => by rw [show (4 : ℕ) = 2*2 from rfl, pow_mul, pow_mul, sq_abs])] using (memLp_id_gaussianReal' (μ := 0) (v := 1) (4 : ℕ) (by simp)).integrable_norm_pow'

namespace Loose
variable (R : Loose L ℓ ℕ) (ξ : Site →₀ ℝ) (a t : ℝ)

def gen (T : Set ℕ) : Set (End L) := {a | (∃ γ : Gate _ _, GateOn T γ.1 ∧ (R.gate γ).1.1 = a) ∨ ∃ c t, (∀ i ∉ T, c i = 0) ∧ R.proj c t = a}

theorem mono : Monotone R.gen := fun _ _ l _ => Or.imp (.imp fun _ => .imp_left (·.mono l)) fun ⟨c, t, h, e⟩ => ⟨c, t, fun i m => h i (mt (@l i) m), e⟩

theorem sends {γ c c'} (r : Relates γ c c') (t) : ∀ x ∈ R.q c t, (R.gate γ).1.1 x ∈ R.q c' t := smul_le.1 (let hCongr1 := R.gate_q r; congr(($hCongr1) t)).le

theorem comm {S T a b} (d : Disjoint S T) (h : a ∈ R.gen S) (k : b ∈ R.gen T) : Commute a b := by
  have e {S T} {γ : Gate _ _} {c : ℕ →₀ ℝ} t (d : Disjoint S T) (g : GateOn S γ.1) (z : ∀ i ∉ T, c i = 0) : Commute (R.proj c t) (R.gate γ).1.1 :=
    have z i m := z i (d.notMem_of_mem_left m)
    R.commute_proj t (R.sends (relates_self g (by simp +contextual [z]))) (R.sends (relates_self g (by simp +contextual [z])))
  obtain ⟨γ, h, rfl⟩ | ⟨c, s, h, rfl⟩ := h <;> obtain ⟨δ, k, rfl⟩ | ⟨c', t, k, rfl⟩ := k
  exacts [(commute_gates h k d).map (ofAut.comp R.gate), (e t d h k).symm, e s d.symm k h,
    R.commute_proj s (fun _ _ => R.proj_keeps _ _ _ _) fun _ _ => R.proj_keeps _ _ _ _]

theorem lies_proj : Lies R.gen ξ.support fun p => R.proj (ξ.mapDomain p) t :=
  ⟨.of_forall fun p => .inr ⟨_, t, fun i m => notMem_support_iff.1 fun k => m (by simpa using mapDomain_support k), rfl⟩,
    fun h => .of_forall fun p => by rw [mapDomain_congr (f := p ∘ _) (g := p) fun s m => congrArg p (h s m)]⟩

theorem eventually_moves {γ : Gate Site (Fin ℓ)} {I : Finset Site} (g : GateOn I γ.1) : ∀ᶠ p in apart, Moves p I γ (push p γ) :=
  let ⟨S, h⟩ := exists_push (I' := ℕ) γ; (eventually_injOn (S ∪ I)).mono fun _ i => h g (by simpa using i)

theorem lies_gen_gate_push {γ : Gate Site (Fin ℓ)} {I : Finset Site} (g : GateOn I γ.1) : Lies R.gen I fun p => (R.gate (push p γ)).1.1 :=
  ⟨(eventually_moves g).mono fun _ m => .inl ⟨_, m.gateOn_image, rfl⟩, fun {σ} h => by
    filter_upwards [(tendsto_place σ).eventually (eventually_moves g), eventually_moves g] with p a b
    rw [a.unique b fun s m => congrArg p (h s m)]⟩

def spot : ℕ ↪ Site := Infinite.natEmbedding _

def chain : ℕ → Placement → End L
  | 0, _ => 1
  | n + 1, p => R.proj ((single (spot n) a).mapDomain p) t * chain n p

def testOperatorFamilies : Set (ℕ → Placement → End L) := .range fun x : ℚ × ℚ => R.chain x.1 x.2

variable {a}

theorem rk_single (e : a ^ 2 = 1) (i) : rk (R.q (single i a) t) = tail t := by rw [← law_Ici, R.law_single, e, Real.toNNReal_one, tail]

theorem rk_chain (e : a ^ 2 = 1) (n) : ∀ᶠ p in apart, rk (R.chain a t n p).range ≤ tail t ^ n := by
  let Z n (p : Placement) := (Finset.range n).inf fun j => R.q (single (p (spot j)) a) t
  have le p x : R.chain a t n p x ∈ Z n p := by
    induction n with
    | zero => simp [Z]
    | succ n h =>
      simp only [Z, Lin.Sub.mem_finsetInf, Finset.range_add_one, Finset.forall_mem_insert, chain, mapDomain_single] at h ⊢
      exact ⟨R.proj_mem .., fun j m => R.proj_keeps _ _ _ _ (h j m)⟩
  suffices ∀ᶠ p in apart, rk (Z n p) = tail t ^ n from
    this.mono fun p e => e ▸ rk_mono (Lin.Map.image_le_iff.2 fun x _ => Lin.Map.mem_preimage.2 (le p x))
  clear le
  induction n with
  | zero => simp [Z]
  | succ n h =>
    filter_upwards [h, eventually_injOn ((Finset.range (n + 1)).map spot)] with p h i
    have : GaussianFoundations.Indep (Z n p) (R.q (single (p (spot n)) a) t) := (Apart _).finsetInf fun j m => R.indep (by
      simp at m; exact .mono support_single_subset support_single_subset
        (Finset.disjoint_singleton.2 (i.ne (by simpa using m.le) (by simp) (spot.injective.ne m.ne)))) t t
    rw [pow_succ, ← h, ← R.rk_single t e, ← this.rk_inf, inf_comm]; simp [Z, Finset.range_add_one]

variable {R} (T : Transfer R.gen R.testOperatorFamilies K)

structure Images where
  e : (Site →₀ ℝ) → ℝ → End K
  to_e : ∀ ξ t, T.To (fun p => R.proj (ξ.mapDomain p) t) (e ξ t)
  on_e : ∀ ξ t, On ξ.support (e ξ t).graph
  neutral : ∀ ξ t, Neutral.HasMap (e ξ t)

namespace Images
variable {T} (E : Images T)

def Y (ξ : Site →₀ ℝ) (t : ℝ) : K.Sub Unit := (E.e ξ t).graph.comap (.pull fun _ => ())

variable {ξ t}

theorem mem_Y {x} : x ∈ E.Y ξ t ↔ E.e ξ t x = x := by simp [Y, Lin.Map.mem_graph]

theorem mem_of_to {a f} (h : T.To a f) (k : ∀ᶠ p in apart, ∀ x, a p x ∈ R.q (ξ.mapDomain p) t) (x) : f x ∈ E.Y ξ t :=
  E.mem_Y.2 (let hCongr1 := T.eq (T.mul (E.to_e ξ t) h) h (k.mono fun _ => R.proj_mul _ _); congr(($hCongr1) x))

theorem le {η : Site →₀ ℝ} {s} (h : ∀ p : Placement, R.q (ξ.mapDomain p) t ≤ R.q (η.mapDomain p) s) : E.Y ξ t ≤ E.Y η s := fun x m =>
  E.mem_Y.1 m ▸ E.mem_of_to (E.to_e ξ t) (.of_forall fun p _ => h p (R.proj_mem ..)) x

theorem perm_Y (g : Equiv.Perm Site) (ξ t) : perm g (E.Y ξ t) = E.Y (ξ.equivMapDomain g) t := by
  rw [Y, Hom.map_comap, T.perm_eq (R.lies_proj ξ t) (fun _ => size_zero.2 (R.neutral_proj ..)) (E.to_e ξ t) (E.to_e (ξ.equivMapDomain g) t)
    (.of_forall fun _ => by rw [equivMapDomain_eq_mapDomain, mapDomain_comp]), Y]

theorem same (s u a t) : rk (E.Y (single s a) t) = rk (E.Y (single u a) t) := by rw [← (perm (Equiv.swap s u)).rk_eq, perm_Y]; simp

theorem on_Y (ξ : Site →₀ ℝ) (t) : On ξ.support (E.Y ξ t) := Class.comap _ (E.on_e ξ t)

theorem indep {s u} (n : s ≠ u) (a b t) : GaussianFoundations.Indep (E.Y (single s a) t) (E.Y (single u b) t) :=
  On.indep (E.on_Y ..) (E.on_Y ..) (Finset.disjoint_coe.2 (.mono support_single_subset support_single_subset (Finset.disjoint_singleton.2 n)))

theorem rk_le (s) {a : ℚ} (e : (a : ℝ) ^ 2 = 1) (t) : rk (E.Y (single s a) t) ≤ tail t := by
  refine ge_of_tendsto (tendsto_tail t) (eventually_mem_nhdsWithin.mono fun u (l : u < t) => ?_)
  obtain ⟨r, l, l'⟩ := exists_rat_btwn l
  refine (rk_mono (E.le fun _ => Flag.step_le _ l'.le)).trans (le_trans ?_ (measureReal_mono (Set.Ici_subset_Ici.2 l.le)))
  refine T.test ⟨(a, r), rfl⟩ (tail_pos r).le (R.rk_chain r e) fun n => ?_
  let Z n := (Finset.range n).inf fun j => E.Y (single (spot j) a) r
  suffices ∃ f, T.To (R.chain a r n) f ∧ (∀ x ∈ Z n, f x = x) ∧ rk (Z n) = rk (E.Y (single s a) r) ^ n from
    this.imp fun f ⟨t, h, e⟩ => ⟨t, e ▸ rk_mono fun x m => Lin.Map.mem_image.2 ⟨x, trivial, h x m⟩⟩
  induction n with
  | zero => exact ⟨1, T.one, by simp [Z]⟩
  | succ n ih =>
    obtain ⟨f, t, h, e⟩ := ih
    have i : GaussianFoundations.Indep (Z n) (E.Y (single (spot n) a) r) := (Apart _).finsetInf fun j m => E.indep (spot.injective.ne (Finset.mem_range.1 m).ne) ..
    rw [show Z (n + 1) = Z n ⊓ E.Y (single (spot n) a) r by simp [Z, Finset.range_add_one, inf_comm]]
    exact ⟨_, T.mul (E.to_e ..) t, fun x m => (congrArg _ (h x m.1)).trans (E.mem_Y.1 m.2), by rw [i.rk_inf, e, E.same (spot n) s, pow_succ]⟩

theorem sup (ξ t) : E.Y ξ t ⊔ E.Y (-ξ) (-t) = ⊤ := top_le_iff.1 fun x _ => Lin.Sub.mem_sup_iff_sub.2
  ⟨_, E.mem_of_to (E.to_e ξ t) (.of_forall fun _ => R.proj_mem _ _) x, E.mem_of_to (T.sub T.one (E.to_e ξ t)) (.of_forall fun p x => by
    rw [show (-ξ).mapDomain p = -ξ.mapDomain p from map_neg (mapDomain.addMonoidHom p) ξ]; exact (R.q _).above_le _ (R.sub_mem _ t x)) x⟩

theorem rk_eq (s t) : rk (E.Y (single s 1) t) = tail t ∧ rk (E.Y (-single s 1) (-t)) = tail (-t) := by
  have a := E.rk_le s (a := 1) (by simp) t
  have b := E.rk_le s (a := -1) (by simp) (-t)
  have c := E.sup (single s 1) t ▸ rk_sup_le (E.Y (single s 1) t) (E.Y (-single s 1) (-t))
  simp at a b c; constructor <;> linarith [tail_neg t]

theorem inf (ξ η s t) : E.Y ξ s ⊓ E.Y η t ≤ E.Y (ξ + η) (s + t) := fun x m => by
  have := E.mem_of_to (ξ := ξ + η) (t := s + t) (T.mul (E.to_e ξ s) (E.to_e η t)) (.of_forall fun p x => by
    rw [mapDomain_add, R.additive]; exact inf_le_add (R.q _) (R.q _) le_rfl ⟨R.proj_mem .., R.proj_keeps _ _ _ _ (R.proj_mem ..)⟩) x
  rwa [Lin.Map.mul_apply, E.mem_Y.1 m.2, E.mem_Y.1 m.1] at this

def steps : TestsBoundedBy.Steps K where
  Y := E.Y
  neutral _ _ := Class.comap _ (E.neutral ..)
  on := E.on_Y
  anti _ _ _ l := E.le fun _ => Flag.step_le _ l
  inf := E.inf
  zero {t} p := le_bot_iff.1 fun x m => by
    have := T.eq (E.to_e 0 t) (T.sub T.one T.one) (.of_forall fun _ => Lin.Map.ext fun x => by
      simpa [R.additive.zero, Flag.zero_apply, p.not_ge] using R.proj_mem 0 t x)
    simpa [this] using (E.mem_Y.1 m).symm
  sup := E.sup
  smul ξ t c p := by apply le_antisymm <;> exact E.le fun _ => by rw [mapDomain_smul, R.smul _ p.le, Flag.smul_apply _ p]
  same := E.same
  fourth := ⟨spot 0, (((TestsBoundedBy.integrable_iff (R.additive.add_neg (single 0 1))).1 (R.law 0 ▸ integrable_fourth)).mul_left 2).of_nonneg_of_le
    (fun _ => sub_nonneg.2 (rk_le_one _)) fun k => by
      have a := rk_sup_add_inf (E.Y (single (spot 0) 1) (-√√k)) (E.Y (-single (spot 0) 1) (-√√k))
      rw [(E.rk_eq ..).1, (E.rk_eq ..).2] at a
      grw [rk_mono (inf_le_left (a := R.q _ _)), R.rk_single _ (one_pow 2), rk_top, Nat.card_unique, Nat.cast_one]
      linarith [rk_le_one (E.Y (single (spot 0) 1) (-√√k) ⊔ E.Y (-single (spot 0) 1) (-√√k))]⟩
  ne := ⟨spot 0, spot 1, 1 + 1, by simp, fun h => by
    have l := rk_mono (E.inf (single (spot 0) 1) (-single (spot 1) 1) 1 1)
    have e := (E.rk_eq (spot 1) (-1)).2
    rw [neg_neg, ← single_neg] at e
    rw [h, ← single_neg, (E.indep (spot.injective.ne zero_ne_one) 1 (-1) 1).rk_inf, e, (E.rk_eq _ 1).1, rk_bot] at l
    exact l.not_gt (mul_pos (tail_pos _) (tail_pos _))⟩

theorem law_flag (s) : (E.steps.flag (single s 1)).law = gaussianReal 0 1 := by
  have e : (E.steps.raw (single s 1)).law = gaussianReal 0 1 := ext_tail _ _ fun t => (law_Ici ..).trans
    (tendsto_nhds_unique (((continuous_rk.tendsto _).comp (E.steps.tendsto ..)).congr (E.rk_eq s · |>.1)) (tendsto_tail t))
  simp [TestsBoundedBy.Steps.flag, (moments_of_law e).1, e]

end Images

include T in
theorem exists_even : Nonempty (Even K ℓ) := by
  have size (τ : Aut L) : Size τ.1.1 0 := size_zero.2 τ.2.1
  have neutral {f} (h : Size f (T.div 0)) : Neutral.HasMap f := size_zero.1 (map_zero T.div ▸ h)
  choose e t o n using fun ξ t => T.exists_to (R.lies_proj ξ t) fun _ => size_zero.2 (R.neutral_proj ..)
  have E : Images T := ⟨e, t, o, (neutral <| n · ·)⟩
  choose g t _ n using fun γ : Gate Site (Fin ℓ) => T.exists_to (R.lies_gen_gate_push (Gate.exists_finset γ).choose_spec) fun _ => size _
  have big (γ : Gate Site (Fin ℓ)) : ∀ᶠ I : Finset Site in atTop, GateOn I γ.1 :=
    let ⟨I, g⟩ := Gate.exists_finset γ; (eventually_ge_atTop I).mono fun _ l => g.mono l
  have mul (γ δ : Gate Site (Fin ℓ)) : ∀ᶠ p in apart, push p (γ * δ) = push p γ * push p δ := by
    obtain ⟨I, a, b⟩ := ((big γ).and (big δ)).exists
    filter_upwards [eventually_moves a, eventually_moves b, eventually_moves (γ := γ * δ) (a.mul b)] with p a b c using c.unique (a.mul b) (Set.eqOn_refl ..)
  let τ := toAut ⟨⟨g, T.eq (t 1) T.one ((mul 1 1).mono fun p e => by rw [mul_one, left_eq_mul] at e; simp [e])⟩,
    fun γ δ => T.eq (t _) (T.mul (t γ) (t δ)) ((mul γ δ).mono fun p e => by simp [e])⟩ (neutral <| n ·)
  have sends {γ c c'} (r : Relates γ c c') s : τ γ • E.Y c s ≤ E.Y c' s := smul_le.2 fun x m => by
    obtain ⟨I, a, l, l'⟩ := ((big γ).and ((eventually_ge_atTop c.support).and (eventually_ge_atTop c'.support))).exists
    refine E.mem_Y.1 m ▸ E.mem_of_to (T.mul (t γ) (E.to_e c s)) ?_ x
    filter_upwards [eventually_moves a, eventually_injOn I] with p a i x using R.sends (a.relates i l l' r) s _ (R.proj_mem ..)
  let S := E.steps
  let G : Gauss K Site := ⟨S.flag, S.neutral_flag, S.additive, (S.flag_smul ·), E.law_flag, id, S.on_flag⟩
  exact ⟨{
    gate := τ, q := S.flag, neutral_q := G.neutral, law_q := G.law_q, pair_q := G.pair_q, site := .refl _, site_eq := rfl
    gate_q {γ _ _} r := Flag.ext fun t => by
      simpa using S.emb_flag (Aut.emb (τ γ)) (fun t => (Aut.emb_unit ..).trans (Split.smul_eq (sends r t) (map_inv τ γ ▸ sends (Relates.inv r) t))) t
    on_q c t := by simpa using S.on_flag c t
    on_gate {γ V} k := by
      obtain ⟨I, a⟩ := Gate.exists_finset γ
      classical
      have b : GateOn ↑{s ∈ I | s ∈ V} γ.1 := ⟨fun x s m => by by_cases i : s ∈ I; exacts [k.writes x s (by simpa [i] using m), a.writes x s i], fun e s m => by
        simp at m
        exact dependsOn_inter (k := (γ.1 · s)) (fun _ _ e => a.reads e m.1) (fun _ _ e => k.reads e m.2) fun i m => e (by simpa using m)⟩
      obtain ⟨f, u, o, -⟩ := T.exists_to (R.lies_gen_gate_push b) fun _ => size _
      exact On.mono (T.eq u (t γ) (by simp) ▸ o : On _ (g γ).graph) (by simp +contextual [Set.subset_def])
    perm_q g ξ := S.emb_flag _ (E.perm_Y g ξ)
    perm_graph_gate {γ δ} σ h := by
      obtain ⟨I, a⟩ := Gate.exists_finset γ
      have m : Moves σ I γ δ := .change ⟨gateOn_univ_of_gate γ, by simp, fun x s _ => congrFun (h x) s⟩ a σ.injective.injOn
      refine T.perm_eq (R.lies_gen_gate_push a) (fun _ => size _) (t γ) (t δ) ?_
      filter_upwards [(tendsto_place σ).eventually (eventually_moves a), eventually_moves (I := I.image σ) (γ := δ) (by simpa using m.gateOn_image)] with p x y
      rw [x.unique (m.comp (by simpa using y)) (Set.eqOn_refl ..)] }⟩

end Loose
end GaussianFoundations.Motives.Split
end
end

-- Motives/Readings/Splitting/BinaryDigitsBits.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Split
open MeasureTheory ProbabilityTheory Equiv TestsBoundedBy
variable {L : Lin} [World L]

theorem hasKurtosisBound_of_law {y : L.SubspaceFlag} {v} (h : y.law = gaussianReal 0 v) : HasKurtosisBound (∫ x, x ^ 4 ∂gaussianReal 0 1) y := by
  have e : y.law = (gaussianReal 0 1).map (‖y‖ * ·) := by
    rw [h, gaussianReal_map_const_mul, mul_zero, mul_one]; exact congrArg _ (NNReal.eq (moments_of_law h).2.symm)
  rw [HasKurtosisBound, e, integrable_map_measure (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop)]
  simp only [Function.comp_def, mul_pow, integral_const_mul]
  exact ⟨integrable_fourth.const_mul _, le_of_eq (by ring)⟩

theorem Even.exists_bits (R : Even L 2) : ∃ B : Statement.BitPermutationGraphs L, B.q = R.q := by
  let b := finTwoEquiv
  let c : Perm (Site → Bool) ≃* Perm (Site → Fin 2) := (Equiv.piCongrRight fun _ => b.symm).permCongrHom
  have ap γ x s : c γ x s = b.symm (γ (b ∘ x) s) := rfl
  have lies {I γ} (h : IsGate I γ) : GateOn I (c γ) :=
    ⟨fun x s m => by simp [ap, h.writes _ s m], fun e s m => congrArg b.symm (h.reads _ _ (fun _ m => congrArg b (e m)) s m)⟩
  obtain ⟨w, e⟩ : ∃ w : _ → Gate Site (Fin 2), ∀ {I : Finset Site} {γ}, IsGate I γ → (w γ).1 = c γ := by
    classical
    exact ⟨fun γ => if h : c γ ∈ Gate _ _ then ⟨_, h⟩ else 1, fun h => by simp [show c _ ∈ Gate _ _ from ⟨_, Finset.finite_toSet _, lies h⟩]⟩
  have o {I : Finset Site} {γ} (h : IsGate I γ) : On I (Aut.graph (R.gate (w γ))) := by simpa [R.site_eq] using R.on_gate (e h ▸ lies h)
  have sends {γ ξ η} (r : Relates γ ξ η) t := smul_le.1 (show R.gate γ • R.q ξ t ≤ R.q η t from (let hCongr1 := R.gate_q r; congr(($hCongr1) t)).le)
  exact ⟨{
    gate γ := toEnd (R.gate (w γ)).1.1
    gate_one := by simp [show w 1 = 1 from Subtype.ext ((e (I := ∅) ⟨by simp, by simp⟩).trans c.map_one)]
    gate_mul {_ γ δ} h k := by simp [show w (γ * δ) = w γ * w δ from Subtype.ext (by simp [e h, e k, e (isGate_mul h k)])]
    graph γ := Aut.graph (R.gate (w γ))
    mem_graph _ := isGraph_toEnd _
    const_graph h := ⟨o h, (R.gate _).2.1⟩
    gatePreservesOfSupportedCompl {_ _ _ γ X} h k x m := by
      rw [← Aut.emb_eq_self (X := X) ⟨_, o h, k⟩, Aut.emb_eq]; exact Lin.Map.mem_image.2 ⟨x, m, Local.diagMap_apply ..⟩
    perm_graph {I γ δ} g h k := R.perm_graph_gate g fun x => by
      have d : IsGate ↑(I.image g) δ := by
        convert isGate_conj_bits h g; simp; exact Equiv.ext fun x => (g.eq_comp_symm _ _).2 (k x)
      rw [e h, e d]; exact congrArg (b.symm ∘ ·) (k (b ∘ x))
    q := R.q
    const_q ξ t := ⟨by simpa [R.site_eq] using R.on_q ξ t, R.neutral_q ξ t⟩
    perm_q := R.perm_q
    q_add := R.q_add
    mean_q := R.mean_q
    pair_q := R.pair_q
    gate_q t h k := sends (relates_self (e h ▸ lies h) k) t
    move_q {I g γ} ξ t h k := by
      obtain rfl : bits g = γ := Equiv.ext fun x => (g.comp_symm_eq _ _).2 (k x).symm
      exact sends (relates_perm g fun x => funext fun s => by simp [e (isGate_bits (I := (I : Set Site)) h), ap]) t }, rfl⟩

end GaussianFoundations.Motives.Split
end
end

-- Motives/Readings/Splitting/Main.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Split
open Filter TestsBoundedBy
variable {L K : Lin} [World L] [World K] {A : Type} [Ring A]

def Transfer.comap {gen gen' : Set ℕ → Set (End L)} {tests hcircuitOfLevel} (T : Transfer gen tests K) (e : Site ↪ Site)
    (h : ∀ S, ∀ a ∈ gen' S, (move e).onEnd Unit a ∈ gen S)
    (k : ∀ a : ℕ → Placement → End L, a ∈ hcircuitOfLevel → (fun n p => (move e).onEnd Unit (a n p)) ∈ tests) :
    Transfer gen' hcircuitOfLevel K where
  To a := T.To fun p => (move e).onEnd Unit (a p)
  one := by simpa using T.one
  mul a b := by simpa using T.mul a b
  sub a b := by simpa using T.sub a b
  eq a b e := T.eq a b (e.mono fun _ => congrArg _)
  toDivHom := T.toDivHom
  exists_to l s := T.exists_to ⟨l.mem.mono fun _ => h _ _, fun f => (l.fixed f).mono fun _ => congrArg _⟩ fun p => size_move e (s p)
  test m p r := T.test (k _ m) p fun n => (r n).mono fun p l => by rw [← (move e).rk_eq, Hom.map_image] at l; simpa using l
  swap s t := T.swap s t

theorem exists_tight (R : ∀ ℓ : {ℓ // 1 < ℓ}, Loose L ℓ ℕ) (f : A →+* End L) (b : ∀ a, ∃ D, Size (f a) D) (s : Site) :
    ∃ (K : Lin) (_ : World K) (d : DivHom L K) (g : A →+* End K), (Neutral : Class K).HasSwaps ∧ (∀ ℓ > 1, Nonempty (Even K ℓ)) ∧
      (∀ a, On {s} (g a).graph) ∧ (∀ a b, f a = f b → g a = g b) ∧ ∀ a D, Size (f a) D → Size (g a) (d.div D) := by
  obtain ⟨e⟩ : Nonempty (({ℓ // 1 < ℓ} ⊕ ℕ) × Site ≃ Site) := Cardinal.eq.1 (by
    rw [← Cardinal.mul_def]; exact Cardinal.mul_eq_right (by simp) (Cardinal.mk_le_aleph0.trans (by simp)) (Cardinal.mk_ne_zero _))
  let u k : Site ↪ Site := ⟨fun s => e (k, s), fun _ => by simp⟩
  let μ k := (move (L := L) (u k)).onEnd Unit
  have far {k l} a b (n : k ≠ l) : Commute (μ k a) (μ l b) :=
    commute_of_indep (by
      simpa [μ] using On.indep (on_move (u k) a.graph) (on_move (u l) b.graph) (Set.disjoint_range_iff.2 fun _ _ h => n (congrArg Prod.fst (e.injective h))))
  let gen (S : Set ℕ) := {x | (∃ ℓ, ∃ a ∈ (R ℓ).gen S, μ (.inl ℓ) a = x) ∨ ∃ n ∈ S, ∃ a, μ (.inr n) a = x}
  have lies a : Lies gen {s} fun p => μ (.inr (p s)) a := ⟨.of_forall fun p => .inr ⟨_, by simp, a, rfl⟩, fun h => by simp [h s]⟩
  obtain ⟨K, w, swaps, ⟨T⟩⟩ := exists_transfer (gen := gen) (tests := ⋃ ℓ, (fun a n p => μ (.inl ℓ) (a n p)) '' (R ℓ).testOperatorFamilies)
    (fun _ _ l _ => Or.imp (.imp fun ℓ => .imp fun _ => .imp_left ((R ℓ).mono l ·)) (.imp fun n => .imp_left (@l n))) (by
      rintro S S' _ _ d (⟨k, a, x, rfl⟩ | ⟨k, x, a, rfl⟩) (⟨l, b, y, rfl⟩ | ⟨l, y, b, rfl⟩)
      · obtain rfl | n := eq_or_ne k l; exacts [((R k).comm d x y).map _, far _ _ (by simpa)]
      exacts [far _ _ (by simp), far _ _ (by simp), far _ _ (by simpa using d.ne_of_mem x y)])
    (Set.countable_iUnion fun _ => (Set.countable_range _).image _) (RingHom.pi fun p => μ (.inr (p s))) lies fun _ _ => size_move _
  choose D z using b
  choose g t o _ using fun a => T.exists_to (lies (f a)) fun _ => size_move _ (z a)
  refine ⟨K, w, T.toDivHom, .mk' ⟨⟨g, T.eq (t 1) T.one (by simp)⟩, fun a b => T.eq (t _) (T.mul (t a) (t b)) (by simp)⟩
    (AddMonoidHom.ofMapSub g fun a b => T.eq (t _) (T.sub (t a) (t b)) (by simp)).map_add, swaps,
    fun ℓ l => Loose.exists_even (R := R ⟨ℓ, l⟩) (T.comap (u (.inl ⟨ℓ, l⟩)) (fun _ a m => .inl ⟨_, a, m, rfl⟩) fun a m => Set.mem_iUnion.2 ⟨_, a, m, rfl⟩),
    fun a => On.mono (o a) (by simp), fun a b e => T.eq (t a) (t b) (by simp [e]), fun a D z => ?_⟩
  obtain ⟨x, v, -, k⟩ := T.exists_to (lies (f a)) fun _ => size_move _ z
  rwa [T.eq v (t a) (by simp)] at k

variable [h : Readings.HasRough]

theorem exists_extension_with_readings (swaps : (Neutral : Class L).HasSwaps) (B : Statement.BitPermutationGraphs L) (f : A →+* End L) (b : ∀ a, ∃ D, Size (f a) D) (s : Site) :
    ∃ (K : Lin) (_ : World K) (d : DivHom L K) (g : A →+* End K), (Neutral : Class K).HasSwaps ∧ (∀ ℓ > 1, Nonempty (Even K ℓ)) ∧
      (∀ a, On {s} (g a).graph) ∧ (∀ a b, f a = f b → g a = g b) ∧ ∀ a D, Size (f a) D → Size (g a) (d.div D) := by
  obtain ⟨M, _, φ, k⟩ := exists_loose swaps
  obtain ⟨K, w, d, g, swaps, R, o, e, z⟩ := exists_tight (fun ℓ => have := Fact.mk ℓ.2; (k ℓ (h.out B ℓ).some).some) ((φ.onEnd Unit).comp f)
    (fun a => ⟨_, size_ext φ (b a).choose_spec⟩) s
  exact ⟨K, w, ⟨d.div ∘ₗ φ.div, by simp [φ.div_inf, d.div_inf], by simp [φ.divisorDegree_div, d.divisorDegree_div]⟩, g, swaps, R, o,
    fun a b h => e a b (by simp [h]), fun a D h => z a _ (size_ext φ h)⟩

variable [Readings.HasEntropy]

instance : GaussianBits := ⟨⟨∫ x, x ^ 4 ∂ProbabilityTheory.gaussianReal 0 1, fun F _ _ => by
  obtain ⟨L, _, M, swaps, B, -⟩ := Fields.NumberFieldEmbedding.exists_chargedBits_fourthMomentBound F
  obtain ⟨f, e⟩ := exists_ofEnd M.act M.mem_graph
  have size {a : Large F} {D} (h : SizeLe a.1 D) : Size (f a) (Finsupp.linearCombination ℝ M.div D) :=
    size_iff.2 (e a ▸ ⟨M.bdl_graph a, (M.deg_graph h).ge⟩)
  have b a : ∃ D, Size (f a) D := ⟨_, size (exists_size a).choose_spec⟩
  obtain ⟨K, w, d, g, swaps, R, o, eq, z⟩ := exists_extension_with_readings swaps B f b M.site
  obtain ⟨E⟩ := R 2 one_lt_two
  obtain ⟨B, q⟩ := E.exists_bits
  refine ⟨K, w, ?_, B, fun ξ => q ▸ hasKurtosisBound_of_law (E.law_q ξ), swaps, hasReadings fun ℓ l I _ _ =>
    let ⟨u, inj, _⟩ := Site.exists_new I Set.countable_empty; (R ℓ l.out).map (restrict ·.toSitedCharts ⟨u, inj⟩)⟩
  exact {
    div p := d.div (M.div p)
    div_nonneg p := inf_eq_left.1 (by simpa [M.div_nonneg] using (d.div_inf 0 (M.div p)).symm)
    divisorDegree_div p := (d.divisorDegree_div _).trans (M.divisorDegree_div p)
    div_inf h := by rw [← d.div_inf, M.div_inf h, map_zero]
    site := M.site
    act := toEnd.comp g
    graph a := (g a).graph
    mem_graph _ := isGraph_toEnd _
    on_graph := o
    bdl_graph a := (z a _ (b a).choose_spec).bundle_graph₃
    act_congr h := congrArg toEnd (eq _ _ (Lin.Map.graph_injective (by apply Lin.Sub.ext; intro; rw [e, e, M.mem_graph, M.mem_graph, M.act_congr h])))
    deg_graph h := by simpa [Finsupp.apply_linearCombination, Function.comp_def, deg_top] using (z _ _ (size h)).deg_eq }⟩⟩

instance : ChargedBitReadingsExist where
  existsChargedWorld F _ _ :=
    let ⟨C, h⟩ := GaussianBits.out
    let ⟨L, w, M, B, k, r⟩ := h F
    ⟨L, w, M, C, Fields.NumberFieldEmbedding.hasCharges B k, r⟩
  emb φ e n h := hasReadings fun ℓ _ I _ _ => (h.sited ℓ I).nonempty.map fun R =>
    transport R φ R.site (fun ⟨T, l, c, f⟩ => ⟨T, l, c, fun g k => by rw [← e, f g k]⟩) n
  limit Λ h := hasReadings fun ℓ _ I _ _ => exists_limit Λ fun n => ((h n).sited ℓ I).choose

end GaussianFoundations.Motives.Split
end
end

-- Motives/NumberFields/Embedding/Matrices.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Fields.NumberFieldEmbedding
open NumberField Module Finset Filter Topology TestsBoundedBy
variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E] (i : K →+* Qbar) {n : ℕ}

def below (v : Spot (layer n)) : Spot K := v.map fun w => under i (Function.surjInv (under_surjective (algebraMap (layer n) Qbar)) w)

omit [NumberField K] [NumberField E] in
theorem below_comp (f : E →+* K) (v : Spot (layer n)) : below (i.comp f) v = (below i v).map (under f) := by cases v <;> rfl

omit [NumberField K] in
theorem below_eq (f : K →+* layer n) (v) : below ((algebraMap _ Qbar).comp f) v = v.map (under f) := by
  rw [below_comp]; simp [below, Function.surjInv_eq]

theorem finite_below (u : Spot K) : {v : Spot (layer n) | below i v = u}.Finite :=
  let ⟨s, h, _⟩ := exists_fibre (Rat.castHom (layer n)) (u.map (under (Rat.castHom K)))
  s.finite_toSet.subset fun v (e : _ = u) => (h v).2 (by rw [← e, ← below_comp, ← below_eq]; congr 1; exact Subsingleton.elim ..)

def fibre (n : ℕ) (u : Spot K) : Finset (Spot (layer n)) := (finite_below i u).toFinset

@[simp] theorem mem_fibre {u v} : v ∈ fibre i n u ↔ below i v = u := Set.Finite.mem_toFinset _

theorem eventually_factors : ∀ᶠ n in atTop, ∃ f : K →+* layer n, (algebraMap _ Qbar).comp f = i := by
  let b := finBasis ℚ K
  choose N h using fun k => exists_mem_layer (i (b k))
  refine (eventually_all.2 fun k => eventually_ge_atTop (N k)).mono fun n l => ⟨i.codRestrict (layer n) fun x => ?_, rfl⟩
  simp only [← congrArg i (b.sum_repr x), map_sum, Rat.smul_def, map_mul, map_ratCast]
  exact sum_mem fun k _ => mul_mem (SubfieldClass.ratCast_mem ..) (layer_mono (l k) (h k))

theorem inf_eq_zero {L : Lin} [World L] {U V : L.Div} (u : 0 ≤ U) (v : 0 ≤ V) : U ⊓ V = 0 ↔ U.1 * V.1 = 0 :=
  Subtype.ext_iff.trans <| funext_iff.trans <| .trans (forall_congr' fun x => show min (U.1 x) (V.1 x) = 0 ↔ U.1 x * V.1 x = 0 by
    have : 0 ≤ U.1 x ∧ 0 ≤ V.1 x := ⟨u x, v x⟩
    rw [mul_eq_zero]; grind) funext_iff.symm

variable {L : ℕ → Lin} [∀ n, World (L n)] (𝓜 : ∀ n, LargeMatrices (layer n) (L n))

def above (u : Spot K) (n : ℕ) : (L n).Div := ∑ v ∈ fibre i n u, (weight v : ℝ) • (𝓜 n).div v

theorem above_nonneg (u n) : 0 ≤ above i 𝓜 u n := sum_nonneg fun v _ x => mul_nonneg (Nat.cast_nonneg _) ((𝓜 n).div_nonneg v x)

theorem above_mul {u u'} (h : u ≠ u') : (above i 𝓜 u n).1 * (above i 𝓜 u' n).1 = 0 := by
  simp only [above, Submodule.coe_sum, sum_mul_sum, Submodule.coe_smul, smul_mul_smul_comm]
  refine sum_eq_zero fun v m => sum_eq_zero fun v' m' => ?_
  rw [(inf_eq_zero ((𝓜 n).div_nonneg v) ((𝓜 n).div_nonneg v')).1 ((𝓜 n).div_inf (by rintro rfl; simp_all)), smul_zero]

theorem sum_above (f : E →+* K) {u} {s : Finset (Spot K)} (h : ∀ v, v ∈ s ↔ v.map (under f) = u) : ∑ v ∈ s, above i 𝓜 v n = above (i.comp f) 𝓜 u n := by
  classical
  unfold above
  rw [← sum_biUnion fun a _ b _ ne => disjoint_left.2 fun v m k => ne (((mem_fibre i).1 m).symm.trans ((mem_fibre i).1 k))]
  exact sum_congr (by ext; simp only [mem_biUnion, mem_fibre, exists_eq_right', h, below_comp]) fun _ _ => rfl

theorem eventually_divisorDegree_above (u) : ∀ᶠ n in atTop, ddeg (above i 𝓜 u n) = finrank ℚ (layer n) / finrank ℚ K * weight u := by
  filter_upwards [eventually_factors i]
  rintro n ⟨f, rfl⟩
  obtain ⟨s, h, e⟩ := exists_fibre f u
  have := finrank_pos (R := ℚ) (M := K)
  rw [above, show fibre _ n u = s by ext; rw [mem_fibre, below_eq, h]]
  simp only [map_sum, map_smul, PrimeDivisors.divisorDegree_div, smul_eq_mul, mul_one]
  field_simp; rw [mul_comm]; exact mod_cast e

theorem limit_matrices {𝒰 c} {L' : Lin} [World L'] (Λ : ModelUltralimit 𝒰 L c L') (hc : ∀ n, finrank ℚ (layer n) / finrank ℚ K = c n) :
    ∃ 𝓜' : LargeMatrices K L', ∀ u n, Λ.term n (𝓜'.div u) = (weight u : ℝ)⁻¹ • above i 𝓜 u n := by
  have pos u n : 0 ≤ (weight u : ℝ)⁻¹ • above i 𝓜 u n := fun x => mul_nonneg (by positivity) (above_nonneg i 𝓜 u n x)
  choose V term p d using fun u => Λ.exists_div_of_tendsto (C := 1) (pos u) (tendsto_nhds_of_eventually_eq (Λ.le_atTop
    ((eventually_divisorDegree_above i 𝓜 u).mono fun n e => by have := Λ.pos n; have := weight_pos u; rw [map_smul, e, hc, smul_eq_mul]; field)))
  have ne n : Nonempty (Large K → Large (layer n)) := ⟨fun _ => ⟨0, (Large _).zero_mem⟩⟩
  obtain ⟨φ, hom⟩ := (skolem (F := (𝒰 : Filter ℕ)) (P := fun n (φ : Large K → Large (layer n)) => ∃ ψ : Large K →+* Large (layer n), φ = ψ ∧
      (∀ (a b : Large K) k, a.1 k = b.1 k → (φ a).1 k = (φ b).1 k) ∧ ∀ {a : Large K} {D}, SizeLe a.1 D →
        deg (Sum.elim (fun _ => 0) fun _ => Λ.term n (Finsupp.linearCombination ℝ V D)) ((𝓜 n).graph (φ a)) = 0)).1 <| by
    filter_upwards [Λ.le_atTop (eventually_factors i)]
    rintro n ⟨f, e⟩
    obtain ⟨ψ, h, k⟩ := exists_restrict f (𝓜 n) (s := fibre i n) fun u v => by rw [mem_fibre, ← e, below_eq]
    exact ⟨ψ, ψ, rfl, fun a b k e => by rw [h, h, e], by simpa only [Finsupp.apply_linearCombination, Function.comp_def, term] using! @k⟩
  let g n := Equiv.swap (𝓜 n).site (𝓜 0).site
  have rep n : IsRep fun a => perm (g n) ((𝓜 n).graph a) := IsRep.hom ⟨(𝓜 n).act, (𝓜 n).mem_graph⟩ (perm (g n)).toHom
  let W (D : Spot K →₀ ℝ) : Unit ⊕ Unit → L'.Div := Sum.elim (fun _ => 0) fun _ => Finsupp.linearCombination ℝ V D
  have low {a : Large K} {D} (h : SizeLe a.1 D) : ∀ᶠ n in 𝒰, let G := perm (g n) ((𝓜 n).graph (φ n a))
      Bdl G ∧ ht G / c n ≤ vol (fun k => Λ.term n (W D k)) G / c n := hom.mono fun n ⟨_, _, _, k⟩ => ⟨(subbundle_perm_iff _).2 ((𝓜 n).bdl_graph _), by
    rw [ht_perm _ ((𝓜 n).bdl_graph _), vol_perm, ← sub_eq_zero.1 (k h)]; apply le_of_eq; congr 2; funext k; cases k <;> simp [W]⟩
  choose G a graph t using fun a => exists_graph Λ (fun n => (rep n).isGraph (φ n a)) <| by
    obtain ⟨D, h⟩ := GaussianFoundations.TestsBoundedBy.exists_size a
    obtain ⟨C, l⟩ := (Λ.tendsto_divisorDegree (0 ⊔ W D (.inr ()))).isBoundedUnder_le
    refine .of_ht_le (C := C) (((low h).and l).mono fun n ⟨⟨b, h⟩, l⟩ => ⟨b, h.trans (le_trans (div_le_div_of_nonneg_right ?_ (Λ.pos n).le) l)⟩)
    exact (vol_mono (D' := fun _ => Λ.term n (0 ⊔ W D (.inr ()))) (by simp [W, Λ.term_sup]) _).trans (by rw [vol_const, ((rep n).isGraph _).rk_eq, one_mul])
  have m x : MapsTo Λ (fun n => (rep n).op (φ n x)) (a x) := ⟨_, _, fun n => (rep n).isGraph _, graph x, t x⟩
  have b {a : Large K} {D} (h : SizeLe a.1 D) := (t a).ht_le_of_tendsto (low h) ((t a).tendsto_vol _)
  exact ⟨{
    div := V, div_nonneg := p, divisorDegree_div := d, site := (𝓜 0).site, graph := G, mem_graph := graph
    div_inf h := Λ.div_ext fun n => by rw [Λ.term_inf, term, term, map_zero, inf_eq_zero (pos _ n) (pos _ n)]; simp [above_mul i 𝓜 h]
    act := .mk' ⟨⟨a, (m 1).unique .one (hom.mono fun n ⟨_, e, _⟩ => by simp [e])⟩,
      fun x y => (m _).unique ((m x).mul (m y)) (hom.mono fun n ⟨_, e, _⟩ => by simp [e])⟩
      fun x y => (m _).unique ((m x).add (m y)) (hom.mono fun n ⟨_, e, _⟩ => by simp [e])
    on_graph x := Λ.on_of_to (t x) fun n => by simpa [g] using On.image ((𝓜 n).on_graph (φ n x)) (g n)
    bdl_graph x := (b (GaussianFoundations.TestsBoundedBy.exists_size x).choose_spec).1
    act_congr {x y} h := eq_of_isGraph (graph x) (((t x).congr (hom.mono fun n ⟨_, _, e, _⟩ => congrArg _
      (IsGraph.unique ((𝓜 n).mem_graph _) (by rw [(𝓜 n).act_congr (h.mono (e x y))]; exact (𝓜 n).mem_graph _)))).unique (t y) ▸ graph y)
    deg_graph {x D} h := le_antisymm (by simpa [(graph x).map_fst] using deg_le_map (D := W D) .fst (b h).1 (graph x).inj) (sub_nonneg.2 (b h).2) }, term⟩

end GaussianFoundations.Motives.Fields.NumberFieldEmbedding
end
end

-- Motives/NumberFields/Embedding/Main.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Fields
open NumberField Module Filter Topology Fields.NumberFieldEmbedding
open GaussianFoundations.Theta (ratPrimes)
open GaussianFoundations.Theta.Marks (HasCharges)
variable {L L' : Lin} [World L] [World L'] {K : Type} [Field K] [NumberField K]

def Splitting.push (S : Splitting L) (f : L.Div →ₗ[ℝ] L'.Div) (inf : ∀ U V, f (U ⊓ V) = f U ⊓ f V) (d : ∀ V, ddeg (f V) = ddeg V) : Splitting L' :=
  have mono := Monotone.of_map_inf inf
  { div p := f (S.div p)
    div_nonneg p := f.map_zero ▸ mono (S.div_nonneg p)
    divisorDegree_div p := (d _).trans (S.divisorDegree_div p)
    div_inf h := by rw [← inf, S.div_inf h, map_zero]
    part n 𝔭 := f (S.part n 𝔭)
    part_nonneg n 𝔭 := f.map_zero ▸ mono (S.part_nonneg n 𝔭)
    divisorDegree_part_pos n 𝔭 := d _ ▸ S.divisorDegree_part_pos n 𝔭
    part_inf h := by rw [← inf, S.part_inf h, map_zero]
    sum_part s h := by rw [← map_sum, S.sum_part s h]
    part_le l h := mono (S.part_le l h) }

def Splitting.map (S : Splitting L) (φ : Ext L L') : Splitting L' := S.push φ.div φ.div_inf φ.divisorDegree_div

@[simp] theorem Splitting.map_part (S : Splitting L) (φ : Ext L L') (n) : (S.map φ).part n = fun 𝔭 => φ.div (S.part n 𝔭) := rfl
@[simp] theorem Splitting.map_primes (S : Splitting L) (φ : Ext L L') : (S.map φ).toPrimeDivisors = φ.weak.primes S.toPrimeDivisors := rfl

theorem IsFieldCode.map {V : Ideles.Place K → L.Div} {A} (h : IsFieldCode V A) (φ : Ext L L') : IsFieldCode (fun 𝔭 => φ.div (V 𝔭)) fun t g => φ (A t g) where
  uniformContinuous g := φ.isometry.uniformContinuous.comp (h.uniformContinuous g)
  ht_le := h.ht_le.imp fun _ k t g => ⟨φ.bdl_iff.2 (k t g).1, (φ.ht_eq (k t g).1).trans_le (k t g).2⟩
  congruent := by simpa only [← map_smul, φ.distAt_eq] using h.congruent

variable (L) in
structure Base extends Splitting L where
  swaps : (Neutral : Class L).HasSwaps
  charges : ∃ C, HasCharges L C
  readings [GaussianBits] [ChargedBitReadingsExist] : HasReadings L
  rat : LargeMatrices ℚ L
  div_rat (p) : rat.div (some (ratPrimes p).1) = div p
  scaling (n) : ∃ (L' : Lin) (_ : World L') (𝓜 : LargeMatrices (layer n) L') (C : ℝ), HasCharges L' C ∧ Nonempty (Scaling 𝓜 (part n))

theorem NumberFieldEmbedding.under_rat {p : Nat.Primes} {𝔭 : Ideles.Place K} : under (Rat.castHom K) 𝔭 = (ratPrimes p).1 ↔ (p.1 : 𝓞 K) ∈ 𝔭.asIdeal := by
  have e (v : Ideles.Place ℚ) : v = (ratPrimes p).1 ↔ (p.1 : 𝓞 ℚ) ∈ v.asIdeal := open Rat.HeightOneSpectrum in
    (primesEquiv.eq_symm_apply.trans (Subtype.ext_iff.trans (Nat.prime_dvd_prime_iff_eq (prime_natGenerator v) p.2).symm)).trans
      (by rw [natGenerator_dvd_iff, ← Ideal.symm_apply_mem_of_equiv_iff, map_natCast])
  rw [e]; exact Ideal.mem_comap.trans (by rw [map_natCast])

theorem exists_base [FirstChargedBitModelsExist] : ∃ (L : Lin) (_ : World L), Nonempty (Base L) := by
  classical
  obtain ⟨C, h⟩ : ∃ C, ∀ n, ∃ (L : Lin) (_ : World L) (_ : LargeMatrices (layer n) L) (B : Statement.BitPermutationGraphs L),
      (Neutral : Class L).HasSwaps ∧ (∀ ξ, TestsBoundedBy.HasKurtosisBound C (B.q ξ)) ∧ (GaussianBits → HasReadings L) := by
    by_cases h : GaussianBits
    · exact h.out.imp fun C h n => let ⟨L, w, m, B, k, s, r⟩ := h (layer n); ⟨L, w, m, B, s, k, fun _ => r⟩
    · exact ⟨4, fun n => let ⟨L, w, m, B, s, k⟩ := exists_uniform (layer n); ⟨L, w, m, B, s, k, h.elim⟩⟩
  choose L _ 𝓜 B swaps kurt read using h
  have pos n : (0 : ℝ) < finrank ℚ (layer n) := mod_cast finrank_pos
  have charges {𝒰 c} {L' : Lin} [World L'] (Λ : ModelUltralimit 𝒰 L c L') : ∃ C, HasCharges L' C := let ⟨B, C, k⟩ := limit_bits Λ B kurt; ⟨C, hasCharges B k⟩
  obtain ⟨L₀, _, ⟨Λ₀⟩⟩ := HasLimits.out _ L _ (Ultrafilter.of_le atTop) pos
  obtain ⟨rat, term⟩ := limit_matrices (Rat.castHom Qbar) 𝓜 Λ₀ (by simp)
  choose V t p d using fun k (𝔭 : Ideles.Place (layer k)) => Λ₀.exists_div_of_tendsto (C := weight (some 𝔭) / finrank ℚ (layer k))
    (above_nonneg (algebraMap (layer k) Qbar) 𝓜 (some 𝔭)) (tendsto_nhds_of_eventually_eq (Λ₀.le_atTop
      ((eventually_divisorDegree_above (algebraMap (layer k) Qbar) 𝓜 (some 𝔭)).mono fun n e => by have := pos n; rw [e]; field)))
  have w {k} (𝔭 : Ideles.Place (layer k)) : (0 : ℝ) < weight (some 𝔭) := mod_cast weight_pos _
  refine ⟨L₀, ‹_›, ⟨{
    div p := rat.div (some (ratPrimes p).1)
    div_nonneg _ := rat.div_nonneg _
    divisorDegree_div _ := rat.divisorDegree_div _
    div_inf h := rat.div_inf (((Option.some_injective _).comp (Subtype.val_injective.comp ratPrimes.injective)).ne h)
    part := V, part_nonneg := p, rat, div_rat _ := rfl, charges := charges Λ₀, swaps := Λ₀.hasSwaps_neutral swaps
    divisorDegree_part_pos k 𝔭 := d k 𝔭 ▸ div_pos (w 𝔭) (pos k)
    part_inf {k 𝔭 𝔮} h := Λ₀.div_ext (D := V k 𝔭 ⊓ V k 𝔮) (E := 0) fun n => by
      rw [Λ₀.term_inf, t, t, map_zero, inf_eq_zero (above_nonneg _ _ _ _) (above_nonneg _ _ _ _), above_mul _ _ (by simpa)]
    sum_part {k q} s h := Λ₀.div_ext (D := ∑ 𝔭 ∈ s, V k 𝔭) (E := rat.div (some (ratPrimes q).1)) fun n => by
      have := sum_above (algebraMap (layer k) Qbar) (n := n) 𝓜 (Rat.castHom _) (u := some (ratPrimes q).1) (s := s.map .some)
        (by rintro (_ | _) <;> simp [h, under_rat])
      rw [term, le_antisymm ((weight_le _).trans (finrank_self ℚ).le) (weight_pos _), Subsingleton.elim (Rat.castHom Qbar), ← this]; simp [t]
    part_le {m k 𝔭 𝔓} l h := (Λ₀.div_le_iff (D := V k 𝔓) (E := V m 𝔭)).2 fun n => by
      let f := (IntermediateField.inclusion (layer_mono l)).toRingHom
      obtain ⟨s, e, -⟩ := exists_fibre f (some 𝔭)
      rw [t, t]
      exact (Finset.single_le_sum (fun v _ => above_nonneg _ 𝓜 v n) ((e (some 𝔓)).2 (congrArg some (IsDedekindDomain.HeightOneSpectrum.ext h)))).trans_eq
        (sum_above (algebraMap (layer k) Qbar) 𝓜 f e)
    readings := ChargedBitReadingsExist.limit Λ₀.toEquivariantLimit fun n => read n ‹_›
    scaling k := ?_ }⟩⟩
  obtain ⟨L', _, ⟨Λ⟩⟩ := HasLimits.out _ L _ (Ultrafilter.of_le atTop) fun n => div_pos (pos n) (pos k)
  obtain ⟨𝓜', term⟩ := limit_matrices (algebraMap (layer k) Qbar) 𝓜 Λ fun _ => rfl
  obtain ⟨C, H⟩ := charges Λ
  obtain ⟨φ, h⟩ := exists_rescale Λ Λ₀ fun n => div_le_self (pos n).le (Nat.one_le_cast.2 finrank_pos)
  refine ⟨L', _, 𝓜', C, H, ⟨φ, (h _).1, _, pos k, fun s q 𝔭 X Y => ?_⟩⟩
  obtain ⟨⟨_, x, x'⟩, _, y, y'⟩ := And.intro (h X).2 (h Y).2
  have := w 𝔭
  have := pos k
  refine le_of_eq_of_le ?_ (distAt_smul_mono X Y (𝓜'.div_nonneg _) (mul_pos (w 𝔭) q) (by gcongr; exact weight_le 𝔭))
  refine tendsto_nhds_unique (x'.tendsto_distAt y' (by rw [map_smul, d]; positivity))
    ((x.tendsto_distAt y (by rw [map_smul, 𝓜'.divisorDegree_div]; positivity)).congr fun n => ?_)
  rw [map_smul, map_smul, t, term, smul_smul, mul_comm _ s, mul_inv_cancel_right₀ (w 𝔭).ne']

theorem Base.eventually_theta (B : Base L) : ∀ᶠ c in atTop, ∀ {𝒰} {L' : Lin} [World L'] (Λ : ModelUltralimit 𝒰 (fun _ => L) c L'),
    ∃ (S : Splitting L') (Θ : Integers.Theta L'), S.toPrimeDivisors = Θ.primes ∧ ∀ n k 𝔭, Λ.term n (S.part k 𝔭) = c n • B.part k 𝔭 := by
  obtain ⟨_, bubbles⟩ := Theta.exists_bubbles B.rat
  have := Theta.Marks.marksSeparate B.rat bubbles B.charges.choose_spec
  filter_upwards [Theta.exists_faithful bubbles one_ne_zero ratPrimes] with c h 𝒰 L' _ Λ
  obtain ⟨Z, q, A, lie, lip, -, term, -⟩ := h Λ
  have := Theta.finite_ker q lie
  obtain ⟨X, u, h, ne⟩ := Integers.exists_invariant A lip
  have sup n (U V : L.Div) : c n • (U ⊔ V) = c n • U ⊔ c n • V := Subtype.ext (funext fun _ => mul_max_of_nonneg _ _ (Λ.pos n).le)
  have inf n (U V : L.Div) : c n • (U ⊓ V) = c n • U ⊓ c n • V := Subtype.ext (funext fun _ => mul_min_of_nonneg _ _ (Λ.pos n).le)
  choose d e using fun V : L.Div => Λ.exists_div (C := ddeg |V|) (c · • V) (.of_forall fun n => by
    rw [abs, ← smul_neg (c n) V, ← sup]; simp [abs, (Λ.pos n).ne'])
  let S := B.push ⟨⟨d, fun _ _ => Λ.div_ext (by simp [e])⟩, fun a _ => Λ.div_ext (by simp [e, smul_comm a])⟩ (fun _ _ => Λ.div_ext (by simp [e, inf]))
    fun V => tendsto_nhds_unique (Λ.tendsto_divisorDegree _) (by simp [e, (Λ.pos _).ne'])
  refine ⟨S, ⟨S.toPrimeDivisors, X, u, h.ht_le.imp fun _ k t => by simpa using And.intro (h.bdl (Z.real t)) (k (Z.real t)),
    h.congruent.imp fun _ k h p => (k h p).mono fun p k t j l => ?_, _, _, ne⟩, rfl, fun n _ _ => e _ n⟩
  rw [show S.div p = A.div p from Λ.div_ext fun n => by rw [term, B.div_rat]; exact e _ n]
  have e := Theta.pos_ratPrimes q p
  dsimp only at e
  simpa only [Z.pos_mul, Z.pos_pow, e, Z.pos_real, Z.exp_real] using k (Z.real t) j l

end GaussianFoundations.Motives.Fields
end
end

-- Motives/NumberFields/MarkedLine/Main.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Fields
open Finset Filter Topology GaussianFoundations.Theta
open Ideles (Place)
open scoped Nat
variable {K : Type} [Field K] [NumberField K] {L L₀ L' : Lin} [World L] [World L₀] [World L'] {𝓜 : LargeMatrices K L}
  {V : Place K → L₀.Div} {V' : Place K → L'.Div} (ψ : Scaling 𝓜 V) {𝒰 : Ultrafilter ℕ} {c : ℕ → ℝ} (Λ : ModelUltralimit 𝒰 (fun _ => L₀) c L')
  (term : ∀ n 𝔭, Λ.term n (V' 𝔭) = c n • V 𝔭) (pos : ∀ 𝔭, 0 < ddeg (V' 𝔭))

private theorem tiny (C : ℝ) : Tendsto (fun n : ℕ => C / (n + 1 : ℕ)) atTop (𝓝 0) := (tendsto_const_div_atTop_nhds_zero_nat C).comp (tendsto_add_atTop_nat 1)

include term pos

theorem exists_lineCode [Reductions L] {X : Line 𝓜} (r : 0 ∈ X.unmarkedPoints) {W : ℕ → ℕ} (hc : ∀ n, c n = (n + 1 : ℕ) * W n) (big : Tendsto W atTop atTop) :
    ∃ A, IsFieldCode V' A ∧ ∀ g, Λ.To (fun n => ψ (valueStack (conjLine g⁻¹ X) (n + 1) (W n))) (A 0 g) := by
  have W0 n : 0 < W n := Nat.pos_of_ne_zero fun z => by simpa [hc, z] using Λ.pos n
  let w t n := ⌈Real.exp t * W n⌉₊
  have w0 t n : 0 < w t n := Nat.ceil_pos.2 (by have := W0 n; positivity)
  have ratio t : Tendsto (fun n => (w t n / W n : ℝ)) atTop (𝓝 (Real.exp t)) :=
    (tendsto_nat_ceil_mul_div_atTop t.exp_nonneg).comp (tendsto_natCast_atTop_atTop.comp big)
  have ratios s t : Tendsto (fun n => (w s n / w t n : ℝ)) atTop (𝓝 (Real.exp (s - t))) :=
    Real.exp_sub s t ▸ ((ratio s).div (ratio t) t.exp_ne_zero).congr fun n => div_div_div_cancel_right₀ (by simpa using (W0 n).ne') _ _
  have R (g : K ≃ₐ[ℚ] K) := zero_mem_conjLine r g⁻¹
  choose C C' low using fun g => exists_bdl_dist_pile_le_ht_le (R g)
  have ex t g : ∃ A, Λ.To (fun n => ψ (valueStack (conjLine g⁻¹ X) (n + 1) (w t n))) A ∧ Bdl A ∧ ht A ≤ C' g * Real.exp t := by
    choose Y b d h using fun n : ℕ => low g (n + 1) n.succ_pos _ (w0 t n)
    have H n : Bdl (ψ (Y n)) ∧ ht (ψ (Y n)) / c n ≤ C' g * (w t n / W n) := (ψ.ht_le (b n)).imp_right fun l => by
      grw [hc, l, h]; apply le_of_eq; field
    have u := ((ratio t).const_mul (C' g)).mono_left Λ.le_atTop
    obtain ⟨A, lim⟩ := Λ.exists_lim (.of_ht_le ((u.eventually_le_const (lt_add_one _)).mono fun n l => (H n).imp_right (·.trans l)))
    exact ⟨A, Λ.to_congr lim (squeeze_zero (fun _ => dist_nonneg) (fun n => ((ψ.dist_eq ..).trans (dist_comm ..)).trans_le (d n)) ((tiny _).mono_left Λ.le_atTop)),
      lim.ht_le_of_tendsto (.of_forall H) u⟩
  choose A lim b h using ex
  have near g {u v : ℕ → ℕ} {ρ} (u0 : ∀ n, 0 < u n) (v0 : ∀ n, 0 < v n) (t : Tendsto (fun n => (u n / v n : ℝ)) atTop (𝓝 ρ)) :
      ∃ f : ℕ → ℝ, Tendsto f 𝒰 (𝓝 (4 * #X.pts * |1 - ρ|)) ∧
        ∀ n, dist (ψ (valueStack (conjLine g⁻¹ X) (n + 1) (u n))) (ψ (valueStack (conjLine g⁻¹ X) (n + 1) (v n))) ≤ f n :=
    ⟨fun n => 4 * #X.pts * |1 - (u n / v n : ℝ)| + (4 * #X.pts + 6) / (n + 1 : ℕ),
      by simpa only [add_zero] using (((t.const_sub 1).abs.const_mul (4 * #X.pts : ℝ)).add (tiny (4 * #X.pts + 6))).mono_left Λ.le_atTop,
      fun n => by simpa only [card_conjLine, ψ.dist_eq] using dist_valueStack_le (q := n + 1) (R g) n.succ_pos (u0 n) (v0 n)⟩
  refine ⟨A, ⟨fun g => Metric.uniformContinuous_iff.2 fun ε e => ?_, (Finite.exists_le C').imp fun M l t g => ⟨b t g, by grw [h, l]⟩, fun ε e => ?_⟩,
    fun g => by simpa [w] using lim 0 g⟩
  · obtain ⟨δ, d0, H⟩ := Metric.eventually_nhds_iff.1 ((Continuous.tendsto' (f := fun x => 4 * #X.pts * |1 - Real.exp x|) (by fun_prop) 0 0 (by simp)).eventually_lt_const e)
    refine ⟨δ, d0, fun s t d => ?_⟩
    obtain ⟨f, u, l⟩ := near g (w0 s) (w0 t) (ratios s t)
    exact (le_of_tendsto_of_tendsto' ((lim s g).tendsto_dist (lim t g)) u l).trans_lt (H (by simpa using! d))
  obtain ⟨h, h0, H⟩ := exists_congruent r (div_pos e four_pos)
  obtain ⟨d, d0, scale⟩ := ψ.distAt_le
  rw [← Nat.cofinite_eq_atTop] at H
  refine ⟨h / d, by positivity, (Nat.Primes.coe_nat_injective.tendsto_cofinite.eventually H).mono fun p H 𝔭 F frob t g => ?_⟩
  have p0 := p.2.pos
  have lp : 0 < Real.log p := Real.log_pos (mod_cast p.2.one_lt)
  obtain ⟨f, u, l⟩ := near (g * F) (ρ := 1) (fun n => Nat.mul_pos p0 (w0 t n)) (w0 (t + Real.log p))
    (by simpa [mul_div_assoc, Real.exp_neg, Real.exp_log, p0, p0.ne'] using (ratios t (t + Real.log p)).const_mul (p : ℝ))
  refine (le_of_tendsto_of_tendsto ((Λ.to_congr (lim _ _) (squeeze_zero (fun _ => dist_nonneg) l (by simpa using u))).tendsto_distAt (lim t g)
    (by have := pos 𝔭; rw [map_smul]; positivity)) (((tiny 6).const_add (4 * (ε / 4))).mono_left Λ.le_atTop) (Λ.le_atTop ?_)).trans (by linarith)
  have thick : Tendsto (fun n => (n + 1) * w t n) atTop atTop := tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_right _ (w0 t n)) (tendsto_add_atTop_nat 1)
  filter_upwards [thick.eventually (Nat.cofinite_eq_atTop ▸ H)] with n H
  have := Λ.pos n
  have := w0 t n
  rw [map_smul, term, smul_smul]
  refine (scale _ (by positivity) ..).trans ((distAt_smul_mono _ _ (𝓜.div_nonneg _) (t := h * ((n + 1) * w t n : ℕ) * Real.log p) (by positivity) ?_).trans ?_)
  · rw [Nat.cast_mul, hc]; unfold w; grw [← Nat.le_ceil]; apply le_of_eq; field
  rw [distAt_eq (Reduction.posDiv_prime _ _ (by positivity)), dist_comm]
  refine dist_reduction_valueStack_le (R _) (R _) (by simp) (by simp [meanMark_conjLine]) n.succ_pos this (Nat.mul_pos p0 this) ?_
  simpa only [card_conjLine, mul_inv_rev, mul_inv_cancel_left, mul_left_comm p.1] using H p.2 𝔭 F frob (g * F)⁻¹

include ψ in
theorem exists_fieldCode {C} (charges : Marks.HasCharges L C) (hc : ∀ n, ∃ k : ℕ, c n = (n + 1)! * k) {g : K ≃ₐ[ℚ] K} (ne : g ≠ 1) :
    ∃ A, IsFieldCode V' A ∧ A 0 g ≠ A 0 1 := by
  choose k hc using hc
  have k0 n : 0 < k n := Nat.pos_of_ne_zero fun z => by simpa [hc, z] using Λ.pos n
  have W0 n : 0 < n ! * k n := Nat.mul_pos n.factorial_pos (k0 n)
  obtain ⟨X, r, a, a0, far⟩ := exists_line 𝓜 charges (inv_ne_one.2 ne) (𝒰 := 𝒰.map fun n => (n + 1) * (n ! * k n)) fun j j0 =>
    Λ.le_atTop ((eventually_ge_atTop j).mono fun n l => ⟨Nat.mul_pos n.succ_pos (W0 n), ((Nat.dvd_factorial j0 l).mul_right _).mul_left _⟩)
  obtain ⟨A, code, lim⟩ := exists_lineCode ψ Λ term pos r (W := fun n => n ! * k n) (by simp [hc, Nat.factorial_succ, mul_assoc])
    (tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_right _ (k0 n)) factorial_tendsto_atTop)
  refine ⟨A, code, dist_pos.1 ((sub_pos.2 a0).trans_le (le_of_tendsto_of_tendsto (((tiny 2).const_sub a).mono_left Λ.le_atTop)
    ((lim g).tendsto_dist (lim 1)) ((eventually_map.1 far).mono fun n l => ?_)))⟩
  dsimp only
  grw [ψ.dist_eq, show conjLine 1⁻¹ X = X from Line.ext map_refl rfl, ← dist_valueStack_ge (W0 n), l]

end GaussianFoundations.Motives.Fields
end
end

-- Motives/NumberFields/Main.lean
section
namespace GaussianFoundations.Motives.Fields
open Filter Integers

theorem Base.exists_limit {L₁ : Lin} [World L₁] (B : Base L₁) :
    ∃ (c : ℕ → ℝ) (L₀ : Lin) (_ : World L₀) (_ : ModelUltralimit (.of atTop) (fun _ => L₁) c L₀) (Θ : Integers.Theta L₀),
      ∀ (L : Lin) [World L] [Sheaves L] [Places L] [HasCopies L] (φ : Ext L₀ L), ∃ N : Cover (Θ.map φ.weak) (.prod GalQ), TrueFrobenius N := by
  obtain ⟨b, fast⟩ := eventually_atTop.1 B.eventually_theta
  let c (n : ℕ) : ℝ := (n + 1).factorial * (⌊b n⌋₊ + 1 : ℕ)
  obtain ⟨L₀, _, ⟨Λ⟩⟩ := HasLimits.out _ (fun _ => L₁) c (Ultrafilter.of_le atTop) fun n => by positivity
  obtain ⟨S, Θ, primes, term⟩ := fast c (fun n => (Nat.lt_succ_floor _).le.trans (le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.2 (Nat.factorial_pos _)))) Λ
  refine ⟨c, L₀, _, Λ, Θ, fun L _ _ _ _ φ => exists_cover _ (S.map φ) (fun p => congr(φ.div (($primes).div p))) fun n g ne => ?_⟩
  obtain ⟨_, _, 𝓜, C, charges, ⟨ψ⟩⟩ := B.scaling n
  obtain ⟨A, code, moves⟩ := exists_fieldCode ψ Λ (term · n) (S.divisorDegree_part_pos n) charges (fun _ => ⟨_, rfl⟩) ne
  exact ⟨_, code.map φ, mt φ.eq_iff.1 moves⟩

theorem exists_trueFrobenius : ∃ (L : Lin) (_ : World L) (_ : Sheaves L) (_ : Places L) (_ : Integers.Large L) (Θ : Integers.Theta L)
    (N : Cover Θ (.prod GalQ)), TrueFrobenius N := by
  obtain ⟨_, _, ⟨B⟩⟩ := exists_base
  obtain ⟨_, _, _, Λ, Θ, h⟩ := B.exists_limit
  obtain ⟨L, _, φ, -, large⟩ := GaussianFoundations.Large.exists_large Θ.primes (Λ.hasSwaps_neutral fun _ => B.swaps)
  exact ⟨L, _, inferInstance, inferInstance, large, _, h L φ⟩

instance [GaussianBits] [ChargedBitReadingsExist] : NumberFields where
  out := by
    obtain ⟨_, _, ⟨B⟩⟩ := exists_base
    obtain ⟨_, L₀, _, Λ, Θ, h⟩ := B.exists_limit
    exact ⟨L₀, _, Θ, Λ.hasSwaps_neutral fun _ => B.swaps, fun L _ _ _ _ φ =>
      ⟨ChargedBitReadingsExist.emb φ.toEmb φ.map_perm φ.neutral_iff.2 (ChargedBitReadingsExist.limit Λ.toEquivariantLimit fun _ => B.readings), h L φ⟩⟩

end GaussianFoundations.Motives.Fields
end

-- Motives/Readings/Main.lean
section
namespace GaussianFoundations.Motives

theorem chargedBitReadingsExist_holds : ChargedBitReadingsExist := inferInstance

end GaussianFoundations.Motives
end

-- Motives/GaloisCurves/Tower.lean
section
noncomputable section
namespace GaussianFoundations.Motives.GaloisCurveConstruction
open Filter Topology Set Integers Galois Places MeasureTheory Rules
variable {L L' : Lin} [World L] [Sheaves L] [Places L] [World L'] [Sheaves L'] [Places L'] {Z Z' : Flow} {Θ : Integers.Theta L}
  {D : PrimeDivisors L Nat.Primes} {N : Cover Θ Z}

variable (D N) in
structure Choice where
  toFun : PrimePlace L → Z
  measurable (p) : Measurable fun v => toFun (p, v)
  pos (x) : Z.pos (toFun x) = Real.log x.1
  period (p) : ∀ᵐ v ∂placesOver D p, toFun (p, v) ∈ N.act.periods v

instance : CoeFun (Choice D N) fun _ => PrimePlace L → Z := ⟨Choice.toFun⟩

theorem Choice.measurable' (θ : Choice D N) : Measurable θ := measurable_from_prod_countable_right θ.measurable

theorem isClosed_frobenius (p : Nat.Primes) : IsClosed {τ | ∃ σ, IsFrobenius p σ ∧ σ⁻¹ * τ ∈ inertia p} := by
  by_cases! h : ∃ σ, IsFrobenius p σ
  swap; · simp [h]
  obtain ⟨σ, f⟩ := h
  convert isClosed_exists_mem (Γ := fun τ => {g | (g * σ * g⁻¹)⁻¹ * τ ∈ inertia p}) isCompact_univ
    ((Subgroup.isClosed_topologicalClosure _).preimage (f := fun x : GalQ × GalQ => (x.2 * σ * x.2⁻¹)⁻¹ * x.1) (by fun_prop)) using 3
  refine ⟨fun ⟨τ, f', m⟩ => (f.exists_conj p.2 f').imp fun g i => ⟨trivial, ?_⟩, fun ⟨g, _, m⟩ => ⟨_, f.conj g, m⟩⟩
  simpa [mul_assoc] using (inertia p).mul_mem (Subgroup.le_topologicalClosure _ (Subgroup.subset_closure i)) m

variable [Integers.Large L] [AllCrossings] (R : Realisation N L')

instance : PrimeCrossings R.curve := (AllCrossings.out (arithmetic R)).2
instance : LocalCrossings R.curve := (AllCrossings.out (arithmetic R)).1

variable (D) in
def Bounds (p : Nat.Primes) (H : Subgroup Z) : Prop := ∀ᵐ v ∂placesOver (R.ext.weak.primes D) p, ∀ u ∈ R.curve.stab v, Z.pos u = 0 → u ∈ H

omit [Sheaves L] [Places L] [Integers.Large L] [AllCrossings] in
variable (D) in
theorem exists_inertia (p) : ∃ I, ∀ H : Subgroup Z, IsClosed (H : Set Z) → (Bounds D R p H ↔ I ≤ H) := by
  obtain ⟨T, c, e⟩ := TopologicalSpace.isOpen_iUnion_countable (fun H : {H : Subgroup Z // IsClosed (H : Set Z) ∧ Bounds D R p H} => (H.1 : Set Z)ᶜ)
    fun H => H.2.1.isOpen_compl
  simp only [← compl_iInter, compl_inj_iff] at e
  refine ⟨⨅ H ∈ T, H.1, fun H k => ⟨fun b u m => mem_iInter.1 (e.subset (by simpa using m)) ⟨H, k, b⟩, fun l => ?_⟩⟩
  filter_upwards [(ae_ball_iff c).2 fun H _ => H.2.2] with v h u m z using l (by simpa only [Subgroup.mem_iInf] using fun H t => h H t u m z)

omit [AllCrossings] in
theorem exists_choice [Saturated L] {S : Nat.Primes → Set Z} (c : ∀ p, IsClosed (S p))
    (h : ∀ p : Nat.Primes, ∀ᵐ v ∂placesOver (R.ext.weak.primes D) p, ∃ u ∈ Z.pos ⁻¹' {Real.log p} ∩ S p, u ∈ R.curve.stab v) :
    ∃ θ : Choice D N, ∀ p, (Measurable[parts D p] fun v => θ (p, v)) ∧ ∀ᵐ v ∂placesOver D p, θ (p, v) ∈ S p := by
  have k (p : Nat.Primes) := (Z.isCompact_preimage_pos (isCompact_singleton (x := Real.log p))).inter_right (c p)
  choose f m e using fun p : Nat.Primes => @exists_selection _ _ (parts D p) _ _ _ _ (fun v => Z.pos ⁻¹' {Real.log p} ∩ S p ∩ N.act.periods v)
    (Z.real (Real.log p)) (fun v => (k p).isClosed.inter ((isClosed_periods N.act).preimage (.prodMk_right v)))
    fun T t => (@measurableSet_setOfPred _ (parts D p) _).1 (by simpa only [mem_inter_iff, and_assoc] using parts_periods D p N.act (t.inter (k p)))
  have ae p := (ae_periods R (k p) (h p)).mono fun v n => (e p v).resolve_right (·.1 n)
  exact ⟨⟨fun x => f x.1 x.2, fun p _ t => (m p t).1, fun x => (e x.1 x.2).elim (·.1.1) fun h => by rw [h.2, Z.pos_real], fun p => (ae p).mono fun _ => (·.2)⟩,
    fun p => ⟨m p, (ae p).mono fun _ => (·.1.2)⟩⟩

omit [AllCrossings] in
theorem Restricts.exists_choice {M : Cover Θ Z'} {q} (r : Restricts N M q) (θ : Choice D M) : ∃ θ' : Choice D N, ∀ p, ∀ᵐ v ∂placesOver D p, q (θ' (p, v)) = θ (p, v) := by
  let Γ (x : L.Place × Z') := {u ∈ N.act.periods x.1 | q u = x.2}
  have c : IsClosed {x : _ × Z | x.2 ∈ Γ x.1} :=
    ((isClosed_periods N.act).preimage (continuous_fst.prodMap continuous_id)).inter (isClosed_eq q.hom.continuous.snd' continuous_snd.fst')
  choose f m e using fun p : Nat.Primes => exists_selection (Γ := Γ) (Z.real (Real.log p)) (fun x => c.preimage (.prodMk_right x))
    fun S s => measurableSet_setOfPred.1 (isClosed_exists_mem s c).measurableSet
  have ae p := (θ.period p).mono fun v h => (e p (v, θ (p, v))).resolve_right (·.1 (r.lift h))
  exact ⟨⟨fun x => f x.1 (x.2, θ x), fun p => (m p).comp (measurable_id.prodMk (θ.measurable p)),
    fun x => (e x.1 (x.2, θ x)).elim (fun h => by rw [← q.pos_hom, h.2, θ.pos]) fun h => by rw [h.2, Z.pos_real], fun p => (ae p).mono fun _ => (·.1)⟩,
    fun p => (ae p).mono fun _ => (·.2)⟩

namespace Spread
variable (s : Spread Θ D)
include s

theorem ae_hasLength (p : Nat.Primes) : ∀ᵐ v ∂placesOver (R.ext.weak.primes D) p, Z.HasLength (R.curve.stab v) (Real.log p) := by
  filter_upwards [ae_order_pos (R.ext.weak.primes D) p, (placesOver_ac _ p).ae_le ((s.ord_eq R p).and (R.curve.ord_pos_iff p))] with v a b using b.2.1 (b.1 ▸ a)

theorem exists_curve (θ : Choice D N) (q : Onto Z Z') (lie : Z'.Lie) : ∃ C : FullCurve D Z', Inside N.act q C ∧ C.frob = q ∘ θ ∧
    (∀ w ψ u, q u = 1 → N.act u (C.K w ψ) = C.K w ψ) ∧ (∀ ψ, C.energy ψ = R.curve.energy (ψ ∘ q)) ∧ ∀ p, p ∈ C.good ↔ Bounds D R p q.hom.toMonoidHom.ker := by
  obtain ⟨M, K, energy, good, -⟩ := R.curve.exists_curve q (s.ord_eq R) lie
  obtain ⟨S, sep, mem, h⟩ := exists_copy M D
  obtain ⟨t, div, dom, alg⟩ := exists_span R sep D.div
  replace alg {w : ℕ} {ψ} (o : IsOpenProfile ψ) (m : mass ψ < w) := alg _ (mem o m) (K w ψ ▸ (R.curve.factor w).alg_K _)
  have act u {w : ℕ} {ψ} (o : IsOpenProfile ψ) (m : mass ψ < w) : N.act u (t.j (t.inv (M.K w ψ))) = t.j (t.inv (M.K w (Z'.shift (q u) ψ))) := by
    rw [(alg o m).2, K, K]; congr 2
    exact ((R.curve.factor w).tr_K (q.isOpenProfile o).profile u).trans (congrArg _ (by ext; simp [Flow.shift]))
  obtain ⟨C, g, f, e, k⟩ := h t dom div (q ∘ θ) (q.hom.continuous.measurable.comp θ.measurable') (fun x => (q.pos_hom _).trans (θ.pos x))
    fun p => (θ.period p).mono fun v h w ψ o m => (congrArg (val v ·) (act _ o m).symm).trans (h _ _ (alg o m).1)
  refine ⟨C, ⟨fun w ψ => ?_, fun u w ψ o m => by simpa [k, o, m, o.shift] using act u o m⟩, f, fun w ψ u e => ?_, e ▸ energy, g ▸ good⟩
  all_goals rw [k]; split_ifs with h
  exacts [(alg h.1 h.2).1, by simp, by simp [act u h.1 h.2, e], by simp]

variable [Saturated L]

theorem nonempty_choice (N : Cover Θ Z) : Nonempty (Choice D N) :=
  let ⟨_, _, _, _, ⟨R⟩⟩ := CoversAreCurves.out N
  (exists_choice R (fun _ => isClosed_univ) fun p => (s.ae_hasLength R p).mono fun _ h => h.mem.imp fun _ h => ⟨⟨h.2, trivial⟩, h.1⟩).nonempty

theorem exists_tower {M : Cover Θ (.prod GalQ)} (t : TrueFrobenius M) : ∃ F : Frobenii D, ∀ {Z : Flow} (N : Cover Θ Z), M.field ≤ N.field →
    ∃ T : Tower F N.act, (∃ (L' : Lin) (_ : World L') (_ : Sheaves L') (_ : Places L') (R : Realisation N L'), T.energy = R.curve.energy) ∧
      (∀ p, ∀ᵐ v ∂placesOver D p, T.frob (p, v) ∈ N.act.periods v) ∧
      ∀ {Z' : Flow} (q : Onto Z Z') (lie w ψ u), q u = 1 → N.act u ((T.curve q lie).K w ψ) = (T.curve q lie).K w ψ := by
  obtain ⟨θ₀, h⟩ : ∃ θ : Choice D M, ∀ p : Nat.Primes, (Measurable[parts D p] fun v => θ (p, v)) ∧
      ∀ᵐ v ∂placesOver D p, ∃ σ, IsFrobenius p σ ∧ σ⁻¹ * Flow.snd GalQ (θ (p, v)) ∈ inertia p := by
    obtain ⟨L', _, _, _, ⟨R⟩⟩ := CoversAreCurves.out M
    refine exists_choice R (fun p => (isClosed_frobenius p).preimage (Flow.snd GalQ).continuous) fun p => ?_
    have r : Restricts M M (.ofHom (.id _)) := ⟨by simp +contextual, fun _ _ => rfl⟩
    filter_upwards [s.ae_hasLength R p, (placesOver_ac _ p).ae_le (Conductors.AllPrimes.out (matches_of_true R t r))] with v l h
    obtain ⟨u, m, e⟩ := l.mem
    exact ⟨u, ⟨e, (h p p.2 l).imp fun _ h => ⟨h.1, h.2 u m e⟩⟩, m⟩
  have meas {U : Set GalQ} (o : IsOpen U) := (o.preimage (Flow.snd GalQ).continuous).measurableSet
  refine ⟨⟨fun x => Flow.snd GalQ (θ₀ x), fun o => θ₀.measurable' (meas o), fun p => (h p).2, fun p _ c => Saturated.out ((h p).1 (meas c.2)).2⟩, fun {Z} N le => ?_⟩
  obtain ⟨L', _, _, _, ⟨R⟩⟩ := CoversAreCurves.out N
  obtain ⟨q, r⟩ := exists_restricts N M le
  obtain ⟨θ, lift⟩ := r.exists_choice θ₀
  choose I least using exists_inertia D R
  choose C inside frob fixed energy good using fun Z' => s.exists_curve (Z' := Z') R θ
  have mat := matches_of_true R t r
  refine ⟨{
    frob := θ, measurable_frob := θ.measurable', pos_frob := θ.pos, curve := C _, energy := R.curve.energy, inertia := I, galois := (Flow.snd GalQ).comp q.hom
    equidistributed := equidistributed_of_lie θ.measurable' θ.pos fun _ q l => (frob _ (.ofHom q) l).subst (C ..).equidistributed
    isCode := isCode_of_curves fun _ q l => ⟨_, inside _ q l, frob ..⟩
    exists_lie m e := by
      obtain ⟨Z', f, M, lie, le, act, Y, y, d⟩ := N.exists_lie m e
      exact ⟨Z', .ofHom f, Y, lie, le y, d, fun u (h : f u = 1) => by rw [← act u y, h, M.act.one_apply y]⟩
    frob_curve q l := congrFun (frob _ q l)
    mem_K q l := (inside _ q l).mem
    act_K q l := (inside _ q l).act
    energy_curve q l _ _ := energy ..
    good_iff q l p := (good ..).trans (least p _ (isClosed_singleton.preimage q.hom.continuous))
    pos_inertia p := (least p Z.ker Z.isCompact_ker.isClosed).1 (.of_forall fun _ _ _ => id)
    surjective := Function.Surjective.comp (g := Flow.snd GalQ) (fun g => ⟨_, Flow.snd_inr g⟩) q.surjective
    galois_frob p := (lift p).mono fun _ => congrArg (Flow.snd GalQ)
    galois_inertia p := (least p ((inertia p).comap ((Flow.snd GalQ).comp q.hom).toMonoidHom)
        ((Subgroup.isClosed_topologicalClosure _).preimage ((Flow.snd GalQ).comp q.hom).continuous)).1 <| by
      filter_upwards [s.ae_hasLength R p, (placesOver_ac _ p).ae_le (Conductors.AllPrimes.out mat)] with v l h u using (h p p.2 l).inertia l
    energy_strip := (Conductors.Strips.out mat).imp fun _ H E _ _ g ξ h p ι m =>
      (ite_eq_left (H E g ξ h p ι m).1).trans_le (ENNReal.ofReal_le_ofReal (H E g ξ h p ι m).2) }, ⟨_, _, _, _, R, rfl⟩, θ.period, fixed _⟩

end Spread
end GaussianFoundations.Motives.GaloisCurveConstruction
end
end

-- Motives/GaloisCurves/Energy.lean
section
noncomputable section
namespace GaussianFoundations.Motives.GaloisCurveConstruction
open Filter Topology Set Integers Galois Places MeasureTheory GaussianFoundations.Cross
open Conductors (slice slice_univ)
variable {L L' L'' : Lin} [World L] [Sheaves L] [Places L] [World L'] [Sheaves L'] [Places L'] [World L''] [Sheaves L''] [Places L'']
  {Z Z' : Flow} {Θ : Integers.Theta L} {D : PrimeDivisors L Nat.Primes} {N : Cover Θ Z} {M : Cover Θ Z'} {q : Onto Z Z'}

theorem exists_spectrum {c : GaussianFoundations.Curve L Z} (h : c.Arithmetic) : ∃ κ S, Solved c.square κ S ∧ ∀ (p : Nat.Primes) v,
    Z.HasLength (c.stab v) (Real.log p) → ∀ j > (0 : ℕ), ∀ᵐ z ∂slice κ p j, z ∈ classes (c.stab v) (j * Real.log p) := by
  have := Zeros.riemann Main.riemann
  obtain ⟨κ, k⟩ := exists_crosses c.square
  obtain ⟨⟨C, box⟩, primes⟩ := h
  obtain ⟨S, s⟩ := exists_solved k ⟨|C| + 1, primes.mono fun p h prime => let ⟨v, ℓ, n, l, e⟩ := h prime; ⟨ℓ, n, e, fun j q => by
    simpa using (orbits_point (c.place v) l).le_atom k (fun _ => l) l.pos q (weight_of_quadratic (C := c.square) box _)⟩⟩
  refine ⟨κ, S, s, fun p v l j pos => ?_⟩
  have := l.pos
  have big := (orbits_point (c.place v) l).le_measure k l.pos.le (by positivity) (fun _ => l.multiple j) (weight_one s.binomial (by positivity))
  have total := slice_univ s.full p.2 pos
  rw [slice, Measure.restrict_apply_univ] at total
  have m := (isCompact_classes (c.isClosed_periods (c.place v)) (j * Real.log p)).measurableSet
  rw [slice, ← Measure.restrict_congr_set (ae_eq_of_subset_of_measure_ge (t := Z.pos ⁻¹' {j * Real.log p}) (fun _ => pos_of_classes)
    (by simpa [total, iUnion_const] using big) m.nullMeasurableSet (by simp [total]))]
  exact ae_restrict_mem m

variable [Integers.Large L] (R : Realisation N L')

theorem ae_stab {p} (t : ℝ) {T : Set Z} (c : IsClosed T) (h : ∀ᵐ v ∂placesOver D p, ∀ u ∈ N.act.periods v, Z.pos u = t → u ∈ T) :
    ∀ᵐ v ∂placesOver (R.ext.weak.primes D) p, ∀ u ∈ R.curve.stab v, Z.pos u = t → u ∈ T := by
  obtain ⟨S, closed, sub, all, -⟩ := c.isOpen_compl.exists_iUnion_isClosed
  have c : IsClosed {x : L'.Place × Z | x.2 ∈ R.curve.stab x.1} := by
    simp only [GaussianFoundations.Curve.mem_stab, ← dist_eq_zero (x := val _ _), ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_eq (continuous_dist_val₂ continuous_fst (R.curve.continuous_tr _).snd' continuous_const) continuous_const
  have (n : ℕ) : ∀ᵐ v ∂placesOver (R.ext.weak.primes D) p, ¬∃ u ∈ Z.pos ⁻¹' {t} ∩ S n, u ∈ R.curve.stab v := by
    have s := (Z.isCompact_preimage_pos (isCompact_singleton (x := t))).inter_right (closed n)
    have m : MeasurableSet {v | ¬∃ u ∈ Z.pos ⁻¹' {t} ∩ S n, u ∈ R.curve.stab v} := by exact (isClosed_exists_mem (Γ := (R.curve.stab ·)) s c).measurableSet.compl
    rw [Filter.Eventually, mem_ae_iff_prob_eq_one m, ← one_le_prob_iff]
    refine le_trans ?_ (measure_periods_le R D p s)
    exact measure_univ.ge.trans (measure_mono_ae (h.mono fun v h _ (k : ∃ _, _) => k.elim fun u k => sub n k.1.2 (h u k.2 k.1.1)))
  filter_upwards [ae_all_iff.2 this] with v h u m e
  exact by_contra fun n => let ⟨i, k⟩ := mem_iUnion.1 (all.superset n); h i ⟨u, ⟨e, k⟩, m⟩

variable [AllCrossings] (s : Spread Θ D) (r : Restricts N M q) {C : FullCurve D Z'}
  (per : ∀ p ∈ C.good, ∀ᵐ v ∂placesOver D p, M.act.periods v = Subgroup.zpowers (C.frob (p, v)))
include s r per

theorem Spread.exists_place {p g} (good : p ∈ C.good) (h : ∀ᵐ v ∂placesOver D p, IsConj g (C.frob (p, v))) (j : ℕ) :
    ∃ v, Z.HasLength (R.curve.stab v) (Real.log p) ∧ ∀ z ∈ classes (R.curve.stab v) (j * Real.log p), IsConj (g ^ j) (q z) := by
  have closed : IsClosed {z | IsConj (g ^ j) z} := by
    convert (Z'.isCompact_ker.image (f := fun u => u * g ^ j * u⁻¹) (by fun_prop)).isClosed using 1
    refine Subset.antisymm (fun z m => ?_) ?_
    swap
    · rintro _ ⟨u, -, rfl⟩
      exact isConj_iff.2 ⟨u, rfl⟩
    obtain ⟨u, rfl⟩ := isConj_iff.1 m
    refine ⟨_, Z'.pos_phase u, ?_⟩
    conv_rhs => rw [← Z'.real_mul_phase u, mul_assoc (Z'.real _), Z'.real_comm _ (_ * _), Z'.real_comm _ (Z'.phase u)]
    group
  refine ((s.ae_hasLength R p).and (ae_stab R (j * Real.log p) (closed.preimage q.hom.continuous) ?_)).exists.imp fun v k =>
    ⟨k.1, fun z ⟨a, u, m, e, x⟩ => IsConj.trans (k.2 u m e) (q.hom.1.map_isConj (isConj_iff.2 ⟨a, x⟩))⟩
  filter_upwards [h, per p good] with v h per u m e
  obtain ⟨n, k⟩ := Subgroup.mem_zpowers_iff.1 (per.subset (r.period m))
  rw [← q.pos_hom, ← k, Z'.pos_zpow, C.pos_frob] at e
  obtain rfl : n = j := by exact_mod_cast mul_right_cancel₀ (log_prime_pos p).ne' e
  change IsConj _ (q u); rw [← k, zpow_natCast]; exact h.pow j

theorem Spread.energy_eq (R' : Realisation M L'') {ψ} (o : Rules.IsOpenProfile ψ) : R.curve.energy (ψ ∘ q) = R'.curve.energy ψ := by
  have := Zeros.riemann Main.riemann
  obtain ⟨κ, S, a, h⟩ := exists_spectrum (arithmetic R)
  obtain ⟨κ', S', b, h'⟩ := exists_spectrum (arithmetic R')
  suffices _ by
    obtain ⟨x, y⟩ := Conductors.energy_pull q a.crosses b.crosses a.gives b.gives a.integral b.integral this (ψ := ψ) ⟨o.1, o.2, o.3, o.4⟩
    by_cases f : R'.curve.square.Fin ψ
    exacts [(ite_eq_left (x.2 f)).trans ((congrArg _ (y f)).trans (ite_eq_left f).symm), (ite_eq_right (mt x.1 f)).trans (ite_eq_right f).symm]
  refine (eventually_prime C.eventually_good).mono fun p good hp j pos => ?_
  obtain ⟨g, c⟩ := C.one_class _ (good hp)
  obtain ⟨v, l, k⟩ := s.exists_place R r per (good hp) c j
  obtain ⟨v', l', k'⟩ := s.exists_place R' (q := .ofHom (.id _)) ⟨by simp +contextual, fun _ _ => rfl⟩ per (good hp) c j
  exact ⟨_, (h _ v l j pos).mono k, (h' _ v' l' j pos).mono k'⟩

end GaussianFoundations.Motives.GaloisCurveConstruction
end
end

-- Motives/GaloisCurves/Main.lean
section
noncomputable section
namespace GaussianFoundations.Motives
open Filter Set Integers Galois Places MeasureTheory GaloisCurveConstruction

namespace GaloisCurveConstruction
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {Θ : Integers.Theta L}

theorem Inside.periods_eq {N : Cover Θ Z} {D} {C : FullCurve D Z} (i : Inside N.act (.ofHom (.id Z)) C)
    (h : ∀ p, ∀ᵐ v ∂placesOver D p, C.frob (p, v) ∈ N.act.periods v) (p) (g : p ∈ C.good) :
    ∀ᵐ v ∂placesOver D p, N.act.periods v = Subgroup.zpowers (C.frob (p, v)) := by
  filter_upwards [h p, C.apart_all p g] with v h s
  let H : Subgroup Z := ⟨⟨⟨N.act.periods v, fun a b ι _ B m => (N.act.val_mul b m _).trans (a ι B m)⟩, fun _ _ _ m => by rw [N.act.one_apply m]⟩,
    fun {u} a ι _ B m => by simpa [m] using (N.act.val_mul a m u⁻¹).symm⟩
  refine subset_antisymm (fun u m => ⟨⌊Z.pos u / Real.log p⌋, (mul_inv_eq_one.1 ?_).symm⟩) (Subgroup.zpowers_le (H := H).2 h)
  refine Separates.eq_one s C.rk_K ?_ fun w ψ o l =>
    (congrArg (val v ·) (i.act _ o l).symm).trans (H.mul_mem m (H.inv_mem (H.zpow_mem h _)) _ _ (i.mem ..))
  rw [Z.pos_mul, Z.pos_inv, Z.pos_zpow, C.pos_frob, ← sub_eq_add_neg, abs_of_nonneg (Int.sub_floor_div_mul_nonneg _ (log_prime_pos p))]
  exact Int.sub_floor_div_mul_lt _ (log_prime_pos p)

theorem belongsTo {N : Cover Θ Z} {C : FullCurve Θ.primes Z} (i : Inside N.act (.ofHom (.id Z)) C)
    (h : ∀ p, ∀ᵐ v ∂placesOver Θ.primes p, C.frob (p, v) ∈ N.act.periods v) : C.BelongsTo N := ⟨i.mem, i.act, i.periods_eq h⟩

structure Energies (Θ : Integers.Theta L) (F : Frobenii Θ.primes) (E : ∀ ⦃Z⦄, Cover Θ Z → (Z → ℝ) → ENNReal) : Prop where
  pull {Z Z' : Flow} {M : Cover Θ Z} {N : Cover Θ Z'} {q ψ} : Z'.Lie → Restricts M N q → Rules.IsOpenProfile ψ → E M (ψ ∘ q) = E N ψ
  curve {Z : Flow} (N : Cover Θ Z) : Z.Lie → ∃ c : FullCurve Θ.primes Z, c.BelongsTo N ∧ c.energy = E N ∧
    ∀ p, (∀ᵐ v ∂placesOver Θ.primes p, ∀ u ∈ N.act.periods v, Z.pos u = 0 → u = 1) → p ∈ c.good
  tower : ∃ (Z : Flow) (M : Cover Θ Z) (T : Tower F M.act), ∀ {Z' : Flow} {N : Cover Θ Z'} {q} (h), Restricts M N q →
    (T.curve q h).BelongsTo N ∧ ∀ ψ, Rules.IsOpenProfile ψ → (T.curve q h).energy ψ = E N ψ

end GaloisCurveConstruction

structure Supplies {L : Lin} [World L] [Sheaves L] [Places L] (Θ : Integers.Theta L) (F : Frobenii Θ.primes) : Prop where
  curves {Z : Flow} (N : Cover Θ Z) : Z.Lie → ∃ c : FullCurve Θ.primes Z, c.BelongsTo N
  composita (Z : ℕ → Flow) (N : ∀ i, Cover Θ (Z i)) : ∃ (Z' : Flow) (M : Cover Θ Z'), HasTower F M ∧ ∀ i, (N i).field ≤ M.field
  countable {Ω : SubField L} {ι α : Type} [Finite ι] [Countable α] {X : α → L.Sub ι} : IsClosure Θ.field Ω → (∀ a, Ω (X a)) →
    ∃ (Z : Flow) (M : Cover Θ Z), HasTower F M ∧ ∀ a, M.field (X a)
  energies : ∃ E, Energies Θ F E
  spread : Spread Θ Θ.primes

theorem exists_supplies [NumberFields] [AllCrossings] : ∃ (L : Lin) (_ : World L) (_ : Sheaves L) (_ : Places L) (Θ : Integers.Theta L) (F : Frobenii Θ.primes),
    Integers.Large L ∧ HasReadings L ∧ Supplies Θ F := by
  obtain ⟨L₀, _, Θ₀, swaps, h⟩ := NumberFields.out
  obtain ⟨L, _, _, _, φ, D, large, _, s⟩ := exists_spread Θ₀ swaps
  obtain ⟨readings, M₀, t⟩ := h L φ
  generalize Θ₀.map φ.weak = Θ at s M₀ t
  choose L' _ _ _ R using fun Z (N : Cover Θ Z) => CoversAreCurves.out N
  replace R Z N := (R Z N).some
  have curves {Z : Flow} (N : Cover Θ Z) (lie : Z.Lie) : ∃ C : FullCurve D Z, Inside N.act (.ofHom (.id Z)) C ∧
      (∀ p, ∀ᵐ v ∂placesOver D p, C.frob (p, v) ∈ N.act.periods v) ∧ C.energy = (R Z N).curve.energy ∧
      ∀ p, (∀ᵐ v ∂placesOver D p, ∀ u ∈ N.act.periods v, Z.pos u = 0 → u = 1) → p ∈ C.good := by
    obtain ⟨θ⟩ := s.nonempty_choice N
    obtain ⟨C, i, e, -, energy, good⟩ := s.exists_curve (R Z N) θ (.ofHom (.id Z)) lie
    exact ⟨C, i, by rw [e]; exact θ.period, funext energy, fun p h => (good p).2 (ae_stab _ 0 isClosed_singleton h)⟩
  have pull {Z Z' : Flow} {M : Cover Θ Z} {N : Cover Θ Z'} {q ψ} {L' : Lin} [World L'] [Sheaves L'] [Places L'] (R' : Realisation M L') (lie : Z'.Lie)
      (r : Restricts M N q) (o : Rules.IsOpenProfile ψ) : R'.curve.energy (ψ ∘ q) = (R Z' N).curve.energy ψ :=
    let ⟨_, i, h, _⟩ := curves N lie; s.energy_eq R' r (i.periods_eq h) _ o
  obtain ⟨C, i, -⟩ := curves Θ.cover Flow.line.lie
  obtain ⟨F, tower⟩ := s.exists_tower t
  have same := i.sameField
  have towers {Z : Flow} (M : Cover (bandTheta C) Z) (le : M₀.field ≤ M.field) : ∃ T : Tower F M.act, ∀ {Z' : Flow} {N : Cover (bandTheta C) Z'} {q} (h),
      Restricts M N q → (T.curve q h).BelongsTo N ∧ ∀ ψ, Rules.IsOpenProfile ψ → (T.curve q h).energy ψ = (R Z' (same.symm.cover N)).curve.energy ψ := by
    obtain ⟨T, ⟨_, _, _, _, R', e⟩, per⟩ := tower (same.symm.cover M) le
    refine ⟨T, fun {Y N q} lie r => ⟨?_, fun ψ o => (T.energy_curve q lie o).trans (e ▸ pull R' lie ⟨r.1, r.2⟩ o)⟩⟩
    have mem w ψ : N.field ((T.curve q lie).K w ψ) := r.mem.2 ⟨T.mem_K q lie w ψ, per.2 q lie w ψ⟩
    exact belongsTo ⟨mem, q.surjective.forall.2 fun u _ _ o m => (r.act (mem ..) u).trans (T.act_K q lie u o m)⟩
      fun p => (per.1 p).mono fun v h => T.frob_curve q lie _ ▸ r.period h
  have composita (Z : ℕ → Flow) (N : ∀ i, Cover (bandTheta C) (Z i)) : ∃ (Z' : Flow) (M : Cover (bandTheta C) Z'), HasTower F M ∧ ∀ i, (N i).field ≤ M.field := by
    obtain ⟨Z', M, le⟩ := GaloisCurveConstruction.exists_compositum (Z := fun i : Option ℕ => i.elim (.prod GalQ) Z) (Option.rec (same.cover M₀) N)
    obtain ⟨T, h⟩ := towers M (le none)
    exact ⟨Z', M, ⟨T, fun Y q lie => (exists_quotient M q).imp fun N r => ⟨(h lie r).1, fun _ _ _ => ⟨r.mem, r.act⟩⟩⟩, fun i => le (some i)⟩
  refine ⟨L, _, _, _, bandTheta C, F, large, readings, fun N lie => (curves (same.symm.cover N) lie).imp fun _ h => belongsTo h.1 h.2.1, composita, fun c m => ?_,
    ⟨fun Z N => (R Z (same.symm.cover N)).curve.energy, fun lie r => pull _ lie ⟨r.1, r.2⟩,
      fun N lie => (curves (same.symm.cover N) lie).imp fun _ h => ⟨belongsTo h.1 h.2.1, h.2.2⟩, _, _, towers (same.cover M₀) le_rfl⟩, fun p ε e => ?_⟩
  swap
  · obtain ⟨X, Y, x, y, act, s⟩ := s p ε e
    have k u {B : L.Sub Unit} (m : Θ.field B) := (same.symm.cover (bandTheta C).cover).apply_eq Θ.cover.toAbove (u := u) (u' := u) rfl m
    exact ⟨X, Y, same.field.ge x, same.field.ge y, fun u => ⟨(k u x).trans (act u).1, (k u y).trans (act u).2⟩, s⟩
  obtain ⟨G, _, _, _, _, _, ⟨E⟩⟩ := c.1
  obtain ⟨Z, N, -, m⟩ := exists_cover_mem (bandTheta C).cover.toAbove E m
  obtain ⟨Z', M, t, le⟩ := composita _ fun _ => N
  exact ⟨Z', M, t, fun a => le 0 (m a)⟩

end GaussianFoundations.Motives
end
end

-- Motives/GaloisCurves/ExtensionCurves.lean
section
noncomputable section
namespace GaussianFoundations.Motives.GaloisCurveConstruction
open Filter Topology Set Integers Galois Places MeasureTheory NumberField
open Rules (IsOpenProfile)
variable {L : Lin} [World L] {Z Z' Z'' : Flow} {Θ : Integers.Theta L} {M : Cover Θ Z} {N : Cover Θ Z'} {P : Cover Θ Z''} {q : Onto Z Z'}

theorem Restricts.le (r : Restricts M N q) : N.field ≤ M.field := fun _ _ _ m => (r.mem.1 m).1

theorem Restricts.trans {a b} (r : Restricts M N q) (s : Restricts N P a) (e : ∀ z, a (q z) = (b : Onto Z Z'') z) : Restricts M P b where
  mem := ⟨fun m => ⟨r.le (s.le m), fun u h => by rw [← r.act (s.le m), ← s.act m, e, h, P.act.one_apply m]⟩, fun ⟨m, h⟩ =>
    have n := r.mem.2 ⟨m, fun u k => h u (by rw [← e, k, map_one])⟩
    s.mem.2 ⟨n, q.surjective.forall.2 fun u k => (r.act n u).trans (h u (e u ▸ k))⟩⟩
  act m u := by rw [← e, s.act m, r.act (s.le m)]

theorem exists_sup [HasCopies L] (N : Cover Θ Z') (P : Cover Θ Z'') (h : Z'.Lie) (k : Z''.Lie) : ∃ (Z : Flow) (M : Cover Θ Z) (a b : _), Z.Lie ∧
    Restricts M N a ∧ Restricts M P b ∧ (∀ z, a z = 1 → b z = 1 → z = 1) ∧ M.field = N.field ⊔ P.field := by
  obtain ⟨Y, Ω, le⟩ := exists_compositum (Z := Bool.rec Z' Z'') (Bool.rec N P)
  obtain ⟨a, x⟩ := exists_restricts Ω N (le false); obtain ⟨b, y⟩ := exists_restricts Ω P (le true)
  obtain ⟨Z, q, lie, ker⟩ := a.exists_compositum b h k
  obtain ⟨M, r⟩ := exists_quotient Ω q
  have down {Z'} {N : Cover Θ Z'} {a} (x : Restricts Ω N a) (h : ∀ u, q u = 1 → a u = 1) : ∃ c, Restricts M N c ∧ ∀ u, c (q u) = a u :=
    (exists_restricts M N fun _ _ _ m => r.mem.2 ⟨x.le m, fun u e => (x.mem.1 m).2 u (h u e)⟩).imp fun c s =>
      ⟨s, fun u => eq_of_act N (by simp) fun _ _ X m => by rw [s.act m, r.act (s.le m), x.act m]⟩
  obtain ⟨c, x, e⟩ := down x fun u h => ((ker u).1 h).1; obtain ⟨d, y, f⟩ := down y fun u h => ((ker u).1 h).2
  have inj : ∀ z, c z = 1 → d z = 1 → z = 1 := q.surjective.forall.2 fun u h k => (ker u).2 ⟨e u ▸ h, f u ▸ k⟩
  refine ⟨Z, M, c, d, lie, x, y, inj, le_antisymm ?_ (sup_le x.le y.le)⟩
  intro ι _ X m
  refine M.facts.intermediate (N.le.trans le_sup_left) (sup_le x.le y.le) m fun g fix => ?_
  have one {Z'} {Q : Cover Θ Z'} {c} (x : Restricts M Q c) (l : Q.field ≤ N.field ⊔ P.field) : c g = 1 :=
    Q.faithful _ ((c.pos_hom _).trans g.2) fun _ _ X m => (x.act m _).trans (fix _ _ (l m))
  exact (Subtype.ext (inj _ (one x le_sup_left) (one y le_sup_right)) : g = 1) ▸ M.act.one_apply m

variable [Sheaves L] [Places L] {F : Frobenii Θ.primes}

theorem Restricts.frob_eq (r : Restricts M N q) {c : Curve Θ.primes Z} {c' : Curve Θ.primes Z'} (b : c.BelongsTo M) (b' : c'.BelongsTo N) (p)
    (g : p ∈ c.good ∩ c'.good) : ∀ᵐ v ∂placesOver Θ.primes p, q (c.frob (p, v)) = c'.frob (p, v) := by
  filter_upwards [b.periods p g.1, b'.periods p g.2] with v e e'
  obtain ⟨n, h⟩ := Subgroup.mem_zpowers_iff.1 (e'.subset (r.period (e.superset (Subgroup.mem_zpowers _))))
  obtain rfl : n = 1 := by simpa [c.pos_frob, c'.pos_frob, (log_prime_pos p).ne'] using congrArg Z'.pos h
  simpa using h.symm

theorem exists_ofField (T : Tower F M.act) : ∃ C, ∀ (E : IntermediateField ℚ Qbar) [NumberField E] [IsGalois ℚ E], ∃ (Y : Flow) (q : Onto Z Y) (lie e : _),
    (T.curve q lie).OfField F ∅ C E e ∧ ∀ z (g : Y.ker), q z = g → e g = GalQ.res E (T.galois z) := by
  refine T.energy_strip.imp fun C hC E _ _ => ?_
  obtain ⟨Y, q, c, lie, (e : ∀ z, c (q z) = GalQ.res E (T.galois z)), inj, real, good⟩ :=
    T.exists_finite_curve ⟨GalQ.res E, InfiniteGalois.restrictNormalHom_continuous E⟩
  have phase z : c (Y.phase z) = c z := by rw [Y.phase_apply, map_mul, ← real, e, T.galois_real, map_one, one_mul]
  let j : Y.ker ≃* Gal(E/ℚ) := .ofBijective (c.toMonoidHom.comp Y.ker.subtype) ⟨fun x y h => Subtype.ext (inj x y (x.2.trans y.2.symm) h),
    (GalQ.res_surjective E).forall.2 fun σ => let ⟨z, a, b⟩ := T.exists_galois_eq σ 0; ⟨⟨q z, (q.pos_hom z).trans a⟩, b ▸ e z⟩⟩
  refine ⟨Y, q, lie, j, ⟨fun p _ n => good p (T.pos_inertia p) fun σ m => (GalQ.res_eq_one E).2 ((inertia_le_iff_not_dvd E p.2).2 n m),
    fun p _ _ => (T.galois_frob p).mono fun v g x => ?_, fun ξ g h pos ι m => ?_⟩, fun z g h => (congrArg c h).symm.trans (e z)⟩
  · rw [show j ((T.curve q lie).colour (p, v)) = GalQ.res E (F (p, v)) from (phase _).trans (by rw [T.frob_curve, e, g])]
    exact AlgEquiv.restrictNormalHom_apply ..
  obtain ⟨σ, s⟩ := GalQ.res_surjective E (c g)
  have k z : Y.phase z = g ↔ c z = c g := ⟨fun h => by rw [← h, phase], fun h => inj _ _ ((Y.pos_phase z).trans g.2.symm) ((phase z).trans h)⟩
  have := Finite.of_equiv _ j.symm.1
  have o : IsOpenProfile (stripOf h ξ ι g) := FullCurveStrips.isOpen_strip pos.le
  have x : stripOf h ξ ι g ∘ q = constIndicatorProfile h {z | Z.pos z ∈ Ioo ξ (ξ + ι) ∧ σ⁻¹ * T.galois z ∈ E.fixingSubgroup} := by
    classical
    ext z; simp only [stripOf, constIndicatorProfile, Function.comp, indicator, mem_ofPred, k, q.pos_hom, e, ← GalQ.res_eq_one, map_mul, map_inv, s, inv_mul_eq_one, eq_comm (a := c g)]
  rw [T.energy_curve q lie o, ← q.comass_comp o.lsc.measurable, x]
  exact hC E σ ξ h pos ι m

theorem exists_code (T : Tower F M.act) (q : Onto Z Z') {Y : L.Sub Unit} (n : M.field Y) (fix : ∀ u, q u = 1 → M.act u Y = Y) :
    ∃ x, IsCode Θ.primes (q ∘ T.frob) x ∧ ∀ z, x (q z) = M.act z Y := by
  obtain ⟨x, e⟩ : ∃ x : Z' → L.Sub Unit, ∀ z, x (q z) = M.act z Y := ⟨fun z => M.act (Function.surjInv q.surjective z) Y, fun z => by
    dsimp only
    rw [← inv_mul_cancel_right (Function.surjInv ..) z, M.act.mul_apply _ _ n, fix (_ * _) (by simp [Function.surjInv_eq q.surjective])]⟩
  have c := T.isCode n
  refine ⟨x, ⟨Metric.uniformContinuous_iff.2 fun ε p => ?_, fun ε p => (c.cheap ε p).imp fun A k => q.surjective.forall.2 fun z => by simpa [e] using k z,
    fun ε p => (c.crosses ε p).imp fun h k => ⟨k.1, q.surjective.forall.2 fun z => by simpa only [Function.comp, ← map_inv, ← map_mul, e, q.exp_hom] using k.2 z⟩⟩, e⟩
  have cx : Continuous x := q.isOpenQuotientMap.isQuotientMap.continuous_iff.2 (by simpa only [Function.comp_def, e] using M.act.continuous n)
  refine (Metric.continuous_iff.1 cx 1 ε p).imp fun r k => ⟨k.1, q.surjective.forall₂.2 fun a b d => ?_⟩
  have := k.2 (q (a * b⁻¹)) (by rwa [← dist_mul_right _ _ (q b), ← map_mul, inv_mul_cancel_right, one_mul])
  rw [← map_one q.hom, e, e, ← (M.act b).dist_eq (M.act.mem _ n) (M.act.mem _ n), ← M.act.mul_apply _ _ n, ← M.act.mul_apply _ _ n] at this
  simpa [e] using this

theorem Energies.allCurves [HasCopies L] {E} (H : Energies Θ F E)
    (recurs : ∀ {A}, Recurrent Θ.primes A → ∃ (Z : Flow) (M : Cover Θ Z), HasTower F M ∧ LiesAlong M.act A) : Nonempty (AllCurves Θ F) := by
  choose c b energy good using @H.curve
  have self {Z} (N : Cover Θ Z) : Restricts N N (.ofHom (.id _)) := ⟨by simp +contextual, fun _ _ => rfl⟩
  have unram {Z} {N : Cover Θ Z} {c : Curve Θ.primes Z} (b : c.BelongsTo N) {p} (g : p ∈ c.good) :
      ∀ᵐ v ∂placesOver Θ.primes p, ∀ u ∈ N.act.periods v, Z.pos u = 0 → u = 1 := (b.periods p g).mono fun v e u m z => by
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 (e.subset m)
    rw [Z.pos_zpow, c.pos_frob, mul_eq_zero_iff_right (log_prime_pos p).ne', Int.cast_eq_zero] at z; simp [z]
  have covers {Z Z'} {M : Cover Θ Z} {N : Cover Θ Z'} {q} (h h') (r : Restricts M N q) : (c M h).Covers (c N h').toCurve q :=
    ⟨r.frob_eq (b ..) (b ..), fun o => by rw [energy, energy, H.pull h' r o]⟩
  have both {Z Z₁ Z₂} {M : Cover Θ Z} {N₁ : Cover Θ Z₁} {N₂ : Cover Θ Z₂} {q₁ q₂} (h h₁ h₂) (x : Restricts M N₁ q₁) (y : Restricts M N₂ q₂)
      (i : ∀ z, q₁ z = 1 → q₂ z = 1 → z = 1) : (c N₁ h₁).good ∩ (c N₂ h₂).good ⊆ (c M h).good := fun p g => good _ _ _ <| by
    filter_upwards [unram (b ..) g.1, unram (b ..) g.2] with v s t u m z using i u (s _ (x.period m) (by simpa)) (t _ (y.period m) (by simpa))
  obtain ⟨Z, M, T, tower⟩ := H.tower
  obtain ⟨C, fields⟩ := exists_ofField T
  have of {Y} {N : Cover Θ Y} {q} (r : Restricts M N q) {h} {E : IntermediateField ℚ Qbar} [NumberField E] [IsGalois ℚ E] {e}
      (o : (T.curve q h).OfField F ∅ C E e) : (c N h).OfField F ∅ C E e := by
    have g p m n := good N h p (unram (tower h r).1 (o.good p m n))
    have := Finite.of_equiv _ e.symm.1
    refine ⟨g, fun p m n => ?_, fun ξ g t pos => by rw [energy]; exact fun ι => (tower h r).2 _ (FullCurveStrips.isOpen_strip (ξ := ξ) (ι := ι) (g := g) pos.le) ▸ o.energy ξ g t pos ι⟩
    filter_upwards [o.frob p m n, (self N).frob_eq (b N h) (tower h r).1 p ⟨g p m n, o.good p m n⟩] with v k (x : (c N h).frob _ = _)
    simpa only [Curve.colour, x] using k
  refine ⟨c, b, fun N h p => ⟨unram (b ..), good N h p⟩,
    fun h h' l => (exists_restricts _ _ l).imp fun q r => ⟨fun _ _ _ => ⟨r.mem, r.act⟩, covers h h' r⟩, fun N₁ N₂ h₁ h₂ => ?_, ?_,
    fun ⟨_, h, _⟩ => h, ⟨C, fun E _ _ => ?_⟩, ?_, fun {A} h => ?_⟩
  · obtain ⟨Z, M, _, _, h, x, y, i, e⟩ := exists_sup N₁ N₂ h₁ h₂
    exact ⟨Z, M, h, e, both h h₁ h₂ x y i⟩
  · obtain ⟨Z₀, a, ker⟩ : ∃ (Z₀ : Flow) (a : Onto Z Z₀), ∀ u, a u = 1 ↔ Z.pos u = 0 ∧ T.galois u = 1 :=
      ⟨_, .ofHom (Z.toQuotient (Z.ker ⊓ T.galois.1.ker) (Z.isCompact_ker.isClosed.inter (isClosed_singleton.preimage T.galois.2)) inf_le_left),
        fun _ => Flow.toQuotient_eq_one⟩
    obtain ⟨σ, eq⟩ := a.exists_factor T.galois fun u h => ((ker u).1 h).2
    obtain ⟨M₀, r₀⟩ := exists_quotient M a
    let j : Z₀.ker ≃* GalQ := .ofBijective (σ.1.comp Z₀.ker.subtype) ⟨(injective_iff_map_eq_one _).2 (Subtype.forall.2 (a.surjective.forall.2 fun u m h =>
      Subtype.ext ((ker u).2 ⟨a.pos_hom u ▸ m, eq u ▸ h⟩))), fun g => let ⟨z, x, y⟩ := T.exists_galois_eq g 0; ⟨⟨a z, (a.pos_hom z).trans x⟩, y ▸ eq z⟩⟩
    have cj : Continuous j.1 := σ.2.comp continuous_subtype_val
    refine ⟨C, Z₀, M₀, ⟨j, cj, cj.continuous_symm_of_equiv_compact_to_t2⟩, fun E _ _ => ?_⟩
    obtain ⟨Y, q, h, e, o, res⟩ := fields E
    obtain ⟨d, comp⟩ := a.exists_comp q fun u h => have ⟨x, y⟩ := (ker u).1 h
      congrArg Subtype.val (e.map_eq_one_iff.1 ((res u ⟨q u, (q.pos_hom u).trans x⟩ rfl).trans (by rw [y, map_one])))
    obtain ⟨N, r⟩ := exists_quotient M₀ d
    refine ⟨Y, N, h, d, e, fun _ _ _ => ⟨r.mem, r.act⟩, of (r₀.trans r comp) o, Subtype.forall.2 (a.surjective.forall.2 fun u m g k x => ?_)⟩
    rw [res u g (comp u ▸ k), ← eq]; exact AlgEquiv.restrictNormalHom_apply ..
  · obtain ⟨Y, q, h, e, o, -⟩ := fields E
    obtain ⟨N, r⟩ := exists_quotient M q
    exact ⟨Y, _, ⟨N, h, rfl⟩, e, of r o⟩
  · rintro Z₁ Z₂ _ _ ⟨N₁, h₁, rfl⟩ ⟨N₂, h₂, rfl⟩
    obtain ⟨Z, M, _, _, h, x, y, i, -⟩ := exists_sup N₁ N₂ h₁ h₂
    exact ⟨Z, _, ⟨M, h, rfl⟩, _, _, covers _ _ x, covers _ _ y, i, both h h₁ h₂ x y i⟩
  obtain ⟨Z, M, ⟨T, k⟩, m, line⟩ := recurs h
  refine ⟨Z, T.frob, _, T.measurable_frob, T.pos_frob, T.equidistributed, T.isCode m, line, fun ε e => ?_, fun Y q h => ?_⟩
  · obtain ⟨Y, q, X, h, n, d, fix⟩ := T.exists_lie m e
    obtain ⟨x, code, e⟩ := exists_code T q n fix
    exact ⟨Y, q, x, h, code, fun z => by rw [e, PartialRankEmbedding.dist_eq _ m n]; exact d.le⟩
  obtain ⟨N, x, -⟩ := k Y q h
  refine ⟨_, ⟨N, h, rfl⟩, fun ε e => most_iff.2 (most_le_likely (likely_of_ae (((c N h).eventually_good.and (T.curve q h).eventually_good).mono fun p g => ?_)))⟩
  filter_upwards [(self N).frob_eq (b N h) x p g] with v (x : (c N h).frob _ = _) using by simp [x, T.frob_curve, e.le]

end GaussianFoundations.Motives.GaloisCurveConstruction
end
end

-- Motives/Assembly/GaloisExtensions.lean
section
namespace GaussianFoundations.Motives
open Integers

instance : GaloisCurveConstruction.AllCrossings := ⟨fun h => ⟨inferInstance, h.primeCrossings⟩⟩

section
variable {L : Lin} [World L] [Sheaves L] [Places L] [Integers.Large L] {Θ : Integers.Theta L} {F : Frobenii Θ.primes} (s : Supplies Θ F)
include s

theorem Supplies.recurrence {A} (r : Recurrent Θ.primes A) : ∃ (Z : Flow) (M : Cover Θ Z), HasTower F M ∧ LiesAlong M.act A := by
  obtain ⟨Ω, cl⟩ := (fieldOfIntegers.2 L Θ).1.embeds
  obtain ⟨u, dense⟩ := TopologicalSpace.exists_dense_seq ℝ
  obtain ⟨Z, N, T, m⟩ := s.countable cl fun n => r.mem_closure cl (u n)
  exact ⟨Z, N, T, r.liesAlong N fun ξ => dense.induction_on ξ ((N.field.closed _).preimage r.uniformContinuous.continuous) m⟩

theorem Supplies.appendix : Appendix Θ F where
  curves := s.curves
  lFunctions lie b := b.hasLFunctions lie
  numberFields := let ⟨_, _, h, _⟩ := s.composita _ fun _ => Θ.cover; h.numberFields
  composita := s.composita
  recurrence := s.recurrence
  allCurves := s.energies.elim fun _ h => h.allCurves s.recurrence

end

theorem exists_appendix_ord : ∃ (L : Lin) (_ : World L) (_ : Sheaves L) (_ : Places L) (Θ : Integers.Theta L) (F : Frobenii Θ.primes),
    Integers.Large L ∧ HasReadings L ∧ Appendix Θ F ∧ ∀ (Z : Flow) (N : Cover Θ Z) (L' : Lin) [World L'] [Sheaves L'] [Places L'] (R : Realisation N L') (p),
      (R.ext.weak.primes Θ.primes).ord p =ᵐ[MeasureTheory.volume] R.curve.ord p :=
  let ⟨L, _, _, _, Θ, F, l, r, s⟩ := exists_supplies; ⟨L, _, _, _, Θ, F, l, r, s.appendix, fun _ _ _ _ _ _ R => s.spread.ord_eq R⟩

theorem exists_appendix : ∃ (L : Lin) (_ : World L) (_ : Sheaves L) (_ : Places L) (Θ : Integers.Theta L) (F : Frobenii Θ.primes),
    Integers.Large L ∧ HasReadings L ∧ Appendix Θ F :=
  let ⟨L, _, _, _, Θ, F, l, r, s⟩ := exists_supplies; ⟨L, _, _, _, Θ, F, l, r, s.appendix⟩

end GaussianFoundations.Motives
end

-- SlidingFunctions/Curves/Generation.lean
section
namespace GaussianFoundations.SlidingFunctions.Curves
open Filter Topology MeasureTheory Set Rules Motives Motives.GaloisCurveConstruction Galois GaussianFoundations.Integers
variable {L : Lin} [World L] [Sheaves L] [Places L] [HasCopies L] {Θ : GaussianFoundations.Integers.Theta L} {Z : Flow} {N : Cover Θ Z} {C : FullCurve Θ.primes Z}

theorem exists_test_near {ψ : Z → ℝ} (o : IsOpenProfile ψ) {ε : ℝ} (e : 0 < ε) :
    ∃ φ, ∃ B ∈ Zeros.flowTestFunctions Z, IsOpenProfile φ ∧ φ ≤ ψ ∧ φ ≤ B ∧ mass ψ - ε < mass φ ∧ mass B < mass φ + ε := by
  obtain ⟨φ, i, l, -⟩ := o.exists_within e
  obtain ⟨r, -, sub⟩ := (i.profile.compact.image Z.continuous_pos).isBounded.exists_pos_norm_lt
  have b := (Local.isOpenProfile_constIndicatorProfile_Icc zero_le_one ((isOpen_Ioo (a := -r) (b := r)).preimage Z.continuous_pos) (preimage_mono Ioo_subset_Icc_self)).profile
  obtain ⟨δ, d, small⟩ := exists_pos_mul_lt e (mass (constIndicatorProfile 1 (Z.pos ⁻¹' Ioo (-r) r)))
  obtain ⟨B, t, s, h⟩ := Zeros.flowTestFunctions.dense i.continuous i.profile.compact (isOpen_Ioo (a := -r) (b := r)) (fun z m => abs_lt.1 (sub _ ⟨z, m, rfl⟩)) d
  refine ⟨φ, B, t, i.isOpen, i.le o, (h · |>.1), l, (mass_mono (.of_continuous (Zeros.flowTestFunctions.continuous t) (Zeros.flowTestFunctions.compact t)
    fun z => (i.profile.nonneg z).trans (h z).1) (i.profile.add (b.smul d.le)) fun z => ?_).trans_lt (by simpa [mass_add i.profile (b.smul d.le), mul_comm δ])⟩
  by_cases m : z ∈ Z.pos ⁻¹' Ioo (-r) r
  · simpa [constIndicatorProfile, indicator_of_mem m] using (h z).2
  · simpa [constIndicatorProfile, indicator_of_notMem m, image_eq_zero_of_notMem_tsupport (mt (s ·) m)] using i.profile.nonneg z

theorem le_of_kernels (b : C.BelongsTo N) {P : SubField L} (c : constants L ≤ P) (h : ∀ w, ∀ ψ ∈ Zeros.flowTestFunctions Z, 0 ≤ ψ → P (C.K w ψ)) : N.field ≤ P := by
  have i : GaloisCurveConstruction.Inside N.act (.ofHom (.id Z)) C := ⟨b.mem_K, b.act_K⟩
  have all {w : ℕ} {ψ} (o : IsOpenProfile ψ) (m : mass ψ < w) : P (C.K w ψ) := (P.closed _).closure_subset <| Metric.mem_closure_iff.2 fun ε e => by
    have w0 := (mass_nonneg o.profile).trans_lt m
    obtain ⟨δ, d, l⟩ := exists_between (lt_min (sub_pos.2 m) (half_pos (mul_pos e w0)))
    obtain ⟨φ, B, t, a, p, q, _, _⟩ := exists_test_near o d
    have o' := IsOpenProfile.of_continuous (.of_continuous (Zeros.flowTestFunctions.continuous t) (Zeros.flowTestFunctions.compact t) (a.nonneg.trans q)) (Zeros.flowTestFunctions.continuous t)
    have := mass_mono a.profile o.profile p
    rw [lt_min_iff] at l
    refine ⟨_, h w B t o'.nonneg, (dist_triangle_right _ _ (C.K w φ)).trans_lt ?_⟩
    rw [C.dist_K_of_le a o m p, C.dist_K_of_le a o' (by linarith) q, ← add_div, div_lt_iff₀ w0]; linarith
  refine fun _ _ X x => (N.facts.intermediate (F := P ⊓ N.field) (le_inf (i.le_fieldOf.trans (fieldOf_le.2 ⟨c, fun u => ?_⟩)) N.le) inf_le_right x fun g fix => ?_).1
  · rw [i.act u isOpenProfile_band₃ (by simp)]; exact all (isOpenProfile_band₃.shift _) (by simp)
  obtain ⟨p, good⟩ := C.eventually_good.exists
  obtain ⟨v, s⟩ := (C.apart_all p good).exists
  obtain rfl : g = 1 := Subtype.ext (Separates.eq_one s C.rk_K (by simpa using log_prime_pos p) fun w ψ o m =>
    congrArg (Places.val v ·) ((i.act g o m).symm.trans (fix _ _ ⟨all o m, i.mem ..⟩)))
  exact N.act.one_apply x

end GaussianFoundations.SlidingFunctions.Curves
end

-- SlidingFunctions/Curves/FrobeniusElements.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Curves
open Filter Set GaussianFoundations.Integers Galois Places MeasureTheory Motives Motives.GaloisCurveConstruction TopologicalSpace

theorem exists_extension {L : Lin} [World L] [Sheaves L] [Places L] [GaussianFoundations.Integers.Large L] [Saturated L] {Θ : GaussianFoundations.Integers.Theta L} {F : Frobenii Θ.primes}
    {Z₀ Z : Flow} (M₀ : Cover Θ Z₀) (T : Motives.Tower F M₀.act) (per : ∀ p, ∀ᵐ v ∂placesOver Θ.primes p, T.frob (p, v) ∈ M₀.act.periods v)
    (M : Cover Θ Z) (le : M₀.field ≤ M.field) : ∃ E : SlidingFunctions.Extension Θ F Z, E.toCover = M := by
  obtain ⟨q, r⟩ := exists_restricts M M₀ le
  let γ := T.galois.comp q.hom
  have : Countable (Clopens GalQ) := Clopens.countable_iff_secondCountable.2 inferInstance
  have lev (p : Nat.Primes) := (isClosed_singleton (x := Real.log p)).preimage Z.continuous_pos
  have cl (p v) : IsClosed (Z.pos ⁻¹' {_} ∩ M.act.periods v) := (lev p).inter ((isClosed_periods M.act).preimage (.prodMk_right v))
  choose f m e using fun p : Nat.Primes => @exists_selection _ _ (parts Θ.primes p) _ _ _ _ (fun v => Z.pos ⁻¹' {Real.log p} ∩ M.act.periods v ∩ γ ⁻¹' {F (p, v)})
    (Z.real (Real.log p)) (fun v => (cl p v).inter (isClosed_singleton.preimage γ.continuous)) fun S s => (@measurableSet_setOfPred _ (parts Θ.primes p) _).1 <| by
      have part (U : Clopens GalQ) : MeasurableSet[parts Θ.primes p] {v | F (p, v) ∈ U} :=
        ⟨measurable_prodMk_left (F.measurableSet U.isOpen), let ⟨_, n, e⟩ := F.exists_part p U.isClopen; (divisible_order n).congr e⟩
      convert MeasurableSet.iInter fun U : Clopens GalQ => (part U).imp
        (parts_periods Θ.primes p M.act (s.inter_right ((lev p).inter (U.isClosed.preimage γ.continuous)))) using 1
      refine Subset.antisymm (fun v ⟨u, i, h, e⟩ => mem_iInter.2 fun U m => ⟨u, ⟨i, h.1, mem_of_eq_of_mem (x := γ u) e m⟩, h.2⟩) fun v h => by_contra fun n => ?_
      obtain ⟨U, c, m, l⟩ := compact_exists_isClopen_in_isOpen ((s.inter_right (cl p v)).image γ.continuous).isClosed.isOpen_compl (x := F (p, v))
        fun ⟨u, i, e⟩ => n ⟨u, i.1, i.2, e⟩
      obtain ⟨u, i, h⟩ := mem_iInter.1 h ⟨U, c⟩ m
      exact l i.2.2 ⟨u, ⟨i.1, i.2.1, h⟩, rfl⟩
  have ae p := ((per p).and (T.galois_frob p)).mono fun v h => (e p v).resolve_right fun n => n.1 <| let ⟨u, k⟩ := r.lift h.1
    ⟨u, ⟨(q.pos_hom u).symm.trans ((congrArg Z₀.pos k.2).trans (T.pos_frob _)), k.1⟩, (congrArg T.galois k.2).trans h.2⟩
  exact ⟨{
    toCover := M, θ x := f x.1 x.2, galois := γ, surjective := T.surjective.comp q.surjective
    measurable_θ := measurable_from_prod_countable_right fun p _ t => (m p t).1
    pos_θ x := (e x.1 x.2).elim (·.1.1) fun h => by rw [h.2, Z.pos_real]
    isFrobenius p := by filter_upwards [ae p, F.isFrobenius p] with v e h using (show γ (f p v) = _ from e.2) ▸ h
    period p := (ae p).mono fun _ => (·.1.2)
    galois_θ p := (ae p).mono fun _ => (·.2)
    exists_div p _ t := Saturated.out (m p t).2 }, rfl⟩

theorem exists_supplies : ∃ (L : Lin) (_ : World L) (_ : Sheaves L) (_ : Places L) (Θ : GaussianFoundations.Integers.Theta L) (F : Frobenii Θ.primes),
    GaussianFoundations.Integers.Large L ∧ HasReadings L ∧
      (∃ (Z₀ : Flow) (M₀ : Cover Θ Z₀), ∀ (Z : Flow) (M : Cover Θ Z), M₀.field ≤ M.field → ∃ E : SlidingFunctions.Extension Θ F Z, E.toCover = M) ∧ Supplies Θ F := by
  obtain ⟨L₀, _, Θ₀, swaps, h⟩ := NumberFields.out
  obtain ⟨L, _, _, _, φ, D, large, _, s⟩ := exists_spread Θ₀ swaps
  obtain ⟨readings, M₀, t⟩ := h L φ
  generalize Θ₀.map φ.weak = Θ at s M₀ t
  choose L' _ _ _ R using fun Z (N : Cover Θ Z) => CoversAreCurves.out N
  replace R Z N := (R Z N).some
  have curves {Z : Flow} (N : Cover Θ Z) (lie : Z.Lie) : ∃ C : FullCurve D Z, Inside N.act (.ofHom (.id Z)) C ∧
      (∀ p, ∀ᵐ v ∂placesOver D p, C.frob (p, v) ∈ N.act.periods v) ∧ C.energy = (R Z N).curve.energy ∧
      ∀ p, (∀ᵐ v ∂placesOver D p, ∀ u ∈ N.act.periods v, Z.pos u = 0 → u = 1) → p ∈ C.good := by
    obtain ⟨θ⟩ := s.nonempty_choice N
    obtain ⟨C, i, e, -, energy, good⟩ := s.exists_curve (R Z N) θ (.ofHom (.id Z)) lie
    exact ⟨C, i, by rw [e]; exact θ.period, funext energy, fun p h => (good p).2 (ae_stab _ 0 isClosed_singleton h)⟩
  have pull {Z Z' : Flow} {M : Cover Θ Z} {N : Cover Θ Z'} {q ψ} {L' : Lin} [World L'] [Sheaves L'] [Places L'] (R' : Realisation M L') (lie : Z'.Lie)
      (r : Restricts M N q) (o : Rules.IsOpenProfile ψ) : R'.curve.energy (ψ ∘ q) = (R Z' N).curve.energy ψ :=
    let ⟨_, i, h, _⟩ := curves N lie; s.energy_eq R' r (i.periods_eq h) _ o
  obtain ⟨C, i, -⟩ := curves Θ.cover Flow.line.lie
  obtain ⟨F, tower⟩ := s.exists_tower t
  have same := i.sameField
  have towers {Z : Flow} (M : Cover (bandTheta C) Z) (le : M₀.field ≤ M.field) : ∃ T : GaussianFoundations.Motives.Tower F M.act, ∀ {Z' : Flow} {N : Cover (bandTheta C) Z'} {q} (h),
      Restricts M N q → (T.curve q h).BelongsTo N ∧ ∀ ψ, Rules.IsOpenProfile ψ → (T.curve q h).energy ψ = (R Z' (same.symm.cover N)).curve.energy ψ := by
    obtain ⟨T, ⟨_, _, _, _, R', e⟩, per⟩ := tower (same.symm.cover M) le
    refine ⟨T, fun {Y N q} lie r => ⟨?_, fun ψ o => (T.energy_curve q lie o).trans (e ▸ pull R' lie ⟨r.1, r.2⟩ o)⟩⟩
    have mem w ψ : N.field ((T.curve q lie).K w ψ) := r.mem.2 ⟨T.mem_K q lie w ψ, per.2 q lie w ψ⟩
    exact belongsTo ⟨mem, q.surjective.forall.2 fun u _ _ o m => (r.act (mem ..) u).trans (T.act_K q lie u o m)⟩
      fun p => (per.1 p).mono fun v h => T.frob_curve q lie _ ▸ r.period h
  have composita (Z : ℕ → Flow) (N : ∀ i, Cover (bandTheta C) (Z i)) : ∃ (Z' : Flow) (M : Cover (bandTheta C) Z'), HasTower F M ∧ ∀ i, (N i).field ≤ M.field := by
    obtain ⟨Z', M, le⟩ := GaloisCurveConstruction.exists_compositum (Z := fun i : Option ℕ => i.elim (.prod GalQ) Z) (Option.rec (same.cover M₀) N)
    obtain ⟨T, h⟩ := towers M (le none)
    exact ⟨Z', M, ⟨T, fun Y q lie => (exists_quotient M q).imp fun N r => ⟨(h lie r).1, fun _ _ _ => ⟨r.mem, r.act⟩⟩⟩, fun i => le (some i)⟩
  obtain ⟨T₀, -, per₀, -⟩ := tower M₀ le_rfl
  refine ⟨L, _, _, _, bandTheta C, F, large, readings, ⟨_, same.cover M₀, fun _ => exists_extension (same.cover M₀) T₀ per₀⟩,
    fun N lie => (curves (same.symm.cover N) lie).imp fun _ h => belongsTo h.1 h.2.1, composita, fun c m => ?_,
    ⟨fun Z N => (R Z (same.symm.cover N)).curve.energy, fun lie r => pull _ lie ⟨r.1, r.2⟩,
      fun N lie => (curves (same.symm.cover N) lie).imp fun _ h => ⟨belongsTo h.1 h.2.1, h.2.2⟩, _, _, towers (same.cover M₀) le_rfl⟩, fun p ε e => ?_⟩
  swap
  · obtain ⟨X, Y, x, y, act, s⟩ := s p ε e
    have k u {B : L.Sub Unit} (m : Θ.field B) := (same.symm.cover (bandTheta C).cover).apply_eq Θ.cover.toAbove (u := u) (u' := u) rfl m
    exact ⟨X, Y, same.field.ge x, same.field.ge y, fun u => ⟨(k u x).trans (act u).1, (k u y).trans (act u).2⟩, s⟩
  obtain ⟨G, _, _, _, _, _, ⟨E⟩⟩ := c.1
  obtain ⟨Z, N, -, m⟩ := exists_cover_mem (bandTheta C).cover.toAbove E m
  obtain ⟨Z', M, t, le⟩ := composita _ fun _ => N
  exact ⟨Z', M, t, fun a => le 0 (m a)⟩

end GaussianFoundations.SlidingFunctions.Curves
end
end

-- SlidingFunctions/Consequences/ExplicitFormulas.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Consequences
open Filter Topology Set MeasureTheory Zeros Integers
open Motives (Onto Frobenii)
open scoped ContDiff
variable {Z Z' : Flow} {θ : ℕ → Z}

instance : Riemann := Zeros.riemann Main.riemann

def HasFormula (θ : ℕ → Z) (φ : Z → ℂ) (z : ℝ → ℕ) : Prop :=
  ∃ a, Zeta.Obeys a ‖φ 1‖ (∫ g, φ g ∂haar Z) z ∧ ∀ᶠ p : ℕ in atTop, p.Prime → ∀ j : ℕ, 0 < j → a (j * Real.log p) = φ (θ p ^ j)

def HaveFormulas (θ : ℕ → Z) {ι : Type} [Fintype ι] (φ : ι → Z → ℂ) : Prop := ∃ z : ι → ℝ → ℕ, (∀ i, HasFormula θ (φ i) (z i)) ∧
  ∀ (f : ι → ℝ → ℂ) (B : ℝ → ℝ), (∀ i, ContDiff ℝ ∞ (f i) ∧ HasCompactSupport (f i)) → Continuous B → HasCompactSupport B →
    (∀ x, ∑ i, (f i (Z.pos x) * φ i x).re ∈ Icc 0 (B (Z.pos x))) → ∑ i, (f i 0 * φ i 1).re = 0 →
      ∑ i, ∑' t, z i t * (transform (f i) t).re ≤ (∫ ξ, B ξ) + ∫ ξ, Real.exp ξ * B ξ

theorem haveFormulas_of_spectrum {𝓔 : Energy Z} {κ N} {S : Spectrum Z} (h : 𝓔.Crosses κ) (G : S.Gives 𝓔) (int : S.Integral)
    (frob : Zeros.Frobenius κ N θ) {ι : Type} [Fintype ι] (σ : ι → URep Z) : HaveFormulas θ fun i => (σ i).char := by
  choose J _ ρ irr sum using fun i => (σ i).char_eq_sum
  have mem (i j) : (ρ i j).char ∈ Irr Z := ⟨_, irr i j, rfl⟩
  choose a z o zeros terms using fun i => exists_obeys h G int frob (σ i) (mem i) (sum i)
  refine ⟨z, fun i => ⟨a i, by simpa using o i, eventually_atTop.2 ⟨N, fun p l prime => terms i p prime l⟩⟩, fun f B s c k le one => ?_⟩
  have test (x : Σ i, J i) := flowTestFunctions.re_mem (s x.1).1 (s x.1).2 (ρ x.1 x.2).char_mem
  let τ : flowTestFunctions Z →+ ℝ := .mk' (fun A => 2 * S.τ A) fun A B => by rw [← mul_add, ← S.isTrace.add A.2 B.2]; rfl
  let A : flowTestFunctions Z := ∑ x, ⟨_, test x⟩
  have e (x) : A.1 x = ∑ i, (f i (Z.pos x) * (σ i).char x).re := by
    simp only [A, Submodule.coe_sum, Finset.sum_apply, Fintype.sum_sigma, sum, Finset.mul_sum, Complex.re_sum]
  have b := IsBdd.of_continuous (c.comp' Z.continuous_pos) (hasCompactSupport_comp_pos k)
  have hi : A.1 ≤ fun x => B (Z.pos x) := fun x => e x ▸ (le x).2
  convert (maximum_principle G A.2 (fun x => e x ▸ (le x).1) (by rwa [e, Z.pos_one])).trans
    (add_le_add (mass_mono (flowTestFunctions.isBdd A.2) b hi) (comass_mono (flowTestFunctions.isBdd A.2) b hi)) using 1
  · refine Eq.trans ?_ (map_sum τ _ _).symm
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [zeros, Finset.sum_mul]
    exact (hasSum_sum fun j _ => hasSum_character S (mem i j) (s i).1 (s i).2).tsum_eq
  · exact (let hCongr1 := integral_comp_pos B; let hCongr2 := integral_comp_pos fun ξ => Real.exp ξ * B ξ; congr(($hCongr1) + ($hCongr2))).symm

variable {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {F : Frobenii Θ.primes}

theorem haveFormulas_of_cover [Integers.Large L] (N : Cover Θ Z) (lie : Z.Lie)
    (h : ∀ᶠ p : Nat.Primes in cofinite, ∀ᵐ v ∂placesOver Θ.primes p, ∀ u ∈ N.act.periods v, Z.pos u = Real.log p → IsConj u (θ p))
    {ι : Type} [Fintype ι] (σ : ι → URep Z) : HaveFormulas θ fun i => (σ i).char := by
  obtain ⟨L', _, _, _, ⟨R⟩⟩ := CoversAreCurves.out N
  have := R.curve.hasZeros Main.riemann
  obtain ⟨κ, S, s, -⟩ := Motives.GaloisCurveConstruction.exists_spectrum (R.arithmetic lie)
  obtain ⟨p₀, Fr, pos, orbit, likely, -⟩ := R.exists_frobenius lie (R.arithmetic lie).zeros
  have same {x y : Z} (c : IsConj x y) : Z.pos y = Z.pos x := by obtain ⟨g, rfl⟩ := isConj_iff.1 c; simp
  obtain ⟨n, conj⟩ := eventually_atTop.1 <| (Motives.eventually_primes_iff (Q := fun p => IsConj (Fr p) (θ p))).1 <| by
    filter_upwards [h, (likely_iff.1 likely).eventually_lt_const one_pos] with p h l
    have : ∃ᵐ v ∂placesOver Θ.primes p, ∃ u ∈ N.act.periods v, IsConj (Fr p) u := fun a => l.ne ((measure_congr (ae_eq_univ.2 a)).trans measure_univ)
    obtain ⟨v, ⟨u, m, k⟩, h⟩ := (this.and_eventually h).exists
    exact k.trans (h u m ((same k).trans (pos p)))
  refine haveFormulas_of_spectrum (N := max p₀ n) s.crosses s.gives s.integral (fun p prime l => ?_) σ
  obtain ⟨v, e, -⟩ := orbit p prime (le_of_max_le_left l)
  have c := conj p (le_of_max_le_right l) prime
  have stab : R.curve.periods (R.curve.place v.place) = _ := v.stab_eq
  refine ⟨(same c).trans (pos p), fun j q => ?_⟩
  rw [← (c.pow j).conjugatesOf_eq, ← pos, ← e]
  exact s.frobenius v.pos (stab ▸ Cross.orbits_point (R.curve.place v.place) (stab ▸ Z.hasLength_zpowers v.pos)) q

variable (G : Ground Θ F) (E : Extension Θ F Z)

theorem eventually_period {q : Onto Z Z'} {lie} {N : Cover Θ Z'} (b : ((G.old E).curve q lie).BelongsTo N) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ᵐ v ∂placesOver Θ.primes p, ∀ u ∈ N.act.periods v, Z'.pos u = Real.log p → u = q (E.θ (p, v)) := by
  filter_upwards [((G.old E).curve q lie).eventually_good] with p good
  filter_upwards [b.periods p good] with v e u m pos
  obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.1 (e.subset m)
  obtain rfl : i = 1 := by simpa [Motives.Curve.pos_frob, (log_prime_pos p).ne'] using pos
  simp [Motives.Tower.frob_curve]

theorem eventually_isConj (q : Onto Z Z') (lie : Z'.Lie) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ᵐ v ∂placesOver Θ.primes p, IsConj (q ((G.tower E).cls p)) (q (E.θ (p, v))) := by
  filter_upwards [((G.old E).curve q lie).eventually_good] with p good
  have closed (x : Z') : IsClosed (conjugatesOf x) := by
    convert (Z'.isCompact_ker.image (f := fun g => g * x * g⁻¹) (by fun_prop)).isClosed
    refine Set.ext fun y => isConj_iff.trans ⟨fun ⟨g, e⟩ => ⟨Z'.phase g, Z'.pos_phase g, ?_⟩, fun ⟨g, e⟩ => ⟨g, e.2⟩⟩
    simp only [← e, Z'.phase_apply, Z'.real_comm _ g, mul_assoc g, Z'.real_comm _ x]; group
  have m := ((closed (q ((G.tower E).cls p))).preimage q.hom.continuous).measurableSet
  refine (mem_ae_iff_prob_eq_one (m.preimage (E.measurable_θ.comp measurable_prodMk_left))).2 (((G.tower E).law p m fun z m u i => ?_).trans ?_)
  · simpa [((G.old E).good_iff q lie p).1 good u i] using m
  · exact (congrArg volume (sep_eq_self_iff_mem_true.2 fun g _ => q.hom.toMonoidHom.map_isConj (isConj_iff.2 ⟨g, rfl⟩))).trans
      (by simp [unitBand, Z.volume_preimage_pos])

def cls (p : ℕ) : Z := if h : p.Prime then (G.tower E).cls ⟨p, h⟩ else 1

theorem cls_prime (p : Nat.Primes) : cls G E p = (G.tower E).cls p := dite_eq_left p.2

theorem exists_lie {ι : Type} [Fintype ι] (σ : ι → URep Z) : ∃ (Z' : Flow) (q : Onto Z Z'), Z'.Lie ∧ (∀ t, q (Z.real t) = Z'.real t) ∧
    ∀ i, ∃ ρ : URep Z', (σ i).char = ρ.char ∘ q := by
  classical
  let f := (Matrix.blockDiagonal'RingHom _ ℂ).toMonoidHom.comp (.pi fun i => (σ i).hom)
  obtain ⟨Z', q, -, lie, -, ker, real⟩ := Onto.exists_lie (⟨f.codRestrict (Matrix.unitaryGroup _ ℂ) fun z => Matrix.mem_unitaryGroup_iff.2 (by
    rw [show star (f z) = f z⁻¹ from (Matrix.blockDiagonal'_conjTranspose _).trans (congrArg _ (funext fun i => (σ i).conjTranspose_hom z)), ← map_mul]; simp),
    (Continuous.matrix_blockDiagonal' (continuous_pi fun i => (σ i).continuous)).subtype_mk _⟩ : Z →ₜ* _) Motives.Local.noSmall_unitary
  refine ⟨Z', q, lie, real, fun i => ?_⟩
  let ρ := (Units.coeHom _).comp (q.hom.toMonoidHom.liftOfSurjective q.surjective ⟨(σ i).hom.toHomUnits, fun u m => Units.ext <|
    congrFun (Matrix.blockDiagonal'_injective ((congrArg Subtype.val ((ker u).1 m).2).trans Matrix.blockDiagonal'_one.symm)) i⟩)
  have e (z) : ρ (q z) = (σ i).hom z := congrArg Units.val (q.hom.toMonoidHom.liftOfRightInverse_comp_apply ..)
  refine ⟨⟨_, ρ, q.isOpenQuotientMap.continuous_comp_iff.1 ((σ i).continuous.congr fun z => (e z).symm),
    q.surjective.forall.2 fun z => by rw [← map_inv, e, e, URep.unitary], fun t => by rw [← real, e, URep.real]⟩, funext fun z => congrArg Matrix.trace (e z).symm⟩

theorem haveFormulas {ι : Type} [Fintype ι] (σ : ι → URep Z) : HaveFormulas (cls G E) fun i => (σ i).char := by
  obtain ⟨Z', q, lie, real, h⟩ := exists_lie σ
  choose ρ e using h
  obtain ⟨N, b, -⟩ := G.belongsTo E q lie
  have := G.large
  obtain ⟨z, formula, max⟩ := haveFormulas_of_cover (θ := q ∘ cls G E) N lie (by
    filter_upwards [eventually_period G E b, eventually_isConj G E q lie] with p h k
    filter_upwards [h, k] with v h k u m e
    rw [h u m e, Function.comp, cls_prime]; exact k.symm) ρ
  refine ⟨z, fun i => (formula i).imp fun a h => ?_, fun f B s c k le one =>
    max f B s c k (q.surjective.forall.2 (by simpa only [e, q.pos_hom, Function.comp] using le)) (by simpa only [e, Function.comp, map_one] using one)⟩
  have mean {Z : Flow} (σ : URep Z) : ∫ g, σ.char g ∂haar Z = ∫ z, (Icc 0 1).indicator 1 (Z.pos z) * σ.char z := by
    simp [integral_pos_mul _ (c := σ.char), integral_indicator]
  have m := Flow.Hom.measurePreserving ⟨q.hom, q.surjective, q.pos_hom, real⟩
  rw [mean, ← m.map_eq, integral_map (f := fun z => (Icc 0 1).indicator 1 (Z'.pos z) * (ρ i).char z) m.aemeasurable
    (((measurable_one.indicator measurableSet_Icc).comp Z'.measurable_pos).fun_mul (ρ i).continuous_char.measurable).aestronglyMeasurable] at h
  rw [mean]; simp only [e, Function.comp, map_one, map_pow, Flow.Hom.pos_map] at h ⊢; exact h

end GaussianFoundations.SlidingFunctions.Consequences
end
end

