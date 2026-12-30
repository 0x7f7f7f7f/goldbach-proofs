import Conjectures.Bsd.PortErStripZeroFree.L076
import Conjectures.Bsd.PortErStripZeroFree.L078
import Conjectures.Bsd.PortErStripZeroFree.L082

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- Galois/GroupLifting.lean
section
noncomputable section
namespace GaussianFoundations.Galois
open Lin.Sub Filter Topology Set
variable {K L Ω : Lin} [Tensor K] [Complete K] [Tensor L] [Tensor Ω] [Complete Ω] {F N N' : SubField Ω}
  {G Γ : Type} [Group G] [TopologicalSpace G] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [T2Space Γ]

theorem GalExt.exists_action {F : SubField L} (E : GalExt F ⊤ G) : ∃ ρ : Action G L, ρ.Faithful ∧ ρ.fixed = F ∧ ∀ g, ρ g = (E g).total :=
  ⟨⟨fun g => (E g).total, fun _ => E.one_apply trivial, fun g h _ => E.mul_apply g h trivial, fun _ => E.continuous trivial⟩,
    fun g h => E.faithful g fun ι _ X _ => h ι X, by apply SubField.ext; intro _ _ _; simp [E.fixed_iff], fun _ => rfl⟩

theorem IsGaloisExt.isGalois {F : SubField L} : IsGaloisExt F ⊤ → F.IsGalois :=
  fun ⟨G, _, _, _, _, _, ⟨E⟩⟩ => let ⟨ρ, f, e, _⟩ := E.exists_action; ⟨G, _, _, ‹_›, ‹_›, ‹_›, ρ, f, e⟩

variable [Complete L] [IsTopologicalGroup G] [CompactSpace G]

omit [IsTopologicalGroup G] [CompactSpace G] in
theorem Action.Faithful.galExt {ρ : Action G L} (f : ρ.Faithful) : ∃ E : GalExt ρ.fixed ⊤ G, ∀ {ι : Type} [Finite ι] (g) (X : L.Sub ι), E g X = ρ g X :=
  ρ.exists_galExt f (.id L) (by apply SubField.ext; intro _ _ _; simp) (by apply SubField.ext; intro _ _ _; simp)

theorem IsClosure.exists_extension {i : SitedFieldEmbedding K L} (h : IsClosure i.range ⊤) (rich : i.range.Rich) (σ : SitedFieldEmbedding K K) :
    ∃ τ : SitedFieldEmbedding L L, ∀ {ι : Type} [Finite ι] (X : K.Sub ι), τ (i X) = i (σ X) :=
  let ⟨r, inv⟩ := i.exists_inverse
  let ⟨τ, _, e⟩ := h.embeds h.1 rich ((i.comp σ).compPartialFieldEmb r) fun _ _ _ ⟨_, _, e⟩ => ⟨_, trivial, e⟩
  ⟨τ.total, by simp [e, inv]⟩

theorem Action.exists_lift (ρ : Action G L) {i : SitedFieldEmbedding K L} (fix : ρ.fixed = i.range) (α : Action Γ K)
    (h : ∀ γ, ∃ τ : SitedFieldEmbedding L L, ∀ {ι : Type} [Finite ι] (X : K.Sub ι), τ (i X) = i (α γ X)) :
    ∃ (Z : Type) (_ : Group Z) (_ : TopologicalSpace Z) (_ : IsTopologicalGroup Z) (_ : T2Space Z) (p : Z →* Γ) (β : Action Z L),
      Continuous p ∧ IsOpenMap p ∧ Function.Surjective p ∧ IsCompact (p.ker : Set Z) ∧ (∀ g, ∃ z, p z = 1 ∧ β z = ρ g) ∧
      ∀ {ι : Type} [Finite ι] (z) (X : K.Sub ι), β z (i X) = i (α (p z) X) := by
  obtain ⟨A, _, _, _, _, a, faith, all, lim⟩ := exists_aut L
  have conj (τ : SitedFieldEmbedding L L) (e : ∀ (ι : Type) [Finite ι] (X : K.Sub ι), τ (i X) = i X) : ∃ g, ∀ {ι : Type} [Finite ι] (X : L.Sub ι), τ X = ρ g X :=
    ρ.conjugate (SitedFieldEmbedding.id L).toPoint τ.toPoint fun ι _ _ x => let ⟨X, _, q⟩ := fix.le x; q ▸ e ι X
  choose τ e using h
  choose t ht using fun γ => all (τ γ) fun X => let ⟨g, q⟩ := conj ((τ γ).comp (τ γ⁻¹)) (by simp [e]); ⟨_, (q (ρ g⁻¹ X)).trans ρ.apply_inv_apply⟩
  choose k hk using fun g => all (ρ g) fun X => ⟨_, ρ.apply_inv_apply⟩
  let Z : Subgroup (Γ × A) := ⟨⟨⟨{z | ∀ (ι : Type) [Finite ι] (X : K.Sub ι), a z.2 (i X) = i (α z.1 X)},
    fun x y ι _ X => by simp [mul_apply, x ι, y ι]⟩, by simp⟩, fun {z} x ι _ X => (a z.2).eq_iff.1 (by rw [x]; simp)⟩
  have m g : (1, k g) ∈ Z := fun ι _ X => by simpa [hk] using ρ.fixed_apply.1 (fix.ge (i.range_self X)) g
  have m' γ : (γ, t γ) ∈ Z := fun ι _ X => by simp [ht, e]
  refine ⟨Z, _, _, inferInstance, inferInstance, (MonoidHom.fst ..).comp Z.subtype, a.comp ((MonoidHom.snd ..).comp Z.subtype) continuous_subtype_val.snd,
    continuous_subtype_val.fst, IsTopologicalGroup.isOpenMap_iff_nhds_one.2 fun U u => ?_, fun γ => ⟨⟨_, m' γ⟩, rfl⟩, ?_,
    fun g => ⟨⟨_, m g⟩, rfl, hk g⟩, fun z X => z.2 _ X⟩
  · obtain ⟨W, w, l⟩ := (mem_nhds_induced Subtype.val ..).1 (Filter.mem_map.1 u)
    obtain ⟨V, v, O, o, sub⟩ := mem_nhds_prod_iff.1 w
    replace o := lim (⨅ B : BundledSubspace L, .comap (a · B.val) (𝓝 B.val)) 1 (fun ι _ X => tendsto_iInf' ⟨X⟩ (by simpa using tendsto_comap)) o
    have : Nonempty (BundledSubspace L) := ⟨⟨(⊤ : L.Sub Unit)⟩⟩
    obtain ⟨B, o⟩ := (mem_iInf_of_directed (fun B C : BundledSubspace L => ⟨⟨B.val.prod C.val⟩,
      tendsto_iff_comap.1 (by simpa using tendsto_mapSub .fst (tendsto_comap (f := (a · (B.val.prod C.val))) (x := 𝓝 (B.val.prod C.val)))),
      tendsto_iff_comap.1 (by simpa using tendsto_mapSub .snd (tendsto_comap (f := (a · (B.val.prod C.val))) (x := 𝓝 (B.val.prod C.val))))⟩) _).1 o
    obtain ⟨ε, e0, ball⟩ := (Metric.nhds_basis_ball.comap _).mem_iff.1 o
    obtain ⟨δ, d0, κ, _, C, c, near⟩ := ρ.continuous_roots B.val e0
    obtain ⟨C, -, rfl⟩ := fix.le c
    filter_upwards [v, Metric.tendsto_nhds.1 ((α.continuous C).tendsto 1) δ d0] with γ v d
    obtain ⟨g, d⟩ := near (τ γ).toPoint (SitedFieldEmbedding.id L).toPoint (by simpa [e, dist_comm] using d.le)
    simpa using l (a := (⟨_, m g⟩ * ⟨_, m' γ⟩ : Z)) (sub ⟨by simpa, ball (by simpa [mul_apply, hk, ht, dist_comm] using d)⟩)
  · have c : Continuous k := continuous_iff_continuousAt.2 fun g => lim _ _ fun ι _ X => by
      simpa [Function.comp_def, hk] using (ρ.continuous X).tendsto g
    convert isCompact_range ((continuous_const.prodMk c).subtype_mk m)
    refine Subset.antisymm (fun z (q : z.1.1 = 1) => ?_) (range_subset_iff.2 fun _ => rfl)
    obtain ⟨g, r⟩ := conj (a z.1.2) fun ι _ X => by simp [z.2 ι, q]
    exact ⟨g, Subtype.ext (Prod.ext q.symm (faith.eq (by simp [hk, r])))⟩

theorem IsClosure.self (h : IsClosure F N) (rich : F.Rich) : IsClosure N N := by
  obtain ⟨Γ, _, _, _, _, _, ⟨E⟩⟩ := h.1
  have top : (⊤ : SubField N.lin).Rich := .of_image N.incl (by rw [← SitedFieldEmbedding.range, N.range_incl]; exact h.1.rich_of_intermediate rich E.le le_rfl)
  obtain ⟨L, _, _, k, big⟩ := isGalois_top.exists_closure top
  obtain ⟨G, _, _, _, _, _, ρ, -, fix⟩ := big.1.isGalois
  obtain ⟨Z, _, _, _, _, p, β, c, o, s, ker, has, e⟩ := ρ.exists_lift (i := k) fix E.action fun _ => big.exists_extension (top.image k) _
  have := GroupFacts.compact p c o s ker
  have q : β.fixed = E.action.fixed.image k := by
    refine le_antisymm ?_ ((SubField.gc _ _ _).2 ?_) <;> intro ι _ X; swap; · simp +contextual [e]
    intro x
    rw [β.fixed_apply] at x
    obtain ⟨X, -, rfl⟩ := fix.le (ρ.fixed_apply.2 fun g => let ⟨z, _, e⟩ := has g; e ▸ x z)
    simpa [e, s.forall] using x
  obtain ⟨r, inv⟩ := k.exists_inverse
  obtain ⟨τ, into, f⟩ := h.embeds (q ▸ β.isGalois.top) ((E.rich_action_fixed rich).image k) (N.incl.compPartialFieldEmb (r.restrict (k.image_le_range _)))
    (by rintro _ _ _ ⟨_, ⟨X, x, rfl⟩, rfl⟩; simpa [inv] using E.fixed_action.le x)
  have onto := h.1.le_range (k.compPartialFieldEmb N.toLin) τ le_top into fun _ _ X x =>
    (f ⟨N.toLin X, E.fixed_action.ge (by simpa [E.le x]), rfl⟩).trans (by simp [inv, E.le x])
  have : (⊤ : SubField N.lin).image k = ⊤ := top_unique fun _ _ _ x => let ⟨_, _, e⟩ := onto x; ⟨_, trivial, e⟩
  exact N.range_incl ▸ (IsClosure.of_image k (N := ⊤) (by rwa [this] at big ⊢) top).image N.incl

theorem IsClosure.of_le {K : SubField Ω} (h : IsClosure K N) (rich : K.Rich) (l : K ≤ F) (k : F ≤ N) : IsClosure F N :=
  ⟨h.1.of_le rich l k, fun W _ _ j _ g => le_sup_right.trans ((h.self rich).2 W j _ (g.enlarge ((h.1.rich_of_intermediate rich l k).image j) (by simpa)))⟩

theorem isClosure_iff {K : SubField Ω} (rich : K.Rich) (h : IsAlgebraicExt K F) : IsClosure F N ↔ IsClosure K N := by
  obtain ⟨l, W, _, _, j, M, g, k⟩ := h
  refine ⟨fun h => ?_, fun h => h.of_le rich l ((SubField.image_le_image j).1 (k.trans (h.2 W j M g)))⟩
  obtain ⟨W', _, _, j', C, c⟩ := exists_closure (rich.image j)
  have a := (h.image j).image j'
  have b := c.of_le (F := (F.image j).image j') ((rich.image j).image j') (by simpa) (((SubField.image_le_image j').2 k).trans (c.le (g.image j')))
  exact .of_image j (.of_image j' ((a.le b.1).antisymm (b.le a.1) ▸ c) (rich.image j)) rich

theorem Action.fixedBy_fixing [T2Space G] (ρ : Action G L) (f : ρ.Faithful) (rich : ρ.fixed.Rich) {F : SubField L} (l : ρ.fixed ≤ F) :
    ρ.fixedBy (ρ.fixing F) = F := by
  obtain ⟨E, e⟩ := f.galExt
  apply SubField.ext; intro _ _ _; simp only [fixedBy_apply]
  exact ⟨fun x => E.intermediate rich l le_top trivial fun g h => (e g _).trans (x g (ρ.mem_fixing.2 fun κ _ Y y => (e g Y).symm.trans (h κ Y y))),
    fun x _ m => ρ.mem_fixing.1 m x⟩

theorem Action.preserves [T2Space G] (ρ : Action G L) (f : ρ.Faithful) (rich : ρ.fixed.Rich) {F : SubField L} (l : ρ.fixed ≤ F) (σ : SitedFieldEmbedding L L)
    (c : ∀ {ι : Type} [Finite ι] (g) (X : L.Sub ι), σ (ρ g X) = ρ g (σ X)) : F ≤ F.preimage σ :=
  fun _ _ X x => (ρ.fixedBy_fixing f rich l).le (ρ.fixedBy_apply.2 fun g m => (c g X).symm.trans (congrArg _ (ρ.mem_fixing.1 m x)))

theorem Action.exists_flow [T2Space G] (ρ : Action G L) (f : ρ.Faithful) (rich : ρ.fixed.Rich) {i : SitedFieldEmbedding K L} (fix : ρ.fixed = i.range)
    (α : Action (Multiplicative ℝ) K) : ∃ β : Action (Multiplicative ℝ) L, (∀ {ι : Type} [Finite ι] (t) (X : K.Sub ι), β t (i X) = i (α t X)) ∧
      ∀ {ι : Type} [Finite ι] (t g) (X : L.Sub ι), β t (ρ g X) = ρ g (β t X) := by
  obtain ⟨M, _, _, k, big⟩ := ρ.isGalois.exists_closure rich
  obtain ⟨H, _, _, _, _, _, ⟨E'⟩⟩ := big.1
  obtain ⟨ρ', f', fix', q⟩ := E'.exists_action
  obtain ⟨E, r⟩ := f.galExt
  obtain ⟨π, -, onto, res⟩ := E.exists_onto E' (k.toPartialFieldEmb ⊤) (by simp) le_top
  replace res {ι : Type} [Finite ι] (h) (X : L.Sub ι) : k (ρ (π h) X) = ρ' h (k X) := by simpa [q, r] using (res h (X := X) trivial).symm
  have range : ρ.fixed.image k = (k.comp i).range := fix ▸ SubField.image_image i k
  obtain ⟨Z, _, _, _, _, p, β, c, o, s, ker, has, e⟩ := ρ'.exists_lift (fix'.trans range) α fun _ => (range ▸ big).exists_extension (range ▸ rich.image k) _
  obtain ⟨s, c, sec, central⟩ := GroupFacts.split p c o s ker
  have comm {ι : Type} [Finite ι] (t h) (X : M.Sub ι) : β (s t) (ρ' h X) = ρ' h (β (s t) X) := by
    obtain ⟨z, m, e⟩ := has h; rw [← e, ← mul_apply, ← central t z m, mul_apply]
  obtain ⟨γ, g⟩ := (β.comp s c).exists_induced k fun t _ _ X =>
    ρ'.preserves f' (fix' ▸ rich.image k) (fix'.le.trans (k.image_le_range _)) _ (comm t) (k.range_self X)
  exact ⟨γ, fun t X => k.eq_iff.1 (by rw [g]; simpa [sec] using e (s t) X), fun t => onto.forall.2 fun h X => k.eq_iff.1 (by simp only [g, res, comp_apply, comm])⟩

end GaussianFoundations.Galois
end
end

-- Galois/Correspondence.lean
section
namespace GaussianFoundations.Galois
open Lin.Sub Filter Topology Set
variable {K L : Lin} [Tensor K] [Complete K] [Tensor L]

def SitedFieldEmbedding.IsLargest (i : SitedFieldEmbedding K L) : Prop :=
  i.range.IsGalois ∧ ∀ (M : Lin) [Tensor M] [Complete M] (j : SitedFieldEmbedding K M), j.range.IsGalois → ∃ τ : SitedFieldEmbedding M L, τ.comp j = i

variable [Complete L]

theorem IsClosure.isLargest {i : SitedFieldEmbedding K L} (h : IsClosure i.range ⊤) (rich : (⊤ : SubField K).Rich) : i.IsLargest :=
  ⟨h.1.isGalois, fun _ _ _ j g =>
    let ⟨r, inv⟩ := j.exists_inverse
    let ⟨τ, _, e⟩ := h.embeds g.top (rich.image j) (i.compPartialFieldEmb r) fun _ _ _ ⟨_, _, e⟩ => ⟨_, trivial, e⟩
    ⟨τ.total, SitedFieldEmbedding.ext (by simp [e, inv])⟩⟩

theorem theorem_B (rich : (⊤ : SubField K).Rich) : ∃ (L : Lin) (_ : Tensor L) (_ : Complete L) (i : SitedFieldEmbedding K L), i.IsLargest ∧
    ∀ (M : Lin) [Tensor M] [Complete M] (k : SitedFieldEmbedding L M), k.range.IsGalois → k.Surjective :=
  let ⟨L, _, _, i, h⟩ := isGalois_top.exists_closure rich
  ⟨L, _, ‹_›, i, h.isLargest rich, fun M _ _ k g _ _ X => k.range_apply.1 ((h.self (rich.image i)).2 M k ⊤ g.top (X := X) trivial)⟩

theorem theorem_B_unique {M : Lin} [Tensor M] [Complete M] {i : SitedFieldEmbedding K L} {j : SitedFieldEmbedding K M} (h : i.IsLargest) (k : j.IsLargest) :
    ∃ τ : SitedFieldEmbedding M L, τ.Surjective ∧ τ.comp j = i := by
  obtain ⟨τ, e⟩ := h.2 M j k.1; obtain ⟨σ, rfl⟩ := k.2 L i h.1
  obtain ⟨G, _, _, _, _, _, ρ, -, fix⟩ := h.1
  obtain ⟨g, q⟩ := ρ.conjugate (τ.comp σ).toPoint (SitedFieldEmbedding.id L).toPoint fun _ _ _ x => by
    obtain ⟨X, -, rfl⟩ := fix.le x; exact congrArg (· X) e.symm
  exact ⟨τ, fun X => ⟨_, (q X).symm⟩, e⟩

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] (ρ : Action G L) (f : ρ.Faithful)
include f

theorem theorem_D_unique (β β' : Action (Multiplicative ℝ) L) (agree : ∀ t (ι : Type) [Finite ι] (X : L.Sub ι), ρ.fixed X → β' t X = β t X)
    (c : ∀ {ι : Type} [Finite ι] (t g) (X : L.Sub ι), β t (ρ g X) = ρ g (β t X))
    (c' : ∀ {ι : Type} [Finite ι] (t g) (X : L.Sub ι), β' t (ρ g X) = ρ g (β' t X)) :
    ∃ z : Multiplicative ℝ →* G, Continuous z ∧ z.range ≤ .center G ∧ ∀ {ι : Type} [Finite ι] (t) (X : L.Sub ι), β' t X = β t (ρ (z t) X) := by
  choose z e using fun t => ρ.conjugate (β t).toPoint (β' t).toPoint (agree t)
  simp only [SitedFieldEmbedding.toPoint_apply] at e
  obtain ⟨E, q⟩ := f.galExt
  refine ⟨.mk' z fun s t => f.eq fun ι _ X => (β (s * t)).eq_iff.1 ?_, E.continuous_of fun ι _ X _ => ?_, ?_, fun t => e t⟩
  · rw [← e, β'.mul_apply]; simp only [e, Action.mul_apply, c]
  · exact ((continuous_prod_of_continuous_lipschitzWith (fun p : L.Sub ι × _ => β p.2 p.1) 1 β.continuous fun g => (β g).isometry.lipschitzWith).comp
      ((β'.continuous X).prodMk continuous_inv)).congr (by simp [q, e])
  · rintro _ ⟨t, rfl⟩
    exact Subgroup.mem_center_iff.2 fun g => f.eq fun ι _ X => by simpa [e, ← c, Action.mul_apply] using c' t g X

variable [T2Space G]

theorem theorem_A_quotient {H : Subgroup G} (c : IsClosed (H : Set G)) [H.Normal] : Nonempty (GalExt ρ.fixed (ρ.fixedBy H) (G ⧸ H)) := by
  obtain ⟨E, e⟩ := f.galExt
  obtain ⟨F, E', m, -⟩ := E.quotient (QuotientGroup.mk' H) QuotientGroup.continuous_mk (QuotientGroup.mk'_surjective H)
  obtain rfl : F = ρ.fixedBy H := by apply SubField.ext; intro _ _ _; simp [m, e]
  exact ⟨E'⟩

theorem theorem_A_normal {H : Subgroup G} (c : IsClosed (H : Set G)) : IsGaloisExt ρ.fixed (ρ.fixedBy H) ↔ H.Normal := by
  refine ⟨fun ⟨_, _, _, _, _, _, ⟨E⟩⟩ => ⟨fun n m g => (ρ.fixing_fixedBy f c).le fun ι _ X x => ?_⟩, fun _ => (theorem_A_quotient ρ f c).some.isGaloisExt⟩
  obtain ⟨a, e⟩ := E.conjugate ((SitedFieldEmbedding.id L).toPartialFieldEmb _) ((ρ g).toPartialFieldEmb _) fun _ _ _ x => ρ.fixed_apply.1 x g
  replace e : ρ g X = E a X := e x
  rw [ρ.mul_apply, ρ.mul_apply, ρ.fixedBy_apply.1 (e ▸ E.mem a x) n m, ρ.inv_apply_apply]

theorem generated_by_lie {F : SubField L} (h : ∀ N (H : Type) [Group H] [MetricSpace H] [IsTopologicalGroup H] [CompactSpace H],
    NoSmallSubgroups H → GalExt ρ.fixed N H → N ≤ F) : F = ⊤ := top_unique fun ι _ X _ => F.closed.of_dist fun ε e0 => by
  obtain ⟨H, _, _, _, -, -, π, lie, c, s, small⟩ := exists_lie G (Metric.tendsto_nhds.1 ((ρ.continuous X).tendsto 1) (ε / 3) (by positivity))
  have := s.compactSpace c
  have : CompactSpace π.ker := isCompact_iff_compactSpace.1 (isClosed_singleton.preimage c).isCompact
  obtain ⟨Y, y, d⟩ := (ρ.restrict π.ker).near_fixed (X := X) (ε := ε / 3) fun g => le_of_lt (by simpa [dist_comm] using small g g.2)
  obtain ⟨E, e⟩ := f.galExt
  obtain ⟨N, E', m, -⟩ := E.quotient π c s
  exact ⟨Y, h N H lie E' (by simpa [m, e] using y), by linarith⟩

variable (rich : ρ.fixed.Rich)
include rich

theorem theorem_A : BijOn (fun H : Subgroup G => ρ.fixedBy H) {H | IsClosed (H : Set G)} {F | ρ.fixed ≤ F} :=
  InvOn.bijOn (f' := ρ.fixing) ⟨fun _ => ρ.fixing_fixedBy f, fun _ => ρ.fixedBy_fixing f rich⟩
    (fun _ _ _ _ _ x => ρ.fixedBy_apply.2 fun g _ => ρ.fixed_apply.1 x g) fun F _ => ρ.isClosed_fixing F

theorem theorem_D {i : SitedFieldEmbedding K L} (fix : ρ.fixed = i.range) (α : Action (Multiplicative ℝ) K) :
    ∃ β : Action (Multiplicative ℝ) L, (∀ {ι : Type} [Finite ι] (t) (X : K.Sub ι), β t (i X) = i (α t X)) ∧
      (∀ {ι : Type} [Finite ι] (t g) (X : L.Sub ι), β t (ρ g X) = ρ g (β t X)) ∧ ∀ t F, ρ.fixed ≤ F → F ≤ F.preimage (β t) :=
  (ρ.exists_flow f rich fix α).imp fun _ ⟨e, c⟩ => ⟨e, c, fun t _ l => ρ.preserves f rich l _ (c t)⟩

theorem krasner (lie : NoSmallSubgroups G) : ∃ δ > 0, ∃ (κ : Type) (_ : Finite κ) (C : L.Sub κ), ρ.fixed C ∧
    ∀ {Ω : Lin} [Tensor Ω] [Complete Ω] (σ τ : SitedFieldEmbedding L Ω) (F : SubField Ω), dist (τ C) (σ C) ≤ δ → ρ.fixed ≤ F.preimage σ → τ.range ≤ F → σ.range ≤ F := by
  obtain ⟨ι, _, B, -, prim⟩ := f.exists_primitive lie
  obtain ⟨V, v, lie⟩ := lie
  rw [((ρ.continuous B).isClosedEmbedding fun g h (e : ρ g B = ρ h B) => mul_inv_eq_one.1 (prim _ (by simp [ρ.mul_apply, e]))).nhds_eq_comap] at v
  obtain ⟨ε, e0, ball⟩ := (Metric.nhds_basis_ball.comap _).mem_iff.1 v
  obtain ⟨δ, d0, κ, _, C, c, near⟩ := ρ.continuous_roots B (half_pos e0)
  refine ⟨δ, d0, κ, ‹_›, C, c, fun σ τ F d l k => ?_⟩
  obtain ⟨g, d⟩ := near σ.toPoint τ.toPoint d
  obtain ⟨H, _, _, _, _, _, ⟨E'⟩⟩ := (ρ.isGalois.hasRoots rich σ l).isGaloisExt ((rich.1.image σ).mono ((SubField.gc _ _ _).2 l))
  obtain ⟨E, q⟩ := f.galExt
  have m {ι : Type} [Finite ι] (X : L.Sub ι) : (F ⊔ σ.range) (σ X) := SubField.sup_right (σ.range_self X)
  obtain ⟨π, -, e⟩ := E.exists_restriction E' ((σ.comp (ρ g)).toPartialFieldEmb ⊤) (fun _ _ X x => by simpa [ρ.fixed_apply.1 x] using l x)
    fun _ _ _ ⟨_, _, e⟩ => e ▸ m _
  simp only [q, SitedFieldEmbedding.toPartialFieldEmb_apply, SitedFieldEmbedding.comp_apply, SitedFieldEmbedding.toPoint_apply] at e d
  obtain rfl := MonoidHom.range_eq_bot_iff.1 <| lie π.range <| range_subset_iff.2 fun h => ball <| by
    have t := k (τ.range_self B)
    have := (E' h).dist_eq (E'.le t) (m (ρ g B))
    rw [E'.fixes h t, e h trivial] at this
    simpa using (dist_triangle_left _ _ (τ B)).trans_lt (add_lt_add (this.trans_lt d) d)
  exact σ.range_le.2 fun _ _ X => E'.fixed_iff.2 ⟨m X, fun h => by simpa using e h (X := ρ g⁻¹ X) trivial⟩

end GaussianFoundations.Galois
end

-- Galois/Lemmas.lean
section
namespace GaussianFoundations.Galois
open Lin.Sub Filter Topology Set
variable {Ω Ω' : Lin} [Tensor Ω] [Complete Ω] [Tensor Ω'] [Complete Ω'] {K N : SubField Ω}

theorem GalExt.facts {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] (E : GalExt K N G)
    (rich : K.Rich) : E.Facts where
  intermediate := E.intermediate rich
  subgroup := E.subgroup
  quotient := E.quotient
  extend := E.isGaloisExt.extend rich
  conjugate := E.conjugate_point
  approximate := E.approximate
  swaps := E.isGaloisExt.swaps
  tame x o e0 := by
    obtain ⟨X, rfl⟩ := N.exists_incl x
    obtain ⟨A, t, o, d⟩ := E.action.exists_tame (N.incl.on_iff.1 o) e0
    refine ⟨N.incl A, N.incl_mem A, N.incl.on o, by simpa, fun η h0 => ?_⟩
    obtain ⟨O, m, r⟩ := t.exists_nhds h0
    exact ⟨N.incl (E.action.span O A), N.incl_mem _, N.incl.on (E.action.on_span o), by simpa,
      mem_of_superset m fun g m => by simpa [← incl_action] using E.action.le_span m⟩
  near_fixed x h := by
    obtain ⟨X, rfl⟩ := N.exists_incl x
    simp only [← incl_action, Emb.dist_eq] at h
    obtain ⟨Y, y, d⟩ := E.action.near_fixed h
    exact ⟨N.incl Y, E.fixed_action.le y, by simpa⟩
  primitive lie := let ⟨ι, _, X, _, h⟩ := E.faithful_action.exists_primitive lie; ⟨ι, _, N.incl X, N.incl_mem X, by simpa [← incl_action]⟩
  flow α h := by
    have m t ⦃ι : Type⦄ [Finite ι] ⦃X : Ω.Sub ι⦄ (x : K X) := (h ι X x).1 t
    replace h {ι : Type} [Finite ι] (X : K.lin.Sub ι) := (h ι _ (K.incl_mem X)).2
    obtain ⟨i, e⟩ := N.incl.exists_lift K.incl fun _ _ X => N.range_incl.ge (E.le (K.incl_mem X))
    have q {ι : Type} [Finite ι] {X : Ω.Sub ι} (x : K X) : N.toLin X = i (K.toLin X) := N.incl.eq_iff.1 (by rw [e, K.incl_toLin x, N.incl_toLin (E.le x)])
    obtain ⟨β, ext, c⟩ := E.action.exists_flow E.faithful_action (E.rich_action_fixed rich) (i := i)
      (E.fixed_action.trans (SubField.ext fun _ _ X => ⟨fun x => ⟨_, trivial, (q x).symm.trans (N.toLin_incl X)⟩, fun ⟨_, _, x⟩ => by simp [← x, e]⟩))
      ⟨fun t => (K.toLin.comp (α t.toAdd) (m _)).toSitedFieldEmbedding, fun X => by simp [(h X).1], fun s t X => by simp [(h X).2.1, m],
        fun X => K.toLin.continuous (fun _ => m _ (K.incl_mem X)) ((h X).2.2.comp continuous_toAdd)⟩
    exact ⟨fun t => (N.incl.comp (β (.ofAdd t))).compPartialFieldEmb N.toLin, fun t X x => by simp [q x, ext, e, x, m], fun x => ⟨by simp, by simp [x],
      by simp [β.mul_apply], N.incl.continuous.comp ((β.continuous _).comp continuous_ofAdd), fun t g => by
        obtain ⟨X, rfl⟩ := N.exists_incl x; simp [← incl_action, c]⟩⟩

theorem splitting (j : SitedFieldEmbedding Ω Ω') (K' : SubField Ω') {T : Type} [Fintype T] {I : Type*} {ι : I → Type} [∀ i, Finite (ι i)] (A : ∀ i, T → Ω.Sub (ι i))
    (pack : K'.HasPackings) (e : K'.preimage j = K) (r : ∀ i t t', rk (A i t) = rk (A i t'))
    (h : ∀ i, ∃ (Q : T → Ω'.Sub Unit) (S : Set Site), Finset.univ.sup Q = ⊤ ∧ ∑ t, rk (Q t) = 1 ∧
      (∀ t, Q t ≠ ⊥ ∧ On S (Q t) ∧ On Sᶜ (A i t)) ∧ K' (Finset.univ.sup fun t => j (A i t) ⊓ (Q t).pow (ι i))) :
    IsGaloisExt K (K ⊔ ⨆ i, ⨆ t, .single (A i t)) := e ▸ isGaloisExt_of_roots j pack A fun i => by
  obtain ⟨Q, S, top, sum, h, k⟩ := h i
  let _ : TopologicalSpace T := ⊥; have : DiscreteTopology T := ⟨rfl⟩; let _ : MeasurableSpace T := ⊤
  obtain ⟨u, full, e⟩ := exists_finite_label Q top sum fun t => (h t).1
  have o : u.In (On S) := Label.in_of_finite fun t => e t ▸ (h t).2.1
  have a t := j.on (h t).2.2
  exact ⟨⟨u, full⟩, _, continuous_of_discreteTopology, by simpa using r i,
    .of_hasIntegral o a (Label.hasIntegral_finite fun t V => .symm ⟨S, o V, a t⟩) (by simpa only [e]), rfl⟩

end GaussianFoundations.Galois
end

-- Galois/CompactGaloisGroups/TensorPowers.lean
section
noncomputable section
namespace GaussianFoundations.Galois.Example
open Lin.Sub Equiv
variable {B ι κ : Type} {S T : Finset Site}

abbrev lin (B : Type) : Lin where
  M := (Site → B) → ℚ
  IsSub {ι} A := ∃ (S : Finset Site) (X : Submodule ℚ (Vec B ι)), Local S X ∧ X.toAddSubgroup = A
  top := ⟨∅, ⊤, by simp [Local], rfl⟩
  inf := by rintro _ _ _ _ ⟨S, X, h, rfl⟩ ⟨T, Y, k, rfl⟩; exact ⟨S ∪ T, _, (h.mono (by simp)).inf (k.mono (by simp)), rfl⟩
  map f := by rintro _ ⟨S, X, h, rfl⟩; exact ⟨S, _, h.map f, rfl⟩
  comap f := by rintro _ ⟨S, X, h, rfl⟩; exact ⟨S, _, h.comap f, rfl⟩

def mod (X : (lin B).Sub ι) : Submodule ℚ (Vec B ι) :=
  ⟨X.group.toAddSubmonoid, by obtain ⟨_, _, Y, _, rfl⟩ := X; exact fun r _ => Y.smul_mem r⟩

def Local.sub {X : Submodule ℚ (Vec B ι)} (h : Local S X) : (lin B).Sub ι := ⟨X.toAddSubgroup, S, X, h, rfl⟩

theorem exists_local (X : (lin B).Sub ι) : ∃ S, Local S (mod X) := by obtain ⟨_, S, Y, h, rfl⟩ := X; exact ⟨S, h⟩

theorem congr_piecewise (g : Perm Site) (π : Perm B) (S : Finset Site) (η ω) :
    g.arrowCongr π (S.piecewise η ω) = (S.map g.toEmbedding).piecewise (g.arrowCongr π η) (g.arrowCongr π ω) := by
  ext; simp [Finset.piecewise, apply_ite π]

def move (g : Perm Site) (π : Perm B) (X : (lin B).Sub ι) : (lin B).Sub ι :=
  ⟨((mod X).comap (subst (g.arrowCongr π))).toAddSubgroup, let ⟨S, h⟩ := exists_local X; ⟨_, _, h.subst _ (congr_piecewise g π S), rfl⟩⟩

theorem mem_move {g π} {X : (lin B).Sub ι} {x} : x ∈ move g π X ↔ subst (g.arrowCongr π) x ∈ X := .rfl

theorem move_congr {X : (lin B).Sub ι} (l : Local S (mod X)) {g h : Perm Site} (e : ∀ s ∈ S, g s = h s) : move g 1 X = move h 1 X := by
  refine Lin.Sub.ext fun x => (l _).trans (.trans (Equiv.forall_congr ((h⁻¹ * g).arrowCongr (.refl B)) fun ω => ?_) (l _).symm)
  congr! 1; ext i η; simp only [slice_apply, subst_apply]; congr 1; ext s
  have := e (g.symm s); have := e (h.symm s)
  simp [Finset.piecewise, Perm.mul_def, Perm.inv_def]; grind

variable [Finite B] [Nonempty B] [Finite ι] [Finite κ]

private theorem dim_choose {X : (lin B).Sub ι} (h : Local S (mod X)) : dim (exists_local X).choose (mod X) = dim S (mod X) :=
  ((exists_local X).choose_spec.dim_mono Finset.subset_union_left).symm.trans (h.dim_mono Finset.subset_union_right)

instance : Ranked (lin B) where
  rank X := dim (exists_local X).choose (mod X)
  rank_top := dim_top
  rank_exact f X := by
    have h := (exists_local X).choose_spec
    have b S {κ} : Local S (⊥ : Submodule ℚ (Vec B κ)) := fun x =>
      ⟨by simp +contextual, fun e => funext₂ fun i η => by simpa [Finset.piecewise_same] using congrFun₂ (e η) i η⟩
    rw [dim_choose (X := X.map f) (h.map f), dim_choose (X := X ⊓ ker f) (h.inf ((b _).comap f))]; exact h.dim_exact f
  rank_strictMono := by
    intro ι _ X Y l
    obtain ⟨S, h⟩ := exists_local X; obtain ⟨T, k⟩ := exists_local Y
    replace h := h.mono (T := S ∪ T) (by simp); replace k := k.mono (T := S ∪ T) (by simp)
    simpa only [dim_choose h, dim_choose k] using h.dim_lt k l

theorem Local.rk_eq {X : (lin B).Sub ι} (h : Local S (mod X)) : rk X = dim S (mod X) := dim_choose h

def moveEmb (g : Perm Site) (π : Perm B) : Emb (lin B) (lin B) where
  toHom := .mk' (move g π) (fun _ _ => rfl)
    (fun f X => Lin.Sub.ext fun y => ⟨fun ⟨x, m, e⟩ => ⟨subst (g.arrowCongr π).symm x,
        mem_move.2 (by simpa only [subst_subst, symm_apply_apply] using! m),
        (app_subst ..).trans ((congrArg _ e).trans (by ext; simp only [subst_apply, apply_symm_apply]))⟩,
      fun ⟨x, m, e⟩ => ⟨_, m, e ▸ app_subst ..⟩⟩)
    fun f X => Lin.Sub.ext fun x => iff_of_eq (congrArg (· ∈ X) (app_subst ..))
  rk_eq X := by
    obtain ⟨S, h⟩ := exists_local X
    exact (Local.rk_eq (X := move g π X) (h.subst _ (congr_piecewise g π S))).trans
      ((dim_subst _ (congr_piecewise g π S) (by simp)).trans h.rk_eq.symm)

instance : Sited (lin B) where
  perm g := moveEmb g 1
  perm_one _ := rfl
  perm_mul _ _ _ := rfl
  exists_fixed X := let ⟨S, h⟩ := exists_local X; ⟨S, S.countable_toSet, fun _ => move_congr (h := 1) h⟩

theorem Local.on {X : (lin B).Sub ι} (h : Local S (mod X)) : On S X := ⟨S, le_rfl, S.countable_toSet, fun _ => move_congr (h := 1) h⟩

instance : Tensor (lin B) :=
  .ofRepresentatives (fun A X => ∃ S : Finset Site, S = A ∧ Local S (mod X))
    (fun X => let ⟨S, h⟩ := exists_local X; ⟨S, S.countable_toSet, S, rfl, h⟩)
    (fun g ⟨S, e, h⟩ => ⟨_, by simp [e], h.subst _ (congr_piecewise g 1 S)⟩)
    (by
      rintro ι κ _ _ _ _ X Y - - d ⟨S, rfl, h⟩ ⟨T, rfl, k⟩
      have a := h.mono (T := S ∪ T) (by simp); have b := k.mono (T := S ∪ T) (by simp)
      have m z : z ∈ mod (X.tens Y) ↔ _ := mem_tens (X := X) (Y := Y) (x := z)
      have : Local (S ∪ T) (mod (X.tens Y)) := fun z => by
        simp only [m]
        exact ⟨fun h ω => ⟨fun k => (a _).1 (h.1 k) ω, fun i => (b _).1 (h.2 i) ω⟩,
          fun h => ⟨fun k => (a _).2 fun ω => (h ω).1 k, fun i => (b _).2 fun ω => (h ω).2 i⟩⟩
      rw [this.rk_eq, h.rk_eq, k.rk_eq, h.dim_tens k (by simpa using d) m])

def relabel (π : Perm B) : SitedFieldEmbedding (lin B) (lin B) := ⟨moveEmb 1 π.symm, fun _ _ => rfl⟩

def Within (S : Finset Site) (t : ι → (Site → B) → Site → B) : Prop := ∀ i η ω, t i (S.piecewise η ω) = S.piecewise (t i η) ω

variable {t : ι → (Site → B) → Site → B} (w : Within S t)

def graphMod (t : ι → (Site → B) → Site → B) : Submodule ℚ (Vec B (ι ⊕ Unit)) :=
  { carrier := {v | ∀ i η, v (.inl i) η = v (.inr ()) (t i η)}
    zero_mem' := by simp, add_mem' := by simp +contextual
    smul_mem' := by simp +contextual }

omit [Finite B] [Nonempty B] [Finite ι] in
include w in
theorem Within.local : Local S (graphMod t) := fun _ =>
  ⟨fun h ω i η => (h i _).trans (congrArg _ (w i η ω)), fun h i η => by simpa [← w i, Finset.piecewise_same] using h η i η⟩

def Within.graph : (lin B).Sub (ι ⊕ Unit) := w.local.sub

omit [Finite B] [Nonempty B] [Finite ι] in
theorem Within.mem {v} : v ∈ w.graph ↔ ∀ i η, v (.inl i) η = v (.inr ()) (t i η) := .rfl

theorem Within.on : On S w.graph := Local.on w.local

theorem Within.fixed (π : Perm B) (c : ∀ i η, t i (π.symm ∘ η) = π.symm ∘ t i η) : relabel π w.graph = w.graph :=
  Lin.Sub.ext fun v => forall_congr' fun i => Equiv.forall_congr ((1 : Perm Site).arrowCongr π.symm) fun η =>
    (congrArg (v (.inr ())) (c i η).symm).congr_right

omit [Finite B] [Nonempty B] in
theorem Within.isPacking (c : (Site → B) → ι) (e : ∀ i η, c (t i η) = i) (s : ∀ η, ∃ i ω, t i ω = η)
    (r : ∀ i, ∃ r : (Site → B) → Site → B, ∀ j η, r (t j η) = t i η) : IsPacking w.graph := by
  have m y : (Sum.elim (fun i η => y (t i η)) fun _ => y : Vec B (ι ⊕ Unit)) ∈ w.graph := fun _ _ => rfl
  have d (x : Vec B ι) : x ∈ w.graph.map .fst ↔ ∃ y : (Site → B) → ℚ, ∀ i η, x i η = y (t i η) :=
    ⟨by rintro ⟨v, h, rfl⟩; exact ⟨v (.inr ()), by simpa using w.mem.1 h⟩, fun ⟨y, h⟩ => ⟨_, m y, by ext; simp [h]⟩⟩
  refine ⟨⟨packBase w.graph, Lin.Sub.ext fun x => ?_⟩, top_unique fun y _ => ⟨_, m (y ()), by simp⟩, bot_unique fun v ⟨h, z⟩ => ?_,
    bot_unique fun v ⟨h, z⟩ => ?_⟩
  · simp only [mem_pow, packBase, Lin.Sub.mem_comap, d, Mat.pull_app]
    refine ⟨fun ⟨y, h⟩ i => let ⟨r, q⟩ := r i; ⟨y ∘ r, by simp [h, q]⟩, fun h => ?_⟩
    choose y h using h
    exact ⟨fun η => y (c η) η, by simp [e, ← h]⟩
  · replace z := (Mat.pull_app ..).symm.trans z
    refine funext₂ (Sum.rec (congrFun₂ z) fun _ η => ?_)
    obtain ⟨i, ω, rfl⟩ := s η; exact (h i ω).symm.trans (congrFun₂ z i ω)
  · replace z := (Mat.pull_app ..).symm.trans z
    exact funext₂ (Sum.rec (fun i η => (h i η).trans (congrFun₂ z () _)) (congrFun₂ z))

theorem exists_swap (g : Perm Site) (X : (lin B).Sub ι) {A : Set Site} (o : On A X) :
    ∃ Θ, IsPacking Θ ∧ On {s ∈ A ∪ g '' A | g s ≠ s} Θ ∧ turn Θ X = perm g X ∧ ∀ π, relabel π Θ = Θ := by
  classical
  obtain ⟨S, h⟩ := exists_local X
  let U := {s ∈ S | s ∈ A ∧ g s ≠ s}
  let T := U ∪ U.image g
  obtain ⟨k, e⟩ := Perm.exists_extending_pair (β := T) (fun s : U => ⟨s, by simp [T]⟩) (fun s => ⟨g s, by simp [T]⟩)
    (fun _ _ => by simp) fun _ _ => by simp
  obtain ⟨k, e, f⟩ : ∃ k : Perm Site, (∀ s ∈ U, k s = g s) ∧ ∀ s ∉ T, k s = s :=
    ⟨.ofSubtype k, fun s m => (Perm.ofSubtype_apply_of_mem k _).trans (congrArg Subtype.val (e ⟨s, m⟩)), fun _ => Perm.ofSubtype_apply_of_not_mem k⟩
  have l : ↑T ⊆ {s ∈ A ∪ g '' A | g s ≠ s} := fun s m => by
    simp only [T, U, Finset.mem_coe, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at m
    obtain ⟨-, a, n⟩ | ⟨s, ⟨-, a, n⟩, rfl⟩ := m
    exacts [⟨.inl a, n⟩, ⟨.inr ⟨s, a, rfl⟩, g.injective.ne n⟩]
  have w : Within (B := B) T fun (_ : Unit) η s => η (k.symm s) := fun _ η ω => funext fun s => by
    by_cases m : s ∈ T
    · have : k.symm s ∈ T := by_contra fun n => n (by rwa [← f _ n, apply_symm_apply])
      simp only [Finset.piecewise, m, this, ite_true]
    · simp only [Finset.piecewise, k.symm_apply_eq.2 (f s m).symm, m, ite_false]
  refine ⟨w.graph, w.isPacking (fun _ => ()) (fun _ _ => rfl) (fun η => ⟨(), η ∘ k, by simp⟩) fun _ => ⟨id, fun _ _ => rfl⟩,
    On.mono w.on l, .trans ?_ (On.congr (g := k) (On.inter h.on o) fun s m => ?_), fun π => w.fixed π fun _ _ => rfl⟩
  · exact Lin.Sub.ext fun y => mem_turn.trans ⟨fun ⟨x, m, e⟩ => mem_move.2 (by convert m; exact funext₂ fun i η => (e i () η).symm),
      fun m => ⟨_, mem_move.1 m, fun _ _ _ => rfl⟩⟩
  · by_cases q : g s = s
    · rw [q, f s fun m => (l m).2 q]
    · exact e s (Finset.mem_filter.2 ⟨m.1, m.2, q⟩)

theorem exists_packing {D E : Type} [Finite D] [Nonempty D] (e : D ≃ ι × E) (s : Site) :
    ∃ Φ : (lin (B × D)).Sub (ι ⊕ Unit), On {s} Φ ∧ IsPacking Φ ∧ ∀ π : Perm B, relabel (π.prodCongr (.refl D)) Φ = Φ := by
  have w : Within (B := B × D) {s} fun i η => Function.update η s ((η s).1, e.symm (i, (e (η s).2).2)) := fun i η ω => by
    simp [Finset.piecewise_singleton]
  refine ⟨w.graph, by simpa using w.on, w.isPacking (fun η => (e (η s).2).1) (by simp) (fun η => ⟨(e (η s).2).1, η, by simp⟩)
    fun i => ⟨fun η => Function.update η s ((η s).1, e.symm (i, (e (η s).2).2)), by simp⟩, fun π => w.fixed _ ?_⟩
  simp [Function.comp_update]

def eventMod (s : Site) (V : Set B) : Submodule ℚ (Vec B Unit) :=
  { carrier := {x | ∀ η, η s ∉ V → x () η = 0}
    zero_mem' := by simp, add_mem' := by simp +contextual
    smul_mem' := by simp +contextual }

omit [Finite B] [Nonempty B] in
theorem local_event (s : Site) (V : Set B) : Local {s} (eventMod s V) := fun _ =>
  ⟨fun h ω η n => h _ (by simpa), fun h η n => by simpa [Finset.piecewise_same] using h η η n⟩

def event (s : Site) (V : Set B) : (lin B).Sub Unit := (local_event s V).sub

variable (s : Site) (V V' : Set B)

theorem on_event : On {s} (event s V) := by simpa using Local.on (X := event s V) (local_event s V)

theorem relabel_event (π : Perm B) : relabel π (event s V) = event s (π ⁻¹' V) :=
  Lin.Sub.ext fun x => Equiv.forall_congr ((1 : Perm Site).arrowCongr π.symm) fun η => by simp [Perm.one_def]

theorem rk_event : rk (event s V) = share V := by
  let f (b : B) : Unit × (({s} : Finset Site) → B) := ((), fun _ => b)
  have i : f.Injective := fun _ _ e => congrFun (congrArg Prod.snd e) default
  have e (η : Site → B) : ((), fun a : ({s} : Finset Site) => η a) = f (η s) := by simp [f, funext_iff]
  have : (mod (event s V)).comap (spread {s}) = Pi.spanSubset ℚ (f '' V) := Submodule.ext fun v => by
    rw [Pi.mem_spanSubset_iff]
    refine ⟨fun h ⟨_, a⟩ n => ?_, fun h η n => h _ (by rwa [e, i.mem_set_image])⟩
    obtain ⟨η, rfl⟩ := Subtype.val_injective.surjective_comp_right a
    exact h η fun m => n ⟨_, m, (e η).symm⟩
  rw [Local.rk_eq (X := event s V) (local_event s V), dim_eq, this, Pi.dim_spanSubset, Set.ncard_image_of_injective _ i]; simp [share]

theorem dist_event : dist (event s V) (event s V') = share (symmDiff V V') := by
  have e : event s V ⊓ event s V' = event s (V ∩ V') := Lin.Sub.ext fun _ =>
    ⟨fun h η n => (not_and_or.1 n).elim (h.1 η) (h.2 η), fun h => ⟨fun η n => h η (n ·.1), fun η n => h η (n ·.2)⟩⟩
  rw [dist_eq_excess_add_excess, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, e, inf_comm (event s V') (event s V), e]
  simp only [rk_event, share, Set.symmDiff_def]
  rw [Set.ncard_union_eq disjoint_sdiff_sdiff, ← Set.ncard_inter_add_ncard_sdiff_eq_ncard V V', ← Set.ncard_inter_add_ncard_sdiff_eq_ncard V' V,
    Set.inter_comm]
  push_cast; ring

end GaussianFoundations.Galois.Example
end
end

-- Galois/CompactGaloisGroups/Main.lean
section
noncomputable section
namespace GaussianFoundations.Galois
open Lin.Sub Filter Topology MeasureTheory
open scoped symmDiff Pointwise
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

namespace Example

theorem exists_field {T J : Type} [MeasurableSpace T] (μ : Measure T) [IsProbabilityMeasure μ] {f : J → T → T}
    (h : ∀ j, MeasurePreserving (f j) μ μ) :
    ∃ (Ω : Lin) (_ : Tensor Ω) (_ : Complete Ω) (σ : J → SitedFieldEmbedding Ω Ω) (k : SubField Ω) (u : Set T → Ω.Sub Unit),
      k.HasPackings ∧ k.Swaps ⊤ ∧ (∀ j, k ≤ .equalizer (σ j) (.id Ω)) ∧ (∀ j V, MeasurableSet V → σ j (u V) = u (f j ⁻¹' V)) ∧
        ∀ V V', MeasurableSet V → MeasurableSet V' → dist (u V) (u V') = μ.real (V ∆ V') := by
  classical
  let I := Finset {V : Set T // MeasurableSet V} × Finset J × ℕ
  obtain ⟨𝒰, l⟩ := Ultrafilter.exists_le (atTop ×ˢ atTop ×ˢ atTop : Filter I)
  have big : Tendsto (fun i : I => i.2.2) 𝒰 atTop := (tendsto_snd.comp tendsto_snd).mono_left l
  have sets V : ∀ᶠ i : I in 𝒰, V ∈ i.1 := by simpa using (tendsto_fst.mono_left l).eventually_ge_atTop {V}
  have maps j : ∀ᶠ i : I in 𝒰, j ∈ i.2.1 := by simpa using ((tendsto_fst.comp tendsto_snd).mono_left l).eventually_ge_atTop {j}
  have small := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp big
  have := Unbounded.of_tendsto big
  choose n t near π matched using fun i : I => exists_sample μ i.1 i.2.1 h (Nat.one_div_pos_of_nat (n := i.2.2))
  have (m : ℕ) : NeZero m.factorial := ⟨m.factorial_ne_zero⟩
  let P := Families.supported fun i : I => lin (Fin (n i + 1) × Fin i.2.2.factorial)
  obtain ⟨Ω, _, Λ, _⟩ := UltraOn.exists_tensor 𝒰 P
  let τ j (i : I) := relabel ((π i j).prodCongr (.refl (Fin i.2.2.factorial)))
  have p j {ι : Type} [Finite ι] {X} (x : P (ι := ι) X) : P fun i => τ j i (X i) := x.imp fun _ m => ⟨m.1, fun i => (τ j i).on (m.2 i)⟩
  have (j : J) : ∃ σ : SitedFieldEmbedding Ω Ω, ∀ {ι : Type} [Finite ι] {X}, P (ι := ι) X → σ (Λ.lim X) = Λ.lim fun i => τ j i (X i) := by
    obtain ⟨σ, e⟩ := Λ.exists_emb Λ (fun i => (τ j i).toEmb) (p j)
    refine ⟨⟨σ, fun g X => ?_⟩, e⟩
    obtain ⟨X, x, rfl⟩ := Λ.surjective X
    rw [← Λ.lim_perm g x, e x, e (P.perm_mem g x), ← Λ.lim_perm g (p j x)]; simp only [SitedFieldEmbedding.map_perm]
  choose σ e using this
  obtain ⟨s⟩ : Nonempty Site := inferInstance
  have ev (V : Set T) : P fun i => event s (Prod.fst ⁻¹' (t i ⁻¹' V)) := ⟨{s}, by simp, fun _ => on_event ..⟩
  have packing {ι : Type} [Finite ι] {Φ} (x : P (ι := ι ⊕ Unit) Φ) (h : ∀ᶠ i in 𝒰, IsPacking (Φ i) ∧ ∀ j, τ j i (Φ i) = Φ i) :
      IsPacking (Λ.lim Φ) ∧ (⨅ j, SubField.equalizer (σ j) (.id Ω)) (Λ.lim Φ) := by
    have k {κ : Type} [Finite κ] (f : Mat _ κ) (h : ∀ᶠ i in 𝒰, Φ i ⊓ ker f = ⊥) : Λ.lim Φ ⊓ ker f = ⊥ := by
      have := Λ.lim_congr (P.inf x (P.comap P.bot)) P.bot h
      rwa [Λ.lim_inf x (P.comap P.bot), Λ.lim_comap _ P.bot, Λ.lim_bot, Λ.lim_bot] at this
    refine ⟨⟨⟨Λ.lim fun i => packBase (Φ i), ?_⟩, ?_, k _ (h.mono fun _ h => h.1.functional), k _ (h.mono fun _ h => h.1.injective)⟩,
      SubField.iInf_apply.2 fun j => (e j x).trans (Λ.lim_congr (p j x) x (h.mono fun _ h => h.2 j))⟩
    · have b : P fun i => packBase (Φ i) := P.comap (P.map x)
      rw [← Λ.lim_map _ x, ← Λ.lim_pow b]; exact Λ.lim_congr (P.map x) (P.pow b) (h.mono fun _ h => h.1.packs.map_fst)
    · rw [← Λ.lim_map _ x, ← Λ.lim_top]; exact Λ.lim_congr (P.map x) P.top (h.mono fun _ h => h.1.target)
  refine ⟨Ω, ‹_›, Λ.complete Families.closed_supported, σ, ⨅ j, .equalizer (σ j) (.id Ω),
    fun V => Λ.lim fun i => event s (Prod.fst ⁻¹' (t i ⁻¹' V)), fun ι _ _ => ?_, fun g R _ fix ι _ X _ ε pos => ?_, iInf_le _,
    fun j V m => ?_, fun V V' m m' => ?_⟩
  · have (i : I) : ∃ Φ, On {s} (ι := ι ⊕ Unit) Φ ∧ (Nat.card ι ≤ i.2.2 → IsPacking Φ ∧ ∀ j, τ j i Φ = Φ) := by
      by_cases c : Nat.card ι ≤ i.2.2
      · obtain ⟨m, d⟩ := Nat.dvd_factorial Nat.card_pos c
        obtain ⟨r⟩ : Nonempty (Fin i.2.2.factorial ≃ ι × Fin m) := Finite.card_eq.1 (by simpa)
        exact (exists_packing r s).imp fun _ h => ⟨h.1, fun _ => ⟨h.2.1, fun _ => h.2.2 _⟩⟩
      · exact ⟨⊥, Class.bot _, c.elim⟩
    choose Φ o q using this
    exact ⟨_, packing ⟨{s}, by simp, o⟩ ((big.eventually_ge_atTop _).mono q)⟩
  · obtain ⟨X, x, rfl⟩ := Λ.surjective X
    have ⟨A, c, o⟩ := x
    choose Θ a o b d using fun i => exists_swap g _ (o i)
    have y : P Θ := ⟨_, c.union (c.image g), fun i => On.mono (o i) (Set.sep_subset ..)⟩
    obtain ⟨q, m⟩ := packing y (.of_forall fun i => ⟨a i, fun _ => d i _⟩)
    refine ⟨_, m, Λ.on_lim y (.of_forall fun i => On.mono (o i) fun s m r => m.2 (fix s r)), q, ?_⟩
    suffices turn (Λ.lim Θ) (Λ.lim X) = Λ.lim fun i => turn (Θ i) (X i) by rwa [this, funext b, Λ.lim_perm g x, dist_self]
    have z : P fun i => packAlong ι (Θ i) := P.inter fun _ => P.comap y
    simp only [turn, pack]
    rw [Λ.lim_map _ (P.inf z (P.comap (P.left x))), Λ.lim_inf z (P.comap (P.left x)), Λ.lim_comap _ (P.left x), Λ.lim_left x]
    simp only [packAlong]; rw [Λ.lim_inter fun _ => P.comap y]; simp only [Λ.lim_comap _ y]
  · refine (e j (ev V)).trans ((Λ.lim_eq_iff (p j (ev V)) (ev _)).2 (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ small))
    filter_upwards [sets ⟨V, m⟩, maps j] with i a b
    rw [relabel_event, dist_event]
    refine (share_fst ((π i j ⁻¹' (t i ⁻¹' V)) ∆ (t i ⁻¹' (f j ⁻¹' V)))).trans_le (le_trans ?_ (matched i j b))
    apply share_mono
    intro x d q
    have := q _ a; simp [Set.mem_symmDiff, this] at d
  · refine tendsto_nhds_unique (Λ.tendsto_dist (ev V) (ev V'))
      (tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ small))
    filter_upwards [sets ⟨_, m.symmDiff m'⟩] with i a
    rw [dist_event, ← Set.preimage_symmDiff, share_fst, Real.dist_eq]; exact (near i _ a :)

theorem exists_action {Ω : Lin} [Tensor Ω] [Complete Ω] (σ : G → SitedFieldEmbedding Ω Ω) : ∃ (F : SubField Ω) (ρ : Action G F.lin),
    (∀ {ι : Type} [Finite ι] g (X : F.lin.Sub ι), F.incl (ρ g X) = σ g (F.incl X)) ∧
      ∀ {ι : Type} [Finite ι] {X : Ω.Sub ι}, σ 1 X = X → (∀ g h, σ h (σ g X) = σ (g * h) X) → Continuous (σ · X) → F X := by
  let C : SubField Ω := ⟨⟨fun X => Continuous (σ · X), by simp [continuous_const], fun h k => by simpa using h.inf k,
    fun h => by simp only [Hom.map_map]; (have mathRule0 := @GaussianFoundations.Lin.Sub.continuous_comap; (have mathRule0 := @GaussianFoundations.Lin.Sub.continuous_map; fun_prop)), fun h => by simp only [Hom.map_comap]; (have mathRule0 := @GaussianFoundations.Lin.Sub.continuous_comap; (have mathRule0 := @GaussianFoundations.Lin.Sub.continuous_map; fun_prop))⟩,
    fun ι _ => isClosed_of_closure_subset fun X h => continuous_of_uniform_approx_of_continuous fun U m => by
      obtain ⟨ε, e, l⟩ := Metric.mem_uniformity_dist.1 m
      obtain ⟨Y, c, d⟩ := Metric.mem_closure_iff.1 h ε e
      exact ⟨_, c, fun g => l (by simpa)⟩,
    fun g _ h => by simpa using! (perm g).continuous.comp h⟩
  obtain ⟨F, m⟩ : ∃ F : SubField Ω, ∀ {ι : Type} [Finite ι] {X : Ω.Sub ι},
      F X ↔ σ 1 X = X ∧ (∀ g h, σ h (σ g X) = σ (g * h) X) ∧ Continuous (σ · X) :=
    ⟨.equalizer (σ 1) (.id Ω) ⊓ ((⨅ (g) (h), .equalizer ((σ h).comp (σ g)) (σ (g * h))) ⊓ C), by simp [C]⟩
  have q {ι : Type} [Finite ι] (X : F.lin.Sub ι) := m.1 (F.incl_mem X)
  choose ρ e using fun g => F.incl.exists_lift ((σ g).comp F.incl) fun ι _ X => by
    rw [F.range_incl, m]; simpa [(q X).2.1, mul_assoc] using! (q X).2.2.comp (continuous_const_mul g)
  exact ⟨F, ⟨ρ, fun X => F.incl.eq_iff.1 ((e 1 X).trans (q X).1), fun g h X => F.incl.eq_iff.1 (by simp only [e, SitedFieldEmbedding.comp_apply, (q X).2.1]),
    fun X => F.incl.isometry.comp_continuous_iff.1 ((q X).2.2.congr fun g => (e g X).symm)⟩, fun g => e g, fun a b c => m.2 ⟨a, b, c⟩⟩

end Example

variable (G) in
theorem every_group_occurs [CompactSpace G] [T2Space G] :
    ∃ (L : Lin) (_ : Tensor L) (_ : Complete L) (ρ : Action G L), ρ.Faithful ∧ ρ.fixed.Rich := by
  borelize G
  let μ : Measure G := .inv (.haarMeasure ⊤)
  have : IsProbabilityMeasure μ := ⟨by simpa [μ, Measure.inv_apply] using Measure.haarMeasure_self (G := G) (K₀ := ⊤)⟩
  have mp (g : G) := measurePreserving_mul_right μ g⁻¹
  obtain ⟨Ω, _, _, σ, k, u, packs, swaps, fixed, shift, d⟩ := Example.exists_field μ mp
  obtain ⟨F, ρ, e, mem⟩ := Example.exists_action σ
  have l : k ≤ ρ.fixed.image F.incl := fun ι _ X x => by
    have f g : σ g X = X := fixed g x
    obtain ⟨Y, rfl⟩ := F.exists_incl (mem (f 1) (by simp [f]) (by simp [f, continuous_const]))
    exact ⟨Y, ρ.fixed_apply.2 fun g => F.incl.eq_iff.1 (by rw [e, f]), rfl⟩
  refine ⟨F.lin, inferInstance, inferInstance, ρ, fun g h => ?_, .of_image F.incl ⟨packs.mono l, swaps.mono l le_top⟩⟩
  by_contra n
  obtain ⟨V, V', o, o', a, b, dis⟩ := t2_separation n
  have m := o.measurableSet
  have c : Continuous (σ · (u V)) := continuous_iff_continuousAt.2 fun g => tendsto_iff_dist_tendsto_zero.2 <| by
    let f : C(G, C(G, G)) := ContinuousMap.curry ⟨fun p : G × G => p.2 * p.1⁻¹, by fun_prop⟩
    simp only [shift _ _ m, d _ _ ((mp _).measurable m) ((mp _).measurable m)]
    have := tendsto_measure_symmDiff_preimage_nhds_zero (μ := μ) (ν := μ) (f := f) (g := f g) (f.continuous.tendsto g)
      (.of_forall mp) (mp g) m.nullMeasurableSet (measure_ne_top μ V)
    exact ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp this :)
  obtain ⟨Y, y⟩ := F.exists_incl <| mem (by simp [shift _ _ m])
    (fun g h => by rw [shift _ _ m, shift _ _ m, shift _ _ ((mp g).measurable m)]; simp [Set.preimage, mul_assoc]) c
  have z := d _ _ m ((mp g).measurable m)
  rw [← shift _ _ m, ← y, ← e, h, dist_self, eq_comm, measureReal_eq_zero_iff] at z
  exact (o.inter (o'.preimage (continuous_mul_const g⁻¹))).measure_ne_zero μ ⟨g, a, by simpa⟩
    (measure_mono_null (by intro x i; exact Or.inl ⟨i.1, Set.disjoint_right.1 dis i.2⟩) z)

end GaussianFoundations.Galois
end
end

-- Galois/Cocycle/Main.lean
section
noncomputable section
namespace GaussianFoundations.Galois
open Lin.Sub MeasureTheory Filter Topology Set Label
variable {L Ω : Lin} [Tensor L] [Tensor Ω] {G H : Type} [MeasurableSpace G] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G]
  [SecondCountableTopology G] [CompactSpace G] [Group H] [TopologicalSpace H] {S : Set Site} {g : Equiv.Perm Site} {a b c u : Label L G}
  {K N : SubField L}

def Label.field {T : Type*} [MeasurableSpace T] (u : Label L T) : SubField L := ⨆ V, .single (u V)

theorem Label.field_le {T : Type*} [MeasurableSpace T] {u : Label L T} : u.field ≤ K ↔ u.In K.toClass := by simp [field, In]

theorem Label.continuous_translate [u.law.IsMulRightInvariant] {V : Set G} (v : MeasurableSet V) : Continuous fun t => u ((· * t⁻¹) ⁻¹' V) := by
  let f : C(G, C(G, G)) := .curry ⟨fun p => p.2 * p.1⁻¹, by fun_prop⟩
  refine continuous_iff_continuousAt.2 fun t => tendsto_iff_dist_tendsto_zero.2 ?_
  have := tendsto_measure_symmDiff_preimage_nhds_zero (f.continuous.tendsto t) (.of_forall fun s => measurePreserving_mul_right u.law s⁻¹)
    (measurePreserving_mul_right u.law t⁻¹) v.nullMeasurableSet (by simp)
  exact ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp this).congr fun s => (u.dist_eq (measurable_mul_const _ v) (measurable_mul_const _ v)).symm

variable [Complete L] [Complete Ω]

namespace Label

theorem IsMul.of_image (φ : Emb L Ω) (h : IsMul (a.image φ) (b.image φ) (c.image φ)) : IsMul a b c := by
  rwa [isMul_iff, commute_image, ← image_mul, image_inj, ← isMul_iff] at h

theorem Solves.of_image (σ : SitedFieldEmbedding L Ω) (h : (u.image σ.toEmb).Solves (c.image σ.toEmb) S g) : u.Solves c S g :=
  ⟨fun V => σ.on_iff.1 (h.1 V), .of_image σ.toEmb (image_perm (u := u) σ ▸ h.2)⟩

theorem IsCocycle.of_image (σ : SitedFieldEmbedding L Ω) (h : (c.image σ.toEmb).IsCocycle S g) : c.IsCocycle S g :=
  ⟨h.1, h.2, fun V => σ.on_iff.1 (h.on V), fun k l e => .of_image σ.toEmb (by simpa only [image_perm] using h.mul k l e)⟩

theorem Solves.mem (h : u.Solves c S g) (d : Disjoint S (g '' S)) (m : u.In N.toClass) : c.In N.toClass :=
  ((solves_iff d).1 h).2 ▸ m.mul (m.perm_mem g).inv N.closed

variable [T2Space G]

omit [CompactSpace G] in
theorem translate_injective {s t : G} (h : u.map (· * s⁻¹) = u.map (· * t⁻¹)) : s = t := by
  have := congrArg (fun v => ((u.map (·⁻¹) measurable_inv : Label L G) * v) {s⁻¹}) h
  by_contra n
  simpa [Ne.symm n] using congrArg rk this

theorem Solves.isGaloisExt (h : u.Solves c S g) (n : S.Countable) (d : Disjoint S (g '' S)) (p : K.HasPackings) (m : c.In K.toClass) :
    IsGaloisExt K (K ⊔ u.field) := by
  refine SubField.Splits.isGaloisExt ⟨le_sup_left, fun F l roots => sup_le l (field_le.2 ?_)⟩ p
  obtain ⟨ou, rfl⟩ := (solves_iff d).1 h
  obtain ⟨a, A, inv, full, ma, cA, dA, o⟩ := exists_haar (G := G) p (n.union (n.image g))
  rw [disjoint_union_left] at dA
  have law := law_mul o (ou.subset dA.1.subset_compl_right)
  rw [← law] at inv full
  obtain ⟨π, e, d'⟩ : ∃ π : Equiv.Perm Site, (∀ s ∈ S, π s = g s) ∧ Disjoint (S ∪ A) (π '' (S ∪ A)) := by
    obtain ⟨k, f, e⟩ := exists_copy (n.image g) (cA.image g) (n.union cA) ((disjoint_image_iff g.injective).2 dA.1)
    refine ⟨k * g, fun s m => f _ ⟨s, m, rfl⟩, ?_⟩
    rw [image_union, Equiv.Perm.coe_mul, image_comp, image_comp, Site.image_of_fix f]; exact (d.union_left dA.2.symm).union_right e
  have k := o.commute ou dA.1.symm
  have oa := o.subset (subset_union_right (s := S))
  have ou' := ou.subset (subset_union_left (t := A))
  have ox := oa.mul ou' (On.closed _)
  have mx : (a * u * ((a * u).image (perm π))⁻¹).In K.toClass := by
    have f {a b : Label L G} (x : a.In (On (S ∪ A))) (y : b.In (On (S ∪ A))) := x.commute (y.copy π) d'
    obtain ⟨w, p, q, r, s⟩ := exists_joint₄ k (f oa oa) (f oa ou') (f ou' oa) (f ou' ou') ((commute_image _).2 k)
    convert (ma.mul m K.closed).mul (ma.perm_mem π).inv K.closed using 1
    rw [image_mul, ← ou.congr e, ← r, ← s, ← p, ← q]; simp [mul_assoc]
  have nx : (a * u).In (K ⊔ u.field).toClass := .mul (fun V => SubField.sup_left (ma V)) (field_le.1 le_sup_right) (SubField.closed _)
  rw [← k.inv_mul_cancel_left]
  refine (ma.mono l).inv.mul (in_of_measurable _ fun V v => ?_) F.closed
  generalize a * u = x at *
  have j V W : Indep (x.image (perm π) V) (x W) := On.indep (ox.copy π V) (ox W) d'.symm
  have i := (x.image (perm π)).hasIntegral_prod x j (measurable_snd.mul measurable_fst.inv v)
  have e : ((x.image (perm π)).prod x j).map (fun p => p.2 * p.1⁻¹) = x * (x.image (perm π))⁻¹ := by
    rw [← map_mul_map (m := measurable_snd) (k := by fun_prop), ← inv_map (m := measurable_fst), prod_fst, prod_snd]
  refine roots (R := range fun t => x ((· * t⁻¹) ⁻¹' V)) ⟨⟨x.image (perm π), full⟩, _, continuous_translate v, fun s t => ?_,
    .of_hasIntegral (ox.copy π) (fun _ => On.compl (ox _) d'.symm) i (by simpa [← e, v] using! mx V), rfl⟩ (forall_mem_range.2 fun _ => nx _) _ ⟨1, by simp⟩
  simp [x.rk_eq (measurable_mul_const _ v), Measure.real]

theorem Solves.exists_hom (h : u.Solves c S g) (n : S.Countable) (d : Disjoint S (g '' S)) (ρ : Action H L) (p : ρ.fixed.HasPackings)
    (m : c.In ρ.fixed.toClass) : ∃ f : H →* G, Continuous f ∧ ∀ k, u.image (ρ k).toEmb = u.map (· * (f k)⁻¹) := by
  have fix {a : Label L G} (m : a.In ρ.fixed.toClass) k : a.image (ρ k).toEmb = a := ext fun V _ => ρ.fixed_apply.1 (m V) k
  choose f e using fun k => inv_surjective.exists.1 (h.exists_eq_map (fix m k ▸ h.image (ρ k)) d)
  refine ⟨.mk' f fun k l => translate_injective (u := u) ?_, ?_, e⟩
  · rw [← e, show u.image (ρ (k * l)).toEmb = (u.image (ρ k).toEmb).image (ρ l).toEmb from ext fun _ _ => ρ.mul_apply .., e, image_map, e]
    simp [mul_assoc]
  obtain ⟨a, A, inv, -, ma, -, dA, o⟩ := exists_haar (G := G) p n
  rw [← law_mul o (h.1.subset dA.subset_compl_right)] at inv
  have e' k : (a * u).image (ρ k).toEmb = (a * u).map (· * (f k)⁻¹) := by
    rw [image_mul, fix ma, e]
    obtain ⟨w, rfl, rfl⟩ := (o.commute h.1 dA.symm).exists_joint; simp [mul_assoc]
  have i := (continuous_pi fun V : {V // MeasurableSet V} => continuous_translate (u := a * u) V.2).isClosedEmbedding
    fun s t q => translate_injective (u := a * u) (ext fun V v => by simpa [v] using congrFun q ⟨V, v⟩)
  exact i.continuous_iff.2 (continuous_pi fun V => (ρ.continuous ((a * u) V)).congr fun k => (Label.ext_iff.1 (e' k) V V.2).trans (map_apply _ V.2))

theorem Solves.exists_injection (h : u.Solves c S g) (n : S.Countable) (d : Disjoint S (g '' S)) (p : K.HasPackings) (m : c.In K.toClass)
    (E : GalExt K N H) (gen : N = K ⊔ u.field) :
    ∃ f : H →* G, Continuous f ∧ Function.Injective f ∧ ∀ k V, MeasurableSet V → E k (u V) = u ((· * (f k)⁻¹) ⁻¹' V) := by
  obtain ⟨u, rfl⟩ := exists_image N.incl.toEmb fun V => N.exists_incl (field_le.1 (le_sup_right.trans gen.ge) V)
  obtain ⟨c, rfl⟩ := exists_image N.incl.toEmb fun V => N.exists_incl (E.le (m V))
  have fix : E.action.fixed.image N.incl = K := by rw [E.fixed_action, SubField.image_preimage (by simpa using E.le)]
  obtain ⟨f, c, e⟩ := (h.of_image _).exists_hom n d E.action (.of_image N.incl (by rwa [fix])) (E.fixed_action ▸ m)
  replace e k V (v : MeasurableSet V) := (Label.ext_iff.1 (e k) V v).trans (u.map_apply v)
  refine ⟨f, c, (injective_iff_map_eq_one f).2 fun k q => E.faithful_action k fun ι _ X => ?_, fun k V v => by simp [← e k V v]⟩
  have l : N ≤ (SubField.equalizer (E.action k) (.id _)).image N.incl := gen.trans_le <| sup_le
    (fix.ge.trans ((SubField.gc _).monotone_l fun _ _ _ x => E.action.fixed_apply.1 x k))
    (field_le.2 (in_of_measurable _ fun V v => ⟨u V, by simpa [q] using! e k V v, rfl⟩))
  simpa using l (N.incl_mem X)

end Label

variable [T2Space G]

theorem IsClosure.exists_solution (h : IsClosure K N) (p : K.HasPackings) (k : c.IsCocycle S g) (m : c.In K.toClass) :
    ∃ u : Label L G, u.In N.toClass ∧ u.Solves c S g := by
  obtain ⟨Ω, _, _, j, u, s⟩ := k.exists_solution (p.mono le_top)
  have l := field_le.1 (le_sup_right.trans (h.2 Ω j _ (s.isGaloisExt k.1 k.2 (p.image j) fun V => ⟨_, m V, rfl⟩)))
  obtain ⟨u, rfl⟩ := exists_image j.toEmb fun V => (l V).imp fun _ h => h.2
  exact ⟨u, fun V => by simpa using l V, s.of_image j⟩

namespace Action.Normal
variable {ρ : Action G L} (n : ρ.Normal u)
include n

omit [T2Space G] in
theorem cocycle_fixed (h : u.Solves c S g) (d : Disjoint S (g '' S)) : c.In ρ.fixed.toClass := fun V => ρ.fixed_apply.2 fun k => by
  suffices c.image (ρ k).toEmb = c from congrArg (· V) this
  obtain ⟨o, rfl⟩ := (solves_iff d).1 h
  obtain ⟨w, p, q⟩ := (o.commute (o.copy g) d).exists_joint
  rw [Label.image_mul, Label.image_inv, n.image_eq, (n.copy g).image_eq, ← q, ← p]; simp [mul_assoc]

theorem generates (f : ρ.Faithful) (r : ρ.fixed.Rich) : ρ.fixed ⊔ u.field = ⊤ := by
  obtain ⟨E, e⟩ := ρ.exists_galExt f (.id L) (F := ρ.fixed) (N := ⊤) (by apply SubField.ext; intro _ _ _; simp) (by apply SubField.ext; intro _ _ _; simp)
  refine top_unique fun ι _ X x => E.intermediate r le_sup_left le_top x fun k h => ?_
  obtain rfl : k = 1 := translate_injective (u := u) <| (n.image_eq k).symm.trans <| Label.ext fun V _ => by
    simpa using (e k (u V)).symm.trans (h _ _ (field_le.1 le_sup_right V))
  exact E.one_apply x

end Action.Normal

theorem Action.exists_cocycle (ρ : Action G L) (f : ρ.Faithful) (r : ρ.fixed.Rich) :
    ∃ (c u : Label L G) (S g : _), c.In ρ.fixed.toClass ∧ c.IsCocycle S g ∧ u.Solves c S g ∧ ρ.Normal u ∧ ρ.fixed ⊔ u.field = ⊤ := by
  obtain ⟨u, n⟩ := ρ.exists_normal f r
  obtain ⟨S, c, o⟩ := u.exists_on
  obtain ⟨g, d⟩ := Site.exists_disjoint c c
  have s := (solves_iff d).2 ⟨o, rfl⟩
  exact ⟨_, u, S, g, n.cocycle_fixed s d, s.isCocycle c d, s, n, n.generates f r⟩

theorem GalExt.normalFacts {E : GalExt K N G} (r : K.Rich) (h : E.NormalBasis u S) : E.NormalFacts u S := by
  obtain ⟨u, rfl⟩ := exists_image N.incl.toEmb fun V => N.exists_incl (h.mem V)
  have n : E.action.Normal u := fun k V v => N.incl.eq_iff.1 ((E.incl_action ..).trans (h.normal k v))
  have o : u.In (On S) := fun V => N.incl.on_iff.1 (h.on V)
  have fix {ι : Type} [Finite ι] {X : N.lin.Sub ι} (x : E.action.fixed X) : K (N.incl X) := by rwa [E.fixed_action] at x
  refine ⟨fun b x => ?_, fun {g} d => ?_, fun {Ω₁ _ _} σ {g c c' u'} d s e s' => ?_⟩
  · obtain ⟨B, rfl⟩ := N.exists_incl b
    rw [N.incl.on_iff] at x
    have := ((hasIntegral_of_continuous (E.action.continuous B) o fun k => (E.action k).on x).image N.incl).eq
    simp only [E.incl_action] at this
    exact this ▸ fix (n.fixed_integral o x)
  · have s := (solves_iff d).2 ⟨o, rfl⟩
    exact ⟨_, fun V => fix (n.cocycle_fixed s d V), (s.image N.incl).isCocycle h.countable d, s.image N.incl⟩
  obtain ⟨c, rfl⟩ := exists_image N.incl.toEmb fun V => N.exists_incl (s.mem d h.mem V)
  replace s := s.of_image _
  obtain ⟨Ω₂, _, _, j, τ, t⟩ := E.isGaloisExt.extend r σ
  have : c.image τ.toSitedFieldEmbedding.toEmb = c'.image j.toEmb := Label.ext fun V _ => by simpa [e] using t (fix (n.cocycle_fixed s d V))
  obtain ⟨x, q⟩ := (s.image τ.toSitedFieldEmbedding).exists_eq_map (this ▸ s'.image j) d
  let τ' := τ.comp (E x⁻¹) fun _ _ _ => E.mem _
  have t' {ι : Type} [Finite ι] {X : L.Sub ι} (k : K X) : τ' X = j (σ X) := by simp [τ', E.fixes _ k, t k]
  have q' V : τ' (N.incl (u V)) = j (u' V) := by
    by_cases v : MeasurableSet V
    · simpa [τ', v, ← E.incl_action, n _ V v] using (Label.ext_iff.1 q V v).symm
    · simp [junk _ v]
  have l : ⊤ ≤ j.range.preimage τ'.toSitedFieldEmbedding := (n.generates E.faithful_action (E.rich_action_fixed r)).ge.trans <|
    sup_le (fun _ _ _ k => j.range_apply.2 ⟨_, (t' (fix k)).symm⟩) (field_le.2 fun V => j.range_apply.2 ⟨_, (q' V).symm⟩)
  obtain ⟨i, back⟩ := j.exists_inverse
  exact ⟨i.comp τ' fun _ _ _ k => let ⟨Y, e⟩ := N.exists_incl k; e ▸ l (X := Y) trivial,
    fun k => (congrArg (i ·) (t' k)).trans (back _), fun V => (congrArg (i ·) (q' V)).trans (back _)⟩

theorem isClosure_self (r : K.Rich) : IsClosure K K ↔
    ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
      [MeasurableSpace G] [BorelSpace G] (c : Label L G) (S g), c.In K.toClass → c.IsCocycle S g → ∃ u : Label L G, u.In K.toClass ∧ u.Solves c S g := by
  refine ⟨fun h G _ _ _ _ _ _ _ _ c S g m k => h.exists_solution r.1 k m, fun h => ⟨?_, fun Ω _ _ j N ⟨_, _, _, _, _, _, ⟨E⟩⟩ ι _ X x => ?_⟩⟩
  · exact SubField.Splits.isGaloisExt ⟨le_rfl, fun _ l _ => l⟩ r.1
  obtain ⟨X, rfl⟩ := N.exists_incl x
  obtain ⟨F, G, _, _, _, _, _, _, _, ρ, x, l, -, -, f, e, -⟩ := E.action.exists_small X
  obtain ⟨X, rfl⟩ := F.exists_incl x
  borelize G
  obtain ⟨c, u, S, g, m, k, s, -, gen⟩ := ρ.exists_cocycle f (e ▸ (E.rich_action_fixed (r.image j)).preimage (by simpa using l))
  let i := N.incl.comp F.incl
  have fix : ρ.fixed ≤ (K.image j).preimage i := by rw [e, E.fixed_action]; exact fun _ _ _ => id
  obtain ⟨c', q⟩ := exists_image (u := c.image i.toEmb) j.toEmb fun V => (fix (m V)).imp fun _ h => h.2
  obtain ⟨u', m', s'⟩ := h G c' S g (fun V => by simpa [← q] using (show K.image j (c.image i.toEmb V) from fix (m V))) (.of_image j (q ▸ k.image i))
  obtain ⟨t, p⟩ := (s'.image j).exists_eq_map (q ▸ s.image i) k.2
  have : (u.image i.toEmb).In (K.image j).toClass := by rw [p]; apply In.map; exact fun V => ⟨_, m' V, rfl⟩
  exact gen.ge.trans (sup_le fix (field_le.2 this)) (X := X) trivial

end GaussianFoundations.Galois
end
end

-- Galois/Main.lean
section
namespace GaussianFoundations.Galois

instance theory : Theory where
  specialise := specialise
  exists_lie G _ _ _ _ _ _ := exists_lie G
  out Ω _ _ := {
    facts := GalExt.facts
    exists_closure := exists_closure
    isClosure_iff := isClosure_iff
    compositum := fun E _ _ _ => compositum (L := fun _ => Ω) E
    normalFacts := GalExt.normalFacts
    isClosure_self := isClosure_self
    splitting := fun j K' _ _ _ _ _ => splitting j K'
    excessTensor := excess_tensor₂
    complement := SubField.complement
    rescale := SubField.rescale
    exists_normal := by
      intro K N G _ _ _ _ _ _ _ _ E R rich c
      obtain ⟨u, n⟩ := E.action.exists_normal E.faithful_action (E.rich_action_fixed rich)
      obtain ⟨S, s, o⟩ := u.exists_on
      obtain ⟨g, d⟩ := Site.exists_disjoint s c
      exact ⟨_, _, d, s.image g, (o.copy g).emb N.incl, fun _ => N.incl_mem _,
        fun h V m => (E.incl_action h _).symm.trans (congrArg (N.incl ·) (n.copy g h V m))⟩ }

theorem theorem_1 (K : Lin) [Tensor K] [Complete K] (rich : (⊤ : SubField K).Rich) :
    ∃ (L : Lin) (_ : Tensor L) (_ : Complete L) (i : SitedFieldEmbedding K L), i.IsLargest ∧
      (∀ (M : Lin) [Tensor M] [Complete M] (j : SitedFieldEmbedding K M), j.IsLargest → ∃ τ : SitedFieldEmbedding M L, τ.Surjective ∧ τ.comp j = i) ∧
      (∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G) (_ : CompactSpace G) (_ : T2Space G) (ρ : Action G L),
        ρ.Faithful ∧ ρ.fixed = i.range ∧ Set.BijOn (fun H : Subgroup G => ρ.fixedBy H) {H | IsClosed (H : Set G)} {F | i.range ≤ F}) ∧
      ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
        [MeasurableSpace G] [BorelSpace G] (c : Label K G) (S g), c.IsCocycle S g → ∃ u : Label L G, u.Solves (c.image i.toEmb) S g := by
  obtain ⟨L, _, _, i, h⟩ := isGalois_top.exists_closure rich
  obtain ⟨G, _, _, _, _, _, ρ, f, fix⟩ := h.1.isGalois
  have big := h.isLargest rich
  exact ⟨L, _, ‹_›, i, big, fun _ _ _ _ => theorem_B_unique big,
    ⟨G, _, _, ‹_›, ‹_›, ‹_›, ρ, f, fix, by rw [SitedFieldEmbedding.range, ← fix]; exact theorem_A ρ f (fix ▸ rich.image i)⟩,
    fun _ _ _ _ _ _ _ _ _ _ _ _ c => (h.exists_solution (rich.1.image i) (c.image i) fun _ => i.range_self _).imp fun _ => And.right⟩

theorem theorem_C {K L : Lin} [Tensor K] [Complete K] [Tensor L] [Complete L] {i : SitedFieldEmbedding K L} {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (rich : (⊤ : SubField K).Rich) (h : i.IsLargest) {c : Label K G} {S g} (k : c.IsCocycle S g) : ∃ (u : Label L G) (H : Subgroup G),
      u.Solves (c.image i.toEmb) S g ∧ IsClosed (H : Set G) ∧ Nonempty (GalExt i.range (i.range ⊔ u.field) H) := by
  obtain ⟨u, s⟩ : ∃ u : Label L G, u.Solves (c.image i.toEmb) S g := by
    obtain ⟨M, _, _, j, big, -, -, all⟩ := theorem_1 K rich
    obtain ⟨τ, rfl⟩ := h.2 M j big.1
    exact (all G c S g k).elim fun u s => ⟨_, s.image τ⟩
  have m : (c.image i.toEmb).In i.range.toClass := fun _ => i.range_self _
  obtain ⟨H, _, _, _, _, _, ⟨E⟩⟩ := s.isGaloisExt k.countable k.disjoint (rich.1.image i) m
  obtain ⟨f, cont, inj, -⟩ := s.exists_injection k.countable k.disjoint (rich.1.image i) m E rfl
  obtain ⟨F, E', e, -⟩ := E.quotient f.rangeRestrict (cont.subtype_mk _) f.rangeRestrict_surjective
  obtain rfl : F = i.range ⊔ u.field := by
    apply SubField.ext; intro _ _ _; exact e.trans (and_iff_left_of_imp fun x g q => (map_eq_one_iff f inj).1 (congrArg Subtype.val q) ▸ E.one_apply x)
  exact ⟨u, f.range, s, (isCompact_range cont).isClosed, ⟨E'⟩⟩

end GaussianFoundations.Galois
end

-- LargeExtensions/Roots/TensorProduct.lean
section
noncomputable section
namespace GaussianFoundations.Roots
open Lin.Sub Topology Limit
open Filter hiding map comap
variable {L : Lin} [Tensor L] [Degrees L] {ι κ I J : Type} [Finite ι] [Finite κ] {X X' : L.Sub ι} {Y Y' : L.Sub κ} {P : Class L}
  {S T : Set Site} {a ε : ℝ}

theorem subquotient_tens_sup_tens (p : IsSubbundlePair X' X) (q : IsSubbundlePair Y' Y) : IsSubbundlePair (X'.tens Y ⊔ X.tens Y') (X.tens Y) := by
  simpa using (p.tens (.refl q.2)).sup (.tens (.refl p.2) q)

structure Rules (D : ι → L.Div) (E : κ → L.Div) (X' X : L.Sub ι) (Y' Y : L.Sub κ) : Prop where
  tens : deg (fun p => D p.1 + E p.2) (X.tens Y) = rk Y * deg D X + rk X * deg E Y
  span : letI F (p : ι × κ) := D p.1 + E p.2
    deg F (X'.tens Y ⊔ X.tens Y') = deg F (X'.tens Y) + deg F (X.tens Y') - deg F (X'.tens Y')
  slopes (a b) : SlopesLe D X' X a → SlopesLe E Y' Y b → SlopesLe (fun p => D p.1 + E p.2) (X'.tens Y ⊔ X.tens Y') (X.tens Y) (a + b)

structure Base (P : Class L) : Prop where
  step {ι : Type} [Finite ι] {X Y : L.Sub ι} (D t) : P X → P Y → IsSubbundlePair X Y → P ((hn D).step X Y t)
  rules {ι κ : Type} [Finite ι] [Finite κ] (D E) {S : Set Site} {X' X : L.Sub ι} {Y' Y : L.Sub κ} :
    HarderNarasimhanLattice.Pair (fun X => P X ∧ On S X ∧ Bdl X) X' X → HarderNarasimhanLattice.Pair (fun Y => P Y ∧ On Sᶜ Y ∧ Bdl Y) Y' Y → Rules D E X' X Y' Y
  stable {ι κ : Type} [Finite ι] [Finite κ] {S : Set Site} {X' X : L.Sub ι} {Y' Y : L.Sub κ} {a : ℝ} :
    HarderNarasimhanLattice.Pair (fun X => P X ∧ On S X ∧ Bdl X) X' X → HarderNarasimhanLattice.Pair (fun Y => P Y ∧ On Sᶜ Y ∧ Bdl Y) Y' Y → 0 ≤ a →
      Stable a 0 X' → Stable a 0 X → Stable a 0 Y' → Stable a 0 Y → Stable (2 * a) 0 (X'.tens Y ⊔ X.tens Y')

structure Side (P : Class L) (S : Set Site) (c : I → Cut L) (Q : L.Sub ι → Prop) : Prop extends Evenly c Q where
  mem {X : L.Sub ι} : Q X → P X
  on {X : L.Sub ι} : Q X → On S X
  on_cut (i) : On S (c i).E
  on_cut' (i) : On S (c i).E'

namespace Side
variable {c : I → Cut L} {d : J → Cut L} {Q : L.Sub ι → Prop} {R : L.Sub κ → Prop} (h : Side P S c Q) (k : Side P Sᶜ d R)

def cut (i : I × J) : Cut L where
  E := (c i.1).E ⊓ (d i.2).E
  E' := (c i.1).E' ⊔ (d i.2).E'
  neutral := Neutral.inf (c _).neutral (d _).neutral
  neutral' := Neutral.sup (c _).neutral' (d _).neutral'
  isCompl := by
    have p := On.indep_compl (h.on_cut i.1) (k.on_cut i.2)
    have e := p.inf_sup (On.indep_compl (h.on_cut i.1) (k.on_cut' i.2))
    rw [(d _).isCompl.sup_eq_top, inf_top_eq] at e
    have t : (c i.1).E ⊓ (d i.2).E ⊔ ((c i.1).E' ⊔ (d i.2).E') = ⊤ :=
      top_le_iff.1 ((c i.1).isCompl.sup_eq_top.ge.trans (sup_le (e.le.trans (by clear e; order)) (by clear e; order)))
    have r := rk_sup_add_inf ((c i.1).E ⊓ (d i.2).E) ((c i.1).E' ⊔ (d i.2).E')
    have s (c : Cut L) : rk c.E' = _ := c.rk_symm
    rw [t, p.rk_inf, (On.indep_compl (h.on_cut' _) (k.on_cut' _)).rk_sup, s, s] at r
    exact .of_eq (by simpa using r) t

theorem rk_cut (i) : rk (h.cut k i).E = rk (c i.1).E * rk (d i.2).E := (On.indep_compl (h.on_cut _) (k.on_cut _)).rk_inf

theorem part_tens (i) : (h.cut k i).part (X.tens Y) = ((c i.1).part X).tens ((d i.2).part Y) := by
  simp only [Cut.part, cut, tens, left_inf, right_inf, pow_left, pow_right, Lin.Sub.pow_inf]; exact inf_inf_inf_comm ..

include h in
theorem on_part (x : On S X) (i) : On S ((c i).part X) := (On S).inf x ((On S).pow (h.on_cut i))

include h in
theorem pair (x : HarderNarasimhanLattice.Pair Q X' X) : HarderNarasimhanLattice.Pair (fun X => P X ∧ On S X ∧ Bdl X) X' X := ⟨⟨h.mem x.1, h.on x.1, h.bdl x.1⟩, ⟨h.mem x.2, h.on x.2, h.bdl x.2⟩, x.le⟩

theorem even_tens (x : Q X) (y : R Y) (i) : (h.cut k i).Even (X.tens Y) := by
  have o := h.on_part (h.on x) i.1; have p := On.indep_compl o (k.on_part (k.on y) i.2)
  refine ⟨?_, ?_⟩
  · have e := sup_tens (X' := (c i.1).symm.part X) (On.indep_compl o (k.on y))
      (On.indep_compl ((On S).inf (h.on x) ((On S).pow (h.on_cut' _))) (k.on y))
    have e' := tens_sup (Y' := (d i.2).symm.part Y) p (On.indep_compl o ((On _).inf (k.on y) ((On _).pow (k.on_cut' _))))
    rw [(k.even y _).splits.eq] at e'; rw [(h.even x _).splits.eq, e', sup_assoc] at e
    rw [Cut.Splits, part_tens]
    refine e.le.trans (sup_le_sup_left (le_inf (le_sup_right.trans e.ge) (sup_le ?_ ?_)) _)
    · exact inf_le_of_right_le ((right_mono (inf_le_of_right_le (pow_mono le_sup_right))).trans (pow_right _).le)
    · exact inf_le_of_left_le ((left_mono (inf_le_of_right_le (pow_mono le_sup_left))).trans (pow_left _).le)
  · rw [part_tens, rk_tens p, rk_tens (On.indep_compl (h.on x) (k.on y)), rk_cut, (h.even x _).rk_eq, (k.even y _).rk_eq]; ring

section
variable (x' : On S X') (x : On S X) (y' : On Sᶜ Y') (y : On Sᶜ Y)
include x' x y' y

theorem dist_tens (i) (p : dist ((c i.1).part X') ((c i.1).part X) ≤ rk (c i.1).E * a)
    (q : dist ((d i.2).part Y') ((d i.2).part Y) ≤ rk (d i.2).E * ε) :
    dist ((h.cut k i).part (X'.tens Y')) ((h.cut k i).part (X.tens Y)) ≤ rk (h.cut k i).E * (Nat.card κ * a + Nat.card ι * ε) := by
  rw [part_tens, part_tens, rk_cut]
  refine (dist_tens_tens_le (On.indep_compl (h.on_part x' _) (k.on_part y' _)) (On.indep_compl (h.on_part x _) (k.on_part y' _))
    (On.indep_compl (h.on_part x _) (k.on_part y _))).trans ?_
  have := rk_nonneg (c i.1).E; have := rk_nonneg (d i.2).E
  grw [(d i.2).rk_le (X := Y'), (c i.1).rk_le (X := X), p, q]; linarith

theorem near_tens {l l'} (n : Near c l X' X) (n' : Near d l' Y' Y) : Near (h.cut k) (l ×ˢ l') (X'.tens Y') (X.tens Y) := fun ε p => by
  obtain ⟨δ, q, s⟩ := exists_pos_mul_lt p (Nat.card κ + Nat.card ι)
  exact ((n δ q).prod_mk (n' δ q)).mono fun i m => (h.dist_tens k x' x y' y i m.1 m.2).trans (mul_le_mul_of_nonneg_left (by linarith) (rk_nonneg _))

end

variable (b : Base P)

section
variable {e : Cut L} (ev : ∀ {X Y}, Q X → R Y → e.Even (X.tens Y))
include h k ev

theorem even_span (x' : Q X') (x : Q X) (y' : R Y') (y : R Y) : e.Even (X'.tens Y ⊔ X.tens Y') := by
  have p := ev x' y; have q := ev x y'; have r := (ev (h.inf x' x) (k.inf y y')).rk_eq
  rw [tens_inf, Cut.part_inf] at r
  refine ⟨p.splits.sup q.splits, ?_⟩
  rw [p.splits.part_sup q.splits]
  linear_combination p.rk_eq + q.rk_eq - r + rk_sup_add_inf (e.part (X'.tens Y)) (e.part (X.tens Y')) - rk e.E * rk_sup_add_inf (X'.tens Y) (X.tens Y')

include b

theorem deg_span (x : HarderNarasimhanLattice.Pair Q X' X) (y : HarderNarasimhanLattice.Pair R Y' Y) (D : ι → L.Div) (E : κ → L.Div) : letI F (p : ι × κ) := D p.1 + E p.2
    deg F (e.part (X'.tens Y ⊔ X.tens Y')) = deg F (e.part (X'.tens Y)) + deg F (e.part (X.tens Y')) - deg F (e.part (X'.tens Y')) := by
  have q : X'.tens Y' = X'.tens Y ⊓ X.tens Y' := by simp [← tens_inf, x.le, y.le]
  rw [q]
  exact (ev x.1 y.2).splits.deg_sup (ev x.2 y.1).splits (Bdl.tens (h.bdl x.1) (k.bdl y.2)) (Bdl.tens (h.bdl x.2) (k.bdl y.1))
    (q ▸ (b.rules D E (h.pair x) (k.pair y)).span)

theorem deg_tens_le [Complete L] (x : Q X) (y : R Y) (D : ι → L.Div) (E : κ → L.Div) : letI F (p : ι × κ) := D p.1 + E p.2
    deg F (e.part (X.tens Y)) ≤ rk e.E * deg F (X.tens Y) := by
  let f (X : L.Sub ι) (Y : L.Sub κ) := deg (fun p => D p.1 + E p.2) (e.part (X.tens Y))
  have := le_of_layers (D := D) (fun X => f X Y - rk e.E * rk X * deg E Y) (mul_nonneg (rk_nonneg e.E) (rk_nonneg Y)) (h.bdl x) x
    (fun t => h.step D t h.bot x bot_le) fun X' X s x' x p H => by
      have := le_of_layers (D := E) (fun Y => f X Y - f X' Y - rk e.E * (rk X - rk X') * s * rk Y)
        (mul_nonneg (rk_nonneg e.E) (sub_nonneg.2 (rk_mono p.le))) (k.bdl y) y (fun t => k.step E t k.bot y bot_le) fun Y' Y t y' y q K => by
          have := (e.slopesLe ((b.rules D E (h.pair ⟨x', x, p.le⟩) (k.pair ⟨y', y, q.le⟩)).slopes s t H K) (subquotient_tens_sup_tens p q)).deg_le (e.isSubbundlePair_part (subquotient_tens_sup_tens p q))
          have i {X Y} (x : Q X) (y : R Y) := On.indep_compl (h.on x) (k.on y)
          rw [h.deg_span k b ev ⟨x', x, p.le⟩ ⟨y', y, q.le⟩, (ev x y).rk_eq, (h.even_span k ev x' x y' y).rk_eq, rk_tens (i x y),
            rk_tens_sup_tens (i x y') (i x' y) (i x' y') p.le q.le] at this
          simp only [f]; linarith
      simp only [f, tens_bot, Cut.part_bot, deg_bot, rk_bot] at this ⊢; linarith
  rw [(b.rules D E (h.pair (.refl x)) (k.pair (.refl y))).tens]
  simp only [f, bot_tens, Cut.part_bot, deg_bot, rk_bot] at this; linarith

end

variable [Complete L] (x : HarderNarasimhanLattice.Pair Q X' X) (y : HarderNarasimhanLattice.Pair R Y' Y) (D : ι → L.Div) (E : κ → L.Div)
include b x y

theorem fair_cut_tens_sup_tens (i) : (h.cut k i).HasProportionalRankAndDegree (fun p => D p.1 + E p.2) (X'.tens Y ⊔ X.tens Y') := by
  have ev {X Y} (x : Q X) (y : R Y) := h.even_tens k x y i
  have f {X Y} (x : Q X) (y : R Y) := (h.deg_tens_le k b ev x y D E).antisymm <| by
    have := h.deg_tens_le k b (fun x y => (ev x y).symm) x y D E
    rw [Cut.rk_symm] at this
    linarith [(ev x y).splits.deg_eq (fun p => D p.1 + E p.2) (Bdl.tens (h.bdl x) (k.bdl y))]
  refine ⟨h.even_span k ev x.1 x.2 y.1 y.2, ?_⟩
  rw [h.deg_span k b ev x y, f x.1 y.2, f x.2 y.1, f x.1 y.1, (b.rules D E (h.pair x) (k.pair y)).span]; ring

theorem uniform_span : Uniform (h.cut k) (fun p => D p.1 + E p.2) (X'.tens Y ⊔ X.tens Y') := by
  have p a := h.pair_trim x a; have q a := k.pair_trim y a
  have x1 := h.bdl x.1; have x2 := h.bdl x.2; have y1 := k.bdl y.1; have y2 := k.bdl y.2
  have t {X : L.Sub ι} {Y : L.Sub κ} (x : Bdl X) (y : Bdl Y) : Tendsto (fun a => (trim a X).tens (trim a Y)) atTop (𝓝 (X.tens Y)) :=
    ((Continuous.tendsto (f := left κ) (by (have mathRule0 := @GaussianFoundations.Lin.Sub.continuous_left; fun_prop)) X).comp (tendsto_trim x)).inf_nhds
      ((Continuous.tendsto (f := right ι) (by (have mathRule0 := @GaussianFoundations.Lin.Sub.continuous_right; fun_prop)) Y).comp (tendsto_trim y))
  have t' {X : L.Sub ι} {Y : L.Sub κ} (x : Bdl X) (y : Bdl Y) :=
    ((tendsto_mul_dist_trim x).const_mul (Nat.card κ : ℝ)).add ((tendsto_mul_dist_trim y).const_mul (Nat.card ι : ℝ))
  have m {X Y} (x : Q X) (y : R Y) a i := h.dist_tens k (h.on (h.trim x a)) (h.on x) (k.on (k.trim y a)) (k.on y) i
    (h.dist_eq (h.trim x a) x _).le (k.dist_eq (k.trim y a) y _).le
  have e {X' X Y' Y} (x : HarderNarasimhanLattice.Pair Q X' X) (y : HarderNarasimhanLattice.Pair R Y' Y) i := (h.even_tens k x.1 y.2 i).splits.part_sup (h.even_tens k x.2 y.1 i).splits
  have f {X' X Y' Y} (x : HarderNarasimhanLattice.Pair Q X' X) (y : HarderNarasimhanLattice.Pair R Y' Y) i : (h.cut k i).HasProportionalRankAndDegree 0 (X'.tens Y ⊔ X.tens Y') := by
    simpa only [Pi.zero_def, add_zero] using h.fair_cut_tens_sup_tens k b x y 0 0 i
  refine .of_approx (subquotient_tens_sup_tens (h.isSubbundlePair_of_evenly x) (k.isSubbundlePair_of_evenly y)).1 (h.fair_cut_tens_sup_tens k b x y D E) (f x y)
    (fun a => (subquotient_tens_sup_tens (h.isSubbundlePair_of_evenly (p a)) (k.isSubbundlePair_of_evenly (q a))).1) (fun a => f (p a) (q a))
    ((t x1 y2).sup_nhds (t x2 y1)) (fun a n => b.stable (h.pair (p a)) (k.pair (q a)) n (stable_trim x1 n) (stable_trim x2 n)
      (stable_trim y1 n) (stable_trim y2 n)) (fun a i => (congrArg₂ dist (e (p a) (q a) i) (e x y i)).trans_le <|
        (dist_sup_sup ..).trans ((add_le_add (m x.1 y.2 a i) (m x.2 y.1 a i)).trans (mul_add ..).ge)) ?_
  convert (t' x1 y2).add (t' x2 y1) using 2 <;> ring

end Side
end GaussianFoundations.Roots
end
end

-- LargeExtensions/Roots/DirectImageTensorRules.lean
section
noncomputable section
namespace GaussianFoundations.Roots
open Lin.Sub Topology Limit
open Filter hiding map comap
variable {L : Lin} [Tensor L] [Degrees L] {ι κ I : Type} [Finite ι] [Finite κ] {X X' : L.Sub ι} {Y Y' : L.Sub κ} {P : Class L}
  {S T : Set Site} {D : ι → L.Div} {E : κ → L.Div} {s t : ℝ}

structure Mean (P : Class L) (T : Set Site) where
  {I : Type}
  cut : I → Cut L
  on_cut (i) : On T (cut i).E
  on_cut' (i) : On T (cut i).E'
  even {ι : Type} [Finite ι] {X : L.Sub ι} : P X → (∀ i, (cut i).Splits X) → ∀ i, rk ((cut i).part X) = rk (cut i).E * rk X
  small : Filter I
  pos : ∃ᶠ i in small, 0 < rk (cut i).E
  av : PartialRankEmbedding (On Tᶜ : Class L) L
  mem {ι : Type} [Finite ι] {X : L.Sub ι} : On Tᶜ X → P (av X)
  on {ι : Type} [Finite ι] {X : L.Sub ι} {S} : On Tᶜ X → T ⊆ S → On S X → On S (av X)
  bdl {ι : Type} [Finite ι] {X : L.Sub ι} : On Tᶜ X → Bdl X → Bdl (av X)
  deg_eq {ι : Type} [Finite ι] {X : L.Sub ι} (D) : On Tᶜ X → Bdl X → deg D (av X) = deg D X
  splits {ι : Type} [Finite ι] {X : L.Sub ι} : On Tᶜ X → ∀ i, (cut i).Splits (av X)
  near {ι : Type} [Finite ι] {X : L.Sub ι} : On Tᶜ X → Near cut small (av X) X

theorem Near.sup {c : I → Cut L} {l} {Z Z' : L.Sub ι} (n : Near c l X X') (n' : Near c l Z Z') (x : ∀ i, (c i).Splits X)
    (x' : ∀ i, (c i).Splits X') (z : ∀ i, (c i).Splits Z) (z' : ∀ i, (c i).Splits Z') : Near c l (X ⊔ Z) (X' ⊔ Z') := fun ε p => by
  filter_upwards [n _ (half_pos p), n' _ (half_pos p)] with i _ _
  rw [(x i).part_sup (z i), (x' i).part_sup (z' i)]; exact (dist_sup_sup ..).trans (by linarith)

variable [Invariant L] [Complete L]

theorem evenly_off {c : I → Cut L} (h : ∀ i, On Sᶜ (c i).E) (h' : ∀ i, On Sᶜ (c i).E') : Evenly c fun X : L.Sub ι => On S X ∧ Bdl X :=
  ⟨by simp, by simp, And.right, fun x y => ⟨(On S).inf x.1 y.1, Bdl.inf x.2 y.2⟩,
    fun D t x y l => ⟨on_harderNarasimhan_step₂ D ⟨x.2, y.2, l⟩ x.1 y.1 t, (hn D).step_mem ⟨x.2, y.2, l⟩ t⟩,
    fun x i => (c i).even_of_indep (On.indep_compl x.1 (h i)) (On.indep_compl x.1 (h' i))⟩

variable (b : Base P)
include b

theorem Mean.side (μ : Mean P T) (l : T ⊆ S) : Side P S μ.cut fun X : L.Sub ι => Bdl X ∧ P X ∧ On S X ∧ ∀ i, (μ.cut i).Splits X where
  bot := by simp [Cut.Splits]
  top := by simp [Cut.Splits, Cut.part, Cut.pow_sup]
  bdl := And.left
  inf := fun ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩ => ⟨Bdl.inf a a', P.inf b b', (On S).inf c c', fun i => (d i).inf (d' i)⟩
  step D t := fun ⟨x, p, c, d⟩ ⟨y, q, c', d'⟩ l =>
    ⟨(hn D).step_mem ⟨x, y, l⟩ t, b.step D t p q ⟨x, y, l⟩, on_harderNarasimhan_step₂ D ⟨x, y, l⟩ c c' t, fun i => (d i).step (d' i) ⟨x, y, l⟩ t⟩
  even := fun ⟨_, p, _, d⟩ i => ⟨d i, μ.even p d i⟩
  mem x := x.2.1
  on x := x.2.2.1
  on_cut i := On.mono (μ.on_cut i) l
  on_cut' i := On.mono (μ.on_cut' i) l

theorem Mean.slopesLe (μ : Mean P T) (x' : On Tᶜ X') (x : On Tᶜ X) (p : IsSubbundlePair X' X) (H : SlopesLe D X' X s) :
    SlopesLe D (μ.av X') (μ.av X) s := by
  have q : IsSubbundlePair (μ.av X') (μ.av X) := ⟨μ.bdl x' p.1, μ.bdl x p.2, μ.av.mono x' x p.le⟩
  have e := evenly_off (ι := ι) (S := Tᶜ) (c := μ.cut) (by simpa using μ.on_cut) (by simpa using μ.on_cut')
  have k := μ.side (ι := ι) b T.subset_univ
  have := (e.uniform ⟨x', p.1⟩).compare (e.uniform ⟨x, p.2⟩) p.le μ.pos (μ.near x') (μ.near x) H ((hn D).step_mem q s)
    (k.hasProportionalRankAndDegree_cut (k.step D s ⟨q.1, μ.mem x', on_univ _, μ.splits x'⟩ ⟨q.2, μ.mem x, on_univ _, μ.splits x⟩ q.le)) ((hn D).le_step q s) ((hn D).step_le q s)
  rw [← hn_le, (hn D).le_iff q, (hn D).h0_step q, μ.deg_eq D x' p.1, μ.av.rk_eq x']; linarith

variable (M : ∀ A : Set Site, A.Countable → ∃ T : Set Site, T.Countable ∧ Disjoint A T ∧ Nonempty (Mean P T))
include M

theorem Base.deg_le (x' : On S X') (x : On S X) (y' : On Sᶜ Y') (y : On Sᶜ Y) (p : IsSubbundlePair X' X) (q : IsSubbundlePair Y' Y) {Z} (z : Bdl Z)
    (lo : X'.tens Y ⊔ X.tens Y' ≤ Z) (hi : Z ≤ X'.tens Y ⊔ X.tens Y' ∨ Z ≤ X.tens Y ∧ SlopesLe D X' X s ∧ SlopesLe E Y' Y t) :
    letI f X Y := rk Y * deg D X + rk X * deg E Y
    deg (fun p => D p.1 + E p.2) Z - (f X' Y + f X Y' - f X' Y') ≤ (s + t) * (rk Z - rk (X'.tens Y ⊔ X.tens Y')) := by
  obtain ⟨A, a, ox', ox, oy', oy, oz⟩ := Site.exists_large ((eventually_on X').and ((eventually_on X).and ((eventually_on Y').and
    ((eventually_on Y).and (eventually_on Z)))))
  obtain ⟨T, c, d, ⟨μ⟩⟩ := M A a
  obtain ⟨T', -, d', ⟨ν⟩⟩ := M _ (a.union c)
  rw [Set.disjoint_left] at d d'
  have l : T' ⊆ (S ∩ A ∪ T)ᶜ := by grind
  have h := μ.side (ι := ι) (S := S ∩ A ∪ T) b (by simp); have k := ν.side (ι := κ) b l
  have m {X : L.Sub ι} (o : On A X) : On Tᶜ X := On.mono o d
  have n {Y : L.Sub κ} (o : On A Y) : On T'ᶜ Y := On.mono o fun _ h => d' (.inl h)
  have m' {X : L.Sub ι} (x : On S X) (o : On A X) : On (S ∩ A ∪ T) X := On.inl (On.inter x o)
  have n' {Y : L.Sub κ} (y : On Sᶜ Y) (o : On A Y) : On (S ∩ A ∪ T)ᶜ Y := On.mono (On.inter y o) (by grind)
  have gx {X : L.Sub ι} (x : On S X) (o : On A X) (b : Bdl X) :=
    And.intro (μ.bdl (m o) b) (And.intro (μ.mem (m o)) (And.intro (μ.on (m o) Set.subset_union_right (m' x o)) (μ.splits (m o))))
  have gy {Y : L.Sub κ} (y : On Sᶜ Y) (o : On A Y) (b : Bdl Y) :=
    And.intro (ν.bdl (n o) b) (And.intro (ν.mem (n o)) (And.intro (ν.on (n o) l (n' y o)) (ν.splits (n o))))
  have tA : T ⊆ Aᶜ := fun _ h a => d a h
  have tA' : T' ⊆ Aᶜ := fun _ h a => d' (.inl a) h
  have e := evenly_off (ι := ι × κ) (S := A) (c := h.cut k) (fun i => (On _).inf (On.mono (μ.on_cut _) tA) (On.mono (ν.on_cut _) tA'))
    fun i => (On _).sup (On.mono (μ.on_cut' _) tA) (On.mono (ν.on_cut' _) tA')
  have near {X : L.Sub ι} {Y : L.Sub κ} (x : On S X) (o : On A X) (y : On Sᶜ Y) (o' : On A Y) :=
    (h.near_tens k (μ.on (m o) Set.subset_union_right (m' x o)) (m' x o) (ν.on (n o') l (n' y o')) (n' y o') (μ.near (m o)) (ν.near (n o'))).symm
  have a' := gx x' ox' p.1; have a := gx x ox p.2; have c' := gy y' oy' q.1; have c := gy y oy q.2
  have la := μ.av.mono (m ox') (m ox) p.le; have lc := ν.av.mono (n oy') (n oy) q.le
  have near' := (near x' ox' y oy).sup (near x ox y' oy') (fun i => (e.even ⟨(On A).tens ox' oy, Bdl.tens p.1 q.2⟩ i).1) (fun i => (h.even_tens k a' c i).1)
    (fun i => (e.even ⟨(On A).tens ox oy', Bdl.tens p.2 q.1⟩ i).1) fun i => (h.even_tens k a c' i).1
  have u' := h.uniform_span k b ⟨a', a, la⟩ ⟨c', c, lc⟩ D E
  have u := h.uniform_span k b (.refl a) (.refl c) D E
  have r := b.rules D E (h.pair ⟨a', a, la⟩) (k.pair ⟨c', c, lc⟩)
  rw [sup_idem] at u
  have pos : ∃ᶠ i in μ.small ×ˢ ν.small, 0 < rk (h.cut k i).E :=
    (frequently_prod_and.2 ⟨μ.pos, ν.pos⟩).mono fun i m => h.rk_cut k i ▸ mul_pos m.1 m.2
  have := hi.elim (u'.compare (s := s + t) u' le_rfl pos near' near' (.self _ _ _) z (e.hasProportionalRankAndDegree_cut ⟨oz, z⟩) lo) fun ⟨hi, H, K⟩ =>
    u'.compare u (subquotient_tens_sup_tens ⟨a'.1, a.1, la⟩ ⟨c'.1, c.1, lc⟩).le pos near' (near x ox y oy)
      (r.slopes s t (μ.slopesLe b (m ox') (m ox) p H) (ν.slopesLe b (n oy') (n oy) q K)) z (e.hasProportionalRankAndDegree_cut ⟨oz, z⟩) lo hi
  rw [r.span, (b.rules D E (h.pair (.refl a')) (k.pair (.refl c))).tens, (b.rules D E (h.pair (.refl a)) (k.pair (.refl c'))).tens,
    (b.rules D E (h.pair (.refl a')) (k.pair (.refl c'))).tens, rk_tens_sup_tens ⟨_, h.on a, k.on c'⟩ ⟨_, h.on a', k.on c⟩ ⟨_, h.on a', k.on c'⟩ la lc] at this
  rw [rk_tens_sup_tens ⟨_, x, y'⟩ ⟨_, x', y⟩ ⟨_, x', y'⟩ p.le q.le]
  simpa only [Mean.deg_eq, PartialRankEmbedding.rk_eq, m ox, m ox', n oy, n oy', p.1, p.2, q.1, q.2] using this

theorem Base.rules_of_mean (D E) (x' : On S X') (x : On S X) (y' : On Sᶜ Y') (y : On Sᶜ Y) (p : IsSubbundlePair X' X) (q : IsSubbundlePair Y' Y) :
    Rules D E X' X Y' Y := by
  have le {X' X : L.Sub ι} {Y' Y : L.Sub κ} x' x y' y (p : IsSubbundlePair X' X) (q : IsSubbundlePair Y' Y) :=
    b.deg_le (S := S) (D := D) (E := E) (s := 0) (t := 0) M x' x y' y p q (subquotient_tens_sup_tens p q).1 le_rfl (.inl le_rfl)
  have e {X : L.Sub ι} {Y : L.Sub κ} (x : On S X) (y : On Sᶜ Y) (p : Bdl X) (q : Bdl Y) :
      deg (fun p => D p.1 + E p.2) (X.tens Y) = rk Y * deg D X + rk X * deg E Y := by
    have := Fintype.ofFinite ι; have := Fintype.ofFinite κ
    have h := le x x y y (.refl p) (.refl q)
    have k := le x (by simp) y (by simp) (isSubbundlePair_top p) (isSubbundlePair_top q)
    have s := deg_sup_add_inf (fun p => D p.1 + E p.2) (Bdl.left p) (Bdl.right q)
    rw [← tens] at s; rw [sup_idem] at h
    simp only [tens_top, top_tens, rk_top, deg_top, Nat.card_eq_fintype_card] at k
    simp only [deg, vol_left, vol_right, ht_left p, ht_right q, vol_add_const, Nat.card_eq_fintype_card] at h k s ⊢
    conv_lhs at s => simp only [add_comm (D _), vol_add_const, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    linarith
  have span : letI f X Y := rk Y * deg D X + rk X * deg E Y
      deg (fun p => D p.1 + E p.2) (X'.tens Y ⊔ X.tens Y') = f X' Y + f X Y' - f X' Y' := by
    have s := deg_sup_add_inf (fun p => D p.1 + E p.2) (Bdl.tens p.1 q.2) (Bdl.tens p.2 q.1)
    rw [← tens_inf, inf_eq_left.2 p.le, inf_eq_right.2 q.le] at s
    linarith [le x' x y' y p q, e x' y p.1 q.2, e x y' p.2 q.1, e x' y' p.1 q.1]
  exact ⟨e x y p.2 q.2, by rw [span, e x' y p.1 q.2, e x y' p.2 q.1, e x' y' p.1 q.1],
    fun s t H K Z z lo hi => span ▸ b.deg_le M x' x y' y p q z lo (.inr ⟨hi, H, K⟩)⟩

end GaussianFoundations.Roots
end
end

-- LargeExtensions/Roots/Descent.lean
section
noncomputable section
namespace GaussianFoundations.Roots
open Lin.Sub Limit Galois Equiv
variable {L Ω : Lin} [World L] [Tensor Ω] {ι : Type} [Finite ι] {S T : Set Site} {X : Ω.Sub ι}

theorem incompleteModel : PreModel₂ L := ⟨World.exists_packing, World.deg_tens, fun D E S X' X Y' Y x' x y' y p' p q' q l l' =>
  ⟨(World.slopes_tens D E x' x y' y p' p q' q l l').1, fun a b m m' H K Z z lo hi => by
    have k := twisted_slopes_add_of_indep D E ⟨p', p, l⟩ ⟨q', q, l'⟩
    have h := mul_le_mul_of_nonneg_left ((hn D).h0_le (w := -a) (C := m) k.left fun Z z lo hi => by linarith [H Z z lo hi]) (sub_nonneg.2 (rk_mono l'))
    have h' := mul_le_mul_of_nonneg_left ((hn E).h0_le (w := a + -(a + b)) (C := m') k.right fun Z z lo hi => by linarith [K Z z lo hi]) (sub_nonneg.2 (rk_mono l))
    linarith [k.h0_le_add a (-(a + b)), (hn fun p => D p.1 + E p.2).le_h0 k.pair z lo hi (-(a + b))]⟩⟩

abbrev induced (ψ : Emb Ω L) (h : ∀ (ι : Type) [Finite ι], Dense {X : Ω.Sub ι | Bdl (ψ X)}) : Degrees Ω where
  divisors := Degrees.divisors L
  Bdl := Bdl.preimage ψ.toHom
  ht X := ht (ψ X)
  vol D X := vol D (ψ X)
  dense := h _
  closed c := (Degrees.closed c).preimage ψ.continuous
  ht_nonneg := ht_nonneg
  ht_top := by simp
  ht_prod x y := by rw [Lax.map_prod]; exact ht_prod x y
  continuous_vol D := (continuous_vol D).comp ψ.continuous
  vol_zero _ := vol_zero _
  vol_bot := by simp
  vol_add _ _ _ := by rw [vol_add, ψ.rk_eq]
  vol_prod _ _ _ _ := by rw [Lax.map_prod, vol_prod]
  vol_diagonal D E := by rw [Hom.map_comap, Lax.map_bot]; exact Degrees.vol_diagonal D E
  exact i x := by simpa using Degrees.exact i x

theorem base_range [Degrees Ω] [Complete Ω] (φ : Ext L Ω) (k : φ.Keeps) (s : Function.Surjective φ.div) : Base (SitedFieldEmbedding.range ⟨φ.toEmb, φ.map_perm⟩).toClass := by
  have d {ι : Type} (D : ι → Ω.Div) : ∃ E : ι → L.Div, (fun i => φ.div (E i)) = D := s.comp_left D
  have t {ι κ : Type} [Finite ι] [Finite κ] (X : L.Sub ι) (Y : L.Sub κ) : (φ X).tens (φ Y) = φ (X.tens Y) := by simp [tens]
  have h0 {ι : Type} [Finite ι] {X Y : L.Sub ι} D (p : IsSubbundlePair X Y) w : (hn fun i => φ.div (D i)).h0 (φ X) (φ Y) w ≤ 1 * (hn D).h0 X Y w :=
    HarderNarasimhanLattice.h0_le _ (φ.isSubbundlePair_map p) fun Z z l l' => le_of_forall_pos_le_add fun ε e => by
      obtain ⟨a, q, h⟩ := exists_bound (D := D) (w := w) (m := (hn D).h0 X Y w + deg D X + w * rk X) p.1 p.2 p.le
        (fun Z z l l' => by linarith [(hn D).le_h0 p z l l' w]) e
      have := k q h Z z
      rw [excess_eq_zero₂.2 l, excess_eq_zero₂.2 l'] at this; rw [φ.deg_eq D p.1, φ.rk_eq]; linarith
  have sc {ι : Type} [Finite ι] {X Y : L.Sub ι} D (p : IsSubbundlePair X Y) :=
    HarderNarasimhanLattice.Scales.of_h0 (φ := fun X => φ X) p zero_le_one (fun Z z l l' => by simp [φ.bdl_iff, φ.deg_eq, z, l, l', p.1]) (h0 D p)
  have e {ι : Type} [Finite ι] {X Y : L.Sub ι} (p : IsSubbundlePair X Y) D a : SlopesLe (fun i => φ.div (D i)) (φ X) (φ Y) a ↔ SlopesLe D X Y a :=
    ⟨((sc D p).symm one_ne_zero).le, (sc D p).le⟩
  have st {ι : Type} [Finite ι] {X : L.Sub ι} (b : Bdl X) {a} (p : 0 ≤ a) : Stable a 0 (φ X) ↔ Stable a 0 X := by
    refine ⟨fun h Z z => by simpa [φ.ht_eq, b, z] using h _ (φ.bdl_iff.2 z), fun h Z z => ?_⟩
    have := k (D := 0) (w := 0) (m := -ht X) (R' := X) (R := X) p (fun Z z => by rw [deg_zero, ← dist_eq_excess_add_excess]; linarith [h Z z]) Z z
    simp only [Pi.zero_apply, map_zero, deg_const, ← dist_eq_excess_add_excess] at this; linarith [φ.ht_eq b]
  constructor
  · rintro ι _ _ _ D t ⟨X, -, rfl⟩ ⟨Y, -, rfl⟩ q
    obtain ⟨D, rfl⟩ := d D
    have p : IsSubbundlePair X Y := ⟨φ.bdl_iff.1 q.1, φ.bdl_iff.1 q.2, φ.le_iff.1 q.le⟩
    exact ⟨_, trivial, ((sc D p).step_eq t).symm⟩
  · rintro ι κ _ _ D E S _ _ _ _ ⟨⟨⟨X', -, rfl⟩, x', p'⟩, ⟨⟨X, -, rfl⟩, x, p⟩, l⟩ ⟨⟨⟨Y', -, rfl⟩, y', q'⟩, ⟨⟨Y, -, rfl⟩, y, q⟩, l'⟩
    obtain ⟨D, rfl⟩ := d D; obtain ⟨E, rfl⟩ := d E
    simp only [φ.on_iff, φ.bdl_iff, φ.le_iff] at x' x y' y p' p q' q l l'
    have w := World.slopes_tens D E x' x y' y p' p q' q l l'
    have r := subquotient_tens_sup_tens ⟨p', p, l⟩ ⟨q', q, l'⟩
    constructor <;> simp (disch := (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) only [t, ← φ.map_sup, ← map_add, φ.deg_eq, φ.rk_eq, e r, e ⟨p', p, l⟩, e ⟨q', q, l'⟩]
    exacts [World.deg_tens D E x y p q, w.1, w.2]
  · rintro ι κ _ _ S _ _ _ _ a ⟨⟨⟨X', -, rfl⟩, x', p'⟩, ⟨⟨X, -, rfl⟩, x, p⟩, l⟩ ⟨⟨⟨Y', -, rfl⟩, y', q'⟩, ⟨⟨Y, -, rfl⟩, y, q⟩, l'⟩ n
    simp only [φ.on_iff, φ.bdl_iff, φ.le_iff] at x' x y' y p' p q' q l l'
    have := incompleteModel (L := L)
    simp only [t, ← φ.map_sup, st, p, p', q, q', n, st (subquotient_tens_sup_tens ⟨p', p, l⟩ ⟨q', q, l'⟩).1 (mul_nonneg zero_le_two n)]
    exact fun a b c d => by simpa using a.span b c d n x' x y' y p' p q' q l l'

structure Descent (j : SitedFieldEmbedding L Ω) (T : Set Site) where
  countable : T.Countable
  av : PartialRankEmbedding (On Tᶜ : Class Ω) L
  directImage_base {ι : Type} [Finite ι] {X : L.Sub ι} : On Tᶜ X → av (j X) = X
  directImage_perm {ι : Type} [Finite ι] {X : Ω.Sub ι} {g : Perm Site} : (∀ s ∈ T, g s = s) → On Tᶜ X → av (perm g X) = perm g (av X)

namespace Descent
variable {j : SitedFieldEmbedding L Ω} (d : Descent j T)

theorem copy {g} (h : On Tᶜ X) (k : On Tᶜ (perm g X)) : ∃ f, d.av (perm g X) = perm f (d.av X) := by
  obtain ⟨S, l, c, o⟩ := On.exists_countable (On.inter h (on_perm.1 k))
  obtain ⟨f, e, e'⟩ := Site.exists_glue₂ c d.countable g 1 (Set.disjoint_left.2 fun _ m => (l m).1)
    (by simpa [Set.disjoint_left, -Set.mem_image_equiv] using fun _ m => (l m).2)
  exact ⟨f, by rw [← On.congr o e, d.directImage_perm e' h]⟩

theorem exists_emb : ∃ ψ : Emb Ω L, ∀ {ι : Type} [Finite ι] (X : Ω.Sub ι), ∃ g, On Tᶜ (perm g X) ∧ ψ X = d.av (perm g X) := by
  obtain ⟨e⟩ : Nonempty (Site ≃ ↥Tᶜ) := Cardinal.eq.1 (Cardinal.mk_compl_of_infinite T (d.countable.le_aleph0.trans_lt Cardinal.aleph0_lt_mk)).symm
  have H (ι : Type) [Finite ι] (X : Ω.Sub ι) : ∃ Y, ∀ᶠ S in Site.large, ∀ g : Perm Site, (∀ s ∈ S, g s = e s) → Y = perm g X ∧ On Tᶜ Y := by
    obtain ⟨S, c, o⟩ := exists_on X
    obtain ⟨g, h⟩ := Site.exists_extend c (Subtype.val_injective.comp e.injective).injOn
    exact ⟨perm g X, (Site.eventually_subset c).mono fun _ l f k => ⟨On.congr o fun s m => (h s m).trans (k s (l m)).symm,
      on_perm.2 (On.mono o fun s m => Set.mem_preimage.2 (h s m ▸ (e s).2))⟩⟩
  choose F H using H
  have ex {p : Perm Site → Prop} (h : ∀ᶠ S in Site.large, ∀ g : Perm Site, (∀ s ∈ S, g s = e s) → p g) : ∃ g, p g :=
    let ⟨S, c, h⟩ := Site.exists_large h
    (Site.exists_extend c (Subtype.val_injective.comp e.injective).injOn).imp h
  have ex' {p : Prop} h : p := (ex (p := fun _ => p) h).choose_spec
  refine ⟨d.av.compEmb ⟨.mk' (F _) (fun X Y => ex' ?_) (fun f X => ex' ?_) fun f X => ex' ?_, fun X => ?_⟩
    fun _ _ X => (ex (H _ X)).choose_spec.2, fun X => (ex (H _ X)).imp fun g h => by rw [← h.1]; exact ⟨h.2, rfl⟩⟩
  · filter_upwards [H _ X, H _ Y, H _ (X ⊓ Y)] with S a b c g h; simp [(a g h).1, (b g h).1, (c g h).1]
  · filter_upwards [H _ X, H _ (X.map f)] with S a b g h; simp [(a g h).1, (b g h).1]
  · filter_upwards [H _ X, H _ (X.comap f)] with S a b g h; simp [(a g h).1, (b g h).1]
  · exact (congrArg rk (ex (H _ X)).choose_spec.1).trans (Emb.rk_eq ..)

def emb : Emb Ω L := d.exists_emb.choose

theorem emb_eq {g} (h : On Tᶜ (perm g X)) : ∃ f, d.emb X = perm f (d.av (perm g X)) := by
  obtain ⟨f, o, e⟩ := d.exists_emb.choose_spec X
  simpa [perm_mul, emb, e] using d.copy (g := f * g⁻¹) h (by simpa [perm_mul] using o)

theorem emb_off (h : On Tᶜ X) : ∃ f, d.emb X = perm f (d.av X) := by simpa using d.emb_eq (g := 1) (X := X) (by simpa using h)

theorem emb_perm (g) (X : Ω.Sub ι) : ∃ f, d.emb (perm g X) = perm f (d.emb X) := by
  obtain ⟨f, o, e⟩ := d.exists_emb.choose_spec X
  simpa [perm_mul, emb, e] using d.emb_eq (g := f * g⁻¹) (X := perm g X) (by simpa [perm_mul] using o)

theorem emb_base (X : L.Sub ι) : ∃ f, d.emb (j X) = perm f X := by
  obtain ⟨f, o, e⟩ := d.exists_emb.choose_spec (j X)
  rw [← j.map_perm] at o e; exact ⟨f, e.trans (d.directImage_base (j.on_iff.1 o))⟩

def constants : SubField Ω := ⟨Neutral.preimage d.emb.toHom, closed_neutral.preimage d.emb, fun g X h => by
  obtain ⟨f, e⟩ := d.emb_perm g X; simpa [e] using h⟩

theorem constants_base {X : L.Sub ι} : d.constants (j X) ↔ Neutral X := by obtain ⟨f, e⟩ := d.emb_base X; simp [constants, e]
theorem constants_off (h : On Tᶜ X) : d.constants X ↔ Neutral (d.av X) := by obtain ⟨f, e⟩ := d.emb_off h; simp [constants, e]

private theorem same {X Y : L.Sub ι} (h : ∃ f, Y = perm f X) : (Bdl Y ↔ Bdl X) ∧ (Bdl X → ht Y = ht X) ∧ ∀ D, vol D Y = vol D X := by
  obtain ⟨f, rfl⟩ := h; exact ⟨subbundle_perm_iff f, ht_perm f, fun D => vol_perm f D X⟩

theorem exists_degrees [Complete Ω] (gen : j.range ⊔ d.constants = ⊤) : ∃ (_ : Degrees Ω) (_ : Invariant Ω) (φ : Ext L Ω), φ.toEmb = j.toEmb ∧
    φ.Keeps ∧ Function.Surjective φ.div ∧ d.constants.toClass ≤ Neutral ∧
    ∀ {ι : Type} [Finite ι] {X : Ω.Sub ι}, On Tᶜ X → (Bdl (j (d.av X)) ↔ Bdl X) ∧ (Bdl X → ∀ D, deg D (j (d.av X)) = deg D X) := by
  have base {ι : Type} [Finite ι] (X : L.Sub ι) :
      (Bdl (d.emb (j X)) ↔ Bdl X) ∧ (Bdl X → ht (d.emb (j X)) = ht X) ∧ ∀ D, vol D (d.emb (j X)) = vol D X := same (d.emb_base X)
  let _ := induced d.emb fun ι _ X => by
    have : (j.range ⊔ d.constants).toClass ≤ (Bdl.preimage d.emb.toHom).closure := by
      rw [sup_eq_iSup, SubField.iSup_toClass]
      refine (Class.closed_closure _).closure_le.2 (iSup_le ?_)
      rintro (_ | _) _ _ _ h
      · exact Class.le_closure _ h.1
      · obtain ⟨Y, -, rfl⟩ := h
        exact map_mem_closure (f := fun X => j X) j.continuous (Degrees.dense Y) fun Z z => (base Z).1.2 z
    exact (gen ▸ this) trivial
  have i : Invariant Ω := ⟨fun g X => (same (d.emb_perm g X)).1.2, fun g X => (same (d.emb_perm g X)).2.1, fun g D X => (same (d.emb_perm g X)).2.2 D⟩
  let φ : Ext L Ω := ⟨j.toEmb, (base _).1, (base _).2.1, .id, fun _ _ => rfl, fun _ => rfl, fun D X => (base X).2.2 D, j.map_perm⟩
  have k : φ.Keeps := fun ι _ D w a m R' R _ h Z z => by
    obtain ⟨g, e⟩ := d.emb_base (R'.prod R)
    simp only [Lax.map_prod, prod_inj] at e
    have := h (perm g⁻¹ (d.emb Z)) ((subbundle_perm_iff _).2 z)
    rwa [deg_perm (L := L) _ _ z, ← (perm g).excess_hom_eq _ R, ← (perm g).excess_hom_eq R', perm_perm_inv, ← e.1, ← e.2, Emb.excess_hom_eq, Emb.excess_hom_eq, Emb.rk_eq, Emb.rk_eq] at this
  refine ⟨_, i, φ, rfl, k, Function.surjective_id, fun _ _ _ h => h, fun o => ?_⟩
  obtain ⟨p, q, r⟩ := same (d.emb_off o)
  exact ⟨φ.bdl_iff.trans p.symm, fun b D => (φ.deg_eq D (p.1 b)).trans (congrArg₂ (· - ·) (r D) (q (p.1 b))).symm⟩

end Descent
end GaussianFoundations.Roots
end
end

-- LargeExtensions/Roots/DirectImage.lean
section
noncomputable section
namespace GaussianFoundations.Roots
open Lin.Sub Galois MeasureTheory Topology Set
open Filter hiding map comap
variable {L Ω : Lin} [World L] [Tensor Ω] {ι G : Type} [Finite ι] {T : Set Site} {X : Ω.Sub ι} [MeasurableSpace G] {u : Label Ω G}

theorem exists_measure (h : u.Inv X) : ∃ ν : Measure G, ∀ V, MeasurableSet V → ν V = .ofReal (rk (X ⊓ (u V).pow ι)) := by
  refine ⟨.ofMeasurable (fun V _ => .ofReal (rk (X ⊓ (u V).pow ι))) (by simp) fun W w d => ?_, Measure.ofMeasurable_apply⟩
  have m n : MeasurableSet (⋃ i < n, W i) := .iUnion fun i => .iUnion fun _ => w i
  have t := u.tendsto m (.iUnion w) fun t => by
    by_cases h : ∃ i, t ∈ W i
    · obtain ⟨i, h⟩ := h; filter_upwards [eventually_gt_atTop i]; simp; grind
    · simp_all
  refine tendsto_nhds_unique ((ENNReal.tendsto_ofReal ((Continuous.tendsto (f := fun Q => rk (X ⊓ pow ι Q)) (by (have mathRule0 := @GaussianFoundations.continuous_rk.{0}; (have mathRule0 := @GaussianFoundations.Lin.Sub.continuous_powSub; fun_prop))) _).comp t)).congr
    fun n => ?_) (ENNReal.tendsto_nat_tsum _)
  induction n with
  | zero => simp
  | succ n ih =>
    have d : Disjoint (⋃ i < n, W i) (W n) := by simpa using fun i (l : i < n) => d l.ne
    rw [Finset.sum_range_succ, ← ih]
    simp only [Function.comp]
    rw [← ENNReal.ofReal_add (rk_nonneg _) (rk_nonneg _), ← rk_sup_add_inf, biUnion_lt_succ, (h _ (m n)).inf_union (m n) (w n) d,
      ← inf_inf_distrib_left, ← pow_inf, ← u.inter (m n) (w n), d.inter_eq]
    simp

variable [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G] {ρ : Action G Ω}

open scoped Pointwise
theorem rk_inf_event [SecondCountableTopology G] (n : ρ.Normal u) (f : ρ.fixed X) (h : u.Inv X) {V} (v : MeasurableSet V) :
    rk (X ⊓ (u V).pow ι) = rk (u V) * rk X := by
  have k {ι : Type} [Finite ι] {X : Ω.Sub ι} (f : ρ.fixed X) (h : u.Inv X) : ∃ ν : Measure G, IsFiniteMeasure ν ∧ ν.IsMulRightInvariant ∧
      ∀ V, MeasurableSet V → ν V = .ofReal (rk (X ⊓ (u V).pow ι)) :=
    (exists_measure h).imp fun ν e => ⟨⟨by simp [e]⟩, ⟨fun g => Measure.ext fun V v => by
      rw [Measure.map_apply (by fun_prop) v, e _ v, e _ (measurable_mul_const g v), ← (ρ g⁻¹).rk_eq (X ⊓ (u V).pow ι)]
      simp [n _ _ v, ρ.fixed_apply.1 f]⟩, e⟩
  obtain ⟨ν, _, _, e⟩ := k f h
  obtain ⟨μ, _, _, e'⟩ := k (X := (⊤ : Ω.Sub Unit)) (by simp) (by simp)
  have := congrArg (·.real V⁻¹) (measure_eq_div_smul ν.inv μ.inv (s := univ) (by simp [e']) (by simp))
  simpa [Measure.real, e, e', v, mul_comm] using this

variable [CompactSpace G]

theorem eq_bot_of_translates {O : Set G} {R : Ω.Sub Unit} {a} (o : IsOpen O) (m : a ∈ O) (h : ∀ t, R ≤ u ((· * t⁻¹) ⁻¹' Oᶜ)) : R = ⊥ := by
  obtain ⟨V, -, l, h⟩ := isCompact_univ.induction_on (p := fun s => ∃ V, MeasurableSet V ∧ s ⊆ V ∧ R ≤ u Vᶜ) ⟨∅, by simp⟩
    (fun _ _ l ⟨V, v, k, h⟩ => ⟨V, v, l.trans k, h⟩)
    (fun _ _ ⟨V, v, k, h⟩ ⟨W, w, k', h'⟩ => ⟨_, v.union w, union_subset_union k k', by simp [u.inter v.compl w.compl, h, h']⟩)
    fun x _ => ⟨_, mem_nhdsWithin_of_mem_nhds ((o.preimage (continuous_mul_const _)).mem_nhds (by simpa using m)), _,
      measurable_mul_const _ o.measurableSet, subset_rfl, h (a⁻¹ * x)⟩
  simpa [univ_subset_iff.1 l] using h

variable [Complete Ω] (ρ) (o : u.In (On T))
include o

omit [IsTopologicalGroup G] [Complete Ω] in
theorem hasImage (x : On Tᶜ X) : u.HasIntegral (ρ · X) (u.integral (ρ · X)) :=
  Label.hasIntegral_of_continuous (ρ.continuous X) o fun g => (ρ g).on x

def image : PartialRankEmbedding (On Tᶜ : Class Ω) Ω where
  toFun X := u.integral (ρ · X)
  map_inf x y := by simpa using ((hasImage ρ o x).inf (hasImage ρ o y)).eq
  map_map f _ x := by simpa using ((hasImage ρ o x).map f).eq
  map_comap f _ x := by simpa using ((hasImage ρ o x).comap f).eq
  rk_eq x := by simpa using (hasImage ρ o x).rk_eq

variable {ρ} [SecondCountableTopology G] (n : ρ.Normal u)

def mean [Degrees Ω] (k : u.In Neutral) (h : ∀ {ι : Type} [Finite ι] {X : Ω.Sub ι}, On Tᶜ X → Bdl X →
    Bdl (u.integral (ρ · X)) ∧ ∀ D, deg D (u.integral (ρ · X)) = deg D X) : Mean ρ.fixed.toClass T where
  I := {V : Set G // MeasurableSet V}
  cut V := ⟨u V, u V.1ᶜ, u.isCompl V.2, k _, k _⟩
  on_cut _ := o _
  on_cut' _ := o _
  even f s V := rk_inf_event n f (Label.inv_iff.2 fun V v => s ⟨V, v⟩) V.2
  small := (𝓝 1).smallSets.comap Subtype.val
  pos := frequently_comap.2 <| frequently_smallSets.2 fun O m => ⟨_, interior_subset, ⟨_, measurableSet_interior⟩, rfl,
    (rk_nonneg _).lt_of_ne' fun e => by
      have t := (u.isCompl (measurableSet_interior (s := O))).sup_eq_top
      rw [show u (interior O) = ⊥ from rk_eq_zero.1 e, bot_sup_eq] at t
      simpa using congrArg rk (eq_bot_of_translates (u := u) (R := ⊤) isOpen_interior (mem_interior_iff_mem_nhds.2 m) fun g => by
        rw [← n g _ measurableSet_interior.compl, t, Lax.map_top])⟩
  av := image ρ o
  mem := n.fixed_integral o
  on x l s := (hasImage ρ o x).mem (On.closed _) (o.subset l) fun g => (ρ g).on s
  bdl x b := (h x b).1
  deg_eq D x b := (h x b).2 D
  splits x V := Label.inv_iff.1 (hasImage ρ o x).inv V V.2
  near {ι _ X} x ε p := by
    have := (((ρ.continuous X).dist continuous_const).tendsto' 1 0 (by simp; rfl)).eventually_le_const p
    filter_upwards [(eventually_smallSets_forall.2 this).comap Subtype.val] with V v
    refine ((hasImage ρ o x).dist_inf_event (Label.hasIntegral_on o x) V.2).trans_le ((le_abs_self _).trans ?_)
    rw [u.rk_eq V.2, mul_comm]
    exact norm_setIntegral_le_of_norm_le_const (E := ℝ) (by simp) (by simpa using v)

variable {j : SitedFieldEmbedding L Ω} (f : ρ.fixed = j.range) (c : T.Countable) {N : SubField Ω} (m : u.In N.toClass) (gen : j.range ⊔ N = ⊤)
  (h : ∀ {ι : Type} [Finite ι] {X : Ω.Sub ι}, N X → On Tᶜ X → ∃ Y, Neutral Y ∧ j Y = u.integral (ρ · X))
include n f c gen h

theorem exists_degrees : ∃ (_ : Degrees Ω) (_ : Invariant Ω) (φ : Ext L Ω), φ.toEmb = j.toEmb ∧ φ.Keeps ∧ Function.Surjective φ.div ∧
    N.toClass ≤ Neutral ∧ ∀ (g : Equiv.Perm Site) {ι : Type} [Finite ι] {X : Ω.Sub ι}, On (g '' T)ᶜ X →
      letI Y := (u.image (perm g)).integral (ρ · X)
      (Bdl Y ↔ Bdl X) ∧ (Bdl X → ∀ D, deg D Y = deg D X) := by
  have r ⦃ι : Type⦄ [Finite ι] ⦃X : Ω.Sub ι⦄ (x : On Tᶜ X) : (j.toPartialRankEmbedding ⊤).range (image ρ o X) := f.le (n.fixed_integral o x)
  let av := (j.toPartialRankEmbedding ⊤).symm.comp (image ρ o) r
  have e {ι : Type} [Finite ι] {X : Ω.Sub ι} (x : On Tᶜ X) : j (av X) = u.integral (ρ · X) := (j.toPartialRankEmbedding ⊤).apply_symm_apply (r x)
  let d : Descent j T := ⟨c, av, fun {_ _ X} x => j.eq_iff.1 <| (e (j.on x)).trans <|
      (hasImage ρ o (j.on x)).unique (Label.hasIntegral_on o (j.on x)) (ρ.fixed_apply.1 (f.ge (j.range_self X))),
    fun {_ _ X g} k x => j.eq_iff.1 <| by
      rw [e (on_perm.2 (On.mono x fun s a b => a (g.injective (k _ b) ▸ b))), j.map_perm, e x, ← ((hasImage ρ o x).copy g).eq, o.fixed k]; simp⟩
  have l : N ≤ d.constants := fun ι _ X x => by
    obtain ⟨g, p⟩ := exists_on_compl c X
    obtain ⟨Y, y, q⟩ := h (N.perm_mem g x) p
    exact (SubField.perm_iff g).1 ((d.constants_off p).2 (j.eq_iff.1 (q.trans (e p).symm) ▸ y))
  obtain ⟨_, i, φ, q, k, b, l', same⟩ := d.exists_degrees (top_unique (gen ▸ sup_le_sup_left l _))
  refine ⟨_, i, φ, q, k, b, le_trans l l', fun g ι _ X x => ?_⟩
  obtain ⟨X, rfl⟩ : ∃ Y, perm g Y = X := ⟨_, perm_perm_inv g X⟩
  rw [← g.image_compl, on_image_perm] at x
  have := ((hasImage ρ o x).copy g).eq
  obtain ⟨s, t⟩ := e x ▸ same x
  simp +contextual [this, deg_perm, s, t]

include m in
theorem exists_rules : ∃ (_ : Degrees Ω) (_ : Invariant Ω) (φ : Ext L Ω), φ.toEmb = j.toEmb ∧ φ.Keeps ∧ N.toClass ≤ Neutral ∧
    ∀ {ι κ : Type} [Finite ι] [Finite κ] (D E) {S} {X' X : Ω.Sub ι} {Y' Y : Ω.Sub κ},
      On S X' → On S X → On Sᶜ Y' → On Sᶜ Y → IsSubbundlePair X' X → IsSubbundlePair Y' Y → Rules D E X' X Y' Y := by
  obtain ⟨_, i, φ, q, k, s, l, same⟩ := exists_degrees o n f c gen h
  have b : Base j.range.toClass := by convert base_range φ k s; simp [q]
  refine ⟨_, i, φ, q, k, l, fun D E => (f ▸ b).rules_of_mean (fun A a => ?_) D E⟩
  obtain ⟨g, p⟩ := Site.exists_disjoint c a
  exact ⟨_, c.image g, p, ⟨mean (o.copy g) (n.copy g) (fun V => l (m.perm_mem g V)) fun x y => ⟨(same g x).1.2 y, (same g x).2 y⟩⟩⟩

end GaussianFoundations.Roots
end
end

-- LargeExtensions/Roots/AlgebraicallyClosed.lean
section
noncomputable section
namespace GaussianFoundations.Roots
open Lin.Sub Galois Set
variable {L Ω : Lin} [World L] [Tensor Ω] [Complete Ω] {ι G : Type} [Finite ι] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] {T : Set Site} {j : SitedFieldEmbedding L Ω} {N : SubField Ω}

def neutralSubfield (L : Lin) [World L] : SubField L := ⟨Neutral, closed_neutral, fun g _ => (neutral_perm g).2⟩

theorem rich_neutrals_of_hasSwaps (s : (Neutral : Class L).HasSwaps) : (neutralSubfield L).Rich := .of_hasSwaps (k := neutralSubfield L) World.exists_packing s le_rfl

variable (E : GalExt ((neutralSubfield L).image j) N G)

theorem rk_inf_conjugate [MeasurableSpace G] [BorelSpace G] {u} (n : E.NormalBasis u T) (f : E.NormalFacts u T) {Y : L.Sub Unit}
    {B : Ω.Sub Unit} (y : Bdl Y) (oY : On Tᶜ Y) (m : N B) (oB : On Tᶜ B) (a b : G) : rk (j Y ⊓ E b B) ≤ rk (j Y ⊓ E a B) := by
  have on {B : Ω.Sub Unit} {S} (m : N B) (o : On S B) t : On S (E t B) :=
    let ⟨R, l, c, h⟩ := o; ⟨R, l, c, fun g k => by rw [← (E t).map_perm g m, h g k]⟩
  have im {B : Ω.Sub Unit} (m : N B) (o : On Tᶜ B) : ∃ C, Neutral C ∧ u.HasIntegral (E · B) (j C) :=
    let ⟨C, c, h⟩ := f.direct_image m o
    ⟨C, c, (Label.hasIntegral_of_continuous (E.continuous m) n.on (on m o)).1, h.symm⟩
  have level {B : Ω.Sub Unit} (m : N B) (o : On Tᶜ B) {p q} (p0 : 0 ≤ p) (l : p < q) (q1 : q ≤ 1) :
      ∃ s ∈ Ioo p q, ∃ Z, Bdl Z ∧ j Z = u {t | s < rk (j Y ⊓ E t B)} := by
    obtain ⟨C, c, h⟩ := im m o
    obtain ⟨R, r, oY', oB'⟩ := Site.exists_large ((eventually_on Y).and (eventually_on B))
    exact exists_finiteHeight_event (R := Tᶜ ∩ R) (by simpa using (Label.hasIntegral_on n.on (j.on oY)).inf h) (Bdl.inf y c.1) n.countable
      (r.mono inter_subset_right) (by grind) n.on (fun t => (On _).inf (j.on (On.inter oY oY')) (on m (On.inter o oB') t)) p0 l q1
  let r t := rk (j Y ⊓ E t B)
  have cr : Continuous r := by have := E.continuous m; (have mathRule0 := @GaussianFoundations.continuous_rk.{0}; fun_prop)
  change r b ≤ r a
  refine le_of_forall_pos_le_add fun ε p => not_lt.1 fun l => ?_
  have a0 : 0 ≤ r a := rk_nonneg _; have b1 : r b ≤ 1 := rk_le_one _
  obtain ⟨s, hs, Z, z, eZ⟩ := level m oB (p := r a + ε) (by positivity) l b1
  choose s' hs' Z' z' eZ' using fun g : G => level (E.mem g⁻¹ m) (on m oB _) a0 (q := r a + ε / 2) (by linarith) (by linarith)
  simp only [← E.mul_apply _ _ m] at eZ'
  let O g := {x : G | dist (E (g⁻¹ * x) B) B < ε / 2}
  have op g : IsOpen (O g) := isOpen_lt (((E.continuous m).comp (continuous_const_mul _)).dist continuous_const) continuous_const
  obtain ⟨F, cover⟩ := isCompact_univ.elim_finite_subcover O op fun g _ => mem_iUnion.2 ⟨g, by simpa [O, E.one_apply m]⟩
  obtain ⟨π, d⟩ := Site.exists_disjoint n.countable n.countable
  have off V : On Tᶜ (perm π (u V)) := On.compl (On.image (n.on V) π) d
  have i V V' : Indep (u V) (u.image (perm π) V') := ⟨T, n.on V, off V'⟩
  have cocycle {V} (v : MeasurableSet V) : ∃ C, Neutral C ∧ j C = u.prod _ i {p | p.2 * p.1⁻¹ ∈ V} :=
    (im (N.perm_mem π (n.mem V)) (off V)).imp fun C h => ⟨h.1, h.2.unique (u.hasIntegral_prod _ i (v.preimage (by fun_prop))) fun t => by
      rw [(E t).map_perm _ (n.mem V), n.normal t v]; rfl⟩
  have fst := u.prod_fst _ i (m := measurable_fst); have snd := u.prod_snd _ i (m := measurable_snd)
  generalize u.prod _ i = w at cocycle fst snd
  have mO g : MeasurableSet {p : G × G | p.2 * p.1⁻¹ ∈ O g} := (op g).measurableSet.preimage (by fun_prop)
  have cuts g : ∃ c : Cut L, j c.E = w {p | p.2 * p.1⁻¹ ∈ O g} ∧ j c.E' = w {p | p.2 * p.1⁻¹ ∈ O g}ᶜ := by
    obtain ⟨C, c, e⟩ := cocycle (op g).measurableSet; obtain ⟨C', c', e'⟩ := cocycle (op g).measurableSet.compl
    have h : IsCompl (j C) (j C') := e ▸ e' ▸ w.isCompl (mO g)
    exact ⟨⟨C, C', .of_eq (j.eq_iff.1 (by simp [h.inf_eq_bot])) (j.eq_iff.1 (by simp [h.sup_eq_top])), c, c'⟩, e, e'⟩
  choose c e e' using cuts
  have splits g {X : L.Sub Unit} {W} (h : j X = w W) : (c g).Splits X := j.le_iff.1 <| by
    simpa only [Cut.part, Cut.symm, Hom.map_sup, Hom.map_inf, Lax.map_pow, e, e', h] using Label.inv_iff.1 (w.in_inv W) _ (mO g)
  have none {R : L.Sub Unit} {V x} (k : Neutral R) (v : IsOpen V) (h : x ∈ V) (l : j R ≤ u Vᶜ) : R = ⊥ := by
    have k := E.fixed_iff.1 (⟨R, k, rfl⟩ : (neutralSubfield L).image j (j R))
    refine j.eq_iff.1 ((eq_bot_of_translates (u := u) v h fun t => ?_).trans j.map_bot.symm)
    rw [← n.normal t v.measurableSet.compl, ← k.2 t]; exact (E t).mono k.1 (n.mem _) l
  have v : IsOpen {t | s < r t} := isOpen_lt continuous_const cr
  have v' g : MeasurableSet {t | s' g < r (g⁻¹ * t)} := measurableSet_lt measurable_const (by fun_prop)
  have wZ : j Z = w (Prod.fst ⁻¹' {t | s < r t}) := by rw [eZ, ← fst]; exact w.map_apply v.measurableSet
  obtain ⟨g, R, k, l, ne⟩ := exists_neutral_le (T := T) (c := c) (F := F) (Y := fun g => perm π (Z' g)) z
    (fun h => by
      have t := (u.isCompl v.measurableSet).sup_eq_top
      rw [← eZ, h] at t
      simpa using congrArg rk (none Neutral.top v (x := b) hs.2 (by simpa using t)))
    (j.on_iff.1 (eZ ▸ n.on _)) (by simpa using z') (fun g => j.on_iff.1 (by rw [j.map_perm, eZ']; exact off _)) (splits · wZ)
    (fun g k => splits g (e' k))
    (by
      have h (F : Finset G) : j (F.inf fun g => (c g).E') = w (⋂ g ∈ F, {p | p.2 * p.1⁻¹ ∈ O g}ᶜ) := by
        classical induction F using Finset.induction with
        | empty => simp
        | insert g F _ ih =>
          rw [Finset.inf_insert, j.map_inf, ih, e', Finset.set_biInter_insert, w.inter (mO g).compl (F.measurableSet_biInter fun g _ => (mO g).compl)]
      rw [← j.eq_iff, h, j.map_bot, ← w.empty]; congr 1; ext p; simpa using cover (mem_univ _))
    fun g => j.le_iff.1 <| by
      rw [Cut.part, pow_unit, j.map_inf, wZ, e, ← w.inter (measurable_fst v.measurableSet) (mO g), j.map_perm, eZ', ← u.image_apply, ← snd, w.map_apply (v' g)]
      refine w.mono (measurable_snd (v' g)) fun ⟨t, x⟩ ⟨(h : s < r t), (k : dist _ B < ε / 2)⟩ => show s' g < r (g⁻¹ * x) from ?_
      rw [← (E t).dist_eq (E.mem _ m) m, ← E.mul_apply _ _ m, mul_assoc, inv_mul_cancel_right] at k
      have := neg_le_of_abs_le ((abs_rk_sub_le ..).trans (dist_inf_inf (j Y) (E (g⁻¹ * x) B) (j Y) (E t B)))
      rw [dist_self] at this; simp only [r] at *; linarith [hs.1, (hs' g).2]
  have o : IsOpen {t | r (g⁻¹ * t) < s' g} := isOpen_lt (by fun_prop) continuous_const
  refine ne ((perm π⁻¹).eq_iff.1 ((none ((neutral_perm π⁻¹).2 k) o (x := g * a) (by simpa using (hs' g).1) ?_).trans (by simp)))
  exact (j.mono ((perm π⁻¹).mono l)).trans (by rw [perm_inv_perm, eZ']; exact u.mono o.measurableSet.compl fun _ h => lt_asymm (α := ℝ) h)

theorem fixed_of_mem [Theory] [T2Space G] (s : (Neutral : Class L).HasSwaps) {X : L.Sub ι} (m : N (j X)) (g) : E g (j X) = j X := by
  borelize G
  have unit {X : L.Sub Unit} (m : N (j X)) : j X ≤ E g (j X) := by
    have := le_of_le_on_bundle (F := fun Y => rk (j Y ⊓ E 1 (j X))) (G := fun Y => rk (j Y ⊓ E g (j X))) (fun Y y => by
      obtain ⟨R, c, o, o'⟩ := Site.exists_large ((eventually_on Y).and (eventually_on (j X)))
      obtain ⟨u, T, d, n⟩ := (Theory.out Ω).exists_normal E ((rich_neutrals_of_hasSwaps s).image j) c
      exact rk_inf_conjugate E n ((Theory.out Ω).normalFacts ((rich_neutrals_of_hasSwaps s).image j) n) y (On.compl o d.symm) m (On.compl o' d.symm) ..)
      (by (have mathRule0 := @GaussianFoundations.continuous_rk.{0}; (have mathRule0 := @GaussianFoundations.Emb.continuous; fun_prop))) (by (have mathRule0 := @GaussianFoundations.continuous_rk.{0}; (have mathRule0 := @GaussianFoundations.Emb.continuous; fun_prop))) X
    exact inf_eq_left.1 (eq_of_le_of_rk_le inf_le_left (by simpa [E.one_apply m] using this))
  cases isEmpty_or_nonempty ι
  · apply GaussianFoundations.Lin.Sub.ext; intro x; simp [Subsingleton.elim x 0]
  obtain ⟨R, c, o, o'⟩ := Site.exists_large ((eventually_on (j X)).and (eventually_on (E g (j X))))
  obtain ⟨Φ, p, b, h, off⟩ := exists_fresh_packing L ι c
  obtain ⟨k, e⟩ := E.fixed_iff.1 (⟨Φ, ⟨b, h⟩, rfl⟩ : (neutralSubfield L).image j (j Φ))
  have p := p.hom j.toHom
  refine (eq_of_le_of_rk_le ((p.packs.pack_le_iff (Indep.base ⟨R, o, j.on off⟩) (Indep.base ⟨R, o', j.on off⟩) p.base_ne_bot).1 ?_) ((E g).rk_eq m).le).symm
  have := unit (X := pack Φ X) (by rw [Hom.map_pack]; exact N.pack k m)
  rwa [Hom.map_pack, pack, (E g).map_map _ (N.inf k (N.comap m)), (E g).map_inf k (N.comap m), (E g).map_comap _ m, e] at this

end GaussianFoundations.Roots
end
end

-- LargeExtensions/Roots/Main.lean
section
noncomputable section
namespace GaussianFoundations.Roots
open Lin.Sub Galois
variable {L Ω Ω' : Lin} [World L] [Tensor Ω] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  {K N : SubField Ω}

theorem hasSwaps_of_swaps {P : Class Ω} (h : K.Swaps ⊤) (l : K.toClass ≤ P) : P.HasSwaps := fun g R c f ι _ X ε p => by
  obtain ⟨Θ, m, o, k, d⟩ := h g R c f (X := X) trivial ε p
  have top : packBase Θ = ⊤ := eq_of_le_of_rk_le le_top (by simp [k.rk_base])
  obtain ⟨θ, e, -⟩ := (Limit.carries_iff (G := Θ) (X := (⊤ : Ω.Sub Unit)) (Y := ⊤)).1
    ⟨by simp [k.packs.map_fst, top], k.target, k.functional, k.injective, rfl⟩
  exact ⟨θ, Θ, _, l m, o, e, fun x => by simp [mem_turn, e, ← funext_iff], d⟩

variable [Complete Ω] [Theory]

theorem exists_compositum [Tensor Ω'] [Complete Ω'] (E : GalExt K N G) (r : K.Rich) (σ : PartialFieldEmb N Ω') (F : SubField Ω')
    (h : ∀ (ι : Type) [Finite ι] (X : Ω.Sub ι), K X → F (σ X)) : ∃ (H : Subgroup (Unit → G)) (E' : GalExt F (F ⊔ σ.range) H),
      IsClosed (H : Set (Unit → G)) ∧ ∀ {ι : Type} [Finite ι] (h : H) (i) {X : Ω.Sub ι}, N X → E' h (σ X) = σ (E (h.1 i) X) := by
  have := (Theory.out Ω).compositum (I := Unit) (fun _ => E) (fun _ => σ) F (fun _ => r) fun _ => h
  rwa [iSup_const] at this

variable [SecondCountableTopology G] {j : SitedFieldEmbedding L Ω} (E : GalExt ((neutralSubfield L).image j) N G) (s : (Neutral : Class L).HasSwaps)
include s

section
variable (closed : ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, N (j X) → ∀ g, E g (j X) = j X)
include closed

theorem exists_action : letI M := j.range ⊔ N
    ∃ ρ : Action G M.lin, ρ.fixed = j.range.preimage M.incl ∧
      ∀ {ι : Type} [Finite ι] (g) {X : M.lin.Sub ι}, N (M.incl X) → M.incl (ρ g X) = E g (M.incl X) := by
  have r := (rich_neutrals_of_hasSwaps s).image j
  have := exists_compositum E r ((SitedFieldEmbedding.id Ω).toPartialFieldEmb N) j.range fun _ _ _ ⟨X, _, e⟩ => ⟨X, trivial, e⟩
  rw [show ((SitedFieldEmbedding.id Ω).toPartialFieldEmb N).range = N by apply SubField.ext; intro _ _ _; simp [PartialFieldEmb.range_apply]] at this
  obtain ⟨H, E', c, e⟩ := this
  let f : G →* Unit → G := Pi.constMonoidHom Unit G
  have cf : Continuous f := continuous_pi fun _ => continuous_id
  have all g : g ∈ H.comap f := ((Theory.out Ω).facts E r).subgroup (c.preimage cf) fun ι _ X x h => by
    obtain ⟨Y, -, rfl⟩ := E'.fixed_iff.2 ⟨SubField.sup_right x, fun k => (e k () x).trans (h _ k.2)⟩
    exact closed x g
  refine ⟨E'.action.comp (f.codRestrict H all) (cf.subtype_mk _), ?_, fun g X x => (E'.incl_action ..).trans (e _ () x)⟩
  rw [← E'.fixed_action]; apply SubField.ext; intro _ _ _
  simp only [Action.fixed_apply]
  exact ⟨fun h k => h (k.1 ()), fun h _ => h _⟩

theorem exists_extension_of_compositum_degrees (R : ∀ (M : Lin) [Sited M] [Degrees M], Ext L M → Prop)
    (H : ∀ {M : Lin} [Tensor M] [Complete M] [MeasurableSpace G] [BorelSpace G] {ρ : Action G M} {u : Label M G} {T} {i : SitedFieldEmbedding L M} {N : SubField M},
      u.In (On T) → ρ.Normal u → ρ.fixed = i.range → T.Countable → u.In N.toClass → i.range ⊔ N = ⊤ →
      (∀ {ι : Type} [Finite ι] {X : M.Sub ι}, N X → On Tᶜ X → ∃ Y, Neutral Y ∧ i Y = u.integral (ρ · X)) →
      ∃ (_ : Degrees M) (_ : Invariant M) (φ : Ext L M), φ.toEmb = i.toEmb ∧ R M φ ∧ N.toClass ≤ Neutral ∧
        ∀ {ι κ : Type} [Finite ι] [Finite κ] (D E) {S} {X' X : M.Sub ι} {Y' Y : M.Sub κ},
          On S X' → On S X → On Sᶜ Y' → On Sᶜ Y → IsSubbundlePair X' X → IsSubbundlePair Y' Y → Rules D E X' X Y' Y) :
    ∃ (L' : Lin) (_ : World L') (φ : Ext L L') (τ : PartialFieldEmb N L'), R L' φ ∧ (Neutral : Class L').HasSwaps ∧
    (∀ {ι : Type} [Finite ι] {X : Ω.Sub ι}, N X → Neutral (τ X)) ∧ ∀ {ι : Type} [Finite ι] (X : L.Sub ι), τ (j X) = φ X := by
  borelize G
  have r := (rich_neutrals_of_hasSwaps s).image j
  have := exists_action E s closed
  set M := j.range ⊔ N
  obtain ⟨ρ, fix, act⟩ := this
  obtain ⟨i, e⟩ := M.incl.exists_lift j fun _ _ X => M.range_incl.ge (SubField.sup_left (j.range_self X))
  have range : j.range.preimage M.incl = i.range := by apply SubField.ext; intro _ _ _; simp only [SubField.preimage_apply, SitedFieldEmbedding.range_apply, ← e, Emb.eq_iff]
  obtain ⟨u, T, -, n⟩ := (Theory.out Ω).exists_normal E r Set.countable_empty
  obtain ⟨u, rfl⟩ := Label.exists_image (u := u) M.incl.toEmb fun V => M.exists_incl (SubField.sup_right (n.mem V))
  have o : u.In (On T) := fun V => M.incl.on_iff.1 (n.on V)
  have gen : i.range ⊔ N.preimage M.incl = ⊤ := by
    have k {F : SubField Ω} (l : F ≤ M) : (F.preimage M.incl).image M.incl = F :=
      ((SubField.gc _).l_u_le F).antisymm fun _ _ X x => by obtain ⟨Y, rfl⟩ := M.exists_incl (l x); exact ⟨Y, x, rfl⟩
    rw [← SubField.preimage_image (F := _ ⊔ _) M.incl, (SubField.gc _).l_sup, ← range, k le_sup_left, k le_sup_right]
    exact top_unique fun _ _ X _ => M.incl_mem X
  obtain ⟨_, _, φ, q, keeps, l, rules⟩ := H (ρ := ρ) (N := N.preimage M.incl) o
    (fun g V v => M.incl.eq_iff.1 ((act g (n.mem V)).trans (n.normal g v))) (fix.trans range) n.countable n.mem gen fun x off => by
      obtain ⟨Y, y, h⟩ := ((Theory.out Ω).normalFacts r n).direct_image x (M.incl.on off)
      exact ⟨Y, y, M.incl.eq_iff.1 ((e Y).trans (h.trans (((hasImage ρ o off).image M.incl).congr (act · x)).eq))⟩
  let _ : World M.lin :=
    { exists_packing ι _ _ := let ⟨Φ, p, k⟩ := World.exists_packing (L := L) ι; ⟨φ Φ, p.hom φ.toHom, φ.neutral_iff.2 k⟩
      deg_tens D E _ _ _ x y p q := (rules D E x x y y (.refl p) (.refl q)).tens
      slopes_tens D E _ _ _ _ _ x' x y' y p' p q' q l l' := have h := rules D E x' x y' y ⟨p', p, l⟩ ⟨q', q, l'⟩; ⟨h.span, h.slopes⟩ }
  refine ⟨M.lin, inferInstance, φ, M.toLin.restrict le_sup_right, keeps, hasSwaps_of_swaps (K := (neutralSubfield L).image i) (ρ.swaps ?_ ?_) ?_,
    fun x => l (show N (M.incl (M.toLin _)) by rwa [SubField.incl_toLin (SubField.sup_right x)]), fun X => ?_⟩
  · exact (fix.trans range).ge.trans' ((SubField.gc i).monotone_l le_top)
  · exact fix.trans range ▸ (SubField.Swaps.of_hasSwaps (k := neutralSubfield L) s).image i
  · rintro ι _ _ ⟨X, x, rfl⟩; exact q ▸ φ.neutral_iff.2 x
  · rw [q, ← e]; exact SubField.toLin_incl _

end

include E in
theorem exists_extension_roots_neutral : ∃ (L' : Lin) (_ : World L') (φ : Ext L L') (τ : PartialFieldEmb N L'), φ.Keeps ∧ (Neutral : Class L').HasSwaps ∧
    (∀ {ι : Type} [Finite ι] {X : Ω.Sub ι}, N X → Neutral (τ X)) ∧ ∀ {ι : Type} [Finite ι] (X : L.Sub ι), τ (j X) = φ X :=
  exists_extension_of_compositum_degrees E s (fixed_of_mem E s) (fun _ _ _ φ => φ.Keeps) fun o n f c => exists_rules o n f c

omit s in
instance hasRoots : HasRoots where
  out {L Ω _ _ _ K N G _ _ _ _ _ _} E σ s r h := by
    obtain ⟨Ω', _, _, j, τ, e⟩ := ((Theory.out Ω).facts E r).extend σ
    obtain ⟨H, E', c, -⟩ := exists_compositum E r τ ((neutralSubfield L).image j) fun ι _ X x => ⟨σ X, h ι X x, (e x).symm⟩
    have : CompactSpace H := isCompact_iff_compactSpace.1 c.isCompact
    have : SecondCountableTopology H := TopologicalSpace.Subtype.secondCountableTopology (H : Set (Unit → G))
    obtain ⟨L', _, φ, t, k, s', n, q⟩ := exists_extension_roots_neutral E' s
    have m ⦃ι : Type⦄ [Finite ι] ⦃X : Ω.Sub ι⦄ (x : N X) : ((neutralSubfield L).image j ⊔ τ.range) (τ X) := SubField.sup_right ⟨X, x, rfl⟩
    exact ⟨L', _, φ, t.comp τ m, k, s', fun x => n (m x), fun x => by rw [PartialFieldEmb.comp_apply, e x, q]⟩

end GaussianFoundations.Roots
end
end

-- Integers/ConstantCocycles.lean
section
namespace GaussianFoundations.Integers
open Galois

theorem isClosure_constants [HasRoots] (L : Lin) [World L] [HasCopies L] : IsClosure (constants L) (constants L) := by
  have r := rich (L := L) le_rfl
  refine (isClosure_self r).2 fun G _ _ _ _ _ _ _ _ c S g m h => ?_
  obtain ⟨Ω, _, _, j, N, cl⟩ := exists_closure r
  have mc : (c.image j.toEmb).In ((constants L).image j).toClass := fun V => ⟨_, m V, rfl⟩
  replace r := r.image j
  obtain ⟨u, -, s⟩ := cl.exists_solution r.1 (h.image j) mc
  obtain ⟨H, _, _, _, _, _, ⟨E⟩⟩ := s.isGaloisExt h.countable h.disjoint r.1 mc
  obtain ⟨f, cont, inj, -⟩ := s.exists_injection h.countable h.disjoint r.1 mc E rfl
  have := (cont.isClosedEmbedding inj).secondCountableTopology
  obtain ⟨σ, inv⟩ := j.exists_inverse
  obtain ⟨L', _, φ, τ, keeps, swaps, n, e⟩ := HasRoots.out E (σ.restrict ((SubField.gc j).monotone_l le_top)) HasCopies.swaps r
    (by rintro ι _ _ ⟨X, x, rfl⟩; exact (congrArg (Neutral ·) (inv X)).mpr x)
  have mu := (Label.field_le (u := u)).1 (le_sup_right (a := (constants L).image j))
  obtain ⟨u', s, k⟩ := Twist.exists_solution φ keeps swaps τ (c' := c) s (fun V => E.le (mc V)) mu fun V => (e (mc V)).trans (φ.eq_iff.2 (inv _))
  exact ⟨u', fun V => k V (n (mu V)), s⟩

end GaussianFoundations.Integers
end

-- Integers/Rigidity/EmbeddingExtension.lean
section
namespace GaussianFoundations.Integers.Rigid
open Lin.Sub Galois GaussianFoundations.Flow
variable {L L' : Lin} [World L] [HasCopies L] [World L'] [Sheaves L'] [Places L'] {Θ : Theta L} {Z : Flow} {N : Cover Θ Z}

theorem exists_extension (R : Realisation N L') (τ : PartialFieldEmb Θ.field L) (const : ∀ (ι : Type) [Finite ι] (X : L.Sub ι), Neutral X → τ X = X)
    (mem : ∀ t, N.field (τ (Θ.A t))) : ∃ τ' : Embedding R.base R.curve, ∀ t, τ' (R.base.A t) = R.ext (τ (Θ.A (line.pos t))) :=
  exists_embedding (show R.base.C = R.curve.C from rfl) (fun t => R.alg (mem (line.pos t))) <| .of_pi fun n g K k => by
    have := R.ext.neBot_copies R.keeps R.swaps
    let X := pi fun j => perm (g j).1 (Θ.A (line.pos (g j).2))
    have m : Θ.field X := Θ.field.pi (by simp)
    have copy (X : L.Sub (Fin n × Unit)) : ∀ᶠ c : Copy L' L in R.ext.copies, rk (R.ext X ⊓ K) = rk (X ⊓ c K) := by
      filter_upwards [R.ext.eventually_dom K, R.ext.eventually_dom (R.ext X), R.ext.eventually_fix X] with c d d' e
      rw [← c.emb.rk_eq (c.dom.inf d' d), c.emb.map_inf d' d, e]
    obtain ⟨c, d, e, e'⟩ := ((R.ext.eventually_dom K).and ((copy X).and (copy (τ X)))).exists
    have neutral := c.neutral d (R.curve.C.neutral k)
    have m' := Θ.constants_le neutral
    rw [← const _ _ neutral, ← τ.map_inf m m', τ.rk_eq (Θ.field.inf m m'), ← e] at e'
    simpa [X, τ.map_perm, R.ext.map_perm, Realisation.base] using e'

end GaussianFoundations.Integers.Rigid
end

