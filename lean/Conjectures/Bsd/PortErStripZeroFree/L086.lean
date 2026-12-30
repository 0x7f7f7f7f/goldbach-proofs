import Conjectures.Bsd.PortErStripZeroFree.L018
import Conjectures.Bsd.PortErStripZeroFree.L035
import Conjectures.Bsd.PortErStripZeroFree.L044
import Conjectures.Bsd.PortErStripZeroFree.L045
import Conjectures.Bsd.PortErStripZeroFree.L070
import Conjectures.Bsd.PortErStripZeroFree.L078

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- Integers/GaloisExtensions/Ultrapower.lean
section
noncomputable section
namespace GaussianFoundations.Integers.Twist
open Lin.Sub Filter Topology Galois Criterion

structure Setting (L M : Lin) [World L] [Tensor M] [Complete M] (G : Type) [Group G] [TopologicalSpace G] where
  ρ : Action G M
  faithful : ρ.Faithful
  lie : NoSmallSubgroups G
  β : ℝ → SitedFieldEmbedding M M
  β_zero {ι : Type} [Finite ι] (X : M.Sub ι) : β 0 X = X
  β_β {ι : Type} [Finite ι] (s t) (X : M.Sub ι) : β t (β s X) = β (s + t) X
  comm {ι : Type} [Finite ι] (t g) (X : M.Sub ι) : ρ g (β t X) = β t (ρ g X)
  e : PartialFieldEmb ρ.fixed L
  swaps : (Neutral : Class L).HasSwaps
  const : constants L ≤ e.range
  β_const {ι : Type} [Finite ι] (t) {X : M.Sub ι} : ρ.fixed X → Neutral (e X) → β t X = X
  generated (F : SubField M) : (∀ {ι : Type} [Finite ι] (X : M.Sub ι) (C),
    (ρ.fixed X ∧ ∀ t, Bdl (e (β t X)) ∧ ht (e (β t X)) ≤ C * Real.exp t) → F X) → ρ.fixed ≤ F

variable {L M M' Ω : Lin} [World L] [Tensor M] [Tensor M'] [Tensor Ω] {ι κ : Type} [Finite ι] [Finite κ] {C C' : ℝ} (Λ : Power M M')

def seqField (P : Families fun _ : ℕ => M) : SubField M' := sInf {F | ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : ℕ → M.Sub ι⦄, P X → F (Λ.lim X)}

section
variable {Λ} {P : Families fun _ : ℕ => M} {X : ℕ → M.Sub ι}

theorem seqField_lim (p : P X) : seqField Λ P (Λ.lim X) := SubField.sInf_apply.2 fun _ h => h p

theorem seqField_le {F : SubField M'} (l : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : ℕ → M.Sub ι⦄, P X → F (Λ.lim X)) : seqField Λ P ≤ F := sInf_le l

theorem seqField_near [Λ.Termwise] (h : ∀ {ι : Type} [Finite ι] (g) {X : ℕ → M.Sub ι}, P X → P fun n => perm g (X n))
    (m : seqField Λ P (Λ.lim X)) {ε : ℝ} (hε : 0 < ε) : ∃ Y, P Y ∧ ∀ᶠ n in hyperfilter ℕ, dist (X n) (Y n) < ε := by
  have := seqField_le (F := closureField (Λ.image P) fun g _ ⟨_, _, p, e⟩ => ⟨_, trivial, h g p, by simp [e]⟩)
    (fun _ _ X p => Class.le_closure (Λ.image P) ⟨X, trivial, p, rfl⟩) m
  obtain ⟨_, ⟨Y, -, p, rfl⟩, d⟩ := (Class.closure_iff (P := Λ.image P)).1 this ε hε
  exact ⟨Y, p, (Λ.tendsto_dist X Y).eventually_lt_const d⟩
end

namespace Setting
@[simp] alias fgx980_1 := β_zero
@[simp] alias fgx980_2 := β_β
@[simp] alias fgx980_3 := comm
variable [Complete M] {G : Type} [Group G] [TopologicalSpace G] (D : Setting L M G) {X Y : M.Sub ι}

theorem fixed_β (t) (h : D.ρ.fixed X) : D.ρ.fixed (D.β t X) := by simp_all

theorem rich : D.ρ.fixed.Rich := rich_of_rich_range D.e (.of_hasSwaps (hasPackings le_rfl) D.swaps D.const)

def galExt : GalExt D.ρ.fixed ⊤ G := ⟨fun g => (D.ρ g).toPartialFieldEmb ⊤, fun _ _ => id, fun _ => D.ρ.one_apply _, fun _ _ _ _ => D.ρ.mul_apply ..,
  fun _ => D.ρ.continuous _, fun g h => D.faithful g fun ι _ X => h ι X trivial, by simp⟩

theorem conjugate [Theory] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] (σ τ : PartialFieldEmb (⊤ : SubField M) Ω)
    (h : ∀ {ι : Type} [Finite ι] {X : M.Sub ι}, D.ρ.fixed X → τ X = σ X) : ∃ g, ∀ {ι : Type} [Finite ι] (X : M.Sub ι), τ X = σ (D.ρ g X) :=
  (((Theory.out M).facts D.galExt D.rich).conjugate σ τ (SitedFieldEmbedding.id Ω).toPoint (SitedFieldEmbedding.id Ω).toPoint fun _ _ _ => h).imp fun _ e _ _ _ => e trivial

theorem compositum [Theory] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [Complete Ω] (σ : SitedFieldEmbedding M Ω) {F : SubField Ω}
    (l : D.ρ.fixed ≤ F.preimage σ) : ∃ (H : Subgroup (Unit → G)) (E : GalExt F (F ⊔ σ.range) H), CompactSpace H ∧
      ∀ {ι : Type} [Finite ι] (h : H) (X : M.Sub ι), E h (σ X) = σ (D.ρ (h.1 ()) X) := by
  have := (Theory.out M).compositum (fun _ : Unit => D.galExt) (fun _ => σ.toPartialFieldEmb ⊤) F (fun _ => D.rich) fun _ _ _ _ h => l h
  rw [iSup_const] at this
  obtain ⟨H, E, c, e⟩ := this
  exact ⟨H, E, isCompact_iff_compactSpace.1 c.isCompact, fun h X => e h () trivial⟩

def HasExponentialHeightBound (X : M.Sub ι) (C : ℝ) : Prop := D.ρ.fixed X ∧ ∀ t, Bdl (D.e (D.β t X)) ∧ ht (D.e (D.β t X)) ≤ C * Real.exp t

namespace HasExponentialHeightBound
variable {D} (h : D.HasExponentialHeightBound X C)

theorem top : D.HasExponentialHeightBound (⊤ : M.Sub ι) 0 := by simp [HasExponentialHeightBound]

include h

theorem ht_le : Bdl (D.e X) ∧ ht (D.e X) ≤ C := by simpa using h.2 0
theorem nonneg : 0 ≤ C := (ht_nonneg h.ht_le.1).trans h.ht_le.2
theorem mono (l : C ≤ C') : D.HasExponentialHeightBound X C' := ⟨h.1, fun t => (h.2 t).imp_right (·.trans (by gcongr))⟩

theorem inf (k : D.HasExponentialHeightBound Y C') : D.HasExponentialHeightBound (X ⊓ Y) (C + C') := ⟨D.ρ.fixed.inf h.1 k.1, fun t => by
  rw [Hom.map_inf, D.e.map_inf (D.fixed_β t h.1) (D.fixed_β t k.1)]
  exact ⟨Bdl.inf (h.2 t).1 (k.2 t).1, by linarith [ht_inf_le (h.2 t).1 (k.2 t).1, (h.2 t).2, (k.2 t).2]⟩⟩

theorem map (f : Mat ι κ) : D.HasExponentialHeightBound (X.map f) C := ⟨D.ρ.fixed.map h.1, fun t => by
  rw [Hom.map_map, D.e.map_map f (D.fixed_β t h.1)]; exact ⟨Bdl.map (h.2 t).1, (ht_map_le f (h.2 t).1).trans (h.2 t).2⟩⟩

theorem comap (f : Mat κ ι) : D.HasExponentialHeightBound (X.comap f) C := ⟨D.ρ.fixed.comap h.1, fun t => by
  rw [Hom.map_comap, D.e.map_comap f (D.fixed_β t h.1)]; exact ⟨Bdl.comap (h.2 t).1, (ht_comap_le f (h.2 t).1).trans (h.2 t).2⟩⟩

protected theorem perm (g) : D.HasExponentialHeightBound (perm g X) C := ⟨D.ρ.fixed.perm_mem g h.1, fun t => by
  rw [SitedFieldEmbedding.map_perm, D.e.map_perm g (D.fixed_β t h.1), subbundle_perm_iff, ht_perm g (h.2 t).1]; exact h.2 t⟩

theorem flow (s) : D.HasExponentialHeightBound (D.β s X) (C * Real.exp s) := ⟨D.fixed_β s h.1, fun t => by simpa [mul_assoc, Real.exp_add] using h.2 (s + t)⟩

end HasExponentialHeightBound

theorem dense (x : D.ρ.fixed X) : ∀ ε > 0, ∃ Y, (∃ C, D.HasExponentialHeightBound Y C) ∧ dist X Y < ε :=
  let P : Class M := ⟨fun X => ∃ C, D.HasExponentialHeightBound X C, ⟨_, .top⟩, fun ⟨_, h⟩ ⟨_, k⟩ => ⟨_, h.inf k⟩, fun ⟨_, h⟩ => ⟨_, h.map _⟩, fun ⟨_, h⟩ => ⟨_, h.comap _⟩⟩
  P.closure_iff.1 (D.generated (closureField P fun g _ ⟨_, h⟩ => ⟨_, h.perm g⟩) (fun _ C h => P.le_closure ⟨C, h⟩) x)

def bounded : Families fun _ : ℕ => M where
  Mem X := ∃ C, ∀ n, D.HasExponentialHeightBound (X n) C
  top := ⟨0, fun _ => .top⟩
  inf := fun ⟨_, h⟩ ⟨_, k⟩ => ⟨_, fun n => (h n).inf (k n)⟩
  map := fun ⟨_, h⟩ => ⟨_, fun n => (h n).map _⟩
  comap := fun ⟨_, h⟩ => ⟨_, fun n => (h n).comap _⟩

def Kb : SubField M' := seqField Λ D.bounded

theorem Kb_lim_of_height_bound {X : ℕ → M.Sub ι} (h : ∀ n, D.HasExponentialHeightBound (X n) C) : D.Kb Λ (Λ.lim X) := seqField_lim ⟨C, h⟩

variable [Λ.Termwise]

theorem exists_bounded_near_of_Kb_lim {X : ℕ → M.Sub ι} (m : D.Kb Λ (Λ.lim X)) {ε : ℝ} (hε : 0 < ε) : ∃ Y, D.bounded Y ∧ ∀ᶠ n in hyperfilter ℕ, dist (X n) (Y n) < ε :=
  seqField_near (P := D.bounded) (fun g _ ⟨_, h⟩ => ⟨_, fun n => (h n).perm g⟩) m hε

theorem Kb_le_star_fixed : D.Kb Λ ≤ star Λ D.ρ.fixed := seqField_le fun _ _ _ ⟨_, h⟩ => star_lim Λ fun n => (h n).1

def twist (s : ℕ → ℝ) : SitedFieldEmbedding M M' := ⟨Λ.limEmb (fun n => (D.β (s n)).toEmb) fun _ => trivial, by simp⟩

theorem twist_apply (s) : D.twist Λ s X = Λ.lim fun n => D.β (s n) X := rfl

theorem twist_mem {s : ℕ → ℝ} (l : ∀ n, s n ≤ 0) : D.ρ.fixed ≤ (D.Kb Λ).preimage (D.twist Λ s) := fun _ _ _ x =>
  ((D.Kb Λ).preimage _).closed.of_dist fun ε hε =>
    let ⟨Y, ⟨_, h⟩, d⟩ := D.dense x ε hε
    ⟨Y, D.Kb_lim_of_height_bound Λ fun n => (h.flow (s n)).mono (mul_le_of_le_one_right h.nonneg (Real.exp_le_one_iff.2 (l n))), d⟩

end Setting
end GaussianFoundations.Integers.Twist
end
end

-- Integers/GaloisExtensions/BoundedHeights.lean
section
noncomputable section
namespace GaussianFoundations.Integers.Twist
open Lin.Sub Filter Topology Galois Criterion MeasureTheory
variable {L M M' Ω : Lin} [World L] [Tensor M] [Complete M] [Tensor M'] [Complete M'] [Tensor Ω] {ι : Type} [Finite ι] {C C' : ℝ}
  {G : Type} [Group G] [MetricSpace G] {D : Setting L M G} (Λ : Power M M') [Λ.Termwise] {s t : ℕ → ℝ}

theorem Setting.mem_of_star_of_mem_sup_twist_range [Theory] [IsTopologicalGroup G] [CompactSpace G] (l : ∀ n, t n ≤ 0) {Y : M'.Sub ι} (k : star Λ D.ρ.fixed Y)
    (m : (D.Kb Λ ⊔ (D.twist Λ t).range) Y) : D.Kb Λ Y := by
  obtain ⟨H, E, -, e⟩ := D.compositum _ (D.twist_mem Λ l)
  refine E.fixed_iff.2 ⟨m, fun h => ?_⟩
  obtain ⟨π, p⟩ := exists_termwise Λ Λ (D.ρ (h.1 ()))
  have fix {ι : Type} [Finite ι] {Y : M'.Sub ι} (k : star Λ D.ρ.fixed Y) : π Y = Y := by
    obtain ⟨X, x, rfl⟩ := (star_apply Λ).1 k
    simp only [p, D.ρ.fixed_apply.1 (x _)]
  have : D.Kb Λ ⊔ (D.twist Λ t).range ≤ agree (E h) (π.toPartialFieldEmb ⊤) := sup_le
    (fun _ _ X x => ⟨⟨E.le x, trivial⟩, ((E.fixed_iff.1 x).2 h).trans (fix (D.Kb_le_star_fixed Λ x)).symm⟩)
    ((SitedFieldEmbedding.range_le _).2 fun _ _ X => ⟨⟨SubField.sup_right (SitedFieldEmbedding.range_self _ X), trivial⟩, (e h X).trans (by simp [twist_apply, p])⟩)
  exact (this m).2.trans (fix k)

variable [MeasurableSpace G]

structure Frame (D : Setting L M G) (ι : Type) [Finite ι] where
  A : M.Sub ι
  u : Label M G
  S : Set Site
  normal : D.ρ.Normal u
  on : u.In (On S)
  off : On Sᶜ A
  δ : ℝ
  δ_pos : 0 < δ
  small (H : Subgroup G) : (∀ h ∈ H, ∫ g, dist (D.ρ h (D.ρ g A)) (D.ρ g A) ∂u.law ≤ 2 * δ) → H = ⊥

namespace Frame
variable (f : Frame D ι)

abbrev X (σ τ : SitedFieldEmbedding M Ω) : Ω.Sub ι := mix f.u (fun g => D.ρ g f.A) σ τ

def HasNearbyBoundedHeight (s t C : ℝ) : Prop := ∃ Y, D.HasExponentialHeightBound Y C ∧ dist (f.X (D.β s) (D.β t)) Y < f.δ

variable [CompactSpace G] [BorelSpace G]

theorem integrand : f.u.Integrand fun g => D.ρ g f.A := (Label.hasIntegral_of_continuous (D.ρ.continuous _) f.on fun g => (D.ρ g).on f.off).1

theorem HasNearbyBoundedHeight.flow {f : Frame D ι} {s t s' t' : ℝ} (h : f.HasNearbyBoundedHeight s t C) (r : ℝ) (a : s + r = s') (b : t + r = t') (l : C * Real.exp r ≤ C') :
    f.HasNearbyBoundedHeight s' t' C' := by
  obtain ⟨Y, y, d⟩ := h
  have : D.β r (f.X (D.β s) (D.β t)) = f.X (D.β s') (D.β t') := map_mix f.integrand ((D.β r).toPartialFieldEmb ⊤) (by simp [a]) (by simp [b])
  exact ⟨_, (y.flow r).mono l, by simpa [← this] using d⟩

theorem lim_X : Λ.lim (fun n => f.X (D.β (s n)) (D.β (t n))) = f.X (D.twist Λ s) (D.twist Λ t) := by
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨r, U, d⟩ := exists_riemann f.integrand (half_pos hε)
  have := le_of_tendsto' (Λ.tendsto_dist _ _) fun n => (d (D.β (s n)) (D.β (t n))).le
  refine (dist_triangle_right _ _ _).trans ((add_le_add this ?_).trans (add_halves ε).le)
  simpa [Setting.twist_apply] using (d (D.twist Λ s) (D.twist Λ t)).le

variable [IsTopologicalGroup G]

theorem fixed_X (s t : ℝ) : D.ρ.fixed (f.X (D.β s) (D.β t)) := by
  have n : D.ρ.Normal (f.u.image (D.β t).toEmb) := fun g V m => by simp [f.normal g V m]
  simpa only [D.comm] using! n.fixed_integral (f.on.emb _) ((D.β s).on f.off)

variable [Theory]

theorem le_of_near (l : ∀ n, s n ≤ 0) (h : ∀ n, f.HasNearbyBoundedHeight (s n) (t n) C) : (D.twist Λ s).range ≤ D.Kb Λ ⊔ (D.twist Λ t).range := by
  choose Y y d using h
  replace d := le_of_tendsto' (Λ.tendsto_dist _ _) fun n => (d n).le
  rw [f.lim_X Λ] at d
  obtain ⟨H, E, -, e⟩ := D.compositum (D.twist Λ s) (F := D.Kb Λ ⊔ (D.twist Λ t).range) fun _ _ _ x => SubField.sup_left (D.twist_mem Λ l x)
  have ms {ι : Type} [Finite ι] (B : M.Sub ι) := SubField.sup_right (F := D.Kb Λ ⊔ (D.twist Λ t).range) ((D.twist Λ s).range_self B)
  have mt (B : M.Sub ι) := E.fixed_iff.1 (SubField.sup_right ((D.twist Λ t).range_self B))
  have mY := E.fixed_iff.1 (SubField.sup_left (D.Kb_lim_of_height_bound Λ y))
  have bot := f.small (H.map (Pi.evalMonoidHom _ ())) <| by
    rintro _ ⟨h, m, rfl⟩
    have a := (E ⟨h, m⟩).dist_eq (mix_mem f.integrand ms (mt · |>.1)) mY.1
    rw [mY.2, map_mix f.integrand (E ⟨h, m⟩) (σ' := (D.twist Λ s).comp (D.ρ (h ()))) (fun B => ⟨ms B, e _ B⟩) fun B => (mt B).imp_right (· _)] at a
    have := (dist_triangle_right _ _ _).trans (add_le_add (a.trans_le d) d)
    rw [(hasIntegral_mix f.integrand _ _).dist_eq (hasIntegral_mix f.integrand _ _)] at this
    simpa [two_mul] using this
  refine (SitedFieldEmbedding.range_le _).2 fun _ _ B => E.fixed_iff.2 ⟨ms B, fun h => ?_⟩
  rw [e, show h.1 () = 1 from (Subgroup.eq_bot_iff_forall _).1 bot _ ⟨h, h.2, rfl⟩, D.ρ.one_apply]

theorem mem_of_le (l : ∀ n, t n ≤ 0) (h : (D.twist Λ s).range ≤ D.Kb Λ ⊔ (D.twist Λ t).range) :
    D.Kb Λ (Λ.lim fun n => f.X (D.β (s n)) (D.β (t n))) :=
  D.mem_of_star_of_mem_sup_twist_range Λ l (star_lim Λ fun _ => f.fixed_X _ _) <| f.lim_X Λ ▸
    mix_mem f.integrand (fun B => h (SitedFieldEmbedding.range_self _ B)) fun B => SubField.sup_right (SitedFieldEmbedding.range_self _ B)

include Λ

theorem triangle : ∃ C ≥ 1, ∀ s ≤ 0, ∀ r ≤ 0, ∀ t ≤ 0, f.HasNearbyBoundedHeight s r 1 → f.HasNearbyBoundedHeight r t 1 → f.HasNearbyBoundedHeight s t C := by
  by_contra! h
  choose s hs r hr t ht a b no using fun n : ℕ => h (n + 1) (by simp)
  obtain ⟨Y, ⟨C, y⟩, d⟩ := D.exists_bounded_near_of_Kb_lim Λ (f.mem_of_le Λ ht ((f.le_of_near Λ hs a).trans (sup_le le_sup_left (f.le_of_near Λ hr b)))) f.δ_pos
  obtain ⟨n, d, l⟩ := (d.and (Nat.hyperfilter_le_atTop (tendsto_natCast_atTop_atTop.eventually_ge_atTop C))).exists
  exact no n ⟨Y n, (y n).mono (le_add_of_le_of_nonneg l zero_le_one), d⟩

theorem bounded : ∃ a > 0, ∃ C, ∀ n : ℕ, f.HasNearbyBoundedHeight 0 (-((n + 1) * a)) C := by
  obtain ⟨C, one, h⟩ := f.triangle Λ
  have low (C : ℝ) : ∃ a > 0, C * Real.exp (-a) ≤ 1 :=
    ((eventually_gt_atTop 0).and ((Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C).eventually_le_const (by simp))).exists
  obtain ⟨a, ha, la⟩ := low C
  obtain ⟨Y, ⟨H, y⟩, d⟩ := D.dense (f.fixed_X 0 (-a)) _ f.δ_pos
  obtain ⟨b, hb, lb⟩ := low H
  have first : f.HasNearbyBoundedHeight (-b) (-b - a) 1 := HasNearbyBoundedHeight.flow ⟨Y, y, d⟩ (-b) (by ring) (by ring) lb
  have (n : ℕ) : f.HasNearbyBoundedHeight (-b) (-b - (n + 1) * a) C := by
    induction n with
    | zero => exact first.flow 0 (by simp) (by simp) (by simpa)
    | succ n i =>
      refine h _ (by linarith) _ (by linarith) _ ?_ first (i.flow (-a) (by ring) (by push_cast; ring) la)
      linarith [show 0 ≤ ((n + 1 : ℕ) + 1) * a by positivity]
  exact ⟨a, ha, _, fun n => (this n).flow b (by ring) (by ring) le_rfl⟩

end Frame

variable [CompactSpace G] [IsTopologicalGroup G] [Theory] (D)

theorem Setting.exists_frame [BorelSpace G] : ∃ (ι : Type) (_ : Finite ι), Nonempty (Frame D ι) := by
  obtain ⟨ι, _, A, -, free⟩ := ((Theory.out M).facts D.galExt D.rich).primitive D.lie
  obtain ⟨R, c, o⟩ := GaussianFoundations.exists_on A
  obtain ⟨u, S, d, n⟩ := (Theory.out M).exists_normal D.galExt D.rich c
  obtain ⟨V, v, lie⟩ := D.lie
  have cont : Continuous fun p : G × G => dist (D.ρ p.1 (D.ρ p.2 A)) (D.ρ p.2 A) := by
    simp only [← D.ρ.mul_apply]; exact ((D.ρ.continuous A).comp (by fun_prop)).dist ((D.ρ.continuous A).comp continuous_snd)
  obtain ⟨δ, pos, l⟩ := ((isOpen_interior (s := V)).isClosed_compl.preimage continuous_fst).isCompact.exists_forall_le' cont.continuousOn (a := 0)
    fun p m => dist_pos.2 fun e => m <| by
      have : p.2 * p.1 * p.2⁻¹ = 1 := free _ (show D.ρ _ A = A by rw [D.ρ.mul_apply, D.ρ.mul_apply, e, D.ρ.inv_apply_apply])
      exact conj_eq_one_iff.1 this ▸ mem_interior_iff_mem_nhds.2 v
  refine ⟨ι, _, ⟨A, u, S, fun g _ m => n.normal g m, n.on, On.compl o d.symm, δ / 3, by positivity, fun H k => lie H fun h m => ?_⟩⟩
  by_contra out
  have := u.prob
  have i := integral_mono (μ := u.law) (integrable_const δ) ((cont.comp (.prodMk_right h)).integrable_of_hasCompactSupport (.of_compactSpace _))
    fun g => l (h, g) fun i => out (interior_subset i)
  simp only [integral_const, probReal_univ, one_smul, Function.comp_apply] at i
  linarith [k h m]

omit [MeasurableSpace G] in
theorem Setting.exists_low : ∃ t : ℕ → ℝ, (∀ n, t n ≤ 0) ∧ Tendsto t atTop atBot ∧ (diag Λ).range ≤ D.Kb Λ ⊔ (D.twist Λ t).range := by
  borelize G
  obtain ⟨ι, _, ⟨f⟩⟩ := D.exists_frame
  obtain ⟨a, ha, C, h⟩ := f.bounded Λ
  have e : diag Λ = D.twist Λ fun _ => 0 := SitedFieldEmbedding.ext (by simp [diag_apply, twist_apply])
  exact ⟨_, fun n => neg_nonpos.2 (by positivity),
    tendsto_neg_atTop_atBot.comp ((tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).atTop_mul_const ha),
    e ▸ f.le_of_near Λ (fun _ => le_rfl) h⟩

end GaussianFoundations.Integers.Twist
end
end

-- Integers/GaloisExtensions/FiniteHeightDensity.lean
section
noncomputable section
namespace GaussianFoundations.Integers.Twist.Setting
open Lin.Sub Filter Topology Galois Criterion
variable {L M M' : Lin} [World L] [Tensor M] [Complete M] [Tensor M'] {ι : Type} [Finite ι] {a C C' ε η : ℝ}
  {G : Type} [Group G] [TopologicalSpace G] (D : Setting L M G) (t : ℕ → ℝ)

inductive Built : ∀ {ι : Type} [Finite ι], (ℕ → M.Sub ι) → ℝ → Prop
  | base {ι : Type} [Finite ι] {X : ℕ → M.Sub ι} {C} : (∀ n, D.HasExponentialHeightBound (X n) C) → Built X C
  | low {ι : Type} [Finite ι] (B : M.Sub ι) {C} : 0 < C → Built (fun n => D.β (t n) B) C
  | inf {ι : Type} [Finite ι] {X Y : ℕ → M.Sub ι} {C C'} : Built X C → Built Y C' → Built (fun n => X n ⊓ Y n) (C + C')
  | map {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X C} : Built X C → Built (fun n => (X n).map f) C
  | comap {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X C} : Built X C → Built (fun n => (X n).comap f) C
  | mono {ι : Type} [Finite ι] {X : ℕ → M.Sub ι} {C C'} : C ≤ C' → Built X C → Built X C'

def Near (B : M.Sub ι) (ε C : ℝ) : Prop := ∃ X, D.Built t X C ∧ ∀ᶠ n in hyperfilter ℕ, dist B (X n) < ε

def Small (B : M.Sub ι) (C : ℝ) : Prop := ∀ ε > 0, D.Near t B ε C

structure Low : Prop where
  tendsto : Tendsto t atTop atBot
  near {ι : Type} [Finite ι] (B : M.Sub ι) {ε} : 0 < ε → ∃ C, D.Near t B ε C

variable {D t} {X : ℕ → M.Sub ι} {A B : M.Sub ι}

theorem low_of_le {Λ : Power M M'} [Λ.Termwise] (l : Tendsto t atTop atBot) (h : (diag Λ).range ≤ D.Kb Λ ⊔ (D.twist Λ t).range) : D.Low t := by
  let P : Families fun _ : ℕ => M := ⟨fun X => ∃ C, D.Built t X C, ⟨_, .base fun _ => .top⟩, fun ⟨_, h⟩ ⟨_, k⟩ => ⟨_, h.inf k⟩,
    fun ⟨_, h⟩ => ⟨_, h.map _⟩, fun ⟨_, h⟩ => ⟨_, h.comap _⟩⟩
  have p {ι : Type} [Finite ι] (g) {X : ℕ → M.Sub ι} {C} (h : D.Built t X C) : D.Built t (fun n => perm g (X n)) C := by
    induction h with
    | base h => exact .base fun n => (h n).perm g
    | low B h => simpa using Built.low (D := D) (t := t) (perm g B) h
    | inf _ _ h k => simpa using h.inf k
    | map f _ h => simpa using h.map f
    | comap f _ h => simpa using h.comap f
    | mono l _ h => exact h.mono l
  have : (diag Λ).range ≤ seqField Λ P := h.trans <| sup_le
    (seqField_le fun _ _ _ ⟨_, h⟩ => seqField_lim ⟨_, .base h⟩) ((SitedFieldEmbedding.range_le _).2 fun _ _ B => seqField_lim ⟨_, .low B one_pos⟩)
  refine ⟨l, fun B _ hε => ?_⟩
  obtain ⟨Y, ⟨C, y⟩, d⟩ := seqField_near (P := P) (fun g _ ⟨_, h⟩ => ⟨_, p g h⟩) (this (SitedFieldEmbedding.range_self _ B)) hε
  exact ⟨C, Y, y, d⟩

theorem Built.translate (h : D.Built t X C) (s g) : D.Built t (fun n => D.β s (D.ρ g (X n))) (C * Real.exp s) := by
  induction h with
  | base h => exact .base fun n => by rw [D.ρ.fixed_apply.1 (h n).1]; exact (h n).flow s
  | low B h => simpa [add_comm] using Built.low (D := D) (t := t) (D.β s (D.ρ g B)) (mul_pos h s.exp_pos)
  | inf _ _ h k => simpa [add_mul] using h.inf k
  | map f _ h => simpa using h.map f
  | comap f _ h => simpa using h.comap f
  | mono l _ h => exact h.mono (by gcongr)

theorem Near.translate (s g) : D.Near t B ε C → D.Near t (D.β s (D.ρ g B)) ε (C * Real.exp s) :=
  fun ⟨_, x, d⟩ => ⟨_, x.translate s g, by simpa using d⟩

theorem Small.translate (h : D.Small t B C) (s g) : D.Small t (D.β s (D.ρ g B)) (C * Real.exp s) := fun ε hε => (h ε hε).translate s g

theorem Near.mono (l : C ≤ C') : D.Near t B ε C → D.Near t B ε C' := fun ⟨_, x, d⟩ => ⟨_, x.mono l, d⟩

theorem Low.improve (l : D.Low t) (h : D.Built t X C) (hε : 0 < ε) : ∀ᶠ n in atTop, D.Near t (X n) ε C := by
  induction h generalizing ε with
  | base h => exact .of_forall fun n => ⟨_, .base fun _ => h n, by simpa⟩
  | low B h =>
    obtain ⟨C, c⟩ := l.near B hε
    filter_upwards [((Real.tendsto_exp_atBot.comp l.tendsto).const_mul C).eventually_le_const ((mul_zero C).trans_lt h)] with n le
    simpa only [D.ρ.one_apply] using (c.translate (t n) 1).mono le
  | inf _ _ h k =>
    filter_upwards [h (half_pos hε), k (half_pos hε)] with n ⟨X, x, d⟩ ⟨Y, y, e⟩
    exact ⟨_, x.inf y, by filter_upwards [d, e] with m d e using (dist_inf_inf ..).trans_lt (by linarith)⟩
  | map f _ h => exact (h hε).mono fun n ⟨X, x, d⟩ => ⟨_, x.map f, d.mono fun _ => (dist_map_le ..).trans_lt⟩
  | comap f _ h => exact (h hε).mono fun n ⟨X, x, d⟩ => ⟨_, x.comap f, d.mono fun _ => (dist_comap_le ..).trans_lt⟩
  | mono l _ h => exact (h hε).mono fun _ => .mono l

theorem Low.exists_small (l : D.Low t) (B : M.Sub ι) (hε : 0 < ε) : ∃ A C, dist B A ≤ ε ∧ D.Small t A C := by
  obtain ⟨C, c⟩ := l.near B (ε := ε / 2 / 2 ^ 0) (by positivity)
  have (k : ℕ) (B : M.Sub ι) : D.Near t B (ε / 2 / 2 ^ k) C → ∃ A, dist B A ≤ ε / 2 / 2 ^ k ∧ D.Near t A (ε / 2 / 2 ^ (k + 1)) C := by
    rintro ⟨X, x, d⟩
    obtain ⟨n, d, h⟩ := (d.and (Nat.hyperfilter_le_atTop (l.improve x (ε := ε / 2 / 2 ^ (k + 1)) (by positivity)))).exists
    exact ⟨_, d.le, h⟩
  choose! f d h using this
  let X (k : ℕ) : M.Sub ι := k.rec B f
  have x (k : ℕ) : D.Near t (X k) (ε / 2 / 2 ^ k) C := k.rec c fun k => h k _
  have step k : dist (X k) (X (k + 1)) ≤ ε / 2 / 2 ^ k := d k _ (x k)
  obtain ⟨A, lim⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two step)
  refine ⟨A, C, dist_le_of_le_geometric_two_of_tendsto₀ step lim, fun η hη => ?_⟩
  obtain ⟨k, lt⟩ := ((((tendsto_const_nhds (x := A)).dist lim).add
    ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).const_div_atTop (ε / 2))).eventually_lt_const (u := η) (by simpa)).exists
  obtain ⟨Y, y, e⟩ := x k
  exact ⟨Y, y, e.mono fun n e => by linarith [dist_triangle A (X k) (Y n)]⟩

end GaussianFoundations.Integers.Twist.Setting
end
end

-- Integers/GaloisExtensions/Embedding.lean
section
noncomputable section
namespace GaussianFoundations.Integers.Twist.Setting
open Lin.Sub Filter Topology Galois Criterion
variable {L L' M M' : Lin} [World L] [World L'] [Tensor M] [Complete M] [Tensor M'] {G : Type} [Group G] [MetricSpace G]
  (D : Setting L M G) (Λ : Power M M') [Λ.Termwise]

theorem exists_limit (Γ : ModelUltralimit (hyperfilter ℕ) (fun _ => L) (fun _ => 1) L') : ∃ l : PartialFieldEmb (D.Kb Λ) L',
    ∀ {ι : Type} [Finite ι] {X : ℕ → M.Sub ι}, (∀ n, D.ρ.fixed (X n)) → D.Kb Λ (Λ.lim X) → Γ.To (fun n => D.e (X n)) (l (Λ.lim X)) := by
  have rep {ι : Type} [Finite ι] {Y : M'.Sub ι} (y : D.Kb Λ Y) := (star_apply Λ).1 (D.Kb_le_star_fixed Λ y)
  have (ι : Type) [Finite ι] (Y : M'.Sub ι) : ∃ Z, ∀ X : ℕ → M.Sub ι, (∀ n, D.ρ.fixed (X n)) → D.Kb Λ Y → Λ.lim X = Y → Γ.To (fun n => D.e (X n)) Z := by
    by_cases y : D.Kb Λ Y; swap; exact ⟨⊥, fun _ _ h => (y h).elim⟩
    obtain ⟨X, x, rfl⟩ := rep y
    obtain ⟨Z, z⟩ := Γ.exists_lim (X := fun n => D.e (X n)) fun ε hε => by
      obtain ⟨U, ⟨C, u⟩, d⟩ := D.exists_bounded_near_of_Kb_lim Λ y hε
      exact ⟨C, d.mono fun n d => ⟨_, (u n).ht_le.1, by rw [D.e.dist_eq (u n).1 (x n), dist_comm]; exact d.le, by simpa using (u n).ht_le.2⟩⟩
    exact ⟨Z, fun U u _ e => z.congr_dist (by simpa only [D.e.dist_eq (u _) (x _)] using Λ.lim_eq_iff.1 e)⟩
  choose f h using this
  replace h {ι : Type} [Finite ι] {X : ℕ → M.Sub ι} (x y) := h ι _ X x y rfl
  refine ⟨⟨⟨⟨f _, fun a b => ?_, fun g _ a => ?_, fun g _ a => ?_⟩, fun a => ?_⟩, fun g _ a => ?_⟩, h⟩ <;> obtain ⟨X, x, rfl⟩ := rep a
  · obtain ⟨Y, y, rfl⟩ := rep b
    simpa using (h (fun n => D.ρ.fixed.inf (x n) (y n)) (by simpa using (D.Kb Λ).inf a b)).unique
      (((h x a).inf (h y b)).congr (.of_forall fun n => (D.e.map_inf (x n) (y n)).symm))
  · simpa using (h (fun n => D.ρ.fixed.map (f := g) (x n)) (by simpa using (D.Kb Λ).map a)).unique
      (((h x a).map g).congr (.of_forall fun n => (D.e.map_map g (x n)).symm))
  · simpa using (h (fun n => D.ρ.fixed.comap (f := g) (x n)) (by simpa using (D.Kb Λ).comap a)).unique
      (((h x a).comap g).congr (.of_forall fun n => (D.e.map_comap g (x n)).symm))
  · exact tendsto_nhds_unique ((h x a).tendsto_rk.congr fun n => D.e.rk_eq (x n)) (Λ.tendsto_rk X)
  · simpa using (h (fun n => D.ρ.fixed.perm_mem g (x n)) (by convert (D.Kb Λ).perm_mem g a; simp)).unique
      ((Γ.to_perm g (h x a)).congr (.of_forall fun n => (D.e.map_perm g (x n)).symm))

variable [Theory] [HasLimits] [HasRoots] [IsTopologicalGroup G] [CompactSpace G]

theorem exists_embedding : ∃ (L' : Lin) (_ : World L') (φ : Ext L L') (i : SitedFieldEmbedding M L'), φ.Keeps ∧ (Neutral : Class L').HasSwaps ∧
    (∀ {ι : Type} [Finite ι] {X : M.Sub ι}, D.ρ.fixed X → i X = φ (D.e X)) ∧
    ∀ {ι : Type} [Finite ι] (B : M.Sub ι), ∀ ε > 0, ∃ A C, dist B A ≤ ε ∧
      ∀ s g, Bdl (i (D.β s (D.ρ g A))) ∧ ht (i (D.β s (D.ρ g A))) ≤ C * Real.exp s := by
  obtain ⟨M', _, Λ, _⟩ := Ultra.exists_tensor (hyperfilter ℕ) fun _ => M
  have := Ultra.complete Λ
  obtain ⟨t, neg, bot, le⟩ := D.exists_low Λ
  obtain ⟨L₁, _, ⟨Γ⟩⟩ := HasLimits.out (hyperfilter ℕ) (fun _ => L) (fun _ => 1) Nat.hyperfilter_le_atTop fun _ => one_pos
  obtain ⟨φ, keeps, -, copies⟩ := Γ.exists_ext
  obtain ⟨l, lim⟩ := D.exists_limit Λ Γ
  have height {ι : Type} [Finite ι] {X : ℕ → M.Sub ι} {a : ℕ → ℝ} {C} (x : ∀ n, D.HasExponentialHeightBound (X n) (a n)) (m : D.Kb Λ (Λ.lim X))
      (h : Tendsto a atTop (𝓝 C)) : Bdl (l (Λ.lim X)) ∧ ht (l (Λ.lim X)) ≤ C :=
    (lim (x · |>.1) m).ht_le_of_tendsto (.of_forall fun n => by simpa using (x n).ht_le) (h.mono_left Nat.hyperfilter_le_atTop)
  have strict : Γ.Strict ≤ l.range.toClass := by
    rintro ι _ Z ⟨Y, z, y⟩
    choose X x e using fun n => D.e.range_apply.1 (D.const (y n))
    have m := D.Kb_lim_of_height_bound Λ (C := 0) fun n => ⟨x n, fun t => by rw [D.β_const t (x n) (e n ▸ y n), e, zero_mul]; exact neutral_iff_le.1 (y n)⟩
    exact ⟨_, m, (lim x m).unique (by simpa only [e] using z)⟩
  have r : (D.Kb Λ).Rich := rich_of_rich_range l <| .of_hasSwaps
    (fun ι _ _ => let ⟨Φ, p, n⟩ := World.exists_packing (L := L) ι; ⟨_, p.hom φ.toHom, strict ⟨_, copies Φ, fun _ => n⟩⟩)
    ((Γ.exactSwaps fun _ => D.swaps).mono strict).hasSwaps le_rfl
  obtain ⟨L₂, _, ψ, τ₀, keeps', swaps, const, hτ₀⟩ := HasRoots.out D.galExt (l.comp ((D.twist Λ t).toPartialFieldEmb _) (D.twist_mem Λ neg))
    (Γ.hasSwaps_neutral fun _ => D.swaps) D.rich fun ι _ X x => closed_neutral.of_dist fun ε hε => by
      obtain ⟨Y, ⟨C, y⟩, d⟩ := D.dense x ε hε
      have m := D.twist_mem Λ neg y.1
      exact ⟨_, neutral_iff_le.2 (height (fun n => y.flow (t n)) m (by simpa using (Real.tendsto_exp_atBot.comp bot).const_mul C)),
        ((l.dist_eq (D.twist_mem Λ neg x) m).trans ((D.twist Λ t).dist_eq X Y)).trans_lt d⟩
  obtain ⟨H, E, _, -⟩ := D.compositum _ (D.twist_mem Λ neg)
  obtain ⟨Ω, _, _, j, τ, hτ⟩ := ((Theory.out M').facts E r).extend (ψ.toFieldEmbedding.compPartialFieldEmb l)
  have low ⦃ι : Type⦄ [Finite ι] (B : M.Sub ι) := SubField.sup_right (F := D.Kb Λ) ((D.twist Λ t).range_self B)
  obtain ⟨g, hg⟩ := D.conjugate (j.compPartialFieldEmb τ₀) (τ.comp ((D.twist Λ t).toPartialFieldEmb _) fun _ _ B _ => low B)
    fun x => (hτ (D.twist_mem Λ neg x)).trans (congrArg (j ·) (hτ₀ x).symm)
  have built {ι : Type} [Finite ι] {X : ℕ → M.Sub ι} {C} (h : D.Built t X C) :
      (D.Kb Λ ⊔ (D.twist Λ t).range) (Λ.lim X) ∧ ∃ Y, τ (Λ.lim X) = j Y ∧ Bdl Y ∧ ht Y ≤ C := by
    induction h with
    | base h =>
      have m := D.Kb_lim_of_height_bound Λ h
      obtain ⟨b, k⟩ := height h m tendsto_const_nhds
      exact ⟨E.le m, _, hτ m, ψ.bdl_iff.2 b, (ψ.ht_eq b).trans_le k⟩
    | low B h => exact ⟨low B, _, hg B, (const trivial).1, (const trivial).2.trans_le h.le⟩
    | inf _ _ h k =>
      obtain ⟨⟨m, Y, e, b, k⟩, m', Y', e', b', k'⟩ := And.intro h k
      rw [Λ.lim_inf trivial trivial]
      exact ⟨Class.inf _ m m', Y ⊓ Y', by simp [m, m', e, e'], Bdl.inf b b', (ht_inf_le b b').trans (add_le_add k k')⟩
    | map f _ h =>
      obtain ⟨m, Y, e, b, k⟩ := h
      rw [Λ.lim_map f trivial]; exact ⟨Class.map _ m, Y.map f, by simp [m, e], Bdl.map b, (ht_map_le f b).trans k⟩
    | comap f _ h =>
      obtain ⟨m, Y, e, b, k⟩ := h
      rw [Λ.lim_comap f trivial]; exact ⟨Class.comap _ m, Y.comap f, by simp [m, e], Bdl.comap b, (ht_comap_le f b).trans k⟩
    | mono c _ h => exact let ⟨m, Y, e, b, k⟩ := h; ⟨m, Y, e, b, k.trans c⟩
  have mem ⦃ι : Type⦄ [Finite ι] (B : M.Sub ι) := le (SitedFieldEmbedding.range_self _ B)
  have near {ι : Type} [Finite ι] {B : M.Sub ι} {ε C} : D.Near t B ε C → ∃ Y, dist (τ (diag Λ B)) (j Y) ≤ ε ∧ Bdl Y ∧ ht Y ≤ C := by
    rintro ⟨X, x, d⟩
    obtain ⟨m, Y, e, b⟩ := built x
    exact ⟨Y, by rw [← e, τ.dist_eq (mem B) m]; exact le_of_tendsto (Λ.tendsto_dist _ _) (d.mono fun _ => le_of_lt), b⟩
  have good := low_of_le bot le
  obtain ⟨i, hi⟩ := j.exists_lift ⟨τ.compEmb (diag Λ).toEmb mem, fun g X => by simp [τ.map_perm g (mem X)]⟩ fun ι _ B =>
    j.range.closed.of_dist fun ε hε =>
      let ⟨Y, d, _⟩ := near (good.near B (half_pos hε)).choose_spec; ⟨_, j.range_self Y, d.trans_lt (half_lt_self hε)⟩
  replace hi {ι : Type} [Finite ι] (B : M.Sub ι) : τ (diag Λ B) = j (i B) := (hi B).symm
  refine ⟨L₂, _, ψ.comp φ, i, keeps'.comp keeps, swaps, fun {_ _ X} x => j.eq_iff.1 ?_, fun B ε hε => ?_⟩
  · have m : D.Kb Λ (diag Λ X) := by simpa [twist_apply, diag_apply] using D.twist_mem Λ (s := fun _ => 0) (fun _ => le_rfl) x
    rw [← hi, hτ m]
    exact congrArg (fun Y => j (ψ Y)) ((lim (fun _ => x) m).unique (copies _))
  obtain ⟨A, C, d, small⟩ := good.exists_small B hε
  refine ⟨A, C, d, fun s g => bdl_and_height_le_of_approximation fun η hη => ?_⟩
  obtain ⟨Y, d, b, k⟩ := near (small.translate s g η hη)
  exact ⟨Y, b, by rwa [hi, j.dist_eq, dist_comm] at d, by linarith⟩

end GaussianFoundations.Integers.Twist.Setting
end
end

-- Integers/Interpolation/CrossingRuleLimit.lean
section
noncomputable section
namespace GaussianFoundations.Integers.Interpolation
open Filter Topology MeasureTheory Places Probe Set
variable {L L₁ L' : Lin} [World L] [World L₁] [World L'] {V : L.Div} {h : ℝ}

def common (h : ℝ) (V : L.Div) (X Y : L.Sub Unit) : ℝ := (ddeg V * (rk X + rk Y) - lenDist (h • V) X Y / h) / 2

theorem common_sum {α : Type} (D : PrimeDivisors L α) (o : 0 ≤ h) {w : α → ℝ} (p : ∀ a, 0 ≤ w a) (s : Finset α) (X Y) :
    common h (∑ a ∈ s, w a • D.div a) X Y = ∑ a ∈ s, common h (w a • D.div a) X Y := by
  simp only [common, lenDist, Finset.smul_sum, smul_smul, map_sum, map_smul, D.divisorDegree_div, smul_eq_mul, mul_one]
  simp only [Reduction.mul_distAt_primes D fun a _ => mul_nonneg o (p a), ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_mul]

def windowDiv (D : PrimeDivisors L Nat.Primes) (ℓ P : ℝ) : L.Div := ∑ p ∈ primesIn ℓ P, (Real.log p / p) • D.div p

theorem sum_primes_nonneg (D : PrimeDivisors L Nat.Primes) (s : Finset Nat.Primes) : 0 ≤ ∑ p ∈ s, (Real.log p / p) • D.div p :=
  Finset.sum_nonneg fun p _ => smul_nonneg (weight_pos p).le (D.div_nonneg p)

theorem exists_div_le {𝒰} (Λ : ModelUltralimit 𝒰 (fun _ => L) (fun _ => 1) L₁) {D ℓ} {P : ℕ → ℝ} {V : ℕ → L.Div} (p : ∀ n, 0 ≤ V n)
    (l : ∀ n, V n ≤ windowDiv D ℓ (P n)) : ∃ V' ≥ 0, ∀ n, Λ.term n V' = V n := by
  obtain ⟨V', e⟩ := Λ.exists_div V (C := Real.log 4 * Real.exp ℓ) (.of_forall fun n => by
    rw [abs_of_nonneg (p n), div_one]
    exact (divisor_degree_mono (l n)).trans (by simpa [windowDiv, D.divisorDegree_div] using sum_primesIn_le ℓ (P n)))
  exact ⟨V', Λ.div_nonneg_iff.2 fun n => e n ▸ p n, e⟩

variable [Sheaves L] [Places L] [Sheaves L'] [Places L']

theorem common_eq (o : 0 < h) (p : 0 ≤ V) (X Y) : common h V X Y = ∫ v, order V v * ((rk X + rk Y - locDist v (h * order V v) X Y) / 2) := by
  simp only [← mul_div_assoc, integral_div, mul_sub]
  rw [integral_sub ((integrable_order V).mul_const _) (integrable_locDist X Y (integrable_order V) ((measurable_order V).const_mul h)),
    integral_locDist_mul X Y p o, integral_mul_const, integral_order p]
  simp [common, lenDist, mul_assoc, o.ne']

theorem locDist_le_rk (v a) (X Y : L.Sub Unit) : 0 ≤ (rk X + rk Y - locDist v a X Y) / 2 := by
  linarith [locDist_le v a X Y, dist_eq_excess_add_excess X Y, excess_le_rk₂ X Y, excess_le_rk₂ Y X]

theorem common_le (o : 0 < h) (p : 0 ≤ V) {X Y} {f : L.Place → ℝ} (i : Integrable fun v => order V v * f v) (l : ∀ v, rk (val v X ⊓ val v Y) ≤ f v) :
    common h V X Y ≤ ∫ v, order V v * f v := by
  rw [common_eq o p]
  refine integral_mono_of_nonneg (.of_forall fun v => mul_nonneg (order_nonneg ..) (locDist_le_rk ..)) i
    (.of_forall fun v => mul_le_mul_of_nonneg_left ?_ (order_nonneg ..))
  have := le_locDist v (h * order V v) X Y
  simp only [dist_eq_two_mul_excess, excess_eq_rank_sub_rank_inf₂, Spec.rk_eq] at this
  linarith [l v]

set_option maxHeartbeats 2400000 in
theorem le_common (D : PrimeDivisors L Nat.Primes) (p : Nat.Primes) (o : 0 < h) {X Y} {S : Set L.Place} {a : ℝ} (pos : 0 ≤ a)
    (l : ∀ v ∈ S, a ≤ (rk X + rk Y - thickDist D (p, v) h X Y) / 2) :
    a * (Real.log p / p * (placesOver D p).real S) ≤ common h ((Real.log p / p) • D.div p) X Y := by
  have w := weight_pos p
  simp only [thickDist, ← mul_assoc] at l
  generalize Real.log p / p = t at *
  have : common h (t • D.div p) X Y = t * common (h * t) (D.div p) X Y := by simp only [common, smul_smul, map_smul, smul_eq_mul]; field_simp
  rw [this, mul_left_comm, common_eq (mul_pos o w) (D.div_nonneg p), ← integral_placesOver]
  refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (measureReal_mono (s₁ := S) (fun v m => l v m)) pos).trans
    (mul_meas_ge_le_integral_of_nonneg (.of_forall fun v => locDist_le_rk ..) (((integrable_const _).sub ?_).div_const _) a)) w.le
  exact .of_mem_Icc 0 (dist X Y) (measurable_locDist X Y measurable_id ((measurable_order _).const_mul _)).aemeasurable
    (.of_forall fun v => ⟨locDist_nonneg .., locDist_le ..⟩)

variable {D : PrimeDivisors L Nat.Primes} {θ : Classes D .line} {A : Flow.line → L.Sub Unit} {r c : ℝ}

theorem exists_cells_common (code : θ.IsCode A) (rank : ∀ z, rk (A z) = r) (pos : 0 < r)
    (heavy : ∀ᶠ P in atTop, c ≤ (window D θ.length P).real θ.givenSet) {a : ℝ} (l : a < r * c) :
    ∃ h > 0, ∃ (s : Finset (Metric.closedBall (1 : Flow.line) |θ.length|)) (V : _ → ℝ → L.Div),
      (∀ τ P, V τ P ∈ Icc 0 (windowDiv D θ.length P)) ∧ (∀ P, ∑ τ ∈ s, V τ P = windowDiv D θ.length P) ∧
      ∀ᶠ P in atTop, a ≤ ∑ τ ∈ s, common h (V τ P) (A 1) (A (τ.1 * Flow.line.real (-P))) := by
  classical
  obtain ⟨ε, e, small, l⟩ : ∃ ε > 0, ε < r ∧ a < (r - ε) * (c - ε) :=
    ((eventually_lt_nhds pos).and (ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa))).exists_gt
  obtain ⟨h, o, cross⟩ := code.crosses ε e
  obtain ⟨δ, d, cont⟩ := Metric.uniformContinuous_iff.1 code.uniformContinuous ε e
  obtain ⟨s, cover⟩ := (isCompact_closedBall (1 : Flow.line) |θ.length|).elim_nhds_subcover' (fun z _ => Metric.ball z δ) fun z _ => Metric.ball_mem_nhds z d
  have : Nonempty (Metric.closedBall (1 : Flow.line) |θ.length|) := ⟨1, by simp⟩
  have cell P p (m : p ∈ primesIn θ.length P) : ∃ τ ∈ s, dist (Flow.line.real (P - Real.log p)) τ.1 < δ := by
    simp only [mem_primesIn, mem_Ico] at m
    obtain ⟨τ, m, l⟩ := mem_iUnion₂.1 (@cover (Flow.line.real (P - Real.log p)) (by simp [Flow.line.dist_eq]; grind))
    exact ⟨τ, m, l⟩
  choose! q mem near using cell
  refine ⟨h, o, s, fun τ P => ∑ p ∈ primesIn θ.length P with q P p = τ, (Real.log p / p) • D.div p, fun τ P => ⟨sum_primes_nonneg _ _,
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) fun p _ _ => by simpa using sum_primes_nonneg D {p}⟩,
    fun P => Finset.sum_fiberwise_of_maps_to (mem P) _, ?_⟩
  filter_upwards [heavy, cross 1] with P heavy cross
  simp only [Flow.exp_one, mul_one, one_mul] at cross
  set B := {x ∈ θ.givenSet | ε < thickDist D x h (A 1) (A (θ.cls x)⁻¹)}
  have good : c - ε ≤ (window D θ.length P).real (θ.givenSet \ B) :=
    (sub_le_sub heavy (ENNReal.toReal_le_of_le_ofReal e.le cross)).trans (le_measureReal_sdiff ..)
  refine (l.le.trans (mul_le_mul_of_nonneg_left good (sub_pos.2 small).le)).trans ?_
  rw [measureReal_def, window_apply, ENNReal.toReal_sum fun _ _ => by finiteness, Finset.mul_sum, ← Finset.sum_fiberwise_of_maps_to (mem P)]
  refine Finset.sum_le_sum fun τ _ => ?_
  rw [common_sum D o.le fun p => (weight_pos p).le]
  refine Finset.sum_le_sum fun p hp => ?_
  obtain ⟨m, rfl⟩ := Finset.mem_filter.1 hp
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (weight_pos p).le]
  refine le_common D p o (sub_pos.2 small).le fun v k => ?_
  have h1 := not_lt.1 fun l => k.2 ⟨k.1, l⟩
  have h2 := @cont (θ.cls (p, v))⁻¹ (q P p * Flow.line.real (-P)) (lt_of_eq_of_lt (by simp [Flow.line.dist_eq, θ.pos_cls]; ring_nf) (near P p m))
  have h3 := locDist_le_add v (h * (Real.log p / p * order (D.div p) v)) (A 1) (A (q P p * Flow.line.real (-P))) (A 1) (A (θ.cls (p, v))⁻¹)
  rw [dist_self, dist_comm] at h3
  simp only [rank, thickDist] at h1 ⊢
  linarith

theorem mean_le (code : θ.IsCode A) (rank : ∀ z, rk (A z) = r) (pos : 0 < r) (heavy : ∀ᶠ P in atTop, c ≤ (window D θ.length P).real θ.givenSet)
    {𝒰} (Λ : ModelUltralimit 𝒰 (fun _ => L) (fun _ => 1) L₁) (φ : Ext L₁ L') {P : ℕ → ℝ} (far : Tendsto P 𝒰 atTop) {V X} {Y : Flow.line → _}
    (hV : ∀ n, Λ.term n V = windowDiv D θ.length (P n)) (hX : Λ.To (fun _ => A 1) X) (hY : ∀ σ, Λ.To (fun n => A (σ * Flow.line.real (-P n))) (Y σ))
    {f : L'.Place → ℝ} (m : Measurable f) (b : ∀ v, |f v| ≤ 1)
    (l : ∀ v, ∀ σ ∈ Metric.closedBall 1 |θ.length|, rk (val v (φ X) ⊓ val v (φ (Y σ))) ≤ f v) : r * c ≤ ∫ v, order (φ.div V) v * f v := by
  refine le_of_forall_lt_imp_le_of_dense fun a lt => ?_
  obtain ⟨h, o, s, W, mem, sum, large⟩ := exists_cells_common code rank pos heavy lt
  choose U p e using fun τ => exists_div_le Λ (fun n => (mem τ (P n)).1) fun n => (mem τ (P n)).2
  obtain rfl : V = ∑ τ ∈ s, U τ := Λ.div_ext (by simp [hV, e, sum])
  have i (V : L'.Div) := (integrable_order V).mul_bdd m.aestronglyMeasurable (.of_forall b)
  rw [map_sum, integral_congr_ae (g := fun v => ∑ τ ∈ s, order (φ.div (U τ)) v * f v)
    ((ae_order_sum s fun τ => φ.div_nonneg (p τ)).mono fun v e => by simp only [e, Finset.sum_mul]), integral_finsetSum _ fun _ _ => i _]
  refine le_trans (b := ∑ τ ∈ s, common h (U τ) X (Y τ)) (ge_of_tendsto (tendsto_finsetSum _ fun τ _ => ?_) (far.eventually large))
    (Finset.sum_le_sum fun τ _ => ?_)
  · simpa [common, e] using (((Λ.tendsto_divisorDegree (U τ)).mul (hX.tendsto_rk.add (hY τ).tendsto_rk)).sub
      ((tendsto_lenDist Λ hX (hY τ) (smul_nonneg o.le (p τ))).div_const h)).div_const 2
  · simpa only [common, lenDist, ← map_smul φ.div, φ.divisorDegree_div, φ.distAt_eq, φ.rk_eq] using common_le o (φ.div_nonneg (p τ)) (i _) (l · τ τ.2)

end GaussianFoundations.Integers.Interpolation
end
end

-- Integers/Interpolation/OpenSets.lean
section
noncomputable section
namespace GaussianFoundations.Integers.Interpolation
open Filter Topology MeasureTheory Sheaf Places Set
variable {L : Lin} [World L] [Sheaves L] [Places L] {ι : Type} [Finite ι]

theorem subset_of_ae {O E : Set L.Place} (o : IsOpen O) (c : IsClosed E) (h : ∀ᵐ v, v ∈ O → v ∈ E) : O ⊆ E :=
  sdiff_eq_empty.1 ((o.sdiff c).eq_empty_of_measure_zero (ae_le_set.1 h))

theorem nonempty_interior {α : Type} {E : α → Set L.Place} (cl : ∀ a, IsClosed (E a)) {J : L.Place → ENNReal} (m : Measurable J)
    [IsFiniteMeasure (volume.withDensity J)] {c} (pos : 0 < c) (h : ∀ s : Finset α, c ≤ volume.withDensity J (⋂ a ∈ s, E a)) :
    (interior (⋂ a, E a)).Nonempty := by
  classical
  obtain ⟨D, sub, count, most⟩ := (volume.withDensity J).exists_ae_subset_biUnion_countable (C := range fun a => (E a)ᶜ)
    (forall_mem_range.2 fun a => (cl a).measurableSet.compl)
  have := count.to_subtype
  choose a e using fun s : D => sub s.2
  have meas : MeasurableSet (⋂ s, E (a s)) := .iInter fun _ => (cl _).measurableSet
  have large : c ≤ volume.withDensity J (⋂ s, E (a s)) := by
    rw [iInter_eq_iInter_finset, Antitone.measure_iInter (s := fun t : Finset D => ⋂ s ∈ t, E (a s)) (fun _ _ l => biInter_subset_biInter_left l)
      (fun t => (isClosed_biInter fun _ _ => cl _).nullMeasurableSet) ⟨∅, measure_ne_top _ _⟩]
    exact le_iInf fun t => by simpa only [Finset.set_biInter_finset_image] using h (t.image a)
  obtain ⟨g, cont, eq⟩ := Orders.exists_continuous (m.indicator meas)
  refine Nonempty.mono (interior_maximal (subset_iInter fun b => subset_of_ae cont.isOpen_support (cl b) ?_) cont.isOpen_support) ?_
  · filter_upwards [eq, (ae_withDensity_iff m).1 (most _ ⟨b, rfl⟩)] with v eq k n
    obtain ⟨t, j⟩ := indicator_apply_ne_zero.1 (eq.trans_ne n)
    by_contra out
    obtain ⟨s, d, x⟩ := k j out
    exact (e ⟨s, d⟩).ge x (mem_iInter.1 t _)
  rw [withDensity_apply _ meas, ← lintegral_indicator meas, lintegral_congr_ae eq] at large
  exact Function.support_nonempty_iff.2 fun z => pos.not_ge (by simpa [z] using large)

theorem nonempty_interior_eq_one {T : Type} [TopologicalSpace T] {I : Set T} (k : IsCompact I) (ne : I.Nonempty) (V : L.Div) {c : ℝ} (pos : 0 < c)
    (Q : Submonoid (L.Place → T → ℝ)) (cont : ∀ q ∈ Q, Continuous ↿q) (bound : ∀ q ∈ Q, ∀ v σ, q v σ ∈ Icc 0 1)
    (mean : ∀ q ∈ Q, ∀ f : L.Place → ℝ, Continuous f → (∀ v, |f v| ≤ 1) → (∀ v, ∀ σ ∈ I, q v σ ≤ f v) → c ≤ ∫ v, order V v * f v) :
    (interior {v | ∃ σ, ∀ q ∈ Q, q v σ = 1}).Nonempty := by
  have m := (measurable_order V).ennreal_ofReal
  have := isFiniteMeasure_withDensity_ofReal (integrable_order V).2
  let E (q : Q) := {v | ∃ σ ∈ I, q.1 v σ = 1}
  have key (q : Q) : IsClosed (E q) ∧ c ≤ (volume.withDensity fun v => .ofReal (order V v)).real (E q) := by
    have cM := k.continuous_sSup (cont q q.2)
    choose σ mem e max using fun v => k.exists_sSup_image_eq_and_ge ne ((cont q q.2).uncurry_left v).continuousOn
    simp only [e] at cM
    have b v := bound q q.2 v (σ v)
    have abs (n : ℕ) v : |q.1 v (σ v) ^ n| ≤ 1 := by rw [abs_pow, abs_of_nonneg (b v).1]; exact pow_le_one₀ (b v).1 (b v).2
    rw [show E q = {v | q.1 v (σ v) = 1} from ext fun v => ⟨fun ⟨τ, i, e⟩ => (b v).2.antisymm (e ▸ max v τ i), fun e => ⟨_, mem v, e⟩⟩]
    have cl := isClosed_eq cM (continuous_const (y := 1))
    rw [← integral_indicator_one cl.measurableSet]
    refine ⟨cl, ge_of_tendsto' (tendsto_integral_of_dominated_convergence (fun _ => 1) (fun n => (cM.fun_pow n).aestronglyMeasurable)
      (integrable_const _) (fun n => .of_forall (abs n)) (.of_forall fun v => ?_)) fun n => ?_⟩
    · obtain e | l := (b v).2.eq_or_lt
      · simp [e]
      · simpa only [indicator_apply, mem_ofPred_eq, l.ne, ite_false] using tendsto_pow_atTop_nhds_zero_of_lt_one (b v).1 l
    rw [integral_withDensity_eq_integral_toReal_smul m (by simp)]
    simpa [order_nonneg] using mean _ (Q.pow_mem q.2 n) _ (cM.fun_pow n) (abs n) fun v τ i => pow_le_pow_left₀ (bound q q.2 v τ).1 (max v τ i) n
  have prod (s : Finset Q) : ∃ q : Q, ∀ v σ, q.1 v σ = 1 → ∀ p ∈ s, p.1 v σ = 1 := by
    induction s using Finset.cons_induction with
    | empty => exact ⟨1, by simp⟩
    | cons p s _ ih =>
      obtain ⟨q, h⟩ := ih
      refine ⟨p * q, fun v σ (e : p.1 v σ * q.1 v σ = 1) => Finset.forall_mem_cons _ _ |>.2 ⟨?_, h v σ ?_⟩⟩ <;>
        nlinarith [(bound p p.2 v σ).1, (bound p p.2 v σ).2, (bound q q.2 v σ).1, (bound q q.2 v σ).2]
  choose q prod using prod
  refine (nonempty_interior (fun q => (key q).1) m (ENNReal.ofReal_pos.2 pos) fun s => (ENNReal.ofReal_le_of_le_toReal (key (q s)).2).trans
    (measure_mono fun v ⟨σ, i, e⟩ => mem_iInter₂.2 fun p h => ⟨σ, i, prod s v σ e p h⟩)).mono (interior_mono fun v h => ?_)
  obtain ⟨σ, -, e⟩ := k.inter_iInter_nonempty (fun q : Q => {σ | q.1 v σ = 1}) (fun q => isClosed_eq ((cont q q.2).uncurry_left v) continuous_const)
    fun s => (mem_iInter.1 h (q s)).imp fun σ e => ⟨e.1, mem_iInter₂.2 (prod s v σ e.2)⟩
  exact ⟨σ, fun q m => mem_iInter.1 e ⟨q, m⟩⟩

theorem eventually_rk_val {α : Type} {O : α → Set L.Place} (o : ∀ i, IsOpen (O i)) (d : Pairwise (Function.onFun Disjoint O)) {X Y : L.Sub ι}
    (x : Bdl X) (y : Bdl Y) : ∀ᶠ i in cocountable, ∀ v ∈ O i, rk (val v X ⊓ val v Y) = rk (X ⊓ Y) := by
  set F := sheaf X ⊔ sheaf Y
  have := isFiniteMeasure_withDensity_ofReal (integrable_locLen F).2
  filter_upwards [mem_cocountable.2 ((Measure.countable_meas_pos_of_disjoint_iUnion (μ := volume.withDensity fun v => .ofReal (locLen F v))
    (fun i => (o i).measurableSet) d).mono (compl_compl _).le)] with i z v m
  have : share F v = sheafCorank F := subset_of_ae (o i) (isClosed_eq (continuous_share F) continuous_const) (by
    filter_upwards [(ae_withDensity_iff (by (have mathRule0 := @GaussianFoundations.Places.measurable_locLen; fun_prop))).1 (measure_eq_zero_iff_ae_notMem.1 (nonpos_iff_eq_zero.1 (not_lt.1 z))), ae_mul_tail_le F,
      ae_tail_zero F] with v z l e m
    refine e.symm.trans ((corank_le_tail ..).eq_of_not_lt' fun h => ?_)
    obtain ⟨b, p, h⟩ := exists_lt_tail h
    exact z (ENNReal.ofReal_pos.2 ((mul_pos p (sub_pos.2 h)).trans_le (l b p.le))).ne' m) m
  simp only [share, sheafCorank, F, image_sup, image_sheaf, Hom.map_sup, sat_sheaf, x, y] at this
  linarith [rk_sup_add_inf X Y, rk_sup_add_inf (val v X) (val v Y), (val v).rk_eq X, (val v).rk_eq Y]

end GaussianFoundations.Integers.Interpolation
end
end

-- Integers/Interpolation/LowPoints.lean
section
noncomputable section
namespace GaussianFoundations.Integers.Interpolation
open Filter Topology MeasureTheory Places Galois GaussianFoundations.Flow
variable {L L₁ L' : Lin} [World L] [World L₁] [World L'] {ι : Type} [Finite ι] {𝒰 : Ultrafilter ℕ} (Λ : ModelUltralimit 𝒰 (fun _ => L) (fun _ => 1) L₁)
  {P : ℕ → ℝ}

theorem exists_neutral {A : line → L.Sub ι} (h : SubspaceFamilyCondition A) (far : Tendsto P 𝒰 atTop) : ∃ Y, Neutral Y ∧ Λ.To (fun n => A (line.real (-P n))) Y := by
  have near ε (e : 0 < ε) : ∃ X Y, Λ.To X Y ∧ Neutral Y ∧ ∀ n, dist (X n) (A (line.real (-P n))) ≤ ε := by
    obtain ⟨C, h⟩ := h ε e
    choose X b d l using fun n => h (line.real (-P n))
    have t := (Real.tendsto_exp_neg_atTop_nhds_zero.comp far).const_mul C
    have k n : Bdl (X n) ∧ ht (X n) / 1 ≤ C * Real.exp (-P n) := ⟨b n, by simpa using l n⟩
    obtain ⟨Y, y⟩ := Λ.exists_lim (X := X) (.of_ht_le ((t.eventually_le_const (lt_add_one _)).mono fun n l => ⟨b n, (k n).2.trans l⟩))
    exact ⟨X, Y, y, neutral_iff_le.2 (mul_zero C ▸ y.ht_le_of_tendsto (.of_forall k) t), d⟩
  obtain ⟨Y, y⟩ := Λ.exists_lim (.of_near fun ε e => (near ε e).imp fun _ ⟨_, t, _, d⟩ => ⟨t.tame, .of_forall d⟩)
  refine ⟨Y, (closed_neutral ι).closure_subset (Metric.mem_closure_iff.2 fun ε e => ?_), y⟩
  obtain ⟨X, B, t, n, d⟩ := near _ (half_pos e)
  exact ⟨B, n, dist_comm B Y ▸ (le_of_tendsto' (t.tendsto_dist y) d).trans_lt (half_lt_self e)⟩

theorem exists_emb {F : SubField L} (ρ : Acts .line F) (h : ∀ (ι : Type) [Finite ι] (B : L.Sub ι), F B → SubspaceFamilyCondition fun u => ρ u B) (far : Tendsto P 𝒰 atTop) :
    ∃ ψ : PartialFieldEmb F L₁, ∀ {ι : Type} [Finite ι] {B : L.Sub ι}, F B → Neutral (ψ B) ∧ Λ.To (fun n => ρ (line.real (-P n)) B) (ψ B) := by
  let ψ {ι : Type} [Finite ι] (B : L.Sub ι) := Λ.lim fun n => ρ (line.real (-P n)) B
  have k {ι : Type} [Finite ι] {B : L.Sub ι} (m : F B) : Neutral (ψ B) ∧ Λ.To (fun n => ρ (line.real (-P n)) B) (ψ B) := by
    obtain ⟨Y, y⟩ := exists_neutral Λ (h ι B m) far
    simpa only [ψ, y.2.lim_eq] using y
  exact ⟨⟨⟨⟨ψ, fun m m' => (((k m).2.inf (k m').2).congr (by simp [m, m'])).lim_eq, fun f _ m => (((k m).2.map f).congr (by simp [m])).lim_eq,
    fun f _ m => (((k m).2.comap f).congr (by simp [m])).lim_eq⟩, fun m => by simpa [m, eq_comm] using (k m).2.tendsto_rk⟩,
    fun g _ m => ((Λ.to_perm g (k m).2).congr (.of_forall fun n => (PartialFieldEmb.map_perm _ g m).symm)).lim_eq⟩, k⟩

variable [Sheaves L'] [Places L']

theorem rk_val_inf {F : SubField L} (σ τ : PartialFieldEmb F L') (v : L'.Place) {X Y : L.Sub Unit} (x : F X) (y : F Y) {g} (i : Indep X (perm g Y)) :
    rk (val v (σ (X ⊓ perm g Y)) ⊓ val v (τ (X ⊓ perm g Y))) = rk (val v (σ X) ⊓ val v (τ X)) * rk (val v (σ Y) ⊓ val v (τ Y)) := by
  obtain ⟨S, i⟩ := i
  have on (σ : PartialFieldEmb F L') := i.imp (σ.on x) (σ.on (F.perm_mem g y))
  have e (σ : PartialFieldEmb F L') : val v (σ (X ⊓ perm g Y)) = val v (σ X) ⊓ val v (σ (perm g Y)) := by simpa [x, y] using val_inf_pow v ⟨S, on σ⟩
  rw [e, e, inf_inf_inf_comm, Indep.rk_inf ⟨S, (On _).inf (on_val v (on σ).1) (on_val v (on τ).1), (On _).inf (on_val v (on σ).2) (on_val v (on τ).2)⟩]
  simp only [PartialFieldEmb.map_perm _ g y, val_perm, ← Hom.map_inf, Emb.rk_eq]

variable {Θ : Theta L} (F : Above Θ .line)

def givenSet (φ : Ext L L') (ψ : PartialFieldEmb F.field L') : Set L'.Place :=
  interior {v | ∃ σ, ∀ B : L.Sub Unit, F.field B → val v (φ B) = val v (ψ (F.act σ B))}

structure IsLow (φ : Ext L L') (C : Constants L') (ψ : PartialFieldEmb F.field L') : Prop where
  const {ι : Type} [Finite ι] {B : L.Sub ι} : F.field B → C (ψ B)
  fix {ι : Type} [Finite ι] {B : L.Sub ι} : Neutral B → ψ B = φ B
  nonempty : (givenSet F φ ψ).Nonempty

variable {F} in
theorem pure_of_given {φ : Ext L L'} {ψ v} (h : v ∈ givenSet F φ ψ) : ∃ σ, (∀ t, val v (φ (Θ.A t)) = val v (ψ (Θ.A (t + line.pos σ)))) ∧
    ∀ B : L.Sub Unit, F.field B → val v (φ B) = val v (ψ (F.act σ B)) :=
  (interior_subset h).imp fun σ e => ⟨fun t => F.act_theta σ t ▸ e _ (F.le (Θ.mem t)), e⟩

variable [Sheaves L] [Places L] {θ : Classes Θ.primes .line} (code : ∀ (ι : Type) [Finite ι] (B : L.Sub ι), F.field B → θ.IsCode fun u => F.act u B)
  (j : Ext L L₁) (φ : Ext L₁ L') (diag : ∀ {ι : Type} [Finite ι] (X : L.Sub ι), Λ.To (fun _ => X) (j X))
include code diag

theorem exists_low {C : Constants L'} (const : ∀ (ι : Type) [Finite ι] (X : L₁.Sub ι), Neutral X → C (φ X)) (far : Tendsto P 𝒰 atTop) :
    ∃ ψ : PartialFieldEmb F.field L₁, IsLow F (φ.comp j) C (φ.toFieldEmbedding.compPartialFieldEmb ψ) ∧ ∀ t, Λ.To (fun n => Θ.A (t + -P n)) (ψ (Θ.A t)) := by
  obtain ⟨ψ, k⟩ := exists_emb Λ F.act (fun ι _ B m => (code ι B m).cheap) far
  refine ⟨ψ, ⟨fun m => const _ _ (k m).1, fun n => congrArg (φ ·) ((k (F.act.constants_le n)).2.unique (by simpa [n] using diag _)), ?_⟩,
    fun t => by simpa [F.act_theta] using (k (F.le (Θ.mem t))).2⟩
  obtain ⟨V, -, hV⟩ := exists_div_le Λ (D := Θ.primes) (ℓ := θ.length) (P := P) (fun _ => sum_primes_nonneg _ _) fun _ => le_rfl
  obtain ⟨c, pos, heavy⟩ : ∃ c > 0, ∀ᶠ P in atTop, c ≤ (window Θ.primes θ.length P).real θ.givenSet :=
    have ⟨c, p, h⟩ := θ.heavy
    ⟨c.toReal, ENNReal.toReal_pos p.ne' (ne_top_of_le_ne_top (measure_ne_top _ _) h.exists.choose_spec), h.mono fun _ => ENNReal.toReal_mono (measure_ne_top _ _)⟩
  let q (B : L.Sub Unit) (v : L'.Place) (σ : line) := rk (val v (φ (j B)) ⊓ val v (φ (ψ (F.act σ B)))) / rk B
  let Q : Submonoid (L'.Place → line → ℝ) := ⟨⟨q '' {B | F.field B ∧ 0 < rk B}, by
    rintro _ _ ⟨X, x, rfl⟩ ⟨Y, y, rfl⟩
    obtain ⟨g, i⟩ := exists_indep X Y
    refine ⟨X ⊓ perm g Y, ⟨F.field.inf x.1 (F.field.perm_mem g y.1), by simpa [i.rk_inf] using mul_pos x.2 y.2⟩, funext₂ fun v σ => ?_⟩
    simp only [q, Pi.mul_apply, div_mul_div_comm, i.rk_inf, Emb.rk_eq]
    exact congrArg (· / _) (rk_val_inf ((φ.comp j).toFieldEmbedding.toPartialFieldEmb _) ((φ.toFieldEmbedding.compPartialFieldEmb ψ).comp (F.act σ) fun _ _ _ => F.act.mem σ) v x.1 y.1 i)⟩,
    ⊤, by simp, by ext; simp [q]⟩
  refine Set.Nonempty.mono (interior_mono (s := {v | ∃ σ, ∀ q ∈ Q, q v σ = 1}) fun v ⟨σ, h⟩ => ⟨σ, fun B m => ?_⟩)
    (nonempty_interior_eq_one (isCompact_closedBall (1 : line) |θ.length|) ⟨1, by simp⟩ (φ.div V) pos Q ?_ ?_ ?_)
  rotate_left
  · rintro _ ⟨B, ⟨m, p⟩, rfl⟩
    have := continuous_dist_val₂ (X := fun _ => φ (j B)) continuous_fst continuous_const
      ((φ.continuous.comp (ψ.continuous (fun σ => F.act.mem σ m) (F.act.continuous m))).comp continuous_snd)
    refine (((continuous_const (y := rk B)).sub (this.div_const 2)).congr fun x => ?_).div_const _
    simp [dist_eq_two_mul_excess, excess_eq_rank_sub_rank_inf₂, m] <;> rfl
  · rintro _ ⟨B, ⟨m, p⟩, rfl⟩ v σ
    exact ⟨div_nonneg (rk_nonneg _) p.le, (div_le_one p).2 ((rk_mono inf_le_left).trans (by simp))⟩
  · rintro _ ⟨B, ⟨m, p⟩, rfl⟩ f cont b l
    have := mean_le (code _ B m) (fun z => (F.act z).rk_eq m) p heavy Λ φ far (Y := fun σ => ψ (F.act σ B)) (X := j B) hV (by simpa [m] using diag B)
      (fun σ => by simpa [m] using (k (F.act.mem σ m)).2) (f := fun v => rk B * f v) (by fun_prop)
      (fun v => by rw [abs_mul, abs_of_pos p]; exact (mul_le_of_le_one_right p.le (b v)).trans (rk_le_one B)) fun v σ i => (div_le_iff₀' p).1 (l v σ i)
    simpa only [mul_left_comm _ (rk B), integral_const_mul, mul_le_mul_iff_right₀ p] using this
  obtain z | p := (rk_nonneg B).eq_or_lt'
  · simp [rk_eq_zero.1 z]
  have e := (div_eq_one_iff_eq p.ne').1 (h _ ⟨B, ⟨m, p⟩, rfl⟩)
  exact (eq_of_le_of_rk_le inf_le_left (e.ge.trans' (by simp))).symm.trans (eq_of_le_of_rk_le inf_le_right (e.ge.trans' (by simp [m])))

theorem frequently_low (c : Curve L' .line) (theta : ∀ z, c.A z = φ (j (Θ.A (line.pos z))))
    (const : ∀ (ι : Type) [Finite ι] (X : L₁.Sub ι), Neutral X → c.C (φ X)) :
    ∃ᶠ y : c.Point in c.generic, ∃ ψ s, IsLow F (φ.comp j) c.C ψ ∧ ∀ z, y (c.A z) = ψ (Θ.A (line.pos (z * s))) := by
  have far {t : ℝ} (p : 0 < t) : Tendsto (fun n : ℕ => n * t) 𝒰 atTop := (tendsto_natCast_atTop_atTop.atTop_mul_const p).mono_left Λ.le_atTop
  choose ψ low lim using fun i : ℝ => exists_low Λ F code j φ @diag const (far i.exp_pos)
  let O i := givenSet F (φ.comp j) (φ.toFieldEmbedding.compPartialFieldEmb (ψ i))
  have disjoint : Pairwise (Function.onFun Disjoint O) := (pairwise_disjoint_on O).2 fun i k l => Set.disjoint_left.2 fun v h h' => by
    obtain ⟨σ, e, -⟩ := pure_of_given h
    obtain ⟨τ, e', -⟩ := pure_of_given h'
    obtain ⟨Y, n, y⟩ := exists_neutral Λ (code _ _ (F.le (Θ.mem (line.pos τ - line.pos σ)))).cheap (far (sub_pos.2 (Real.exp_lt_exp.2 l)))
    refine (c.gap_pos.trans_le (c.gap_le 1 (const _ _ n))).ne' ?_
    rw [theta, φ.dist_eq, ← dist_eq_zero.2 ((e 0).symm.trans (e' 0)),
      c.dist_val_const v ((low i).const (F.le (Θ.mem _))) ((low k).const (F.le (Θ.mem _)))]
    refine (tendsto_nhds_unique ((diag _).tendsto_dist y) (((lim i _).tendsto_dist (lim k _)).congr fun n => ?_)).trans (φ.dist_eq ..).symm
    rw [← (F.act (line.real (n * i.exp - line.pos σ))).dist_eq (F.le (Θ.mem _)) (F.le (Θ.mem _))]
    simp only [F.act_theta, line.pos_real, line.pos_one]; ring_nf
  refine c.frequently (p := fun Y => ∃ ψ s, IsLow F (φ.comp j) c.C ψ ∧ ∀ z, Y z = ψ (Θ.A (line.pos (z * s)))) fun D G hD cD cG => ?_
  have := cG.to_subtype
  have keeps n (g : Fin n → G) K (m : D K) : ∀ᶠ i in cocountable, ∀ z : Fin n → line, ∀ v ∈ O i,
      rk (val v (.pi fun k => perm (g k) (c.A (z k))) ⊓ val v K) = rk ((Lin.Sub.pi fun k => perm (g k) (c.A (z k))) ⊓ K) := by
    refine eventually_closed (.of_forall fun i => ?_) fun z =>
      eventually_rk_val (fun _ => isOpen_interior) disjoint (Bdl.pi fun k => Invariant.bdl_perm _ (c.bdl _)) (c.finiteHeight_of_const (hD m))
    simp only [Set.ofPred_forall]
    have cc : Continuous fun z : Fin n → line => Lin.Sub.pi fun k => perm (g k) (c.A (z k)) :=
      Lin.Sub.continuous_piSub.comp (continuous_pi fun k => (perm (g k)).continuous.comp (c.uniformContinuous.continuous.comp (continuous_apply k)))
    exact isClosed_biInter fun v _ => isClosed_eq
      (continuous_rk.comp (((val v).continuous.comp cc).inf continuous_const))
      (continuous_rk.comp (cc.inf continuous_const))
  obtain ⟨i, generic⟩ := (eventually_countable_forall.2 fun n => eventually_countable_forall.2 fun g =>
    (eventually_countable_ball (cD (Fin n × Unit))).2 (keeps n g)).exists
  obtain ⟨v, m⟩ := (low i).nonempty
  obtain ⟨s, e, -⟩ := pure_of_given m
  have k t := (low i).const (F.le (Θ.mem t))
  refine ⟨_, ⟨fun z => k _, fun n g z K hg hK => ?_⟩, ⟨v, 1, fun z => by simpa [theta] using e _⟩, _, s, low i, fun _ => rfl⟩
  rw [← generic n (fun k => ⟨g k, hg k⟩) K hK z v m, ← (val v).rk_eq,
    val_inf v (c.C.neutral (c.C.pi fun _ => c.C.perm _ (k _))) (c.C.neutral (hD hK))]
  simp only [Lax.map_pi, val_perm, line.pos_mul, ← e, theta, Ext.comp_apply]

end GaussianFoundations.Integers.Interpolation
end
end

-- Integers/Minimality/ThinLayers.lean
section
namespace GaussianFoundations.Integers.Minimal
open Lin.Sub Sheaf Places Filter Topology MeasureTheory Set Graphs Curve
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z}

def Layers (P : Class L) (I : Set Z) (m : ℝ) (w T : c.Point → L.Place → ℝ) : Prop :=
  ∀ ⦃J' J⦄, c.MovingDivIn P J' → c.MovingDivIn P J → ∀ᶠ y in c.generic, (∀ᵐ v, J y v - J' y v ∈ Icc 0 (T y v)) →
    m * ∫ v in y.Ω I, (J y v - J' y v) ≤ ∫ v, (J y v - J' y v) * w y v

theorem tendsto_sum_unpair {t : ℕ → ℝ} (h : ∀ i, 0 ≤ t i) {i} (p : 0 < t i) : Tendsto (fun n => ∑ a ∈ Finset.range n, t a.unpair.1) atTop atTop :=
  (not_summable_iff_tendsto_nat_atTop_of_nonneg fun _ => h _).1 fun s => p.ne' <| by
    simpa [Function.comp_def] using s.tendsto_atTop_zero.comp (tendsto_atTop_mono (Nat.right_le_pair i) tendsto_id)

variable [RegularDivisors L] {P : Class L} [c.IsSubfield P] {I : Set Z} {w : c.Point → L.Place → ℝ} {T : ℕ → c.Point → L.Place → ℝ} {m M : ℝ}

theorem Layers.fill (h : ∀ i, Layers P I m w (T i)) (t : ∀ i, c.MovingDivIn P (T i)) (pos : ∀ᶠ y in c.generic, ∀ᵐ v, v ∈ y.Ω I → ∃ i, 0 < T i y v)
    (mi : MeasurableSet I) (hw : ∀ᶠ y in c.generic, AEMeasurable (w y) ∧ ∃ C, ∀ v, w y v ∈ Icc 0 C) (T') : Layers P I m w T' := by
  intro J' J j' j
  let G n y v := min (J y v) (J' y v + ∑ a ∈ Finset.range n, T a.unpair.1 y v)
  have g n : c.MovingDivIn P (G n) := j.inf <| by
    induction n with
    | zero => simpa
    | succ n ih => simp only [Finset.sum_range_succ, ← add_assoc]; exact ih.add (t _)
  filter_upwards [eventually_countable_forall.2 fun n => h n.unpair.1 (g n) (g (n + 1)), eventually_countable_forall.2 fun n => (g n).regular,
    eventually_countable_forall.2 fun n => (t n).regular, j.regular, j'.regular, pos, hw] with y h g t j j' pos ⟨mw, C, b⟩ l
  have t0 : ∀ᵐ v, ∀ n, 0 ≤ T n y v := ae_all_iff.2 fun n => (t n).nonneg
  have i {f f'} (a : c.Regular f) (a' : c.Regular f') : Integrable fun v => f v - f' v := a.integrable.sub a'.integrable
  have iw {f f'} (a : c.Regular f) (a' : c.Regular f') : Integrable fun v => (f v - f' v) * w y v :=
    (i a a').mul_bdd mw.aestronglyMeasurable (.of_forall fun v => (Real.norm_of_nonneg (b v).1).trans_le (b v).2)
  have key n : m * ∫ v in y.Ω I, (G n y v - J' y v) ≤ ∫ v, (G n y v - J' y v) * w y v := by
    induction n with
    | zero =>
      have e : ∀ᵐ v, G 0 y v - J' y v = 0 := l.mono fun v l => by simp [G, sub_nonneg.1 l.1]
      rw [integral_eq_zero_of_ae (ae_restrict_of_ae e), integral_eq_zero_of_ae (e.mono fun v e => by simp [e]), mul_zero]
    | succ n ih =>
      have := add_le_add (h n (t0.mono fun v p => by have := p n.unpair.1; simp only [G, Finset.sum_range_succ]; grind)) ih
      rw [← mul_add, ← integral_add (i (g _) (g _)).restrict (i (g _) j').restrict, ← integral_add (iw (g _) (g _)) (iw (g _) j')] at this
      simpa only [← add_mul, sub_add_sub_cancel]
  refine le_of_tendsto' (x := atTop) (Tendsto.const_mul m ?_) fun n => (key n).trans <| integral_mono (iw (g n) j') (iw j j') fun v =>
    mul_le_mul_of_nonneg_right (by simp [G]) (b v).1
  refine tendsto_integral_of_dominated_convergence _ (fun n => (i (g n) j').restrict.1) (i j j').restrict (fun n => ae_restrict_of_ae ?_)
    ((ae_restrict_iff' (y.measurableSet_Ω mi)).2 ?_)
  · filter_upwards [l, t0] with v l p
    have := (Finset.range n).sum_nonneg fun a _ => p a.unpair.1
    simp only [G, Real.norm_eq_abs]; grind
  · filter_upwards [pos, t0] with v pos p m
    obtain ⟨i, q⟩ := pos m
    exact tendsto_nhds_of_eventually_eq (((tendsto_sum_unpair p q).eventually_ge_atTop (J y v - J' y v)).mono fun n l => by simp [G]; linarith)

variable [MovingDivisors c] [PurePlaces c] {X X' S : L.Sub Unit}

theorem regular_off {J} (j : c.MovingDivIn P J) (mi : MeasurableSet I) : ∀ᶠ y in c.generic, c.Regular ((y.Ω I)ᶜ.indicator (J y)) := by
  filter_upwards [j.regular, j.coe_of, (Div.of J).coe_part mi] with y r e p
  exact regular_compl r (c.C.regularLaws.congr (Div.regular _ y) (p.trans e.indicator))

theorem Layers.thin (t : ∀ i, c.MovingDivIn P (T i)) (pos : ∀ i, ∀ᶠ y in c.generic, ∀ᵐ v, v ∈ y.Ω I → 0 < T i y v)
    (lim : ∀ᶠ y in c.generic, Tendsto (fun i => ∫ v, T i y v) atTop (𝓝 0)) (mi : MeasurableSet I) (x : c.Expr X) (x' : c.Alg X') (s : c.Alg S)
    (ox : On c.σ.sitesᶜ X) (ox' : On c.σ.sitesᶜ X') (os : On c.σ.sitesᶜ S) (r : rk X' = rk X) (hM : 0 ≤ M)
    (h : ∀ U, P U → m ≤ exc U S + M * exc X' U) (T') :
    Layers P I m (fun (y : c.Point) v => excessAtDepth X (y S) v 0 + M * (y.Ω I).indicator (excessAtDepth X (y X') · 0) v) T' := by
  let w (y : c.Point) v a := excessAtDepth X (y S) v a + M * (y.Ω I).indicator (excessAtDepth X (y X') · a) v
  have e y v a : w y v a = excessAtDepth X (y S) v a + M * ((y.Ω I).indicator 1 v * excessAtDepth X (y X') v a) := by by_cases m : v ∈ y.Ω I <;> simp [w, m]
  have mw y {f : L.Place → ℝ} (i : Integrable f) : AEMeasurable fun v => w y v (f v) := by
    have := measurable_one.indicator (β := ℝ) (y.measurableSet_Ω mi)
    have : Measurable fun p : L.Place × ℝ => w y p.1 p.2 := by simp only [e]; (have mathRule0 := @GaussianFoundations.Graphs.measurable_excessAtDepth; fun_prop)
    exact this.comp_aemeasurable' (f := fun v => (v, f v)) (aemeasurable_id.prodMk i.aemeasurable)
  have b y v a : w y v a ∈ Icc 0 (1 + M * 1) := by
    have l Y : excessAtDepth X Y v a ≤ 1 := (excessAt_le_excess ..).trans ((excess_le_rk₂ ..).trans (rk_le_one _))
    exact ⟨add_nonneg (by simp) (mul_nonneg hM (indicator_nonneg (by simp) _)), add_le_add (l _) (mul_le_mul_of_nonneg_left (indicator_apply_le' (fun _ => l _) (by simp)) hM)⟩
  have nb y v a := (Real.norm_of_nonneg (b y v a).1).trans_le (b y v a).2
  have one i : Layers P I m (fun y v => w y v (T i y v)) (T i) := fun J' J j' j => by
    filter_upwards [layer j' j x x' s ox ox' os r hM h, regular_off j mi, j.regular, j'.regular, (t i).regular] with y key off j j' t l
    set G := J' y ⊔ (y.Ω I)ᶜ.indicator (J y)
    have g : c.Regular G := c.C.regularLaws.sup j' off
    have e : J y - G =ᵐ[volume] (y.Ω I).indicator fun v => J y v - J' y v := by
      filter_upwards [l, j'.nonneg] with v l (p : 0 ≤ J' y v)
      by_cases m : v ∈ y.Ω I <;> simp [G, m, p, sub_nonneg.1 l.1]
    have i₁ := integrable_excessUpToDepth X (y S) (j.integrable.sub j'.integrable)
    have i₂ := (integrable_excessUpToDepth X (y X') (j.integrable.sub g.integrable)).const_mul M
    rw [← integral_indicator (y.measurableSet_Ω mi), ← integral_congr_ae e]
    refine (key G g (.of_forall fun _ => le_sup_left) ?_).trans ?_
    · filter_upwards [l, j.nonneg] with v l p using sup_le (sub_nonneg.1 l.1) (indicator_apply_le' (fun _ => le_rfl) fun _ => p)
    rw [excMod, excMod, ← integral_const_mul, ← integral_add i₁ i₂]
    refine integral_mono_ae (i₁.add i₂) ((j.integrable.sub j'.integrable).mul_bdd (mw y t.integrable).aestronglyMeasurable (.of_forall fun _ => nb ..)) ?_
    filter_upwards [l, e] with v l e
    have k Y := (excessUpToDepth_le_mul X Y v l.1).trans (mul_le_mul_of_nonneg_left (monotone_excAt X Y v l.2) l.1)
    rw [e]; by_cases m : v ∈ y.Ω I <;> simp [w, m] <;> nlinarith [k (y S), k (y X')]
  intro J' J j' j
  have all i := Layers.fill (fun _ => one i) (fun _ => t i) (by simpa using pos i) mi
    ((t i).regular.mono fun y r => ⟨mw y r.integrable, _, fun _ => b ..⟩) T' j' j
  filter_upwards [eventually_countable_forall.2 all, eventually_countable_forall.2 fun i => (t i).regular, lim, j.regular, j'.regular]
    with y all t lim j j' l
  obtain ⟨f, -, lim⟩ := exists_subseq (fun i => (t i).integrable) (fun i => (t i).nonneg) lim
  have i := j.integrable.sub j'.integrable
  refine ge_of_tendsto' (x := atTop) ?_ fun n => all (f n) l
  refine tendsto_integral_of_dominated_convergence _ (fun n => i.1.mul (mw y (t _).integrable).aestronglyMeasurable) (i.norm.mul_const (1 + M * 1))
    (fun n => .of_forall fun v => norm_mul_le_of_le le_rfl (nb ..)) ?_
  filter_upwards [lim, ae_all_iff.2 fun n => (t (f n)).nonneg] with v lim p
  have k Y := (continuousWithinAt_excessAtDepth X Y v 0).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨lim, .of_forall p⟩)
  refine .const_mul _ (show Tendsto _ _ (𝓝 (w y v 0)) from ?_)
  simp only [e]; exact (k _).add (((k _).const_mul _).const_mul _)

end GaussianFoundations.Integers.Minimal
end

-- Integers/GaloisExtensions/Main.lean
section
noncomputable section
namespace GaussianFoundations.Integers.Twist
open Filter Topology Galois
variable {L Ω : Lin} [World L] [HasCopies L] [Tensor Ω] [Complete Ω] {Θ : Theta L} {Z : Flow} {K N : SubField Ω}

theorem exists_setting {G : Type} [Group G] [TopologicalSpace G] (T : Above Θ Z) (j : SitedFieldEmbedding L Ω) (E : GalExt K N G) (hK : Θ.field.image j = K)
    (lie : NoSmallSubgroups G) (β : ℝ → PartialFieldEmb N Ω)
    (ext : ∀ {ι : Type} [Finite ι] (t) {X : L.Sub ι}, Θ.field X → β t (j X) = j (T.act (Z.real t) X))
    (flow : ∀ {ι : Type} [Finite ι] {X : Ω.Sub ι}, N X →
      (∀ t, N (β t X)) ∧ β 0 X = X ∧ (∀ s t, β (s + t) X = β t (β s X)) ∧ ∀ t g, β t (E g X) = E g (β t X)) :
    ∃ D : Setting L N.lin G, D.ρ = E.action ∧ (∀ {ι : Type} [Finite ι] (t) (X : N.lin.Sub ι), N.incl (D.β t X) = β t (N.incl X)) ∧
      ∀ {ι : Type} [Finite ι] {X : N.lin.Sub ι}, D.ρ.fixed X → j (D.e X) = N.incl X := by
  subst hK
  obtain ⟨b, hb⟩ : ∃ b : ℝ → SitedFieldEmbedding N.lin N.lin, ∀ {ι : Type} [Finite ι] (t) (X : N.lin.Sub ι), N.incl (b t X) = β t (N.incl X) :=
    ⟨fun t => (N.toLin.comp (β t) fun _ _ _ h => (flow h).1 t).toSitedFieldEmbedding, fun t X => N.incl_toLin ((flow (N.incl_mem X)).1 t)⟩
  have fixed {ι : Type} [Finite ι] {X : N.lin.Sub ι} : E.action.fixed X ↔ ∃ Y, Θ.field Y ∧ j Y = N.incl X := by rw [E.fixed_action]; rfl
  let e := (inverse (j.toPartialFieldEmb Θ.field)).comp (N.incl.toPartialFieldEmb E.action.fixed) fun _ _ _ => fixed.1
  have he {ι : Type} [Finite ι] {X : N.lin.Sub ι} {Y} (y : Θ.field Y) (h : j Y = N.incl X) : e X = Y :=
    (congrArg (inverse (j.toPartialFieldEmb Θ.field) ·) h.symm).trans (inverse_apply _ y)
  have he' {ι : Type} [Finite ι] {X : N.lin.Sub ι} {Y} (y : Θ.field Y) (h : j Y = N.incl X) (t) : e (b t X) = T.act (Z.real t) Y :=
    he (T.apply_mem _ y) (by rw [hb, ← h, ext t y])
  have up {ι : Type} [Finite ι] {Y : L.Sub ι} (y : Θ.field Y) : ∃ X, j Y = N.incl X := (N.exists_incl (E.le ⟨Y, y, rfl⟩)).imp fun _ => .symm
  have f {ι : Type} [Finite ι] (X : N.lin.Sub ι) := flow (N.incl_mem X)
  refine ⟨{
    ρ := E.action, faithful := E.faithful_action, lie, β := b, e, swaps := HasCopies.swaps
    β_zero X := N.incl.eq_iff.1 (by rw [hb, (f X).2.1])
    β_β s t X := N.incl.eq_iff.1 (by simp only [hb, (f X).2.2.1])
    comm t g X := N.incl.eq_iff.1 (by simp only [hb, E.incl_action, (f X).2.2.2])
    const _ _ Y n := (up (Θ.constants_le n)).imp fun X h => ⟨fixed.2 ⟨Y, Θ.constants_le n, h⟩, he (Θ.constants_le n) h⟩
    β_const t X x n := ?_
    generated F h _ _ X x := ?_ }, rfl, hb, fun x => let ⟨_, y, h⟩ := fixed.1 x; (congrArg (j ·) (he y h)).trans h⟩
  all_goals obtain ⟨Y, y, eq⟩ := fixed.1 x
  · exact N.incl.eq_iff.1 (by rw [hb, ← eq, ext t y, T.act.const _ (he y eq ▸ n)])
  have gen {ι : Type} [Finite ι] {Y : L.Sub ι} (y : Θ.field Y) (C)
      (l : ∀ t, Bdl (T.act (Z.real t) Y) ∧ ht (T.act (Z.real t) Y) ≤ C * Real.exp t) : (F.image N.incl).preimage j Y :=
    (up y).imp fun X eq => ⟨h X C ⟨fixed.2 ⟨Y, y, eq⟩, fun t => he' y eq t ▸ l t⟩, eq.symm⟩
  obtain ⟨C, c⟩ := Θ.ht_le
  have : Θ.field ≤ (F.image N.incl).preimage j := fieldOf_le.2
    ⟨fun _ _ _ n => gen (Θ.constants_le n) 0 fun _ => by rw [T.act.const _ n, zero_mul]; exact neutral_iff_le.1 n,
      fun s => gen (Θ.mem s) (C * Real.exp s) fun t => by simpa [T.act_theta, mul_assoc, Real.exp_add] using c (s + t)⟩
  simpa [eq] using this y

variable [Theory] [HasLimits] [HasRoots]

theorem le_range (T : Above Θ Z) (j : SitedFieldEmbedding L Ω) (h : IsGaloisExt (Θ.field.image j) N) : N ≤ j.range := fun _ _ B b =>
  j.range.closed.of_dist fun ε hε => by
    obtain ⟨_, _, _, _, _, _, ⟨E₀⟩⟩ := h
    have r := (rich Θ.constants_le).image j
    obtain ⟨G, _, _, _, _, _, F, E, lie, -, -, -, A, a, d⟩ := exists_lie_near E₀ r b hε
    obtain ⟨α, hα⟩ : ∃ α : ℝ → PartialFieldEmb (Θ.field.image j) Ω,
        ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, Θ.field X → ∀ t, α t (j X) = j (T.act (Z.real t) X) :=
      ⟨fun t => j.compPartialFieldEmb ((T.act (Z.real t)).comp (inverse (j.toPartialFieldEmb Θ.field)) fun _ _ _ x => T.le ((j.toPartialFieldEmb Θ.field).symm_mem x)),
        fun x t => congrArg (fun X => j (T.act _ X)) (inverse_apply (j.toPartialFieldEmb Θ.field) x)⟩
    obtain ⟨β, ext, flow⟩ := ((Theory.out Ω).facts E r).flow α <| by
      rintro ι _ _ ⟨X, x : Θ.field X, rfl⟩
      simp only [hα x, hα (T.apply_mem _ x)]
      exact ⟨fun t => ⟨_, T.apply_mem _ x, rfl⟩, by simp [T.le x], by simp [T.le x, Z.real_add],
        j.continuous.comp ((T.act.continuous (T.le x)).comp Z.continuous_real)⟩
    obtain ⟨D, -, -, he⟩ := exists_setting T j E rfl lie β (fun t _ x => (ext t ⟨_, x, rfl⟩).trans (hα x t))
      fun x => let ⟨a, b, c, _, d⟩ := flow x; ⟨a, b, c, d⟩
    obtain ⟨L', _, φ, i, k, s, hi, -⟩ := D.exists_embedding
    obtain ⟨τ, hτ⟩ := descend D.galExt D.rich D.e φ k s i hi
    obtain ⟨g, e⟩ := D.conjugate (j.compPartialFieldEmb τ) (F.incl.toPartialFieldEmb ⊤) fun x => by simp [hτ x, he x]
    obtain ⟨A, rfl⟩ := F.exists_incl a
    exact ⟨_, ⟨_, trivial, (e A).symm⟩, d⟩

omit [HasCopies L] [Theory] [HasLimits] [HasRoots] in
theorem isGaloisExt_preimage {K : SubField L} {j : SitedFieldEmbedding L Ω} (h : IsGaloisExt (K.image j) N) (l : N ≤ j.range) : IsGaloisExt K (N.preimage j) := by
  have inv {ι : Type} [Finite ι] (X : L.Sub ι) : inverse (j.toPartialFieldEmb ⊤) (j X) = X := inverse_apply (j.toPartialFieldEmb ⊤) trivial
  have (F : SubField Ω) (l : F ≤ j.range) : ((inverse (j.toPartialFieldEmb ⊤)).restrict l).range = F.preimage j := SubField.ext fun _ _ X =>
    ⟨by rintro ⟨Y, y, rfl⟩; obtain ⟨X, -, rfl⟩ := l y; exact (congrArg (fun X => F (j X)) (inv X)).mpr y, fun x => ⟨_, x, inv X⟩⟩
  rw [← this N l, ← K.preimage_image j, ← this _ (h.le.trans l)]
  exact h.map ((inverse (j.toPartialFieldEmb ⊤)).restrict l)

theorem exists_closure (T : Above Θ Z) : ∃ N, IsClosure Θ.field N := by
  obtain ⟨Ω, _, _, j, N, g, max⟩ := (Theory.out L).exists_closure (rich Θ.constants_le)
  refine ⟨_, isGaloisExt_preimage g (le_range T j g), fun Ω' _ _ j' N' g' ι _ Y y => ?_⟩
  obtain ⟨X, -, rfl⟩ := le_range T j' g' y
  simpa using max Ω (.id Ω) _ (((isGaloisExt_preimage g' (le_range T j' g')).image j).image _) ⟨_, ⟨X, y, rfl⟩, rfl⟩

theorem exists_finiteHeight (N : Cover Θ Z) {ι : Type} [Finite ι] {B : L.Sub ι} {ε : ℝ} (b : N.field B) (hε : 0 < ε) :
    ∃ A, N.field A ∧ dist B A < ε ∧ FiniteHeight fun u => N.act u A := by
  obtain ⟨G, _, _, _, _, π, F, E, lie, onto, mem, quot, B', b', d⟩ := exists_lie_near N.galExt (rich Θ.constants_le) b (half_pos hε)
  simp only [Cover.galExt_apply] at mem quot
  have le : F ≤ N.field := fun _ _ _ x => (mem.1 x).1
  have comm {ι : Type} [Finite ι] {X : L.Sub ι} (x : F X) (t u) : N.act u (N.act (Z.real t) X) = N.act (Z.real t) (N.act u X) := by
    simp only [N.act.apply_apply _ _ (le x), Z.real_comm]
  have stable {ι : Type} [Finite ι] {X : L.Sub ι} (x : F X) (t) : F (N.act (Z.real t) X) :=
    mem.2 ⟨N.act.mem _ (le x), fun g k => by rw [comm x, (mem.1 x).2 g k]⟩
  obtain ⟨D, hρ, hβ, he⟩ := exists_setting N.toAbove (.id L) E (SubField.ext (by simp)) lie (fun t => (N.act (Z.real t)).restrict le) (fun _ _ _ => rfl)
    fun x => ⟨stable x, by simp [le x], by simp [le x, Z.real_add], fun t => onto.forall.2 fun g => by
      simp only [PartialFieldEmb.restrict_apply, quot g x, quot g (stable x t), comm x]⟩
  obtain ⟨L', _, φ, i, -, -, hi, dense⟩ := D.exists_embedding
  obtain ⟨g, e⟩ := D.conjugate (i.toPartialFieldEmb ⊤) ((φ.toFieldEmbedding.comp F.incl).toPartialFieldEmb ⊤) fun x => ((hi x).trans (congrArg (φ ·) (he x))).symm
  obtain ⟨B', rfl⟩ := F.exists_incl b'
  obtain ⟨A, C, d', h⟩ := dense B' _ (half_pos hε)
  have a := F.incl_mem A
  refine ⟨_, le a, by linarith [dist_triangle B (F.incl B') (F.incl A), F.incl.dist_eq B' A], C, fun u => ?_⟩
  let k := π ⟨Z.phase u, by simp⟩
  have : i (D.β (Z.pos u) (D.ρ (k * g) A)) = φ (N.act u (F.incl A)) := by
    rw [D.ρ.mul_apply, ← D.comm]
    refine (e _).symm.trans (congrArg (φ ·) ?_)
    rw [hβ, hρ, E.incl_action, quot _ a, PartialFieldEmb.restrict_apply, N.act.apply_apply _ _ (le a), ← Z.real_comm, Z.real_mul_phase]
  obtain ⟨b, l⟩ := this ▸ h (Z.pos u) (k * g)
  exact ⟨φ.bdl_iff.1 b, (φ.ht_eq (φ.bdl_iff.1 b)).ge.trans l⟩

instance : LowTwists := ⟨fun _ => exists_closure, fun N _ _ => exists_finiteHeight N⟩

end GaussianFoundations.Integers.Twist
end
end

-- Integers/Interpolation/InterpolationLemma.lean
section
noncomputable section
namespace GaussianFoundations.Integers.Interpolation
open Filter Topology MeasureTheory Places Set
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [MovingDivisors c] [Graphs c] {X : L.Sub Unit} {s ε ε' π : ℝ}

theorem exists_frequently {α : Type*} {l : Filter α} [CountableInterFilter l] {p : α → ℝ → Prop} (h : ∃ᶠ y in l, ∀ᶠ t in 𝓝[>] 0, p y t) :
    ∃ t > 0, ∃ᶠ y in l, p y t := by
  by_contra! k
  obtain ⟨y, h, k⟩ := (h.and_eventually (eventually_countable_forall.2 fun n : ℕ => k (n + 1 : ℝ)⁻¹ (by positivity))).exists
  obtain ⟨n, h⟩ := ((tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := 1)))).eventually h).exists
  exact k n h

theorem eventually_cuts_graph {y : c.Point} (f : y.Fine) (b : Bdl X) {S : Z → L.Sub Unit} (cont : Continuous S) (k : ∀ σ, c.C (S σ) ∧ rk (S σ) ≤ s)
    {Ω : Set L.Place} (m : MeasurableSet Ω) (e : 0 ≤ ε) (e' : ε < ε') (near : ∀ v ∈ Ω, ∀ σ, y.Pure v σ → exc (val v X) (val v (S σ)) ≤ ε)
    {φ} (p : IsProfile φ) : ∀ᶠ h : ℝ in 𝓝[>] 0, Cuts c X s ε' (h • y.graph φ) (h • Ωᶜ.indicator (y.graph φ)) := by
  let P (φ : Z → ℝ) := ∀ᶠ h : ℝ in 𝓝[>] 0, Cuts c X s ε' (h • y.graph φ) (h • Ωᶜ.indicator (y.graph φ))
  refine (p.compact.induction_on (p := fun K => ∃ E ⊇ K, MeasurableSet E ∧ ∀ φ, IsProfile φ → φ.support ⊆ E → P φ) ?_ ?_ ?_ fun σ _ => ?_).elim
    fun E h => h.2.2 φ p ((subset_tsupport φ).trans h.1)
  · refine ⟨∅, le_rfl, .empty, fun φ _ l => ?_⟩
    simp [P, Function.support_eq_empty_iff.1 (subset_empty_iff.1 l), Cuts.zero]
  · exact fun _ _ l ⟨E, k, h⟩ => ⟨E, l.trans k, h⟩
  · rintro _ _ ⟨E, l, m, h⟩ ⟨E', l', m', h'⟩
    refine ⟨E ∪ E', union_subset_union l l', m.union m', fun φ p l => ?_⟩
    filter_upwards [h _ (p.indicator m) support_indicator_subset, h' _ (p.indicator m.compl) (by rw [support_indicator]; grind)] with t h h'
    simpa only [← smul_add, ← indicator_add', ← y.graph_add, indicator_self_add_compl] using
      h.add h' (.of_forall fun v => by by_cases a : y.offset v ∈ E <;> simp [Curve.Point.graph, a])
  obtain ⟨δ, d, d'⟩ := exists_between e'
  have o := (Metric.isOpen_ball (x := S σ) (ε := δ - ε)).preimage cont
  refine ⟨_, mem_nhdsWithin_of_mem_nhds (o.mem_nhds (by simpa)), _, le_rfl, o.measurableSet, fun φ p l => ?_⟩
  refine eventually_cuts b (f.integrable_graph p.2) (y.graph_nonneg p) (fun h o => y.graph_smul h ▸ f.regular (p.smul o.le)) (k σ).1 (k σ).2 m
    (e.trans d.le) d' fun v a n => ?_
  obtain ⟨u, n⟩ := mul_ne_zero_iff.1 n
  linarith [near v a _ (y.pure_of_unit ((y.unit_nonneg v).lt_of_ne' u)), excess_triangle₄ (val v X) (val v (S (y.offset v))) (val v (S σ)),
    ((val v).excess_spec_le ..).trans (excess_le_dist₂ (S (y.offset v)) (S σ)), Metric.mem_ball.1 (mem_preimage.1 (l n))]

def Takes (y : c.Point) (X : L.Sub Unit) (s ε π : ℝ) : Prop := ∃ (φ : Z → ℝ) (Ω : Set L.Place), IsProfile φ ∧ 0 < ∫ σ, φ σ ∧
  MeasurableSet Ω ∧ π * ∫ σ, φ σ ≤ ∫ v in Ω, y.graph φ v ∧ ∃ S : Z → L.Sub Unit, Continuous S ∧ (∀ σ, c.C (S σ) ∧ rk (S σ) ≤ s) ∧
    ∀ v ∈ Ω, ∀ σ, y.Pure v σ → exc (val v X) (val v (S σ)) ≤ ε

variable [PurePlaces c]

theorem exists_cuts (h : ∃ᶠ y in c.generic, Takes y X s ε π) (b : Bdl X) (e : 0 ≤ ε) (e' : ε < ε') (a : ℝ) :
    ∃ J B, Cuts c X s ε' J B ∧ a < ∫ v, J v ∧ ∫ v, B v ≤ (1 - π) * ∫ v, J v := by
  obtain ⟨t, pos, h⟩ : ∃ t > (0 : ℝ), ∃ᶠ y in c.generic, ∃ J B, Cuts c X s ε' J B ∧ t ≤ ∫ v, J v ∧ ∫ v, B v ≤ (1 - π) * ∫ v, J v ∧
      c.Regular J ∧ ∀ v, J v ≠ 0 → y.Near v := by
    refine exists_frequently ((h.and_eventually c.fine).mono fun y ⟨⟨φ, Ω, p, pos, m, share, S, cont, k, near⟩, f⟩ => ?_)
    obtain ⟨h, cuts, o : 0 < h⟩ := ((eventually_cuts_graph f b cont k m e e' near p).and self_mem_nhdsWithin).exists
    filter_upwards [Ioo_mem_nhdsGT (mul_pos o pos)] with t l
    refine ⟨_, _, cuts, by simpa [integral_const_mul, f.integral_graph p.2.1] using l.2.le, ?_, y.graph_smul h ▸ f.regular (p.smul o.le), fun v n =>
      (y.pure_of_unit ((y.unit_nonneg v).lt_of_ne' (left_ne_zero_of_mul (right_ne_zero_of_mul n)))).near⟩
    simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul, integral_indicator m.compl, setIntegral_compl m (f.integrable_graph p.2),
      f.integral_graph p.2.1]
    nlinarith
  have many (n : ℕ) : ∃ J B, Cuts c X s ε' J B ∧ n • t ≤ ∫ v, J v ∧ ∫ v, B v ≤ (1 - π) * ∫ v, J v ∧ ∀ᶠ y in c.generic, ∀ᵐ v, y.Near v → J v = 0 := by
    induction n with
    | zero => exact ⟨0, 0, .zero, by simp⟩
    | succ n ih =>
      obtain ⟨J, B, k, l, bad, far⟩ := ih
      obtain ⟨y, ⟨J', B', k', l', bad', reg, near⟩, d⟩ := (h.and_eventually far).exists
      refine ⟨_, _, k.add k' (d.mono fun v d => or_iff_not_imp_right.2 (d ∘ near v)), ?_⟩
      rw [integral_add' k.1 k'.1, integral_add' k.2 k'.2, succ_nsmul]
      refine ⟨by linarith, by linarith, ?_⟩
      filter_upwards [far, c.regular_near reg] with y a a'
      filter_upwards [a, a'] with v a a' n using by simp [a n, a' n]
  obtain ⟨n, l⟩ := exists_lt_nsmul pos a
  obtain ⟨J, B, k, l', bad, -⟩ := many n
  exact ⟨J, B, k, l.trans_le l', bad⟩

theorem interpolate (h : ∃ᶠ y in c.generic, Takes y X s ε π) (e : 0 ≤ ε) {τ r ρ : ℝ} (t : 0 < τ) (t' : τ < π) (hr : s < τ * r)
    (hρ : ε < (π - τ) * ρ) : ∃ U, c.Reg U ∧ rk U ≤ r ∧ exc X U ≤ ρ := by
  obtain ⟨η, p, l⟩ : ∃ η > 0, ε + 3 * η < (π - τ) * (ρ - η) := (ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa)).exists_gt
  obtain ⟨X', b, d⟩ := Degrees.dense.exists_dist_lt X p
  obtain ⟨J, B, k, large, bad⟩ := exists_cuts (c := c) (X := X') (s := s) (π := π) (ε := ε + η) (ε' := ε + 2 * η)
    (h.mono fun y ⟨φ, Ω, p, pos, m, share, S, cont, k, near⟩ => ⟨φ, Ω, p, pos, m, share, S, cont, k, fun v a σ u => by
      linarith [near v a σ u, excess_triangle₄ (val v X') (val v X) (val v (S σ)), ((val v).excess_spec_le ..).trans (excess_le_dist₂ X' X), dist_comm X X']⟩)
    b (by positivity) (by linarith) (ht X' / η)
  have pos := (div_nonneg (Degrees.ht_nonneg b) p.le).trans_lt large
  obtain ⟨U, reg, h, h'⟩ := k.exists_regular (ρ := ρ - η) b rfl pos bad t t' hr (by nlinarith [(div_lt_iff₀ p).1 large])
  exact ⟨U, reg, h, by linarith [excess_triangle₄ X X' U, excess_le_dist₂ X X']⟩

end GaussianFoundations.Integers.Interpolation
end
end

-- Motives/Recurrence/MeanInterpolation.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Recurrence
open Filter Topology MeasureTheory Sheaf Places Integers.Interpolation
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : GaussianFoundations.Curve L Z} {J J' : L.Place → ℝ} {X S : L.Sub Unit} {Ω : Set L.Place}
  {a s m τ γ γ' π : ℝ}

structure Gains (c : GaussianFoundations.Curve L Z) (X : L.Sub Unit) (s : ℝ) (J : L.Place → ℝ) (γ : ℝ) : Prop where
  integrable : Integrable J
  out {η} : 0 < η → ∃ G : L.Sheaf Unit, c.CurveSheaves G ∧ sheafCorank G ≤ η ∧ lenMod J G ≤ s * (∫ v, J v) + η ∧
    ∀ H ≤ sheaf X, height (H ⊓ G) ≤ height H + rk X * (∫ v, J v) - γ + η

theorem Gains.zero (l : γ ≤ 0) : Gains c X s 0 γ := ⟨integrable_zero .., fun p => ⟨⊤, by simp [p.le]; intros; linarith⟩⟩

theorem Gains.add (h : Gains c X s J γ) (h' : Gains c X s J' γ') (d : ∀ᵐ v, J v = 0 ∨ J' v = 0) : Gains c X s (J + J') (γ + γ') := by
  refine ⟨h.1.add h'.1, fun p => ?_⟩
  obtain ⟨G, m, k, l, e⟩ := h.out (half_pos p)
  obtain ⟨G', m', k', l', e'⟩ := h'.out (half_pos p)
  have sum (F : L.Sheaf Unit) : lenMod (J + J') F = lenMod J F + lenMod J' F :=
    (integral_congr_ae (d.mono fun v z => by rcases z with z | z <;> simp [z])).trans (integral_add (integrable_lenTo F h.1) (integrable_lenTo F h'.1))
  rw [integral_add' h.1 h'.1]
  refine ⟨G ⊓ G', c.CurveSheaves.inf m m', by linarith [cork_sup_add_cork_inf G G', sheafCorank_nonneg (G ⊔ G')], ?_, fun H x => ?_⟩
  · linarith [sum (G ⊓ G'), lenMod_mono h.1 (inf_le_left : G ⊓ G' ≤ _), lenMod_mono h'.1 (inf_le_right : G ⊓ G' ≤ _)]
  · rw [← inf_assoc]; linarith [e H x, e' (H ⊓ G) (inf_le_left.trans x)]

theorem eventually_gains (b : Bdl X) (i : Integrable J) (p : 0 ≤ J) (reg : ∀ h > (0 : ℝ), c.Regular (h • J)) (k : c.C S) (r : rk S ≤ s)
    (m : MeasurableSet Ω) (near : ∀ v ∈ Ω, J v ≠ 0 → a ≤ rk (val v X ⊓ val v S)) (l : γ < a * ∫ v in Ω, J v) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, Gains c X s (h • J) (h * γ) := by
  have n := c.C.neutral k
  have : ∫ v, J v * rk (image v (sheaf X ⊔ sheaf S)) ≤ ∫ v, (rk X + rk S) * J v - a * Ω.indicator J v := by
    refine integral_mono_of_nonneg (.of_forall fun v => mul_nonneg (p v) (rk_nonneg _)) ((i.const_mul _).sub ((i.indicator m).const_mul _)) (.of_forall fun v => ?_)
    have : a * Ω.indicator J v ≤ rk (val v X ⊓ val v S) * J v := by
      by_cases o : Ω.indicator J v = 0
      · simpa [o] using mul_nonneg (rk_nonneg _) (p v)
      obtain ⟨u, u'⟩ := Set.indicator_apply_ne_zero.1 o
      simpa [u] using mul_le_mul_of_nonneg_right (near v u u') (p v)
    have e := rk_sup_add_inf (val v X) (val v S)
    simp only [image_sup, image_sheaf, b, n.1, Spec.rk_eq] at e ⊢; linear_combination this + J v * e
  rw [integral_sub (i.const_mul _) ((i.indicator m).const_mul _), integral_const_mul, integral_const_mul, integral_indicator m] at this
  filter_upwards [self_mem_nhdsWithin, (tendsto_lenMod_div i (.of_forall p) _).eventually_le_const (this.trans_lt (sub_lt_sub_left l _))] with h (o : 0 < h) thin
  refine ⟨i.smul h, fun {η} z => ?_⟩
  obtain ⟨I, auxiliaryTransform, t⟩ := reg h o
  have lim : Tendsto (fun n => defect (h • J) (I n)) atTop (𝓝 0) := by
    simpa [defect, sheafCorank] using (t.height.sub ((t.cork.const_sub 1).mul_const (∫ v, (h • J) v))).add t.lenMod
  obtain ⟨j, h1, h2, h3⟩ := ((t.cork.eventually_le_const z).and ((t.lenMod.eventually_le_const z).and (lim.eventually_le_const z))).exists
  refine ⟨sheaf S ⊔ I j, c.CurveSheaves.sup (Constants.sheaves_const k) (auxiliaryTransform j), (sheafCorank_anti le_sup_right).trans h1, ?_, fun H x => ?_⟩
  · linarith [lenMod_sup_le t.1 (sheaf S) (I j), lenMod_sheaf t.2 n.1, mul_le_mul_of_nonneg_right r (integral_nonneg_of_ae t.2)]
  have := defect_inf_le (B := 0) (integrable_zero ..) t.1 t.1 (smul_nonneg o.le p) le_sup_right n (I j) x
  have e (F : L.Sheaf Unit) : defect 0 F = height F := by simp [defect]
  have thin : lenMod (h • J) _ ≤ _ := (div_le_iff₀ o).1 thin
  rw [lenMod_sheaf t.2 n.1, e, e] at this
  simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul] at this ⊢
  linarith

theorem Gains.le (h : Gains c X s J γ) (x : Bdl X) {b : ℝ} (hb : ∫ v, J v = b) (pos : 0 < b) (t : 0 ≤ τ)
    (bound : ∀ U, c.Reg U → rk (U ⊓ X) ≤ τ * rk U + m) : γ ≤ ht X + (τ * s + m) * b := le_of_forall_pos_le_add fun ε e => by
  obtain ⟨η, p, small⟩ := exists_pos_mul_lt e (1 + b + 2 * τ)
  obtain ⟨G, auxiliaryTransform, k, l, cost⟩ := h.out p
  have all {δ} (d : 0 ≤ δ) (n : ℕ) : ∀ H ≤ sheaf X ⊓ G, ∃ F ≤ G,
      n * δ * rk (sat H) - height H ≤ τ * ((n + 1) * δ * rk (sat F) - height F) + m * (n * δ) := by
    induction n with
    | zero => exact fun H _ => ⟨⊥, bot_le, by simpa [defect] using defect_nonneg (B := 0) (integrable_zero ..) H⟩
    | succ n ih =>
      intro H h
      obtain ⟨U, reg, le, best⟩ : ∃ U, c.Reg (sat U) ∧ U ≤ G ∧ ∀ F ≤ G,
          (n + 1) * δ * (rk (sat F) - rk (sat (F ⊓ U))) ≤ height F - height (F ⊓ U) ∧
          height U - height (F ⊓ U) ≤ (n + 1) * δ * (rk (sat U) - rk (sat (F ⊓ U))) := by
        have le := Step_le (bot_le (a := G)) (-((n + 1) * δ))
        refine ⟨_, Constants.regular_sat (images_Step (fun s y y' => Constants.regular_step s y y' _) bot_le (by simp) auxiliaryTransform), le, fun F f => ?_⟩
        have above := above_Step (bot_le (a := G)) (-((n + 1) * δ)) (F ⊓ _) bot_le inf_le_right
        have below := below_Step (bot_le (a := G)) (-((n + 1) * δ)) (F ⊔ _) le_sup_right (sup_le f le)
        generalize Step ⊥ G _ = U at *
        simp only [Hom.map_sup, Hom.map_inf] at above below ⊢
        exact ⟨by linear_combination below + height_sup_add_inf F U - (n + 1) * δ * rk_sup_add_inf (sat F) (sat U), by linarith⟩
      obtain ⟨F, f, ih⟩ := ih (H ⊓ U) (inf_le_left.trans h)
      have : rk (sat (H ⊓ U)) ≤ rk (sat U ⊓ X) := rk_mono (by simpa only [Hom.map_inf, sat_sheaf x] using sat.mono (show H ⊓ U ≤ U ⊓ sheaf X by order))
      refine ⟨U, le, ?_⟩
      push_cast; linear_combination ih + (best H (h.trans inf_le_right)).1 + τ * ((best F f).1 + (best F f).2) + δ * (this + bound _ reg)
  obtain ⟨n, large⟩ := exists_nat_gt (b / η)
  have n0 := (div_pos pos p).trans large
  obtain ⟨F, f, main⟩ := all (div_pos pos n0).le n _ le_rfl
  rw [add_mul, one_mul, mul_div_cancel₀ _ n0.ne'] at main
  have up : (b + b / n) * rk (sat F) - height F ≤ s * b + 2 * η := by
    have := defect_nonneg h.1 F
    rw [defect] at this; rw [hb] at this l
    linarith [lenMod_mono h.1 f, mul_le_mul_of_nonneg_left (rk_le_one (sat F)) (div_pos pos n0).le, (div_lt_comm₀ p n0).1 large]
  have near : rk X - η ≤ rk (sat (sheaf X ⊓ G)) := by
    rw [Hom.map_inf, sat_sheaf x]; linarith [sheafCorank_unit G, rk_sup_add_inf X (sat G), rk_le_one (X ⊔ sat G)]
  replace cost := cost _ le_rfl
  rw [hb, height_sheaf x] at cost
  linear_combination main + τ * up + b * near + cost + small.le

variable [MovingDivisors c] [Graphs c]
open Set

theorem eventually_gains_graph {y : c.Point} (f : y.Fine) (b : Bdl X) {S : Z → L.Sub Unit} (cont : Continuous S) (k : ∀ σ, c.C (S σ) ∧ rk (S σ) ≤ s)
    (m : MeasurableSet Ω) {δ : ℝ} (d : 0 < δ) (near : ∀ v ∈ Ω, ∀ σ, y.Pure v σ → exc (val v X) (val v (S σ)) ≤ rk X - a - δ) {φ} (p : IsProfile φ) :
    ∀ γ < a * ∫ v in Ω, y.graph φ v, ∀ᶠ h : ℝ in 𝓝[>] 0, Gains c X s (h • y.graph φ) (h * γ) := by
  let P (φ : Z → ℝ) := ∀ γ < a * ∫ v in Ω, y.graph φ v, ∀ᶠ h : ℝ in 𝓝[>] 0, Gains c X s (h • y.graph φ) (h * γ)
  refine (p.compact.induction_on (p := fun K => ∃ E ⊇ K, MeasurableSet E ∧ ∀ φ, IsProfile φ → φ.support ⊆ E → P φ) ?_ ?_ ?_ fun σ _ => ?_).elim
    fun E h => h.2.2 φ p ((subset_tsupport φ).trans h.1)
  · refine ⟨∅, le_rfl, .empty, fun φ _ l γ g => eventually_nhdsWithin_of_forall fun h o => ?_⟩
    simp [Function.support_eq_empty_iff.1 (subset_empty_iff.1 l)] at g ⊢
    exact .zero (mul_neg_of_pos_of_neg o g).le
  · exact fun _ _ l ⟨E, k, h⟩ => ⟨E, l.trans k, h⟩
  · rintro _ _ ⟨E, l, m, h⟩ ⟨E', l', m', h'⟩
    refine ⟨E ∪ E', union_subset_union l l', m.union m', fun φ p l γ g => ?_⟩
    rw [← indicator_self_add_compl E φ, y.graph_add, integral_add' (f.integrable_graph (p.indicator m).2).integrableOn
      (f.integrable_graph (p.indicator m.compl).2).integrableOn, mul_add, ← sub_lt_iff_lt_add] at g
    obtain ⟨γ', g, g'⟩ := exists_between g
    filter_upwards [h _ (p.indicator m) support_indicator_subset γ' g',
      h' _ (p.indicator m.compl) (by rw [support_indicator]; grind) _ (sub_lt_comm.1 g)] with t h h'
    simpa only [← smul_add, ← y.graph_add, indicator_self_add_compl, ← mul_add, add_sub_cancel] using
      h.add h' (.of_forall fun v => by by_cases a : y.offset v ∈ E <;> simp [Curve.Point.graph, a])
  have o := (Metric.isOpen_ball (x := S σ) (ε := δ)).preimage cont
  refine ⟨_, mem_nhdsWithin_of_mem_nhds (o.mem_nhds (by simpa)), _, le_rfl, o.measurableSet, fun φ p l γ => ?_⟩
  refine eventually_gains b (f.integrable_graph p.2) (y.graph_nonneg p) (fun h o => y.graph_smul h ▸ f.regular (p.smul o.le)) (k σ).1 (k σ).2 m fun v a n => ?_
  obtain ⟨u, n⟩ := mul_ne_zero_iff.1 n
  linarith [near v a _ (y.pure_of_unit ((y.unit_nonneg v).lt_of_ne' u)), excess_triangle₄ (val v X) (val v (S (y.offset v))) (val v (S σ)), (val v).rk_eq X,
    ((val v).excess_spec_le ..).trans (excess_le_dist₂ (S (y.offset v)) (S σ)), Metric.mem_ball.1 (mem_preimage.1 (l n)), excess_eq_rank_sub_rank_inf₂ (val v X) (val v (S σ))]

theorem interpolate_mean [PurePlaces c] (h : ∃ᶠ y in c.generic, Takes y X s (rk X - a) π) (a0 : 0 < a) (t0 : 0 ≤ τ)
    (bound : ∀ U, c.Reg U → rk (U ⊓ X) ≤ τ * rk U + m) : π * a ≤ τ * s + m := by
  by_contra! no
  obtain ⟨η, e, small, no⟩ : ∃ η > 0, η < a / 2 ∧ τ * s + m + 3 * η < π * (a - 2 * η) :=
    ((eventually_lt_nhds (half_pos a0)).and (ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa))).exists_gt
  obtain ⟨X', b, d⟩ := Degrees.dense.exists_dist_lt X e
  obtain ⟨γ, eq⟩ : ∃ γ, γ = τ * s + m + 2 * η := ⟨_, rfl⟩
  obtain ⟨t, pos, h⟩ : ∃ t > (0 : ℝ), ∃ᶠ y in c.generic, ∃ J, Gains c X' s J (γ * ∫ v, J v) ∧ t ≤ ∫ v, J v ∧ c.Regular J ∧ ∀ v, J v ≠ 0 → y.Near v := by
    refine exists_frequently ((h.and_eventually c.fine).mono fun y ⟨⟨φ, Ω, p, pos, meas, share, S, cont, k, near⟩, f⟩ => ?_)
    obtain ⟨h, gains, o : 0 < h⟩ := ((eventually_gains_graph (a := a - 2 * η) f b cont k meas e (fun v a σ u => by
      linarith [near v a σ u, excess_triangle₄ (val v X') (val v X) (val v (S σ)), (val v).excess_spec_le X' X, excess_swap₂ X X', excess_le_dist₂ X X'])
      p (γ * ∫ σ, φ σ) (by nlinarith)).and self_mem_nhdsWithin).exists
    have sum : ∫ v, (h • y.graph φ) v = h * ∫ σ, φ σ := by simp [integral_const_mul, f.integral_graph p.2.1]
    filter_upwards [Ioo_mem_nhdsGT (mul_pos o pos)] with t l
    exact ⟨h • y.graph φ, by rwa [sum, mul_left_comm], sum ▸ l.2.le, y.graph_smul h ▸ f.regular (p.smul o.le), fun v n =>
      (y.pure_of_unit ((y.unit_nonneg v).lt_of_ne' (left_ne_zero_of_mul (right_ne_zero_of_mul n)))).near⟩
  have many (n : ℕ) : ∃ J, Gains c X' s J (γ * ∫ v, J v) ∧ n • t ≤ ∫ v, J v ∧ ∀ᶠ y in c.generic, ∀ᵐ v, y.Near v → J v = 0 := by
    induction n with
    | zero => exact ⟨0, .zero (by simp), by simp⟩
    | succ n ih =>
      obtain ⟨J, k, l, far⟩ := ih
      obtain ⟨y, ⟨J', k', l', reg, near⟩, d⟩ := (h.and_eventually far).exists
      refine ⟨J + J', ?_⟩
      rw [integral_add' k.1 k'.1, succ_nsmul, mul_add]
      refine ⟨k.add k' (d.mono fun v d => or_iff_not_imp_right.2 (d ∘ near v)), by linarith, ?_⟩
      filter_upwards [far, c.regular_near reg] with y a a'
      filter_upwards [a, a'] with v a a' n using by simp [a n, a' n]
  obtain ⟨n, l⟩ := exists_lt_nsmul pos (ht X' / η)
  obtain ⟨J, k, l', -⟩ := many n
  have := k.le (m := m + η) b rfl ((div_nonneg (Degrees.ht_nonneg b) e.le).trans_lt (l.trans_le l')) t0 fun U u => by
    linarith [bound U u, rk_le_rk_add_excess (U ⊓ X') (U ⊓ X), excess_inf_inf U X' U X, excess_self₃ U, excess_le_dist₂ X' X, dist_comm X X']
  rw [eq] at this; linarith [(div_lt_iff₀ e).1 (l.trans_le l')]

end GaussianFoundations.Motives.Recurrence
end
end

-- Motives/PolynomialValues/Defs.lean
section
noncomputable section
namespace GaussianFoundations.Motives
open Filter Topology MeasureTheory Places Set Galois
open Integers (PrimePlace placesOver locDist Acts)
open Rules (IsOpenProfile mass comass)
open scoped ENNReal
variable {L : Lin} [World L]

structure Trimmed (H : ℝ) (X : L.Sub Unit) : Prop where
  bdl : Bdl X
  le {Y} : Bdl Y → Y ≤ X → ht X - ht Y ≤ H * (rk X - rk Y)

def trim (H : ℝ) (X : L.Sub Unit) : L.Sub Unit := step ⊥ X (-H)

section
variable {X Y : L.Sub Unit} {H H' : ℝ}

theorem Trimmed.mono (h : Trimmed H X) (l : H ≤ H') : Trimmed H' X :=
  ⟨h.1, fun b k => (h.2 b k).trans (mul_le_mul_of_nonneg_right l (sub_nonneg.2 (rk_mono k)))⟩

theorem Trimmed.ht_le (h : Trimmed H X) (p : 0 ≤ H) : ht X ≤ H :=
  (by simpa [rk_bot] using h.2 Bdl.bot bot_le : ht X ≤ H * rk X).trans (mul_le_of_le_one_right p (rk_le_one X))

theorem Trimmed.ht_sub_ht_inf_le_mul_exc (h : Trimmed H X) (b : Bdl Y) : ht X - ht (X ⊓ Y) ≤ H * exc X Y := excess_eq_rank_sub_rank_inf₂ X Y ▸ h.2 (Bdl.inf h.1 b) inf_le_left

theorem trimmed_trim (b : Bdl X) (H : ℝ) : Trimmed H (trim H X) :=
  ⟨bundle_step (isSubbundlePair_bot b) _, fun k l => by have := slopesGe_zero.1 (slopesGe_step (isSubbundlePair_bot b) (-H)) _ k bot_le l; unfold trim; linarith⟩

theorem trim_le (b : Bdl X) (H : ℝ) : trim H X ≤ X := step_le (isSubbundlePair_bot b) _
theorem trim_mono (b : Bdl X) (b' : Bdl Y) (l : X ≤ Y) (H : ℝ) : trim H X ≤ trim H Y := step_mono (isSubbundlePair_bot b) (isSubbundlePair_bot b') le_rfl l _
theorem on_trim {S} (b : Bdl X) (o : On S X) (H : ℝ) : On S (trim H X) := on_step (isSubbundlePair_bot b) (On S).bot o _

theorem rk_sub_trim_le (b : Bdl X) (H : ℝ) : H * (rk X - rk (trim H X)) ≤ ht X := mul_quot_step_le_ht (isSubbundlePair_bot b) H

end

variable [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {ι : Type} [Fintype ι]

structure Curve.Profiles (C : Curve D Z) (α : ι → Z → ℝ) : Prop where
  isOpen (g) : IsOpenProfile (α g)
  finite (g) : C.energy (α g) ≠ ∞
  disjoint {g g' z} : 0 < α g z → 0 < α g' z → g = g'

structure Curve.IsLocalizedTestProfile (C : Curve D Z) (ξ ε : ℝ) (α : ι → Z → ℝ) : Prop extends C.Profiles α where
  small : ε ≤ 1 / 4
  mass_pos : 0 < ∑ g, mass (α g)
  pos_mem {g z} : 0 < α g z → Z.pos z ∈ Icc ξ (ξ + ε)
  thin (g z) : α g z ≤ ε
  energy_le : ∑ g, (C.energy (α g)).toReal ≤ ε * (∑ g, mass (α g)) * Real.exp ξ

structure Curve.IsMark (C : Curve D Z) (B : ℝ) (m : L.SubspaceFlag) : Prop where
  markLawSupportedInIcc : m.LawSupportedIn (Icc (-B) B)
  mean : m.mean = 0
  on : m.In (On C.sitesᶜ ·)

structure Background (C : Curve D Z) (w : ℕ) where
  I : Type
  [fintype : Fintype I]
  bound : ℝ
  ψ : I → Z → ℝ
  mark : I → L.SubspaceFlag
  height : ℝ
  bound_pos : 0 < bound
  profiles : C.Profiles ψ
  isMark (i) : C.IsMark bound (mark i)
  ht_mark (i τ) : Bdl (mark i τ) ∧ ht (mark i τ) ≤ height
  wide : 2 * (bound * ∑ i, mass (ψ i)) < w

instance fgx1441_1 : FoundationFieldType (@Background.fintype) := @Background.fintype

namespace Background
variable {C : Curve D Z} {w : ℕ} (S : Background C w)

def top : ℝ := S.bound * ∑ i, mass (S.ψ i)

def cost : ℝ := ∑ i, 2 * S.bound * (w * comass (S.ψ i) + 2 * S.bound * (C.energy (S.ψ i)).toReal + mass (S.ψ i) * S.height) / w

structure IsSections (X : L.Sub Unit) : Prop where
  bdl : Bdl X
  le_rk : w - S.top ≤ w * rk X
  ht_le : ht X ≤ S.cost
  le (i) : ∀ τ ∈ Icc (-S.bound) S.bound, X ≤ S.mark i τ ⊔ C.K w ((S.bound - τ) • S.ψ i)
  on {A} : (∀ i, (S.mark i).In (On A ·)) → On (C.sites ∪ A) X

def sections : L.Sub Unit := Classical.epsilon S.IsSections

def Free (φ : Z → ℝ) : Prop := ∀ i z z', 0 < S.ψ i z → 0 < φ z' → Z.pos z ≠ Z.pos z'

structure Sees (ξ δ : ℝ) (α : ι → Z → ℝ) (l : Nat.Primes →₀ ℝ) (m : ι → PrimePlace L → L.SubspaceFlag) : Prop where
  pos : 0 < δ
  probe : C.IsLocalizedTestProfile ξ (δ ^ 2) α
  avg (g) : Avg D l (Real.exp ξ) (m g)
  isMark (g ω) : C.IsMark S.bound (m g ω)
  load : |S.bound * l.degree - S.top| ≤ δ ^ 2 * w
  thin (g z) : α g z * ∑ p ∈ l.support, Real.log p / p ≤ δ ^ 2 * w
  crosses (g) : ∃ e : PrimePlace L → ℝ, Integrable e (loads D l) ∧ S.bound * ∫ ω, e ω ∂loads D l ≤ δ ^ 2 * w ∧ ∀ᵐ ω ∂loads D l, e ω < 1 →
    ω.1 ∈ C.good ∧ ∃ i, rampDist₁ ω.2 (markOrder D l (Real.exp ξ) ω) (S.mark i) (m g ω) ≤ S.bound * e ω ∧
      ∀ z, 0 < α g z → (1 - e ω) * l ω.1 ≤ Real.log ω.1 / ω.1 * S.ψ i (z * (C.frob ω)⁻¹)

def Deep (ξ δ : ℝ) (α : ι → Z → ℝ) (l : Nat.Primes →₀ ℝ) (τ : ℝ) (X : L.Sub Unit) : Prop :=
  ∀ g, Vanishes D {p | l p = 0} ((w - S.top + τ - δ ^ 2 * w) * Real.exp ξ) X (C.K w (α g))

structure IsChain (H δ : ℝ) (Q : ℝ → L.Sub Unit) : Prop where
  pos : 0 < H
  cost_le : S.cost ≤ δ ^ 2 * H
  antitone : AntitoneOn Q (Icc (-S.top) S.top)
  ht_le : ∀ τ ∈ Icc (-S.top) S.top, Bdl (Q τ) ∧ ht (Q τ) ≤ δ ^ 2 * H
  le_rk : ∀ τ ∈ Icc (-S.top) S.top, S.top - τ ≤ w * rk (Q τ)

structure IsLow (H δ : ℝ) (β : ι → Z → ℝ) : Prop extends C.Profiles β where
  pos : 0 < δ
  free (g) : S.Free (β g)
  mass_pos : 0 < ∑ g, mass (β g)
  mass_le : ∑ g, mass (β g) ≤ δ * w
  slope_le : ∑ g, (w * comass (β g) + (C.energy (β g)).toReal) ≤ H * ∑ g, mass (β g)
  cost_le : w * S.cost ≤ δ ^ 2 * H * ∑ g, mass (β g)

end Background

def meanAbove (α : ι → Z → ℝ) (Y : ι → L.SubspaceFlag) (τ : ℝ) : ℝ := (∑ g, mass (α g) * ∫ x, max (x - τ) 0 ∂(Y g).law) / ∑ g, mass (α g)

variable (L) in
class Stepanov : Prop where
  isSections {D : PrimeDivisors L Nat.Primes} {Z} {C : Curve D Z} {w} (S : Background C w) : S.IsSections S.sections
  le_slopes {D : PrimeDivisors L Nat.Primes} {Z} {C : Curve D Z} {w : ℕ} {ι : Type} [Fintype ι] {α : ι → Z → ℝ} {ξ ε g V} :
    C.IsLocalizedTestProfile ξ ε α → 0 < w → Bdl V → C.K w (α g) ≤ V → (1 - 2 * ε) * (w * Real.exp ξ) * (1 - rk V) ≤ ht V
  count {D : PrimeDivisors L Nat.Primes} {Z} {C : Curve D Z} {w : ℕ} {ι : Type} [Fintype ι] {α : ι → Z → ℝ} {ξ ε} (F : L.Sheaf Unit)
    (P : Finset Nat.Primes) (Δ : ι → Nat.Primes → ℝ) : C.IsLocalizedTestProfile ξ ε α → 0 < w → (∀ g, ∀ p ∈ P, 0 ≤ Δ g p) →
    (∀ g, ∑ p ∈ P, Δ g p ≤ (1 - 3 * ε) * (w * Real.exp ξ)) →
      ∑ g, ∑ p ∈ P, Δ g p * ∫ v, (1 - lenTo (F ⊔ Sheaf.Core.sheaf (C.K w (α g))) v (Δ g p * D.ord p v) / (Δ g p * D.ord p v)) ∂placesOver D p ≤
        (∑ g, mass (α g)) * Real.exp ξ * (1 - rk (Sheaf.Core.sat F) + 6 * ε) + Sheaf.Core.height F
  exists_zeros {D : PrimeDivisors L Nat.Primes} {Z} (C : Curve D Z) {w : ℕ} (c : ℝ) {η : ℝ} : 0 < w → 0 < η → ∃ Q : ℝ → L.Sub Unit, Antitone Q ∧
    (∀ a, Bdl (Q a) ∧ ht (Q a) ≤ η ∧ On C.sites (Q a)) ∧
    (∃ ϑ, IsOpenProfile ϑ ∧ mass ϑ = 1 ∧ (∀ z, 0 < ϑ z → Z.pos z < -c) ∧ ∀ a ∈ Ioo (0 : ℝ) w, Q a = C.K w (a • ϑ)) ∧ ∀ a ∈ Icc (0 : ℝ) w, w - a ≤ w * rk (Q a) ∧
      ∀ (ι : Type) [Fintype ι] (α : ι → Z → ℝ) (ξ ε g), C.IsLocalizedTestProfile ξ ε α → -c ≤ ξ →
        Vanishes D {p | ξ + c < Real.log p} ((a - 2 * ε * w - η) * Real.exp ξ) (Q a) (C.K w (α g))
  below {D : PrimeDivisors L Nat.Primes} {Z} {C : Curve D Z} {w} {S : Background C w} {ι : Type} [Fintype ι] {α : ι → Z → ℝ} {ξ δ l m τ X} :
    S.Sees ξ δ α l m → X ≤ S.sections → S.Deep ξ δ α l τ X → Trimmed (δ ^ 2 * (∑ g, mass (α g)) * Real.exp ξ) X →
      w * ∑ g, exc X (C.K w (α g) ⊔ average D l (Real.exp ξ) (m g) (τ - δ * w)) ≤ 100 * δ * ∑ g, mass (α g)
  rk_le {D : PrimeDivisors L Nat.Primes} {Z} {C : Curve D Z} {w} {S : Background C w} {ι : Type} [Fintype ι] {α : ι → Z → ℝ} {ξ δ l m τ X} :
    S.Sees ξ δ α l m → X ≤ S.sections → S.Deep ξ δ α l τ X → ht X ≤ δ * (∑ g, mass (α g)) * Real.exp ξ →
      w * rk X ≤ meanAbove α (fun g => average D l (Real.exp ξ) (m g)) τ + 100 * δ * w
  le_rk {D : PrimeDivisors L Nat.Primes} {Z} {C : Curve D Z} {w} {S : Background C w} {ι : Type} [Fintype ι] {α : ι → Z → ℝ} {ξ δ l m H Q} :
    S.Sees ξ δ α l m → S.IsChain H δ Q → (∀ τ ∈ Icc (-S.top) S.top, S.Deep ξ δ α l τ (Q τ)) → H ≤ δ ^ 2 * (∑ g, mass (α g)) * Real.exp ξ →
      ∀ τ ∈ Icc (-S.top) S.top, meanAbove α (fun g => average D l (Real.exp ξ) (m g)) τ ≤ w * rk (trim H (S.sections ⊓ Q τ)) + 1000 * δ * w
  values {D : PrimeDivisors L Nat.Primes} {Z} {C : Curve D Z} {w} {S : Background C w} {ι : Type} [Fintype ι] {α : ι → Z → ℝ} {ξ δ l m H Q} :
    S.Sees ξ δ α l m → S.IsChain H δ Q → (∀ τ ∈ Icc (-S.top) S.top, S.Deep ξ δ α l τ (Q τ)) → H ≤ δ ^ 2 * (∑ g, mass (α g)) * Real.exp ξ →
      ∑ g, ∫ τ in -S.top..S.top, dist (C.K w (α g) ⊔ trim H (S.sections ⊓ Q τ)) (C.K w (α g) ⊔ average D l (Real.exp ξ) (m g) τ) ≤
        1000 * δ * ∑ g, mass (α g)
  rk_free {D : PrimeDivisors L Nat.Primes} {Z} {C : Curve D Z} {w} {S : Background C w} {φ φ'} : IsOpenProfile φ → IsOpenProfile φ' →
    S.Free φ → S.Free φ' → mass φ ≤ mass φ' → mass φ' < w → rk (S.sections ⊓ C.K w φ') ≤ rk (S.sections ⊓ C.K w φ)
  response_approx_of_crosses {D : PrimeDivisors L Nat.Primes} {Z} {C : Curve D Z} {w} {S : Background C w} {ι : Type} [Fintype ι] {β : ι → Z → ℝ} {H δ B}
    {z : ι → L.SubspaceFlag} {Δ : Nat.Primes → ℝ} (c : ℝ) : S.IsLow H δ β → 0 < B → (∀ g, C.IsMark B (z g) ∧ (z g).In (Neutral ·)) → (∀ p, 0 < Δ p) →
      ∃ (R : ℝ) (A : Nat.Primes → Set L.Place), (∀ p, MeasurableSet (A p)) ∧
        (∀ P : Finset Nat.Primes, ∑ p ∈ P, Δ p * (placesOver D p).real (A p) ≤ H / (B * δ)) ∧
        ∀ p, ∀ᵐ v ∂placesOver D p, v ∉ A p → ∀ ξ α l m, S.Sees ξ δ α l m → -c ≤ ξ → (∀ q ∈ l.support, Real.log q ≤ ξ + c) →
          H ≤ δ ^ 2 * (∑ g, mass (α g)) * Real.exp ξ → (1 - δ) * ∑ g, mass (β g) ≤ ∑ g, mass (α g) →
          (∀ g, ReductionLE v (2 * B * Δ p * D.ord p v) (C.K w (β g)) (C.K w (α g))) →
            |(∑ g, mass (β g) * response v (Δ p * D.ord p v) (z g) (average D l (Real.exp ξ) (m g))) / (∑ g, mass (β g)) - R| ≤ 10000 * δ * w * B
  orbit_code {D : PrimeDivisors L Nat.Primes} {Z} {C : Curve D Z} {x} (z : Z) {ε : ℝ} : IsCode D C.frob x → 0 < ε → ∃ h > 0, ∀ᶠ p in cofinite,
    placesOver D p {v | ∃ k : ℕ, ε < locDist v (h * Real.log p * D.ord p v) (x z) (x (z * C.frob (p, v) ^ k))} ≤ .ofReal ε

end GaussianFoundations.Motives
end
end

-- Motives/PolynomialValues/CountingPolynomials.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Values
open Filter Topology MeasureTheory Places Set Sheaf Lin.Sub
variable {L : Lin} [World L] {ι : Type*} [Fintype ι] {K : ι → L.Sub Unit} {X Y Q Q' : L.Sub Unit} {σ R ε d d' : ℝ}

structure Jets (K : ι → L.Sub Unit) (σ R ε : ℝ) : Prop where
  bdl (g) : Bdl (K g)
  slope_pos : 0 < σ
  rank_pos : 0 < R
  sum_eq : ∑ g, (1 - rk (K g)) = R
  rank_le : R ≤ ε
  le_one : ε ≤ 1
  inter {X : L.Sub Unit} : Bdl X → (∀ g, X ≤ K g) → σ * R * rk X ≤ ht X
  ht_le : ∑ g, ht (K g) ≤ (1 + ε) * σ * R
  slopes (g) {V} : Bdl V → K g ≤ V → (1 - ε) * σ * (1 - rk V) ≤ ht V

theorem exc_le_one_sub_rk (X : L.Sub Unit) (l : Q ≤ Y) : exc X Y ≤ 1 - rk Q := by unfold exc; linarith [rk_le_one (X ⊔ Y), rk_mono l]

namespace Jets
variable (h : Jets K σ R ε)
include h

theorem error_pos : 0 < ε := h.rank_pos.trans_le h.rank_le

theorem nonempty : Nonempty ι := by
  by_contra! n
  exact h.rank_pos.ne (by simpa using h.sum_eq)

theorem sum_excess_kernel_le_bound (X : L.Sub Unit) : ∑ g, exc X (K g) ≤ R := h.sum_eq ▸ Finset.sum_le_sum fun _ _ => exc_le_one_sub_rk X le_rfl

variable [Sheaves L]

theorem count_sheaf (F : L.Sheaf Unit) : ∃ Y : ι → L.Sub Unit, (∀ g, Bdl (Y g)) ∧
    σ * R * (rk (sat F) - ε) ≤ height F + ∑ g, len (F ⊓ sheaf (Y g)) (sheaf (K g)) := by
  classical
  have k (s : Finset ι) : ∃ (N : L.Sub Unit) (Y : ι → L.Sub Unit), Bdl N ∧ (∀ g ∈ s, N ≤ K g) ∧ (∀ g, Bdl (Y g)) ∧
      1 ≤ rk N + ∑ g ∈ s, (1 - rk (K g)) ∧ height (F ⊓ sheaf N) = height F + ∑ g ∈ s, len (F ⊓ sheaf (Y g)) (sheaf (K g)) := by
    induction s using Finset.induction with
    | empty => exact ⟨⊤, fun _ => ⊤, by simp⟩
    | insert g s n ih =>
      obtain ⟨N, Y, b, k, y, r, e⟩ := ih
      refine ⟨N ⊓ K g, Function.update Y g N, Bdl.inf b (h.bdl g),
        (Finset.forall_mem_insert ..).2 ⟨inf_le_right, fun g m => inf_le_of_left_le (k g m)⟩, fun i => ?_, ?_, ?_⟩
      · by_cases e : i = g <;> simp [e, b, y]
      · rw [Finset.sum_insert n]; linarith [rk_sup_add_inf N (K g), rk_le_one (N ⊔ K g)]
      · rw [Finset.sum_insert n, Finset.sum_congr rfl fun i m => by rw [Function.update_of_ne (ne_of_mem_of_not_mem m n)], Function.update_self,
          len_eq, sheaf_inf b (h.bdl g), inf_assoc]
        linarith
  obtain ⟨N, Y, b, k, y, r, e⟩ := k .univ
  refine ⟨Y, y, e ▸ le_trans ?_ (ht_sat_le _)⟩
  rw [Hom.map_inf, sat_sheaf b]
  refine le_trans ?_ (h.inter (Bdl.inf (isBundle_sat F) b) fun g => inf_le_of_right_le (k g (by simp)))
  exact mul_le_mul_of_nonneg_left (by linarith [h.sum_eq, h.rank_le, rk_sup_add_inf (sat F) N, rk_le_one (sat F ⊔ N)])
    (mul_pos h.slope_pos h.rank_pos).le

theorem count (b : Bdl X) : ∃ Y : ι → L.Sub Unit, (∀ g, Bdl (Y g) ∧ Y g ≤ X) ∧ σ * R * (rk X - ε) ≤ ht X + ∑ g, (ht (Y g ⊓ K g) - ht (Y g)) := by
  obtain ⟨Y, y, e⟩ := h.count_sheaf (sheaf X)
  have k g := Bdl.inf b (y g)
  refine ⟨(X ⊓ Y ·), fun g => ⟨k g, inf_le_left⟩, ?_⟩
  simpa only [len_eq, ← sheaf_inf b (y _), ← sheaf_inf (k _) (h.bdl _), height_sheaf, sat_sheaf, b, k, Bdl.inf (k _) (h.bdl _)] using e

variable [Places L] {D : PrimeDivisors L Nat.Primes} {U : Set Nat.Primes}

theorem count_len (F : L.Sheaf Unit) {J : ι → L.Place → ℝ} (i : ∀ g, Integrable (J g)) (l : ∀ g, ∫ v, J g v ≤ (1 - ε) * σ) :
    ∑ g, ((∫ v, J g v) - lenMod (J g) (F ⊔ sheaf (K g))) ≤ σ * R * (1 - rk (sat F) + 2 * ε) + height F := by
  obtain ⟨Y, y, e⟩ := h.count_sheaf F
  have k g (G) (s : G ≤ F) : len G (sheaf (K g)) + ((∫ v, J g v) - lenMod (J g) (F ⊔ sheaf (K g))) ≤ ht (K g) := by
    have h1 := ht_add_le_height (i g) (G ⊔ sheaf (K g))
    rw [Hom.map_sup, sat_sheaf (h.bdl g)] at h1
    have h2 := h.slopes g (Bdl.sup (isBundle_sat G) (h.bdl g)) le_sup_right
    have h3 := lenMod_mono (i g) (sup_le_sup_right s (sheaf (K g)))
    rw [len, height_sheaf (h.bdl g)]
    linarith [mul_le_mul_of_nonneg_right (l g) (sub_nonneg.2 (rk_le_one (sat G ⊔ K g)))]
  have := Finset.sum_le_sum (s := .univ) fun g _ => k g (F ⊓ sheaf (Y g)) inf_le_left
  rw [Finset.sum_add_distrib] at this
  linarith [h.ht_le]

theorem count_sup (z : ∀ g, Vanishes D U d X (K g)) (z' : ∀ g, Vanishes D U d' Q' (K g)) (zQ : ∀ g, Vanishes D U d Q (K g)) (lX : X ≤ Q)
    (lQ : Q' ≤ Q) (l : d ≤ d') (l' : d' ≤ (1 - ε) * σ) :
    R * d' - (d' - d) * ∑ g, exc X (K g) ≤ σ * R * (1 - rk (X ⊔ Q') + 2 * ε) + ht X + ht Q' := by
  have b := (z h.nonempty.some).1
  have b' := (z' h.nonempty.some).1
  have g g : ∃ J : L.Place → ℝ, Integrable J ∧ ∫ v, J v = max d' 0 ∧
      (1 - rk (K g)) * d' - (d' - d) * exc X (K g) ≤ max d' 0 - lenMod J (sheaf X ⊔ sheaf Q' ⊔ sheaf (K g)) := by
    obtain ⟨J, j, e, a⟩ := (zQ g).3.max_zero.exact (le_max_right ..)
    obtain ⟨J', j', e', a'⟩ := (z' g).3.max_zero.exact (le_max_right ..)
    have iE : Integrable fun v => max (J' v - J v) 0 := (j'.2.sub j.2).pos_part
    have lE : max d' 0 - max d 0 ≤ ∫ v, max (J' v - J v) 0 := by
      rw [← e, ← e', ← integral_sub j'.2 j.2]; exact integral_mono (j'.2.sub j.2) iE fun _ => le_max_left ..
    obtain ⟨t, ⟨t0, t1⟩, et⟩ := intermediate_value_Icc zero_le_one (f := (· * ∫ v, max (J' v - J v) 0)) (by fun_prop)
      (a := 0) (show max d' 0 - max d 0 ∈ _ from ⟨by rw [zero_mul, sub_nonneg]; gcongr, by rwa [one_mul]⟩)
    dsimp only at et
    have i : Integrable fun v => J v + t * max (J' v - J v) 0 := j.2.add (iE.const_mul t)
    refine ⟨_, i, by rw [integral_add j.2 (iE.const_mul t), integral_const_mul]; linarith, ?_⟩
    have k : lenMod (fun v => J v + t * max (J' v - J v) 0) (sheaf X ⊔ sheaf Q' ⊔ sheaf (K g)) ≤
        ∫ v, rk (K g) * J v + rk (X ⊔ K g) * (t * max (J' v - J v) 0) := by
      refine integral_mono_ae (integrable_lenTo _ i) ((j.2.const_mul _).add ((iE.const_mul _).const_mul _)) ?_
      filter_upwards [a, a'] with v a a'
      have p : 0 ≤ t * max (J' v - J v) 0 := by positivity
      have s {Y} (l : Y ≤ Q) := (lenTo_mono (sup_le_sup_right (sheaf_mono (zQ g).1 l) (sheaf (K g))) v le_rfl).trans a
      have h1 : lenTo (sheaf Q' ⊔ sheaf (K g)) v (J v + t * max (J' v - J v) 0) ≤ rk (K g) * (J v + t * max (J' v - J v) 0) := by
        rcases le_total (J' v - J v) 0 with n | n
        · simpa [max_eq_right n] using s lQ
        · exact lenTo_le_of_le a' (add_nonneg (j.1 v) p) (by rw [max_eq_left n]; nlinarith)
      have h2 := lenTo_sup_sub_le (le_sup_right (a := sheaf Q') (b := sheaf (K g))) (sheaf X) v (J v + t * max (J' v - J v) 0)
      have h3 := lenTo_sub_le_rk (sheaf X ⊔ sheaf (K g)) v (le_add_of_nonneg_right (a := J v) p)
      rw [lenTo_sheaf (h.bdl g) v (add_nonneg (j.1 v) p), sup_comm _ (sheaf X), sup_comm _ (sheaf X), ← sup_assoc] at h2
      rw [Hom.map_sup, sat_sheaf b, sat_sheaf (h.bdl g)] at h3
      linarith [s lX]
    rw [integral_add (j.2.const_mul _) ((iE.const_mul _).const_mul _)] at k
    simp only [integral_const_mul, e, et] at k
    have h1 := mul_le_mul_of_nonneg_left (le_max_left d 0) (exc_nonneg X (K g))
    have h2 := mul_le_mul_of_nonneg_left (le_max_left d' 0) (sub_nonneg.2 (rk_le_one (X ⊔ K g)))
    unfold exc at *; linarith
  choose J i e k using g
  have h1 := h.count_len (sheaf X ⊔ sheaf Q') i fun g => (e g).trans_le (max_le l' (mul_nonneg (sub_nonneg.2 h.le_one) h.slope_pos.le))
  have h2 := Finset.sum_le_sum (s := .univ) fun g _ => k g
  have h3 := height_sup_le (sheaf X) (sheaf Q')
  simp only [e, Hom.map_sup, sat_sheaf, height_sheaf, b, b'] at h1 h3
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, h.sum_eq] at h2
  linarith

end Jets
end GaussianFoundations.Motives.Values
end
end

-- Motives/PolynomialValues/DegreeBounds.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Values
end GaussianFoundations.Motives.Values
section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.Motives.Values
open Filter Topology MeasureTheory Places Set Sheaf Lin.Sub

theorem GaussianFoundations.Motives.Values.telescope {f : ℝ → ℝ} {l b η c : ℝ} (p : 0 < η) (q : 0 ≤ c) (h : ∀ x ∈ Icc l b, ∀ y ∈ Icc l b, x ≤ y → y - x ≤ η → f x - f y ≤ c)
    {x y} (hx : x ∈ Icc l b) (hy : y ∈ Icc l b) (le : x ≤ y) : f x - f y ≤ c * ((b - l) / η + 1) := by
  have k (n : ℕ) : ∀ y ∈ Icc x b, y - x ≤ n * η → f x - f y ≤ c * n := by
    induction n with
    | zero => exact fun y m e => by simp [show y = x by push_cast at e; linarith [m.1]]
    | succ n ih =>
      intro y m e
      have m' : max x (y - η) ≤ y := max_le m.1 (by linarith)
      have h1 := ih _ ⟨le_max_left .., m'.trans m.2⟩ (by
        rw [sub_le_iff_le_add]; exact max_le (le_add_of_nonneg_left (by positivity)) (by push_cast at e; linarith))
      have h2 := h _ ⟨hx.1.trans (le_max_left ..), m'.trans m.2⟩ y ⟨hx.1.trans m.1, m.2⟩ m' (by linarith [le_max_right x (y - η)])
      push_cast; linarith
  refine (k ⌈(b - l) / η⌉₊ y ⟨le, hy.2⟩ ?_).trans (mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one (div_nonneg (by linarith [hx.1, hx.2]) p.le)).le q)
  linarith [(div_le_iff₀ p).1 (Nat.le_ceil ((b - l) / η)), hx.1, hy.2]

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {U M : Set Nat.Primes} {ι : Type*} [Fintype ι]
  {K : ι → L.Sub Unit} {S : L.Sub Unit} {Q X : ℝ → L.Sub Unit} {w s R ε δ l b τ τ' : ℝ}

def GaussianFoundations.Motives.Values.gauge (J : L.Place → ℝ) (S V : L.Sub Unit) : ℝ := -ht V - lenMod J (sheaf V ⊔ sheaf S)

theorem GaussianFoundations.Motives.Values.lenTo_sup_le {K V X : L.Sub Unit} {v a} (bK : Bdl K) (bV : Bdl V) (l : K ≤ V) (p : 0 ≤ a) (h : lenTo (sheaf X ⊔ sheaf K) v a ≤ rk K * a) :
    lenTo (sheaf X ⊔ sheaf V) v a ≤ rk V * a := by
  have := lenTo_sup_sub_le (sheaf_mono bV l) (sheaf X) v a
  rw [lenTo_sheaf bV v p, lenTo_sheaf bK v p, sup_comm, sup_comm (sheaf K)] at this
  linarith

theorem GaussianFoundations.Motives.Vanishes.liouville {K V X : L.Sub Unit} {J d} (z : Vanishes D U d X K) (j : IsDepth D M J) (dis : Disjoint U M)
    (bV : Bdl V) (l : K ≤ V) :
    ht (X ⊓ V) - ht X + d * exc X V + (rk (X ⊔ V) * (∫ v, J v) - lenMod J (sheaf X ⊔ sheaf V)) ≤ ht V - ht (X ⊔ V) := by
  obtain ⟨I, i, e, a⟩ := z.3
  have h1 := ht_add_le_height (J := fun v => I v + J v) (i.2.add j.2) (sheaf X ⊔ sheaf V)
  rw [Hom.map_sup, sat_sheaf z.1, sat_sheaf bV, height_sheaf_sup z.1 bV, integral_add i.2 j.2, i.lenMod_add j dis] at h1
  have h2 := i.lenMod_le (a.mono fun v => lenTo_sup_le z.2 bV l (i.1 v))
  have h3 := mul_le_mul_of_nonneg_right e (exc_nonneg X V)
  unfold exc at *; linarith

theorem GaussianFoundations.Motives.Values.le_gauge {K V X : L.Sub Unit} {J d} (z : Vanishes D U d X K) (j : IsDepth D M J) (dis : Disjoint U M) (bS : Bdl S) (s : X ≤ S)
    (bV : Bdl V) (l : K ≤ V) : ht (X ⊓ V) - ht X + d * exc X V ≤ gauge J S (X ⊔ V) - gauge J S V := by
  have b := Bdl.sup z.1 bV
  have := lenMod_sup_sub_le j.2 (sup_le (sheaf_mono b le_sup_left) (sheaf_mono b le_sup_right)) (sheaf S)
  rw [lenMod_sheaf j.ae_nonneg b, sup_right_comm, sup_eq_right.2 (sheaf_mono bS s), sup_comm (sheaf S)] at this
  unfold gauge; linarith [z.liouville j dis bV l]

variable (D U K S Q X w s R ε l b) in
structure GaussianFoundations.Motives.Values.Ladder : Prop where
  jets : Jets K (w * s) R ε
  pos : 0 < w
  wide : b - l ≤ w
  antitone : AntitoneOn Q (Icc l b)
  ht_le : ∀ τ ∈ Icc l b, ht (Q τ) ≤ ε * (w * s * R)
  le_rk : ∀ τ ∈ Icc l b, b - τ ≤ w * rk (Q τ)
  deep : ∀ τ ∈ Icc l b, ∀ g, Vanishes D U ((w - b + τ - ε * w) * s) (Q τ) (K g)
  le : ∀ τ ∈ Icc l b, X τ ≤ S ⊓ Q τ
  trimmed : ∀ τ ∈ Icc l b, Trimmed (ε * (w * s * R)) (X τ)
  rk_le : ∀ τ ∈ Icc l b, rk (S ⊓ Q τ) ≤ rk (X τ) + ε

namespace GaussianFoundations.Motives.Values.Ladder
end GaussianFoundations.Motives.Values.Ladder
section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.Motives.Values GaussianFoundations.Motives.Values.Ladder
variable (h : Ladder D U K S Q X w s R ε l b)
include h

theorem GaussianFoundations.Motives.Values.Ladder.scale_pos : 0 < s := pos_of_mul_pos_right h.jets.slope_pos h.pos.le

theorem GaussianFoundations.Motives.Values.Ladder.vanishes (m : τ ∈ Icc l b) (g) : Vanishes D U ((w - b + τ - ε * w) * s) (X τ) (K g) :=
  (h.deep τ m g).of_le (h.trimmed τ m).1 ((h.le τ m).trans inf_le_right)

theorem GaussianFoundations.Motives.Values.Ladder.rk_sup_le (m : τ ∈ Icc l b) (m' : τ' ∈ Icc l b) (le : τ ≤ τ') :
    w * rk (X τ ⊔ Q τ') ≤ b - τ' + (τ' - τ) * ((∑ g, exc (X τ) (K g)) / R) + 5 * ε * w := by
  have ⟨hs, hR, hw, he⟩ := And.intro h.scale_pos (And.intro h.jets.rank_pos (And.intro h.pos h.jets.error_pos))
  have k := h.jets.count_sup (h.vanishes m) (h.deep τ' m') (h.deep τ m) ((h.le τ m).trans inf_le_right) (h.antitone m m' le) (by gcongr)
    (by nlinarith [m'.2])
  rw [← div_mul_cancel₀ (∑ g, _) hR.ne'] at k
  refine le_of_mul_le_mul_left ?_ (mul_pos hs hR)
  linarith [h.ht_le τ' m', (h.trimmed τ m).ht_le (by positivity)]

theorem GaussianFoundations.Motives.Values.Ladder.increment (m : τ ∈ Icc l b) (m' : τ' ∈ Icc l b) (le : τ ≤ τ') :
    w * rk (X τ) - w * rk (X τ') ≤ (τ' - τ) * ((∑ g, exc (X τ) (K g)) / R) + 6 * ε * w := by
  have k : rk (X τ) + rk (Q τ') ≤ rk (X τ ⊔ Q τ') + rk (X τ') + ε := by
    linarith [rk_sup_add_inf (X τ) (Q τ'), rk_mono (inf_le_inf_right (Q τ') ((h.le τ m).trans inf_le_left)), h.rk_le τ' m']
  linarith [mul_le_mul_of_nonneg_left k h.pos.le, h.rk_sup_le m m' le, h.le_rk τ' m']

theorem GaussianFoundations.Motives.Values.Ladder.rk_last (le : l ≤ b) : w * rk (X b) ≤ 5 * ε * w := by
  linarith [h.rk_sup_le ⟨le, le_rfl⟩ ⟨le, le_rfl⟩ le_rfl, mul_le_mul_of_nonneg_left (rk_mono (le_sup_left (a := X b) (b := Q b))) h.pos.le]

theorem GaussianFoundations.Motives.Values.Ladder.le_rk' (m : τ ∈ Icc l b) : b - τ - w * (1 - rk S) - ε * w ≤ w * rk (X τ) := by
  have k : rk S + rk (Q τ) ≤ 1 + rk (X τ) + ε := by linarith [rk_sup_add_inf S (Q τ), rk_le_one (S ⊔ Q τ), h.rk_le τ m]
  linarith [mul_le_mul_of_nonneg_left k h.pos.le, h.le_rk τ m]

theorem GaussianFoundations.Motives.Values.Ladder.drop (k : ℝ → ℝ) {c : ℝ} (p : 0 < δ) (q : 0 ≤ c)
    (H : ∀ τ ∈ Icc l b, ∀ τ' ∈ Icc l b, τ ≤ τ' → τ' - τ ≤ δ * w → (τ' - τ) * ((∑ g, exc (X τ) (K g)) / R) ≤ k τ - k τ' + c * w)
    (m : τ ∈ Icc l b) (m' : τ' ∈ Icc l b) (le : τ ≤ τ') : w * rk (X τ) - w * rk (X τ') ≤ k τ - k τ' + (c + 6 * ε) * (δ⁻¹ + 1) * w := by
  have ⟨hw, he⟩ := And.intro h.pos h.jets.error_pos
  have t := telescope (f := fun τ => w * rk (X τ) - k τ) (c := (c + 6 * ε) * w) (mul_pos p hw) (by positivity)
    (fun x m y m' le e => by linarith [h.increment m m' le, H x m y m' le e]) m m' le
  have : (b - l) / (δ * w) ≤ δ⁻¹ := by rw [div_le_iff₀ (mul_pos p hw), inv_mul_cancel_left₀ p.ne']; exact h.wide
  grw [this] at t; linarith

theorem GaussianFoundations.Motives.Values.Ladder.optimal {m ρ : ℝ} {Y : L.Sub Unit} (bS : Bdl S) (dis : Disjoint U M) (hm : m ∈ Icc 0 (b - l))
    (red : ∀ g, Reduces D M (m * s) (1 - ρ * (1 - rk (K g))) (sheaf S ⊔ sheaf (K g))) (loss : w * (1 - rk S) ≤ m * ρ + ε * w)
    (hδ : δ ∈ Ioc 0 1) (e : ε ≤ δ ^ 2) (t : τ ∈ Icc l b) (sY : Y ≤ S) (z : ∀ g, Vanishes D U ((w - b + τ - ε * w) * s) Y (K g))
    (hY : ht Y ≤ ε * (w * s * R)) : rk Y ≤ rk (X τ) + 20 * δ := by
  have ⟨hs, hR, hw, he⟩ := And.intro h.scale_pos (And.intro h.jets.rank_pos (And.intro h.pos h.jets.error_pos))
  have ⟨δ0, δ1⟩ := hδ
  have sR := mul_pos hs hR
  choose J j eJ a using fun g => (red g).exact (mul_nonneg hm.1 hs.le)
  let T := {V : ι → L.Sub Unit // ∀ g, Bdl (V g) ∧ K g ≤ V g}
  have : Nonempty T := ⟨⟨K, fun g => ⟨h.jets.bdl g, le_rfl⟩⟩⟩
  let F (t : ℝ) (V : T) := ∑ g, (gauge (J g) S (V.1 g) - gauge (J g) S (K g) - (w - b + t - (2 * ε + δ) * w) * s * (rk (V.1 g) - rk (K g)))
  have up {t} (lt : l ≤ t) V : F t V ≤ (b - l - m * ρ + (3 * ε + δ) * w) * (s * R) := by
    have : F t V ≤ ∑ g, (ht (K g) - (m * ρ + (w - b + l - (2 * ε + δ) * w)) * s * (1 - rk (K g))) := Finset.sum_le_sum fun g _ => by
      have h1 := (j g).lenMod_le (a g)
      have h2 := lenMod_mono (j g).2 (le_sup_left (a := sheaf (V.1 g)) (b := sheaf S))
      rw [lenMod_sheaf (j g).ae_nonneg (V.2 g).1] at h2
      rw [eJ] at h1 h2
      have h3 := h.jets.slopes g (V.2 g).1 (V.2 g).2
      have h4 := mul_nonneg (mul_nonneg (sub_nonneg.2 lt) hs.le) (sub_nonneg.2 (rk_mono (V.2 g).2))
      have h5 := mul_nonneg (mul_nonneg (add_nonneg (sub_nonneg.2 hm.2) (by positivity : 0 ≤ (ε + δ) * w)) hs.le) (sub_nonneg.2 (rk_le_one (V.1 g)))
      rw [gauge, gauge, sup_comm (sheaf (K g))]; linarith
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, h.jets.sum_eq] at this
    linarith [h.jets.ht_le]
  have le {t} (lt : l ≤ t) V : F t V ≤ ⨆ V, F t V := le_ciSup ⟨_, forall_mem_range.2 (up lt)⟩ V
  have d := h.drop (fun t => (⨆ V, F t V) / (s * R)) δ0 le_rfl (fun x mx y _ xy near => by
    rw [zero_mul, add_zero, ← sub_div, le_div_iff₀ sR, le_sub_comm]
    refine ciSup_le fun V => le_sub_iff_add_le.2 (le_trans ?_
      (le mx.1 ⟨(X x ⊔ V.1 ·), fun g => ⟨Bdl.sup (h.trimmed x mx).1 (V.2 g).1, le_sup_of_le_right (V.2 g).2⟩⟩))
    rw [show (y - x) * ((∑ g, exc (X x) (K g)) / R) * (s * R) = (y - x) * s * ∑ g, exc (X x) (K g) by field_simp, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun g _ => ?_
    have h1 := le_gauge (h.vanishes mx g) (j g) dis bS ((h.le x mx).trans inf_le_left) (V.2 g).1 (V.2 g).2
    have h2 := ((h.trimmed x mx).mono (H' := ε * (w * s * 1)) (by gcongr; exact h.jets.rank_le.trans h.jets.le_one)).ht_sub_ht_inf_le_mul_exc (V.2 g).1
    have h3 := mul_nonneg (mul_nonneg (sub_nonneg.2 near) hs.le) (exc_nonneg (X x) (V.1 g))
    have h4 := mul_le_mul_of_nonneg_left (rk_mono (sup_le_sup_left (V.2 g).2 (X x))) (mul_nonneg (sub_nonneg.2 xy) hs.le)
    unfold exc at *; linarith) ⟨le_rfl, t.1.trans t.2⟩ t t.1
  have c1 : w * rk Y - 2 * ε * w ≤ (⨆ V, F τ V) / (s * R) := by
    obtain ⟨V, v, c⟩ := h.jets.count (z h.jets.nonempty.some).1
    have : ∑ g, (ht (V g ⊓ K g) - ht (V g)) ≤ _ := le_trans (Finset.sum_le_sum fun g _ => by
      have h1 := le_gauge ((z g).of_le (v g).1 (v g).2) (j g) dis bS ((v g).2.trans sY) (h.jets.bdl g) le_rfl
      have h2 := mul_nonneg (by positivity : 0 ≤ (ε + δ) * w * s) (exc_nonneg (V g) (K g))
      unfold exc at *; dsimp only; linarith) (le t.1 ⟨fun g => V g ⊔ K g, fun g => ⟨Bdl.sup (v g).1 (h.jets.bdl g), le_sup_right⟩⟩)
    rw [le_div_iff₀ sR]; linarith
  have c2 := (div_le_iff₀ sR).2 (ciSup_le (up le_rfl))
  have c3 : (0 + 6 * ε) * (δ⁻¹ + 1) + 7 * ε + δ ≤ 20 * δ := by grw [e]; field_simp; linarith [pow_le_pow_of_le_one δ0.le δ1 (Nat.le_succ 2)]
  refine le_of_mul_le_mul_left ?_ hw
  linarith [h.le_rk' ⟨le_rfl, t.1.trans t.2⟩, mul_le_mul_of_nonneg_left c3 hw.le]

end
end
end
end

