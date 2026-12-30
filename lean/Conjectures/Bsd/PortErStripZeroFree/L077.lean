import Conjectures.Bsd.PortErStripZeroFree.L071
import Conjectures.Bsd.PortErStripZeroFree.L075

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- Categories/Frames/LimitOfCharts.lean
section
noncomputable section
namespace GaussianFoundations.Cat.Frames
open CategoryTheory MonoidalCategory Filter Topology Statement Bridge
variable {C : Type} [SmallCategory C] [Abelian C] [MonoidalCategory C] [SymmetricCategory C] [Numbers C] [Statement.Rules C] {L L' : Lin} [World L]
  [World L'] {ξ : ℕ → ℝ} (Λ : LimitCategory (fun _ => C) ξ) (Ω : ModelUltralimit (hyperfilter ℕ) (fun _ => L) (fun n => (ξ n).exp) L')
  {V : ConstSeq fun _ => C} {κ : Type} [Finite κ]

theorem Keeps.stable {W E G : C} {c : Chart L W} (h : Keeps c) {X : SumSubobject W κ} (s : Sat X ⊤) (p : IsQuot ⊥ X E) (q : IsQuot X ⊤ G) {a m}
    (l : h₁ E a + h₀ G (-a) ≤ m) : Limit.Stable a m (c X) := fun Z b => by
  have u := le_h0 (h.isSubbundlePair_of_le p.le) (Bdl.inf b (h.bdl X)) (by simp) inf_le_right a
  have v := le_h0 (h.isSubbundlePair_of_le q.le) (Bdl.sup b (h.bdl X)) le_sup_right (by simp) (-a)
  rw [h.h0_eq (sat_bot c.spec.bundle _) s p, c.map_bot, ht_bot, rk_bot] at u
  rw [h.h0_eq s (sat_self _) q, c.rk_eq] at v
  rw [h₁_eq (bundle_quot (sat_bot c.spec.bundle _) p), p.size rank, p.size degree, size_bot, size_bot] at l
  rw [dist_eq_rk]; linarith [ht_sup_add_inf b (h.bdl X), h.ht_eq s]

variable {Λ} in
def Converges (c : ∀ n, Chart L (V.obj n)) (d : Chart L' (Λ.strict.obj V)) : Prop :=
  ∀ ⦃κ : Type⦄ [Finite κ] ⦃X⦄ ⦃Y : SumSubobject _ κ⦄, Λ.SumTo (F := V.tame ξ) X Y → Ω.To (fun n => c n (X n)) (d Y)

variable {c : ∀ n, Chart L (V.obj n)} (k : ∀ n, Keeps (c n))

include k in
private theorem exists_chart_limit (Y : SumSubobject (Λ.lim.obj (V.tame ξ)) κ) : ∃ Z, ∀ {X}, Λ.SumTo (F := V.tame ξ) X Y → Ω.To (fun n => c n (X n)) Z := by
    obtain ⟨Y', s, -, e, -⟩ := exists_saturation Y
    obtain ⟨X', b⟩ := Λ.exists_best s
    obtain ⟨Z, t⟩ := Ω.exists_lim (X := fun n => c n (X' n)) <| .of_ht_le <| (b.tendsto_rescaled_degree.neg.eventually_le_const (lt_add_one _)).mono
      fun n h => ⟨(k n).bdl _, by rwa [(k n).ht_eq (b.sat n), neg_div]⟩
    refine ⟨Z, fun {X} h => t.congr_dist ((e ▸ h.tendsto_dist b.lim).congr fun n => ?_)⟩
    rw [dist_eq_rk, ← Hom.map_sup, ← Hom.map_inf, Chart.rk_eq, Chart.rk_eq]; exact dist_eq_rank_sup_sub_rank_inf ..

private theorem chart_from_map {D : Type} [SmallCategory D] [Abelian D] [MonoidalCategory D]
    [SymmetricCategory D] [Numbers D] [Statement.Rules D] {W : D}
    (d : ∀ (κ : Type) [Finite κ], SumSubobject W κ → L'.Sub κ)
    (s : Spectator W)
    (i : ∀ {ι : Type} [Finite ι] (X Y : SumSubobject W ι), d ι (X ⊓ Y) = d ι X ⊓ d ι Y)
    (m : ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X : SumSubobject W ι), d κ (X.map f) = (d ι X).map f)
    (a : ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X : SumSubobject W κ), d ι (X.comap f) = (d κ X).comap f)
    (r : ∀ {ι : Type} [Finite ι] (X : SumSubobject W ι), rk (d ι X) = (Bridge.size Statement.Numbers.rank) X) :
    ∃ v : Chart L' W, ∀ {ι : Type} [Finite ι] (X : SumSubobject W ι), v X = d ι X :=
  ⟨⟨.mk' (fun {κ} _ => d κ) i m a, s, r⟩, fun _ => rfl⟩

section
variable (d : ∀ (κ : Type) [Finite κ], SumSubobject (Λ.lim.obj (V.tame ξ)) κ → L'.Sub κ)
    (h : ∀ {κ : Type} [Finite κ] (Y : SumSubobject (Λ.lim.obj (V.tame ξ)) κ) {X},
      Λ.SumTo (F := V.tame ξ) X Y → Ω.To (fun n => c n (X n)) (d κ Y))
include h

private theorem chart_lim_inf (X Y : SumSubobject (Λ.lim.obj (V.tame ξ)) κ) :
    d κ (X ⊓ Y) = d κ X ⊓ d κ Y := by
  obtain ⟨_, a⟩ := Λ.exists_sumTo (F := V.tame ξ) X
  obtain ⟨_, b⟩ := Λ.exists_sumTo (F := V.tame ξ) Y
  exact (h _ (a.inf b)).unique (((h _ a).inf (h _ b)).congr (.of_forall fun _ => (Hom.map_inf ..).symm))

private theorem chart_lim_map {ι : Type} [Finite ι] (f : Mat ι κ) (X : SumSubobject (Λ.lim.obj (V.tame ξ)) ι) :
    d κ (X.map f) = (d ι X).map f := by
  obtain ⟨_, a⟩ := Λ.exists_sumTo (F := V.tame ξ) X
  exact (h _ (a.map f)).unique (((h _ a).map f).congr (.of_forall fun _ => (Hom.map_map ..).symm))

private theorem chart_lim_comap {ι : Type} [Finite ι] (f : Mat ι κ) (X : SumSubobject (Λ.lim.obj (V.tame ξ)) κ) :
    d ι (X.comap f) = (d κ X).comap f := by
  obtain ⟨_, a⟩ := Λ.exists_sumTo (F := V.tame ξ) X
  exact (h _ (a.comap f)).unique (((h _ a).comap f).congr (.of_forall fun _ => (Hom.map_comap ..).symm))

private theorem chart_lim_rank (X : SumSubobject (Λ.lim.obj (V.tame ξ)) κ) :
    rk (d κ X) = (Bridge.size Statement.Numbers.rank) X := by
  obtain ⟨_, a⟩ := Λ.exists_sumTo (F := V.tame ξ) X
  exact tendsto_nhds_unique ((h _ a).tendsto_rk.congr fun _ => Chart.rk_eq ..) a.tendsto_rank_of_sumTo

private theorem chart_of_limits : ∃ d : Chart L' (Λ.strict.obj V), Converges Ω c d := by
  obtain ⟨w, e⟩ := chart_from_map d (show Spectator (Λ.lim.obj (V.tame ξ)) from ⟨Λ.constant V, Λ.rank_strict fun n => (c n).spec.rank⟩)
    (fun X Y => chart_lim_inf Λ Ω d h X Y)
    (fun f X => chart_lim_map Λ Ω d h f X)
    (fun f X => chart_lim_comap Λ Ω d h f X)
    (fun X => chart_lim_rank Λ Ω d h X)
  refine ⟨w, fun {ι} _ {X Y} a => ?_⟩
  change Ω.To (fun n => c n (X n)) (w Y)
  rw [e]
  exact h _ a

end

include k in
theorem exists_converges : ∃ d : Chart L' (Λ.strict.obj V), Converges Ω c d := by
  have key {κ : Type} [Finite κ] (Y : SumSubobject (Λ.lim.obj (V.tame ξ)) κ) := exists_chart_limit Λ Ω k Y
  choose d h using @key
  exact chart_of_limits Λ Ω (c := c) (@d) (fun {κ} _ Y => h Y)

namespace Converges
variable {Λ Ω} {d : Chart L' (Λ.strict.obj V)} (h : Converges Ω c d)
include h k

theorem best {X} {Y : SumSubobject _ κ} (b : Λ.Best (F := V.tame ξ) X Y) : Ω.Best (fun n => c n (X n)) (d Y) := by
  refine (h b.lim).best_of_stable (fun n => (k n).bdl _) fun ε p => ?_
  obtain ⟨⟨E, f, -, e⟩, G, q⟩ := And.intro b.sub b.quot
  obtain ⟨⟨a, u⟩, a', v⟩ := And.intro (E.2.2.2 _ (half_pos p)) (G.2.2.2 _ (half_pos p))
  refine ⟨max 0 (max a a'), le_max_left .., (u.and v).mono fun n l => (k n).stable (b.sat n) ((e n).2 ▸ isQuot_im (e n).1) (q n) ?_⟩
  have x := h₁_anti (E.2.1 n) (show a * (ξ n).exp ≤ (ξ n).exp * max 0 (max a a') by rw [mul_comm]; gcongr; simp)
  have y := h₀_mono (G.2.1 n) (neg_le_neg (show a' * (ξ n).exp ≤ (ξ n).exp * max 0 (max a a') by rw [mul_comm]; gcongr; simp))
  linarith [h₀_nonneg (E.obj n) (-(a * (ξ n).exp)), h₁_nonneg (G.obj n) (a' * (ξ n).exp)]

theorem keeps : Keeps d where
  bdl Y := by
    obtain ⟨Y', s, -, e, -⟩ := exists_saturation Y
    obtain ⟨X, b⟩ := Λ.exists_best s
    exact (h b.lim).unique (h (b.lim.of_dist ((dist_comm ..).trans e))) ▸ (h.best k b).finiteHeight_of_best
  ht_eq s := (Λ.exists_best s).elim fun X b =>
    tendsto_nhds_unique (h.best k b).tendsto_ht (b.tendsto_rescaled_degree.neg.congr fun n => by rw [(k n).ht_eq (b.sat n), neg_div])
  h0_eq s' s q w := by
    obtain ⟨X', X, G, b', b, q, -, t⟩ := Λ.exists_chain s' s q
    exact tendsto_nhds_unique (Ω.tendsto_h0 (h.best k b') (h.best k b) (fun n => (c n).mono (q n).le) tendsto_const_nhds) <|
      (t w).congr fun n => by rw [(k n).h0_eq (b'.sat n) (b.sat n) (q n), mul_comm]

theorem strict {U} (m : κ → (U ⟶ V)) : Ω.Strict (d (sim Λ.strict m)) :=
  ⟨_, h (Λ.sumTo_sim m), fun n => (k n).neutral (dgr_im_eq_zero (U.2.1 n) (V.2.1 n) _)⟩

end Converges
end GaussianFoundations.Cat.Frames
end
end

-- Categories/Frames/Words.lean
section
noncomputable section
namespace GaussianFoundations.Cat.Frames
open CategoryTheory MonoidalCategory Statement Bridge
variable {C : Type} [SmallCategory C] [Abelian C] [MonoidalCategory C] [SymmetricCategory C] [Numbers C] [Statement.Rules C] {L : Lin} [World L]
  (K : Completion C L) {κ : Type} [Finite κ] {V : C} {N : Set Site} {l t n : List (Letter C)} {a : Letter C}

theorem keeps_word (l h) : Keeps (K.φ l h) := ⟨K.bdl l h, K.ht_eq l h, fun s t q w => eq_of_forall_ge_iff fun m => by
  rw [h₀_le_iff (bundle_quot s q), ← K.near_iff l h _ _ s t q, slopesNear_iff ⟨K.bdl .., K.bdl .., Lax.mono _ q.le⟩, neg_neg]; rfl⟩

theorem join_side {j} (k : Join (factor C) l t n j) (h h') (e : V ⟶ word _ l) (X : SumSubobject V κ) :
    K.φ n h (push (e ▷ _ ≫ j) (push (β_ _ _).hom (up _ X))) = K.φ l h' (push e X) := by
  obtain ⟨_, _, k', r⟩ := K.join_left l t
  obtain rfl := k.eq.trans k'.eq.symm
  obtain ⟨A, f, -, rfl⟩ := exists_im X
  simp only [up_im, push_im, ← r h, k.unique k']; congr 1; exact im_eq_im (β_ _ A).hom (by simp)

theorem join_assoc {j} (k : Join (factor C) l t n j) (q) : ∃ l' n' f g j', Join (factor C) q l l' f ∧ Join (factor C) q n n' g ∧
    Join (factor C) l' t n' j' ∧ f ▷ _ ≫ j' = (α_ _ _ _).hom ≫ _ ◁ j ≫ g := by
  induction q with
  | nil => exact ⟨_, _, _, _, _, .nil _, .nil _, k, by simp⟩
  | cons a q ih =>
    obtain ⟨_, _, f, g, j', x, y, z, e⟩ := ih
    refine ⟨_, _, _, _, _, x.cons a, y.cons a, z.cons a, .trans (b := (α_ _ _ _).hom ▷ _ ≫ (α_ _ _ _).hom ≫ factor C a ◁ (f ▷ _ ≫ j')) (by simp) ?_⟩
    rw [e]; simp

variable (N n) in
inductive Over : Chart L (V ⊗ word (factor C) t) → Prop
  | mk {l j} (e : V ⟶ word (factor C) l) [IsIso e] [IsIso j] (h) : Join (factor C) l t n j → (∀ a ∈ l, a.1 ∉ N) → Over ((K.φ n h).pull (e ▷ _ ≫ j))

theorem over_single (h) (o : a.1 ∉ N) : Over K N (a :: t) (K.φ (a :: t) h) := by
  convert Over.mk (K := K) (N := N) (ρ_ _).inv h ((Join.nil t).cons a) (by simpa)
  exact chart_ext (by simp)

theorem single_side (h) (X : SumSubobject (factor C a) κ) : K.φ (a :: t) h (push (β_ _ _).hom (up _ X)) = K.chart a.1 a.2.2 X := by
  simpa [Completion.chart] using join_side K ((Join.nil t).cons a) h (by simp) (ρ_ _).inv X

namespace Over
variable {K} {c : Chart L (V ⊗ word (factor C) t)} (o : Over K N n c)
include o

theorem keeps : Keeps c := by obtain ⟨e, h, -, -⟩ := o; exact (keeps_word K _ h).pull _
theorem subset : t ⊆ n := by obtain ⟨e, h, j, -⟩ := o; simp [j.eq]

theorem base (d) (X : SumSubobject _ κ) : c (up V X) = K.φ t d X := by
  obtain ⟨e, h, j, -⟩ := o
  obtain ⟨A, f, -, rfl⟩ := exists_im X
  rw [← K.join_right j h]; simp only [Chart.pull_apply, up_im, push_im]; congr 1; exact im_eq_im (e ▷ A) fun _ => whisker_exchange_assoc ..

theorem on (X : SumSubobject V κ) : On (Colimit.sites n \ N) (c (push (β_ _ _).hom (up _ X))) := by
  obtain ⟨e, h, j, k⟩ := o
  rw [Chart.pull_apply, join_side K j h (j.eq ▸ h).of_append_left]
  exact K.has_on ⟨_, _, rfl⟩ fun a m => ⟨⟨a, by simp [j.eq, m], rfl⟩, k a m⟩

theorem has {Y : L.Sub κ} (k : K.Has l Y) (s : l ⊆ n) : ∃ X, c X = Y := by
  obtain @⟨_, j, e, _, _, h, -, -⟩ := o
  obtain ⟨_, X, rfl⟩ := K.has_mono k h s
  exact ⟨push (inv (e ▷ _ ≫ j)) X, by rw [Chart.pull_apply, push_push, IsIso.inv_hom_id, push_id]⟩

theorem cons (x : a.1 ∉ N) (y : a ∉ n) : ∃ d : Chart L ((factor C a ⊗ V) ⊗ _), Over K N (a :: n) d ∧ ∀ {κ : Type} [Finite κ],
    (∀ X : SumSubobject _ κ, d (push (α_ _ _ _).inv (up _ X)) = c X) ∧
      ∀ h (X : SumSubobject _ κ), d (push ((α_ _ _ _).inv ≫ (β_ _ _).hom ▷ _) (up V X)) = K.φ (a :: t) h X := by
  obtain ⟨e, h, j, k⟩ := o
  refine ⟨_, .mk (factor C a ◁ e) (h.cons y) (j.cons a) (List.forall_mem_cons.2 ⟨x, k⟩), fun X => ?_, fun _ X => ?_⟩
  · simp only [Chart.pull_apply, ← K.cons (h.cons y) h, up_push, push_push]; congr 2; simp
  obtain ⟨_, f, g, j', s, r⟩ := j.insert a
  obtain ⟨A, u, -, rfl⟩ := exists_im X
  rw [← K.join_right j' (s.perm.nodup_iff.2 (h.cons y)), ← K.canon (h.cons y) _ _ s]
  simp only [Chart.pull_apply, up_im, push_im, Category.assoc, r]; congr 1
  refine im_eq_im (e ▷ A) fun i => ?_
  rw [← whisker_exchange_assoc]; congr 1
  simpa [sw] using ((tensorSwap_naturality_assoc) e (𝟙 (factor C a)) (𝟙 (word (factor C) t)) _).symm

theorem append (q : List (Letter C)) : ∃ Q n' d, Spectator Q ∧ Over K N n' d ∧ (∀ a ∈ q, (a.1 ∈ N → a ∈ t) → a ∈ n') ∧
    ∀ {κ : Type} [Finite κ] (X : SumSubobject _ κ), d (push (α_ Q V (word (factor C) t)).inv (up Q X)) = c X := by
  classical
  have s := o.subset
  obtain ⟨e, h, j, k⟩ := o
  obtain ⟨_, n', f, g, j', x, y, z, r⟩ := join_assoc j (q.dedup.filter fun a => a.1 ∉ N ∧ a ∉ n)
  have := x.isIso; have := z.isIso
  have d : n'.Nodup := y.eq ▸ (q.nodup_dedup.filter _).append h fun _ => by simp +contextual
  refine ⟨_, n', _, spectator_word (·.2.2) _, .mk (_ ◁ e ≫ f) d z (by rw [x.eq]; grind), fun a m => by simp [y.eq, m]; grind, fun X => ?_⟩
  simp only [Chart.pull_apply, ← K.join_right y d h, up_push, push_push]; congr 2; simp [r]

end Over
end GaussianFoundations.Cat.Frames
end
end

-- Categories/Frames/WordSequences.lean
section
noncomputable section
namespace GaussianFoundations.Cat.Frames
open CategoryTheory MonoidalCategory Function Filter Topology Statement Bridge
variable {C : Type} [SmallCategory C] [Abelian C] [MonoidalCategory C] [SymmetricCategory C] [Numbers C] [Statement.Rules C] {L L' : Lin} [World L]
  [World L'] {ξ : ℕ → ℝ} (Λ : LimitCategory (fun _ => C) ξ) (Ω : ModelUltralimit (hyperfilter ℕ) (fun _ => L) (fun n => (ξ n).exp) L')
  {U V : ConstSeq fun _ => C} {κ : Type} [Finite κ]

theorem inj_of_rank {A W : C} (b : IsBundle A) {f : κ → (A ⟶ W)} (e : rank A = (Bridge.size Statement.Numbers.rank) (im f)) : Injective (ev f) := by
  have h := excess_im f ⊥
  rw [excess_of_ge bot_le, size_bot, size_ofSubobject, e, sub_right_inj] at h
  exact (injective_iff_map_eq_zero _).2 fun a z => Cat.mem_bot.1 (b _ h.symm ▸ mem_back.2 z)

theorem inj_strict {m : κ → (U ⟶ V)} (h : ∀ᶠ n in hyperfilter ℕ, Injective (ev fun i => (m i).hom n)) : Injective (ev fun i => Λ.strict.map (m i)) :=
  inj_of_rank (Λ.bundle _) (tendsto_nhds_unique (Λ.tendsto_rank_obj _) ((Λ.sumTo_sim m).tendsto_rank_of_sumTo.congr' (h.mono fun _ => size_im _)))

theorem iso_strict {u : U ⟶ V} (h : ∀ᶠ n in hyperfilter ℕ, IsIso (u.hom n)) : IsIso (Λ.strict.map u) := by
  have i := inj_strict Λ (m := fun _ : Unit => u) (h.mono fun _ _ => ev_unit_inj _)
  have e := ((Λ.sumTo_sim fun _ : Unit => u).congr (h.mono fun _ _ => im_epi _)).unique Λ.sumTo_top (Λ.sat_sim _) (sat_self _)
  exact @isIso_of_mono_of_epi _ _ _ _ _ _ (mono_iff.2 fun _ _ e => i (funext fun _ => e))
    (epi_iff.2 fun a => (e.ge (x := fun _ => a) trivial).imp fun _ e => congrFun e ())

abbrev seq {W : ℕ → C} (s : ∀ n, Spectator (W n)) : ConstSeq fun _ => C := ⟨W, fun n => (s n).const, 1, .of_forall fun n => (s n).rank.le⟩

theorem spec_strict (s : ∀ n, Spectator (V.obj n)) : Spectator (Λ.strict.obj V) := ⟨Λ.constant V, Λ.rank_strict fun n => (s n).rank⟩

theorem exists_exact (s : Spectator (Λ.strict.obj V)) : ∃ (W : ℕ → C) (h : ∀ n, Spectator (W n)), Nonempty (Pad Λ.strict V (seq h)) := by
  have t : Tendsto (fun n => rank (V.obj n)) _ _ := s.rank ▸ Λ.tendsto_rank_obj (V.tame ξ)
  choose P p r using fun n => Rules.exists_constant (C := C) (inv_nonneg.2 (Rules.rank_nonneg (V.obj n)))
  have i : Tendsto (fun n => rank (P n)) (hyperfilter ℕ) (𝓝 1) := by simpa [r] using t.inv₀ one_ne_zero
  let Q : ConstSeq fun _ => C := ⟨P, p, 2, i.eventually_le_const one_lt_two⟩
  have key n : ∃ (W : C) (u : P n ⊗ V.obj n ⟶ W), Spectator W ∧ (rank (V.obj n) ≠ 0 → IsIso u) := by
    by_cases z : rank (V.obj n) = 0
    exacts [⟨_, 0, .unit, absurd z⟩, ⟨_, 𝟙 _, ⟨(Q ⊗ V).2.1 n, by simp [Rules.rank_tensor _ (p n).1, r, z]⟩, fun _ => inferInstance⟩]
  choose W u w h using key
  exact ⟨W, w, ⟨{
    spec := ⟨Λ.constant Q, tendsto_nhds_unique (Λ.tendsto_rank_obj _) i⟩, u := ⟨u⟩, iso := iso_strict Λ ((t.eventually_ne one_ne_zero).mono h) }⟩⟩

theorem exists_sat_eq {W : C} (c : Chart L W) (X : SumSubobject W κ) : ∃ Y, Sat Y ⊤ ∧ c Y = c X :=
  let ⟨Y, l, r, s⟩ := exists_sat (le_top : X ≤ ⊤); ⟨Y, s, (eq_of_le_of_rk_le (c.mono l) (by simp [r])).symm⟩

theorem Keeps.exists_flat {W : C} {c : Chart L W} (k : Keeps c) {Y : L.Sub κ} (n : Neutral Y) : (∃ X, c X = Y) → ∃ X, (Bridge.size Statement.Numbers.degree) X = 0 ∧ c X = Y := by
  rintro ⟨X, rfl⟩
  obtain ⟨Y, s, e⟩ := exists_sat_eq c X
  exact ⟨Y, by rw [← neg_eq_zero, ← k.ht_eq s, e, n.2], e⟩

namespace Converges
variable {Λ Ω} {c : ∀ n, Chart L (V.obj n)} {d : Chart L' (Λ.strict.obj V)} (h : Converges Ω c d) {c' : ∀ n, Chart L (U.obj n)}
  {d' : Chart L' (Λ.strict.obj U)}
include h

theorem to_pad (p : Pad Λ.strict U V) {X} {Y : SumSubobject _ κ} (t : Λ.SumTo (F := U.tame ξ) X Y) :
    Ω.To (fun n => c n (push (p.u.hom n) (up (p.P.obj n) (X n)))) (d (p Y)) := by
  refine h (.of_dist ((((Λ.sumTo_top (F := p.P.tame ξ)).tensor t).reindex (.punitProd κ)).push (F' := V.tame ξ) ⟨p.u.hom⟩) ?_)
  have e : Functor.LaxMonoidal.μ Λ.strict p.P U = Functor.LaxMonoidal.μ Λ.lim _ _ := (congrArg (_ ≫ ·) (Λ.lim.map_id _)).trans (Category.comp_id _)
  rw [Pad.apply_eq, e, ← push_push]; exact (congrArg (dist _ <| push _ ·) ((pushHom _).map_reindex ..)).trans (dist_self _)

theorem pad (h' : Converges Ω c' d') (p : Pad Λ.strict U V)
    (e : ∀ᶠ n in hyperfilter ℕ, ∀ X : SumSubobject _ κ, c n (push (p.u.hom n) (up (p.P.obj n) X)) = c' n X) (Y : SumSubobject _ κ) : d (p Y) = d' Y :=
  (Λ.exists_sumTo Y).elim fun _ t => ((h.to_pad p t).congr (e.mono fun _ e => e _)).unique (h' t)

theorem exists_pad (h' : Converges Ω c' d') (l : ∀ᶠ n in hyperfilter ℕ, (c' n).ExtendsBySpectator (c n)) :
    ∃ p : Pad Λ.strict U V, ∀ {κ : Type} [Finite κ] (Y : SumSubobject _ κ), d (p Y) = d' Y := by
  have key n : ∃ (P : C) (u : P ⊗ U.obj n ⟶ V.obj n), Spectator P ∧
      ((c' n).ExtendsBySpectator (c n) → IsIso u ∧ ∀ {κ : Type} [Finite κ] (X : SumSubobject _ κ), c n (push u (up P X)) = c' n X) := by
    obtain ⟨P, u, s, k⟩ | z := em ((c' n).ExtendsBySpectator (c n))
    exacts [⟨P, u, s, fun _ => k⟩, ⟨_, 0, .unit, (absurd · z)⟩]
  choose P u s k using key
  exact ⟨{ spec := spec_strict Λ (V := seq s) s, u := ⟨u⟩, iso := iso_strict Λ (l.mono fun n l => (k n l).1) }, h.pad h' _ (l.mono fun n l => (k n l).2)⟩

theorem exists_strict (k : ∀ n, Keeps (c n)) {X} {Z : L'.Sub κ} (t : Ω.To X Z) (e : ∀ᶠ n in hyperfilter ℕ, Neutral (X n) ∧ ∃ Y, c n Y = X n) :
    ∃ Y, Frames.strict Λ.strict V Y ∧ d Y = Z := by
  have key n : ∃ Y, (Bridge.size Statement.Numbers.degree) Y = 0 ∧ ((Neutral (X n) ∧ ∃ Y, c n Y = X n) → c n Y = X n) := by
    by_cases z : Neutral (X n) ∧ ∃ Y, c n Y = X n
    exacts [((k n).exists_flat z.1 z.2).imp fun _ h => ⟨h.1, fun _ => h.2⟩, ⟨⊥, size_bot _, (absurd · z)⟩]
  choose X' z r using key
  obtain ⟨Y, s, l, -⟩ := Λ.exists_lim (F := V.tame ξ) (X := X') (c := 0) (.of_tendsto tendsto_const_nhds (.of_forall fun n => div_nonneg (z n).ge (by positivity)))
  exact ⟨Y, Λ.sim_iff.2 ⟨s, _, l, z⟩, ((h l).congr (e.mono r)).unique t⟩

end Converges

variable (C) in
abbrev Words := ℕ → {l : List (Letter C) // l.Nodup}

def long : Filter (Words C) := .ofCountableInter {p | ∃ s : ℕ → List (Letter C), ∀ t : Words C, (∀ᶠ n in hyperfilter ℕ, s n ⊆ t n) → t ∈ p}
  (fun F c h => by
    obtain ⟨f, e⟩ := Set.countable_iff_exists_subset_range.1 c
    choose! s h using h
    refine ⟨fun n => (List.range n).flatMap fun i => @s (f i) n, fun t l p m => h m t ?_⟩
    obtain ⟨i, rfl⟩ := e m
    filter_upwards [l, Nat.hyperfilter_le_atTop (eventually_gt_atTop i)] with n l k a m using l (List.mem_flatMap.2 ⟨i, List.mem_range.2 k, m⟩))
  fun _ _ ⟨s, e⟩ h => ⟨s, fun t l => h (e t l)⟩

instance : CountableInterFilter (long (C := C)) := countableInter_ofCountableInter ..

theorem long_subset (s : ℕ → List (Letter C)) : ∀ᶠ t : Words C in long, ∀ᶠ n in hyperfilter ℕ, s n ⊆ t n := ⟨s, fun _ => id⟩

theorem exists_long {p : Words C → Prop} (s : ℕ → List (Letter C)) : (∀ᶠ t in long, p t) → ∃ t, p t ∧ ∀ n, s n ⊆ t n := fun ⟨s', h⟩ => by
  choose t d a b using fun n => Bridge.Cocone.exists_union (s n) (s' n)
  exact ⟨fun n => ⟨t n, d n⟩, h _ (.of_forall b), a⟩

theorem long_separable {α : Type} [MetricSpace α] {s : Set α} {p : Words C → Set α} (h : TopologicalSpace.IsSeparable s) (c : ∀ t, IsClosed (p t))
    (e : ∀ x ∈ s, ∀ᶠ t in long, x ∈ p t) : ∀ᶠ t in long, s ⊆ p t :=
  let ⟨_, l, k, d⟩ := h.exists_countable_dense_subset
  ((eventually_countable_ball k).2 fun x m => e x (l m)).mono fun t h => d.trans (closure_minimal h (c t))

variable (K : Completion C L) (t : Words C)

abbrev Words.obj := seq fun n => spectator_word (U := factor C) (·.2.2) (t n)

def Words.chart : Chart L' (Λ.strict.obj t.obj) := (exists_converges Λ Ω fun n => keeps_word K _ (t n).2).choose

theorem Words.converges : Converges Ω (fun n => K.φ _ (t n).2) (t.chart Λ Ω K) := Exists.choose_spec _
theorem Words.keeps : Keeps (t.chart Λ Ω K) := (t.converges ..).keeps fun _ => keeps_word ..

def Words.constants : Class L' := Ω.cls fun n => Neutral ⊓ K.inWord _ (t n).2

variable {Ω K} {Y : L'.Sub κ}

theorem long_constants (s : K.Saturated) : Ω.Strict Y → ∀ᶠ t : Words C in long, t.constants Ω K Y := fun ⟨X, l, h⟩ => by
  choose w X' k z d using fun n : ℕ => s (h n) (1 / (n + 1)) (by positivity)
  have l := l.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun n => (d n).le) (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop))
  classical
  refine (long_subset w).mono fun t e => ⟨fun n => if w n ⊆ t n then X' n else ⊥, l.congr (e.mono (by simp +contextual)), fun n => ?_⟩
  dsimp only; split_ifs with m; exacts [⟨z n, K.has_mono (k n) (t n).2 m⟩, Class.bot _]

theorem Words.exists_eq {X} {a : ℝ} (l : Ω.To X Y)
    (h : ∀ ε > 0, ∀ᶠ n in hyperfilter ℕ, ∃ Z, K.Has (t n).1 Z ∧ dist Z (X n) ≤ ε ∧ ht Z / (ξ n).exp ≤ a) : ∃ Z, t.chart Λ Ω K Z = Y := by
  obtain ⟨Z, e, k, z, d⟩ := Ω.diagonal (fun n => ⟨⊤, (K.inWord _ (t n).2).top⟩) h
  choose _ Z s r using fun n => K.exists_sat (k n)
  obtain ⟨Y', -, l', -⟩ := Λ.exists_lim (F := t.obj.tame ξ) (X := Z) (c := -a) <| .of_tendsto tendsto_const_nhds <| d.mono fun n h => by
    rw [← r, K.ht_eq _ _ (s n), neg_div] at h; exact neg_le.1 h.2
  exact ⟨Y', ((t.converges Λ Ω K l').congr (.of_forall r)).unique (l.congr_dist (squeeze_zero' (by simp) (d.mono fun _ => And.left) z))⟩

theorem eventually_long_chart_surjOn {s : Set (L'.Sub κ)} (h : TopologicalSpace.IsSeparable s) : ∀ᶠ t : Words C in long, ∀ Y ∈ s, Bdl Y → ∃ Z, t.chart Λ Ω K Z = Y := by
  have key (a : ℕ) : ∀ᶠ t : Words C in long, {Y ∈ s | Bdl Y ∧ ht Y < a} ⊆ closure {Y | (∃ Z, t.chart Λ Ω K Z = Y) ∧ ht Y < a} := by
    refine long_separable (h.mono fun _ => And.left) (fun _ => isClosed_closure) fun Y ⟨_, b, l⟩ => ?_
    obtain ⟨X, b⟩ := Ω.exists_best b
    choose w Z k d e using fun n : ℕ => K.dense (b.bdl n) (min (1 / (n + 1)) (ξ n).exp) (by positivity)
    refine (long_subset w).mono fun t m => subset_closure ⟨t.exists_eq Λ (a := a + 1) b.lim fun ε p => ?_, l⟩
    filter_upwards [m, b.tendsto_ht.eventually_le_const l, Nat.hyperfilter_le_atTop (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const p)] with n m l p
    exact ⟨Z n, K.has_mono (k n) (t n).2 m, (d n).le.trans (min_le_of_left_le p), by grw [e n, min_le_right, add_div, l, div_self_le_one]⟩
  refine (eventually_countable_forall.2 key).mono fun t h Y m b => ?_
  obtain ⟨⟨a, l⟩, X, x⟩ := And.intro (exists_nat_gt (ht Y)) (Ω.exists_to Y)
  refine t.exists_eq Λ (a := a) x fun ε p => ?_
  obtain ⟨_, ⟨⟨Z, rfl⟩, l⟩, d⟩ := Metric.mem_closure_iff.1 (h a ⟨m, b, l⟩) ε p
  obtain ⟨Z, s, e⟩ := exists_sat_eq (t.chart Λ Ω K) Z
  obtain ⟨X', b⟩ := Λ.exists_best s
  have b := e ▸ (t.converges Λ Ω K).best (fun _ => keeps_word ..) b
  filter_upwards [b.tendsto_ht.eventually_le_const l, (x.tendsto_dist b.lim).eventually_le_const d] with n l d
  exact ⟨_, ⟨_, _, rfl⟩, (dist_comm ..).trans_le d, l⟩

theorem long_closure {s : Set (L'.Sub κ)} (h : TopologicalSpace.IsSeparable s) : ∀ᶠ t : Words C in long, s ⊆ closure (.range (t.chart Λ Ω K ·)) :=
  long_separable h (fun _ => isClosed_closure) fun Y _ =>
    let ⟨X, b, l⟩ := mem_closure_iff_seq_limit.1 (Degrees.dense Y)
    (eventually_long_chart_surjOn Λ (Set.countable_range X).isSeparable).mono fun _ h => mem_closure_of_tendsto l (.of_forall fun n => h _ ⟨n, rfl⟩ (b n))

end GaussianFoundations.Cat.Frames
end
end

-- Categories/Frames/Expressions.lean
section
noncomputable section
namespace GaussianFoundations.Cat.Frames
open CategoryTheory Limits MonoidalCategory Function Filter Statement Bridge Sorts
variable {κ ν : Type} [Finite κ] [Finite ν] {Z : Flow}

section
variable {S D : Type} [SmallCategory D] [Abelian D] [MonoidalCategory D] [SymmetricCategory D] [Numbers D] [Statement.Rules D] [SmallCategory S]
  [MonoidalCategory S] [SymmetricCategory S] [Preadditive S] [HasFiniteBiproducts S] {ι : S ⥤ D} [ι.Braided] [ι.Additive] [Sorted ι]
  {U V V' W : S} (A : Z → Subobject (ι.obj W)) {X : Z → SumSubobject (ι.obj V) κ}

theorem Pad.apply_rep (p : Pad ι V V') (m : κ → (U ⟶ V)) (Y) :
    p (rep (fun i => ι.map (m i)) Y) = rep (fun i => ι.map ((β_ _ _).hom ≫ p.P ◁ m i ≫ p.u)) (tensorSubobject ι Y p.P) := by
  obtain ⟨E, f, -, rfl⟩ := exists_eq_image Y
  rw [cylinder_imageSubobject, rep_image, rep_image, Pad.apply_eq, up_im, push_im]; exact (im_eq_im (β_ E _).hom (by simp)).symm

def IsExpr (X : Z → SumSubobject (ι.obj V) κ) : Prop :=
  ∃ (U : S) (m : κ → (U ⟶ V)) (Y : _), Expression ι A Y ∧ ∀ u, X u = rep (fun i => ι.map (m i)) (Y u)

namespace IsExpr
variable {A}

theorem const {Y : SumSubobject _ κ} : strict ι V Y → IsExpr A fun _ => Y := fun ⟨U, m, e⟩ =>
  ⟨U, m, fun _ => ⊤, .strict ⟨U, 𝟙 U, by simp⟩, fun _ => (rep_top.trans e).symm⟩

theorem map (f : Mat κ ν) : IsExpr A X → IsExpr A fun u => (X u).map f := fun ⟨U, m, Y, h, e⟩ =>
  ⟨U, f.app m, Y, h, fun u => by apply GaussianFoundations.Lin.Sub.ext; intro; simp [e, map_app]⟩

theorem pad (p : Pad ι V V') : IsExpr A X → IsExpr A fun u => p (X u) := fun ⟨_, m, _, h, e⟩ =>
  ⟨_, _, _, h.cyl p.P, fun u => (congrArg (p ·) (e u)).trans (p.apply_rep m _)⟩

theorem back (n : κ → (U ⟶ V)) : IsExpr A X → Expression ι A fun u => back (fun i => ι.map (n i)) (X u) := fun ⟨_, m, _, h, e⟩ => by
  convert (h.img (strictMap (biproduct.lift m))).preimg (strictMap (biproduct.lift n))
  exact ext_elems fun a => by simp only [mem_back, e, mem_rep, mem_preimg, mem_img, ← (ev_map_sum ι V).1.eq_iff, ← ev_comp, ← ι.map_comp, biproduct.lift_π]

theorem fibre {X' : Z → SumSubobject (ι.obj V) ν} (f : Mat κ ν) : IsExpr A X → IsExpr A X' → IsExpr A fun u => X u ⊓ (X' u).comap f := fun ⟨U, m, _, h, e⟩ k =>
  ⟨U, m, _, h.inf (k.back (f.app m)), fun u => by apply GaussianFoundations.Lin.Sub.ext; intro; simp [e, map_app]; grind⟩

end IsExpr
end

variable {C : Type} [SmallCategory C] [Abelian C] [MonoidalCategory C] [SymmetricCategory C] [Numbers C] [Statement.Rules C] {L L' : Lin} [World L]
  [World L'] {ξ : ℕ → ℝ} {Λ : LimitCategory (fun _ => C) ξ} {Ω : ModelUltralimit (hyperfilter ℕ) (fun _ => L) (fun n => (ξ n).exp) L'}
  {V : ConstSeq fun _ => C} (K : Completion C L)

theorem word_le {l t} (h k) (s : l ⊆ t) : (K.φ l h).ExtendsBySpectator (K.φ t k) :=
  let ⟨P, f, p, i, e⟩ := Bridge.Cocone.exists_move (U := factor C) (·.2.2) h k s; ⟨P, f, p, i, e _⟩

theorem long_expr (sat : K.Saturated) {s} (v : ∀ n, Spectator (V.obj n)) {A : Z → Subobject (Λ.strict.obj V)} {A' : Z → L'.Sub Unit}
    (code : ∀ z, ∃ X, Λ.SumTo (F := V.tame ξ) X (auxiliaryTransform (A z)) ∧ Ω.To (fun n => K.chart s (v n) (X n)) (A' z))
    (tr : Z → PartialRankEmbedding (Ω.constants.algebraic A') L') (const : ∀ u {κ : Type} [Finite κ] (X : L'.Sub κ), Ω.constants X → tr u X = X)
    (copy : ∀ u g z, tr u (perm g (A' z)) = perm g (A' (z * u))) {E : L'.Sub κ} (h : Ω.constants.expr A' E) :
    ∀ᶠ t : Words C in long, ∃ X, IsExpr A X ∧ ∀ u, t.chart Λ Ω K (X u) = tr u E := by
  let P := (Ω.constants.algebraic A').sep (fun E => ∀ᶠ t : Words C in long, ∃ X, IsExpr A X ∧ ∀ u, t.chart Λ Ω K (X u) = tr u E)
    (.of_forall fun _ => ⟨_, .const (Class.top _), by simp⟩)
    (fun _ _ a b h k => (h.and k).mono fun _ ⟨⟨X, h, e⟩, Y, k, e'⟩ => ⟨_, h.fibre 1 k, fun u => by
      rw [Lin.Sub.comap_one, Hom.map_inf, e, e', PHom.map_inf _ a b]⟩)
    (fun f _ a h => h.mono fun _ ⟨X, h, e⟩ => ⟨_, h.map f, fun u => by rw [Hom.map_map, e, PHom.map_map _ f a]⟩)
    fun f _ a h => h.mono fun _ ⟨X, h, e⟩ => ⟨_, .fibre f (.const (Class.top _)) h, fun u => by rw [top_inf_eq, Hom.map_comap, e, PHom.map_comap _ f a]⟩
  refine (Constants.expr_le (P := P) |>.2 ⟨fun κ _ Y y => ⟨Constants.algebraic_const y, ?_⟩, fun g z => ⟨by simp, ?_⟩⟩ h).2
  · refine (long_constants sat y).mono fun t ⟨X, l, m⟩ => ?_
    obtain ⟨X, s, e⟩ := (t.converges Λ Ω K).exists_strict (fun _ => keeps_word ..) l (.of_forall fun n => ⟨(m n).1, (m n).2.2⟩)
    exact ⟨_, .const s, fun u => e.trans (const u Y y).symm⟩
  obtain ⟨d, h⟩ := exists_converges Λ Ω (c := fun n => K.chart (g s) (v n)) fun _ => (keeps_word ..).pull _
  filter_upwards [long_subset fun n => [(g s, ⟨_, v n⟩)]] with t m
  obtain ⟨p, e⟩ := (t.converges Λ Ω K).exists_pad h <| m.mono fun n m => let ⟨P, f, p, _, e⟩ := word_le K (List.nodup_singleton _) (t n).2 m
    ⟨P, P ◁ (ρ_ _).inv ≫ f, p, inferInstance, fun X => by rw [← push_push, ← up_push]; exact e _⟩
  refine ⟨_, .pad (X := fun u => auxiliaryTransform (A (z * u))) p ⟨V, fun _ => 𝟙 V, _, .code z, fun u => ?_⟩, fun u => ?_⟩
  · simp only [rep, shf_eq_im_arrow, along_im, Λ.strict.map_id, Category.comp_id]
  obtain ⟨X, x, y⟩ := code (z * u)
  rw [e, copy]; exact (h x).unique (by simpa using Ω.to_perm g y)

end GaussianFoundations.Cat.Frames
end
end

-- Categories/Frames/IncreasingConstants.lean
section
noncomputable section
namespace GaussianFoundations.Cat.Frames
open CategoryTheory MonoidalCategory Function Filter Topology Statement Bridge
open scoped NNReal
variable {C : Type} [SmallCategory C] [Abelian C] [MonoidalCategory C] [SymmetricCategory C] [Numbers C] [Statement.Rules C] {L L' : Lin} [World L]
  [World L'] {ξ : ℕ → ℝ} (Λ : LimitCategory (fun _ => C) ξ) {Ω : ModelUltralimit (hyperfilter ℕ) (fun _ => L) (fun n => (ξ n).exp) L'}
  {κ I : Type} [Finite κ] {K : Completion C L}

theorem exists_nested {P : ℕ → Class L} {T : ℝ → L'.Sub κ} (m : Monotone T) (c : Continuous T) (h : ∀ w, Ω.cls P (T w)) :
    ∃ X : ℕ → ℝ → L.Sub κ, (∀ n, Monotone (X n)) ∧ (∀ n w, P n (X n w)) ∧ ∀ w, Ω.To (X · w) (T w) := by
  choose Y t p using h
  obtain ⟨q, d⟩ := TopologicalSpace.exists_dense_seq ℝ
  let Z j n := ((Finset.Iic j).filter (q j ≤ q ·)).inf fun i => Y (q i) n
  have z j : Ω.To (Z j) (T (q j)) := by
    convert Limit.To.finsetInf fun i _ => t (q i)
    exact le_antisymm (Finset.le_inf fun _ h => m (Finset.mem_filter.1 h).2) (Finset.inf_le (f := (T <| q ·)) (by simp))
  let X i n w := ((Finset.Iic i).filter (q · ≤ w)).sup (Z · n)
  have le {i j n w} (l : j ≤ i) (k : q j ≤ w) : Z j n ≤ X i n w := Finset.le_sup (f := (Z · n)) (by simp [l, k])
  refine ⟨fun n => X n n, fun n _ _ l => Finset.sup_mono (by gcongr), fun n w => by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))), fun w => (t w).congr_dist ?_⟩
  refine tendsto_zero_of_le (by simp) fun ε e => ?_
  have near := Metric.tendsto_nhds.1 (c.tendsto w) _ (half_pos e)
  obtain ⟨a, b, k, near⟩ := near.exists_Ioo_subset
  obtain ⟨⟨_, ⟨j, rfl⟩, x⟩, _, ⟨i, rfl⟩, y⟩ := And.intro (d.exists_between k.1) (d.exists_between k.2)
  filter_upwards [Nat.hyperfilter_le_atTop (eventually_ge_atTop j),
    ((t w).tendsto_excess₂ (z j)).eventually_le_const ((excess_le_dist₂ ..).trans_lt (Metric.mem_ball'.1 (near ⟨x.1, x.2.trans k.2⟩))),
    (((t (q i)).sup (.finsetSup (s := (Finset.Iic i).filter (q · ≤ w)) fun j _ => z j)).tendsto_excess₂ (t w)).eventually_le_const <|
      ((excess_mono₃ (sup_le le_rfl (Finset.sup_le fun _ h => m ((Finset.mem_filter.1 h).2.trans y.1.le))) le_rfl).trans (excess_le_dist₂ ..)).trans_lt
        (near ⟨k.1.trans y.1, y.2⟩)] with n l u v
  refine (add_le_add ((excess_mono₃ (Finset.sup_le fun j h => ?_) le_rfl).trans v) ((excess_mono₃ le_rfl (le l x.2.le)).trans u)).trans (add_halves ε).le
  have h := (Finset.mem_filter.1 h).2
  exact (le_total j i).elim (fun l => le_sup_of_le_right (le l h)) fun l => le_sup_of_le_left (Finset.inf_le (f := fun i => Y (q i) n) (by simp [l, h.trans y.1.le]))

variable [Sheaves L'] {A : I → L'.Sub Unit} (σ : Sections Ω.constants A)

theorem continuous_T (k) : Continuous (σ.T k) := by
  have r w : rk (σ.T k w) = max 0 (min w k) := by
    obtain l | p := le_total w 0
    · simp [σ.T_eq_bot l, l]
    obtain l | l := le_total w k
    exacts [by simp [σ.rk_T p l, l, p], by simp [σ.T_eq_top l, l]]
  refine (LipschitzWith.mk_one fun v w => ?_).continuous
  rw [dist_eq_rk, ← (σ.T_mono k).map_sup, ← (σ.T_mono k).map_inf, r, r, Real.dist_eq]; grind

theorem long_widths (s : K.Saturated) : ∀ᶠ t : Words C in long, Nonempty (Widths σ (t.chart Λ Ω K)) := by
  filter_upwards [eventually_countable_forall.2 fun k => long_separable (p := fun t => {Y | t.constants Ω K Y})
    (TopologicalSpace.isSeparable_range (continuous_T σ k)) (fun _ => Ω.closed_cls _ _) (Set.forall_mem_range.2 fun w => long_constants s (σ.const_T k w))] with t h
  choose X mono p lim using fun k => exists_nested (σ.T_mono k) (continuous_T σ k) fun w => h k ⟨w, rfl⟩
  let Y k n w := X k n w ⊔ .map (.widen (k.sub_le 1)) ⊤
  have nest {j k w w'} n (h : j ≤ k) (l : w ≤ w') : (Y j n w).map (.widen h) ≤ Y k n w' := by
    obtain rfl | g := h.eq_or_lt
    · rw [Mat.widen_self, Lin.Sub.map_one]; exact sup_le_sup_right (mono j n l) _
    rw [← Mat.widen_comp (Nat.le_sub_one_of_lt g) (k.sub_le 1), ← Lin.Sub.map_map]; exact le_sup_of_le_right (Lin.Sub.map_mono _ le_top)
  have lim (w : ℝ≥0) : Ω.To (Y ⌈w⌉₊ · w) (σ.T _ w) := by
    convert (lim ⌈w⌉₊ w).sup (Limit.To.map Ω.to_top (.widen (Nat.sub_le _ 1)))
    rw [← σ.T_nat, left_eq_sup]; refine σ.T_mono _ (show ((⌈w⌉₊ - 1 : ℕ) : ℝ≥0) ≤ w from ?_)
    obtain z | z := ⌈w⌉₊.eq_zero_or_pos
    exacts [by simp [z], (Nat.lt_ceil.1 (Nat.sub_one_lt z.ne')).le]
  have key (w : ℝ≥0) n : ∃ (E : C) (f : ℕ → (E ⟶ t.obj.obj n)), IsConstant E ∧ (∀ i, ⌈w⌉₊ ≤ i → f i = 0) ∧
      Injective (ev fun i : Fin ⌈w⌉₊ => f i) ∧ K.φ _ (t n).2 (im fun i : Fin ⌈w⌉₊ => f i) = Y _ n w := by
    have m : (Neutral ⊓ K.inWord _ (t n).2) (Y ⌈w⌉₊ n w) := Class.sup _ (p ..) (Class.map _ (Class.top _))
    obtain ⟨Z, z, e⟩ := (keeps_word K _ (t n).2).exists_flat m.1 m.2.2
    obtain ⟨E, f, i, rfl⟩ := exists_im Z
    exact ⟨E, fun i => if h : i < ⌈w⌉₊ then f ⟨i, h⟩ else 0, constant_of_inj (t.obj.2.1 n) i (size_im degree i ▸ z), fun _ h => dite_eq_right h.not_gt,
      by simpa using ⟨i, e⟩⟩
  choose E f const zero inj eq using key
  have wide {w k} n (h : ⌈w⌉₊ ≤ k) : (im fun i : Fin k => f w n i) = (im fun i : Fin _ => f w n i).map (.widen h) := by
    rw [map_im, Mat.widen_app]; congr; ext1 i; split_ifs with l; exacts [rfl, zero _ _ _ (not_lt.1 l)]
  have lift {w w' : ℝ≥0} (l : w ≤ w') n : ∃ u, ∀ i, u ≫ f w' n i = f w n i := by
    have h := Nat.ceil_mono l
    obtain ⟨u, e⟩ := exists_lift (g := fun i : Fin ⌈w'⌉₊ => f w n i) (inj w' n) <| (K.φ _ (t n).2).le_of_sat
      (sat_top_of_dgr_eq_zero (t.obj.2.1 n) (dgr_im_eq_zero (const ..) (t.obj.2.1 n) _)) le_top (by rw [wide n h, Hom.map_map, eq, eq]; exact nest n h l)
    exact ⟨u, fun i => (lt_or_ge i _).elim (congrFun e ⟨i, ·⟩) fun k => by simp [zero _ _ _ k, zero _ _ _ (h.trans k)]⟩
  choose u lift using @lift
  let T w : ConstSeq fun _ => C := ⟨E w, const w, _, .of_forall fun n => by rw [← size_im rank (inj w n), ← (K.φ _ (t n).2).rk_eq]; exact rk_le_card _⟩
  have ext {w w'} {a b : T w ⟶ T w'} (h : ∀ n i, a.hom n ≫ f w' n i = b.hom n ≫ f w' n i) : a = b :=
    ObjectProperty.hom_ext _ (funext fun n => elementMap_ext fun x => inj w' n (by simp only [← ev_comp, h]))
  refine ⟨{ obj := T, map h := ⟨u h.le⟩, map_id _ := ext (by simp [lift]), map_comp _ _ := ext (by simp [lift]) }, fun w i => ⟨(f w · i)⟩,
    fun h i => ObjectProperty.hom_ext _ (funext fun n => lift h.le n i), fun l => ObjectProperty.hom_ext _ (funext fun n => zero _ n _ (Nat.ceil_le.2 l)),
    fun l => inj_strict Λ (.of_forall fun n _ _ e => inj _ n (funext fun i => congrFun e (i.castLE (Nat.ceil_le.2 l)))), fun {w k} l => ?_⟩
  have h := Nat.ceil_le.2 l
  rw [← σ.map_T h (w := w) (Nat.le_ceil w)]
  exact (t.converges Λ Ω K (Λ.sumTo_sim _)).unique (((lim w).map _).congr (.of_forall fun n => by rw [← eq, ← Hom.map_map, ← wide]))

end GaussianFoundations.Cat.Frames
end
end

-- Categories/Frames/Existence.lean
section
noncomputable section
namespace GaussianFoundations.Cat.Frames
open CategoryTheory MonoidalCategory Function Filter Topology Statement Bridge
variable {C : Type} [SmallCategory C] [Abelian C] [MonoidalCategory C] [SymmetricCategory C] [Numbers C] [Statement.Rules C] {L L' : Lin} [World L]
  [World L'] {ξ : ℕ → ℝ} {Λ : LimitCategory (fun _ => C) ξ} (Ω : ModelUltralimit (hyperfilter ℕ) (fun _ => L) (fun n => (ξ n).exp) L')
  {κ I : Type} [Finite κ] (K : Completion C L) (N : Set Site) (t : Words C) {V V' : ConstSeq fun _ => C} {s : Site}

def Framed (d : Chart L' (Λ.strict.obj (V ⊗ t.obj))) : Prop :=
  ∃ (l : ℕ → _) (c : ∀ n, Chart L (V.obj n ⊗ word (factor C) (t n))), (∀ n, Over K N (l n) (c n)) ∧ Converges Ω c d

theorem exists_fresh (c : N.Countable) (l : ℕ → List (Letter C)) : ∃ s ∉ N, ∀ n W, (s, W) ∉ l n := by
  obtain ⟨s, -, h⟩ := Site.exists_new Unit (c.union (Set.countable_iUnion fun n => Colimit.countable_sites (l n)))
  exact ⟨s (), fun m => h () (.inl m), fun n _ m => h () (.inr (Set.mem_iUnion.2 ⟨n, _, m, rfl⟩))⟩

variable (Λ) {N} in
theorem exists_single (v : ∀ n, Spectator (V.obj n)) (o : s ∉ N) (h : ∀ n W, (s, W) ∉ (t n).1) :
    ∃ d : Chart L' (Λ.strict.obj (V ⊗ t.obj)), Framed Ω K N t d ∧ Converges Ω (fun n => K.φ ((s, ⟨_, v n⟩) :: t n) ((t n).2.cons (h n _))) d :=
  (exists_converges Λ Ω (V := V ⊗ t.obj) fun n => keeps_word K _ ((t n).2.cons (h n ⟨_, v n⟩))).imp fun _ k =>
    ⟨⟨_, _, fun n => over_single K (a := (s, ⟨_, v n⟩)) _ o, k⟩, k⟩

variable {Ω K N t}

theorem Over.spec {W : C} {l t c} (o : Over K N (V := W) (t := t) l c) : Spectator W := by
  obtain ⟨e, h, j, -⟩ := o; exact ((K.φ _ (j.eq ▸ h).of_append_left).pull e).spec

section
variable {l : ℕ → List (Letter C)} {c : ∀ n, Chart L (V.obj n ⊗ word (factor C) (t n))} {d : Chart L' (Λ.strict.obj (V ⊗ t.obj))}
  (o : ∀ n, Over K N (l n) (c n)) (h : Converges Ω c d)

include h in
theorem Converges.on {S} (o : ∀ n (X : SumSubobject _ κ), On S (c n (push (β_ _ _).hom (up _ X)))) (b : Spectator (Λ.strict.obj t.obj)) (X : SumSubobject _ κ) :
    On S (d (Pad.right b X)) := (Λ.exists_sumTo X).elim fun _ x => Ω.on_of_to (h.to_pad (.right b) x) fun n => o n _

include h in
theorem Converges.left {c' : ∀ n, Chart L ((V'.obj n ⊗ V.obj n) ⊗ word (factor C) (t n))} {d'} (k : Converges Ω (V := (V' ⊗ V) ⊗ t.obj) c' d')
    (e : ∀ n {κ : Type} [Finite κ] (X : SumSubobject _ κ), c' n (push (α_ _ _ _).inv (up _ X)) = c n X) (v) : ((Pad.left v).beside _).chart d' = d :=
  chart_ext (k.pad h _ (.of_forall fun n X => .trans (by dsimp only; rw [id_whiskerRight, Category.comp_id]; rfl) (e n X)))

include o h in
theorem exists_joint (v : ∀ n, Spectator (V'.obj n)) (x : s ∉ N) (y : ∀ n W, (s, W) ∉ l n) {z : ∀ n, _} {e : Chart L' (Λ.strict.obj (V' ⊗ t.obj))}
    (k : Converges Ω (fun n => K.φ ((s, ⟨_, v n⟩) :: t n) (z n)) e) : ∃ j, Framed Ω K N t j ∧ Joint (t.chart Λ Ω K) d e j := by
  choose c' o' r using fun n => (o n).cons (a := (s, ⟨_, v n⟩)) x (y n _)
  obtain ⟨j, q⟩ := exists_converges Λ Ω (V := (V' ⊗ V) ⊗ t.obj) fun n => (o' n).keeps
  exact ⟨j, ⟨_, _, o', q⟩, h.left q fun n => (r n).1, fun _ => chart_ext (q.pad k _ (.of_forall fun n => (r n).2 _)),
    fun X Y => On.indep (h.on (S := {s}ᶜ) (fun n X => On.mono ((o n).on X) (by rintro _ ⟨⟨a, m, rfl⟩, -⟩ rfl; exact y n _ m)) _ X)
      (k.on (S := {s}) (fun n X => (single_side K (z n) X).symm ▸ K.on_chart s (v n) X) _ Y) disjoint_compl_left⟩

end

variable (Λ K t) [Sheaves L'] {A : I → L'.Sub Unit} (σ : Sections Ω.constants A)

def Thin : Prop := ∀ ⦃κ : Type⦄ [Finite κ] (k) ⦃G : L'.Sheaf κ⦄, σ.Dom G →
  ∃ X, Ω.To X (σ.Γ k G) ∧ ∀ n, Neutral (X n) ∧ ∃ l, K.Has l (X n) ∧ ∀ a ∈ l, a.1 ∈ σ.sites → a ∈ (t n).1

variable {K t σ}

def atlas (thin : Thin K t σ) : Atlas σ (t.chart Λ Ω K) where
  Mem := Framed Ω K σ.sites t
  keeps := fun ⟨_, _, o, h⟩ => h.keeps fun n => (o n).keeps
  const := fun ⟨_, _, o, h⟩ ⟨_, m, e⟩ => e ▸ h.strict (fun n => (o n).keeps) m
  off X := fun ⟨_, _, o, h⟩ => h.on (fun n X => On.mono ((o n).on X) fun _ => And.right) _ X
  base {_ _ V _} s X := fun ⟨_, c, o, h⟩ =>
    h.pad (t.converges Λ Ω K) (.left s) (.of_forall fun n X => (congrArg (c n ·) (push_id (up (V.obj n) X))).trans ((o n).base _ X)) X
  enough v := by
    obtain ⟨W, w, ⟨p⟩⟩ := exists_exact Λ v
    obtain ⟨s, x, y⟩ := exists_fresh _ σ.countable fun n => (t n).1
    exact ⟨_, p, (exists_single Λ Ω K t w x y).imp fun _ => And.left⟩
  joint := by
    rintro V V' _ _ ⟨l, _, o, h⟩ ⟨l', _, o', h'⟩
    obtain ⟨s, x, y⟩ := exists_fresh _ σ.countable fun n => l n ++ l' n
    simp only [List.mem_append, not_or, forall_and] at y
    have v n := (o' n).spec
    obtain ⟨e, -, k⟩ := exists_single Λ Ω K t v x fun n W m => y.1 n W ((o n).subset m)
    exact ⟨e, exists_joint o h v x y.1 k, exists_joint o' h' v x y.2 k⟩
  sections := by
    rintro κ _ V _ G ⟨_, _, o, h⟩ g
    choose X t' z using (thin · g)
    choose z l has sub using z
    choose Q _ c s o' mem e using fun n => (o n).append ((List.range n).flatMap (l · n))
    obtain ⟨d, q⟩ := exists_converges Λ Ω (V := (seq s ⊗ V) ⊗ t.obj) fun n => (o' n).keeps
    refine ⟨seq s, spec_strict Λ s, d, ⟨_, _, o', q⟩, h.left q e _, fun k => q.exists_strict (fun n => (o' n).keeps) (t' k) ?_⟩
    filter_upwards [Nat.hyperfilter_le_atTop (eventually_gt_atTop k)] with n l
    exact ⟨z k n, (o' n).has (has k n) fun a m => mem n a (List.mem_flatMap.2 ⟨k, List.mem_range.2 l, m⟩) (sub k n a m)⟩

theorem reg_of_to (thin : Thin K t σ) (v : ∀ n, Spectator (V.obj n)) {X} {Y : SumSubobject _ κ} {Z} (x : Λ.SumTo (F := V.tame ξ) X Y)
    (z : Ω.To (fun n => K.chart s (v n) (X n)) Z) (r : Ω.constants.regular A Z) : (atlas Λ thin).Reg V Y := by
  obtain ⟨s', a, b⟩ := exists_fresh _ σ.countable fun n => (t n).1
  obtain ⟨d, f, h⟩ := exists_single Λ Ω K t v a b
  have e : d (Pad.right (t.chart Λ Ω K).spec Y) = perm (.swap s s') Z :=
    ((h.to_pad (V := V ⊗ t.obj) (.right (t.chart Λ Ω K).spec) x).congr (X' := fun n => K.chart s' (v n) (X n))
      (.of_forall fun n => single_side K ((t n).2.cons (b n ⟨_, v n⟩)) (X n))).unique (by simpa using Ω.to_perm (.swap s s') z)
  rw [(Atlas.Frame.mk (𝒜 := atlas Λ thin) (.of (𝟙 V)) f).reg, Pad.chart_apply, Pad.beside_right, Pad.of_apply, Λ.strict.map_id, push_id, e]
  exact Constants.regular_perm _ r

end GaussianFoundations.Cat.Frames
end
end

-- Categories/Frames/Kernels.lean
section
noncomputable section
namespace GaussianFoundations.Cat.Frames
open CategoryTheory Limits MonoidalCategory Function Filter Topology MeasureTheory Statement Bridge Sorts
open scoped NNReal
variable {S D : Type} [SmallCategory D] [Abelian D] [MonoidalCategory D] [SymmetricCategory D] [Numbers D] [Statement.Rules D] [SmallCategory S]
  [MonoidalCategory S] [SymmetricCategory S] [Preadditive S] [HasFiniteBiproducts S] {ι : S ⥤ D} [ι.Braided] [ι.Additive] [Sorted ι]
  {B W : S} {L : Lin} [World L] {κ : Type} [Finite κ] {C : Constants L} {Z : Flow} {A' : Z → L.Sub Unit} {σ : Sections C A'}
  {t : Chart L (ι.obj B)} (τ : Widths σ t) {w w' : ℝ≥0} {j k : ℕ} {π : Primes Z} (K : ModelKernelFamily π σ) {ψ φ : Z → ℝ} {E F : D}

theorem rep_back (m : κ → (E ⟶ F)) (Y) : rep m (back m Y) = Y ⊓ im m := by apply GaussianFoundations.Lin.Sub.ext; intro; simp [mem_im]; grind

theorem dist_rep (c : Chart L F) {m : κ → (E ⟶ F)} (i : Injective (ev m)) (X Y) : distance X Y = dist (c (rep m X)) (c (rep m Y)) := by
  rw [dist_eq_rk, ← c.map_sup, ← c.map_inf, ← rep_sup, ← rep_inf i, c.rk_eq, c.rk_eq, rank_rep_of_injective i, rank_rep_of_injective i, distance]

namespace Widths

def emb (k) (X : Subobject (ι.obj (τ.T.obj w))) := t (rep (fun i : Fin k => ι.map (τ.m w i)) X)

variable (l : w ≤ k) (X Y : Subobject (ι.obj (τ.T.obj w)))
include l

theorem dist_emb : distance X Y = dist (τ.emb k X) (τ.emb k Y) := dist_rep t (τ.inj l) X Y
theorem emb_inf : τ.emb k (X ⊓ Y) = τ.emb k X ⊓ τ.emb k Y := by simp only [emb, rep_inf (τ.inj l), t.map_inf]
theorem emb_back (Y) : τ.emb k (back (fun i : Fin k => ι.map (τ.m w i)) Y) = t Y ⊓ σ.T k w := by rw [emb, rep_back, t.map_inf, ← sim, τ.chart l]

theorem emb_preimg (h : w ⟶ w') (l' : w' ≤ k) (X) : τ.emb k (preimg (ι.map (τ.T.map h)) X) = τ.emb k X ⊓ σ.T k w := by
  refine .trans (congrArg _ (ext_elems fun a => ?_)) (τ.emb_back l _)
  simp [← τ.map_m h, (τ.inj l').eq_iff]

theorem emb_widen (h : k ≤ j) : τ.emb j X = (τ.emb k X).map (.widen h) := by
  obtain ⟨E, f, -, rfl⟩ := exists_eq_image X
  rw [emb, emb, ← t.map_map, rep_image, rep_image, map_im, Mat.widen_app]; congr; ext1 i
  split_ifs with z; exacts [rfl, by simp [τ.zero (l.trans (Nat.cast_le.2 (not_lt.1 z)))]]

theorem ht_emb (h : Keeps t) (s : IsSubbundle X) : ht (τ.emb k X) = Statement.height X := by
  have q := (isQuot_ofSubobject_cokernel X).along (τ.inj l)
  rw [← auxiliaryTransform.map_top, ← rep, ← rep, rep_top] at q
  rw [emb, h.ht_eq ((q.bundle_iff.1 s).trans (strict_sat (strict_sim _))), Statement.height, (isQuot_rep (τ.inj l) X).size degree, size_bot, sub_zero]

end Widths

theorem separable_kernels (k) : TopologicalSpace.IsSeparable (K.K k '' {ψ | IsProfile ψ}) := by
  have : Fact ((1 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  obtain ⟨_, l, c, d⟩ := (TopologicalSpace.IsSeparable.of_separableSpace (.range fun ψ : {ψ : Z → ℝ // IsProfile ψ} => ψ.2.2.toL1)).exists_countable_dense_subset
  choose f e using l
  have := c.to_subtype
  refine ⟨_, Set.countable_range fun x => K.K k (f (Subtype.property x)), Set.forall_mem_image.2 fun ψ p => Metric.mem_closure_range_iff.2 fun ε z => ?_⟩
  obtain ⟨x, m, l⟩ := Metric.mem_closure_iff.1 (d ⟨⟨ψ, p⟩, rfl⟩) ε z
  refine ⟨⟨x, m⟩, lt_of_le_of_lt (le_of_le_of_eq ?_ (congrArg _ (e m))) l⟩
  dsimp only; obtain ⟨φ, q⟩ := f m
  have r {ψ} (p : IsProfile ψ) : rk (K.K k ψ) = max (k - ∫ z, ψ z) 0 := by simpa using K.rk_eq p k.cast_nonneg le_rfl
  have a : dist p.2.toL1 q.2.toL1 = Z.dist₁ ψ φ := by rw [dist_eq_norm, ← Integrable.toL1_sub, L1.norm_of_fun_eq_integral_norm]; rfl
  have b : (∫ z, (ψ ⊔ φ) z) + ∫ z, (ψ ⊓ φ) z = (∫ z, ψ z) + ∫ z, φ z := by rw [← integral_add (p.sup q).2 (p.inf q).2, ← integral_add p.2 q.2]; simp
  have := integral_mono p.2 (p.sup q).2 le_sup_left
  have := integral_mono q.2 (p.sup q).2 le_sup_right
  rw [a, Z.dist₁_eq p.2 q.2, dist_eq_two_mul_excess, excess_eq_rank_sub_rank_inf₂, ← K.sup k p q, r p, r q, r (p.sup q)]; grind

structure HasKernels (t : Chart L (ι.obj B)) (A : Z → Subobject (ι.obj W)) : Prop where
  keeps : Keeps t
  near {ψ : Z → ℝ} (k : ℕ) (w : ℝ) : IsProfile ψ → K.K k ψ ⊓ σ.T k w ∈ closure (.range (t ·))
  bdl {ψ : Z → ℝ} (k : ℕ) (w : ℝ) : IsProfile ψ → Bdl (K.K k ψ ⊓ σ.T k w) → ∃ X, t X = K.K k ψ ⊓ σ.T k w
  algebraic {ψ : Z → ℝ} (k : ℕ) : IsProfile ψ → ∀ ε > 0, ∃ (V : S) (p : Pad ι B V) (d : Chart L (ι.obj V)) (X : _), p.chart d = t ∧ IsExpr A X ∧
    ∀ u, dist (d (X u)) (K.K k fun z => ψ (z * u⁻¹)) < ε

variable {K} {A : Z → Subobject (ι.obj W)} (H : HasKernels K t A)
include H

theorem HasKernels.exists_tendsto : ∃ κ : Kernels ι A τ.T, ∀ {ψ w} {k : ℕ}, IsProfile ψ → w ≤ (k : ℝ≥0) →
    Tendsto (fun n => τ.emb k (κ.K ψ w n)) atTop (𝓝 (K.K k ψ ⊓ σ.T k w)) := by
  have key ψ (w : ℝ≥0) (p : IsProfile ψ) : ∃ X : ℕ → _, ∀ {k : ℕ}, w ≤ k → Tendsto (fun n => τ.emb (w := w) k (X n)) atTop (𝓝 (K.K k ψ ⊓ σ.T k w)) := by
    obtain ⟨_, m, h⟩ := mem_closure_iff_seq_limit.1 (H.near ⌈w⌉₊ w p)
    choose X e using m
    refine ⟨fun n => back (fun i : Fin _ => ι.map (τ.m w i)) (X n), fun l => ?_⟩
    have l := Nat.ceil_le.2 l
    simp only [τ.emb_widen (Nat.le_ceil w) _ l, τ.emb_back (Nat.le_ceil w), e]
    convert ((Lin.Sub.continuous_map (.widen l)).tendsto _).comp (h.inf_nhds (tendsto_const_nhds (x := σ.T _ w)))
    · rfl
    rw [inf_right_idem, ← K.comap_widen l p, inf_comm _ (σ.T ⌈w⌉₊ w), Lin.Sub.map_inf_comap, σ.map_T l (w := w) (Nat.le_ceil w), inf_comm]
  choose! X h using key
  have zero {I : Type} {f : Filter I} {k} {a b : I → L.Sub (Fin k)} {x y} (s : Tendsto a f (𝓝 x)) (t : Tendsto b f (𝓝 y)) (e : x = y) :
    Tendsto (fun n => dist (a n) (b n)) f (𝓝 0) := dist_eq_zero.2 e ▸ s.dist t
  have l (w : ℝ≥0) := Nat.le_ceil w
  refine ⟨⟨X, fun w p => ?_, fun w p ε e => ?_, fun w p => ?_, fun w p q => ?_, fun {ψ w w'} i p => ?_⟩, fun p => h _ _ p⟩
  · simp only [τ.dist_emb (l w), ← prod_atTop_atTop_eq]; exact zero ((h _ w p (l w)).comp tendsto_fst) ((h _ w p (l w)).comp tendsto_snd) rfl
  · obtain ⟨V, q, d, Y, rfl, x, y⟩ := H.algebraic ⌈w⌉₊ p ε e
    refine ⟨q.P, _, q.spec.rank, x.back fun i : Fin _ => (β_ _ _).hom ≫ q.P ◁ τ.m w i ≫ q.u, fun u => ?_⟩
    have i := ev_comp_inj (ι.map (β_ _ _).hom) (inj_comp (inj_whisker (τ.inj (l w)) q.P) (ι.map q.u))
    simp only [whisker_map, ← ι.map_comp] at i
    simp only [dist_rep d i, rep_back, ← rep_top, ← tensorSubobject_top ι q.P, ← q.apply_rep, d.map_inf]
    refine (tendsto_const_nhds.dist (h _ w (p.shift u) (l w))).eventually_lt_const ((dist_inf_inf ..).trans_lt ?_)
    rw [rep_top, ← τ.chart (l w), q.chart_apply, sim, dist_self, add_zero]; exact y u
  · rw [← K.rk_eq p w.coe_nonneg (l w)]; exact ((continuous_rk.tendsto _).comp (h _ w p (l w))).congr fun _ => (t.rk_eq _).trans (rank_rep_of_injective (τ.inj (l w)) _)
  · simp only [τ.dist_emb (l w), τ.emb_inf (l w)]
    exact zero (h _ w (p.sup q) (l w)) ((h _ w p (l w)).inf_nhds (h _ w q (l w))) (by rw [K.sup _ p q, inf_inf_distrib_right])
  · have k := i.le.trans (l w')
    simp only [τ.dist_emb k, τ.emb_preimg k i (l w')]
    exact zero (h _ w p k) ((h _ w' p (l w')).inf_nhds tendsto_const_nhds) (by rw [inf_assoc, inf_eq_right.2 (σ.T_mono _ (NNReal.coe_le_coe.2 i.le))])

theorem HasKernels.exists_kernels : ∃ κ : Kernels ι A τ.T, ∀ ψ, κ.IsBump ψ ↔ IsModelBumpKernel σ K.K ψ := by
  obtain ⟨κ, h⟩ := H.exists_tendsto τ
  have key {ψ} (p : IsProfile ψ) {w : ℝ≥0} {k : ℕ} (l : w ≤ k) (a) :
      (∃ Y, IsSubbundle Y ∧ Tendsto (fun n => distance (κ.K ψ w n) Y) atTop (𝓝 0) ∧ Statement.height Y ≤ a) ↔
        Bdl (K.K k ψ ⊓ σ.T k w) ∧ ht (K.K k ψ ⊓ σ.T k w) ≤ a := by
    simp only [τ.dist_emb l, ← tendsto_iff_dist_tendsto_zero]
    refine ⟨fun ⟨Y, s, e, b⟩ => ?_, fun ⟨b, e⟩ => ?_⟩
    · rw [tendsto_nhds_unique (h p l) e, τ.ht_emb l Y H.keeps s]; exact ⟨H.keeps.bdl _, b⟩
    obtain ⟨X, x⟩ := H.bdl k w p b
    obtain ⟨Y, s, y⟩ := exists_sat_eq t X
    have s := subbundle_iff.2 (s.back fun i : Fin k => ι.map (τ.m w i))
    refine ⟨_, s, ?_⟩
    rw [← τ.ht_emb l _ H.keeps s, τ.emb_back l, y, x, inf_right_idem]; exact ⟨h p l, e⟩
  exact ⟨κ, fun ψ => ⟨fun ⟨p, a, b, c, d, e⟩ => ⟨p, a, b, c, d, fun h q u k w l => (key ((p.shift u).smul q.le) (w := ⟨w, l.1⟩) l.2 _).1 (e h q u _)⟩,
    fun ⟨p, a, b, c, d, e⟩ => ⟨p, a, b, c, d, fun h q u w => (key ((p.shift u).smul q.le) (Nat.le_ceil w) _).2 (e h q u _ w ⟨w.2, Nat.le_ceil w⟩)⟩⟩⟩

end GaussianFoundations.Cat.Frames
end
end

-- Categories/Frames/Main.lean
section
noncomputable section
namespace GaussianFoundations.Cat
open Filter Frames Bridge
variable {Z : Flow} {F : Family Z} {L : Lin} [World L] {K : Completion F.C L}

theorem Solved.exists_sums (R : Solved F K) (sat : K.Saturated) {Λ : LimitCategory (fun _ => F.C) R.ξ} {A : Z → _}
    (h : ∀ z, Λ.HasSubobjectLimit (F := F.copies.tame _) (fun n => F.A (z * Z.real (R.ξ n))) (A z)) {p : Words F.C → Prop} (e : ∀ᶠ t in long, p t) :
    ∃ (t : _) (τ : Widths R.σ (Words.chart Λ R.Λ K t)) (σ : OnSums Λ.strict (W := F.copies) A), p t ∧ σ.T = τ.T := by
  obtain ⟨s, thin⟩ := R.thin
  obtain ⟨t, ⟨e, ⟨τ⟩⟩, l⟩ := exists_long s (e.and (long_widths Λ R.σ sat))
  have thin : Thin K t R.σ := fun _ _ k _ g => (thin k g).imp fun _ => .imp_right fun h n => (h n).imp_right fun ⟨w, h, m⟩ => ⟨w, h, fun a x y => l n (m a x y)⟩
  exact ⟨t, τ, (atlas Λ thin).onSums τ (spec_strict Λ fun _ => R.spec) fun z => reg_of_to Λ thin (fun _ => R.spec) (h z).sum (R.to_A z) (by simp), e, rfl⟩

theorem solvedGivesSums : SolvedGivesSums := by
  rintro Z F L _ K R ⟨_, Λ, _, A, _, h⟩ sat rfl
  obtain ⟨-, -, σ, -⟩ := R.exists_sums sat h (eventually_true _); exact ⟨σ⟩

theorem solvedGivesKernels : SolvedGivesKernels := by
  rintro Z π F L _ K R ⟨_, Λ, _, A, _, h⟩ sat rfl κ
  have sep k := ((separable_kernels κ k).prod (TopologicalSpace.isSeparable_range (continuous_T R.σ k))).image continuous_inf
  obtain ⟨t, τ, σ, has, e⟩ := R.exists_sums sat h <|
    eventually_countable_forall.2 fun k => (long_closure Λ (Ω := R.Λ) (K := K) (sep k)).and (eventually_long_chart_surjOn Λ (Ω := R.Λ) (K := K) (sep k))
  suffices H : HasKernels κ (t.chart Λ R.Λ K) A by
    obtain ⟨κ', b⟩ := H.exists_kernels τ
    exact ⟨σ, e ▸ ⟨κ', by simpa only [b] using And.intro κ.exists_bump fun ψ => κ.weil (ψ := ψ)⟩⟩
  refine ⟨t.keeps .., fun k w p => (has k).1 ⟨(_, _), ⟨⟨_, p, rfl⟩, w, rfl⟩, rfl⟩, fun k w p => (has k).2 _ ⟨(_, _), ⟨⟨_, p, rfl⟩, w, rfl⟩, rfl⟩, fun k p ε z => ?_⟩
  choose tr const copy move using κ.translate
  obtain ⟨E, x, d⟩ := Class.closure_iff.1 (κ.algebraic k p).1 ε z
  obtain ⟨t', ⟨X, y, r⟩, l⟩ := exists_long (fun n => (t n).1) (long_expr K sat (V := F.copies) (fun _ => R.spec) (fun z => ⟨_, (h z).sum, R.to_A z⟩) tr const copy x)
  obtain ⟨q, e⟩ := (t'.converges Λ R.Λ K).exists_pad (t.converges Λ R.Λ K) (.of_forall fun n => word_le K _ _ (l n))
  exact ⟨_, q, _, X, chart_ext e, y, fun u => by rwa [r, ← move u k _ p, dist_comm, (tr u).dist_eq (κ.algebraic k p).1 (Constants.algebraic_of_expr x)]⟩

end GaussianFoundations.Cat
end
end

-- Categories/RescaledCodes/Main.lean
section
noncomputable section
namespace GaussianFoundations.Cat
open CategoryTheory Filter Statement Bridge
variable {Z : Flow} {F : Family Z}

theorem Family.le_height {L : Lin} [World L] {P} {τ : Twists F.C P} {δ} {φ : Chart L F.W} (r : Realizes τ δ φ) :
    (∃ c > 0, ∀ z X, Bdl X → dist X (φ (auxiliaryTransform (F.A z))) < c → c * Z.exp z ≤ ht X) →
      ∃ c > 0, ∀ z X, IsSubbundle X → distance X (F.A z) < c → c * Z.exp z ≤ Statement.height X :=
  .imp fun _ h => ⟨h.1, fun z X x l => by
    simpa only [r.ht_eq (subbundle_iff.1 x), size_ofSubobject] using! h.2 z _ (r.bdl (auxiliaryTransform X)) (by rwa [dist_chart_ofSubobject])⟩

theorem Family.isAnyCode {π : Primes Z} {τ : Twists F.C π.P} (h : IsCode π τ F.A) : F.IsAnyCode π.toAny τ ∧ F.Homogeneous := by
  obtain ⟨L, _, c, φ, r, e, -⟩ := exists_code h
  exact ⟨⟨h.rank_one, h.subbundle, fun z => by simpa only [e, φ.rk_eq, size_ofSubobject] using c.rk_eq z 1, h.continuous, h.height_le, h.congruent,
    F.le_height r (by simpa only [e] using c.le_ht)⟩, fun z z' u => by simpa only [e, dist_chart_ofSubobject] using c.dist_mul z z' u⟩

theorem codesAreAny : CodesAreAny := fun _ _ F _ h => ⟨_, _, (F.isAnyCode h).1⟩

theorem Family.isCode_limit (G : F.RescaledLimit) {π : Primes Z} {τ τ'} (code : IsCode π τ F.A) (t : G.Λ.TwistsTo (fun _ => τ) τ') :
    IsCode π τ' G.A ∧ (IsLipschitz π τ F.A → IsLipschitz π τ' G.A) ∧ (IsFaithful F.A → IsFaithful G.A) := by
  obtain ⟨h, same⟩ := F.isAnyCode code
  have eq z z' : G.A z = G.A z' ↔ F.A z = F.A z' := by
    rw [subbundle_eq_iff (G.subbundle z) (G.subbundle z'), subbundle_eq_iff (h.subbundle z) (h.subbundle z'), same.limit G G.to_A]
  exact ⟨⟨G.constant, (h.spectator_strict_copies G).rank, G.subbundle, h.continuous_limit G, h.height_limit G,
    fun ε e => (h.congruent ε e).imp fun _ k => ⟨k.1, k.2.mono fun _ => h.congruent_limit G t k.1⟩, by simpa only [ne_eq, eq] using code.exists_ne⟩,
    .imp fun _ l d p => (l d p).mono fun _ l z j n => h.congruent_limit G t p (l · j n) z, fun f u p e => f u p fun z => (eq ..).1 (e z)⟩

variable (hc : CompletionsExist)
include hc

theorem limitsAreLinear : LimitsAreLinear := fun Z π F τ G h => by
  choose! d con using h.congruent
  obtain ⟨_, -, _, H, k⟩ := h.exists_meshes G hc con
  exact ⟨_, _, H.K, _, _, h.linear G _ (k (0 : ℝ)).choose⟩

theorem limitsAreCodes : LimitsAreCodes := fun Z F G => by
  have any π τ (h : F.IsAnyCode π τ) : ∃ τ', G.Λ.TwistsTo (fun _ => τ) τ' ∧ G.family.IsAnyCode π τ' := by
    choose! d con using h.congruent
    obtain ⟨_, -, _, H, k⟩ := h.exists_meshes G hc con
    exact ⟨_, H.twistsTo, (h.spectator_strict_copies G).rank, G.subbundle, fun z => (h.rank_limit G (G.to_A z)).trans (h.rank_limit G (G.to_A 1)).symm,
      h.continuous_limit G, h.height_limit G, fun ε e => ⟨_, (con ε e).1, (con ε e).2.mono fun _ => h.congruent_limit G H.twistsTo (con ε e).1⟩,
      G.family.le_height (H.realizes ..) (k (0 : ℝ)).choose.le_ht⟩
  exact ⟨any, fun π τ code => (any _ _ (F.isAnyCode code).1).imp fun _ t => ⟨t.1, F.isCode_limit G code t.1⟩⟩

theorem limitsHaveTestObjects_holds : LimitsHaveTestObjects := fun Z _ π F τ G lie ind code ⟨C, lip⟩ f => by
  obtain ⟨h, same⟩ := F.isAnyCode code
  obtain ⟨a, a0, _, H, k⟩ := h.exists_meshes G hc (d := (· / max C 1)) fun ε e => ⟨by positivity, (lip (ε / max C 1) (by positivity)).mono fun p l z =>
    (pow_one (π.cls p) ▸ l z 1 le_rfl).trans (by rw [mul_div, div_le_iff₀' (by positivity)]; gcongr; simp)⟩
  let _ := H.world
  refine ⟨_, _, H.K, _, _, h.linear G _ (k (0 : ℝ)).choose, fun R => ?_⟩
  obtain ⟨code', lip', f'⟩ := F.isCode_limit G code H.twistsTo
  obtain ⟨M, depth, equal⟩ := k R.site
  exact R.kernels lie ind (H.realizes R.site R.spec) code' (lip' ⟨C, lip⟩) (f' f) (fun _ => rfl) M (equal same)
    ⟨max C 1 / a, by positivity, fun ε => by rw [depth]; field_simp⟩

end GaussianFoundations.Cat
end
end

-- Categories/Main.lean
section
namespace GaussianFoundations.Cat

theorem exists_second {Z π} {F : Family Z} {τ} (h : F.IsAnyCode π τ) (G : F.RescaledLimit) (ξ) : ∃ H : G.family.RescaledLimit, H.ξ = ξ := by
  obtain ⟨_, -, h⟩ := (limitsAreCodes completionsExist Z F G).1 π τ h
  obtain ⟨Λ⟩ := limitsExist (fun _ => G.family.C) ξ
  choose A b t using familiesHaveLimits Z G.family ξ Λ h.subbundle h.height_le
  exact ⟨⟨ξ, Λ, Λ.constant _, A, b, t⟩, rfl⟩

theorem theoremA : CodeHasRescaledLimitWithSections := fun Z π F τ h => by
  obtain ⟨G, r⟩ := rescaledLimitExists_of_limitsExist limitsExist Z π F τ h
  obtain ⟨L, _, K, s, w, l⟩ := limitsAreLinear completionsExist Z π F τ G h
  obtain ⟨R⟩ := completionsAreSolved Z _ L K s w (limitsAreSaturated Z F G L K) l (r L K s w)
  obtain ⟨H, e⟩ := exists_second h G R.ξ
  exact ⟨G, H, (solvedGivesSums Z _ L K R H (limitsAreSaturated Z F G L K) e).map (·.sections)⟩

theorem theoremB : TheoremB := fun Z _ π F τ lie ind c lip f => by
  obtain ⟨π', τ', h⟩ := codesAreAny Z π F τ c
  obtain ⟨G, r⟩ := rescaledLimitExists_of_limitsExist limitsExist Z π' F τ' h
  obtain ⟨L, _, K, s, w, l, k⟩ := limitsHaveTestObjects_holds completionsExist Z π F τ G lie ind c lip f
  obtain ⟨R⟩ := completionsAreSolved Z _ L K s w (limitsAreSaturated Z F G L K) l (r L K s w)
  obtain ⟨H, e⟩ := exists_second h G R.ξ
  obtain ⟨σ, h⟩ := solvedGivesKernels Z π _ L K R H (limitsAreSaturated Z F G L K) e (k R).some
  exact ⟨G, H, σ.sections, h⟩

end GaussianFoundations.Cat
end

-- RiemannHypothesisAndCodes.lean
section
namespace GaussianFoundations.Main

theorem riemann : RiemannHypothesis := (Join.weilBound ℚ).zeta

theorem hecke : Statement.RiemannHypothesis := WeilBound.riemannHypothesis Join.weilBound

theorem hecke_ideles : Statement.IdelicRiemannHypothesis ∧ Statement.SameCharacters := ⟨WeilBound.idelic Join.weilBound, sameCharacters⟩

theorem hecke_line (K : Type) [Field K] [NumberField K] : Statement.CriticalLine K := hecke.criticalLine

theorem primeSums : Statement.PrimeSums := WeilBound.primeSums Join.weilBound

theorem chargedBitModelWithMatricesExists_holds : Statement.BitModelWithMatricesExists := TestsBoundedBy.chargedBitModelWithMatricesExists_of_initial

theorem limits : HasLimits := inferInstance

theorem first_theorem_on_codes : Statement.RiemannRochForLimitCode := Join.theoremA

theorem second_theorem_on_codes : Statement.TheoremB := Join.theoremB

theorem limits_categories : Cat.LimitsExist ∧ Cat.LimitsAreCodes := ⟨Cat.limitsExist, Cat.limitsAreCodes Cat.completionsExist⟩

theorem theoremA_categories : Cat.CodeHasRescaledLimitWithSections := Cat.theoremA

theorem theoremB_categories : Cat.TheoremB := Cat.theoremB

theorem weil_categories : Statement.CategoriesGiveWeil := Bridge.categoriesGiveWeil

theorem enough_codes {K : Type} [Field K] [NumberField K] (χ : Ideles.Class K →ₜ* Circle) :
    ∃ (Z : Flow) (q : Ideles.Onto K Z), IsMulCommutative Z ∧ Z.Lie ∧ Statement.HasCode (Theta.primes q (.refl _)) ∧
      (Theta.primes q (.refl _)).Independent ∧ ∃ ψ : Z →ₜ* Circle, ∀ u, ψ (q.map u) = χ u := Bridge.enough_codes χ

theorem same_codes {Z : Flow} (π : Primes Z) :
    Statement.HasCode π ↔ ∃ (L : Lin) (_ : World L) (c : Code L π), c.Lipschitz ∧ c.Faithful := Bridge.hasCode_iff

end GaussianFoundations.Main
end

-- Motives/ClassicalTheorems/Main.lean
section
namespace GaussianFoundations.Motives
open Filter Integers

instance primeWeights : PrimeWeights := Classic.primeWeights (Main.hecke ℚ 1)

instance angleFacts : AngleFacts where
  three_primes _ _ _ inj good := Classic.three_primes inj (fun a => (good a).prime) (fun a _ => (good a).norm_angle) fun a _ => (good a).isAlgebraic_angle
  dirichlet S := by simpa only [Subtype.forall] using Classic.exists_seq (fun p : {p // S.Good p} => p.2.prime.log_pos) fun p _ => p.2.norm_angle
  carries {L _ _ _ D Z _ _ r _ _} S π meas pos near := by
    have large : Tendsto (fun p : Nat.Primes => p.1) cofinite atTop := Nat.cofinite_eq_atTop ▸ Nat.Primes.coe_nat_injective.tendsto_cofinite
    have good : ∀ᶠ p : Nat.Primes in cofinite, S.Good p := (large.eventually S.pure).mono fun p h => h p.2
    have same := Classic.most_eq meas π (B := fun p => {z | z ∈ S.angles p}) (r := r) (good.mono fun p h =>
      ⟨fun z m => by simpa using h.norm_angle m, (Classic.encard_multiset _).trans (by rw [h.card_angles])⟩) near
    refine ⟨Classic.range_eq π (Set.infinite_of_forall_exists_gt fun a => ?_), same⟩
    have := PrimeWeights.neBot_most D
    obtain ⟨x, e, h, l⟩ := ((most_iff.1 same).and (most_le_likely (likely_of_ae (Q := fun x => S.Good x.1 ∧ a < x.1.1)
      ((good.and (large.eventually_gt_atTop a)).mono fun _ h => .of_forall fun _ => h)))).exists
    exact ⟨x.1, ⟨x.1.2, _, pos x, fun z m => h.isAlgebraic_angle (e.le m)⟩, l⟩

end GaussianFoundations.Motives
end

-- SlidingFunctions/Purity/Mean.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions
open Filter Topology Real
open Integers (primesIn mem_primesIn eventually_primesIn weight_pos)
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

def PrimeMean (a : Nat.Primes → E) (m : E) : Prop :=
  ∀ len ≥ (0 : ℝ), Tendsto (fun P => ∑ p ∈ primesIn len P, (log p / p) • a p) atTop (𝓝 (len • m))

namespace PrimeMean
variable {a b : Nat.Primes → E} {m n : E}

theorem const (m : E) : PrimeMean (fun _ => m) m := fun _ l => by
  simpa only [Finset.sum_smul] using (Motives.PrimeWeights.tendsto_sum l).smul_const m

theorem add (h : PrimeMean a m) (k : PrimeMean b n) : PrimeMean (fun p => a p + b p) (m + n) := fun len l => by
  simpa only [smul_add, Finset.sum_add_distrib] using (h len l).add (k len l)

theorem map (h : PrimeMean a m) (f : E →L[ℝ] F) : PrimeMean (fun p => f (a p)) (f m) := fun len l => by
  simpa only [Function.comp_def, map_sum, map_smul] using (f.continuous.tendsto _).comp (h len l)

theorem const_mul {K : Type*} [RCLike K] {a : Nat.Primes → K} {m} (h : PrimeMean a m) (c : K) : PrimeMean (fun p => c * a p) (c * m) :=
  h.map (.mul ℝ K c)

theorem congr (h : PrimeMean a m) (e : ∀ᶠ p in cofinite, a p = b p) : PrimeMean b m := fun len l =>
  (h len l).congr' ((eventually_primesIn e len).mono fun _ k => Finset.sum_congr rfl fun p i => by rw [k p i])

theorem sum {I : Type*} (s : Finset I) {a : I → Nat.Primes → E} {m : I → E} (h : ∀ i ∈ s, PrimeMean (a i) (m i)) :
    PrimeMean (fun p => ∑ i ∈ s, a i p) (∑ i ∈ s, m i) := fun len l => by
  simpa only [Finset.smul_sum, Finset.sum_comm (t := s)] using tendsto_finsetSum s fun i k => h i k len l

theorem unique (h : PrimeMean a m) (k : PrimeMean a n) : m = n := by
  simpa using tendsto_nhds_unique (h 1 zero_le_one) (k 1 zero_le_one)

theorem mono {a b : Nat.Primes → ℝ} {m n} (h : PrimeMean a m) (k : PrimeMean b n) (l : ∀ᶠ p in cofinite, a p ≤ b p) : m ≤ n := by
  simpa using le_of_tendsto_of_tendsto (h 1 zero_le_one) (k 1 zero_le_one) ((eventually_primesIn l 1).mono fun _ k =>
    Finset.sum_le_sum fun p i => mul_le_mul_of_nonneg_left (k p i) (weight_pos p).le)

open Classical in
theorem share {a : Nat.Primes → ℝ} {m B t : ℝ} (h : PrimeMean a m) (le : ∀ᶠ p in cofinite, a p ≤ B) (lt : t < m) {len : ℝ} (l : 0 < len) :
    ∃ c > 0, ∀ᶠ P in atTop, c ≤ ∑ p ∈ primesIn len P with t < a p, log p / p := by
  have b : 0 < B - t := by linarith [h.mono (const B) le]
  have d : 0 < len * (m + -t) := mul_pos l (by linarith)
  refine ⟨len * (m + -t) / 2 / (B - t), by positivity, ?_⟩
  filter_upwards [(h.add (const (-t)) len l.le).eventually_const_le (half_lt_self d), eventually_primesIn le len] with P k le
  rw [div_le_iff₀ b, Finset.sum_filter, Finset.sum_mul]
  refine k.trans (Finset.sum_le_sum fun p i => ?_)
  rw [smul_eq_mul]
  split_ifs <;> nlinarith [le p i, weight_pos p]

end GaussianFoundations.SlidingFunctions.PrimeMean
end
end

-- SlidingFunctions/Purity/Rankin.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Rankin
open Filter Topology Real
open Integers (primesIn mem_primesIn eventually_primesIn weight_pos tendsto_log_prime)
variable {a b : Nat.Primes → ℝ} {β γ : ℝ}

def Cancels (a : Nat.Primes → ℝ) : Prop := ∀ ξ c : ℕ → ℝ, Tendsto ξ atTop atTop →
  (∀ B, ∃ C, ∀ i, ∀ p : Nat.Primes, |log p - ξ i| ≤ B → |c i * a p| ≤ C) → ∀ (len) (g : ℝ → ℝ), Continuous g →
    Tendsto (fun i => ∑ p ∈ primesIn len (ξ i), log p / p * (c i * a p * g (log p - ξ i))) atTop (𝓝 0)

def Grows (a : Nat.Primes → ℝ) (β : ℝ) : Prop := ∃ C ≥ 0, ∀ p, |a p| ≤ C * exp (β * log p)

theorem grows_of_eventually {C : ℝ} (h : ∀ᶠ p in cofinite, |a p| ≤ C * exp (β * log p)) : Grows a β := by
  obtain ⟨B, k⟩ := (isBoundedUnder_of_eventually_le (h.mono fun p k => (div_le_iff₀ (exp_pos _)).2 k)).bddAbove_range_of_cofinite
  exact ⟨|B|, abs_nonneg _, fun p => (div_le_iff₀ (exp_pos _)).1 ((k ⟨p, rfl⟩).trans (le_abs_self _))⟩

theorem Grows.window (h : Grows a β) (B) : ∃ C, ∀ ξ, ∀ p : Nat.Primes, |log p - ξ| ≤ B → |exp (-β * ξ) * a p| ≤ C := by
  obtain ⟨C, pos, h⟩ := h
  refine ⟨C * exp (|β| * B), fun ξ p l => ?_⟩
  grw [abs_mul, abs_exp, h p, mul_left_comm, ← exp_add, ← l, ← abs_mul, ← le_abs_self]
  exact le_of_eq (by ring_nf)

theorem Cancels.mean (h : Cancels a) (g : Grows a β) : PrimeMean (fun p => a p * exp (-β * log p)) 0 := fun len _ => by
  rw [smul_zero]
  refine tendsto_of_seq_tendsto fun ξ l => (h ξ (fun i => exp (-β * ξ i)) l (fun B => (g.window B).imp fun _ k _ => k _) len
    (fun t => exp (-β * t)) (by fun_prop)).congr fun i => Finset.sum_congr rfl fun p _ => ?_
  rw [mul_right_comm, ← exp_add, smul_eq_mul]
  ring_nf

theorem exists_record (g : Grows b β) {x} (pos : 0 < b x) : ∃ p, b x ≤ b p ∧ ∀ q, b q ≤ b p * exp ((|β| + 1) * |log q - log p|) := by
  obtain ⟨C, _, g⟩ := g
  let f (q : Nat.Primes) := b q * exp (-((|β| + 1) * |log q - log x|))
  have fx : f x = b x := by simp [f]
  have l : Tendsto (fun q : Nat.Primes => C * exp ((|β| + 1) * log x + -log q)) cofinite (𝓝 0) := by
    simpa using (tendsto_exp_atBot.comp (tendsto_atBot_add_const_left _ _ (tendsto_neg_atTop_atBot.comp tendsto_log_prime))).const_mul C
  have fin : {q | ¬f q < f x}.Finite := (l.eventually_lt_const pos).mono fun q k => by
    refine lt_of_le_of_lt ?_ (fx ▸ k)
    change f q ≤ _
    unfold f
    grw [(le_abs_self _).trans (g q), mul_assoc, ← exp_add]
    gcongr _ * exp ?_
    nlinarith [le_abs_self β, abs_nonneg β, le_abs_self (log q - log x), Integers.log_prime_pos q]
  obtain ⟨p, m, k⟩ := Set.exists_max_image _ f fin ⟨x, lt_irrefl _⟩
  replace m : f x ≤ f p := not_lt.1 m
  have bp : 0 < b p := pos_of_mul_pos_left ((fx ▸ pos).trans_le m) (exp_nonneg _)
  refine ⟨p, fx ▸ m.trans (mul_le_of_le_one_right bp.le (exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))), fun q => ?_⟩
  have : f q ≤ f p := if h : f q < f x then h.le.trans m else k q h
  refine ((le_div_iff₀ (exp_pos _)).2 this).trans ?_
  unfold f
  rw [mul_div_assoc, ← exp_sub]
  gcongr _ * exp ?_
  nlinarith [abs_sub_le (log q) (log p) (log x), abs_nonneg β]

open Classical in
def Flat (a : Nat.Primes → ℝ) : Prop :=
  ∃ δ > (0 : ℝ), ∀ᶠ p : Nat.Primes in cofinite, δ ≤ ∑ q ∈ primesIn 1 (log p - 1) with δ * |a p| ≤ |a q|, log q / q

theorem rankin (g : Grows a β) (flat : Flat a) (h : Cancels b) (rest : Grows (fun p => a p ^ 2 - b p) (2 * γ)) : Grows a γ := by
  by_contra no
  let u (p) := a p ^ 2 * exp (-(2 * γ) * log p)
  have hu (p) : a p ^ 2 = u p * exp (2 * γ * log p) := by simp [u, mul_assoc, ← exp_add]
  have gu : Grows u (2 * β - 2 * γ) := by
    obtain ⟨C, _, g⟩ := g
    refine ⟨C ^ 2, by positivity, fun p => ?_⟩
    unfold u
    grw [abs_mul, abs_exp, abs_pow, g p, mul_pow, mul_assoc, ← exp_nat_mul, ← exp_add]
    exact le_of_eq (by ring_nf)
  have big (i : ℕ) : ∃ x, i + 1 ≤ u x := by
    contrapose! no
    refine ⟨i + 1, by positivity, fun p => abs_le_of_sq_le_sq ?_ (by positivity)⟩
    grw [hu, (no p).le, mul_pow, ← exp_nat_mul, ← le_self_pow₀ (a := (i + 1 : ℝ)) (n := 2) (by simp) two_ne_zero]
    exact le_of_eq (by ring_nf)
  choose x big using big
  choose p le top using fun i => exists_record gu ((Nat.cast_add_one_pos i).trans_le (big i))
  replace le (i) := (big i).trans (le i)
  have one (i) : 1 ≤ u (p i) := le_trans (by simp) (le i)
  have lu : Tendsto (fun i => u (p i)) atTop atTop := tendsto_atTop_mono (fun i => by linarith [le i]) tendsto_natCast_atTop_atTop
  have lp : Tendsto p atTop cofinite := le_cofinite_iff_eventually_ne.2 fun q => (lu.eventually_ne_atTop (u q)).mono fun _ => mt (congrArg u)
  let c (i) := (u (p i))⁻¹ * exp (-(2 * γ) * log (p i))
  have cpos (i) : 0 < c i := by have := one i; positivity
  have small (B) : ∃ C, ∀ i, ∀ q : Nat.Primes, |log q - log (p i)| ≤ B → |c i * (a q ^ 2 - b q)| ≤ (u (p i))⁻¹ * |C| :=
    (rest.window B).imp fun C k i q l => by
      have := one i
      unfold c
      grw [mul_assoc, abs_mul, k _ q l, abs_of_pos (by positivity), ← le_abs_self C]
  have lim := h (fun i => log (p i) - 1) c (tendsto_atTop_add_const_right _ _ (tendsto_log_prime.comp lp)) (fun B => by
    obtain ⟨C, k⟩ := small (B + 1)
    refine ⟨exp ((|2 * β - 2 * γ| + 1) * (B + 1) + |2 * γ| * (B + 1)) + |C|, fun i q l => ?_⟩
    replace l : |log q - log (p i)| ≤ B + 1 := by grind
    have := one i
    rw [show c i * b q = c i * a q ^ 2 - c i * (a q ^ 2 - b q) by ring]
    refine (abs_sub _ _).trans (add_le_add ?_ ((k i q l).trans (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ this))))
    have := (cpos i).le
    grw [abs_of_nonneg (by positivity), hu, top i q, ← l, ← abs_mul, ← le_abs_self (2 * γ * _)]
    refine le_of_eq ?_
    simp only [c, mul_sub, exp_add, exp_sub, neg_mul, exp_neg]
    field_simp) 1 1 continuous_const
  obtain ⟨C, small⟩ := small 1
  obtain ⟨δ, pos, flat⟩ := flat
  have lim := lim.add ((lu.inv_tendsto_atTop.mul_const |C|).const_mul (log 4 * exp 1))
  refine (show 0 < δ * δ ^ 2 by positivity).not_ge (ge_of_tendsto (by simpa only [zero_mul, mul_zero, add_zero] using lim) ?_)
  filter_upwards [lp.eventually flat] with i k
  have := one i
  refine (mul_le_mul_of_nonneg_right k (sq_nonneg δ)).trans ?_
  simp only [Pi.inv_apply, Pi.one_apply]
  grw [← Integers.sum_primesIn_le 1 (log (p i) - 1), Finset.sum_filter, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun q m => ?_
  have s := (le_abs_self _).trans (small i q (by have := mem_primesIn.1 m; grind))
  have w := (weight_pos q).le
  rw [← mul_add]
  split_ifs with l
  · have e : c i * a (p i) ^ 2 = 1 := by rw [hu]; simp only [c, neg_mul, exp_neg]; field_simp
    have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) l 2) (cpos i).le
    rw [mul_pow, sq_abs, sq_abs, mul_left_comm, e] at this
    gcongr; linarith
  · rw [zero_mul]; exact mul_nonneg w (by nlinarith [mul_nonneg (cpos i).le (sq_nonneg (a q))])

end GaussianFoundations.SlidingFunctions.Rankin
end
end

-- SlidingFunctions/Purity/Defs.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions
open GaussianFoundations.Motives Systems Filter Topology MeasureTheory Polynomial
open scoped Classical ComplexConjugate

def frobOf (p : ℕ) : GalQ := Classical.epsilon (IsFrobenius p)

theorem isFrobenius_frobOf {p : ℕ} (h : p.Prime) : IsFrobenius p (frobOf p) := Classical.epsilon_spec (exists_isFrobenius h)

def radius (p : ℕ) (w : ℤ) : ℝ := (p : ℝ) ^ ((w : ℝ) / 2)

def OfWeight (f : GalQ → ℂ) (w : ℤ) : Prop :=
  ∃ C : ℝ, ∀ᶠ p : Nat.Primes in cofinite, ∀ σ, IsFrobMod p σ → ∀ j : ℤ, ‖f (σ ^ j)‖ ≤ C * radius p w ^ j

def weightPart (H : Subgroup GalQ) (f : GalQ → ℂ) (w : ℤ) : GalQ → ℂ := ((pieces H f).filter (OfWeight · w)).sum

variable {k : IntermediateField ℚ Qbar} [NumberField k] {ℓ : ℕ} [Fact ℓ.Prime] (S : GaloisData k ℓ) (ι : ℚ_[ℓ] →+* ℂ)

def Twists (u u' : GalQ → ℂ) : Prop := ∃ j : ℤ, u' = u * cyclo ι ^ j

class PureMotives : Prop where
  exists_weight {H u} : IsMotive ι H u → ∃ w ≥ 0, OfWeight u w
  isSystem_part {H f} : IsSystem ι H f → ∀ w, IsSystem ι H (weightPart H f w)
  mult_dual {H f u w} : IsSystem ι H f → u ∈ pieces H f → OfWeight u w → mult H f (dual u * cyclo ι ^ w) = mult H f u
  mean {H u w} : IsMotive ι H u → OfWeight u w →
    PrimeMean (fun p => induce H ⊤ u (frobOf p) / radius p w) (if Twists ι (unit H) u then 1 else 0)
  mean_mul {H u u' w w'} : IsMotive ι H u → IsMotive ι H u' → OfWeight u w → OfWeight u' w' →
    PrimeMean (fun p => induce H ⊤ (u * conj u') (frobOf p) / radius p (w + w')) (if Twists ι u u' then 1 else 0)
  mean_places {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (T : Tower D Z) {H u u' w w'} {len : ℝ} :
    IsMotive ι H u → IsMotive ι H u' → OfWeight u w → OfWeight u' w' → 0 ≤ len →
      Tendsto (fun P => ∫ ω, u (T.galois (T.θ ω)) / radius ω.1 w * conj (u' (T.galois (T.θ ω)) / radius ω.1 w') ∂Integers.window D len P) atTop
        (𝓝 (if Twists ι u u' then len / H.index else 0))

class PureSystem : Prop where
  norm_eigen {u w p σ} {j : ℕ} : u ∈ pieces k.fixingSubgroup (S.char ι) → OfWeight u w → S.Good p → IsFrobMod p σ →
    σ ^ j ∈ k.fixingSubgroup → ∀ z ∈ eigen u (σ ^ j), ‖z‖ = radius p w ^ j
  hasWeight_iff {U : Motive S ι} {w} : U.HasWeight w ↔ OfWeight U.char w
  conj_eq {u w σ} : u ∈ pieces k.fixingSubgroup (S.char ι) → OfWeight u w → S.FrobPow σ → conj (u σ) = (dual u * cyclo ι ^ w) σ
  conjugates {τ u u'} : u ∈ pieces k.fixingSubgroup (S.char ι) → S.Conjugates ι τ u u' →
    mult k.fixingSubgroup (S.char ι) u = mult k.fixingSubgroup (S.char ι) u' ∧ ∀ w, OfWeight u w ↔ OfWeight u' w
  pure {M : Coefs ℓ} {w} : M.IsModuleOfSystem S → OfWeight (S.char ι) w → ∃ Q, M.Pure (k.fixingSubgroup.index * S.r) (w / 2) Q
  recurs {w} : 0 < S.r → OfWeight (S.char ι) w → ∃ (S' : GaloisData ⊥ ℓ) (M : Coefs ℓ) (Q : ℕ → ℤ[X]),
    S'.char ι = induce k.fixingSubgroup ⊤ (S.char ι) ∧ M.IsModuleOfSystem S' ∧ M.t = 0 ∧ M.RecurrenceHypothesis (k.fixingSubgroup.index * S.r) (w / 2) Q ∧
      ∀ p σ, S.Good p → IsFrobMod p σ → M.Good p ∧ M.int M.f 0 σ = induce k.fixingSubgroup ⊤ (S.char ι) σ

class Weights : Prop where
  [motives {ℓ : ℕ} [Fact ℓ.Prime] (ι : ℚ_[ℓ] →+* ℂ) : PureMotives ι]
  [system {k : IntermediateField ℚ Qbar} [NumberField k] {ℓ : ℕ} [Fact ℓ.Prime] (S : GaloisData k ℓ) (ι) : PureSystem S ι]
  purity : Purity
  traceFields : TraceFields

instance fgx782_1 : FoundationFieldType (@Weights.motives) := @Weights.motives
instance fgx782_2 : FoundationFieldType (@Weights.system) := @Weights.system

end GaussianFoundations.SlidingFunctions
end
end

-- SlidingFunctions/SatoTate/Means.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.SatoTate
open Finset Module Filter Topology NumberField IsDedekindDomain Systems Systems.Calculus Real
open Integers (primesIn mem_primesIn)
open Motives.Classic (below mem_below)

theorem card_below (P : ℝ) : #(below P) ≤ exp P := by
  refine (Nat.le_floor_iff (exp_nonneg P)).1 ((card_le_card_of_injOn (t := Ioc 0 ⌊exp P⌋₊) (fun p : Nat.Primes => p.1) (fun p m => ?_)
    Subtype.val_injective.injOn).trans (by simp))
  exact mem_Ioc.2 ⟨p.2.pos, Nat.le_floor (le_exp_of_log_le (mem_below.1 m).le)⟩

theorem sum_below {a : Nat.Primes → ℝ} {m B : ℝ} (h : PrimeMean a m) (neg : m < 0) (pos : 0 ≤ B) (le : ∀ p, a p ≤ B) :
    ∀ᶠ P in atTop, ∑ p ∈ below P, a p + exp (P / 2) * B ≤ 0 := by
  obtain ⟨ε, e, l⟩ : ∃ ε > 0, m + (exp ε - 1) * B < 0 :=
    (ContinuousAt.eventually_lt (f := fun ε => m + (exp ε - 1) * B) (by fun_prop) continuousAt_const (by simpa)).exists_gt
  obtain ⟨c, l, n⟩ := exists_between (mul_neg_of_pos_of_neg e l)
  have step : ∀ᶠ P in atTop, ∑ p ∈ below (P + ε), a p ≤ ∑ p ∈ below P, a p + c * (exp P / P) ∧ 0 < P := by
    filter_upwards [(h.add (.const ((exp ε - 1) * B)) ε e.le).eventually_le_const l, eventually_ge_atTop 1] with P k one
    have : primesIn ε P = below (P + ε) \ below P := by ext; simp [mem_primesIn, and_comm]
    refine ⟨?_, by linarith⟩
    rw [← sub_le_iff_le_add', ← sum_sdiff_eq_sub fun p m => mem_below.2 (by linarith [mem_below.1 m]), ← this, ← inv_div, le_mul_inv_iff₀ (by positivity), sum_mul]
    refine (sum_le_sum fun p m => ?_).trans k
    obtain ⟨u, v⟩ := mem_primesIn.1 m
    have p0 : (0 : ℝ) < p := mod_cast p.2.pos
    have x : log p / p ≤ P / exp P := by
      simpa using log_div_self_antitoneOn (exp_le_exp.2 one) ((le_log_iff_exp_le p0).1 (one.trans u)) ((le_log_iff_exp_le p0).1 u)
    have y : P / exp P ≤ log p / p * exp ε := calc
      _ = P / exp (P + ε) * exp ε := by rw [exp_add]; field_simp
      _ ≤ _ := by gcongr; exact le_exp_of_log_le v.le
    rw [smul_eq_mul]; nlinarith [le p]
  obtain ⟨P₀, s⟩ := eventually_atTop.1 step
  have bound (j : ℕ) : ∀ P ≤ P₀ + ε + j * ε, ∑ p ∈ below P, a p ≤ exp (P₀ + ε) * B := by
    have base (P) (l : P ≤ P₀ + ε) : ∑ p ∈ below P, a p ≤ exp (P₀ + ε) * B := by
      grw [sum_le_card_nsmul _ _ _ fun p _ => le p, nsmul_eq_mul, card_below, l]
    induction j with
    | zero => simpa using base
    | succ j i =>
      refine fun P l => (le_total P (P₀ + ε)).elim (base P) fun g => ?_
      obtain ⟨s, p⟩ := s (P - ε) (by linarith)
      rw [sub_add_cancel] at s; push_cast at l
      nlinarith [i (P - ε) (by linarith), div_pos (exp_pos (P - ε)) p]
  have t := ((tendsto_exp_mul_div_rpow_atTop 1 (1 / 2) one_half_pos).const_mul_atTop_of_neg n).atBot_add (tendsto_const_nhds (x := exp (ε / 2) * B))
  rw [← map_add_atTop_eq ε, eventually_map]
  filter_upwards [step, ((tendsto_exp_atTop.comp (tendsto_id.atTop_div_const two_pos)).atTop_mul_atBot₀ t).eventually_le_atBot (-(exp (P₀ + ε) * B))] with P s t
  obtain ⟨j, l⟩ := Archimedean.arch (P - P₀ - ε) e
  have : exp (P / 2) * (c * (exp (1 / 2 * P) / P ^ (1 : ℝ)) + exp (ε / 2) * B) = c * (exp P / P) + exp ((P + ε) / 2) * B := by
    rw [add_div, exp_add, show exp P = exp (P / 2) * exp (1 / 2 * P) by rw [← exp_add]; ring_nf, rpow_one]; ring
  rw [nsmul_eq_mul] at l
  linarith [bound j P (by linarith), s.1, this.symm.trans_le t]

variable [Calculus] {k : IntermediateField ℚ Qbar} [NumberField k] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable (k) in
abbrev PrimeIndex := HeightOneSpectrum (𝓞 k)

variable (k) in
def ofNorm (p : Nat.Primes) : Finset (PrimeIndex k) := {𝔭 ∈ idealsOver k p | degOf 𝔭 = 1}

@[simp] theorem mem_ofNorm {p 𝔭} : 𝔭 ∈ ofNorm k p ↔ normOf 𝔭 = p := by simp [ofNorm, (ideals k).mem_idealsOver, (ideals k).normOf_eq, p.2.pow_eq_iff]

def under (𝔭 : PrimeIndex k) : Nat.Primes := ⟨_, (ideals k).prime_primeOf 𝔭⟩

theorem under_eq {𝔭 : PrimeIndex k} {p} : under 𝔭 = p ↔ 𝔭 ∈ idealsOver k p := Subtype.ext_iff.trans (ideals k).mem_idealsOver.symm

theorem under_of_norm {𝔭 : PrimeIndex k} {p : Nat.Primes} (e : normOf 𝔭 = p) : under 𝔭 = p := under_eq.2 (mem_filter.1 (mem_ofNorm.2 e)).1

theorem tendsto_under : Tendsto (under (k := k)) cofinite cofinite :=
  .cofinite_of_finite_preimage_singleton fun p => (idealsOver k p).finite_toSet.subset fun _ => under_eq.1

theorem eventually_ofNorm {Q : PrimeIndex k → Prop} (h : ∀ᶠ 𝔭 in cofinite, Q 𝔭) : ∀ᶠ p in cofinite, ∀ 𝔭 ∈ ofNorm k p, Q 𝔭 :=
  ((eventually_cofinite.1 h).image under).eventually_cofinite_notMem.mono fun _ n 𝔭 m => by_contra fun q => n ⟨𝔭, q, under_of_norm (mem_ofNorm.1 m)⟩

def IdealMean (f : PrimeIndex k → E) (m : E) : Prop := PrimeMean (fun p => ∑ 𝔭 ∈ ofNorm k p, f 𝔭) m

variable (k) in
class Counts : Prop where
  out : IdealMean (fun _ : PrimeIndex k => (1 : ℝ)) 1

theorem finite_window (L P) : (window k L P).Finite := ((primesIn L P).finite_toSet.biUnion fun p _ => (ofNorm k p).finite_toSet).subset
  fun _ m => Set.mem_biUnion (x := ⟨_, m.1⟩) (mem_primesIn.2 m.2) (mem_ofNorm.2 rfl)

theorem sum_window (f : PrimeIndex k → E) (L P) :
    ∑ᶠ 𝔭 ∈ window k L P, weight 𝔭 • f 𝔭 = (finrank ℚ k : ℝ)⁻¹ • ∑ p ∈ primesIn L P, (log p / p) • ∑ 𝔭 ∈ ofNorm k p, f 𝔭 := by
  simp only [finsum_mem_eq_finite_toFinset_sum _ (finite_window L P), smul_sum, sum_sigma']
  refine sum_bij' (fun 𝔭 m => ⟨⟨_, ((finite_window L P).mem_toFinset.1 m).1⟩, 𝔭⟩) (fun x _ => x.2)
    (fun 𝔭 m => mem_sigma.2 ⟨mem_primesIn.2 ((finite_window L P).mem_toFinset.1 m).2, mem_ofNorm.2 rfl⟩) (fun x m => ?_) (fun _ _ => rfl)
    (fun x m => Sigma.ext (Subtype.ext (mem_ofNorm.1 (mem_sigma.1 m).2)) .rfl) fun _ _ => by rw [smul_smul, inv_mul_eq_div]; rfl
  rw [Set.Finite.mem_toFinset, SatoTate.window, Set.mem_ofPred_eq, mem_ofNorm.1 (mem_sigma.1 m).2]
  exact ⟨x.1.2, mem_primesIn.1 (mem_sigma.1 m).1⟩

theorem finite_le (x : ℕ) : {𝔭 : PrimeIndex k | normOf 𝔭 ≤ x}.Finite :=
  (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 k) x).preimage HeightOneSpectrum.asIdeal_injective.injOn

namespace IdealMean
variable {f g : PrimeIndex k → E} {m n : E}

omit [Calculus] in
theorem add (a : IdealMean f m) (b : IdealMean g n) : IdealMean (fun 𝔭 => f 𝔭 + g 𝔭) (m + n) := by
  simpa only [IdealMean, sum_add_distrib] using PrimeMean.add a b

omit [Calculus] in
theorem map {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (a : IdealMean f m) (L : E →L[ℝ] F) : IdealMean (fun 𝔭 => L (f 𝔭)) (L m) := by
  simpa only [IdealMean, map_sum] using PrimeMean.map a L

theorem congr (a : IdealMean f m) (e : ∀ᶠ 𝔭 in cofinite, f 𝔭 = g 𝔭) : IdealMean g m :=
  PrimeMean.congr a ((eventually_ofNorm e).mono fun _ => sum_congr rfl)

theorem window (a : IdealMean f m) {L} (l : 0 ≤ L) :
    Tendsto (fun P => ∑ᶠ 𝔭 ∈ window k L P, weight 𝔭 • f 𝔭) atTop (𝓝 ((L / finrank ℚ k) • m)) := by
  simpa only [sum_window, smul_smul, inv_mul_eq_div] using (a L l).const_smul (finrank ℚ k : ℝ)⁻¹

theorem nonpos {f : PrimeIndex k → ℝ} {m B : ℝ} (a : IdealMean f m) (neg : m < 0) (pos : 0 ≤ B) (le : ∀ 𝔭, f 𝔭 ≤ B) :
    ∀ᶠ x in atTop, ∑ 𝔭 ∈ (finite_le x).toFinset, f 𝔭 ≤ 0 := by
  have few {s : Finset (PrimeIndex k)} {p} (h : ∀ 𝔭 ∈ s, under 𝔭 = p) : ∑ 𝔭 ∈ s, f 𝔭 ≤ finrank ℚ k * B := by
    grw [sum_le_card_nsmul _ _ _ fun p _ => le p, nsmul_eq_mul, ← (ideals k).sum_degOf_le p, card_le_card fun 𝔭 m => under_eq.1 (h 𝔭 m), card_eq_sum_ones]
    gcongr; exact (ideals k).degOf_pos _
  filter_upwards [(tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).eventually
    (sum_below a neg (by positivity) fun p => few fun _ m => under_of_norm (mem_ofNorm.1 m))] with x h
  have e {y : ℕ} (p : 0 < y) : log y < log ↑(x + 1) ↔ y ≤ x := by rw [log_lt_log_iff (by positivity) (by positivity), Nat.cast_lt, Nat.lt_succ_iff]
  have pos (𝔭 : PrimeIndex k) := ((ideals k).prime_primeOf 𝔭).pos
  classical
  rw [← sum_filter_add_sum_filter_not _ (degOf · = 1)]
  refine le_trans (add_le_add ?_ ?_) h
  · rw [← sum_fiberwise_of_maps_to (g := under) (t := below (log ↑(x + 1))) fun 𝔭 m => mem_below.2 ((e (pos 𝔭)).2 (by
      simp [(ideals k).normOf_eq] at m; simpa [m.2] using m.1))]
    refine (sum_congr rfl fun p m => sum_congr ?_ fun _ _ => rfl).le
    have := (e p.2.pos).1 (mem_below.1 m)
    ext 𝔭; simp only [ofNorm, mem_filter, under_eq, (ideals k).mem_idealsOver, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, (ideals k).normOf_eq]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => by simpa [h]⟩
  · rw [← sum_fiberwise_of_maps_to (g := under) (t := below (log ↑(x + 1) / 2)) fun 𝔭 m => mem_below.2 (by
      simp [(ideals k).normOf_eq] at m
      have := (e (pow_pos (pos 𝔭) 2)).2 ((Nat.pow_le_pow_right (pos 𝔭) (by have := (ideals k).degOf_pos 𝔭; omega)).trans m.1)
      rw [Nat.cast_pow, log_pow] at this; exact (lt_div_iff₀' two_pos).2 this)]
    grw [sum_le_card_nsmul _ _ _ fun p _ => few fun _ m => (mem_filter.1 m).2, nsmul_eq_mul, card_below]; rfl

variable [Counts k]

omit [Calculus] in
theorem const (m : E) : IdealMean (fun _ : PrimeIndex k => m) m := by simpa using (Counts.out (k := k)).map (.toSpanSingleton ℝ m)

omit [Calculus] in
theorem frequently : ∃ᶠ p in cofinite, ∃ 𝔭, 𝔭 ∈ ofNorm k p := fun h =>
  one_ne_zero (PrimeMean.unique (Counts.out (k := k)) ((PrimeMean.const 0).congr (h.mono fun _ n => by simp [not_nonempty_iff_eq_empty.1 n])))

omit [Calculus] in
theorem close (h : ∀ ε > 0, ∃ g n, IdealMean g n ∧ dist n m ≤ ε ∧ ∀ 𝔭, dist (f 𝔭) (g 𝔭) ≤ ε) : IdealMean f m := fun L l => by
  refine Metric.tendsto_nhds.2 fun δ p => ?_
  obtain ⟨ε, e, small⟩ := exists_pos_mul_lt p (2 * L + 2)
  obtain ⟨g, n, a, b, c⟩ := h ε e
  filter_upwards [Metric.tendsto_nhds.1 (a L l) ε e, (const (k := k) ε L l).eventually_le_const (lt_add_of_pos_right _ e)] with P u v
  have : dist (∑ p ∈ primesIn L P, (log p / p) • ∑ 𝔭 ∈ ofNorm k p, f 𝔭) (∑ p ∈ primesIn L P, (log p / p) • ∑ 𝔭 ∈ ofNorm k p, g 𝔭) ≤ L * ε + ε :=
    (dist_sum_sum_le_of_le _ fun p _ => by grw [dist_smul₀, dist_sum_sum_le_of_le _ fun 𝔭 _ => c 𝔭, norm_of_nonneg (by positivity)]; rfl).trans v
  grw [dist_triangle4 _ _ (L • n), this, u, dist_smul₀, b, norm_of_nonneg l]; linarith

theorem natural {f : PrimeIndex k → ℝ} {m B : ℝ} (a : IdealMean f m) (le : ∀ 𝔭, |f 𝔭| ≤ B) :
    Tendsto (fun x => (∑ 𝔭 ∈ (finite_le x).toFinset, f 𝔭) / #(finite_le (k := k) x).toFinset) atTop (𝓝 m) := by
  have key {f : PrimeIndex k → ℝ} {m b} (a : IdealMean f m) (le : ∀ 𝔭, |f 𝔭| ≤ B) (l : m < b) :
      ∀ᶠ x in atTop, (∑ 𝔭 ∈ (finite_le x).toFinset, f 𝔭) / #(finite_le (k := k) x).toFinset < b := by
    obtain ⟨c, u, v⟩ := exists_between l
    obtain ⟨-, 𝔭, -⟩ := (frequently (k := k)).exists
    filter_upwards [(a.add (const (-c))).nonpos (by linarith) (abs_nonneg (B - c)) fun 𝔭 => by linarith [le_abs_self (B - c), le_of_abs_le (le 𝔭)],
      eventually_ge_atTop (normOf 𝔭)] with x h m
    exact ((div_le_iff₀' (mod_cast card_pos.2 ⟨𝔭, by simpa⟩)).2 (by simpa [sum_add_distrib] using h)).trans_lt v
  exact tendsto_order.2 ⟨fun b l => by simpa [neg_div] using key (a.map (-.id ℝ ℝ)) (by simpa) (neg_lt_neg l), fun _ => key a le⟩

theorem hasMean {f : PrimeIndex k → ℂ} {m : ℂ} {B} (a : IdealMean f m) (le : ∀ᶠ 𝔭 in cofinite, ‖f 𝔭‖ ≤ B) : HasMean f m where
  windows L l := by
    have : ((L / finrank ℚ k : ℝ) : ℂ) ≠ 0 := by simp [l.ne', finrank_pos.ne']
    simpa only [Complex.real_smul, mul_one, mul_div_cancel_left₀ _ this, Pi.div_def] using
      (a.window l.le).div ((const (k := k) (1 : ℂ)).window l.le) (by rwa [Complex.real_smul, mul_one])
  natural := by
    obtain ⟨B, le⟩ := (isBoundedUnder_of_eventually_le le).bddAbove_range_of_cofinite
    convert ((a.map Complex.reCLM).natural fun 𝔭 => (Complex.abs_re_le_norm _).trans (le ⟨𝔭, rfl⟩)).ofReal.add
      (((a.map Complex.imCLM).natural fun 𝔭 => (Complex.abs_im_le_norm _).trans (le ⟨𝔭, rfl⟩)).ofReal.mul_const Complex.I) using 2 with x
    · rw [finsum_mem_eq_finite_toFinset_sum _ (finite_le x), Set.ncard_eq_toFinset_card _ (finite_le x)]; simp [Complex.ext_iff]
    · simp

end GaussianFoundations.SlidingFunctions.SatoTate.IdealMean
end
end

-- Motives/Ramps/Main.lean
section
noncomputable section
namespace GaussianFoundations.Motives.RampLaws
end GaussianFoundations.Motives.RampLaws
section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.Motives.RampLaws
open GaussianFoundations.Flag Sheaf MeasureTheory Set Places Filter Topology
open scoped Pointwise
variable {L : Lin} [World L] [Sheaves L] [Places L] {S : Set Site} {y y' z w w' : L.SubspaceFlag} {T : Finset ℝ} {G : Finset ℚ} {a b δ N : ℝ}
  {X : L.Sub Unit} {V : L.Div} {v : L.Place}

def GaussianFoundations.Motives.RampLaws.midSheaf (V : L.Div) (T : Finset ℝ) (G : Finset ℚ) (c : ℝ) (y y' : L.SubspaceFlag) : L.Sheaf Unit :=
  G.sup fun x => rampSheaf V T (c + x) y ⊓ rampSheaf V T (c - x) y'

structure GaussianFoundations.Motives.RampLaws.IsGrid (G : Finset ℚ) (b δ : ℝ) : Prop where
  bound : ∀ x ∈ G, (x : ℝ) ∈ Icc (-2 * b) (2 * b)
  near : ∀ r ∈ Icc (-b) b, ∃ x ∈ G, (x : ℝ) ∈ Icc (r - δ) (r + δ)

theorem GaussianFoundations.Motives.RampLaws.exists_grid (p : 0 < δ) (l : δ ≤ b) : ∃ G, IsGrid G b δ := by
  obtain ⟨G, s, f, c⟩ := (isCompact_Icc (a := -b) (b := b)).elim_finite_subcover_image (b := {x : ℚ | (x : ℝ) ∈ Icc (-2 * b) (2 * b)})
    (c := fun x => Ioo (x - δ) (x + δ)) (fun _ _ => isOpen_Ioo) fun r m => by
      obtain ⟨x, a, b⟩ := exists_rat_btwn (lt_add_of_pos_right r p)
      exact mem_biUnion (x := x) ⟨by linarith [m.1], by linarith [m.2]⟩ ⟨by linarith, by linarith⟩
  refine ⟨f.toFinset, fun x m => s (by simpa using m), fun r m => ?_⟩
  obtain ⟨x, m, a, b⟩ := mem_iUnion₂.1 (c m)
  exact ⟨x, by simpa, by linarith, by linarith⟩

section
variable (o : HasOrder v V a) (q : 0 < a) (h : Fits T b y) (h' : Fits T b y')
include o q h h'

theorem GaussianFoundations.Motives.RampLaws.imAt_midSheaf (l : 6 * b * a ≤ N) (g : ∀ x ∈ G, (x : ℝ) ∈ Icc (-2 * b) (2 * b)) {t} (e : 3 * b - N / (2 * a) = t) :
    imAt v N (midSheaf V T G (3 * b) y y') = G.sup fun x => rampFlag v N a y (x + t) ⊓ rampFlag v N a y' (-x + t) := by
  have := h.pos
  have p : 0 < N := lt_of_lt_of_le (by positivity) l
  rw [midSheaf, imAt_finsetSup]
  refine Finset.sup_congr rfl fun x m => ?_
  obtain ⟨lo, hi⟩ := g x m
  rw [(o.regular q).imAt_inf p (o.smul (by positivity)) l _ (by rw [Lin.Sub.pow_unit]; exact h'.ideal_le o.effective (by linarith)),
    h.imAt_eq o q p (by linarith), h'.imAt_eq o q p (by linarith), ← e]; ring_nf

def GaussianFoundations.Motives.RampLaws.shortfall (v : L.Place) (N a c : ℝ) (y y' : L.SubspaceFlag) (F : L.Sheaf Unit) (X : L.Sub Unit) : ℝ :=
  (N - a * c) * rk X + a * midRampPairing v a y y' (ind X) - lenTo (sheaf X ⊓ F) v N

omit o in
theorem GaussianFoundations.Motives.RampLaws.rk_mid_inf {t} (l : |t| ≤ N / (2 * a) - 3 * b) (X) :
    N * rk (mid (rampFlag v N a y) (rampFlag v N a y') t ⊓ redAt v N X) = (N / 2 - a * t) * rk X + a * midRampPairing v a y y' (ind X) := by
  rw [midRampPairing_ind_eq v q h.pos le_rfl h.bounded h'.bounded]; exact (isLattice_mid v q h.pos le_rfl h.bounded h'.bounded).rk_inf l X

theorem GaussianFoundations.Motives.RampLaws.shortfall_mem (l : 6 * b * a ≤ N) (g : ∀ x ∈ G, (x : ℝ) ∈ Icc (-2 * b) (2 * b)) {F} (i : ideal ((6 * b) • V) ≤ F)
    (j : F ≤ midSheaf V T G (3 * b) y y') (x : Bdl X) : shortfall v N a (3 * b) y y' F X ∈ Icc 0 (shortfall v N a (3 * b) y y' F ⊤) := by
  have := h.pos
  have p : 0 ≤ N := le_trans (by positivity) l
  have k : imAt v N F ≤ mid (rampFlag v N a y) (rampFlag v N a y') (3 * b - N / (2 * a)) := ((imAt v N).mono j).trans <| by
    rw [imAt_midSheaf o q h h' l g rfl, mid_apply]; exact Finset.sup_le fun x _ => inf_le_add _ _ (by linarith)
  have e {X} (x : Bdl X) : shortfall v N a (3 * b) y y' F X =
      N * (rk (mid (rampFlag v N a y) (rampFlag v N a y') (3 * b - N / (2 * a)) ⊓ redAt v N X) - rk (imAt v N F ⊓ redAt v N X)) := by
    rw [mul_sub, rk_mid_inf q h h' (by rw [abs_sub_comm, abs_of_nonneg]; field_simp; linarith), shortfall,
      lenTo_deep (o.smul (by positivity)) (by positivity) i x l]; field_simp; ring
  rw [e x, e Bdl.top]
  exact ⟨mul_nonneg p (sub_nonneg.2 (rk_mono (inf_le_inf k le_rfl))), mul_le_mul_of_nonneg_left (rectangle k (by simp)) p⟩

theorem GaussianFoundations.Motives.RampLaws.shortfall_le (g : IsGrid G b δ) (d : δ ∈ Ioc 0 b) : shortfall v (12 * b * a) a (3 * b) y y' (midSheaf V T G (3 * b) y y') ⊤ ≤ a * δ := by
  have := h.pos
  have p : 0 < 12 * b * a := by positivity
  have n : 12 * b * a / (2 * a) = 6 * b := by field_simp; ring
  have e := rk_mid_inf (v := v) (N := 12 * b * a) (t := δ - 3 * b) q h h' (by rw [n, abs_le]; constructor <;> linarith [d.1, d.2]) ⊤
  rw [shortfall, sheaf_top, top_inf_eq, ← (o.regular q).rk_imAt p, imAt_midSheaf (t := -(3 * b)) o q h h' (by linarith) g.bound (by linarith)]
  generalize 12 * b * a = N at *
  have r := joint_finsetSup (rampFlag v N a (y.shift (3 * b))) (rampFlag v N a (y'.shift (3 * b))) 0 G
  have s {y : L.SubspaceFlag} (h : Fits T b y) : (y.shift (3 * b)).LawSupportedIn (Icc (2 * b) (4 * b)) :=
    h.bounded.comp _ measurableSet_Icc fun x m => ⟨by linarith [m.1], by linarith [m.2]⟩
  replace r := ((rk_add _ _ (2 * δ)).trans_le (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae <|
    (ae_abs_sub_le v N a (s h) (s h')).mono fun z l (k : 2 * δ ≤ z.1 + z.2) => by
      rw [abs_le] at l
      exact (g.near ((z.1 - z.2) / 2) ⟨by linarith, by linarith⟩).imp fun x m => ⟨m.1, by linarith [m.2.2], by linarith [m.2.1]⟩))).trans_eq r
  simp only [← mid_apply, rampFlag_shift, shift_apply, zero_sub, Lax.map_top, inf_top_eq] at r e
  rw [mid_apply, shift_add, add_shift, shift_apply, shift_apply, show 2 * δ - 3 * b - 3 * b = 2 * (δ - 3 * b) by ring, ← mid_apply] at r
  simp only [← sub_eq_add_neg, show rk (⊤ : L.Sub Unit) = 1 by simp] at e ⊢
  linarith [mul_le_mul_of_nonneg_left r p.le, (div_eq_iff (by positivity)).1 n]

theorem GaussianFoundations.Motives.RampLaws.midRampPairing_add_ind (k : Fits T b w) (k' : Fits T b w') (s : y.In (On S ·)) (s' : y'.In (On S ·)) (t : w.In (On Sᶜ ·)) (t' : w'.In (On Sᶜ ·))
    (x : Bdl X) (i : On S X) : midRampPairing v a (y + w) (y' + w') (ind X) = midRampPairing v a y y' (ind X) + (w.mean + w'.mean) / 2 * rk X := by
  have p := h.pos
  refine eq_of_forall_dist_le fun ε e => ?_
  obtain ⟨δ, d, l⟩ := exists_between (lt_min p (half_pos e))
  rw [lt_min_iff] at l
  obtain ⟨G, g⟩ := exists_grid d l.1.le
  have lies {S} {y y' : L.SubspaceFlag} (s : y.In (On S ·)) (s' : y'.In (On S ·)) : Lies S (midSheaf V T G (3 * b) y y') :=
    (Lies S).finsetSup fun _ _ => (Lies S).inf (lies_rampSheaf s) (lies_rampSheaf s')
  have deep {y y' : L.SubspaceFlag} (h : Fits T b y) (h' : Fits T b y') : ideal ((6 * b) • V) ≤ midSheaf V T G (3 * b) y y' := by
    obtain ⟨x, m, -⟩ := g.near 0 (by simp [p.le])
    obtain ⟨lo, hi⟩ := g.bound x m
    exact Finset.le_sup_of_le m (le_inf (h.ideal_le o.effective (by linarith)) (h'.ideal_le o.effective (by linarith)))
  have o' := o.smul (c := 6 * b) (by positivity)
  have n : 6 * b * a ≤ 12 * b * a := by gcongr; norm_num
  have A := shortfall_mem o q h h' n g.bound (deep h h') le_rfl x
  have B := shortfall_mem o q k k' n g.bound (deep k k') le_rfl Bdl.top
  have C := shortfall_mem (N := 12 * b * a) (G := G + G) (F := midSheaf V T G (3 * b) y y' * midSheaf V T G (3 * b) w w') o q (h.add k) (h'.add k')
    (by linarith) (Finset.forall_mem_image₂.2 fun x m y n => by have := g.bound x m; have := g.bound y n; push_cast; grind)
    (by rw [mul_add, add_smul, ideal_add o'.effective o'.effective]
        exact (Apart.mul_le_mul_left ⟨univ, by simp⟩ (deep h h')).trans (Apart.mul_le_mul_right ⟨S, lies s s', lies t t'⟩ (deep k k')))
    (sup_mul_sup_le (fun _ => (Lies S).inf (lies_rampSheaf s) (lies_rampSheaf s')) (fun _ => (Lies _).inf (lies_rampSheaf t) (lies_rampSheaf t'))
      fun x m z n => Finset.le_sup_of_le (Finset.add_mem_add m n) <| by
        obtain ⟨⟨_, _⟩, _, _⟩ := And.intro (g.bound x m) (g.bound z n)
        refine (inf_mul_inf_le (lies_rampSheaf s) (lies_rampSheaf s') (lies_rampSheaf t) (lies_rampSheaf t')).trans ((inf_le_inf
          (rampSheaf_mul_le o.effective h k s t (by linarith) (by linarith)) (rampSheaf_mul_le o.effective h' k' s' t' (by linarith) (by linarith))).trans_eq ?_)
        push_cast; congr 2 <;> ring) x
  have A' := shortfall_le o q h h' g ⟨d, l.1.le⟩
  have B' := shortfall_le o q k k' g ⟨d, l.1.le⟩
  have B₀ := mul_nonneg (rk_nonneg X) B.1
  have B₁ := mul_le_of_le_one_left B.1 (show rk X ≤ 1 by simpa using rk_le_top X)
  have top (y y' : L.SubspaceFlag) : midRampPairing v a y y' (ind ⊤) = (y.mean + y'.mean) / 2 := by
    (apply eq_of_limits; exact tendsto_midRampPairing ..; exact tendsto_const_nhds; intro N p; beta_reduce); simp [mean_ramp_eq_mean p (unit_pos a)]
  have m {X} (x : Bdl X) (i : On S X) := lenTo_mul (N := 12 * b * a) o' (deep h h') (deep k k') x i (lies s s') (lies t t') (by linarith)
  simp only [shortfall, m x i, m Bdl.top (On S).top] at A C A' B' B₀ B₁
  simp only [top, mean_add, sheaf_top, top_inf_eq, show rk (⊤ : L.Sub Unit) = 1 by simp, mem_Icc] at A C A' B' B₀ B₁
  have := mul_le_mul_of_nonneg_left l.2.le q.le
  rw [Real.dist_eq, abs_le]; constructor <;> apply le_of_mul_le_mul_left _ q <;> linarith [A.1, A.2, C.1, C.2]

theorem GaussianFoundations.Motives.RampLaws.midRampPairing_add_fits (k : Fits T b w) (k' : Fits T b w') (s : y.In (On S ·)) (s' : y'.In (On S ·)) (t : w.In (On Sᶜ ·)) (t' : w'.In (On Sᶜ ·))
    (x : Fits T b z) (i : z.In (On S ·)) : midRampPairing v a (y + w) (y' + w') z = midRampPairing v a y y' z + (w.mean + w'.mean) / 2 * z.mean :=
  (integrates_midRampPairing ..).unique ((integrates_midRampPairing ..).add ((integrates_mean z).mul _)) fun τ => by
    rw [midRampPairing_add_ind o q h h' k k' s s' t t' (x.bdl τ) (i τ)]; split_ifs <;> simp; ring

end

theorem GaussianFoundations.Motives.RegularPlace.midRampPairing_add (r : RegularPlace v) (a) (s : y.In (On S ·)) (s' : y'.In (On S ·)) (i : z.In (On S ·))
    (t : w.In (On Sᶜ ·)) (t' : w'.In (On Sᶜ ·)) :
    midRampPairing v a (y + w) (y' + w') z = midRampPairing v a y y' z + (w.mean + w'.mean) / 2 * z.mean := by
  obtain ⟨V, o⟩ := r.exists_order (unit_pos a).le
  obtain ⟨S, f, g, F, G⟩ := exists_simple_apart (S := S) (A := {y, y', z}) (B := {w, w'}) (by simp) (by simp) (by simp [*]) (by simp [*])
  simp only [forall_mem_insert, mem_singleton_iff, forall_eq] at F G
  obtain ⟨⟨s, c⟩, ⟨s', c'⟩, i, e⟩ := F
  obtain ⟨⟨t, d⟩, t', d'⟩ := G
  have lim {f f' g : ℕ → L.SubspaceFlag} {y y' z} (c : Converges f atTop y) (c' : Converges f' atTop y') (e : Converges g atTop z) :
      Tendsto (fun n => midRampPairing v a (f n) (f' n) (g n)) atTop (𝓝 (midRampPairing v a y y' z)) :=
    tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm (fun n => (abs_sub_le ..).trans (add_le_add
      (show |_ - midRampPairing v a y y' (g n)| ≤ (d2 (f n) y + d2 (f' n) y') / 2 * ‖g n‖ by
        grw [abs_midRampPairing_sub_left, rampDist_le_l2Dist, rampDist_le_l2Dist] <;> simp) (abs_midRampPairing_sub_right ..)))
      (by simpa using (((Tendsto.add c c').div_const 2).mul e.norm).add (Tendsto.const_mul ((‖y‖ + ‖y'‖) / 2) e)))
  refine tendsto_nhds_unique (lim (c.add d) (c'.add d') e) (((lim c c' e).add (((d.mean.add d'.mean).div_const 2).mul e.mean)).congr fun n => ?_)
  obtain ⟨T, b, k⟩ := exists_fits (A := {f y n, f y' n, g w n, g w' n, f z n}) (by simp) (by simp [s n, s' n, t n, t' n, i n])
  simp only [forall_mem_insert, mem_singleton_iff, forall_eq] at k
  rw [show midRampPairing v a = midRampPairing v (unit a) by unfold midRampPairing; rw [unit_eq (unit_pos a)],
    midRampPairing_add_fits o (unit_pos a) k.1 k.2.1 k.2.2.1 k.2.2.2.1 (s n).2 (s' n).2 (t n).2 (t' n).2 k.2.2.2.2 (i n).2]

instance inst : RampLaws L := ⟨fun D p => (ae_liesOver D p).mono fun _ h a _ _ _ _ _ _ => h.regular.midRampPairing_add a⟩

end
end
end

-- SlidingFunctions/Digits/Scrambling/Defs.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Function
variable {L : Lin} [World L] {ℓ : ℕ} {I B : Type} {R : Digits L ℓ}

namespace BesselInequality

structure NearUniform (ε : ℝ) (k : (I → Fin ℓ) → B) : Prop where
  finitary : Finitary k
  le (A : Finset B) : unif.real {x | k x ∈ A} ≤ A.card / Nat.card B + ε

structure Scrambles (N : ℕ) (ε : ℝ) (δ : (I → Fin ℓ) → UnitAddCircle) : Prop where
  finitary : Finitary δ
  uniform : ∃ m r : ℕ, m + r = N ∧ m ≤ ε * N ∧ NearUniform ε fun x => lead (ℓ ^ r) (ℓ ^ m • δ x)

def slack (c : Lead R) (N : ℕ) (ε : ℝ) : ℝ := (c.C + 4) / √N + 4 * √ε

theorem slack_small (c : Lead R) (C : ℝ) {η : ℝ} (h : 0 < η) : ∃ ε > 0, ∀ᶠ N in atTop, C * slack c N ε < η := by
  obtain ⟨ε, e, p⟩ := ((((by fun_prop : Continuous fun ε => C * (0 + 4 * √ε)).tendsto' 0 0 (by simp)).eventually_lt_const h).filter_mono
    (nhdsWithin_le_nhds (s := Ioi 0)) |>.and self_mem_nhdsWithin).exists
  exact ⟨ε, p, (((tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).add_const _).const_mul
    C).eventually_lt_const e⟩

variable (R) in
def Ignores (S : Set ℕ) (Λ : L.SubspaceFlag → ℝ) : Prop := ∀ γ : Gate Digit (Fin ℓ), GateOn (.inr '' S) γ.1 → ∀ y, Λ (R.gate γ • y) = Λ y

variable [Sheaves L] [Places L] {C : ℝ} {Y : L.SubspaceFlag} {S : Set ℕ} (v : L.Place) (a : ℝ)

theorem isPairing_response (h : ‖Y‖ ≤ C) : IsPairing C (response v a Y) :=
  ⟨by simp, fun _ _ => (le_of_abs_le (abs_rampPairing_sub_right ..)).trans (mul_le_mul_of_nonneg_right h (d2_nonneg ..)), le_rampPairing_add v a Y⟩

theorem ignores_of_fixed (h : ∀ γ : Gate Digit (Fin ℓ), GateOn (.inr '' S) γ.1 → R.gate γ • Y = Y) : Ignores R S (response v a Y) :=
  fun γ g y => by rw [← rampPairing_aut v a (R.gate γ) Y y, h γ g]

theorem ignores_of_on {T : Set Digit} (h : Y.In (On (R.site '' T) ·)) (d : Disjoint T (.inr '' S)) : Ignores R S (response v a Y) :=
  ignores_of_fixed v a fun _ g => R.gate_eq_self g h d

theorem response_le_moved (τ : Aut L) (Y y : L.SubspaceFlag) : response v a Y y ≤ response v a Y (τ • y) + rampDist v a (τ • Y) Y * ‖y‖ := by
  simpa [add_comm] using le_of_abs_le (abs_rampPairing_sub_left v a (τ • Y) Y (τ • y))

end BesselInequality

open BesselInequality

variable (ℓ) in
class ErdosTuran : Prop where
  relation (ι : Type) [Fintype ι] : ∃ A : ℕ, ∀ N > 0, ∀ {I : Type} (δ : ι → (I → Fin ℓ) → UnitAddCircle), (∀ i, Finitary (δ i)) →
    NearUniform ((ℓ : ℝ) ^ N)⁻¹ (fun x i => lead (ℓ ^ N) (δ i x)) ∨ ∃ h : ι → ℤ, h ≠ 0 ∧ (∀ i, |h i| ≤ ℓ ^ (A * N)) ∧
      ∀ (K : Control ℓ I) (α : UnitAddCircle), DependsOn (fun x => ∑ i, h i • δ i x - K.u x • α) (↑K.digits)ᶜ → ‖α‖ ≤ (ℓ : ℝ) ^ (A * N) / K.U
  linear (ι : Type) [Fintype ι] : ∃ A : ℕ, ∀ N > 0, ∀ {I J : Type} [Fintype J] (K : J → Control ℓ I) (α : J → ι → UnitAddCircle),
    Pairwise (Disjoint on fun j => (K j).digits) → NearUniform ((ℓ : ℝ) ^ N)⁻¹ (fun x i => lead (ℓ ^ N) (∑ j, (K j).u x • α j i)) ∨
      ∃ h : ι → ℤ, h ≠ 0 ∧ (∀ i, |h i| ≤ ℓ ^ (A * N)) ∧ ∀ j, ‖∑ i, h i • α j i‖ ≤ (ℓ : ℝ) ^ (A * N) / (K j).U
  exists_reads {I B : Type} {k : (I → Fin ℓ) → B} {ε n S} : NearUniform ε k → ε < 1 / 2 → Nat.card B = ℓ ^ n → DependsOn k S →
    ∃ k' : _ → B, Reads k' n ∧ DependsOn k' S ∧ unif.real {x | k x ≠ k' x} ≤ ε
  scrambles_mul (a₁ : ℝ) : ∀ a₀ > 0, ∀ ε > 0, ∀ᶠ N in atTop, ∀ {I : Type} (K : Control ℓ I) (a : ℝ), 2 * N ≤ K.digits.card → |a| ∈ Icc a₀ a₁ →
    Scrambles N ε fun x => ↑(a * (K.u x / K.U))

variable [Fact ℓ.Prime] (c : Lead R)

class Scrambling : Prop where
  bessel {ι : Type} [Fintype ι] {C Λ N n s ε} {b : ι → Fin s → ℤ_[ℓ]} {δ : ι → Controls ℓ → UnitAddCircle} : IsPairing C Λ →
    (∀ i, IsVariable N (coefficient 0 n (b i))) → (∀ i, Finitary (δ i)) → NearUniform ε (fun x i => lead (ℓ ^ N) (δ i x)) →
      ∑ i, Λ (c.mark N n (b i) (δ i)) ≤ C * (√(Fintype.card ι) + Fintype.card ι * slack c N ε)
  sum_le {ι : Type} [Fintype ι] {C Λ N n s ε δ} {b : Fin s → ℤ_[ℓ]} {e : ι → Controls ℓ → UnitAddCircle} {S : ι → Set ℕ} : IsPairing C Λ →
    IsVariable N (coefficient 0 n b) → Finitary δ → Pairwise (Disjoint on S) → (∀ i, DependsOn δ (S i)ᶜ) → (∀ i, DependsOn (e i) (S i)) →
      (∀ i, Scrambles N ε (e i)) → ∑ i, Λ (c.mark N n b (δ + e i)) ≤ C * (√(Fintype.card ι) + Fintype.card ι * slack c N ε)
  hides {C Λ N n s ε δ e S} {b : Fin s → ℤ_[ℓ]} : IsPairing C Λ → Ignores R S Λ → S.Infinite → IsVariable N (coefficient 0 n b) → Finitary δ →
    DependsOn δ Sᶜ → DependsOn e S → Scrambles N ε e → Λ (c.mark N n b (δ + e)) ≤ C * slack c N ε
  offsets (C : ℝ) : ∀ η > 0, ∃ d : ℕ, ∀ᶠ N in atTop, ∀ {Λ n s δ} {b : Fin s → ℤ_[ℓ]} (K : Fin d → Control ℓ ℕ), IsPairing C Λ →
    IsVariable N (coefficient 0 n b) → Finitary δ → Pairwise (Disjoint on fun i => (K i).digits) → (∀ i, DependsOn δ (↑(K i).digits)ᶜ) →
      (∀ i, N ≤ (K i).digits.card) → ∃ i, Λ (c.mark N n b (δ + (K i).offset)) < η
  hides_mul (C a₁ : ℝ) : ∀ a₀ > 0, ∀ η > 0, ∀ᶠ N in atTop, ∀ {Λ n s} {b : Fin s → ℤ_[ℓ]} (K : Control ℓ ℕ) (a : ℝ), IsPairing C Λ →
    Ignores R univ Λ → IsVariable N (coefficient 0 n b) → 2 * N ≤ K.digits.card → |a| ∈ Icc a₀ a₁ →
      Λ (c.mark N n b fun x => ↑(a * (K.u x / K.U))) < η
  rational : ∃ A : ℕ, ∀ C, ∀ η > 0, ∀ᶠ N in atTop, ∀ {Λ n s} {b : Fin s → ℤ_[ℓ]} (α : UnitAddCircle) (J : ℕ), IsPairing C Λ →
    IsVariable N (coefficient 0 n b) → (∀ K : Control ℓ ℕ, K.digits.card = J → η ≤ Λ (c.mark N n b fun x => K.u x • α)) →
      ∃ q : ℕ, 0 < q ∧ q ≤ ℓ ^ (A * N) ∧ ‖q • α‖ ≤ (ℓ : ℝ) ^ (A * N) / ℓ ^ J

end GaussianFoundations.SlidingFunctions
end
end

-- SlidingFunctions/Levels/Pairings.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.BlindLevelPairingComparison
open GaussianFoundations.Flag GaussianFoundations.Motives Set
variable {L : Lin} [World L] {S : Set Site} {y y' w w' z z' : L.SubspaceFlag} {d : L.SubspaceFlag → L.SubspaceFlag → ℝ} {Φ : L.SubspaceFlag → L.SubspaceFlag → L.SubspaceFlag → ℝ} {ε : ℝ}

structure Centred (S : Set Site) (y : L.SubspaceFlag) : Prop where
  on : y.In (On S ·)
  mean : y.mean = 0

theorem Centred.zero : Centred S (0 : L.SubspaceFlag) := ⟨(isLat_class _).zero, by simp⟩

theorem Centred.mono {S'} (h : Centred S y) (l : S ⊆ S') : Centred S' y := ⟨fun t => On.mono (h.on t) l, h.mean⟩

structure Pairs (d : L.SubspaceFlag → L.SubspaceFlag → ℝ) (Φ : L.SubspaceFlag → L.SubspaceFlag → L.SubspaceFlag → ℝ) : Prop where
  le_d2 (y y' : L.SubspaceFlag) : d y y' ≤ d2 y y'
  zero (z : L.SubspaceFlag) : Φ 0 0 z = 0
  smul (y y' z : L.SubspaceFlag) {c : ℝ} : 0 ≤ c → Φ y y' (c • z) = c * Φ y y' z
  aut (τ : Aut L) (y y' z : L.SubspaceFlag) : Φ (τ • y) (τ • y') (τ • z) = Φ y y' z
  le_add (y y' : L.SubspaceFlag) {z z' : L.SubspaceFlag} : z.In (Neutral ·) → z'.In (Neutral ·) → Φ y y' z + Φ y y' z' ≤ Φ y y' (z + z')
  four (y y' w w' z z' : L.SubspaceFlag) : Φ y y' z - Φ w w' z - Φ y y' z' + Φ w w' z' ≤ (d y w + d y' w') / 2 * d2 z z'
  apart {S : Set Site} {y y' z w w' z' : L.SubspaceFlag} : Centred S y → Centred S y' → Centred S z → Centred Sᶜ w → Centred Sᶜ w' → Centred Sᶜ z' →
    z.In (Neutral ·) → z'.In (Neutral ·) → Φ (y + w) (y' + w') (z + z') = Φ y y' z + Φ w w' z'

theorem pairs_pair : Pairs (L := L) d2 fun y y' z => (pair y z + pair y' z) / 2 where
  le_d2 _ _ := le_rfl
  zero := by simp
  smul y y' z c p := by simp only [pair_smul_right _ _ p]; ring
  aut := by simp
  le_add y y' z z' _ _ := by linarith [le_pair_add_right y z z', le_pair_add_right y' z z']
  four y y' w w' z z' := by linarith [le_of_abs_le (abs_pair_cross_le y w z z'), le_of_abs_le (abs_pair_cross_le y' w' z z')]
  apart {S y y' z w w' z'} a a' b e e' f _ _ := by
    have h := factors_on (L := L) (disjoint_compl_right (a := S))
    rw [h.pair_add a.on e.on b.on f.on, h.pair_add a'.on e'.on b.on f.on, b.mean, f.mean]; ring

namespace Pairs
variable (h : Pairs d Φ)
include h

theorem zero_right (y y') : Φ y y' 0 = 0 := by simpa using h.smul y y' 0 le_rfl

theorem sub_le {ϱ ϱ' u u' : L.SubspaceFlag} {γ δ : Aut L} (a : Centred S y) (a' : Centred S y')
    (b : ∀ z ∈ [ϱ, ϱ'], Centred S z ∧ z.In (Neutral ·)) (c : ∀ z ∈ [u, u'], Centred Sᶜ z ∧ z.In (Neutral ·))
    (fix : γ • (ϱ + u') = ϱ + u') (move : δ • γ • (ϱ + u) = ϱ' + u') (e : δ • y = y) (e' : δ • y' = y') :
    Φ y y' ϱ - Φ y y' ϱ' ≤ (d (γ • y) y + d (γ • y') y') / 2 * d2 (ϱ + u) (ϱ + u') := by
  have k (z) (m : z ∈ [ϱ, ϱ']) (z') (m' : z' ∈ [u, u']) : Φ y y' (z + z') = Φ y y' z := by
    simpa [h.zero] using h.apart a a' (b z m).1 .zero .zero (c z' m').1 (b z m).2 (c z' m').2
  have := h.four (γ • y) (γ • y') y y' (γ • (ϱ + u)) (γ • (ϱ + u'))
  rw [d2_aut, h.aut, h.aut, fix, ← h.aut δ y y' (γ • _), move, e, e'] at this
  simpa (disch := simp) only [k, sub_add_cancel] using this

theorem le_wide {r r' : L.SubspaceFlag} {γ : Aut L} (a : Centred S y) (a' : Centred S y') (b : Centred Sᶜ w) (b' : Centred Sᶜ w')
    (c : Centred S z ∧ z.In (Neutral ·)) (e : Centred S r ∧ r.In (Neutral ·)) (e' : Centred Sᶜ r' ∧ r'.In (Neutral ·))
    (swap : r + γ • z = γ • (z + r')) (f : d2 (γ • (y + w)) (y + w) ≤ ε) (f' : d2 (γ • (y' + w')) (y' + w') ≤ ε) :
    Φ y y' r ≤ Φ w w' r' + ε * ‖r'‖ := by
  have k {z} (c : Centred S z ∧ z.In (Neutral ·)) : Φ (y + w) (y' + w') z = Φ y y' z := by
    simpa [h.zero_right] using h.apart a a' c.1 b b' .zero c.2 (isLat_class _).zero
  have add := h.le_add (y + w) (y' + w') e.2 ((in_neutral_aut γ).2 c.2)
  have p := (d2_nonneg ..).trans f
  have := h.four (γ • (y + w)) (γ • (y' + w')) (y + w) (y' + w') (γ • z) (γ • (z + r'))
  have n : d2 z (z + r') ≤ ‖r'‖ := by simpa [d2_comm 0] using d2_add_add_le z z 0 r'
  replace := this.trans (mul_le_mul (b := ε) (by linarith [(h.le_d2 _ _).trans f, (h.le_d2 _ _).trans f']) ((d2_aut ..).trans_le n) (by simp) p)
  rw [h.aut, h.aut, k c, h.apart a a' c.1 b b' e'.1 c.2 e'.2] at this
  rw [swap, k e] at add
  linarith

end Pairs
end GaussianFoundations.SlidingFunctions.BlindLevelPairingComparison
end
end

-- SlidingFunctions/Averages/Product.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Averages
end GaussianFoundations.SlidingFunctions.Averages
section
open GaussianFoundations GaussianFoundations.SlidingFunctions GaussianFoundations.SlidingFunctions.Averages
open GaussianFoundations.Flag GaussianFoundations.Motives RampLaws Sheaf MeasureTheory Set Places Filter Topology
open scoped Pointwise
variable {L : Lin} [World L] [Sheaves L] [Places L] {S : Set Site} {y y' z z' w w' : L.SubspaceFlag} {T : Finset ℝ} {a b N : ℝ} {X X' : L.Sub Unit}
  {V : L.Div} {v : L.Place}

theorem GaussianFoundations.SlidingFunctions.Averages.integrates_lenIn (B) (U : (Loc v N).Sub Unit) (z : L.SubspaceFlag) :
    Integrates (fun t => lenIn B U (z t) - if t ≤ 0 then lenIn B U ⊤ else 0) (B * (2 * (hat v N z).meanOn U - z.mean)) :=
  ((((integrates_meanOn (hat v N z) U).mul 2).sub (integrates_mean z)).mul B).congr (fun t => by split_ifs <;> simp [lenIn, inf_comm U]; ring) rfl

theorem GaussianFoundations.SlidingFunctions.Averages.response_le_pair_hat_add (v : L.Place) (q : 0 < a) (p : 0 < b) (y z : L.SubspaceFlag) : response v a y z ≤ pair (hat v b y) (hat v b z) + b / (2 * a) * ‖z‖ := by
  refine le_of_tendsto ((tendsto_rampPairing v a y z).comp (tendsto_natCast_atTop_atTop.atTop_mul_const p)) ((eventually_gt_atTop 0).mono fun n k => ?_)
  have h (i : Fin n) : IsLayer (n * b) (i * b) b := ⟨by positivity, p, by rw [← add_one_mul]; gcongr; exact_mod_cast i.2⟩
  have r : 0 < n * b := by positivity
  have g : Grades .univ (fun _ => b / (n * b)) fun i => layerMap v (h i) := ⟨fun _ => by positivity, fun X => by
    simp only [(isQuot_layerMap v _).rk_eq]
    simpa [add_one_mul, twistAt_eq_top r, twistAt_eq_bot r, Finset.sum_range] using Finset.sum_range_sub' (fun i : ℕ => rk (X ⊓ twistAt v (n * b) (i * b))) n⟩
  have s : ‖base v b a‖ ≤ b / (2 * a) := le_of_sq_le_sq ((Flag.norm_sq _).trans_le <| (integral_mono_of_nonneg (.of_forall sq_nonneg)
    (integrable_const ((b / (2 * a)) ^ 2)) (Filter.Eventually.mono (lawSupportedIn_base (v := v) p q) fun x m => sq_le_sq' m.1 m.2)).trans_eq (by simp)) (by positivity)
  refine (g.pair_le _ _).trans (le_of_eq_of_le (b := pair (rampFlag v b a y) (hat v b z)) ?_ (sub_le_iff_le_add'.1 ((le_of_abs_le (abs_pair_sub_le ..)).trans ?_)))
  · have m := congrArg (· * z.mean) (g.mean (rampFlag v (n * b) a 0))
    simp only [map_layerMap_ramp_eq_shift q, mean_shift, mean_ramp_eq_mean p q, mean_ramp_eq_mean r q, Finset.sum_mul, mul_assoc] at m
    simp at m
    simp [unit_eq q, map_layerMap_ramp_eq_shift q, pair_shift_left, mul_add, Finset.sum_add_distrib, m]; field_simp
  · rw [rampFlag, add_comm, d2_add_self, norm_hat]; exact mul_le_mul_of_nonneg_right s (by simp)

theorem GaussianFoundations.SlidingFunctions.Averages.abs_response_sub_le_dist_hat (v : L.Place) (q : 0 < a) (p : 0 < b) (h : y.LawSupportedIn (Icc (-b) b)) (z z' : L.SubspaceFlag) :
    |response v a y z - response v a y z'| ≤ b * dist (hat v (2 * a * b) z) (hat v (2 * a * b) z') := by
  have e (z) := (integrates_rampPairing v a y z).unique (integrates_lenIn b (rampFlag v (2 * a * b) a y 0) z) fun _ => by
    simp only [← response_ind_eq_lenIn_ramp v q p h, rampPairing_top]
  rw [e, e, ← mul_sub, abs_mul, abs_of_pos p, dist_eq_excess]
  generalize rampFlag v _ a y 0 = U
  have k (z z' : L.SubspaceFlag) := add_le_add (meanOn_sub_le (hat v _ z) (hat v _ z') 0 (bot_le (a := U))) (meanOn_sub_le (hat v _ z') (hat v _ z) 0 (le_top (a := U)))
  simp only [meanOn_top, meanOn_bot, mean_hat] at k
  exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith [k z' z], by linarith [k z z']⟩) p.le

omit [Places L] in
theorem GaussianFoundations.SlidingFunctions.Averages.mul_inf_sup {F G : L.Sheaf Unit} (f : Lies S F) (g : Lies Sᶜ G) (x : Bdl X) (x' : Bdl X') (i : On S X) (i' : On Sᶜ X') :
    sheaf (X ⊔ X') ⊓ F * G ≤ sheaf X ⊓ F * G ⊔ sheaf X' ⊓ F * G := by
  have e := congrArg (Lin.Sub.reindex (.punitProd Unit)) (product_inf_sheaf_sup ⟨S, f, g⟩ ⟨S, f, lies_sheaf i'⟩ ⟨S, lies_sheaf i, g⟩ ⟨S, i, i'⟩ x x')
  rw [Lin.Sub.reindex_inf, ← sheaf_reindex _ (Bdl.sup (Bdl.left x) (Bdl.right x')), Lin.Sub.reindex_sup, Lin.Sub.reindex_sup, show (X.left Unit).reindex (.punitProd Unit) = X by apply GaussianFoundations.Lin.Sub.ext; intro; simp [Unique.forall_iff],
    show (X'.right Unit).reindex (.punitProd Unit) = X' by apply GaussianFoundations.Lin.Sub.ext; intro; simp [Unique.forall_iff], inf_comm] at e
  exact e.trans_le (sup_le_sup (le_inf ((mul_le_inf ..).trans (by order)) (le_sup_left.trans (e.ge.trans inf_le_right)))
    (le_inf ((mul_le_inf ..).trans (by order)) (le_sup_right.trans (e.ge.trans inf_le_right))))

theorem GaussianFoundations.SlidingFunctions.Averages.midRampPairing_top (v : L.Place) (a) (y y' : L.SubspaceFlag) : midRampPairing v a y y' (ind ⊤) = (y.mean + y'.mean) / 2 := by
  (apply eq_of_limits; exact tendsto_midRampPairing ..; exact tendsto_const_nhds; intro N p; beta_reduce); simp [mean_ramp_eq_mean p (unit_pos a)]

section
variable (o : HasOrder v V a) (q : 0 < a) (h : Fits T b y) (h' : Fits T b y') (k : Fits T b w) (k' : Fits T b w') (s : y.In (On S ·))
  (s' : y'.In (On S ·)) (t : w.In (On Sᶜ ·)) (t' : w'.In (On Sᶜ ·))
include o q h h' k k' s s' t t'

private theorem GaussianFoundations.SlidingFunctions.Averages.modular (x : Bdl X) (x' : Bdl X') (i : On S X) (i' : On Sᶜ X') :
    midRampPairing v a (y + w) (y' + w') (ind (X ⊔ X')) + midRampPairing v a (y + w) (y' + w') (ind (X ⊓ X')) ≤
      midRampPairing v a (y + w) (y' + w') (ind X) + midRampPairing v a (y + w) (y' + w') (ind X') := by
  have p := h.pos
  refine le_of_forall_pos_le_add fun ε e => le_of_mul_le_mul_left ?_ q
  obtain ⟨δ, d, l⟩ := exists_between (lt_min p (show 0 < ε / 4 by positivity))
  rw [lt_min_iff] at l
  obtain ⟨G, g⟩ := exists_grid d l.1.le
  have lies {S} {y y' : L.SubspaceFlag} (s : y.In (On S ·)) (s' : y'.In (On S ·)) : Lies S (midSheaf V T G (3 * b) y y') :=
    (Lies S).finsetSup fun _ _ => (Lies S).inf (lies_rampSheaf s) (lies_rampSheaf s')
  have deep {y y' : L.SubspaceFlag} (h : Fits T b y) (h' : Fits T b y') : ideal ((6 * b) • V) ≤ midSheaf V T G (3 * b) y y' := by
    obtain ⟨x, m, -⟩ := g.near 0 (by simp [p.le])
    obtain ⟨lo, hi⟩ := g.bound x m
    exact Finset.le_sup_of_le m (le_inf (h.ideal_le o.effective (by linarith)) (h'.ideal_le o.effective (by linarith)))
  have o' := o.smul (c := 6 * b) (by positivity)
  have C {X} (x : Bdl X) := shortfall_mem (N := 12 * b * a) (G := G + G) (F := midSheaf V T G (3 * b) y y' * midSheaf V T G (3 * b) w w') o q (h.add k) (h'.add k')
    (by linarith) (Finset.forall_mem_image₂.2 fun x m y n => by have := g.bound x m; have := g.bound y n; push_cast; grind)
    (by rw [mul_add, add_smul, ideal_add o'.effective o'.effective]
        exact (Apart.mul_le_mul_left ⟨univ, by simp⟩ (deep h h')).trans (Apart.mul_le_mul_right ⟨S, lies s s', lies t t'⟩ (deep k k')))
    (sup_mul_sup_le (fun _ => (Lies S).inf (lies_rampSheaf s) (lies_rampSheaf s')) (fun _ => (Lies _).inf (lies_rampSheaf t) (lies_rampSheaf t'))
      fun x m z n => Finset.le_sup_of_le (Finset.add_mem_add m n) <| by
        obtain ⟨⟨_, _⟩, _, _⟩ := And.intro (g.bound x m) (g.bound z n)
        refine (inf_mul_inf_le (lies_rampSheaf s) (lies_rampSheaf s') (lies_rampSheaf t) (lies_rampSheaf t')).trans ((inf_le_inf
          (rampSheaf_mul_le o.effective h k s t (by linarith) (by linarith)) (rampSheaf_mul_le o.effective h' k' s' t' (by linarith) (by linarith))).trans_eq ?_)
        push_cast; congr 2 <;> ring) x
  have A := add_le_add (shortfall_le o q h h' g ⟨d, l.1.le⟩) (shortfall_le o q k k' g ⟨d, l.1.le⟩)
  have B := add_le_add (add_le_add (C x).1 (C x').1) (add_le_add (C (Bdl.sup x x')).2 (C (Bdl.inf x x')).2)
  have M := (add_le_add (lenTo_mono (mul_inf_sup (lies s s') (lies t t') x x' i i') v le_rfl) le_rfl).trans (lenTo_sup_add_inf _ _ v (12 * b * a))
  rw [← inf_inf_distrib_right, ← sheaf_inf x x'] at M
  simp only [shortfall, lenTo_mul (N := 12 * b * a) o' (deep h h') (deep k k') Bdl.top (On S).top (lies s s') (lies t t') (by linarith)] at A B
  simp only [midRampPairing_top, mean_add, sheaf_top, top_inf_eq, show rk (⊤ : L.Sub Unit) = 1 by simp, eq_sub_of_add_eq (rk_sup_add_inf X X')] at A B
  linarith [mul_le_mul_of_nonneg_left l.2.le q.le]

private theorem GaussianFoundations.SlidingFunctions.Averages.add_fits (x : ∀ τ, Bdl (z τ)) (x' : ∀ τ, Bdl (z' τ)) (i : z.In (On S ·)) (i' : z'.In (On Sᶜ ·)) :
    midRampPairing v a (y + w) (y' + w') (z + z') = midRampPairing v a (y + w) (y' + w') z + midRampPairing v a (y + w) (y' + w') z' := by
  have p := (h.add k).pos
  have f := midRampPairing_ind_eq v q p le_rfl (h.add k).bounded (h'.add k').bounded
  generalize mid (rampFlag v _ a (y + w)) _ 0 = U at f
  have e (z) := (integrates_midRampPairing v a (y + w) (y' + w') z).unique (integrates_lenIn (3 * (b + b)) U z) fun _ => by simp only [← f, midRampPairing_top]
  have : (hat v _ z + hat v _ z').meanOn U ≤ (hat v _ z).meanOn U + (hat v _ z').meanOn U := by
    simpa [mean_induce] using mean_mono (map_add_le (y := hat v _ z) (z := hat v _ z') (f := induce ⊥ U) fun σ τ => Between.ext <| by
      have m := modular o q h h' k k' s s' t t' (x σ) (x' τ) (i σ) (i' τ)
      simp only [f, lenIn, ← mul_add, redAt_sup_indep ⟨S, i σ, i' τ⟩, redAt_inf_indep ⟨S, i σ, i' τ⟩, inf_comm U] at m
      have r := rk_sup_add_inf (redAt v _ (z σ) ⊓ U) (redAt v _ (z' τ) ⊓ U)
      rw [← inf_inf_distrib_right] at r
      simpa using (eq_of_le_of_rk_le (sup_le (inf_le_inf_right U (le_sup_left (a := redAt v _ (z σ)) (b := redAt v _ (z' τ)))) (inf_le_inf_right U le_sup_right))
        (by linarith [le_of_mul_le_mul_left m (by positivity), rk_sup_add_inf (z σ) (z' τ)])).symm)
  rw [e, e, e, hat, (isSpec_redMap v _).scales.map_add fun σ τ => redAt_inf_indep ⟨S, i σ, i' τ⟩, this.antisymm (le_meanOn_add ..), mean_add]; ring

end

variable (r : RegularPlace v) (a) (s : y.In (On S ·)) (s' : y'.In (On S ·)) (i : z.In (On S ·)) (t : w.In (On Sᶜ ·)) (t' : w'.In (On Sᶜ ·)) (i' : z'.In (On Sᶜ ·))
include r s s' i t t' i'

theorem GaussianFoundations.Motives.RegularPlace.midRampPairing_add_add : midRampPairing v a (y + w) (y' + w') (z + z') =
    midRampPairing v a y y' z + (w.mean + w'.mean) / 2 * z.mean + (midRampPairing v a w w' z' + (y.mean + y'.mean) / 2 * z'.mean) := by
  rw [← r.midRampPairing_add a s s' i t t', ← r.midRampPairing_add a t t' i' (by simpa using s) (by simpa using s'), add_comm w, add_comm w']
  obtain ⟨V, o⟩ := r.exists_order (unit_pos a).le
  obtain ⟨S, f, g, F, G⟩ := exists_simple_apart (S := S) (A := {y, y', z}) (B := {w, w', z'}) (by simp) (by simp) (by simp [*]) (by simp [*])
  simp only [forall_mem_insert, mem_singleton_iff, forall_eq] at F G
  obtain ⟨⟨s, c⟩, ⟨s', c'⟩, i, e⟩ := F
  obtain ⟨⟨t, d⟩, ⟨t', d'⟩, i', e'⟩ := G
  have lim {f f' g : ℕ → L.SubspaceFlag} {y y' z} (c : Converges f atTop y) (c' : Converges f' atTop y') (e : Converges g atTop z) :
      Tendsto (fun n => midRampPairing v a (f n) (f' n) (g n)) atTop (𝓝 (midRampPairing v a y y' z)) :=
    tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm (fun n => (abs_sub_le ..).trans (add_le_add
      (show |_ - midRampPairing v a y y' (g n)| ≤ (d2 (f n) y + d2 (f' n) y') / 2 * ‖g n‖ by
        grw [abs_midRampPairing_sub_left, rampDist_le_l2Dist, rampDist_le_l2Dist] <;> simp) (abs_midRampPairing_sub_right ..)))
      (by simpa using (((Tendsto.add c c').div_const 2).mul e.norm).add (Tendsto.const_mul ((‖y‖ + ‖y'‖) / 2) e)))
  refine tendsto_nhds_unique (lim (c.add d) (c'.add d') (e.add e')) (((lim (c.add d) (c'.add d') e).add (lim (c.add d) (c'.add d') e')).congr fun n => ?_)
  obtain ⟨T, b, k⟩ := exists_fits (A := {f y n, f y' n, g w n, g w' n}) (by simp) (by simp [s n, s' n, t n, t' n])
  simp only [forall_mem_insert, mem_singleton_iff, forall_eq] at k
  rw [show midRampPairing v a = midRampPairing v (unit a) by unfold midRampPairing; rw [unit_eq (unit_pos a)], add_fits o (unit_pos a) k.1 k.2.1 k.2.2.1 k.2.2.2 (s n).2 (s' n).2 (t n).2 (t' n).2 (i n).1.bdl (i' n).1.bdl (i n).2 (i' n).2]

theorem GaussianFoundations.Motives.RegularPlace.midRampPairing_add_add_le (m : z.mean = 0) (m' : z'.mean = 0) :
    midRampPairing v a (y + w) (y' + w') (z + z') ≤ midRampPairing v a y y' z + midRampPairing v a w w' z' := by
  simp [r.midRampPairing_add_add a s s' i t t' i', m, m']

end
end
end

