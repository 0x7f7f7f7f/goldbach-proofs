import Conjectures.Bsd.PortErStripZeroFree.L001

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- Slopes/Height.lean
section
noncomputable section
namespace GaussianFoundations
open Lin.Sub Filter Topology
variable {L : Lin} {ι κ μ α : Type}

namespace Mat.Integral
variable {T : Type} [Preorder T] {D D' : ι → T} {E E' : κ → T} {F : μ → T} {f f' : Mat ι κ}

theorem of_le (f : Mat ι κ) (h : ∀ i k, D i ≤ E k) : f.Integral D E := fun k x hx => by
  rw [show x = 0 from funext fun i => hx i (h i k), map_zero]; rfl
theorem const (f : Mat ι κ) (V : T) : f.Integral (fun _ => V) fun _ => V := of_le f fun _ _ => le_rfl
theorem pull {e : κ → ι} (h : ∀ k, D (e k) ≤ E k) : (Mat.pull e).Integral D E := fun k x hx => by simpa using hx _ (h k)
theorem one (h : ∀ i, D i ≤ D' i) : (1 : Mat ι ι).Integral D D' := pull h
theorem refl (D : ι → T) : (1 : Mat ι ι).Integral D D := one fun _ => le_rfl
theorem fst : Mat.fst.Integral (Sum.elim D E) D := pull fun _ => le_rfl
theorem snd : Mat.snd.Integral (Sum.elim D E) E := pull fun _ => le_rfl
theorem zero : (0 : Mat ι κ).Integral D E := fun _ _ _ => by simp
theorem add (h : f.Integral D E) (h' : f'.Integral D E) : (f + f').Integral D E := fun k x hx => by simp [h k x hx, h' k x hx]
theorem sub (h : f.Integral D E) (h' : f'.Integral D E) : (f - f').Integral D E := fun k x hx => by simp [h k x hx, h' k x hx]
theorem neg (h : f.Integral D E) : (-f).Integral D E := fun k x hx => by simp [h k x hx]
theorem comp {g : Mat κ μ} (hg : g.Integral E F) (h : f.Integral D E) : (g.comp f).Integral D F := fun m x hx => by
  rw [comp_app]; exact hg m _ fun k hk => h k x fun i hi => hx i (hi.trans hk)
theorem pair {g : Mat ι μ} (h : f.Integral D E) (hg : g.Integral D F) : (f.pair g).Integral D (Sum.elim E F) := by
  rintro (k | k) x hx; exacts [h k x hx, hg k x hx]
theorem mono (h : f.Integral D E) (hD : ∀ i, D' i ≤ D i) (hE : ∀ k, E k ≤ E' k) : f.Integral D' E' :=
  fun k x hx => h k x fun i hi => hx i ((hD i).trans (hi.trans (hE k)))
theorem extend {e : ι → κ} (h : ∀ i, D i ≤ E (e i)) : (Mat.extend e).Integral D E := fun k x hx => by
  classical
  rw [extend_app, Function.extend_def]; split
  next p => exact hx _ ((h _).trans (by rw [p.choose_spec]))
  · rfl

end Mat.Integral

variable [Finite ι] [Finite κ]

theorem sigma_sum {T : Type} (P : Class L) (F : ∀ {ι : Type} [Finite ι], (ι → T) → L.Sub ι → ℝ)
    (bot : ∀ {ι : Type} [Finite ι] (D : ι → T), F D ⊥ = 0)
    (reindex : ∀ {ι κ : Type} [Finite ι] [Finite κ] (e : ι ≃ κ) D X, P X → F D (X.reindex e) = F (fun i => D (e i)) X)
    (prod : ∀ {ι κ : Type} [Finite ι] [Finite κ] D E (X : L.Sub ι) (Y : L.Sub κ), P X → P Y → F (Sum.elim D E) (X.prod Y) = F D X + F E Y)
    [Fintype α] {ι : α → Type} [∀ a, Finite (ι a)] (D) (X : ∀ a, L.Sub (ι a)) (hX : ∀ a, P (X a)) :
    F D (sigma X) = ∑ a, F (fun i => D ⟨a, i⟩) (X a) := by
  revert ι
  refine Fintype.induction_empty_option (P := fun α _ => ∀ {ι : α → Type} [∀ a, Finite (ι a)] (D) (X : ∀ a, L.Sub (ι a)), (∀ a, P (X a)) →
    F D (sigma X) = ∑ a, F (fun i => D ⟨a, i⟩) (X a)) (fun α β _ e h ι _ D X hX => ?_) (fun D X _ => ?_) (fun α _ h ι _ D X hX => ?_) α
  · let _ := Fintype.ofEquiv β e.symm
    rw [← e.sum_comp]
    refine .trans ?_ (h (fun p => D (e.sigmaCongrLeft p)) (fun a => X (e a)) fun _ => hX _)
    rw [← reindex _ _ _ (P.sigma fun _ => hX _)]; congr 1; apply GaussianFoundations.Lin.Sub.ext; intro
    simpa using e.surjective.forall
  · rw [show sigma X = ⊥ by apply GaussianFoundations.Lin.Sub.ext; intro; simp [funext_iff], bot]; simp
  · let e : ι none ⊕ (Σ a, ι (some a)) ≃ Σ a, ι a :=
      ⟨Sum.elim (⟨none, ·⟩) fun x => ⟨_, x.2⟩, fun | ⟨none, x⟩ => .inl x | ⟨some a, x⟩ => .inr ⟨a, x⟩,
        by rintro (_ | _) <;> rfl, by rintro ⟨_ | _, _⟩ <;> rfl⟩
    have p := P.sigma fun a => hX (some a)
    rw [Fintype.sum_option, ← h (fun p => D ⟨some p.1, p.2⟩) _ fun _ => hX _, ← prod _ _ _ _ (hX _) p,
      show sigma X = ((X none).prod (sigma fun a => X (some a))).reindex e by apply GaussianFoundations.Lin.Sub.ext; intro; simp [Option.forall, e], reindex _ _ _ (P.prod (hX _) p)]
    congr 1; ext (i | i) <;> rfl

variable [Ranked L] [Degrees L] {X Y : L.Sub ι}

export Degrees (ht_nonneg ht_top ht_prod continuous_vol vol_zero vol_prod)
@[simp] alias fgx17_1 := ht_top
@[simp] alias fgx17_2 := vol_zero

theorem ht_exact (f : Mat ι κ) (h : Bdl X) : ht (X ⊓ ker f) + ht (X.map f) ≤ ht X := by
  have := Degrees.exact (.const f 0) h
  rw [vol_zero, vol_zero, vol_zero] at this; linarith

theorem ht_map_le (f : Mat ι κ) (h : Bdl X) : ht (X.map f) ≤ ht X := by
  linarith [ht_exact f h, ht_nonneg (X := X ⊓ ker f) (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))))]

@[simp] theorem ht_bot : ht (⊥ : L.Sub ι) = 0 := by
  refine le_antisymm ?_ (ht_nonneg Bdl.bot)
  rw [show (⊥ : L.Sub ι) = map (0 : Mat ι ι) ⊤ by apply GaussianFoundations.Lin.Sub.ext; intro; simp [eq_comm]]
  exact (ht_map_le _ Bdl.top).trans ht_top.le

theorem ht_map_eq {f : Mat ι κ} (g : Mat κ ι) (h : Bdl X) (e : ∀ x ∈ X, g.app (f.app x) = x) : ht (X.map f) = ht X := by
  refine le_antisymm (ht_map_le f h) (le_of_eq_of_le ?_ (ht_map_le g (Bdl.map h)))
  congr 1; apply GaussianFoundations.Lin.Sub.ext; intro x; simp only [Lin.Sub.mem_map]; grind

theorem ht_reindex (e : ι ≃ κ) (h : Bdl X) : ht (X.reindex e) = ht X := by
  rw [reindex_eq_map]; exact ht_map_eq (.pull e) h (by simp)

theorem Lin.Sub.map_fst_fibre (f : Mat ι κ) (X : L.Sub ι) (Z : L.Sub κ) :
    (X.prod Z ⊓ ker (f.comp .fst + .snd)).map .fst = X ⊓ Z.comap f := by
  refine le_antisymm (map_le_iff.2 fun x ⟨h, e⟩ => ⟨h.1, ?_⟩) fun x h => ⟨Sum.elim x (-f.app x), ?_, by simp⟩
  · have : f.app (Mat.fst.app x) + Mat.snd.app x = 0 := by simpa using e
    exact mem_comap.2 (eq_neg_of_add_eq_zero_left this ▸ neg_mem (s := Z) h.2)
  · simpa [funext_iff] using ⟨h.1, h.2⟩

theorem Lin.Sub.map_fibre (f : Mat ι κ) (X : L.Sub ι) (Z : L.Sub κ) : (X.prod Z).map (f.comp .fst + .snd) = X.map f ⊔ Z := by
  apply GaussianFoundations.Lin.Sub.ext; intro z; simp only [mem_sup, mem_map, Mat.add_app, Mat.comp_app]
  exact ⟨fun ⟨x, h, e⟩ => ⟨_, ⟨_, h.1, rfl⟩, _, h.2, e⟩, by
    rintro ⟨_, ⟨x, h, rfl⟩, y, h', rfl⟩; exact ⟨Sum.elim x y, by simp [h, h']⟩⟩

theorem ht_fibre (f : Mat ι κ) {Z : L.Sub κ} (h : Bdl X) (hZ : Bdl Z) : ht (X ⊓ Z.comap f) + ht (X.map f ⊔ Z) ≤ ht X + ht Z := by
  rw [← ht_prod h hZ, ← map_fibre, ← map_fst_fibre]
  exact (add_le_add (ht_map_le _ (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))))) le_rfl).trans (ht_exact _ (Bdl.prod h hZ))

theorem ht_sup_add_inf (h : Bdl X) (h' : Bdl Y) : ht (X ⊔ Y) + ht (X ⊓ Y) ≤ ht X + ht Y := by
  simpa [add_comm] using ht_fibre 1 h h'
theorem ht_sup_le (h : Bdl X) (h' : Bdl Y) : ht (X ⊔ Y) ≤ ht X + ht Y := by linarith [ht_sup_add_inf h h', ht_nonneg (Bdl.inf h h')]
theorem ht_inf_le (h : Bdl X) (h' : Bdl Y) : ht (X ⊓ Y) ≤ ht X + ht Y := by linarith [ht_sup_add_inf h h', ht_nonneg (Bdl.sup h h')]

theorem ht_comap_le (f : Mat κ ι) (h : Bdl X) : ht (X.comap f) ≤ ht X := by
  have := ht_fibre f Bdl.top h
  rw [top_inf_eq, ht_top] at this; linarith [ht_nonneg (X := map f ⊤ ⊔ X) (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))))]

theorem ht_comap_eq {f : Mat κ ι} (h : Bdl X) (e : X ≤ map f ⊤) : ht (X.comap f) = ht X := by
  refine le_antisymm (ht_comap_le f h) (le_of_eq_of_le ?_ (ht_map_le f (Bdl.comap h)))
  rw [← top_inf_eq (X.comap f), map_inf_comap, inf_eq_right.2 e]

theorem ht_finsetInf_le {β : Type*} {s : Finset β} {X : β → L.Sub ι} (h : ∀ a ∈ s, Bdl (X a)) : ht (s.inf X) ≤ ∑ a ∈ s, ht (X a) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    rw [Finset.forall_mem_cons] at h
    rw [Finset.inf_cons, Finset.sum_cons]; linarith [ht_inf_le h.1 (Bdl.finsetInf h.2), ih h.2]

theorem ht_finsetSup_le {β : Type*} {s : Finset β} {X : β → L.Sub ι} (h : ∀ a ∈ s, Bdl (X a)) : ht (s.sup X) ≤ ∑ a ∈ s, ht (X a) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    rw [Finset.forall_mem_cons] at h
    rw [Finset.sup_cons, Finset.sum_cons]; linarith [ht_sup_le h.1 (Bdl.finsetSup h.2), ih h.2]

theorem ht_inter_le [Fintype α] {X : α → L.Sub ι} (h : ∀ a, Bdl (X a)) : ht (inter X) ≤ ∑ a, ht (X a) := by
  rw [show inter X = Finset.univ.inf X by apply GaussianFoundations.Lin.Sub.ext; intro; simp]; exact ht_finsetInf_le fun a _ => h a

theorem ht_sigma [Fintype α] {ι : α → Type} [∀ a, Finite (ι a)] {X : ∀ a, L.Sub (ι a)} (h : ∀ a, Bdl (X a)) :
    ht (sigma X) = ∑ a, ht (X a) :=
  sigma_sum Bdl (fun _ X => ht X) (by simp) (fun e _ _ => ht_reindex e) (fun _ _ _ _ => ht_prod) (fun _ => ()) X h

theorem ht_pi [Fintype α] {X : α → L.Sub ι} (h : ∀ a, Bdl (X a)) : ht (pi X) = ∑ a, ht (X a) := by
  rw [← ht_sigma h, ← ht_reindex (Equiv.sigmaEquivProd α ι) (Bdl.sigma h)]; congr 1; apply GaussianFoundations.Lin.Sub.ext; intro; simp

theorem ht_right (h : Bdl X) : ht (X.right κ) = Nat.card κ * ht X := by
  have := Fintype.ofFinite κ; simp [right, ht_pi fun _ : κ => h]

theorem ht_left (h : Bdl X) : ht (X.left κ) = Nat.card κ * ht X := by
  rw [← ht_right h, ← ht_reindex (Equiv.prodComm κ ι) (Bdl.right h)]; congr 1; apply GaussianFoundations.Lin.Sub.ext; intro; simp

theorem ht_pow {Q : L.Sub Unit} (h : Bdl Q) : ht (Q.pow ι) = Nat.card ι * ht Q := by
  rw [← ht_right h, ← ht_reindex (Equiv.prodPUnit ι) (Bdl.right h)]; congr 1; apply GaussianFoundations.Lin.Sub.ext; intro; simp

theorem bdl_and_height_le_of_tendsto {β : Type*} {l : Filter β} {Z : β → L.Sub ι} {c : β → ℝ} {a : ℝ} (hZ : Tendsto Z l (𝓝 X))
    (hc : Tendsto c l (𝓝 a)) (h : ∃ᶠ n in l, Bdl (Z n) ∧ ht (Z n) ≤ c n) : Bdl X ∧ ht X ≤ a := by
  have H b (hb : a < b) : Bdl X ∧ ht X ≤ b := (Degrees.closed b).mem_of_frequently_of_tendsto
    ((h.and_eventually (hc.eventually_le_const hb)).mono fun n h => ⟨h.1.1, h.1.2.trans h.2⟩) hZ
  exact ⟨(H _ (lt_add_one a)).1, le_of_forall_gt_imp_ge_of_dense fun b hb => (H b hb).2⟩

theorem bdl_and_height_le_of_approximation {a : ℝ} (h : ∀ ε > 0, ∃ Y, Bdl Y ∧ dist Y X ≤ ε ∧ ht Y ≤ a + ε) : Bdl X ∧ ht X ≤ a := by
  choose Z hZ using fun n : ℕ => h (1 / (n + 1)) (by positivity)
  have t := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  exact bdl_and_height_le_of_tendsto (tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => (hZ n).2.1) t))
    (by simpa only [add_zero] using t.const_add a) (.of_forall fun n => ⟨(hZ n).1, (hZ n).2.2⟩)

def Neutral : Class L where
  Mem X := Bdl X ∧ ht X = 0
  top := by simp
  inf h h' := ⟨Bdl.inf h.1 h'.1, by linarith [ht_inf_le h.1 h'.1, ht_nonneg (Bdl.inf h.1 h'.1), h.2, h'.2]⟩
  map h := ⟨Bdl.map h.1, ((ht_map_le _ h.1).trans h.2.le).antisymm (ht_nonneg (Bdl.map h.1))⟩
  comap h := ⟨Bdl.comap h.1, ((ht_comap_le _ h.1).trans h.2.le).antisymm (ht_nonneg (Bdl.comap h.1))⟩

theorem neutral_iff : Neutral X ↔ Bdl X ∧ ht X = 0 := .rfl
theorem neutral_iff_le : Neutral X ↔ Bdl X ∧ ht X ≤ 0 := and_congr_right fun h => ⟨le_of_eq, fun l => l.antisymm (ht_nonneg h)⟩
theorem Neutral.bdl (h : Neutral X) : Bdl X := h.1
theorem Neutral.ht_eq (h : Neutral X) : ht X = 0 := h.2
theorem neutral_class_le_bdl : (Neutral : Class L) ≤ Bdl := fun _ _ _ h => h.1
theorem closed_neutral : (Neutral : Class L).Closed := fun ι _ => by simpa only [neutral_iff_le] using Degrees.closed (L := L) (ι := ι) 0

theorem ht_inf_neutral (h : Bdl X) (h' : Neutral Y) : ht (X ⊓ Y) ≤ ht X := by simpa [h'.2] using ht_inf_le h h'.1
theorem ht_sup_neutral (h : Bdl X) (h' : Neutral Y) : ht (X ⊔ Y) ≤ ht X := by simpa [h'.2] using ht_sup_le h h'.1

theorem ht_map_of_injOn {f : Mat ι κ} (h : Bdl X) (hY : Neutral Y) (le : X ≤ Y) (inj : Y ⊓ ker f = ⊥) : ht (X.map f) = ht X := by
  refine le_antisymm (ht_map_le f h) (le_trans ?_ (ht_comap_le f (Bdl.map h)))
  refine le_of_eq_of_le ?_ (ht_inf_neutral (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) hY)
  rw [Lin.Sub.comap_map, sup_inf_assoc_of_le _ le, inf_comm, inj, sup_bot_eq]

section
variable {L : Lin} [Sited L] [Degrees L] [Invariant L] {X : L.Sub ι} (g : Equiv.Perm Site)

export Invariant (ht_perm vol_perm)
@[simp] alias fgx17_4 := vol_perm

@[simp] theorem subbundle_perm_iff : Bdl (perm g X) ↔ Bdl X :=
  ⟨fun h => by simpa [← perm_mul] using Invariant.bdl_perm g⁻¹ h, Invariant.bdl_perm g⟩

@[simp] theorem neutral_perm : Neutral (perm g X) ↔ Neutral X := by
  simp +contextual [neutral_iff, ht_perm]

end
end GaussianFoundations
end
end

-- Slopes/Degree.lean
section
noncomputable section
namespace GaussianFoundations
open Lin.Sub
variable {L : Lin} [Ranked L] [Degrees L] {ι κ α : Type} [Finite ι] [Finite κ] {X Y : L.Sub ι} {Z : L.Sub κ}
  {D D' : ι → L.Div} {E : κ → L.Div} {U V : L.Div} {f : Mat ι κ}

theorem divisor_degree_nonneg (h : 0 ≤ V) : 0 ≤ ddeg V := Divisors.degree_nonneg _ _ h
theorem divisor_degree_mono (h : U ≤ V) : ddeg U ≤ ddeg V := by simpa using divisor_degree_nonneg (sub_nonneg.2 h)

theorem Lin.Div.le_def : U ≤ V ↔ ∀ p, U.1 p ≤ V.1 p := .rfl
@[simp] theorem Lin.Div.sup_apply (p) : (U ⊔ V).1 p = max (U.1 p) (V.1 p) := rfl
@[simp] theorem Lin.Div.inf_apply (p) : (U ⊓ V).1 p = min (U.1 p) (V.1 p) := rfl
@[simp] theorem Lin.Div.abs_apply (p) : |V|.1 p = |V.1 p| := rfl

theorem isBundle_induction {p : L.Sub ι → Prop} (c : IsClosed {X | p X}) (h : ∀ X, Bdl X → p X) (X) : p X := Degrees.dense.induction h c X

theorem eq_of_eq_on_bundle₂ {F G : L.Sub ι → ℝ} (h : ∀ X, Bdl X → F X = G X) (c : Continuous F := by have vRule := @continuous_vol; have mRule := @Lin.Sub.continuous_map; fun_prop) (c' : Continuous G := by have vRule := @continuous_vol; have mRule := @Lin.Sub.continuous_map; fun_prop) :
    ∀ X, F X = G X := isBundle_induction (isClosed_eq c c') h
theorem le_of_le_on_bundle {F G : L.Sub ι → ℝ} (h : ∀ X, Bdl X → F X ≤ G X) (c : Continuous F := by have vRule := @continuous_vol; have mRule := @Lin.Sub.continuous_map; fun_prop) (c' : Continuous G := by have vRule := @continuous_vol; have mRule := @Lin.Sub.continuous_map; fun_prop) :
    ∀ X, F X ≤ G X := isBundle_induction (isClosed_le c c') h

export Degrees (vol_bot vol_add)
@[simp] alias fgx31_1 := vol_bot

theorem vol_add_const (D : ι → L.Div) (V : L.Div) (X : L.Sub ι) : vol (fun i => D i + V) X = vol D X + rk X * ddeg V := vol_add ..
@[simp] theorem vol_zero' (X : L.Sub ι) : vol (0 : ι → L.Div) X = 0 := vol_zero X
@[simp] theorem vol_const (V : L.Div) (X : L.Sub ι) : vol (fun _ => V) X = rk X * ddeg V := by simpa using vol_add_const 0 V X
@[simp] theorem deg_zero (X : L.Sub ι) : deg 0 X = -ht X := by simp [deg]
@[simp] theorem deg_const (V : L.Div) (X : L.Sub ι) : deg (fun _ => V) X = rk X * ddeg V - ht X := by simp [deg]
@[simp] theorem deg_bot (D : ι → L.Div) : deg D ⊥ = 0 := by simp [deg]
theorem deg_add_const (D : ι → L.Div) (V : L.Div) (X : L.Sub ι) : deg (fun i => D i + V) X = deg D X + rk X * ddeg V := by
  rw [deg, deg, vol_add_const]; ring
theorem deg_le_vol (D : ι → L.Div) (h : Bdl X) : deg D X ≤ vol D X := sub_le_self _ (ht_nonneg h)

theorem deg_prod (D : ι → L.Div) (E : κ → L.Div) (h : Bdl X) (h' : Bdl Z) : deg (Sum.elim D E) (X.prod Z) = deg D X + deg E Z := by
  simp only [deg, ht_prod h h', vol_prod]; ring

theorem deg_exact (i : f.Integral D E) (h : Bdl X) : deg D X ≤ deg D (X ⊓ ker f) + deg E (X.map f) := Degrees.exact i h

theorem deg_le_map (i : f.Integral D E) (h : Bdl X) (inj : ∀ x ∈ X, f.app x = 0 → x = 0) : deg D X ≤ deg E (X.map f) := by
  simpa [show X ⊓ ker f = ⊥ from le_bot_iff.1 fun x hx => inj x hx.1 hx.2] using deg_exact i h

theorem deg_map_eq {g : Mat κ ι} (i : f.Integral D E) (j : g.Integral E D) (h : Bdl X) (e : ∀ x ∈ X, g.app (f.app x) = x) :
    deg E (X.map f) = deg D X := by
  refine le_antisymm ((deg_le_map j (Bdl.map h) ?_).trans_eq ?_) (deg_le_map i h fun x hx z => by rw [← e x hx, z, map_zero])
  · rintro _ ⟨x, hx, rfl⟩ z; rw [← e x hx, z, map_zero]
  · congr 1; apply GaussianFoundations.Lin.Sub.ext; intro x; simp only [mem_map]; grind

theorem deg_reindex (e : ι ≃ κ) (E : κ → L.Div) (h : Bdl X) : deg E (X.reindex e) = deg (fun i => E (e i)) X := by
  rw [reindex_eq_map]; exact deg_map_eq (g := .pull e) (.pull (by simp)) (.pull (by simp)) h (by simp)

theorem vol_map_eq {g : Mat κ ι} (i : f.Integral D E) (j : g.Integral E D) (e : ∀ x : ι → L.M, g.app (f.app x) = x) :
    ∀ X : L.Sub ι, vol E (X.map f) = vol D X := eq_of_eq_on_bundle₂ fun X h => by
  simpa [deg, ht_map_eq g h fun x _ => e x] using deg_map_eq i j h fun x _ => e x

theorem vol_reindex (e : ι ≃ κ) (E : κ → L.Div) (X : L.Sub ι) : vol E (X.reindex e) = vol (fun i => E (e i)) X := by
  rw [reindex_eq_map]; exact vol_map_eq (g := .pull e) (.pull (by simp)) (.pull (by simp)) (by simp) X

theorem vol_sigma [Fintype α] {ι : α → Type} [∀ a, Finite (ι a)] (D : (Σ a, ι a) → L.Div) (X : ∀ a, L.Sub (ι a)) :
    vol D (sigma X) = ∑ a, vol (fun i => D ⟨a, i⟩) (X a) :=
  sigma_sum ⟨fun _ => True, ⟨⟩, fun _ => id, id, id⟩ (fun D X => vol D X) vol_bot (fun e D X _ => vol_reindex e D X)
    (fun _ _ _ _ _ _ => vol_prod ..) D X fun _ => ⟨⟩

theorem vol_pi [Fintype α] (D : α × ι → L.Div) (X : α → L.Sub ι) : vol D (pi X) = ∑ a, vol (fun i => D (a, i)) (X a) := by
  rw [show pi X = (sigma X).reindex (Equiv.sigmaEquivProd α ι) by apply GaussianFoundations.Lin.Sub.ext; intro; simp, vol_reindex, vol_sigma]; rfl
theorem vol_right [Fintype α] (D : α × ι → L.Div) (X : L.Sub ι) : vol D (X.right α) = ∑ a, vol (fun i => D (a, i)) X := vol_pi ..
theorem vol_left [Fintype α] (D : ι × α → L.Div) (X : L.Sub ι) : vol D (X.left α) = ∑ a, vol (fun i => D (i, a)) X := by
  rw [show X.left α = (X.right α).reindex (.prodComm α ι) by apply GaussianFoundations.Lin.Sub.ext; intro; simp, vol_reindex, vol_right]; rfl
theorem vol_pow [Fintype α] (D : α → L.Div) (Q : L.Sub Unit) : vol D (Q.pow α) = rk Q * ∑ a, ddeg (D a) := by
  rw [show Q.pow α = (Q.right α).reindex (.prodPUnit α) by apply GaussianFoundations.Lin.Sub.ext; intro; simp, vol_reindex, vol_right]; simp [Finset.mul_sum]
theorem vol_top [Fintype α] (D : α → L.Div) : vol D (⊤ : L.Sub α) = ∑ a, ddeg (D a) := by
  rw [show (⊤ : L.Sub α) = pow α ⊤ by apply GaussianFoundations.Lin.Sub.ext; intro; simp, vol_pow]; simp

theorem deg_top [Fintype α] (D : α → L.Div) : deg D ⊤ = ∑ a, ddeg (D a) := by simp [deg, vol_top]
theorem deg_sigma [Fintype α] {ι : α → Type} [∀ a, Finite (ι a)] (D : (Σ a, ι a) → L.Div) {X : ∀ a, L.Sub (ι a)} (h : ∀ a, Bdl (X a)) :
    deg D (sigma X) = ∑ a, deg (fun i => D ⟨a, i⟩) (X a) := by simp [deg, vol_sigma, ht_sigma h]
theorem deg_pi [Fintype α] (D : α × ι → L.Div) {X : α → L.Sub ι} (h : ∀ a, Bdl (X a)) :
    deg D (pi X) = ∑ a, deg (fun i => D (a, i)) (X a) := by simp [deg, vol_pi, ht_pi h]

theorem deg_fibre (i : f.Integral D E) (h : Bdl X) (hZ : Bdl Z) : deg D X + deg E Z ≤ deg D (X ⊓ Z.comap f) + deg E (X.map f ⊔ Z) := by
  rw [← deg_prod D E h hZ, ← map_fibre, ← map_fst_fibre]
  refine (deg_exact ((i.comp .fst).add .snd) (Bdl.prod h hZ)).trans (add_le_add (deg_le_map .fst (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) fun x hx z => ?_) le_rfl)
  have e : (f.comp .fst + .snd).app x = 0 := hx.2
  rw [Mat.add_app, Mat.comp_app, z, map_zero, zero_add] at e
  simp only [Mat.pull_app] at e z
  ext (i | i); exacts [congrFun z i, congrFun e i]

theorem rk_fibre {L : Lin} [Ranked L] (f : Mat ι κ) (X : L.Sub ι) (Z : L.Sub κ) : rk (X ⊓ Z.comap f) + rk (X.map f ⊔ Z) = rk X + rk Z := by
  have := rk_exact f (X ⊓ Z.comap f)
  rw [map_inf_comap, inf_assoc, inf_eq_right.2 (comap_mono f bot_le)] at this
  linarith [rk_exact f X, rk_sup_add_inf (X.map f) Z]

theorem deg_sup_add_inf (D : ι → L.Div) (h : Bdl X) (h' : Bdl Y) : deg D X + deg D Y ≤ deg D (X ⊔ Y) + deg D (X ⊓ Y) := by
  simpa [add_comm] using deg_fibre (.refl D) h h'

theorem vol_sub_mono (l : ∀ i, D i ≤ D' i) (h : X ≤ Y) : vol D' X - vol D X ≤ vol D' Y - vol D Y := by
  suffices ∀ X Y : L.Sub ι, vol D' X - vol D X ≤ vol D' (X ⊔ Y) - vol D (X ⊔ Y) by simpa only [sup_eq_right.2 h] using this X Y
  refine fun X => le_of_le_on_bundle fun Y hY => ?_
  revert X
  refine le_of_le_on_bundle fun X hX => ?_
  have := deg_fibre (.one l) (Bdl.sup hX hY) hX
  rw [comap_one, Lin.Sub.map_one, inf_eq_right.2 le_sup_left, sup_eq_left.2 (le_sup_left : X ≤ X ⊔ Y)] at this
  unfold deg at this; linarith

theorem vol_mono (l : ∀ i, D i ≤ D' i) (X : L.Sub ι) : vol D X ≤ vol D' X := by simpa using vol_sub_mono l (bot_le (a := X))
theorem deg_mono (l : ∀ i, D i ≤ D' i) (X : L.Sub ι) : deg D X ≤ deg D' X := sub_le_sub_right (vol_mono l X) _

theorem vol_sub_sub_le (l : ∀ i, D i + U ≤ D' i) (l' : ∀ i, D' i ≤ D i + V) (X Y : L.Sub ι) :
    (vol D' X - vol D X) - (vol D' Y - vol D Y) ≤ ddeg V * exc X Y - ddeg U * exc Y X := by
  have h1 := vol_sub_mono l (le_sup_left : X ≤ X ⊔ Y)
  have h2 := vol_sub_mono l' (le_sup_right : Y ≤ X ⊔ Y)
  simp only [vol_add_const] at h1 h2
  rw [exc, exc, sup_comm Y]; linarith

theorem vol_sub_le (l : ∀ i, U ≤ D i) (l' : ∀ i, D i ≤ V) (X Y : L.Sub ι) : vol D X - vol D Y ≤ ddeg V * exc X Y - ddeg U * exc Y X := by
  simpa using vol_sub_sub_le (D := 0) (D' := D) (U := U) (V := V) (by simpa) (by simpa) X Y

theorem le_vol_sub_of_le (l : ∀ i, V ≤ D i) (h : X ≤ Y) : ddeg V * (rk Y - rk X) ≤ vol D Y - vol D X := by
  have := vol_sub_mono l h
  simp only [vol_const] at this; linarith

theorem vol_sub_le_of_le (l : ∀ i, D i ≤ V) (h : X ≤ Y) : vol D Y - vol D X ≤ ddeg V * (rk Y - rk X) := by
  have := vol_sub_mono l h
  simp only [vol_const] at this; linarith

theorem abs_vol_sub_sub_le (l : ∀ i, |D' i - D i| ≤ V) (X Y : L.Sub ι) :
    |(vol D' X - vol D X) - (vol D' Y - vol D Y)| ≤ ddeg V * dist X Y := by
  have H := vol_sub_sub_le (D := D) (D' := D') (U := -V) (V := V) (fun i => le_sub_iff_add_le'.1 (neg_le.1 (abs_le'.1 (l i)).2))
    fun i => sub_le_iff_le_add'.1 (abs_le'.1 (l i)).1
  simp only [map_neg] at H
  rw [abs_le, dist_eq_excess_add_excess]; constructor <;> linarith [H X Y, H Y X]

theorem abs_vol_sub_le (l : ∀ i, |D i| ≤ V) (X Y : L.Sub ι) : |vol D X - vol D Y| ≤ ddeg V * dist X Y := by
  simpa using abs_vol_sub_sub_le (D := 0) (D' := D) (V := V) (by simpa) X Y

theorem abs_vol_sub_vol_le (l : ∀ i, |D' i - D i| ≤ V) (X : L.Sub ι) : |vol D' X - vol D X| ≤ ddeg V * rk X := by
  simpa [dist_eq_rk] using abs_vol_sub_sub_le l X ⊥

theorem abs_vol_sub_vol_le_sum [Fintype α] (D D' : α → L.Div) (X : L.Sub α) : |vol D' X - vol D X| ≤ ∑ a, ddeg |D' a - D a| := by
  have H (D D' : α → L.Div) : vol D' X - vol D X ≤ ∑ a, ddeg |D' a - D a| := by
    have h1 := vol_sub_mono (D := D) (fun a => le_add_of_nonneg_right (abs_nonneg (D' a - D a))) (le_top (a := X))
    have h2 := vol_mono (fun a => sub_le_iff_le_add'.1 (le_abs_self (D' a - D a))) X
    simp only [vol_top, map_add, Finset.sum_add_distrib] at h1; linarith
  exact abs_sub_le_iff.2 ⟨H D D', by simpa only [abs_sub_comm] using H D' D⟩

theorem exists_abs_le (D : ι → L.Div) : ∃ V, 0 ≤ V ∧ ∀ i, |D i| ≤ V :=
  let ⟨V, h⟩ := Finite.exists_le fun i => |D i|; ⟨V ⊔ 0, le_sup_right, fun i => le_sup_of_le_left (h i)⟩

theorem isClosed_le_deg (D : ι → L.Div) (c : ℝ) : IsClosed {X | Bdl X ∧ c ≤ deg D X} := by
  refine IsSeqClosed.isClosed fun Z X h t => ?_
  exact (bdl_and_height_le_of_tendsto t ((((continuous_vol D).tendsto X).comp t).sub_const c)
    (.of_forall fun n => (h n).imp_right le_sub_comm.1)).imp_right le_sub_comm.1

theorem deg_diag (D D' : ι → L.Div) (h : Bdl X) : deg (Sum.elim D D') (X.map (.pair (1 : Mat ι ι) 1)) = deg (D ⊓ D') X := by
  have := Fintype.ofFinite ι
  have i : (Mat.pair 1 1).Integral (D ⊓ D') (Sum.elim D D') := .pair (.one fun _ => inf_le_left) (.one fun _ => inf_le_right)
  have top : deg (Sum.elim D D') (map (.pair (1 : Mat ι ι) 1) ⊤) = deg (D ⊓ D') ⊤ := by
    rw [deg, (Neutral.map Neutral.top).2, sub_zero, deg_top,
      show map (.pair (1 : Mat ι ι) 1) ⊤ = (pi fun _ : ι => (ker (.fst - .snd) : L.Sub (Unit ⊕ Unit))).reindex
        ((Equiv.prodSumDistrib ..).trans (.sumCongr (.prodPUnit ι) (.prodPUnit ι))) from ?_, vol_reindex, vol_pi]
    · refine Finset.sum_congr rfl fun i _ => .trans ?_ (Degrees.vol_diagonal (D i) (D' i))
      congr 1; funext u; cases u <;> rfl
    · apply GaussianFoundations.Lin.Sub.ext; intro x; simp [funext_iff, sub_eq_zero]
      exact ⟨by grind, fun h => ⟨_, fun _ => rfl, h⟩⟩
  refine le_antisymm ?_ (deg_le_map i h fun x _ z => by simpa [funext_iff] using z)
  have := deg_fibre i Bdl.top (Bdl.map (f := .pair 1 1) h)
  rw [sup_eq_left.2 (map_mono _ le_top), top, top_inf_eq, comap_map,
    show (ker (.pair (1 : Mat ι ι) 1) : L.Sub ι) = ⊥ by apply GaussianFoundations.Lin.Sub.ext; intro; simp [funext_iff], sup_bot_eq] at this
  linarith

theorem vol_diag (D D' : ι → L.Div) : ∀ X : L.Sub ι, vol (Sum.elim D D') (X.map (.pair (1 : Mat ι ι) 1)) = vol (D ⊓ D') X :=
  eq_of_eq_on_bundle₂ fun X h => by simpa [deg, ht_map_eq (f := .pair 1 1) .fst h (by simp)] using deg_diag D D' h

theorem deg_sup_sup (D D' : ι → L.Div) (h : Bdl X) (h' : Bdl Y) : deg D X + deg D' Y ≤ deg (D ⊔ D') (X ⊔ Y) + deg (D ⊓ D') (X ⊓ Y) := by
  rw [← deg_prod D D' h h', ← deg_diag D D' (Bdl.inf h h'), add_comm]
  refine (deg_exact (f := .fst - .snd) (E := D ⊔ D') (.sub (.pull fun _ => le_sup_left) (.pull fun _ => le_sup_right)) (Bdl.prod h h')).trans_eq ?_
  congr 2
  · refine le_antisymm (fun x hx => ?_) (map_le_iff.2 fun x hx => by simpa using hx)
    have e i : x (.inr i) = x (.inl i) := by simp_all [funext_iff, sub_eq_zero]
    exact ⟨fun i => x (.inl i), by simpa [e] using hx.1, by simp [funext_iff, e]⟩
  · refine le_antisymm (map_le_iff.2 fun x hx => ?_) (sup_le (fun x hx => ⟨Sum.elim x 0, by simpa [funext_iff] using hx⟩)
      fun x hx => ⟨Sum.elim 0 (-x), mem_prod.2 ⟨zero_mem X, neg_mem hx⟩, by simp [funext_iff]⟩)
    rw [mem_comap, Mat.sub_app]; exact sub_mem (le_sup_left (a := X) hx.1) (le_sup_right (a := X) hx.2)

theorem vol_sup_add_inf (D D' : ι → L.Div) : ∀ X : L.Sub ι, vol D X + vol D' X ≤ vol (D ⊔ D') X + vol (D ⊓ D') X := le_of_le_on_bundle fun X h => by
  have := deg_sup_sup D D' h h
  simp only [sup_idem, inf_idem, deg] at this; linarith

theorem vol_local (F : ι → L.Div) (h : ∀ i, |D i| ≤ U) (h' : ∀ i, |D' i| ≤ V) (dis : U ⊓ V = 0) (X : L.Sub ι) :
    vol (F + D + D') X + vol F X = vol (F + D) X + vol (F + D') X := by
  have key {A B A' B' : ι → L.Div} (e : ∀ i p, |(D i).1 p| ≤ U.1 p → |(D' i).1 p| ≤ V.1 p → min (U.1 p) (V.1 p) = 0 →
      max ((A i).1 p) ((B i).1 p) = (A' i).1 p ∧ min ((A i).1 p) ((B i).1 p) = (B' i).1 p) : vol A X + vol B X ≤ vol A' X + vol B' X := by
    have e i p := e i p (h i p) (h' i p) (congrArg (·.1 p) dis)
    convert vol_sup_add_inf A B X using 3 <;> ext i p
    exacts [(e i p).1.symm, (e i p).2.symm]
  have h1 := @key (F + D + D') (fun i => F i + (V - U)) (fun i => (F + D) i + V) (fun i => (F + D') i + -U) (by simp; grind)
  have h2 := @key (fun i => (F + D) i + V) (fun i => (F + D') i + U) (fun i => F i + (V + U)) (F + D + D') (by simp; grind)
  simp only [vol_add_const, map_add, map_sub, map_neg] at h1 h2; linarith

theorem vol_add_of_disjoint (h : ∀ i, |D i| ≤ U) (h' : ∀ i, |D' i| ≤ V) (dis : U ⊓ V = 0) (X : L.Sub ι) :
    vol (D + D') X = vol D X + vol D' X := by simpa using vol_local 0 h h' dis X

theorem deg_perm {L : Lin} [Sited L] [Degrees L] [Invariant L] {X : L.Sub ι} (g) (D : ι → L.Div) (h : Bdl X) : deg D (perm g X) = deg D X := by
  rw [deg, deg, ht_perm g h, vol_perm]

end GaussianFoundations
end
end

-- Slopes/ConvexAnalysis.lean
section
noncomputable section
namespace GaussianFoundations.HarderNarasimhanLattice
open MeasureTheory Filter Topology Set

theorem le_of_increments {f m : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ t s, a ≤ t → t ≤ s → s ≤ b → f s - f t ≤ (s - t) * (m s - m t)) : f b ≤ f a := by
  have H (n : ℕ) : ∀ t s, a ≤ t → t ≤ s → s ≤ b → f s - f t ≤ (s - t) * (m s - m t) * (1 / 2) ^ n := by
    induction n with
    | zero => simpa using h
    | succ n ih =>
      intro t s _ _ _
      have h1 := ih t ((t + s) / 2) ‹_› (by linarith) (by linarith)
      have h2 := ih ((t + s) / 2) s (by linarith) (by linarith) ‹_›
      rw [pow_succ]; linarith
  have := ge_of_tendsto' ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_mul _)
    fun n => H n a b le_rfl hab le_rfl
  linarith

def HasSubgradient (f ρ : ℝ → ℝ) : Prop := ∀ w v, f w + (v - w) * ρ w ≤ f v

namespace HasSubgradient
variable {f g ρ σ : ℝ → ℝ}

theorem le_of_lt (h : HasSubgradient f ρ) (h' : HasSubgradient f σ) {w v : ℝ} (l : w < v) : ρ w ≤ σ v :=
  le_of_mul_le_mul_left (by linarith [h w v, h' v w]) (sub_pos.2 l)

theorem monotone (h : HasSubgradient f ρ) : Monotone ρ := monotone_iff_forall_lt.2 fun _ _ => h.le_of_lt h

theorem sub_eq (h : HasSubgradient f ρ) (h' : HasSubgradient g ρ) (w v : ℝ) : f w - g w = f v - g v := by
  have H {f g} (h : HasSubgradient f ρ) (h' : HasSubgradient g ρ) {w v} (l : w ≤ v) : f v - g v ≤ f w - g w :=
    le_of_increments (f := fun w => f w - g w) (m := ρ) l fun t s _ _ _ => by linarith [h s t, h' t s]
  obtain l | l := le_total w v <;> linarith [H h h' l, H h' h l]

theorem le (h : HasSubgradient f ρ) (h' : HasSubgradient f σ) {w : ℝ} (c : Tendsto σ (𝓝[>] w) (𝓝 (σ w))) : ρ w ≤ σ w :=
  ge_of_tendsto c (eventually_nhdsWithin_of_forall fun _ => h.le_of_lt h')

theorem integral (h : HasSubgradient f ρ) (w v : ℝ) : ∫ u in w..v, ρ u = f v - f w := by
  have m := h.monotone
  have : HasSubgradient (fun v => ∫ u in w..v, ρ u) ρ := fun a b => by
    beta_reduce
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := a) (c := b) m.intervalIntegrable m.intervalIntegrable, add_le_add_iff_left]
    obtain l | l := le_total a b
    · simpa using intervalIntegral.integral_mono_on (μ := volume) l (intervalIntegrable_const (c := ρ a)) m.intervalIntegrable fun _ h => m h.1
    · have := intervalIntegral.integral_mono_on (μ := volume) l m.intervalIntegrable (intervalIntegrable_const (c := ρ a)) fun _ h => m h.2
      rw [intervalIntegral.integral_const, smul_eq_mul] at this
      rw [intervalIntegral.integral_symm]; linarith
  have := h.sub_eq this w v
  rw [intervalIntegral.integral_same] at this; linarith

end HasSubgradient

variable {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem integrable_posPart_add (h : Integrable (fun x => x) μ) (w : ℝ) : Integrable (fun x => max (x + w) 0) μ :=
  (h.add (integrable_const w)).pos_part

theorem exists_subgradient_integral {F : ℝ → ℝ} (h : ∀ w, Integrable (fun x => max (x + w) 0 - F x) μ) :
    HasSubgradient (fun w => ∫ x, max (x + w) 0 - F x ∂μ) fun w => μ.real (Ici (-w)) := fun w v => by
  have i := (integrable_const (μ := μ) (v - w)).indicator (measurableSet_Ici (a := -w))
  beta_reduce
  rw [mul_comm, ← smul_eq_mul, ← integral_indicator_const _ measurableSet_Ici, ← integral_add (h w) i]
  refine integral_mono ((h w).add i) (h v) fun x => ?_
  simp only [indicator_apply, mem_Ici]; grind

theorem hasSubgradient_integral_posPart_add (h : Integrable (fun x => x) μ) : HasSubgradient (fun w => ∫ x, max (x + w) 0 ∂μ) fun w => μ.real (Ici (-w)) := by
  simpa using exists_subgradient_integral (F := fun _ => 0) (by simpa using integrable_posPart_add h)

theorem tendsto_integral_posPart_add (h : Integrable (fun x => x) μ) : Tendsto (fun w => ∫ x, max (x + w) 0 ∂μ) atBot (𝓝 0) := by
  simpa using tendsto_integral_filter_of_dominated_convergence (l := atBot) (F := fun w x => max (x + w) 0) (f := fun _ => 0) _
    (.of_forall fun w => (integrable_posPart_add h w).1)
    ((eventually_le_atBot 0).mono fun w hw => .of_forall fun x => by simp only [Real.norm_eq_abs]; grind) h.abs
    (.of_forall fun x => tendsto_const_nhds.congr' ((eventually_le_atBot (-x)).mono fun w hw => by grind))

theorem tendsto_setIntegral {β : Type*} {l : Filter β} [l.IsCountablyGenerated] {g : ℝ → ℝ} (h : Integrable g μ) {s : β → Set ℝ} {t : Set ℝ}
    (hs : ∀ n, MeasurableSet (s n)) (ht : MeasurableSet t) (e : ∀ x, ∀ᶠ n in l, x ∈ s n ↔ x ∈ t) :
    Tendsto (fun n => ∫ x in s n, g x ∂μ) l (𝓝 (∫ x in t, g x ∂μ)) := by
  simp only [← integral_indicator (hs _), ← integral_indicator ht]
  exact tendsto_integral_filter_of_dominated_convergence _ (.of_forall fun n => (h.indicator (hs n)).1)
    (.of_forall fun n => .of_forall fun x => norm_indicator_le_norm_self ..) h.norm
    (.of_forall fun x => tendsto_const_nhds.congr' ((e x).mono fun n h => by classical simp [indicator_apply, h]))

theorem tendsto_real_Ici (μ : Measure ℝ) [IsFiniteMeasure μ] (w : ℝ) :
    Tendsto (fun w => μ.real (Ici (-w))) (𝓝[>] w) (𝓝 (μ.real (Ici (-w)))) := by
  suffices h : _ by
    simpa using tendsto_setIntegral (l := 𝓝[>] w) (integrable_const (μ := μ) 1) (fun w => measurableSet_Ici (a := -w)) (measurableSet_Ici (a := -w)) h
  intro x
  obtain l | l := le_or_gt (-w) x
  · exact eventually_nhdsWithin_of_forall fun v hv => by grind
  · exact ((eventually_lt_nhds (lt_neg.1 l)).filter_mono nhdsWithin_le_nhds).mono fun v hv => by grind

theorem measure_ext_of_integral_posPart_add (hμ : Integrable (fun x => x) μ) (hν : Integrable (fun x => x) ν)
    (h : ∀ w, ∫ x, max (x + w) 0 ∂μ = ∫ x, max (x + w) 0 ∂ν) : μ = ν := by
  have a := hasSubgradient_integral_posPart_add hμ
  have b := hasSubgradient_integral_posPart_add hν
  simp only [h] at a
  refine Measure.ext_of_Ici _ _ fun t => (measureReal_eq_measureReal_iff).1 ?_
  simpa using (a.le b (tendsto_real_Ici ν (-t))).antisymm (b.le a (tendsto_real_Ici μ (-t)))

theorem HasSubgradient.integrable_and_eq_integral_posPart_add {f : ℝ → ℝ} {c : ℝ} (h : HasSubgradient f fun w => μ.real (Ici (-w))) (t : Tendsto f atBot (𝓝 0))
    (h0 : ∀ w, 0 ≤ f w) (h1 : ∀ w, c + w * μ.real univ ≤ f w) : Integrable (fun x => x) μ ∧ ∀ w, f w = ∫ x, max (x + w) 0 ∂μ := by
  have i (w : ℝ) : Integrable (fun x => max (x + w) 0 - max x 0) μ :=
    .of_bound (by fun_prop) |w| (.of_forall fun x => by simp only [Real.norm_eq_abs]; grind)
  have e w : ∫ x, max (x + w) 0 - max x 0 ∂μ = f w - f 0 := by
    have := h.sub_eq (exists_subgradient_integral i) w 0
    simp only [add_zero, sub_self, integral_zero] at this; linarith
  have I : Integrable (fun x => x) μ := by
    have k (n : ℕ) (x : ℝ) : min |x| n = n - ((max (x + n) 0 - max x 0) + (max (x + -n) 0 - max x 0)) := by
      have := n.cast_nonneg (α := ℝ); grind
    have j (n : ℕ) : Integrable (fun x => min |x| (n : ℝ)) μ := by simp only [k]; exact (integrable_const _).sub ((i _).add (i _))
    refine ⟨by fun_prop, (hasFiniteIntegral_iff_norm _).2 (lt_of_le_of_lt (b := .ofReal (2 * f 0 - c)) ?_ ENNReal.ofReal_lt_top)⟩
    refine le_of_tendsto' (lintegral_tendsto_of_tendsto_of_monotone (f := fun n x => .ofReal (min |x| n)) (fun n => by fun_prop)
      (.of_forall fun x m n l => by beta_reduce; gcongr) (.of_forall fun x => tendsto_const_nhds.congr' ?_)) fun n => ?_
    · exact (tendsto_natCast_atTop_atTop.eventually_ge_atTop |x|).mono fun n h => by simp only [Real.norm_eq_abs, min_eq_left h]
    rw [← ofReal_integral_eq_lintegral_ofReal (j n) (.of_forall fun x => by simp)]
    apply ENNReal.ofReal_le_ofReal; simp only [k]
    rw [integral_sub (integrable_const _) (by exact (i _).add (i _)), integral_add (i _) (i _), e, e, integral_const, smul_eq_mul]
    linarith [h0 (-n), h1 n]
  refine ⟨I, fun w => sub_eq_zero.1 ?_⟩
  have := t.sub (tendsto_integral_posPart_add I)
  simpa only [funext fun v => h.sub_eq (hasSubgradient_integral_posPart_add I) v w, tendsto_const_nhds_iff, sub_zero] using this

theorem sub_le_setIntegral {φ g : ℝ → ℝ} {K : ℝ} (i : Integrable g μ) (hK : 0 ≤ K) (lip : ∀ s t, |g s - g t| ≤ K * |s - t|)
    (h : ∀ t s, t ≤ s → ∃ u ∈ Icc t s, φ s - φ t ≤ g u * μ.real (Ico t s)) {a b : ℝ} (l : a ≤ b) : φ b - φ a ≤ ∫ x in Ico a b, g x ∂μ := by
  suffices φ b - ∫ x in Ico a b, g x ∂μ ≤ φ a - ∫ x in Ico a a, g x ∂μ by simp at this; linarith
  refine le_of_increments (f := fun s => φ s - ∫ x in Ico a s, g x ∂μ) (m := fun s => K * μ.real (Ico a s)) l fun t s h1 h2 _ => ?_
  obtain ⟨u, hu, h⟩ := h t s h2
  have := setIntegral_mono_on (integrable_const (μ := μ) (g u - K * (s - t))).integrableOn i.integrableOn (measurableSet_Ico (a := t) (b := s))
    fun x hx => by linarith [(le_abs_self _).trans ((lip u x).trans (mul_le_mul_of_nonneg_left (show |u - x| ≤ s - t by grind) hK))]
  rw [setIntegral_const, smul_eq_mul] at this
  rw [← Ico_union_Ico_eq_Ico h1 h2, setIntegral_union Ico_disjoint_Ico_same measurableSet_Ico i.integrableOn i.integrableOn,
    measureReal_union Ico_disjoint_Ico_same measurableSet_Ico]
  linarith

theorem tendsto_integral_Ico {g : ℝ → ℝ} (i : Integrable g μ) : Tendsto (fun t => ∫ x in Ico (-t) t, g x ∂μ) atTop (𝓝 (∫ x, g x ∂μ)) := by
  simpa using tendsto_setIntegral (l := atTop) i (fun t => measurableSet_Ico (a := -t) (b := t)) .univ
    fun x => (eventually_gt_atTop |x|).mono fun t h => by grind

end GaussianFoundations.HarderNarasimhanLattice
end
end

-- Slopes/RankDegreeLattice.lean
section
noncomputable section
namespace GaussianFoundations
open Filter Topology

structure HarderNarasimhanLattice {α : Type*} [Lattice α] (P : α → Prop) (r d : α → ℝ) : Type where
  sup {x y} : P x → P y → P (x ⊔ y)
  inf {x y} : P x → P y → P (x ⊓ y)
  mono {x y} : P x → P y → x ≤ y → r x ≤ r y
  modular {x y} : P x → P y → r (x ⊔ y) + r (x ⊓ y) = r x + r y
  supermodular {x y} : P x → P y → d x + d y ≤ d (x ⊔ y) + d (x ⊓ y)
  torsion {x y} : P x → P y → x < y → r x = r y → d x < d y
  bounded {b} : P b → ∃ C, ∀ x, P x → x ≤ b → d x ≤ C

namespace HarderNarasimhanLattice
variable {α β γ : Type*} [Lattice α] [Lattice β] [Lattice γ] {P : α → Prop} {r d : α → ℝ} {a b c e x : α} {s t v w C : ℝ}

structure Pair (P : α → Prop) (a b : α) : Prop where
  left : P a
  right : P b
  le : a ≤ b

theorem Pair.refl (h : P a) : Pair P a a := ⟨h, h, le_rfl⟩
theorem Pair.trans (h : Pair P a b) (h' : Pair P b c) : Pair P a c := ⟨h.1, h'.2, h.3.trans h'.3⟩

def h0 (_ : HarderNarasimhanLattice P r d) (a b : α) (w : ℝ) : ℝ := sSup ((fun x => d x - d a + w * (r x - r a)) '' {x | P x ∧ a ≤ x ∧ x ≤ b})

def h1 (S : HarderNarasimhanLattice P r d) (a b : α) (w : ℝ) : ℝ := S.h0 a b w - (d b - d a + w * (r b - r a))

def Le (_ : HarderNarasimhanLattice P r d) (a b : α) (t : ℝ) : Prop := ∀ x, P x → a ≤ x → x ≤ b → d x - d a ≤ t * (r x - r a)

def QuotientSlopesGe (_ : HarderNarasimhanLattice P r d) (a b : α) (t : ℝ) : Prop := ∀ x, P x → a ≤ x → x ≤ b → t * (r b - r x) ≤ d b - d x

variable (S : HarderNarasimhanLattice P r d)
include S

theorem pair_sup (h : Pair P a b) (h' : Pair P c e) : Pair P (a ⊔ c) (b ⊔ e) := ⟨S.sup h.1 h'.1, S.sup h.2 h'.2, sup_le_sup h.3 h'.3⟩
theorem pair_inf (h : Pair P a b) (h' : Pair P c e) : Pair P (a ⊓ c) (b ⊓ e) := ⟨S.inf h.1 h'.1, S.inf h.2 h'.2, inf_le_inf h.3 h'.3⟩
theorem rank_nonneg (h : Pair P a b) : 0 ≤ r b - r a := sub_nonneg.2 (S.mono h.1 h.2 h.3)

theorem eq_of_le (h : Pair P a b) (hr : r b ≤ r a) (hd : d b ≤ d a) : a = b :=
  h.3.eq_of_not_lt fun l => (S.torsion h.1 h.2 l (hr.antisymm' (S.mono h.1 h.2 h.3))).not_ge hd

theorem length_nonneg (h : Pair P a b) (hr : r b ≤ r a) : d a ≤ d b := le_of_not_gt fun l => l.ne (by rw [S.eq_of_le h hr l.le])

theorem h0_sub_h1 (a b : α) (w : ℝ) : S.h0 a b w - S.h1 a b w = d b - d a + w * (r b - r a) := sub_sub_cancel ..

theorem le_h0 (h : Pair P a b) (hx : P x) (l : a ≤ x) (l' : x ≤ b) (w : ℝ) : d x - d a + w * (r x - r a) ≤ S.h0 a b w := by
  obtain ⟨C, hC⟩ := S.bounded h.2
  refine le_csSup ⟨C - d a + |w| * (r b - r a), ?_⟩ ⟨x, ⟨hx, l, l'⟩, rfl⟩
  rintro _ ⟨y, ⟨hy, l, l'⟩, rfl⟩
  nlinarith [hC y hy l', S.mono h.1 hy l, S.mono hy h.2 l', le_abs_self w, abs_nonneg w]

theorem h0_le (h : Pair P a b) (H : ∀ x, P x → a ≤ x → x ≤ b → d x - d a + w * (r x - r a) ≤ C) : S.h0 a b w ≤ C :=
  csSup_le ⟨_, a, ⟨h.1, le_rfl, h.3⟩, rfl⟩ <| by rintro _ ⟨y, ⟨hy, l, l'⟩, rfl⟩; exact H y hy l l'

theorem le_h1 (h : Pair P a b) (hx : P x) (l : a ≤ x) (l' : x ≤ b) (w : ℝ) : d x - d b - w * (r b - r x) ≤ S.h1 a b w := by
  unfold h1; linarith [S.le_h0 h hx l l' w]

theorem h1_le (h : Pair P a b) (H : ∀ x, P x → a ≤ x → x ≤ b → d x - d b - w * (r b - r x) ≤ C) : S.h1 a b w ≤ C :=
  sub_le_iff_le_add.2 (S.h0_le h fun x hx l l' => by linarith [H x hx l l'])

theorem h0_nonneg (h : Pair P a b) (w : ℝ) : 0 ≤ S.h0 a b w := by simpa using S.le_h0 h h.1 le_rfl h.3 w
theorem h1_nonneg (h : Pair P a b) (w : ℝ) : 0 ≤ S.h1 a b w := sub_nonneg.2 (S.le_h0 h h.2 h.3 le_rfl w)

theorem h0_self (h : P a) (w : ℝ) : S.h0 a a w = 0 :=
  (S.h0_nonneg (.refl h) w).antisymm' (S.h0_le (.refl h) fun x _ l l' => by simp [l.antisymm l'])
theorem h1_self (h : P a) (w : ℝ) : S.h1 a a w = 0 := by simp [h1, S.h0_self h]

theorem h0_mono (h : Pair P a b) : Monotone (S.h0 a b) := fun v w hw =>
  S.h0_le h fun x hx l l' => by nlinarith [S.le_h0 h hx l l' w, S.mono h.1 hx l]

theorem h1_anti (h : Pair P a b) : Antitone (S.h1 a b) := fun v w hw =>
  S.h1_le h fun x hx l l' => by nlinarith [S.le_h1 h hx l l' v, S.mono hx h.2 l']

theorem h0_le_add (h : Pair P a b) (l : v ≤ w) : S.h0 a b w ≤ S.h0 a b v + (w - v) * (r b - r a) := by
  have := S.h1_anti h l
  unfold h1 at this; linarith

theorem abs_h0_sub_le (h : Pair P a b) (v w : ℝ) : |S.h0 a b v - S.h0 a b w| ≤ (r b - r a) * |v - w| := by
  wlog l : w ≤ v generalizing v w
  · simpa only [abs_sub_comm] using this w v (le_of_not_ge l)
  rw [abs_of_nonneg (sub_nonneg.2 l), abs_of_nonneg (sub_nonneg.2 (S.h0_mono h l))]; linarith [S.h0_le_add h l]

theorem continuous_h0 (h : Pair P a b) : Continuous (S.h0 a b) := (LipschitzWith.of_dist_le' (S.abs_h0_sub_le h)).continuous
theorem continuous_h1 (h : Pair P a b) : Continuous (S.h1 a b) := (S.continuous_h0 h).sub (by fun_prop)

theorem h0_sub_le (h : Pair P a b) (h' : Pair P b c) (w : ℝ) : S.h0 a b w ≤ S.h0 a c w :=
  S.h0_le h fun _ hx l l' => S.le_h0 (h.trans h') hx l (l'.trans h'.3) w

theorem h1_quot_le (h : Pair P a b) (h' : Pair P b c) (w : ℝ) : S.h1 b c w ≤ S.h1 a c w :=
  S.h1_le h' fun _ hx l l' => S.le_h1 (h.trans h') hx (h.3.trans l) l' w

theorem h0_sub_le_add (h : Pair P a b) (h' : Pair P b c) (l : -w ≤ t) : S.h0 a b w ≤ (w + t) * (r b - r a) + S.h0 a c (-t) := by
  linarith [S.h0_le_add h (neg_le.1 l), S.h0_sub_le h h' (-t)]

theorem h0_subadd (h : Pair P a b) (h' : Pair P b c) (w : ℝ) : S.h0 a c w ≤ S.h0 a b w + S.h0 b c w :=
  S.h0_le (h.trans h') fun x hx l l' => by
    linear_combination S.le_h0 h (S.inf hx h.2) (le_inf l h.3) inf_le_right w + S.le_h0 h' (S.sup hx h.2) le_sup_right (sup_le l' h'.3) w +
      S.supermodular hx h.2 - w * S.modular hx h.2

theorem h1_subadd (h : Pair P a b) (h' : Pair P b c) (w : ℝ) : S.h1 a c w ≤ S.h1 a b w + S.h1 b c w := by
  unfold h1; linarith [S.h0_subadd h h' w]

theorem le_iff (h : Pair P a b) : S.Le a b t ↔ S.h0 a b (-t) ≤ 0 :=
  ⟨fun H => S.h0_le h fun x hx l l' => by linarith [H x hx l l'], fun H x hx l l' => by linarith [S.le_h0 h hx l l' (-t)]⟩

theorem ge_iff (h : Pair P a b) : S.QuotientSlopesGe a b t ↔ S.h1 a b (-t) ≤ 0 :=
  ⟨fun H => S.h1_le h fun x hx l l' => by linarith [H x hx l l'], fun H x hx l l' => by linarith [S.le_h1 h hx l l' (-t)]⟩

variable {P' : β → Prop} {r' d' : β → ℝ} (T : HarderNarasimhanLattice P' r' d') {f : α → β} {g : β → α} {a' b' : β}

structure Mor (S : HarderNarasimhanLattice P r d) (T : HarderNarasimhanLattice P' r' d') (f : α → β) (g : β → α) : Prop where
  gc : GaloisConnection f g
  image {x : α} : P x → P' (f x)
  preimage {x : α} {z : β} : P x → P' z → P (x ⊓ g z)
  rank {x : α} {z : β} : P x → P' z → r (x ⊓ g z) + r' (f x ⊔ z) = r x + r' z
  degree {x : α} {z : β} : P x → P' z → d x + d' z ≤ d (x ⊓ g z) + d' (f x ⊔ z)

theorem mor_id : Mor S S (fun x => x) fun x => x :=
  ⟨.id, id, S.inf, fun h h' => by linarith [S.modular h h'], fun h h' => by linarith [S.supermodular h h']⟩

namespace Mor
variable {S T} (m : Mor S T f g) (h : Pair P a b) (h' : Pair P' a' b')
include m h h'

theorem h0_le (hb : f b ≤ b') (ha : b ⊓ g a' = a) (w : ℝ) : S.h0 a b w ≤ T.h0 a' b' w :=
  S.h0_le h fun x hx l l' => by
    have e : x ⊓ g a' = a := by order
    have h1 := m.rank hx h'.1
    have h2 := m.degree hx h'.1
    rw [e] at h1 h2
    linear_combination T.le_h0 h' (T.sup (m.image hx) h'.1) le_sup_right (sup_le ((m.gc.monotone_l l').trans hb) h'.3) w + h2 - w * h1

theorem h1_le (ha : f a ≤ a') (hb : f b ⊔ a' = b') (w : ℝ) : T.h1 a' b' w ≤ S.h1 a b w :=
  T.h1_le h' fun z hz l l' => by
    have e : f b ⊔ z = b' := by order
    have h1 := m.rank h.2 hz
    have h2 := m.degree h.2 hz
    rw [e] at h1 h2
    linear_combination S.le_h1 h (m.preimage h.2 hz) (le_inf h.3 (m.gc.le_u (ha.trans l))) inf_le_left w + h2 - w * h1

theorem h0_eq (ha : f a ≤ a') (hb : f b ⊔ a' = b') (hr : r' b' - r' a' = r b - r a) (hd : d' b' - d' a' ≤ d b - d a)
    (inj : b ⊓ g a' = a) (w : ℝ) : T.h0 a' b' w = S.h0 a b w := by
  refine (m.h0_le h h' (hb ▸ le_sup_left) inj w).antisymm' ?_
  have := m.h1_le h h' ha hb w
  rw [h1, h1, hr] at this; linarith

theorem le (hb : f b ≤ b') (ha : b ⊓ g a' = a) (H : T.Le a' b' t) : S.Le a b t :=
  (S.le_iff h).2 ((m.h0_le h h' hb ha _).trans ((T.le_iff h').1 H))

theorem ge (ha : f a ≤ a') (hb : f b ⊔ a' = b') (H : S.QuotientSlopesGe a b t) : T.QuotientSlopesGe a' b' t :=
  (T.ge_iff h').2 ((m.h1_le h h' ha hb _).trans ((S.ge_iff h).1 H))

end Mor

theorem h0_inf_le (h : Pair P a b) (hx : P x) (w : ℝ) : S.h0 (a ⊓ x) (b ⊓ x) w ≤ S.h0 a b w :=
  S.mor_id.h0_le (S.pair_inf h (.refl hx)) h inf_le_left (by have := h.3; order) w

theorem h1_sup_le (h : Pair P a b) (hx : P x) (w : ℝ) : S.h1 (a ⊔ x) (b ⊔ x) w ≤ S.h1 a b w :=
  S.mor_id.h1_le h (S.pair_sup h (.refl hx)) le_sup_left (by have := h.3; order) w

theorem h0_inf_inf (h : Pair P a b) (h' : Pair P c e) (w : ℝ) : S.h0 (a ⊓ c) (b ⊓ e) w ≤ S.h0 a b w + S.h0 c e w :=
  (S.h0_subadd (S.pair_inf h (.refl h'.1)) (S.pair_inf (.refl h.2) h') w).trans <| add_le_add (S.h0_inf_le h h'.1 w) (by simpa only [inf_comm b] using S.h0_inf_le h' h.2 w)

theorem h1_sup_sup (h : Pair P a b) (h' : Pair P c e) (w : ℝ) : S.h1 (a ⊔ c) (b ⊔ e) w ≤ S.h1 a b w + S.h1 c e w :=
  (S.h1_subadd (S.pair_sup h (.refl h'.1)) (S.pair_sup (.refl h.2) h') w).trans <| add_le_add (S.h1_sup_le h h'.1 w) (by simpa only [sup_comm b] using S.h1_sup_le h' h.2 w)

theorem le_self (a : α) (t : ℝ) : S.Le a a t := fun x _ l l' => by simp [l.antisymm l']
theorem ge_self (a : α) (t : ℝ) : S.QuotientSlopesGe a a t := fun x _ l l' => by simp [l.antisymm l']

theorem mul_h0_le (h : Pair P a b) (h' : Pair P' a' b') (hC : 0 ≤ C)
    (H : ∀ x, P x → a ≤ x → x ≤ b → ∃ z, P' z ∧ a' ≤ z ∧ z ≤ b' ∧ C * (d x - d a + w * (r x - r a)) ≤ d' z - d' a' + v * (r' z - r' a')) :
    C * S.h0 a b w ≤ T.h0 a' b' v := by
  obtain rfl | hC := hC.eq_or_lt
  · simpa using T.h0_nonneg h' v
  refine (le_div_iff₀' hC).1 (S.h0_le h fun x hx l l' => (le_div_iff₀' hC).2 ?_)
  obtain ⟨z, hz, k, k', e⟩ := H x hx l l'
  exact e.trans (T.le_h0 h' hz k k' v)

variable {S}

theorem Le.mono (H : S.Le a b s) (h : P a) (l : s ≤ t) : S.Le a b t := fun x hx k k' => by nlinarith [H x hx k k', S.mono h hx k]
theorem QuotientSlopesGe.mono (H : S.QuotientSlopesGe a b t) (h : P b) (l : s ≤ t) : S.QuotientSlopesGe a b s := fun x hx k k' => by nlinarith [H x hx k k', S.mono hx h k']
theorem Le.sub (H : S.Le a c t) (l : b ≤ c) : S.Le a b t := fun x hx k k' => H x hx k (k'.trans l)
theorem QuotientSlopesGe.quot (H : S.QuotientSlopesGe a c t) (l : a ≤ b) : S.QuotientSlopesGe b c t := fun x hx k k' => H x hx (l.trans k) k'

theorem Le.trans (H : S.Le a b t) (H' : S.Le b c t) (h : Pair P a b) (h' : Pair P b c) : S.Le a c t :=
  (S.le_iff (h.trans h')).2 ((S.h0_subadd h h' _).trans (add_nonpos ((S.le_iff h).1 H) ((S.le_iff h').1 H')))
theorem QuotientSlopesGe.trans (H : S.QuotientSlopesGe a b t) (H' : S.QuotientSlopesGe b c t) (h : Pair P a b) (h' : Pair P b c) : S.QuotientSlopesGe a c t :=
  (S.ge_iff (h.trans h')).2 ((S.h1_subadd h h' _).trans (add_nonpos ((S.ge_iff h).1 H) ((S.ge_iff h').1 H')))
theorem Le.inf (H : S.Le a b t) (H' : S.Le c e t) (h : Pair P a b) (h' : Pair P c e) : S.Le (a ⊓ c) (b ⊓ e) t :=
  (S.le_iff (S.pair_inf h h')).2 ((S.h0_inf_inf h h' _).trans (add_nonpos ((S.le_iff h).1 H) ((S.le_iff h').1 H')))
theorem QuotientSlopesGe.sup (H : S.QuotientSlopesGe a b t) (H' : S.QuotientSlopesGe c e t) (h : Pair P a b) (h' : Pair P c e) : S.QuotientSlopesGe (a ⊔ c) (b ⊔ e) t :=
  (S.ge_iff (S.pair_sup h h')).2 ((S.h1_sup_sup h h' _).trans (add_nonpos ((S.ge_iff h).1 H) ((S.ge_iff h').1 H')))

theorem Le.h0_eq (H : S.Le a b t) (h : Pair P a b) (l : t + w ≤ 0) : S.h0 a b w = 0 :=
  (S.h0_nonneg h w).antisymm' ((S.h0_mono h (by linarith)).trans ((S.le_iff h).1 H))
theorem QuotientSlopesGe.h1_eq (H : S.QuotientSlopesGe a b t) (h : Pair P a b) (l : 0 ≤ t + w) : S.h1 a b w = 0 :=
  (S.h1_nonneg h w).antisymm' ((S.h1_anti h (by linarith)).trans ((S.ge_iff h).1 H))
theorem QuotientSlopesGe.h0_eq (H : S.QuotientSlopesGe a b t) (h : Pair P a b) (l : 0 ≤ t + w) : S.h0 a b w = d b - d a + w * (r b - r a) :=
  sub_eq_zero.1 (H.h1_eq h l)

theorem Le.h0_le (H : S.Le a b t) (h : Pair P a b) (w : ℝ) : S.h0 a b w ≤ max (t + w) 0 * (r b - r a) := by
  obtain l | l := le_total (t + w) 0
  · simp [H.h0_eq h l, l]
  · rw [max_eq_left l]; linarith [S.h0_le_add h (show -t ≤ w by linarith), (S.le_iff h).1 H]

end HarderNarasimhanLattice
end GaussianFoundations
end
end

-- Slopes/HarderNarasimhanSteps.lean
section
noncomputable section
namespace GaussianFoundations.HarderNarasimhanLattice
open Filter Topology MeasureTheory Set
variable {α β : Type*} [Lattice α] [Lattice β] {P : α → Prop} {r d : α → ℝ} {a b c x : α} {s t w : ℝ}

class IsComplete (S : HarderNarasimhanLattice P r d) : Prop where
  out {a b : α} {x : ℕ → α} {c : ℕ → ℝ} {ρ δ : ℝ} : Pair P a b → (∀ n, P (x n) ∧ a ≤ x n ∧ x n ≤ b) →
    Tendsto (fun p : ℕ × ℕ => r (x p.1 ⊔ x p.2)) atTop (𝓝 ρ) → Tendsto c atTop (𝓝 δ) → (∀ n, c n ≤ d (x n)) →
      ∃ y, P y ∧ a ≤ y ∧ y ≤ b ∧ r y = ρ ∧ δ ≤ d y

def ofRank [OrderBot α] [RankLattice α] (h : ∀ {x y}, P x → P y → P (x ⊔ y) ∧ P (x ⊓ y) ∧ d x + d y ≤ d (x ⊔ y) + d (x ⊓ y))
    (bdd : ∃ C, ∀ x, P x → d x ≤ C) : HarderNarasimhanLattice P rk d :=
  ⟨fun a b => (h a b).1, fun a b => (h a b).2.1, fun _ _ => rk_mono, fun _ _ => rk_sup_add_inf .., fun a b => (h a b).2.2,
    fun _ _ l e => ((rk_strictMono l).ne e).elim, fun _ => bdd.imp fun _ h x p _ => h x p⟩

private theorem tfst : Tendsto (Prod.fst : ℕ × ℕ → ℕ) atTop atTop := prod_atTop_atTop_eq (α := ℕ) (β := ℕ) ▸ tendsto_fst
private theorem tsnd : Tendsto (Prod.snd : ℕ × ℕ → ℕ) atTop atTop := prod_atTop_atTop_eq (α := ℕ) (β := ℕ) ▸ tendsto_snd

theorem isComplete_of_closed [OrderBot α] [RankLattice α] [CompleteSpace α] (S : HarderNarasimhanLattice P rk d) (cl : ∀ c, IsClosed {x | P x ∧ c ≤ d x}) :
    S.IsComplete := by
  refine ⟨fun {a b x c ρ δ} _ hx hρ hc hd => ?_⟩
  have t : Tendsto (fun n => rk (x n)) atTop (𝓝 ρ) := by simpa [Function.comp_def] using hρ.comp tendsto_atTop_diagonal
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete (u := x) <| cauchySeq_iff_tendsto_dist_atTop_0.2 <| by
    simpa [dist_eq_excess_add_excess, exc, sup_comm] using (hρ.sub (t.comp tsnd)).add (hρ.sub (t.comp tfst))
  have H e (l : e < δ) : P y ∧ e ≤ d y := (cl e).mem_of_tendsto hy ((hc.eventually_const_le l).mono fun n h => ⟨(hx n).1, h.trans (hd n)⟩)
  exact ⟨y, (H _ (sub_one_lt δ)).1, ge_of_tendsto' hy fun n => (hx n).2.1, le_of_tendsto' hy fun n => (hx n).2.2,
    tendsto_nhds_unique ((continuous_rk.tendsto y).comp hy) t, le_of_forall_lt_imp_le_of_dense fun e l => (H e l).2⟩

variable (S : HarderNarasimhanLattice P r d)

def Saturated (_ : HarderNarasimhanLattice P r d) (a b : α) : Prop := ∀ x, P x → a ≤ x → x ≤ b → r x = r a → x = a

theorem saturated [OrderBot α] [RankLattice α] (S : HarderNarasimhanLattice P rk d) (a b : α) : S.Saturated a b := fun _ _ l _ e => (eq_of_le_of_rk_le l e.le).symm

def Best (a b : α) (t : ℝ) : Set α := {x | P x ∧ a ≤ x ∧ x ≤ b ∧ S.h0 a b (-t) ≤ d x - d a - t * (r x - r a)}

open Classical in
def step (a b : α) (t : ℝ) : α := if h : ∃ x, IsGreatest (S.Best a b t) x then h.choose else a

open Classical in
def law (a b : α) : Measure ℝ :=
  if h : ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ ∀ t, μ.real (Ici t) = r (S.step a b t) - r a then h.choose else 0

instance : IsFiniteMeasure (S.law a b) := by unfold law; split_ifs with h; exacts [h.choose_spec.1, inferInstance]

variable [S.IsComplete] (h : Pair P a b)
include h

private theorem step_spec (t : ℝ) : IsGreatest (S.Best a b t) (S.step a b t) ∧
    ∀ ρ > r (S.step a b t), ∃ ε > 0, ∀ x, P x → a ≤ x → x ≤ b → S.h0 a b (-t) - ε ≤ d x - d a - t * (r x - r a) → r x < ρ := by
  let A := {ρ | ∃ ε > 0, ∀ x, P x → a ≤ x → x ≤ b → S.h0 a b (-t) - ε ≤ d x - d a - t * (r x - r a) → r x < ρ}
  have bdd : BddBelow A := ⟨r a, fun ρ ⟨ε, hε, H⟩ => le_of_not_gt fun l => (sub_lt_self (S.h0 a b (-t)) hε).not_ge <|
    S.h0_le h fun x hx k k' => le_of_not_gt fun _ => by linarith [H x hx k k' (by linarith), S.mono h.1 hx k]⟩
  have up ρ (l : sInf A < ρ) : ρ ∈ A := by
    obtain ⟨σ, ⟨ε, hε, H⟩, l⟩ := exists_lt_of_csInf_lt (s := A) ⟨r b + 1, 1, one_pos, fun x hx _ k _ => by linarith [S.mono hx h.2 k]⟩ l
    exact ⟨ε, hε, fun x a b c d => (H x a b c d).trans l⟩
  obtain ⟨e, -, pos, te⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have ex n : ∃ x, (P x ∧ a ≤ x ∧ x ≤ b) ∧ S.h0 a b (-t) - e n ≤ d x - d a - t * (r x - r a) ∧ sInf A - e n ≤ r x := by
    by_contra! H
    exact notMem_of_lt_csInf (sub_lt_self _ (pos n)) bdd ⟨_, pos n, fun x a b c => H x ⟨a, b, c⟩⟩
  choose x hx hd hr using ex
  have T : Tendsto (fun p : ℕ × ℕ => r (x p.1 ⊔ x p.2)) atTop (𝓝 (sInf A)) := by
    refine tendsto_order.2 ⟨fun ρ l => ?_, fun ρ l => ?_⟩
    · filter_upwards [(te.comp tfst).eventually_lt_const (sub_pos.2 l)] with p (_ : e p.1 < _)
      linarith [hr p.1, S.mono (hx p.1).1 (S.sup (hx p.1).1 (hx p.2).1) le_sup_left]
    obtain ⟨ε, hε, H⟩ := up ρ l
    filter_upwards [((te.comp tfst).add (te.comp tsnd)).eventually_lt_const (u := ε) (by simpa)] with ⟨m, n⟩ (l : e m + e n < _)
    refine H _ (S.sup (hx m).1 (hx n).1) (le_sup_of_le_left (hx m).2.1) (sup_le (hx m).2.2 (hx n).2.2) ?_
    linear_combination l.le + hd m + hd n + S.supermodular (hx m).1 (hx n).1 + t * S.modular (hx m).1 (hx n).1 +
      S.le_h0 h (S.inf (hx m).1 (hx n).1) (le_inf (hx m).2.1 (hx n).2.1) (inf_le_of_left_le (hx m).2.2) (-t)
  have T' : Tendsto (fun n => r (x n)) atTop (𝓝 (sInf A)) := by simpa [Function.comp_def] using T.comp tendsto_atTop_diagonal
  obtain ⟨y, hy, k, k', ry, dy⟩ := IsComplete.out (S := S) h hx T
    (((te.const_sub (S.h0 a b (-t))).add_const (d a)).add ((T'.sub_const (r a)).const_mul t)) fun n => by linarith [hd n]
  rw [← ry] at dy up
  have G : IsGreatest (S.Best a b t) y := by
    refine ⟨⟨hy, k, k', by linarith⟩, fun z ⟨hz, l, l', dz⟩ => ?_⟩
    have p := S.sup hz hy
    have : r (z ⊔ y) = r y := (S.mono hy p le_sup_right).antisymm' <| le_of_forall_gt fun ρ hρ => by
      obtain ⟨ε, hε, H⟩ := up ρ hρ
      refine H _ p (le_sup_of_le_left l) (sup_le l' k') ?_
      linear_combination hε.le + dy + dz + S.supermodular hz hy + t * S.modular hz hy +
        S.le_h0 h (S.inf hz hy) (le_inf l k) (inf_le_of_left_le l') (-t)
    refine sup_eq_right.1 (S.eq_of_le ⟨hy, p, le_sup_right⟩ this.le ?_).symm
    linear_combination S.le_h0 h p (le_sup_of_le_left l) (sup_le l' k') (-t) + dy + t * this
  have E : ∃ x, IsGreatest (S.Best a b t) x := ⟨y, G⟩
  rw [step, dite_eq_left E, E.choose_spec.unique G]; exact ⟨G, up⟩

theorem step_mem (t : ℝ) : P (S.step a b t) := (S.step_spec h t).1.1.1
theorem le_step (t : ℝ) : a ≤ S.step a b t := (S.step_spec h t).1.1.2.1
theorem step_le (t : ℝ) : S.step a b t ≤ b := (S.step_spec h t).1.1.2.2.1
theorem pair_step (t : ℝ) : Pair P a (S.step a b t) := ⟨h.1, S.step_mem h t, S.le_step h t⟩
theorem step_pair (t : ℝ) : Pair P (S.step a b t) b := ⟨S.step_mem h t, h.2, S.step_le h t⟩

theorem h0_step (t : ℝ) : S.h0 a b (-t) = d (S.step a b t) - d a - t * (r (S.step a b t) - r a) :=
  (S.step_spec h t).1.1.2.2.2.antisymm (by linarith [S.le_h0 h (S.step_mem h t) (S.le_step h t) (S.step_le h t) (-t)])

theorem h1_step (t : ℝ) : S.h1 a b (-t) = d (S.step a b t) - d b + t * (r b - r (S.step a b t)) := by rw [h1, S.h0_step h]; ring

theorem le_step_of_max (hx : P x) (l : a ≤ x) (l' : x ≤ b) (H : S.h0 a b (-t) ≤ d x - d a - t * (r x - r a)) : x ≤ S.step a b t :=
  (S.step_spec h t).1.2 ⟨hx, l, l', H⟩

theorem ge_step (t : ℝ) : S.QuotientSlopesGe a (S.step a b t) t := fun x hx l l' => by
  linarith [S.h0_step h t, S.le_h0 h hx l (l'.trans (S.step_le h t)) (-t)]

theorem le_quot_step (t : ℝ) : S.Le (S.step a b t) b t := fun x hx l l' => by
  linarith [S.h0_step h t, S.le_h0 h hx ((S.le_step h t).trans l) l' (-t)]

variable {S} in
theorem QuotientSlopesGe.le_step (H : S.QuotientSlopesGe c x t) (hx : Pair P c x) (l : c ≤ S.step a b t) (l' : x ≤ b) : x ≤ S.step a b t := by
  have p := S.step_mem h t
  refine le_sup_left.trans (S.le_step_of_max h (S.sup hx.2 p) (le_sup_of_le_right (S.le_step h t)) (sup_le l' (S.step_le h t)) ?_)
  linear_combination S.h0_step h t + H _ (S.inf hx.2 p) (le_inf hx.3 l) inf_le_left + S.supermodular hx.2 p + t * S.modular hx.2 p

theorem step_anti : Antitone (S.step a b) := fun s t l =>
  ((S.ge_step h t).mono (S.step_mem h t) l).le_step h (S.pair_step h t) (S.le_step h s) (S.step_le h t)

theorem pair_steps (l : t ≤ s) : Pair P (S.step a b s) (S.step a b t) := ⟨S.step_mem h s, S.step_mem h t, S.step_anti h l⟩

theorem step_eq_right : S.step a b t = b ↔ S.QuotientSlopesGe a b t :=
  ⟨fun e => e ▸ S.ge_step h t, fun H => (S.step_le h t).antisymm (H.le_step h h (S.le_step h t) le_rfl)⟩

theorem step_eq_left (H : S.Le a b s) (l : s < t) : S.step a b t = a := by
  have p := S.pair_step h t
  have h1 := H _ p.2 p.3 (S.step_le h t)
  have e : r (S.step a b t) = r a := by nlinarith [S.ge_step h t a h.1 le_rfl p.3, S.rank_nonneg p]
  exact (S.eq_of_le p e.le (by simpa [e] using h1)).symm

theorem Mor.step {S : HarderNarasimhanLattice P r d} [S.IsComplete] {P' : β → Prop} {r' d' : β → ℝ} {T : HarderNarasimhanLattice P' r' d'} [T.IsComplete] {f g} {a' b' : β}
    (m : Mor S T f g) (h' : Pair P' a' b') (ha : f a ≤ a') (hb : f b ≤ b') (t : ℝ) : f (S.step a b t) ≤ T.step a' b' t := by
  have p := S.pair_step h t
  have q : Pair P' (f a) (f (S.step a b t)) := ⟨m.image p.1, m.image p.2, m.gc.monotone_l p.3⟩
  exact (m.ge p q le_rfl (sup_eq_left.2 q.3) (S.ge_step h t)).le_step h' q (ha.trans (T.le_step h' t)) ((m.gc.monotone_l (S.step_le h t)).trans hb)

theorem step_of_between {a' b'} (h' : Pair P a' b') (ha : a ≤ a') (hb : b' ≤ b) (l : a' ≤ S.step a b t) (l' : S.step a b t ≤ b') :
    S.step a' b' t = S.step a b t :=
  ((S.ge_step h' t).le_step h (S.pair_step h' t) l ((S.step_le h' t).trans hb)).antisymm
    (((S.ge_step h t).quot ha).le_step h' ⟨h'.1, S.step_mem h t, l⟩ (S.le_step h' t) l')

theorem step_sub_step (s t : ℝ) : S.step a (S.step a b s) t = S.step a b (max s t) := by
  obtain l | l := le_total s t
  · rw [max_eq_right l]; exact S.step_of_between h (S.pair_step h s) le_rfl (S.step_le h s) (S.le_step h t) (S.step_anti h l)
  · rw [max_eq_left l, S.step_eq_right (S.pair_step h s)]; exact (S.ge_step h s).mono (S.step_mem h s) l

theorem step_quot_step (s t : ℝ) : S.step (S.step a b s) b t = S.step a b (min s t) := by
  obtain l | l := le_or_gt t s
  · rw [min_eq_right l]; exact S.step_of_between h (S.step_pair h s) (S.le_step h s) le_rfl (S.step_anti h l) (S.step_le h t)
  · rw [min_eq_left l.le]; exact S.step_eq_left (S.step_pair h s) (S.le_quot_step h s) l

theorem exists_subgradient : HasSubgradient (S.h0 a b) fun w => r (S.step a b (-w)) - r a := fun w v => by
  have := S.h0_step h (-w)
  rw [neg_neg] at this; linarith [S.le_h0 h (S.step_mem h (-w)) (S.le_step h _) (S.step_le h _) v]

theorem h0_sub_h0 (v w : ℝ) : S.h0 a b w - S.h0 a b v = ∫ u in v..w, r (S.step a b (-u)) - r a := ((S.exists_subgradient h).integral v w).symm

theorem mul_step_le (t w : ℝ) : (t + w) * (r (S.step a b t) - r a) ≤ S.h0 a b w := by
  have := S.exists_subgradient h (-t) w
  simp only [neg_neg] at this; linarith [S.h0_nonneg h (-t)]

theorem mul_quot_step_le (t w : ℝ) : (-t - w) * (r b - r (S.step a b t)) ≤ S.h1 a b w := by
  linarith [S.le_h1 h (S.step_mem h t) (S.le_step h t) (S.step_le h t) w, S.le_quot_step h t b h.2 (S.step_le h t) le_rfl]

theorem tendsto_step_atTop : Tendsto (fun t => r (S.step a b t)) atTop (𝓝 (r a)) :=
  tendsto_sub_nhds_zero_iff.1 <| squeeze_zero' (.of_forall fun t => S.rank_nonneg (S.pair_step h t))
    ((eventually_gt_atTop 0).mono fun t l => (le_div_iff₀' l).2 (by simpa using S.mul_step_le h t 0)) (tendsto_id.const_div_atTop (S.h0 a b 0))

theorem tendsto_step_atBot : Tendsto (fun t => r (S.step a b t)) atBot (𝓝 (r b)) := by
  simpa using (squeeze_zero' (.of_forall fun t => S.rank_nonneg (S.step_pair h t))
    ((eventually_lt_atBot 0).mono fun t l => (le_div_iff₀' (neg_pos.2 l)).2 (by simpa using S.mul_quot_step_le h t 0))
    (tendsto_neg_atBot_atTop.const_div_atTop (S.h1 a b 0))).const_sub (r b)

theorem tendsto_step (t : ℝ) : Tendsto (fun s => r (S.step a b s)) (𝓝[≤] t) (𝓝 (r (S.step a b t))) := by
  refine tendsto_order.2 ⟨fun ρ l => eventually_nhdsWithin_of_forall fun s hs => ?_, fun ρ l => ?_⟩
  · linarith [S.rank_nonneg (S.pair_steps h hs)]
  obtain ⟨ε, hε, H⟩ := (S.step_spec h t).2 ρ l
  have : Tendsto (fun s => (t - s) * (r b - r a)) (𝓝[≤] t) (𝓝 0) := (Continuous.tendsto' (by fun_prop) t _ (by simp)).mono_left nhdsWithin_le_nhds
  filter_upwards [this.eventually_lt_const hε, self_mem_nhdsWithin] with s h1 (h2 : s ≤ t)
  refine H _ (S.step_mem h s) (S.le_step h s) (S.step_le h s) ?_
  nlinarith [S.h0_step h s, S.h0_mono h (neg_le_neg h2), S.rank_nonneg (S.step_pair h s)]

private theorem exists_end {u : ℕ → ℝ} {l : Filter ℝ} {ρ δ : ℝ} (hu : Tendsto u atTop l) (hρ : Tendsto (fun t => r (S.step a b t)) l (𝓝 ρ))
    (hd : ∀ n, δ ≤ d (S.step a b (u n))) : ∃ y, P y ∧ a ≤ y ∧ y ≤ b ∧ r y = ρ ∧ δ ≤ d y := by
  refine IsComplete.out (S := S) h (fun n => ⟨S.step_mem h (u n), S.le_step h _, S.step_le h _⟩) ?_ tendsto_const_nhds hd
  simp only [← (S.step_anti h).map_inf]
  exact hρ.comp (by simpa only [min_def, Function.comp_def] using (hu.comp tfst).if' (hu.comp tsnd))

theorem tendsto_h1 : Tendsto (S.h1 a b) atTop (𝓝 0) := by
  refine tendsto_atTop_isGLB (S.h1_anti h) ⟨forall_mem_range.2 (S.h1_nonneg h), fun e he => ?_⟩
  obtain ⟨y, hy, -, l, ry, dy⟩ := S.exists_end h (u := fun n => -n) (δ := d b + e) (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
    (S.tendsto_step_atBot h) fun n => by
      nlinarith [he ⟨- -n, rfl⟩, S.h1_step h (-n), S.rank_nonneg (S.step_pair h (-n)), n.cast_nonneg (α := ℝ)]
  linarith [S.length_nonneg ⟨hy, h.2, l⟩ ry.ge]

theorem tendsto_h0 (sat : S.Saturated a b) : Tendsto (S.h0 a b) atBot (𝓝 0) := by
  refine tendsto_atBot_isGLB (S.h0_mono h) ⟨forall_mem_range.2 (S.h0_nonneg h), fun e he => ?_⟩
  obtain ⟨y, hy, l, l', ry, dy⟩ := S.exists_end h (δ := d a + e) tendsto_natCast_atTop_atTop (S.tendsto_step_atTop h) fun n => by
    nlinarith [he ⟨-n, rfl⟩, S.h0_step h n, S.rank_nonneg (S.pair_step h n), n.cast_nonneg (α := ℝ)]
  rw [sat y hy l l' ry] at dy; linarith

theorem law_Ici (t : ℝ) : (S.law a b).real (Ici t) = r (S.step a b t) - r a := by
  suffices E : ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ ∀ t, μ.real (Ici t) = r (S.step a b t) - r a by
    rw [law, dite_eq_left E]; exact E.choose_spec.2 t
  let F : StieltjesFunction ℝ := ⟨fun w => r (S.step a b (-w)), fun _ _ l => sub_nonneg.1 (S.rank_nonneg (S.pair_steps h (neg_le_neg l))),
    fun w => (S.tendsto_step h (-w)).comp tendsto_neg_nhdsGE⟩
  have t : Tendsto F atBot _ := (S.tendsto_step_atTop h).comp tendsto_neg_atBot_atTop
  have := F.isFiniteMeasure t ((S.tendsto_step_atBot h).comp tendsto_neg_atTop_atBot)
  refine ⟨F.measure.map (-·), inferInstance, fun s => ?_⟩
  rw [map_measureReal_apply measurable_neg measurableSet_Ici, show Neg.neg ⁻¹' Ici s = Iic (-s) by simp, measureReal_def, F.measure_Iic t]
  simpa [F] using S.rank_nonneg (S.pair_step h s)

theorem law_univ : (S.law a b).real univ = r b - r a := by
  refine tendsto_nhds_unique ?_ ((S.tendsto_step_atBot h).sub_const _)
  simp only [← S.law_Ici h]
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_Ici_atBot _)

theorem law_Iio (t : ℝ) : (S.law a b).real (Iio t) = r b - r (S.step a b t) := by
  rw [← compl_Ici, measureReal_compl measurableSet_Ici, S.law_univ h, S.law_Ici h]; ring

theorem law_Ico (l : t ≤ s) : (S.law a b).real (Ico t s) = r (S.step a b t) - r (S.step a b s) := by
  rw [← Ici_sdiff_Ici, measureReal_sdiff (Ici_subset_Ici.2 l) measurableSet_Ici, S.law_Ici h, S.law_Ici h]; ring

theorem law_step (s : ℝ) : S.law a (S.step a b s) = (S.law a b).restrict (Ici s) :=
  Measure.ext_of_Ici _ _ fun t => (measureReal_eq_measureReal_iff).1 <| by
    rw [S.law_Ici (S.pair_step h s), S.step_sub_step h, measureReal_restrict_apply measurableSet_Ici, Ici_inter_Ici, S.law_Ici h, max_comm]

theorem law_quot_step (s : ℝ) : S.law (S.step a b s) b = (S.law a b).restrict (Iio s) :=
  Measure.ext_of_Ici _ _ fun t => (measureReal_eq_measureReal_iff).1 <| by
    rw [S.law_Ici (S.step_pair h s), S.step_quot_step h, measureReal_restrict_apply measurableSet_Ici, ← S.law_Ico h (min_le_left ..)]
    congr 1; grind

variable (sat : S.Saturated a b)
include sat

private theorem law_spec : Integrable (fun x => x) (S.law a b) ∧ ∀ w, S.h0 a b w = ∫ x, max (x + w) 0 ∂S.law a b :=
  HasSubgradient.integrable_and_eq_integral_posPart_add (c := d b - d a) (by simpa only [S.law_Ici h] using S.exists_subgradient h) (S.tendsto_h0 h sat) (S.h0_nonneg h)
    (S.law_univ h ▸ S.le_h0 h h.2 h.3 le_rfl)

theorem integrable_law : Integrable (fun x => x) (S.law a b) := (S.law_spec h sat).1

theorem h0_eq_integral (w : ℝ) : S.h0 a b w = ∫ x, max (x + w) 0 ∂S.law a b := (S.law_spec h sat).2 w

private theorem h1_aux (w : ℝ) : ∫ x, max (-x - w) 0 ∂S.law a b = S.h1 a b w + (d b - d a - ∫ x, x ∂S.law a b) := by
  have i := S.integrable_law h sat
  simp only [show ∀ x, max (-x - w) 0 = max (x + w) 0 - (x + w) by grind]
  rw [integral_sub (integrable_posPart_add i w) (by exact i.add (integrable_const w)), integral_add i (integrable_const w), integral_const,
    S.law_univ h, ← S.h0_eq_integral h sat, h1, smul_eq_mul]; ring

theorem integral_law : ∫ x, x ∂S.law a b = d b - d a := by
  have e := (MeasurableEquiv.neg ℝ).measurableEmbedding
  have := (tendsto_integral_posPart_add (e.integrable_map_iff.2 (S.integrable_law h sat).neg)).comp tendsto_neg_atTop_atBot
  simp only [Function.comp_def, e.integral_map] at this
  simp only [MeasurableEquiv.neg_apply, ← sub_eq_add_neg, S.h1_aux h sat] at this
  linarith [tendsto_nhds_unique this ((S.tendsto_h1 h).add_const _)]

theorem h1_eq_integral (w : ℝ) : S.h1 a b w = ∫ x, max (-x - w) 0 ∂S.law a b := by simp [S.h1_aux h sat, S.integral_law h sat]

theorem law_eq {μ : Measure ℝ} [IsFiniteMeasure μ] (i : Integrable (fun x => x) μ) (H : ∀ w, S.h0 a b w = ∫ x, max (x + w) 0 ∂μ) :
    S.law a b = μ := measure_ext_of_integral_posPart_add (S.integrable_law h sat) i fun w => by rw [← H, S.h0_eq_integral h sat]

theorem le_iff_ae : S.Le a b t ↔ ∀ᵐ x ∂S.law a b, x ≤ t := by
  rw [S.le_iff h, (S.h0_nonneg h _).ge_iff_eq', S.h0_eq_integral h sat,
    integral_eq_zero_iff_of_nonneg (fun _ => by simp) (integrable_posPart_add (S.integrable_law h sat) _)]
  simp [EventuallyEq]

omit sat in
theorem ge_iff_ae (sat : S.Saturated a b) : S.QuotientSlopesGe a b t ↔ ∀ᵐ x ∂S.law a b, t ≤ x := by
  rw [S.ge_iff h, (S.h1_nonneg h _).ge_iff_eq', S.h1_eq_integral h sat,
    integral_eq_zero_iff_of_nonneg (fun _ => by simp) (by exact ((S.integrable_law h sat).neg.sub (integrable_const _)).pos_part)]
  simp [EventuallyEq]

end GaussianFoundations.HarderNarasimhanLattice
end
end

-- Slopes/StepsUnderIsomorphisms.lean
section
noncomputable section
namespace GaussianFoundations.HarderNarasimhanLattice
open Filter Topology MeasureTheory Set
variable {α β γ : Type*} [Lattice α] [Lattice β] [Lattice γ] {P : α → Prop} {r d : α → ℝ} {P' : β → Prop} {r' d' : β → ℝ}
  {a b x : α} {a' b' : β} {t w C : ℝ} (S : HarderNarasimhanLattice P r d) (T : HarderNarasimhanLattice P' r' d') {φ : α → β}

theorem eq_of_family [S.IsComplete] {z : ℝ → α} {F : ℝ → ℝ} (h : Pair P a b) (p : ∀ t, Pair P a (z t)) (l : ∀ t, z t ≤ b)
    (up : ∀ w, S.h0 a b w ≤ F w) (low : ∀ t, F (-t) ≤ d (z t) - d a - t * (r (z t) - r a))
    (c : ∀ t, Tendsto (fun s => r (z s)) (𝓝[≤] t) (𝓝 (r (z t)))) : (∀ w, S.h0 a b w = F w) ∧ ∀ t, S.step a b t = z t := by
  have k t := S.le_h0 h (p t).2 (p t).3 (l t)
  refine ⟨neg_surjective.forall.2 fun t => by linarith [up (-t), low t, k t (-t)], fun t => ?_⟩
  have q : Pair P (z t) (S.step a b t) := ⟨(p t).2, S.step_mem h t, S.le_step_of_max h (p t).2 (p t).3 (l t) ((up _).trans (low t))⟩
  have e : r (S.step a b t) = r (z t) := (S.mono q.1 q.2 q.3).antisymm' <|
    ge_of_tendsto ((c t).mono_left (nhdsWithin_mono _ Iio_subset_Iic_self)) <| eventually_nhdsWithin_of_forall fun s (hs : s < t) => by
      nlinarith [up (-s), low s, k s (-t), S.h0_step h t, S.le_h0 h q.2 (S.le_step h t) (S.step_le h t) (-s)]
  exact (S.eq_of_le q e.le (by linear_combination up (-t) + low t - S.h0_step h t + t * e)).symm

structure Alike (S : HarderNarasimhanLattice P r d) (T : HarderNarasimhanLattice P' r' d') (a b : α) (a' b' : β) (C : ℝ) : Prop where
  source : Pair P a b
  target : Pair P' a' b'
  nonneg : 0 ≤ C
  rank_eq : r' b' - r' a' = C * (r b - r a)
  degree_eq : d' b' - d' a' = C * (d b - d a)
  h0_eq (w : ℝ) : T.h0 a' b' w = C * S.h0 a b w

structure Scales (S : HarderNarasimhanLattice P r d) (T : HarderNarasimhanLattice P' r' d') (a b : α) (φ : α → β) (C : ℝ) : Prop extends Alike S T a b (φ a) (φ b) C where
  apply (x : α) : P x → a ≤ x → x ≤ b →
    P' (φ x) ∧ φ a ≤ φ x ∧ φ x ≤ φ b ∧ r' (φ x) - r' (φ a) = C * (r x - r a) ∧ d' (φ x) - d' (φ a) = C * (d x - d a)

variable {S T}

namespace Alike
variable (k : Alike S T a b a' b' C)
include k

theorem h1_eq (w : ℝ) : T.h1 a' b' w = C * S.h1 a b w := by rw [h1, h1, k.h0_eq, k.rank_eq, k.degree_eq]; ring

theorem le (H : S.Le a b t) : T.Le a' b' t := by rw [T.le_iff k.target, k.h0_eq, H.h0_eq k.source (by simp), mul_zero]
theorem ge (H : S.QuotientSlopesGe a b t) : T.QuotientSlopesGe a' b' t := by rw [T.ge_iff k.target, k.h1_eq, H.h1_eq k.source (by simp), mul_zero]

theorem symm (n : C ≠ 0) : Alike T S a' b' a b C⁻¹ :=
  ⟨k.target, k.source, inv_nonneg.2 k.nonneg, by simp [k.rank_eq, n], by simp [k.degree_eq, n], by simp [k.h0_eq, n]⟩

theorem trans {P'' : γ → Prop} {r'' d'' : γ → ℝ} {U : HarderNarasimhanLattice P'' r'' d''} {a'' b'' C'} (k' : Alike T U a' b' a'' b'' C') :
    Alike S U a b a'' b'' (C' * C) :=
  ⟨k.source, k'.target, mul_nonneg k'.nonneg k.nonneg, by rw [k'.rank_eq, k.rank_eq, mul_assoc], by rw [k'.degree_eq, k.degree_eq, mul_assoc],
    fun w => by rw [k'.h0_eq, k.h0_eq, mul_assoc]⟩

variable [S.IsComplete] [T.IsComplete]

theorem rank_step (t : ℝ) : r' (T.step a' b' t) - r' a' = C * (r (S.step a b t) - r a) := by
  have A : HasSubgradient (T.h0 a' b') fun w => C * (r (S.step a b (-w)) - r a) := fun w v => by
    simp only [k.h0_eq]; linarith [mul_le_mul_of_nonneg_left (S.exists_subgradient k.source w v) k.nonneg]
  have B := T.exists_subgradient k.target
  simp only [← S.law_Ici k.source, ← T.law_Ici k.target] at A B ⊢
  simpa using (B.le A ((tendsto_real_Ici _ (-t)).const_mul C)).antisymm (A.le B (tendsto_real_Ici _ (-t)))

theorem law_eq : T.law a' b' = ENNReal.ofReal C • S.law a b :=
  Measure.ext_of_Ici _ _ fun t => by
    rw [Measure.smul_apply, ← ofReal_measureReal, ← ofReal_measureReal, T.law_Ici k.target, S.law_Ici k.source, k.rank_step,
      ENNReal.ofReal_mul k.nonneg, smul_eq_mul]

theorem step_eq_of {z : β} (hz : P' z) (l : a' ≤ z) (l' : z ≤ b') (hr : r' z - r' a' = C * (r (S.step a b t) - r a))
    (hd : d' z - d' a' = C * (d (S.step a b t) - d a)) : T.step a' b' t = z := by
  have e : T.h0 a' b' (-t) = d' z - d' a' - t * (r' z - r' a') := by rw [hr, hd, k.h0_eq, S.h0_step k.source]; ring
  refine (T.eq_of_le ⟨hz, T.step_mem k.target t, T.le_step_of_max k.target hz l l' e.le⟩ (by linarith [k.rank_step t]) ?_).symm
  rw [T.h0_step k.target, hr, k.rank_step] at e; linarith

end Alike

theorem Mor.alike {f g} (m : Mor S T f g) (h : Pair P a b) (h' : Pair P' a' b') (hb : f b ⊔ a' = b') (ha : b ⊓ g a' = a)
    (hd : d' b' - d' a' ≤ d b - d a) : Alike S T a b a' b' 1 := by
  have h1 := m.rank h.2 h'.1
  have h2 := m.degree h.2 h'.1
  rw [ha, hb] at h1 h2
  exact ⟨h, h', zero_le_one, by linarith, by linarith, fun w => by
    rw [one_mul, m.h0_eq h h' (m.gc.l_le (ha ▸ inf_le_right)) hb (by linarith) hd ha]⟩

namespace Scales

theorem step_eq [S.IsComplete] [T.IsComplete] (k : Scales S T a b φ C) (t : ℝ) : T.step (φ a) (φ b) t = φ (S.step a b t) :=
  let ⟨h1, h2, h3, h4, h5⟩ := k.apply _ (S.step_mem k.source t) (S.le_step k.source t) (S.step_le k.source t)
  k.step_eq_of h1 h2 h3 h4 h5

theorem comp {P'' : γ → Prop} {r'' d'' : γ → ℝ} {U : HarderNarasimhanLattice P'' r'' d''} {ψ C'} (k : Scales S T a b φ C) (k' : Scales T U (φ a) (φ b) ψ C') :
    Scales S U a b (fun x => ψ (φ x)) (C' * C) := by
  refine ⟨k.toAlike.trans k'.toAlike, fun x hx l l' => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := k.apply x hx l l'
  simpa only [h4, h5, mul_assoc] using k'.apply _ h1 h2 h3

variable (h : Pair P a b) (hC : 0 ≤ C) (H : ∀ x, P x → a ≤ x → x ≤ b →
  P' (φ x) ∧ φ a ≤ φ x ∧ φ x ≤ φ b ∧ r' (φ x) - r' (φ a) = C * (r x - r a) ∧ d' (φ x) - d' (φ a) = C * (d x - d a))
include h hC H

theorem of_h0 (up : ∀ w, T.h0 (φ a) (φ b) w ≤ C * S.h0 a b w) : Scales S T a b φ C := by
  obtain ⟨h1, h2, -, h4, h5⟩ := H b h.2 h.3 le_rfl
  have h' : Pair P' (φ a) (φ b) := ⟨(H a h.1 le_rfl h.3).1, h1, h2⟩
  refine ⟨⟨h, h', hC, h4, h5, fun w => (up w).antisymm (S.mul_h0_le T h h' hC fun x hx l l' => ?_)⟩, H⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := H x hx l l'
  exact ⟨_, h1, h2, h3, by rw [h4, h5]; linarith⟩

theorem of_h1 (up : ∀ w, T.h1 (φ a) (φ b) w ≤ C * S.h1 a b w) : Scales S T a b φ C := of_h0 h hC H fun w => by
  obtain ⟨-, -, -, h4, h5⟩ := H b h.2 h.3 le_rfl
  have := up w
  rw [h1, h1, h4, h5] at this; linarith

theorem of_surjective (onto : ∀ z, P' z → φ a ≤ z → z ≤ φ b → ∃ x, P x ∧ a ≤ x ∧ x ≤ b ∧ φ x = z) : Scales S T a b φ C :=
  of_h0 h hC H fun w => T.h0_le ⟨(H a h.1 le_rfl h.3).1, (H b h.2 h.3 le_rfl).1, (H b h.2 h.3 le_rfl).2.1⟩ fun z hz k k' => by
    obtain ⟨x, hx, l, l', rfl⟩ := onto z hz k k'
    obtain ⟨-, -, -, h4, h5⟩ := H x hx l l'
    rw [h4, h5]; linarith [mul_le_mul_of_nonneg_left (S.le_h0 h hx l l' w) hC]

end Scales

theorem tendsto_h0_sub (S : HarderNarasimhanLattice P r d) [S.IsComplete] (h : Pair P a b) (sat : S.Saturated a b) {σ : Type*} {l : Filter σ} {x : σ → α}
    (p : ∀ n, Pair P a (x n)) (le : ∀ n, x n ≤ b) (t : Tendsto (fun n => r (x n) - r a) l (𝓝 0)) (w : ℝ) :
    Tendsto (fun n => S.h0 a (x n) w) l (𝓝 0) := by
  refine tendsto_order.2 ⟨fun e he => .of_forall fun n => he.trans_le (S.h0_nonneg (p n) w), fun e he => ?_⟩
  obtain ⟨v, hv, k⟩ := (((S.tendsto_h0 h sat).eventually_lt_const (half_pos he)).and (eventually_le_atBot w)).exists
  filter_upwards [(t.const_mul (w - v)).eventually_lt_const (u := e / 2) (by simpa)] with n hn
  linarith [S.h0_le_add (p n) k, S.h0_sub_le (p n) ⟨(p n).2, h.2, le n⟩ v]

end GaussianFoundations.HarderNarasimhanLattice
end
end

-- Slopes/TwistedSlopes.lean
section
noncomputable section
namespace GaussianFoundations
open Lin.Sub Topology
variable {L : Lin} [Ranked L] [Degrees L] {ι κ α : Type} {β : Type*} [Finite ι] [Finite κ] {X X' Y Y' Y'' : L.Sub ι} {Z Z' : L.Sub κ}
  {D D' : ι → L.Div} {E : κ → L.Div} {V : L.Div} {f : Mat ι κ} {a b w : ℝ}

def hn (D : ι → L.Div) : HarderNarasimhanLattice (Bdl (L := L)).Mem rk (deg D) :=
  .ofRank (fun h h' => ⟨Bdl.sup h h', Bdl.inf h h', deg_sup_add_inf D h h'⟩) <| by
    have := Fintype.ofFinite ι
    exact ⟨_, fun X h => (deg_le_vol D h).trans (by simpa using le_of_abs_le (abs_vol_sub_vol_le_sum 0 D X) : _ ≤ ∑ a, ddeg |D a|)⟩

instance [Complete L] : (hn D).IsComplete := HarderNarasimhanLattice.isComplete_of_closed _ (isClosed_le_deg D)

abbrev IsSubbundlePair (Y' Y : L.Sub ι) : Prop := HarderNarasimhanLattice.Pair (Bdl (L := L)).Mem Y' Y

theorem isSubbundlePair_top (h : Bdl Y) : IsSubbundlePair Y ⊤ := ⟨h, Bdl.top, le_top⟩
theorem isSubbundlePair_bot (h : Bdl Y) : IsSubbundlePair ⊥ Y := ⟨Bdl.bot, h, bot_le⟩

namespace HarderNarasimhanLattice.Pair

theorem sup (h : IsSubbundlePair X' X) (h' : IsSubbundlePair Y' Y) : IsSubbundlePair (X' ⊔ Y') (X ⊔ Y) := (hn 0).pair_sup h h'
theorem inf (h : IsSubbundlePair X' X) (h' : IsSubbundlePair Y' Y) : IsSubbundlePair (X' ⊓ Y') (X ⊓ Y) := (hn 0).pair_inf h h'
theorem map (h : IsSubbundlePair Y' Y) (f : Mat ι κ) : IsSubbundlePair (Y'.map f) (Y.map f) := ⟨Bdl.map h.1, Bdl.map h.2, map_mono f h.3⟩
theorem comap (h : IsSubbundlePair Z' Z) (f : Mat ι κ) : IsSubbundlePair (Z'.comap f) (Z.comap f) := ⟨Bdl.comap h.1, Bdl.comap h.2, comap_mono f h.3⟩
theorem reindex (h : IsSubbundlePair Y' Y) (e : ι ≃ κ) : IsSubbundlePair (Y'.reindex e) (Y.reindex e) := h.comap _
theorem prod (h : IsSubbundlePair Y' Y) (h' : IsSubbundlePair Z' Z) : IsSubbundlePair (Y'.prod Z') (Y.prod Z) := (h.comap _).inf (h'.comap _)
theorem tens (h : IsSubbundlePair Y' Y) (h' : IsSubbundlePair Z' Z) : IsSubbundlePair (Y'.tens Z') (Y.tens Z) := ⟨Bdl.tens h.1 h'.1, Bdl.tens h.2 h'.2, tens_mono h.3 h'.3⟩
theorem pow {Q' Q : L.Sub Unit} (h : IsSubbundlePair Q' Q) (ι : Type) [Finite ι] : IsSubbundlePair (Q'.pow ι) (Q.pow ι) := ⟨Bdl.pow h.1, Bdl.pow h.2, pow_mono h.3⟩
theorem finsetInf {s : Finset β} {Y' Y : β → L.Sub ι} (h : ∀ k ∈ s, IsSubbundlePair (Y' k) (Y k)) : IsSubbundlePair (s.inf Y') (s.inf Y) :=
  ⟨Bdl.finsetInf fun k m => (h k m).1, Bdl.finsetInf fun k m => (h k m).2, Finset.inf_mono_fun fun k m => (h k m).3⟩
theorem finsetSup {s : Finset β} {Y' Y : β → L.Sub ι} (h : ∀ k ∈ s, IsSubbundlePair (Y' k) (Y k)) : IsSubbundlePair (s.sup Y') (s.sup Y) :=
  ⟨Bdl.finsetSup fun k m => (h k m).1, Bdl.finsetSup fun k m => (h k m).2, Finset.sup_mono_fun fun k m => (h k m).3⟩
theorem sigma [Finite α] {ι : α → Type} [∀ k, Finite (ι k)] {Y' Y : ∀ k, L.Sub (ι k)} (h : ∀ k, IsSubbundlePair (Y' k) (Y k)) :
    IsSubbundlePair (sigma Y') (sigma Y) := finsetInf fun k _ => (h k).comap _
theorem pi [Finite α] {Y' Y : α → L.Sub ι} (h : ∀ k, IsSubbundlePair (Y' k) (Y k)) : IsSubbundlePair (pi Y') (pi Y) := finsetInf fun k _ => (h k).comap _

end HarderNarasimhanLattice.Pair

def SlopesGe (D : ι → L.Div) (Y' Y : L.Sub ι) (a : ℝ) : Prop := ∀ X, Bdl X → Y' ≤ X → X ≤ Y → a * (rk Y - rk X) ≤ deg D Y - deg D X

theorem hn_le : (hn D).Le Y' Y a ↔ SlopesLe D Y' Y a := .rfl
theorem hn_ge : (hn D).QuotientSlopesGe Y' Y a ↔ SlopesGe D Y' Y a := .rfl

theorem Mat.Integral.mor (i : f.Integral D E) : HarderNarasimhanLattice.Mor (hn D) (hn E) (map f) (comap f) :=
  ⟨gc f, Bdl.map, fun h h' => Bdl.inf h (Bdl.comap h'), fun _ _ => rk_fibre .., deg_fibre i⟩

theorem hn_h0_comap_le_of_integral (i : f.Integral D E) (h : IsSubbundlePair Z' Z) (w : ℝ) : (hn D).h0 (Z'.comap f) (Z.comap f) w ≤ (hn E).h0 Z' Z w :=
  i.mor.h0_le (h.comap f) h (map_le_iff.2 le_rfl) (inf_eq_right.2 (comap_mono f h.3)) w

theorem hn_h1_map_le_of_integral (i : f.Integral D E) (h : IsSubbundlePair Y' Y) (w : ℝ) : (hn E).h1 (Y'.map f) (Y.map f) w ≤ (hn D).h1 Y' Y w :=
  i.mor.h1_le h (h.map f) le_rfl (sup_eq_left.2 (map_mono f h.3)) w

theorem hn_h0_le_of_divisor_le (l : ∀ i, D i ≤ D' i) (h : IsSubbundlePair Y' Y) (w : ℝ) : (hn D).h0 Y' Y w ≤ (hn D').h0 Y' Y w := by
  simpa using hn_h0_comap_le_of_integral (.one l) h w

theorem hn_h0_finset_inf_le_sum {s : Finset β} {Y' Y : β → L.Sub ι} (D : ι → L.Div) (h : ∀ k ∈ s, IsSubbundlePair (Y' k) (Y k)) (w : ℝ) :
    (hn D).h0 (s.inf Y') (s.inf Y) w ≤ ∑ k ∈ s, (hn D).h0 (Y' k) (Y k) w := by
  induction s using Finset.cons_induction with
  | empty => simp [(hn D).h0_self Bdl.top]
  | cons k s _ ih =>
    rw [Finset.forall_mem_cons] at h
    simp only [Finset.inf_cons, Finset.sum_cons]; linarith [(hn D).h0_inf_inf h.1 (.finsetInf h.2) w, ih h.2]

theorem hn_h1_finset_sup_le_sum {s : Finset β} {Y' Y : β → L.Sub ι} (D : ι → L.Div) (h : ∀ k ∈ s, IsSubbundlePair (Y' k) (Y k)) (w : ℝ) :
    (hn D).h1 (s.sup Y') (s.sup Y) w ≤ ∑ k ∈ s, (hn D).h1 (Y' k) (Y k) w := by
  induction s using Finset.cons_induction with
  | empty => simp [(hn D).h1_self Bdl.bot]
  | cons k s _ ih =>
    rw [Finset.forall_mem_cons] at h
    simp only [Finset.sup_cons, Finset.sum_cons]; linarith [(hn D).h1_sup_sup h.1 (.finsetSup h.2) w, ih h.2]

theorem hn_h0_add_divisor_eq_shift (D : ι → L.Div) (V : L.Div) (Y' Y : L.Sub ι) (w : ℝ) :
    (hn fun i => D i + V).h0 Y' Y w = (hn D).h0 Y' Y (w + ddeg V) := by
  simp only [HarderNarasimhanLattice.h0, deg_add_const]; congr! 2; ring

theorem hn_step_add_divisor_eq_shift (D : ι → L.Div) (V : L.Div) (Y' Y : L.Sub ι) (a : ℝ) :
    (hn fun i => D i + V).step Y' Y a = (hn D).step Y' Y (a - ddeg V) := by
  have : (hn fun i => D i + V).Best Y' Y a = (hn D).Best Y' Y (a - ddeg V) := by
    simp only [HarderNarasimhanLattice.Best, hn_h0_add_divisor_eq_shift, deg_add_const, show -(a - ddeg V) = -a + ddeg V by ring]; congr! 6; ring
  unfold HarderNarasimhanLattice.step; rw [this]

theorem hn_scales_map_of_leftInverse {g : Mat κ ι} (i : f.Integral D E) (j : g.Integral E D) (h : IsSubbundlePair Y' Y) (e : ∀ x ∈ Y, g.app (f.app x) = x) :
    HarderNarasimhanLattice.Scales (hn D) (hn E) Y' Y (map f) 1 := by
  have inj X (l : X ≤ Y) : rk (X.map f) = rk X := rk_map_eq fun x hx z => by rw [← e x (l hx), z, map_zero]
  refine .of_h1 h zero_le_one (fun X hX l l' => ⟨Bdl.map hX, map_mono f l, map_mono f l', ?_, ?_⟩) fun w => by simpa using hn_h1_map_le_of_integral i h w
  · rw [inj X l', inj Y' h.3, one_mul]
  · rw [deg_map_eq i j hX fun x m => e x (l' m), deg_map_eq i j h.1 fun x m => e x (h.3 m), one_mul]

theorem hn_scales_reindex_one (e : ι ≃ κ) (E : κ → L.Div) (h : IsSubbundlePair Y' Y) : HarderNarasimhanLattice.Scales (hn fun i => E (e i)) (hn E) Y' Y (reindex e) 1 := by
  rw [funext (reindex_eq_map (L := L) e)]
  exact hn_scales_map_of_leftInverse (g := .pull e) (.pull (by simp)) (.pull (by simp)) h (by simp)

namespace SlopesLe

theorem self (D : ι → L.Div) (Y : L.Sub ι) (a : ℝ) : SlopesLe D Y Y a := (hn D).le_self Y a
theorem mono (H : SlopesLe D Y' Y a) (l : a ≤ b) : SlopesLe D Y' Y b := fun X h k k' => by nlinarith [H X h k k', rk_mono k]
theorem sub (H : SlopesLe D Y' Y a) (l : X ≤ Y) : SlopesLe D Y' X a := (hn_le.2 H).sub l
theorem trans (H : SlopesLe D Y'' Y' a) (H' : SlopesLe D Y' Y a) (h : IsSubbundlePair Y'' Y') (h' : IsSubbundlePair Y' Y) : SlopesLe D Y'' Y a := (hn_le.2 H).trans H' h h'
theorem inf (H : SlopesLe D X' X a) (H' : SlopesLe D Y' Y a) (h : IsSubbundlePair X' X) (h' : IsSubbundlePair Y' Y) : SlopesLe D (X' ⊓ Y') (X ⊓ Y) a :=
  (hn_le.2 H).inf H' h h'
theorem finsetInf {s : Finset β} {Y' Y : β → L.Sub ι} (H : ∀ k ∈ s, SlopesLe D (Y' k) (Y k) a) (h : ∀ k ∈ s, IsSubbundlePair (Y' k) (Y k)) :
    SlopesLe D (s.inf Y') (s.inf Y) a :=
  ((hn D).le_iff (.finsetInf h)).2 ((hn_h0_finset_inf_le_sum D h _).trans (Finset.sum_nonpos fun k m => ((hn D).le_iff (h k m)).1 (H k m)))
theorem of_injective (H : SlopesLe E Z' Z a) (i : f.Integral D E) (h : IsSubbundlePair Z' Z) (hY : Bdl Y) (l : Y.map f ≤ Z) (e : Y ⊓ Z'.comap f = Y') :
    SlopesLe D Y' Y a := i.mor.le (e ▸ ⟨Bdl.inf hY (Bdl.comap h.1), hY, inf_le_left⟩) h l e H
theorem of_inf (H : SlopesLe D X' X a) (h : IsSubbundlePair X' X) (hY : Bdl Y) (l : Y ≤ X) (e : Y ⊓ X' = Y') : SlopesLe D Y' Y a :=
  H.of_injective (.refl D) h hY (by simpa) (by simpa)
theorem comap (H : SlopesLe E Z' Z a) (i : f.Integral D E) (h : IsSubbundlePair Z' Z) : SlopesLe D (Z'.comap f) (Z.comap f) a :=
  H.of_injective i h (Bdl.comap h.2) (map_le_iff.2 le_rfl) (inf_eq_right.2 (comap_mono f h.3))
theorem deg_le (H : SlopesLe D Y' Y a) (h : IsSubbundlePair Y' Y) : deg D Y - deg D Y' ≤ a * (rk Y - rk Y') := H Y h.2 h.3 le_rfl
theorem of_neutral (h : Neutral Y') (l : ∀ i, D i ≤ V) (Y : L.Sub ι) : SlopesLe D Y' Y (ddeg V) := fun X hX k _ => by
  unfold deg; linarith [vol_sub_le_of_le l k, h.2, ht_nonneg hX]

end SlopesLe
namespace SlopesGe

theorem self (D : ι → L.Div) (Y : L.Sub ι) (a : ℝ) : SlopesGe D Y Y a := (hn D).ge_self Y a
theorem mono (H : SlopesGe D Y' Y b) (l : a ≤ b) : SlopesGe D Y' Y a := fun X h k k' => by nlinarith [H X h k k', rk_mono k']
theorem quot (H : SlopesGe D Y' Y a) (l : Y' ≤ X) : SlopesGe D X Y a := (hn_ge.2 H).quot l
theorem trans (H : SlopesGe D Y'' Y' a) (H' : SlopesGe D Y' Y a) (h : IsSubbundlePair Y'' Y') (h' : IsSubbundlePair Y' Y) : SlopesGe D Y'' Y a := (hn_ge.2 H).trans H' h h'
theorem sup (H : SlopesGe D X' X a) (H' : SlopesGe D Y' Y a) (h : IsSubbundlePair X' X) (h' : IsSubbundlePair Y' Y) : SlopesGe D (X' ⊔ Y') (X ⊔ Y) a :=
  (hn_ge.2 H).sup H' h h'
theorem finsetSup {s : Finset β} {Y' Y : β → L.Sub ι} (H : ∀ k ∈ s, SlopesGe D (Y' k) (Y k) a) (h : ∀ k ∈ s, IsSubbundlePair (Y' k) (Y k)) :
    SlopesGe D (s.sup Y') (s.sup Y) a :=
  ((hn D).ge_iff (.finsetSup h)).2 ((hn_h1_finset_sup_le_sum D h _).trans (Finset.sum_nonpos fun k m => ((hn D).ge_iff (h k m)).1 (H k m)))
theorem of_surjective (H : SlopesGe D Y' Y a) (i : f.Integral D E) (h : IsSubbundlePair Y' Y) (hZ : Bdl Z') (l : Y'.map f ≤ Z') (e : Y.map f ⊔ Z' = Z) :
    SlopesGe E Z' Z a := i.mor.ge h (e ▸ ⟨hZ, Bdl.sup (Bdl.map h.2) hZ, le_sup_right⟩) l e H
theorem of_sup (H : SlopesGe D Y' Y a) (h : IsSubbundlePair Y' Y) (hX : Bdl X') (l : Y' ≤ X') (e : Y ⊔ X' = X) : SlopesGe D X' X a :=
  H.of_surjective (.refl D) h hX (by simpa) (by simpa)
theorem map (H : SlopesGe D Y' Y a) (i : f.Integral D E) (h : IsSubbundlePair Y' Y) : SlopesGe E (Y'.map f) (Y.map f) a :=
  H.of_surjective i h (Bdl.map h.1) le_rfl (sup_eq_left.2 (map_mono f h.3))
theorem le_deg (H : SlopesGe D Y' Y a) (h : IsSubbundlePair Y' Y) : a * (rk Y - rk Y') ≤ deg D Y - deg D Y' := H Y' h.1 le_rfl h.3
theorem of_neutral (h : Neutral Y) (l : ∀ i, V ≤ D i) (Y' : L.Sub ι) : SlopesGe D Y' Y (ddeg V) := fun X hX _ k => by
  unfold deg; linarith [le_vol_sub_of_le l k, h.2, ht_nonneg hX]

theorem le_of_slopesLe (H : SlopesGe D X' X b) (H' : SlopesLe D Y' Y a) (l : a < b) (h : IsSubbundlePair X' X) (h' : IsSubbundlePair Y' Y) (k' : X' ≤ Y') (k : X ≤ Y) :
    X ≤ Y' := by
  have p := Bdl.sup h.2 h'.1
  refine sup_eq_right.1 (eq_of_le_of_rk_le le_sup_right ?_).symm
  nlinarith [H.of_sup h h'.1 k' rfl Y' h'.1 le_rfl le_sup_right, H' _ p le_sup_right (sup_le k h'.3)]

end SlopesGe

section
variable [Complete L]

theorem hn_h0_and_step_sigma [Fintype α] {ι : α → Type} [∀ k, Finite (ι k)] (D : (Σ k, ι k) → L.Div) {Y' Y : ∀ k, L.Sub (ι k)} (h : ∀ k, IsSubbundlePair (Y' k) (Y k)) :
    (∀ w, (hn D).h0 (sigma Y') (sigma Y) w = ∑ k, (hn fun i => D ⟨k, i⟩).h0 (Y' k) (Y k) w) ∧
      ∀ a, (hn D).step (sigma Y') (sigma Y) a = sigma fun k => (hn fun i => D ⟨k, i⟩).step (Y' k) (Y k) a := by
  refine (hn D).eq_of_family (.sigma h) (fun a => .sigma fun k => HarderNarasimhanLattice.pair_step _ (h k) a) (fun a => sigma_mono fun k => HarderNarasimhanLattice.step_le _ (h k) a)
    (fun w => ?_) (fun a => ?_) fun a => ?_
  · simp only [sigma, inter_eq_inf]
    exact (hn_h0_finset_inf_le_sum D (fun k _ => (h k).comap _) w).trans (Finset.sum_le_sum fun k _ => hn_h0_comap_le_of_integral (.pull fun _ => le_rfl) (h k) w)
  · simp only [deg_sigma D fun k => (h k).1, deg_sigma D fun k => HarderNarasimhanLattice.step_mem (hn _) (h k) a, rk_sigma, HarderNarasimhanLattice.h0_step _ (h _), ← Finset.sum_sub_distrib,
      Finset.mul_sum, le_rfl]
  · simpa using tendsto_finsetSum _ fun k _ => HarderNarasimhanLattice.tendsto_step (hn fun i => D ⟨k, i⟩) (h k) a

theorem hn_h0_and_step_pi [Fintype α] (D : α × ι → L.Div) {Y' Y : α → L.Sub ι} (h : ∀ k, IsSubbundlePair (Y' k) (Y k)) :
    (∀ w, (hn D).h0 (pi Y') (pi Y) w = ∑ k, (hn fun i => D (k, i)).h0 (Y' k) (Y k) w) ∧
      ∀ a, (hn D).step (pi Y') (pi Y) a = pi fun k => (hn fun i => D (k, i)).step (Y' k) (Y k) a := by
  have s := hn_scales_reindex_one (.sigmaEquivProd α ι) D (.sigma h)
  simp only [pi_eq_sigma, s.h0_eq, s.step_eq, one_mul, reindex_inj]; exact hn_h0_and_step_sigma _ h

theorem hn_h0_and_step_prod (D : ι → L.Div) (E : κ → L.Div) (h : IsSubbundlePair Y' Y) (h' : IsSubbundlePair Z' Z) :
    (∀ w, (hn (Sum.elim D E)).h0 (Y'.prod Z') (Y.prod Z) w = (hn D).h0 Y' Y w + (hn E).h0 Z' Z w) ∧
      ∀ a, (hn (Sum.elim D E)).step (Y'.prod Z') (Y.prod Z) a = ((hn D).step Y' Y a).prod ((hn E).step Z' Z a) := by
  refine HarderNarasimhanLattice.eq_of_family _ (h.prod h') (fun a => ((hn D).pair_step h a).prod ((hn E).pair_step h' a))
    (fun a => prod_mono ((hn D).step_le h a) ((hn E).step_le h' a)) (fun w => ?_) (fun a => ?_) fun a => ?_
  · exact (HarderNarasimhanLattice.h0_inf_inf _ (h.comap _) (h'.comap _) w).trans (add_le_add (hn_h0_comap_le_of_integral .fst h w) (hn_h0_comap_le_of_integral .snd h' w))
  · rw [deg_prod D E h.1 h'.1, deg_prod D E ((hn D).step_mem h a) ((hn E).step_mem h' a), HarderNarasimhanLattice.h0_step _ h, HarderNarasimhanLattice.h0_step _ h', rk_prod, rk_prod]
    linarith
  · simpa using ((hn D).tendsto_step h a).add ((hn E).tendsto_step h' a)

end

section
variable {L : Lin} [Sited L] [Degrees L] [Invariant L] {Y' Y : L.Sub ι} (g : Equiv.Perm Site) (D : ι → L.Div)

theorem HarderNarasimhanLattice.Pair.perm (h : IsSubbundlePair Y' Y) (g : Equiv.Perm Site) : IsSubbundlePair (perm g Y') (perm g Y) := ⟨by simp [h.1], by simp [h.2], by simp [h.3]⟩

theorem hn_scales_perm_one (h : IsSubbundlePair Y' Y) : HarderNarasimhanLattice.Scales (hn D) (hn D) Y' Y (fun X => perm g X) 1 := by
  refine .of_surjective h zero_le_one (fun X hX l l' => by simp [*, deg_perm, h.1]) fun X hX l l' => ?_
  obtain ⟨X, rfl⟩ : ∃ Z : L.Sub ι, perm g Z = X := ⟨perm g⁻¹ X, by simp [← perm_mul]⟩
  exact ⟨X, by simp_all⟩

theorem SlopesLe.perm {D : ι → L.Div} (H : SlopesLe D Y' Y a) (h : IsSubbundlePair Y' Y) (g) : SlopesLe D (perm g Y') (perm g Y) a := (hn_scales_perm_one g D h).le H
theorem SlopesGe.perm {D : ι → L.Div} (H : SlopesGe D Y' Y a) (h : IsSubbundlePair Y' Y) (g) : SlopesGe D (perm g Y') (perm g Y) a := (hn_scales_perm_one g D h).ge H

theorem on_harderNarasimhan_step₂ [Complete L] {S : Set Site} (h : IsSubbundlePair Y' Y) (o' : On S Y') (o : On S Y) (a : ℝ) : On S ((hn D).step Y' Y a) := by
  obtain ⟨T, l, c, e⟩ := o
  obtain ⟨T', l', c', e'⟩ := o'
  refine ⟨T ∪ T', Set.union_subset l l', c.union c', fun g hg => ?_⟩
  simpa only [e g fun s h => hg s (.inl h), e' g fun s h => hg s (.inr h)] using ((hn_scales_perm_one g D h).step_eq a).symm

end
end GaussianFoundations
end
end

-- Slopes/SubquotientSlopes.lean
section
noncomputable section
namespace GaussianFoundations
open Lin.Sub Topology MeasureTheory
open Filter (Tendsto atTop atBot)
variable {L : Lin} [Ranked L] [Degrees L] {ι κ μ α : Type} {β : Type*} [Finite ι] [Finite κ] [Finite μ] {X X' Y Y' Y'' : L.Sub ι}
  {Z Z' : L.Sub κ} {f : Mat ι κ} {a b v w C : ℝ}

def h0 (Y' Y : L.Sub ι) : ℝ → ℝ := (hn 0).h0 Y' Y
def h1 (Y' Y : L.Sub ι) : ℝ → ℝ := (hn 0).h1 Y' Y
def step (Y' Y : L.Sub ι) (a : ℝ) : L.Sub ι := (hn 0).step Y' Y a
def slopes (Y' Y : L.Sub ι) : Measure ℝ := (hn 0).law Y' Y

instance : IsFiniteMeasure (slopes Y' Y) := inferInstanceAs (IsFiniteMeasure (HarderNarasimhanLattice.law ..))

@[simp] theorem hn_zero_h0_eq_h0 : (hn 0).h0 Y' Y = h0 Y' Y := rfl
@[simp] theorem hn_zero_h1_eq_h1 : (hn 0).h1 Y' Y = h1 Y' Y := rfl
@[simp] theorem hn_zero_step_eq_step : (hn 0).step Y' Y = step Y' Y := rfl
@[simp] theorem hn_zero_law_eq_slopes : (hn 0).law Y' Y = slopes Y' Y := rfl

theorem Mat.Integral.untwisted : f.Integral (0 : ι → L.Div) 0 := .const f 0

theorem slopesLe_zero : SlopesLe 0 Y' Y a ↔ ∀ X, Bdl X → Y' ≤ X → X ≤ Y → ht Y' - ht X ≤ a * (rk X - rk Y') := by
  simp only [SlopesLe, deg_zero, neg_sub_neg]
theorem slopesGe_zero : SlopesGe 0 Y' Y a ↔ ∀ X, Bdl X → Y' ≤ X → X ≤ Y → a * (rk Y - rk X) ≤ ht X - ht Y := by
  simp only [SlopesGe, deg_zero, neg_sub_neg]

theorem slopesLe_neutral (h : Neutral Y') (Y : L.Sub ι) : SlopesLe 0 Y' Y 0 := by simpa using SlopesLe.of_neutral (D := 0) (V := 0) h (by simp) Y
theorem slopesGe_neutral (h : Neutral Y) (Y' : L.Sub ι) : SlopesGe 0 Y' Y 0 := by simpa using SlopesGe.of_neutral (D := 0) (V := 0) h (by simp) Y'
theorem slopesLe_bot (Y : L.Sub ι) : SlopesLe 0 ⊥ Y 0 := slopesLe_neutral Neutral.bot Y
theorem slopesGe_top (Y : L.Sub ι) : SlopesGe 0 Y ⊤ 0 := slopesGe_neutral Neutral.top Y

theorem h0_sub_h1 (Y' Y : L.Sub ι) (w : ℝ) : h0 Y' Y w - h1 Y' Y w = ht Y' - ht Y + w * (rk Y - rk Y') :=
  ((hn 0).h0_sub_h1 Y' Y w).trans (by simp only [deg_zero, neg_sub_neg])

theorem le_h0 (h : IsSubbundlePair Y' Y) (hX : Bdl X) (l : Y' ≤ X) (l' : X ≤ Y) (w : ℝ) : ht Y' - ht X + w * (rk X - rk Y') ≤ h0 Y' Y w :=
  ((hn 0).le_h0 h hX l l' w).trans_eq' (by simp only [deg_zero, neg_sub_neg])
theorem h0_le (h : IsSubbundlePair Y' Y) (H : ∀ X, Bdl X → Y' ≤ X → X ≤ Y → ht Y' - ht X + w * (rk X - rk Y') ≤ C) : h0 Y' Y w ≤ C :=
  (hn 0).h0_le h (by simpa only [deg_zero, neg_sub_neg] using H)
theorem le_h1 (h : IsSubbundlePair Y' Y) (hX : Bdl X) (l : Y' ≤ X) (l' : X ≤ Y) (w : ℝ) : ht Y - ht X - w * (rk Y - rk X) ≤ h1 Y' Y w :=
  ((hn 0).le_h1 h hX l l' w).trans_eq' (by simp only [deg_zero, neg_sub_neg])
theorem h1_le (h : IsSubbundlePair Y' Y) (H : ∀ X, Bdl X → Y' ≤ X → X ≤ Y → ht Y - ht X - w * (rk Y - rk X) ≤ C) : h1 Y' Y w ≤ C :=
  (hn 0).h1_le h (by simpa only [deg_zero, neg_sub_neg] using H)

theorem h0_nonneg (h : IsSubbundlePair Y' Y) (w : ℝ) : 0 ≤ h0 Y' Y w := (hn 0).h0_nonneg h w
theorem h1_nonneg (h : IsSubbundlePair Y' Y) (w : ℝ) : 0 ≤ h1 Y' Y w := (hn 0).h1_nonneg h w
@[simp] theorem h0_self (h : Bdl Y) (w : ℝ) : h0 Y Y w = 0 := (hn 0).h0_self h w
@[simp] theorem h1_self (h : Bdl Y) (w : ℝ) : h1 Y Y w = 0 := (hn 0).h1_self h w
theorem h0_mono (h : IsSubbundlePair Y' Y) : Monotone (h0 Y' Y) := (hn 0).h0_mono h
theorem h1_anti (h : IsSubbundlePair Y' Y) : Antitone (h1 Y' Y) := (hn 0).h1_anti h
theorem h0_le_add (h : IsSubbundlePair Y' Y) (l : v ≤ w) : h0 Y' Y w ≤ h0 Y' Y v + (w - v) * (rk Y - rk Y') := (hn 0).h0_le_add h l
theorem abs_h0_sub_le (h : IsSubbundlePair Y' Y) (v w : ℝ) : |h0 Y' Y v - h0 Y' Y w| ≤ (rk Y - rk Y') * |v - w| := (hn 0).abs_h0_sub_le h v w
theorem continuous_h0 (h : IsSubbundlePair Y' Y) : Continuous (h0 Y' Y) := (hn 0).continuous_h0 h
theorem continuous_h1 (h : IsSubbundlePair Y' Y) : Continuous (h1 Y' Y) := (hn 0).continuous_h1 h

theorem h0_le_ht (h : IsSubbundlePair Y' Y) (w : ℝ) : h0 Y' Y w ≤ ht Y' + max w 0 * (rk Y - rk Y') :=
  h0_le h fun X hX l l' => by nlinarith [ht_nonneg hX, rk_mono l, rk_mono l', le_max_left w 0, le_max_right w 0]
theorem h1_le_ht (h : IsSubbundlePair Y' Y) (hw : 0 ≤ w) : h1 Y' Y w ≤ ht Y := h1_le h fun X hX _ l => by nlinarith [ht_nonneg hX, rk_mono l]

theorem h0_sub_le (h : IsSubbundlePair Y'' Y') (h' : IsSubbundlePair Y' Y) (w : ℝ) : h0 Y'' Y' w ≤ h0 Y'' Y w := (hn 0).h0_sub_le h h' w
theorem h1_quot_le (h : IsSubbundlePair Y'' Y') (h' : IsSubbundlePair Y' Y) (w : ℝ) : h1 Y' Y w ≤ h1 Y'' Y w := (hn 0).h1_quot_le h h' w
theorem h0_sub_le_add (h : IsSubbundlePair Y'' Y') (h' : IsSubbundlePair Y' Y) (l : -w ≤ a) : h0 Y'' Y' w ≤ (w + a) * (rk Y' - rk Y'') + h0 Y'' Y (-a) :=
  (hn 0).h0_sub_le_add h h' l
theorem h0_subadd (h : IsSubbundlePair Y'' Y') (h' : IsSubbundlePair Y' Y) (w : ℝ) : h0 Y'' Y w ≤ h0 Y'' Y' w + h0 Y' Y w := (hn 0).h0_subadd h h' w
theorem h1_subadd (h : IsSubbundlePair Y'' Y') (h' : IsSubbundlePair Y' Y) (w : ℝ) : h1 Y'' Y w ≤ h1 Y'' Y' w + h1 Y' Y w := (hn 0).h1_subadd h h' w

theorem h0_le_of_injective (h : IsSubbundlePair Y' Y) (h' : IsSubbundlePair Z' Z) (l : Y.map f ≤ Z) (e : Y ⊓ Z'.comap f = Y') (w : ℝ) : h0 Y' Y w ≤ h0 Z' Z w :=
  Mat.Integral.untwisted.mor.h0_le h h' l e w
theorem h1_le_of_surjective (h : IsSubbundlePair Y' Y) (h' : IsSubbundlePair Z' Z) (l : Y'.map f ≤ Z') (e : Y.map f ⊔ Z' = Z) (w : ℝ) : h1 Z' Z w ≤ h1 Y' Y w :=
  Mat.Integral.untwisted.mor.h1_le h h' l e w
theorem h0_le_of_inf (h : IsSubbundlePair Y' Y) (h' : IsSubbundlePair X' X) (l : Y ≤ X) (e : Y ⊓ X' = Y') (w : ℝ) : h0 Y' Y w ≤ h0 X' X w :=
  (hn 0).mor_id.h0_le h h' l e w
theorem h1_le_of_sup (h : IsSubbundlePair Y' Y) (h' : IsSubbundlePair X' X) (l : Y' ≤ X') (e : Y ⊔ X' = X) (w : ℝ) : h1 X' X w ≤ h1 Y' Y w :=
  (hn 0).mor_id.h1_le h h' l e w
theorem h0_comap_le (f : Mat ι κ) (h : IsSubbundlePair Z' Z) (w : ℝ) : h0 (Z'.comap f) (Z.comap f) w ≤ h0 Z' Z w := hn_h0_comap_le_of_integral .untwisted h w
theorem h1_map_le (f : Mat ι κ) (h : IsSubbundlePair Y' Y) (w : ℝ) : h1 (Y'.map f) (Y.map f) w ≤ h1 Y' Y w := hn_h1_map_le_of_integral .untwisted h w
theorem h0_inf_le (h : IsSubbundlePair Y' Y) (hX : Bdl X) (w : ℝ) : h0 (Y' ⊓ X) (Y ⊓ X) w ≤ h0 Y' Y w := (hn 0).h0_inf_le h hX w
theorem h1_sup_le (h : IsSubbundlePair Y' Y) (hX : Bdl X) (w : ℝ) : h1 (Y' ⊔ X) (Y ⊔ X) w ≤ h1 Y' Y w := (hn 0).h1_sup_le h hX w
theorem h0_inf_inf (h : IsSubbundlePair X' X) (h' : IsSubbundlePair Y' Y) (w : ℝ) : h0 (X' ⊓ Y') (X ⊓ Y) w ≤ h0 X' X w + h0 Y' Y w := (hn 0).h0_inf_inf h h' w
theorem h1_sup_sup (h : IsSubbundlePair X' X) (h' : IsSubbundlePair Y' Y) (w : ℝ) : h1 (X' ⊔ Y') (X ⊔ Y) w ≤ h1 X' X w + h1 Y' Y w := (hn 0).h1_sup_sup h h' w

theorem slopesLe_iff (h : IsSubbundlePair Y' Y) : SlopesLe 0 Y' Y a ↔ h0 Y' Y (-a) ≤ 0 := (hn 0).le_iff h
theorem slopesGe_iff (h : IsSubbundlePair Y' Y) : SlopesGe 0 Y' Y a ↔ h1 Y' Y (-a) ≤ 0 := (hn 0).ge_iff h
theorem SlopesLe.h0_eq (H : SlopesLe 0 Y' Y a) (h : IsSubbundlePair Y' Y) (l : a + w ≤ 0) : h0 Y' Y w = 0 := (hn_le.2 H).h0_eq h l
theorem SlopesLe.h0_le (H : SlopesLe 0 Y' Y a) (h : IsSubbundlePair Y' Y) (w : ℝ) : h0 Y' Y w ≤ max (a + w) 0 * (rk Y - rk Y') := (hn_le.2 H).h0_le h w
theorem SlopesGe.h1_eq (H : SlopesGe 0 Y' Y a) (h : IsSubbundlePair Y' Y) (l : 0 ≤ a + w) : h1 Y' Y w = 0 := (hn_ge.2 H).h1_eq h l
theorem SlopesGe.h0_eq (H : SlopesGe 0 Y' Y a) (h : IsSubbundlePair Y' Y) (l : 0 ≤ a + w) : h0 Y' Y w = ht Y' - ht Y + w * (rk Y - rk Y') := by
  rw [← h0_sub_h1, H.h1_eq h l, sub_zero]

theorem h0_top (h : Bdl Y) (l : 0 ≤ w) : h0 Y ⊤ w = ht Y + w * (Nat.card ι - rk Y) := by
  simpa using (slopesGe_top Y).h0_eq (w := w) (isSubbundlePair_top h) (by simpa)
theorem h0_bot_le (h : Bdl Y) (l : 0 ≤ w) : h0 ⊥ Y w ≤ w * rk Y := by simpa [l] using (slopesLe_bot Y).h0_le (isSubbundlePair_bot h) w
theorem h0_neutral (h' : Neutral Y') (h : Neutral Y) (l : Y' ≤ Y) (w : ℝ) : h0 Y' Y w = max w 0 * (rk Y - rk Y') := by
  obtain k | k := le_total w 0
  · simpa [k] using (slopesLe_neutral h' Y).h0_eq (w := w) ⟨h'.1, h.1, l⟩
  · simpa [k, h.2, h'.2] using (slopesGe_neutral h Y').h0_eq (w := w) ⟨h'.1, h.1, l⟩

abbrev Alike (Y' Y : L.Sub ι) (Z' Z : L.Sub κ) (C : ℝ) : Prop := HarderNarasimhanLattice.Alike (hn 0) (hn 0) Y' Y Z' Z C

namespace Alike
variable (k : Alike Y' Y Z' Z C)
include k

theorem h0_eq (w : ℝ) : h0 Z' Z w = C * h0 Y' Y w := HarderNarasimhanLattice.Alike.h0_eq k w
theorem h1_eq (w : ℝ) : h1 Z' Z w = C * h1 Y' Y w := HarderNarasimhanLattice.Alike.h1_eq k w
theorem ht_eq : ht Z' - ht Z = C * (ht Y' - ht Y) := by simpa only [deg_zero, neg_sub_neg] using k.degree_eq
theorem le (H : SlopesLe 0 Y' Y a) : SlopesLe 0 Z' Z a := HarderNarasimhanLattice.Alike.le k H
theorem ge (H : SlopesGe 0 Y' Y a) : SlopesGe 0 Z' Z a := HarderNarasimhanLattice.Alike.ge k H
theorem symm (n : C ≠ 0) : Alike Z' Z Y' Y C⁻¹ := HarderNarasimhanLattice.Alike.symm k n
theorem trans {X' X : L.Sub μ} {C'} (k' : Alike Z' Z X' X C') : Alike Y' Y X' X (C' * C) := HarderNarasimhanLattice.Alike.trans k k'
theorem rk_step [Complete L] (a : ℝ) : rk (step Z' Z a) - rk Z' = C * (rk (step Y' Y a) - rk Y') := k.rank_step a
theorem slopes_eq [Complete L] : slopes Z' Z = ENNReal.ofReal C • slopes Y' Y := k.law_eq

end Alike

theorem alike_of_map (h : IsSubbundlePair Y' Y) (h' : IsSubbundlePair Z' Z) (e : Y.map f ⊔ Z' = Z) (e' : Y ⊓ Z'.comap f = Y') (d : ht Z' - ht Z ≤ ht Y' - ht Y) :
    Alike Y' Y Z' Z 1 := Mat.Integral.untwisted.mor.alike h h' e e' (by simpa only [deg_zero, neg_sub_neg])
theorem alike_of_sup_inf (h : IsSubbundlePair Y' Y) (h' : IsSubbundlePair X' X) (e : Y ⊔ X' = X) (e' : Y ⊓ X' = Y') (d : ht X' - ht X ≤ ht Y' - ht Y) :
    Alike Y' Y X' X 1 := alike_of_map (f := 1) h h' (by simpa) (by simpa) d
theorem alike_reindex (e : ι ≃ κ) (h : IsSubbundlePair Y' Y) : Alike Y' Y (Y'.reindex e) (Y.reindex e) 1 := (hn_scales_reindex_one e 0 h).toAlike

theorem scales_map_of_injOn (h : IsSubbundlePair Y' Y) (n : Neutral X) (le : Y ≤ X) (inj : X ⊓ ker f = ⊥) : HarderNarasimhanLattice.Scales (hn 0) (hn 0) Y' Y (map f) 1 := by
  have r Y (l : Y ≤ X) : rk (Y.map f) = rk Y := rk_map_eq fun x hx z => inj.le ⟨l hx, z⟩
  refine .of_h1 h zero_le_one (fun Z hZ l l' => ⟨Bdl.map hZ, map_mono f l, map_mono f l', ?_⟩) fun w => by simpa using h1_map_le f h w
  simp [r, l'.trans le, h.3.trans le, ht_map_of_injOn hZ n _ inj, ht_map_of_injOn h.1 n _ inj]

theorem alike_map_of_injOn (h : IsSubbundlePair Y' Y) (n : Neutral X) (le : Y ≤ X) (inj : X ⊓ ker f = ⊥) : Alike Y' Y (Y'.map f) (Y.map f) 1 :=
  (scales_map_of_injOn h n le inj).toAlike

theorem scales_comap (h : IsSubbundlePair Z' Z) (le : Z ≤ map f ⊤) : HarderNarasimhanLattice.Scales (hn 0) (hn 0) Z' Z (comap f) 1 := by
  refine .of_h0 h zero_le_one (fun X hX l l' => ⟨Bdl.comap hX, comap_mono f l, comap_mono f l', ?_⟩) fun w => by simpa using h0_comap_le f h w
  simp [rk_comap, excess_of_ge₂, ht_comap_eq, hX, h.1, l'.trans le, h.3.trans le]

theorem alike_comap (h : IsSubbundlePair Z' Z) (le : Z ≤ map f ⊤) : Alike Z' Z (Z'.comap f) (Z.comap f) 1 := (scales_comap h le).toAlike

section
variable [Complete L] (h : IsSubbundlePair Y' Y)
include h

theorem bundle_step (a : ℝ) : Bdl (step Y' Y a) := (hn 0).step_mem h a
theorem le_step (a : ℝ) : Y' ≤ step Y' Y a := (hn 0).le_step h a
theorem step_le (a : ℝ) : step Y' Y a ≤ Y := (hn 0).step_le h a
theorem subquotient_left_step (a : ℝ) : IsSubbundlePair Y' (step Y' Y a) := (hn 0).pair_step h a
theorem subquotient_step_right (a : ℝ) : IsSubbundlePair (step Y' Y a) Y := (hn 0).step_pair h a
theorem step_anti : Antitone (step Y' Y) := (hn 0).step_anti h
theorem subquotient_step_step_of_le (l : a ≤ b) : IsSubbundlePair (step Y' Y b) (step Y' Y a) := (hn 0).pair_steps h l
theorem slopesGe_step (a : ℝ) : SlopesGe 0 Y' (step Y' Y a) a := (hn 0).ge_step h a
theorem slopesLe_step (a : ℝ) : SlopesLe 0 (step Y' Y a) Y a := (hn 0).le_quot_step h a

theorem h0_step (a : ℝ) : h0 Y' Y (-a) = ht Y' - ht (step Y' Y a) - a * (rk (step Y' Y a) - rk Y') :=
  ((hn 0).h0_step h a).trans (by simp only [deg_zero, neg_sub_neg, hn_zero_step_eq_step])
theorem h1_step (a : ℝ) : h1 Y' Y (-a) = ht Y - ht (step Y' Y a) + a * (rk Y - rk (step Y' Y a)) := by linarith [h0_step h a, h0_sub_h1 Y' Y (-a)]
theorem ht_step_le_left (a : ℝ) : ht (step Y' Y a) ≤ ht Y' - a * (rk (step Y' Y a) - rk Y') := by linarith [h0_step h a, h0_nonneg h (-a)]
theorem ht_step_le_right (a : ℝ) : ht (step Y' Y a) ≤ ht Y + a * (rk Y - rk (step Y' Y a)) := by linarith [h1_step h a, h1_nonneg h (-a)]

theorem le_step_of_max (hX : Bdl X) (l : Y' ≤ X) (l' : X ≤ Y) (H : h0 Y' Y (-a) ≤ ht Y' - ht X - a * (rk X - rk Y')) : X ≤ step Y' Y a :=
  (hn 0).le_step_of_max h hX l l' (H.trans_eq (by simp only [deg_zero, neg_sub_neg]))
theorem SlopesGe.le_step (H : SlopesGe 0 X' X a) (hX : IsSubbundlePair X' X) (l : X' ≤ step Y' Y a) (l' : X ≤ Y) : X ≤ step Y' Y a :=
  (hn_ge.2 H).le_step h hX l l'
theorem step_eq_right : step Y' Y a = Y ↔ SlopesGe 0 Y' Y a := (hn 0).step_eq_right h
theorem step_eq_left (H : SlopesLe 0 Y' Y a) (l : a < b) : step Y' Y b = Y' := (hn 0).step_eq_left h H l
theorem step_sub_step (a b : ℝ) : step Y' (step Y' Y a) b = step Y' Y (max a b) := (hn 0).step_sub_step h a b
theorem step_quot_step (a b : ℝ) : step (step Y' Y a) Y b = step Y' Y (min a b) := (hn 0).step_quot_step h a b

theorem map_step_le (h' : IsSubbundlePair Z' Z) (l' : Y'.map f ≤ Z') (l : Y.map f ≤ Z) (a : ℝ) : (step Y' Y a).map f ≤ step Z' Z a :=
  Mat.Integral.untwisted.mor.step h h' l' l a
theorem step_mono (h' : IsSubbundlePair X' X) (l' : Y' ≤ X') (l : Y ≤ X) (a : ℝ) : step Y' Y a ≤ step X' X a := (hn 0).mor_id.step h h' l' l a
theorem step_reindex (e : ι ≃ κ) (a : ℝ) : step (Y'.reindex e) (Y.reindex e) a = (step Y' Y a).reindex e := (hn_scales_reindex_one e 0 h).step_eq a

theorem h0_add_le (w v : ℝ) : h0 Y' Y w + (v - w) * (rk (step Y' Y (-w)) - rk Y') ≤ h0 Y' Y v := (hn 0).exists_subgradient h w v
theorem h0_sub_h0 (v w : ℝ) : h0 Y' Y w - h0 Y' Y v = ∫ u in v..w, rk (step Y' Y (-u)) - rk Y' := (hn 0).h0_sub_h0 h v w

theorem mul_step_le (a w : ℝ) : (a + w) * (rk (step Y' Y a) - rk Y') ≤ h0 Y' Y w := (hn 0).mul_step_le h a w
theorem mul_quot_step_le (a w : ℝ) : (-a - w) * (rk Y - rk (step Y' Y a)) ≤ h1 Y' Y w := (hn 0).mul_quot_step_le h a w
theorem mul_step_le_ht (a : ℝ) : a * (rk (step Y' Y a) - rk Y') ≤ ht Y' := by linarith [ht_step_le_left h a, ht_nonneg (bundle_step h a)]
theorem mul_quot_step_le_ht (a : ℝ) : a * (rk Y - rk (step Y' Y (-a))) ≤ ht Y := by linarith [ht_step_le_right h (-a), ht_nonneg (bundle_step h (-a))]

theorem tendsto_step_atTop : Tendsto (step Y' Y) atTop (𝓝 Y') :=
  tendsto_iff_dist_tendsto_zero.2 <| by simpa [dist_comm _ Y', dist_of_le (le_step h _)] using ((hn 0).tendsto_step_atTop h).sub_const (rk Y')
theorem tendsto_step_atBot : Tendsto (step Y' Y) atBot (𝓝 Y) :=
  tendsto_iff_dist_tendsto_zero.2 <| by simpa [dist_of_le (step_le h _)] using ((hn 0).tendsto_step_atBot h).const_sub (rk Y)
theorem tendsto_step (a : ℝ) : Tendsto (step Y' Y) (𝓝[≤] a) (𝓝 (step Y' Y a)) :=
  tendsto_iff_dist_tendsto_zero.2 <| (tendsto_sub_nhds_zero_iff.2 ((hn 0).tendsto_step h a)).congr' <|
    eventually_nhdsWithin_of_forall fun _ l => (dist_of_le (step_anti h l)).symm.trans (dist_comm ..)
theorem tendsto_h0 : Tendsto (h0 Y' Y) atBot (𝓝 0) := (hn 0).tendsto_h0 h (HarderNarasimhanLattice.saturated _ _ _)
theorem tendsto_h1 : Tendsto (h1 Y' Y) atTop (𝓝 0) := (hn 0).tendsto_h1 h

theorem slopes_Ici (a : ℝ) : (slopes Y' Y).real (.Ici a) = rk (step Y' Y a) - rk Y' := (hn 0).law_Ici h a
theorem slopes_Iio (a : ℝ) : (slopes Y' Y).real (.Iio a) = rk Y - rk (step Y' Y a) := (hn 0).law_Iio h a
theorem slopes_univ : (slopes Y' Y).real .univ = rk Y - rk Y' := (hn 0).law_univ h
theorem slopes_step (a : ℝ) : slopes Y' (step Y' Y a) = (slopes Y' Y).restrict (.Ici a) := (hn 0).law_step h a
theorem slopes_quot_step (a : ℝ) : slopes (step Y' Y a) Y = (slopes Y' Y).restrict (.Iio a) := (hn 0).law_quot_step h a
theorem integrable_slopes : Integrable (fun x => x) (slopes Y' Y) := (hn 0).integrable_law h (HarderNarasimhanLattice.saturated _ _ _)
theorem integral_slopes : ∫ x, x ∂slopes Y' Y = ht Y' - ht Y :=
  ((hn 0).integral_law h (HarderNarasimhanLattice.saturated _ _ _)).trans (by simp only [deg_zero, neg_sub_neg])
theorem h0_eq_integral (w : ℝ) : h0 Y' Y w = ∫ x, max (x + w) 0 ∂slopes Y' Y := (hn 0).h0_eq_integral h (HarderNarasimhanLattice.saturated _ _ _) w
theorem h1_eq_integral (w : ℝ) : h1 Y' Y w = ∫ x, max (-x - w) 0 ∂slopes Y' Y := (hn 0).h1_eq_integral h (HarderNarasimhanLattice.saturated _ _ _) w
theorem slopes_eq {m : Measure ℝ} [IsFiniteMeasure m] (i : Integrable (fun x => x) m) (H : ∀ w, h0 Y' Y w = ∫ x, max (x + w) 0 ∂m) :
    slopes Y' Y = m := (hn 0).law_eq h (HarderNarasimhanLattice.saturated _ _ _) i H
theorem slopesLe_iff_ae : SlopesLe 0 Y' Y a ↔ ∀ᵐ x ∂slopes Y' Y, x ≤ a := (hn 0).le_iff_ae h (HarderNarasimhanLattice.saturated _ _ _)
theorem slopesGe_iff_ae : SlopesGe 0 Y' Y a ↔ ∀ᵐ x ∂slopes Y' Y, a ≤ x := (hn 0).ge_iff_ae h (HarderNarasimhanLattice.saturated _ _ _)

theorem h0_prod (h' : IsSubbundlePair Z' Z) (w : ℝ) : h0 (Y'.prod Z') (Y.prod Z) w = h0 Y' Y w + h0 Z' Z w := by
  have := (hn_h0_and_step_prod 0 0 h h').1 w; rwa [Sum.elim_zero_zero] at this
theorem step_prod (h' : IsSubbundlePair Z' Z) (a : ℝ) : step (Y'.prod Z') (Y.prod Z) a = (step Y' Y a).prod (step Z' Z a) := by
  have := (hn_h0_and_step_prod 0 0 h h').2 a; rwa [Sum.elim_zero_zero] at this
theorem h1_prod (h' : IsSubbundlePair Z' Z) (w : ℝ) : h1 (Y'.prod Z') (Y.prod Z) w = h1 Y' Y w + h1 Z' Z w := by
  have := h0_sub_h1 (Y'.prod Z') (Y.prod Z) w
  rw [h0_prod h h', ht_prod h.1 h'.1, ht_prod h.2 h'.2, rk_prod, rk_prod] at this; linarith [h0_sub_h1 Y' Y w, h0_sub_h1 Z' Z w]

omit h
theorem h0_pi [Fintype α] {Y' Y : α → L.Sub ι} (h : ∀ k, IsSubbundlePair (Y' k) (Y k)) (w : ℝ) : h0 (pi Y') (pi Y) w = ∑ k, h0 (Y' k) (Y k) w := (hn_h0_and_step_pi 0 h).1 w
theorem step_pi [Fintype α] {Y' Y : α → L.Sub ι} (h : ∀ k, IsSubbundlePair (Y' k) (Y k)) (a : ℝ) :
    step (pi Y') (pi Y) a = pi fun k => step (Y' k) (Y k) a := (hn_h0_and_step_pi 0 h).2 a
theorem h0_sigma [Fintype α] {ι : α → Type} [∀ k, Finite (ι k)] {Y' Y : ∀ k, L.Sub (ι k)} (h : ∀ k, IsSubbundlePair (Y' k) (Y k)) (w : ℝ) :
    h0 (sigma Y') (sigma Y) w = ∑ k, h0 (Y' k) (Y k) w := (hn_h0_and_step_sigma 0 h).1 w

end

theorem SlopesLe.pi [Finite α] {Y' Y : α → L.Sub ι} (H : ∀ k, SlopesLe 0 (Y' k) (Y k) a) (h : ∀ k, IsSubbundlePair (Y' k) (Y k)) :
    SlopesLe 0 (pi Y') (pi Y) a := .finsetInf (fun k _ => (H k).comap .untwisted (h k)) fun k _ => (h k).comap _

section
variable {L : Lin} [Sited L] [Degrees L] [Invariant L] {Y' Y : L.Sub ι} (g : Equiv.Perm Site) (h : IsSubbundlePair Y' Y)
include h

theorem alike_perm : Alike Y' Y (perm g Y') (perm g Y) 1 := (hn_scales_perm_one g 0 h).toAlike
theorem h0_perm (w : ℝ) : h0 (perm g Y') (perm g Y) w = h0 Y' Y w := by simp [(alike_perm g h).h0_eq]
theorem h1_perm (w : ℝ) : h1 (perm g Y') (perm g Y) w = h1 Y' Y w := by simp [(alike_perm g h).h1_eq]
variable [Complete L]
theorem slopes_perm : slopes (perm g Y') (perm g Y) = slopes Y' Y := by simp [(alike_perm g h).slopes_eq]
theorem step_perm (a : ℝ) : step (perm g Y') (perm g Y) a = perm g (step Y' Y a) := (hn_scales_perm_one g 0 h).step_eq a
theorem on_step {S : Set Site} (o' : On S Y') (o : On S Y) (a : ℝ) : On S (step Y' Y a) := on_harderNarasimhan_step₂ 0 h o' o a

end
end GaussianFoundations
end
end

-- Flow/Defs.lean
section
noncomputable section
namespace GaussianFoundations
open Filter Topology

structure Flow : Type 1 where
  carrier : Type
  [group : Group carrier]
  [metric : MetricSpace carrier]
  [proper : ProperSpace carrier]
  [left : IsIsometricSMul carrier carrier]
  [right : IsIsometricSMul carrierᵐᵒᵖ carrier]
  pos : carrier → ℝ
  pos_mul : ∀ z z', pos (z * z') = pos z + pos z'
  abs_pos_sub_le : ∀ z z', |pos z - pos z'| ≤ dist z z'
  isCompact_ker : IsCompact {z | pos z = 0}
  real : ℝ → carrier
  real_add : ∀ s t, real (s + t) = real s * real t
  pos_real : ∀ t, pos (real t) = t
  real_comm : ∀ t z, real t * z = z * real t
  dist_real : ∀ s t, dist (real s) (real t) = |s - t|

namespace Flow

instance : CoeSort Flow Type := ⟨carrier⟩

instance fgx8_2 : FoundationFieldType (@group) := @group
instance fgx8_3 : FoundationFieldType (@metric) := @metric
instance fgx8_4 : FoundationFieldType (@proper) := @proper
instance fgx8_5 : FoundationFieldType (@left) := @left
instance fgx8_6 : FoundationFieldType (@right) := @right
@[simp] alias fgx8_7 := pos_mul
@[simp] alias fgx8_8 := pos_real
@[simp] alias fgx8_9 := dist_real

variable (Z : Flow)

theorem dist_mul_mul_le (a b a' b' : Z) : dist (a * b) (a' * b') ≤ dist a a' + dist b b' := by
  simpa using dist_triangle (a * b) (a' * b) (a' * b')

instance : IsUniformGroup Z where
  uniformContinuous_div := (LipschitzWith.of_dist_le_mul (K := 2) fun p q : Z × Z => by
    have := Z.dist_mul_mul_le p.1 p.2⁻¹ q.1 q.2⁻¹
    rw [dist_inv_inv] at this
    rw [div_eq_mul_inv, div_eq_mul_inv, Prod.dist_eq]
    push_cast
    linarith [le_max_left (dist p.1 q.1) (dist p.2 q.2), le_max_right (dist p.1 q.1) (dist p.2 q.2)] :
    LipschitzWith 2 fun p : Z × Z => p.1 / p.2).uniformContinuous

instance : IsTopologicalGroup Z := inferInstance

def posHom : Z →* Multiplicative ℝ := .mk' (fun z => .ofAdd (Z.pos z)) Z.pos_mul

def realHom : Multiplicative ℝ →* Z := .mk' (fun t => Z.real t.toAdd) fun _ _ => Z.real_add _ _

@[simp] theorem pos_one : Z.pos 1 = 0 := map_one Z.posHom
@[simp] theorem pos_inv (z : Z) : Z.pos z⁻¹ = -Z.pos z := map_inv Z.posHom z
@[simp] theorem pos_div (z z' : Z) : Z.pos (z / z') = Z.pos z - Z.pos z' := map_div Z.posHom z z'
@[simp] theorem pos_pow (z : Z) (n : ℕ) : Z.pos (z ^ n) = n * Z.pos z := by
  rw [← nsmul_eq_mul]; exact map_pow Z.posHom z n
@[simp] theorem pos_zpow (z : Z) (n : ℤ) : Z.pos (z ^ n) = n * Z.pos z := by
  rw [← zsmul_eq_mul]; exact map_zpow Z.posHom z n

@[simp] theorem real_zero : Z.real 0 = 1 := map_one Z.realHom
theorem real_neg (t : ℝ) : Z.real (-t) = (Z.real t)⁻¹ := map_inv Z.realHom (.ofAdd t)
theorem real_sub (s t : ℝ) : Z.real (s - t) = Z.real s / Z.real t := map_div Z.realHom (.ofAdd s) (.ofAdd t)
theorem real_nat_mul (n : ℕ) (t : ℝ) : Z.real (n * t) = Z.real t ^ n := by
  rw [← nsmul_eq_mul]; exact map_pow Z.realHom (.ofAdd t) n

theorem lipschitz_pos : LipschitzWith 1 Z.pos := .mk_one Z.abs_pos_sub_le
theorem isometry_real : Isometry Z.real := .of_dist_eq Z.dist_real
theorem continuous_pos : Continuous Z.pos := Z.lipschitz_pos.continuous
theorem continuous_real : Continuous Z.real := Z.isometry_real.continuous

def exp (z : Z) : ℝ := Real.exp (Z.pos z)

theorem exp_pos (z : Z) : 0 < Z.exp z := Real.exp_pos _
@[simp] theorem exp_one : Z.exp 1 = 1 := by simp [exp]
@[simp] theorem exp_mul (z z' : Z) : Z.exp (z * z') = Z.exp z * Z.exp z' := by simp [exp, Real.exp_add]
@[simp] theorem exp_inv (z : Z) : Z.exp z⁻¹ = (Z.exp z)⁻¹ := by simp [exp, Real.exp_neg]
@[simp] theorem exp_real (t : ℝ) : Z.exp (Z.real t) = Real.exp t := by simp [exp]
theorem continuous_exp : Continuous Z.exp := Z.continuous_pos.rexp

def ker : Subgroup Z := Z.posHom.ker

@[simp] theorem mem_ker {z : Z} : z ∈ Z.ker ↔ Z.pos z = 0 := Iff.rfl
instance : Z.ker.Normal := Z.posHom.normal_ker
instance : CompactSpace Z.ker := isCompact_iff_compactSpace.1 Z.isCompact_ker

def phase : Z →* Z := .mk' (fun z => Z.real (-Z.pos z) * z) fun z z' => by
  rw [pos_mul, neg_add, real_add, mul_assoc, mul_assoc, ← mul_assoc z, ← Z.real_comm _ z, mul_assoc]

theorem phase_apply (z : Z) : Z.phase z = Z.real (-Z.pos z) * z := rfl
@[simp] theorem pos_phase (z : Z) : Z.pos (Z.phase z) = 0 := by simp [phase_apply]
@[simp] theorem real_mul_phase (z : Z) : Z.real (Z.pos z) * Z.phase z = z := by simp [phase_apply, real_neg]
theorem continuous_phase : Continuous Z.phase := by
  change Continuous fun z => Z.real (-Z.pos z) * z
  exact (Z.continuous_real.comp Z.continuous_pos.neg).mul continuous_id

def Lie : Prop := ∃ V ∈ 𝓝 (1 : Z), ∀ S : Subgroup Z, (S : Set Z) ⊆ V → S = ⊥

structure Hom (Z Z' : Flow) extends Z →ₜ* Z' where
  surjective' : Function.Surjective toFun
  pos_map' : ∀ z, Z'.pos (toFun z) = Z.pos z
  map_real' : ∀ t, toFun (Z.real t) = Z'.real t

namespace Hom
variable {Z} {Z' Z'' : Flow}

instance : FunLike (Hom Z Z') Z Z' where
  coe f := f.toFun
  coe_injective := by rintro ⟨f, _⟩ ⟨g, _⟩ h; obtain rfl : f = g := DFunLike.coe_injective h; rfl

instance : MonoidHomClass (Hom Z Z') Z Z' where
  map_one f := f.map_one'
  map_mul f := f.map_mul'

instance : ContinuousMapClass (Hom Z Z') Z Z' where
  map_continuous f := f.continuous_toFun

variable (f : Hom Z Z')

theorem surjective : Function.Surjective f := f.surjective'
@[simp] theorem pos_map (z : Z) : Z'.pos (f z) = Z.pos z := f.pos_map' z
@[simp] theorem exp_map (z : Z) : Z'.exp (f z) = Z.exp z := by simp [exp]
@[simp] theorem map_real (t : ℝ) : f (Z.real t) = Z'.real t := f.map_real' t

variable (Z) in
def id : Hom Z Z := ⟨.id Z, Function.surjective_id, fun _ => rfl, fun _ => rfl⟩

def comp (g : Hom Z' Z'') (f : Hom Z Z') : Hom Z Z'' :=
  ⟨g.1.comp f.1, g.surjective.comp f.surjective, fun z => (g.pos_map _).trans (f.pos_map z),
    fun t => (congrArg g (f.map_real t)).trans (g.map_real t)⟩

@[simp] theorem id_apply (z : Z) : id Z z = z := rfl
@[simp] theorem comp_apply (g : Hom Z' Z'') (z : Z) : g.comp f z = g (f z) := rfl

end Hom
end Flow
end GaussianFoundations
end
end

-- Flow/HaarVolume.lean
section
noncomputable section
namespace GaussianFoundations.Flow
open Filter Topology MeasureTheory Measure Set
open scoped Pointwise

variable (Z : Flow)

theorem isCompact_preimage_pos {s : Set ℝ} (h : IsCompact s) : IsCompact (Z.pos ⁻¹' s) :=
  ((h.image Z.continuous_real).mul Z.isCompact_ker).of_isClosed_subset (h.isClosed.preimage Z.continuous_pos)
    fun z m => ⟨_, ⟨_, m, rfl⟩, _, Z.pos_phase z, Z.real_mul_phase z⟩

theorem isCompact_setOf_pos_mem_Icc (a b : ℝ) : IsCompact {z | a ≤ Z.pos z ∧ Z.pos z ≤ b} := Z.isCompact_preimage_pos isCompact_Icc

theorem isProperMap_pos : IsProperMap Z.pos :=
  isProperMap_iff_isCompact_preimage.2 ⟨Z.continuous_pos, fun _ => Z.isCompact_preimage_pos⟩

def unitSlab : TopologicalSpace.PositiveCompacts Z :=
  ⟨⟨Z.pos ⁻¹' Icc 0 1, Z.isCompact_setOf_pos_mem_Icc 0 1⟩, Z.real (1 / 2),
    interior_maximal (preimage_mono Ioo_subset_Icc_self) (isOpen_Ioo.preimage Z.continuous_pos) (by norm_num)⟩

instance : MeasurableSpace Z := borel Z
instance : BorelSpace Z := ⟨rfl⟩
instance : MeasureSpace Z := ⟨haarMeasure Z.unitSlab⟩
instance : IsHaarMeasure (volume : Measure Z) := isHaarMeasure_haarMeasure _

theorem measurable_pos : Measurable Z.pos := Z.continuous_pos.measurable
theorem measurable_exp : Measurable Z.exp := Z.continuous_exp.measurable

theorem measurePreserving_pos : MeasurePreserving Z.pos := by
  refine ⟨Z.measurable_pos, ?_⟩
  have : IsFiniteMeasureOnCompacts (volume.map Z.pos) := ⟨fun s h => by
    rw [map_apply Z.measurable_pos h.measurableSet]; exact (Z.isCompact_preimage_pos h).measure_lt_top⟩
  have : IsAddLeftInvariant (volume.map Z.pos) := ⟨fun t => by
    conv_rhs => rw [← map_mul_left_eq_self volume (Z.real t)]
    rw [Measure.map_map (by fun_prop) Z.measurable_pos, Measure.map_map Z.measurable_pos (by fun_prop)]
    simp [Function.comp_def]⟩
  rw [addHaarMeasure_unique (volume.map Z.pos) .Icc01, addHaarMeasure_eq_volume,
    map_apply Z.measurable_pos TopologicalSpace.PositiveCompacts.Icc01.isCompact.measurableSet]
  convert one_smul ENNReal (volume : Measure ℝ)
  exact haarMeasure_self (K₀ := Z.unitSlab)

theorem volume_preimage_pos {s : Set ℝ} (h : MeasurableSet s) : volume (Z.pos ⁻¹' s) = volume s :=
  Z.measurePreserving_pos.measure_preimage h.nullMeasurableSet

theorem volume_setOf_pos_mem_Ico (a b : ℝ) : volume {z | a ≤ Z.pos z ∧ Z.pos z < b} = ENNReal.ofReal (b - a) :=
  (Z.volume_preimage_pos measurableSet_Ico).trans Real.volume_Ico

theorem volume_pos_mem_Icc (a b : ℝ) : volume {z | a ≤ Z.pos z ∧ Z.pos z ≤ b} = ENNReal.ofReal (b - a) :=
  (Z.volume_preimage_pos measurableSet_Icc).trans Real.volume_Icc

theorem volume_pos_mem_Ico_zero_one : volume {z | 0 ≤ Z.pos z ∧ Z.pos z < 1} = 1 := by simp [volume_setOf_pos_mem_Ico]

theorem eq_smul_volume (μ : Measure Z) [SigmaFinite μ] [IsMulLeftInvariant μ] : μ = μ (Z.pos ⁻¹' Icc 0 1) • volume := by
  have h := haarMeasure_unique μ Z.unitSlab
  exact h

theorem eq_volume (μ : Measure Z) [IsMulLeftInvariant μ] (h : MeasurePreserving Z.pos μ) : μ = volume := by
  have := h.sigmaFinite
  rw [Z.eq_smul_volume μ, h.measure_preimage measurableSet_Icc.nullMeasurableSet]
  simp

private theorem preserving {X : Type} [MeasurableSpace X] {μ : Measure X} {f : X → Z} (m : Measurable f)
    (h : MeasurePreserving (fun x => Z.pos (f x)) μ) : MeasurePreserving Z.pos (μ.map f) :=
  ⟨Z.measurable_pos, (Measure.map_map Z.measurable_pos m).trans h.map_eq⟩

instance : IsMulRightInvariant (volume : Measure Z) :=
  ⟨fun g => Z.eq_volume _ (Z.preserving (by fun_prop) (by
    simpa [Function.comp_def] using (measurePreserving_add_right volume (Z.pos g)).comp Z.measurePreserving_pos))⟩

instance : IsInvInvariant (volume : Measure Z) :=
  ⟨Z.eq_volume _ (Z.preserving measurable_inv (by
    simpa [Function.comp_def] using (measurePreserving_neg volume).comp Z.measurePreserving_pos))⟩

instance : NullSingletonClass (volume : Measure Z) :=
  ⟨fun z => measure_mono_null (t := Z.pos ⁻¹' {Z.pos z}) (by simp) (by simp [Z.volume_preimage_pos])⟩

namespace Hom
variable {Z} {Z' : Flow} (f : Hom Z Z')

theorem measurePreserving : MeasurePreserving f := by
  have m := (map_continuous f).measurable
  have : IsMulLeftInvariant (volume.map f) := isMulLeftInvariant_map ⟨f, map_mul f⟩ m f.surjective
  exact ⟨m, Z'.eq_volume _ (Z'.preserving m (by simpa using Z.measurePreserving_pos))⟩

theorem isProperMap : IsProperMap f :=
  isProperMap_of_comp_of_t2 (map_continuous f) Z'.continuous_pos (by simpa [Function.comp_def] using Z.isProperMap_pos)

theorem isOpenMap : IsOpenMap f := MonoidHom.isOpenMap_of_sigmaCompact f.toMonoidHom f.surjective (map_continuous f)

theorem isOpenQuotientMap : IsOpenQuotientMap f := ⟨f.surjective, map_continuous f, f.isOpenMap⟩

theorem uniformContinuous : UniformContinuous f := uniformContinuous_of_continuousAt_one f (map_continuous f).continuousAt

end Hom
end GaussianFoundations.Flow
end
end

