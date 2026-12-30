import Conjectures.Bsd.PortErStripZeroFree.L043
import Conjectures.Bsd.PortErStripZeroFree.L058
import Conjectures.Bsd.PortErStripZeroFree.L060
import Conjectures.Bsd.PortErStripZeroFree.L067

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- RiemannRoch/SheafSections.lean
section
noncomputable section
namespace GaussianFoundations.RiemannRochFamily.Tower
open Lin.Sub Filter Topology Sheaf
variable {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {w w' : ℝ} {j k m : ℕ} (Ω : Tower)

def Lifts (Y : Ω.L'.Sub κ) (f : Mat κ ι) (U : Ω.L'.Sub (Fin k × ι)) : Prop :=
  ∀ᶠ m in atTop, ∀ h : k ≤ m, U.map ((Mat.widen h).left ι) ≤ (Ω.Γ m Y).map (f.right (Fin m))

def pieces (k : ℕ) [Core Ω.L'] (F : Ω.L'.Sheaf ι) : Set (Ω.L'.Sub (Fin k × ι)) :=
  {U | Ω.Λ.Strict U ∧ ∃ (κ : Type) (_ : Finite κ) (Y : Ω.L'.Sub κ) (f : Mat κ ι), Ω.Resolved Y ∧ Bdl Y ∧ (sheaf Y).map f ≤ F ∧ Ω.Lifts Y f U}

def sections (k : ℕ) [Core Ω.L'] (F : Ω.L'.Sheaf ι) : Ω.L'.Sub (Fin k × ι) := lub (Ω.pieces k F)

variable {Ω} {Y : Ω.L'.Sub κ} {f : Mat κ ι} {U : Ω.L'.Sub (Fin k × ι)} {g : Equiv.Perm Site}

theorem map_right_right {L : Lin} (V : L.Sub (Fin k × κ)) (f : Mat κ μ) (f' : Mat μ ι) :
    (V.map (f.right (Fin k))).map (f'.right (Fin k)) = V.map ((f'.comp f).right (Fin k)) := by rw [Lin.Sub.map_map]; congr 1; apply GaussianFoundations.Mat.ext; intro _ _; simp

theorem map_widen_right {L : Lin} (V : L.Sub (Fin k × κ)) (f : Mat κ ι) (h : k ≤ m) :
    (V.map (f.right (Fin k))).map ((Mat.widen h).left ι) = (V.map ((Mat.widen h).left κ)).map (f.right (Fin m)) := by
  rw [Lin.Sub.map_map, Lin.Sub.map_map, ← Mat.tens_eq, Mat.tens]

theorem map_widen_widen {L : Lin} (V : L.Sub (Fin j × ι)) (h : j ≤ k) (h' : k ≤ m) :
    (V.map ((Mat.widen h).left ι)).map ((Mat.widen h').left ι) = V.map ((Mat.widen (h.trans h')).left ι) := by
  rw [Lin.Sub.map_map, ← Mat.widen_comp h h']; congr 1; apply GaussianFoundations.Mat.ext; intro _ _; simp only [Mat.comp_app, Mat.left_app]

theorem lifts_of_le (o : On Ω.Sᶜ Y) (h : k ≤ m) (l : U.map ((Mat.widen h).left ι) ≤ (Ω.Γ m Y).map (f.right (Fin m))) : Ω.Lifts Y f U :=
  (eventually_ge_atTop m).mono fun n h' _ => by grw [← map_widen_widen U h h', Lin.Sub.map_mono _ l, map_widen_right, Lin.Sub.map_mono _ (map_le_iff.2 (sec_widen o h').ge)]

theorem Lifts.mono (h : Ω.Lifts Y f U) {Z : Ω.L'.Sub μ} {f'} (e : Mat κ μ) (o : On Ω.Sᶜ Y) (o' : On Ω.Sᶜ Z) (l : Y.map e ≤ Z) (c : Mat.comp f' e = f) :
    Ω.Lifts Z f' U := Eventually.mono h fun m h l' => by grw [h l', Γ, Γ, ← Lin.Sub.map_mono _ (map_sec_le e o o' l), map_right_right, c]

theorem Γ_inf_Δ (o : On Ω.Sᶜ Y) (l : w ≤ m) : Ω.Γ m Y ⊓ Ω.Δ m w (Y ⊓ Lin.Sub.ker f) = Ω.Γ m Y ⊓ ((Ω.T m w).left ι).comap (f.right (Fin m)) := by
  rw [Δ, sec_inf o (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))), sec_comap f (by simp), ← Δ_bot l, ← inf_assoc, inf_of_le_left (Γ_le o)]

theorem rk_map_inf (o : On Ω.Sᶜ Y) (l : w ≤ m) :
    rk ((Ω.Γ m Y).map (f.right (Fin m)) ⊓ (Ω.T m w).left ι) = Ω.g m (Y ⊓ Lin.Sub.ker f) Y w - rk (Ω.Γ m (Y ⊓ Lin.Sub.ker f)) := by
  have e : Ω.Γ m (Y ⊓ Lin.Sub.ker f) = Ω.Γ m Y ⊓ Lin.Sub.ker (f.right (Fin m)) := by rw [Γ, sec_inf o (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))), sec_comap f (by simp)]; simp
  rw [Tower.g, Γ_inf_Δ o l, ← rk_exact (f.right (Fin m)) (Ω.Γ m Y ⊓ _), map_inf_comap, inf_assoc,
    inf_of_le_right (Lin.Sub.comap_mono (f.right (Fin m)) bot_le), e]; ring

theorem rk_comap_inf (V : Ω.L'.Sub (Fin m × ι)) (h : k ≤ m) (l : w ≤ k) :
    rk (V.comap ((Mat.widen h).left ι) ⊓ (Ω.T k w).left ι) = rk (V ⊓ (Ω.T m w).left ι) := by
  rw [← rk_map_widen h, inf_comm, map_inf_comap, ← left_map, Ω.map_T h l, inf_comm]

variable [Sheaves Ω.L'] {F G : Ω.L'.Sheaf ι}

theorem rising_pieces (k) (F : Ω.L'.Sheaf ι) : Rising (Ω.pieces k F) := by
  refine ⟨⟨⊥, by simp, ι, ‹_›, ⊥, 1, by simp [Lifts]⟩, ?_⟩
  rintro U ⟨s, _, _, Y, f, r, b, l, h⟩ V ⟨s', _, _, Y', f', r', b', l', h'⟩
  have p := Class.prod _ r r'
  refine ⟨U ⊔ V, ⟨by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))), _, inferInstance, Y.prod Y', f.copair f', p, by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))), ?_, ?_⟩, by simp⟩
  · rw [sheaf_prod b b', map_copair_prod]; exact sup_le l l'
  filter_upwards [h.mono (f' := f.copair f') .inl r.1 p.1 (by simp [map_inl]) (by apply GaussianFoundations.Mat.ext; intro _ _; simp),
    h'.mono (f' := f.copair f') .inr r'.1 p.1 (by simp [map_inr]) (by apply GaussianFoundations.Mat.ext; intro _ _; simp)] with m a b h
  rw [Lin.Sub.map_sup]; exact sup_le (a h) (b h)

theorem strict_sections : Ω.Λ.Strict (Ω.sections k F) := (rising_pieces k F).induction (Ω.Λ.closed_strict _) fun _ => And.left

theorem le_sections (s : Ω.Λ.Strict U) (r : Ω.Resolved Y) (b : Bdl Y) (l : (sheaf Y).map f ≤ F) (h : Ω.Lifts Y f U) : U ≤ Ω.sections k F :=
  (rising_pieces k F).le ⟨s, _, ‹_›, Y, f, r, b, l, h⟩

theorem map_sections_le (e : Mat ι μ) {G} (l : F.map e ≤ G) : (Ω.sections k F).map (e.right (Fin k)) ≤ Ω.sections k G := by
  refine map_le_iff.2 ((rising_pieces k F).lub_le ?_)
  rintro U ⟨s, _, _, Y, f, r, b, l', h⟩
  exact map_le_iff.1 (le_sections (f := e.comp f) (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) r b (by grw [← Lin.Sub.map_map, Lin.Sub.map_mono _ l', l])
    (Eventually.mono h fun m h l => by grw [map_widen_right, Lin.Sub.map_mono _ (h l), map_right_right]))

theorem sections_mono (l : F ≤ G) : Ω.sections k F ≤ Ω.sections k G :=
  (rising_pieces k F).lub_le fun _ ⟨s, _, _, _, _, r, b, l', h⟩ => le_sections s r b (l'.trans l) h

theorem Γ_le_sections (r : Ω.Resolved Y) (b : Bdl Y) : Ω.Γ k Y ≤ Ω.sections k (sheaf Y) :=
  le_sections (f := 1) (strict_sec r.1) r b (by simp) (lifts_of_le r.1 le_rfl (by apply le_of_eq; congr 1; apply GaussianFoundations.Mat.ext; intro _ _; simp))

theorem sections_le_Γ (o : On Ω.Sᶜ (sat F)) : Ω.sections k F ≤ Ω.Γ k (sat F) := (rising_pieces k F).lub_le <| by
  rintro U ⟨s, _, _, Y, f, r, b, l, h⟩
  obtain ⟨m, h, l'⟩ := (h.and (eventually_ge_atTop k)).exists
  rw [Γ, ← sec_widen o l', ← map_le_iff]
  exact (h l').trans (map_sec_le f r.1 o (by simpa [b] using sat.mono l))

theorem inf_comap_le (e : Mat ι μ) (G : Ω.L'.Sheaf μ) :
    Ω.sections k F ⊓ (Ω.sections k G).comap (e.right (Fin k)) ≤ Ω.sections k (F ⊓ G.comap e) := by
  refine (rising_pieces k F).induction (p := fun U => U ⊓ _ ≤ _) (isClosed_le (by fun_prop) continuous_const) ?_
  rintro U ⟨s, _, _, Y, f, r, b, l, h⟩
  refine (rising_pieces k G).induction (p := fun V => U ⊓ V.comap _ ≤ _) (isClosed_le (continuous_const.inf (Lin.Sub.continuous_comap _)) continuous_const) ?_
  rintro V ⟨s', _, _, Y', f', r', b', l', h'⟩
  have o := r.1
  have o' := r'.1
  refine le_sections (Y := Y.prod Y' ⊓ Lin.Sub.ker (f'.comp .snd - (e.comp f).comp .fst)) (f := f.comp .fst) (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) ?_ ?_
  · rw [sheaf_inf (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))), sheaf_prod b b', sheaf_ker, map_le_iff]
    intro x; simp only [mem_inf, mem_prod, Lin.Sub.mem_comap, Lin.Sub.mem_bot, Mat.sub_app, Mat.comp_app, Mat.pull_app, sub_eq_zero]
    exact fun m => ⟨l ⟨_, m.1.1, rfl⟩, l' ⟨_, m.1.2, m.2⟩⟩
  filter_upwards [h, h'] with m h h' le x hx
  obtain ⟨y, hy, rfl⟩ := h le (Lin.Sub.map_mono _ inf_le_left hx)
  have : ((U ⊓ V.comap (e.right (Fin k))).map ((Mat.widen le).left ι)).map (e.right (Fin m)) ≤ (Ω.Γ m Y').map (f'.right (Fin m)) := by
    grw [← map_widen_right, map_inf_comap, Lin.Sub.map_mono _ inf_le_right, h' le]
  obtain ⟨y', hy', eq⟩ := this ⟨_, hx, rfl⟩
  rw [Γ, sec_inf (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))), Lin.Sub.prod, sec_inf (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))), sec_comap _ o, sec_comap _ o', sec_comap _ (by simp)]
  refine Lin.Sub.mem_map.2 ⟨fun p => p.2.elim (fun i => y (p.1, i)) fun i => y' (p.1, i), ?_, by simp⟩
  simp only [mem_inf, Lin.Sub.mem_comap, Γ_bot]
  exact ⟨⟨by simpa using hy, by simpa using hy'⟩, by simpa [funext_iff, sub_eq_zero] using eq⟩

theorem sections_top : Ω.sections k (⊤ : Ω.L'.Sheaf ι) = ⊤ := by simpa using Γ_le_sections (k := k) (Y := (⊤ : Ω.L'.Sub ι)) (by simp) (by simp)

theorem sections_inf : Ω.sections k (F ⊓ G) = Ω.sections k F ⊓ Ω.sections k G :=
  le_antisymm (le_inf (sections_mono inf_le_left) (sections_mono inf_le_right)) fun x m => by
    simpa using inf_comap_le (k := k) (F := F) 1 G (show x ∈ _ by simpa using m)

theorem sections_comap (f : Mat κ ι) : Ω.sections k (F.comap f) = (Ω.sections k F).comap (f.right (Fin k)) :=
  le_antisymm (map_le_iff.1 (map_sections_le f (map_le_iff.2 le_rfl))) (by simpa [sections_top] using inf_comap_le (k := k) (F := ⊤) f F)

theorem sections_widen (le : j ≤ k) : (Ω.sections k F).comap ((Mat.widen le).left ι) = Ω.sections j F := by
  refine le_antisymm ((rising_pieces k F).induction (p := fun U => U.comap _ ≤ _) (isClosed_le (Lin.Sub.continuous_comap _) continuous_const) ?_)
    ((rising_pieces j F).lub_le ?_) <;> rintro U ⟨s, _, _, Y, f, r, b, l, h⟩
  · refine le_sections (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) r b l ?_
    filter_upwards [h, eventually_ge_atTop k] with m h l _
    grw [← map_widen_widen _ le l, map_comap_eq, Lin.Sub.map_mono _ inf_le_right, h l]
  · exact map_le_iff.1 (le_sections (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) r b l (Eventually.mono h fun m h l => (map_widen_widen ..).le.trans (h _)))

theorem perm_sections_le (e : ∀ s ∈ Ω.S, g s = s) (F : Ω.L'.Sheaf ι) : perm g (Ω.sections k F) ≤ Ω.sections k (move g F) := by
  refine (rising_pieces k F).induction (p := fun U => perm g U ≤ _) (isClosed_le (perm g).continuous continuous_const) ?_
  rintro U ⟨s, _, _, Y, f, r, b, l, h⟩
  refine le_sections (f := f) (Ω.Λ.strict_perm g s) (resolved_perm e r) (by simpa) (by simpa using (move g).mono l) (Eventually.mono h fun m h l => ?_)
  grw [Γ, ← Lin.Sub.map_mono _ (perm_sec_le r.1 e), ← Hom.map_map, ← Hom.map_map]; exact Lax.mono _ (h l)

theorem sections_move (e : ∀ s ∈ Ω.S, g s = s) : Ω.sections k (move g F) = perm g (Ω.sections k F) := by
  refine le_antisymm ((perm g⁻¹).le_iff.1 ?_) (perm_sections_le e F)
  simpa using perm_sections_le (k := k) (g := g⁻¹) (fun s m => Equiv.Perm.inv_eq_iff_eq.2 (e s m).symm) (move g F)

theorem rk_sections (d : images Ω.Resolved F) (le : w ≤ k) : rk (Ω.sections k F ⊓ (Ω.T k w).left ι) = H0 ⊥ F w := by
  refine le_antisymm ((rising_pieces k F).induction (p := fun U => rk (U ⊓ _) ≤ _) (isClosed_le (continuous_rk.comp (continuous_id.inf continuous_const)) continuous_const) ?_) ?_
  · rintro U ⟨s, _, _, Y, f, r, b, l, h⟩
    obtain ⟨m, h, l'⟩ := (h.and (eventually_ge_atTop k)).exists
    have le' := le.trans (Nat.cast_le.2 l')
    grw [rk_mono (inf_le_inf_right _ (map_le_iff.1 (h l'))), rk_comap_inf _ l' le, rk_map_inf r.1 le', ← H0_sub_le bot_le l, H0_map_sheaf f b]
    linarith [g_le (B := Y ⊓ Lin.Sub.ker f) ⟨by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))), b, inf_le_left⟩ (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) r.1 le']
  obtain ⟨_, _, Y, f, r, b, rfl⟩ := d
  rw [H0_map_sheaf f b]
  refine le_of_tendsto (tendsto_g ⟨by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))), b, inf_le_left⟩ (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) r w) ((eventually_ge_atTop k).mono fun m l => ?_)
  rw [← rk_map_inf r.1 (le.trans (Nat.cast_le.2 l)), ← rk_comap_inf _ l le]
  exact rk_mono (inf_le_inf_right _ (le_sections (Class.comap _ (Class.map _ (strict_sec r.1))) r b le_rfl (lifts_of_le r.1 l (map_le_iff.2 le_rfl))))

theorem sections_strict (s : Ω.Λ.Strict Y) (o : On Ω.Sᶜ Y) : Ω.sections k (sheaf Y) = Y.right (Fin k) := by
  have r := resolved_strict s o
  have c := Ω.Λ.strict_le s
  refine (eq_of_le_of_rk_le ((right_le_Γ s o).trans (Γ_le_sections r c.1)) (le_of_eq ?_)).symm
  simpa [H0_bot_sheaf c.1, h0_neutral Neutral.bot c bot_le] using rk_sections (k := k) (images_sheaf r) le_rfl

theorem generation (f : Mat ι κ) (d : images Ω.Resolved F) (l : w ≤ w') (l' : w' ≤ k) :
    (w' - w) * rk ((sat F).map f) - H1 ⊥ F w ≤ exc ((Ω.sections k F ⊓ (Ω.T k w').left ι).map (f.right (Fin k))) ((Ω.T k w).left κ) := by
  have o := (sat_of_images d).1
  have m : (Ω.T k w).left ι ≤ (Ω.T k w').left ι := left_mono (Ω.T_mono k l)
  have e := Γ_inf_Δ (f := f) o (l.trans l')
  have s := sections_le_Γ (k := k) o
  have a := (excess_mono₃ (a := Ω.sections k F ⊓ (Ω.T k w').left ι ⊓ ((Ω.T k w).left κ).comap (f.right (Fin k))) (by order) le_rfl).trans
    (exc_delta_inf_T_le_mul_rk (B := sat F ⊓ Lin.Sub.ker f) (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) l l')
  have b := rk_sections d (l.trans l')
  rw [excess_eq_rank_sub_rank_inf₂, sub_le_comm] at a
  replace a := (a.trans (rk_mono (by order))).trans b.le
  rw [← excess_comap_eq, excess_eq_rank_sub_rank_inf₂, rk_sections d l']
  have c := H0_sub_H1 ⊥ F w
  have c' := H0_sub_H1 ⊥ F w'
  simp only [Lax.map_bot, rk_bot, ← rk_exact f (sat F)] at c c'
  linarith [H1_nonneg (bot_le (a := F)) w']

def toSections {I : Type*} {A : I → Ω.L'.Sub Unit} (h : ∀ i, ∃ g, Ω.Resolved (perm g (A i))) : Sections Ω.Λ.constants A :=
  have d : Ω.Λ.constants.sheavesOff A Ω.S ≤ images Ω.Resolved := (Constants.sheavesOff_eq Ω.countable).le.trans <| images_mono fun _ _ _ m =>
    regular_off Ω.countable _ closed_resolved hasSteps_resolved (fun _ _ => resolved_perm) (fun _ => resolved_strict)
      (fun i => (h i).imp fun _ r => ⟨r.1, r⟩) m.1 m.2
  { sites := Ω.S
    countable := Ω.countable
    T := Ω.T
    Γ k F := Ω.sections k F
    const_T := Ω.strict_T
    on_T := Ω.on_T
    T_mono := Ω.T_mono
    rk_T := Ω.rk_T
    map_T h _ := Ω.map_T h
    const_Γ _ _ := strict_sections
    Γ_move _ _ _ := sections_move
    Γ_inf _ _ _ _ _ := sections_inf
    Γ_comap _ f _ _ := sections_comap f
    Γ_const _ _ := sections_strict
    comap_widen h _ := sections_widen h
    rk_inf_T m _ := rk_sections (d m)
    generation f _ _ _ _ m _ := generation f (d m) }

end GaussianFoundations.RiemannRochFamily.Tower
end
end

-- RiemannRoch/Main.lean
section
noncomputable section
namespace GaussianFoundations.RiemannRochFamily
open Lin.Sub Filter Topology

namespace Stage
variable {L L' : Lin} [World L] [World L'] {c ε : ℝ} {m : ℕ} (P : Stage L c ε m) {φ : Ext L L'} (k : φ.Conservative)

include k in
theorem hull_le_map {a : ℝ} (p : 0 ≤ a) (R : L.Sub Unit) : hull a R ≤ hull a (φ R) := RiemannRochFamily.le_hull fun K h => by
  linarith [k.hull (R := R) (m := Nat.card Unit - hull a R) p (fun X h => by linarith [hull_le (R := R) p h]) K h]

def map : Stage L' c ε m where
  __ := P
  R := φ P.R
  isBundle_R := φ.bdl_iff.2 P.isBundle_R
  on_R := φ.on_iff.2 P.on_R
  slopes_R := by simpa using (k.slopesLe_iff (isSubbundlePair_top P.isBundle_R)).2 P.slopes_R
  I i := φ (P.I i)
  isBundle_I i := φ.bdl_iff.2 (P.isBundle_I i)
  on_I i := φ.on_iff.2 (P.on_I i)
  slopes_I i := by simpa using (k.slopesLe_iff (isSubbundlePair_top (P.isBundle_I i))).2 (P.slopes_I i)
  ht_I i := (φ.ht_eq (P.isBundle_I i)).le.trans (P.ht_I i)
  alike i j := (P.alike i j).imp fun g h => ⟨h.1, by rw [← φ.map_perm, h.2]⟩
  block d l := by
    have q := isSubbundlePair_bot (Bdl.finsetInf (s := d) fun i _ => P.isBundle_I i)
    have e := slopes_eq (φ.isSubbundlePair_map q) (integrable_slopes q) fun w => (k.h0_eq q w).trans (h0_eq_integral q w)
    have r := slopes_Ici (φ.isSubbundlePair_map q) (c * (ε - d.card * P.D))
    simp only [e, slopes_Ici q] at r
    simp only [Lax.map_bot, rk_bot, sub_zero, Hom.map_finsetInf] at r
    exact r ▸ P.block d l
  K₀ := φ P.K₀
  neutral_K₀ := φ.neutral_iff.2 P.neutral_K₀
  on_K₀ := φ.on_iff.2 P.on_K₀
  rk_K₀ := by simpa using P.rk_K₀
  mul_excess_K0_le := by simpa using P.mul_excess_K0_le
  K i := φ (P.K i)
  neutral_K i := φ.neutral_iff.2 (P.neutral_K i)
  on_K i := φ.on_iff.2 (P.on_K i)
  K₀_le i := φ.mono (P.K₀_le i)
  K_ne_top i := by rw [← φ.map_top, Ne, Emb.eq_iff]; exact P.K_ne_top i
  rk_K i := by simpa using P.rk_K i
  exc_K i := by rw [← Hom.map_sup, Emb.excess_hom_eq]; exact P.exc_K i
  le_hull := P.le_hull.trans (hull_le_map k P.price_pos.le _)
  le_hull_I i := by simpa using (P.le_hull_I i).trans (hull_le_map k P.price_pos.le _)

theorem map_E : (P.map k).E = φ P.E := (φ.map_finsetInf ..).symm

theorem Resolves.map {P : Stage L c ε m} {A} (h : P.Resolves A) (a : Bdl A) : (P.map k).Resolves (φ A) := fun g o => by
  simp only [← φ.map_perm, φ.on_iff] at o ⊢
  obtain ⟨B, X, b, on, d, l, n, r, e⟩ := h g o
  refine ⟨φ B, φ X, φ.bdl_iff.2 b, fun S h => φ.on_iff.2 (on S h), by simpa, by rwa [φ.ht_eq b, φ.ht_eq a], by simpa, ?_, ?_⟩
  · simpa [Stage.map] using r
  · simpa only [Stage.map, ← Hom.map_sup, Emb.excess_hom_eq] using e

theorem E_lt_top (l : ε ≤ 1) : P.E < ⊤ := by
  have D := P.D_pos
  have s : 0 ≤ P.s := le_trans (by positivity) P.le_s
  refine (Finset.inf_le (Finset.left_mem_Ico.2 ?_)).trans_lt (P.K_ne_top _).lt_top
  rw [count, count, sub_zero, sub_neg_eq_add, ← Nat.add_one_le_iff, ← Nat.floor_add_one (by positivity), add_div]
  gcongr; exact (one_le_div D).2 (P.D_le.trans l)

end Stage

theorem Tower.exists_resolved (Ω : Tower) {Z : Flow} {G : Family Z} (h : G.Linear) (φ : ∀ n, Ext G.L (Ω.L n)) {ξ : ℕ → ℝ} (e : ∀ n, Ω.c n = (ξ n).exp)
    {z : ℕ → Z} (dense : DenseRange z) (resolves : ∀ n, ∀ i < n, (Ω.P n).Resolves (φ n (G.A (z i * Z.real (ξ n))))) :
    ∃ A : Z → Ω.L'.Sub Unit, (∀ z, Ω.Λ.To (fun n => φ n (G.A (z * Z.real (ξ n)))) (A z)) ∧ ∃ g, ∀ z, Ω.Resolved (perm g (A z)) := by
  obtain ⟨C, height⟩ := h.ht_le
  have height z n : ht (φ n (G.A (z * Z.real (ξ n)))) / Ω.c n ≤ C * Z.exp z := by
    rw [(φ n).ht_eq (h.bdl _), e, div_le_iff₀ (Real.exp_pos _)]; simpa [mul_assoc] using height (z * Z.real (ξ n))
  choose A t using fun z => Ω.Λ.exists_lim (X := fun n => φ n (G.A (z * Z.real (ξ n))))
    (.of_ht_le (.of_forall fun n => ⟨(φ n).bdl_iff.2 (h.bdl _), height z n⟩))
  have cont : Continuous A := Metric.continuous_iff.2 fun x ε p => (Metric.uniformContinuous_iff.1 h.uniformContinuous _ (half_pos p)).imp
    fun δ ⟨q, l⟩ => ⟨q, fun y d => (le_of_tendsto' ((t y).tendsto_dist (t x)) fun n => by
      rw [Emb.dist_eq]; exact (l (by rwa [dist_mul_right])).le).trans_lt (half_lt_self p)⟩
  obtain ⟨T, c, o, -⟩ := h.growth
  obtain ⟨g, d⟩ := Site.exists_disjoint c Ω.countable
  exact ⟨A, t, g, fun x => dense.induction_on x ((Tower.closed_resolved (Ω := Ω) _).preimage ((perm g).continuous.comp cont)) fun i =>
    Tower.resolved_member (t (z i)) (fun n => On.compl (On.image ((φ n).on_iff.2 (o _)) g) d) (height _) <|
      (tendsto_index.eventually_gt_atTop i).mono (resolves · i)⟩

instance : RiemannRoch := by
  refine ⟨fun {Z} F h => ?_⟩
  classical
  obtain ⟨G, derived, swaps, h, stage⟩ := exists_stages h
  obtain ⟨z, dense⟩ := TopologicalSpace.exists_dense_seq Z
  choose ξ P resolves using fun n => stage _ (tolerance_pos₂ n) n ((Finset.range n).image z)
  choose L world φ S swaps' k count _ _ f using fun n => exists_factor ((P n).E_lt_top (tolerance_le₂ n))
    (Neutral.finsetInf fun i _ => (P n).neutral_K i) Neutral.top
  obtain ⟨L', _, ⟨Λ⟩⟩ := HasLimits.out (hyperfilter ℕ) L (fun n => (ξ n).exp) Nat.hyperfilter_le_atTop fun _ => Real.exp_pos _
  have sub n := Set.subset_iUnion (fun n => (P n).sites ∪ S n) n
  let Ω : Tower := ⟨L, L', _, Λ, fun n => (P n).map (k n), ⋃ n, (P n).sites ∪ S n, Set.countable_iUnion fun n => (P n).countable.union (count n),
    fun n _ m => sub n (.inl m), fun n => by
      have f := (f n).some
      rw [Lax.map_top, ← (P n).map_E (k n)] at f
      exact { f with
        down_off := fun o => f.down_off (On.mono o fun _ m m' => m (sub n (.inr m')))
        down_perm := fun X e => f.down_perm X fun s m => e s (sub n (.inr m)) }⟩
  obtain ⟨A, t, g, r⟩ := Ω.exists_resolved h φ (ξ := ξ) (fun _ => rfl) dense fun n i l =>
    (resolves n _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 l))).map (k n) (h.bdl _)
  exact ⟨⟨L', A⟩, fun n => ⟨L n, fun z => φ n (G.A z)⟩, ξ, Λ, fun n => .extension G _ (φ n) derived (k n) fun _ => rfl, t,
    fun s => Λ.exactSwaps fun n => swaps' n (swaps s), ⟨Tower.toSections (Ω := Ω) fun x => ⟨g, r x⟩⟩⟩

end GaussianFoundations.RiemannRochFamily
end
end

-- Assembly/CurveTheorems.lean
section
namespace GaussianFoundations
open Filter Probe RiemannRochFamily Statement
variable {Z : Flow} {π : Primes Z} {L : Lin} [World L]

theorem RiemannRochFamily.Family.Derived.after {F G H : Family Z} (h : F.Derived G) (d : G.Derived H) : F.Derived H := by
  induction d with
  | refl => exact h
  | limit G H ξ Λ _ t ih => exact .limit G H ξ Λ ih t
  | extension G H φ _ c e ih => exact .extension G H φ ih c e

def RiemannRochFamily.Family.Solution.ofCopies {L' : Lin} [World L'] {𝒰} (Λ : ModelUltralimit 𝒰 (fun _ => L) (fun _ => 1) L') {A : Z → L.Sub Unit} {A'}
    (t : ∀ z, Λ.To (fun _ => A z) (A' z)) (G : Family.Solution ⟨L', A'⟩) : Family.Solution ⟨L, A⟩ :=
  { G with derived_term := fun n => .after (.copies Λ t) (G.derived_term n), swaps := fun h => G.swaps (Λ.hasSwaps_neutral fun _ => h) }

theorem Code.exists_solution (c : Code L π) : ∃ (G : Family.Solution ⟨L, c.A⟩) (c' : Code G.L π), c'.A = G.A ∧ (c.A.Injective →
    ∃ X : Curve G.L Z, X.C = G.Λ.constants ∧ X.A = G.A ∧ (c.Lipschitz → c'.Lipschitz ∧ X.Lipschitz)) := by
  obtain ⟨b, f, lip, ⟨W⟩⟩ := c.exists_windows
  obtain ⟨L₁, _, ⟨Λ⟩⟩ := HasLimits.out (hyperfilter ℕ) (fun _ => L) (fun _ => 1) Nat.hyperfilter_le_atTop fun _ => by simp
  obtain ⟨A, t, f₁⟩ := b.exists_limit Λ (A := fun _ => c.A) (C := fun _ => b.height) (by simpa) tendsto_const_nhds
  let F : Family Z := ⟨L₁, A⟩
  have rich : Rich b Neutral F.A := W.rich f Λ t
  have heir : c.InheritsDistanceBounds c.A F.A := .derived (F := ⟨L, c.A⟩) .self (.copies Λ t)
  obtain ⟨G⟩ := RiemannRoch.out F <| rich.linear <| have ⟨c₁, e, _⟩ := heir.exists_code f f₁; e ▸ c₁.le_ht
  have rich := rich.solution G
  obtain ⟨c', e, lip', -⟩ := (heir.derived G.derived).exists_code f rich.1
  refine ⟨G.ofCopies Λ t, c', e, fun inj => ?_⟩
  obtain ⟨X, eC, eX, l⟩ := rich.exists_curve (f.injective rich.1 inj) G.sections.some fun u n g z K h =>
    e ▸ c'.rk_translate g z (G.Λ.constants.neutral h) u
  exact ⟨X, eC, eX, fun h => ⟨lip' h, l (lip h)⟩⟩

theorem Sections.rest [Sheaves L] {C : Constants L} {A : Z → L.Sub Unit} (σ : Sections C A) : RiemannRochSectionProperties σ :=
  ⟨fun _ _ _ => σ.Γ_tens, fun f _ _ _ _ => σ.generation_le f, fun f _ _ _ => σ.exc_weightedSections_map_le_H1 f⟩

theorem Join.theoremA : RiemannRochForLimitCode := fun Z _ L _ c => by
  obtain ⟨L₁, _, ⟨Λ⟩⟩ := HasLimits.out (hyperfilter ℕ) (fun _ => L) (fun _ => 1) Nat.hyperfilter_le_atTop fun _ => one_pos
  obtain ⟨φ, -, -, t⟩ := Λ.exists_ext
  have G := (RiemannRoch.out _ (c.linear Λ fun _ => t _)).some.ofCopies Λ fun _ => t _
  obtain ⟨c', e⟩ := c.derived G.derived
  exact ⟨G, c', _, G.sections.some, e, Sections.rest _⟩

namespace Curve
open Sheaf Places MeasureTheory
variable [Sheaves L] [Places L] [RegularDivisors L] (c : Curve L Z) [MovingDivisors c] [Graphs c]

theorem areGraphs : AreGraphs c c.K (·.unit) where
  generic := inferInstance
  unit_nonneg y := y.unit_nonneg
  normal := c.normal.mono fun y n => ⟨n.ae_unit_pos.mono fun v h => ⟨fun p => ⟨_, y.pure_of_unit p⟩, fun ⟨s, p⟩ => h ⟨s, trivial, p⟩⟩, n.preserving⟩
  orders := c.normal.mono fun y n v v' u p p' e ι _ f Y x a => by
    simpa [tailOf_eq, c.isBundle_of_expr x, c.isBundle_of_expr (c.expr_tr u x)] using n.tailOf_tr p p' e f (c.alg_of_expr x) a
  sections p := by
    obtain ⟨I, m, t⟩ := c.movingDiv_graph p
    obtain ⟨S, s, l⟩ := MovingIn.exists_lies_family m
    obtain ⟨g, d⟩ := Site.exists_disjoint s c.σ.countable
    refine ⟨fun n y => move g (I n y), fun n => (m n).move g, ?_⟩
    filter_upwards [t, l, c.fine, eventually_countable_forall.2 fun n => ((m n).move g).auxiliaryTransform] with y t l f auxiliaryTransform
    have dom n : c.σ.Dom (move g (I n y)) := ⟨auxiliaryTransform n, Lies.mono (Lies.image (l n) g) d.subset_compl_left⟩
    exact ⟨dom, t.copy g, fun k => ⟨f.dom_K p k, f.apply_K p k ▸ c.σ.vanLaws.tendsto dom (t.copy g) k⟩⟩

theorem isBump_bump [GraphBoxes c] [GraphHeights c] {t} (l : c.S.t₁ < t) (l' : t < c.S.γ) : c.IsBump (c.S.bump t) := by
  refine ⟨c.S.isProfile_bump l, c.S.continuous_bump l, c.S.integral_bump_pos l l', ?_, 450 * c.S.C₀ ^ 2,
    fun h p z k => by simpa using GraphHeights.out (c := c) (k := k) z l l' p k.cast_nonneg le_rfl⟩
  conv_lhs => rw [← GraphBoxes.adj_bump l]
  simp [Flow.adj, (Z.exp_pos _).ne', integral_inv_eq_self]

end Curve

theorem Join.theoremB [CurvesHaveGraphs] : TheoremB := fun Z _ π L _ code lie ind lip f => by
  obtain ⟨G, code', e, h⟩ := code.exists_solution
  obtain ⟨c, eC, eA, h⟩ := h f.injective
  obtain ⟨_, _, _, _, _, _⟩ := CurvesHaveGraphs.out c
  have good {t} (l : c.S.t₁ < t) (l' : t < c.S.γ) : GoodBump π c.σ c.K c.S.C₀ (c.S.bump t) :=
    ⟨c.S.isProfile_bump l, c.S.continuous_bump l, c.S.bump_one_pos l l',
      fun z => (inv_mul_eq_iff_eq_mul₀ (Z.exp_pos z).ne').1 (congrFun (GraphBoxes.adj_bump l) z), fun h p z k w i => GraphHeights.out z l l' p i.1 i.2,
      (c.isBump_bump l l').weil (h lip).2 (eA ▸ e ▸ (h lip).1.family) lie ind⟩
  refine ⟨G, code', _, _, c, e, (h lip).1, fun u _ k => c.injective (by simpa [eA, e] using k 1), eA, eC, c.σ.rest, c.K, _, ?_, c.areGraphs,
    c.B, c.S.C₀, c.S.t₁, c.S.s, c.expr_B, c.ht_B, c.fine.mono fun y f v p h => by simpa [Curve.Point.meet] using f.tail_meet p 1 1 h, ?_⟩
  · refine ⟨fun _ _ => by simp, fun h _ => c.comap_widen_K h _, fun p _ => c.rk_K_inf_T p, fun k p q => c.K_sup p q k,
      fun u => ⟨c.tr u, by simp +contextual, by simp, fun k _ p => (c.K_shift p k u).symm⟩, fun V v => ?_⟩
    obtain ⟨t, l, l', s⟩ := c.S.exists_bump v
    have b := c.isBump_bump l l'
    exact ⟨_, b.1, b.2, s, b.3, b.4, ⟨_, (good l l').ht_le⟩, (good l l').weil⟩
  · rw [c.rk_B, sub_sub_cancel]
    exact ⟨fun t m => good m.1 m.2, fun V v => (c.S.exists_bump v).imp fun _ => and_assoc.2⟩

end GaussianFoundations
end

-- Categories/RescaledCodes/Kernels.lean
section
noncomputable section
namespace GaussianFoundations.Cat
open Filter Probe
variable {Z : Flow} [IsMulCommutative Z] {π : Primes Z} {L L' : Lin} [World L] [World L'] [CurvesHaveGraphs] (lie : Z.Lie) (ind : π.Independent)
include lie ind

theorem kernels_of_curve (c : Curve L Z) (lip : c.Lipschitz) {d : PrimeDivisors L π.P} (l : Orbits.Lipschitz d c.A) : Nonempty (ModelKernelFamily π c.σ) := by
  obtain ⟨_, _, _, _, _, _⟩ := CurvesHaveGraphs.out c
  refine ⟨c.K, fun _ _ => by simp, fun h _ => c.comap_widen_K h _, fun p => c.rk_K_inf_T p |> fun h _ => h, fun k p q => c.K_sup p q k,
    fun u => ⟨c.tr u, by simp +contextual, by simp, fun k _ p => (c.K_shift p k u).symm⟩, fun V v => ?_, fun {ψ} b => ?_⟩
  · obtain ⟨t, l, l', s⟩ := c.S.exists_bump v
    have b := c.isBump_bump l l'
    exact ⟨_, ⟨b.1, b.2, b.3, b.4, _, fun h p z k w i => GraphHeights.out z l l' p i.1 i.2⟩, s⟩
  · exact Curve.IsBump.weil ⟨b.1, b.2, b.3, b.4, b.5.imp fun _ H h p z k => by simpa using! H h p z k k (by simp)⟩ lip l lie ind

theorem FiniteOffsetProbes.kernels {S : Set Site} {c : Code L π} (M : FiniteOffsetProbes S c.A) (s : S.Countable) (o : ∀ z, On S (c.A z)) (lip : c.Lipschitz) (f : c.Faithful)
    (same : ∀ i z z', dist (M.Y i z) (M.Y i z') = dist (c.A z) (c.A z')) (linear : ∃ C > 0, ∀ ε, M.depth ε = ε / C) {𝒰} {ξ : ℕ → ℝ}
    (Λ : ModelUltralimit 𝒰 (fun _ => L) (fun n => (ξ n).exp) L') {A : Z → L'.Sub Unit} (t : ∀ z, Λ.To (fun n => c.A (z * Z.real (ξ n))) (A z))
    (σ : Sections Λ.constants A) (off : Disjoint σ.sites S) : Nonempty (ModelKernelFamily π σ) := by
  obtain ⟨b, C, h⟩ := c.exists_shape
  have h : Shape.Fits { b with sites := S, countable := s } C c.A := { h with on := o }
  have rich := M.rich h (fun i => ⟨M.on i, fun z => (M.rk_eq i z z).trans (h.rk_eq z), fun z z' => (same ..).trans (h.dist_eq z z'),
    fun z => (M.neutral i z).1, fun z => by simp [(M.neutral i z).2]⟩) Λ t
  obtain ⟨c', rfl, lip', -⟩ := (PrimeDivisors.InheritsDistanceBounds.limit (D₀ := c.toPrimeDivisors) (A₀ := c.A) Λ (fun _ => .self) (fun _ => rfl) t).exists_code h rich.1
  exact kernels_of_curve lie ind _ (rich.lipschitz_curve (h.injective rich.1 f.injective) σ (fun u n g z K h => c'.rk_translate g z (Λ.constants.neutral h) u)
    (fun z => On.compl (rich.on z) off) linear) (lip' lip).family

open Statement Bridge in
theorem Solved.kernels {F : Family Z} {K : Completion F.C L} (R : Solved F K) {τ δ} (r : Realizes τ δ (K.chart R.site R.spec)) (code : IsCode π τ F.A)
    (lip : IsLipschitz π τ F.A) (f : IsFaithful F.A) {A} (e : ∀ z, K.chart R.site R.spec (auxiliaryTransform (F.A z)) = A z) (M : FiniteOffsetProbes {R.site} A)
    (same : ∀ i z z', dist (M.Y i z) (M.Y i z') = dist (A z) (A z')) (linear : ∃ C > 0, ∀ ε, M.depth ε = ε / C) : Nonempty (ModelKernelFamily π R.σ) := by
  obtain ⟨c, -, e', lip', f'⟩ := r.exists_code code
  obtain rfl : c.A = A := funext fun z => (e' z).trans (e z)
  exact M.kernels lie ind (Set.countable_singleton _) (fun z => e z ▸ K.on_chart ..) (lip' lip) (f' f) same linear R.Λ (by simpa only [e] using R.to_A) R.σ
    (Set.disjoint_singleton_right.2 R.off)

end GaussianFoundations.Cat
end
end

-- Categories/Completion/SectionIndependence.lean
section
noncomputable section
namespace GaussianFoundations.Cat.Completion
open CategoryTheory Filter Topology Statement Lin.Sub RiemannRochFamily RiemannRochFamily.Tower
variable {C : Type} [SmallCategory C] [Abelian C] [MonoidalCategory C] [SymmetricCategory C] [Numbers C] [Statement.Rules C]
  {Ω : Tower} (K : ∀ n, Completion C (Ω.L n)) {ι : Type} [Finite ι]

theorem mem_sections {P : Class Ω.L'} (c : P.Closed) (h : ∀ {ι : Type} [Finite ι] (k) {Y : Ω.L'.Sub ι}, On Ω.Sᶜ Y → P (Ω.Γ k Y)) (k)
    (F : Ω.L'.Sheaf ι) : P (Ω.sections k F) := c.of_dist fun ε p => by
  obtain ⟨U, u, d⟩ := Metric.mem_closure_iff.1 (rising_pieces k F).spec.1 ε p
  obtain ⟨-, _, _, Y, f, r, b, l, lifts⟩ := u
  obtain ⟨m, a, le⟩ := (lifts.and (eventually_ge_atTop k)).exists
  replace a := map_le_iff.1 (a le)
  have b := le_sections (Class.comap _ (Class.map _ (strict_sec r.1))) r b l (lifts_of_le r.1 le (map_le_iff.2 le_rfl))
  refine ⟨_, P.comap (f := (Mat.widen le).left ι) (P.map (f := f.right _) (h m r.1)), lt_of_le_of_lt ?_ d⟩
  rw [dist_comm, dist_of_le b, dist_comm, ← Tower.sections, dist_of_le (a.trans b)]; gcongr; exact rk_mono a

theorem exists_thin_sec (sat : ∀ n, (K n).Saturated) (fin : ∀ n i, ∃ l, (K n).Has l ((Ω.P n).K i)) : ∃ t : ℕ → List (Letter C),
    ∀ {ι : Type} [Finite ι] (k) {Y : Ω.L'.Sub ι}, On Ω.Sᶜ Y → ∃ X, Ω.ψ k X = Ω.Γ k Y ∧ ∀ n, (Neutral ⊓ (K n).thin Ω.S (t n)) (X n) ∧
      (K n).thin Ω.S (t n) (Ω.bases k ι n) := by
  have δ n : ∃ δ > (0 : ℝ), Ω.M n ^ n * ((Ω.P n).price / Ω.u n * δ) < 1 ∧ δ / (1 - rk (Ω.P n).E) < stageTolerance n := Eventually.exists_gt <|
    .and (ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simp)) (ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa using tolerance_pos₂ n))
  choose δ pos negl small using δ
  choose l₀ R has near using fun n => (K n).exists_near (Ω.P n).R (pos n)
  choose l fin using fin
  let t n := l₀ n ++ (List.range ((Ω.P n).count (-1))).flatMap (l n)
  have cuts n {d : Finset ℕ} (sub : d ⊆ Ω.seg (-1) n) : (K n).uses {a | a ∈ t n} (d.inf (Ω.P n).K) := Class.finsetInf _ fun i m =>
    ⟨_, fin n i, fun a k => List.mem_append_right _ (List.mem_flatMap.2 ⟨i, by simpa [seg] using sub m, k⟩)⟩
  refine ⟨t, fun {ι} _ k Y o => ?_⟩
  have bases n : (K n).uses {a | a ∈ t n} (Ω.bases k ι n) := Class.pi _ fun j => Class.pow _ <| cuts n <|
    Finset.union_subset (Ω.seg_anti (le_trans (by simp) (by positivity : (0 : ℝ) ≤ _)) n) ((Ω.arc_subset n).trans (Ω.seg_anti (by simp) n))
  obtain ⟨X, c, h, e⟩ := exists_sec Ω.all k o
  obtain ⟨G, r, v⟩ := has_all.1 h
  choose m X' has' neutral near' using fun n => sat n (c.neutral n) _ (pos n)
  choose T off count on using fun n => On.exists_countable (r.off n)
  choose g fix away using fun n => Renaming.exists_away ({a | a ∈ t n} ∪ Prod.fst ⁻¹' T n)
    (by rw [Set.image_union]; exact ((t n).finite_toSet.countable.image _).union ((count n).mono (Set.image_preimage_subset ..))) Ω.countable
  have fixed n {κ : Type} [Finite κ] {Z : (Ω.L n).Sub κ} (h : (K n).uses {a | a ∈ t n} Z) : (K n).rename (g n) Z = Z :=
    (K n).rename_fixed (subset_closure h) fun a m => fix n a (.inl m)
  have v' : Ω.Val (fun n => (K n).rename (g n) (X' n)) G := by
    have z : Ω.IsNegligibleSequence fun n => (2 * Nat.card ι + 1) * ((Ω.P n).price / Ω.u n * δ n) :=
      (IsNegligibleSequence.of_slow tendsto_index (.of_forall fun n => (negl n).le)).of_mul 1 <| (Ω.tendsto_M.eventually_ge_atTop (2 * Nat.card ι + 1)).mono fun n l =>
        mul_le_mul_of_nonneg_right (by rwa [pow_one]) (mul_pos (Ω.rate_pos n) (pos n)).le
    refine ⟨by simpa using neutral, v.off, (v.negl.add z).of_le fun n => ?_⟩
    have d := dist_triangle_left ((K n).rename (g n) (Ω.P n).R) (Ω.P n).R ((K n).rename (g n) (R n))
    rw [Emb.dist_eq, fixed n ⟨_, has n, fun _ => List.mem_append_left _⟩] at d
    rw [err, err, mul_left_comm, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (Ω.rate_pos n).le
    grw [excess_triangle₄ _ ((K n).rename (g n) ((Ω.P n).R.pow ι ⊔ G n)), Emb.excess_hom_eq, excess_triangle₄ (X' n) (X n), Hom.map_sup, excess_sup_sup, Lax.map_pow, excess_pow,
      (K n).rename_on (on n) fun a m => fix n a (.inr m), excess_self₃, excess_le_dist₂ (X' n), excess_le_dist₂ _ (Ω.P n).R, d, near n, near' n]
    linarith
  refine ⟨_, eq_of_le_of_rk_le (has_all.2 ⟨G, r, v'⟩).le_sec ?_, fun n => ⟨⟨v'.neutral n, _, (K n).has_rename _ (has' n),
    List.forall_mem_map.2 fun a _ s => ?_⟩, (K n).uses_mono (by exact fun _ m _ => m) (bases n)⟩⟩
  · refine le_of_tendsto_of_tendsto' (e ▸ (to_ψ c.neutral).tendsto_rk) (by simpa using (to_ψ (k := k) v'.neutral).tendsto_rk.add tendsto_tolerance) fun n => ?_
    have p : 0 < 1 - rk (Ω.P n).E := by simpa using rk_strictMono ((Ω.P n).E_lt_top (tolerance_le₂ n))
    have := ((K n).rename (g n)).excess_hom_eq ((X' n).comap (.sumFst (Fin k)) ⊓ Ω.bases k ι n) ((Ω.P n).E.pow _)
    rw [Hom.map_inf, Hom.map_comap, Lax.map_pow, fixed n (bases n), fixed n (Z := (Ω.P n).E) (cuts n (Ω.arc_subset (w := 0) n))] at this
    simp only [down, PreFactor.rk_down, pow_top, inf_top_eq, this, rk_top, Nat.card_unique, Nat.cast_one]
    grw [← small n, ← add_div]; gcongr
    grw [excess_triangle₄ ((X n).comap _ ⊓ _) ((X' n).comap (.sumFst (Fin k)) ⊓ Ω.bases k ι n), excess_inf_right_le, excess_comap_le₄, excess_le_dist₂ (X n), dist_comm, near' n, add_comm]
  · have m := not_not.1 (mt (away n a) (not_not.2 s))
    rw [fix n a m] at s ⊢
    exact m.resolve_right fun m => off n m s

theorem exists_thin (sat : ∀ n, (K n).Saturated) (fin : ∀ n i, ∃ l, (K n).Has l ((Ω.P n).K i))
    (down : ∀ n t, ∃ t', ∀ {ι : Type} [Finite ι] {X : (Ω.L n).Sub ι}, (K n).thin Ω.S t X → (K n).thin Ω.S t' ((Ω.factor n).down X)) :
    ∃ t : ℕ → List (Letter C), ∀ {ι : Type} [Finite ι] (k) (F : Ω.L'.Sheaf ι), Ω.Λ.cls (fun n => Neutral ⊓ (K n).thin Ω.S (t n)) (Ω.sections k F) := by
  obtain ⟨t, h⟩ := exists_thin_sec K sat fin
  choose t' down using fun n => down n (t n)
  refine ⟨t', mem_sections (Ω.Λ.closed_cls _) fun k Y o => ?_⟩
  obtain ⟨X, e, x⟩ := h k o
  exact ⟨_, e ▸ to_ψ fun n => (x n).1.1, fun n => ⟨neutral_down (fun n => Neutral.inf (Neutral.comap (x n).1.1) (Ω.neutral_bases n)) n,
    down n (Class.inf _ (Class.comap _ (x n).1.2) (x n).2)⟩⟩

end GaussianFoundations.Cat.Completion
end
end

-- Categories/Completion/Main.lean
section
noncomputable section
namespace GaussianFoundations.Cat
open CategoryTheory Filter Topology Statement Lin.Sub RiemannRochFamily

theorem Completion.Saturated.exists_stage {C : Type} [SmallCategory C] [Abelian C] [MonoidalCategory C] [SymmetricCategory C] [Numbers C] [Statement.Rules C]
    {L : Lin} [World L] {K : Completion C L} (sat : K.Saturated) {c ε : ℝ} {m : ℕ} (c0 : 0 < c) (ε0 : 0 < ε) (ε1 : ε ≤ 1) (P : Stage L c (ε / 4) (m + 1)) :
    ∃ Q : Stage L c ε m, (∀ i, K.uses {a | a.1 ∈ Q.sites} (Q.K i)) ∧ ∀ A, P.Resolves A → Q.Resolves A := by
  have u := P.u_pos; have D := P.D_pos; have := P.price_pos
  have le : ε / 4 ≤ ε := by linarith
  have s : 2 ≤ P.s := le_trans (by push_cast; linarith [m.cast_nonneg (α := ℝ)]) P.le_s
  have MD := s.trans ((div_le_iff₀ D).1 P.le_M)
  have M : 2 ≤ P.M := by nlinarith [P.D_le]
  have half {X Y : L.Sub Unit} (l : P.M ^ (m + 1) * P.price * exc X Y ≤ P.u) : P.M ^ m * P.price * exc X Y ≤ P.u / 2 := by
    have := exc_nonneg X Y
    grw [← l, pow_succ, ← mul_le_mul_of_nonneg_left M (by positivity : 0 ≤ P.M ^ m)]; linarith
  have corank i : P.u * P.D / 4 ≤ 1 - rk (P.K i) := by
    have a := (P.le_hull_I i).trans (hull_le this.le (P.neutral_K i))
    have b := P.exc_K i
    have z := exc_nonneg (P.K i) (P.R ⊔ P.I i)
    grw [← le_self_pow₀ (one_le_two.trans M) m.succ_ne_zero] at b
    rw [Nat.card_unique, Nat.cast_one] at a
    linear_combination a + P.D / 2 * b + P.price * exc (P.K i) (P.R ⊔ P.I i) / 2 * MD + P.u * P.D / 4 * ε1
  obtain ⟨δ, pos, δ₁, δ₂, δ₃, δ₄⟩ : ∃ δ > (0 : ℝ), δ ≤ P.u * ε * (3 / 4) ∧ δ ≤ P.u * P.D * ε / P.s * (3 / 4) ∧ δ ≤ P.u * P.D / 8 ∧
      δ ≤ P.u / 4 / (P.M ^ m * P.price) := Eventually.exists_gt (by repeat' first | refine .and ?_ ?_ | exact eventually_le_nhds (by positivity))
  rw [le_div_iff₀' (by positivity)] at δ₄
  obtain ⟨l₀, K₀, has₀, n₀, d₀⟩ := sat P.neutral_K₀ δ pos
  choose l K₁ has n d using fun i => sat (P.neutral_K i) δ pos
  obtain ⟨S, count, sub, s₀, s₁⟩ := Site.exists_large <| (Site.eventually_subset P.countable).and <|
    (Site.eventually_subset (Bridge.Colimit.countable_sites l₀)).and <|
      eventually_countable_forall.2 fun i => Site.eventually_subset (Bridge.Colimit.countable_sites (l i))
  have near i : exc (K₀ ⊔ K₁ i) (P.K i) < 2 * δ := by
    grw [excess_sup_le₂, excess_mono₃ (le_refl K₀) (P.K₀_le i), excess_le_dist₂, excess_le_dist₂]; linarith only [d₀, d i]
  refine ⟨{ P with
    sites := S, countable := count, K₀, K i := K₀ ⊔ K₁ i, neutral_K₀ := n₀, neutral_K i := Neutral.sup n₀ (n i), K₀_le _ := le_sup_left
    le_s := le_trans (by simp) P.le_s, D_le := P.D_le.trans le, base_subset := P.base_subset.trans sub, point_subset i := (P.point_subset i).trans sub
    block d l := le_trans (mul_le_mul_of_nonneg_left (rk_mono (step_anti (isSubbundlePair_bot (Bdl.finsetInf fun i _ => P.isBundle_I i)) (by gcongr))) (by positivity))
      ((P.block d l).trans le)
    on_K₀ := On.mono (K.on_sites has₀) s₀
    on_K i := Class.sup _ (On.mono (K.on_sites has₀) s₀) (On.mono (K.on_sites (has i)) (s₁ i))
    rk_K₀ := by linarith only [P.rk_K₀, (abs_le.1 (abs_rk_sub_le K₀ P.K₀)).1, d₀, δ₁]
    mul_excess_K0_le := by grw [excess_triangle₄ K₀ P.K₀, excess_le_dist₂ K₀, d₀.le]; linarith only [half P.mul_excess_K0_le, δ₄, u]
    K_ne_top i e := by have := near i; simp [e, exc] at this; linarith only [this, corank i, δ₃]
    rk_K i := by grw [← rk_mono (le_sup_right (a := K₀))]; linear_combination P.rk_K i + (abs_le.1 (abs_rk_sub_le (K₁ i) (P.K i))).1 + (d i).le + δ₂
    exc_K i := by grw [excess_triangle₄ _ (P.K i), (near i).le]; linarith only [half (P.exc_K i), δ₄]
    le_hull := le_trans (by gcongr) P.le_hull
    le_hull_I i := le_trans (by gcongr) (P.le_hull_I i) },
    fun i => Class.sup _ ⟨_, has₀, fun a m => s₀ ⟨a, m, rfl⟩⟩ ⟨_, has i, fun a m => s₁ i ⟨a, m, rfl⟩⟩, fun A h g o => ?_⟩
  obtain ⟨B, X, b, on, d, l, n, r, e⟩ := h g (On.mono o (Set.compl_subset_compl.2 sub))
  exact ⟨B, X, b, on, d.trans le, l, n, r.trans (by gcongr), (half e).trans (half_le_self u.le)⟩

theorem completionsAreSolved : CompletionsAreSolved := by
  intro Z F L _ K s spec sat linear robust
  classical
  obtain ⟨B, obeys⟩ := linear.obeys
  obtain ⟨z, dense⟩ := TopologicalSpace.exists_dense_seq Z
  choose ξ P₀ resolves using fun n => exists_stage_resolves_of_robust obeys robust (div_pos (tolerance_pos₂ n) four_pos) (n + 1) ((Finset.range n).image z)
  choose P fin keeps using fun n => sat.exists_stage (ξ n).exp_pos (tolerance_pos₂ n) (tolerance_le₂ n) (P₀ n)
  obtain ⟨S₀, count₀, infinite, -⟩ := GaussianFoundations.Limit.exists_infinite Set.countable_empty
  obtain ⟨S, count, large, sub⟩ := Site.exists_large <| (Site.eventually_subset count₀).and <|
    eventually_countable_forall.2 fun n => Site.eventually_subset (P n).countable
  have word n : K.uses {a | a.1 ∈ (P n).sites} (P n).E := Class.finsetInf _ fun i _ => fin n i
  choose l has mem using word
  choose f down using fun n => K.exists_factor (has n) (Neutral.finsetInf fun i _ => (P n).neutral_K i) ((P n).E_lt_top (tolerance_le₂ n))
    (infinite.mono large) count fun a m => sub n (mem n a m)
  obtain ⟨L', _, ⟨Λ⟩⟩ := HasLimits.out (hyperfilter ℕ) (fun _ => L) (fun n => (ξ n).exp) Nat.hyperfilter_le_atTop fun _ => Real.exp_pos _
  let Ω : Tower := ⟨fun _ => L, L', _, Λ, P, S, count, sub, f⟩
  obtain ⟨A, t, g, r⟩ := Ω.exists_resolved linear (fun _ => .id L) (ξ := ξ) (fun _ => rfl) dense fun n i l =>
    keeps n _ (resolves n _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 l)))
  obtain ⟨k, new⟩ := Site.exists_disjoint (Set.countable_singleton s) count
  obtain ⟨w, thin⟩ := Completion.exists_thin (Ω := Ω) (fun _ => K) (fun _ => sat) (fun n i => (fin n i).imp fun _ => And.left) down
  exact ⟨{
    spec, ξ, L', Λ, site := k s, A z := perm k (A z)
    to_A z := (Λ.to_perm k (t z)).congr (.of_forall fun _ => K.perm_chart ..)
    σ := Tower.toSections (Ω := Ω) fun x => ⟨g * k⁻¹, by rw [perm_mul]; exact (perm_inv_perm k (A x)).symm ▸ r x⟩
    off := Set.disjoint_right.1 new ⟨s, rfl, rfl⟩
    thin := ⟨w, fun k G _ => thin k G⟩ }⟩

end GaussianFoundations.Cat
end
end

-- Categories/LimitCategory/TameSequences.lean
section
noncomputable section
namespace GaussianFoundations.Cat.Build
open CategoryTheory Limits MonoidalCategory Statement Bridge Filter Topology MeasureTheory
variable {ξ : ℕ → ℝ} {g g' : ℕ → ℝ → ℝ}

def Slight (ξ : ℕ → ℝ) (g : ℕ → ℝ → ℝ) : Prop := ∀ ε > 0, ∀ᶠ a in atTop, ∀ᶠ n in hyperfilter ℕ, g n (a * (ξ n).exp) / (ξ n).exp ≤ ε

namespace Slight

theorem mono (h : Slight ξ g) (l : ∀ n w, 0 ≤ w → g' n w ≤ g n w) : Slight ξ g' := fun ε p => by
  filter_upwards [h ε p, eventually_ge_atTop 0] with a h _
  exact h.mono fun n h => by grw [l _ _ (by positivity), h]

theorem add (h : Slight ξ g) (k : Slight ξ g') : Slight ξ fun n w => g n w + g' n w := fun ε p => by
  filter_upwards [h _ (half_pos p), k _ (half_pos p)] with a h k
  filter_upwards [h, k] with n h k using by grw [add_div, h, k, add_halves]

theorem of_tendsto (h : ∀ a, Tendsto (fun n => g n (a * (ξ n).exp) / (ξ n).exp) (hyperfilter ℕ) (𝓝 0)) : Slight ξ g :=
  fun _ p => .of_forall fun a => (h a).eventually_le_const p

theorem mul {r : ℕ → ℝ} (h : Tendsto r (hyperfilter ℕ) (𝓝 0)) : Slight ξ fun n w => w * r n :=
  of_tendsto fun a => by simpa [mul_right_comm a] using h.const_mul a

theorem lim (h : Slight ξ g) {G : ℝ → ℝ} (t : ∀ a, Tendsto (fun n => g n (a * (ξ n).exp) / (ξ n).exp) (hyperfilter ℕ) (𝓝 (G a))) {ε} (p : 0 < ε) :
    ∀ᶠ a in atTop, G a ≤ ε := (h ε p).mono fun a => le_of_tendsto (t a)

end Slight

variable {C : ℕ → Type} [∀ n, SmallCategory (C n)] [∀ n, Abelian (C n)] [∀ n, MonoidalCategory (C n)] [∀ n, SymmetricCategory (C n)]
  [∀ n, Numbers (C n)] [∀ n, Statement.Rules (C n)]

theorem tame_of {E : ∀ n, C n} (b : ∀ n, IsBundle (E n)) (r : ∃ r, ∀ᶠ n in hyperfilter ℕ, rank (E n) ≤ r) (u : Slight ξ fun n w => h₀ (E n) (-w))
    (l : Slight ξ fun n => h₁ (E n)) : IsTame C ξ E :=
  ⟨b, r, fun ε p => (u.add l ε p).exists.imp fun _ h => h.mono fun _ => (div_le_iff₀ (Real.exp_pos _)).1⟩

variable (E F : TameSeq C ξ)

theorem isBundle_obj (n) : IsBundle (E.obj n) := E.2.1 n

theorem bounded {X : ∀ n, C n} (h : ∀ n, rank (X n) ≤ rank (E.obj n)) : ∃ r, ∀ᶠ n in hyperfilter ℕ, rank (X n) ≤ r :=
  E.2.2.1.imp fun _ k => k.mono fun n => (h n).trans

theorem tails : Slight ξ fun n w => h₀ (E.obj n) (-w) + h₁ (E.obj n) w := fun ε p => by
  obtain ⟨a, h⟩ := E.2.2.2 ε p
  refine (eventually_ge_atTop a).mono fun b l => h.mono fun n h => (div_le_iff₀ (Real.exp_pos _)).2 (le_trans ?_ h)
  have l := mul_le_mul_of_nonneg_right l (ξ n).exp_nonneg
  generalize a * _ = v, b * _ = w at l
  obtain ⟨⟨X, x⟩, Y, y⟩ := And.intro (exists_h₀ (isBundle_obj E n) (-w)) (exists_h₀ (isBundle_obj E n) w)
  simp only [h₁_eq (isBundle_obj E n)]
  grw [← x, ← y, ← le_h₀ (isBundle_obj E n) (-v) X, ← le_h₀ (isBundle_obj E n) v Y]
  simp only [sz, chi]; nlinarith [rank_le Y, Rules.rank_nonneg (X : C n)]

theorem upper : Slight ξ fun n w => h₀ (E.obj n) (-w) := (tails E).mono fun _ _ _ => le_add_of_nonneg_right (h₁_nonneg ..)
theorem lower : Slight ξ fun n => h₁ (E.obj n) := (tails E).mono fun _ _ _ => le_add_of_nonneg_left (h₀_nonneg ..)

theorem tame_sub (X : ∀ n, Subobject (E.obj n)) (l : Slight ξ fun n => h₁ (X n : C n)) : IsTame C ξ fun n => X n :=
  tame_of (fun n => bundle_mono (isBundle_obj E n) (X n).arrow) (bounded E fun _ => rank_le _)
    ((upper E).mono fun n w _ => by simpa using h₀_sub_le (isBundle_obj E n) (X n) (le_refl (-w))) l

scoped instance instPreadditiveForall : Preadditive (∀ n, C n) :=
  { homGroup X Y := inferInstanceAs (AddCommGroup (∀ n, X n ⟶ Y n)), add_comp _ _ _ _ _ _ := funext fun _ => Preadditive.add_comp ..
    comp_add _ _ _ _ _ _ := funext fun _ => Preadditive.comp_add .. }

theorem term_ext {E F : TameSeq C ξ} {f g : E ⟶ F} (h : ∀ n, f.hom n = g.hom n) : f = g := ObjectProperty.hom_ext _ (funext h)

scoped instance : Nonempty (TameSeq C ξ) := ⟨𝟙_ _⟩

scoped instance : MonoidalPreadditive (TameSeq C ξ) :=
  ⟨term_ext fun _ => MonoidalPreadditive.whiskerLeft_zero, term_ext fun _ => MonoidalPreadditive.zero_whiskerRight,
    fun _ _ => term_ext fun _ => MonoidalPreadditive.whiskerLeft_add .., fun _ _ => term_ext fun _ => MonoidalPreadditive.add_whiskerRight ..⟩

theorem adds_biprod {n} (χ : C n → ℝ) [Bridge.Adds χ] (X Y : C n) : χ (X ⊞ Y) = χ X + χ Y := Bridge.Adds.out (ShortComplex.Splitting.ofHasBinaryBiproduct X Y).shortExact

theorem biprod_zero {n} {X Y : C n} (a : FreydMitchellElements (X ⊞ Y)) (h : el biprod.fst a = 0) (k : el biprod.snd a = 0) : a = 0 := by
  rw [← elementMap_id a, ← biprod.total, elementMap_add]; simp [h, k]

theorem tame_biprod : IsTame C ξ fun n => E.obj n ⊞ F.obj n := by
  have b n := bundle_ext _ _ (isBundle_obj E n) (isBundle_obj F n) biprod_zero
  have l n := h₀_le_add _ _ (isBundle_obj E n) (isBundle_obj F n) biprod_zero
  obtain ⟨⟨r, h⟩, s, k⟩ := And.intro E.2.2.1 F.2.2.1
  refine tame_of b ⟨r + s, (h.and k).mono fun n h => by grw [adds_biprod rank, h.1, h.2]⟩ (((upper E).add (upper F)).mono fun _ _ _ => l ..)
    (((lower E).add (lower F)).mono fun n w _ => ?_)
  rw [h₁_eq_chi (b n), h₁_eq_chi (isBundle_obj E n), h₁_eq_chi (isBundle_obj F n), adds_biprod (chi w)]; linarith [l n w]

scoped instance : HasBinaryBiproducts (TameSeq C ξ) := ⟨fun E F => hasBinaryBiproduct_of_total
  ⟨⟨_, tame_biprod E F⟩, ⟨fun _ => biprod.fst⟩, ⟨fun _ => biprod.snd⟩, ⟨fun _ => biprod.inl⟩, ⟨fun _ => biprod.inr⟩, term_ext fun _ => biprod.inl_fst,
    term_ext fun _ => biprod.inl_snd, term_ext fun _ => biprod.inr_fst, term_ext fun _ => biprod.inr_snd⟩ (term_ext fun _ => biprod.total)⟩

def scaled (n : ℕ) : Measure ℝ := (Statement.slopes (E.obj n)).map (· / (ξ n).exp)

instance (n) : Moment (scaled E n) := by
  have := slopes_finite (isBundle_obj E n)
  unfold scaled
  exact ⟨(integrable_map_measure aestronglyMeasurable_id (by fun_prop)).2 ((Rules.slopes_moment (isBundle_obj E n)).1.div_const _)⟩

@[simp] theorem mass_scaled (n) : (scaled E n).real .univ = rank (E.obj n) := (map_measureReal_apply (by fun_prop) .univ).trans (slopes_real (isBundle_obj E n))

@[simp] theorem mean_scaled (n) : ∫ x, x ∂scaled E n = degree (E.obj n) / (ξ n).exp := by
  rw [scaled, integral_map (by fun_prop) (by fun_prop), integral_div, (Rules.slopes_moment (isBundle_obj E n)).2]

@[simp] theorem ramp_scaled_eq_h0_div (n w) : positivePartIntegral (scaled E n) w = h₀ (E.obj n) (w * (ξ n).exp) / (ξ n).exp := by
  rw [scaled, positivePartIntegral, integral_map (by fun_prop) (by fun_prop), h₀, ← integral_div]; simp [← max_div_div_right (ξ n).exp_nonneg, add_div]

theorem exists_slopes : ∃ μ, Moment μ ∧ Converges (hyperfilter ℕ) (scaled E) μ := by
  obtain ⟨r, h⟩ := E.2.2.1
  refine exists_converges (r := r) (by simpa) fun ε p => ?_
  filter_upwards [upper E ε p, lower E ε p] with a h k
  filter_upwards [h, k] with n h k using ⟨by simpa using h, by simpa [h₁_eq (isBundle_obj E n), sub_div, mul_right_comm a (ξ n).exp] using k⟩

def law := (exists_slopes E).choose

def num : ℝ × ℝ := ((law E).real .univ, ∫ x, x ∂law E)

instance : Moment (law E) := (exists_slopes E).choose_spec.1

theorem converges : Converges (hyperfilter ℕ) (scaled E) (law E) := (exists_slopes E).choose_spec.2
theorem to_rank : Tendsto (fun n => rank (E.obj n)) (hyperfilter ℕ) (𝓝 (num E).1) := (converges E).mass.congr (by simp)
theorem to_degree : Tendsto (fun n => degree (E.obj n) / (ξ n).exp) (hyperfilter ℕ) (𝓝 (num E).2) := (converges E).mean.congr (by simp)

theorem to_h₀ (w) : Tendsto (fun n => h₀ (E.obj n) (w * (ξ n).exp) / (ξ n).exp) (hyperfilter ℕ) (𝓝 (positivePartIntegral (law E) w)) :=
  ((converges E).ramp w).congr (by simp)

theorem to_chi (w) : Tendsto (fun n => chi (w * (ξ n).exp) (E.obj n) / (ξ n).exp) (hyperfilter ℕ) (𝓝 ((num E).2 + w * (num E).1)) :=
  ((to_degree E).add ((to_rank E).const_mul w)).congr fun n => by rw [chi]; field_simp

theorem law_tensor : law (E ⊗ F) = law E ∗ law F := HarderNarasimhanLattice.measure_ext_of_integral_posPart_add Moment.integrable Moment.integrable fun w =>
  tendsto_nhds_unique ((converges _).ramp w) <| ((converges E).conv (converges F) w).congr fun n => by
    have := slopes_finite (isBundle_obj E n); have := slopes_finite (isBundle_obj F n)
    exact congrArg (positivePartIntegral · w) ((Measure.map_conv_addMonoidHom (.mk' (· / (ξ n).exp) (add_div · · _)) (measurable_id.div_const _)).symm.trans
      (congrArg _ (Rules.slopes_tensor (isBundle_obj E n) (isBundle_obj F n)).symm))

theorem num_tensor : num (E ⊗ F) = ((num E).1 * (num F).1, (num E).1 * (num F).2 + (num F).1 * (num E).2) :=
  Prod.ext (tendsto_nhds_unique (to_rank _) (((to_rank E).mul (to_rank F)).congr fun n => (Rules.rank_tensor _ (isBundle_obj E n)).symm))
    (tendsto_nhds_unique (to_degree _) ((((to_rank E).mul (to_degree F)).add ((to_rank F).mul (to_degree E))).congr fun n =>
      show _ = degree (E.obj n ⊗ F.obj n) / _ by rw [Rules.degree_tensor _ (isBundle_obj E n)]; ring))

theorem num_eq_zero (h : (num E).1 = 0) : num E = 0 := by simp [num, Measure.measure_univ_eq_zero.1 ((measureReal_eq_zero_iff).1 h)]

end GaussianFoundations.Cat.Build
end
end

-- Categories/LimitCategory/OptimalRepresentatives.lean
section
noncomputable section
namespace GaussianFoundations.Cat.Build
open CategoryTheory Limits Statement Bridge Filter Topology

theorem exists_best {α : ℕ → Type} (d ρ : ∀ n, α n → ℝ) (x : ∀ n, α n) (z : ∀ n, ρ n (x n) = 0) (pos : ∀ n y, 0 ≤ ρ n y) {A B : ℝ}
    (hA : ∀ᶠ n in hyperfilter ℕ, A ≤ d n (x n)) (hB : ∀ᶠ n in hyperfilter ℕ, ∀ y, d n y ≤ B) : ∃ y : ∀ n, α n,
    Tendsto (fun n => ρ n (y n)) (hyperfilter ℕ) (𝓝 0) ∧ ∀ ε > 0, ∀ᶠ a in atTop, ∀ᶠ n in hyperfilter ℕ, ∀ z, d n z - d n (y n) - a * ρ n z ≤ ε := by
  let S := {t | ∀ δ > 0, ∀ᶠ n in hyperfilter ℕ, ∃ y, ρ n y < δ ∧ t ≤ d n y}
  obtain ⟨s, h⟩ := Real.exists_isLUB (s := S) ⟨A, fun δ p => hA.mono fun n h => ⟨x n, z n ▸ p, h⟩⟩
    ⟨B, fun t h => let ⟨_, ⟨y, _, l⟩, k⟩ := ((h 1 one_pos).and hB).exists; l.trans (k y)⟩
  have near n : ∃ y, ∀ z, max (ρ n y) (s - d n y) < max (ρ n z) (s - d n z) + 1 / (n + 1) := by
    have : Nonempty _ := ⟨x n⟩
    refine (exists_lt_of_ciInf_lt (lt_add_of_pos_right (⨅ y, max (ρ n y) (s - d n y)) (Nat.one_div_pos_of_nat (n := n)))).imp fun y l z => l.trans_le ?_
    gcongr ?_ + _; exact ciInf_le ⟨0, Set.forall_mem_range.2 fun _ => le_max_of_le_left (pos ..)⟩ z
  choose y hy using near
  have k ε (p : 0 < ε) : ∀ᶠ n in hyperfilter ℕ, ρ n (y n) < ε ∧ s - d n (y n) < ε := by
    obtain ⟨t, m, l, -⟩ := h.exists_between_sub_self (half_pos p)
    filter_upwards [m _ (half_pos p), Nat.hyperfilter_le_atTop (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const (half_pos p))] with n ⟨z, a, b⟩ c
    have := hy n z; generalize 1 / (n + 1 : ℝ) = u at *; grind
  refine ⟨y, tendsto_order.2 ⟨fun _ p => .of_forall fun _ => p.trans_le (pos ..), fun ε p => (k ε p).mono fun _ => And.left⟩, fun ε p => ?_⟩
  have : s + ε / 2 ∉ S := fun m => by linarith [h.1 m]
  simp only [S, Set.mem_setOf, not_forall, ← Ultrafilter.eventually_not, not_exists, not_and, not_le] at this
  obtain ⟨δ, q, l⟩ := this
  filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop ((B - s) / δ)] with a u v
  filter_upwards [l, k _ (half_pos p), hB] with n l k b z
  rw [div_le_iff₀ q] at v
  rcases lt_or_ge (ρ n z) δ with c | c
  exacts [by nlinarith [l z c, pos n z], by nlinarith [b z]]

variable {ξ : ℕ → ℝ} {C : ℕ → Type} [∀ n, SmallCategory (C n)] [∀ n, Abelian (C n)] [∀ n, MonoidalCategory (C n)] [∀ n, SymmetricCategory (C n)]
  [∀ n, Numbers (C n)] [∀ n, Statement.Rules (C n)] {E F K : TameSeq C ξ}

theorem exists_between (f : E ⟶ F) (A X : ∀ n, Subobject (E.obj n)) (l : ∀ n, X n ∈ Set.Icc (A n) (ker (f.hom n))) {g : ℕ → ℝ} {c}
    (t : Tendsto (fun n => g n / (ξ n).exp) (hyperfilter ℕ) (𝓝 c)) (d : ∀ n, g n ≤ sz degree (X n)) : ∃ Y : ∀ n, Subobject (E.obj n),
    (∀ n, A n ≤ Y n ∧ Y n ≤ ker (f.hom n)) ∧ Tendsto (fun n => sz rank (Y n) - sz rank (X n)) (hyperfilter ℕ) (𝓝 0) ∧
      IsTame C ξ (fun n => cokernel (Y n).arrow) ∧ (A = ⊥ → IsTame C ξ fun n => Y n) := by
  obtain ⟨y, r, h⟩ := exists_best (α := fun n => Set.Icc (A n) (ker (f.hom n))) (fun n Z => sz degree Z.1 / (ξ n).exp)
    (fun n Z => |sz rank Z.1 - sz rank (X n)|) (fun n => ⟨_, l n⟩) (by simp) (by simp) (A := c - 1) (B := positivePartIntegral (law E) 0 + 1)
    ((t.eventually_const_le (sub_one_lt c)).mono fun n h => by grw [h, d])
    (((to_h₀ E 0).eventually_le_const (lt_add_one _)).mono fun n h Z => by grw [← h, ← le_h₀ (isBundle_obj E n) _ Z.1]; simp [sz, chi])
  choose Y a b s e m using fun n => saturate (y n).2.2 (subbundle_ker (isBundle_obj F n) _)
  simp only [← e] at r
  have key {g : ℕ → ℝ → ℝ} (k : ∀ n w, 0 ≤ w → ∃ Z, A n ≤ Z ∧ Z ≤ ker (f.hom n) ∧
      g n w ≤ sz degree Z - sz degree (Y n) - w * |sz rank Z - sz rank (Y n)|) : Slight ξ g := by
    refine (Slight.add (g := fun n w => g n w - w * |sz rank (Y n) - sz rank (X n)|) (fun ε p => ?_) (.mul r)).mono (by simp)
    filter_upwards [h ε p, eventually_ge_atTop 0] with a h u
    filter_upwards [h] with n h
    have u := mul_nonneg u (ξ n).exp_nonneg
    obtain ⟨Z, l, l', k⟩ := k n _ u
    refine le_trans ?_ (h ⟨Z, l, l'⟩)
    field_simp; nlinarith [m n, abs_sub_le (sz rank Z) (sz rank (Y n)) (sz rank (X n))]
  refine ⟨Y, fun n => ⟨(y n).2.1.trans (a n), b n⟩, (tendsto_zero_iff_abs_tendsto_zero _).2 r, tame_of s (bounded E fun n => ?_) ?_ ?_, ?_⟩
  · linarith [adds rank (isShortExact_iff.1 (isShortExact_arrow (Y n))).2.2, Rules.rank_nonneg (Y n : C n)]
  · refine ((key (g := fun n w => h₀ (cokernel (Y n).arrow) (-w) - h₀ (F.obj n) (-w)) fun n w _ => ?_).add (upper F)).mono (by simp)
    obtain ⟨Z, l, e, -⟩ := exists_h₀_quot (s n) (-w)
    refine ⟨_, ((y n).2.1.trans (a n)).trans (le_inf l (b n)), inf_le_right, ?_⟩
    grw [e, ← sz_add _ (f.hom n) Z, le_h₀ (isBundle_obj F n), abs_of_nonneg (sub_nonneg.2 (rank_mono (le_inf l (b n))))]
    simp only [sz, chi]; linarith
  · refine (lower E).mono fun n w _ => ?_
    obtain ⟨Z, -, -, e⟩ := exists_h₀_quot (s n) w
    grw [e, le_h₀ (isBundle_obj E n), h₁_eq_chi (isBundle_obj E n)]
  · rintro rfl
    refine tame_sub E Y (key fun n w _ => ?_)
    obtain ⟨Z, l, e⟩ := exists_h₀_sub (isBundle_obj E n) w (Y n)
    refine ⟨Z, bot_le, l.trans (b n), ?_⟩
    rw [h₁_eq (bundle_mono (isBundle_obj E n) (Y n).arrow), ← e, abs_of_nonpos (sub_nonpos.2 (rank_mono l))]
    simp only [sz, chi]; linarith

def Short (k : K ⟶ E) (e : E ⟶ F) : Prop := ∀ n, IsShortExact (k.hom n) (e.hom n)

def Thin (f : E ⟶ F) : Prop := Tendsto (fun n => sz rank (ker (f.hom n))) (hyperfilter ℕ) (𝓝 0)

theorem factor (f : E ⟶ F) : ∃ (K I : TameSeq C ξ) (k : K ⟶ E) (e : E ⟶ I) (m : _), Short k e ∧ Thin m ∧ e ≫ m = f := by
  obtain ⟨Y, l, r, q, t⟩ := exists_between f ⊥ (fun n => ker (f.hom n)) (fun _ => ⟨bot_le, le_rfl⟩) (g := fun n => degree (E.obj n) - h₀ (F.obj n) 0)
    (((to_degree E).sub (to_h₀ F 0)).congr (by simp [sub_div])) fun n => by
      grw [← le_h₀ (isBundle_obj F n) 0 (subobjectImage (f.hom n) ⊤), ← sz_ker degree (f.hom n)]; simp [sz, chi]
  have z n : (Y n).arrow ≫ f.hom n = 0 := elementMap_ext fun a => by simpa using le_iff_elems.1 (l n).2 _ ⟨a, rfl⟩
  refine ⟨⟨_, t rfl⟩, ⟨_, q⟩, ⟨fun n => (Y n).arrow⟩, ⟨fun _ => cokernel.π _⟩, ⟨fun n => cokernel.desc _ _ (z n)⟩, fun _ => isShortExact_arrow _,
    (neg_zero (G := ℝ) ▸ r.neg).congr fun n => ?_, term_ext fun _ => cokernel.π_desc ..⟩
  change _ = sz rank (ker (cokernel.desc _ _ (z n)))
  have := sz_ker rank (cokernel.desc _ _ (z n))
  rw [img_top, ← image_eq (cokernel.π _) (cokernel.π_desc ..).symm, ← img_top] at this
  linarith [sz_ker rank (f.hom n), adds rank (isShortExact_iff.1 (isShortExact_arrow (Y n))).2.2]

theorem exists_quotient (r : K ⟶ E) : ∃ (Q : TameSeq C ξ) (q : E ⟶ Q), r ≫ q = 0 ∧
    Tendsto (fun n => sz rank (subobjectImage (r.hom n) ⊤) + sz rank (subobjectImage (q.hom n) ⊤)) (hyperfilter ℕ) (𝓝 (num E).1) := by
  obtain ⟨Y, l, t, q, -⟩ := exists_between (0 : E ⟶ E) (fun n => subobjectImage (r.hom n) ⊤) _
    (fun n => ⟨le_rfl, show _ ≤ ker 0 by simp [le_iff_elems]⟩) (g := fun n => degree (K.obj n) - h₀ (K.obj n) 0)
    (((to_degree K).sub (to_h₀ K 0)).congr (by simp [sub_div])) fun n => by
      grw [← le_h₀ (isBundle_obj K n) 0 (ker (r.hom n)), ← sz_ker degree (r.hom n)]; simp [sz, chi]
  refine ⟨⟨_, q⟩, ⟨fun _ => cokernel.π _⟩, term_ext fun n => ?_, (sub_zero (num E).1 ▸ (to_rank E).sub t).congr fun n => ?_⟩
  · change r.hom n ≫ cokernel.π _ = 0
    exact elementMap_ext fun a => by simpa [cokernel_eq_zero] using le_iff_elems.1 (l n).1 (el (r.hom n) a)
  · change _ = _ + sz rank (subobjectImage (cokernel.π (Y n).arrow) ⊤)
    linarith [sz_ker rank (cokernel.π (Y n).arrow), sz_exact rank (isShortExact_iff.1 (isShortExact_arrow (Y n))).2.2]

end GaussianFoundations.Cat.Build
end
end

-- Categories/LimitCategory/TameCovers.lean
section
noncomputable section
namespace GaussianFoundations.Cat.Build
open CategoryTheory Limits MonoidalCategory Statement Bridge Filter Topology
variable {ξ : ℕ → ℝ} {C : ℕ → Type} [∀ n, SmallCategory (C n)] [∀ n, Abelian (C n)] [∀ n, MonoidalCategory (C n)] [∀ n, SymmetricCategory (C n)]
  [∀ n, Numbers (C n)] [∀ n, Statement.Rules (C n)] {E F G K : TameSeq C ξ} {k : K ⟶ E} {f : E ⟶ F} {g : F ⟶ G}

def Onto (f : E ⟶ F) : Prop := Slight ξ fun n => defect (f.hom n)

theorem Onto.comp (h : Onto f) (k : Onto g) : Onto (f ≫ g) := (h.add k).mono fun n w _ => defect_comp (isBundle_obj E n) (isBundle_obj F n) _ _ w

theorem Onto.of_comp (h : Onto (f ≫ g)) : Onto g := (h.add (lower F)).mono fun n w _ => defect_le (isBundle_obj E n) (isBundle_obj F n) _ _ w

theorem Onto.pull (h : Onto f) (g : G ⟶ F) : ∃ (P : _) (d : P ⟶ G) (u : _), Onto d ∧ d ≫ g = u ≫ f := by
  let S : TameSeq C ξ := ⟨_, tame_biprod E G⟩
  let s : S ⟶ F := ⟨fun n => biprod.fst ≫ f.hom n + biprod.snd ≫ g.hom n⟩
  have : Onto s := .of_comp (f := (⟨fun _ => biprod.inl⟩ : E ⟶ S)) (h.mono fun n w _ =>
    show defect (biprod.inl ≫ (biprod.fst ≫ f.hom n + biprod.snd ≫ g.hom n)) w ≤ _ by simp)
  refine ⟨⟨_, tame_sub S (fun n => ker (s.hom n)) ((this.add (lower F)).mono fun n w _ => h₁_ker (isBundle_obj S n) (isBundle_obj F n) _ w)⟩,
    ⟨fun n => (ker (s.hom n)).arrow ≫ biprod.snd⟩, ⟨fun n => -(ker (s.hom n)).arrow ≫ biprod.fst⟩,
    (h.add (lower F)).mono fun n w _ => defect_pull (isBundle_obj E n) (isBundle_obj F n) (isBundle_obj S n) biprod_zero (adds_biprod ..), term_ext fun n => ?_⟩
  have z : (ker (biprod.fst ≫ f.hom n + biprod.snd ≫ g.hom n)).arrow ≫ (biprod.fst ≫ f.hom n + biprod.snd ≫ g.hom n) = 0 :=
    elementMap_ext fun a => by rw [elementMap_comp₂, elementMap_zero]; exact mem_bot.1 (mem_preimg.1 ⟨a, rfl⟩)
  rw [Preadditive.comp_add, ← Category.assoc, ← Category.assoc] at z
  exact (eq_neg_of_add_eq_zero_right z).trans (Preadditive.neg_comp ..).symm

namespace Thin

theorem of_mono (h : ∀ n, Mono (f.hom n)) : Thin f :=
  tendsto_const_nhds.congr fun n => by rw [show ker (f.hom n) = ⊥ from ext_elems (by simp), sz_bot]

variable (h : Thin f)
include h

theorem onto (e : num E = num F) : Onto f :=
  (((upper E).add (.mul (mul_zero (2 : ℝ) ▸ h.const_mul 2))).add (.of_tendsto (g := fun n w => chi w (F.obj n) - chi w (E.obj n)) fun a => by
    simpa [e, sub_div] using (to_chi F a).sub (to_chi E a))).mono fun n w p => by
      rw [defect]; linarith [h₀_sub_le (isBundle_obj E n) (ker (f.hom n)) (neg_le_self p)]

theorem le (w) : (num E).2 + w * (num E).1 ≤ positivePartIntegral (law F) w := by
  refine ge_of_tendsto (add_zero (positivePartIntegral (law F) w) ▸ (HarderNarasimhanLattice.tendsto_integral_posPart_add (μ := law E) Moment.integrable).const_add _) ((eventually_le_atBot w).mono fun v l => ?_)
  refine (le_of_tendsto_of_tendsto' (to_chi E w) (((to_h₀ F w).add (to_h₀ E v)).add (h.const_mul (w - v))) fun n => ?_).trans (by simp [positivePartIntegral])
  grw [← sz_ker (chi _) (f.hom n), le_h₀ (isBundle_obj F n), le_h₀_sub (isBundle_obj E n) _ le_rfl, h₀_sub_le (isBundle_obj E n) _ (mul_le_mul_of_nonneg_right l (ξ n).exp_nonneg)]
  exact le_of_eq (by field_simp; ring)

theorem eventually_le {ε} (p : 0 < ε) : ∀ᶠ w in atTop, (num E).2 + w * (num E).1 ≤ (num F).2 + w * (num F).1 + ε :=
  ((lower F).lim (fun a => ((to_h₀ F a).sub (to_chi F a)).congr fun n => by rw [h₁_eq_chi (isBundle_obj F n), sub_div]) p).mono fun w _ => by linarith [h.le w]

theorem num_eq (k : Onto f) : num E = num F := by
  have t : Tendsto (fun w => (num F).2 + w * (num F).1 - ((num E).2 + w * (num E).1)) atTop (𝓝 0) :=
    Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε p => by
      filter_upwards [h.eventually_le p, (Slight.mono (g' := fun n w => chi w (F.obj n) - chi w (E.obj n)) k (by simp [defect, h₀_nonneg])).lim
        (fun a => ((to_chi F a).sub (to_chi E a)).congr fun _ => (sub_div ..).symm) p] with w a b
      rw [Real.closedBall_eq_Icc]; constructor <;> linarith
  have r : 0 - 0 = (num F).1 - (num E).1 :=
    tendsto_nhds_unique ((t.comp (tendsto_atTop_add_const_right _ 1 tendsto_id)).sub t) (tendsto_const_nhds.congr fun w => by dsimp; ring)
  have d : 0 = (num F).2 - (num E).2 := tendsto_nhds_unique t (tendsto_const_nhds.congr fun w => by linear_combination w * r)
  ext <;> linarith

omit h in
set_option maxHeartbeats 700000 in
private theorem rank_ker {D : Type} [SmallCategory D] [Abelian D] [MonoidalCategory D] [SymmetricCategory D] [Numbers D] [Statement.Rules D]
    {P Q : D} (d : P ⟶ Q) : sz rank (ker d) = rank (kernel d) := by
  obtain ⟨K, v, i, w⟩ := exists_ker d
  rw [sz_exact rank w]
  obtain ⟨z, e⟩ := shortComplex_exact_of_exact_el w
  have m : Mono (ShortComplex.mk v d z).f := i
  let u : K ≅ kernel d := IsLimit.conePointUniqueUpToIso e.fIsKernel (limit.isLimit (parallelPair d 0))
  exact adds_iso rank u.hom

omit h in
set_option maxHeartbeats 500000 in
private theorem rank_ker_map {D : Type} [SmallCategory D] [Abelian D] [MonoidalCategory D] [SymmetricCategory D] [Numbers D] [Statement.Rules D]
    {P Q : D} (d : P ⟶ Q) (T : D ⥤ D) [PreservesFiniteLimits T] :
    rank (T.obj (kernel d)) = sz rank (ker (T.map d)) := by
  rw [rank_ker]
  exact adds_iso rank (PreservesKernel.iso T d).hom

omit h in
set_option maxHeartbeats 500000 in
private theorem rank_whisker {D : Type} [SmallCategory D] [Abelian D] [MonoidalCategory D] [SymmetricCategory D] [Numbers D] [Statement.Rules D]
    {V P Q : D} (b : IsBundle V) (d : P ⟶ Q) : rank V * sz rank (ker d) = sz rank (ker (V ◁ d)) := by
  have := Rules.left_exact b
  rw [rank_ker, ← Rules.rank_tensor _ b]
  exact rank_ker_map d (tensorLeft V)

theorem left (U : TameSeq C ξ) : Thin (U ◁ f) := by
  have t := (to_rank U).mul h
  rw [mul_zero] at t
  exact t.congr fun n => rank_whisker (isBundle_obj U n) (f.hom n)

end Thin

namespace Short
variable (h : Short k f)
include h

theorem zero : k ≫ f = 0 := term_ext fun n => (h n).1
theorem thin : Thin k := .of_mono fun n => (h n).2.mono_f
theorem onto : Onto f := (lower K).mono fun n w _ => defect_exact (isBundle_obj E n) (h n) w

theorem num_eq : num E = num K + num F :=
  Prod.ext (tendsto_nhds_unique (to_rank _) (((to_rank K).add (to_rank F)).congr fun n => (Rules.rank_add (h n).2).symm))
    (tendsto_nhds_unique (to_degree _) (((to_degree K).add (to_degree F)).congr fun n => by rw [← add_div, ← Rules.degree_add (h n).2]))

theorem left (U : TameSeq C ξ) : Short (U ◁ k) (U ◁ f) := fun n =>
  have := Rules.left_exact (isBundle_obj U n); ⟨_, (h n).2.map_of_exact (tensorLeft (U.obj n))⟩

theorem to_image (t : Thin g) : Tendsto (fun n => sz rank (subobjectImage ((f ≫ g).hom n) ⊤)) (hyperfilter ℕ) (𝓝 (num F).1) :=
  (sub_zero (num F).1 ▸ (to_rank F).sub t).congr fun n => by
    have : Epi (f.hom n) := (h n).2.epi_g
    rw [img_top, image_eq (g := (f ≫ g).hom n) (f.hom n) rfl, ← img_top]; linarith [sz_ker rank (g.hom n)]

theorem kernel (t : Thin g) {S} (s : S ⟶ E) (z : s ≫ f ≫ g = 0) : ∃ (P : _) (d : P ⟶ S) (u : _), Onto d ∧ d ≫ s = u ≫ k := by
  obtain ⟨P, I, d, e, m, a, b, c⟩ := factor (s ≫ f)
  have z' : d ≫ s ≫ f = 0 := by simp [← c, post21 a.zero]
  have : (num I).1 = 0 := tendsto_nhds_unique (c ▸ a.to_image b) (squeeze_zero (fun _ => Rules.rank_nonneg _) (fun n => rank_mono (by
    rw [img_le_iff, preimg_preimg, show (s ≫ f).hom n ≫ g.hom n = 0 from (let hCongr1 := (Category.assoc ..).trans z; congr(($hCongr1).hom n))]; simp [le_iff_elems, -top_le_iff])) t)
  choose u e using fun n => let ⟨_, _, h⟩ := isShortExact_iff.1 (h n); exists_factor (k.hom n) (d.hom n ≫ s.hom n) fun x => (h _).1 (by
    rw [← elementMap_comp₂, Category.assoc, show d.hom n ≫ s.hom n ≫ f.hom n = 0 from (let hCongr1 := z'; congr(($hCongr1).hom n)), elementMap_zero])
  exact ⟨P, d, ⟨u⟩, a.thin.onto (by simp [a.num_eq, num_eq_zero I this]), term_ext fun n => (e n).symm⟩

end Short

instance : CoverKernelCategory (TameSeq C ξ) where
  Cover := Onto
  cover_id _ := (Thin.of_mono fun _ => inferInstanceAs (Mono (𝟙 _))).onto rfl
  cover_comp := .comp
  cover_pull g h := h.pull g
  exists_kernel f := by obtain ⟨K, I, k, e, m, h, t, rfl⟩ := factor f; exact ⟨K, k, by simp [post21 h.zero], h.kernel t⟩

instance : Flat (TameSeq C ξ) where
  cover U _ _ f c := by
    obtain ⟨K, I, k, e, m, h, t, rfl⟩ := factor f
    exact whiskerLeft_comp U e m ▸ (h.left U).onto.comp ((t.left U).onto (by rw [num_tensor, num_tensor, t.num_eq (.of_comp c)]))
  kernel U _ _ f := by
    obtain ⟨K, I, k, e, m, h, t, rfl⟩ := factor f
    exact ⟨K, k, by simp [post21 h.zero], fun s z => (h.left U).kernel (t.left U) s (by rwa [← whiskerLeft_comp])⟩
  iso e := Onto.of_comp (f := e.inv) (by rw [e.inv_hom_id]; exact CoverKernelCategory.cover_id (T := TameSeq C ξ) _)

end GaussianFoundations.Cat.Build
end
end

-- Categories/LimitCategory/RanksAndDegrees.lean
section
noncomputable section
namespace GaussianFoundations.Cat.Build
open CategoryTheory Limits Statement Bridge Function

section
variable {D : Type} [SmallCategory D] [Abelian D] {K K' E M M' M'' : D} {k : K ⟶ E} {k' : K' ⟶ E} {p : E ⟶ M} {f : M' ⟶ M} {g : M ⟶ M''}

theorem exists_extension (h : IsShortExact k p) (h' : IsShortExact k' (p ≫ g)) (s : IsShortExact f g) : ∃ (u : K ⟶ K') (v : K' ⟶ M'), IsShortExact u v := by
  simp only [isShortExact_iff] at *
  obtain ⟨⟨_, _, h⟩, ⟨_, -, h'⟩, _, -, s⟩ := And.intro h (And.intro h' s)
  obtain ⟨u, rfl⟩ := exists_factor k' k fun a => (h' _).1 (by simp [h.apply_apply_eq_zero])
  obtain ⟨v, e⟩ := exists_factor f (k' ≫ p) fun a => (s _).1 (by simpa using h'.apply_apply_eq_zero a)
  have e a : el f (el v a) = el p (el k' a) := by rw [← elementMap_comp₂, e, elementMap_comp₂]
  refine ⟨u, v, mono_of_mono u k', epi_iff.2 fun b => ?_, fun a => by rw [← el_eq_zero_iff f, e, h _]; simp [(el_injective₂ k').eq_iff]⟩
  obtain ⟨a, l⟩ := elements_surjective_of_epi p (el f b)
  obtain ⟨a, rfl⟩ := (h' a).1 (by simp [l, s.apply_apply_eq_zero])
  exact ⟨a, el_injective₂ f (by rw [e, l])⟩

theorem exists_iso_of_range (k : K ⟶ E) (k' : K' ⟶ E) [Mono k] [Mono k'] (h : Set.range (el k) = .range (el k')) : ∃ e : K ≅ K', e.hom ≫ k' = k := by
  obtain ⟨⟨u, e⟩, v, e'⟩ := And.intro (exists_factor k' k fun a => h.le ⟨a, rfl⟩) (exists_factor k k' fun a => h.ge ⟨a, rfl⟩)
  exact ⟨⟨u, v, by simp [← cancel_mono k, e, e'], by simp [← cancel_mono k', e, e']⟩, e⟩

end

variable {ξ : ℕ → ℝ} {C : ℕ → Type} [∀ n, SmallCategory (C n)] [∀ n, Abelian (C n)] [∀ n, MonoidalCategory (C n)] [∀ n, SymmetricCategory (C n)]
  [∀ n, Numbers (C n)] [∀ n, Statement.Rules (C n)] {E F G K K' : TameSeq C ξ} {k : K ⟶ E} {f : E ⟶ F} {M N Q : Formal (TameSeq C ξ)}

theorem Onto.epi (h : Onto f) : Epi (free.map f) := CoverKernelCategory.Cover.epi h

theorem Onto.of_epi (h : Epi (free.map f)) : Onto f := by
  obtain ⟨_, c, u, h, e⟩ : Within (𝟙 F) f := (within_iff (M := ⟨f⟩)).2 (by simpa using zero_of_epi_comp (free.map f) ((within_iff (M := ⟨f⟩)).1 .refl))
  exact .of_comp (f := u) (by rwa [← e, Category.comp_id])

theorem isZero_free (z : (num K).1 = 0) : IsZero (free.obj K) :=
  have := (Thin.onto (f := (0 : K ⟶ K)) (squeeze_zero (fun _ => Rules.rank_nonneg _) (fun _ => rank_le _) (z ▸ to_rank K)) rfl).epi
  .of_epi_eq_zero _ (free.map_zero K K)

theorem Thin.mono (t : Thin f) : Mono (free.map f) := by
  obtain ⟨K, I, k, e, m, h, t', rfl⟩ := factor f
  have z : (num K).1 = 0 := tendsto_nhds_unique (by simpa [h.num_eq] using (to_rank E).sub (h.to_image t'))
    (t.congr fun n => eq_sub_of_add_eq (sz_ker rank _))
  have z : free.map k = 0 := (isZero_free z).eq_of_src ..
  have e := exact_map_free (r := k) (f := e ≫ m) (by simp [post21 h.zero]) (h.kernel t')
  exact mono_iff.2 ((injective_iff_map_eq_zero _).2 fun a h => by obtain ⟨b, rfl⟩ := (e a).1 h; simp [z])

theorem Short.exact (h : Short k f) : IsShortExact (free.map k) (free.map f) := isShortExact_iff.2 ⟨h.thin.mono, h.onto.epi,
  exact_map_free h.zero fun s z => h.kernel (g := 𝟙 F) (.of_mono fun _ => inferInstanceAs (Mono (𝟙 _))) s (by simpa)⟩

theorem exists_thin (g : M ⟶ free.obj E) [Mono g] : ∃ (I : _) (m : I ⟶ E), Thin m ∧ ∃ e : free.obj I ≅ M, e.hom ≫ g = free.map m := by
  obtain ⟨S, s, p, _, l⟩ := exists_range g
  obtain ⟨K, I, k, e, m, h, t, rfl⟩ := factor s
  have := t.mono; have := h.onto.epi
  refine ⟨I, m, t, exists_iso_of_range _ _ ?_⟩
  rw [← (elements_surjective_of_epi p).range_comp, ← (elements_surjective_of_epi (free.map e)).range_comp]; simp [comp_def, ← elementMap_comp₂, l]

theorem exists_resolution (p : free.obj E ⟶ M) [Epi p] : ∃ (K : _) (k : K ⟶ E), Thin k ∧ IsShortExact (free.map k) p := by
  obtain ⟨_, g, _, h⟩ := exists_ker p
  obtain ⟨K, k, t, e, l⟩ := exists_thin g
  exact ⟨K, k, t, isShortExact_iff.2 ⟨t.mono, ‹_›, fun a => by simp [h a, ← l, (elements_surjective_of_epi e.hom).exists]⟩⟩

theorem num_zero (z : IsZero (free.obj K)) : num K = 0 := by
  obtain ⟨_, _, _, _, _, h, t, -⟩ := factor (𝟙 K)
  simpa [h.thin.num_eq (.of_epi (z.epi _)), t.num_eq (.of_epi (z.epi _))] using h.num_eq

theorem exists_graph (x : free.obj E ⟶ free.obj F) : ∃ (I : _) (b : I ⟶ F) (e : free.obj I ≅ free.obj E), num I = num E ∧ e.hom ≫ x = free.map b := by
  obtain ⟨g, a, b⟩ : ∃ g : _ ⟶ free.obj (E ⊞ F), g ≫ free.map biprod.fst = 𝟙 _ ∧ g ≫ free.map biprod.snd = x :=
    ⟨free.map biprod.inl + x ≫ free.map biprod.inr, by simp [← Functor.map_comp]⟩
  have := mono_of_mono_fac a
  obtain ⟨I, m, -, e, l⟩ := exists_thin g
  refine ⟨I, m ≫ biprod.snd, e, ?_, by simp [← l, b]⟩
  obtain ⟨K, J, k, q, j, h, t, c⟩ := factor (m ≫ biprod.fst)
  have c : free.map (q ≫ j) = e.hom := by simp [c, ← l, a]
  have := h.thin.mono
  rw [h.num_eq, num_zero (.of_mono_eq_zero (free.map k ≫ e.hom) (by rw [← c, ← Functor.map_comp, post21 h.zero]; simp)),
    zero_add, t.num_eq (.of_comp (f := q) (.of_epi (c ▸ inferInstance)))]

theorem exists_kernel (x : free.obj E ⟶ free.obj F) [Epi x] : ∃ (K : _) (y : free.obj K ⟶ _), IsShortExact y x ∧ num E = num K + num F := by
  obtain ⟨I, b, e, n, l⟩ := exists_graph x
  obtain ⟨K, J, k, q, j, h, t, rfl⟩ := factor b
  obtain ⟨_, _, s⟩ := isShortExact_iff.1 h.exact
  have := t.mono
  refine ⟨K, free.map k ≫ e.hom, isShortExact_iff.2 ⟨inferInstance, ‹_›, (elements_surjective_of_epi e.hom).forall.2 fun a => ?_⟩, ?_⟩
  · rw [← elementMap_comp₂, l]; simp [s a, (el_injective₂ e.hom).eq_iff]
  · rw [← n, h.num_eq, t.num_eq (.of_comp (f := q) (.of_epi (l ▸ inferInstance)))]

theorem num_iso (e : free.obj E ≅ free.obj F) : num E = num F := by
  obtain ⟨K, y, s, n⟩ := exists_kernel e.hom
  have : Mono y := s.2.mono_f
  rw [n, num_zero (.of_mono_eq_zero _ s.1), zero_add]

theorem num_add {x : free.obj K ⟶ free.obj E} {y : _ ⟶ free.obj F} (h : IsShortExact x y) : num E = num K + num F := by
  obtain ⟨_, _, h⟩ := isShortExact_iff.1 h
  obtain ⟨K', x', s, n⟩ := exists_kernel y
  obtain ⟨_, _, s⟩ := isShortExact_iff.1 s
  rw [n, num_iso (exists_iso_of_range x' x (Set.ext fun a => (s a).symm.trans (h a))).choose]

def nums (M : Formal (TameSeq C ξ)) : ℝ × ℝ := num M.E - num (exists_resolution M.gen).choose

theorem nums_eq {x : free.obj K ⟶ free.obj E} {p : _ ⟶ M} (h : IsShortExact x p) : nums M = num E - num K := by
  have : Epi p := h.2.epi_g
  obtain ⟨G, q, q', _, _, e⟩ : ∃ (G : _) (q : free.obj G ⟶ _) (q' : _), Epi q ∧ Epi q' ∧ q ≫ p = q' ≫ M.gen :=
    ⟨_, Formal.gen _ ≫ pullback.fst p M.gen, Formal.gen _ ≫ pullback.snd p M.gen, inferInstance, inferInstance, by simp [pullback.condition]⟩
  obtain ⟨K', k', -, h'⟩ := exists_resolution (q ≫ p)
  have key {K E} {x : free.obj K ⟶ free.obj E} {p : _ ⟶ M} (h : IsShortExact x p) q [Epi q] (h' : IsShortExact (free.map k') (q ≫ p)) :
      num E - num K = num G - num K' := by
    obtain ⟨_, _, s, n⟩ := exists_kernel q
    obtain ⟨_, _, t⟩ := exists_extension s h' h
    rw [n, num_add t]; abel
  exact (key (exists_resolution M.gen).choose_spec.choose_spec.2 q' (e ▸ h')).trans (key h q h').symm

theorem nums_free (e : free.obj E ≅ M) : nums M = num E := by
  obtain ⟨K, k, t, s⟩ := exists_resolution e.hom
  have := t.mono
  rw [nums_eq s, num_zero (K := K) (.of_mono_eq_zero _ s.1), sub_zero]

theorem nums_add {f : M ⟶ N} {g : N ⟶ Q} (h : IsShortExact f g) : nums N = nums M + nums Q := by
  have : Epi g := h.2.epi_g
  obtain ⟨⟨_, _, -, a⟩, _, _, -, b⟩ := And.intro (exists_resolution N.gen) (exists_resolution (N.gen ≫ g))
  obtain ⟨_, _, c⟩ := exists_extension a b h
  rw [nums_eq a, nums_eq b, nums_eq c]; abel

end GaussianFoundations.Cat.Build
end
end

-- Categories/LimitCategory/Main.lean
section
noncomputable section
namespace GaussianFoundations.Cat.Build
open CategoryTheory Limits MonoidalCategory Statement Bridge Filter Topology
variable {ξ : ℕ → ℝ} {C : ℕ → Type} [∀ n, SmallCategory (C n)] [∀ n, Abelian (C n)] [∀ n, MonoidalCategory (C n)] [∀ n, SymmetricCategory (C n)]
  [∀ n, Numbers (C n)] [∀ n, Statement.Rules (C n)] {E F : TameSeq C ξ} {M N : Formal (TameSeq C ξ)}

instance : Numbers (Formal (TameSeq C ξ)) := ⟨fun M => (nums M).1, fun M => (nums M).2, fun M => law (Classical.epsilon fun E => Nonempty (free.obj E ≅ M))⟩

instance : Bridge.Adds (rank (C := Formal (TameSeq C ξ))) := ⟨fun h => congrArg Prod.fst (nums_add ⟨_, h⟩)⟩
instance : Bridge.Adds (degree (C := Formal (TameSeq C ξ))) := ⟨fun h => congrArg Prod.snd (nums_add ⟨_, h⟩)⟩

theorem rank_def : rank M = (nums M).1 := rfl
theorem degree_def : degree M = (nums M).2 := rfl

theorem rank_nonneg (M : Formal (TameSeq C ξ)) : 0 ≤ rank M := by
  obtain ⟨K, k, t, h⟩ := exists_resolution M.gen
  rw [rank_def, nums_eq h, ← add_zero (Prod.fst _)]
  exact ge_of_tendsto' (((to_rank M.E).sub (to_rank K)).add t) fun n => by linarith [sz_ker rank (k.hom n), rank_le (subobjectImage (k.hom n) ⊤)]

theorem length_pos (r : rank M = 0) (z : ¬IsZero M) : 0 < degree M := by
  obtain ⟨K, k, t, h⟩ := exists_resolution M.gen
  contrapose! z
  simp only [rank_def, degree_def, nums_eq h, Prod.fst_sub, Prod.snd_sub, sub_eq_zero, sub_nonpos] at r z
  have := (t.onto (Prod.ext r.symm (z.antisymm' (le_of_forall_pos_le_add fun ε p => by
    obtain ⟨w, l⟩ := (t.eventually_le p).exists; rw [r] at l; linarith)))).epi
  exact .of_epi_eq_zero M.gen (zero_of_epi_comp _ h.1)

theorem to_image (f : E ⟶ F) : Tendsto (fun n => sz rank (subobjectImage (f.hom n) ⊤)) (hyperfilter ℕ) (𝓝 (sz rank (subobjectImage (free.map f) ⊤))) := by
  obtain ⟨K, I, k, e, m, h, t, rfl⟩ := factor f
  have := t.mono; have := h.onto.epi
  rw [img_top (free.map _), image_eq _ (free.map_comp e m), ← img_top, sz_img, sz_top, rank_def, nums_free (.refl _)]; exact h.to_image t

theorem exists_embedding (p : free.obj E ⟶ M) [Epi p] : ∃ (Q : _) (q : E ⟶ Q) (g : _), p ≫ g = free.map q ∧ sz rank (ker g) = 0 := by
  obtain ⟨K, k, -, h⟩ := exists_resolution p
  obtain ⟨-, -, h⟩ := isShortExact_iff.1 h
  obtain ⟨Q, q, z, t⟩ := exists_quotient k
  obtain ⟨g, e⟩ := exists_desc p (free.map q) fun a e => by obtain ⟨b, rfl⟩ := (h a).1 e; simp [← elementMap_comp₂, ← Functor.map_comp, z]
  have := tendsto_nhds_unique t ((to_image k).add (to_image q))
  rw [img_eq_ker h, img_top, image_eq p e.symm, ← img_top, ← nums_free (.refl _), ← rank_def] at this
  have a := sz_ker rank p
  rw [show subobjectImage p ⊤ = ⊤ from ext_elems fun a => by simpa using elements_surjective_of_epi p a, sz_top] at a
  exact ⟨Q, q, g, e, by linarith [sz_ker rank g]⟩

theorem mono_of_ker {g : M ⟶ N} (h : ker g = ⊥) : Mono g :=
  mono_iff.2 ((injective_iff_map_eq_zero _).2 (by simpa using le_iff_elems.1 h.le))

theorem exists_free (b : IsBundle M) : ∃ E, Nonempty (free.obj E ≅ M) := by
  obtain ⟨Q, -, g, -, h⟩ := exists_embedding M.gen
  have := mono_of_ker (b _ h)
  obtain ⟨I, -, -, e, -⟩ := exists_thin g
  exact ⟨I, ⟨e⟩⟩

section
variable (e : free.obj E ≅ M)
include e

theorem bundle_free : IsBundle M := fun Y z => by
  obtain ⟨I, -, -, i, -⟩ := exists_thin (Y.arrow ≫ e.inv)
  rw [rank_def, nums_free i] at z
  exact Y.mk_arrow ▸ Subobject.mk_eq_bot_iff_zero.2 (((isZero_free z).of_iso i.symm).eq_of_src ..)

theorem isGreatest_free (w) : IsGreatest (.range fun Y : Subobject M => sz degree Y + w * sz rank Y) (positivePartIntegral (law E) w) := by
  refine ⟨?_, Set.forall_mem_range.2 fun Y => ?_⟩
  · choose Y h using fun n => exists_h₀ (isBundle_obj E n) (w * (ξ n).exp)
    let I : TameSeq C ξ := ⟨_, tame_sub E Y fun ε p => (eventually_ge_atTop w).mono fun a l => .of_forall fun n => by
      simp only [h₁_eq (bundle_mono (isBundle_obj E n) (Y n).arrow)]
      grw [h₀_sub_le (isBundle_obj E n) _ (mul_le_mul_of_nonneg_right l (ξ n).exp_nonneg), ← h]
      exact le_of_eq_of_le (by simp only [sz, chi]; ring) p.le⟩
    let m : I ⟶ E := ⟨fun n => (Y n).arrow⟩
    have := (Thin.of_mono (f := m) fun n => (Y n).arrow_mono).mono
    refine ⟨subobjectImage (free.map m ≫ e.hom) ⊤, ?_⟩
    dsimp only
    rw [sz_img, sz_img, sz_top, sz_top, rank_def, degree_def, nums_free (.refl _)]
    exact tendsto_nhds_unique (to_chi I w) ((to_h₀ E w).congr fun n => by rw [← h])
  · obtain ⟨I, m, t, i, -⟩ := exists_thin (Y.arrow ≫ e.inv)
    rw [sz, sz, rank_def, degree_def, nums_free i]; exact t.le w

theorem slopes_free : Statement.slopes M = law E := HarderNarasimhanLattice.measure_ext_of_integral_posPart_add (μ := law _) Moment.integrable Moment.integrable fun w =>
  (isGreatest_free (Classical.epsilon_spec (p := fun E => Nonempty (free.obj E ≅ M)) ⟨E, ⟨e⟩⟩).some w).unique (isGreatest_free e w)

theorem left_exact : PreservesFiniteLimits (tensorLeft M) := preservesFiniteLimits_of_natIso (F := tensorLeft (free.obj E)) ((tensoringLeft _).mapIso e)

def productIso (e' : free.obj F ≅ N) : free.obj (E ⊗ F) ≅ M ⊗ N := (Functor.Monoidal.μIso free E F).symm ≪≫ (e ⊗ᵢ e')

theorem nums_tensor (N) : nums (M ⊗ N) = (rank M * rank N, rank M * degree N + rank N * degree M) := by
  obtain ⟨K, k, -, h⟩ := exists_resolution N.gen
  have := left_exact e
  have a := nums_add (f := M ◁ free.map k) (g := M ◁ N.gen) ⟨_, h.2.map_of_exact (tensorLeft M)⟩
  rw [eq_sub_of_add_eq' a.symm, nums_free (productIso e (.refl _)), nums_free (productIso e (.refl _))]
  simp only [rank_def, degree_def, nums_eq h, nums_free e, num_tensor]; ext <;> dsimp <;> ring

end

instance : Statement.Rules (Formal (TameSeq C ξ)) where
  rank_nonneg := rank_nonneg
  rank_add := Bridge.Adds.out
  degree_add := Bridge.Adds.out
  length_pos := length_pos
  exists_torsion M := by
    obtain ⟨Q, -, g, -, h⟩ := exists_embedding M.gen
    exact ⟨ker g, h, fun Y (z : sz rank Y = 0) => img_le_iff.1 (bundle_free (.refl _) _
      ((rank_nonneg _).antisymm' (by linarith [sz_add rank g Y, rank_nonneg (Subobject.underlying.obj (Y ⊓ ker g))]))).le⟩
  right_exact _ := right_exact
  left_exact b := let ⟨_, ⟨e⟩⟩ := exists_free b; left_exact e
  bundle_unit := bundle_free (.refl (free.obj _))
  bundle_tensor b b' := let ⟨_, ⟨e⟩⟩ := exists_free b; let ⟨_, ⟨e'⟩⟩ := exists_free b'; bundle_free (productIso e e')
  rank_tensor N b := let ⟨_, ⟨e⟩⟩ := exists_free b; congrArg Prod.fst (nums_tensor e N)
  degree_tensor N b := let ⟨_, ⟨e⟩⟩ := exists_free b; congrArg Prod.snd (nums_tensor e N)
  slopes_mass b := by obtain ⟨_, ⟨e⟩⟩ := exists_free b; simp [slopes_free e, rank_def, nums_free e, num]
  slopes_moment b := by obtain ⟨_, ⟨e⟩⟩ := exists_free b; rw [slopes_free e, degree_def, nums_free e]; exact ⟨Moment.integrable, rfl⟩
  slopes_max w b := let ⟨_, ⟨e⟩⟩ := exists_free b; slopes_free e ▸ isGreatest_free e w
  slopes_tensor b b' := by
    obtain ⟨⟨_, ⟨e⟩⟩, _, ⟨e'⟩⟩ := And.intro (exists_free b) (exists_free b')
    rw [slopes_free e, slopes_free e', slopes_free (productIso e e'), law_tensor]
  exists_constant {r} p := by
    choose U c e using fun n => Rules.exists_constant (C := C n) p
    let E : TameSeq C ξ := ⟨U, areConstants_le C ξ U ⟨c, r, .of_forall fun n => (e n).le⟩⟩
    simp only [constant_iff] at c
    refine ⟨free.obj E, ⟨bundle_free (.refl _), ?_⟩, ?_⟩
    · rw [slopes_free (.refl _)]
      refine ae_zero Moment.integrable (tendsto_nhds_unique (to_degree E) (by simp [E, c])) ?_
      simpa [positivePartIntegral] using le_of_tendsto' (to_h₀ E 0) fun n => div_nonpos_of_nonpos_of_nonneg ((h₀_le_iff (c n).1).2 (by simp [c])) (ξ n).exp_nonneg
    · rw [rank_def, nums_free (.refl _)]; exact tendsto_nhds_unique (to_rank E) (by simp [E, e])

end Build

open Build CategoryTheory Limits Bridge in
theorem limitsExist : LimitsExist := fun C _ _ _ _ _ _ ξ => ⟨{
  D := Formal (TameSeq C ξ)
  lim := free
  bundle _ := bundle_free (.refl _)
  exact _ _ := Short.exact
  tendsto_rank := to_image
  tendsto_h₀ E w := by rw [h₀.eq_1 (free.obj E), slopes_free (.refl _)]; exact to_h₀ E w
  exists_iso := exists_free
  exists_epi M := ⟨_, M.gen, inferInstance⟩
  recover {F Y} b := by
    obtain ⟨Q, q, g, l, z⟩ := exists_embedding (cokernel.π Y.arrow)
    obtain ⟨K, I, k, e, m, h, t, rfl⟩ := Build.factor q
    have := mono_of_ker (b _ z); have := t.mono
    refine ⟨K, I, k, e, h, (img_eq_ker (isShortExact_iff.1 h.exact).2.2).trans (ext_elems fun a => ?_)⟩
    rw [← cokernel_eq_zero (X := Y), ← el_eq_zero_iff g, ← elementMap_comp₂, l]; simp }⟩

end GaussianFoundations.Cat
end
end

-- Cube/InfinitelyManySites/FiniteStage.lean
section
noncomputable section
namespace GaussianFoundations.Cube.InfiniteSiteLimit
open NumberField IsDedekindDomain Filter Topology Lin.Sub Equiv

variable {K : Type} [Field K] [NumberField K] (s : Type) [Fintype s] [DecidableEq s]
  (S : Finset (HeightOneSpectrum (𝓞 K))) (C D : ℝ)

structure Stage where
  F : Fibre s (coeffs s S) (places S) C D
  pre : PreDegrees (finsuppDivisors K) F.L
  degree (E : Spot K →₀ ℝ) : E.support.eraseNone ⊆ S → pre.degree (divisor E) = (finsuppDivisors K).degree (divisor E)
  neutral (ξ t) : F.q ξ t ∈ closure {X | pre.Def X ∧ pre.ht X ≤ 0}
  graph (r : Op (Adm s S) s) : ∃ G, IsGraph (Module.toAddMonoidEnd _ F.L.M r) G ∧ pre.Def G ∧
    ∀ g a E, r = .single g a → SizeLe a.1 E → pre.ht G ≤ pre.vol (Sum.elim (fun _ => 0) fun _ => divisor E) G

variable {s S C D}

theorem nonempty_stage (F : Fibre s (coeffs s S) (places S) C D) (hD : 0 < D) : Nonempty (Stage s S C D) := by
  obtain ⟨p, deg, const, graph⟩ := F.lengths.exists_pre F.top_mem (𝒟 := finsuppDivisors K)
    (fun q => (part S q).comp (finsuppDivisors K).group.subtype) (by
      rintro (_ | _) E E'; exacts [mul_min_of_nonneg _ _ (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ K))), rfl])
  refine ⟨F, p, fun E h => (deg _).trans ((sum_part S h).trans (degree_divisor E).symm),
    F.q_mem hD ?_ fun j => (const j).imp_right le_of_eq, fun r => (graph r).imp fun G h => ⟨h.1, h.2.1, ?_⟩⟩
  · refine ⟨⟨by simp, by simpa [p.ht_top, Lin.Sub.ker] using (p.ht_le (p.Def.top (ι := Unit)) (1 : Mat Unit Unit)).1⟩, ⟨by simp, p.ht_top.le⟩,
      fun h h' => ⟨p.Def.inf h.1 h'.1, ?_⟩, fun h h' => ⟨p.Def.sup h.1 h'.1, ?_⟩⟩
    all_goals have d := p.Def.prod h.1 h'.1; have l := (p.ht_prod h.1 h'.1).trans_le (add_nonpos h.2 h'.2)
    · rw [inf_eq_ker]; exact (p.ht_le (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) _).2.trans ((p.ht_le d _).1.trans l)
    · rw [Lin.Sub.sup_eq_map]; exact (p.ht_le d _).2.trans l
  rintro g a E rfl l
  exact h.2.2 _ fun q => Subring.subset_closure ⟨a, g, _, small S l q, rfl⟩

theorem exists_res {α β : Type} [Finite β] {r : α → β} (hr : r.Surjective) (γ : Perm α)
    (h : ∀ x y, r x = r y → r (γ x) = r (γ y)) : ∃ g : Perm β, ∀ x, g (r x) = r (γ x) := by
  choose e he using hr
  exact ⟨.ofBijective (fun b => r (γ (e b))) (Finite.surjective_iff_bijective.1 fun b =>
    ⟨r (γ.symm (e b)), by simp [h _ _ (he _), he]⟩), fun x => h _ _ (he _)⟩

variable (T : Finset Site)

def restrictGate (γ : Perm (Site → Bool)) : Perm (T → Bool) :=
  Classical.epsilon fun g => ∀ x : Site → Bool, g (fun t => x t) = fun t : T => γ x t

def resPerm (σ : Perm Site) (x : T) : T := if h : σ x ∈ T then ⟨_, h⟩ else x

theorem res_surjective : Function.Surjective fun (x : Site → Bool) (t : T) => x t :=
  Subtype.val_injective.surjective_comp_right

variable {T} {I : Finset Site}

theorem restrictGate_apply {γ} (h : IsGate ↑I γ) (l : I ⊆ T) : ∀ x : Site → Bool, restrictGate T γ (fun t => x t) = fun t : T => γ x t :=
  Classical.epsilon_spec <| exists_res (res_surjective T) γ fun x y e => funext fun t => by
    by_cases m : t.1 ∈ I
    · exact h.reads x y (fun b m => congrFun e ⟨b, l m⟩) _ m
    · simpa [h.writes _ _ m] using congrFun e t

theorem isGate_restrictGate {γ} (h : IsGate ↑I γ) (l : I ⊆ T) : IsGate {t : T | t.1 ∈ I} (restrictGate T γ) := by
  constructor <;> simp only [(res_surjective T).forall, restrictGate_apply h l]
  exacts [fun x b => h.writes x b, fun x y e b => h.reads x y (fun b m => e ⟨b, l m⟩ m) b]

theorem resPerm_apply {σ : Perm Site} (h : ∀ s ∉ I, σ s = s) (l : I ⊆ T) (x : T) : resPerm T σ x = σ x := by
  rw [resPerm, dite_eq_left]; by_contra m
  exact m ((σ.injective (h _ fun k => m (l k))).symm ▸ x.2)

theorem eq_zero_of_neg {L : Lin} [Ranked L] [Degrees L] {a : AddMonoid.End L.M} {E} (h : IsMorphism a E)
    (l : ddeg E < 0) : a = 0 := by
  obtain ⟨G, e, b, d⟩ := h
  have := d.trans (Degrees.exact (f := .snd) (E := fun _ => 0 + E) (by simp +contextual [Mat.Integral]) b)
  have n := Degrees.ht_nonneg (X := G ⊓ ker .snd) (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))))
  have k : G ⊓ ker .snd = (G.comap .inl).prod ⊥ := by apply GaussianFoundations.Lin.Sub.ext; intro; simp +contextual [e _, funext_iff, Unique.forall_iff]
  rw [k] at this n
  simp only [Degrees.vol_prod, Degrees.vol_add, Degrees.vol_zero, Degrees.vol_bot] at this
  have z : G.map .snd = ⊥ := rk_eq_zero.1 <| le_antisymm
    (by nlinarith [show (Degrees.divisors L).degree E < 0 from l, Degrees.ht_nonneg (X := G.map .snd) (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))))]) (rk_nonneg _)
  refine DFunLike.ext _ _ fun x => ?_
  simpa using congrFun (mem_bot.1 (z.le (mem_map.2 ⟨Sum.elim (fun _ => x) fun _ => a x, by simp [e _], rfl⟩))) ()

end GaussianFoundations.Cube.InfiniteSiteLimit
end
end

-- Cube/InfinitelyManySites/Main.lean
section
noncomputable section
namespace GaussianFoundations.Cube.InfiniteSiteLimit
open NumberField IsDedekindDomain Filter Topology Lin.Sub Equiv

variable {K : Type} [Field K] [NumberField K] {C D : ℝ} {I : Type} {𝒰 : Ultrafilter I} [Unbounded (𝒰 : Filter I)]
  {T : I → Finset Site} {S : I → Finset (HeightOneSpectrum (𝓞 K))} (W : ∀ i, Stage (T i) (S i) C D) (hD : 0 < D)
  (hT : ∀ J, ∀ᶠ i in 𝒰, J ⊆ T i) (hS : Tendsto S 𝒰 atTop)
include hD hT

theorem light (ξ : Site →₀ ℝ) : ∃ B, ∃ c > (0 : ℝ), ∀ᶠ i in 𝒰, ∀ t ≥ (0 : ℝ),
    rk ((W i).F.q (fun x => ξ x) (c * (t + 1))) ≤ B * Real.exp (-t) := by
  induction ξ using Finsupp.induction with
  | zero => exact ⟨0, 1, one_pos, .of_forall fun i t l => by
      simp [← Pi.zero_def, ((W i).F.q_add hD).zero, Flag.zero_apply, show ¬t + 1 ≤ 0 by linarith]⟩
  | single_add x a ξ _ ha ih =>
    obtain ⟨B, c, pos, h⟩ := ih
    refine ⟨C + B, |a| + c, by positivity, (h.and (hT {x})).mono fun i h t l => ?_⟩
    rw [show (fun y : T i => (Finsupp.single x a + ξ) y) = Pi.single ⟨x, by simpa using h.2⟩ a + fun y : T i => ξ y by
      ext; simp [Pi.single_apply, Finsupp.single_apply, Subtype.ext_iff, eq_comm], (W i).F.q_add hD, add_mul C]
    exact (rk_mono (Flag.add_le_sup _ _ (add_mul ..).ge)).trans <| (rk_sup_le ..).trans <| add_le_add ((W i).F.tail_single hD _ ha l) (h.1 t l)

theorem tails_le (ξ : Site →₀ ℝ) : ∃ B, ∃ c > (0 : ℝ), ∀ᶠ i in 𝒰, ∀ t ≥ (0 : ℝ),
    Flag.tails ((W i).F.q fun x => ξ x) (c * (t + 1)) ≤ B * Real.exp (-t) := by
  obtain ⟨B, c, pos, h⟩ := light W hD hT ξ
  obtain ⟨B', c', pos', h'⟩ := light W hD hT (-ξ)
  refine ⟨B + B', c + c', by positivity, (h.and h').mono fun i h t l => ?_⟩
  have e := (Flag.add_eq_zero_iff_steps.1 (((W i).F.q_add hD).add_neg fun x => ξ x)).2
    (-((c + c') * (t + 1))) (c' * (t + 1)) (by nlinarith)
  rw [add_mul B]
  exact add_le_add ((rk_mono (Flag.step_le _ (by nlinarith))).trans (h.1 t l))
    ((sub_le_iff_le_add'.2 ((rk_mono e.ge).trans (rk_sup_le ..))).trans (h.2 t l))

omit hD hT in
theorem exists_near {L : I → Lin} [∀ i, Ranked (L i)] {X : ∀ i, (L i).Sub Unit} {V : ∀ i, Set ((L i).Sub Unit)}
    (h : ∀ i, X i ∈ closure (V i)) :
    ∃ Z : ∀ i, (L i).Sub Unit, (∀ i, Z i ∈ V i) ∧ Tendsto (fun i => dist (X i) (Z i)) 𝒰 (𝓝 0) := by
  obtain ⟨N, t⟩ := Unbounded.out (l := (𝒰 : Filter I))
  choose Z m d using fun i => Metric.mem_closure_iff.1 (h i) (1 / (N i + 1)) (by positivity)
  exact ⟨Z, m, squeeze_zero (fun _ => dist_nonneg) (fun i => (d i).le) (tendsto_one_div_add_atTop_nhds_zero_nat.comp t)⟩

set_option maxHeartbeats 800000 in
include W hS in
theorem exists_initialGateStructure : ∃ (L : Lin) (_ : Ranked L) (_ : Complete L) (_ : Degrees L), Nonempty (FirstWorld K L) := by
  obtain ⟨L, _, ⟨Λ⟩⟩ := UltraOn.existsModel 𝒰 (tame 𝒰 fun i => (W i).pre)
  have cpl := Λ.complete closed_tame
  have hp E : ∀ᶠ i in 𝒰, (W i).pre.degree E = (finsuppDivisors K).degree E := by
    obtain ⟨E, rfl⟩ := divisor.surjective E; exact (hS.eventually_ge_atTop _).mono fun i => (W i).degree E
  let dg := degrees Λ hp
  obtain ⟨Q, Λ', ext⟩ := exists_extend Λ
  let op i (g : Perm (T i → Bool)) (a : Adm (T i) (S i)) :=
    Module.toAddMonoidEnd (Op (Adm (T i) (S i)) (T i)) (W i).F.L.M (.single g a)
  have op_mul i g h a b : op i g a * op i h b = op i (g * h) (a * b) := by
    simp only [op, ← map_mul, MonoidAlgebra.single_mul_single]
  have op_one i : op i 1 1 = 1 := map_one _
  have op_add i a b : op i 1 a + op i 1 b = op i 1 (a + b) := by simp only [op, map_add, MonoidAlgebra.single_add]
  have (g : ∀ i, Perm (T i → Bool)) (a : ∀ i, Adm (T i) (S i)) (E₀) (h : ∀ᶠ i in 𝒰, SizeLe (a i).1 E₀) :
      ∃ b, HasOperatorLimit Λ' (fun i => op i (g i) (a i)) b ∧ ∀ E, (∀ᶠ i in 𝒰, SizeLe (a i).1 E) → IsMorphism b (divisor E) := by
    choose G gr d le using fun i => (W i).graph (.single (g i) (a i))
    have le E (h : ∀ᶠ i in 𝒰, SizeLe (a i).1 E) := h.mono fun i => le i _ _ E rfl
    obtain ⟨B, hB⟩ := exists_lipschitz hp (Sum.elim (fun _ : Unit => 0) fun _ : Unit => divisor E₀)
    have t : tame 𝒰 (fun i => (W i).pre) G := Tame.of_le (C := |B| * 2) d <| (hB.and (le _ h)).mono fun i h => by
      have := h.1 _ ⊥ (d i) (by simp)
      rw [PreDegrees.vol_bot, dist_zero_right, dist_comm, dist_of_le bot_le, rk_bot, sub_zero] at this
      exact h.2.trans <| (le_abs_self _).trans <| this.trans <|
        mul_le_mul (le_abs_self B) (by simpa using rk_le_card (G i)) (rk_nonneg _) (abs_nonneg _)
    obtain ⟨b, hb⟩ := exists_graph (Λ := Λ) t gr
    obtain ⟨q, e⟩ := ext (X := G) t (by simp)
    refine ⟨b, ⟨G, q, gr, e ▸ hb⟩, fun E h => ?_⟩
    have := HtLe.of_tendsto (Λ := Λ) t (le E h) (tendsto_volume Λ hp _ t)
    exact ⟨_, hb, ⟨_, this⟩, sub_nonneg.2 this.le⟩
  have op_q i g a (y z : Flag ((W i).F.L.Sub Unit))
      (h : ∀ t, ∀ x ∈ y t, (MonoidAlgebra.single g a : Op (Adm (T i) (S i)) (T i)) • x ∈ z t) :
      ∀ t, ∀ x ∈ y t, (fun k => op i g a (x k)) ∈ z t := h
  clear_value op
  have ne i : Nonempty (Adm (T i) (S i)) := ⟨1⟩
  have ne' : Nonempty (∀ i, Adm (T i) (S i)) := ⟨1⟩
  have site (x : Site) (a : Large K) : ∃ c : ∀ i, Adm (T i) (S i),
      ∀ᶠ i in 𝒰, ∃ m : x ∈ T i, (c i).1 = fun n => onSite ⟨x, m⟩ (a.1 n) := by
    refine (skolem (P := fun i (c : Adm (T i) (S i)) => ∃ m : x ∈ T i, c.1 = fun n => onSite (⟨x, m⟩ : T i) (a.1 n))).1 ?_
    filter_upwards [hT {x}, hS.eventually (eventually_onSite a)] with i m h
    exact ⟨⟨_, h (T i) ⟨x, by simpa using m⟩⟩, _, rfl⟩
  choose c hc using site
  have size x (a : Large K) {E} (h : SizeLe a.1 E) : ∀ᶠ i in 𝒰, SizeLe (c x a i).1 E :=
    (hc x a).mono fun i ⟨_, e⟩ => e ▸ sizeLe_onSite h _
  have index_id i : index (S i) (id : T i → T i) = 1 := Subtype.ext (funext fun _ => moveIndex_id)
  choose mat tm mm using fun x (a : Large K) => this (fun _ => 1) (c x a) a.2.choose <| size x a
    fun v c l => .of_forall fun n i j => (a.2.choose_spec v n i j).trans (by gcongr)
  choose idx ti mi using fun σ => this (fun _ => 1) (fun i => index (S i) (resPerm (T i) σ)) 0
    (.of_forall fun _ => sizeLe_moveIndex _)
  have size1 : ∀ᶠ i in 𝒰, SizeLe (1 : Adm (T i) (S i)).1 0 := .of_forall fun i => index_id i ▸ sizeLe_moveIndex _
  choose gate tg mg using fun γ => this (fun i => restrictGate (T i) γ) (fun _ => 1) 0 size1
  have neutral (ξ : Site →₀ ℝ) t : Q (fun i => (W i).F.q (fun x => ξ x) t) ∧
      HtLe Λ (Λ'.lim fun i => (W i).F.q (fun x => ξ x) t) 0 := by
    obtain ⟨Z, m, d⟩ := exists_near (𝒰 := 𝒰) fun i => (W i).neutral (fun x => ξ x) t
    have l : ∀ᶠ i in 𝒰, _ := .of_forall fun i => (m i).2
    have t := Tame.of_le (fun i => (m i).1) l
    exact ⟨(ext t d).1, subset_closure ⟨Z, t, (ext t d).2.symm, l⟩⟩
  obtain ⟨q, lim, pair, four⟩ := exists_flags Λ' (fun (ξ : Site →₀ ℝ) i => (W i).F.q fun x => ξ x)
    (fun ξ t => (neutral ξ t).1) (tails_le W hD hT)
  have maps {a b} (h : HasOperatorLimit Λ' a b) {ξ η : Site →₀ ℝ}
      (m : ∀ᶠ i in 𝒰, ∀ t, ∀ x ∈ (W i).F.q (fun x => ξ x) t, (fun k => a i (x k)) ∈ (W i).F.q (fun x => η x) t) t :=
    h.isClosed.mem_of_tendsto ((lim ξ t).prodMk_nhds (lim η t))
      (.of_forall fun t => h.maps (neutral ξ t).1 (neutral η t).1 (m.mono fun _ m => m t))
  have add x a b : mat x (a + b) = mat x a + mat x b := (tm ..).add (tm ..) (tm ..) <| by
    filter_upwards [hc x a, hc x b, hc x (a + b)] with i ⟨_, e⟩ ⟨_, f⟩ ⟨_, g⟩
    rw [op_add]; congr 1; ext : 2; simp [e, f, g, onSite_add]
  refine ⟨L, _, cpl, dg, ⟨{
    div p := divisor (.single p 1)
    div_nonneg p := (Finsupp.single_nonneg.2 zero_le_one : 0 ≤ Finsupp.single p (1 : ℝ))
    divisorDegree_div p := (degree_divisor _).trans (by simp)
    div_inf {p p'} h := Subtype.ext <| funext fun r : Spot K =>
      show min (Finsupp.single p (1 : ℝ) r) (Finsupp.single p' 1 r) = 0 by classical grind
    mat x := RingHom.mk' ⟨⟨mat x, (tm ..).eq_one ?_⟩, fun a b => (tm ..).mul (tm ..) (tm ..) ?_⟩ (add x)
    mat_congr x a b h := ?_
    mat_morphism x a E h := ?_
    mat_mat {x y} a b h := (tm ..).square (tm ..) (tm ..) (tm ..) ?_
    index := idx
    index_one := (ti _).eq_one (.of_forall fun i => ?_)
    index_mul {J σ τ} h h' := (ti _).mul (ti _) (ti _) ((hT J).mono fun i l => ?_)
    index_morphism _ := map_zero (divisor (K := K)) ▸ mi _ 0 (.of_forall fun _ => sizeLe_moveIndex _)
    index_mat {J σ} x a h := (ti _).square (tm ..) (tm ..) (ti _) ?_
    gate := gate
    gate_one := (tg _).eq_one (.of_forall fun i => ?_)
    gate_mul {J γ δ} h h' := (tg _).mul (tg _) (tg _) ((hT J).mono fun i l => ?_)
    isMorphismGate _ := map_zero (divisor (K := K)) ▸ mg _ 0 size1
    commuteGateMatrix _ _ _ := (tg _).square (tm ..) (tm ..) (tg _) (by simp [op_mul])
    commuteGateIndex _ _ := (tg _).square (ti _) (ti _) (tg _) (by simp [op_mul])
    q := q
    neutral_q ξ t := ?_
    pair_q := ⟨4 * D, by positivity, fun ξ η => tendsto_nhds_unique_of_eventuallyEq (pair ξ η) tendsto_const_nhds
      ((hT ξ.support).mono fun i l => ((W i).F.pair_q hD ..).trans ?_)⟩
    integrable_q _ := four _
    mat_q x a ξ := maps (tm x a) (.of_forall fun i => op_q i _ _ _ _ ((W i).F.gate_smul_mem hD (I := ∅) ⟨by simp, by simp⟩ _ (by simp)))
    index_q ξ t _ := maps (ti _) (.of_forall fun i => op_q i _ _ _ _ ((W i).F.gate_smul_mem hD (I := ∅) ⟨by simp, by simp⟩ _ (by simp))) t
    gate_q {J _ _} t h e := maps (tg _) ((hT J).mono fun i l =>
      op_q i _ _ _ _ ((W i).F.gate_smul_mem hD (isGate_restrictGate h l) _ fun a m b => e a m b)) t
    move_q {J σ γ ξ η} t h e e' := maps (tg _) ((hT J).mono fun i l => op_q i _ _ _ _ ?_) t }⟩⟩
  · filter_upwards [hc x 1] with i ⟨_, e⟩
    rw [← op_one]; congr 1; ext : 2; simp [e, onSite_one]
  · filter_upwards [hc x a, hc x b, hc x (a * b)] with i ⟨_, e⟩ ⟨_, f⟩ ⟨_, g⟩
    rw [op_mul]; congr 1; ext : 2; simp [e, f, g, onSite_mul]
  · have := eq_zero_of_neg (mm x (a - b) (.single none (-1)) (size x _ fun v c _ => h.mono fun n e i j => by
      simp [e, Real.exp_nonneg])) ((degree_divisor _).trans_lt (by simp [-Finsupp.single_neg]))
    change mat x a = mat x b
    simpa [this] using add x (a - b) b
  · have e : Finsupp.linearCombination ℝ (fun p => divisor (.single p 1)) = (divisor (K := K)).toLinearMap :=
      Finsupp.lhom_ext' fun p => LinearMap.ext_ring (by simp)
    exact (congrArg (IsMorphism (mat x a)) (DFunLike.congr_fun e E)).mpr (mm x a E (size x a h))
  · filter_upwards [hc x a, hc y b] with i ⟨m, e⟩ ⟨m', f⟩
    rw [op_mul, op_mul]; congr 1; ext : 2; simpa [e, f] using onSite_comm (by simpa) ..
  · rw [← op_one, ← index_id]; congr 2; ext; simp [resPerm]
  · rw [op_mul, show resPerm (T i) (σ * τ) = resPerm _ σ ∘ resPerm _ τ by
      ext; rw [resPerm_apply (fun x m => by rw [Perm.mul_apply, h' x m, h x m]) l]; simp [resPerm_apply h l, resPerm_apply h' l]]
    exact congrArg _ (Subtype.ext (funext fun _ => moveIndex_comp ..))
  · filter_upwards [hc x a, hc (σ x) a, hT J] with i ⟨m, e⟩ ⟨m', f⟩ l
    let τ : Perm (T i) := .ofBijective (resPerm _ σ) <| Finite.injective_iff_bijective.1 fun a b e =>
      Subtype.ext (σ.injective (by rw [← resPerm_apply h l, e, resPerm_apply h l]))
    rw [show (⟨_, m'⟩ : T i) = τ ⟨x, m⟩ from Subtype.ext (resPerm_apply h l ⟨x, m⟩).symm] at f
    rw [op_mul, op_mul]; congr 1; ext : 2
    simp only [Subring.coe_mul, Pi.mul_apply, e, f]; exact moveIndex_onSite τ ..
  · rw [← op_one]; congr 1
    exact Equiv.ext ((res_surjective _).forall.2 (restrictGate_apply (I := ∅) ⟨by simp, by simp⟩ (by simp)))
  · have g : IsGate ↑J (γ * δ) := ⟨fun x b m => (h.writes _ b m).trans (h'.writes x b m), fun x y e => h.reads _ _ (h'.reads x y e)⟩
    rw [op_mul, mul_one]; congr 1
    exact Equiv.ext ((res_surjective _).forall.2 (by simp [restrictGate_apply g l, restrictGate_apply h l, restrictGate_apply h' l]))
  · have := (Degrees.closed (L := L) 0).mem_of_tendsto (lim ξ t)
      (.of_forall fun t => ⟨⟨_, (neutral ξ t).2⟩, (neutral ξ t).2.le⟩)
    exact ⟨this.1, this.2.antisymm (Degrees.ht_nonneg this.1)⟩
  · rw [ξ.sum_of_support_subset l _ (by simp), ← Finset.sum_coe_sort (T i)]
  · have g : IsGate ↑J γ := ⟨by simp +contextual [e, h], fun x y k b m => by
      simpa [e, resPerm_apply h le_rfl] using k _ (resPerm J σ ⟨b, m⟩).2⟩
    convert (W i).F.move_q hD (g := restrictGate _ γ) (σ := resPerm _ σ) ((res_surjective _).forall.2 fun x => by
      ext; simp [restrictGate_apply g l, e, resPerm_apply h l]) fun x => ξ x
    simp [e', resPerm_apply h l]

omit hD hT in
theorem exists_initialChargedBitModel_of_fibres (hD : 0 < D) (h : ∀ (T : Finset Site) (S : Finset (HeightOneSpectrum (𝓞 K))), (∃ l : ℕ, T.card = 4 ^ l) →
      Nonempty (Fibre T (coeffs T S) (places S) C D)) :
    ∃ (L : Lin) (_ : Ranked L) (_ : Complete L) (_ : Degrees L), Nonempty (FirstWorld K L) := by
  classical
  choose T l e using fun J : Finset Site => Infinite.exists_superset_card_eq J (4 ^ J.card) (Nat.lt_pow_self (by simp)).le
  let I := Finset Site × Finset (HeightOneSpectrum (𝓞 K))
  have : Unbounded (atTop ×ˢ atTop : Filter I) := ⟨_, tendsto_card_atTop_atTop.comp tendsto_fst⟩
  exact exists_initialGateStructure (𝒰 := .of (atTop ×ˢ atTop : Filter I)) (T := fun i => T i.1) (S := Prod.snd)
    (fun i => (nonempty_stage (h _ _ ⟨_, e _⟩).some hD).some) hD
    (fun J => Ultrafilter.of_le _ ((tendsto_fst.eventually_ge_atTop J).mono fun i m => m.trans (l _)))
    (tendsto_snd.mono_left (Ultrafilter.of_le _))

end GaussianFoundations.Cube.InfiniteSiteLimit
end
end

-- Cube/Main.lean
section
namespace GaussianFoundations.Cube

theorem initialChargedBitModelsExist_of_seedClaim (seed : Seed.Claim) : FirstChargedBitModelsExist := ⟨fun K _ _ => by
  obtain ⟨C, D, hD, h⟩ := hasVolumes (Cost.nonempty_complexityMeasureFamily K seed).some (Filter.hyperfilter ℕ) Nat.factorial
  refine InfiniteSiteLimit.exists_initialChargedBitModel_of_fibres (C := C) hD fun T S l => ?_
  obtain ⟨G⟩ := h _ (coeffs T S) T _ (places S) rfl rfl (covers S) (by simpa using l)
  exact G.fibre (covers S) hD⟩

end GaussianFoundations.Cube
end

-- Categories/Frames/Charts.lean
section
noncomputable section
namespace GaussianFoundations.Cat.Frames
open CategoryTheory MonoidalCategory Statement Bridge Lin.Sub
open GaussianFoundations.Sheaf (H0 H1)
open GaussianFoundations.Sheaf.Core (sat sheaf)
variable {D : Type} [SmallCategory D] [Abelian D] [MonoidalCategory D] [SymmetricCategory D] [Numbers D] [Statement.Rules D] {E E' W W' : D}
  {L : Lin} [World L] {κ ν : Type} [Finite κ] [Finite ν] {c : Chart L W} {F F' X Y Y' : SumSubobject W κ}

theorem chart_ext {c c' : Chart L W} (h : ∀ {κ : Type} [Finite κ] (X : SumSubobject W κ), c X = c' X) : c = c' := by
  obtain ⟨⟨⟨⟩⟩⟩ := c; obtain ⟨⟨⟨⟩⟩⟩ := c'; congr; funext _ _ X; exact h X

theorem chart_inf_ker (f : Mat κ ν) : c (X ⊓ ker f) = c X ⊓ ker f := by simp

structure Keeps (c : Chart L W) : Prop where
  bdl {κ : Type} [Finite κ] (X : SumSubobject W κ) : Bdl (c X)
  ht_eq {κ : Type} [Finite κ] {X : SumSubobject W κ} : Sat X ⊤ → ht (c X) = -(Bridge.size Statement.Numbers.degree) X
  h0_eq {κ : Type} [Finite κ] {X' X : SumSubobject W κ} {E : D} : Sat X' ⊤ → Sat X ⊤ → IsQuot X' X E → ∀ w, h0 (c X') (c X) w = h₀ E w

theorem bundle_quot (s : Sat Y' ⊤) (q : IsQuot Y' Y E) : IsBundle E := q.bundle_iff.2 (s.mono q.le le_top)
theorem sat_self (X : SumSubobject W κ) : Sat X X := ⟨le_rfl, fun _ l k _ => l.antisymm k ▸ le_rfl⟩
theorem sat_push (s : Sat X ⊤) (u : W ⟶ W') [IsIso u] : Sat (push u X) ⊤ := by simpa using s.push u

namespace Keeps
variable (h : Keeps c)
include h

theorem isSubbundlePair_of_le (l : Y' ≤ Y) : IsSubbundlePair (c Y') (c Y) := ⟨h.bdl _, h.bdl _, c.mono l⟩

theorem pull (u : W' ⟶ W) [IsIso u] : Keeps (c.pull u) :=
  ⟨fun _ => h.bdl _, fun s => by simpa using h.ht_eq (sat_push s u), fun s t q => h.h0_eq (sat_push s u) (sat_push t u) (q.push u)⟩

theorem neutral (d : (Bridge.size Statement.Numbers.degree) X = 0) : Neutral (c X) := ⟨h.bdl X, by simp [h.ht_eq (sat_top_of_dgr_eq_zero c.spec.const d), d]⟩

theorem slopes_eq (s : Sat Y' ⊤) (t : Sat Y ⊤) (q : IsQuot Y' Y E) : GaussianFoundations.slopes (c Y') (c Y) = Statement.slopes E :=
  have := slopes_finite (bundle_quot s q)
  GaussianFoundations.slopes_eq (h.isSubbundlePair_of_le q.le) (Rules.slopes_moment (bundle_quot s q)).1 (h.h0_eq s t q)

theorem step_eq {a} (s' : Sat Y' ⊤) (t : Sat X ⊤) (s : Sat Y ⊤) (q : IsQuot Y' X E) (q' : IsQuot X Y E') (ge : ∀ᵐ x ∂Statement.slopes E, a ≤ x)
    (lt : ∀ᵐ x ∂Statement.slopes E', x < a) : step (c Y') (c Y) a = c X := by
  have k := h.isSubbundlePair_of_le (q.le.trans q'.le)
  rw [← h.slopes_eq s' t q, ← slopesGe_iff_ae (h.isSubbundlePair_of_le q.le)] at ge
  have e := slopes_Ici (h.isSubbundlePair_of_le q'.le) a
  rw [h.slopes_eq t s q', MeasureTheory.Measure.real, show Statement.slopes E' (.Ici a) = 0 from by simpa [MeasureTheory.ae_iff, Set.Ici] using lt] at e
  exact (eq_of_le_of_rk_le (ge.le_step k (h.isSubbundlePair_of_le q.le) (le_step k a) (c.mono q'.le))
    ((rk_mono (step_mono k (h.isSubbundlePair_of_le q'.le) (c.mono q.le) le_rfl a)).trans (sub_eq_zero.1 e.symm).le)).symm

end Keeps

variable [Sheaves L] {G G' : L.Sheaf κ}

inductive Match (c : Chart L W) : SumSubobject W κ → L.Sheaf κ → Prop
  | mk {ν : Type} [Finite ν] {Y : SumSubobject W ν} (f : Mat ν κ) : Sat Y ⊤ → Match c (Y.map f) ((sheaf (c Y)).map f)

theorem map_fibre {L : Lin} {α β : Type} [Finite α] [Finite β] (X : L.Sub α) (Y : L.Sub β) (f f') (g : Mat κ ν) :
    (X.prod Y ⊓ ker (f'.comp .snd - (g.comp f).comp .fst)).map (f.comp .fst) = X.map f ⊓ (Y.map f').comap g := by
  apply GaussianFoundations.Lin.Sub.ext; intro x; simp only [mem_map, Lin.Sub.mem_inf, mem_prod, mem_comap, Lin.Sub.mem_bot, Mat.sub_app, Mat.comp_app, Mat.pull_app, sub_eq_zero]
  exact ⟨fun ⟨z, h, e⟩ => ⟨⟨_, h.1.1, e⟩, _, h.1.2, e ▸ h.2⟩, fun ⟨⟨y, h, e⟩, z, h', e'⟩ => ⟨Sum.elim y z, by simp [*]⟩⟩

namespace Match

theorem of_sat (s : Sat X ⊤) : Match c X (sheaf (c X)) := by simpa using mk (c := c) (1 : Mat κ κ) s
theorem map (m : Match c F G) (f : Mat κ ν) : Match c (F.map f) (G.map f) := by obtain ⟨g, s⟩ := m; simp only [Lin.Sub.map_map]; exact mk _ s

variable (h : Keeps c) (m : Match c F G)
include h m

theorem fibre {F' G'} (m' : Match c F' G') (g : Mat κ ν) : Match c (F ⊓ F'.comap g) (G ⊓ G'.comap g) := by
  obtain ⟨f, s⟩ := m; obtain ⟨f', s'⟩ := m'
  rw [← map_fibre, ← map_fibre, ← Sheaf.sheaf_prod (h.bdl _) (h.bdl _), ← Sheaf.sheaf_ker, ← c.map_prod, ← Sheaf.sheaf_inf (h.bdl _) (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))),
    ← chart_inf_ker]
  exact mk _ (c.sat_inf_ker ((s.comap_top _).inf_top (s'.comap_top _)) _)

theorem inf (m' : Match c F' G') : Match c (F ⊓ F') (G ⊓ G') := by simpa using m.fibre h m' 1
theorem comap (f : Mat ν κ) : Match c (F.comap f) (G.comap f) := by simpa using (of_sat (sat_self ⊤)).fibre h m f
theorem inf_ker (f : Mat κ ν) : Match c (F ⊓ ker f) (G ⊓ ker f) := by simpa using m.fibre h (of_sat (sat_bot c.spec.bundle ⊤)) f
theorem sat_eq : sat G = c F := by obtain ⟨f, s⟩ := m; simp [h.bdl]

theorem height_eq : Sheaf.Core.height G = -(Bridge.size Statement.Numbers.degree) F := by
  obtain @⟨_, _, Y, f, s⟩ := m
  rw [Sheaf.height_map_sheaf _ (h.bdl _), ← chart_inf_ker, h.ht_eq (c.sat_inf_ker s f), h.ht_eq s, ← size_exact degree f Y]; ring

theorem le (m' : Match c F' G') (l : F ≤ F') : G ≤ G' :=
  have k := inf_eq_left.2 l ▸ m.inf h m'
  inf_eq_left.1 (Sheaf.eq_of_le inf_le_left (by rw [m.sat_eq h, k.sat_eq h]) (by rw [m.height_eq h, k.height_eq h]))

theorem unique (m' : Match c F G') : G = G' := (m.le h m' le_rfl).antisymm (m'.le h m le_rfl)

theorem H0_eq (q : IsQuot ⊥ F E) (w) : H0 ⊥ G w = h₀ E w := by
  obtain @⟨_, _, Y, f, s⟩ := m
  rw [Sheaf.H0_map_sheaf f (h.bdl _), ← chart_inf_ker]
  refine h.h0_eq (c.sat_inf_ker s f) s ⟨inf_le_left, ?_⟩ w
  obtain ⟨A, g, i, rfl⟩ := exists_im Y
  obtain ⟨B, g', p, i', e, _, z⟩ := q.out
  obtain ⟨u, _, e⟩ := exists_epi ⟨i', e.trans (map_im ..)⟩
  exact ⟨A, g, u ≫ p, i, rfl, inferInstance, fun a => by simp [z, ← ev_app, funext e]⟩

theorem H1_eq (q : IsQuot ⊥ F E) (w) : H1 ⊥ G w = h₁ E w := by
  simp [H1, h₁_eq (bundle_quot (sat_bot c.spec.bundle _) q), m.H0_eq h q, m.sat_eq h, m.height_eq h, q.size rank, q.size degree]; ring

end Match

variable {C : Constants L} {I : Type} {A : I → L.Sub Unit} (σ : Sections C A)

def Reads (c : Chart L W) (F : SumSubobject W κ) (Y : ∀ k, SumSubobject W (Fin k × κ)) : Prop := ∃ G, Match c F G ∧ σ.Dom G ∧ ∀ k, c (Y k) = σ.Γ k G

def Holds (X : L.Sub ν) (f : Mat ν κ) (Y : ∀ k, L.Sub (Fin k × κ)) : Prop := σ.Dom ((sheaf X).map f) ∧ ∀ k, Y k = σ.Γ k ((sheaf X).map f)

structure Carries (c c' : Chart L W) : Prop where
  regular {κ : Type} [Finite κ] {X : SumSubobject W κ} : C.regular A (c X) → C.regular A (c' X)
  holds {κ ν : Type} [Finite κ] [Finite ν] {X : SumSubobject W ν} {f : Mat ν κ} {Y : ∀ k, SumSubobject W (Fin k × κ)} : Sat X ⊤ →
    Holds σ (c X) f (fun k => c (Y k)) → Holds σ (c' X) f fun k => c' (Y k)

variable {σ} {Y Y' : ∀ k, SumSubobject W (Fin k × κ)}

theorem Carries.trans {c' c'' : Chart L W} (h : Carries σ c c') (k : Carries σ c' c'') : Carries σ c c'' :=
  ⟨fun r => k.regular (h.regular r), fun s r => k.holds s (h.holds s r)⟩

theorem Carries.reads {c' : Chart L W} (h : Carries σ c c') : Reads σ c F Y → Reads σ c' F Y := by
  rintro ⟨_, ⟨f, s⟩, r⟩; exact ⟨_, .mk f s, h.holds s r⟩

theorem Reads.const (s : Sat X ⊤) (k : C (c X)) (o : On σ.sitesᶜ (c X)) : Reads σ c X fun _ => X.right _ :=
  ⟨_, .of_sat s, σ.dom_const k o, by simp [σ.Γ_const _ k o]⟩

variable (h : Keeps c)
include h

theorem Reads.inf : Reads σ c F Y → Reads σ c F' Y' → Reads σ c (F ⊓ F') fun k => Y k ⊓ Y' k := fun ⟨_, m, d, e⟩ ⟨_, m', d', e'⟩ =>
  ⟨_, m.inf h m', σ.Dom.inf d d', by simp [e, e', σ.Γ_inf _ d d']⟩

theorem Reads.comap (f : Mat ν κ) : Reads σ c F Y → Reads σ c (F.comap f) fun k => (Y k).comap (f.right _) := fun ⟨_, m, d, e⟩ =>
  ⟨_, m.comap h f, σ.Dom.comap d, by simp [e, σ.Γ_comap _ f d]⟩

theorem Reads.map (f : Mat κ ν) (i : F ⊓ ker f = ⊥) : Reads σ c F Y → Reads σ c (F.map f) fun k => (Y k).map (f.right _) := fun ⟨_, m, d, e⟩ =>
  ⟨_, m.map f, σ.Dom.map d, by simp [e, σ.Γ_map_of_injective f d (by rw [← Sheaf.sat_eq_bot, (m.inf_ker h f).sat_eq h, i, c.map_bot])]⟩

theorem Keeps.carries (θ : W ⟶ W) [IsIso θ] {Φ : SumSubobject W Bool} (e : Φ = im fun b => bif b then θ else 𝟙 W) (k : C (c Φ)) (o : On σ.sitesᶜ (c Φ)) :
    Carries σ c (c.pull θ) := by
  let Ψ (κ : Type) [Finite κ] : SumSubobject W (κ ⊕ κ) := inter fun i : κ => Φ.comap (.pull fun b => bif b then .inr i else .inl i)
  have mem {κ : Type} [Finite κ] x : x ∈ Ψ κ ↔ ∀ i, el θ (x (.inl i)) = x (.inr i) := by simp [Ψ, e, mem_im, funext_iff]
  have k (κ : Type) [Finite κ] : C (c (Ψ κ)) ∧ On σ.sitesᶜ (c (Ψ κ)) := by simp only [Ψ, c.map_inter, c.map_comap]; constructor <;> (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))
  have s (κ : Type) [Finite κ] : Sat (Ψ κ) ⊤ := sat_top_of_dgr_eq_zero c.spec.const <|
    (flat c.spec.const).inter fun _ => (flat c.spec.const).comap (e ▸ dgr_im_eq_zero c.spec.const c.spec.const _)
  have eq {κ : Type} [Finite κ] (X : SumSubobject W κ) : (X.comap .fst ⊓ Ψ κ).map .snd = push θ X := by
    apply GaussianFoundations.Lin.Sub.ext; intro y; simp only [mem_map, Lin.Sub.mem_inf, mem_comap, mem, mem_push, Mat.pull_app]
    exact ⟨fun ⟨x, h, e⟩ => ⟨_, h.1, e ▸ funext h.2⟩, fun ⟨x, h, e⟩ => ⟨Sum.elim x y, ⟨h, congrFun e⟩, rfl⟩⟩
  refine ⟨fun r => ?_, fun {κ _ _ _ X f Y} t r => ?_⟩
  · rw [Chart.pull_apply, ← eq, c.map_map, c.map_inf, c.map_comap]; exact Class.map _ (Class.inf _ (Class.comap _ r) (C.regular_const (k _).1))
  obtain ⟨G, m, d, e⟩ := ((Reads.comap h .fst ⟨_, .mk f t, r⟩).inf h (.const (s κ) (k κ).1 (k κ).2)).map h .snd <| le_bot_iff.1 fun x l => by
    have z i : x (.inr i) = 0 := by simpa using congrFun (Lin.Sub.mem_bot.1 l.2) i
    simpa [funext_iff, z] using (mem x).1 l.1.2
  rw [eq, ← pushHom_apply, Hom.map_map] at m
  obtain rfl := m.unique h (.mk f (sat_push t θ))
  refine ⟨d, fun j => .trans (congrArg (c ·) ?_) (e j)⟩
  apply GaussianFoundations.Lin.Sub.ext; intro y; simp only [mem_map, Lin.Sub.mem_inf, mem_comap, mem_right, mem, pushHom_apply, mem_push, Mat.pull_app, Mat.right_app]
  exact ⟨fun ⟨x, h, e⟩ => ⟨fun p => Sum.elim (x ⟨p.1, ·⟩) (y ⟨p.1, ·⟩) p.2, ⟨h, fun _ _ => congrFun e _⟩, rfl⟩,
    fun ⟨x, h, e⟩ => ⟨_, h.1, e ▸ funext fun _ => h.2 ..⟩⟩

end GaussianFoundations.Cat.Frames
end
end

