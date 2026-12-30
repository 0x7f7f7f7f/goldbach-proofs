import Conjectures.Bsd.PortErStripZeroFree.L014
import Conjectures.Bsd.PortErStripZeroFree.L015
import Conjectures.Bsd.PortErStripZeroFree.L016
import Conjectures.Bsd.PortErStripZeroFree.L026
import Conjectures.Bsd.PortErStripZeroFree.L034
import Conjectures.Bsd.PortErStripZeroFree.L038
import Conjectures.Bsd.PortErStripZeroFree.L063

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- CurveSquare/WidthIndependence/Ideal.lean
section
noncomputable section
namespace GaussianFoundations.Rules.Flatness
open Sheaf
variable {L : Lin} [World L] [Sheaves L] {Z : Flow} {C : Square L Z} {S S' : Set Site} {A A' B B' D N N' P U U' X : L.Sub Unit}
  {I I' J : L.Sheaf Unit} {g : Equiv.Perm Site}

def lat (N A : L.Sub Unit) : L.Sheaf Unit := sheaf A ⊔ sheaf N

theorem sat_lat (n : Neutral N) (b : Bdl A) : sat (lat N A) = A ⊔ N := by rw [lat, Hom.map_sup, sat_sheaf b, sat_sheaf n.1]
theorem lies_lat (n : On S N) (a : On S A) : Lies S (lat N A) := Class.sup _ (lies_sheaf a) (lies_sheaf n)
theorem move_lat : move g (lat N A) = lat (perm g N) (perm g A) := by rw [lat, lat, Hom.map_sup, move_sheaf, move_sheaf]
theorem height_lat (n : Neutral N) (b : Bdl A) : height (lat N A) = ht A - ht (A ⊓ N) := by rw [lat, height_sheaf_sup b n.1, n.2, add_zero]

theorem H1_lat (n : Neutral N) (b : Bdl A) (w : ℝ) : H1 (sheaf N) (lat N A) w = h1 (A ⊓ N) A w := by
  rw [lat, H1_sup, ← sheaf_inf b n.1, H1_sheaf ⟨Bdl.inf b n.1, b, inf_le_left⟩]

theorem height_sup_const (n : Neutral N) (h : Sheaf.Apart I (sheaf N)) : height (I ⊔ sheaf N) = (1 - rk N) * height I := by
  have := height_sup_add_inf I (sheaf N)
  rw [← mul_sheaf h, height_mul h, height_neutral n, sat_sheaf n.1] at this
  linarith

theorem len_le_gaps (n : Neutral N) (n' : Neutral N') (l : sheaf N ≤ I) (l' : sheaf N' ≤ I') (k : sheaf N' ≤ J) (s : sat I = ⊤) (s' : sat I' = ⊤)
    (o : On S N) (o' : On Sᶜ N') (i : Lies S I) (i' : Lies Sᶜ I') (j : Lies Sᶜ J) :
    (1 - rk N) * len J I' ≤ ((1 - rk N') * height I - height (I ⊔ J)) + ((1 - rk N) * height I' - height (I ⊔ I')) := by
  have t := len_triangle (F := J ⊔ sheaf N) (G := I ⊔ sheaf N') (H := I' ⊔ sheaf N) (by simp [s]) (by simp [s'])
  have e {J} (k : sheaf N' ≤ J) : I ⊔ sheaf N' ⊔ (J ⊔ sheaf N) = I ⊔ J := by order
  have h {J : L.Sheaf Unit} (j : Lies Sᶜ J) := height_sup_const n (Lies.apart_compl (lies_sheaf o) j).symm
  rw [len, len, len, ← sup_sup_distrib_right, sup_comm (J ⊔ _) (I ⊔ _), e k, e l', h i', h (Class.sup _ j i'),
    height_sup_const n' (Lies.apart_compl i (lies_sheaf o'))] at t
  rw [len]; linarith

theorem sheaf_sup_of_disjoint (b : Bdl B) (b' : Bdl B') (n : Neutral U) (n' : Neutral U') (l : B ≤ U) (l' : B' ≤ U') (d : U ⊓ U' = ⊥) :
    sheaf (B ⊔ B') = sheaf B ⊔ sheaf B' := by
  have h := ht_sup_add_inf (Bdl.sup b b') n.1
  have h' := ht_inf_neutral (Bdl.sup b' n.1) n'
  rw [sup_inf_assoc_of_le _ l, show B' ⊓ U = ⊥ by order, show B ⊔ B' ⊔ U = B' ⊔ U by order, sup_bot_eq, n.2] at h
  rw [sup_inf_assoc_of_le _ l', d, sup_bot_eq] at h'
  have e : sat (sheaf B ⊔ sheaf B') = B ⊔ B' := by rw [Hom.map_sup, sat_sheaf b, sat_sheaf b']
  rw [← e, sheaf_sat_eq_iff, e, height_sheaf_sup b b']
  linarith [ht_nonneg (Bdl.inf b b')]

theorem H0_pairs (h : I ⊓ I' = ⊥) (w : ℝ) : H0 ⊥ ((I ⊔ I') ⊓ J) w ≤ H0 ⊥ (I ⊓ J) w + H0 ⊥ (I' ⊓ J) w + H0 J ((I ⊔ J) ⊓ (I' ⊔ J)) w := by
  have h₁ := H0_subadd bot_le (inf_le_left (a := (I ⊔ I') ⊓ J) (b := I)) w
  have h₂ := H0_subadd bot_le (inf_le_left (a := (I ⊔ J) ⊓ I') (b := J)) w
  have e : (I ⊔ I') ⊓ J ⊔ I = (I ⊔ J) ⊓ I' ⊔ I := by rw [inf_sup_assoc_of_le _ le_sup_left, inf_sup_assoc_of_le _ le_sup_left]; order
  rw [← H0_sup, e, H0_sup, show (I ⊔ J) ⊓ I' ⊓ I = ⊥ by order, show (I ⊔ I') ⊓ J ⊓ I = I ⊓ J by order] at h₁
  rw [← H0_sup, inf_sup_assoc_of_le _ le_sup_right, show (I ⊔ J) ⊓ I' ⊓ J = I' ⊓ J by order] at h₂
  linarith

theorem common_le_H0 (G : Factor C) (b : Bdl B) (b' : Bdl B') (c : C.Const D) (d : B ⊓ B' = ⊥) (s : sheaf (B ⊔ B') = sheaf B ⊔ sheaf B')
    (o : G.Off B) (o' : G.Off B') (k : On G.sitesᶜ D) :
    G.width * (rk ((G.Γ B ⊔ D) ⊓ (G.Γ B' ⊔ D)) - rk D) ≤ H0 (sheaf D) (lat D B ⊓ lat D B') G.width := by
  have e {B : L.Sub Unit} (b : Bdl B) (o : G.Off B) : H0 ⊥ (sheaf B ⊓ sheaf D) G.width = G.width * rk (G.Γ B ⊓ D) := by
    rw [← sheaf_inf b (C.subbundle_of_const c), H0_bot_sheaf (Bdl.inf b (C.subbundle_of_const c)), ← G.rk_Γ (B ⊓ D), G.Γ_inf, G.Γ_eq D]
  have h := H0_pairs (I := sheaf B) (I' := sheaf B') (J := sheaf D) (by rw [← sheaf_inf b b', d, sheaf_bot]) G.width
  rw [← s, e b o, e b' o', e (Bdl.sup b b') (by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_)))] at h
  have m : rk ((G.Γ B ⊔ G.Γ B') ⊓ D) ≤ rk (G.Γ (B ⊔ B') ⊓ D) := by apply rk_mono; gcongr; exact sup_le (G.Γ_mono le_sup_left) (G.Γ_mono le_sup_right)
  have r := rk_sup_add_inf (G.Γ B) (G.Γ B')
  have r' := rk_sup_add_inf (G.Γ B ⊔ D) (G.Γ B' ⊔ D)
  rw [← G.Γ_inf, d, G.Γ_bot, rk_bot] at r
  rw [← sup_sup_distrib_right] at r'
  have := G.width_pos
  unfold lat
  linear_combination h + G.width * (m + r' + rk_sup_add_inf (G.Γ B) D + rk_sup_add_inf (G.Γ B') D - rk_sup_add_inf (G.Γ B ⊔ G.Γ B') D - r)

theorem gap_le (n : Neutral N) (n' : Neutral N') (l : sheaf N ≤ I) (l' : sheaf N' ≤ I') (s : sat I = ⊤) (s' : sat I' = ⊤)
    (o : On S N) (o' : On Sᶜ N') (i : Lies S I) (i' : Lies Sᶜ I') (w : ℝ) :
    (1 - rk N') * (height I - H1 (sheaf N) I (w / 2)) + (1 - rk N) * (height I' - H1 (sheaf N') I' (w / 2)) - height (I ⊔ I') ≤
      w * (1 - rk N) * (1 - rk N') - H0 (sheaf N ⊔ sheaf N') ((I ⊔ sheaf N') ⊓ (I' ⊔ sheaf N)) w := by
  have a := Lies.apart_compl i i'
  have h := H1_quotProduct_le (lies_sheaf o) i (lies_sheaf o') i' l l' (w / 2) (w / 2)
  rw [← H1_quotSmul a l l', add_halves] at h
  have m (I J : L.Sheaf Unit) : I • J ≤ I ⊓ J := mul_le_inf I J
  have k := H1_le_of_map (F' := sheaf N • I' ⊔ I • sheaf N') (F := I • I') (G' := sheaf N ⊔ sheaf N') (G := (I ⊔ sheaf N') ⊓ (I' ⊔ sheaf N)) 1
    (sup_le (Sheaf.smul_le_smul_left a l) (Sheaf.smul_le_smul_right a l')) (by order)
    (by rw [Lin.Sub.map_one]; exact sup_le_sup ((m ..).trans inf_le_left) ((m ..).trans inf_le_right))
    (by rw [Lin.Sub.map_one]; exact (m ..).trans (by order)) (by simp [← mul_def, sat_mul a, s, s']) w
  have e := H0_sub_H1 (sheaf N ⊔ sheaf N') ((I ⊔ sheaf N') ⊓ (I' ⊔ sheaf N)) w
  have t := height_sup_add_inf (I ⊔ sheaf N') (I' ⊔ sheaf N)
  rw [show I ⊔ sheaf N' ⊔ (I' ⊔ sheaf N) = I ⊔ I' by order, height_sup_const n' (Lies.apart_compl i (lies_sheaf o')),
    height_sup_const n (Lies.apart_compl (lies_sheaf o) i').symm] at t
  have z := sheaf_sup n n' ▸ height_neutral (Neutral.sup n n')
  simp only [Hom.map_sup, Hom.map_inf, s, s', z, sat_sheaf n.1, sat_sheaf n'.1, top_sup_eq, inf_idem, rk_top, Nat.card_unique, Nat.cast_one,
    (On.indep_compl o o').rk_sup] at e h
  linarith

omit [Sheaves L] in
theorem exc_sup_sup_of_indep (i : Indep A N) (j : Indep B N) : exc (A ⊔ N) (B ⊔ N) = exc A B * (1 - rk N) := by simpa using excess_sup_pow₂ i j

structure Ample (G : Factor C) (S : Set Site) (P N A : L.Sub Unit) (η : ℝ) : Prop where
  const : C.Const N
  on_const : On S N
  reg : C.Reg A
  bdl : Bdl A
  on_bundle : On S A
  span : A ⊔ N = ⊤
  error : G.width * exc P (G.Γ A ⊔ N) + h1 (A ⊓ N) A (G.width / 2) ≤ η

variable {G : Factor C} {η : ℝ}

theorem Ample.sat (h : Ample G S P N A η) : sat (lat N A) = ⊤ := (sat_lat (C.const_neutral h.const) h.bdl).trans h.span

theorem Ample.copy (h : Ample G S P N A η) (p : On G.sites P) (f : ∀ s ∈ G.sites, g s = s) : Ample G (g '' S) P (perm g N) (perm g A) η where
  const := C.ample.perm g h.const
  on_const := On.image h.on_const g
  reg := C.copious_reg.perm g h.reg
  bdl := (subbundle_perm_iff g).2 h.bdl
  on_bundle := On.image h.on_bundle g
  span := by rw [← Hom.map_sup, h.span]; simp
  error := by
    rw [← G.perm_Γ f, ← Hom.map_sup, ← Hom.map_inf, ← On.fixed p f, Emb.excess_hom_eq, h1_perm g ⟨Bdl.inf h.bdl (C.subbundle_of_const h.const), h.bdl, inf_le_left⟩]
    exact h.error

theorem Ample.colength (h : Ample G S P N A η) (h' : Ample G S' P N' A' η) (p : On G.sites P) (d : Disjoint S S') (d₁ : Disjoint G.sites S)
    (d₂ : Disjoint G.sites S') (x : Neutral X) (l : A ≤ X) (u : C.Const U) (ou : On S U) (z : X ⊓ U = ⊥) (t : U ⊔ N = ⊤) :
    (1 - rk N') * (height (lat N A) - η) + (1 - rk N) * (height (lat N' A') - η) - height (lat N A ⊔ lat N' A') ≤
      G.width * (1 - rk P) * (1 - rk N) * (1 - rk N') := by
  have ⟨c, o, r, b, a, _, e⟩ := h
  have ⟨c', o', r', b', a', _, e'⟩ := h'
  have n := C.const_neutral c
  have n' := C.const_neutral c'
  have nu := C.const_neutral u
  have k := gap_le (I := lat N A) (I' := lat N' A') n n' le_sup_right le_sup_right h.sat h'.sat o (On.compl o' d) (lies_lat o a)
    (Lies.compl (lies_lat o' a') d) G.width
  have s := common_le_H0 G b (Bdl.inf nu.1 b') (Class.sup _ c c') (by order) (sheaf_sup_of_disjoint b (Bdl.inf nu.1 b') x nu l inf_le_left z)
    ⟨r, On.compl a d₁⟩ ⟨by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_)), Class.inf _ (On.compl ou d₁) (On.compl a' d₂)⟩ (Class.sup _ (On.compl o d₁) (On.compl o' d₂))
  have γ {S S' A N} (a : On S A) (o : On S' (N : L.Sub Unit)) (d : Disjoint S S') (d' : Disjoint G.sites S') : Indep (G.Γ A) N :=
    On.indep (G.on_Γ Set.subset_union_left (On.inr a)) o (d'.union_left d)
  have i₁ {U : L.Sub Unit} (o : On S U) := apart_sheaf (On.indep o a' d)
  have e₁ := (i₁ ou).sup_mul (i₁ o)
  have e₂ := (γ a' ou d.symm d₁).symm.sup_inf (γ a' o d.symm d₁).symm
  rw [← sheaf_sup nu n, t, sheaf_top, Sheaf.top_mul, sheaf_mul (i₁ ou), sheaf_mul (i₁ o), ← sheaf_inf nu.1 b'] at e₁
  rw [t, top_inf_eq, ← G.Γ_eq U u (On.compl ou d₁), ← G.Γ_inf] at e₂
  rw [show lat (N ⊔ N') A = lat N A ⊔ sheaf N' by rw [lat, lat, sheaf_sup n n', sup_assoc],
    show lat (N ⊔ N') (U ⊓ A') = lat N' A' ⊔ sheaf N by rw [lat, lat, sheaf_sup n n']; order,
    show G.Γ (U ⊓ A') ⊔ (N ⊔ N') = G.Γ A' ⊔ (N ⊔ N') by order, sheaf_sup n n'] at s
  have q {S S' A N N'} (a : On S A) (o : On S N) (o' : On S' N') (d : Disjoint S S') (d' : Disjoint G.sites S') :
      exc (P ⊔ (N ⊔ N')) (G.Γ A ⊔ (N ⊔ N')) = exc P (G.Γ A ⊔ N) * (1 - rk N') := by
    rw [← sup_assoc, ← sup_assoc, exc_sup_sup_of_indep ((On.indep p o' d').sup_left (On.indep o o' d)) ((γ a o' d d').sup_left (On.indep o o' d)), exc, exc,
      sup_assoc, sup_of_le_right (le_sup_right (b := N))]
  have m := (rk_le_rk_add_excess (P ⊔ (N ⊔ N')) _).trans (add_le_add le_rfl (excess_inf_le₂ _ (G.Γ A ⊔ (N ⊔ N')) (G.Γ A' ⊔ (N ⊔ N'))))
  have q' := q a' o' o d.symm d₁
  rw [sup_comm N'] at q'
  rw [q a o o' d d₂, q', ((On.indep p o d₁).sup_right (On.indep p o' d₂)).rk_sup] at m
  rw [(On.indep o o' d).rk_sup] at m s
  rw [H1_lat n b, H1_lat n' b'] at k
  have := G.width_pos
  linear_combination k + s + G.width * m + mul_le_mul_of_nonneg_left e (sub_nonneg.2 (rk_le_one N')) +
    mul_le_mul_of_nonneg_left e' (sub_nonneg.2 (rk_le_one N))

end GaussianFoundations.Rules.Flatness
end
end

-- CurveSquare/WidthIndependence/Places.lean
section
noncomputable section
namespace GaussianFoundations.Rules.Flatness
open Sheaf Places Filter Topology MeasureTheory
variable {L : Lin} [World L] [Sheaves L] [Places L] {A N : L.Sub Unit} {I R : L.Sheaf Unit} {g : Equiv.Perm Site} {t : ℝ}

theorem locLen_anti {ι : Type} [Finite ι] {F G : L.Sheaf ι} (l : F ≤ G) (s : sat F = sat G) : ∀ᵐ v : L.Place, locLen G v ≤ locLen F v := by
  filter_upwards [ae_integrableOn_tail F, ae_integrableOn_tail G] with v f g
  exact integral_mono g f fun a => by simpa [sheafCorank, s] using tail_anti l v a

theorem locLen_quot (R : L.Sheaf Unit) (N : L.Sub Unit) : ∀ᵐ v : L.Place, locLen (R ⊔ sheaf N) v - locLen (lat N (sat R)) v ≤ locLen R v := by
  have l : R.prod (sheaf N) ≤ (sheaf (sat R)).prod (sheaf N) := inf_le_inf_right _ (Lin.Sub.comap_mono _ (le_sheaf_sat R))
  have s : sat (R.prod (sheaf N)) = sat ((sheaf (sat R)).prod (sheaf N)) := by simp [sat_sheaf (isBundle_sat R)]
  filter_upwards [locLen_exact (.fst + .snd) l s.ge, locLen_anti (inf_le_inf_right (.ker (.fst + .snd)) l) (by simp only [Hom.map_inf, s])] with v e h
  have p : locLen (R.prod (sheaf N)) v = locLen R v := by simp [locLen, tail_prod, tail_sheaf]
  rw [← Lin.Sub.sup_eq_map, ← Lin.Sub.sup_eq_map] at e
  unfold lat; linarith [locLen_nonneg ((sheaf (sat R)).prod (sheaf N)) v]

theorem locLen_square (s : sat I = ⊤) (a : Sheaf.Apart I (move g I)) : ∀ᵐ v : L.Place, locLen (I ⊔ move g I) v ≤ share I v * locLen I v := by
  filter_upwards [ae_integrableOn_tail I, ae_integrableOn_tail (I ⊔ move g I)] with v i j
  rw [locLen, locLen, ← integral_const_mul]
  exact integral_mono j (i.const_mul _) fun x => by
    simpa [sheafCorank, s, tail_sup a] using mul_le_mul_of_nonneg_right (tail_le_share I v x) (tail_nonneg I v x)

def zeros (A N : L.Sub Unit) (t : ℝ) : Set L.Place := {v | exc (val v A) (val v N) < t}

theorem integrable_zeros (A N : L.Sub Unit) (t : ℝ) (R : L.Sheaf Unit) : Integrable ((zeros A N t).indicator (locLen R)) :=
  (integrable_locLen R).indicator (isOpen_lt (continuous_exc_val_val A N) continuous_const).measurableSet

theorem len_le_zeros (n : Neutral N) (b : Bdl A) (s : A ⊔ N = ⊤) (l : sheaf A ≤ R) (a : Sheaf.Apart (lat N A) (move g (lat N A))) (p : 0 ≤ t)
    (q : t ≤ 1 - rk N) : t * (height (R ⊔ sheaf N) - height (lat N (sat R)) - ∫ v, (zeros A N t).indicator (locLen R) v) ≤
      (1 - rk N) * height (lat N A) - height (lat N A ⊔ move g (lat N A)) := by
  replace s := (sat_lat n b).trans s
  have m : lat N A ≤ R ⊔ sheaf N := sup_le_sup_right l _
  have s' : sat (lat N A) = sat (R ⊔ sheaf N) := (sat.mono m).antisymm (s ▸ le_top)
  have i (c : ℝ) (I : L.Sheaf Unit) := (integrable_locLen I).const_mul c
  have j := (integrable_zeros A N t R).const_mul t
  have h := integral_mono_ae ((i t (R ⊔ sheaf N)).add (i 1 (lat N A ⊔ move g (lat N A)))) (((i t (lat N (sat R))).add j).add (i (1 - rk N) (lat N A))) <| by
    filter_upwards [locLen_quot R N, locLen_square s a, locLen_anti m s'] with v h₁ h₂ h₃
    have e : share (lat N A) v = 1 - rk N - exc (val v A) (val v N) := by simp [share, lat, image_sheaf v b, image_sheaf v n.1, exc, Spec.rk_eq]
    rw [e] at h₂
    simp only [Pi.add_apply]
    by_cases z : v ∈ zeros A N t
    · rw [Set.indicator_of_mem z]
      linear_combination t * h₁ + h₂ + mul_nonneg (exc_nonneg (val v A) (val v N)) (locLen_nonneg (lat N A) v)
    · rw [Set.indicator_of_notMem z]
      have zz : t ≤ exc (val v A) (val v N) := le_of_not_gt z
      linear_combination t * (h₃ + locLen_nonneg (lat N (sat R)) v) + h₂ + mul_le_mul_of_nonneg_right zz (locLen_nonneg (lat N A) v)
  rw [integral_add' (i ..) (i ..), integral_add' ((i ..).add j) (i ..), integral_add' (i ..) j] at h
  simp only [integral_const_mul, integral_locLen, hiddenPart_sup a, sheafCorank_move, show sheafCorank (lat N A) = 0 by simp [sheafCorank, s]] at h
  linear_combination h + t * (hiddenLength_anti m s'.ge + hiddenDegree_nonneg (lat N (sat R))) + mul_le_mul_of_nonneg_right q (hiddenDegree_nonneg (lat N A))

theorem tendsto_zeros {N : ℕ → L.Sub Unit} {n : ℕ} (c : ∀ k, Neutral (N k)) (z : ∀ s : Finset ℕ, s.card = n → s.inf N = ⊥) (l : n * t < rk A)
    (R : L.Sheaf Unit) : Tendsto (fun k => ∫ v, (zeros A (N k) t).indicator (locLen R) v) atTop (𝓝 0) := by
  classical
  refine (summable_of_sum_le (c := ∫ v, n * locLen R v) (fun k => integral_nonneg (Set.indicator_nonneg (by simp))) fun s => ?_).tendsto_atTop_zero
  rw [← integral_finsetSum _ fun k _ => integrable_zeros ..]
  refine integral_mono (integrable_finsetSum _ fun k _ => integrable_zeros ..) ((integrable_locLen R).const_mul _) fun v => ?_
  simp only [Set.indicator_apply, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 (le_of_not_ge fun h => ?_)) (locLen_nonneg ..)
  obtain ⟨u, m, e⟩ := Finset.exists_subset_card_eq h
  have h (u : Finset ℕ) : exc (val v A) (val v (u.inf N)) ≤ ∑ k ∈ u, exc (val v A) (val v (N k)) := by
    induction u using Finset.cons_induction with
    | empty => simp [exc]
    | cons k u _ ih =>
      rw [Finset.inf_cons, Finset.sum_cons, val_inf v (c k) (Class.finsetInf _ fun k _ => c k)]
      exact (excess_inf_le₂ ..).trans (by linarith)
  have := (h u).trans (Finset.sum_le_card_nsmul _ _ t fun k hk => le_of_lt (Finset.mem_filter.1 (m hk)).2)
  exact l.not_ge (by simpa [z u e, e, Spec.rk_eq] using this)

end GaussianFoundations.Rules.Flatness
end
end

-- Motives/GaloisMarks/GridRounding.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Marks
open MeasureTheory Set GaussianFoundations.Flag
variable {α I : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] {y z : Flag α} {a b : ℕ → α} {δ c c' e e' x : ℝ} {n : ℕ}

def below (δ c : ℝ) (n : ℕ) (x : ℝ) : ℝ := ∑ k ∈ .range n, (Ici (c + k * δ)).indicator (fun _ => δ) x

theorem below_mem (hδ : 0 ≤ δ) (n : ℕ) (h : c ≤ x) : min (x - c) (n * δ) ≤ below δ c n x ∧ below δ c n x ≤ min (x - c + δ) (n * δ) := by
  induction n with
  | zero => simp [below]; linarith
  | succ n ih => rw [below, Finset.sum_range_succ, ← below, indicator_apply]; push_cast; simp only [mem_Ici]; grind

theorem sum_rk (y : Flag α) (δ c : ℝ) (n : ℕ) :
    Integrable (below δ c n) y.law ∧ δ * ∑ k ∈ .range n, rk (y (c + k * δ)) = ∫ x, below δ c n x ∂y.law := by
  have i (k : ℕ) (_ : k ∈ Finset.range n) := (integrable_const (μ := y.law) δ).indicator (measurableSet_Ici (a := c + k * δ))
  refine ⟨integrable_finsetSum _ i, ?_⟩
  simp only [below, integral_finsetSum _ i]; simp [Finset.mul_sum, mul_comm]

theorem sum_rk_inf (y z : Flag α) (δ c c' : ℝ) (n : ℕ) : Integrable (fun p => below δ c n p.1 * below δ c' n p.2) (joint y z) ∧
    δ ^ 2 * ∑ k ∈ .range n ×ˢ .range n, rk (y (c + k.1 * δ) ⊓ z (c' + k.2 * δ)) = ∫ p, below δ c n p.1 * below δ c' n p.2 ∂joint y z := by
  have m (k : ℕ × ℕ) := (measurableSet_Ici (a := c + k.1 * δ)).prod (measurableSet_Ici (a := c' + k.2 * δ))
  have i (k) (_ : k ∈ Finset.range n ×ˢ Finset.range n) := (integrable_const (μ := joint y z) (δ ^ 2)).indicator (m k)
  have e (p : ℝ × ℝ) : below δ c n p.1 * below δ c' n p.2 =
      ∑ k ∈ .range n ×ˢ .range n, (Ici (c + k.1 * δ) ×ˢ Ici (c' + k.2 * δ)).indicator (fun _ => δ ^ 2) p := by
    simp only [below, Finset.sum_mul_sum, Finset.sum_product, indicator_apply, mem_prod, ite_zero_mul_ite_zero, sq]
  simp only [e]
  refine ⟨integrable_finsetSum _ i, ?_⟩
  rw [integral_finsetSum _ i, Finset.mul_sum]; congr! 1 with k
  rw [integral_indicator_const _ (m k), (isJoint y z).quadrant, smul_eq_mul, mul_comm]

def Rounds (δ c e : ℝ) (y : Flag α) (a : ℕ → α) : Prop := ∀ k : ℕ, y (c + k * δ) ≤ a k ∧ a k ≤ y (c - e + k * δ)

theorem rounds_of_mem {τ : ℕ → ℝ} (h : ∀ k : ℕ, τ k ∈ Icc (c - e + k * δ) (c + k * δ)) (y : Flag α) : Rounds δ c e y fun k => y (τ k) :=
  fun k => ⟨y.step_le (h k).2, y.step_le (h k).1⟩

namespace Rounds

theorem mean (h1 : rk (⊤ : α) = 1) (h : Rounds δ c e y a) (hδ : 0 ≤ δ) (he : 0 ≤ e) (s : y.LawSupportedIn (Icc c (c + n * δ))) :
    δ * ∑ k ∈ .range n, rk (a k) ∈ Icc (y.mean - c) (y.mean - c + e + δ) := by
  have i (d : ℝ) : ∫ x, x + d ∂y.law = y.mean + d := by rw [integral_add y.integrable (by fun_prop)]; simp [h1, Flag.mean]
  constructor
  · calc _ = _ := (i (-c)).symm
      _ ≤ _ := integral_mono_ae (y.integrable.add (integrable_const _)) (sum_rk y δ c n).1 <| Filter.Eventually.mono s fun x hx =>
        le_trans (le_min le_rfl (by linarith [hx.2])) (below_mem hδ n hx.1).1
      _ ≤ _ := by rw [← (sum_rk ..).2]; gcongr with k; exact rk_mono (h k).1
  · calc _ ≤ δ * ∑ k ∈ .range n, rk (y (c - e + k * δ)) := by gcongr with k; exact rk_mono (h k).2
      _ = _ := (sum_rk ..).2
      _ ≤ ∫ x, x + (e + δ - c) ∂y.law := integral_mono_ae (sum_rk ..).1 (y.integrable.add (integrable_const _)) <| Filter.Eventually.mono s fun x hx =>
        (below_mem hδ n (by linarith [hx.1])).2.trans (min_le_of_left_le (by linarith))
      _ = _ := by rw [i]; ring

theorem dist (h1 : rk (⊤ : α) = 1) (h : Rounds δ c δ y a) (h' : Rounds δ c δ z b) (hδ : 0 ≤ δ) (s : y.LawSupportedIn (Icc c (c + n * δ)))
    (s' : z.LawSupportedIn (Icc c (c + n * δ))) (m : y.mean = z.mean) : |dist y z - 2 * (δ * ∑ k ∈ .range n, exc (a k) (b k))| ≤ 4 * δ := by
  have r : Rounds δ c δ (y ⊓ z) fun k => a k ⊓ b k := fun k => ⟨inf_le_inf (h k).1 (h' k).1, inf_le_inf (h k).2 (h' k).2⟩
  obtain ⟨u, v⟩ := h.mean h1 hδ hδ s
  obtain ⟨u', v'⟩ := r.mean (n := n) h1 hδ hδ (by rw [lawSupportedIn_Icc_iff] at *; simp +contextual [s.1, s'.1, s.2])
  simp only [excess_eq_rank_sub_rank_inf₂, Finset.sum_sub_distrib, dist_eq_inf, abs_le]; constructor <;> linarith

theorem pair (h1 : rk (⊤ : α) = 1) (h : Rounds δ c e y a) (h' : Rounds δ c' e' z b) (hδ : 0 ≤ δ) (he : 0 ≤ e) (he' : 0 ≤ e')
    (s : y.LawSupportedIn (Icc c (c + n * δ))) (s' : z.LawSupportedIn (Icc c' (c' + n * δ))) (m : y.mean = 0) (m' : z.mean = 0) :
    δ ^ 2 * ∑ k ∈ .range n ×ˢ .range n, rk (a k.1 ⊓ b k.2) ∈ Icc (pair y z + c * c') (pair y z + (e + δ - c) * (e' + δ - c')) := by
  have i (d d' : ℝ) : ∫ p, (p.1 + d) * (p.2 + d') ∂joint y z = y.pair z + d * d' := by
    rw [← integral_joint_comp y z (.add d) (.add d') fun p => p.1 * p.2]
    change (y.shift d).pair (z.shift d') = _
    simp [pair_shift_left, pair_shift_right, m, m', h1, mul_comm]
  have j (d d' : ℝ) : Integrable (fun p => (p.1 + d) * (p.2 + d')) (joint y z) :=
    ((memLp_fst y z).add (memLp_const d)).integrable_mul ((memLp_snd y z).add (memLp_const d'))
  have k : ∀ᵐ p ∂joint y z, p.1 ∈ Icc c (c + n * δ) ∧ p.2 ∈ Icc c' (c' + n * δ) :=
    (ae_of_ae_map measurable_fst.aemeasurable (joint_fst y z ▸ s)).and (ae_of_ae_map measurable_snd.aemeasurable (joint_snd y z ▸ s'))
  have lo {c x} (hx : x ∈ Icc c (c + n * δ)) : x + -c ≤ below δ c n x := le_trans (le_min le_rfl (by linarith [hx.2])) (below_mem hδ n hx.1).1
  have hi {c e x} (hx : c ≤ x) (he : 0 ≤ e) : below δ (c - e) n x ≤ x + (e + δ - c) :=
    (below_mem hδ n (by linarith)).2.trans (min_le_of_left_le (by linarith))
  have pos {c x} : 0 ≤ below δ c n x := Finset.sum_nonneg fun _ _ => indicator_nonneg (fun _ _ => hδ) _
  constructor
  · calc _ = ∫ p, (p.1 + -c) * (p.2 + -c') ∂joint y z := by rw [i]; ring
      _ ≤ _ := integral_mono_ae (j ..) (sum_rk_inf y z δ c c' n).1 <| k.mono fun p hp =>
        mul_le_mul (lo hp.1) (lo hp.2) (by linarith [hp.2.1]) pos
      _ ≤ _ := by rw [← (sum_rk_inf ..).2]; gcongr with k; exact rk_mono (inf_le_inf (h _).1 (h' _).1)
  · calc _ ≤ δ ^ 2 * ∑ k ∈ .range n ×ˢ .range n, rk (y (c - e + k.1 * δ) ⊓ z (c' - e' + k.2 * δ)) := by gcongr with k; exact rk_mono (inf_le_inf (h _).2 (h' _).2)
      _ = _ := (sum_rk_inf ..).2
      _ ≤ _ := integral_mono_ae (sum_rk_inf ..).1 (j ..) <| k.mono fun p hp =>
        mul_le_mul (hi hp.1.1 he) (hi hp.2.1 he') pos (by linarith [hp.1.1])
      _ = _ := i ..

theorem plus [CompleteSpace α] {x : I → α} {a b : ℕ → Term I} (h : Rounds δ c e y fun k => (a k).eval x)
    (h' : Rounds δ c' e' z fun k => (b k).eval x) (hδ : 0 ≤ δ) (s : y c = ⊤) (s' : z c' = ⊤) :
    Rounds δ (c + c' + δ) (e + e' + δ) (y + z) fun k => (Term.plus a b k).eval x := fun k => by
  simp only [Term.plus, Term.eval_sups, Term.eval]
  refine ⟨?_, Finset.sup_le fun i hi => (inf_le_inf (h i).2 (h' _).2).trans (inf_le_add _ _ ?_)⟩
  · have := RankLattice.isModular (α := α)
    set f := fun i : ℕ => y (c + i * δ) ⊓ z (c' + (k - i : ℕ) * δ)
    have key (m) (hm : m ≤ k) : (y + z) (c + c' + δ + k * δ) ≤ (Finset.range m).sup f ⊔ y (c + m * δ) := by
      induction m with
      | zero => simp [s]
      | succ m ih =>
        have l := add_le_sup y z (a := c + (m + 1 : ℕ) * δ) (b := c' + (k - m : ℕ) * δ) (c := c + c' + δ + k * δ)
          (by rw [Nat.cast_sub (by omega)]; push_cast; linarith)
        refine (le_inf (ih (by omega)) l).trans_eq ?_
        rw [sup_inf_assoc_of_le, inf_comm, sup_inf_assoc_of_le _ (y.antitone (by gcongr <;> omega)), Finset.range_add_one, Finset.sup_insert]
        · simp only [f]; ac_rfl
        · exact le_sup_of_le_right (Finset.sup_le fun i hi => inf_le_of_right_le (z.antitone (by have := Finset.mem_range.1 hi; gcongr <;> omega)))
    refine (key k le_rfl).trans (le_trans ?_ (Finset.sup_mono_fun (f := f) fun i _ => inf_le_inf (h i).1 (h' _).1))
    simp [Finset.range_add_one, f, s']
  · rw [Nat.cast_sub (Finset.mem_range_succ_iff.1 hi)]; linarith

end Rounds

theorem lawSupportedIn_add₂ [CompleteSpace α] {b b' : ℝ} (h : y.LawSupportedIn (Icc (-b) b)) (h' : z.LawSupportedIn (Icc (-b') b')) :
    (y + z).LawSupportedIn (Icc (-(b + b')) (b + b')) := by
  rw [lawSupportedIn_Icc_iff] at *
  refine ⟨top_unique (by simpa [h.1, h'.1] using inf_le_add y z (a := -b) (b := -b') (c := -(b + b')) (by linarith)), fun t ht => bot_unique ?_⟩
  refine (add_le_sup y z (a := b + (t - b - b') / 2) (b := b' + (t - b - b') / 2) (by linarith)).trans ?_
  rw [h.2, h'.2] <;> first | linarith | simp

inductive Kind | lower | upper | test | twist

def midTerm (k : ℕ × ℕ) : Term (Kind × ℕ) :=
  let l (i : Kind) (k : ℕ) := Term.leaf (i, k)
  .inf (.plus (.plus (l .lower) (l .twist)) (.plus (l .upper) (l .twist)) k.1) (l .test k.2)

theorem size_midTerm {k : ℕ × ℕ} (h : k.1 < n) : (midTerm k).size ≤ 5 * n ^ 2 := by
  have l (i j : Kind) := Term.size_plus (n := n) (a := fun k => .leaf (i, k)) (b := fun k => .leaf (j, k)) (c := 1) (by simp) (by simp)
  have := Term.size_plus (l .lower .twist) (l .upper .twist) _ h
  have h : (1 : ℝ) ≤ n := by norm_cast; omega
  simp only [midTerm, Term.size]; nlinarith

theorem pair_mid_le [CompleteSpace α] (h1 : rk (⊤ : α) = 1) {N : ℝ} {f : Kind → Flag α} {x : Kind × ℕ → α} (hδ : 0 ≤ δ) (hN : δ ≤ N)
    (hn : 12 * N ≤ n * δ) (s : ∀ i, (f i).LawSupportedIn (Icc (-N) N)) (m : ∀ i, (f i).mean = 0) (r : ∀ i, Rounds δ (-2 * N) δ (f i) fun k => x (i, k)) :
    |pair ((f .lower + f .twist) + (f .upper + f .twist)) (f .test) -
      (δ ^ 2 * ∑ k ∈ .range n ×ˢ .range n, rk ((midTerm k).eval x) - 2 * N * (8 * N - 3 * δ))| ≤ 42 * N * δ := by
  have top {y : Flag α} {b c} (h : y.LawSupportedIn (Icc (-b) b)) (l : c ≤ -b) : y c = ⊤ := top_unique ((lawSupportedIn_Icc_iff.1 h).1 ▸ y.step_le l)
  have s₂ i := lawSupportedIn_add₂ (s i) (s .twist)
  have r₂ i := Rounds.plus (x := x) (a := fun k => .leaf (i, k)) (b := fun k => .leaf (.twist, k)) (r i) (r .twist) hδ
    (top (s _) (by linarith)) (top (s _) (by linarith))
  have r₄ := (r₂ .lower).plus (r₂ .upper) hδ (top (s₂ _) (by linarith)) (top (s₂ _) (by linarith))
  obtain ⟨u, v⟩ := r₄.pair (n := n) h1 (r .test) hδ (by linarith) hδ ((lawSupportedIn_add₂ (s₂ _) (s₂ _)).mono (Icc_subset_Icc (by linarith) (by linarith)))
    ((s _).mono (Icc_subset_Icc (by linarith) (by linarith))) (by simp [m]) (m _)
  simp only [midTerm, Term.eval, abs_le]; constructor <;> nlinarith

theorem exists_flat (h1 : rk (⊤ : α) = 1) (y : Flag α) (c : ℝ) {θ : ℝ} (hθ : 0 ≤ θ) (hn : 0 < n) :
    ∃ τ ∈ Icc c (c + 2 * n * θ), rk (y (τ - θ)) - rk (y (τ + θ)) ≤ (n : ℝ)⁻¹ := by
  obtain ⟨k, hk, h⟩ := Finset.exists_le_of_sum_le (Finset.nonempty_range_iff.2 hn.ne') (g := fun _ => (n : ℝ)⁻¹)
    (f := fun k : ℕ => rk (y (c + 2 * k * θ)) - rk (y (c + 2 * (k + 1 : ℕ) * θ))) <| by
      rw [Finset.sum_range_sub' fun k : ℕ => rk (y (c + 2 * k * θ))]
      simpa [hn.ne'] using le_add_of_le_of_nonneg (h1 ▸ rk_le_top (y c)) (rk_nonneg _)
  have : (k : ℝ) + 1 ≤ n := by exact_mod_cast Finset.mem_range.1 hk
  refine ⟨c + (2 * k + 1) * θ, ⟨le_add_of_nonneg_right (by positivity), by nlinarith⟩, ?_⟩
  convert h using 4 <;> push_cast <;> ring

theorem exists_truncation (h1 : rk (⊤ : α) = 1) {M : ℝ} (hM : 4 ≤ M) (m : y.mean = 0) (h : ∫⁻ x, .ofReal (x ^ 4) ∂y.law ≤ .ofReal M) :
    ∃ φ hφ, (range φ).Finite ∧ (∀ x, φ x ∈ Icc (-M ^ 3) (M ^ 3)) ∧ (y.comp φ hφ).mean = 0 ∧ d2 (y.comp φ hφ) y ≤ M⁻¹ := by
  have h0 : 0 < M := by linarith
  have hδ : 0 < M⁻¹ / 2 := by positivity
  have hs := score_round_of_nonneg hδ.le (M ^ 2)
  set y' := y.comp _ hs
  have i : Integrable (fun x => x ^ 4) y.law :=
    (lintegral_ofReal_ne_top_iff_integrable (by fun_prop) (.of_forall fun x => by dsimp; positivity)).1 (ne_top_of_le_ne_top (by simp) h)
  rw [← ofReal_integral_eq_lintegral_ofReal i (.of_forall fun x => by dsimp; positivity), ENNReal.ofReal_le_ofReal_iff h0.le] at h
  have d : d2 y' y ^ 2 ≤ M⁻¹ ^ 2 := by
    rw [d2_comp_sq]
    refine (integral_mono_of_nonneg (g := fun x => 2 * (x ^ 4 / M ^ 4) + M⁻¹ ^ 2 / 2) (.of_forall fun _ => sq_nonneg _) (by fun_prop)
      (.of_forall fun x => ?_)).trans ?_
    · obtain ⟨u, v⟩ := round_mem hδ (M ^ 2) x
      have : (max (min x (M ^ 2)) (-M ^ 2) - x) ^ 2 ≤ x ^ 4 / M ^ 4 := by
        rw [show x ^ 4 / M ^ 4 = (x ^ 2 / M ^ 2) ^ 2 by ring, sq_le_sq, abs_of_nonneg (a := _ / _) (by positivity), le_div_iff₀ (by positivity)]
        have := sq_pos_of_pos h0
        obtain e | e := le_total |x| (M ^ 2)
        · simp [(abs_le.1 e).1, (abs_le.1 e).2, sq_nonneg]
        · rw [← sq_abs x, sq |x|]; exact mul_le_mul (by grind) e this.le (abs_nonneg _)
      dsimp only
      generalize max (min x (M ^ 2)) (-M ^ 2) = c at *
      generalize round (M⁻¹ / 2) (M ^ 2) x = r at *
      nlinarith [sq_nonneg (r - c - (c - x))]
    · rw [integral_add (by fun_prop) (by fun_prop), integral_const_mul, integral_div]
      simp only [integral_const, law_univ, h1, one_smul]; field_simp; nlinarith
  have m' : |y'.mean| ≤ M⁻¹ := by
    simpa [m] using (abs_mean_sub_le y' y).trans (abs_le_of_sq_le_sq' ((dist_sq_le y' y).trans (by rwa [h1, one_mul])) (by positivity)).2
  have l : M⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  refine ⟨_, (Score.add (-y'.mean)).comp hs, ?_, fun x => ?_, ?_⟩
  · exact ((finite_round hδ.le (M ^ 2)).image (· + -y'.mean)).subset (by rintro _ ⟨x, rfl⟩; simp)
  · obtain ⟨u, v⟩ := round_mem hδ (M ^ 2) x
    have : M ^ 2 + 2 ≤ M ^ 3 := by nlinarith
    have := sq_nonneg M
    grind
  · rw [← comp_comp y (.add (-y'.mean)) hs]
    change (y'.shift _).mean = 0 ∧ d2 (y'.shift _) y ≤ _
    refine ⟨by simp [h1], (abs_le_of_sq_le_sq' (le_trans ?_ d) (by positivity)).2⟩
    rw [d2_sq, d2_sq, norm_shift_sq, pair_shift_left, m, h1]; nlinarith

end GaussianFoundations.Motives.Marks
end
end

-- Nullstellensatz/Shadow/Lattice.lean
section
noncomputable section
namespace GaussianFoundations.Nullstellensatz
open GaussianFoundations.Flag Filter Topology Set

variable {α β : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [Lattice β] [BoundedOrder β] [RankLattice β]
  {P Q : α → Prop} {d d' : α → ℝ} {a b a' b' c s t v : ℝ} {X Y Z : α} {y z C E E' : Flag α}

namespace Shadow

theorem meanOn_sub_le (h : ∀ s, rk (y s ⊓ Y) - rk (y s ⊓ X) ≤ rk (z s ⊓ Y) - rk (z s ⊓ X)) :
    y.meanOn Y - y.meanOn X ≤ z.meanOn Y - z.meanOn X :=
  ((y.integrates_meanOn Y).sub (y.integrates_meanOn X)).le ((z.integrates_meanOn Y).sub (z.integrates_meanOn X)) fun s => by linarith [h s]

theorem meanOn_sub_mono (h : y ≤ z) (l : X ≤ Y) : y.meanOn Y - y.meanOn X ≤ z.meanOn Y - z.meanOn X :=
  meanOn_sub_le fun s => by linarith [rectangle (h s) l]

theorem le_meanOn_sub (l : X ≤ Y) (h : Y ≤ y s) : s * (rk Y - rk X) ≤ y.meanOn Y - y.meanOn X := by
  rw [mul_sub, ← meanOn_const, ← meanOn_const]
  refine meanOn_sub_le fun t => ?_
  rw [const_apply]; split_ifs with k
  · have := h.trans (y.antitone k); simp [this, l.trans this]
  · simpa using rk_mono (inf_le_inf_left _ l)

theorem meanOn_sub_le_mul (l : X ≤ Y) (h : ∀ t > s, y t ⊓ Y ≤ X) : y.meanOn Y - y.meanOn X ≤ s * (rk Y - rk X) := by
  rw [mul_sub, ← meanOn_const, ← meanOn_const]
  refine meanOn_sub_le fun t => ?_
  rw [const_apply]; split_ifs with k
  · linarith [rectangle (le_top (a := y t)) l]
  · simpa using rk_mono (le_inf inf_le_left (h t (not_le.1 k)))

theorem meanOn_add_le (y : Flag α) (X Y : α) : y.meanOn X + y.meanOn Y ≤ y.meanOn (X ⊔ Y) + y.meanOn (X ⊓ Y) :=
  ((y.integrates_meanOn X).add (y.integrates_meanOn Y)).le ((y.integrates_meanOn _).add (y.integrates_meanOn _)) fun s => by
    have e := rk_sup_add_inf (y s ⊓ X) (y s ⊓ Y)
    rw [← inf_inf_distrib_left] at e
    have : rk (y s ⊓ X ⊔ y s ⊓ Y) ≤ rk (y s ⊓ (X ⊔ Y)) := rk_mono le_inf_sup
    split_ifs <;> linarith [rk_sup_add_inf X Y]

theorem in_comp {φ : ℝ → ℝ} (H : y.In P) (bot : P ⊥) (top : P ⊤) (h : Score φ) : (y.comp φ h).In P := fun t => by
  rw [comp_eq_on, Flag.on]; split_ifs; exacts [bot, H _, top]

theorem le_of_second_order {D r : ℝ → ℝ} (h : ∀ s t, s ≤ t → D s - D t ≤ (t - s) * (r s - r t)) (l : s ≤ t) : D s ≤ D t := by
  have (n : ℕ) : ∀ s t, s ≤ t → D s - D t ≤ (t - s) * (r s - r t) * 2⁻¹ ^ n := by
    induction n with
    | zero => simpa using h
    | succ n ih => intro s t l; linear_combination ih s ((s + t) / 2) (by linarith) + ih ((s + t) / 2) t (by linarith)
  simpa using ge_of_tendsto' ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _) (this · s t l)

theorem exists_max [CompleteSpace α] (hP : IsLat P) (cl : IsClosed {X | P X}) (c : Continuous d) (bd : ∀ X, P X → d X ≤ b)
    (h : ∀ X Y, P X → P Y → d X + d Y ≤ d (X ⊔ Y) + d (X ⊓ Y)) : ∃ X, P X ∧ ∀ Z, P Z → d Z ≤ d X := by
  obtain ⟨M, m⟩ := Real.exists_isLUB (s := d '' {X | P X}) ⟨_, ⊥, hP.bot, rfl⟩ ⟨b, forall_mem_image.2 bd⟩
  have le Z (p : P Z) : d Z ≤ M := m.1 ⟨Z, p, rfl⟩
  choose Z p near using fun k : ℕ => exists_mem_image.1 ((lt_isLUB_iff m).1 (sub_lt_self M (b := 2⁻¹ ^ k) (by positivity)))
  let A (n : ℕ) : ℕ → α := n.rec Z fun _ A k => Z k ⊔ A (k + 1)
  have a n : ∀ k, P (A n k) ∧ A n k ≤ A (n + 1) k ∧ M - 2 * 2⁻¹ ^ k ≤ d (A n k) := by
    induction n with
    | zero => exact fun k => ⟨p k, le_sup_left, (near k).le.trans' (by linarith [show (0 : ℝ) ≤ 2⁻¹ ^ k by positivity])⟩
    | succ n ih =>
      intro k; obtain ⟨q, l, e⟩ := ih (k + 1)
      refine ⟨hP.sup (p k) q, sup_le_sup_left l _, show _ ≤ d (Z k ⊔ A n (k + 1)) from ?_⟩
      linear_combination h _ _ (p k) q + le _ (hP.inf (p k) q) + (near k).le + e
  choose U u using fun k => exists_tendsto (.inl (monotone_nat_of_le_succ (f := (A · k)) fun n => (a n k).2.1))
  obtain ⟨X, x⟩ := exists_tendsto (.inr (antitone_nat_of_succ_le (f := U) fun k =>
    le_of_tendsto_of_tendsto' (u _) ((u k).comp (tendsto_add_atTop_nat 1)) fun _ => le_sup_right))
  refine ⟨X, cl.mem_of_tendsto x (.of_forall fun k => cl.mem_of_tendsto (u k) (.of_forall fun n => (a n k).1)), fun Z p => (le Z p).trans ?_⟩
  simpa using le_of_tendsto_of_tendsto' (((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ)) (by norm_num) (by norm_num)).const_mul 2).const_sub M)
    ((c.tendsto _).comp x) fun k => ge_of_tendsto' ((c.tendsto _).comp (u k)) fun n => (a n k).2.2

end Shadow
open Shadow

structure Supermodular (d : α → ℝ) (a b : ℝ) : Prop where
  bot : d ⊥ = 0
  degree_supermodular (X Y : α) : d X + d Y ≤ d (X ⊔ Y) + d (X ⊓ Y)
  ge {X Y : α} : X ≤ Y → a * (rk Y - rk X) ≤ d Y - d X
  le {X Y : α} : X ≤ Y → d Y - d X ≤ b * (rk Y - rk X)

theorem supermodular_meanOn (h : C.LawSupportedIn (Icc a b)) : Supermodular C.meanOn a b :=
  have h := lawSupportedIn_Icc_iff.1 h
  ⟨by simp, meanOn_add_le C, fun l => le_meanOn_sub l (by simp [h.1]), fun l => meanOn_sub_le_mul l fun t k => by simp [h.2 t k]⟩

theorem Supermodular.continuous (h : Supermodular d a b) : Continuous d :=
  (LipschitzWith.of_le_add_mul' (|a| + |b|) fun X Y => by
    have p := h.le (inf_le_left (a := X) (b := Y)); have q := h.ge (inf_le_left (a := Y) (b := X))
    rw [← excess_eq_rank_sub_rank_inf₂] at p q; rw [inf_comm] at q; rw [dist_eq_excess_add_excess]
    nlinarith [exc_nonneg X Y, exc_nonneg Y X, le_abs_self b, neg_abs_le a, abs_nonneg a, abs_nonneg b]).continuous

structure IsShadow (P : α → Prop) (d : α → ℝ) (E : Flag α) : Prop where
  mem : E.In P
  le {Z : α} : P Z → d Z ≤ E.meanOn Z
  eq (t : ℝ) : d (E t) = E.meanOn (E t)
  mean : E.mean = d ⊤

theorem Supermodular.le_of_max (h : Supermodular d a b) (l : ∀ X Y, X ≤ Y → d Y - d X ≤ d' Y - d' X) (k : s < t)
    (x : d (X ⊓ Y) - t * rk (X ⊓ Y) ≤ d X - t * rk X) (y : d' (X ⊔ Y) - s * rk (X ⊔ Y) ≤ d' Y - s * rk Y) : X ≤ Y :=
  inf_eq_left.1 <| eq_of_le_of_rk_le inf_le_left <| le_of_mul_le_mul_left
    (by linear_combination x + y + h.degree_supermodular X Y + l Y (X ⊔ Y) le_sup_right + s * rk_sup_add_inf X Y) (sub_pos.2 k)

theorem Supermodular.eq_top (h : Supermodular d a b) (k : t < a) (x : d ⊤ - t * rk (⊤ : α) ≤ d X - t * rk X) : X = ⊤ :=
  eq_of_le_of_rk_le le_top <| le_of_mul_le_mul_left (by linear_combination x + h.ge (le_top (a := X))) (sub_pos.2 k)

theorem Supermodular.eq_bot (h : Supermodular d a b) (k : b < t) (x : d ⊥ - t * rk (⊥ : α) ≤ d X - t * rk X) : X = ⊥ :=
  .symm <| eq_of_le_of_rk_le bot_le <| le_of_mul_le_mul_left (by linear_combination x + h.le (bot_le (a := X))) (sub_pos.2 k)

theorem Supermodular.lawSupportedIn_of_maximizer (h : Supermodular d a b) (hP : IsLat P) (m : ∀ t Z, P Z → d Z - t * rk Z ≤ d (E t) - t * rk (E t)) :
    E.LawSupportedIn (Icc a b) :=
  lawSupportedIn_Icc_iff.2 ⟨tendsto_nhds_unique (E.tendsto_lt a) (tendsto_const_nhds.congr'
    (eventually_nhdsWithin_of_forall fun t k => (h.eq_top k (m t _ hP.top)).symm)), fun t k => h.eq_bot k (m t _ hP.bot)⟩

theorem Supermodular.isShadow (h : Supermodular d a b) (hP : IsLat P) (p : E.In P)
    (m : ∀ t Z, P Z → d Z - t * rk Z ≤ d (E t) - t * rk (E t)) : IsShadow P d E := by
  obtain ⟨top, bot⟩ := lawSupportedIn_Icc_iff.1 (h.lawSupportedIn_of_maximizer hP m)
  have le {Z} (z : P Z) : d Z ≤ E.meanOn Z := by
    have := le_of_second_order (D := fun s => d (E s ⊓ Z) - E.meanOn (E s ⊓ Z)) (r := fun s => rk (E s ⊓ Z)) (fun s t l => by
      have k := h.degree_supermodular (E t) (E s ⊓ Z); have r := rk_sup_add_inf (E t) (E s ⊓ Z)
      rw [← inf_assoc, inf_eq_left.2 (E.antitone l)] at k r
      linear_combination k + m t _ (hP.sup (p t) (hP.inf (p s) z)) + t * r +
        le_meanOn_sub (y := E) (inf_le_inf_right Z (E.antitone l)) inf_le_left) (le_max_left a (b + 1))
    simpa [top, bot (max a (b + 1)) (by simp), h.bot] using this
  have eq t : d (E t) = E.meanOn (E t) := (le (p t)).antisymm <| by
    have := le_of_second_order (D := fun s => E.meanOn (E s) - d (E s)) (r := fun s => rk (E s)) (fun s t l => by
      linear_combination m s _ (p t) + meanOn_sub_le_mul (y := E) (s := t) (E.antitone l) fun _ k => inf_le_of_left_le (E.antitone k.le))
      (le_max_left t (b + 1))
    simpa [bot (max t (b + 1)) (by simp), h.bot] using this
  exact ⟨p, le, eq, by simpa [top] using (eq a).symm⟩

theorem Supermodular.exists_shadow [CompleteSpace α] (h : Supermodular d a b) (hP : IsLat P) (cl : IsClosed {X | P X}) :
    ∃ E, IsShadow P d E := by
  have c := h.continuous
  choose Y p m using fun t : ℝ => exists_max (d := fun X => d X - t * rk X) (b := |b - t| * rk (⊤ : α)) hP cl (c.sub (continuous_const.mul continuous_rk))
    (fun X _ => le_trans (by linear_combination h.le (bot_le (a := X)) + h.bot - b * rk_bot (α := α))
      (mul_le_mul (le_abs_self (b - t)) (rk_le_top X) (rk_nonneg _) (abs_nonneg _)))
    fun X Y _ _ => by linear_combination h.degree_supermodular X Y + t * rk_sup_add_inf X Y
  have k : GaussianFoundations.Flag.Tame Y := .of_bounded (antitone_iff_forall_lt.2 fun s t l =>
    h.le_of_max (fun _ _ _ => le_rfl) l (m t _ (hP.inf (p t) (p s))) (m s _ (hP.sup (p t) (p s))))
    (h.eq_top (sub_one_lt a) (m _ _ hP.top)) (h.eq_bot (lt_add_one b) (m _ _ hP.bot))
  refine ⟨reg Y k, h.isShadow hP ((near_reg k).isIn cl p) fun t Z z => ?_⟩
  exact (isClosed_le (f := fun x : ℝ × α => d Z - x.1 * rk Z) (g := fun x => d x.2 - x.1 * rk x.2) (by fun_prop) ((c.comp continuous_snd).sub (continuous_fst.mul (continuous_rk.comp continuous_snd)))).mem_of_tendsto
    ((tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds (tendsto_reg k t)) (.of_forall (m · Z z))

namespace IsShadow
variable (h : IsShadow P d E)
include h

theorem max (t : ℝ) (z : P Z) : d Z - t * rk Z ≤ d (E t) - t * rk (E t) := by
  linear_combination h.le z - h.eq t + le_meanOn_sub (y := E) (inf_le_left (a := E t) (b := Z)) le_rfl +
    meanOn_sub_le_mul (y := E) (s := t) (inf_le_right (a := E t) (b := Z)) fun _ k => inf_le_inf_right _ (E.antitone k.le)

theorem lawSupportedIn_of_supermodular (hP : IsLat P) (k : Supermodular d a b) : E.LawSupportedIn (Icc a b) := k.lawSupportedIn_of_maximizer hP fun t _ => h.max t

theorem mono (h' : IsShadow P d' E') (hP : IsLat P) (k : Supermodular d a b) (l : ∀ X Y, X ≤ Y → d Y - d X ≤ d' Y - d' X) : E ≤ E' :=
  le_of_lt_steps fun s t m => k.le_of_max l m (h.max t (hP.inf (h.mem t) (h'.mem s))) (h'.max s (hP.sup (h.mem t) (h'.mem s)))

theorem integral_le (i : Integrates (fun t => d (z t) - if t ≤ 0 then d ⊤ else 0) v) (m : z.In P) : v ≤ pair E z :=
  i.le (E.integrates_pair z) fun t => by rw [h.mean]; exact sub_le_sub_right (h.le (m t)) _

theorem integral_eq (i : Integrates (fun t => d (z t) - if t ≤ 0 then d ⊤ else 0) v) (m : z.In fun Z => d Z = E.meanOn Z) : v = pair E z :=
  i.unique (E.integrates_pair z) fun t => by rw [h.mean, m t]

theorem unique (h' : IsShadow P d E') : E = E' := by
  have {E E'} (h : IsShadow P d E) (h' : IsShadow P d E') : pair E E ≤ pair E' E :=
    h'.integral_le (by simpa only [h.eq, h.mean] using E.integrates_pair E) h.mem
  exact eq_of_le_pair (by linarith [this h h', this h' h, Flag.pair_comm E E', pair_self E, pair_self E'])

theorem restrict (l : ∀ Z, Q Z → P Z) (m : E.In Q) : IsShadow Q d E := ⟨m, fun z => h.le (l _ z), h.eq, h.mean⟩

theorem shift (c : ℝ) : IsShadow P (fun Z => d Z + c * rk Z) (E.shift c) :=
  have e Z : (E.shift c).meanOn Z = E.meanOn Z + c * rk Z := by simpa using E.pair_shift_left (ind Z) c
  ⟨h.mem.shift c, fun z => by simpa [e] using h.le z, by simp [e, h.eq], by simp [h.mean, mul_comm]⟩

theorem smul (hP : IsLat P) (bot : d ⊥ = 0) (k : 0 ≤ c) : IsShadow P (fun Z => c * d Z) (c • E) :=
  have e Z : (c • E).meanOn Z = c * E.meanOn Z := by simpa using E.pair_smul_left (ind Z) k
  ⟨h.mem.smul hP c, fun z => by rw [e]; gcongr; exact h.le z,
    fun t => by rw [e]; congr 1; exact in_comp (P := fun Z => d Z = E.meanOn Z) h.eq (by simpa) (by simp [h.mean]) _ t,
    by rw [E.mean_smul k, h.mean]⟩

theorem map {f : Flag.Map α β} (e : f.IsEmb) {P' : β → Prop} {d' : β → ℝ} (p : ∀ Y, P' Y ↔ ∃ X, P X ∧ f X = Y) (k : ∀ X, d' (f X) = d X) :
    IsShadow P' d' (E.map f) :=
  ⟨fun t => (p _).2 ⟨_, h.mem t, rfl⟩, fun z => by obtain ⟨X, x, rfl⟩ := (p _).1 z; rw [k, e.meanOn]; exact h.le x,
    by simp [k, e.meanOn, h.eq], by rw [e.mean, h.mean, ← k, f.top]⟩

end IsShadow

theorem IsShadow.of_map {f : Flag.Map α β} (e : f.IsEmb) {P' : β → Prop} {d' : β → ℝ} (h : IsShadow P' d' (E.map f))
    (p : ∀ X, P' (f X) ↔ P X) (k : ∀ X, d' (f X) = d X) : IsShadow P d E :=
  ⟨fun t => (p _).1 (h.mem t), fun z => by simpa [k, e.meanOn] using h.le ((p _).2 z), by simpa [k, e.meanOn] using h.eq,
    by rw [← e.mean, h.mean, ← k, f.top]⟩

def shadowOf (P : α → Prop) (d : α → ℝ) : Flag α := Classical.epsilon (IsShadow P d)

theorem Supermodular.isShadowOf [CompleteSpace α] (h : Supermodular d a b) (hP : IsLat P) (cl : IsClosed {X | P X}) :
    IsShadow P d (shadowOf P d) := Classical.epsilon_spec (h.exists_shadow hP cl)

theorem IsShadow.shadowOf_eq (h : IsShadow P d E) : shadowOf P d = E := IsShadow.unique (Classical.epsilon_spec (p := IsShadow P d) ⟨E, h⟩) h

namespace IsShadow
variable {C' : Flag α} {φ : ℝ → ℝ} (h : IsShadow P C.meanOn E)
include h

theorem mean_eq : E.mean = C.mean := by simp [h.mean]

theorem pair_le (m : z.In P) : pair C z ≤ pair E z := h.integral_le (by simpa using C.integrates_pair z) m

theorem pair_comp (k : Score φ) : pair C (E.comp φ k) = pair E (E.comp φ k) :=
  h.integral_eq (by simpa using C.integrates_pair _) (in_comp (P := fun Z => C.meanOn Z = E.meanOn Z) h.eq (by simp) (by simp [h.mean]) k)

theorem pair_self : pair C E = ‖E‖ ^ 2 := by simpa using h.pair_comp .id

theorem nearest (m : z.In P) : d2 C E ^ 2 + d2 E z ^ 2 ≤ d2 C z ^ 2 := by simp only [d2_sq]; linarith [h.pair_le m, h.pair_self]

theorem flag_mono (h' : IsShadow P C'.meanOn E') (hP : IsLat P) (k : C.LawSupportedIn (Icc a b)) (l : C ≤ C') : E ≤ E' :=
  h.mono h' hP (supermodular_meanOn k) fun _ _ => meanOn_sub_mono l

theorem flag_shift (c : ℝ) : IsShadow P (C.shift c).meanOn (E.shift c) := by
  convert h.shift c with Z; simpa using C.pair_shift_left (ind Z) c

theorem flag_smul (hP : IsLat P) (k : 0 ≤ c) : IsShadow P (c • C).meanOn (c • E) := by
  convert h.smul hP (by simp) k with Z; simpa using C.pair_smul_left (ind Z) k

theorem dist_le [CompleteSpace α] (h' : IsShadow P C'.meanOn E') (hP : IsLat P) (cl : IsClosed {X | P X}) (k : C.LawSupportedIn (Icc a b))
    (k' : C'.LawSupportedIn (Icc a' b')) : dist E E' ≤ dist C C' := by
  have m : (C ⊓ C').LawSupportedIn (Icc (min a a') b) := by
    rw [lawSupportedIn_Icc_iff] at *
    exact ⟨top_unique (le_inf (k.1 ▸ C.antitone (min_le_left ..)) (k'.1 ▸ C'.antitone (min_le_right ..))), fun t l => by simp [k.2 t l]⟩
  have s := (supermodular_meanOn m).isShadowOf hP cl
  rw [dist_eq_inf, dist_eq_inf, h.mean_eq, h'.mean_eq, ← s.mean_eq]
  linarith [mean_mono (le_inf (s.flag_mono h hP m inf_le_left) (s.flag_mono h' hP m inf_le_right))]

end IsShadow

theorem IsShadow.eq_of_pair (h : IsShadow P C.meanOn E) (m : E'.In P) (le : ∀ z : Flag α, z.In P → pair C z ≤ pair E' z)
    (eq : pair C E' = pair E' E') : E' = E :=
  eq_of_le_pair (by linarith [le E h.mem, h.pair_le m, h.pair_self, Flag.pair_comm E E', Flag.pair_self E'])

theorem IsShadow.dist_half (h : IsShadow P (ind X).meanOn E) (z : P Z) : dist X (E 2⁻¹) ≤ dist X Z := by
  have := h.max 2⁻¹ z
  simp only [meanOn_ind, dist_eq_rk] at *
  linarith [rk_sup_add_inf X Z, rk_sup_add_inf X (E 2⁻¹)]

variable {J : Type*} {F : Finset J} {w lo hi : J → ℝ} {D : J → Flag α}

def mix (F : Finset J) (w : J → ℝ) (C : J → Flag α) (Z : α) : ℝ := ∑ j ∈ F, w j * (C j).meanOn Z

structure Terms (F : Finset J) (w : J → ℝ) (C : J → Flag α) (a b : J → ℝ) : Prop where
  nonneg : ∀ j ∈ F, 0 ≤ w j
  scoresIn : ∀ j ∈ F, (C j).LawSupportedIn (Icc (a j) (b j))

theorem Terms.supermodular (h : Terms F w D lo hi) : Supermodular (mix F w D) (∑ j ∈ F, w j * lo j) (∑ j ∈ F, w j * hi j) := by
  refine ⟨by simp [mix], fun X Y => ?_, fun l => ?_, fun l => ?_⟩
  all_goals
    simp only [mix, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j m => ?_
    have p := h.nonneg j m; have k := supermodular_meanOn (h.scoresIn j m)
  · linear_combination w j * k.degree_supermodular X Y
  · linear_combination w j * k.ge l
  · linear_combination w j * k.le l

theorem Terms.map (h : Terms F w D lo hi) (f : Flag.Map α β) : Terms F w (fun j => (D j).map f) lo hi :=
  ⟨h.nonneg, fun j m => (h.scoresIn j m).map f⟩

theorem Terms.subset {F' : Finset J} (h : Terms F w D lo hi) (l : F' ⊆ F) : Terms F' w D lo hi :=
  ⟨fun j m => h.nonneg j (l m), fun j m => h.scoresIn j (l m)⟩

theorem integrates_mix (F : Finset J) (w : J → ℝ) (C : J → Flag α) (z : Flag α) :
    Integrates (fun t => mix F w C (z t) - if t ≤ 0 then mix F w C ⊤ else 0) (∑ j ∈ F, w j * pair z (C j)) :=
  (Integrates.sum F fun j => ((C j).integrates_pair z).mul (w j)).congr (fun t => by split_ifs <;> simp [mix, mul_sub]) (by simp [Flag.pair_comm z])

end GaussianFoundations.Nullstellensatz
end
end

-- SlidingFunctions/Digits/LeadingDigits/Order.lean
section
namespace GaussianFoundations.SlidingFunctions.Projection
open GaussianFoundations.Flag MeasureTheory
variable {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] {P Q : α → Prop} {x y y' z z' F : Flag α}

theorem pair_cross_le (h : y ≤ y') (k : z ≤ z') : pair y z' + pair y' z ≤ pair y z + pair y' z' :=
  ((integrates_pair y z').add (integrates_pair y' z)).le ((integrates_pair y z).add (integrates_pair y' z')) fun t => by
    have := ((y.integrates_meanOn (z' t)).add (y'.integrates_meanOn (z t))).le ((y.integrates_meanOn (z t)).add (y'.integrates_meanOn (z' t)))
      fun s => by linarith [rectangle (h s) (k t)]
    linarith

theorem pair_le_inf_sup (y z z' : Flag α) : pair y z + pair y z' ≤ pair y (z ⊓ z') + pair y (z ⊔ z') :=
  ((integrates_pair y z).add (integrates_pair y z')).le ((integrates_pair y _).add (integrates_pair y _)) fun t => by
    simp only [Flag.inf_apply, Flag.sup_apply]; linarith [Nullstellensatz.Shadow.meanOn_add_le y (z t) (z' t)]

theorem norm_inf_sup (y z : Flag α) : ‖y ⊓ z‖ ^ 2 + ‖y ⊔ z‖ ^ 2 = ‖y‖ ^ 2 + ‖z‖ ^ 2 := by
  have i := (y ⊓ z).integrable_sq; have j := (y ⊔ z).integrable_sq
  rw [norm_sq, norm_sq]; simp only [law_inf, law_sup] at i j ⊢
  rw [integral_map (by fun_prop) i.1, integral_map (by fun_prop) j.1]
  exact (integral_add (i.comp_measurable (by fun_prop)) (j.comp_measurable (by fun_prop))).symm.trans <|
    (integral_quad y z 1 0 1 0 0 0 fun u v => by obtain l | l := le_total u v <;> simp [l, add_comm]).trans (by ring)

theorem d2_sort_le (h : y ≤ y') (z z' : Flag α) : d2 y (z ⊓ z') ^ 2 + d2 y' (z ⊔ z') ^ 2 ≤ d2 y z ^ 2 + d2 y' z' ^ 2 := by
  simp only [d2_sq]; linarith [norm_inf_sup z z', pair_le_inf_sup y z z', pair_cross_le h (le_sup_right : z' ≤ z ⊔ z')]

theorem d2_chain_le (h : x ≤ y) (k : y ≤ z) : d2 x y ^ 2 + d2 y z ^ 2 ≤ d2 x z ^ 2 := by
  simp only [d2_sq]; linarith [pair_cross_le h k, pair_self y]

variable [CompleteSpace α]

theorem d2_inf_sup (y z : Flag α) : d2 (y ⊓ z) (y ⊔ z) = d2 y z := by
  have := (let hCongr1 := inf_add_sup y z; congr(‖($hCongr1)‖ ^ 2))
  simp only [Flag.norm_add_sq, d2_eq] at this ⊢; congr 1; linarith [norm_inf_sup y z]

theorem inf_sup_add (h : Factors P Q) (a : y.In P) (b : z.In P) (f : F.In Q) :
    (y ⊓ z) + F = (y + F) ⊓ (z + F) ∧ (y + F) ⊔ (z + F) = (y ⊔ z) + F := by
  have l : (y ⊓ z) + F ≤ (y + F) ⊓ (z + F) := le_inf (by gcongr; simp) (by gcongr; simp)
  have u : (y + F) ⊔ (z + F) ≤ (y ⊔ z) + F := sup_le (by gcongr; simp) (by gcongr; simp)
  have p := d2_chain_le l inf_le_sup; have q := d2_chain_le (l.trans inf_le_sup) u
  rw [d2_inf_sup, h.d2_add_right a b f] at p; rw [h.d2_add_right (a.inf b h.left) (a.sup b h.left) f, d2_inf_sup] at q
  constructor <;> exact d2_eq_zero.1 (by nlinarith)

end GaussianFoundations.SlidingFunctions.Projection
end

-- Motives/PolynomialValues/VanishingDepth.lean
section
noncomputable section
namespace GaussianFoundations.Motives
open Filter Topology MeasureTheory Places Set Sheaf Lin.Sub
open Integers (placesOver locDist integral_placesOver)
variable {L : Lin} [World L] [Sheaves L] [Places L] (D : PrimeDivisors L Nat.Primes)

namespace Values

structure IsDepth (U : Set Nat.Primes) (J : L.Place → ℝ) : Prop where
  nonneg (v) : 0 ≤ J v
  integrable : Integrable J
  exists_prime : ∀ᵐ v, J v ≠ 0 → ∃ p ∈ U, D.ord p v ≠ 0

def Reduces (U : Set Nat.Primes) (d c : ℝ) (F : L.Sheaf Unit) : Prop :=
  ∃ J, IsDepth D U J ∧ d ≤ ∫ v, J v ∧ ∀ᵐ v, lenTo F v (J v) ≤ c * J v

end Values
open Values

structure Vanishes (U : Set Nat.Primes) (d : ℝ) (X K : L.Sub Unit) : Prop where
  left : Bdl X
  right : Bdl K
  reduces : Reduces D U d (rk K) (sheaf X ⊔ sheaf K)

variable {D} {U U' : Set Nat.Primes} {J J' : L.Place → ℝ} {a b c c' d d' : ℝ} {F G : L.Sheaf Unit} {X Y K : L.Sub Unit} {v : L.Place}

namespace Values

theorem ae_one_prime (D : PrimeDivisors L Nat.Primes) : ∀ᵐ v, ∀ p q, D.ord p v ≠ 0 → D.ord q v ≠ 0 → p = q := by
  refine ae_all_iff.2 fun p => ae_all_iff.2 fun q => ?_
  by_cases e : p = q
  · simp [e]
  filter_upwards [order_inf (D.div_nonneg p) (D.div_nonneg q), order_smul (D.div_nonneg p) le_rfl] with v h z hp hq
  rw [zero_smul, zero_mul] at z
  rw [D.div_inf e, z] at h
  exact (min_choice (D.ord p v) (D.ord q v)).elim (fun k => (hp (h.trans k).symm).elim) fun k => (hq (h.trans k).symm).elim

theorem lenTo_le_of_le (h : lenTo F v b ≤ c * b) (ha : 0 ≤ a) (l : a ≤ b) : lenTo F v a ≤ c * a := by
  have h1 := lenTo_le F v ha
  have h2 := le_lenTo_sub F v ha l
  rcases le_total (Nat.card Unit - tail F v a) c with k | k <;> nlinarith

theorem lenTo_of_reductionLE (hX : Bdl X) (hK : Bdl K) (ha : 0 < a) (h : ReductionLE v a X K) : lenTo (sheaf X ⊔ sheaf K) v a = rk K * a := by
  have i : IntervalIntegrable (fun t => Nat.card Unit - tail (sheaf X ⊔ sheaf K) v (t * a)) volume 0 1 :=
    intervalIntegrable_const.sub ((antitone_tail _ v).comp_monotone (monotone_mul_right_of_nonneg ha.le)).intervalIntegrable
  rw [ReductionLE, locDist, tailOf_eq _ (Bdl.prod hX hK), sheaf_prod hX hK, ← Lin.Sub.sup_eq_map] at h
  simp only [sub_sub _ (rk X)] at h
  rw [intervalIntegral.integral_sub (i.const_mul 2) intervalIntegrable_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_right (fun t => Nat.card Unit - tail (sheaf X ⊔ sheaf K) v t) ha.ne', zero_mul, one_mul,
    intervalIntegral.integral_of_le ha.le, ← lenTo] at h
  simp only [smul_eq_mul, intervalIntegral.integral_const, sub_zero, one_mul] at h
  rw [mul_comm, ← inv_mul_eq_iff_eq_mul₀ ha.ne']; linarith

namespace IsDepth

theorem zero : IsDepth D U fun _ => 0 := ⟨by simp, by simp, by simp⟩

theorem mono (h : IsDepth D U J) (l : U ⊆ U') : IsDepth D U' J :=
  ⟨h.1, h.2, h.3.mono fun _ k n => (k n).imp fun _ m => ⟨l m.1, m.2⟩⟩

theorem add (h : IsDepth D U J) (h' : IsDepth D U J') : IsDepth D U fun v => J v + J' v := by
  refine ⟨fun v => add_nonneg (h.1 v) (h'.1 v), h.2.add h'.2, ?_⟩
  filter_upwards [h.3, h'.3] with v k k' n
  by_cases e : J v = 0
  exacts [k' (by simpa [e] using n), k e]

theorem mul (h : IsDepth D U J) (p : 0 ≤ c) : IsDepth D U fun v => c * J v :=
  ⟨fun v => mul_nonneg p (h.1 v), h.2.const_mul c, h.3.mono fun _ k n => k (right_ne_zero_of_mul n)⟩

theorem ae_nonneg (h : IsDepth D U J) : 0 ≤ᵐ[volume] J := .of_forall h.1

theorem disjoint (h : IsDepth D U J) (h' : IsDepth D U' J') (d : Disjoint U U') : ∀ᵐ v, J v = 0 ∨ J' v = 0 := by
  filter_upwards [h.3, h'.3, ae_one_prime D] with v k k' e
  by_contra! n
  obtain ⟨⟨p, hp, a⟩, q, hq, b⟩ := And.intro (k n.1) (k' n.2)
  exact d.ne_of_mem hp hq (e p q a b)

theorem lenMod_add (h : IsDepth D U J) (h' : IsDepth D U' J') (d : Disjoint U U') (F : L.Sheaf Unit) :
    lenMod (fun v => J v + J' v) F = lenMod J F + lenMod J' F := by
  rw [lenMod, lenMod, lenMod, ← integral_add (integrable_lenTo F h.2) (integrable_lenTo F h'.2)]
  exact integral_congr_ae ((h.disjoint h' d).mono fun v k => by rcases k with k | k <;> simp [k])

theorem lenMod_le (h : IsDepth D U J) (k : ∀ᵐ v, lenTo F v (J v) ≤ c * J v) : lenMod J F ≤ c * ∫ v, J v :=
  (integral_mono_ae (integrable_lenTo F h.2) (h.2.const_mul c) k).trans (integral_const_mul ..).le

end IsDepth

theorem ae_placesOver {p} {Q : L.Place → Prop} : (∀ᵐ v ∂placesOver D p, Q v) ↔ ∀ᵐ v, 0 < D.ord p v → Q v := by
  rw [placesOver, ae_withDensity_iff (measurable_order _).ennreal_ofReal]; simp

theorem isDepth_ord {p} {Δ : L.Place → ℝ} (h : ∀ v, 0 ≤ Δ v) (i : Integrable Δ (placesOver D p)) :
    IsDepth D {p} (fun v => Δ v * D.ord p v) ∧ ∫ v, Δ v * D.ord p v = ∫ v, Δ v ∂placesOver D p := by
  refine ⟨⟨fun v => mul_nonneg (h v) (order_nonneg ..), ?_, .of_forall fun v n => ⟨p, rfl, right_ne_zero_of_mul n⟩⟩, by
    simp only [integral_placesOver, mul_comm]⟩
  simpa [order_nonneg] using (integrable_withDensity_iff (measurable_order _).ennreal_ofReal (by simp)).1 i

namespace Reduces

theorem zero (h : d ≤ 0) : Reduces D U d c F := ⟨_, .zero, by simpa, by simp⟩

theorem mono (h : Reduces D U d c F) (u : U ⊆ U') (l : d' ≤ d) (k : c ≤ c') (s : G ≤ F) : Reduces D U' d' c' G :=
  h.imp fun _ h => ⟨h.1.mono u, l.trans h.2.1, h.2.2.mono fun v e =>
    ((lenTo_mono s v le_rfl).trans e).trans (mul_le_mul_of_nonneg_right k (h.1.1 v))⟩

theorem exact (h : Reduces D U d c F) (p : 0 ≤ d) : ∃ J, IsDepth D U J ∧ ∫ v, J v = d ∧ ∀ᵐ v, lenTo F v (J v) ≤ c * J v := by
  obtain rfl | p := p.eq_or_lt
  · exact ⟨_, .zero, by simp, by simp⟩
  obtain ⟨J, h, l, e⟩ := h
  have q := p.trans_le l
  have k := h.mul (div_pos p q).le
  exact ⟨_, k, by rw [integral_const_mul]; field_simp, e.mono fun v e =>
    lenTo_le_of_le e (k.1 v) (mul_le_of_le_one_left (h.1 v) ((div_le_one q).2 l))⟩

theorem max_zero (h : Reduces D U d c F) : Reduces D U (max d 0) c F :=
  h.imp fun _ h => ⟨h.1, max_le h.2.1 (integral_nonneg h.1.1), h.2.2⟩

theorem add (h : Reduces D U d c F) (h' : Reduces D U' d' c F) (k : Disjoint U U') : Reduces D (U ∪ U') (d + d') c F := by
  obtain ⟨⟨J, h, l, e⟩, J', h', l', e'⟩ := And.intro h h'
  refine ⟨_, (h.mono subset_union_left).add (h'.mono subset_union_right), by rw [integral_add h.2 h'.2]; linarith, ?_⟩
  filter_upwards [e, e', h.disjoint h' k] with v e e' z
  rcases z with z | z <;> simpa [z]

theorem of_depths (P : Finset Nat.Primes) (Δ : Nat.Primes → L.Place → ℝ) (h : ∀ p ∈ P, ∀ v, 0 ≤ Δ p v)
    (i : ∀ p ∈ P, Integrable (Δ p) (placesOver D p))
    (e : ∀ p ∈ P, ∀ᵐ v ∂placesOver D p, 0 < Δ p v → 0 < D.ord p v → lenTo F v (Δ p v * D.ord p v) ≤ c * (Δ p v * D.ord p v)) :
    Reduces D P (∑ p ∈ P, ∫ v, Δ p v ∂placesOver D p) c F := by
  induction P using Finset.cons_induction with
  | empty => exact .zero le_rfl
  | cons p P n ih =>
    simp only [Finset.forall_mem_cons] at h i e
    rw [Finset.coe_cons, Finset.sum_cons, insert_eq]
    have k := isDepth_ord h.1 i.1
    refine .add ⟨_, k.1, k.2.ge, (ae_placesOver.1 e.1).mono fun v e => ?_⟩ (ih h.2 i.2 e.2) (by simpa)
    obtain z | a := (h.1 v).eq_or_lt
    · simp [← z]
    obtain z | b := (order_nonneg (D.div p) v).eq_or_lt
    · simp [PrimeDivisors.ord, ← z]
    exact e b a b

end Reduces
end Values

namespace Vanishes

theorem zero (hX : Bdl X) (hK : Bdl K) (h : d ≤ 0) : Vanishes D U d X K := ⟨hX, hK, .zero h⟩

theorem bot (hK : Bdl K) (n : U.Nonempty) : Vanishes D U d ⊥ K := by
  obtain ⟨p, hp⟩ := n
  refine ⟨Bdl.bot, hK, (Reduces.of_depths (c := rk K) (F := sheaf K) {p} (fun _ _ => |d|) (by simp) (by simp) fun _ _ =>
    .of_forall fun v a b => (lenTo_sheaf hK v (by positivity)).le).mono (by simpa) (by simp [le_abs_self]) le_rfl (by simp)⟩

theorem mono (h : Vanishes D U d X K) (u : U ⊆ U') (l : d' ≤ d) : Vanishes D U' d' X K := ⟨h.1, h.2, h.3.mono u l le_rfl le_rfl⟩

theorem of_le (h : Vanishes D U d X K) (b : Bdl Y) (l : Y ≤ X) : Vanishes D U d Y K :=
  ⟨b, h.2, h.3.mono le_rfl le_rfl le_rfl (sup_le_sup_right (sheaf_mono h.1 l) _)⟩

theorem add (h : Vanishes D U d X K) (h' : Vanishes D U' d' X K) (k : Disjoint U U') : Vanishes D (U ∪ U') (d + d') X K :=
  ⟨h.1, h.2, h.3.add h'.3 k⟩

theorem inf (h : Vanishes D U d X K) (h' : Vanishes D U' d' Y K) (k : Disjoint U U') : Vanishes D (U ∪ U') (d + d') (X ⊓ Y) K :=
  (h.of_le (Bdl.inf h.1 h'.1) inf_le_left).add (h'.of_le (Bdl.inf h.1 h'.1) inf_le_right) k

theorem of_depths (hX : Bdl X) (hK : Bdl K) (P : Finset Nat.Primes) (Δ : Nat.Primes → L.Place → ℝ) (h : ∀ p ∈ P, ∀ v, 0 ≤ Δ p v)
    (i : ∀ p ∈ P, Integrable (Δ p) (placesOver D p)) (e : ∀ p ∈ P, ∀ᵐ v ∂placesOver D p, 0 < Δ p v → ReductionLE v (Δ p v * D.ord p v) X K) :
    Vanishes D P (∑ p ∈ P, ∫ v, Δ p v ∂placesOver D p) X K :=
  ⟨hX, hK, .of_depths P Δ h i fun p m => (e p m).mono fun _ e a b => (lenTo_of_reductionLE hX hK (mul_pos a b) (e a)).le⟩

theorem of_primes (hX : Bdl X) (hK : Bdl K) (P : Finset Nat.Primes) (Δ : Nat.Primes → ℝ)
    (e : ∀ p ∈ P, 0 < Δ p → ∀ᵐ v ∂placesOver D p, ReductionLE v (Δ p * D.ord p v) X K) : Vanishes D P (∑ p ∈ P, Δ p) X K := by
  refine (of_depths hX hK P (fun p _ => max (Δ p) 0) (by simp) (by simp) fun p m => ?_).mono le_rfl (Finset.sum_le_sum (by simp))
  rcases le_or_gt (Δ p) 0 with l | l
  · simp [l]
  · exact (e p m l).mono fun v e _ => by simpa [l.le]

end Vanishes
end GaussianFoundations.Motives
end
end

-- Motives/Conductors/EulerFactors.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Conductors
open NumberField IsDedekindDomain Statement HeckeCharacters₂ Finset Module
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {p j : ℕ}

theorem mangoldt_eq (ψ : Hecke K) (n : ℕ) : ψ.mangoldt n = ∑ x ∈ powers K n, ψ.χ (x.1.asIdeal ^ (x.2 : ℕ)) * Real.log x.1.asIdeal.absNorm := by
  rw [Hecke.mangoldt, LSeries.logMul, Hecke.logCoeff, mul_sum]
  refine sum_congr rfl fun x m => ?_
  rw [← mem_powers.1 m, ← Complex.natCast_log, size, Nat.cast_pow, Real.log_pow, map_pow]
  have : ((x.2 : ℕ) : ℂ) ≠ 0 := by simp
  push_cast; field_simp

theorem mangoldt_one (n : ℕ) : (1 : Hecke K).mangoldt n = ∑ x ∈ powers K n, (Real.log x.1.asIdeal.absNorm : ℂ) := by
  simp only [mangoldt_eq, fun x : Power K => Hecke.one_χ (pow_ne_zero x.2 x.1.ne_bot), one_mul]

theorem exists_degree (hp : p.Prime) (v : HeightOneSpectrum (𝓞 K)) (m : (p : 𝓞 K) ∈ v.asIdeal) (k : Type) [CommRing k] [IsDomain k] [CharP k p] :
    ∃ f, v.asIdeal.absNorm = p ^ f ∧ (∀ j, f ∣ j ↔ ∀ y, y ^ p ^ j - y ∈ v.asIdeal) ∧
      ∀ s : Finset (𝓞 K →+* k), (∀ φ ∈ s, RingHom.ker φ = v.asIdeal) → #s ≤ f := by
  have := Fact.mk hp
  let _ := Ideal.Quotient.field v.asIdeal
  have := Ideal.finiteQuotientOfFreeOfNeBot _ v.ne_bot
  have : CharP (𝓞 K ⧸ v.asIdeal) p := (CharP.charP_iff_prime_eq_zero hp).2 (by simpa using Ideal.Quotient.eq_zero_iff_mem.2 m)
  let _ := ZMod.algebra (𝓞 K ⧸ v.asIdeal) p
  let _ := ZMod.algebra k p
  rw [Ideal.absNorm_eq_natCard]
  refine ⟨finrank (ZMod p) (𝓞 K ⧸ v.asIdeal), (FiniteField.pow_finrank_eq_natCard p (𝓞 K ⧸ v.asIdeal)).symm, fun j => ?_, fun s h => ?_⟩
  · rw [← FiniteField.orderOf_frobeniusAlgHom, orderOf_dvd_iff_pow_eq_one, AlgHom.ext_iff, Ideal.Quotient.mk_surjective.forall]
    simp [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, ← Ideal.Quotient.eq]
  · rw [← Nat.card_eq_finsetCard]
    refine (Nat.card_le_card_of_injective (fun φ : s => (⟨Ideal.Quotient.lift _ φ.1 fun _ m => (h φ φ.2).ge m,
      RingHom.congr_fun (RingHom.ext_zmod ((Ideal.Quotient.lift _ φ.1 fun _ m => (h φ φ.2).ge m).comp _) _)⟩ : 𝓞 K ⧸ v.asIdeal →ₐ[ZMod p] k)) fun φ ψ e => ?_).trans (card_algHom_le_finrank ..)
    exact Subtype.ext (RingHom.ext fun y => DFunLike.congr_fun e (Ideal.Quotient.mk _ y))

theorem mangoldt_of_reductions (hp : p.Prime) (pos : 0 < j) {X k : Type} [Fintype X] [CommRing k] [IsDomain k] [CharP k p] {φ : X → 𝓞 K →+* k}
    (inj : φ.Injective) (card : Fintype.card X = finrank ℚ K) : (1 : Hecke K).mangoldt (p ^ j) = Real.log p * #{x | ∀ y, φ x y ^ p ^ j = φ x y} := by
  let v x : HeightOneSpectrum (𝓞 K) := ⟨RingHom.ker (φ x), RingHom.ker_isPrime _, (Submodule.ne_bot_iff _).2 ⟨p, by simp, by simp [hp.ne_zero]⟩⟩
  let T := (Ideal.finite_factors (I := Ideal.span {(p : 𝓞 K)}) (by simp [hp.ne_zero])).toFinset
  have mem {u} : u ∈ T ↔ (p : 𝓞 K) ∈ u.asIdeal := by simp [T]
  have maps x : v x ∈ T := by simp [mem, v]
  choose! f norm dvd le using fun u (m : u ∈ T) => exists_degree hp u (mem.1 m) k
  replace le u (m : u ∈ T) : #{x | v x = u} ≤ f u := by
    rw [← card_image_of_injective _ inj]; exact le u m _ (forall_mem_image.2 fun x e => congrArg (·.asIdeal) (mem_filter.1 e).2)
  have eq := (sum_eq_sum_iff_of_le le).1 ((sum_le_sum le).antisymm (by
    rw [← card_eq_sum_card_fiberwise fun x _ => maps x, card_univ, card, ← Nat.pow_le_pow_iff_right hp.one_lt, ← prod_pow_eq_pow_sum, ← prod_congr rfl norm]
    exact prod_absNorm_le hp.pos fun _ => mem.1))
  have : #{x | ∀ y, φ x y ^ p ^ j = φ x y} = ∑ u ∈ T with f u ∣ j, f u := by
    rw [← sum_congr rfl fun u m => eq u (mem_filter.1 m).1]
    refine .trans ?_ (sum_card_fiberwise_eq_card_filter ..).symm
    congr 1; ext x; simp only [mem_filter, maps, dvd]; simp [v, sub_eq_zero]
  have above {x} (m : x ∈ powers K (p ^ j)) : x.1 ∈ T ∧ f x.1 * x.2 = j := by
    have e := mem_powers.1 m
    have m : x.1 ∈ T := mem.2 (x.1.2.mem_of_pow_mem j (by
      rw [← Nat.cast_pow, ← e, size, Nat.cast_pow]; exact Ideal.pow_mem_of_mem _ (Ideal.absNorm_mem _) _ x.2.pos))
    exact ⟨m, Nat.pow_right_injective hp.two_le (by simp only [pow_mul, ← norm _ m, ← e, size])⟩
  rw [mangoldt_one, this, Nat.cast_sum, mul_sum]
  refine sum_nbij (·.1) (fun x m => mem_filter.2 ((above m).imp_right (Dvd.intro _))) (fun x a y b e => Prod.ext e (PNat.eq ?_)) (fun u m => ?_)
    fun x m => by rw [norm _ (above m).1, Nat.cast_pow, Real.log_pow]; push_cast; ring
  · have a := (above a).2; have b := (above b).2
    rw [show x.1 = y.1 from e] at a
    exact mul_left_cancel₀ (left_ne_zero_of_mul (a ▸ pos.ne')) (a.trans b.symm)
  · obtain ⟨t, n, rfl⟩ := mem_filter.1 m
    exact ⟨(u, ⟨n, Nat.pos_of_mul_pos_left pos⟩), mem_powers.2 (by rw [pow_mul, ← norm u t]; rfl), rfl⟩

theorem mangoldt_field (F : IntermediateField ℚ Qbar) [NumberField F] (hp : p.Prime) (pos : 0 < j) (u : inertia p ≤ F.fixingSubgroup) {σ}
    (h : IsFrobenius p σ) : (1 : Hecke F).mangoldt (p ^ j) = Real.log p * (MulAction.fixedBy (GalQ ⧸ F.fixingSubgroup) (σ ^ j)).ncard := by
  obtain ⟨𝔭, i, m, h⟩ := h
  have : CharP (𝓞 Qbar ⧸ 𝔭) p := (CharP.charP_iff_prime_eq_zero hp).2 (by simpa using Ideal.Quotient.eq_zero_iff_mem.2 m)
  have := Subgroup.quotient_finite_of_isOpen _ F.fixingSubgroup_isOpen
  let _ := Fintype.ofFinite (GalQ ⧸ F.fixingSubgroup)
  let ψ (g : GalQ) := (Ideal.Quotient.mk 𝔭).comp (MulSemiringAction.toRingHom _ _ g)
  have s g : Function.Surjective (ψ g) := Ideal.Quotient.mk_surjective.comp (MulAction.surjective g)
  let φ g := (ψ g).comp (algebraMap (𝓞 F) _)
  have eq {g g'} : φ g = φ g' ↔ (g : GalQ ⧸ F.fixingSubgroup) = g' := by
    rw [QuotientGroup.eq]
    refine ⟨fun e => ?_, fun e => RingHom.ext fun y => congrArg (Ideal.Quotient.mk 𝔭) (RingOfIntegers.ext (g.symm_apply_eq.1 (e y)).symm)⟩
    obtain ⟨τ, t, e⟩ := Arithmetic.exists_comp_eq (InfiniteGalois.fixingSubgroup_isClosed F) (s g) (s g') fun x f =>
      RingHom.congr_fun e ⟨⟨x, (InfiniteGalois.fixedField_fixingSubgroup F).le fun g => congrArg Subtype.val (f g g.2)⟩,
        (isIntegral_algebraMap_iff (B := Qbar)).1 x.2⟩
    have : InInertia p (g' * (g * τ)⁻¹) := ⟨𝔭, i, m, fun x => Ideal.Quotient.eq.1 (by simpa [ψ, mul_smul] using (e ((g * τ)⁻¹ • x)).symm)⟩
    simpa [mul_assoc] using mul_mem (u (this.conj g⁻¹).mem) t
  have pow g y (j : ℕ) : φ g y ^ p ^ j = φ (σ ^ j * g) y := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, pow_mul, ih, pow_succ', mul_assoc]; exact (Ideal.Quotient.eq.2 (h ((σ ^ j * g) • algebraMap _ _ y))).symm
  rw [mangoldt_of_reductions hp pos (φ := fun x : GalQ ⧸ F.fixingSubgroup => φ x.out) (fun _ _ => by simp [eq])
    (by rw [F.finrank_eq_fixingSubgroup_index, ← Nat.card_eq_fintype_card]; rfl), ← Set.ncard_coe_finset]
  congr 3; ext x
  simp only [pow, ← RingHom.ext_iff, eq, ← smul_eq_mul (σ ^ j), MulAction.Quotient.mk_smul_out]; simp

theorem mangoldt_rat (hp : p.Prime) (pos : 0 < j) : (1 : Hecke ℚ).mangoldt (p ^ j) = Real.log p := by
  have := Fact.mk hp
  simp [mangoldt_of_reductions hp pos (φ := fun _ : Unit => (Int.castRingHom (ZMod p)).comp Rat.ringOfIntegersEquiv.toRingHom)
    (Function.injective_of_subsingleton _) (by simp)]

theorem exists_dirichlet {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m) : ∃ ψ : Hecke ℚ, ψ.Primitive ∧ ψ.t = 0 ∧
    ∀ p : ℕ, p.Prime → p.Coprime m → ∀ j > 0, ψ.mangoldt (p ^ j) = Real.log p * χ (p ^ j) := by
  have int (a : 𝓞 ℚ) : ∃ n : ℤ, a = n := ⟨Rat.ringOfIntegersEquiv a, Rat.ringOfIntegersEquiv.injective (by simp)⟩
  have norm (n : ℤ) : (Ideal.span {(n : 𝓞 ℚ)}).absNorm = n.natAbs := by
    rw [Ideal.absNorm_span_singleton, ← eq_intCast (algebraMap ℤ (𝓞 ℚ)), Algebra.norm_algebraMap, RingOfIntegers.rank]; simp
  have cop (𝔞 : Ideal (𝓞 ℚ)) : IsCoprime 𝔞 (.span {((m : ℤ) : 𝓞 ℚ)}) ↔ 𝔞.absNorm.Coprime m := by
    have := IsPrincipalIdealRing.of_surjective _ Rat.ringOfIntegersEquiv.symm.surjective
    obtain ⟨n, e⟩ := int (Submodule.IsPrincipal.generator 𝔞)
    rw [← Ideal.span_singleton_generator 𝔞, e, norm, Ideal.isCoprime_span_singleton_iff]
    exact Iff.trans ⟨fun h => by simpa using h.map Rat.ringOfIntegersEquiv.toRingHom, IsCoprime.intCast⟩ (Int.isCoprime_iff_nat_coprime (b := m))
  let ψ : Hecke ℚ :=
    { χ := ⟨⟨fun 𝔞 => (1 : Hecke ℚ).χ 𝔞 * χ 𝔞.absNorm, by simp⟩, by simp, fun _ _ => by simp only [map_mul, Nat.cast_mul]; ring⟩
      𝔪 := .span {((m : ℤ) : 𝓞 ℚ)}, ne_bot := by simp [NeZero.ne], t := 0, n := fun _ => if χ (-1) = 1 then 0 else 1
      norm_eq 𝔞 n c := by simpa [Hecke.one_χ n] using χ.unit_norm_eq_one (ZMod.unitOfCoprime _ ((cop _).1 c))
      eq_zero 𝔞 c := mul_eq_zero_of_right _ (χ.map_nonunit (by rwa [ZMod.isUnit_iff_coprime, ← cop]))
      principal a ne one := by
        obtain ⟨n, rfl⟩ := int a
        replace one : ((1 : ℤ) : ZMod m) = n :=
          (ZMod.intCast_eq_intCast_iff_dvd_sub ..).2 (by simpa using map_dvd Rat.ringOfIntegersEquiv (Ideal.mem_span_singleton.1 one))
        change (1 : Hecke ℚ).χ _ * χ _ = _
        rw [Hecke.one_χ (by simpa using ne), norm, Fintype.prod_unique]
        obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg <;> have ne : n ≠ 0 := by simpa using ne
        · simp [show (n : ZMod m) = 1 by simpa using one.symm, ne]
        · obtain e | e : χ (-1) = 1 ∨ χ (-1) = -1 := χ.even_or_odd
          all_goals norm_num [show (n : ZMod m) = -1 by simpa [neg_eq_iff_eq_neg] using one.symm, ne, e] }
  obtain ⟨φ, prim, -, t, -, e⟩ := ψ.exists_primitive
  refine ⟨φ, prim, t, fun p hp c j pos => ?_⟩
  rw [mangoldt_eq, ← mangoldt_rat hp pos, mangoldt_one, sum_mul]
  refine sum_congr rfl fun x k => ?_
  have n : (x.1.asIdeal ^ (x.2 : ℕ)).absNorm = p ^ j := (map_pow ..).trans (mem_powers.1 k)
  rw [e _ ((cop _).2 (n ▸ c.pow_left j)), mul_comm]
  change _ * ((1 : Hecke ℚ).χ _ * χ _) = _
  rw [Hecke.one_χ (pow_ne_zero x.2 x.1.ne_bot), n, one_mul, Nat.cast_pow]

end GaussianFoundations.Motives.Conductors
end
end

-- SlidingFunctions/Systems/Chevalley/Main.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Chevalley
open Matrix Kronecker

section
variable {ι κ G : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Monoid G] (ρ : G →* Matrix ι ι ℂ) (σ : G →* Matrix κ κ ℂ)

def kron : G →* Matrix (ι × κ) (ι × κ) ℂ := ⟨⟨fun g => ρ g ⊗ₖ σ g, by simp⟩, by simp [mul_kronecker_mul]⟩

def blocks : G →* Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ := ⟨⟨fun g => fromBlocks (ρ g) 0 0 (σ g), by simp⟩, by simp [fromBlocks_multiply]⟩

def IsCoef (f : G → ℂ) : Prop := ∃ w u, ∀ g, f g = w ⬝ᵥ ρ g *ᵥ u

@[simp] theorem kron_apply (g : G) : kron ρ σ g = ρ g ⊗ₖ σ g := rfl
@[simp] theorem blocks_apply (g : G) : blocks ρ σ g = fromBlocks (ρ g) 0 0 (σ g) := rfl
variable {ρ σ} {f k : G → ℂ}

theorem IsCoef.entry (i j) : IsCoef ρ fun g => ρ g i j := ⟨Pi.single i 1, Pi.single j 1, by simp⟩

theorem IsCoef.zero : IsCoef ρ 0 := ⟨0, 0, by simp⟩

theorem IsCoef.add : IsCoef ρ f → IsCoef σ k → IsCoef (blocks ρ σ) (f + k) := fun ⟨w, u, a⟩ ⟨w', u', b⟩ =>
  ⟨Sum.elim w w', Sum.elim u u', by simp [a, b, fromBlocks_mulVec]⟩

theorem IsCoef.mul : IsCoef ρ f → IsCoef σ k → IsCoef (kron ρ σ) (f * k) := fun ⟨w, u, a⟩ ⟨w', u', b⟩ => by
  have e (w u : ι → ℂ) (w' u' : κ → ℂ) : (w ⬝ᵥ u) * (w' ⬝ᵥ u') = (fun i : ι × κ => w i.1 * w' i.2) ⬝ᵥ fun i => u i.1 * u' i.2 := by
    simp only [dotProduct, Fintype.sum_prod_type, Finset.sum_mul_sum, mul_mul_mul_comm]
  refine ⟨fun i => w i.1 * w' i.2, fun i => u i.1 * u' i.2, fun g => ?_⟩
  rw [Pi.mul_apply, a, b, e]
  exact congrArg _ (funext fun i => e _ _ _ _)

theorem exists_coef (P : ∀ {ι : Type} [Fintype ι] [DecidableEq ι], (G →* Matrix ι ι ℂ) → Prop) (one : P (ι := Unit) 1)
    (two : ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {ρ : G →* Matrix ι ι ℂ} {σ : G →* Matrix κ κ ℂ},
      P ρ → P σ → P (blocks ρ σ) ∧ P (kron ρ σ))
    {X F : Set (G → ℂ)} (x : ∀ f ∈ X, ∃ (m : ℕ) (ρ : G →* Matrix (Fin m) (Fin m) ℂ), P ρ ∧ IsCoef ρ f) (fin : F.Finite)
    (h : F ⊆ Algebra.adjoin ℂ X) : ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (ρ : G →* Matrix ι ι ℂ), P ρ ∧ ∀ f ∈ F, IsCoef ρ f := by
  have a {f} (m : f ∈ Algebra.adjoin ℂ X) : ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (ρ : G →* Matrix ι ι ℂ), P ρ ∧ IsCoef ρ f := by
    refine Algebra.adjoin_induction (fun f m => ?_) (fun c => ⟨_, _, _, _, one, fun _ => c, 1, by simp⟩) ?_ ?_ m
    · obtain ⟨_, ρ, h⟩ := x f m; exact ⟨_, _, _, ρ, h⟩
    · rintro _ _ - - ⟨_, _, _, _, p, a⟩ ⟨_, _, _, _, q, b⟩; exact ⟨_, _, _, _, (two p q).1, a.add b⟩
    · rintro _ _ - - ⟨_, _, _, _, p, a⟩ ⟨_, _, _, _, q, b⟩; exact ⟨_, _, _, _, (two p q).2, a.mul b⟩
  induction F, fin using Set.Finite.induction_on with
  | empty => exact ⟨_, _, _, _, one, by simp⟩
  | insert _ _ ih =>
    rw [Set.insert_subset_iff] at h
    obtain ⟨_, _, _, _, p, a⟩ := a h.1
    obtain ⟨_, _, _, _, q, b⟩ := ih h.2
    exact ⟨_, _, _, _, (two p q).1, Set.forall_mem_insert.2 ⟨by simpa using a.add .zero, fun f m => by simpa using IsCoef.zero.add (b f m)⟩⟩

end

theorem semisimple {G : Type} [Group G] {n : ℕ} (π : G →* Matrix (Fin n) (Fin n) ℂ)
    (h : ∀ i j, (fun g => π g i j) ∈ Algebra.adjoin ℂ
      {x : G → ℂ | ∃ (m : ℕ) (ρ : G →* Matrix (Fin m) (Fin m) ℂ) (a b : Fin m), IsSemisimple ρ ∧ x = fun g => ρ g a b}) : IsSemisimple π := by
  obtain ⟨ι, _, _, τ, t, c⟩ := exists_coef (fun τ => Harmonic τ) .one (fun a b => ⟨a.blocks b, a.kronecker b⟩)
    (by rintro _ ⟨m, ρ, a, b, s, rfl⟩; exact ⟨m, ρ, Semisimple.harmonic s, .entry a b⟩)
    (Set.finite_range fun (i : Fin n × Fin n) g => π g i.1 i.2) (Set.range_subset_iff.2 fun i => h i.1 i.2)
  choose w u e using fun i j => c (fun g => π g i j) ⟨(i, j), rfl⟩
  refine (Harmonic.semisimple (ρ := kron (κ := Fin n × Fin n) τ 1) (t.kronecker .one)).subquotient
    (.pi fun i => ∑ j, ∑ a, w i j a • .proj (a, i, j)) fun v => ⟨fun p => u p.2.1 p.2.2 p.1 * v p.2.2, fun g => funext fun i => ?_⟩
  simp [mulVec, dotProduct, e, Fintype.sum_prod_type (α₁ := ι), Matrix.one_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]

end GaussianFoundations.SlidingFunctions.Chevalley
end
end

-- SlidingFunctions/Systems/Chevalley/Mostow.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Chevalley
open Matrix MvPolynomial

theorem mostow {G : Type} [Group G] {n : ℕ} (ρ : G →* Matrix (Fin n) (Fin n) ℂ) (h : IsSemisimple ρ) :
    ∃ x : (Matrix (Fin n) (Fin n) ℂ)ˣ, ∀ p : MvPolynomial (Fin n × Fin n) ℂ, (∀ g, p.eval (fun i => (x.val * ρ g * x⁻¹.val) i.1 i.2) = 0) →
      ∀ g, p.eval (fun i => (x.val * ρ g * x⁻¹.val)ᴴ i.1 i.2) = 0 := by
  let ev (p : MvPolynomial (Fin n × Fin n) ℂ) (z : Matrix (Fin n) (Fin n) ℂ) := p.eval fun i => z i.1 i.2
  obtain ⟨F, sub, span⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1 (IsNoetherian.noetherian (Ideal.span {p | ∀ g, ev p (ρ g) = 0}))
  obtain ⟨ι, _, _, T, ⟨adj, bal⟩, c⟩ := exists_coef (G := Matrix (Fin n) (Fin n) ℂ)
    (fun T => (∀ z, (T z)ᴴ = T zᴴ) ∧ ∀ (S : Finset G) (g : S → _), Balanced g → Balanced fun s => T (g s)) ⟨by simp, fun _ _ _ => .one⟩
    (fun a b => ⟨⟨by simp [fromBlocks_conjTranspose, a.1, b.1], fun S g h => (a.2 S g h).blocks (b.2 S g h)⟩,
      by simp [conjTranspose_kronecker, a.1, b.1], fun S g h => (a.2 S g h).kronecker (b.2 S g h)⟩)
    (X := .range fun (i : Fin n × Fin n) z => z i.1 i.2) (by rintro _ ⟨i, rfl⟩; exact ⟨n, .id _, by simp, .entry i.1 i.2⟩)
    (F.finite_toSet.image ev) (by
      rintro _ ⟨p, -, rfl⟩
      rw [Algebra.adjoin_range_eq_range_aeval]
      exact ⟨p, funext fun z => comp_aeval_apply _ (Pi.evalAlgHom ℂ (fun _ => ℂ) z) p⟩)
  obtain ⟨S, ⟨x, y, i, b⟩, a⟩ := ((Semisimple.harmonic h).and (eventually_adjoint fun g => T (ρ g))).exists
  have j := mul_eq_one_comm.1 i
  have cancel {a b : Matrix (Fin n) (Fin n) ℂ} (h : a * b = 1) (c : Matrix (Fin n) (Fin n) ℂ) : a * (b * c) = c := by rw [← mul_assoc, h, one_mul]
  have key (g) : Ideal.span F ≤ RingHom.ker (eval fun i : Fin n × Fin n => (y * (x * ρ g * y)ᴴ * x) i.1 i.2) := Ideal.span_le.2 fun p m => by
    obtain ⟨w, u, e⟩ := c _ ⟨p, m, rfl⟩
    obtain ⟨W, mem⟩ : ∃ W : Submodule ℂ (ι → ℂ), ∀ v, v ∈ W ↔ ∀ g, w ⬝ᵥ T (ρ g * y) *ᵥ v = 0 :=
      ⟨⨅ g, LinearMap.ker (dotProductBilin ℂ ℂ w ∘ₗ (T (ρ g * y)).mulVecLin), fun _ => Submodule.mem_iInf _⟩
    specialize a (T x) (T y)
    simp only [← map_mul, adj] at a
    have := (mem _).1 (a (bal _ _ b) W (fun g v m => (mem _).2 fun k => ?_) g (T x *ᵥ u) ((mem _).2 fun k => ?_)) 1
    · exact (e _).trans (by simpa [mul_assoc] using this)
    · simpa only [mulVec_mulVec, ← T.map_mul, ρ.map_mul, mul_assoc, cancel i] using (mem v).1 m (k * g)
    · simpa only [mulVec_mulVec, ← T.map_mul, mul_assoc, i, mul_one, e] using sub m k
  refine ⟨⟨x, y, j, i⟩, fun p z g => ?_⟩
  obtain ⟨q, e⟩ : ∃ q, ∀ z, ev q z = ev p (x * z * y) :=
    ⟨bind₁ (fun i => ∑ b, (∑ a, C (x i.1 a) * X (a, b)) * C (y b i.2)) p, fun z => (aeval_bind₁ _ _ p).trans (by simp [ev, Matrix.mul_apply])⟩
  have : ev q _ = 0 := key g (span.le (Ideal.subset_span fun g => (e _).trans (z g)))
  rwa [e, mul_assoc y, cancel j, mul_assoc _ x, j, mul_one] at this

end GaussianFoundations.SlidingFunctions.Chevalley
end
end

-- Motives/Readings/Values/RareChanges.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Readings.Values
open Function Finset GaussianFoundations.Flag
variable {L : Lin} [World L] {ℓ : ℕ} {Ω Ω' S : Type}

class Power (ℓ : ℕ) (Ω : Type) : Prop where
  out : ∃ n, Nat.card Ω = ℓ ^ n

instance : Power ℓ (Fin ℓ) := ⟨1, by simp⟩
instance [h : Power ℓ Ω] [k : Power ℓ Ω'] : Power ℓ (Ω × Ω') := let ⟨a, h⟩ := h; let ⟨b, k⟩ := k; ⟨a + b, by simp [h, k, pow_add]⟩
instance [h : Power ℓ Ω] [Finite S] : Power ℓ (S → Ω) := let ⟨a, h⟩ := h; ⟨a * Nat.card S, by simp [Nat.card_fun, h, pow_mul]⟩

structure Registers (L : Lin) [World L] (ℓ : ℕ) where
  flag {Ω α : Type} : (Ω → α) → L.SubspaceFlag
  comp {Ω Ω' : Type} [Power ℓ Ω] [Power ℓ Ω'] {h : Ω' → Ω} : Uniform h → ∃ τ : Aut L, ∀ (α) (f : Ω → α), τ • flag (fun x => f (h x)) = flag f
  near : ∀ ε > 0, ∃ C, ∀ {Ω α β : Type} [Power ℓ Ω] {a b : ℕ} {g : Ω → β} {φ : β → α}, Nat.card α = ℓ ^ a → Nat.card β = ℓ ^ b →
    Uniform g → Uniform φ → d2 (flag fun x => φ (g x)) (flag g) ≤ √(b - a) + ε * √b + C

theorem metric_cotype_bound {G : Type} [AddCommGroup G] [Finite S] [Nonempty S] {z : G → L.SubspaceFlag} (move : ∀ p, ∃ τ : Aut L, ∀ q, τ • z (q + p) = z q)
    (g : S → G) {ρ : ℝ} (h : ∀ P : Finset S, d2 (z 0) (z (∑ a ∈ P, g a)) ≤ ρ) {m : ℕ} (c : m ^ 2 ≤ Nat.card S) :
    ∃ a, d2 (z 0) (z (m • g a)) ≤ 4 * ρ := by
  classical
  have := Fintype.ofFinite S
  choose τ move using move
  have pos : 0 ≤ ρ := (d2_nonneg ..).trans (h ∅)
  by_contra! far
  have key (Q : Finset S) : ∃ y c, 0 ≤ c ∧ (Q = ∅ ∨ #Q * ρ ^ 2 < m ^ 2 * c) ∧ ∀ P, Disjoint P Q → d2 y (z (∑ a ∈ P, g a)) ^ 2 + c ≤ ρ ^ 2 := by
    induction Q using Finset.induction with
    | empty => exact ⟨z 0, 0, le_rfl, .inl rfl, fun P _ => by rw [add_zero]; exact pow_le_pow_left₀ (d2_nonneg ..) (h P) 2⟩
    | insert a Q n ih =>
      obtain ⟨y, c, p, l, k⟩ := ih
      replace l : #Q * ρ ^ 2 ≤ m ^ 2 * c := l.elim (fun e => by simp [e]; positivity) le_of_lt
      have near : d2 y (z 0) ≤ ρ := le_of_sq_le_sq (le_of_add_le_of_nonneg_left (k ∅ (by simp)) p) pos
      have pow (i : ℕ) : d2 y (z (i • g a)) ≤ ρ + i * d2 y (τ (g a) • y) := by
        induction i with
        | zero => simpa
        | succ i ih => grw [← d2_aut (τ (g a)), succ_nsmul, move, d2_triangle _ y, ih, d2_comm]; push_cast; linarith
      have : 2 * ρ < m * d2 y (τ (g a) • y) := by linarith [far a, pow m, d2_triangle (z 0) y (z (m • g a)), d2_comm y (z 0)]
      refine ⟨mid y (τ (g a) • y), c + d2 y (τ (g a) • y) ^ 2 / 4, by positivity, .inr (by simp [n]; nlinarith), fun P d => ?_⟩
      rw [disjoint_insert_right] at d
      have := k (insert a P) (by simp [n, d])
      rw [sum_insert d.1, add_comm (g a), ← d2_aut (τ (g a)), move] at this
      grw [d2_comm, d2_mid_sq_le, d2_comm _ y, d2_comm (z _)]; linarith [k P d.2]
  obtain ⟨y, d, p, l, k⟩ := key univ
  replace k := le_of_add_le_of_nonneg_right (k ∅ (by simp)) (sq_nonneg _)
  exact (l.resolve_left univ_nonempty.ne_empty).not_ge (by gcongr; exact_mod_cast c.trans_eq (by simp))

theorem sqrt_le_add {x a b : ℝ} (p : 0 ≤ a) (q : 0 ≤ b) (h : x ≤ a ^ 2 + b ^ 2) : √x ≤ a + b := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩

namespace Registers
variable (V : Registers L ℓ)

theorem d2_comp [Power ℓ Ω] [Power ℓ Ω'] {h : Ω' → Ω} (u : Uniform h) {α β} (f : Ω → α) (g : Ω → β) :
    d2 (V.flag fun x => f (h x)) (V.flag fun x => g (h x)) = d2 (V.flag f) (V.flag g) :=
  let ⟨τ, e⟩ := V.comp u; by rw [← d2_aut τ, e, e]

variable [two : Fact (1 < ℓ)] {m : ℕ} {ε : ℝ}

private theorem shifted_uniform_window [Finite S] [Nonempty S] {K n : ℕ} [NeZero K]
    (s : S → ZMod K)
    (ht : Uniform fun x : S × (ZMod K → Fin ℓ) => (x.1, fun i => x.2 (i + s x.1)))
    (hw : Uniform fun (x : ZMod K → Fin ℓ) (i : Fin n) => x i.1) :
    Uniform fun (x : S × (ZMod K → Fin ℓ)) (i : Fin n) => x.2 (i.1 + s x.1) := by
  intro p
  exact (ht (fun y => p (fun i => y.2 i.1))).trans
    ((Uniform.snd (Ω' := S) (α := ZMod K → Fin ℓ) (fun y => p (fun i => y i.1))).trans (hw p))

set_option maxHeartbeats 1800000 in
theorem replace [Finite S] [DecidableEq S] [P : Power ℓ S] (o : S) (m0 : 0 < m) (c : m ^ 2 ≤ Nat.card S) (pos : 0 < ε) : ∃ C, ∀ n : ℕ,
    d2 (V.flag fun x : S × (Fin n → Fin ℓ) × (Fin n → Fin ℓ) => x.2.1)
      (V.flag fun x : S × (Fin n → Fin ℓ) × (Fin n → Fin ℓ) => if x.1 = o then x.2.2 else x.2.1) ≤ (8 / √m + ε) * √n + C := by
  have : Nonempty S := ⟨o⟩
  obtain ⟨j, size⟩ := P.out
  obtain ⟨C, near⟩ := V.near (ε / 16) (by positivity)
  refine ⟨8 * (√(j + 1) + ε / 16 * √(j + 1) + C), fun n => ?_⟩
  obtain ⟨b, lt, le⟩ : ∃ b : ℕ, n < m * b ∧ b ≤ n / m + (1 : ℝ) := ⟨n / m + 1, Nat.lt_mul_div_succ n m0, by simpa using Nat.cast_div_le⟩
  obtain ⟨K, hK⟩ := exists_eq' (a' := m * b + n)
  have : NeZero K := ⟨by lia⟩
  have inj {i k : ℕ} (e : (i : ZMod K) = k) (hi : i < K) (hk : k < K) : i = k := by rw [← ZMod.val_cast_of_lt hi, e, ZMod.val_cast_of_lt hk]
  have window {k} (l : k ≤ K) : Uniform fun (x : ZMod K → Fin ℓ) (i : Fin k) => x i.1 := .restrict fun i k e => Fin.ext (inj e (by lia) (by lia))
  let r (p : S → ZMod K) (x : S × (ZMod K → Fin ℓ)) (i : Fin n) := x.2 (i.1 + p x.1)
  have turn (p : S → ZMod K) : Uniform fun x : S × (ZMod K → Fin ℓ) => (x.1, fun i => x.2 (i + p x.1)) :=
    .equiv (.prodCongrRight fun s => (Equiv.addRight (p s)).symm.arrowCongr (.refl _))
  have w := (Uniform.equiv (.refl S)).prod (window (k := n + b) (by nlinarith))
  have wn := window (k := n) (by lia)
  have unifR (s : S → ZMod K) : Uniform (r s) :=
    shifted_uniform_window (K := K) (S := S) (ℓ := ℓ) (n := n) s (turn s) wn
  have close (P : Finset S) : d2 (V.flag (r (∑ a ∈ P, Pi.single a b))) (V.flag fun x : S × (ZMod K → Fin ℓ) => (x.1, fun i : Fin (n + b) => x.2 i.1)) ≤
      √(j + 1) + √n / √m + ε / 16 * (√(j + 1) + 2 * √n) + C := by
    let φ (x : S × (Fin (n + b) → Fin ℓ)) (i : Fin n) := x.2 ⟨i + if x.1 ∈ P then b else 0, by split_ifs <;> lia⟩
    let offset : S → ZMod K := ∑ a ∈ P, Pi.single a (b : ZMod K)
    have u := unifR offset
    have eoff : r offset = fun x => φ (x.1, fun i => x.2 i.1) := by
      ext x i
      simp [offset, r, φ]
    change d2 (V.flag (r offset)) _ ≤ _
    rw [eoff] at u ⊢
    have uu : Uniform φ := Uniform.of_comp (g := φ) w u
    refine (near (φ := φ) (a := n) (b := j + (n + b)) (by simp) (by simp [size, pow_add]) w uu).trans ?_
    have : n / m ≤ (n : ℝ) := div_le_self n.cast_nonneg (mod_cast m0)
    gcongr <;> refine sqrt_le_add (by positivity) (by positivity) ?_ <;>
      simp [div_pow, mul_pow, Real.sq_sqrt (j.cast_add_one_pos (α := ℝ)).le] <;> linarith [n.cast_nonneg (α := ℝ)]
  obtain ⟨a, l⟩ := metric_cotype_bound (z := fun p => V.flag (r p)) (fun p => (V.comp (turn p)).imp fun τ e q => by simpa [r, add_assoc] using e _ (r q))
    (Pi.single · b) (fun P => (d2_triangle ..).trans (add_le_add (close ∅) ((d2_comm ..).trans_le (close P)))) c
  have u := (Uniform.equiv (Equiv.swap a o)).prod <| (Uniform.equiv (.sumArrowEquivProdArrow ..)).comp <|
    Uniform.restrict (Ω := Fin ℓ) (e := Sum.elim (fun i : Fin n => (i.1 : ZMod K)) fun i : Fin n => ((i + m * b : ℕ) : ZMod K)) <| by
      rintro (i | i) (k | k) e <;> have := inj e (by lia) (by lia) <;> simp <;> lia
  rw [← V.d2_comp u]; convert l using 1
  · congr 2 <;> ext x i
    · simp [r]
    · by_cases e : x.1 = a <;> simp [r, Equiv.swap_apply_eq_iff, e]
  · ring

theorem exists_switch {α β A : Type} [Finite Ω] [Finite α] [Finite β] [Nonempty β] [Finite A] [Nontrivial A] [Finite S] [Finite Ω'] [Nonempty Ω'] (o : S)
    {r : Ω → α} (u : Uniform r) (c : Nat.card Ω = Nat.card (α × Ω')) (d : Nat.card α = Nat.card (β × A × S)) {E : Ω → Prop}
    (rare : pr E ≤ (Nat.card (A × S) : ℝ)⁻¹ ^ 2) : ∃ (φ : α → β) (s : Ω → S), Uniform φ ∧ (Uniform fun x => (s x, φ (r x))) ∧ ∀ x, E x → s x = o := by
  have : Nonempty S := ⟨o⟩
  obtain ⟨e, he⟩ := Uniform.fst.exists_equiv u c.symm
  have pos : 0 < (Nat.card (A × S) : ℝ)⁻¹ := inv_pos.2 (mod_cast Nat.card_pos)
  rw [← Uniform.equiv e E, sq] at rare
  obtain ⟨f, hf⟩ := exists_rare d (Classical.arbitrary _) (le_of_mul_le_mul_left ((markov_mul_pr_le_pr ..).trans rare) pos)
  have (b : β) := exists_rare (Ω' := A × Ω') (p := fun x : (A × S) × Ω' => E (e (f.symm (b, x.1), x.2))) (by simp; ring) o <| by
    refine (markov_pr_le_add_pr _ pos.le).trans ?_
    grw [prob_mono₈ (q := (· = Classical.arbitrary (A × S))) fun t h => by simpa using hf (f.symm (b, t)) h]
    rw [prob_single, ← two_mul, Nat.card_prod, Nat.cast_mul, mul_inv, ← mul_assoc]
    exact mul_le_of_le_one_left (by positivity) (mul_inv_le_one_of_le₀ (mod_cast Finite.one_lt_card) (by positivity))
  choose g hg using this
  let θ := e.symm.trans ((f.prodCongr (.refl _)).trans ((Equiv.prodAssoc ..).trans (.prodCongrRight g)))
  refine ⟨fun a => (f a).1, fun x => (θ x).2.2, Uniform.fst.comp (.equiv f), ?_, fun x h => hg _ _ (by simpa)⟩
  convert (Uniform.equiv (.prodComm ..)).comp (((Uniform.equiv (.refl β)).prod .snd).comp (.equiv θ)) using 2 with x
  obtain ⟨x, rfl⟩ := e.surjective x; simp [θ, he]

set_option maxHeartbeats 1200000 in
theorem rare (pos : 0 < ε) : ∃ δ > 0, ∃ C, ∀ {Ω α : Type} [Finite Ω] [Finite α] [Power ℓ Ω] {n : ℕ} {r r' : Ω → α}, Nat.card α = ℓ ^ n →
    Uniform r → Uniform r' → pr (fun x => r x ≠ r' x) ≤ δ → d2 (V.flag r) (V.flag r') ≤ ε * √n + C := by
  obtain ⟨m, small : 8 / √m ≤ _, m0⟩ := (((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop 8).eventually_le_const
    (u := ε / 8) (by positivity) |>.and (Filter.eventually_gt_atTop 0)).exists
  let S := Fin (m ^ 2) → Fin ℓ
  have := Fin.nontrivial_iff_two_le.2 two.out
  obtain ⟨C, replace⟩ := V.replace (ε := ε / 8) (0 : S) m0 (by simpa [S] using (Nat.lt_pow_self two.out).le) (by positivity)
  obtain ⟨D, near⟩ := V.near (ε / 4) (by positivity)
  refine ⟨(Nat.card (Fin ℓ × S) : ℝ)⁻¹ ^ 2, pow_pos (inv_pos.2 (mod_cast Nat.card_pos)) 2, 2 * (√(m ^ 2 + 1 : ℕ) + D + |C|),
    fun {Ω α} _ _ P n r r' c u u' h => ?_⟩
  suffices ∃ (k : ℕ) (φ : α → Fin k → Fin ℓ), n ≤ k + (m ^ 2 + 1) ∧ Uniform φ ∧
      d2 (V.flag fun x => φ (r x)) (V.flag fun x => φ (r' x)) ≤ 2 * ((ε / 8 + ε / 8) * √n + |C|) by
    obtain ⟨k, φ, l, v, h⟩ := this
    have : √(n - k) ≤ √(m ^ 2 + 1 : ℕ) := Real.sqrt_le_sqrt (sub_le_iff_le_add'.2 (mod_cast l))
    grw [d2_triangle _ (V.flag fun x => φ (r' x)), d2_triangle _ (V.flag fun x => φ (r x)), h, d2_comm,
      near (a := k) (by simp) c u v, near (a := k) (by simp) c u' v]; linarith
  obtain l | l := le_total n (m ^ 2 + 1)
  · have : Nonempty α := (Nat.card_pos_iff.1 (c ▸ Nat.pos_of_neZero _)).1
    exact ⟨0, fun _ => 0, by lia, .of_fibre (by simp [eq_iff_true_of_subsingleton]), by rw [d2_self]; positivity⟩
  obtain ⟨k, e⟩ := exists_add_of_le l
  obtain ⟨w, size⟩ := P.out
  obtain ⟨f, rfl⟩ := exists_add_of_le ((Nat.pow_le_pow_iff_right two.out).1 (c ▸ size ▸ Nat.card_le_card_of_surjective r u.surjective))
  obtain ⟨φ, s, v, i, z⟩ := exists_switch (Ω' := Fin f → Fin ℓ) (β := Fin k → Fin ℓ) (0 : S) u (by simp [size, c, pow_add]) (by simp [c, e, S]; ring) h
  have i' : Uniform fun x => (s x, φ (r' x)) := .of_fibre fun ⟨t, a⟩ => by
    let F (r : Ω → α) t := pr fun x => φ (r x) = a ∧ s x = t
    have off t (n : t ≠ 0) : F r' t = F r t := prob_congr₈ fun x => and_congr_left fun e => by rw [not_not.1 (mt (z x) (e ▸ n))]
    have sum : ∑ t, (F r' t - F r t) = 0 := by simp only [F, sum_sub_distrib, sum_prob_fiber, (v.comp u).fibre, (v.comp u').fibre, sub_self]
    rw [Fintype.sum_eq_single 0 fun t n => sub_eq_zero.2 (off t n), sub_eq_zero] at sum
    rw [← i.fibre (t, a)]; simp only [Prod.mk.injEq, and_comm (a := s _ = t)]
    obtain rfl | n := eq_or_ne t 0; exacts [sum, off t n]
  have half {r : Ω → Fin k → Fin ℓ} (i : Uniform fun x => (s x, r x)) : d2 (V.flag fun x : Ω × (Fin k → Fin ℓ) => r x.1)
      (V.flag fun x : Ω × (Fin k → Fin ℓ) => if s x.1 = 0 then x.2 else r x.1) ≤ (ε / 8 + ε / 8) * √n + |C| :=
    ((V.d2_comp ((Uniform.equiv (.prodAssoc ..)).comp (i.prod (.equiv (.refl _)))) ..).trans_le (replace k)).trans (by gcongr; exacts [by lia, le_abs_self C])
  refine ⟨k, φ, by lia, v, ?_⟩
  rw [← V.d2_comp (Uniform.fst (Ω' := Fin k → Fin ℓ)), two_mul]
  refine (d2_triangle ..).trans (add_le_add (half i) (.trans (le_of_eq ?_) (half i')))
  rw [d2_comm]; congr 2; funext x; split_ifs with n; exacts [rfl, by rw [not_not.1 (mt (z _) n)]]

theorem usually (pos : 0 < ε) : ∃ δ > 0, ∃ C, ∀ {Ω α β : Type} [Finite Ω] [Nonempty Ω] [Finite α] [Finite β] [Power ℓ Ω] {a b : ℕ} {r : Ω → α} {r' : Ω → β} {E : Ω → Prop},
    Nat.card α = ℓ ^ a → Nat.card β = ℓ ^ b → Uniform r → Uniform r' → pr E ≤ δ → (∀ x y, ¬E x → ¬E y → r' x = r' y → r x = r y) →
    d2 (V.flag r) (V.flag r') ≤ √(b - a) + ε * √b + C := by
  obtain ⟨δ, p, C, rare⟩ := V.rare (half_pos pos)
  obtain ⟨D, near⟩ := V.near _ (half_pos pos)
  refine ⟨min (δ / 2) 3⁻¹, by positivity, C + D, fun {Ω α β} _ _ _ _ _ a b r r' E c d u u' small h => ?_⟩
  have : Nonempty α := .map r ‹_›
  have := Fintype.ofFinite β
  obtain ⟨φ, e⟩ := (factorsThrough_iff (f := fun x : {x // ¬E x} => r' x) fun x => r x).1 fun x y => h x y x.2 y.2
  obtain ⟨s, t⟩ := le_min_iff.1 ((prob_mono₈ (p := fun x => r x ≠ φ (r' x)) fun x n => by_contra fun k => n (congrFun e ⟨x, k⟩)).trans small)
  have l : a ≤ b := not_lt.1 fun l => by
    have k := (prob_mono₈ (p := fun x => r x = φ (r' x)) fun x e => ⟨_, e⟩).trans (prob_exists_le_sum fun y x => r x = φ y)
    have : (Nat.card β : ℝ) / Nat.card α ≤ 1 / 2 := (div_le_div_iff₀ (mod_cast Nat.card_pos) two_pos).2 <| by
      rw [c, d, one_mul]; exact_mod_cast (Nat.mul_le_mul_left _ two.out).trans (Nat.pow_le_pow_right two.out.le l)
    simp [u.fibre, ← div_eq_mul_inv] at k this; rw [prob_not₄] at t; linarith
  obtain ⟨f⟩ := (Finite.card_eq (α := β) (β := α × (Fin (b - a) → Fin ℓ))).1 (by rw [d]; simp [c, ← pow_add, l])
  obtain ⟨ψ, v, k⟩ := exists_uniform u u' (Uniform.fst.comp (.equiv f)) φ
  have : √a ≤ √b := by gcongr
  grw [d2_triangle _ (V.flag fun x => ψ (r' x)), rare c u (v.comp u') (by linarith), near c d u' v, this]; linarith

end Registers
end GaussianFoundations.Motives.Readings.Values
end
end

-- Motives/Readings/Values/DigitLists.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Readings.Values
open Set Function GaussianFoundations.Flag MeasureTheory
variable {L : Lin} [World L] {I A Ω α β : Type} [Fintype A] [Nontrivial A] [MeasurableSpace A] [MeasurableSingletonClass A]
  {π π' : (I → A) → Ω} {k : (I → A) → α} {n ℓ : ℕ} {γ : Gate I A} {T : Finset I} {ε : ℝ}

structure Samples (π : (I → A) → Ω) : Prop where
  finitary : Finitary π
  pr (p : Ω → Prop) : unif.real {x | p (π x)} = pr p

namespace Samples

theorem of_reads [Finite Ω] (h : Reads π n) (c : Nat.card Ω = Fintype.card A ^ n) : Samples π := ⟨h.finitary, fun p => by
  classical
  have := Fintype.ofFinite Ω
  rw [← integral_indicator_one (h.finitary.map p).measurableSet]
  refine .trans (by simp [indicator_apply]) ((h.finitary.integral_eq (fun _ => Finset.mem_univ _) fun a => if p a then 1 else 0).trans ?_)
  simp only [h.law c, prob_eq_expect₃, ← Finset.mul_sum, Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_eq_nat_card (α := Ω), c]
  simp [inv_mul_eq_div]⟩

theorem digits (T : Finset I) : Samples (T.restrict : (I → A) → _) := of_reads (.digits T) (by simp [Nat.card_fun])

omit [Nontrivial A] [MeasurableSingletonClass A] in
theorem comp (h : Samples π) {f : Ω → α} (u : Uniform f) : Samples fun x => f (π x) := ⟨h.finitary.map f, fun p => (h.pr (p <| f ·)).trans (u p)⟩

omit [Nontrivial A] [MeasurableSingletonClass A] in
theorem reads (h : Samples π) (c : Nat.card Ω = Fintype.card A ^ n) : Reads π n := ⟨h.finitary, fun x => by simp [h.pr (· = π x), c]⟩

theorem exists_gate_comp_eq_of_samples (h : Samples π) (k : Samples π') : ∃ γ : Gate I A, ∀ x, π (γ.1 x) = π' x :=
  let ⟨_, d⟩ := h.finitary.pair k.finitary
  (Motives.exists_gate_of_law_eq (dependsOn_map d Prod.fst) (dependsOn_map d Prod.snd) fun a => (h.pr (· = a)).trans (k.pr (· = a)).symm).imp fun _ => And.right

theorem integral [Fintype Ω] (h : Samples π) (F : Ω → ℝ) : ∫ x, F (π x) ∂unif = Finset.univ.expect F := by
  simp [h.finitary.integral_eq fun _ => Finset.mem_univ _, fun a => h.pr (· = a), Finset.expect_eq_sum_div_card, Finset.sum_div, inv_mul_eq_div]

end Samples

theorem exists_samples [Infinite I] (c : Nat.card Ω = Fintype.card A ^ n) (T : Finset I) : ∃ π : (I → A) → Ω, Samples π ∧ DependsOn π (↑T)ᶜ := by
  obtain ⟨S, l, rfl⟩ := T.finite_toSet.infinite_compl.exists_subset_card_eq n
  have : Finite Ω := Nat.finite_of_card_ne_zero (by simp [c])
  obtain ⟨e⟩ := (Finite.card_eq (α := S → A) (β := Ω)).1 (by simp [c, Nat.card_fun])
  exact ⟨_, (Samples.digits S).comp (.equiv e), (dependsOn_map (dependsOn_digits S) e).mono l⟩

theorem exists_register (h : Reads k n) (d : DependsOn k T) : ∃ r : (T → A) → Fin n → A, Uniform r ∧ ∀ x y, k x = k y ↔ r (T.restrict x) = r (T.restrict y) := by
  have := h.finitary.finite_range.to_subtype
  obtain ⟨e⟩ := (Finite.card_eq (β := Fin n → A)).1 (h.card_range.trans (by simp))
  obtain ⟨r, q⟩ := (factorsThrough_iff (f := T.restrict) fun x => e ⟨k x, x, rfl⟩).1 fun x y h => by simp [d (restrict_eq_iff_eqOn.1 h)]
  have key x y : r (T.restrict x) = r (T.restrict y) ↔ k x = k y := by simp [show ∀ x, r (T.restrict x) = e ⟨k x, x, rfl⟩ from congrFun q.symm]; exact Subtype.ext_iff
  exact ⟨r, fun p => ((Samples.digits T).pr _).symm.trans ((Samples.of_reads (h.congr key) (by simp)).pr p), fun x y => (key x y).symm⟩

variable (L I A) in
structure Lists where
  gate : Gate I A →* Aut L
  value : Finset I → L.SubspaceFlag
  same {γ : Gate I A} {S T : Finset I} : (∀ x y, EqOn x y S ↔ EqOn (γ.1 x) (γ.1 y) T) → gate γ • value S = value T
  near : ∀ ε > 0, ∃ C, ∀ S T : Finset I, S ⊆ T → d2 (value S) (value T) ≤ √(T.card - S.card) + ε * √T.card + C

namespace Lists
variable (V : Lists L I A)

section
omit [Fintype A] [Nontrivial A] [MeasurableSpace A] [MeasurableSingletonClass A]

open Classical in
def flag (k : (I → A) → α) : L.SubspaceFlag :=
  if h : ∃ p : Gate I A × Finset I, ∀ x y, k x = k y ↔ EqOn (p.1.1 x) (p.1.1 y) p.2 then V.gate h.choose.1⁻¹ • V.value h.choose.2 else 0

theorem flag_eq (e : ∀ x y, k x = k y ↔ EqOn (γ.1 x) (γ.1 y) T) : V.flag k = V.gate γ⁻¹ • V.value T := by
  have h : ∃ p : Gate I A × Finset I, ∀ x y, k x = k y ↔ EqOn (p.1.1 x) (p.1.1 y) p.2 := ⟨(γ, T), e⟩
  have q := h.choose_spec
  rw [flag, dite_eq_left h]; generalize h.choose = p at q
  rw [← V.same (γ := γ * p.1⁻¹) (S := p.2) (T := T) (by simp [← e]; simp [q])]; simp [mul_smul]

theorem gate_smul_flag_comp (γ : Gate I A) (k : (I → A) → α) : V.gate γ • V.flag (fun x => k (γ.1 x)) = V.flag k := by
  by_cases h : ∃ p : Gate I A × Finset I, ∀ x y, k x = k y ↔ EqOn (p.1.1 x) (p.1.1 y) p.2
  · obtain ⟨p, e⟩ := h; rw [V.flag_eq e, V.flag_eq (γ := p.1 * γ) fun _ _ => e _ _]; simp [mul_smul]
  · rw [flag, flag, dite_eq_right h, dite_eq_right fun ⟨p, e⟩ => h ⟨(p.1 * γ⁻¹, p.2), by simp [← e]⟩, aut_zero]

end
variable [Infinite I]

theorem exists_registers : ∃ R : Registers L (Fintype.card A), ∀ {Ω α β : Type} {π : (I → A) → Ω} (f : Ω → α) (g : Ω → β), Samples π →
    d2 (V.flag fun x => f (π x)) (V.flag fun x => g (π x)) = d2 (R.flag f) (R.flag g) := by
  classical
  have ex Ω [P : Power (Fintype.card A) Ω] : ∃ π : (I → A) → Ω, Samples π := (exists_samples P.out.choose_spec ∅).imp fun _ => And.left
  refine ⟨⟨fun {Ω _} f => if h : ∃ π : (I → A) → Ω, Samples π then V.flag fun x => f (h.choose x) else 0, fun {Ω Ω' _ _ h} u => ?_,
    fun ε p => (V.near ε p).imp fun C near Ω α β _ a b g φ c d u v => ?_⟩, fun {Ω α β π} f g h => ?_⟩
  · obtain ⟨γ, e⟩ := (ex Ω).choose_spec.exists_gate_comp_eq_of_samples ((ex Ω').choose_spec.comp u)
    exact ⟨V.gate γ, fun α f => by simpa only [ex, dite_true, e] using V.gate_smul_flag_comp γ fun x => f ((ex Ω).choose x)⟩
  · have s := (ex Ω).choose_spec.comp u
    obtain ⟨γ, S, T, l, rfl, rfl, e⟩ := ((s.comp v).reads c).exists_nested (s.reads d) fun _ _ => congrArg φ
    simp only [ex, dite_true]; rw [V.flag_eq fun x y => (e x y).1, V.flag_eq fun x y => (e x y).2, d2_aut]; exact near S T l
  · have k : ∃ π : (I → A) → Ω, Samples π := ⟨π, h⟩
    obtain ⟨γ, e⟩ := h.exists_gate_comp_eq_of_samples k.choose_spec
    rw [← V.gate_smul_flag_comp γ fun x => f (π x), ← V.gate_smul_flag_comp γ fun x => g (π x), d2_aut]; simp only [k, dite_true, e]

theorem usually (pos : 0 < ε) : ∃ δ > 0, ∃ C, ∀ {α β : Type} {a b : ℕ} {k : (I → A) → α} {k' : (I → A) → β} {E : (I → A) → Prop},
    Reads k a → Reads k' b → Finitary E → unif.real {x | E x} ≤ δ → (∀ x y, ¬E x → ¬E y → k' x = k' y → k x = k y) →
    d2 (V.flag k) (V.flag k') ≤ √(b - a) + ε * √b + C := by
  classical
  have : Fact (1 < Fintype.card A) := ⟨Fintype.one_lt_card⟩
  have : Power (Fintype.card A) A := ⟨1, by simp⟩
  obtain ⟨R, eq⟩ := V.exists_registers
  obtain ⟨δ, p, C, h⟩ := R.usually pos
  refine ⟨δ, p, C, fun {α β a b k k' E} u u' f small det => ?_⟩
  obtain ⟨T, d⟩ := (u.finitary.pair u'.finitary).pair f
  obtain ⟨r, u, e⟩ := exists_register u (dependsOn_map d (·.1.1))
  obtain ⟨r', u', e'⟩ := exists_register u' (dependsOn_map d (·.1.2))
  obtain ⟨E, rfl⟩ := (factorsThrough_iff (f := T.restrict) E).1 fun x y h => dependsOn_map d (·.2) (restrict_eq_iff_eqOn.1 h)
  have congr {α β : Type} {k : (I → A) → α} {k' : _ → β} (e : ∀ x y, k x = k y ↔ k' x = k' y) : V.flag k = V.flag k' := by simp only [flag, e]
  rw [congr e, congr e', eq r r' (.digits T)]
  exact h (by simp) (by simp) u u' (((Samples.digits T).pr E).ge.trans small) fun x y => by
    simpa only [e, e', comp_apply, restrict_update] using det (updateFinset (Classical.arbitrary _) T x) (updateFinset (Classical.arbitrary _) T y)

end Lists
end GaussianFoundations.Motives.Readings.Values
end
end

-- Motives/Readings/Values/Digits.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Readings.Values
open Set Function Equiv
variable {ℓ : ℕ}

theorem exists_powers (two : 1 < ℓ) {δ : ℝ} (pos : 0 < δ) (n : ℕ) : ∃ N ≥ n, ∃ c, ℓ ^ c ≤ 2 ^ N ∧ 1 - (ℓ : ℝ) ^ c / 2 ^ N ≤ δ := by
  have near (θ : ℝ) : ∃ k > (0 : ℕ), ∃ N : ℤ, k * θ ≤ N ∧ N ≤ k * θ + δ := by
    obtain ⟨m, l⟩ := exists_nat_one_div_lt (lt_min pos one_pos)
    obtain ⟨k, p, -, h⟩ := Real.exists_nat_abs_mul_sub_round_le θ m.succ_pos
    replace h := h.trans (l.le.trans' (by gcongr; simp))
    generalize round (k * θ) = N at h; rw [le_min_iff, abs_le, abs_le] at h
    obtain l | l := le_or_gt (k * θ) N
    · exact ⟨k, p, N, l, by linarith⟩
    rw [← sub_pos] at l
    have a := (le_div_iff₀ l).1 (Nat.floor_le (one_div_pos.2 l).le)
    have b := (div_lt_iff₀ l).1 (Nat.lt_floor_add_one (1 / (k * θ - N)))
    exact ⟨⌊1 / (k * θ - N)⌋₊ * k, mul_pos (Nat.floor_pos.2 ((one_le_div l).2 h.2.2)) p, ⌊1 / (k * θ - N)⌋₊ * N + 1, by push_cast; constructor <;> linarith⟩
  obtain ⟨k, p, N, a, b⟩ := near (n * Real.logb 2 ℓ)
  have one : 1 ≤ Real.logb 2 ℓ := (Real.le_logb_iff_rpow_le one_lt_two (by positivity)).2 (mod_cast two)
  have big : (n : ℝ) ≤ N := by grw [← a, ← one, ← Nat.one_le_cast.2 p]; simp
  lift N to ℕ using mod_cast big.trans' n.cast_nonneg
  have e : (ℓ : ℝ) ^ (k * n) / 2 ^ N = 2 ^ (k * (n * Real.logb 2 ℓ) - N) := by
    rw [Real.rpow_sub two_pos, ← mul_assoc, ← Nat.cast_mul, ← Real.logb_pow, Real.rpow_logb two_pos (by simp) (by positivity), Real.rpow_natCast]
  push_cast at a b
  refine ⟨N, mod_cast big, k * n, mod_cast (div_le_one (α := ℝ) (by positivity)).1 (e.trans_le (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith))), ?_⟩
  grw [e, Real.rpow_def_of_pos two_pos, ← Real.add_one_le_exp]; nlinarith [Real.log_two_lt_d9]

def block {I : Type} (site : ℕ × ℕ ↪ I) (N : ℕ) (T : Finset ℕ) : Finset I := (T ×ˢ .range N).map site

theorem exists_stage {I : Type} [NeZero ℓ] (site : ℕ × ℕ ↪ I) (U : Finset ℕ) {N c : ℕ} (le : ℓ ^ c ≤ 2 ^ N) :
    ∃ (G : Gate ℕ (Fin ℓ) → Gate I Bool) (E : (I → Bool) → Prop), (∀ γ δ, GateOn U γ.1 → GateOn U δ.1 → G (γ * δ) = G γ * G δ) ∧
      Finitary E ∧ unif.real {x | E x} ≤ U.card * (1 - ℓ ^ c / 2 ^ N) ∧ ∀ γ, GateOn U γ.1 → ∀ S ⊆ U, ∀ T ⊆ U,
      (∀ x y, EqOn x y S ↔ EqOn (γ.1 x) (γ.1 y) T) → ∀ x y, ¬E x → ¬E y → (EqOn x y (block site N S) ↔ EqOn ((G γ).1 x) ((G γ).1 y) (block site N T)) := by
  classical
  obtain ⟨code⟩ := Embedding.nonempty_of_card_le (α := Fin c → Fin ℓ) (β := Fin N → Bool) (by simpa)
  let π (x : I → Bool) (i : U) (j : Fin N) := x (site (i, j))
  have eqOn {T} (l : T ⊆ U) x y : EqOn x y (block site N T) ↔ ∀ i : U, i.1 ∈ T → π x i = π y i := by
    simp only [EqOn, Finset.mem_coe, block, Finset.forall_mem_map]; simp [π, funext_iff, Fin.forall_iff]; grind
  obtain ⟨e, he⟩ : ∃ e : (block site N U → Bool) ≃ (U → Fin N → Bool), ∀ x, e (Finset.restrict _ x) = π x := by
    refine ⟨.ofBijective (fun z i j => z ⟨site (i, j), by simp [block]⟩) (Injective.bijective_of_nat_card_le (fun a b h => funext fun ⟨s, m⟩ => ?_)
      (by rw [Nat.card_fun, Nat.card_fun, Nat.card_fun, Nat.card_eq_finsetCard (block ..)]; simp [block, pow_mul'])), fun _ => rfl⟩
    obtain ⟨p, k, rfl⟩ := Finset.mem_map.1 m; simp at k; exact congrFun₂ h ⟨_, k.1⟩ ⟨_, k.2⟩
  let codes : (Fin c → U → Fin ℓ) ↪ (U → Fin N → Bool) := ⟨fun z i => code (z · i), fun _ _ h => funext₂ fun j i => congrFun (code.injective (congrFun h i)) j⟩
  let Φ : Perm (U → Fin ℓ) →* Gate I Bool := (Gate.ofPerm _).comp <|
    (Perm.viaEmbeddingHom (codes.trans e.symm.toEmbedding)).comp (.mk' (fun σ => piCongrRight fun _ => σ) fun _ _ => rfl)
  have act σ {x z} (h : codes z = π x) : π ((Φ σ).1 x) = codes fun j => σ (z j) := by
    rw [← he, ← e.symm_apply_eq] at h; rw [← he, ← e.eq_symm_apply]
    exact (Gate.restrict_ofPerm ..).trans (h ▸ Perm.viaEmbedding_apply _ (codes.trans e.symm.toEmbedding) z)
  have inj : Injective (Gate.ofPerm (A := Fin ℓ) U) := fun σ τ h => Equiv.ext fun z => by simpa using congrArg (fun γ => U.restrict (γ.1 (updateFinset 0 U z))) h
  have s : Samples π := by simpa only [he] using (Samples.digits _).comp (.equiv e)
  refine ⟨extend (Gate.ofPerm U) Φ 1, fun x => ∃ i, π x i ∉ range code, fun γ δ h k => ?_, s.finitary.map (∃ i, · i ∉ range code), ?_, fun γ h S l T l' same x y a b => ?_⟩
  · obtain ⟨σ, rfl⟩ := h.exists_perm; obtain ⟨τ, rfl⟩ := k.exists_perm
    simp only [← map_mul, inj.extend_apply]
  · refine (s.pr (∃ i, · i ∉ range code)).trans_le ((prob_exists_le_sum _).trans_eq ?_)
    refine (Finset.sum_eq_card_nsmul (b := (1 - ℓ ^ c / 2 ^ N : ℝ)) fun i _ => ?_).trans (by simp)
    refine (Uniform.fst.comp (.equiv (funSplitAt i _)) (· ∉ range code)).trans ?_
    rw [prob_not₄, pr, Nat.card_range_of_injective code.injective]; simp
  obtain ⟨σ, rfl⟩ := h.exists_perm
  have valid {x} (h : ¬∃ i, π x i ∉ range code) : ∃ z : Fin c → ℕ → Fin ℓ, codes (fun j => U.restrict (z j)) = π x := by
    push Not at h; choose z h using h
    exact ⟨fun j => updateFinset 0 U (z · j), by simp only [restrict_update]; exact funext h⟩
  obtain ⟨u, a⟩ := valid a; obtain ⟨v, b⟩ := valid b
  have cols {T} (l : T ⊆ U) (u v : Fin c → ℕ → Fin ℓ) :
      (∀ i : U, i.1 ∈ T → codes (fun j => U.restrict (u j)) i = codes (fun j => U.restrict (v j)) i) ↔ ∀ j, EqOn (u j) (v j) T :=
    ⟨fun h j i m => congrFun (code.injective (h ⟨i, l m⟩ m)) j, fun h i m => congrArg code (funext (h · m))⟩
  rw [eqOn l, eqOn l', inj.extend_apply, act σ a, act σ b, ← a, ← b]; simp only [← Gate.restrict_ofPerm]
  rw [cols l, cols l']; simp only [same]

end GaussianFoundations.Motives.Readings.Values
end
end

-- SlidingFunctions/SatoTate/Zariski.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.SatoTate
open Set Module
open Matrix hiding mul_inv_rev
variable {V W X Y A : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [AddCommGroup X] [Module ℂ X]
  [AddCommGroup Y] [Module ℂ Y] [Ring A] [Algebra ℂ A] [FiniteDimensional ℂ A] {F G : V → W} {f : V → ℂ} {s : Set V} {x : V}

theorem dual_mem (L : Dual ℂ V) : ⇑L ∈ polynomials V := Algebra.subset_adjoin ⟨L, rfl⟩

theorem polynomials.induction {motive : ∀ f, f ∈ polynomials V → Prop} (dual : ∀ L : Dual ℂ V, motive L (dual_mem L))
    (const : ∀ c, motive (fun _ => c) (Subalgebra.algebraMap_mem _ c))
    (add : ∀ f g a b, motive f a → motive g b → motive (f + g) (add_mem a b))
    (mul : ∀ f g a b, motive f a → motive g b → motive (f * g) (mul_mem a b)) {f} (h : f ∈ polynomials V) : motive f h :=
  Algebra.adjoin_induction (p := motive) (by rintro _ ⟨L, rfl⟩; exact dual L) const add mul h

def IsPoly (F : V → W) : Prop := ∀ L : Dual ℂ W, (fun x => L (F x)) ∈ polynomials V

namespace IsPoly

theorem pull (h : IsPoly F) {f} (m : f ∈ polynomials W) : (fun x => f (F x)) ∈ polynomials V := by
  induction m using polynomials.induction with
  | dual L => exact h L
  | const c => exact Subalgebra.algebraMap_mem _ c
  | add _ _ _ _ a b => exact add_mem a b
  | mul _ _ _ _ a b => exact mul_mem a b

theorem linear (L : V →ₗ[ℂ] W) : IsPoly L := fun M => dual_mem (M ∘ₗ L)
theorem mem (h : IsPoly f) : f ∈ polynomials V := h .id
theorem of_mem (h : f ∈ polynomials V) : IsPoly f := fun L => by
  convert Subalgebra.smul_mem _ h (L 1) using 2 with x
  simpa [mul_comm] using L.map_smul (f x) 1

protected theorem id : IsPoly fun x : V => x := linear .id
theorem const (c : W) : IsPoly fun _ : V => c := fun L => Subalgebra.algebraMap_mem _ (L c)
theorem comp {G : W → X} (b : IsPoly G) (a : IsPoly F) : IsPoly fun x => G (F x) := fun L => a.pull (b L)
theorem add (a : IsPoly F) (b : IsPoly G) : IsPoly fun x => F x + G x := fun L => by
  simp only [map_add]; exact add_mem (a L) (b L)
theorem smul (a : IsPoly f) (b : IsPoly F) : IsPoly fun x => f x • F x := fun L => by
  simp only [map_smul]; exact mul_mem a.mem (b L)
theorem sub (a : IsPoly F) (b : IsPoly G) : IsPoly fun x => F x - G x := fun L => by
  simp only [map_sub]; exact sub_mem (a L) (b L)
theorem sum {ι : Type*} (s : Finset ι) {F : ι → V → W} (h : ∀ i, IsPoly (F i)) : IsPoly fun x => ∑ i ∈ s, F i x := fun L => by
  simpa [Finset.sum_fn] using sum_mem (t := s) fun i _ => h i L
theorem prod {ι : Type*} (s : Finset ι) {F : ι → V → ℂ} (h : ∀ i, IsPoly (F i)) : IsPoly fun x => ∏ i ∈ s, F i x :=
  of_mem <| by simpa [Finset.prod_fn] using prod_mem (t := s) fun i _ => (h i).mem
theorem fst {F : V → W × X} (a : IsPoly F) : IsPoly fun x => (F x).1 := (linear (.fst ..)).comp a
theorem snd {F : V → W × X} (a : IsPoly F) : IsPoly fun x => (F x).2 := (linear (.snd ..)).comp a
theorem prodMk {G : V → X} (a : IsPoly F) (b : IsPoly G) : IsPoly fun x => (F x, G x) := by
  simpa using ((linear (.inl ℂ W X)).comp a).add ((linear (.inr ..)).comp b)

theorem bilinear [FiniteDimensional ℂ W] (B : W →ₗ[ℂ] X →ₗ[ℂ] Y) {G : V → X} (a : IsPoly F) (b : IsPoly G) : IsPoly fun x => B (F x) (G x) := by
  let e := finBasis ℂ W
  convert sum .univ fun i => ((linear (e.coord i)).comp a).smul ((linear (B (e i))).comp b) using 2 with x
  conv_lhs => rw [← e.sum_repr (F x)]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Basis.coord_apply]

theorem mul {F G : V → A} (a : IsPoly F) (b : IsPoly G) : IsPoly fun x => F x * G x := bilinear (.mul ℂ A) a b
theorem pow {F : V → A} (n : ℕ) (a : IsPoly F) : IsPoly fun x => F x ^ n := by
  induction n with
  | zero => simpa only [pow_zero] using (IsPoly.const (V := V) (1 : A))
  | succ n ih => simpa only [pow_succ] using ih.mul a

variable {l m n : Type*} [Fintype m]

theorem entry {F : V → Matrix l n ℂ} (a : IsPoly F) (i j) : IsPoly fun x => F x i j := (linear (entryLinearMap ℂ ℂ i j)).comp a
theorem of_entries [Fintype n] {F : V → Matrix m n ℂ} (a : ∀ i j, IsPoly fun x => F x i j) : IsPoly F := by
  classical
  convert sum .univ fun i => sum .univ fun j => (a i j).smul (const (single i j (1 : ℂ))) using 2 with x
  simpa using (F x).matrix_eq_sum_single
theorem matMul [Finite l] {F : V → Matrix l m ℂ} {G : V → Matrix m n ℂ} (a : IsPoly F) (b : IsPoly G) : IsPoly fun x => F x * G x :=
  bilinear (mulLinearMap ℂ) a b
theorem trace {F : V → Matrix m m ℂ} (a : IsPoly F) : IsPoly fun x => (F x).trace := (linear (traceLinearMap m ℂ ℂ)).comp a
theorem det [DecidableEq m] {F : V → Matrix m m ℂ} (a : IsPoly F) : IsPoly fun x => (F x).det := by
  simp only [det_apply']
  exact sum _ fun _ => (const _).mul (prod _ fun _ => a.entry _ _)
theorem adjugate [DecidableEq m] {F : V → Matrix m m ℂ} (a : IsPoly F) : IsPoly fun x => (F x).adjugate := by
  refine of_entries fun i j => ?_
  simp only [adjugate_apply]
  refine det (of_entries fun p q => ?_)
  by_cases h : p = j <;> simp [updateRow_apply, h, const, a.entry]

end IsPoly

theorem subset_zariski (h : x ∈ s) : x ∈ zariski s := fun _ _ z => z x h

theorem zariski.map (h : x ∈ zariski s) {t : Set W} (F : V → W) (m : ∀ y ∈ s, F y ∈ zariski t) (a : IsPoly F) : F x ∈ zariski t :=
  fun f p z => h _ (a.pull p) fun y i => m y i f p z

theorem zariski.trans (h : x ∈ zariski s) {t : Set V} (m : s ⊆ zariski t) : x ∈ zariski t := zariski.map h (fun x => x) m IsPoly.id

theorem zariski_mono {t : Set V} (m : s ⊆ t) : zariski s ⊆ zariski t := fun _ h => zariski.trans h fun _ i => subset_zariski (m i)

theorem zariski.eq (h : x ∈ zariski s) (F G : V → W) (e : ∀ y ∈ s, F y = G y) (a : IsPoly F) (b : IsPoly G) :
    F x = G x :=
  sub_eq_zero.1 <| (forall_dual_apply_eq_zero_iff ℂ _).1 fun L => h _ (a.sub b L) fun y i => by simp [e y i]

theorem zariski.mem (h : x ∈ zariski s) (F : V → W) {U : Submodule ℂ W} (m : ∀ y ∈ s, F y ∈ U) (a : IsPoly F) : F x ∈ U := by
  simpa using zariski.eq h (fun y => U.mkQ (F y)) (fun _ => 0) (by simpa) ((IsPoly.linear _).comp a) (.const 0)

theorem polynomials.continuous [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V] [T2Space V] [FiniteDimensional ℂ V]
    (h : f ∈ polynomials V) : Continuous f :=
  polynomials.induction (motive := fun f _ => Continuous f) (·.continuous_of_finiteDimensional) (fun _ => continuous_const)
    (fun _ _ _ _ => .add) (fun _ _ _ _ => .mul) h

theorem isClosed_zariski [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V] [T2Space V] [FiniteDimensional ℂ V] :
    IsClosed (zariski s) := by
  simp only [zariski, ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun p => isClosed_iInter fun _ => isClosed_eq (polynomials.continuous p) continuous_const

instance [FiniteDimensional ℂ V] : IsNoetherianRing (polynomials V) := by
  refine isNoetherianRing_of_fg (Subalgebra.fg_def.2 ?_)
  obtain ⟨t, f, e⟩ := Submodule.fg_def.1 (Submodule.fg_range (LinearMap.ltoFun ℂ V ℂ ℂ))
  exact ⟨t, f, by rw [← Algebra.adjoin_span, e]; rfl⟩

theorem exists_minimal [FiniteDimensional ℂ V] {ι : Type*} [Nonempty ι] (s : ι → Set V) : ∃ i, ∀ j, s j ⊆ s i → s i ⊆ zariski (s j) := by
  let I (i) : Ideal (polynomials V) := ⨅ y ∈ s i, RingHom.ker ((Pi.evalAlgHom ℂ _ y).comp (polynomials V).val)
  have e (i f) : f ∈ I i ↔ ∀ y ∈ s i, f.1 y = 0 := by simp [I]
  obtain ⟨_, ⟨i, rfl⟩, h⟩ := wellFounded_gt.has_min _ (range_nonempty I)
  refine ⟨i, fun j l x m f p z => (e i ⟨f, p⟩).1 ?_ x m⟩
  rw [eq_of_le_of_not_lt (fun f z => (e j f).2 fun y m => (e i f).1 z y (l m)) (h _ ⟨j, rfl⟩)]
  exact (e ..).2 z

def envelope (M : Submonoid A) : Submonoid A where
  carrier := zariski M
  one_mem' := subset_zariski M.one_mem
  mul_mem' {_ y} a b := zariski.map a (· * y) (fun x m => zariski.map b (x * ·)
    (fun _ n => subset_zariski (M.mul_mem m n)) ((IsPoly.const x).mul IsPoly.id)) (IsPoly.id.mul (.const y))

variable {M : Submonoid A}

theorem envelope.of_powers {g h : A} (m : g ∈ envelope M) (z : h ∈ zariski (range (g ^ · : ℕ → A))) : h ∈ envelope M :=
  zariski.trans z (range_subset_iff.2 (pow_mem m))

theorem envelope.inv_mem {g : Aˣ} (m : g.1 ∈ envelope M) : g⁻¹.1 ∈ envelope M := by
  obtain ⟨i, h⟩ := exists_minimal fun i : ℕ => range fun j : ℕ => g.1 ^ (i + j)
  have := h (i + 1) (range_subset_iff.2 fun j => ⟨1 + j, by simp [add_assoc]⟩) ⟨0, rfl⟩
  have e : g⁻¹.1 = (g ^ (i + 1))⁻¹.1 * g.1 ^ i := by rw [pow_succ, mul_inv_rev, ← Units.val_pow_eq_pow_val, ← Units.val_mul]; simp
  change _ ∈ zariski _
  rw [e]
  refine zariski.map (t := M) this ((g ^ (i + 1))⁻¹.1 * ·) (forall_mem_range.2 fun j => ?_) ((IsPoly.const _).mul IsPoly.id)
  rw [pow_add g.1, ← Units.val_pow_eq_pow_val, Units.inv_mul_cancel_left]; exact pow_mem m j

end GaussianFoundations.SlidingFunctions.SatoTate
end
end

-- Integers/GaloisExtensions/Lemmas.lean
section
noncomputable section
namespace GaussianFoundations.Integers.Twist
open Lin.Sub Filter Topology Galois MeasureTheory
variable {M Ω Ω' : Lin} [Tensor M] [Tensor Ω] [Tensor Ω'] {ι : Type} [Finite ι] {K F N : SubField Ω} {ε : ℝ}

def closureField (P : Class Ω) (h : ∀ {ι : Type} [Finite ι] (g) {X : Ω.Sub ι}, P X → P (perm g X)) : SubField Ω :=
  ⟨P.closure, P.closed_closure, fun g _ x => map_mem_closure (perm g).continuous x fun _ => h g⟩

variable [Complete Ω]

def inverse (σ : PartialFieldEmb F Ω') : PartialFieldEmb σ.range Ω := ⟨σ.symm, by
  rintro _ _ g _ ⟨X, x, rfl⟩
  change σ.symm (perm g (σ X)) = perm g (σ.symm (σ X))
  rw [← σ.map_perm g x, σ.symm_apply_apply x, σ.symm_apply_apply (F.perm_mem g x)]⟩

theorem inverse_apply (σ : PartialFieldEmb F Ω') {X : Ω.Sub ι} (x : F X) : inverse σ (σ X) = X := σ.symm_apply_apply x

theorem rich_of_rich_range (σ : PartialFieldEmb F Ω') (h : σ.range.Rich) : F.Rich := by
  have e : SubField.image σ.toSitedFieldEmbedding ⊤ = σ.range := SubField.ext fun _ _ Y =>
    ⟨fun ⟨X, _, e⟩ => ⟨_, F.incl_mem X, e⟩, fun ⟨X, x, e⟩ => by obtain ⟨X, rfl⟩ := F.exists_incl x; exact ⟨X, trivial, e⟩⟩
  exact F.range_incl ▸ (SubField.Rich.of_image σ.toSitedFieldEmbedding (e ▸ h)).image F.incl

section
variable [Theory] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]

theorem exists_lie_near (E : GalExt K N G) (r : K.Rich) {B : Ω.Sub ι} (b : N B) (hε : 0 < ε) :
    ∃ (H : Type) (_ : Group H) (_ : MetricSpace H) (_ : IsTopologicalGroup H) (_ : CompactSpace H) (π : G →* H) (F : SubField Ω)
      (E' : GalExt K F H), NoSmallSubgroups H ∧ Function.Surjective π ∧
        (∀ {ι : Type} [Finite ι] {X : Ω.Sub ι}, F X ↔ N X ∧ ∀ g, π g = 1 → E g X = X) ∧
        (∀ {ι : Type} [Finite ι] (g) {X : Ω.Sub ι}, F X → E' (π g) X = E g X) ∧ ∃ A, F A ∧ dist B A < ε := by
  have f := (Theory.out Ω).facts E r
  have near : ∀ᶠ g in 𝓝 1, dist B (E g B) < ε / 3 :=
    ((continuous_const.dist (E.continuous b)).tendsto 1).eventually_lt_const (by simpa [E.one_apply b])
  obtain ⟨H, _, _, _, -, -, π, lie, c, s, small⟩ := Theory.exists_lie G near
  obtain ⟨F, E', m, e⟩ := f.quotient π c s
  have : CompactSpace π.ker := isCompact_iff_compactSpace.1 (isClosed_singleton.preimage c).isCompact
  let E₁ : GalExt F N π.ker := ⟨fun g => E g, fun _ => E.mem _, E.one_apply, fun _ _ => E.mul_apply _ _,
    fun h => (E.continuous h).comp continuous_subtype_val, fun g h => Subtype.ext (E.faithful g h), by simp [m]⟩
  obtain ⟨A, a, d⟩ := ((Theory.out Ω).facts E₁ ⟨r.packings.mono E'.le, (f.swaps le_rfl r.swaps).mono E'.le E₁.le⟩).near_fixed b
    fun g => (small g g.2).le
  exact ⟨H, _, _, inferInstance, s.compactSpace c, π, F, E', lie, s, m, e, A, a, by change dist B A ≤ 2 * (ε / 3) at d; linarith⟩

end

variable {T : Type} [MeasurableSpace T] {u : Label M T} {A : T → M.Sub ι}

def mix (u : Label M T) (A : T → M.Sub ι) (σ τ : SitedFieldEmbedding M Ω) : Ω.Sub ι := (u.image τ.toEmb).integral fun t => σ (A t)

omit [Complete Ω] in
theorem hasIntegral_mix (h : u.Integrand A) (σ τ : SitedFieldEmbedding M Ω) : (u.image τ.toEmb).HasIntegral (fun t => σ (A t)) (mix u A σ τ) :=
  ⟨⟨σ.continuous.comp_stronglyMeasurable h.measurable, fun t V => (h.apart t V).imp fun _ o => ⟨σ.on o.1, τ.on o.2⟩⟩, rfl⟩

theorem exists_riemann (h : u.Integrand A) (hε : 0 < ε) : ∃ (s : Finset (M.Sub ι)) (U : M.Sub ι → M.Sub ι),
    ∀ {Ω : Lin} [Tensor Ω] [Complete Ω] (σ τ : SitedFieldEmbedding M Ω), dist (mix u A σ τ) (s.sup fun B => σ B ⊓ τ (U B)) < ε := by
  obtain ⟨C, r, l⟩ := h.exists_approx
  obtain ⟨n, d⟩ := ((tendsto_integral_dist u.law (fun _ => h.measurable) (fun n => (C n).stronglyMeasurable)
    (fun _ => tendsto_const_nhds) l).eventually_lt_const (u := ε) (by simpa)).exists
  refine ⟨(C n).range, fun B => (u (C n ⁻¹' {B})).pow ι, fun σ τ => ?_⟩
  have i t V : Indep (σ (C n t)) (u.image τ.toEmb V) := (h.of_range (r n) t V).imp fun _ o => ⟨σ.on o.1, τ.on o.2⟩
  have := (hasIntegral_mix h σ τ).dist_sum (C := (C n).map (σ ·)) i
  rw [Label.sum_map _ _ _ fun t => Label.inv_of_indep (i t)] at this
  exact lt_of_eq_of_lt (by simpa [mix] using this) d

theorem mix_mem (h : u.Integrand A) {σ τ : SitedFieldEmbedding M Ω} (s : ∀ X : M.Sub ι, F (σ X)) (t : ∀ X : M.Sub ι, F (τ X)) : F (mix u A σ τ) :=
  F.closed.of_dist fun _ hε => let ⟨_, _, d⟩ := exists_riemann h hε; ⟨_, F.finsetSup fun _ _ => F.inf (s _) (t _), d σ τ⟩

theorem map_mix [Complete Ω'] (h : u.Integrand A) (j : PartialFieldEmb F Ω') {σ τ : SitedFieldEmbedding M Ω} {σ' τ' : SitedFieldEmbedding M Ω'}
    (s : ∀ X : M.Sub ι, F (σ X) ∧ j (σ X) = σ' X) (t : ∀ X : M.Sub ι, F (τ X) ∧ j (τ X) = τ' X) : j (mix u A σ τ) = mix u A σ' τ' := by
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨r, U, d⟩ := exists_riemann h (half_pos hε)
  have m B (_ : B ∈ r) := F.inf (s B).1 (t (U B)).1
  have e := j.dist_eq (mix_mem h (s · |>.1) (t · |>.1)) (F.finsetSup m)
  rw [j.map_finsetSup m] at e
  simp only [j.map_inf (s _).1 (t _).1, (s _).2, (t _).2] at e
  linarith [d σ τ, d σ' τ', dist_triangle_right (j (mix u A σ τ)) (mix u A σ' τ') (r.sup fun B => σ' B ⊓ τ' (U B))]

end GaussianFoundations.Integers.Twist
end
end

