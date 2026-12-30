import Conjectures.Bsd.PortErStripZeroFree.L011
import Conjectures.Bsd.PortErStripZeroFree.L018
import Conjectures.Bsd.PortErStripZeroFree.L020
import Conjectures.Bsd.PortErStripZeroFree.L034
import Conjectures.Bsd.PortErStripZeroFree.L041
import Conjectures.Bsd.PortErStripZeroFree.L044

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- CodesAndCurves/Growth/CongruenceBundle.lean
section
noncomputable section
namespace GaussianFoundations.Probe.Growth
open Finset Lin.Sub Sheaf
variable {L : Lin} [World L] [Sheaves L] {α κ : Type*} {V V' : L.Div} {A X : L.Sub Unit} {F P : L.Sheaf Unit}

theorem height_sheaf_inf (p : 0 ≤ V) (h : Bdl X) : height (sheaf X ⊓ ideal V) = ht X + rk X * ddeg V := by
  simpa using height_inf_ideal p h

theorem le_height (p : 0 ≤ V) (h : F ≤ ideal V) : rk (sat F) * ddeg V ≤ height F := by
  linarith [height_anti (le_inf (le_sheaf_sat F) h) (by simp), height_sheaf_inf p (isBundle_sat F), ht_nonneg (isBundle_sat F)]

theorem above_ideal_mul (p : 0 ≤ V) (h : Neutral X) : Above ⊥ (ideal V * sheaf X) (-ddeg V) := fun G _ l => by
  rw [Sheaf.mul_def, sat_ideal_smul, height_ideal_smul p, height_neutral h]
  linarith [le_height p (l.trans ((mul_le_inf ..).trans inf_le_left))]

theorem height_sup_ideal (p : 0 ≤ V) (h : Bdl X) : height (sheaf X ⊔ ideal V) = (1 - rk X) * ddeg V := by
  linarith [height_sup_add_inf (sheaf X) (ideal V), height_sheaf_inf p h, height_sheaf h, height_ideal p]

theorem height_map_sup_ideal {ι : Type} [Finite ι] {X : L.Sub ι} (f : Mat ι Unit) (p : 0 ≤ V) (h : Bdl X) :
    height ((sheaf X).map f ⊔ ideal V) = ddeg V - lenAt V f X := by
  have g : sheaf (X.map (.pair (1 : Mat ι ι) f)) = (sheaf X).map (.pair (1 : Mat ι ι) f) := by
    simpa [h] using sheaf_sat_eq_iff (F := (sheaf X).map (.pair (1 : Mat ι ι) f)).2
      ((height_map_le ..).trans (by simp [h, ht_map_eq (f := .pair (1 : Mat ι ι) f) .fst h]))
  have a := height_inf_ideals (V := Sum.elim (fun _ : ι => 0) fun _ : Unit => V) (by simp [p]) (Bdl.map (f := .pair 1 f) h)
  rw [g, ← map_inf_comap, height_map_eq fun x _ e => funext fun i => by simpa using congrFun e (.inl i), deg,
    ht_map_eq .fst h (by simp), show comap _ (ideals _) = (ideal V).comap f by apply GaussianFoundations.Lin.Sub.ext; intro; simp [Unique.forall_iff]] at a
  have e : (fun i => -Sum.elim (fun _ : ι => 0) (fun _ : Unit => V) i) = Sum.elim (fun _ => 0) fun _ => -V := by funext i; cases i <;> simp
  rw [lenAt, ← e]; linarith [height_fibre f (sheaf X) (ideal V), height_sheaf h, height_ideal p]

theorem len_le_distAt (p : 0 ≤ V) (hA : Bdl A) (hX : Bdl X) : len (sheaf X) (sheaf A ⊔ ideal V) ≤ ddeg V * distAt V A X := by
  have a := height_map_sup_ideal (.fst + .snd) p (Bdl.prod hA hX)
  have b := len_nonneg (F := sheaf A) (G := sheaf X ⊔ ideal V) (by simp)
  rw [sheaf_prod hA hX, ← Lin.Sub.sup_eq_map, sup_assoc] at a
  rw [len] at b ⊢
  rw [sup_left_comm, mul_distAt _ _ p]; linarith [height_sup_ideal p hA, height_sup_ideal p hX]

theorem mul_excess_saturation_le {a : ℝ} (p : 0 ≤ V) (hA : Bdl A) (h : Above ⊥ P a) :
    (a + ddeg V) * exc (sat P) A ≤ ht A + len P (sheaf A ⊔ ideal V) := by
  have h1 := h (P ⊓ sheaf A) bot_le inf_le_left
  have h2 := le_height (F := (P ⊔ sheaf A) ⊓ ideal V) p inf_le_right
  simp only [Hom.map_inf, Hom.map_sup, sat_sheaf hA, sat_ideal, inf_top_eq, ← excess_eq_rank_sub_rank_inf₂] at h1 h2
  rw [show rk (sat P ⊔ A) = exc (sat P) A + rk A by simp [exc]] at h2
  rw [len, ← sup_assoc]
  linarith [height_sup_add_inf P (sheaf A), height_sup_add_inf (P ⊔ sheaf A) (ideal V), height_sheaf hA, height_ideal p, height_sup_ideal p hA]

variable [Fintype α] {J : α → L.Div}

def record (J : α → L.Div) (Y : α → L.Sub Unit) : L.Sheaf Unit :=
  (univ.sup fun i => ideal (∑ i, J i - J i) * sheaf (Y i)) ⊔ ideal (∑ i, J i)

theorem lies_record {S : Set Site} {Y : α → L.Sub Unit} (h : ∀ i, On S (Y i)) : Lies S (record J Y) :=
  Class.sup _ (Class.finsetSup _ fun i _ => Lies.mul (lies_ideal _) (lies_sheaf (h i))) (lies_ideal _)

omit [Sheaves L] in
theorem others_nonneg (p : ∀ i, 0 ≤ J i) (i) : 0 ≤ ∑ i, J i - J i := sub_nonneg.2 (single_le_sum (fun i _ => p i) (mem_univ i))

theorem len_record_le {Y : α → L.Sub Unit} (p : ∀ i, 0 ≤ J i) (hA : Bdl A) (hY : ∀ i, Bdl (Y i)) :
    len (record J Y) (sheaf A ⊔ ideal (∑ i, J i)) ≤ ∑ i, ddeg (J i) * distAt (J i) A (Y i) := by
  refine (len_sup_le (by simp) (by simp)).trans ?_
  rw [len_of_le (le_sup_right (a := sheaf A) (b := ideal (∑ i, J i))), add_zero]
  refine (apply_sup_le_sum (f := (len · (sheaf A ⊔ ideal (∑ i, J i)))) (by simp) (len_sup_le (by simp) (by simp)) _).trans
    (sum_le_sum fun i _ => le_trans ?_ (len_le_distAt (p i) hA (hY i)))
  have e := len_mul_right (I := ideal (∑ i, J i - J i)) (J := sheaf (Y i)) (J' := sheaf A ⊔ ideal (J i)) (by simp) (by simp) (by simp)
  rw [Apart.mul_sup (by simp) (by simp), ← ideal_add (others_nonneg p i) (p i), sub_add_cancel] at e
  refine le_trans (len_anti_right ?_ (by simp)) (e.trans (by simp)).le
  exact sup_le_sup_right ((mul_le_inf ..).trans inf_le_right) _

theorem mul_exc_sat_step_record_le {Y : α → L.Sub Unit} (p : ∀ i, 0 ≤ J i) (hA : Bdl A) (hY : ∀ i, Bdl (Y i)) (a : ℝ) :
    (a + ddeg (∑ i, J i)) * exc (sat (Step ⊥ (record J Y) a)) A ≤ ht A + ∑ i, ddeg (J i) * distAt (J i) A (Y i) := by
  grw [mul_excess_saturation_le (sum_nonneg fun i _ => p i) hA (above_Step bot_le a), len_mono_left (Step_le bot_le a) (by simp), len_record_le p hA hY]

variable {S : κ → Set Site} (hS : Pairwise fun k l => Disjoint (S k) (S l))
include hS

theorem lies_others {F : κ → L.Sheaf Unit} {s : Finset κ} {k} (h : ∀ k, Lies (S k) (F k)) (n : k ∉ s) : Lies (S k)ᶜ (∏ l ∈ s, F l) :=
  Lies.prod fun l m => Lies.compl (h l) (hS (ne_of_mem_of_not_mem m n).symm)

theorem ideal_mul_le_prod {F : κ → L.Sheaf Unit} {V : κ → L.Div} {Y : κ → L.Sub Unit} (hF : ∀ k, Lies (S k) (F k)) (p : ∀ k, 0 ≤ V k)
    (o : ∀ k, On (S k) (Y k)) (b : ∀ k, Bdl (Y k)) (h : ∀ k, ideal (V k) * sheaf (Y k) ≤ F k) (s : Finset κ) :
    ideal (∑ k ∈ s, V k) * sheaf (s.inf Y) ≤ ∏ k ∈ s, F k := by
  induction s using Finset.cons_induction with
  | empty => exact le_top
  | cons k s n ih =>
    have l := lies_sheaf (Class.finsetInf _ (on_others hS o n))
    rw [sum_cons, inf_cons, prod_cons, ideal_add (p k) (sum_nonneg fun k _ => p k), sheaf_inf (b k) (Bdl.finsetInf fun k _ => b k),
      ← sheaf_mul (Lies.apart_compl (lies_sheaf (o k)) l), mul_mul_mul_comm]
    exact ((Lies.apart_compl (hF k) (Lies.mul (lies_ideal _) l)).mul_le_mul_left (h k)).trans
      ((Lies.apart_compl (hF k) (lies_others hS hF n)).mul_le_mul_right ih)

variable {Y : α → κ → L.Sub Unit} (p : ∀ i, 0 ≤ J i) (o : ∀ i k, On (S k) (Y i k)) (hY : ∀ i k, Neutral (Y i k))
include p o hY

theorem word_le_prod {s t : Finset κ} (l : t ⊆ s) (i) :
    ideal (#s • ∑ i, J i - #t • J i) * sheaf (t.inf (Y i)) ≤ ∏ k ∈ s, record J (Y · k) := by
  classical
  convert ideal_mul_le_prod hS (V := fun k => ∑ i, J i - if k ∈ t then J i else 0) (Y := fun k => if k ∈ t then Y i k else ⊤)
    (fun k => lies_record (J := J) (o · k)) (fun k => ?_) (fun k => ?_) (fun k => ?_) (fun k => ?_) s using 3
  · simp [inter_eq_right.2 l]
  · simp [inf_ite, filter_mem_eq_inter, inter_eq_right.2 l]
  all_goals split
  exacts [others_nonneg p i, by simpa using sum_nonneg fun i _ => p i, o i k, by simp, (hY i k).1, by simp,
    le_sup_of_le_left (le_sup_of_le (mem_univ i) le_rfl), by simp [record]]

theorem atLeast_le_prod (s : Finset κ) (j : ℕ) (i) :
    ideal (#s • ∑ i, J i - j • J i) * sheaf (atLeast s (Y i) j) ≤ ∏ k ∈ s, record J (Y · k) := by
  refine (sup_induction (p := fun X => Neutral X ∧ ideal (#s • ∑ i, J i - j • J i) * sheaf X ≤ ∏ k ∈ s, record J (Y · k)) (by simp)
    (fun X h X' h' => ⟨Neutral.sup h.1 h'.1, ?_⟩) fun t m => ⟨Neutral.finsetInf fun k _ => hY i k, ?_⟩).2
  · rw [sheaf_sup h.1 h'.1, Apart.mul_sup (by simp) (by simp)]; exact sup_le h.2 h'.2
  · obtain ⟨l, rfl⟩ := mem_powersetCard.1 m; exact word_le_prod hS p o hY l i

theorem tensors_le_prod [Nonempty α] (d : Pairwise fun i i' => J i ⊓ J i' = 0) (s : Finset κ) {j : ℕ} (hj : j ≤ #s) :
    ideal ((#s - j) • ∑ i, J i) * sheaf (univ.inf fun i => atLeast s (Y i) j) ≤ ∏ k ∈ s, record J (Y · k) := by
  have pos (u : Finset α) : 0 ≤ #s • ∑ i, J i - j • ∑ i ∈ u, J i := sub_nonneg.2 <|
    nsmul_le_nsmul (sum_le_univ_sum_of_nonneg p) (sum_nonneg fun i _ => p i) hj
  have one i := (Apart.ideal_left.mul_le_mul_right (sheaf_mono (Bdl.atLeast fun k _ => (hY i k).1)
    (inf_le (f := fun i => atLeast s (Y i) j) (mem_univ i)))).trans (atLeast_le_prod hS p o hY s j i)
  suffices h : ∀ u : Finset α, u.Nonempty → ideal (#s • ∑ i, J i - j • ∑ i ∈ u, J i) * sheaf (univ.inf fun i => atLeast s (Y i) j) ≤
      ∏ k ∈ s, record J (Y · k) by rw [sub_nsmul _ hj, ← sub_eq_add_neg]; exact h _ univ_nonempty
  intro u h
  induction h using Finset.Nonempty.cons_induction with
  | singleton i => simpa using one i
  | cons i u n _ ih =>
    have z := Reduction.inf_sum_eq_zero (p i) fun i' m => d (ne_of_mem_of_not_mem m n).symm
    convert sup_le (one i) ih using 1
    rw [← Apart.sup_mul (by simp) (by simp), ← ideal_inf (by simpa using pos {i}) (pos u), ← sub_sup, sum_cons,
      ← inf_add_sup, z, zero_add]
    congr 3; ext x; simp [mul_max_of_nonneg]

end GaussianFoundations.Probe.Growth
end
end

-- CodesAndCurves/Growth/Image.lean
section
noncomputable section
namespace GaussianFoundations.Probe.Growth
open Finset Lin.Sub Sheaf Filter Topology
variable {L : Lin} {α κ : Type*} [Fintype α]

def tensors (s : Finset κ) (Y : α → κ → L.Sub Unit) (j : ℕ) : L.Sub Unit := univ.inf fun i => atLeast s (Y i) j

theorem mem_tensors (P : Class L) {s : Finset κ} {Y : α → κ → L.Sub Unit} (h : ∀ i, ∀ k ∈ s, P (Y i k)) (j : ℕ) : P (tensors s Y j) :=
  P.finsetInf fun i _ => P.atLeast (h i)

theorem exists_theta {δ : ℝ} (h : 0 < δ) : ∃ x θ : ℝ, 0 < x ∧ x ≤ 1 ∧ 0 < θ ∧ θ ≤ 1 ∧ ∀ γ ≤ 1, x ^ (-θ) * (γ + x) ≤ γ + δ := by
  obtain ⟨x, x0, l⟩ := exists_between (lt_min one_pos h)
  rw [lt_min_iff] at l
  have c : Continuous fun θ : ℝ => x ^ (-θ) * (1 + x) := ((Real.continuous_const_rpow x0.ne').comp continuous_neg).mul continuous_const
  obtain ⟨θ, θ0, θ1, e⟩ := ((eventually_le_nhds one_pos).and
    ((c.tendsto 0).eventually_le_const (u := 1 + δ) (by simpa using l.2))).exists_gt
  have := Real.one_le_rpow_of_pos_of_le_one_of_nonpos x0 l.1.le (neg_nonpos.2 θ0.le)
  exact ⟨x, θ, x0, l.1.le, θ0, θ1, fun γ h => by nlinarith⟩

theorem exists_eps {θ ρ : ℝ} (hθ : 0 < θ) (h : 0 < ρ) : ∀ᶠ ε in 𝓝 0, 8 * ε ≤ θ ∧ 2 * (8 * ε / θ) ^ (θ / 4) ≤ ρ := by
  have c : Continuous fun ε : ℝ => 2 * (8 * ε / θ) ^ (θ / 4) := by fun_prop (disch := positivity)
  filter_upwards [eventually_le_nhds (show 0 < θ / 8 by positivity),
    (c.tendsto 0).eventually_le_const (u := ρ) (by simpa [hθ.ne'] using h)] with ε a b using ⟨by linarith, b⟩

variable [World L] {S : κ → Set Site} {Y : α → κ → L.Sub Unit}

theorem exc_inf_tensors_le_card_mul_pow (hS : Pairwise fun k l => Disjoint (S k) (S l)) {X : κ → L.Sub Unit} (oX : ∀ k, On (S k) (X k))
    (oY : ∀ i k, On (S k) (Y i k)) (s : Finset κ) {x γ θ : ℝ} (h0 : 0 < x) (h1 : x ≤ 1) (hθ : 0 ≤ θ)
    (h : ∀ i, ∀ k ∈ s, exc (X k) (Y i k) ≤ γ) :
    exc (s.inf X) (tensors s Y ⌈θ * #s⌉₊) ≤ Fintype.card α * (x ^ (-θ) * (γ + x)) ^ #s := by
  simpa [tensors] using (excess_finsetInf_le_sum₇ univ ..).trans (sum_le_sum fun i _ => excess_atLeast_le hS oX (oY i) s h0 h1 hθ (h i))

variable [Sheaves L] {F G : L.Sheaf Unit} {P Q : L.Sub Unit} {a b : ℝ}

def Low (F : L.Sheaf Unit) (P : L.Sub Unit) (a : ℝ) : Prop := Bdl P ∧ Below (F ⊓ sheaf P) F a

theorem low_bot (h : 0 ≤ a) : Low F ⊥ a := by simpa [Low] using (below_bot F).mono h
theorem low_step (F : L.Sheaf Unit) (a : ℝ) : Low F (sat (Step ⊥ F a)) a :=
  ⟨isBundle_sat _, (Step_saturated (bot_le (a := F)) a).symm ▸ below_Step bot_le a⟩

theorem Low.inf (h : Low F P a) (h' : Low F Q a) : Low F (P ⊓ Q) a :=
  ⟨Bdl.inf h.1 h'.1, by rw [sheaf_inf h.1 h'.1, inf_inf_distrib_left]; simpa using h.2.inf h'.2 inf_le_left inf_le_left⟩

theorem Low.mul {S : Set Site} (h : Low F P a) (h' : Low G Q b) (hF : Lies S F) (hP : On S P) (hG : Lies Sᶜ G) (hQ : On Sᶜ Q) :
    Low (F * G) (P ⊔ Q) (a + b) := by
  have p := lies_sheaf hP
  have q := lies_sheaf hQ
  have H := Below.quotProduct (Class.inf _ hF p) hF (Class.inf _ hG q) hG inf_le_left inf_le_left h.2 h'.2
  rw [← product_inf_sheaf_sup ⟨S, hF, hG⟩ ⟨S, hF, q⟩ ⟨S, p, hG⟩ ⟨S, hP, hQ⟩ h.1 h'.1] at H
  refine ⟨Bdl.sup h.1 h'.1, H.of_map (.pull (Equiv.punitProd Unit)) inf_le_left (map_le_iff.2 le_rfl) ?_⟩
  rw [Lin.Sub.comap_inf, ← sheaf_comap _ (Bdl.sup (Bdl.left h.1) (Bdl.right h'.1))]
  refine (inf_left_idem (F * G) _).trans ?_
  congr 2
  rw [← Lin.Sub.reindex, reindex_eq_map, Lin.Sub.map_sup, ← reindex_eq_map, ← reindex_eq_map]
  congr 1 <;> (apply GaussianFoundations.Lin.Sub.ext; intro) <;> simp [Unique.forall_iff]

variable (hS : Pairwise fun k l => Disjoint (S k) (S l))
include hS

theorem low_atLeast {F : κ → L.Sheaf Unit} {P : κ → L.Sub Unit} (hF : ∀ k, Lies (S k) (F k)) (hP : ∀ k, On (S k) (P k)) (ha : a ≤ 0)
    (h : ∀ k, Low (F k) (P k) a) (s : Finset κ) (r : ℕ) : Low (∏ k ∈ s, F k) (atLeast s P r) ((#s + 1 - r) * a) := by
  induction s using Finset.cons_induction generalizing r with
  | empty =>
    obtain _ | r := r
    · simp [Low]
    rw [atLeast_empty]; exact low_bot (mul_nonneg_of_nonpos_of_nonpos (by simp) ha)
  | cons k s n ih =>
    obtain _ | r := r
    · simp [Low]
    have l := lies_others hS hF n
    have o {r} := Class.atLeast _ (k := r) (on_others hS hP n)
    rw [prod_cons, atLeast_cons hS hP, card_cons]
    refine .inf ?_ ?_
    · convert (h k).mul (ih (r + 1)) (hF k) (hP k) l o using 1; push_cast; ring
    · simpa using (low_bot le_rfl).mul (ih r) (hF k) (by simp) l o

theorem exc_tensors_sup_le_pow {A : κ → L.Sub Unit} {J : α → L.Div} {θ ε : ℝ} (s : Finset κ) (oA : ∀ k, On (S k) (A k)) (bA : ∀ k, Bdl (A k))
    (oY : ∀ i k, On (S k) (Y i k)) (hY : ∀ i k, Neutral (Y i k)) (p : ∀ i, 0 ≤ J i) (d : Pairwise fun i i' => J i ⊓ J i' = 0)
    (pos : 0 < ∑ i, ddeg (J i)) (θ0 : 0 < θ) (θ1 : θ ≤ 1) (ε0 : 0 < ε) (ε1 : 8 * ε ≤ θ)
    (hA : ∀ k ∈ s, ht (A k) ≤ ε * ∑ i, ddeg (J i))
    (con : ∀ k ∈ s, ∑ i, ddeg (J i) * distAt (J i) (A k) (Y i k) ≤ ε * ∑ i, ddeg (J i)) :
    exc (tensors s Y ⌈θ * #s⌉₊) (s.sup A) ≤ (2 * (8 * ε / θ) ^ (θ / 4)) ^ #s := by
  have : Nonempty α := by by_contra! h; simp at pos
  simp only [← map_sum] at pos hA con
  set t := ddeg (∑ i, J i) with e
  let P k := sat (Step ⊥ (record J (Y · k)) (-t + θ * t / 4))
  have oL k := lies_record (J := J) (oY · k)
  have oP k : On (S k) (P k) := Lies.on_sat (Lies.Step (by simp) (oL k) _)
  have three : ∀ k ∈ s, exc (P k) (A k) ≤ 8 * ε / θ := fun k m => (le_div_iff₀ θ0).2 <| le_of_mul_le_mul_left (by
    linarith [mul_exc_sat_step_record_le p (bA k) (fun i => (hY i k).1) (-t + θ * t / 4), hA k m, con k m]) pos
  have m0 : (0 : ℝ) ≤ #s := Nat.cast_nonneg _
  have hj : ⌈θ * #s⌉₊ ≤ #s := Nat.ceil_le.2 (mul_le_of_le_one_left m0 θ1)
  have hK := mem_tensors Neutral (s := s) (fun i k _ => hY i k) ⌈θ * #s⌉₊
  have low := low_atLeast hS oL oP (by nlinarith) (fun k => low_step _ (-t + θ * t / 4)) s ⌈θ / 4 * #s⌉₊
  have gap : (#s + 1 - ⌈θ / 4 * #s⌉₊) * (-t + θ * t / 4) < -ddeg ((#s - ⌈θ * #s⌉₊) • ∑ i, J i) := by
    rw [map_nsmul, ← e, nsmul_eq_mul, Nat.cast_sub hj]
    linarith [mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (show 0 ≤ θ / 4 * #s by positivity)) (show 0 < t - θ * t / 4 by nlinarith),
      mul_le_mul_of_nonneg_right (Nat.le_ceil (θ * #s)) pos.le, show 0 ≤ θ * #s * t * (8 + θ) by positivity]
  have four := (le_sheaf_iff low.1).1 <| ((above_ideal_mul (nsmul_nonneg (sum_nonneg fun i _ => p i) _) hK).le_of_below low.2 gap
    inf_le_left bot_le bot_le (tensors_le_prod hS p oY hY d s hj)).trans inf_le_right
  rw [Sheaf.mul_def, sat_ideal_smul, sat_sheaf hK.1] at four
  refine (excess_mono₃ four le_rfl).trans ((exc_atLeast_sup_le_choose_mul_pow hS oP oA s three _).trans ?_)
  rw [mul_pow, ← Real.rpow_mul_natCast (by positivity), ← Real.rpow_natCast]
  exact mul_le_mul (mod_cast Nat.choose_le_two_pow ..)
    (Real.rpow_le_rpow_of_exponent_ge (by positivity) ((div_le_one θ0).2 ε1) (Nat.le_ceil _)) (by positivity) (by positivity)

end GaussianFoundations.Probe.Growth
end
end

-- CodesAndCurves/Growth/Main.lean
section
noncomputable section
namespace GaussianFoundations.Probe
open Finset Growth Real
variable {Z : Flow} {L : Lin} [World L] [Sheaves L] {S : Set Site} {A : Z → L.Sub Unit} {C r : ℝ}

theorem Congruences.exists_neutral (h : Congruences S A) (oA : ∀ z, On S (A z)) (bA : ∀ z, Bdl (A z))
    (hA : ∀ z, ht (A z) ≤ C * Z.exp z) (rA : ∀ z, rk (A z) = r) (r1 : r < 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C' > 0, ∀ {κ : Type} (s : Finset κ) (g : κ → Equiv.Perm Site) (z : κ → Z) (ξ R : ℝ), Pairwise (fun k l => Disjoint (g k '' S) (g l '' S)) →
      0 < ξ → 1 ≤ R → (∀ k ∈ s, ξ ≤ Z.exp (z k) ∧ Z.exp (z k) ≤ R * ξ) → ∃ K : L.Sub Unit, Neutral K ∧ On (⋃ k ∈ s, g k '' S) K ∧
        1 - rk K ≤ C' * R * exp (δ * #s) * (1 - r) ^ #s ∧ exc K (s.sup fun k => perm (g k) (A (z k))) ≤ exp (-(#s / δ)) * (1 - r) ^ #s := by
  have γ0 := sub_pos.2 r1
  obtain ⟨x, θ, x0, x1, θ0, θ1, hx⟩ := exists_theta (mul_pos hδ γ0)
  obtain ⟨ε, ε0, ε1, hε⟩ := (exists_eps θ0 (mul_pos (exp_pos (-δ⁻¹)) γ0)).exists_gt
  obtain ⟨c, c0, h⟩ := h ε ε0
  refine ⟨|C| / (ε * c) + 1, by positivity, fun s g z ξ R hS ξ0 R1 hz => ?_⟩
  obtain ⟨n, n0, n1⟩ : ∃ n : ℕ, |C| / (ε * c) * R < n ∧ n ≤ (|C| / (ε * c) + 1) * R :=
    ⟨_, Nat.lt_succ_floor _, by push_cast; linarith [Nat.floor_le (show 0 ≤ |C| / (ε * c) * R by positivity)]⟩
  obtain ⟨V, Y, d, h⟩ := h n
  choose p hc nY oY rY con using h
  have o i k := On.image (oY i (z k)) (g k)
  have p' i : 0 ≤ ξ • V i := fun x => mul_nonneg ξ0.le (p i x)
  have big : ξ * (n * c) ≤ ∑ i, ddeg (ξ • V i) := by
    simpa [← mul_sum, ξ0] using sum_le_sum (s := univ) fun i _ => hc i
  refine ⟨tensors s (fun i k => perm (g k) (Y i (z k))) ⌈θ * #s⌉₊, mem_tensors _ (by simp [nY]) _,
    mem_tensors _ (fun i k m => On.mono (o i k) (Set.subset_iUnion₂_of_subset k m le_rfl)) _, ?_, ?_⟩
  · have two := exc_inf_tensors_le_card_mul_pow hS (X := fun _ => ⊤) (γ := 1 - r) (by simp) o s x0 x1 θ0.le (by simp [exc, rY, rA])
    have e : x ^ (-θ) * (1 - r + x) ≤ exp δ * (1 - r) := by
      nlinarith [hx (1 - r) (by simp [← rA 1]), add_one_le_exp δ]
    rw [inf_top, excess_of_ge₂ le_top, rk_top, Nat.card_unique, Nat.cast_one, Fintype.card_fin] at two
    grw [two, e, n1, mul_pow, ← exp_nat_mul, mul_comm δ, ← mul_assoc]
  have np : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) n0
  refine (exc_tensors_sup_le_pow hS s (fun k => On.image (oA _) _) (by simp [bA]) o (by simp [nY]) p' (fun i j e => ?_)
    (lt_of_lt_of_le (by positivity) big) θ0 θ1 ε0 ε1 (fun k m => ?_) fun k m => ?_).trans ?_
  · ext v; simpa [mul_min_of_nonneg _ _ ξ0.le] using congrArg (fun V : L.Div => ξ * V.1 v) (d e)
  · rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)] at n0
    have := Z.exp_pos (z k)
    grw [ht_perm _ (bA _), hA, le_abs_self C, (hz k m).2, ← big]; nlinarith
  · rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    have := GaussianFoundations.divisor_degree_nonneg (p' i)
    grw [distAt_perm, distAt_smul_mono _ _ (p i) ξ0 (hz k m).1, con, mul_comm]
  · grw [hε, mul_pow, ← exp_nat_mul, mul_neg, div_eq_mul_inv]

end GaussianFoundations.Probe
end
end

-- CodesAndCurves/Descent.lean
section
noncomputable section
namespace GaussianFoundations.Probe
open Filter Topology Lin.Sub Equiv Growth
variable {Z : Flow} {L K : Lin} [World L] [World K] {ι : Type} [Finite ι] {P : Class L} {S : Set Site} {V : L.Div}

theorem exists_rates {γ a : ℝ} (p : 0 ≤ γ) (l : γ < a) : ∃ x θ ε : ℝ, 0 < x ∧ x ≤ 1 ∧ 0 < θ ∧ θ ≤ 1 ∧ 0 < ε ∧ 8 * ε ≤ θ ∧
    x ^ (-θ) * (γ + ε + x) ≤ a ∧ 2 * (8 * ε / θ) ^ (θ / 4) ≤ a ^ 2 := by
  obtain ⟨x, x0, x1, hx⟩ := ((eventually_le_nhds one_pos).and (eventually_lt_nhds (sub_pos.2 l))).exists_gt
  have c : Continuous fun θ : ℝ => x ^ (-θ) * (γ + x) := by fun_prop (disch := positivity)
  obtain ⟨θ, θ0, θ1, hθ⟩ := ((eventually_le_nhds one_pos).and ((c.tendsto 0).eventually_lt_const (u := a) (by simp; linarith))).exists_gt
  have c : Continuous fun ε : ℝ => x ^ (-θ) * (γ + ε + x) := by fun_prop
  have c' : Continuous fun ε : ℝ => 2 * (8 * ε / θ) ^ (θ / 4) := by fun_prop (disch := positivity)
  obtain ⟨ε, ε0, ε1, h, h'⟩ := ((eventually_le_nhds (by positivity : 0 < θ / 8)).and (((c.tendsto 0).eventually_le_const (u := a) (by simpa)).and
    ((c'.tendsto 0).eventually_le_const (u := a ^ 2) (by simpa [θ0.ne'] using pow_pos (p.trans_lt l) 2)))).exists_gt
  exact ⟨x, θ, ε, x0, x1, θ0, θ1, ε0, by linarith, h, h'⟩

def Probed (S : Set Site) (P : Class L) (B : L.Sub ι) : Prop := ∀ ε > 0, ∀ T, ∃ (n : ℕ) (V : Fin n → L.Div) (Y : Fin n → L.Sub ι),
  Pairwise (fun i j => V i ⊓ V j = 0) ∧ T < ∑ i, ddeg (V i) ∧ ∀ i, PosDiv (V i) ∧ Neutral (Y i) ∧ P (Y i) ∧ On S (Y i) ∧ distAt (V i) B (Y i) ≤ ε

theorem Probed.exists_equations {B X : L.Sub Unit} (h : Probed S P B) (hP : ∀ g (Y : L.Sub Unit), P Y → P (perm g Y)) (bB : Bdl B) (oB : On S B)
    (nX : Neutral X) (oX : On S X) {g : ℕ → Perm Site} (hg : Pairwise fun k l => Disjoint (g k '' S) (g l '' S)) {a : ℝ} (l : exc X B < a) :
    ∃ C : ℝ, ∀ s : Finset ℕ, ∃ E, P E ∧ exc (s.inf fun k => perm (g k) X) E ≤ C * a ^ s.card ∧
      exc E (s.sup fun k => perm (g k) B) ≤ (a ^ 2) ^ s.card := by
  obtain ⟨x, θ, ε, x0, x1, θ0, θ1, ε0, ε1, h₁, h₂⟩ := exists_rates (exc_nonneg ..) l
  obtain ⟨n, V, Y, d, T, H⟩ := h ε ε0 (ht B / ε)
  choose pV nY pY oY con using H
  have near i : exc X (Y i) ≤ exc X B + ε := by
    have := (redNeutral (V i)).exc_apply_apply nX (nY i)
    simp only [redNeutral_apply] at this
    linarith [excess_triangle₄ (red (V i) X) (red (V i) B) (red (V i) (Y i)), (red (V i)).excess_spec_le X B, excess_le_dist₂ (red (V i) B) (red (V i) (Y i)),
      distAt_eq (pV i) B (Y i), con i]
  have := exc_nonneg X B
  refine ⟨n, fun s => ⟨tensors s (fun i k => perm (g k) (Y i)) ⌈θ * s.card⌉₊, mem_tensors P (fun i k _ => hP _ _ (pY i)) _, ?_, ?_⟩⟩
  · refine (Growth.excess_finsetInf_le_sum₇ ..).trans ((Finset.sum_le_sum (g := fun _ => a ^ s.card) fun i _ => ?_).trans (by simp))
    exact (excess_atLeast_le hg (fun k => On.image oX _) (fun k => On.image (oY i) _) s x0 x1 θ0.le fun k _ => (Emb.excess_hom_eq ..).trans_le (near i)).trans
      (pow_le_pow_left₀ (by positivity) h₁ _)
  · refine (exc_tensors_sup_le_pow hg s (fun k => On.image oB _) (by simpa) (fun i k => On.image (oY i) _) (by simpa) (fun i => (pV i).1) d
      ((div_nonneg (ht_nonneg bB) ε0.le).trans_lt T) θ0 θ1 ε0 ε1 (fun k _ => (ht_perm _ bB).trans_le ((div_le_iff₀' ε0).1 T.le))
      fun k _ => ?_).trans (pow_le_pow_left₀ (by positivity) h₂ _)
    rw [mul_comm, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (by simpa using con i) (pV i).2.le

theorem Probed.excess_image_le_excess {B X : L.Sub Unit} (h : Probed S P B) (hP : ∀ g (Y : L.Sub Unit), P Y → P (perm g Y)) (bB : Bdl B) (oB : On S B)
    (nX : Neutral X) (oX : On S X) (cS : S.Countable) (ψ : Emb L K) (hψ : ∀ g, ψ (perm g X) = perm g (ψ X)) {Q : Class L} (τ : PartialRankEmbedding Q K)
    (hτ : ∀ E R : L.Sub Unit, P E → Q R → ∀ ρ > 0, exc E R ≤ ρ ^ 2 → exc (ψ E) (τ R) ≤ 4 * ρ)
    (qB : ∀ g, Q (perm g B)) {B'} (hB : ∀ g, τ (perm g B) = perm g B') :
    exc (ψ X) B' ≤ exc X B := by
  by_contra! n
  obtain ⟨a, a₁, a₂⟩ := exists_between n
  have a0 := (exc_nonneg ..).trans_lt a₁
  obtain ⟨g, ⟨-, -, hg⟩, -⟩ := exists_copies ℕ Set.countable_empty cS Set.countable_empty (by simp)
  obtain ⟨C, H⟩ := h.exists_equations hP bB oB nX oX hg a₁
  have oX' : On S (ψ X) := (on_iff cS).2 fun g e => by rw [← hψ, On.fixed oX e]
  have oB' : On S B' := (on_iff cS).2 fun g e => by simpa [← hB, On.fixed oB e] using (by simpa using hB 1 : τ B = B')
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (C + 4) ((one_lt_div a0).2 a₂)
  obtain ⟨E, pE, h₁, h₂⟩ := H (.range m)
  rw [← ψ.excess_hom_eq, ψ.map_finsetInf] at h₁
  replace h₂ := hτ _ _ pE (Q.finsetSup fun _ _ => qB _) _ (by positivity) (h₂.trans_eq (pow_right_comm ..))
  rw [τ.map_finsetSup fun _ _ => qB _] at h₂
  have e := exc_finset_inf_sup_eq_prod hg (fun k => On.image oX' (g k)) (fun k => On.image oB' (g k)) (.range m)
  simp only [hψ, hB, Emb.excess_hom_eq, Finset.prod_const, Finset.card_range] at h₁ h₂ e
  rw [div_pow, lt_div_iff₀ (by positivity), ← e] at hm
  exact hm.not_ge ((excess_triangle₄ _ (ψ E) _).trans (by linarith))

theorem distAt_pack_le {Φ : L.Sub (ι ⊕ Unit)} (h : IsPacking Φ) (n : Neutral Φ) (p : PosDiv V) {X Y : L.Sub ι} (i : Indep X Φ) (j : Indep Y Φ) :
    distAt V (pack Φ X) (pack Φ Y) ≤ distAt V X Y := by
  have e X : pack Φ X = Φ.relImage (X ⊓ (packBase Φ).pow ι) := by rw [← h.packs.pack_inf_base, pack, relImage, inf_comm]
  have m (X : L.Sub ι) : X ⊓ (packBase Φ).pow ι ∈ Set.Icc (Φ.comap .inl) (Φ.map .fst) :=
    ⟨fun x hx => by rw [(h.packs.zero_iff (x := x) (y := 0) (by simpa using hx)).2 rfl]; exact zero_mem _, h.packs.map_fst ▸ inf_le_right⟩
  rw [e, e, distAt_relImage p n (m X) (m Y), distAt_inf_pow p i.base j.base]
  exact mul_le_of_le_one_right (distAt_nonneg p ..) (rk_le_one _)

theorem Probed.pack {B : L.Sub ι} (h : Probed S P B) (oB : On S B) {Φ : L.Sub (ι ⊕ Unit)} (hΦ : IsPacking Φ) (n : Neutral Φ) (p : P Φ)
    (o : On Sᶜ Φ) {T : Set Site} (l : S ⊆ T) (oT : On T Φ) : Probed T P (pack Φ B) := fun ε e t =>
  have ⟨k, V, Y, d, t, H⟩ := h ε e t
  ⟨k, V, fun i => GaussianFoundations.pack Φ (Y i), d, t, fun i => have ⟨v, nY, pY, oY, c⟩ := H i
    ⟨v, Neutral.pack n nY, P.pack p pY, (On T).pack oT (On.mono oY l), (distAt_pack_le hΦ n v (On.indep_compl oB o) (On.indep_compl oY o)).trans c⟩⟩

structure Roomy (P : Class L) : Prop where
  perm {ι : Type} [Finite ι] (g) (X : L.Sub ι) : P X → P (perm g X)
  packing (ι : Type) [Finite ι] [Nonempty ι] : ∃ Φ : L.Sub (ι ⊕ Unit), IsPacking Φ ∧ Neutral Φ ∧ P Φ

abbrev members {n : ℕ} (A : Z → L.Sub Unit) (g : Fin n → Perm Site) (z : Fin n → Z) : L.Sub (Fin n × Unit) := pi fun k => perm (g k) (A (z k))

variable {b : Bounds Z} {A : Z → L.Sub Unit} {A' : Z → K.Sub Unit} {n : ℕ} {ψ : Emb L K}

theorem Rich.probed (h : Rich b P A) (hP : Roomy P) (g : Fin n → Perm Site) (z : Fin n → Z) : Probed (⋃ k, g k '' b.sites) P (members A g z) := by
  intro ε e T
  obtain ⟨η, η0, hη⟩ := exists_pos_mul_lt e n
  obtain ⟨c, c0, H⟩ := h.exists_congruences η0
  obtain ⟨t, t0, ht⟩ := exists_le_exp z
  obtain ⟨m, hm⟩ := exists_lt_nsmul (mul_pos t0 c0) T
  obtain ⟨V, Y, d, H⟩ := H m
  choose V0 l f H using H
  have p i := (PosDiv.mk (V0 i) (c0.trans_le (l i))).smul t0
  refine ⟨m, fun i => t • V i, fun i => members (Y i) g z, fun i j e => smul_inf_smul t0.le t0.le (d e), hm.trans_le ?_, fun i =>
    ⟨p i, Neutral.pi fun k => by simpa using (f i).neutral _, P.pi fun k => hP.perm _ _ (H i _).1,
      (On _).pi fun k => On.mono (On.image ((f i).on _) _) (Set.subset_iUnion (g · '' b.sites) k), ?_⟩⟩
  · exact le_trans (by simp) (Finset.sum_le_sum (f := fun _ => t * c) fun i _ => by simpa [t0] using l i)
  · rw [distAt_pi_perm (p i)]
    exact (Finset.sum_le_sum fun k _ => (distAt_smul_mono _ _ (V0 i) t0 (ht k)).trans (H i _).2).trans (by simpa using hη.le)

def Equivariant (ψ : Emb L K) : Prop := ∀ {ι : Type} [Finite ι] (g) (X : L.Sub ι), ψ (perm g X) = perm g (ψ X)

def Twin (ψ : Emb L K) (P : Class L) (A : Z → L.Sub Unit) (A' : Z → K.Sub Unit) : Prop :=
  ∀ (n : ℕ) (g : Fin n → Perm Site) z X, P X → rk (members A' g z ⊓ ψ X) = rk (members A g z ⊓ X)

theorem Twin.rk_le_of_descent (t : Twin ψ P A A') (hψ : Equivariant ψ) {P'} (h : Rich b P' A) (hP : Roomy P) (hP' : Roomy P') (le : P ≤ P')
    (desc : ∀ E R : L.Sub Unit, P' E → P.adjoin (fun p : Perm Site × Z => perm p.1 (A p.2)) R → ∀ ρ > 0, exc E R ≤ ρ ^ 2 →
      ∃ E₀, P E₀ ∧ exc E E₀ + exc E₀ R ≤ 4 * ρ)
    (g : Fin n → Perm Site) (z : Fin n → Z) {X} (nX : Neutral X) : rk (members A g z ⊓ X) ≤ rk (members A' g z ⊓ ψ X) := by
  obtain _ | n := n
  · exact (rk_le_card _).trans (by simp)
  suffices exc (ψ X) (members A' g z) ≤ exc X (members A g z) by
    rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, ψ.rk_eq, inf_comm, inf_comm X] at this; linarith
  obtain ⟨τ, hτ, τA⟩ := (SameRanks.of_pi (φ := ψ.toPartialRankEmbedding P) (A := fun p : Perm Site × Z => perm p.1 (A p.2)) (A' := fun p => perm p.1 (A' p.2))
    fun n p => t n (p · |>.1) (p · |>.2)).exists_adjoin
  have l := P.le_adjoin fun p : Perm Site × Z => perm p.1 (A p.2)
  have qA := P.adjoin_self fun p : Perm Site × Z => perm p.1 (A p.2)
  generalize (P.adjoin fun p : Perm Site × Z => perm p.1 (A p.2)) = Q at *
  have cS := Set.countable_iUnion fun k => b.countable.image (g k)
  have oB : On (⋃ k, g k '' b.sites) (members A g z) := (On _).pi fun k => On.mono (On.image (h.on _) _) (Set.subset_iUnion (g · '' b.sites) k)
  obtain ⟨S, cS, sub, oX⟩ := Site.exists_large ((Site.eventually_subset cS).and (eventually_on X))
  obtain ⟨Φ, hΦ, nΦ, pΦ, oΦ⟩ : ∃ Φ : L.Sub (Fin (n + 1) × Unit ⊕ Unit), IsPacking Φ ∧ Neutral Φ ∧ P Φ ∧ On Sᶜ Φ := by
    obtain ⟨Φ, hΦ, nΦ, pΦ⟩ := hP.packing (Fin (n + 1) × Unit)
    obtain ⟨f, o⟩ := exists_on_compl cS Φ
    exact ⟨_, hΦ.perm f, by simpa, hP.perm f _ pΦ, o⟩
  obtain ⟨T, cT, sub', oT⟩ := Site.exists_large ((Site.eventually_subset cS).and (eventually_on Φ))
  have qB f : Q (perm f (members A g z)) := by simpa [perm_mul] using Q.pi fun k => qA (f * g k, z k)
  have τB f : τ (perm f (members A g z)) = perm f (members A' g z) := by
    simp only [Lax.map_pi, ← perm_mul]
    exact (τ.map_pi fun k => qA (f * g k, z k)).trans (by simp only [τA (_, _)])
  have eqn E R (p : P' E) (q : Q R) ρ (r : ρ > 0) (e : exc E R ≤ ρ ^ 2) : exc (ψ E : K.Sub Unit) (τ R) ≤ 4 * ρ := by
    obtain ⟨E₀, p, e⟩ := desc E R p q ρ r e
    rw [← ψ.excess_hom_eq E, ← τ.exc_apply_apply (l p) q, hτ p] at e
    exact (excess_triangle₄ ..).trans e
  have key := ((h.probed hP' g z).pack oB hΦ nΦ (le pΦ) (On.mono oΦ (Set.compl_subset_compl.2 sub)) (sub.trans sub') oT).excess_image_le_excess hP'.perm
    (Bdl.pack nΦ.1 (Bdl.pi fun k => by simpa using h.bdl _)) ((On T).pack oT (On.mono oB (sub.trans sub'))) (Neutral.pack nΦ nX)
    ((On T).pack oT (On.mono oX sub')) cT ψ (hψ · _) τ eqn (fun f => by simpa only [Hom.map_pack] using Q.pack (l (hP.perm f _ pΦ)) (qB f))
    (B' := pack (ψ Φ) (members A' g z)) fun f => by
      have p := hP.perm f _ pΦ
      rw [Hom.map_pack, Hom.map_pack, pack, τ.map_map _ (Q.inf (l p) (Q.comap (qB f))), τ.map_inf (l p) (Q.comap (qB f)), τ.map_comap _ (qB f),
        τB, hτ p, ← hψ]; rfl
  have on {ι : Type} [Finite ι] {S} {X : L.Sub ι} (o : On S X) : On S (ψ X) :=
    have ⟨T, l, c, e⟩ := o; ⟨T, l, c, fun g h => by rw [← hψ, e g h]⟩
  have oB := On.mono oB sub
  have oB' : On S (members A' g z) := (on_iff cS).2 fun f e => by rw [← τB, On.fixed oB e]; simpa only [perm_one] using τB 1
  rwa [Hom.map_pack, (hΦ.hom _).excess_pack_eq_div_card (On.indep_compl (on oX) (on oΦ)) (On.indep_compl oB' (on oΦ)),
    hΦ.excess_pack_eq_div_card (On.indep_compl oX oΦ) (On.indep_compl oB oΦ), div_le_div_iff_of_pos_right (mod_cast Nat.card_pos)] at key

theorem Twin.rk_le (t : Twin ψ P A A') (hψ : Equivariant ψ) (h : Rich b P A) (hP : Roomy P) (g : Fin n → Perm Site) (z : Fin n → Z) {X}
    (nX : Neutral X) : rk (members A g z ⊓ X) ≤ rk (members A' g z ⊓ ψ X) :=
  t.rk_le_of_descent hψ h hP hP le_rfl (fun E R p _ ρ r e => ⟨E, p, by
    rw [excess_self₃]; rcases le_total ρ 1 with l | l <;> nlinarith [excess_le_rk₂ E R, rk_le_one E]⟩) g z nX

end GaussianFoundations.Probe
end
end

-- CodesAndCurves/Divisors/VisibleSets.lean
section
noncomputable section
namespace GaussianFoundations.Probe
open Filter Topology MeasureTheory Sheaf Places Parts Integers Set
variable {L : Lin} [World L] [Sheaves L] [Places L] {ι : Type} [Finite ι] {E E' : Set L.Place} {V : L.Div} {f g : L.Place → ℝ}

theorem visible_le : visible L ≤ MeasureSpace.toMeasurableSpace := MeasurableSpace.generateFrom_le fun _ h => h.1

theorem Visible.measurableSet (h : Visible E) : MeasurableSet E := visible_le _ h

theorem Visible.of_ae (h : Visible E) (m : MeasurableSet E') (e : ∀ᵐ v, v ∈ E ↔ v ∈ E') : Visible E' := by
  have : Visible (symmDiff E E') := .basic _ ⟨h.measurableSet.symmDiff m, Unit, inferInstance, ⊤, 0, 0, le_rfl, e.mono (by simp +contextual [mem_symmDiff])⟩
  simpa using h.symmDiff this

theorem visible_of_ae (h : Measurable[visible L] f) (m : Measurable g) (e : ∀ᵐ v, f v = g v) : Measurable[visible L] g :=
  fun _ s => Visible.of_ae (h s) (m s) (e.mono (by simp +contextual))

theorem visible_tail (F : L.Sheaf ι) (p : 0 ≤ V) (c : ℝ) : Measurable[visible L] fun v => tail F v (c * order V v) := by
  refine visible_of_ae (f := fun v => tail F v (order (max c 0 • V) v)) (measurable_of_Ioi fun t => .basic _
    ⟨measurable_id.tail (measurable_order _) measurableSet_Ioi, ι, ‹_›, F, _, t, smul_div_nonneg (le_max_right c 0) p, by simp⟩)
    (measurable_id.tail ((measurable_order V).const_mul c)) ((order_smul p (le_max_right c 0)).mono fun v e => ?_)
  simp [e, tail, max_mul_of_nonneg _ _ (order_nonneg V v)]

private theorem measurable_mean {α : Type} {_ : MeasurableSpace α} {F : L.Sheaf ι} {v : α → L.Place} {a : α → ℝ} (p : ∀ x, 0 ≤ a x)
    (h : ∀ t, Measurable fun x => tail F (v x) (t * a x)) (c : ℝ) : Measurable fun x => ∫ t in Ioc 0 1, c - tail F (v x) (t * a x) := by
  suffices Measurable fun x : α × ℝ => tail F (v x.1) (x.2 * a x.1) from (this.const_sub c).stronglyMeasurable.integral_prod_right'.measurable
  refine measurable_of_Ioi fun s => ?_
  convert MeasurableSet.iUnion fun r : ℚ => (h r (measurableSet_Ioi (a := s))).prod (measurableSet_Iio (a := (r : ℝ)))
  ext ⟨x, t⟩
  simp only [mem_preimage, mem_Ioi, mem_iUnion, mem_prod, mem_Iio]
  refine ⟨fun l => ?_, fun ⟨r, l, k⟩ => l.trans_le (antitone_tail _ _ (mul_le_mul_of_nonneg_right k.le (p x)))⟩
  obtain ⟨b, k, l⟩ := exists_lt_tail l
  obtain ⟨ε, e, small⟩ := exists_pos_mul_lt (sub_pos.2 k) (a x)
  obtain ⟨r, i, j⟩ := exists_rat_btwn (lt_add_of_pos_right t e)
  exact ⟨r, l.trans_le (antitone_tail _ _ (by nlinarith [p x])), i⟩

theorem visible_locDist (p : 0 ≤ V) {c : ℝ} (q : 0 ≤ c) (X Y : L.Sub ι) : Measurable[visible L] fun v => locDist v (c * order V v) X Y := by
  obtain ⟨B, b, s⟩ := exists_subbundle_seq_tendsto X
  obtain ⟨C, d, t⟩ := exists_subbundle_seq_tendsto Y
  have lim (v : L.Place) := ((continuous_locDist v (c * order V v) continuous_fst continuous_snd).tendsto (X, Y)).comp (s.prodMk_nhds t)
  simp only [Function.comp_def] at lim
  refine @measurable_of_tendsto_metrizable _ _ (visible L) _ _ _ _ (fun n v => locDist v (c * order V v) (B n) (C n)) _ (fun n => ?_)
    (tendsto_pi_nhds.2 lim)
  simp only [locDist_eq, locRk, sumRk_eq _ _ (b n) (d n), intervalIntegral.integral_of_le zero_le_one]
  exact (((measurable_mean (fun v => mul_nonneg q (order_nonneg V v))
    (fun t => by simpa only [mul_assoc] using visible_tail _ p (t * c)) _).const_mul _).sub_const _).sub_const _

theorem visible_dist_val (X Y : L.Sub ι) : Measurable[visible L] fun v => dist (val v X) (val v Y) :=
  visible_of_ae (visible_locDist (le_refl 0) le_rfl X Y) (continuous_dist_val X Y).measurable <|
    (ae_tailOf_zero (.fst + .snd) (X.prod Y)).mono fun v e => by simp [locDist, e, dist_eq_two_mul_excess, exc, Lin.Sub.sup_eq_map]; ring

theorem good_support (h : Good f) (k : Good g) (p : ∀ v, 0 ≤ g v) : Good ({v | 0 < f v}.indicator g) := by
  have (m : ℕ) : Good (m • f) := by induction m with | zero => simpa using .zero | succ m ih => exact succ_nsmul f m ▸ ih.add h
  refine .of_dominated (fun m => ((this m).sup .zero).inf k) k.integrable (fun m v => by simp; grind) fun v => tendsto_const_nhds.congr' ?_
  obtain l | l := lt_or_ge 0 (f v)
  · exact ((tendsto_natCast_atTop_atTop.atTop_mul_const l).eventually_ge_atTop (g v)).mono fun m e => by simp [l, e]
  · exact .of_forall fun m => by simp [l, mul_nonpos_of_nonneg_of_nonpos m.cast_nonneg l, p]

theorem good_iUnion {E : ℕ → Set L.Place} (h : ∀ n, Good ((E n).indicator (order V))) : Good ((⋃ n, E n).indicator (order V)) := by
  classical
  refine .of_dominated (U := fun m => (accumulate E m).indicator (order V)) (fun m => ?_) (integrable_order V).abs
    (fun m v => norm_indicator_le_norm_self (order V) v) fun v => ?_
  · induction m with
    | zero => simpa using h 0
    | succ m ih => exact (ih.sup (h (m + 1))).congr (.of_forall fun v => by
        have := order_nonneg V v; simp only [accumulate_succ, Pi.sup_apply, indicator_apply, mem_union]; grind)
  · rw [← iUnion_accumulate]; exact (monotone_accumulate.tendsto_indicator _ _ v).mono_right (pure_le_nhds _)

theorem Visible.good (h : Visible E) (p : 0 ≤ V) : Good (E.indicator (order V)) := by
  classical
  induction h with
  | empty => exact Good.zero.congr (by simp)
  | compl E _ h => rw [indicator_compl]; exact (Good.order p).sub h
  | iUnion E _ h => exact good_iUnion h
  | basic E h =>
    obtain ⟨-, ι, _, F, U, t, q, e⟩ := h
    obtain l | l := lt_or_ge t (sheafCorank F)
    · exact (Good.order p).congr (e.mono fun v e => by simp [e, l.trans_le (corank_le_tail ..)])
    obtain _ | _ := isEmpty_or_nonempty ι
    · have (v : L.Place) (a : ℝ) : tail F v a ≤ t := (tail_le_card ..).trans (by simpa using (sheafCorank_nonneg F).trans l)
      exact Good.zero.congr (e.mono fun v e => by simp [e, this])
    obtain ⟨s, -, k, lim⟩ := exists_seq_strictAnti_tendsto t
    refine (good_iUnion fun n => good_support ((Good.quantile (l.trans_lt (k n)) (add_nonneg q p)).sub (.order q)) (.order p) (order_nonneg V)).congr ?_
    filter_upwards [e, ae_lt_quantile_iff F, order_add q p] with v e iff add
    obtain z | z := (order_nonneg V v).eq_or_lt
    · simp [indicator_apply, ← z]
    have : (∃ n, s n < tail F v (order U v)) ↔ v ∈ E := ⟨fun ⟨n, h⟩ => e.2 ((k n).trans h), fun h => (lim.eventually_lt_const (e.1 h)).exists⟩
    simp [indicator_apply, add, z, iff _ (l.trans_lt (k _)) _ (order_nonneg U v), this]

end GaussianFoundations.Probe
end
end

-- CodesAndCurves/Divisors/SimpleFunctions.lean
section
noncomputable section
namespace GaussianFoundations.Parts
open Filter MeasureTheory Places Probe Set
variable {L : Lin} [World L] [Sheaves L] [Places L] {α β γ : Type} {U V : L.Div}

def signed (V : L.Div) : L.Place → ℝ := order V⁺ - order V⁻

theorem signed_sub (p : 0 ≤ U) (q : 0 ≤ V) : ∀ᵐ v, signed (U - V) v = order U v - order V v := by
  filter_upwards [order_add (posPart_nonneg (U - V)) q, order_add p (negPart_nonneg (U - V))] with v a b
  rw [sub_eq_sub_iff_add_eq_add.1 (posPart_sub_negPart (U - V))] at a
  rw [signed, Pi.sub_apply]; linarith

theorem signed_add (U V : L.Div) : ∀ᵐ v, signed (U + V) v = signed U v + signed V v := by
  filter_upwards [signed_sub (add_nonneg (posPart_nonneg U) (posPart_nonneg V)) (add_nonneg (negPart_nonneg U) (negPart_nonneg V)),
    order_add (posPart_nonneg U) (posPart_nonneg V), order_add (negPart_nonneg U) (negPart_nonneg V)] with v e a b
  simpa only [a, b, add_sub_add_comm, posPart_sub_negPart, signed, Pi.sub_apply] using e

@[simp] theorem signed_neg (V : L.Div) : signed (-V) = -signed V := by simp [signed]

@[simp] theorem signed_zero : signed (0 : L.Div) = 0 := by simp [signed]

theorem signed_of_nonneg (p : 0 ≤ V) : ∀ᵐ v, signed V v = order V v := by
  filter_upwards [signed_sub p le_rfl, order_add p le_rfl] with v a b using by simp_all

theorem signed_smul (c : ℝ) (V : L.Div) : ∀ᵐ v, signed (c • V) v = c * signed V v := by
  wlog p : 0 ≤ c
  · simpa [show -c • V = -(c • V) from neg_smul c V] using this (L := L) (-c) V (by linarith)
  filter_upwards [signed_sub (smul_div_nonneg p (posPart_nonneg V)) (smul_div_nonneg p (negPart_nonneg V)),
    order_smul (posPart_nonneg V) p, order_smul (negPart_nonneg V) p] with v e a b
  rwa [a, b, ← smul_sub c V⁺ V⁻, ← mul_sub, posPart_sub_negPart] at e

theorem signed_inf (U V : L.Div) : ∀ᵐ v, signed (U ⊓ V) v = min (signed U v) (signed V v) := by
  have p : 0 ≤ U - U ⊓ V := by simp
  have q : 0 ≤ V - U ⊓ V := by simp
  filter_upwards [signed_add (U - U ⊓ V) (U ⊓ V), signed_add (V - U ⊓ V) (U ⊓ V), signed_of_nonneg p, signed_of_nonneg q, order_inf p q,
    signed_of_nonneg (le_refl (0 : L.Div))] with v a b c d e z
  rw [← inf_sub, sub_self] at e
  simp only [sub_add_cancel, signed_zero, Pi.zero_apply] at a b z; grind

theorem integral_signed (V : L.Div) : ∫ v, signed V v = ddeg V := by
  rw [signed, integral_sub' (integrable_order _) (integrable_order _), integral_order (posPart_nonneg V), integral_order (negPart_nonneg V),
    ← map_sub, posPart_sub_negPart]

structure Simple (D : L.Place → α) : Prop where
  fibre (a) : Visible (D ⁻¹' {a})
  finite : (range D).Finite

namespace Simple
variable {D : L.Place → α} {E : L.Place → β}

theorem of (D : @SimpleFunc _ (visible L) α) : Simple D := let _ := visible L; ⟨D.2, D.3⟩

theorem const (a : α) : Simple fun _ : L.Place => a := let _ := visible L; of (.const _ a)

theorem indicator {E : Set L.Place} (h : Visible E) (V : L.Div) : Simple (E.indicator fun _ => V) :=
  let _ := visible L; of (.piecewise E h (.const _ V) 0)

theorem map₂ (f : α → β → γ) (h : Simple D) (k : Simple E) : Simple fun v => f (D v) (E v) :=
  let _ := visible L; of ((SimpleFunc.pair ⟨D, h.1, h.2⟩ ⟨E, k.1, k.2⟩).map f.uncurry)

theorem ae (h : Simple D) {p : α → L.Place → Prop} (e : ∀ a, ∀ᵐ v, p a v) : ∀ᵐ v, p (D v) v :=
  (h.2.eventually_all.2 fun a _ => e a).mono fun v e => e _ ⟨v, rfl⟩

theorem good {D : L.Place → L.Div} (h : Simple D) : Good fun v => signed (D v) v := by
  classical
  refine (Finset.sum_induction (s := h.2.toFinset) _ Good (fun _ _ => .add) .zero
    fun V _ => ((h.1 V).good (posPart_nonneg V)).sub ((h.1 V).good (negPart_nonneg V))).congr (.of_forall fun v => ?_)
  simp [indicator_apply, signed]

end Simple

variable (L) in
def simples : Submodule ℝ (L.Place × (Degrees.divisors L).P → ℝ) :=
  { carrier := {g | ∃ D : L.Place → L.Div, Simple D ∧ (fun p => (D p.1).1 p.2) = g}
    zero_mem' := ⟨_, .const 0, rfl⟩, add_mem' := by rintro _ _ ⟨_, h, rfl⟩ ⟨_, k, rfl⟩; exact ⟨_, h.map₂ (· + ·) k, rfl⟩
    smul_mem' := by rintro c _ ⟨_, h, rfl⟩; exact ⟨_, .map₂ (· • ·) (.const c) h, rfl⟩ }

def Simple.div {D : L.Place → L.Div} (h : Simple D) : simples L := ⟨_, D, h, rfl⟩

def term (D : simples L) (v : L.Place) : L.Div := ⟨fun p => D.1 (v, p), by obtain ⟨_, D, -, rfl⟩ := D; exact (D v).2⟩

theorem simple_term (D : simples L) : Simple (term D) := by obtain ⟨_, D, h, rfl⟩ := D; exact h

def depth (D : simples L) (v : L.Place) : ℝ := signed (term D v) v

theorem good_depth (D : simples L) : Good (depth D) := (simple_term D).good

@[simp] theorem depth_zero : depth (0 : simples L) = 0 := signed_zero

@[simp] theorem depth_neg (D : simples L) : depth (-D) = -depth D := funext fun v => congrFun (signed_neg (term D v)) v

theorem depth_add (D E : simples L) : ∀ᵐ v, depth (D + E) v = depth D v + depth E v :=
  (simple_term D).ae fun U => (simple_term E).ae (signed_add U)

theorem depth_mono {D E : simples L} (l : D ≤ E) : depth D ≤ᵐ[volume] depth E :=
  ((simple_term D).ae fun U => (simple_term E).ae (signed_inf U)).mono fun v e => by
    rw [inf_eq_left.2 (Lin.Div.le_def.2 fun p => l (v, p))] at e; exact e.trans_le (min_le_right ..)

variable (L) in
def divisors : Divisors where
  P := _
  group := simples L
  sup_mem := by rintro _ _ ⟨_, h, rfl⟩ ⟨_, k, rfl⟩; exact ⟨_, h.map₂ (· ⊔ ·) k, rfl⟩
  degree := ⟨⟨fun D => ∫ v, depth D v, fun D E => (integral_congr_ae (depth_add D E)).trans (integral_add (good_depth D).integrable (good_depth E).integrable)⟩,
    fun c D => (integral_congr_ae ((simple_term D).ae (signed_smul c))).trans (integral_const_mul c (depth D))⟩
  degree_nonneg D h := integral_nonneg_of_ae (depth_zero (L := L) ▸ depth_mono h)

theorem depth_inf (D E : (divisors L).group) : ∀ᵐ v, depth (D ⊓ E : (divisors L).group) v = min (depth D v) (depth E v) :=
  (simple_term D).ae fun U => (simple_term E).ae (signed_inf U)

end GaussianFoundations.Parts
end
end

-- CodesAndCurves/Divisors/VisibleOffsets.lean
section
noncomputable section
namespace GaussianFoundations.Parts
open Filter Topology MeasureTheory Places Probe Set
variable {α X : Type} {Z : Flow} {t : Finset Z}

theorem measurable_choice {_ : MeasurableSpace X} {g : Z → X → ℝ} (m : ∀ τ, Measurable (g τ)) {σ : X → Z} (h : Measurable σ) (k : ∀ v, σ v ∈ t) :
    Measurable fun v => g (σ v) v := by
  classical
  simpa [indicator_apply, k] using t.measurable_sum fun τ _ => (m τ).indicator (h (measurableSet_singleton τ))

theorem exists_best {_ : MeasurableSpace X} {g : Z → X → ℝ} (m : ∀ τ, Measurable (g τ)) (n : t.Nonempty) :
    ∃ σ : X → Z, Measurable σ ∧ (∀ v, σ v ∈ t) ∧ ∀ v, ∀ τ ∈ t, g (σ v) v ≤ g τ v := by
  induction n using Finset.Nonempty.cons_induction with
  | singleton τ => exact ⟨fun _ => τ, by simp⟩
  | cons τ t _ _ ih =>
    obtain ⟨σ, h, k, l⟩ := ih
    exact ⟨fun v => if g τ v < g (σ v) v then τ else σ v, .ite (measurableSet_lt (m τ) (measurable_choice m h k)) measurable_const h,
      by grind, by grind⟩

theorem exists_greedy {Q : Type} (s : Finset α) (N : ℕ) (ok : Q → Prop) (d : α → Q → ℕ → ℝ) (m : α → ℝ)
    (h : ∀ a (u : ℕ → ℝ), ∃ q, ok q ∧ ∑ j ∈ .range N, u j * d a q j ≤ 0 ∧ ∀ j, |d a q j| ≤ m a) :
    ∃ q : α → Q, (∀ a, ok (q a)) ∧ ∑ j ∈ .range N, (1 / 2) ^ j * (∑ a ∈ s, d a (q a) j) ^ 2 ≤ 2 * ∑ a ∈ s, m a ^ 2 := by
  classical
  induction s using Finset.cons_induction with
  | empty => choose q o _ using (h · 0); exact ⟨q, o, by simp⟩
  | cons a s n ih =>
    obtain ⟨q, o, l⟩ := ih
    obtain ⟨r, o', k, b⟩ := h a fun j => 2 * (1 / 2) ^ j * ∑ a ∈ s, d a (q a) j
    refine ⟨Function.update q a r, fun c => by by_cases e : c = a <;> simp [*], ?_⟩
    have e j : ∑ c ∈ s, d c (Function.update q a r c) j = ∑ c ∈ s, d c (q c) j :=
      Finset.sum_congr rfl fun c m => by rw [Function.update_of_ne (ne_of_mem_of_not_mem m n)]
    have i := add_le_add (add_le_add l k) (mul_le_mul_of_nonneg_right (sum_geometric_two_le N) (sq_nonneg (m a)))
    rw [Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib] at i
    simp only [Finset.sum_cons, e, Function.update_self]
    refine le_trans (Finset.sum_le_sum fun j _ => ?_) (i.trans_eq (by ring))
    linarith [mul_le_mul_of_nonneg_left (sq_le_sq.2 ((b j).trans (le_abs_self _))) (show (0 : ℝ) ≤ (1 / 2) ^ j by positivity)]

variable {L : Lin} [World L] [Sheaves L] [Places L] {V : L.Div} {f : L.Place → ℝ} {G : Set L.Place}

structure Test (f : L.Place → ℝ) : Prop where
  measurable : Measurable f
  mem (v) : f v ∈ Icc 0 1

theorem Test.integrable (h : Test f) (V : L.Div) : Integrable fun v => order V v * f v :=
  (integrable_order V).mul_bdd (c := 1) h.1.aestronglyMeasurable (.of_forall fun v => (abs_of_nonneg (h.2 v).1).trans_le (h.2 v).2)

theorem Test.integral_mem (h : Test f) (p : 0 ≤ V) (G) : ∫ v in G, order V v * f v ∈ Icc 0 (ddeg V) :=
  have q v := mul_nonneg (order_nonneg V v) (h.2 v).1
  ⟨integral_nonneg q, (setIntegral_le_integral (h.integrable V) (.of_forall q)).trans <|
    (integral_mono (h.integrable V) (integrable_order V) fun v => mul_le_of_le_one_right (order_nonneg V v) (h.2 v).2).trans_eq (integral_order p)⟩

structure Choice (t : Finset Z) (q : Set L.Place × (L.Place → Z)) : Prop where
  givenSet : Visible q.1
  offset : Measurable[visible L] q.2
  mem (v) : q.2 v ∈ t

theorem exists_choice (N : ℕ) (u : ℕ → ℝ) (ne : t.Nonempty) (p : 0 ≤ V) {g : ℕ → Z → L.Place → ℝ} (m : ∀ j τ, Measurable[visible L] (g j τ))
    (b : ∀ j τ v, g j τ v ∈ Icc 0 1) (e : MeasurableSet G) {σ : L.Place → Z} (h : Measurable σ) (k : ∀ v, σ v ∈ t) :
    ∃ q, Choice t q ∧ letI d j := (∫ v in q.1, order V v * g j (q.2 v) v) - ∫ v in G, order V v * g j (σ v) v
      ∑ j ∈ .range N, u j * d j ≤ 0 ∧ ∀ j, |d j| ≤ ddeg V := by
  let c τ v := ∑ j ∈ .range N, u j * g j τ v
  have n τ : Measurable[visible L] (c τ) := Finset.measurable_sum _ fun j _ => (m j τ).const_mul _
  obtain ⟨ρ, h', k', best⟩ := exists_best n ne
  have e' : Visible {v | c (ρ v) v < 0} := measurable_choice n h' k' measurableSet_Iio
  have test {σ : L.Place → Z} (h : Measurable σ) (k : ∀ v, σ v ∈ t) j : Test fun v => g j (σ v) v :=
    ⟨measurable_choice (fun τ => (m j τ).mono visible_le le_rfl) h k, fun _ => b ..⟩
  have sum {σ : L.Place → Z} (h : Measurable σ) (k : ∀ v, σ v ∈ t) {G} (e : MeasurableSet G) : Integrable (G.indicator fun v => order V v * c (σ v) v) ∧
      ∑ j ∈ .range N, u j * ∫ v in G, order V v * g j (σ v) v = ∫ v, G.indicator (fun v => order V v * c (σ v) v) v := by
    have i j (_ : j ∈ Finset.range N) := ((test h k j).integrable V).const_mul (u j)
    simp only [c, Finset.mul_sum, mul_left_comm (order V _), integral_indicator e, ← integral_const_mul]
    exact ⟨(integrable_finsetSum _ i).indicator e, (integral_finsetSum _ fun j l => (i j l).restrict).symm⟩
  have r := h'.mono visible_le le_rfl
  refine ⟨({v | c (ρ v) v < 0}, ρ), ⟨e', h', k'⟩, ?_, fun j => ?_⟩
  · simp only [mul_sub, Finset.sum_sub_distrib, sub_nonpos]
    rw [(sum h k e).2, (sum r k' e'.measurableSet).2]
    refine integral_mono (sum r k' e'.measurableSet).1 (sum h k e).1 fun v => ?_
    simp only [indicator_mul_right]
    have := best v _ (k v)
    classical exact mul_le_mul_of_nonneg_left (by simp only [indicator_apply, mem_ofPred_eq]; split_ifs <;> linarith) (order_nonneg V v)
  · have x := (test h k j).integral_mem p G
    have y := (test r k' j).integral_mem p {v | c (ρ v) v < 0}
    exact abs_sub_le_of_nonneg_of_le y.1 y.2 x.1 x.2

variable {b : Bounds Z} {A : Z → L.Sub Unit} (S : Spread b A α)

def mean (P : ℝ) (G : α → Set L.Place) (f : α → L.Place → ℝ) : ℝ := ∑ a ∈ S.s P, ∫ v in G a, order (S.V P a) v * f a v

theorem exists_choices {γ : Type} [Countable γ] [Nonempty γ] {g : γ → ℝ → α → Z → L.Place → ℝ} (m : ∀ j P a τ, Measurable[visible L] (g j P a τ))
    (b : ∀ j P a τ v, g j P a τ v ∈ Icc 0 1) {σ : ℝ → α → L.Place → Z} {t : ℝ → Finset Z} (n : ∀ P, (t P).Nonempty) (h : ∀ P a, Measurable (σ P a))
    (k : ∀ P a v, σ P a v ∈ t P) : ∃ q : ℝ → α → Set L.Place × (L.Place → Z), (∀ P a, Choice (t P) (q P a)) ∧ ∀ j, Tendsto (fun P =>
      mean S P (fun a => (q P a).1) (fun a v => g j P a ((q P a).2 v) v) - mean S P (S.givenSet P) fun a v => g j P a (σ P a v) v) atTop (𝓝 0) := by
  obtain ⟨e, onto⟩ := exists_surjective_nat γ
  choose q c l using fun P : ℝ => exists_greedy (S.s P) ⌈P⌉₊ (Choice (t P)) (fun a q j => (∫ v in q.1, order (S.V P a) v * g (e j) P a (q.2 v) v) -
      ∫ v in S.givenSet P a, order (S.V P a) v * g (e j) P a (σ P a v) v) (fun a => ddeg (S.V P a))
    fun a u => exists_choice _ u (n P) (S.nonneg P a) (fun j => m (e j) P a) (fun j => b (e j) P a) (S.measurableSet P a) (h P a) (k P a)
  refine ⟨q, c, onto.forall.2 fun j => squeeze_zero_norm' ((eventually_gt_atTop (j : ℝ)).mono fun P p => Real.abs_le_sqrt ?_)
    (((S.small.const_mul 2).div_const ((1 / 2) ^ j)).sqrt.mono_right (by simp))⟩
  rw [le_div_iff₀' (by positivity), mean, mean, ← Finset.sum_sub_distrib]
  exact ((Finset.single_le_sum (fun _ _ => by positivity) (Finset.mem_range.2 (Nat.lt_ceil.2 p))).trans (l P) :)

end GaussianFoundations.Parts
end
end

-- CodesAndCurves/Divisors/MeasurableOffsets.lean
section
noncomputable section
namespace GaussianFoundations.Parts
end GaussianFoundations.Parts
section
open GaussianFoundations GaussianFoundations.Parts
open Filter Topology MeasureTheory Sheaf Places Probe Integers Set
variable {L L' : Lin} [World L] [Sheaves L] [Places L] [World L'] {α : Type} {Z : Flow} {X Y : L.Sub Unit}

theorem GaussianFoundations.Parts.mul_locDist_le (v : L.Place) {a a' : ℝ} (p : 0 ≤ a) (p' : 0 ≤ a') (x : Bdl X) (y : Bdl Y) :
    a * locDist v a X Y ≤ a' * locDist v a' X Y + 4 * |a - a'| := by
  have l := (le_abs_self _).trans ((abs_lenTo_sub_le (sheaf X ⊔ sheaf Y) v a a').trans (mul_le_of_le_one_left (abs_nonneg _) (rk_le_one _)))
  have r (X : L.Sub Unit) := mul_le_mul (neg_le_abs (a - a')) (rk_le_one X) (rk_nonneg X) (abs_nonneg _)
  rw [← mul_locRk v p x y, ← mul_locRk v p' x y] at l
  simp only [locDist_eq]; linarith [r X, r Y]

theorem GaussianFoundations.Probe.Cuts.lenDist_le (C : Cuts L L') {V : L.Div} {E} (p : 0 ≤ V) (e : Visible E) {t : ℝ} (q : 0 ≤ t) (x : Bdl X) (y : Bdl Y) :
    lenDist (t • C.cut V E) (C.φ X) (C.φ Y) ≤ t * ∫ v in E, order V v * locDist v (t * order V v) X Y := by
  have o v := mul_nonneg q (order_nonneg V v)
  by_cases z : ddeg (t • C.cut V E) = 0
  · rw [lenDist, z, zero_mul]; exact mul_nonneg q (integral_nonneg fun v => mul_nonneg (order_nonneg V v) (locDist_nonneg ..))
  have i := (integrable_order V).const_mul t
  have l : lenAt (t • C.cut V E) (.fst + .snd) ((C.φ X).prod (C.φ Y)) = ∫ v in E, lenTo (sheaf X ⊔ sheaf Y) v (t * order V v) := by
    rw [← C.cut_smul, ← Lax.map_prod, C.lenAt_cut _ (smul_div_nonneg q p) e (Bdl.prod x y), sheaf_prod x y, ← Lin.Sub.sup_eq_map,
      ← integral_indicator e.measurableSet]
    exact integral_congr_ae ((order_smul p q).mono fun v h => by by_cases m : v ∈ E <;> simp [m, h])
  have k v : t * (order V v * locDist v (t * order V v) X Y) = 2 * lenTo (sheaf X ⊔ sheaf Y) v (t * order V v) - (rk X + rk Y) * (t * order V v) := by
    rw [← mul_locRk v (o v) x y, locDist_eq]; ring
  rw [← integral_const_mul, funext k, integral_sub ((integrable_lenTo _ i).const_mul _).restrict (i.const_mul _).restrict]
  simp only [integral_const_mul]
  rw [← l, ← C.divisorDegree_cut p e, ← smul_eq_mul t, ← map_smul, lenDist, distAt, Emb.rk_eq, Emb.rk_eq]; apply le_of_eq; field_simp; ring

variable {b : Bounds Z} {A : Z → L.Sub Unit} (S : Spread b A α)

theorem GaussianFoundations.Parts.mean_le (P G) {f g : α → L.Place → ℝ} (h : ∀ a, Test (f a)) (k : ∀ a, Test (g a)) {c d r : ℝ}
    (l : ∀ a ∈ S.s P, ∀ v, c * (order (S.V P a) v * f a v) ≤ d * (order (S.V P a) v * g a v) + r * order (S.V P a) v) :
    c * mean S P G f ≤ d * mean S P G g + r * mean S P G 1 := by
  simp only [mean, Finset.mul_sum, ← Finset.sum_add_distrib, ← integral_const_mul, Pi.one_apply, mul_one]
  refine Finset.sum_le_sum fun a m => ?_
  have i := (((k a).integrable (S.V P a)).const_mul d).restrict (s := G a)
  have j := ((integrable_order (S.V P a)).const_mul r).restrict (s := G a)
  exact (integral_mono (((h a).integrable _).const_mul c).restrict (i.add j) (l a m)).trans_eq (integral_add i j)

def GaussianFoundations.Parts.miss (c : ℝ) (z : Z) (P : ℝ) (a : α) (σ : Z) (v : L.Place) : ℝ := locDist v (c * order (S.V P a) v) (A z) (A (z * σ * Z.real (-P)))

theorem GaussianFoundations.Parts.miss_mem (c z P a σ v) : miss S c z P a σ v ∈ Icc 0 1 := ⟨locDist_nonneg .., (locDist_le_card ..).trans (by simp)⟩

def GaussianFoundations.Parts.cost (P : ℝ) (G : α → Set L.Place) (σ : α → L.Place → Z) (c : ℝ) (z : Z) : ℝ := c * mean S P G fun a v => miss S c z P a (σ a v) v

variable (f : b.Fits b.height A)
include f

theorem GaussianFoundations.Parts.cost_offset_perturbation_le {P} (G) {σ σ' : α → L.Place → Z} (m : ∀ a, Measurable (σ a)) (m' : ∀ a, Measurable (σ' a)) {c c' r : ℝ} (p : 0 ≤ c) (p' : 0 ≤ c') {z z'}
    (d : dist (A z) (A z') ≤ r) (e : ∀ a ∈ S.s P, ∀ v, dist (A (z' * σ a v)) (A (z' * σ' a v)) ≤ r) :
    cost S P G σ c z ≤ cost S P G σ' c' z' + (4 * |c - c'| + 3 * c' * r) * mean S P G 1 := by
  have test {σ : L.Place → Z} (m : Measurable σ) c z a : Test fun v => miss S c z P a (σ v) v :=
    ⟨measurable_locDist' (X := fun _ => A z) (Y := fun σ => A (z * σ * Z.real (-P))) continuous_const (f.continuous.comp (by fun_prop))
      measurable_id ((measurable_order _).const_mul c) m, fun _ => miss_mem ..⟩
  refine mean_le S P G (fun a => test (m a) ..) (fun a => test (m' a) ..) fun a s v => ?_
  have o := order_nonneg (S.V P a) v
  have i := mul_locDist_le v (mul_nonneg p o) (mul_nonneg p' o) (f.bdl z) (f.bdl (z * σ a v * Z.real (-P)))
  have j : miss S c' z P a (σ a v) v ≤ miss S c' z' P a (σ' a v) v + 3 * r := (locDist_le_add ..).trans <| add_le_add_right (by
    rw [f.dist_mul]; linarith [e a s v, f.dist_mul z z' (σ a v), dist_triangle (A (z * σ a v)) (A (z' * σ a v)) (A (z' * σ' a v))]) _
  rw [← sub_mul, abs_mul, abs_of_nonneg o] at i
  unfold miss at *; linarith [mul_le_mul_of_nonneg_left j (mul_nonneg p' o)]

theorem GaussianFoundations.Parts.exists_nets (ne : b.offsets.Nonempty) : ∃ (t : ℝ → Finset Z) (ρ : ℝ → Z → Z), (∀ P, ↑(t P) ⊆ b.offsets ∧ Measurable (ρ P) ∧ ∀ σ, ρ P σ ∈ t P) ∧
    ∀ r > 0, ∀ᶠ P in atTop, ∀ σ ∈ b.offsets, ∀ z, dist (A (z * ρ P σ)) (A (z * σ)) ≤ r := by
  choose t s cover using fun P : ℝ => b.isCompact.elim_nhds_subcover (Metric.ball · (Real.exp (-P))) fun σ _ => Metric.ball_mem_nhds σ (Real.exp_pos _)
  simp only [subset_def, mem_iUnion, exists_prop, Metric.mem_ball'] at cover
  choose ρ m k l using fun P => exists_best (t := t P) (g := fun τ σ : Z => dist τ σ) (by fun_prop) ((cover P _ ne.some_mem).imp fun _ => And.left)
  refine ⟨t, ρ, fun P => ⟨s P, m P, k P⟩, fun r p => ?_⟩
  obtain ⟨δ, q, u⟩ := Metric.uniformContinuous_iff.1 f.uniformContinuous r p
  filter_upwards [Real.tendsto_exp_neg_atTop_nhds_zero.eventually_lt_const q] with P e σ h z
  obtain ⟨τ, i, d⟩ := cover P σ h
  exact (u (by rw [dist_mul_left]; linarith [l P σ τ i])).le

theorem GaussianFoundations.Parts.exists_visible : ∃ (t : ℝ → Finset Z) (G : ℝ → α → Set L.Place) (σ : ℝ → α → L.Place → Z), (∀ P, ↑(t P) ⊆ b.offsets) ∧
    (∀ P a, Choice (t P) (G P a, σ P a)) ∧ (∀ᶠ P in atTop, 0 < mean S P (G P) 1) ∧ ∀ ε > 0, ∀ z, ∀ η > ε, ∀ᶠ P in atTop,
      cost S P (G P) (σ P) (b.depth ε * Z.exp z / mean S P (G P) 1) z ≤ b.depth ε * Z.exp z * η := by
  obtain ⟨t, ρ, h, fine⟩ := exists_nets f <| by
    obtain ⟨P, e⟩ := S.mass.exists
    obtain ⟨a, m, n⟩ := Finset.exists_ne_zero_of_sum_ne_zero (e.trans_ne one_ne_zero)
    obtain ⟨v, -⟩ := exists_ne_zero_of_integral_ne_zero n
    exact ⟨_, S.mem v m⟩
  let u := TopologicalSpace.denseSeq Z
  have meas P a : Measurable fun v => ρ P (S.offset P a v) := (h P).2.1.comp (S.measurable P a)
  obtain ⟨q, k, lim⟩ := exists_choices S (g := fun j : Option (ℚ × ℕ) => j.elim 1 fun j => miss S |j.1| (u j.2))
    (Option.rec (fun _ _ _ => measurable_const) fun _ P a _ => visible_locDist (S.nonneg P a) (abs_nonneg _) _ _)
    (Option.rec (by simp) fun _ => miss_mem S _ _) (fun P => ⟨_, (h P).2.2 1⟩) meas fun P _ _ => (h P).2.2 _
  have mass : ∀ᶠ P in atTop, mean S P (S.givenSet P) 1 = 1 := by simpa only [mean, Pi.one_apply, mul_one] using S.mass
  have one : Tendsto (fun P => mean S P (fun a => (q P a).1) 1) atTop (𝓝 1) :=
    tendsto_sub_nhds_zero_iff.1 ((lim none).congr' (mass.mono fun P e => congrArg (_ - ·) e))
  have pos := one.eventually_const_lt one_pos
  refine ⟨t, _, _, fun P => (h P).1, k, pos, fun ε e z η l => ?_⟩
  have p := mul_pos (b.depth_pos e) (Z.exp_pos z)
  have cross := S.crosses ε e z
  generalize b.depth ε * Z.exp z = c at *
  obtain ⟨r, r0, small⟩ := exists_pos_mul_lt (mul_pos p (sub_pos.2 l)) (8 + 7 * c)
  obtain ⟨c', lo, hi⟩ := exists_rat_btwn (max_lt p (sub_lt_self c r0))
  rw [max_lt_iff] at lo
  obtain ⟨n, d : dist (A z) (A (u n)) < r⟩ := (TopologicalSpace.denseRange_denseSeq Z).exists_mem_open
    (isOpen_lt ((continuous_const (y := A z)).dist f.continuous) (continuous_const (y := r))) ⟨z, by simpa⟩
  have near : |c - c'| < r := by rw [abs_of_pos (sub_pos.2 hi)]; linarith
  have err := ((lim (some (c', n))).const_mul (c' : ℝ)).add
    ((((((tendsto_const_nhds (x := c)).div one one_ne_zero).sub_const (c' : ℝ)).abs.const_mul 4).add_const (3 * c' * r)).mul one)
  filter_upwards [err.eventually_le_const (u := 4 * r + 3 * c * r) (by simp; nlinarith), pos, mass, fine r r0, cross (ε + r) (by linarith)]
    with P err pos mass fine cross
  have i := cost_offset_perturbation_le S f (P := P) (fun a => (q P a).1) (fun a => (k P a).2.mono visible_le le_rfl) (fun a => (k P a).2.mono visible_le le_rfl)
    (div_pos p pos).le lo.1.le d.le (by simp [r0.le])
  have j := cost_offset_perturbation_le S f (S.givenSet P) (meas P) (S.measurable P) lo.1.le p.le ((dist_comm ..).trans_le d.le) fun a m v => fine _ (S.mem v m) z
  have w : cost S P (S.givenSet P) (S.offset P) c z ≤ c * (ε + r) := mul_le_mul_of_nonneg_left cross p.le
  rw [mass, abs_sub_comm] at j
  simp only [Option.elim, abs_of_pos lo.1, Pi.div_apply] at err
  unfold cost at *; linarith

theorem GaussianFoundations.Parts.windows (S : Spread b A α) (C : Cuts L L') : Nonempty (Windows b fun z => C.φ (A z)) := by
  obtain ⟨t, G, σ, sub, k, pos, cross⟩ := exists_visible S f
  have e P a τ : Visible (G P a ∩ σ P a ⁻¹' {τ}) := (k P a).1.inter ((k P a).2 (measurableSet_singleton τ))
  have sum P a {g : Z → L.Place → ℝ} (i : ∀ τ, Integrable (g τ)) : ∑ τ ∈ t P, ∫ v in G P a ∩ σ P a ⁻¹' {τ}, g τ v = ∫ v in G P a, g (σ P a v) v := by
    classical
    have m τ := Visible.measurableSet ((k P a).2 (measurableSet_singleton τ))
    simp only [← setIntegral_indicator (m _)]
    rw [← integral_finsetSum _ fun τ _ => ((i τ).indicator (m τ)).restrict]; simp [indicator_apply, (k P a).3]
  let U P (x : α × Z) := |mean S P (G P) 1|⁻¹ • C.cut (S.V P x.1) (G P x.1 ∩ σ P x.1 ⁻¹' {x.2})
  have p P x : 0 ≤ U P x := smul_nonneg (by positivity) (C.nonneg _ (S.nonneg _ _))
  have d {P P' x y} (h : x.1 ≠ y.1 ∨ P = P' ∧ x ≠ y) : U P x ⊓ U P' y = 0 := smul_inf_smul (by positivity) (by positivity) <|
    C.cut_inf (S.nonneg _ _) (S.nonneg _ _) ((ne_or_eq x.1 y.1).imp (S.inf P P') fun e => disjoint_left.2 fun v a b => by
      obtain ⟨rfl, n⟩ := h.neg_resolve_left e
      exact n (Prod.ext e (a.2.symm.trans (e ▸ b.2))))
  have pair P : Pairwise fun x y => U P x ⊓ U P y = 0 := fun _ _ n => d (.inr ⟨rfl, n⟩)
  let J P (h : 0 < mean S P (G P) 1) : Window L' b.offsets := .finite (S.s P ×ˢ t P) (σ := Prod.snd) (p P) (pair P)
    (fun x m => sub P (Finset.mem_product.1 m).2) <| by
      simp only [U, map_smul, smul_eq_mul, ← Finset.mul_sum, abs_of_pos h, inv_mul_eq_one₀ h.ne']
      simp [Finset.sum_product, C.divisorDegree_cut (S.nonneg _ _) (e ..), sum P _ fun _ => integrable_order _, mean]
  obtain ⟨P₀, pos⟩ := eventually_atTop.1 pos
  obtain ⟨R, far⟩ := S.disjoint
  refine ⟨fun P => if h : P₀ ≤ P then J P (pos P h) else J P₀ (pos _ le_rfl), ⟨max R 0, (eventually_ge_atTop P₀).mono fun P l P' h => ?_⟩, fun ε q z η l => ?_⟩
  · rw [dite_eq_left l, dite_eq_left (by grind)]
    simp only [J, Window.finite_univ]
    rw [sum_inf_sum (p P) (p P') fun x m y n => d (.inl ((far P P' (by grind)).forall_ne_finset (Finset.mem_product.1 m).1 (Finset.mem_product.1 n).1)),
      map_zero]
  filter_upwards [cross ε q z η l, eventually_ge_atTop P₀] with P h l
  have c := (mul_pos (b.depth_pos q) (Z.exp_pos z)).le
  rw [dite_eq_left l]
  refine Window.finite_crosses _ _ _ _ _ c (le_trans ?_ h)
  rw [cost, mean.eq_1 S P (G P) fun a v => miss .., Finset.sum_product, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [← sum P a (g := fun τ v => order _ v * miss S _ z P a τ v) fun τ => integrable_locDist _ _ (integrable_order _) ((measurable_order _).const_mul _),
    Finset.mul_sum]
  simp only [U, smul_smul, abs_of_pos (pos P l)]
  exact Finset.sum_le_sum fun τ _ => C.lenDist_le (S.nonneg P a) (e P a τ) (div_nonneg c (pos P l).le) (f.bdl _) (f.bdl _)

end
end
end

-- CodesAndCurves/Divisors/Refinement.lean
section
noncomputable section
namespace GaussianFoundations.Parts
open Lin.Sub Sheaf Filter MeasureTheory Places Probe
variable {L : Lin} [World L] [Sheaves L] [Places L] {ι κ : Type} [Finite ι] [Finite κ] (D : ι → simples L) (E : κ → simples L) {X : L.Sub ι}

omit [Finite ι] in
private theorem good (i) : Good (depth (D i)) := good_depth _

def newVol : L.Sub ι → ℝ := (exists_continuous (good D)).choose

theorem continuous_newVol : Continuous (newVol D) := (exists_continuous (good D)).choose_spec.1

theorem newVol_eq (x : Bdl X) : newVol D X = twistDeg (fun i => depth (D i)) X + ht X := (exists_continuous (good D)).choose_spec.2 X x

variable {D} in
theorem newVol_of_ae {J : ι → L.Place → ℝ} (e : ∀ i, ∀ᵐ v, depth (D i) v = J i v) (x : Bdl X) : newVol D X = twistDeg J X + ht X := by
  rw [newVol_eq D x, twistDeg_congr (good D) e x]

theorem newVol_add (E : simples L) : ∀ X, newVol (fun i => D i + E) X = newVol D X + rk X * ∫ v, depth E v := eq_of_eq_on_bundle₂ (c := continuous_newVol _) (c' := by have vc := @continuous_newVol; have rc := @continuous_rk.{0}; have vv := @continuous_vol; fun_prop) fun X x => by
  rw [newVol_of_ae (J := fun i => depth (D i) + depth E) (fun _ => depth_add ..) x, twistDeg_add (good D) (good_depth E) x, newVol_eq D x]; ring

theorem newVol_prod (X : L.Sub ι) (Y : L.Sub κ) : newVol (Sum.elim D E) (X.prod Y) = newVol D X + newVol E Y := by
  revert X; refine eq_of_eq_on_bundle₂ (c' := by have vc := @continuous_newVol; fun_prop) (fun X x => ?_) (by unfold Lin.Sub.prod; (have mathRule0 := @GaussianFoundations.Parts.continuous_newVol; have mc := @Lin.Sub.continuous_comap; fun_prop))
  revert Y; refine eq_of_eq_on_bundle₂ (c' := by have vc := @continuous_newVol; fun_prop) (fun Y y => ?_) (by unfold Lin.Sub.prod; (have mathRule0 := @GaussianFoundations.Parts.continuous_newVol; have mc := @Lin.Sub.continuous_comap; fun_prop))
  rw [newVol_of_ae (J := Sum.elim (fun i => depth (D i)) fun k => depth (E k)) (by simp) (Bdl.prod x y), twistDeg_prod (good D) (good E) x y,
    newVol_eq D x, newVol_eq E y, Degrees.ht_prod x y]; ring

theorem newDeg_tens {Z : L.Sub (ι × κ)} (z : Bdl Z) :
    newVol (fun p => D p.1 + E p.2) Z - ht Z = twistDeg (fun p => depth (D p.1) + depth (E p.2)) Z :=
  sub_eq_of_eq_add (newVol_of_ae (fun _ => depth_add ..) z)

theorem newDeg (x : Bdl X) : newVol D X - ht X = twistDeg (fun i => depth (D i)) X := sub_eq_of_eq_add (newVol_eq D x)

theorem newVol_exact {f : Mat ι κ} (h : f.Integral D E) (x : Bdl X) :
    newVol D X - ht X ≤ (newVol D (X ⊓ ker f) - ht (X ⊓ ker f)) + (newVol E (X.map f) - ht (X.map f)) := by
  classical
  rw [newDeg D x, newDeg D (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))), newDeg E (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))))]
  refine twistDeg_exact (good D) (good E) (fun i k z => depth_mono <| by_contra fun l => z ?_) x
  simpa [Mat.app_single] using h k (Pi.single i 1) fun j e => Pi.single_eq_of_ne (by rintro rfl; exact l e) _

theorem newVol_diagonal (D E : simples L) :
    newVol (Sum.elim (fun _ => D) fun _ => E) (ker (.fst - .snd) : L.Sub (Unit ⊕ Unit)) = ∫ v, (depth D ⊓ depth E) v := by
  rw [newVol_of_ae (J := Sum.elim (fun _ => depth D) fun _ => depth E) (by simp) (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))), twistDeg_diagonal (good_depth D) (good_depth E),
    (Neutral.comap Neutral.bot).2, add_zero]

def old : L.Div →ₗ[ℝ] simples L := ⟨⟨fun V => (Simple.const V).div, fun _ _ => rfl⟩, fun _ _ => rfl⟩

@[simp] theorem depth_eq_signed (V : L.Div) : depth (old V) = signed V := rfl

theorem newVol_original_eq_vol (V : ι → L.Div) : ∀ X, newVol (fun i => old (V i)) X = vol V X := eq_of_eq_on_bundle₂ (c := continuous_newVol _) (c' := by have vc := @continuous_newVol; have rc := @continuous_rk.{0}; have vv := @continuous_vol; fun_prop) fun X x => by
  obtain ⟨U, -, l⟩ := exists_abs_le V
  have p i := sub_nonneg.2 ((le_abs_self _).trans (l i))
  have a := newVol_add (fun i => old (-(U - V i))) (old U) X
  rw [newVol_of_ae (D := fun i => old (-(U - V i))) (J := fun i => -order (U - V i))
      (fun i => (signed_of_nonneg (p i)).mono fun v e => by rw [depth_eq_signed, signed_neg, Pi.neg_apply, e]; rfl) x,
    twistDeg_order p x, deg, sub_add_cancel, depth_eq_signed, integral_signed, ← vol_add_const] at a
  simpa using a

def Refined (L : Lin) : Lin := L

instance : Tensor (Refined L) := (inferInstance : Tensor L)

instance : Degrees (Refined L) where
  divisors := divisors L
  Bdl := Bdl (L := L)
  ht := ht (L := L)
  vol := newVol (L := L)
  dense := Degrees.dense (L := L)
  closed := Degrees.closed (L := L)
  ht_nonneg := Degrees.ht_nonneg (L := L)
  ht_top := Degrees.ht_top (L := L)
  ht_prod := Degrees.ht_prod (L := L)
  continuous_vol := continuous_newVol (L := L)
  vol_zero {ι} _ := show ∀ X : L.Sub ι, newVol (fun _ => 0) X = 0 from eq_of_eq_on_bundle₂ (c := continuous_newVol _) (c' := by have vc := @continuous_newVol; have rc := @continuous_rk.{0}; have vv := @continuous_vol; fun_prop) fun X x => by simp [newVol_eq _ x, twistDeg_zero x]
  vol_bot D := (newVol_eq (L := L) D Bdl.bot).trans (by simp [twistDeg_bot (good D)])
  vol_add := newVol_add (L := L)
  vol_prod := newVol_prod (L := L)
  vol_diagonal D E := (newVol_diagonal (L := L) D E).trans (integral_congr_ae (depth_inf D E)).symm
  exact := newVol_exact (L := L) _ _

instance : Invariant (Refined L) where
  bdl_perm := Invariant.bdl_perm (L := L)
  ht_perm := Invariant.ht_perm (L := L)
  vol_perm {ι} _ g (D : ι → simples L) := show ∀ X : L.Sub ι, newVol D (perm g X) = newVol D X from eq_of_eq_on_bundle₂ (c := (continuous_newVol D).comp (perm g).continuous) (c' := by have vc := @continuous_newVol; have rc := @continuous_rk.{0}; have vv := @continuous_vol; fun_prop) fun X x => by
    rw [newVol_eq D x, newVol_eq D (Invariant.bdl_perm g x), twistDeg_perm (good D) g x, Invariant.ht_perm g x]

instance : World (Refined L) where
  complete := Complete.complete (L := L)
  exists_packing := World.exists_packing (L := L)
  deg_tens {ι κ} _ _ (D : ι → simples L) (E : κ → simples L) S (X : L.Sub ι) (Y : L.Sub κ) o p (x : Bdl X) (y : Bdl Y) := by
    have := twistDeg_tens (good D) (good E) o p x y
    rw [← newDeg_tens D E (Bdl.tens x y), ← newDeg D x, ← newDeg E y] at this; exact this
  slopes_tens {ι κ} _ _ (D : ι → simples L) (E : κ → simples L) S (X' X : L.Sub ι) (Y' Y : L.Sub κ) o' o p' p
      (x' : Bdl X') (x : Bdl X) (y' : Bdl Y') (y : Bdl Y) l k := by
    refine ⟨?_, fun a b s t (Z : L.Sub _) (z : Bdl Z) lo hi => ?_⟩
    · have := twistDeg_sup (good D) (good E) o' o p' p x' x y' y l k
      iterate 4 rw [← newDeg_tens D E (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))))] at this
      exact this
    have := twistDeg_slopes (good D) (good E) o' o p' p x' x y' y l k (a := a) (b := b)
      (fun Z z => by rw [← newDeg D z, ← newDeg D x']; exact s Z z) (fun Z z => by rw [← newDeg E z, ← newDeg E y']; exact t Z z) z lo hi
    rw [← newDeg_tens D E z, ← newDeg_tens D E (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))))] at this; exact this

variable (L) in
def refine : Ext L (Refined L) where
  toEmb := Emb.id L
  bdl_iff := .rfl
  ht_eq _ := rfl
  div := old
  div_sup _ _ := rfl
  divisorDegree_div := integral_signed
  vol_eq := newVol_original_eq_vol
  map_perm _ _ := rfl

theorem deg_refine (V : ι → L.Div) (X : L.Sub ι) : deg (L := Refined L) (fun i => (refine L).div (V i)) X = deg V X :=
  congrArg (· - ht X) (newVol_original_eq_vol V X)

theorem conservative : (refine L).Conservative where
  slopes _ _ _ h X x a b := (congrArg (· + _) (deg_refine (L := L) _ X)).trans_le (h X x a b)
  hull _ h := h
  keeps _ _ _ _ _ _ _ _ _ h X x := (congrArg (· + _) (deg_refine (L := L) _ X)).trans_le (h X x)
  natural K w ψ h := ⟨K, w, ⟨.id K, .rfl, fun _ => rfl, .id, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩, ψ,
    fun _ _ _ _ _ _ _ _ _ h => h, id, ⟨h.1, h.2⟩, fun _ => rfl⟩

open Classical in
def part (V : L.Div) (E : Set L.Place) : simples L := if h : Visible E then (Simple.indicator h V).div else 0

open Classical in
theorem part_apply (V : L.Div) (E : Set L.Place) (p) : (part V E).1 p = if Visible E ∧ p.1 ∈ E then V.1 p.2 else 0 := by
  by_cases h : Visible E <;> by_cases m : p.1 ∈ E <;> simp [part, Simple.div, h, m]

theorem depth_part {V : L.Div} {E : Set L.Place} (p : 0 ≤ V) (h : Visible E) : ∀ᵐ v, depth (part V E) v = E.indicator (order V) v :=
  (signed_of_nonneg p).mono fun v e => by
    rw [part, dite_eq_left h]; change signed (E.indicator (fun _ => V) v) v = _
    by_cases m : v ∈ E <;> simp [m, e]

variable (L) in
def cuts : Cuts L (Refined L) where
  φ := refine L
  surjective Y := ⟨Y, rfl⟩
  conservative := conservative
  hasSwaps h := h
  cut := part
  nonneg {V} E h (p : L.Place × _) := show 0 ≤ (part V E).1 p by rw [part_apply]; split; exacts [h _, le_rfl]
  divisorDegree_cut p h := (integral_congr_ae (depth_part p h)).trans (integral_indicator h.measurableSet)
  cut_smul t V E := Subtype.ext <| funext fun (p : L.Place × _) => show (part (t • V) E).1 p = t * (part V E).1 p by simp [part_apply]
  cut_inf {V V' E E'} h h' d := Subtype.ext <| funext fun (p : L.Place × _) => show min ((part V E).1 p) ((part V' E').1 p) = 0 by
    have a : 0 ≤ V.1 p.2 := h _
    have b : 0 ≤ V'.1 p.2 := h' _
    have c : min (V.1 p.2) (V'.1 p.2) = 0 ∨ (p.1 ∈ E → p.1 ∉ E') := d.imp (fun e => congrArg (fun U : L.Div => U.1 p.2) e) fun d m => d.notMem_of_mem_left m
    simp only [part_apply]; clear d h h'; grind
  lenAt_cut {ι κ _ _} f {X V E} p h x := neg_eq_iff_eq_neg.2 <|
    (newVol_of_ae (L := L) (D := Sum.elim (fun _ : ι => 0) fun _ : κ => -part V E) (J := Sum.elim (fun _ => 0) fun _ => -E.indicator (order V))
      (Sum.rec (by simp) fun _ => (depth_part p h).mono (by simp)) (Bdl.map (f := .pair 1 f) x)).trans <| by
        rw [twistDeg_graph f (h.good p) (Set.indicator_nonneg fun v _ => order_nonneg V v) x, ← height_sheaf (Bdl.map x), sheaf_graph f x,
          height_graph, height_sheaf x]; ring

end GaussianFoundations.Parts
end
end

-- CodesAndCurves/Divisors/Main.lean
section
namespace GaussianFoundations.Probe

instance : HasCuts where
  out L := ⟨_, _, ⟨Parts.cuts L⟩⟩
  windows c _ _ _ _ f S := Parts.windows f S c

end GaussianFoundations.Probe
end

-- CodesAndCurves/Symmetry/Group.lean
section
noncomputable section
namespace GaussianFoundations.Integers.Symmetry
open Lin.Sub Filter Topology MeasureTheory Function
variable {L : Lin} [World L] {ι α : Type} [Finite ι] {Z Z' : Flow} {A : Z → L.Sub ι} {r : Z → ℝ} {u : Z}

theorem exists_subflow (S : Subgroup Z) (c : IsClosed (S : Set Z)) (onto : ∀ t, ∃ u ∈ S, Z.pos u = t) :
    ∃ (Z' : Flow) (i : Z' →ₜ* Z), Injective i ∧ (∀ u, Z.pos (i u) = Z'.pos u) ∧ Set.range i = S := by
  have proper : IsProperMap fun u : S => Z.pos u := Z.isProperMap_pos.comp c.isProperMap_subtypeVal
  obtain ⟨s, cont, pos, comm⟩ := Galois.exists_section (Z.posHom.comp S.subtype) proper fun t => have ⟨u, m, e⟩ := onto t; ⟨⟨u, m⟩, e⟩
  let P : Flow.Pre S := ⟨fun u => Z.pos u, fun _ _ => Z.pos_mul .., proper.continuous, proper.isCompact_preimage isCompact_singleton,
    fun t => s (.ofAdd t), s.map_mul, pos, comm, cont⟩
  let ν : GroupSeminorm S := ⟨fun u => dist u.1 1, by simp, fun a b => by simpa using Z.dist_mul_mul_le a b 1 1,
    fun a => by simpa only [inv_one, Subgroup.coe_inv] using dist_inv_inv a.1 1⟩
  have n := P.isNorm_supNorm ν (fun _ _ h => Subtype.ext (dist_eq_zero.1 h)) (fun a b => by
    change dist (a.1 * b) 1 = dist (b.1 * a) 1
    rw [← dist_mul_right _ _ a.1, ← dist_mul_left a.1 _ 1]; simp only [mul_assoc, one_mul, mul_one]) (continuous_subtype_val.dist continuous_const)
  exact ⟨n.flow, ⟨S.subtype, continuous_subtype_val⟩, Subtype.val_injective, fun _ => rfl, Subtype.range_coe⟩

def rankFunctions (A : Z → L.Sub ι) : Set (Z → ℝ) := {r | ∃ (n : ℕ) (g : Fin n → Equiv.Perm Site) (z : Fin n → Z) (K : L.Sub (Fin n × ι)),
  Neutral K ∧ r = fun u => dist (pi fun k => perm (g k) (A (z k * u))) K}

theorem translate_mem (h : r ∈ rankFunctions A) (u : Z) : (fun z => r (u * z)) ∈ rankFunctions A := by
  obtain ⟨n, g, z, K, k, rfl⟩ := h
  exact ⟨n, g, (z · * u), K, k, by simp only [mul_assoc]⟩

theorem mem_symmetries_iff : u ∈ symmetries A ↔ ∀ r ∈ rankFunctions A, r u = r 1 := by
  refine ⟨?_, fun h => mem_symmetries fun n g z K k => ?_⟩
  · rintro ⟨τ, const, gen⟩ _ ⟨n, g, z, K, k, rfl⟩
    have m k : fieldOf A (perm (g k) (A (z k))) := by simp
    have := τ.dist_eq ((fieldOf A).pi m) (constants_le_fieldOf A k)
    simpa only [τ.map_pi m, τ.map_perm _ (fieldOf_self A _), gen, const _ K k, mul_one]
  · have a := h _ ⟨n, g, z, K, k, rfl⟩
    have b := h _ ⟨n, g, z, ⊥, Class.bot _, rfl⟩
    simp only [dist_bot, mul_one] at a b
    simp only [rk_inf_eq_dist, a, b]

def group (A : Z → L.Sub ι) : Subgroup Z where
  carrier := {u | ∀ r ∈ rankFunctions A, r u = r 1}
  one_mem' _ _ := rfl
  mul_mem' {u _} a b r h := (b _ (translate_mem h u)).trans (by rw [mul_one, a r h])
  inv_mem' {u} a r h := by simpa using (a _ (translate_mem h u⁻¹)).symm

theorem coe_group : group A = symmetries A := Set.ext fun _ => mem_symmetries_iff.symm

def RankTendsToIdentity (A : Z → L.Sub ι) (l : Filter α) (a : α → Z) : Prop := ∀ r ∈ rankFunctions A, Tendsto (fun x => r (a x)) l (𝓝 (r 1))

variable [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {θ : Classes D Z} (c : θ.IsCode A)
include c

theorem uniformContinuous_of_mem (h : r ∈ rankFunctions A) : UniformContinuous r := by
  obtain ⟨n, g, z, K, -, rfl⟩ := h
  exact (Classes.IsCode.pi fun k => (c.translate (z k)).perm (g k)).1.dist uniformContinuous_const

theorem rankTendsToIdentity_inv_class : RankTendsToIdentity A (most D ⊓ 𝓟 θ.givenSet) fun x => (θ.cls x)⁻¹ := by
  rintro _ ⟨n, g, z, K, k, rfl⟩
  exact (Classes.IsCode.pi fun k => (c.translate (z k)).perm (g k)).tendsto_dist k

theorem isClosed_group : IsClosed (group A : Set Z) := by
  change IsClosed {u | ∀ r ∈ rankFunctions A, r u = r 1}
  simp only [Set.ofPred_forall]
  exact isClosed_biInter fun r h => isClosed_eq (uniformContinuous_of_mem c h).continuous continuous_const

theorem exists_symmetry {l : Filter α} {a b : α → Z} (ha : RankTendsToIdentity A l a) (hb : RankTendsToIdentity A l b) {K : Set Z} (k : IsCompact K)
    (h : ∃ᶠ x in l, a x * (b x)⁻¹ ∈ K) : ∃ u ∈ K, u ∈ group A := by
  obtain ⟨u, m, p⟩ := k.exists_mapClusterPt_of_frequently h
  obtain ⟨U, le, t⟩ := mapClusterPt_iff_ultrafilter.1 p
  refine ⟨u, m, fun r h => ?_⟩
  have near : Tendsto (fun x => (a x, u * b x)) U (uniformity Z) := tendsto_uniformity_iff_dist_tendsto_zero.2 <|
    (tendsto_iff_dist_tendsto_zero.1 t).congr fun x => by rw [← dist_mul_right _ _ (b x), inv_mul_cancel_right]
  simpa using tendsto_nhds_unique ((hb _ (translate_mem h u)).mono_left le)
    (((ha r h).mono_left le).congr_uniformity (Tendsto.comp (uniformContinuous_of_mem c h) near))

theorem exists_pos_eq [PrimeNumbers] (t) : ∃ u ∈ group A, Z.pos u = t := by
  let T : AddSubgroup ℝ := ((group A).map Z.posHom).toAddSubgroup'
  refine (Z.isProperMap_pos.isClosedMap _ (isClosed_group c)).closure_subset (T.dense_of_not_isolated_zero (fun δ d => ?_) t)
  obtain ⟨η, e, H⟩ := θ.exists_gap (half_pos d)
  obtain ⟨u, ⟨a, b⟩, m⟩ := exists_symmetry c (a := fun x : _ × _ => (θ.cls x.1)⁻¹) (b := fun x => (θ.cls x.2)⁻¹)
    (fun r h => (rankTendsToIdentity_inv_class c r h).comp tendsto_fst) (fun r h => (rankTendsToIdentity_inv_class c r h).comp tendsto_snd)
    (Z.isCompact_setOf_pos_mem_Icc η (δ / 2)) (H.mono fun x m => by rwa [Set.mem_ofPred, inv_inv, Z.pos_mul, Z.pos_inv, θ.pos_cls, θ.pos_cls, neg_add_eq_sub])
  exact ⟨Z.pos u, ⟨u, m, rfl⟩, e.trans_le a, by linarith⟩

theorem exists_moved (i : Z' →ₜ* Z) (pos : ∀ u, Z.pos (i u) = Z'.pos u) (range : Set.range i = group A) : ∃ θ', Moved θ i θ' := by
  classical
  obtain ⟨k, dense⟩ := TopologicalSpace.exists_dense_seq Z'.ker
  let f n (x : PrimePlace L) : Z' := Z'.real (Real.log x.1) * (k n : Z')⁻¹
  let d n x := dist (i (f n x)) (θ.cls x)
  have ml : Measurable fun x : PrimePlace L => Real.log x.1 := (Measurable.of_discrete (f := fun p : Nat.Primes => Real.log p)).comp measurable_fst
  have mf n : Measurable (f n) := (Z'.continuous_real.measurable.comp ml).mul_const _
  have md n : Measurable (d n) := (i.continuous.measurable.comp (mf n)).dist θ.measurable
  have ex x : ∃ n, d n x < (⨅ n, d n x) + (Real.log x.1)⁻¹ := exists_lt_of_ciInf_lt (lt_add_of_pos_right _ (inv_pos.2 (log_prime_pos _)))
  refine ⟨⟨θ.givenSet, fun x => f (Nat.find (ex x)) x, θ.measurableSet, .find mf (fun n => measurableSet_lt (md n) ((Measurable.iInf md).add ml.inv)) ex,
    fun x => by simp [f, Z'.mem_ker.1 (k _).2], θ.length, θ.heavy⟩, pos, rfl, rfl, fun ε e => eventually_inf_principal.1 ?_⟩
  have near : ∀ᶠ x in most D ⊓ 𝓟 θ.givenSet, ∃ n, d n x < ε / 2 := by
    by_contra! n
    obtain ⟨_, ⟨p, far⟩, m⟩ := exists_symmetry c (rankTendsToIdentity_inv_class c) (b := fun x => i (Z'.real (Real.log x.1))⁻¹)
      (fun r h => tendsto_const_nhds.congr fun x => (range.le ⟨_, rfl⟩ r h).symm)
      (Z.isCompact_ker.inter_right (isClosed_iInter fun n => (Metric.isOpen_ball (x := i (k n)) (ε := ε / 2)).isClosed_compl))
      (n.mono fun x h => ⟨by simp [pos, θ.pos_cls], Set.mem_iInter.2 fun n => not_lt.2 <| (h n).trans_eq <| by
        change d n x = dist ((θ.cls x)⁻¹ * (i (Z'.real (Real.log x.1))⁻¹)⁻¹) (i (k n))
        rw [← dist_mul_left (θ.cls x), ← dist_mul_right _ _ (i (k n))⁻¹]; simp [d, f, -dist_mul_right]⟩)
    obtain ⟨u, rfl⟩ := range.ge m
    obtain ⟨n, l⟩ := dense.exists_mem_open (s := {g : Z'.ker | dist (i u) (i g) < ε / 2}) (isOpen_lt (by fun_prop) continuous_const)
      ⟨⟨u, (pos u).symm.trans p⟩, by simpa⟩
    exact Set.mem_iInter.1 far n l
  filter_upwards [near, (tendsto_log_most.inv_tendsto_atTop.eventually_lt_const (half_pos e)).filter_mono inf_le_left] with x ⟨n, l⟩ s
  exact (Nat.find_spec (ex x)).trans
    ((add_lt_add ((ciInf_le (f := (d · x)) ⟨0, Set.forall_mem_range.2 fun _ => dist_nonneg⟩ n).trans_lt l) s).trans_eq (add_halves ε))

theorem exists_symmetries [PrimeNumbers] : ∃ (Z' : Flow) (i : Z' →ₜ* Z) (ρ : Acts Z' (fieldOf A)) (θ' : Classes D Z'),
    Injective i ∧ Set.range i = symmetries A ∧ (∀ u z, ρ u (A z) = A (z * i u)) ∧ Moved θ i θ' ∧
      ∀ (κ : Type) [Finite κ] (B : L.Sub κ), fieldOf A B → θ'.IsCode fun u => ρ u B := by
  obtain ⟨Z', i, inj, pos, range⟩ := exists_subflow _ (isClosed_group c) (exists_pos_eq c)
  obtain ⟨θ', m⟩ := exists_moved c i pos range
  rw [coe_group] at range
  obtain ⟨ρ, gen⟩ := exists_acts c.1.continuous i fun u => range.le ⟨u, rfl⟩
  exact ⟨Z', i, ρ, θ', inj, range, gen, m, fun _ _ _ => ρ.isCode fun z => ⟨by simp, by simpa only [gen] using c.moved m z⟩⟩

omit c in
theorem codeSymmetries [PrimeNumbers] : CodeSymmetries := ⟨fun _ _ _ _ c =>
  have ⟨Z', i, ρ, θ', inj, range, gen, m, code⟩ := exists_symmetries c
  ⟨Z', i, ρ, θ', inj, m.pos, range, gen, m.givenSet, m.length, fun ε e => most_iff.2 ((m.near ε e).mono fun _ h g => (h g).le), code⟩⟩

end GaussianFoundations.Integers.Symmetry
end
end

-- Hecke/Characters.lean
section
noncomputable section
namespace GaussianFoundations.HeckeCharacters₂
open NumberField IsDedekindDomain Filter Topology Function Ideles Statement Hecke InfinitePlace.Completion
open scoped Real

variable {K : Type} [Field K] [NumberField K] {v : Place K} {𝔞 𝔟 𝔪 : Ideal (𝓞 K)}

theorem exists_linear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : AddChar E Circle) (c : Continuous f) :
    ∃ l : E →L[ℝ] ℝ, ∀ y, f y = Circle.exp (l y) := by
  obtain ⟨l, ⟨z, e⟩, u⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts ⟨f, c⟩ 0 0 (by simp)
  have e (y) : Circle.exp (l y) = f y := congrFun e y
  refine ⟨(AddMonoidHom.mk' l fun x y => ?_).toRealLinearMap l.continuous, fun y => (e y).symm⟩
  have := u ⟨fun y => l (x + y) - l x, by fun_prop⟩ ⟨by simp, by ext1 y; simp [e, f.map_add_eq_mul]⟩
  exact eq_add_of_sub_eq' congr($this y)

theorem exists_extend {A B : Type} [CommGroup A] [CommGroup B] (f : A →* B) (g : A →* Circle) (h : f.ker ≤ g.ker) :
    ∃ k : B →* Circle, ∀ a, k (f a) = g a := by
  have : DivisibleBy (Additive Circle) ℤ := divisibleByOfSMulRightSurj _ _ fun {n} n0 z => by
    refine ⟨.ofMul (Circle.exp (Complex.arg z.toMul / n)), Additive.toMul.injective ?_⟩
    simp only [toMul_zsmul, toMul_ofMul, ← Circle.exp_intCast_mul]
    rw [mul_div_cancel₀ _ (by exact_mod_cast n0), Circle.exp_arg]
  obtain ⟨k, e⟩ := (Module.Baer.of_divisible (Additive Circle)).extension_property_addMonoidHom
    (MonoidHom.toAdditive (QuotientGroup.kerLift f)) (QuotientGroup.kerLift_injective f)
    (MonoidHom.toAdditive (QuotientGroup.lift _ g h))
  exact ⟨MonoidHom.toAdditive.symm k, fun a => congr(($e (.ofMul (a : A ⧸ f.ker))).toMul)⟩

theorem unitaryChar_exp (t : ℝ) (n : ℤ) (z : ℂ) : unitaryComplexCharacter t n z.exp = Circle.exp (t * z.re + n * z.im) := by
  rw [unitaryComplexCharacter_eq z.exp_ne_zero, Complex.norm_exp, Real.log_exp, Complex.ofReal_exp, ← Complex.exp_sub, ← Complex.exp_int_mul,
    ← Complex.exp_add, Circle.coe_exp]
  congr 1
  apply Complex.ext <;> simp

def archimedeanCharacter₂ (w : InfinitePlace K) (t : ℝ) (n : ℤ) : w.Completionˣ →ₜ* Circle where
  toFun u := ⟨unitaryComplexCharacter t n (extensionEmbedding w u), mem_sphere_zero_iff_norm.2 (norm_unitaryComplexCharacter (by simp))⟩
  map_one' := Circle.ext (by simp)
  map_mul' a b := Circle.ext (by simp [unitaryComplexCharacter_mul]; rfl)
  continuous_toFun := by
    have c := (isometry_extensionEmbedding w).continuous.comp Units.continuous_val
    have d := Complex.continuous_ofReal.comp c.norm
    exact ((d.cpow continuous_const fun u => by simp).mul ((c.div d (by simp)).zpow₀ n (by simp))).subtype_mk _

omit [NumberField K] in
theorem waveAt_apply (w : InfinitePlace K) (t n u) : (archimedeanCharacter₂ w t n u : ℂ) = unitaryComplexCharacter t n (extensionEmbedding w u) := rfl

theorem prod_archimedeanCharacter₂ (t : InfinitePlace K → ℝ) (n : InfinitePlace K → ℤ) (a : Kˣ) :
    ((∏ w, archimedeanCharacter₂ w (t w) (n w) (inf w (diag a)) : Circle) : ℂ) = arch t n a.1 :=
  (map_prod Circle.coeHom ..).trans (Finset.prod_congr rfl fun w _ => congrArg (unitaryComplexCharacter _ _) (extensionEmbedding_coe w _))

omit [NumberField K] in
theorem exists_archimedeanCharacter₂ {w : InfinitePlace K} (f : w.Completionˣ →ₜ* Circle) : ∃ t n, f = archimedeanCharacter₂ w t n := by
  have key {𝕜 : Type} [RCLike 𝕜] (e : w.Completion ≃+* 𝕜) (c : Continuous e.symm) :
      ∃ l : 𝕜 →L[ℝ] ℝ, ∀ (u : w.Completionˣ) y, e u = NormedSpace.exp y → f u = Circle.exp (l y) := by
    let g (y : 𝕜) : w.Completionˣ := .mk0 (e.symm (NormedSpace.exp y)) (by simpa using (NormedSpace.isUnit_exp y).ne_zero)
    have h (x y) : g (x + y) = g x * g y := Units.ext (by simp [g, NormedSpace.exp_add])
    obtain ⟨l, h⟩ := exists_linear ⟨f ∘ g, by simp [g], by simp [h]⟩
      (f.continuous.comp (Units.isEmbedding_val₀.continuous_iff.2 (c.comp NormedSpace.exp_continuous)))
    exact ⟨l, fun u y k => .trans (congrArg f (Units.ext (by simp [g, ← k]))) (h y)⟩
  rcases w.isReal_or_isComplex with r | r
  · obtain ⟨l, h⟩ := key (ringEquivRealOfIsReal r) (isometryEquivRealOfIsReal r).symm.continuous
    obtain ⟨n, hn⟩ : ∃ n : ℤ, f (-1) = archimedeanCharacter₂ w (l 1) n (-1) := by
      rcases mul_self_eq_one_iff.1 (show (f (-1) : ℂ) * f (-1) = 1 by simp [← Circle.coe_mul, ← map_mul]) with e | e
      exacts [⟨0, Circle.ext (by rw [e]; simp [waveAt_apply, unitaryComplexCharacter])⟩, ⟨1, Circle.ext (by rw [e]; simp [waveAt_apply, unitaryComplexCharacter])⟩]
    have pos (u : w.Completionˣ) (p : 0 < ringEquivRealOfIsReal r u) : f u = archimedeanCharacter₂ w (l 1) n u := Circle.ext (by
      obtain ⟨y, e⟩ : ∃ y, extensionEmbeddingOfIsReal r u = Real.exp y := ⟨_, (Real.exp_log p).symm⟩
      rw [h u y (Real.exp_eq_exp_ℝ ▸ e), waveAt_apply, ← extensionEmbeddingOfIsReal_apply r, e, Complex.ofReal_exp, unitaryChar_exp]
      congr 2
      simpa [mul_comm] using l.map_smul y 1)
    refine ⟨l 1, n, ContinuousMonoidHom.ext fun u => ?_⟩
    rcases (show ringEquivRealOfIsReal r u ≠ 0 by simp).lt_or_gt with p | p
    · rw [← neg_neg u, ← neg_one_mul, map_mul, map_mul, hn, pos (-u) (by simpa using p)]
    · exact pos u p
  · obtain ⟨l, h⟩ := key (ringEquivComplexOfIsComplex r) (isometryEquivComplexOfIsComplex r).symm.continuous
    rw [← Complex.exp_eq_exp_ℂ] at h
    have e (z : ℂ) : l z = l 1 * z.re + l .I * z.im := by
      rw [mul_comm, mul_comm _ z.im, ← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_add]; simp
    obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 ((h 1 (2 * π * .I) (by simp)).symm.trans (map_one f))
    rw [e] at hn
    have hn : l .I = n := by simpa using hn
    refine ⟨l 1, n, ContinuousMonoidHom.ext fun u => Circle.ext ?_⟩
    obtain ⟨y, k⟩ : ∃ y : ℂ, extensionEmbedding w u = y.exp := ⟨_, (Complex.exp_log (by simp)).symm⟩
    rw [h u y k, waveAt_apply, k, unitaryChar_exp, e, hn]

def ord (u : (v.adicCompletion K)ˣ) : ℤ := -(Valued.v u.1).log

theorem valued_eq (u : (v.adicCompletion K)ˣ) : Valued.v u.1 = WithZero.exp (-ord u) := by simp [ord]

theorem ord_mul (a b : (v.adicCompletion K)ˣ) : ord (a * b) = ord a + ord b := by simp [ord, WithZero.log_mul, add_comm]

theorem ord_eq_zero {u : (v.adicCompletion K)ˣ} (h : ‖u.1‖ = 1) : ord u = 0 := by
  simp [ord, Valued.toNormedField.norm_eq_one_iff.1 h]

theorem exists_uniformizer (v : Place K) : ∃ ϖ : (v.adicCompletion K)ˣ, Valued.v ϖ.1 = WithZero.exp (-1 : ℤ) :=
  (v.valuedAdicCompletion_surjective K _).elim fun ϖ h => ⟨.mk0 ϖ fun z => WithZero.exp_ne_zero (h.symm.trans (by simp [z])), h⟩

theorem valued_algebraMap (v : Place K) (a : K) : Valued.v (algebraMap K (v.adicCompletion K) a) = v.valuation K a :=
  v.valuedAdicCompletion_eq_valuation' a

theorem coprime_iff : IsCoprime v.asIdeal 𝔪 ↔ ¬v.asIdeal ∣ 𝔪 := by
  rw [Ideal.isCoprime_iff_codisjoint, Ideal.dvd_iff_le, v.isMaximal.1.not_le_iff_codisjoint]

theorem finite_pow {M : Type} [Monoid M] (c : Place K → M) (h : 𝔞 ≠ ⊥) : HasFiniteMulSupport fun v => c v ^ multiplicity v.asIdeal 𝔞 :=
  (Ideal.finite_factors h).subset fun v n => dvd_of_multiplicity_pos (Nat.pos_of_ne_zero fun z => n (by simp [z]))

variable (c : Place K → Circle)

def onIdeals (𝔞 : Ideal (𝓞 K)) : Circle := ∏ᶠ v, c v ^ multiplicity v.asIdeal 𝔞

theorem onIdeals_mul (a : 𝔞 ≠ ⊥) (b : 𝔟 ≠ ⊥) : onIdeals c (𝔞 * 𝔟) = onIdeals c 𝔞 * onIdeals c 𝔟 :=
  (finprod_congr fun v => by rw [multiplicity_mul v.prime (.of_prime_left v.prime (mul_ne_zero a b)), pow_add]).trans
    (finprod_mul_distrib (finite_pow c a) (finite_pow c b))

theorem onIdeals_self : onIdeals c v.asIdeal = c v := by
  rw [onIdeals, finprod_eq_single _ v, multiplicity_self (.of_prime_left v.prime v.ne_bot), pow_one]
  intro w n
  rw [(multiplicity_eq_zero (.of_prime_left w.prime v.ne_bot)).2 fun d =>
    n (HeightOneSpectrum.ext ((prime_dvd_prime_iff_eq w.prime v.prime).1 d)), pow_zero]

def onIdeles : Idele K →ₜ* Circle :=
  have h (x : Idele K) : HasFiniteMulSupport fun v => c v ^ ord (fin v x) :=
    (eventually_unit x).mono (q := fun v => c v ^ ord (fin v x) = 1) fun v h => by simp [ord_eq_zero h]
  let f : Idele K →* Circle := .mk' (fun x => ∏ᶠ v, c v ^ ord (fin v x)) fun x y => by
    simp only [map_mul, ord_mul, zpow_add, finprod_mul_distrib (h x) (h y)]
  ⟨f, continuous_of_continuousAt_one f (EventuallyEq.continuousAt (y := 1)
    (units_nhds.mono fun x h => by simp [f, ord_eq_zero (h _)]))⟩

theorem onIdeles_apply (x) : onIdeles c x = ∏ᶠ v, c v ^ ord (fin v x) := rfl

theorem onIdeles_diag {a : 𝓞 K} {x : Kˣ} (e : x.1 = a) : onIdeles c (diag x) = onIdeals c (.span {a}) := finprod_congr fun v => by
  rw [ord, fin_diag, valued_algebraMap, e, v.valuation_of_algebraMap,
    v.intValuation_eq_exp_neg_multiplicity (RingOfIntegers.coe_ne_zero_iff.1 (e.symm.trans_ne x.ne_zero))]
  simp

theorem exists_hecke (χ : Idele K →ₜ* Circle) (triv : ∀ a, χ (diag a) = 1) : ∃ ψ : Hecke K,
    (∀ v ϖ, IsCoprime v.asIdeal ψ.𝔪 → Valued.v ϖ.val = WithZero.exp (-1 : ℤ) → χ (atFin v ϖ) = ψ.χ v.asIdeal) ∧
      ∀ v, (∀ u, Valued.v u.val = 1 → χ (atFin v u) = 1) ↔ IsCoprime v.asIdeal ψ.𝔪 := by
  classical
  obtain ⟨S, hS⟩ : ∃ S : Finset (Place K), ∀ v, v ∉ S ↔ ∀ u, Valued.v u.val = 1 → χ (atFin v u) = 1 := by
    obtain ⟨S, r, pos, h⟩ := exists_level χ
    suffices ∀ v ∉ S, ∀ u, Valued.v u.val = 1 → χ (atFin v u) = 1 from
      ⟨S.filter fun v => ¬∀ u, Valued.v u.val = 1 → χ (atFin v u) = 1, fun v => by have := this v; rw [Finset.mem_filter]; tauto⟩
    refine fun v n u e => h _ (by simp) (fun v' => ?_) fun v' m => by simpa [fin_ne (ne_of_mem_of_not_mem m n)]
    rcases eq_or_ne v' v with rfl | k
    exacts [by rwa [fin_self, Valued.toNormedField.norm_eq_one_iff], by simp [fin_ne k]]
  choose ϖ hϖ using exists_uniformizer (K := K)
  let c (v) := χ (atFin v (ϖ v))
  have unram (v) (n : v ∉ S) (u) : χ (atFin v u) = c v ^ ord u := by
    rw [← map_zpow, ← map_zpow, ← div_eq_one, ← map_div, ← map_div]
    exact (hS v).1 n _ (by simp [hϖ, valued_eq u, ← WithZero.exp_zsmul])
  have (v : Place K) : ∃ k, ∀ (a : 𝓞 K) (x : Kˣ), x.1 = a → a - 1 ∈ v.asIdeal ^ (k + 1) →
      χ (atFin v (fin v (diag x))) = 1 ∧ ‖(fin v (diag x)).1‖ = 1 := by
    obtain ⟨r, pos, h⟩ := exists_radius χ v
    obtain ⟨k, lt⟩ := exists_pow_lt_of_lt_one pos (Valued.toNormedField.norm_lt_one_iff.2 ((hϖ v).trans_lt (by decide)))
    refine ⟨k, fun a x e m => h _ (lt.trans_le' ?_)⟩
    rw [← norm_pow, Valued.toNormedField.norm_le_iff, fin_diag, ← map_one (algebraMap K _), ← map_sub, valued_algebraMap, e,
      map_pow, hϖ, ← WithZero.exp_nsmul]
    exact (v.valuation_of_algebraMap (a - 1)).trans_le
      (by simpa using (v.intValuation_le_pow_iff_mem _ _).2 (Ideal.pow_le_pow_right k.le_succ m))
  choose k hk using this
  choose t n hw using fun w => exists_archimedeanCharacter₂ (χ.comp ⟨atInf w, continuous_atInf w⟩)⁻¹
  let 𝔪 := ∏ v ∈ S, v.asIdeal ^ (k v + 1)
  have cop (v : Place K) : IsCoprime v.asIdeal 𝔪 ↔ v ∉ S := by
    simp [coprime_iff, 𝔪, v.prime.dvd_finsetProd_iff, v.prime.dvd_pow_iff_dvd, prime_dvd_prime_iff_eq, HeightOneSpectrum.prime,
      ← HeightOneSpectrum.ext_iff]
  refine ⟨{
    χ.toFun 𝔞 := if 𝔞 ≠ ⊥ ∧ IsCoprime 𝔞 𝔪 then onIdeals c 𝔞 else 0
    χ.map_zero' := by simp
    χ.map_one' := by
      have hh : onIdeals c ⊤ = 1 := by simpa [(coprime_top 𝔪).symm] using onIdeals_mul c top_ne_bot top_ne_bot
      simp [hh, (coprime_top 𝔪).symm]
    χ.map_mul' a b := by
      have := onIdeals_mul c (𝔞 := a) (𝔟 := b)
      simp only [ne_eq, Ideal.mul_eq_bot, IsCoprime.mul_left_iff]
      grind [Circle.coe_mul]
    𝔪, t, n
    ne_bot := Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ v.ne_bot
    norm_eq 𝔞 h c := by simp [h, c]
    eq_zero 𝔞 h := by simp [h]
    principal a h m := ?_ }, fun v u p e => ?_, fun v => ((cop v).trans (hS v)).symm⟩
  · let x : Kˣ := .mk0 a (by simpa)
    refine (ite_eq_left ⟨by simpa, Ideal.isCoprime_iff_exists.2
      ⟨a, Ideal.mem_span_singleton_self a, _, 𝔪.neg_mem m, by ring⟩⟩).trans (.trans (congrArg _ ?_) ((prod_archimedeanCharacter₂ t n x).trans arch_eq))
    have e : ∏ᶠ v, χ (atFin v (fin v (diag x))) = onIdeles c (diag x) := finprod_congr fun v => by
      by_cases s : v ∈ S
      · obtain ⟨p, q⟩ := hk v a x rfl (Ideal.le_of_dvd (Finset.dvd_prod_of_mem _ s) m)
        rw [p, ord_eq_zero q, zpow_zero]
      · exact unram v s _
    rw [← onIdeles_diag c (x := x) rfl, ← e, eq_inv_of_mul_eq_one_right ((eq_prod χ _).symm.trans (triv x)), ← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun w _ => (let hCongr1 := hw w; congr(($hCongr1) _))
  · refine .trans ?_ (ite_eq_left ⟨v.ne_bot, p⟩).symm
    simp [unram v ((cop v).1 p) u, onIdeals_self, ord, e]

theorem exists_fraction {N : 𝓞 K} (m : N ∈ 𝔪) (n : N ≠ 0) {a : K}
    (h : ∀ v : Place K, v.asIdeal ∣ 𝔪 → v.valuation K (a - 1) ≤ v.valuation K N) :
    ∃ b y : 𝓞 K, b ≠ 0 ∧ b - 1 ∈ 𝔪 ∧ y - 1 ∈ 𝔪 ∧ a * b = y := by
  rcases eq_or_ne 𝔪 ⊤ with rfl | top
  · obtain ⟨y, b, b0, rfl⟩ := IsFractionRing.div_surjective (𝓞 K) a
    have b0 := nonZeroDivisors.ne_zero b0
    exact ⟨b, y, b0, trivial, trivial, div_mul_cancel₀ _ (RingOfIntegers.coe_ne_zero_iff.2 b0)⟩
  let D : Ideal (𝓞 K) := (LinearMap.range (Algebra.linearMap (𝓞 K) K)).comap (LinearMap.toSpanSingleton _ _ ((a - 1) / N))
  have : D ⊔ 𝔪 = ⊤ := by
    by_contra k
    obtain ⟨𝔭, max, le⟩ := Ideal.exists_le_maximal _ k
    let v : Place K := ⟨𝔭, max.isPrime, NeZero.ne 𝔭⟩
    obtain ⟨x, d, e⟩ := v.exists_primeCompl_mul_eq_of_integer ((a - 1) / N)
      (by rw [map_div₀]; exact div_le_one_of_le₀ (h v (Ideal.dvd_iff_le.2 (le_sup_right.trans le))) zero_le)
    exact d.2 (le (Ideal.mem_sup_left ⟨x, e.symm.trans (mul_comm ..)⟩))
  obtain ⟨b, ⟨x, e : (x : K) = b * ((a - 1) / N)⟩, y, my, s⟩ := Submodule.mem_sup.1 ((Ideal.eq_top_iff_one _).1 this)
  have mb : b - 1 ∈ 𝔪 := by simpa [← s]
  refine ⟨b, b + x * N, fun z => top ((Ideal.eq_top_iff_one _).2 (by simpa [z] using mb)), mb, add_sub_right_comm b _ 1 ▸ add_mem mb (𝔪.mul_mem_left x m), ?_⟩
  change _ = (b : K) + x * N
  rw [e, mul_assoc, div_mul_cancel₀ _ (RingOfIntegers.coe_ne_zero_iff.2 n)]
  ring

theorem exists_idelic (ψ : Hecke K) : ∃ χ : Idele K →ₜ* Circle, (∀ a, χ (diag a) = 1) ∧
    (∀ v u, IsCoprime v.asIdeal ψ.𝔪 → χ (atFin v u) = ψ.χ v.asIdeal ^ ord u) ∧ ∀ w u, χ (atInf w u) = (archimedeanCharacter₂ w (ψ.t w) (ψ.n w) u)⁻¹ := by
  have (v : Place K) (h : IsCoprime v.asIdeal ψ.𝔪) : ∃ c : Circle, c = ψ.χ v.asIdeal :=
    ⟨⟨_, mem_sphere_zero_iff_norm.2 (ψ.norm_eq _ v.ne_bot h)⟩, rfl⟩
  choose! c hc using this
  let f (x) := onIdeles c x / ∏ w, archimedeanCharacter₂ w (ψ.t w) (ψ.n w) (inf w x)
  have mul (x y) : f (x * y) = f x * f y := by simp only [f, map_mul, Finset.prod_mul_distrib, mul_div_mul_comm]
  have ray {a : 𝓞 K} {x : Kˣ} (e : x.1 = a) (m : a - 1 ∈ ψ.𝔪) : f (diag x) = 1 := by
    have a0 : a ≠ 0 := RingOfIntegers.coe_ne_zero_iff.1 (e.symm.trans_ne x.ne_zero)
    have n : Ideal.span {a} ≠ ⊥ := by simpa
    have p : IsCoprime (.span {a}) ψ.𝔪 := Ideal.isCoprime_iff_exists.2 ⟨a, Ideal.mem_span_singleton_self a, _, ψ.𝔪.neg_mem m, by ring⟩
    refine div_eq_one.2 (Circle.ext ?_)
    rw [prod_archimedeanCharacter₂, e, ← ψ.eq_arch a0 m, ← Ideal.finprod_heightOneSpectrum_pow_multiplicity n, map_finprod _ (finite_pow _ n),
      onIdeles_diag c e]
    refine (map_finprod Circle.coeHom (finite_pow c n)).trans (finprod_congr fun v => ?_)
    rcases (multiplicity v.asIdeal (.span {a})).eq_zero_or_pos with z | z
    · simp [Circle.coeHom_apply, z]
    · rw [map_pow, map_pow]; exact congrArg (fun z : ℂ => z ^ multiplicity v.asIdeal (.span {a})) (hc v (p.of_isCoprime_of_dvd_left (dvd_of_multiplicity_pos z)))
  obtain ⟨N, m, n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ψ.ne_bot
  have pos (v : Place K) : 0 < ‖algebraMap K (v.adicCompletion K) N‖ := by simpa
  let U : Subgroup (Idele K) := ⨅ v : {v : Place K // v.asIdeal ∣ ψ.𝔪}, (near _ (pos v)).toSubgroup.comap (fin v.1)
  obtain ⟨k, hk⟩ := exists_extend (A := U) (B := IdeleClassGroup (𝓞 K) K) ((QuotientGroup.mk' _).comp U.subtype)
      (.comp (.mk' f mul) U.subtype) (by
    rintro ⟨x, u⟩ e
    obtain ⟨a, rfl⟩ := (QuotientGroup.eq_one_iff (N := (diag (K := K)).range) x).1 e
    obtain ⟨b, y, b0, mb, my, e⟩ := exists_fraction m n (a := a) fun v d => by
      rw [← valued_algebraMap, ← valued_algebraMap, ← Valued.toNormedField.norm_le_iff, map_sub, map_one]
      exact (Subgroup.mem_iInf.1 u ⟨v, d⟩).2.le
    let x : Kˣ := .mk0 b (by simpa)
    have := ray (x := a * x) e my
    rwa [map_mul, mul, ray (x := x) rfl mb, mul_one] at this)
  let χ := k.comp (QuotientGroup.mk' _)
  have eq (x) (m : x ∈ U) : χ x = f x := hk ⟨x, m⟩
  have cont : Continuous f := (onIdeles c).continuous.div'
    (continuous_finsetProd _ fun w _ => (archimedeanCharacter₂ w _ _).continuous.comp (continuous_inf w))
  have op : IsOpen (U : Set (Idele K)) := by
    have : Finite {v : Place K // v.asIdeal ∣ ψ.𝔪} := Ideal.finite_factors ψ.ne_bot
    rw [Subgroup.coe_iInf]
    exact isOpen_iInter_of_finite fun v => (near _ (pos v)).isOpen.preimage (continuous_fin v.1)
  refine ⟨⟨χ, continuous_of_continuousAt_one χ (cont.continuousAt.congr_of_eventuallyEq (mem_of_superset (op.mem_nhds U.one_mem) eq))⟩,
    fun a => (congrArg k ((QuotientGroup.eq_one_iff _).2 ⟨a, rfl⟩)).trans k.map_one, fun v u p => ?_, fun w u => ?_⟩
  · change (χ _ : ℂ) = _
    rw [eq _ (Subgroup.mem_iInf.2 fun v' => by
      rw [Subgroup.mem_comap, fin_ne fun e : v'.1 = v => coprime_iff.1 p (e ▸ v'.2)]; exact one_mem _)]
    simp only [f, onIdeles_apply]
    rw [finprod_eq_single _ v fun v' n => by simp [fin_ne n, ord]]
    simp [hc v p]
  · refine (eq _ (Subgroup.mem_iInf.2 fun v => by rw [Subgroup.mem_comap, fin_atInf]; exact one_mem _)).trans ?_
    simp only [f, onIdeles_apply]
    rw [Fintype.prod_eq_single w fun w' n => by simp [inf_ne n]]
    simp [ord]

def pull (χ : IdeleClassGroup (𝓞 K) K →ₜ* Circle) : Idele K →ₜ* Circle := χ.comp ⟨QuotientGroup.mk' _, continuous_quot_mk⟩

theorem pull_diag (χ) (a : Kˣ) : pull χ (diag a) = 1 := (congrArg χ ((QuotientGroup.eq_one_iff _).2 ⟨a, rfl⟩)).trans (map_one χ)

theorem ext_uniformizer {χ χ' : Idele K →ₜ* Circle} (a : ∀ a, χ (diag a) = 1) (b : ∀ a, χ' (diag a) = 1) (n : 𝔪 ≠ ⊥)
    (h : ∀ v ϖ, IsCoprime v.asIdeal 𝔪 → Valued.v ϖ.val = WithZero.exp (-1 : ℤ) → χ (atFin v ϖ) = χ' (atFin v ϖ)) (x) : χ x = χ' x := by
  refine mul_inv_eq_one.1 (eq_one (χ * χ'⁻¹) (fun x => mul_inv_eq_one.2 ((a x).trans (b x).symm)) (Ideal.finite_factors n).toFinset
    (fun v p u => mul_inv_eq_one (a := χ _) (b := χ' _) |>.2 ?_) x)
  have p := coprime_iff.2 fun d => p ((Ideal.finite_factors n).mem_toFinset.2 d)
  obtain ⟨ϖ, e⟩ := exists_uniformizer v
  simpa [h v ϖ p e] using h v (u * ϖ ^ (1 - ord u)) p (by
    rw [Units.val_mul, Units.val_zpow_eq_zpow_val, map_mul, map_zpow₀, e, valued_eq u, ← WithZero.exp_zsmul, ← WithZero.exp_add]
    congr 1; simp; ring)

theorem sameCharacters : SameCharacters := fun K _ _ => by
  intro Same
  have key (ψ : Hecke K) : ∃ χ, Same χ ψ ∧ (∀ χ', Same χ' ψ → χ' = χ) ∧ ∀ w u, pull χ (atInf w u) = (archimedeanCharacter₂ w (ψ.t w) (ψ.n w) u)⁻¹ := by
    obtain ⟨χ, triv, f, i⟩ := exists_idelic ψ
    let χ' : IdeleClassGroup (𝓞 K) K →ₜ* Circle :=
      ⟨QuotientGroup.lift _ χ.toMonoidHom fun _ ⟨a, e⟩ => e ▸ triv a, χ.continuous.quotient_lift _⟩
    have same : Same χ' ψ := fun v ϖ p e => (f v ϖ p).trans (by simp [ord, e])
    exact ⟨χ', same, fun η s => ContinuousMonoidHom.ext <| QuotientGroup.mk_surjective.forall.2 <|
      ext_uniformizer (pull_diag η) triv ψ.ne_bot fun v ϖ p e => Circle.ext ((s v ϖ p e).trans (same v ϖ p e).symm), i⟩
  refine ⟨fun χ => (exists_hecke _ (pull_diag χ)).imp fun ψ h => ⟨h.1, fun v => (h.2 v).1⟩,
    fun ψ => (key ψ).imp fun χ h => ⟨h.1, h.2.1⟩, fun χ ψ s => ?_⟩
  obtain ⟨_, -, e, i⟩ := key ψ
  obtain rfl := e χ s
  have e (w) (u : w.Completionˣ) (h : ‖u.1‖ = 1) : pull χ (atInf w u) = 1 ↔ extensionEmbedding w u ^ ψ.n w = 1 := by
    rw [i, inv_eq_one, ← Circle.coe_eq_one, waveAt_apply, unitaryComplexCharacter, (isometry_extensionEmbedding w).norm_map_of_map_zero (map_zero _), h]
    simp
  refine ⟨fun r w u c h => (e w u h).2 (by simp [r w c]), fun h w c => by_contra fun n => ?_⟩
  obtain ⟨u, k⟩ := surjective_extensionEmbedding_of_isComplex c (Circle.exp (π / ψ.n w))
  have one : ‖u‖ = 1 := by rw [← (isometry_extensionEmbedding w).norm_map_of_map_zero (map_zero _), k, Circle.norm_coe]
  have u0 : u ≠ 0 := norm_ne_zero_iff.1 (one ▸ one_ne_zero)
  have := (e w (.mk0 u u0) one).1 (h w _ c one)
  rw [Units.val_mk0, k, ← Circle.coe_zpow, ← Circle.exp_intCast_mul, mul_div_cancel₀ _ (by simpa), Circle.coe_eq_one] at this
  exact Circle.exp_pi_ne_one this

end GaussianFoundations.HeckeCharacters₂
end
end

-- Motives/ClassicalTheorems/CompactGroupLine.lean
section
namespace GaussianFoundations.Motives.Classic
open MeasureTheory Set ComplexConjugate
variable {H A ι : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

def finiteAlong (g : H) : StarSubalgebra ℂ C(H, ℂ) :=
  { carrier := {f | ∃ M : Submodule ℚ C(H, ℂ), M.FG ∧ f ∈ M ∧ ∀ f ∈ M, f.comp (.mulRight g) ∈ M}
    mul_mem' := fun ⟨M, a, b, c⟩ ⟨N, a', b', c'⟩ => ⟨M * N, a.mul a', M.mul_mem_mul b b', fun f m =>
      Submodule.mul_induction_on m (fun x h y k => M.mul_mem_mul (c x h) (c' y k)) fun _ _ => add_mem⟩, add_mem' := fun ⟨M, a, b, c⟩ ⟨N, a', b', c'⟩ => ⟨M ⊔ N, a.sup a', M.add_mem_sup b b', fun f m => by
      obtain ⟨x, h, y, k, rfl⟩ := Submodule.mem_sup.1 m
      exact M.add_mem_sup (c x h) (c' y k)⟩
    algebraMap_mem' z := ⟨_, Submodule.fg_span_singleton _, Submodule.mem_span_singleton_self _, fun f m => by
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 m
      exact m⟩
    star_mem' := fun ⟨M, a, b, c⟩ => ⟨M.map (starAddEquiv (R := C(H, ℂ))).toAddMonoidHom.toRatLinearMap, a.map _, ⟨_, b, rfl⟩, by
      rintro _ ⟨f, m, rfl⟩
      exact ⟨_, c f m, rfl⟩⟩ }

variable [CompactSpace H] [Ring A] [Algebra ℂ A] [Algebra ℚ A] [TopologicalSpace A] [IsTopologicalRing A] [SeparatingDual ℂ A]
  (ρ : ι → H →ₜ* A) (faithful : ∀ a b, (∀ i, ρ i a = ρ i b) → a = b)

theorem exists_char {K : Subgroup H} (closed : IsClosed (K : Set H)) (comm : ∀ a b, a * b * a⁻¹ * b⁻¹ ∈ K) {a : H} (out : a ∉ K) :
    ∃ χ : H →ₜ* Circle, χ a ≠ 1 ∧ ∀ k ∈ K, χ k = 1 := by
  have le : commutator H ≤ K := Subgroup.commutator_le.2 fun a _ b _ => comm a b
  have := Subgroup.Normal.of_commutator_le H le
  have := Subgroup.Normal.quotient_commutative_iff_commutator_le.2 le
  let _ : CommGroup (H ⧸ K) := { mul_comm := this.1.1 }
  obtain ⟨χ, n⟩ := HeckeCharacters₂.exists_char (a := (a : H ⧸ K)) (by simpa)
  exact ⟨χ.comp ⟨QuotientGroup.mk' K, continuous_quot_mk⟩, n, fun k m => (congrArg χ ((QuotientGroup.eq_one_iff k).2 m)).trans (map_one χ)⟩

include faithful

theorem isIntegral_char (χ : H →ₜ* Circle) {g : H} (alg : ∀ i, IsIntegral ℚ (ρ i g)) : IsIntegral ℚ (χ g : ℂ) := by
  have dense := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints (finiteAlong g) fun a b ne => by
    obtain ⟨i, ne⟩ := not_forall.1 (mt (faithful a b) ne)
    obtain ⟨l, ne⟩ := SeparatingDual.exists_separating_of_ne (R := ℂ) ne
    let f : A →+ C(H, ℂ) := .mk' (fun x => ⟨fun h => l (ρ i h * x), by fun_prop⟩) fun _ _ => by ext; simp [mul_add]
    refine ⟨_, ⟨f 1, ⟨_, (alg i).fg_adjoin_singleton.map f.toRatLinearMap, ⟨1, Subalgebra.one_mem _, rfl⟩, ?_⟩, rfl⟩, by simpa [f]⟩
    rintro _ ⟨x, m, rfl⟩
    exact ⟨ρ i g * x, Subalgebra.mul_mem _ (Algebra.subset_adjoin rfl) m, by ext; simp [f, mul_assoc]⟩
  borelize H
  obtain ⟨μ, _, _⟩ := Galois.exists_haar H
  have int (f : C(H, ℂ)) : Integrable (fun h => f h⁻¹ * χ h) μ := Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)
  let l : C(H, ℂ) →+ ℂ := .mk' (fun f => ∫ h, f h⁻¹ * χ h ∂μ) fun a b => by simp [add_mul, integral_add (int a) (int b)]
  obtain ⟨f, ⟨M, fg, m, stable⟩, ne⟩ : ∃ f ∈ finiteAlong g, l f ≠ 0 := by
    by_contra! h
    have c : Continuous l := AddMonoidHomClass.continuous_of_bound l 1 fun f =>
      (norm_integral_le_of_norm_le_const (C := ‖f‖) (.of_forall fun h => by simpa using f.norm_coe_le_norm _)).trans (by simp)
    have : l ⟨fun h => χ h, by fun_prop⟩ = 0 := by
      refine closure_minimal ?_ (isClosed_eq c continuous_const) (dense.ge trivial)
      exact fun _ hf => h _ hf
    simp [l] at this
  refine isIntegral_of_smul_mem_submodule (M.map l.toRatLinearMap) ((Submodule.ne_bot_iff _).2 ⟨_, ⟨f, m, rfl⟩, ne⟩) (fg.map _) _ ?_
  rintro _ ⟨f, m, rfl⟩
  exact ⟨_, stable f m, (integral_mul_left_eq_self _ g).symm.trans (by simp [l, ← integral_const_mul, mul_left_comm])⟩

theorem mem_of_three_primes {Y K : Subgroup H} (closed : IsClosed (K : Set H)) (comm : ∀ a ∈ Y, ∀ b ∈ Y, a * b * a⁻¹ * b⁻¹ ∈ K)
    (u : AddChar ℝ H) (c : Continuous u) (mem : ∀ t, u t ∈ Y) {p : Fin 3 → ℕ} (inj : p.Injective) (prime : ∀ a, (p a).Prime)
    (alg : ∀ a, ∃ g ∈ Y, u (Real.log (p a)) / g ∈ K ∧ ∀ i, IsIntegral ℚ (ρ i g)) (t : ℝ) : u t ∈ K := by_contra fun out => by
  let X := Y.topologicalClosure
  have : CompactSpace X := isCompact_iff_compactSpace.1 Y.isClosed_topologicalClosure.isCompact
  let v : AddChar ℝ X := ⟨fun t => ⟨u t, subset_closure (mem t)⟩, by simp, fun a b => Subtype.ext (u.map_add_eq_mul a b)⟩
  obtain ⟨χ, ne, one⟩ := exists_char (K := K.comap X.subtype) (a := v t) (closed.preimage continuous_subtype_val)
    (fun a b => closed.closure_subset (map_mem_closure₂ (f := fun a b : H => a * b * a⁻¹ * b⁻¹) (by fun_prop) a.2 b.2 comm)) out
  obtain ⟨l, e⟩ := HeckeCharacters₂.exists_linear (χ.1.compAddChar v) (χ.continuous.comp (c.subtype_mk _))
  replace e (t) : χ (v t) = Circle.exp (l 1 * t) := (e t).trans (by rw [mul_comm, ← smul_eq_mul, ← l.map_smul]; simp)
  refine ne ?_
  rw [e, eq_zero_of_three_primes inj prime (τ := l 1) fun a => ?_, zero_mul, Circle.exp_zero]
  obtain ⟨g, m, k, alg⟩ := alg a
  rw [← e, div_eq_one.1 ((map_div χ _ _).symm.trans (one (v _ / ⟨g, subset_closure m⟩) k))]
  exact (isIntegral_char (fun i => (ρ i).comp ⟨X.subtype, continuous_subtype_val⟩) (fun a b h => Subtype.ext (faithful _ _ h)) χ alg).isAlgebraic

end GaussianFoundations.Motives.Classic
end

-- Motives/ClassicalTheorems/Kronecker.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Classic
open Filter Topology Set

def bohr : Filter ℝ := comap (fun t ω => Circle.exp (ω * t)) (𝓝 1) ⊓ atTop

theorem tendsto_bohr (ω : ℝ) : Tendsto (fun t => Circle.exp (ω * t)) bohr (𝓝 1) :=
  (tendsto_comap.apply_nhds ω).mono_left (inf_le_left : bohr ≤ _)

instance : bohr.NeBot := by
  have := neBot_inf_comap_iff_map'.2 (mapClusterPt_one_atTop_pow fun ω => Circle.exp ω)
  refine @Tendsto.neBot _ _ _ _ _ (.inf (tendsto_comap_iff.2 (tendsto_comap.congr fun n => ?_)) tendsto_natCast_atTop_atTop) this
  ext1 ω; simp [mul_comm ω, Circle.exp_natCast_mul]

def nearest (P t : ℝ) : ℕ := (round (P⁻¹ * t)).toNat

theorem tendsto_nearest {P : ℝ} (p : 0 < P) : Tendsto (fun t => t - nearest P t * P) bohr (𝓝 0) := by
  have : Tendsto (fun t : ℝ => (t : AddCircle P)) bohr (𝓝 0) := (AddCircle.homeomorphCircle p.ne').isInducing.tendsto_nhds_iff.2 <| by
    simpa [Function.comp_def, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk] using tendsto_bohr (2 * Real.pi / P)
  rw [tendsto_zero_iff_norm_tendsto_zero] at this ⊢
  refine this.congr' (((eventually_ge_atTop 0).filter_mono inf_le_right).mono fun t l => ?_)
  dsimp only
  rw [AddCircle.norm_eq, nearest, ← Int.cast_natCast, Int.toNat_of_nonneg (by rw [round_eq]; positivity), Real.norm_eq_abs]

theorem tendsto_pow_nearest {P : ℝ} (p : 0 < P) {z : ℂ} (h : ‖z‖ = 1) : Tendsto (z ^ nearest P ·) bohr (𝓝 1) := by
  obtain ⟨a, rfl⟩ := (Complex.norm_eq_one_iff z).1 h
  have := (tendsto_bohr (a / P)).div' ((Circle.exp.continuous.tendsto _).comp ((tendsto_nearest p).const_mul (a / P)))
  simp only [mul_zero, Circle.exp_zero, div_one, Function.comp, ← Circle.exp_sub] at this
  refine (tendsto_subtype_rng.1 this).congr fun t => ?_
  rw [show a / P * t - a / P * (t - nearest P t * P) = nearest P t * a by field_simp; ring, Circle.exp_natCast_mul]; rfl

theorem exists_seq {ι : Type} [Countable ι] {P : ι → ℝ} (p : ∀ i, 0 < P i) {s : ι → Multiset ℂ} (unit : ∀ i, ∀ z ∈ s i, ‖z‖ = 1) :
    ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧ ∀ i, ∃ k : ℕ → ℕ,
      Tendsto (fun n => t n - k n * P i) atTop (𝓝 0) ∧ ∀ z ∈ s i, Tendsto (z ^ k ·) atTop (𝓝 1) := by
  let l := atTop ⊓ ⨅ i, comap (fun t => t - nearest (P i) t * P i) (𝓝 0) ⊓ ⨅ z : (s i).toFinset, comap (z.1 ^ nearest (P i) ·) (𝓝 1)
  have : l.NeBot := neBot_of_le (f := bohr) (le_inf inf_le_right (le_iInf fun i => le_inf (tendsto_nearest (p i)).le_comap
    (le_iInf fun z => (tendsto_pow_nearest (p i) (unit i z (Multiset.mem_toFinset.1 z.2))).le_comap)))
  obtain ⟨t, h⟩ := l.exists_seq_tendsto
  simp only [l, tendsto_inf, tendsto_iInf, tendsto_comap_iff, Subtype.forall, Multiset.mem_toFinset] at h
  exact ⟨t, h.1, fun i => ⟨_, h.2 i⟩⟩

variable {p : Fin 3 → ℕ} (inj : p.Injective) (prime : ∀ a, (p a).Prime) {s : Fin 3 → Multiset ℂ} (unit : ∀ a, ∀ z ∈ s a, ‖z‖ = 1)
  (alg : ∀ a, ∀ z ∈ s a, IsAlgebraic ℚ z) {ε : ℝ} (pos : 0 < ε)
include inj prime unit alg pos

theorem exists_triples {V : Set (ℝ → Circle)} (near : V ∈ 𝓝 1) : ∃ K : Fin 3 → ℕ, ∀ ξ : ℝ, ∃ k ≤ K,
    (fun ω => Circle.exp (ω * (ξ - ∑ a, k a * Real.log (p a)))) ∈ V ∧ ∀ a, ∀ z ∈ s a, dist (z ^ k a) 1 < ε := by
  simp only [← Multiset.mem_toFinset (α := ℂ)] at unit alg ⊢
  let H := (ℝ ⊕ Σ a, (s a).toFinset) → Circle
  let u : AddChar ℝ H := ⟨fun t => Sum.elim (fun ω => Circle.exp (ω * t)) 1, funext (by rintro (_ | _) <;> simp <;> rfl),
    fun _ _ => funext (by rintro (_ | _) <;> simp [H, mul_add])⟩
  let e (a) : H := Sum.elim 1 fun x => if x.1 = a then Circle.exp x.2.1.arg else 1
  have arg {a z} (m : z ∈ (s a).toFinset) : (Circle.exp z.arg : ℂ) = z := by simpa [unit a z m] using Complex.norm_mul_exp_arg_mul_I z
  let g (a) := u (Real.log (p a)) / e a
  let K := (Subgroup.closure (range g)).topologicalClosure
  have mem : ∀ t, u t ∈ K := mem_of_three_primes (A := ℂ) (fun i => ⟨Circle.coeHom.comp (Pi.evalMonoidHom _ i), (continuous_apply i).subtype_val⟩)
    (fun a b h => funext fun i => Circle.ext (h i)) (Y := ⊤) (Subgroup.isClosed_topologicalClosure _) (by simp) u
    (continuous_pi (by rintro (_ | _) <;> simp only [u, AddChar.coe_mk, Sum.elim_inl, Sum.elim_inr] <;> fun_prop)) (by simp) inj prime fun a =>
      ⟨e a, trivial, subset_closure (Subgroup.subset_closure ⟨a, rfl⟩), fun i => show IsIntegral ℚ (e a i : ℂ) by
        obtain _ | x := i
        · exact isIntegral_one
        simp only [e, Sum.elim_inr]; split
        exacts [(arg x.2.2).symm ▸ (alg _ _ x.2.2).isIntegral, isIntegral_one]⟩
  obtain ⟨O, hO, o, one⟩ := eventually_nhds_iff.1 <| show ∀ᶠ h : H in 𝓝 1, (h <| .inl ·) ∈ V ∧ ∀ x, dist (h (.inr x) : ℂ) 1 < ε from
    .and ((continuous_pi fun _ => continuous_apply _).tendsto 1 near)
      (eventually_all.2 fun x => (continuous_apply (Sum.inr x)).tendsto (1 : H) (Metric.ball_mem_nhds _ pos))
  obtain ⟨T, cover⟩ := (Subgroup.isClosed_topologicalClosure _ : IsClosed (K : Set H)).isCompact.elim_finite_subcover
    (fun k : Fin 3 → ℕ => (· / ∏ a, g a ^ k a) ⁻¹' O) (fun _ => o.preimage (by fun_prop)) fun h (m : h ∈ closure _) => by
      rw [← closure_submonoidClosure_eq_closure_subgroupClosure] at m
      obtain ⟨x, k, m⟩ := mem_closure_iff.1 m ((h / ·) ⁻¹' O) (o.preimage (by fun_prop)) (by simpa)
      obtain ⟨j, rfl⟩ := Submonoid.mem_closure_range_iff_of_fintype.1 m
      exact mem_iUnion.2 ⟨j, k⟩
  refine T.exists_le.imp fun M le ξ => ?_
  obtain ⟨k, m, h⟩ := mem_iUnion₂.1 (cover (mem ξ))
  refine ⟨k, le k m, ?_, fun a z m => ?_⟩
  · simpa [H, u, g, e, Fin.sum_univ_three, Fin.prod_univ_three, mul_sub, mul_add, mul_left_comm _ (k _ : ℝ), Circle.exp_natCast_mul] using (hO _ h).1
  · have := (hO _ h).2 ⟨a, z, m⟩
    dsimp only at this
    rw [show (u ξ / ∏ a, g a ^ k a) (.inr ⟨a, z, m⟩) = Circle.exp z.arg ^ k a by simp [H, u, g, e]] at this
    rwa [Circle.coe_pow, arg m] at this

theorem three_primes : ∃ K : ℕ, ∀ᶠ ξ : ℝ in atTop, ∃ k : Fin 3 → ℕ, k 1 ≤ K ∧ k 2 ≤ K ∧ |∑ a, k a * Real.log (p a) - ξ| < ε ∧
    ∀ a, ∀ z ∈ s a, dist (z ^ k a) 1 < ε := by
  have P := (prime 0).log_pos
  obtain ⟨⟨V, R⟩, ⟨near, -⟩, h⟩ := (((𝓝 1).basis_sets.comap _).inf atTop_basis).eventually_iff.1 <| (Metric.tendsto_nhds.1 (tendsto_nearest P) ε pos).and
    ((s 0).finite_toSet.eventually_all.2 fun z m => Metric.tendsto_nhds.1 (tendsto_pow_nearest P (unit 0 z m)) _ (half_pos pos))
  obtain ⟨K, triple⟩ := exists_triples inj prime unit alg (half_pos pos) near
  refine ⟨K 1 + K 2, (eventually_ge_atTop (R + ∑ a, K a * Real.log (p a))).mono fun ξ big => ?_⟩
  obtain ⟨k, le, m, small⟩ := triple ξ
  obtain ⟨a, b⟩ := @h (ξ - ∑ a, k a * Real.log (p a)) ⟨m, le_sub_iff_add_le.2 (le_trans (by gcongr; apply le) big)⟩
  generalize nearest _ _ = j at a b
  refine ⟨k + Pi.single 0 j, by simpa using (le 1).trans le_self_add, by simpa using (le 2).trans le_add_self, ?_, fun i z m => ?_⟩
  · rw [dist_comm] at a
    exact lt_of_eq_of_lt (congrArg abs (by simp [Fin.sum_univ_three]; ring)) a
  obtain rfl | ne := eq_or_ne i 0
  · have : dist (z ^ (k 0 + j)) (z ^ k 0) = dist (z ^ j) 1 := by simp [dist_eq_norm, pow_add, ← mul_sub_one, unit 0 z m]
    rw [Pi.add_apply, Pi.single_eq_same]
    linarith [dist_triangle (z ^ (k 0 + j)) (z ^ k 0) 1, b z m, small 0 z m]
  · simpa [ne] using (small i z m).trans (half_lt_self pos)

end GaussianFoundations.Motives.Classic
end
end

-- Motives/ClassicalTheorems/TrivialAction.lean
section
namespace GaussianFoundations.Motives.Classic
open Polynomial
variable {n : ℕ}

theorem isIntegral_matrix {U : Matrix (Fin n) (Fin n) ℂ} (h : ∀ z ∈ spectrum ℂ U, IsAlgebraic ℚ z) : IsIntegral ℚ U := by
  refine ⟨(U.charpoly.roots.map (minpoly ℚ)).prod, monic_multiset_prod_of_monic _ _ fun z m =>
    minpoly.monic (h z (Matrix.mem_spectrum_iff_isRoot_charpoly.2 (isRoot_of_mem_roots m))).isIntegral, ?_⟩
  obtain ⟨q, e⟩ := Multiset.prod_dvd_prod_of_dvd (S := U.charpoly.roots) (X - C ·) (map (algebraMap ℚ ℂ) ∘ minpoly ℚ) fun z _ =>
    dvd_iff_isRoot.2 (by simp)
  rw [← aeval_def, ← aeval_map_algebraMap ℂ, Polynomial.map_multiset_prod, Multiset.map_map, e,
    ← (IsAlgClosed.splits _).eq_prod_roots_of_monic U.charpoly_monic, map_mul, U.aeval_self_charpoly, zero_mul]

theorem range_eq {Z : Flow} (π : Z →ₜ* Matrix.unitaryGroup (Fin n) ℂ)
    (many : {p : ℕ | p.Prime ∧ ∃ g, Z.pos g = Real.log p ∧ ∀ z ∈ spectrum ℂ (π g).1, IsAlgebraic ℚ z}.Infinite) (z) :
    ∃ g, Z.pos g = 0 ∧ π g = π z := by
  have : CompactSpace (Matrix.unitaryGroup (Fin n) ℂ) := isCompact_iff_compactSpace.1 <|
    (isCompact_closedBall (0 : ℂ) 1).matrix.of_isClosed_subset isClosed_unitary fun _ m i j => by simpa using entry_norm_bound_of_unitary m i j
  have : SeparatingDual ℂ (Matrix (Fin n) (Fin n) ℂ) := inferInstanceAs (SeparatingDual ℂ (Fin n → Fin n → ℂ))
  let p := (Fin.valEmbedding (n := 3)).trans many.natEmbedding
  obtain ⟨g, m, e⟩ : π (Z.real (Z.pos z)) ∈ Z.ker.map π.1 := mem_of_three_primes (A := Matrix (Fin n) (Fin n) ℂ)
    (fun _ : Unit => ⟨Submonoid.subtype _, continuous_subtype_val⟩) (fun a b h => Subtype.ext (h ())) (Y := π.1.range) (K := Z.ker.map π.1)
    (Z.isCompact_ker.image π.continuous).isClosed (by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact ⟨a * b * a⁻¹ * b⁻¹, by simp, by simp⟩)
    ⟨fun t => π (Z.real t), by simp, by simp [Z.real_add]⟩ (π.continuous.comp Z.continuous_real) (fun _ => ⟨_, rfl⟩)
    (Subtype.val_injective.comp p.injective) (fun a => (p a).2.1) (fun a => have ⟨g, e, alg⟩ := (p a).2.2
      ⟨π g, ⟨g, rfl⟩, ⟨_, by simp [e], map_div π ..⟩, fun _ => isIntegral_matrix alg⟩) (Z.pos z)
  exact ⟨g * Z.phase z, by simpa using m, by rw [map_mul, show π g = _ from e, ← map_mul, Z.real_mul_phase]⟩

end GaussianFoundations.Motives.Classic
end

-- CurveSquare/Composition/Convolution.lean
section
noncomputable section
namespace GaussianFoundations.Rules.Compose
open MeasureTheory GaussianFoundations.Flow Pointwise
variable {Z : Flow} {φ ψ : Z → ℝ}

theorem conv_smul (s t : ℝ) : conv (s • φ) (t • ψ) = (s * t) • conv φ ψ := by
  ext z; simp only [conv, Pi.smul_apply, smul_eq_mul, ← integral_const_mul, mul_mul_mul_comm s]

theorem conv_term_eq_zero {z : Z} (n : z ∉ tsupport φ * tsupport ψ) (y : Z) : φ (z * y⁻¹) * ψ y = 0 := by
  by_contra h
  exact n ⟨_, subset_tsupport _ (left_ne_zero_of_mul h), _, subset_tsupport _ (right_ne_zero_of_mul h), by simp⟩

theorem exists_norm_le (o : IsOpenProfile φ) : ∃ M, ∀ z, ‖φ z‖ ≤ M := o.bdd.imp fun _ h z => (Real.norm_of_nonneg (o.1 z)).trans_le (h ⟨z, rfl⟩)

variable (o : IsOpenProfile φ) (p : IsProfile ψ)
include o p

theorem integrable_conv (z : Z) : Integrable fun y => φ (z * y⁻¹) * ψ y :=
  (exists_norm_le o).elim fun _ h => p.2.bdd_mul (o.lsc.measurable.comp (by fun_prop)).aestronglyMeasurable (.of_forall fun _ => h _)

theorem continuous_conv (c : Continuous φ) : Continuous (conv φ ψ) :=
  (exists_norm_le o).elim fun M h => continuous_of_dominated (fun z => (integrable_conv o p z).1)
    (fun _ => .of_forall fun _ => norm_mul_le_of_le (h _) le_rfl) (p.2.norm.const_mul M) (.of_forall fun _ => by fun_prop)

theorem isOpen_conv : IsOpenProfile (conv φ ψ) where
  nonneg _ := integral_nonneg fun _ => mul_nonneg (o.1 _) (p.1 _)
  lsc z t l := by
    obtain ⟨f, m, w, lim⟩ := o.exists_seq
    have i n := integrable_conv (w n).isOpen p
    obtain ⟨n, h⟩ := ((integral_tendsto_of_tendsto_of_monotone (i · z) (integrable_conv o p z)
      (.of_forall fun y _ _ l => mul_le_mul_of_nonneg_right (m l _) (p.1 y)) (.of_forall fun _ => (lim _).mul_const _)).eventually_const_lt l).exists
    exact (((continuous_conv (w n).isOpen p (w n).2).tendsto z).eventually_const_lt h).mono fun z h =>
      h.trans_le (integral_mono (i n z) (integrable_conv o p z) fun y => mul_le_mul_of_nonneg_right ((w n).le o _) (p.1 y))
  bdd := o.bdd.elim fun M h => ⟨_, Set.forall_mem_range.2 fun z =>
    integral_mono (integrable_conv o p z) (p.2.const_mul M) fun y => mul_le_mul_of_nonneg_right (h ⟨_, rfl⟩) (p.1 y)⟩
  compact := .intro (IsCompact.mul o.compact p.compact) fun z n => by simp only [conv, conv_term_eq_zero n, integral_zero]

theorem integral_mul_conv {e : Z → ℝ} (k : Continuous e) (m : ∀ a b, e (a * b) = e a * e b) :
    ∫ z, e z * conv φ ψ z = (∫ z, e z * φ z) * ∫ z, e z * ψ z := by
  simp only [conv, ← integral_const_mul]
  rw [integral_integral_swap]
  · congr 1; ext y
    rw [← integral_mul_right_eq_self _ y, ← integral_mul_const]; simp [m, mul_mul_mul_comm]
  · refine ((measurePreserving_div_prod volume volume).integrable_comp_of_integrable ((o.profile.integrable_mul k).mul_prod (p.integrable_mul k))).congr
      (.of_forall fun ⟨z, y⟩ => ?_)
    dsimp; rw [mul_mul_mul_comm, ← m, div_mul_cancel, div_eq_mul_inv]

theorem mass_conv : mass (conv φ ψ) = mass φ * mass ψ := by
  simpa [mass] using integral_mul_conv o p (continuous_const (y := 1)) (by simp)

theorem comass_conv : comass (conv φ ψ) = comass φ * comass ψ := integral_mul_conv o p Z.continuous_exp Z.exp_mul

end GaussianFoundations.Rules.Compose
end
end

