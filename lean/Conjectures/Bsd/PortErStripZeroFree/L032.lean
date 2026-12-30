import Conjectures.Bsd.PortErStripZeroFree.L010

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- Places/Ideal/Basic.lean
section
noncomputable section
namespace GaussianFoundations.Places
open Filter Topology

class Lattices (Λ : Type) extends AddCommMonoid Λ, Min Λ, Max Λ, Sub Λ where
  col : Λ → ℝ
  protected inf_comm (x y : Λ) : x ⊓ y = y ⊓ x
  protected inf_assoc (x y z : Λ) : x ⊓ y ⊓ z = x ⊓ (y ⊓ z)
  protected sup_comm (x y : Λ) : x ⊔ y = y ⊔ x
  protected sup_assoc (x y z : Λ) : x ⊔ y ⊔ z = x ⊔ (y ⊔ z)
  col_nonneg (x) : 0 ≤ col x
  col_add (x y) : col (x + y) = col x + col y
  col_sup (x y) : col (x ⊔ y) = col x + col y - col (x ⊓ y)
  col_sub (x y) : col (x - y) = col x - col (x ⊓ y)
  supermodular (q x y) : col (q ⊓ x) + col (q ⊓ y) ≤ col (q ⊓ (x ⊓ y)) + col (q ⊓ (x ⊔ y))
  col_sub_inf (q x y) : col ((q - x) ⊓ y) = col (q ⊓ (x + y)) - col (q ⊓ x)
  col_sub_inf_le (q x y) : col ((q - x) ⊓ y) ≤ col (q ⊓ y)
  col_inf_sup_le (q x y) : col (q ⊓ (x ⊔ y)) ≤ col (q ⊓ (x + y))
  col_add_sub_add (x y x' y') : col (x + y - (x' + y')) ≤ col (x - x') + col (y - y')
  col_sub_sub_sub (x y x' y') : col (x - y - (x' - y')) ≤ col (x + y' - (x' + y))
  col_sup_sub (x y z) : |col ((x - z) ⊔ (y - z)) - col (x ⊔ y - z)| ≤ col (z - z)

export Lattices (col col_nonneg col_add col_sup col_sub supermodular col_sub_inf col_sub_inf_le col_inf_sup_le col_add_sub_add col_sub_sub_sub
  col_sup_sub)

class Limits (Λ : Type) extends Lattices Λ where
  exists_limit {z q : ℕ → Λ} {a : ℝ} {b : ℕ → ℝ} : Tendsto (fun n => col (z n)) atTop (𝓝 a) →
    (∀ i, Tendsto (fun n => col (q i ⊓ z n)) atTop (𝓝 (b i))) → ∃ y, col y = a ∧ ∀ i, col (q i ⊓ y) = b i

variable {Λ : Type}

section
variable [Lattices Λ] {x y z x' y' : Λ}

theorem col_comm (x y : Λ) : col (x ⊓ y) = col (y ⊓ x) := by rw [Lattices.inf_comm]
theorem col_inf_le_left (x y : Λ) : col (x ⊓ y) ≤ col x := sub_nonneg.1 (col_sub x y ▸ col_nonneg _)
theorem col_inf_le_right (x y : Λ) : col (x ⊓ y) ≤ col y := col_comm x y ▸ col_inf_le_left ..
@[simp] theorem col_zero : col (0 : Λ) = 0 := by simpa using col_add (0 : Λ) 0
@[simp] theorem col_inf_zero (x : Λ) : col (x ⊓ 0) = 0 := le_antisymm ((col_inf_le_right ..).trans_eq col_zero) (col_nonneg _)
theorem col_inf_inf_left (q x y : Λ) : col (q ⊓ (x ⊓ y)) ≤ col (q ⊓ x) := Lattices.inf_assoc q x y ▸ col_inf_le_left ..
theorem col_inf_inf_right (q x y : Λ) : col (q ⊓ (x ⊓ y)) ≤ col (q ⊓ y) := Lattices.inf_comm x y ▸ col_inf_inf_left ..
theorem col_sub_sub (q x y : Λ) : col (q - x - y) = col (q - (x + y)) := by simp [col_sub, col_sub_inf]

theorem col_triangle (x y z : Λ) : col (x - z) ≤ col (x - y) + col (y - z) := by
  simp only [col_sub]; linarith [supermodular y x z, col_inf_le_right y (x ⊓ z), col_inf_le_left y (x ⊔ z), col_comm x y]

def Below (x y : Λ) : Prop := col (x - y) ≤ 0

theorem below_iff : Below x y ↔ col x ≤ col (x ⊓ y) := by rw [Below, col_sub, sub_nonpos]

namespace Below

theorem col_inf (h : Below x y) : col (x ⊓ y) = col x := (col_inf_le_left ..).antisymm (below_iff.1 h)
theorem trans (h : Below x y) (k : Below y z) : Below x z := (col_triangle x y z).trans (add_nonpos h k)
theorem col_le (h : Below x y) : col x ≤ col y := h.col_inf ▸ col_inf_le_right ..
theorem symm (h : Below x y) (k : col y ≤ col x) : Below y x := by rwa [below_iff, col_comm, h.col_inf]

theorem col_inf_le (h : Below x y) (q : Λ) : col (q ⊓ x) ≤ col (q ⊓ y) := by
  have : col (x - y) ≤ 0 := h
  linarith [col_triangle q x y, col_sub q x, col_sub q y]

theorem add (h : Below x x') (k : Below y y') : Below (x + y) (x' + y') := (col_add_sub_add ..).trans (add_nonpos h k)
theorem sub (h : Below x x') (k : Below y' y) : Below (x - y) (x' - y') := (col_sub_sub_sub ..).trans (h.add k)

theorem inf (h : Below z x) (k : Below z y) : Below z (x ⊓ y) :=
  below_iff.2 (by linarith [h.col_inf, k.col_inf, supermodular z x y, col_inf_le_left z (x ⊔ y)])

theorem sup (h : Below x z) (k : Below y z) : Below (x ⊔ y) z := by
  have := supermodular z x y
  simp only [col_comm z] at this
  exact below_iff.2 (by linarith [h.col_inf, k.col_inf, col_sup x y, col_inf_le_left (x ⊓ y) z])

theorem sup_left (h : Below z x) (y : Λ) : Below z (x ⊔ y) := below_iff.2 (by linarith [h.col_inf, supermodular z x y, col_inf_inf_right z x y])

theorem inf_left (h : Below x z) (y : Λ) : Below (x ⊓ y) z :=
  below_iff.2 (by rw [Lattices.inf_assoc]; linarith [h.col_inf, supermodular x y z, col_inf_le_left x (y ⊔ z)])

theorem sup_right (h : Below z y) (x : Λ) : Below z (x ⊔ y) := Lattices.sup_comm y x ▸ h.sup_left x
theorem inf_right (h : Below y z) (x : Λ) : Below (x ⊓ y) z := Lattices.inf_comm y x ▸ h.inf_left x
theorem inf_inf (h : Below x x') (k : Below y y') : Below (x ⊓ y) (x' ⊓ y') := (h.inf_left y).inf (k.inf_right x)
theorem sup_sup (h : Below x x') (k : Below y y') : Below (x ⊔ y) (x' ⊔ y') := (h.sup_left y').sup (k.sup_right x')
theorem zero (x : Λ) : Below 0 x := below_iff.2 (by simpa using col_nonneg _)

end Below

theorem below_sub : Below (x - y) z ↔ Below x (y + z) := by rw [Below, col_sub_sub, Below]

variable (Λ) in
def idealMonoid : AddSubmonoid Λ := ⟨⟨{x | Below x x}, Below.add⟩, Below.zero _⟩

variable (Λ) in
def idealCon : AddCon (idealMonoid Λ) where
  r x y := Below x.1 y.1 ∧ Below y.1 x.1
  iseqv := ⟨fun x => ⟨x.2, x.2⟩, And.symm, fun h k => ⟨h.1.trans k.1, k.2.trans h.2⟩⟩
  add' h k := ⟨h.1.add k.1, h.2.add k.2⟩

variable (Λ) in
def IdealMonoid₂ : Type := (idealCon Λ).Quotient deriving AddCommMonoid

namespace IdealMonoid₂

def mk (h : Below x x) : IdealMonoid₂ Λ := (idealCon Λ).toQuotient ⟨x, h⟩
def rep (J : IdealMonoid₂ Λ) : Λ := (Quotient.out J).1

theorem below (J : IdealMonoid₂ Λ) : Below J.rep J.rep := (Quotient.out J).2
theorem rep_mk (h : Below x x) : Below (mk h).rep x ∧ Below x (mk h).rep := Quotient.mk_out (s := (idealCon Λ).toSetoid) ⟨x, h⟩
theorem mk_rep (J : IdealMonoid₂ Λ) : mk J.below = J := Quotient.out_eq J

theorem rep_add (J K : IdealMonoid₂ Λ) : Below (J + K).rep (J.rep + K.rep) ∧ Below (J.rep + K.rep) (J + K).rep := by
  have : J + K = mk (J.below.add K.below) := (congrArg₂ _ J.mk_rep K.mk_rep).symm
  rw [this]; exact rep_mk _

theorem col_congr (h : Below x y ∧ Below y x) : col x = col y := h.1.col_le.antisymm h.2.col_le
theorem col_inf_congr (h : Below x y ∧ Below y x) (q : Λ) : col (q ⊓ x) = col (q ⊓ y) := (h.1.col_inf_le q).antisymm (h.2.col_inf_le q)

instance : Lattice (IdealMonoid₂ Λ) where
  le J K := Below J.rep K.rep
  le_refl := below
  le_trans _ _ _ := Below.trans
  le_antisymm _ _ h k := Quotient.out_equiv_out.1 (And.intro h k)
  inf J K := mk (J.below.inf_inf K.below)
  sup J K := mk (J.below.sup_sup K.below)
  inf_le_left J _ := (rep_mk _).1.trans (J.below.inf_left _)
  inf_le_right _ K := (rep_mk _).1.trans (K.below.inf_right _)
  le_inf _ _ _ h k := (h.inf k).trans (rep_mk _).2
  le_sup_left J _ := (J.below.sup_left _).trans (rep_mk _).2
  le_sup_right _ K := (K.below.sup_right _).trans (rep_mk _).2
  sup_le _ _ _ h k := (rep_mk _).1.trans (h.sup k)

variable {J K E : IdealMonoid₂ Λ}

theorem le_def : J ≤ K ↔ Below J.rep K.rep := .rfl
theorem rep_inf (J K : IdealMonoid₂ Λ) : Below (J ⊓ K).rep (J.rep ⊓ K.rep) ∧ Below (J.rep ⊓ K.rep) (J ⊓ K).rep := rep_mk _
theorem rep_sup (J K : IdealMonoid₂ Λ) : Below (J ⊔ K).rep (J.rep ⊔ K.rep) ∧ Below (J.rep ⊔ K.rep) (J ⊔ K).rep := rep_mk _
theorem col_rep_add (J K : IdealMonoid₂ Λ) : col (J + K).rep = col J.rep + col K.rep := (col_congr (rep_add J K)).trans (col_add ..)

theorem le_iff : J ≤ K ↔ ∃ E, K = J + E := by
  refine ⟨fun h => ⟨mk (K.below.sub J.below), ?_⟩, fun ⟨E, e⟩ => e ▸ Below.trans (by simpa using J.below.add (.zero E.rep)) (rep_add J E).2⟩
  have l : K ≤ J + mk (K.below.sub J.below) := (below_sub.1 (rep_mk _).2).trans (rep_add ..).2
  refine l.antisymm (Below.symm l ?_)
  rw [col_rep_add, col_congr (rep_mk _), col_sub, col_comm, Below.col_inf h]; simp

theorem cancel (h : J + K ≤ J + E) : K ≤ E := by
  have l := J.below.add K.below
  refine ((below_sub.2 l).symm ?_).trans (below_sub.2 (((rep_add J K).2.trans h).trans (rep_add J E).1))
  rw [col_sub, col_add]; linarith [col_inf_le_right (J.rep + K.rep) J.rep]

theorem add_le (J : IdealMonoid₂ Λ) (h : K ≤ E) : J + K ≤ J + E := le_iff.2 ((le_iff.1 h).imp fun _ e => by rw [e, add_assoc])

end IdealMonoid₂
end

instance [Limits Λ] : Cone (IdealMonoid₂ Λ) where
  le_iff_exists_add := IdealMonoid₂.le_iff
  le_of_add_le_add := IdealMonoid₂.cancel
  translate_inf J K E := by
    obtain ⟨X, e⟩ := IdealMonoid₂.le_iff.1 (le_inf (IdealMonoid₂.le_iff.2 ⟨K, rfl⟩) (IdealMonoid₂.le_iff.2 ⟨E, rfl⟩) : J ≤ _)
    refine le_antisymm (le_inf (IdealMonoid₂.add_le J inf_le_left) (IdealMonoid₂.add_le J inf_le_right)) (e.trans_le (IdealMonoid₂.add_le J (le_inf ?_ ?_)))
    exacts [IdealMonoid₂.cancel (e.ge.trans inf_le_left), IdealMonoid₂.cancel (e.ge.trans inf_le_right)]
  size J := col J.rep
  size_add := IdealMonoid₂.col_rep_add
  size_strictMono _ _ h := lt_of_not_ge fun l => h.not_ge (Below.symm h.le l)
  complete {J} h := by
    have t := tendsto_atTop_ciInf (f := fun n => col (J n).rep) (fun _ _ l => Below.col_le (h l)) ⟨0, Set.forall_mem_range.2 fun _ => col_nonneg _⟩
    obtain ⟨y, a, b⟩ := Limits.exists_limit (q := fun n => (J n).rep) t fun i =>
      t.congr' ((eventually_ge_atTop i).mono fun n l => ((col_comm ..).trans (Below.col_inf (h l))).symm)
    rw [← a] at b t
    have l n : Below y (J n).rep := below_iff.2 (by rw [col_comm, b])
    have k : Below y y := ge_of_tendsto' (tendsto_sub_nhds_zero_iff.2 t) fun n => by
      simpa [col_sub (J n).rep, b] using (col_triangle y (J n).rep y).trans (add_le_add_left (l n) _)
    exact ⟨.mk k, fun n => (IdealMonoid₂.rep_mk k).1.trans (l n), IdealMonoid₂.col_congr (IdealMonoid₂.rep_mk k) ▸ t⟩

end GaussianFoundations.Places
end
end

-- Places/Ideal/SmithNormalForm.lean
section
noncomputable section
namespace GaussianFoundations.Places
open Filter Topology Set MeasureTheory
variable {Λ : Type} [Limits Λ] (x y : Λ) {s t : ℝ}

theorem exists_maximiser (t : ℝ) : ∃ J : IdealMonoid₂ Λ, 0 < t → ∀ z, col (x ⊓ z) - t * col z ≤ col (x ⊓ J.rep) - t * col J.rep := by
  by_cases p : 0 < t
  swap; exact ⟨0, fun h => (p h).elim⟩
  let R := range fun z : Λ => (col z, col (x ⊓ z))
  have c : IsClosed R := IsSeqClosed.isClosed fun u a h l => by
    choose z e using h
    obtain rfl := funext e
    obtain ⟨y, h, k⟩ := Limits.exists_limit (z := z) (q := fun _ => x) l.fst_nhds fun _ => l.snd_nhds
    exact ⟨y, Prod.ext h (k 0)⟩
  have k (m : ℝ) : IsCompact (R ∩ {a | m ≤ a.2 - t * a.1}) :=
    (isCompact_Icc (a := (0, 0)) (b := ((col x - m) / t, col x))).of_isClosed_subset (c.inter (isClosed_le (by fun_prop) (by fun_prop))) <| by
      rintro _ ⟨⟨z, rfl⟩, h : m ≤ col _ - t * col z⟩
      exact ⟨⟨col_nonneg _, col_nonneg _⟩, (le_div_iff₀' p).2 (by linarith [col_inf_le_left x z]), col_inf_le_left ..⟩
  obtain ⟨a, ⟨ha, a0⟩, m⟩ := (k 0).exists_isMaxOn (f := fun a => a.2 - t * a.1) ⟨_, ⟨0, rfl⟩, by simp⟩ (by fun_prop)
  have m z : col (x ⊓ z) - t * col z ≤ a.2 - t * a.1 := (le_total _ 0).elim (·.trans a0) fun h => m (a := (_, _)) ⟨⟨z, rfl⟩, h⟩
  obtain ⟨_, ⟨⟨z, rfl⟩, hz : _ ≤ col _ - t * col z⟩, l⟩ := (k (a.2 - t * a.1)).exists_isMinOn ⟨a, ha, by simp⟩ continuousOn_fst
  have b : Below z z := below_iff.2 <| l (a := (_, _)) ⟨⟨z ⊓ z, rfl⟩, by
    have := m (z ⊔ z)
    rw [col_sup] at this; simp only [mem_ofPred_eq]; linarith [supermodular x z z]⟩
  exact ⟨.mk b, fun _ w => by rw [IdealMonoid₂.col_congr (IdealMonoid₂.rep_mk b), IdealMonoid₂.col_inf_congr (IdealMonoid₂.rep_mk b)]; exact (m w).trans hz⟩

def level (t : ℝ) : IdealMonoid₂ Λ := (exists_maximiser x t).choose

theorem level_max (h : 0 < t) (z) : col (x ⊓ z) - t * col z ≤ col (x ⊓ (level x t).rep) - t * col (level x t).rep :=
  (exists_maximiser x t).choose_spec h z

theorem level_anti (p : 0 < s) (h : s ≤ t) : level x t ≤ level x s := by
  obtain rfl | h := h.eq_or_lt
  · rfl
  have a := level_max x p ((level x t).rep ⊔ (level x s).rep)
  rw [col_sup] at a
  refine below_iff.2 (le_of_mul_le_mul_left ?_ (sub_pos.2 h))
  linarith [level_max x (p.trans h) ((level x t).rep ⊓ (level x s).rep), supermodular x (level x t).rep (level x s).rep]

theorem col_level (h : 1 < t) : col (level x t).rep = 0 := by
  have := level_max x (one_pos.trans h) 0
  simp only [col_inf_zero, col_zero] at this
  nlinarith [col_inf_le_right x (level x t).rep, col_nonneg (level x t).rep]

theorem norm_sub_level (h : 0 < t) (z) : col ((x - (level x t).rep) ⊓ z) ≤ t * col z := by
  have := level_max x h ((level x t).rep + z)
  rw [col_add] at this; rw [col_sub_inf]; linarith

theorem col_sub_inf_sub (J : IdealMonoid₂ Λ) :
    col ((x - J.rep) ⊓ (y - J.rep)) = col (x ⊓ y) - (col (x ⊓ J.rep) + col (y ⊓ J.rep) - col (J.rep ⊓ (x ⊔ y))) := by
  have := abs_nonpos_iff.1 ((col_sup_sub x y J.rep).trans J.below)
  simp only [col_sub, col_sup] at this
  linarith [col_comm J.rep (x ⊔ y)]

theorem layer (n : ∀ z, col (x ⊓ z) ≤ t * col z) (D : IdealMonoid₂ Λ) :
    |col (x ⊓ y) - col ((x - D.rep) ⊓ (y - D.rep)) - t * col (y ⊓ D.rep)| ≤ t * col D.rep - col (x ⊓ D.rep) := by
  have a := n (D.rep - y)
  have b := n (y ⊓ D.rep)
  rw [col_comm, col_sub_inf, col_sub, add_comm, col_comm _ y] at a
  rw [← Lattices.inf_assoc, col_comm] at b
  rw [col_sub_inf_sub, abs_le]
  constructor <;> linarith [col_inf_sup_le D.rep x y, supermodular D.rep x y, col_comm x D.rep, col_comm y D.rep, n D.rep]

theorem col_sub_sub_inf (J D : IdealMonoid₂ Λ) : col ((x - J.rep - D.rep) ⊓ y) = col ((x - (J + D).rep) ⊓ y) := by
  have a := IdealMonoid₂.col_inf_congr (IdealMonoid₂.rep_add J D) (x - y)
  simp only [col_sub_inf, add_comm y, add_assoc] at a ⊢
  linarith [IdealMonoid₂.col_inf_congr (IdealMonoid₂.rep_add J D) x]

theorem eq_of_layers {R u : ℝ → ℝ} (h : ∀ s t, 0 < s → s ≤ t → |R t - R s| ≤ (t - s) * (u s - u t)) (p : 0 < s) (l : s ≤ t) : R t = R s := by
  have (n : ℕ) : |R t - R s| ≤ (t - s) * (u s - u t) * (1 / 2) ^ n := by
    induction n generalizing s t with
    | zero => simpa using h s t p l
    | succ n ih =>
      exact (abs_sub_le _ (R ((s + t) / 2)) _).trans ((add_le_add (ih (by linarith) (by linarith)) (ih p (by linarith))).trans_eq (by ring))
  simpa [sub_eq_zero] using ge_of_tendsto' ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _) this

theorem integrable_level {b : ℝ} (h : 0 ≤ s) : IntegrableOn (fun t => col (y ⊓ (level x t).rep)) (Ioc s b) :=
  .of_bound (by simp) (aemeasurable_restrict_of_antitoneOn measurableSet_Ioc
    fun _ a _ _ l => Below.col_inf_le (level_anti x (h.trans_lt a.1) l) y).aestronglyMeasurable (col y)
    (.of_forall fun _ => (Real.norm_of_nonneg (col_nonneg _)).trans_le (col_inf_le_left ..))

theorem col_inf_eq_integral : col (y ⊓ x) = ∫ t in Ioc 0 1, col (y ⊓ (level x t).rep) := by
  let g t := col (y ⊓ (level x t).rep)
  let H t := col ((x - (level x t).rep) ⊓ (y - (level x t).rep))
  have i {s t} (p : 0 ≤ s) (l : s ≤ t) : IntervalIntegrable g volume s t := (intervalIntegrable_iff_integrableOn_Ioc_of_le l).2 (integrable_level x y p)
  have m {s t} (p : 0 < s) (l : s ≤ t) : g t ≤ g s := Below.col_inf_le (level_anti x p l) y
  have k {s} := eq_of_layers (s := s) (t := 2) (R := fun t => H t + t * g t - ∫ u in 0..t, g u) (u := fun t => col (level x t).rep + g t) fun s t p l => by
    obtain ⟨D, e⟩ := IdealMonoid₂.le_iff.1 (level_anti x p l)
    have a := layer _ (y - (level x t).rep) (norm_sub_level x (p.trans_le l)) D
    rw [col_sub_sub_inf, col_comm _ (y - _ - _), col_sub_sub_inf, col_comm (y - (_ + D).rep), col_sub_inf y _ D.rep, col_sub_inf x _ D.rep] at a
    simp only [← IdealMonoid₂.col_inf_congr (IdealMonoid₂.rep_add _ D), ← e] at a
    have d : col D.rep = col (level x s).rep - col (level x t).rep := by rw [e, IdealMonoid₂.col_rep_add]; ring
    have b := intervalIntegral.integral_mono_on l (i p.le l) intervalIntegrable_const fun u h => m p h.1
    have c := intervalIntegral.integral_mono_on l intervalIntegrable_const (i p.le l) fun u h => m (p.trans_le h.1) h.2
    rw [intervalIntegral.integral_const, smul_eq_mul] at b c
    rw [← intervalIntegral.integral_add_adjacent_intervals (i le_rfl p.le) (i p.le l), abs_le]
    rw [abs_le, d] at a
    have := level_max x p (level x t).rep
    simp only [H, g] at b c ⊢
    constructor <;> linarith
  have z {t} (h : 1 < t) (q : Λ) : col (q ⊓ (level x t).rep) = 0 := le_antisymm ((col_inf_le_right ..).trans_eq (col_level x h)) (col_nonneg _)
  have e : H 2 + 2 * g 2 - ∫ u in 0..2, g u = col (y ⊓ x) - ∫ u in Ioc 0 1, g u := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (i le_rfl zero_le_one) (i zero_le_one one_le_two),
      intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le one_le_two,
      setIntegral_eq_zero_of_forall_eq_zero (t := Ioc 1 2) fun t h => z h.1 y]
    simp [H, g, col_sub_inf_sub, col_comm (level x 2).rep, z, col_comm x y]
  rw [← sub_eq_zero, ← abs_nonpos_iff, ← e]
  refine ge_of_tendsto (x := 𝓝[>] 0) (f := fun s => 2 * s * col y) (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))) ?_
  filter_upwards [Ioc_mem_nhdsGT two_pos] with s ⟨p, l⟩
  have a : H s ≤ _ := norm_sub_level x p _
  have b := intervalIntegral.integral_mono_on p.le (i le_rfl p.le) intervalIntegrable_const fun u _ => col_inf_le_left y _
  have c : 0 ≤ ∫ u in 0..s, g u := intervalIntegral.integral_nonneg p.le fun _ _ => col_nonneg _
  rw [intervalIntegral.integral_const, smul_eq_mul] at b
  rw [col_sub] at a
  rw [k p l, abs_le]
  have : 0 ≤ H s := col_nonneg _
  have : 0 ≤ s * g s := mul_nonneg p.le (col_nonneg _)
  simp only [g] at *
  constructor <;> linarith

def Affine (Ψ : Λ → ℝ) : Prop := ∀ x, IntegrableOn (fun t => Ψ (level x t).rep) (Ioc 0 1) ∧ Ψ x = ∫ t in Ioc 0 1, Ψ (level x t).rep

namespace Affine
variable {Ψ Ψ' : Λ → ℝ}

theorem right (y : Λ) : Affine fun x => col (y ⊓ x) := fun x => ⟨integrable_level x y le_rfl, col_inf_eq_integral x y⟩
theorem const (c : ℝ) : Affine fun _ : Λ => c := fun _ => by simp
theorem congr (h : Affine Ψ) (e : ∀ x, Ψ' x = Ψ x) : Affine Ψ' := funext e ▸ h

theorem add (h : Affine Ψ) (k : Affine Ψ') : Affine fun x => Ψ x + Ψ' x := fun x =>
  ⟨(h x).1.add (k x).1, by rw [integral_add (h x).1 (k x).1, ← (h x).2, ← (k x).2]⟩

theorem mul (h : Affine Ψ) (c : ℝ) : Affine fun x => c * Ψ x := fun x => ⟨(h x).1.const_mul c, by rw [integral_const_mul, ← (h x).2]⟩

end Affine
end GaussianFoundations.Places
end
end

-- Places/Lattice/Limit.lean
section
noncomputable section
namespace GaussianFoundations.Places
open Filter Topology
variable {Λ : Type} [Lattices Λ]

variable (Λ) in
structure Lim where
  seq : ℕ → Λ
  value : ℝ
  tendsto' : Tendsto (fun n => col (seq n)) (hyperfilter ℕ) (𝓝 value)

namespace Lim

theorem ext {x y : Lim Λ} (h : ∀ n, x.seq n = y.seq n) : x = y := by
  obtain ⟨⟨x, a, s⟩, y, b, t⟩ := x, y
  obtain rfl : x = y := funext h
  simp [tendsto_nhds_unique s t]

def ofLe (y : ℕ → Λ) (x : Lim Λ) (h : ∀ n, col (y n) ≤ col (x.seq n)) : Lim Λ := ⟨y, _, tendsto_nhds_limUnder <|
  ((isCompact_Icc (a := 0) (b := x.value + 1)).ultrafilter_le_nhds' ((hyperfilter ℕ).map fun n => col (y n))
    ((x.tendsto'.eventually_le_const (lt_add_one _)).mono fun n k => And.intro (col_nonneg _) ((h n).trans k))).imp fun _ => And.right⟩

def of (x : Λ) : Lim Λ := ⟨fun _ => x, _, tendsto_const_nhds⟩

instance instZero : Zero (Lim Λ) := ⟨of 0⟩
instance instAdd : Add (Lim Λ) := ⟨fun x y => ⟨fun n => x.seq n + y.seq n, _, (x.tendsto'.add y.tendsto').congr fun _ => (col_add ..).symm⟩⟩
instance : Min (Lim Λ) := ⟨fun x y => ofLe (fun n => x.seq n ⊓ y.seq n) x fun _ => col_inf_le_left ..⟩
instance instSub : Sub (Lim Λ) := ⟨fun x y => ofLe (fun n => x.seq n - y.seq n) x fun _ => by simp [col_sub, col_nonneg]⟩
instance : Max (Lim Λ) := ⟨fun x y => ofLe (fun n => x.seq n ⊔ y.seq n) (x + y) fun _ => le_of_le_of_eq (by simp [col_sup, col_nonneg]) (col_add ..).symm⟩

instance : Lattices (Lim Λ) :=
  { add_assoc _ _ _ := ext fun _ => add_assoc .., add_comm _ _ := ext fun _ => add_comm ..
    zero_add _ := ext fun _ => zero_add _, add_zero _ := ext fun _ => add_zero _
    nsmul := nsmulRec
    col := value
    inf_comm _ _ := ext fun _ => Lattices.inf_comm ..
    inf_assoc _ _ _ := ext fun _ => Lattices.inf_assoc ..
    sup_comm _ _ := ext fun _ => Lattices.sup_comm ..
    sup_assoc _ _ _ := ext fun _ => Lattices.sup_assoc ..
    col_nonneg x := ge_of_tendsto' x.3 fun _ => col_nonneg _
    col_add _ _ := rfl
    col_sup x y := tendsto_nhds_unique ((x ⊔ y).3.congr fun _ => col_sup ..) ((x.3.add y.3).sub (x ⊓ y).3)
    col_sub x y := tendsto_nhds_unique ((x - y).3.congr fun _ => col_sub ..) (x.3.sub (x ⊓ y).3)
    supermodular _ _ _ := le_of_tendsto_of_tendsto' ((tendsto' _).add (tendsto' _)) ((tendsto' _).add (tendsto' _)) fun _ => supermodular ..
    col_sub_inf q x y := tendsto_nhds_unique (((q - x) ⊓ y).3.congr fun _ => col_sub_inf ..) ((q ⊓ (x + y)).3.sub (q ⊓ x).3)
    col_sub_inf_le _ _ _ := le_of_tendsto_of_tendsto' (tendsto' _) (tendsto' _) fun _ => col_sub_inf_le ..
    col_inf_sup_le _ _ _ := le_of_tendsto_of_tendsto' (tendsto' _) (tendsto' _) fun _ => col_inf_sup_le ..
    col_add_sub_add _ _ _ _ := le_of_tendsto_of_tendsto' (tendsto' _) ((tendsto' _).add (tendsto' _)) fun _ => col_add_sub_add ..
    col_sub_sub_sub _ _ _ _ := le_of_tendsto_of_tendsto' (tendsto' _) (tendsto' _) fun _ => col_sub_sub_sub ..
    col_sup_sub _ _ _ := le_of_tendsto_of_tendsto' ((tendsto' _).sub (tendsto' _)).abs (tendsto' _) fun _ => col_sup_sub .. }

theorem tendsto (x : Lim Λ) : Tendsto (fun n => col (x.seq n)) (hyperfilter ℕ) (𝓝 (col x)) := x.3

@[simp] theorem col_of (x : Λ) : col (of x) = col x := rfl
theorem of_add (x y : Λ) : of (x + y) = of x + of y := ext fun _ => rfl
theorem of_inf (x y : Λ) : of (x ⊓ y) = of x ⊓ of y := ext fun _ => rfl
theorem of_sup (x y : Λ) : of (x ⊔ y) = of x ⊔ of y := ext fun _ => rfl
theorem of_sub (x y : Λ) : of (x - y) = of x - of y := ext fun _ => rfl

instance : Limits (Lim Λ) where
  exists_limit {z q a b} h k := by
    let f (k n : ℕ) := (col ((z k).seq n), fun i => col ((q i ⊓ z k).seq n))
    obtain ⟨U, m, B⟩ := (nhds_basis_opens (a, b)).exists_antitone_subbasis
    obtain ⟨j, e⟩ := exists_diagonal_nat (l := hyperfilter ℕ) (p := fun i n k => f k n ∈ U i) fun i => by
      obtain ⟨j, e⟩ := ((h.prodMk_nhds (tendsto_pi_nhds.2 k)).eventually_mem (B.mem i)).exists
      exact (((z j).tendsto.prodMk_nhds (tendsto_pi_nhds.2 fun i => (q i ⊓ z j).tendsto)).eventually_mem ((m i).2.mem_nhds e)).mono
        fun n h => ⟨j, fun _ l => B.antitone l h⟩
    have t := B.tendsto_right_iff.2 fun i _ => e i
    let y : Lim Λ := ⟨fun n => (z (j n)).seq n, a, t.fst_nhds⟩
    exact ⟨y, rfl, fun i => tendsto_nhds_unique (q i ⊓ y).tendsto (tendsto_pi_nhds.1 t.snd_nhds i)⟩

end Lim
end GaussianFoundations.Places
end
end

-- Places/Kakutani/UltrafilterSpace.lean
section
namespace GaussianFoundations.Places.Kakutani
open Cone Filter Set Topology TopologicalSpace

variable {D : Type} [Cone D] {J K E : D}

scoped instance instCanonicallyOrderedAdd_gaussianModel : CanonicallyOrderedAdd D where
  exists_add_of_le := Cone.le_iff_exists_add.1
  le_self_add _ K := Cone.le_iff_exists_add.2 ⟨K, rfl⟩
  le_add_self _ K := Cone.le_iff_exists_add.2 ⟨K, add_comm _ _⟩

scoped instance instIsOrderedCancelAddMonoid_gaussianModel : IsOrderedCancelAddMonoid D :=
  { add_le_add_left J K h E := by
      obtain ⟨F, rfl⟩ := exists_add_of_le h
      rw [add_right_comm]
      exact le_self_add
    le_of_add_le_add_left _ _ _ := Cone.le_of_add_le_add }

@[simp] theorem size_zero : size (0 : D) = 0 := by simpa using size_add (0 : D) 0

theorem size_nonneg (J : D) : 0 ≤ size J := size_zero (D := D) ▸ size_strictMono.monotone zero_le

theorem eq_of_size_le (h : J ≤ K) (hs : size K ≤ size J) : J = K :=
  h.eq_of_not_lt fun h => (size_strictMono h).not_ge hs

theorem le_of_le_add (h : E ≤ J + K) (h0 : E ⊓ J = 0) : E ≤ K := by
  have : E ≤ (K + E) ⊓ (K + J) := le_inf le_add_self (add_comm J K ▸ h)
  rwa [← Cone.translate_inf, h0, add_zero] at this

theorem exists_lub {A : Set D} (h : BddAbove A) : ∃ K, IsLUB A K := by
  have hb : BddBelow (size '' upperBounds A) := ⟨0, forall_mem_image.2 fun J _ => size_nonneg J⟩
  obtain ⟨u, -, hu, hA⟩ := exists_seq_tendsto_sInf (Nonempty.image size h) hb
  choose L hL hLu using hA
  let M (n : ℕ) := (Finset.Iic n).inf' Finset.nonempty_Iic L
  have hM (n) : M n ∈ upperBounds A := fun E hE => Finset.le_inf' _ _ fun i _ => hL i hE
  obtain ⟨K, hK, ht⟩ := complete (J := M) fun m n h => Finset.inf'_mono _ (Finset.Iic_subset_Iic.2 h) _
  have hKA : K ∈ upperBounds A := fun E hE => right_eq_sup.1 <| eq_of_size_le le_sup_right <|
    ge_of_tendsto' ht fun n => size_strictMono.monotone (sup_le (hM n hE) (hK n))
  refine ⟨K, hKA, fun F hF => inf_eq_left.1 (eq_of_size_le inf_le_left ?_)⟩
  refine (le_of_tendsto_of_tendsto' ht hu fun n => ?_).trans (csInf_le hb ⟨_, fun E hE => le_inf (hKA hE) (hF hE), rfl⟩)
  exact hLu n ▸ size_strictMono.monotone (Finset.inf'_le _ (by simp))

structure Point (D : Type) [Cone D] where
  carrier : Set D
  infClosed : InfClosed carrier
  mem_iff {J : D} : J ∈ carrier ↔ ∀ E ∈ carrier, E ⊓ J ≠ 0

def supp (J : D) : Set (Point D) := {v | J ∈ v.carrier}

variable {v : Point D} {s : Set (Point D)}

theorem notMem_supp : v ∉ supp J ↔ ∃ E, v ∈ supp E ∧ E ⊓ J = 0 := v.mem_iff.not.trans (by simp [supp])

theorem supp_mono (h : J ≤ K) : supp J ⊆ supp K := fun v hv => v.mem_iff.2 fun E hE h0 =>
  v.mem_iff.1 hv E hE (nonpos_iff_eq_zero.1 (h0 ▸ inf_le_inf_left E h))

@[simp] theorem supp_zero : supp (0 : D) = ∅ :=
  eq_empty_of_forall_notMem fun v h => v.mem_iff.1 h 0 h (inf_idem _)

theorem exists_mem_supp (v : Point D) : ∃ J, v ∈ supp J := ((notMem_supp (J := 0)).1 (by simp)).imp fun _ => And.left

theorem supp_inf (J K : D) : supp (J ⊓ K) = supp J ∩ supp K :=
  (subset_inter (supp_mono inf_le_left) (supp_mono inf_le_right)).antisymm fun v h => v.infClosed h.1 h.2

theorem supp_add (J K : D) : supp (J + K) = supp J ∪ supp K := by
  refine Subset.antisymm (fun v hv => or_iff_not_imp_left.2 fun h => ?_)
    (union_subset (supp_mono le_self_add) (supp_mono le_add_self))
  obtain ⟨E, hE, h0⟩ := notMem_supp.1 h
  exact supp_mono (le_of_le_add inf_le_right (by rw [inf_right_comm, h0]; simp)) (v.infClosed hE hv)

theorem exists_point {J : ℕ → D} (h : Antitone J) (h0 : ∀ n, J n ≠ 0) : ∃ v, ∀ n, v ∈ supp (J n) := by
  obtain ⟨s, hJ, hs⟩ := zorn_subset_nonempty {s : Set D | 0 ∉ s ∧ InfClosed s} (fun c hc hch _ => by
    refine ⟨⋃₀ c, ⟨fun ⟨s, hs, h⟩ => (hc hs).1 h, ?_⟩, fun _ => subset_sUnion_of_mem⟩
    rintro J ⟨s, hs, hJ⟩ K ⟨t, ht, hK⟩
    obtain ⟨u, hu, hsu, htu⟩ := hch.directedOn s hs t ht
    exact ⟨u, hu, (hc hu).2 (hsu hJ) (htu hK)⟩) (range J)
    ⟨by simpa using h0, by rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩; exact ⟨_, h.map_sup m n⟩⟩
  refine ⟨⟨s, hs.1.2, fun {K} => ⟨fun hK E hE h => hs.1.1 (h ▸ hs.1.2 hE hK), fun hK => ?_⟩⟩, fun n => hJ ⟨n, rfl⟩⟩
  refine hs.2 (y := {F | ∃ E ∈ s, E ⊓ K ≤ F}) ⟨by simpa using hK, ?_⟩ (fun E hE => ⟨E, hE, inf_le_left⟩)
    ⟨_, hJ ⟨0, rfl⟩, inf_le_right⟩
  rintro F ⟨E, hE, hF⟩ F' ⟨E', hE', hF'⟩
  exact ⟨_, hs.1.2 hE hE', inf_inf_distrib_right E E' K ▸ inf_le_inf hF hF'⟩

theorem supp_nonempty : (supp J).Nonempty ↔ J ≠ 0 :=
  ⟨by rintro h rfl; simp at h, fun h => (exists_point antitone_const fun _ => h).imp fun _ h => h 0⟩

theorem disjoint_supp : Disjoint (supp J) (supp K) ↔ J ⊓ K = 0 := by
  rw [← not_iff_not, not_disjoint_iff_nonempty_inter, ← supp_inf, supp_nonempty]

instance : TopologicalSpace (Point D) := generateFrom (range supp)

theorem isBasis : IsTopologicalBasis (range (supp (D := D))) where
  exists_subset_inter := by rintro _ ⟨J, rfl⟩ _ ⟨K, rfl⟩ v h; exact ⟨_, ⟨_, supp_inf J K⟩, h, le_rfl⟩
  sUnion_eq := eq_univ_of_forall fun v => by simpa using exists_mem_supp v
  eq_generateFrom := rfl

theorem isOpen_supp (J : D) : IsOpen (supp J) := isBasis.isOpen ⟨J, rfl⟩

theorem exists_le_supp_subset (hs : IsOpen s) (h : (supp J ∩ s).Nonempty) : ∃ E ≤ J, E ≠ 0 ∧ supp E ⊆ s := by
  obtain ⟨v, hJ, hv⟩ := h
  obtain ⟨_, ⟨E, rfl⟩, hE, h⟩ := isBasis.exists_subset_of_mem_open hv hs
  exact ⟨J ⊓ E, inf_le_left, supp_nonempty.1 ⟨v, v.infClosed hJ hE⟩, (supp_mono inf_le_right).trans h⟩

instance : BaireSpace (Point D) where
  baire_property s ho hd := by
    refine isBasis.dense_iff.2 ?_
    rintro _ ⟨J, rfl⟩ hJ
    choose! F hle h0 hF using fun n (J : D) (h : J ≠ 0) =>
      exists_le_supp_subset (ho n) ((hd n).inter_open_nonempty _ (isOpen_supp J) (supp_nonempty.2 h))
    let K (n : ℕ) : D := n.rec J F
    have hK (n) : K n ≠ 0 := n.rec (supp_nonempty.1 hJ) fun n => h0 n _
    obtain ⟨v, hv⟩ := exists_point (antitone_nat_of_succ_le (f := K) fun n => hle n _ (hK n)) hK
    exact ⟨v, hv 0, mem_iInter.2 fun n => hF n _ (hK n) (hv (n + 1))⟩

theorem exists_split_open (J : D) (hs : IsOpen s) : ∃ K L, J = K + L ∧ supp K ⊆ closure s ∧ Disjoint (supp L) s := by
  obtain ⟨K, hK⟩ := exists_lub (A := {E | E ≤ J ∧ supp E ⊆ s}) ⟨J, fun _ h => h.1⟩
  obtain ⟨L, hL⟩ := exists_add_of_le (hK.2 fun _ h => h.1)
  refine ⟨K, L, hL, ?_, ?_⟩ <;> by_contra h
  · obtain ⟨F, hFK, h0, hF⟩ := exists_le_supp_subset isClosed_closure.isOpen_compl (not_subset.1 h)
    obtain ⟨M, rfl⟩ := exists_add_of_le hFK
    have : F + M ≤ M := hK.2 fun E hE => le_of_le_add (hK.1 hE) <|
      disjoint_supp.1 (disjoint_compl_right.mono (hE.2.trans subset_closure) hF)
    exact h0 (by simpa using this)
  · obtain ⟨F, hFL, h0, hF⟩ := exists_le_supp_subset hs (not_disjoint_iff.1 h)
    obtain ⟨M, rfl⟩ := exists_add_of_le (hK.1 ⟨hL ▸ le_add_left hFL, hF⟩)
    have : F + M ≤ M := hK.2 fun E hE => Cone.le_of_add_le_add <|
      hK.1 ⟨by rw [hL, add_comm F E]; exact add_le_add (hK.1 hE) hFL, supp_add F E ▸ union_subset hF hE.2⟩
    exact h0 (by simpa using this)

instance : ExtremallyDisconnected (Point D) where
  open_closure s hs := isOpen_iff_forall_mem_open.2 fun v hv => by
    obtain ⟨J, hJ⟩ := exists_mem_supp v
    obtain ⟨K, L, rfl, hK, hL⟩ := exists_split_open J hs
    rw [supp_add] at hJ
    exact ⟨_, hK, isOpen_supp K, hJ.resolve_right (disjoint_right.1 (hL.closure_right (isOpen_supp L)) hv)⟩

theorem exists_continuous_residual {X : Type*} [TopologicalSpace X] [BaireSpace X] [ExtremallyDisconnected X]
    {f : X → ENNReal} (hf : ∀ t, BaireMeasurableSet {x | f x < t}) : ∃ g, Continuous g ∧ ∀ᶠ x in residual X, f x = g x := by
  have (t : ENNReal) : ∃ C, IsClopen C ∧ ∀ᶠ x in residual X, f x < t ↔ x ∈ C := by
    obtain ⟨u, hu, h⟩ := (hf t).residualEq_isOpen
    exact ⟨_, ⟨isClosed_closure, ExtremallyDisconnected.open_closure u hu⟩,
      (h.trans (closure_residualEq hu.isLocallyClosed).symm).mem_iff⟩
  choose C hC hfC using this
  have mono {a b} (h : a ≤ b) : C a ⊆ C b := by
    by_contra hn
    obtain ⟨x, hx, ha, hb⟩ := (dense_of_mem_residual ((hfC a).and (hfC b))).inter_open_nonempty _
      ((hC a).2.sdiff (hC b).1) (not_subset.1 hn)
    exact hx.2 (hb.1 ((ha.2 hx.1).trans_le h))
  let g (x) := sInf {t | x ∈ C t}
  have le {x t} (h : x ∈ C t) : g x ≤ t := sInf_le h
  have ge {x t} (h : x ∉ C t) : t ≤ g x := le_sInf fun a ha => le_of_not_ge fun hat => h (mono hat ha)
  refine ⟨g, continuous_iff_continuousAt.2 fun x => tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩, ?_⟩
  · obtain ⟨t, hat, ht⟩ := exists_between ha
    filter_upwards [(hC t).compl.2.mem_nhds fun h => (le h).not_gt ht] with y hy using hat.trans_le (ge hy)
  · obtain ⟨t, ht, hat⟩ := exists_between ha
    filter_upwards [(hC t).2.mem_nhds (by_contra fun h => (ge h).not_gt ht)] with y hy using (le hy).trans_lt hat
  · obtain ⟨Q, hQ, hd⟩ := exists_countable_dense ENNReal
    filter_upwards [(eventually_countable_ball hQ).2 fun t _ => hfC t] with x hx
    refine le_antisymm (not_lt.1 fun h => ?_) (not_lt.1 fun h => ?_) <;> obtain ⟨t, ht, h1, h2⟩ := hd.exists_between h
    · exact (ge (mt (hx t ht).2 h2.not_gt)).not_gt h1
    · exact (le ((hx t ht).1 h1)).not_gt h2

variable (D) in
theorem exists_units : ∃ S : Set D, S.PairwiseDisjoint supp ∧ Dense (⋃ E : S, supp E.1) := by
  obtain ⟨S, hS⟩ := zorn_subset {S : Set D | S.PairwiseDisjoint supp} fun c hc hch =>
    ⟨⋃₀ c, (pairwiseDisjoint_sUnion hch.directedOn).2 hc, fun _ => subset_sUnion_of_mem⟩
  refine ⟨S, hS.1, isBasis.dense_iff.2 ?_⟩
  rintro _ ⟨J, rfl⟩ hJ
  rw [← not_disjoint_iff_nonempty_inter, disjoint_iUnion_right]
  exact fun h => hJ.ne_empty <| disjoint_self.1 <| h ⟨J, hS.mem_of_prop_insert (PairwiseDisjoint.insert hS.1 fun E hE _ => h ⟨E, hE⟩)⟩

end GaussianFoundations.Places.Kakutani
end

-- Places/Kakutani/Main.lean
section
noncomputable section

namespace GaussianFoundations.Places.Kakutani
end GaussianFoundations.Places.Kakutani
section
open GaussianFoundations GaussianFoundations.Places GaussianFoundations.Places.Kakutani
open Cone Filter Set Topology MeasureTheory Function
open scoped ENNReal

variable {D : Type} [Cone D] {J K L : D} {s t : Set (Point D)}

instance : MeasurableSpace (Point D) where
  MeasurableSet' := BaireMeasurableSet
  measurableSet_empty := isOpen_empty.baireMeasurableSet
  measurableSet_compl _ := .compl
  measurableSet_iUnion _ := .iUnion

instance : OpensMeasurableSpace (Point D) := ⟨MeasurableSpace.generateFrom_le fun s (h : IsOpen s) => h.baireMeasurableSet⟩

theorem GaussianFoundations.Places.Kakutani.measurableSet_supp (J : D) : MeasurableSet (supp J) := (isOpen_supp J).measurableSet

def GaussianFoundations.Places.Kakutani.Within (J : D) (s : Set (Point D)) : Prop := ∀ᶠ v in residual _, v ∈ supp J → v ∈ s

theorem GaussianFoundations.Places.Kakutani.Within.mono (h : Within K s) (hJ : J ≤ K) (hs : s ⊆ t) : Within J t :=
  Eventually.mono h fun _ h hv => hs (h (supp_mono hJ hv))

theorem GaussianFoundations.Places.Kakutani.Within.add (hJ : Within J s) (hK : Within K s) : Within (J + K) s :=
  (hJ.and hK).mono fun _ h => supp_add J K ▸ or_imp.2 h

theorem GaussianFoundations.Places.Kakutani.eq_zero_of_meagre (h : ∀ᶠ v in residual _, v ∉ supp J) : J = 0 := by
  by_contra h0
  obtain ⟨v, h1, h2⟩ := (dense_of_mem_residual h).inter_open_nonempty _ (isOpen_supp J) (supp_nonempty.2 h0)
  exact h2 h1

theorem GaussianFoundations.Places.Kakutani.exists_split (J : D) (s) : ∃ K, MeasurableSet s → ∃ L, J = K + L ∧ Within K s ∧ Within L sᶜ := by
  by_cases hs : MeasurableSet s
  · obtain ⟨u, hu, h⟩ := BaireMeasurableSet.residualEq_isOpen hs
    obtain ⟨K, L, hJ, hK, hL⟩ := exists_split_open J hu
    exact ⟨K, fun _ => ⟨L, hJ, (h.trans (closure_residualEq hu.isLocallyClosed).symm).mem_iff.mono fun v h hv => h.2 (hK hv),
      h.mem_iff.mono fun v h hv => mt h.1 (disjoint_left.1 hL hv)⟩⟩
  · exact ⟨0, fun h => (hs h).elim⟩

def GaussianFoundations.Places.Kakutani.part (J : D) (s : Set (Point D)) : D := (exists_split J s).choose

theorem GaussianFoundations.Places.Kakutani.part_spec (J : D) (hs : MeasurableSet s) : ∃ L, J = part J s + L ∧ Within (part J s) s ∧ Within L sᶜ :=
  (exists_split J s).choose_spec hs

theorem GaussianFoundations.Places.Kakutani.le_part (hs : MeasurableSet s) : K ≤ part J s ↔ K ≤ J ∧ Within K s := by
  obtain ⟨L, hJ, hP, hL⟩ := part_spec J hs
  refine ⟨fun h => ⟨(le_add_right h).trans hJ.ge, hP.mono h le_rfl⟩,
    fun h => le_of_le_add (h.1.trans (hJ.trans (add_comm _ L)).le) (eq_zero_of_meagre ?_)⟩
  rw [supp_inf]
  filter_upwards [h.2, hL] with v h1 h2 hv using h2 hv.2 (h1 hv.1)

theorem GaussianFoundations.Places.Kakutani.part_add_eq (hs : MeasurableSet s) (hK : Within K s) (hL : Within L sᶜ) : part (K + L) s = K := by
  obtain ⟨h, hP⟩ := (le_part (J := K + L) hs).1 le_rfl
  refine (le_of_le_add (h.trans (add_comm K L).le) (eq_zero_of_meagre ?_)).antisymm ((le_part hs).2 ⟨le_self_add, hK⟩)
  rw [supp_inf]
  filter_upwards [hP, hL] with v h1 h2 hv using h2 hv.2 (h1 hv.1)

theorem GaussianFoundations.Places.Kakutani.part_add (J K : D) (hs : MeasurableSet s) : part (J + K) s = part J s + part K s := by
  obtain ⟨L, hJ, hP, hL⟩ := part_spec J hs
  obtain ⟨M, hK, hQ, hM⟩ := part_spec K hs
  rw [← part_add_eq hs (hP.add hQ) (hL.add hM), add_add_add_comm, ← hJ, ← hK]

theorem GaussianFoundations.Places.Kakutani.part_eq_self (hs : MeasurableSet s) (h : Within J s) : part J s = J := by
  simpa using part_add_eq (L := 0) hs h (by simp [Within])

theorem GaussianFoundations.Places.Kakutani.part_eq_zero (hs : MeasurableSet s) : part J s = 0 ↔ Within J sᶜ := by
  refine ⟨fun h => ?_, fun h => by simpa using part_add_eq (K := 0) hs (by simp [Within]) h⟩
  obtain ⟨L, hJ, -, hL⟩ := part_spec J hs
  rwa [hJ, h, zero_add]

theorem GaussianFoundations.Places.Kakutani.part_union (J : D) (hs : MeasurableSet s) (ht : MeasurableSet t) (h : Disjoint s t) :
    part J (s ∪ t) = part J s + part J t := by
  obtain ⟨K, hJ, hP, hK⟩ := part_spec J hs
  obtain ⟨L, hKL, hQ, hL⟩ := part_spec K ht
  have : part J t = part K t := by
    rw [hJ, part_add _ _ ht, (part_eq_zero ht).2 (hP.mono le_rfl h.subset_compl_right), zero_add]
  rw [this, ← part_add_eq (L := L) (hs.union ht) ((hP.mono le_rfl subset_union_left).add (hQ.mono le_rfl subset_union_right)), add_assoc, ← hKL, ← hJ]
  exact ((hK.mono (le_add_self.trans hKL.ge) le_rfl).and hL).mono fun v h hv => not_or.2 ⟨h.1 hv, h.2 hv⟩

theorem GaussianFoundations.Places.Kakutani.hasSum_part (J : D) {s : ℕ → Set (Point D)} (hs : ∀ n, MeasurableSet (s n)) (h : Pairwise (Disjoint on s)) :
    HasSum (fun n => size (part J (s n))) (size (part J (⋃ n, s n))) := by
  let t (n : ℕ) := ⋃ i, s (i + n)
  have ht (n) : MeasurableSet (t n) := .iUnion fun _ => hs _
  have hd (n) : Disjoint (s n) (t (n + 1)) := disjoint_iUnion_right.2 fun i => h (by omega)
  have step (n) : part J (t n) = part J (s n) + part J (t (n + 1)) := by
    rw [← part_union J (hs n) (ht _) (hd n)]
    simpa [t, add_assoc, add_comm 1] using congrArg (part J) (union_iUnion_nat_succ fun i => s (i + n)).symm
  obtain ⟨K, hK, lim⟩ := complete (antitone_nat_of_succ_le (f := fun n => part J (t n)) fun n => le_add_self.trans (step n).ge)
  obtain rfl : K = 0 := eq_zero_of_meagre <| by
    filter_upwards [eventually_countable_forall.2 fun n => ((le_part (ht n)).1 (hK n)).2] with v h hv
    obtain ⟨n, hn⟩ := mem_iUnion.1 (h 0 hv)
    exact disjoint_left.1 (hd n) hn (h _ hv)
  have (n : ℕ) : size (part J (s n)) = size (part J (t n)) - size (part J (t (n + 1))) := by rw [step n, size_add]; ring
  rw [hasSum_iff_tendsto_nat_of_nonneg fun _ => size_nonneg _]
  simp_rw [this, Finset.sum_range_sub' fun n => size (part J (t n))]
  simpa [t] using lim.const_sub (size (part J (t 0)))

def GaussianFoundations.Places.Kakutani.mass (J : D) : Measure (Point D) :=
  .ofMeasurable (fun s _ => .ofReal (size (part J s))) (by simp [(part_eq_zero (J := J) .empty).2 (by simp [Within])])
    fun s hs h => by
      rw [← (hasSum_part J hs h).tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ => size_nonneg _) (hasSum_part J hs h).summable]

theorem GaussianFoundations.Places.Kakutani.mass_apply (J : D) (hs : MeasurableSet s) : mass J s = .ofReal (size (part J s)) := Measure.ofMeasurable_apply s hs

theorem GaussianFoundations.Places.Kakutani.mass_univ (J : D) : mass J univ = .ofReal (size J) := by
  rw [mass_apply J .univ, part_eq_self .univ (by simp [Within])]

instance : IsFiniteMeasure (mass J) := ⟨by simp [mass_univ]⟩

theorem GaussianFoundations.Places.Kakutani.mass_add (J K : D) : mass (J + K) = mass J + mass K := by
  ext s hs
  simp [mass_apply _ hs, part_add _ _ hs, size_add, ENNReal.ofReal_add, size_nonneg]

theorem GaussianFoundations.Places.Kakutani.mass_eq_zero (hs : MeasurableSet s) : mass J s = 0 ↔ Within J sᶜ := by
  rw [mass_apply J hs, ← part_eq_zero hs, ENNReal.ofReal_eq_zero]
  exact ⟨fun h => (eq_of_size_le zero_le (by simpa using h)).symm, fun h => by simp [h]⟩

variable (D) in
def GaussianFoundations.Places.Kakutani.units : Set D := (exists_units D).choose

theorem GaussianFoundations.Places.Kakutani.disjoint_units : Pairwise (Disjoint on fun E : units D => supp E.1) := (exists_units D).choose_spec.1.subtype _ _

theorem GaussianFoundations.Places.Kakutani.eventually_mem_unit : ∀ᶠ v in residual _, ∃ E : units D, v ∈ supp E.1 :=
  mem_of_superset (residual_of_dense_open (isOpen_iUnion fun _ => isOpen_supp _) (exists_units D).choose_spec.2)
    fun _ => mem_iUnion.1

instance : MeasureSpace (Point D) := ⟨.sum fun E : units D => mass E.1⟩

theorem GaussianFoundations.Places.Kakutani.volume_apply (hs : MeasurableSet s) : volume s = ∑' E : units D, mass E.1 s := Measure.sum_apply _ hs

theorem GaussianFoundations.Places.Kakutani.volume_unit (E : units D) : volume (supp E.1) < ∞ := by
  rw [volume_apply (measurableSet_supp _), tsum_eq_single E]
  · exact measure_lt_top _ _
  · exact fun F h => (mass_eq_zero (measurableSet_supp _)).2 (.of_forall (disjoint_units h).subset_compl_right)

theorem GaussianFoundations.Places.Kakutani.ae_eq_residual : ae (volume : Measure (Point D)) = residual _ := by
  refine le_antisymm (fun s h => ?_) fun s h => ?_
  · have hs : MeasurableSet sᶜ := (BaireMeasurableSet.of_mem_residual h).compl
    rw [mem_ae_iff, volume_apply hs, ENNReal.tsum_eq_zero]
    exact fun E => (mass_eq_zero hs).2 (mem_of_superset h fun v hv _ => not_not.2 hv)
  · obtain ⟨t, hst, ht, h0⟩ := exists_measurable_superset_of_null (mem_ae_iff.1 h)
    rw [volume_apply ht, ENNReal.tsum_eq_zero] at h0
    obtain ⟨u, hu, htu⟩ := BaireMeasurableSet.residualEq_isOpen ht
    filter_upwards [htu.mem_iff] with v hv
    by_contra hs
    obtain ⟨w, hw, E, hE⟩ := (dense_of_mem_residual eventually_mem_unit).inter_open_nonempty u hu ⟨v, hv.1 (hst hs)⟩
    obtain ⟨x, hx, h1, h2⟩ := (dense_of_mem_residual (htu.mem_iff.and ((mass_eq_zero ht).1 (h0 E)))).inter_open_nonempty _
      (hu.inter (isOpen_supp _)) ⟨w, hw, hE⟩
    exact h2 hx.2 (h1.2 hx.1)

theorem GaussianFoundations.Places.Kakutani.mass_eq_zero_iff_volume (hs : MeasurableSet s) : mass J s = 0 ↔ volume (s ∩ supp J) = 0 := by
  rw [mass_eq_zero hs, measure_eq_zero_iff_ae_notMem, ae_eq_residual]
  exact eventually_congr (.of_forall fun _ => not_and'.symm)

instance : (volume : Measure (Point D)).IsOpenPosMeasure where
  open_pos s hs hn h := not_isMeagre_of_isOpen hs hn (by rwa [IsMeagre, ← ae_eq_residual, compl_mem_ae_iff])

theorem GaussianFoundations.Places.Kakutani.exists_continuous {f : Point D → ℝ≥0∞} (hf : Measurable f) : ∃ g, Continuous g ∧ ∀ᵐ v, f v = g v :=
  ae_eq_residual (D := D) ▸ exists_continuous_residual fun _ => hf measurableSet_Iio

instance : SigmaFinite (volume.restrict (supp J)) := by
  let S := (fun E : units D => supp E.1) '' {E | 0 < mass J (supp E.1)}
  have hS : S.Countable := (Measure.countable_meas_pos_of_disjoint_iUnion (fun _ => measurableSet_supp _) disjoint_units).image _
  refine Measure.sigmaFinite_of_countable (hS.insert (⋃₀ S)ᶜ) ?_ (by simp)
  rintro _ (rfl | ⟨E, -, rfl⟩)
  · refine lt_of_eq_of_lt ?_ ENNReal.zero_lt_top
    rw [Measure.restrict_apply' (measurableSet_supp J), measure_eq_zero_iff_ae_notMem, ae_eq_residual]
    refine eventually_mem_unit.mono fun v ⟨E, hE⟩ h => h.1 ⟨_, ⟨E, (pos_iff_ne_zero (a := mass J (supp E.1))).2 ?_, rfl⟩, hE⟩
    exact mt (mass_eq_zero_iff_volume (measurableSet_supp _)).1 (((isOpen_supp _).inter (isOpen_supp J)).measure_ne_zero _ ⟨v, hE, h.2⟩)
  · exact (Measure.restrict_apply_le _ _).trans_lt (volume_unit E)

theorem GaussianFoundations.Places.Kakutani.exists_density (J : D) : ∃ g, Continuous g ∧ volume.withDensity g = mass J := by
  obtain ⟨g, hg, h⟩ := exists_continuous (((mass J).measurable_rnDeriv (volume.restrict (supp J))).indicator (measurableSet_supp J))
  refine ⟨g, hg, ?_⟩
  rw [← withDensity_congr_ae h, withDensity_indicator (measurableSet_supp J), Measure.withDensity_rnDeriv_eq]
  exact .mk fun s hs h => by rwa [mass_eq_zero_iff_volume hs, ← Measure.restrict_apply hs]

def GaussianFoundations.Places.Kakutani.ord (J : D) : Point D → ℝ≥0∞ := (exists_density J).choose

theorem GaussianFoundations.Places.Kakutani.continuous_ord (J : D) : Continuous (ord J) := (exists_density J).choose_spec.1

theorem GaussianFoundations.Places.Kakutani.withDensity_ord (J : D) : volume.withDensity (ord J) = mass J := (exists_density J).choose_spec.2

theorem GaussianFoundations.Places.Kakutani.lintegral_ord (J : D) : ∫⁻ v, ord J v = .ofReal (size J) := by simp [← mass_univ, ← withDensity_ord]

theorem GaussianFoundations.Places.Kakutani.ord_add (J K : D) : ord (J + K) = ord J + ord K := by
  refine Measure.eq_of_ae_eq (μ := volume) ?_ (by (have fRule := @continuous_ord; fun_prop)) (by (have fRule := @continuous_ord; fun_prop))
  rw [← withDensity_eq_iff (by (have fRule := @continuous_ord; fun_prop)) (by (have fRule := @continuous_ord; fun_prop)) (by simp [lintegral_ord]), withDensity_add_left (by (have fRule := @continuous_ord; fun_prop))]
  simp only [withDensity_ord, mass_add]

theorem GaussianFoundations.Places.Kakutani.ord_eq_zero (J : D) : ∀ᵐ v, v ∉ supp J → ord J v = 0 := by
  have hs := (measurableSet_supp J).compl
  refine (setLIntegral_eq_zero_iff hs (by (have fRule := @continuous_ord; fun_prop))).1 ?_
  rw [← withDensity_apply _ hs, withDensity_ord, mass_eq_zero_iff_volume hs]
  simp

theorem GaussianFoundations.Places.Kakutani.min_ord (h : J ⊓ K = 0) (v) : min (ord J v) (ord K v) = 0 := by
  refine congrFun (Measure.eq_of_ae_eq (μ := volume) ?_ ((continuous_ord J).min (continuous_ord K)) continuous_zero) v
  filter_upwards [ord_eq_zero J, ord_eq_zero K] with v hJ hK
  by_cases hv : v ∈ supp J
  · simp [hK (disjoint_left.1 (disjoint_supp.2 h) hv)]
  · simp [hJ hv]

theorem GaussianFoundations.Places.Kakutani.ord_inf_sup (J K : D) (v) : ord (J ⊓ K) v = min (ord J v) (ord K v) ∧ ord (J ⊔ K) v = max (ord J v) (ord K v) := by
  obtain ⟨M, hM⟩ : ∃ M, J ⊓ K = M := ⟨_, rfl⟩
  obtain ⟨A, rfl⟩ := exists_add_of_le (hM.ge.trans inf_le_left)
  obtain ⟨B, rfl⟩ := exists_add_of_le (hM.ge.trans inf_le_right)
  have h0 : A ⊓ B = 0 := by simpa [← Cone.translate_inf] using hM
  have : (M + A) ⊔ (M + B) = M + B + A := by
    refine (sup_le (by gcongr; exact le_self_add) le_self_add).antisymm ?_
    obtain ⟨E, hE⟩ := exists_add_of_le (le_sup_right : M + B ≤ (M + A) ⊔ _)
    rw [hE, add_le_add_iff_left]
    exact le_of_le_add (Cone.le_of_add_le_add (le_sup_left.trans (hE.trans (add_assoc ..)).le)) h0
  rw [hM, this]
  rcases min_eq_bot.1 (min_ord h0 v) with h | h <;> simp [ord_add, h]

theorem GaussianFoundations.Places.Kakutani.ord_part (J : D) (hs : MeasurableSet s) : ∀ᵐ v, ord (part J s) v = s.indicator (ord J) v := by
  obtain ⟨L, hJ, hP, hL⟩ := part_spec J hs
  rw [Within, ← ae_eq_residual] at hP hL
  filter_upwards [hP, hL, ord_eq_zero (part J s), ord_eq_zero L] with v h1 h2 h3 h4
  by_cases hv : v ∈ s
  · rw [indicator_of_mem hv, congrArg ord hJ, ord_add, Pi.add_apply, h4 fun h => h2 h hv, add_zero]
  · rw [indicator_of_notMem hv, h3 (mt h1 hv)]

theorem GaussianFoundations.Places.nonempty_spectrum (D : Type) [Cone D] : Nonempty (Spectrum D) := .intro {
  Ω := Point D
  semifinite {s} hs h := by
    rw [volume_apply hs, Ne, ENNReal.tsum_eq_zero, not_forall] at h
    obtain ⟨E, hE⟩ := h
    exact ⟨s ∩ supp E.1, inter_subset_left, hs.inter (measurableSet_supp _), mt (mass_eq_zero_iff_volume hs).2 hE,
      measure_ne_top_of_subset inter_subset_right (volume_unit E).ne⟩
  ord := ord
  continuous_ord := continuous_ord
  ord_add J K := congrFun (ord_add J K)
  ord_inf J K v := (ord_inf_sup J K v).1
  ord_sup J K v := (ord_inf_sup J K v).2
  lintegral_ord := lintegral_ord
  exists_restrict J _ hs := ⟨_, ord_part J hs⟩
  exists_ord_ne := by
    rintro s hs ⟨v, hv⟩
    obtain ⟨_, ⟨J, rfl⟩, hJ, h⟩ := isBasis.exists_subset_of_mem_open hv hs
    by_contra! h0
    refine (isOpen_supp J).measure_ne_zero volume ⟨v, hJ⟩ ?_
    rw [← inter_eq_right.2 h, ← mass_eq_zero_iff_volume hs.measurableSet, ← withDensity_ord, withDensity_apply _ hs.measurableSet]
    exact setLIntegral_eq_zero hs.measurableSet (h0 J)
  exists_continuous := exists_continuous }

end
end
end

-- Places/Ideal/IdealsToPlaces.lean
section
noncomputable section
namespace GaussianFoundations.Places
open AddSubgroup hiding closure
open Filter Topology Set MeasureTheory
open scoped ENNReal
variable {Λ : Type} [Limits Λ]

variable (Λ) in
def idealSpectrum : Spectrum (IdealMonoid₂ Λ) := (nonempty_spectrum _).some

variable (Λ) in
abbrev Spot : Type := (idealSpectrum Λ).Ω

def ord (J : IdealMonoid₂ Λ) : Spot Λ → ℝ≥0∞ := (idealSpectrum Λ).ord J
def depth (J : IdealMonoid₂ Λ) (v : Spot Λ) : ℝ := (ord J v).toReal

section
variable (J K : IdealMonoid₂ Λ) (v : Spot Λ)

theorem continuous_ord : Continuous (ord J) := (idealSpectrum Λ).continuous_ord J
theorem measurable_ord : Measurable (ord J) := (continuous_ord J).measurable
theorem measurable_depth : Measurable (depth J) := (measurable_ord J).ennreal_toReal
@[simp] theorem ord_add : ord (J + K) v = ord J v + ord K v := (idealSpectrum Λ).ord_add ..
@[simp] theorem ord_inf : ord (J ⊓ K) v = min (ord J v) (ord K v) := (idealSpectrum Λ).ord_inf ..
@[simp] theorem ord_sup : ord (J ⊔ K) v = max (ord J v) (ord K v) := (idealSpectrum Λ).ord_sup ..
theorem ord_mono {J K : IdealMonoid₂ Λ} (h : J ≤ K) (v) : ord J v ≤ ord K v := by rw [← min_eq_left_iff, ← ord_inf, inf_eq_left.2 h]
theorem lintegral_ord : ∫⁻ v, ord J v = .ofReal (col J.rep) := (idealSpectrum Λ).lintegral_ord J
theorem ae_ord_ne_top : ∀ᵐ v, ord J v ≠ ∞ := (ae_lt_top (measurable_ord J) (by simp [lintegral_ord])).mono fun _ h => h.ne
@[simp] theorem depth_nonneg : 0 ≤ depth J v := ENNReal.toReal_nonneg
theorem integrable_depth : Integrable (depth J) := integrable_toReal_of_lintegral_ne_top (measurable_ord J).aemeasurable (by simp [lintegral_ord])

theorem integral_depth : ∫ v, depth J v = col J.rep :=
  (integral_toReal (measurable_ord J).aemeasurable ((ae_ord_ne_top J).mono fun _ h => h.lt_top)).trans (by simp [lintegral_ord, col_nonneg])

theorem ae_depth_add : ∀ᵐ v, depth (J + K) v = depth J v + depth K v := by
  filter_upwards [ae_ord_ne_top J, ae_ord_ne_top K] with v a b using by simp [depth, ENNReal.toReal_add a b]

end

theorem ae_of_ord {P : Spot Λ → Prop} (m : MeasurableSet {v | P v}) (h : ∀ K, ∀ᵐ v, ord K v ≠ 0 → P v) : ∀ᵐ v, P v := by
  obtain ⟨g, c, e⟩ := (idealSpectrum Λ).exists_continuous ((measurable_one (α := ℝ≥0∞)).indicator m.compl)
  refine e.mono fun v hv => by_contra fun n => ?_
  have o : IsOpen {v | g v ≠ 0} := isOpen_ne.preimage c
  obtain ⟨K, w, k⟩ := (idealSpectrum Λ).exists_ord_ne o ⟨v, by simp [← hv, n]⟩
  refine (o.inter (isOpen_ne.preimage (continuous_ord K))).measure_ne_zero volume ⟨w, k⟩ (measure_eq_zero_iff_ae_notMem.2 ?_)
  filter_upwards [e, h K] with v e h ⟨a, b⟩ using a (by simp [← e, h b])

theorem le_of_ae {f g : Spot Λ → ℝ} (c : Continuous f) (c' : Continuous g) (h : ∀ᵐ v, f v ≤ g v) (v) : f v ≤ g v :=
  (isClosed_le c c').closure_subset (Measure.dense_of_ae h v)

theorem ae_le_on_closure {H H' : Spot Λ → ℝ → ℝ → ℝ} (z : ∀ v, H v 0 0 = 0) (z' : ∀ v, H' v 0 0 = 0)
    (i : ∀ J K, Integrable fun v => H v (depth J v) (depth K v)) (i' : ∀ J K, Integrable fun v => H' v (depth J v) (depth K v))
    (h : ∀ J K, ∫ v, H v (depth J v) (depth K v) ≤ ∫ v, H' v (depth J v) (depth K v)) {C : Set (IdealMonoid₂ Λ)} (c : C.Countable) :
    ∀ᵐ v, ∀ a ∈ AddSubgroup.closure ((depth · v) '' C), ∀ b ∈ AddSubgroup.closure ((depth · v) '' C), 0 ≤ a → 0 ≤ b → H v a b ≤ H' v a b := by
  have l J K := ae_le_of_forall_setIntegral_le (i J K) (i' J K) fun s m _ => by
    obtain ⟨J', a⟩ := (idealSpectrum Λ).exists_restrict J m
    obtain ⟨K', b⟩ := (idealSpectrum Λ).exists_restrict K m
    simp only [← integral_indicator m]
    convert h J' K' using 1 <;> apply integral_congr_ae <;> filter_upwards [a, b] with v a b <;>
      by_cases k : v ∈ s <;> simp [depth, ord, a, b, k, z, z']
  choose d hd using fun J K : IdealMonoid₂ Λ => IdealMonoid₂.le_iff.1 (inf_le_left : J ⊓ K ≤ J)
  let M := AddSubmonoid.closure C
  have : Countable M := by
    have := c.to_subtype
    rw [show M = _ from AddSubmonoid.closure_eq_mrange C]; exact (countable_range (FreeAddMonoid.lift (Subtype.val : C → IdealMonoid₂ Λ))).to_subtype
  filter_upwards [ae_all_iff.2 fun p : (M × M) × M × M => l (d p.1.1 p.1.2) (d p.2.1 p.2.2), ae_all_iff.2 fun J : M => ae_ord_ne_top J.1] with v l f
  have r a (ha : a ∈ AddSubgroup.closure ((depth · v) '' C)) : ∃ J K : M, depth J.1 v = depth K.1 v + a := by
    induction ha using AddSubgroup.closure_induction with
    | mem _ h => obtain ⟨J, h, rfl⟩ := h; let J : M := ⟨J, AddSubmonoid.subset_closure h⟩; exact ⟨J + J, J, by simp [depth, J, ENNReal.toReal_add (f J) (f J)]⟩
    | zero => exact ⟨0, 0, by simp⟩
    | neg _ _ h => obtain ⟨J, K, e⟩ := h; exact ⟨K, J, by linarith⟩
    | add _ _ _ _ h k =>
      obtain ⟨⟨J, K, e⟩, J', K', e'⟩ := h, k
      exact ⟨J + J', K + K', by simp only [depth, AddSubmonoid.coe_add, ord_add, ENNReal.toReal_add (f _) (f _)] at e e' ⊢; linarith⟩
  have r a (ha : a ∈ AddSubgroup.closure ((depth · v) '' C)) (p : 0 ≤ a) : ∃ x : M × M, depth (d x.1.1 x.2.1) v = a := by
    obtain ⟨J, K, e⟩ := r a ha
    have k := congrArg (ord · v) (hd J K)
    simp only [ord_add, ord_inf, min_eq_right ((ENNReal.toReal_le_toReal (f K) (f J)).1 ((le_add_of_nonneg_right p).trans e.ge))] at k
    rw [depth, k, ENNReal.toReal_add (f K) fun h => f J (by simp [k, h])] at e
    exact ⟨(J, K), add_left_cancel e⟩
  intro a ha b hb p q
  obtain ⟨⟨x, rfl⟩, y, rfl⟩ := r a ha p, r b hb q
  exact l (x, y)

def prim (σ : Spot Λ → ℝ → ℝ) (v : Spot Λ) (a : ℝ) : ℝ := ∫ b in Ioc 0 a, σ v b

def Steps (f : ℝ → ℝ) (u : ℝ) : Prop := ∀ n : ℕ, ∀ a ∈ Ico (n * u) (n * u + u), f a = f (n * u)

structure Density (p : Prop) (Ψ : Λ → ℝ) (σ : Spot Λ → ℝ → ℝ) : Prop where
  measurable : Measurable fun x : Spot Λ × ℝ => σ x.1 x.2
  bound : ∃ c, ∀ v a, |σ v a| ≤ c
  right (v a) : ContinuousWithinAt (σ v) (Ici a) a
  continuous : p → ∀ a, Continuous (prim σ · a)
  steps : ∃ C : Set (IdealMonoid₂ Λ), C.Countable ∧ ∀ v, ∀ u > 0, (∀ J ∈ C, depth J v ∈ zmultiples u) → Steps (σ v) u
  eq {x} (h : Below x x) : Ψ x = ∫ v, prim σ v (depth (.mk h) v)

namespace Density
variable {p : Prop} {Ψ Ψ' : Λ → ℝ} {σ σ' : Spot Λ → ℝ → ℝ} {a b : ℝ}

theorem one : Density p (col (Λ := Λ)) fun _ _ => 1 :=
  ⟨measurable_const, ⟨1, by simp⟩, fun _ _ => continuousWithinAt_const, fun _ _ => continuous_const (y := ∫ _ in Ioc 0 _, (1 : ℝ)),
    ⟨∅, by simp [Steps]⟩, fun h => by simp [prim, integral_depth, IdealMonoid₂.col_congr (IdealMonoid₂.rep_mk h)]⟩

theorem weaken (h : Density True Ψ σ) : Density p Ψ σ := { h with continuous := fun _ => h.continuous trivial }

variable (h : Density p Ψ σ)
include h

theorem congr (e : ∀ x, Ψ' x = Ψ x) (e' : ∀ v a, σ' v a = σ v a) : Density p Ψ' σ' := funext e ▸ funext₂ e' ▸ h

theorem integrableOn (v a b) : IntegrableOn (σ v) (Ioc a b) :=
  h.bound.elim fun c k => .of_bound (by simp) (h.measurable.comp measurable_prodMk_left).aestronglyMeasurable c (.of_forall (k v))

theorem intervalIntegrable (v a b) : IntervalIntegrable (σ v) volume a b := ⟨h.integrableOn .., h.integrableOn ..⟩

theorem integrable {J : Spot Λ → ℝ} (i : Integrable J) : Integrable fun v => prim σ v (J v) := by
  obtain ⟨c, k⟩ := h.bound
  have m : Measurable fun x : Spot Λ × ℝ => prim σ x.1 x.2 := by
    simp only [prim, ← integral_indicator measurableSet_Ioc]
    refine (StronglyMeasurable.integral_prod_right (Measurable.stronglyMeasurable ?_)).measurable
    exact Measurable.indicator (s := {x : (Spot Λ × ℝ) × ℝ | 0 < x.2 ∧ x.2 ≤ x.1.2}) (f := fun x => σ x.1.1 x.2)
      (h.measurable.comp (f := fun x : (Spot Λ × ℝ) × ℝ => (x.1.1, x.2)) (by fun_prop))
      ((measurableSet_lt (measurable_const (a := (0 : ℝ))) measurable_snd).inter (measurableSet_le measurable_snd (measurable_snd.comp measurable_fst)))
  refine (i.pos_part.const_mul c).mono' (m.comp_aemeasurable (aemeasurable_id.prodMk i.aemeasurable)).aestronglyMeasurable (.of_forall fun v => ?_)
  simpa [prim] using norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioc 0 (J v)) (f := σ v) (by simp) fun a _ => k v a

theorem add (k : Density p Ψ' σ') : Density p (fun x => Ψ x + Ψ' x) fun v a => σ v a + σ' v a := by
  have e v a : prim (fun v a => σ v a + σ' v a) v a = prim σ v a + prim σ' v a := integral_add (h.integrableOn ..) (k.integrableOn ..)
  obtain ⟨⟨c, b⟩, c', b'⟩ := h.bound, k.bound
  obtain ⟨⟨C, n, s⟩, C', n', s'⟩ := h.steps, k.steps
  refine ⟨h.measurable.add k.measurable, ⟨c + c', fun v a => (abs_add_le ..).trans (add_le_add (b v a) (b' v a))⟩,
    fun v a => (h.right v a).add (k.right v a), fun q a => ((h.continuous q a).add (k.continuous q a)).congr fun v => (e v a).symm,
    ⟨_, n.union n', fun v u q z n a m => congrArg₂ _ (s v u q (fun J h => z J (.inl h)) n a m) (s' v u q (fun J h => z J (.inr h)) n a m)⟩, fun b => ?_⟩
  simp only [e, h.eq b, k.eq b, integral_add (h.integrable (integrable_depth _)) (k.integrable (integrable_depth _))]

theorem mul (r : ℝ) : Density p (fun x => r * Ψ x) fun v a => r * σ v a := by
  have e v a : prim (fun v a => r * σ v a) v a = r * prim σ v a := integral_const_mul ..
  obtain ⟨⟨c, b⟩, C, n, s⟩ := h.bound, h.steps
  exact ⟨h.measurable.const_mul r, ⟨|r| * c, fun v a => by rw [abs_mul]; gcongr; exact b v a⟩, fun v a => (h.right v a).const_mul r,
    fun q a => ((h.continuous q a).const_mul r).congr fun v => (e v a).symm, ⟨C, n, fun v u q z n a m => congrArg _ (s v u q z n a m)⟩,
    fun b => by simp only [e, h.eq b, integral_const_mul]⟩

theorem sub (k : Density p Ψ' σ') : Density p (fun x => Ψ x - Ψ' x) fun v a => σ v a - σ' v a :=
  (h.add (k.mul (-1))).congr (fun _ => by ring) fun _ _ => by ring

theorem eq_rep (J : IdealMonoid₂ Λ) : Ψ J.rep = ∫ v, prim σ v (depth J v) := by rw [h.eq J.below, IdealMonoid₂.mk_rep]

theorem eq_add (J K : IdealMonoid₂ Λ) : Ψ (J.rep + K.rep) = ∫ v, prim σ v (depth J v + depth K v) := by
  rw [h.eq (J.below.add K.below), show IdealMonoid₂.mk (J.below.add K.below) = J + K from congrArg₂ (· + ·) J.mk_rep K.mk_rep]
  exact integral_congr_ae ((ae_depth_add J K).mono fun v e => congrArg _ e)

theorem prim_add (v) (ha : 0 ≤ a) (l : a ≤ b) : prim σ v b = prim σ v a + ∫ x in Ioc a b, σ v x := by
  rw [prim, ← Ioc_union_Ioc_eq_Ioc ha l, setIntegral_union (by simp) measurableSet_Ioc (h.integrableOn ..) (h.integrableOn ..), prim]

theorem continuous_prim (v) : Continuous (prim σ v) :=
  ((intervalIntegral.continuous_primitive (h.intervalIntegrable v) 0).comp (continuous_id.max (continuous_const (y := 0)))).congr fun a => by
    obtain l | l := le_total a 0 <;> simp [prim, l, intervalIntegral.integral_of_le]

theorem prim_steps {v u} (s : Steps (σ v) u) (q : 0 < u) (n : ℕ) (m : a ∈ Icc (n * u) (n * u + u)) :
    prim σ v a = prim σ v (n * u) + (a - n * u) * σ v (n * u) := by
  rw [h.prim_add v (by positivity) m.1, ← integral_Ico_eq_integral_Ioc,
    setIntegral_congr_fun measurableSet_Ico (g := fun _ => σ v (n * u)) fun x k => s n x ⟨k.1, k.2.trans_le m.2⟩]
  simp [m.1]

theorem nonneg_of_prim {v} (ha : 0 ≤ a) (m : ∀ b ≥ 0, prim σ v a ≤ prim σ v (a + b)) : 0 ≤ σ v a := by
  have d := intervalIntegral.integral_hasDerivWithinAt_right (s := Ici a) (t := Ioi a) (h.intervalIntegrable v a a)
    (h.measurable.comp measurable_prodMk_left).stronglyMeasurable.stronglyMeasurableAtFilter ((h.right v a).mono Ioi_subset_Ici_self)
  refine ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' (by simp)).1 d.Ioi_of_Ici) (eventually_nhdsWithin_of_forall fun b (l : a < b) => ?_)
  have := m (b - a) (by linarith)
  rw [add_sub_cancel, h.prim_add v ha l.le] at this
  rw [slope_def_field]; exact div_nonneg (by simpa [intervalIntegral.integral_of_le l.le] using this) (by linarith)

theorem dense_or_steps {R : Spot Λ → ℝ → ℝ → Prop} (c : ∀ v, IsClosed {x : ℝ × ℝ | R v x.1 x.2}) (r : ∀ {C : Set (IdealMonoid₂ Λ)}, C.Countable →
    ∀ᵐ v, ∀ a ∈ AddSubgroup.closure ((depth · v) '' C), ∀ b ∈ AddSubgroup.closure ((depth · v) '' C), 0 ≤ a → 0 ≤ b → R v a b) (K) :
    ∀ᵐ v, ord K v ≠ 0 → (∀ a ≥ 0, ∀ b ≥ 0, R v a b) ∨ ∃ u > 0, Steps (σ v) u ∧ ∀ n : ℕ, R v (n * u) u := by
  obtain ⟨C, n, s⟩ := h.steps
  filter_upwards [r (n.insert K), ae_ord_ne_top K] with v r f z
  have m J (k : J ∈ insert K C) : depth J v ∈ AddSubgroup.closure ((depth · v) '' insert K C) := AddSubgroup.subset_closure ⟨J, k, rfl⟩
  generalize AddSubgroup.closure ((depth · v) '' insert K C) = G at r m
  obtain d | cyc := G.dense_or_cyclic
  · have k a (p : 0 ≤ a) : a ∈ closure (Ioi 0 ∩ (G : Set ℝ)) :=
      closure_minimal (d.open_subset_closure_inter isOpen_Ioi) isClosed_closure (by simpa)
    exact .inl fun a p b q => (c v).closure_subset (map_mem_closure₂ (f := Prod.mk) continuous_id (k a p) (k b q)
      fun a p b q => r a p.2 b q.2 p.1.le q.1.le)
  · obtain ⟨u, hu⟩ := G.isAddCyclic_iff_exists_zmultiples_eq.mp cyc
    rw [← hu, ← zmultiples_abs] at r m
    have q : 0 < |u| := abs_pos.2 fun e => by simpa [e, depth, ENNReal.toReal_eq_zero_iff, z, f] using m K (.inl rfl)
    exact .inr ⟨_, q, s v _ q fun J k => m J (.inr k), fun n => r _ ⟨n, by simp⟩ _ (mem_zmultiples _) (by positivity) q.le⟩

omit h in
theorem exists_step {u : ℝ} (q : 0 < u) (ha : 0 ≤ a) : ∃ n : ℕ, a ∈ Ico (n * u) (n * u + u) :=
  ⟨⌊a / u⌋₊, (le_div_iff₀ q).1 (Nat.floor_le (by positivity)), by linarith [(div_lt_iff₀ q).1 (Nat.lt_floor_add_one (a / u))]⟩

theorem ae_nonneg (l : ∀ x y, Ψ x ≤ Ψ (x + y)) (K) : ∀ᵐ v, ord K v ≠ 0 → ∀ a ≥ 0, 0 ≤ σ v a := by
  have c := h.continuous_prim
  filter_upwards [h.dense_or_steps (R := fun v a b => prim σ v a ≤ prim σ v (a + b)) (fun v => isClosed_le (by fun_prop) (by fun_prop))
    (ae_le_on_closure (by simp [prim]) (by simp [prim]) (fun J _ => h.integrable (integrable_depth J))
      (fun J K => h.integrable ((integrable_depth J).add (integrable_depth K))) fun J K => h.eq_rep J ▸ h.eq_add J K ▸ l ..) K] with v k z a ha
  obtain k | ⟨u, q, s, k⟩ := k z
  · exact h.nonneg_of_prim ha (k a ha)
  obtain ⟨n, m⟩ := exists_step q ha
  simpa [s n a m, h.prim_steps s q n (a := n * u + u) (by simp [q.le]), q] using k n

theorem ae_integral_le (k : Density p Ψ' σ') (l : ∀ x, Ψ x ≤ Ψ' (x + x)) (i : ∀ᵐ v, IntegrableOn (σ v) (Ioi 0))
    (i' : ∀ᵐ v, IntegrableOn (σ' v) (Ioi 0)) : ∀ᵐ v, ∫ a in Ioi 0, σ v a ≤ ∫ a in Ioi 0, σ' v a := by
  refine ae_of_ord (measurableSet_le h.measurable.stronglyMeasurable.integral_prod_right'.measurable
    k.measurable.stronglyMeasurable.integral_prod_right'.measurable) fun K => ?_
  have c := h.continuous_prim
  have c' := k.continuous_prim
  filter_upwards [h.dense_or_steps (R := fun v a _ => prim σ v a ≤ prim σ' v (a + a)) (fun v => isClosed_le (by fun_prop) (by fun_prop))
    (ae_le_on_closure (H := fun v a _ => prim σ v a) (H' := fun v a _ => prim σ' v (a + a)) (by simp [prim]) (by simp [prim])
      (fun J _ => h.integrable (integrable_depth J)) (fun J _ => k.integrable ((integrable_depth J).add (integrable_depth J)))
      fun J _ => h.eq_rep J ▸ k.eq_add J J ▸ l _) K, i, i'] with v r i i' z
  obtain ⟨u, q, r⟩ : ∃ u > 0, ∀ n : ℕ, prim σ v (n * u) ≤ prim σ' v (n * u + n * u) :=
    (r z).elim (fun r => ⟨1, one_pos, fun n => r _ (by simp) 0 le_rfl⟩) fun ⟨u, q, _, r⟩ => ⟨u, q, r⟩
  have t := tendsto_natCast_atTop_atTop.atTop_mul_const q
  refine le_of_tendsto_of_tendsto' (intervalIntegral_tendsto_integral_Ioi 0 i t) (intervalIntegral_tendsto_integral_Ioi 0 i' (t.atTop_add_atTop t)) fun n => ?_
  rw [intervalIntegral.integral_of_le (by positivity), intervalIntegral.integral_of_le (by positivity)]; exact r n

omit h

theorem prim_nonneg (h : Density True Ψ σ) (l : ∀ x, 0 ≤ Ψ x) (v a) : 0 ≤ prim σ v a := by
  obtain ha | ha := le_total a 0
  · simp [prim, ha]
  refine le_of_ae continuous_const (h.continuous trivial a) (ae_of_ord (measurableSet_le measurable_const (h.continuous trivial a).measurable) fun K => ?_) v
  have c := h.continuous_prim
  filter_upwards [h.dense_or_steps (R := fun v a _ => 0 ≤ prim σ v a) (fun v => isClosed_le (by fun_prop) (by fun_prop))
    (ae_le_on_closure (H := fun _ _ _ => 0) (H' := fun v a _ => prim σ v a) (by simp) (by simp [prim]) (by simp)
      (fun J _ => h.integrable (integrable_depth J)) fun J _ => by simpa [← h.eq_rep] using l _) K] with v k z
  obtain k | ⟨u, q, s, k⟩ := k z
  · exact k a ha 0 le_rfl
  obtain ⟨n, m⟩ := exists_step q ha
  have := k (n + 1)
  rw [Nat.cast_succ, add_one_mul, h.prim_steps s q n (by simp [q.le])] at this
  rw [h.prim_steps s q n (Ico_subset_Icc_self m)]
  obtain _ | _ := le_total 0 (σ v (n * u)) <;> nlinarith [k n, m.1, m.2]

theorem le (h : Density True Ψ σ) (k : Density True Ψ' σ') (l : ∀ x y, Ψ (x + y) - Ψ x ≤ Ψ' (x + y) - Ψ' x) (v) (ha : 0 ≤ a) : σ v a ≤ σ' v a := by
  have d := k.sub h
  have c := d.continuous trivial
  refine sub_nonneg.1 (d.nonneg_of_prim ha fun b hb => le_of_ae (c _) (c _) (ae_of_ord (isClosed_le (c _) (c _)).measurableSet fun K => ?_) v)
  filter_upwards [d.ae_nonneg (fun x y => by linarith [l x y]) K] with v n z
  rw [d.prim_add v ha (le_add_of_nonneg_right hb), le_add_iff_nonneg_right]
  exact setIntegral_nonneg measurableSet_Ioc fun x m => n z x (ha.trans m.1.le)

theorem unique (h : Density True Ψ σ) (k : Density True Ψ' σ') (e : ∀ x, Ψ x = Ψ' x) (v) (ha : 0 ≤ a) : σ v a = σ' v a :=
  (h.le k (by simp [e]) v ha).antisymm (k.le h (by simp [e]) v ha)

theorem ae_unique (h : Density p Ψ σ) (k : Density p Ψ' σ') (e : ∀ x, Ψ x = Ψ' x) (ha : 0 ≤ a) : ∀ᵐ v, σ v a = σ' v a := by
  refine ae_of_ord (measurableSet_eq_fun (h.measurable.comp measurable_prodMk_right) (k.measurable.comp measurable_prodMk_right)) fun K => ?_
  filter_upwards [(h.sub k).ae_nonneg (by simp [e]) K, (k.sub h).ae_nonneg (by simp [e]) K] with v x y z using by linarith [x z a ha, y z a ha]

end Density
end GaussianFoundations.Places
end
end

-- Places/Ideal/LatticeOrder.lean
section
noncomputable section
namespace GaussianFoundations.Places
open Filter Topology Set MeasureTheory AddSubgroup ProbabilityTheory
open scoped ENNReal
variable {Λ : Type} [Limits Λ] {p : Prop} {ν ν' : Spot Λ → Measure ℝ≥0∞} {Ψ : Λ → ℝ}

def tails (ν : Spot Λ → Measure ℝ≥0∞) (v : Spot Λ) (a : ℝ) : ℝ := (ν v).real (Ioi (.ofReal a))

def grid (u : ℝ) : AddSubmonoid ℝ≥0∞ :=
  { carrier := {e | e.toReal ∈ zmultiples u}
    zero_mem' := by simp, add_mem' {a b} h k := by
      by_cases x : a = ∞; simp [x]
      by_cases y : b = ∞; simp [y]
      simpa [ENNReal.toReal_add x y] using add_mem (s := zmultiples u) h k }

theorem mem_grid {u a} : a ∈ grid u ↔ a.toReal ∈ zmultiples u := .rfl
@[simp] theorem top_mem_grid (u) : ∞ ∈ grid u := by simp [mem_grid]

theorem sub_mem_grid {u a b} (h : a ∈ grid u) (k : b ∈ grid u) : a - b ∈ grid u := by
  obtain l | l := le_or_gt a b; simp [tsub_eq_zero_of_le l]
  by_cases x : a = ∞; simp [x, l.ne_top]
  simpa [mem_grid, ENNReal.toReal_sub_of_le l.le x] using sub_mem (H := zmultiples u) h k

structure Random (p : Prop) (ν : Spot Λ → Measure ℝ≥0∞) : Prop where
  prob (v) : IsProbabilityMeasure (ν v)
  measurable : Measurable ν
  continuous : p → Continuous (Y := ProbabilityMeasure ℝ≥0∞) fun v => ⟨ν v, prob v⟩
  steps : ∃ C : Set (IdealMonoid₂ Λ), C.Countable ∧ ∀ v u, (∀ J ∈ C, ord J v ∈ grid u) → ∀ᵐ e ∂ν v, e ∈ grid u

theorem isClosed_grid (u : ℝ) : IsClosed (grid u : Set ℝ≥0∞) := isOpen_compl_iff.1 <| isOpen_iff_mem_nhds.2 fun e h =>
  ENNReal.continuousAt_toReal (fun k => h (by simp [k])) ((isClosed_of_discreteTopology (U := zmultiples u)).compl_mem_nhds h)

theorem measurable_of_weak {α : Type*} [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α] [HasOuterApproxClosed α]
    {μ : Spot Λ → ProbabilityMeasure α} (c : Continuous μ) : Measurable fun v => (μ v).toMeasure :=
  .measure_of_isPiSystem_of_isProbabilityMeasure (BorelSpace.measurable_eq.trans borel_eq_generateFrom_isClosed) isPiSystem_isClosed fun _ k =>
    (upperSemicontinuous_iff_limsup_le.2 fun v => ProbabilityMeasure.limsup_measure_closed_le_of_tendsto (c.tendsto v) k).measurable

namespace Random

theorem of_continuous {μ : Spot Λ → ProbabilityMeasure ℝ≥0∞} (c : Continuous μ)
    (s : ∃ C : Set (IdealMonoid₂ Λ), C.Countable ∧ ∀ v u, (∀ J ∈ C, ord J v ∈ grid u) → ∀ᵐ e ∂(μ v).toMeasure, e ∈ grid u) : Random p fun v => μ v :=
  ⟨inferInstance, measurable_of_weak c, fun _ => c, s⟩

theorem map₂ (h : Random p ν) (k : Random p ν') {f : ℝ≥0∞ × ℝ≥0∞ → ℝ≥0∞} (m : Measurable f) (c : p → Continuous f)
    (g : ∀ u, ∀ a ∈ grid u, ∀ b ∈ grid u, f (a, b) ∈ grid u) : Random p fun v => ((ν v).prod (ν' v)).map f := by
  have := h.prob
  have := k.prob
  obtain ⟨⟨C, n, s⟩, C', n', s'⟩ := h.steps, k.steps
  refine ⟨fun v => ⟨by simp [Measure.map_apply m]⟩, (Measure.measurable_map f m).comp ?_, fun q => ?_, _, n.union n', fun v u z => ?_⟩
  · exact ProbabilityMeasure.measurable_fun_prod.comp ((h.measurable.subtype_mk (h := h.prob)).prodMk (k.measurable.subtype_mk (h := k.prob)))
  · exact (ProbabilityMeasure.continuous_map (c q)).comp (ProbabilityMeasure.continuous_prod.comp ((h.continuous q).prodMk (k.continuous q)))
  · refine (ae_map_iff m.aemeasurable (isClosed_grid u).measurableSet).2 ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (s v u fun J h => z J (.inl h)),
      Measure.quasiMeasurePreserving_snd.ae (s' v u fun J h => z J (.inr h))] with e a b using g u _ a _ b

theorem pi {m : ℕ} {ν : Fin m → Spot Λ → Measure ℝ≥0∞} (h : ∀ i, Random True (ν i)) {f : (Fin m → ℝ≥0∞) → ℝ≥0∞} (c : Continuous f)
    (g : ∀ u e, (∀ i, e i ∈ grid u) → f e ∈ grid u) : Random True fun v => (Measure.pi (ν · v)).map f := by
  have := fun i => (h i).prob
  choose C n s using fun i => (h i).steps
  refine of_continuous ((ProbabilityMeasure.continuous_map c).comp (ProbabilityMeasure.continuous_pi.comp
    (continuous_pi fun i => (h i).continuous trivial))) ⟨_, countable_iUnion n, fun v u z => ?_⟩
  refine (ae_map_iff c.aemeasurable (isClosed_grid u).measurableSet).2 ((ae_all_iff.2 fun i => ?_).mono (g u))
  exact Measure.tendsto_eval_ae_ae (μ := (ν · v)) (i := i) (s i v u fun J h => z J (mem_iUnion_of_mem i h))

theorem continuous_integral (h : Random True ν) {g : ℝ≥0∞ → ℝ} (c : Continuous g) : Continuous fun v => ∫ e, g e ∂ν v :=
  ProbabilityMeasure.continuous_iff_forall_continuous_integral.1 (h.continuous trivial) (.mkOfCompact ⟨g, c⟩)

theorem lintegral (h : Random p ν) {α : Type*} [MeasurableSpace α] {v : α → Spot Λ} (hv : Measurable v) {g : α → ℝ≥0∞ → ℝ≥0∞}
    (m : Measurable fun x : α × ℝ≥0∞ => g x.1 x.2) : Measurable fun x => ∫⁻ e, g x e ∂ν (v x) :=
  let κ : Kernel α ℝ≥0∞ := ⟨_, h.measurable.comp hv⟩
  have : IsMarkovKernel κ := ⟨fun _ => h.prob _⟩
  m.lintegral_kernel_prod_right' (κ := κ)

theorem measurable_tails (h : Random p ν) : Measurable fun x : Spot Λ × ℝ => tails ν x.1 x.2 := by
  have := h.lintegral measurable_fst (g := fun x : Spot Λ × ℝ => (Ioi (ENNReal.ofReal x.2)).indicator 1)
    (Measurable.ite (measurableSet_lt (by fun_prop) measurable_snd) measurable_const measurable_const)
  simpa [tails, Measure.real] using this.ennreal_toReal

theorem density (h : Random p ν) (n : ∀ x, 0 ≤ Ψ x) (e : ∀ x (b : Below x x), .ofReal (Ψ x) = ∫⁻ v, ∫⁻ e, min e (ord (.mk b) v) ∂ν v) :
    Density p Ψ (tails ν) := by
  have := h.prob
  have k v a : prim (tails ν) v a = (∫⁻ e, min e (.ofReal a) ∂ν v).toReal := by
    rw [lintegral_min_eq, ENNReal.toReal_ofReal (by positivity)]; rfl
  refine ⟨h.measurable_tails, ⟨1, fun v a => by simp [tails, abs_of_nonneg]⟩, fun v => continuousWithinAt_real_Ioi _, fun q a => ?_,
    h.steps.imp fun C s => ⟨s.1, fun v u q z n a m => measureReal_congr ?_⟩, fun {x} b => ?_⟩
  · refine (continuous_integral { h with continuous := fun _ => h.continuous q } (ENNReal.continuous_truncateToReal (t := .ofReal a) (by simp))).congr fun v => ?_
    rw [k, ← integral_toReal (by fun_prop) (by simp)]; simp [ENNReal.truncateToReal, min_comm]
  · filter_upwards [s.2 v u z] with e ⟨j, (he : j • u = e.toReal)⟩
    refine ⟨(ENNReal.ofReal_le_ofReal m.1).trans_lt, fun (l : _ < e) => (?_ : _ < e)⟩
    by_cases x : e = ∞; simp [x]
    rw [ENNReal.ofReal_lt_iff_lt_toReal (le_trans (b := n * u) (by positivity) (by simp [m.1])) x, ← he, zsmul_eq_mul] at l ⊢
    have l := lt_of_mul_lt_mul_right l q.le
    have : (n : ℝ) + 1 ≤ j := mod_cast Int.add_one_le_of_lt (mod_cast l : (n : ℤ) < j)
    nlinarith [m.2]
  · have m : Measurable fun v => ∫⁻ e, min e (ord (.mk b) v) ∂ν v := h.lintegral measurable_id (measurable_snd.min ((measurable_ord (.mk b)).comp measurable_fst))
    rw [← ENNReal.toReal_ofReal (n x), e x b, ← integral_toReal m.aemeasurable (ae_lt_top m (by simp [← e]))]
    exact integral_congr_ae ((ae_ord_ne_top (.mk b)).mono fun v f => by simp [k, depth, f])

end Random

variable (x : Λ) {s t : ℝ} (v : Spot Λ)

def levelAt (t : ℝ) : ℝ≥0∞ := ⨆ s : ℚ, ⨆ _ : t < s, ord (level x s) v

theorem antitone_levelAt : Antitone (levelAt x v) := fun _ _ h => biSup_mono fun _ => h.trans_lt
theorem levelAt_le (h : 0 < t) : levelAt x v t ≤ ord (level x t) v := iSup₂_le fun _ l => ord_mono (level_anti x h l.le) v

theorem le_levelAt (h : 0 ≤ s) (l : s < t) : ord (level x t) v ≤ levelAt x v s :=
  (exists_rat_btwn l).elim fun q k => le_iSup₂_of_le q k.1 (ord_mono (level_anti x (h.trans_lt k.1) k.2.le) v)

theorem measurable_levelAt : Measurable fun a : Spot Λ × ℝ => levelAt x a.1 a.2 := .iSup fun s => by
  simp only [iSup_eq_if]; exact .ite (measurableSet_lt measurable_snd measurable_const) ((measurable_ord (level x s)).comp measurable_fst) measurable_const

def rand : Measure ℝ≥0∞ := (volume.restrict (Ioc 0 1)).map (levelAt x v)

instance : IsProbabilityMeasure (rand x v) := ⟨by simp [rand, Measure.map_apply (antitone_levelAt x v).measurable]⟩

theorem random : Random p (rand x) := by
  have m v := (antitone_levelAt x v).measurable
  refine .of_continuous (μ := fun v => ⟨rand x v, inferInstance⟩) ?_ ⟨_, countable_range fun s : ℚ => level x s, fun v u z => ?_⟩
  · refine ProbabilityMeasure.continuous_iff_forall_continuous_integral.2 fun g => continuous_iff_continuousAt.2 fun v => ?_
    simp only [ProbabilityMeasure.coe_mk, rand, integral_map (m _).aemeasurable g.continuous.aestronglyMeasurable]
    let f w (s : ℚ) := ord (level x s) w
    have l s : Tendsto (f · s) (comap f (𝓝 (f v))) (𝓝 (f v s)) := tendsto_pi_nhds.1 tendsto_comap s
    refine Tendsto.mono_left ?_ ((continuous_pi fun _ => continuous_ord _ : Continuous f).tendsto v).le_comap
    refine tendsto_integral_filter_of_dominated_convergence _ (.of_forall fun w => (g.continuous.measurable.comp (m w)).aestronglyMeasurable)
      (.of_forall fun _ => .of_forall fun _ => g.norm_coe_le_norm _) (integrable_const ‖g‖) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc, (antitone_levelAt x v).countable_not_continuousAt.ae_notMem _] with t q c
    refine (g.continuous.tendsto _).comp (tendsto_order.2 ⟨fun a h => ?_, fun a h => ?_⟩)
    · unfold levelAt at h
      obtain ⟨s, k, h⟩ := lt_iSup_iff.1 h |>.imp fun s => lt_iSup_iff.1
      exact ((l s).eventually_const_lt h).mono fun w h => h.trans_le (le_iSup_of_le s (le_iSup_of_le k le_rfl))
    · obtain ⟨r, k, h, q⟩ := (((not_not.1 c).eventually_lt_const h).and (eventually_gt_nhds q.1)).exists_lt
      obtain ⟨s, k, k'⟩ := exists_rat_btwn k
      exact ((l s).eventually_lt_const ((le_levelAt x v q.le k).trans_lt h)).mono fun w =>
        ((antitone_levelAt x w k'.le).trans (levelAt_le x w (q.trans k))).trans_lt
  · refine (ae_map_iff (m v).aemeasurable (isClosed_grid u).measurableSet).2 (.of_forall fun t => ?_)
    have := sSup_mem_closure (Set.Nonempty.image (fun s : ℚ => ord (level x s) v) (s := {s | t < s}) (exists_rat_gt t))
    rw [sSup_image] at this
    refine closure_minimal ?_ (isClosed_grid u) this
    rintro _ ⟨s, _, rfl⟩
    exact z _ (mem_range_self s)

theorem lintegral_rand {g : ℝ≥0∞ → ℝ≥0∞} (m : Measurable g) : ∫⁻ e, g e ∂rand x v = ∫⁻ t in Ioc 0 1, g (levelAt x v t) :=
  lintegral_map m (antitone_levelAt x v).measurable

theorem sFinite_restrict {α : Type*} [MeasurableSpace α] {μ : Measure α} {g : ℚ → α → ℝ≥0∞} (m : ∀ s, Measurable (g s))
    (h : ∀ s, ∫⁻ v, g s v ∂μ ≠ ∞) : SFinite (μ.restrict (⋃ s, {v | g s v ≠ 0})) := by
  have i s := isFiniteMeasure_withDensity (h s)
  have := sfinite_sum_of_countable fun s => μ.withDensity (g s)
  refine sFinite_of_absolutelyContinuous (ν := .sum fun s => μ.withDensity (g s)) (.mk fun s k z => ?_)
  rw [Measure.restrict_apply k, inter_comm, iUnion_inter]
  exact measure_iUnion_null fun i => (withDensity_apply_eq_zero (m i)).1 (Measure.sum_apply_eq_zero.1 z i)

theorem Affine.eq_lintegral (h : Affine Ψ) (n : ∀ x, 0 ≤ Ψ x) {g : Spot Λ → ℝ≥0∞ → ℝ≥0∞} (m : Measurable fun a : Spot Λ × ℝ≥0∞ => g a.1 a.2)
    (l : ∀ v, Monotone (g v)) (e : ∀ J : IdealMonoid₂ Λ, .ofReal (Ψ J.rep) = ∫⁻ v, g v (ord J v)) (x : Λ) :
    .ofReal (Ψ x) = ∫⁻ v, ∫⁻ e, g v e ∂rand x v := by
  have m' J : Measurable fun v => g v (ord J v) := m.comp (measurable_id.prodMk (measurable_ord J))
  let S := ⋃ s : ℚ, {v | g v (ord (level x s) v) ≠ 0}
  have : SFinite (volume.restrict S) := sFinite_restrict (fun s : ℚ => m' (level x s)) fun s => (e _).symm.trans_ne ENNReal.ofReal_ne_top
  have z v (k : v ∉ S) t (q : 0 < t) : g v (levelAt x v t) = 0 := (exists_rat_btwn q).elim fun s q =>
    nonpos_iff_eq_zero.1 ((l v ((antitone_levelAt x v q.2.le).trans (levelAt_le x v q.1))).trans_eq (not_not.1 fun h => k (mem_iUnion_of_mem s h)))
  simp only [lintegral_rand x _ (l _).measurable]
  rw [← setLIntegral_eq_of_support_subset (s := S) (Function.support_subset_iff'.2 fun v k =>
      setLIntegral_eq_zero measurableSet_Ioc fun t q => z v k t q.1),
    lintegral_lintegral_swap (f := fun v t => g v (levelAt x v t)) (m.comp (measurable_fst.prodMk (measurable_levelAt x))).aemeasurable, (h x).2,
    ofReal_integral_eq_lintegral_ofReal (h x).1 (.of_forall fun _ => n _)]
  have a : Antitone fun t => ∫⁻ v, g v (levelAt x v t) := fun _ _ h => lintegral_mono fun v => l v (antitone_levelAt x v h)
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc, a.countable_not_continuousAt.ae_notMem _] with t q c
  rw [e, setLIntegral_eq_of_support_subset (Function.support_subset_iff'.2 fun v k => z v k t q.1)]
  refine le_antisymm (ge_of_tendsto ((not_not.1 c).continuousWithinAt (s := Iio t)) ?_) (lintegral_mono fun v => l v (levelAt_le x v q.1))
  filter_upwards [Ioo_mem_nhdsLT q.1] with s k using lintegral_mono fun v => l v (le_levelAt x v k.1.le k.2)

end GaussianFoundations.Places
end
end

-- Places/Ideal/IndependentLatticeOrders.lean
section
noncomputable section
namespace GaussianFoundations.Places
open Filter Topology Set MeasureTheory
open scoped ENNReal
variable {Λ : Type} [Limits Λ] {p : Prop} (x y : Λ) {z w : Λ} (v : Spot Λ)

theorem IdealMonoid₂.mk_add (h : Below z z) (k : Below w w) : mk (h.add k) = mk h + mk k := rfl

theorem IdealMonoid₂.mk_inf (h : Below z z) (k : Below w w) : mk (h.inf_inf k) = mk h ⊓ mk k :=
  Quotient.sound (And.intro ((rep_mk h).2.inf_inf (rep_mk k).2) ((rep_mk h).1.inf_inf (rep_mk k).1))

theorem IdealMonoid₂.mk_sup (h : Below z z) (k : Below w w) : mk (h.sup_sup k) = mk h ⊔ mk k :=
  Quotient.sound (And.intro ((rep_mk h).2.sup_sup (rep_mk k).2) ((rep_mk h).1.sup_sup (rep_mk k).1))

theorem ofReal_col (h : Below z z) : .ofReal (col z) = ∫⁻ v, ord (.mk h) v := by rw [lintegral_ord, IdealMonoid₂.col_congr (IdealMonoid₂.rep_mk h)]

theorem ofReal_col_inf (h : Below z z) (k : Below w w) : .ofReal (col (z ⊓ w)) = ∫⁻ v, min (ord (.mk h) v) (ord (.mk k) v) := by
  simp [ofReal_col (h.inf_inf k), IdealMonoid₂.mk_inf h k]

theorem Affine.left (y : Λ) : Affine fun x => col (x ⊓ y) := (right y).congr fun _ => col_comm ..

theorem ofReal_col_inf_ideal (h : Below z z) : .ofReal (col (x ⊓ z)) = ∫⁻ v, ∫⁻ e, min e (ord (.mk h) v) ∂rand x v :=
  (Affine.left z).eq_lintegral (g := fun v e => min e (ord (.mk h) v)) (fun _ => col_nonneg _) (measurable_snd.min ((measurable_ord (.mk h)).comp measurable_fst)) (fun _ _ _ => min_le_min_right _)
    (fun J => by rw [ofReal_col_inf J.below h, IdealMonoid₂.mk_rep]) x

theorem density : Density p (fun z => col (x ⊓ z)) (tails (rand x)) := (random x).density (fun _ => col_nonneg _) fun _ => ofReal_col_inf_ideal x

theorem Affine.eq_lintegral₂ {Ψ : Λ → Λ → ℝ} (h : ∀ y, Affine (Ψ · y)) (k : ∀ x, Affine (Ψ x)) (n : ∀ x y, 0 ≤ Ψ x y)
    {g : Spot Λ → ℝ≥0∞ × ℝ≥0∞ → ℝ≥0∞} (m : Measurable g.uncurry) (l : ∀ v, Monotone (g v))
    (e : ∀ J K : IdealMonoid₂ Λ, .ofReal (Ψ J.rep K.rep) = ∫⁻ v, g v (ord J v, ord K v)) : .ofReal (Ψ x y) = ∫⁻ v, ∫⁻ e, g v e ∂(rand x v).prod (rand y v) :=
  ((h y).eq_lintegral (n · y) (g := fun v a => ∫⁻ b, g v (a, b) ∂rand y v) ((random (p := True) y).lintegral measurable_fst (by fun_prop))
    (fun v _ _ h => lintegral_mono fun _ => l v ⟨h, le_rfl⟩)
    (fun J => (k _).eq_lintegral (g := fun v b => g v (ord J v, b)) (n _) (m.comp (measurable_fst.prodMk (((measurable_ord J).comp measurable_fst).prodMk measurable_snd))) (fun v _ _ h => l v ⟨le_rfl, h⟩) (e J) y) x).trans
    (lintegral_congr fun v => (lintegral_prod _ (by fun_prop)).symm)

theorem ofReal_col_add_inf (h : Below z z) :
    .ofReal (col ((x + y) ⊓ z)) = ∫⁻ v, ∫⁻ e, min (e.1 + e.2) (ord (.mk h) v) ∂(rand x v).prod (rand y v) := by
  have a x : Affine fun y => col ((x + y) ⊓ z) := ((Affine.right (z - x)).add (.const (col (z ⊓ x)))).congr fun y => by simp [col_sub_inf, col_comm z]
  refine Affine.eq_lintegral₂ x y (fun y => (a y).congr fun x => by rw [add_comm]) a (fun _ _ => col_nonneg _) (((measurable_fst.comp measurable_snd).add (measurable_snd.comp measurable_snd)).min ((measurable_ord (.mk h)).comp measurable_fst))
    (fun _ _ _ h => min_le_min_right _ (add_le_add h.1 h.2)) fun J K => ?_
  simp [ofReal_col_inf (J.below.add K.below) h, IdealMonoid₂.mk_add J.below K.below, IdealMonoid₂.mk_rep]

theorem density_add : Density p (fun z => col ((x + y) ⊓ z)) (tails fun v => rand x v ∗ rand y v) :=
  ((random x).map₂ (random y) measurable_add (fun _ => continuous_add) fun _ _ h _ => add_mem h).density (fun _ => col_nonneg _) fun _ h =>
    (ofReal_col_add_inf x y h).trans (lintegral_congr fun _ => (lintegral_map (f := (min · _)) (by fun_prop) measurable_add).symm)

theorem tails_min (a) : tails (fun v => ((rand x v).prod (rand y v)).map fun e => min e.1 e.2) v a = tails (rand x) v a * tails (rand y) v a := by
  simp only [tails]; rw [map_measureReal_apply (by fun_prop) measurableSet_Ioi, ← measureReal_prod_prod]; apply congrArg; ext; simp

theorem density_inf : Density p (fun z => col (x ⊓ y ⊓ z)) fun v a => tails (rand x) v a * tails (rand y) v a := by
  refine (((random x).map₂ (random y) (by fun_prop) (fun _ => continuous_min) fun u _ h _ k => min_rec' (· ∈ grid u) h k).density
    (fun _ => col_nonneg _) fun z h => ?_).congr (fun _ => rfl) fun v a => (tails_min x y v a).symm
  have a x : Affine fun y => col (x ⊓ y ⊓ z) := (Affine.right (z ⊓ x)).congr fun y => by rw [col_comm, Lattices.inf_assoc]
  refine (Affine.eq_lintegral₂ x y (g := fun v e => min (min e.1 e.2) (ord (.mk h) v)) (fun y => (a y).congr fun x => by rw [Lattices.inf_comm x]) a
    (fun _ _ => col_nonneg _) (((measurable_fst.comp measurable_snd).min (measurable_snd.comp measurable_snd)).min ((measurable_ord (.mk h)).comp measurable_fst)) (fun _ _ _ h => min_le_min_right _ (min_le_min h.1 h.2)) fun J K => ?_).trans
    (lintegral_congr fun _ => by rw [lintegral_map (by fun_prop) (by fun_prop)])
  simp [ofReal_col_inf (J.below.inf_inf K.below) h, IdealMonoid₂.mk_inf J.below K.below, IdealMonoid₂.mk_rep]

theorem density_sup : Density p (fun z => col ((x ⊔ y) ⊓ z)) fun v a => 1 - (1 - tails (rand x) v a) * (1 - tails (rand y) v a) := by
  refine (((random x).map₂ (random y) (by fun_prop) (fun _ => continuous_max) fun u _ h _ k => max_rec' (· ∈ grid u) h k).density
    (fun _ => col_nonneg _) fun z h => ?_).congr (fun _ => rfl) fun v a => ?_
  · have a x : Affine fun y => col ((x ⊔ y) ⊓ z) :=
      (((Affine.right (z ⊔ x)).add ((Affine.right x).mul (-1))).add (.const (col (z ⊓ x)))).congr fun y => by
        have := congrArg col (Lattices.sup_assoc z x y)
        simp only [col_sup] at this; linarith [col_comm z (x ⊔ y)]
    refine (Affine.eq_lintegral₂ x y (g := fun v e => min (max e.1 e.2) (ord (.mk h) v)) (fun y => (a y).congr fun x => by rw [Lattices.sup_comm x]) a
      (fun _ _ => col_nonneg _) (((measurable_fst.comp measurable_snd).max (measurable_snd.comp measurable_snd)).min ((measurable_ord (.mk h)).comp measurable_fst)) (fun _ _ _ h => min_le_min_right _ (max_le_max h.1 h.2)) fun J K => ?_).trans
      (lintegral_congr fun _ => by rw [lintegral_map (by fun_prop) (by fun_prop)])
    simp [ofReal_col_inf (J.below.sup_sup K.below) h, IdealMonoid₂.mk_sup J.below K.below, IdealMonoid₂.mk_rep]
  · simp only [tails]
    rw [map_measureReal_apply (by fun_prop) measurableSet_Ioi, ← probReal_compl_eq_one_sub measurableSet_Ioi,
      ← probReal_compl_eq_one_sub measurableSet_Ioi, ← measureReal_prod_prod, ← probReal_compl_eq_one_sub (.prod (by simp) (by simp))]
    congr; ext; simp [or_iff_not_imp_left, -Iic_prod_Iic]

theorem ofReal_col_inf_eq : .ofReal (col (x ⊓ y)) = ∫⁻ v, ∫⁻ e, min e.1 e.2 ∂(rand x v).prod (rand y v) :=
  Affine.eq_lintegral₂ x y Affine.left Affine.right (fun _ _ => col_nonneg _) (by fun_prop) (fun _ _ _ h => min_le_min h.1 h.2)
    fun J K => by simp [ofReal_col_inf J.below K.below, IdealMonoid₂.mk_rep]

theorem density_sub : Density False (fun z => col ((x - y) ⊓ z)) (tails fun v => ((rand x v).prod (rand y v)).map fun e => e.1 - e.2) := by
  refine ((random x).map₂ (random y) (by fun_prop) False.elim fun _ _ h _ => sub_mem_grid h).density (fun _ => col_nonneg _) fun z h => ?_
  have := Affine.eq_lintegral₂ x y (Ψ := fun x y => col (x ⊓ (y + z))) (g := fun v e => min e.1 (e.2 + ord (.mk h) v)) (fun _ => .left _)
    (fun x => ((Affine.right (x - z)).add (.const (col (x ⊓ z)))).congr fun y => by simp [col_sub_inf, add_comm z]) (fun _ _ => col_nonneg _)
    ((measurable_fst.comp measurable_snd).min ((measurable_snd.comp measurable_snd).add ((measurable_ord (.mk h)).comp measurable_fst))) (fun _ _ _ h => min_le_min h.1 (add_le_add_left h.2 _))
    fun J K => by simp [ofReal_col_inf J.below (K.below.add h), IdealMonoid₂.mk_add K.below h, IdealMonoid₂.mk_rep]
  rw [← ENNReal.add_left_inj (a := .ofReal (col (x ⊓ y))) (by simp), ← ENNReal.ofReal_add (col_nonneg _) (col_nonneg _), col_sub_inf, sub_add_cancel,
    this, ofReal_col_inf_eq, ← lintegral_add_left (((random x).map₂ (random y) (by fun_prop) False.elim fun _ _ h _ => sub_mem_grid h).lintegral
      measurable_id' (measurable_snd.min ((measurable_ord (.mk h)).comp measurable_fst)))]
  refine lintegral_congr fun v => ?_
  rw [lintegral_map (by fun_prop) (by fun_prop), ← lintegral_add_left (by fun_prop)]
  refine lintegral_congr fun e => ?_
  obtain l | l := le_total e.1 e.2
  · simp [l, tsub_eq_zero_of_le l, le_add_right l]
  · rw [min_eq_right l, min_add, tsub_add_cancel_of_le l, add_comm]

theorem lintegral_real_Ioi (ν : Measure ℝ≥0∞) [IsFiniteMeasure ν] : ∫⁻ a in Ioi 0, .ofReal (ν.real (Ioi (.ofReal a))) = ∫⁻ e, e ∂ν := by
  have m : MeasurableSet {p : ℝ × ℝ≥0∞ | ENNReal.ofReal p.1 < p.2} := measurableSet_lt (by fun_prop) (by fun_prop)
  convert (Measure.prod_apply (μ := volume.restrict (Ioi 0)) (ν := ν) m).symm.trans (Measure.prod_apply_symm m) with a e
  · exact ofReal_measureReal
  rw [Measure.restrict_apply' measurableSet_Ioi]
  obtain rfl | he := eq_or_ne e ∞
  · simp
  rw [show _ ∩ Ioi 0 = Ioo 0 e.toReal by ext x; by_cases h : 0 < x <;> simp [h]; simp [ENNReal.ofReal_lt_iff_lt_toReal h.le he]]
  simp [he]

theorem lintegral_tails_mul : ∫⁻ v, ∫⁻ a in Ioi 0, .ofReal (tails (rand x) v a * tails (rand y) v a) = .ofReal (col (x ⊓ y)) := by
  simp only [← tails_min, ofReal_col_inf_eq]
  exact lintegral_congr fun v => (lintegral_real_Ioi _).trans (lintegral_map measurable_id (by fun_prop))

theorem lintegral_tails_le : ∫⁻ v, ∫⁻ a in Ioi 0, .ofReal (tails (rand x) v a) ≤ .ofReal (col x) := by
  let J (n : ℕ) := level x (1 / (n + 1))
  have l v : Monotone fun n e => min e (ord (J n) v) := fun _ _ h _ => min_le_min_left _ (ord_mono (level_anti x (by positivity) (by gcongr)) v)
  have e v : ∫⁻ e, e ∂rand x v ≤ ⨆ n, ∫⁻ e, min e (ord (J n) v) ∂rand x v := by
    rw [← lintegral_iSup (by fun_prop) (l v), lintegral_rand x v (by fun_prop), lintegral_rand x v (by fun_prop)]
    exact setLIntegral_mono' measurableSet_Ioc fun t h => (exists_nat_one_div_lt h.1).elim fun n k =>
      le_iSup_of_le n (le_min le_rfl ((antitone_levelAt x v k.le).trans (levelAt_le x v (by positivity))))
  refine (lintegral_mono fun v => (lintegral_real_Ioi _).trans_le (e v)).trans ?_
  rw [lintegral_iSup (fun n => (random (p := True) x).lintegral measurable_id' (measurable_snd.min ((measurable_ord (J n)).comp measurable_fst))) fun _ _ h v => lintegral_mono (l v h)]
  exact iSup_le fun n => by simpa only [ofReal_col_inf_ideal x (J n).below, IdealMonoid₂.mk_rep] using ENNReal.ofReal_le_ofReal (col_inf_le_left x (J n).rep)

theorem tails_rand (a) : tails (rand x) v a = volume.real ({t | .ofReal a < levelAt x v t} ∩ Ioc 0 1) := by
  simp [tails, rand, map_measureReal_apply (antitone_levelAt x v).measurable]; rfl

theorem tails_le_of_ord {t a} (q : 0 < t) (e : ord (level x t) v ≤ .ofReal a) : tails (rand x) v a ≤ t := by
  rw [tails_rand]
  exact (measureReal_mono (s₁ := {s | ENNReal.ofReal a < levelAt x v s} ∩ Ioc 0 1) (s₂ := Ioc 0 t) (fun s k => ⟨k.2.1,
    ((antitone_levelAt x v).reflect_lt (((levelAt_le x v q).trans e).trans_lt k.1)).le⟩) (by simp)).trans (by simp [q.le])

theorem ord_level_le {t a} (q : t ≤ 1) (h : tails (rand x) v a < t) : ord (level x t) v ≤ .ofReal a := not_lt.1 fun e => h.not_ge <| by
  rw [tails_rand]
  exact le_trans (by simp) (measureReal_mono (s₁ := Ioo 0 t) (fun s k => ⟨e.trans_le (le_levelAt x v k.1.le k.2), k.1, k.2.le.trans q⟩)
    (measure_inter_ne_top_of_right_ne_top (by simp)))

theorem ord_level_ne {t} (q : 0 < t) (h : t < tails (rand x) v 0) : ord (level x t) v ≠ 0 := fun e => h.not_ge (tails_le_of_ord x v q (by simp [e]))
theorem ord_level_eq {t} (q : t ≤ 1) (h : tails (rand x) v 0 < t) : ord (level x t) v = 0 := by simpa using ord_level_le x v q h

theorem col_rep_eq_zero {J : IdealMonoid₂ Λ} : col J.rep ≤ 0 ↔ ∀ᵐ v, ord J v = 0 := by
  rw [← ENNReal.ofReal_eq_zero, ← lintegral_ord, lintegral_eq_zero_iff (measurable_ord J)]; rfl

theorem col_inf_le_of_share {t} (q : 0 < t) {N : IdealMonoid₂ Λ} (h : ∀ᵐ v, ord N v ≠ 0 → tails (rand x) v 0 < t) (b : Below z N.rep) :
    col (x ⊓ z) ≤ t * col z := by
  obtain l | l := le_total 1 t
  · exact (col_inf_le_right ..).trans (le_mul_of_one_le_left (col_nonneg _) l)
  have e : col (level x t ⊓ N).rep ≤ 0 := col_rep_eq_zero.2 <| h.mono fun v h => by
    by_cases k : ord N v = 0; simp [k]; simp [ord_level_eq x v l (h k)]
  rw [IdealMonoid₂.col_congr (IdealMonoid₂.rep_inf ..)] at e
  rw [col_comm, col_inf_eq_integral, setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc (Ioc_subset_Ioc_right l) fun s k => ?_]
  · exact (integral_mono (integrable_level x z le_rfl) (integrable_const (col z)) fun _ => col_inf_le_left ..).trans (by simp [q.le])
  · exact le_antisymm ((Below.col_inf_le (level_anti x q (by grind)) z).trans ((col_comm ..).trans_le ((b.col_inf_le _).trans e))) (col_nonneg _)

theorem le_col_inf_of_below {t} (q : 0 < t) (l : t ≤ 1) (b : Below z (level x t).rep) : t * col z ≤ col (x ⊓ z) := by
  rw [col_comm, col_inf_eq_integral]
  refine le_trans ?_ (setIntegral_mono_set (integrable_level x z le_rfl) (.of_forall fun _ => col_nonneg _) (s := Ioc 0 t) (.of_forall (Ioc_subset_Ioc_right l)))
  rw [setIntegral_congr_fun measurableSet_Ioc fun s k => (b.trans (level_anti x k.1 k.2)).col_inf]; simp [q.le]

theorem exists_thin {α : Type*} (x : α → Λ) {s : α → Spot Λ → ℝ} (c : ∀ a, Continuous (s a)) (e : ∀ a, ∀ᵐ v, tails (rand (x a)) v 0 = s a v)
    {ε : α → ℝ} (q : ∀ a, 0 < ε a) (T : Finset α) :
    ∃ N : IdealMonoid₂ Λ, 0 < col N.rep ∧ ∀ a ∈ T, ∀ z, Below z N.rep → |col (x a ⊓ z) - s a v * col z| ≤ ε a * col z := by
  suffices ∀ U ∈ 𝓝 v, ∃ N : IdealMonoid₂ Λ, (∀ᵐ w, ord N w ≠ 0 → w ∈ U) ∧ 0 < col N.rep ∧
    ∀ a ∈ T, ∀ z, Below z N.rep → |col (x a ⊓ z) - s a v * col z| ≤ ε a * col z from (this _ univ_mem).imp fun _ => And.right
  induction T using Finset.cons_induction with
  | empty =>
    intro U h
    obtain ⟨J, w, k⟩ := (idealSpectrum Λ).exists_ord_ne isOpen_interior ⟨v, mem_interior_iff_mem_nhds.2 h⟩
    obtain ⟨N, e⟩ := (idealSpectrum Λ).exists_restrict J (measurableSet_interior (s := U))
    refine ⟨N, e.mono fun w e h => interior_subset (mem_of_indicator_ne_zero (e.symm.trans_ne h)), lt_of_not_ge fun z => ?_, by simp⟩
    refine (isOpen_interior.inter (isOpen_ne.preimage (continuous_ord J))).measure_ne_zero volume ⟨w, k⟩ (measure_eq_zero_iff_ae_notMem.2 ?_)
    filter_upwards [e, col_rep_eq_zero.1 z] with w e z ⟨a, b⟩ using b (by rwa [ord, e, indicator_of_mem a] at z)
  | cons a T _ ih =>
    intro U h
    obtain ⟨N, u, n, k⟩ := ih _ (inter_mem h ((c a).tendsto v (Ioo_mem_nhds (sub_lt_self _ (q a)) (lt_add_of_pos_right _ (q a)))))
    have m : ∀ᵐ w, ord N w ≠ 0 → tails (rand (x a)) w 0 ∈ Ioo (s a v - ε a) (s a v + ε a) := by
      filter_upwards [u, e a] with w u e z using e ▸ (u z).2
    obtain ⟨w, hw⟩ := ((not_eventually.1 (mt col_rep_eq_zero.2 n.not_ge)).mp m).exists
    obtain ⟨N', l, n', k'⟩ : ∃ N' ≤ N, 0 < col N'.rep ∧ ∀ z, Below z N'.rep → (s a v - ε a) * col z ≤ col (x a ⊓ z) := by
      obtain l | l := le_or_gt (s a v - ε a) 0
      · exact ⟨N, le_rfl, n, fun z _ => (mul_nonpos_of_nonpos_of_nonneg l (col_nonneg _)).trans (col_nonneg _)⟩
      refine ⟨N ⊓ level (x a) (s a v - ε a), inf_le_left, lt_of_not_ge fun z => n.not_ge (col_rep_eq_zero.2 ?_), fun z b =>
        le_col_inf_of_below _ l (hw.1.le.trans measureReal_le_one) (b.trans (inf_le_right (a := N)))⟩
      filter_upwards [m, col_rep_eq_zero.1 z] with w m z using by_contra fun h => by simp [h, ord_level_ne _ w l (m h).1] at z
    refine ⟨N', u.mono fun w u z => (u fun e => z (nonpos_iff_eq_zero.1 (e ▸ ord_mono l w))).1, n',
      (Finset.forall_mem_cons ..).2 ⟨fun z b => abs_le.2 ⟨by linarith [k' z b], ?_⟩, fun a h z b => k a h z (b.trans l)⟩⟩
    linarith [col_inf_le_of_share (x a) (measureReal_nonneg.trans_lt hw.2) (m.mono fun _ h z => (h z).2) (b.trans l)]

end GaussianFoundations.Places
end
end

-- Places/Fibre/TorsionLinearAlgebra.lean
section
noncomputable section
namespace GaussianFoundations.Places.Thin
open Lin.Sub Sheaf
variable {L : Lin} {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ]

theorem excess_ker_add_excess_map_le [Ranked L] (f : Mat ι κ) (X Y : L.Sub ι) : exc (X ⊓ ker f) (Y ⊓ ker f) + exc (X.map f) (Y.map f) ≤ exc X Y := by
  rw [exc, exc, exc, ← Lin.Sub.map_sup]
  linarith [rk_exact f (X ⊔ Y), rk_exact f Y, rk_mono (show X ⊓ ker f ⊔ Y ⊓ ker f ≤ (X ⊔ Y) ⊓ ker f by order)]

structure Slice (L : Lin) [World L] [Sheaves L] extends Subquot (Core.lin L) Unit where
  sat_le : sat top ≤ sat bot

namespace Slice
variable [World L] [Sheaves L] (N : Slice L) {A B : L.Sheaf κ} {F F' : L.Sheaf ι} {r ε : ℝ}

def length : ℝ := len N.top N.bot

theorem length_pos : 0 < N.length := by rw [length, len_of_ge N.lt.le]; exact sub_pos.2 (height_lt N.lt N.sat_le)

theorem sat_raise_le (Y Z : N.lin.Sub ι) : sat (N.raise Y) ≤ sat (N.raise Z) := by
  refine (sat.mono (N.raise_le Y)).trans (le_trans ?_ (sat.mono (N.le_raise Z)))
  rw [Lax.map_pow, Lax.map_pow]; exact fun x h => mem_pow.2 fun i => N.sat_le (mem_pow.1 h i)

instance : Ranked N.lin :=
  .of (fun {ι} _ Y => len (N.raise Y) (N.bot.pow ι) / N.length) (by simpa [length] using div_self N.length_pos.ne')
    (fun {ι κ} _ _ f Y => by
      rw [← add_div, N.raise_map, len_sup_self, len_map, N.raise_inf, N.raise_comap, N.raise_bot, inf_comm _ (N.top.pow ι), ← inf_assoc,
        inf_eq_left.2 (N.raise_le Y), add_comm, ← len_inf_eq, inf_eq_right.2 (pow_le_comap ..)])
    (by
      intro ι _ Y Z h
      refine div_lt_div_of_pos_right ?_ N.length_pos
      rw [len_of_ge (N.le_raise _), len_of_ge (N.le_raise _)]
      exact sub_lt_sub_left (height_lt (by simpa only [lt_iff_le_not_ge, N.raise_le_iff] using h) (N.sat_raise_le ..)) _)

theorem rk_len (Y : N.lin.Sub ι) : rk Y = len (N.raise Y) (N.bot.pow ι) / N.length := dite_eq_left ‹Finite ι›

theorem raise_lax_of_le (h : A ≤ N.top.pow κ) : N.raise (N.lax A) = A ⊔ N.bot.pow κ := by rw [N.raise_lax, inf_eq_left.2 h]

theorem exc_lax_eq_len_div_length (h : A ≤ N.top.pow κ) (Z : N.lin.Sub κ) : exc (N.lax A) Z = len A (N.raise Z) / N.length := by
  rw [exc, rk_len, rk_len, N.raise_sup, N.raise_lax_of_le h, sup_assoc, sup_eq_right.2 (N.le_raise Z), len_sup_eq,
    sup_eq_left.2 (N.le_raise Z)]; ring

theorem lax_map (f : Mat κ μ) (h : A ≤ N.top.pow κ) : N.lax (A.map f) = (N.lax A).map f := by
  rw [← N.raise_inj, N.raise_map, N.raise_lax_of_le h, N.raise_lax_of_le (map_le_iff.2 (h.trans (pow_le_comap ..))), Lin.Sub.map_sup,
    sup_assoc, sup_of_le_right (map_le_iff.2 (pow_le_comap N.bot f))]

theorem raise_left (Z : N.lin.Sub κ) : N.raise (Z.left ι) = (N.raise Z).left ι := by
  conv_lhs => rw [← N.lax_raise Z, ← Lax.map_left]
  rw [N.raise_lax_of_le, sup_eq_left] <;> rw [← pow_left] <;> apply left_mono <;> simp

def image (F : L.Sheaf ι) : N.lin.Sub ι := N.lax (N.top • F)

def mul (Y : N.lin.Sub κ) (F : L.Sheaf ι) : N.lin.Sub (κ × ι) := N.lax (Sheaves.product (N.raise Y) F)

structure Avoids (F : L.Sheaf ι) : Prop where
  top : Sheaf.Apart N.top F
  bot : Sheaf.Apart N.bot F

def Off (F : L.Sheaf ι) : Class N.lin where
  Mem Y := N.Avoids F → Sheaf.Apart (N.raise Y) F
  top := fun ⟨_, _⟩ => by rw [N.raise_top]; (first | (with_reducible assumption) | (apply Sheaf.Apart.of_mem <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Sheaf.Apart.mem <;> (first | (with_reducible solve_by_elim (maxDepth := 2) [Sheaf.Apart.ideal_left]) | (apply Sheaf.Apart.symm <;> apply Sheaf.Apart.of_mem <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Sheaf.Apart.mem <;> apply Sheaf.Apart.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2) [Sheaf.Apart.ideal_right]) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [Sheaf.Lies.apart_compl, Sheaf.Lies.apart, Sheaf.lies_sheaf, disjoint_compl_left])))))))
  inf h h' a := by rw [N.raise_inf]; exact (h a).inf_left (h' a)
  map h a := by have := h a; have := a.bot; rw [N.raise_map]; (first | (with_reducible assumption) | (apply Sheaf.Apart.of_mem <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Sheaf.Apart.mem <;> (first | (with_reducible solve_by_elim (maxDepth := 2) [Sheaf.Apart.ideal_left]) | (apply Sheaf.Apart.symm <;> apply Sheaf.Apart.of_mem <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Sheaf.Apart.mem <;> apply Sheaf.Apart.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2) [Sheaf.Apart.ideal_right]) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [Sheaf.Lies.apart_compl, Sheaf.Lies.apart, Sheaf.lies_sheaf, disjoint_compl_left])))))))
  comap h a := by have := h a; have := a.top; rw [N.raise_comap]; (first | (with_reducible assumption) | (apply Sheaf.Apart.of_mem <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Sheaf.Apart.mem <;> (first | (with_reducible solve_by_elim (maxDepth := 2) [Sheaf.Apart.ideal_left]) | (apply Sheaf.Apart.symm <;> apply Sheaf.Apart.of_mem <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Sheaf.Apart.mem <;> apply Sheaf.Apart.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2) [Sheaf.Apart.ideal_right]) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [Sheaf.Lies.apart_compl, Sheaf.Lies.apart, Sheaf.lies_sheaf, disjoint_compl_left])))))))

variable {N} {Y Z : N.lin.Sub κ}

@[simp] theorem image_top : N.image (⊤ : L.Sheaf ι) = ⊤ := by rw [image, Sheaf.smul_top, ← N.raise_top, N.lax_raise]
@[simp] theorem image_bot : N.image (⊥ : L.Sheaf ι) = ⊥ := by simp [image]

theorem image_mono (a : N.Avoids F') (h : F ≤ F') : N.image F ≤ N.image F' := N.lax.mono (Sheaf.smul_le_smul_right a.top h)

theorem image_map (a : N.Avoids F) (f : Mat ι κ) : N.image (F.map f) = (N.image F).map f := by
  rw [image, smul_map f a.top, N.lax_map f (smul_le_pow ..), image]

theorem rk_image : rk (N.image F) = len (N.top • F) (N.bot.pow ι) / N.length := by
  rw [← excess_bot₂, image, N.exc_lax_eq_len_div_length (smul_le_pow ..), N.raise_bot]

theorem rk_image_sheaf {X : L.Sub ι} (a : N.Avoids (sheaf X)) (h : Bdl X) : rk (N.image (sheaf X)) = rk X := by
  have : N.top • sheaf X ⊓ N.bot.pow ι = N.bot • sheaf X := by
    rw [smul_sheaf a.top, smul_sheaf a.bot, inf_assoc, inf_of_le_right (pow_mono (κ := ι) N.lt.le)]
  rw [rk_image, ← len_self_inf, this, len_smul_left a.top a.bot N.sat_le, sat_sheaf h]
  exact mul_div_cancel_right₀ _ N.length_pos.ne'

theorem off_image (h : Sheaf.Apart A F) : N.Off F (N.image A) := fun ⟨t, _⟩ => by
  have := t.smul_left h
  rw [image, N.raise_lax]; (first | (with_reducible assumption) | (apply Sheaf.Apart.of_mem <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Sheaf.Apart.mem <;> (first | (with_reducible solve_by_elim (maxDepth := 2) [Sheaf.Apart.ideal_left]) | (apply Sheaf.Apart.symm <;> apply Sheaf.Apart.of_mem <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Sheaf.Apart.mem <;> apply Sheaf.Apart.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2) [Sheaf.Apart.ideal_right]) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [Sheaf.Lies.apart_compl, Sheaf.Lies.apart, Sheaf.lies_sheaf, disjoint_compl_left])))))))

theorem mul_lax (a : N.Avoids F) (h : A ≤ N.top.pow κ) (p : Sheaf.Apart A F) : N.mul (N.lax A) F = N.lax (Sheaves.product A F) := by
  have := a.bot
  rw [mul, N.raise_lax_of_le h, sup_product p (by (first | (with_reducible assumption) | (apply Sheaf.Apart.of_mem <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Sheaf.Apart.mem <;> (first | (with_reducible solve_by_elim (maxDepth := 2) [Sheaf.Apart.ideal_left]) | (apply Sheaf.Apart.symm <;> apply Sheaf.Apart.of_mem <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Sheaf.Apart.mem <;> apply Sheaf.Apart.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2) [Sheaf.Apart.ideal_right]) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [Sheaf.Lies.apart_compl, Sheaf.Lies.apart, Sheaf.lies_sheaf, disjoint_compl_left])))))))), ← N.raise_inj, N.raise_lax', N.raise_lax', sup_assoc,
    sup_of_le_right ((product_le_left (N.bot.pow κ) F).trans (pow_left _).le)]

theorem mul_image (a : N.Avoids F) (p : Sheaf.Apart A F) : N.mul (N.image A) F = N.image (Sheaves.product A F) := by
  rw [image, mul_lax a (smul_le_pow ..) (a.top.smul_left p), smul_product, image]

theorem top_mul : N.mul (⊤ : N.lin.Sub κ) F = (N.image F).right κ := by
  rw [mul, N.raise_top, ← Sheaf.smul_top, smul_product, top_product, Sheaf.smul_right, Lax.map_right, image]

theorem mul_mono (a : N.Avoids F) (y : N.Off F Y) (h : Z ≤ Y) : N.mul Z F ≤ N.mul Y F :=
  N.lax.mono (product_mono_left (y a) (N.raise_le_iff.2 h))

theorem mul_le_left : N.mul Y F ≤ Y.left ι := (N.lax.mono (product_le_left ..)).trans (by simp)

theorem mul_le_tens (a : N.Avoids F) : N.mul Y F ≤ Y.tens (N.image F) :=
  le_inf mul_le_left ((mul_mono a (Class.top _) le_top).trans top_mul.le)

private theorem product_le : Sheaves.product (N.raise Y) F ≤ N.top.pow (κ × ι) := (product_le_left ..).trans ((N.raise_left Y).ge.trans (N.raise_le _))

theorem mul_map (a : N.Avoids F) (y : N.Off F Y) (f : Mat ι μ) : N.mul Y (F.map f) = (N.mul Y F).map (f.right κ) := by
  rw [mul, product_map f (y a), N.lax_map _ (product_le (Y := Y) (F := F)), mul]

theorem map_mul (a : N.Avoids F) (y : N.Off F Y) (f : Mat κ μ) : N.mul (Y.map f) F = (N.mul Y F).map (f.left ι) := by
  have := y a
  conv_lhs => rw [← N.lax_raise Y, ← N.lax_map f (N.raise_le Y)]
  rw [mul_lax a (map_le_iff.2 ((N.raise_le Y).trans (pow_le_comap ..))) (by (first | (with_reducible assumption) | (apply Sheaf.Apart.of_mem <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Sheaf.Apart.mem <;> (first | (with_reducible solve_by_elim (maxDepth := 2) [Sheaf.Apart.ideal_left]) | (apply Sheaf.Apart.symm <;> apply Sheaf.Apart.of_mem <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Sheaf.Apart.mem <;> apply Sheaf.Apart.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2) [Sheaf.Apart.ideal_right]) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [Sheaf.Lies.apart_compl, Sheaf.Lies.apart, Sheaf.lies_sheaf, disjoint_compl_left])))))))), map_product f this,
    N.lax_map _ (product_le (Y := Y) (F := F)), mul]

variable (N) in
def Fills (F : L.Sheaf ι) (r ε : ℝ) : Prop := ∀ X Y : L.Sheaf Unit, N.bot ≤ Y → Y ≤ X → X ≤ N.top → Sheaf.Apart X F → Sheaf.Apart Y F →
  |len (X • F) (Y.pow ι) - r * len X Y| ≤ ε * N.length

theorem Fills.dist_le (h : N.Fills F r ε) (a : N.Avoids F) : dist (rk (N.image F)) r ≤ ε := by
  have p := N.length_pos
  rw [Real.dist_eq, rk_image, div_sub' p.ne', abs_div, abs_of_pos p, div_le_iff₀ p, mul_comm _ r]
  exact h _ _ le_rfl N.lt.le le_rfl a.top a.bot

theorem Fills.le_unit (h : N.Fills F r ε) (a : N.Avoids F) {Y Z : N.lin.Sub Unit} (y : N.Off F Y) (z : N.Off F Z) (l : Z ≤ Y) :
    r * (rk Y - rk Z) ≤ exc (N.mul Y F) (Z.left ι) + ε := by
  have e : ((N.raise Z).left ι).reindex (.punitProd ι) = (N.raise Z).pow ι := by apply GaussianFoundations.Lin.Sub.ext; intro; simp
  have := N.exc_lax_eq_len_div_length (N.raise_le Y) Z
  rw [N.lax_raise, excess_of_ge₂ l] at this
  rw [this, mul, N.exc_lax_eq_len_div_length product_le, raise_left, ← len_reindex (.punitProd ι), ← smul_def, e, ← sub_le_iff_le_add', ← mul_div_assoc,
    ← sub_div, div_le_iff₀ N.length_pos]
  exact (abs_sub_le_iff.1 (h _ _ (by simpa using N.le_raise Z) (N.raise_le_iff.2 l) (by simpa using N.raise_le Y) (y a) (z a))).2

theorem Fills.le (h : N.Fills F r ε) (a : N.Avoids F) (y : N.Off F Y) (z : N.Off F Z) (l : Z ≤ Y) :
    r * (rk Y - rk Z) ≤ exc (N.mul Y F) (Z.left ι) + Nat.card κ * ε := by
  suffices ∀ s : Finset κ, (∀ x ∈ Y, ∀ k ∉ s, x k = 0) → r * (rk Y - rk Z) ≤ exc (N.mul Y F) (Z.left ι) + s.card * ε by
    have _ := Fintype.ofFinite κ; simpa using this .univ
  intro s o
  induction s using Finset.cons_induction generalizing Y Z with
  | empty =>
    obtain rfl : Y = ⊥ := bot_unique fun x m => funext fun k => o x m k (by simp)
    simp [bot_unique l]
  | cons k s _ ih =>
    let p : Mat κ Unit := .pull fun _ => k
    have h1 := ih (Y := Y ⊓ ker p) (Z := Z ⊓ ker p) (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) (by gcongr) fun x m j n => by
      obtain rfl | e := eq_or_ne j k
      exacts [by simpa [p, funext_iff] using m.2, o x m.1 j (by simp [n, e])]
    have h2 := h.le_unit a (Y := Y.map p) (Z := Z.map p) (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) (map_mono _ l)
    have e (Y : N.lin.Sub κ) : (Y ⊓ ker p).left ι = Y.left ι ⊓ ker (p.left ι) := by apply GaussianFoundations.Lin.Sub.ext; intro; simp [p, funext_iff, forall_and]
    have h3 := excess_mono₃ (le_inf (mul_mono a y inf_le_left) (mul_le_left.trans ((e Y).le.trans inf_le_right))) (e Z).ge
    have h4 := excess_mono₃ (map_mul a y p).le (show (Z.left ι).map (p.left ι) ≤ (Z.map p).left ι from
      map_le_iff.2 fun x m => mem_comap.2 (mem_left.2 fun i => ⟨_, mem_left.1 m i, by simp⟩))
    rw [← rk_exact p Y, ← rk_exact p Z, Finset.card_cons]; push_cast
    linarith [excess_ker_add_excess_map_le (p.left ι) (N.mul Y F) (Z.left ι)]

end Slice
end GaussianFoundations.Places.Thin
end
end

-- Places/Fibre/Main.lean
section
noncomputable section
namespace GaussianFoundations.Places.Thin
open Lin.Sub Sheaf Filter Topology Equiv
variable {L : Lin} [World L] [Sheaves L] {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {T : Thin L}

structure Fresh (T : Thin L) where
  Index : Type
  filter : Ultrafilter Index
  unbounded : Unbounded (filter : Filter Index)
  N : Index → Slice L
  avoids {ι : Type} [Finite ι] (F : L.Sheaf ι) : ∀ᶠ n in filter, (N n).Avoids F
  fills {ι : Type} [Finite ι] (F : L.Sheaf ι) (g) {ε : ℝ} : 0 < ε → ∀ᶠ n in filter, (N n).Fills (move g F) (T.r F) ε

theorem nonempty_fresh (T : Thin L) : Nonempty T.Fresh := by
  have (n : T.Index × Set Site × ℕ) : ∃ g : Perm Site, n.2.1.Countable → Lies n.2.1ᶜ (move g (T.hi n.1)) ∧ Lies n.2.1ᶜ (move g (T.lo n.1)) := by
    by_cases c : n.2.1.Countable
    · obtain ⟨A, a, h, h'⟩ := Site.exists_large ((eventually_lies (T.hi n.1)).and (eventually_lies (T.lo n.1)))
      exact (Site.exists_disjoint a c).imp fun g d _ => ⟨Lies.compl (Lies.image h g) d, Lies.compl (Lies.image h' g) d⟩
    · simp [c]
  choose g h using this
  have := T.neBot
  have : Site.large.NeBot := forall_mem_nonempty_iff_neBot.1 fun _ m => (Site.exists_large m).imp fun _ => And.right
  have c : ∀ᶠ S in Site.large, S.Countable := ⟨∅, by simp, fun _ _ => id⟩
  have t : Tendsto id _ _ := Ultrafilter.of_le (T.filter ×ˢ Site.large ×ˢ (atTop : Filter ℕ))
  refine ⟨_, _, ⟨_, t.snd.snd⟩, fun n => ⟨⟨move (g n) (T.lo n.1), move (g n) (T.hi n.1), by simpa [lt_iff_le_not_ge] using T.lt n.1⟩,
    by simpa using T.sat_le n.1⟩, fun F => ?_, fun F k ε p => ?_⟩
  · filter_upwards [t.snd.fst.eventually (c.and (eventually_lies F))] with n ⟨c, l⟩
    exact ⟨.symm ⟨_, l, (h n c).1⟩, .symm ⟨_, l, (h n c).2⟩⟩
  · filter_upwards [t.fst.eventually (T.uniform F p)] with n u X Y
    rw [← move_move_inv (g n) X, ← move_move_inv (g n) Y, ← mul_inv_cancel_left (g n) k, move_mul (g n), ← move_smul, ← Lax.map_pow]
    simpa only [Slice.length, move_le_move, apart_move, len_move, id] using u ((g n)⁻¹ * k) (move (g n)⁻¹ X) (move (g n)⁻¹ Y)

namespace Fresh
variable (R : T.Fresh) {F : L.Sheaf ι} {Y Z : ∀ n, (R.N n).lin.Sub κ}

abbrev lin : Lin := Ultraproduct R.filter fun n => (R.N n).lin

def Λ : Ultra R.filter (fun n => (R.N n).lin) R.lin := ultra ..

theorem lim_image_map (f : Mat ι κ) (F : L.Sheaf ι) : (R.Λ.lim fun n => (R.N n).image (F.map f)) = (R.Λ.lim fun n => (R.N n).image F).map f :=
  (R.Λ.lim_congr ((R.avoids F).mono fun _ a => Slice.image_map a f)).trans (R.Λ.lim_map f trivial)

def image : Lax (Core.lin L) R.lin where
  toFun F := R.Λ.lim fun n => (R.N n).image F
  map_top := by simp
  map_bot := by simp
  le_comap l := by
    rw [← map_le_iff] at l ⊢
    rw [← lim_image_map]; exact R.Λ.lim_mono ((R.avoids _).mono fun _ a => Slice.image_mono a l)

theorem image_apply (F : L.Sheaf ι) : R.image F = R.Λ.lim fun n => (R.N n).image F := rfl

theorem rk_image_move (g) (F : L.Sheaf ι) : rk (R.image (move g F)) = T.r F :=
  eq_of_forall_dist_le fun _ p => le_of_tendsto ((R.Λ.tendsto_rk _).dist tendsto_const_nhds) <|
    ((R.fills F g p).and (R.avoids _)).mono fun _ h => h.1.dist_le h.2

@[simp] theorem rk_image (F : L.Sheaf ι) : rk (R.image F) = T.r F := by simpa using R.rk_image_move 1 F

variable {R}

theorem mul_rank_sub_le_excess₂ (y : ∀ᶠ n in R.filter, (R.N n).Off F (Y n)) (z : ∀ᶠ n in R.filter, (R.N n).Off F (Z n)) (l : Z ≤ Y) :
    T.r F * (rk (R.Λ.lim Y) - rk (R.Λ.lim Z)) ≤ exc (R.Λ.lim fun n => (R.N n).mul (Y n) F) ((R.Λ.lim Z).left ι) := by
  have t (a : ℝ) : Tendsto (fun ε : ℝ => a + Nat.card κ * ε) (𝓝[>] 0) (𝓝 a) :=
    (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto (t _) (eventually_nhdsWithin_of_forall fun ε p => ?_)
  rw [← R.Λ.lim_left trivial]
  refine le_of_tendsto_of_tendsto (((R.Λ.tendsto_rk Y).sub (R.Λ.tendsto_rk Z)).const_mul _) ((R.Λ.tendsto_excess₂ ..).add_const _) ?_
  filter_upwards [y, z, R.avoids F, R.fills F 1 p] with n y z a h
  rw [move_one] at h; exact h.le a y z (l n)

theorem tens_image (y : ∀ᶠ n in R.filter, (R.N n).Off F (Y n)) : (R.Λ.lim fun n => (R.N n).mul (Y n) F) = (R.Λ.lim Y).tens (R.image F) ∧
    rk ((R.Λ.lim Y).tens (R.image F)) = rk (R.Λ.lim Y) * T.r F := by
  have l : (R.Λ.lim fun n => (R.N n).mul (Y n) F) ≤ (R.Λ.lim Y).tens (R.image F) :=
    (R.Λ.lim_mono ((R.avoids F).mono fun _ => Slice.mul_le_tens)).trans (R.Λ.lim_tens trivial trivial).le
  have sub := mul_rank_sub_le_excess₂ (Z := fun _ => ⊥) y (by simp) bot_le
  have quot := mul_rank_sub_le_excess₂ (Y := fun _ => ⊤) (by simp) y le_top
  simp only [Slice.top_mul] at quot
  rw [R.Λ.lim_right trivial, ← image_apply, excess_eq_rank_sub_rank_inf₂, inf_comm, ← tens] at quot
  simp at sub quot
  exact ⟨eq_of_le_of_rk_le l (by linarith), by linarith [rk_mono l]⟩

theorem rk_tens {F : L.Sheaf (ι ⊕ μ)} (y : ∀ᶠ n in R.filter, (R.N n).Off F (Y n)) :
    rk ((R.Λ.lim Y).tens ((R.image F).comap .inl)) = rk (R.Λ.lim Y) * rk ((R.image F).comap .inl) := by
  obtain ⟨e, r⟩ := tens_image y
  obtain ⟨e', r'⟩ := tens_image (Y := Y) (F := F.map .snd) ((y.and (R.avoids F)).mono fun _ h _ => by have := h.1 h.2; (first | (with_reducible assumption) | (apply Sheaf.Apart.of_mem <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Sheaf.Apart.mem <;> (first | (with_reducible solve_by_elim (maxDepth := 2) [Sheaf.Apart.ideal_left]) | (apply Sheaf.Apart.symm <;> apply Sheaf.Apart.of_mem <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Sheaf.Apart.mem <;> apply Sheaf.Apart.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2) [Sheaf.Apart.ideal_right]) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [Sheaf.Lies.apart_compl, Sheaf.Lies.apart, Sheaf.lies_sheaf, disjoint_compl_left]))))))))
  have m : ((R.Λ.lim Y).tens (R.image F)).map (Mat.snd.right κ) = (R.Λ.lim Y).tens (R.image (F.map .snd)) := by
    rw [← e, ← e', ← R.Λ.lim_map _ trivial]
    exact R.Λ.lim_congr ((y.and (R.avoids F)).mono fun _ h => (Slice.mul_map h.2 h.1 _).symm)
  have h : rk (((R.Λ.lim Y).tens (R.image F)).map (Mat.snd.right κ)) + rk ((R.Λ.lim Y).tens ((R.image F).comap .inl)) =
      rk (((R.Λ.lim Y).tens (R.image F)).reindex (.prodSumDistrib ..)) := by
    rw [← rk_map_snd_add]; congr 2
    · rw [reindex_eq_map, Lin.Sub.map_map]; congr 1; apply GaussianFoundations.Mat.ext; intro _ _; simp
    · apply GaussianFoundations.Lin.Sub.ext; intro x
      have (k : κ) : (fun i => Sum.elim x 0 (prodSumDistrib κ ι μ (k, i))) = Sum.elim (fun i => x (k, i)) 0 := by ext (_ | _) <;> rfl
      simp [this]
  have h' := rk_map_snd_add (R.image F)
  rw [m, rk_reindex, r, r'] at h
  rw [← show R.image (F.map .snd) = (R.image F).map .snd from R.lim_image_map .., rk_image, rk_image] at h'
  linear_combination h - rk (R.Λ.lim Y) * h'

def values (R : T.Fresh) : Values L R.lin where
  image := R.image
  image_map := R.lim_image_map
  image_product h := (R.Λ.lim_congr ((R.avoids _).mono fun _ a => (Slice.mul_image a h).symm)).trans
    (tens_image (.of_forall fun _ => Slice.off_image h)).1
  rk_move g F := by rw [rk_image_move, rk_image]
  rk_sheaf h := tendsto_nhds_unique (R.Λ.tendsto_rk _) (tendsto_nhds_of_eventually_eq ((R.avoids _).mono fun _ a => Slice.rk_image_sheaf a h))
  rk_tens {_ _ _ _ _ _ _ _ F _} h := by
    rw [R.image_apply F, ← R.Λ.lim_comap _ trivial]
    exact rk_tens (.of_forall fun _ => Class.comap _ (Slice.off_image h))

end Fresh

theorem exists_fibre (T : Thin L) : ∃ Φ : Fibre L, ∀ {ι : Type} [Finite ι] (F : L.Sheaf ι), letI := Φ.tensor; rk (Φ.image F) = T.r F :=
  let ⟨R⟩ := T.nonempty_fresh
  have := R.unbounded
  let ⟨Φ, e⟩ := R.values.exists_fibre
  ⟨Φ, fun F => (e F).trans (R.rk_image F)⟩

end GaussianFoundations.Places.Thin
end
end

