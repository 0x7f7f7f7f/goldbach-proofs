import Conjectures.Bsd.W28P709RoomTask.RoomLift.Cost
import Conjectures.Bsd.ClosureRadcomJoinVocabW28Reserve.SpineFixed_04_Room

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2.
   RADCOM C09, matrix recovery and existence, continuity and laws of the center. -/

noncomputable section
open Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Conjectures.Bsd.LowerWaveFV1 (Packet Wave)
open scoped Quaternion

open Conjectures.Bsd.SeedC03 (HMat QMat QCol)
open Filter
open scoped Topology Classical

namespace Conjectures.Bsd.SpineP677.C09
open Raw
variable {ι κ : Type} {a : ℕ}

instance entryTopology : TopologicalSpace (HMat ι) :=
  TopologicalSpace.induced (fun D : HMat ι => fun i j => D i j) inferInstance

theorem tendsto_entries {α : Type} {l : Filter α} {f : α → HMat ι} {D : HMat ι} :
    Tendsto f l (𝓝 D) ↔ ∀ i j, Tendsto (fun n => f n i j) l (𝓝 (D i j)) := by
  rw [show 𝓝 D = Filter.comap (fun A : HMat ι => fun i j => A i j)
      (𝓝 (fun i j => D i j)) from nhds_induced _ _, tendsto_comap_iff]
  simp only [tendsto_pi_nhds, Function.comp_def]

@[simp] theorem entry_select [Finite ι] [Finite κ] (D : HMat ι) (f : κ → ι) (i j : κ) :
    D.select f i j = D (f i) (f j) := by
  let := Fintype.ofFinite ι
  simp [HMat.mat_select, QMat.mul_apply, QMat.select_apply,
    finsum_eq_sum_of_fintype, apply_ite star, ite_mul, mul_ite]

section
variable [Finite ι] [Finite κ] (D : HMat ι) (x : QMat ι κ) (E : HMat κ)
@[simp] theorem entry_block_ll (i j : ι) :
    hmatBlock D x E (.inl i) (.inl j) = D i j := rfl
@[simp] theorem entry_block_lr (i : ι) (j : κ) :
    hmatBlock D x E (.inl i) (.inr j) = x i j := rfl
@[simp] theorem entry_block_rl (i : κ) (j : ι) :
    hmatBlock D x E (.inr i) (.inl j) = star (x j i) := rfl
@[simp] theorem entry_block_rr (i j : κ) :
    hmatBlock D x E (.inr i) (.inr j) = E i j := rfl
end

lemma widths_apply (a : ℕ) (D : HMat ι) (i : ι) :
    widths a D i = a * D.diagonal i := rfl

@[simp] lemma widths_zero (a : ℕ) : widths a (0 : HMat ι) = 0 := by
  funext; simp [widths, HMat.diagonal]

@[simp] lemma widths_add (a : ℕ) (D E : HMat ι) :
    widths a (D + E) = widths a D + widths a E := by
  funext; simp [widths, HMat.diagonal, mul_add]

@[simp] lemma widths_sub (a : ℕ) (D E : HMat ι) :
    widths a (D - E) = widths a D - widths a E := by
  funext; simp [widths, HMat.diagonal, mul_sub]

@[simp] lemma widths_smul (a : ℕ) (s : ℝ) (D : HMat ι) :
    widths a (s • D) = s • widths a D := by
  funext; simp [widths, HMat.diagonal]; ring

lemma widths_block [Finite ι] [Finite κ] (a : ℕ) (D : HMat ι) (M : QMat ι κ) (E : HMat κ) :
    widths a (hmatBlock D M E) = Sum.elim (widths a D) (widths a E) := by
  funext i; cases i <;> rfl

lemma widths_aug [Finite ι] (ha : 0 < a) (D : HMat ι) (x : QCol ι) (t : ℝ) :
    widths a (hmatAug D x (t/a)) = vaug (widths a D) t := by
  funext i; cases i
  · rfl
  · simp only [widths, HMat.diagonal, hmatAug, entry_block_rr, HMat.mat_diag,
      QMat.diag_apply, if_true, Quaternion.re_coe]
    exact mul_div_cancel₀ _ (by positivity)

lemma coe_widths_div (ha : 0 < a) (D : HMat ι) (i : ι) :
    ((widths a D i / a : ℝ) : ℍ) = D i i := by
  simp [widths, ha.ne']

variable [Finite ι]
lemma wdiag_apply [DecidableEq ι] (a : ℕ) (k : ι → ℝ) (i j : ι) :
    wdiag a k i j = if i = j then ((k i / a : ℝ) : ℍ) else 0 :=
  QMat.diag_apply _ _ _

@[simp] lemma wdiag_diag (a : ℕ) (k : ι → ℝ) (i : ι) :
    wdiag a k i i = ((k i / a : ℝ) : ℍ) := by rw [wdiag_apply, ite_eq_left rfl]

@[simp] lemma wdiag_of_ne (a : ℕ) (k : ι → ℝ) {i j : ι} (h : i ≠ j) :
    wdiag a k i j = 0 := by simp [wdiag_apply, h]

@[simp] lemma wdiag_zero (a : ℕ) : wdiag a (0 : ι → ℝ) = 0 :=
  HMat.ext_apply fun i j => by simp [wdiag_apply]

@[simp] lemma wdiag_add (a : ℕ) (k l : ι → ℝ) :
    wdiag a (k+l) = wdiag a k + wdiag a l := by
  apply HMat.ext_apply; intro i j
  by_cases h : i = j <;> simp [h, add_div]

@[simp] lemma wdiag_sub (a : ℕ) (k l : ι → ℝ) :
    wdiag a (k-l) = wdiag a k - wdiag a l := by
  rw [eq_sub_iff_add_eq, ← wdiag_add, sub_add_cancel]

@[simp] lemma wdiag_smul (a : ℕ) (t : ℝ) (k : ι → ℝ) :
    wdiag a (t • k) = t • wdiag a k := by
  apply HMat.ext_apply; intro i j
  by_cases h : i = j <;> simp [h, mul_div_assoc, Quaternion.coe_mul_eq_smul]

lemma widths_wdiag (ha : 0 < a) (k : ι → ℝ) :
    widths a (wdiag a k) = k := by
  funext i; rw [widths, HMat.diagonal, wdiag_diag, Quaternion.re_coe]
  exact mul_div_cancel₀ _ (by positivity)

lemma wdiag_block [Finite κ] (a : ℕ) (k : ι → ℝ) (l : κ → ℝ) :
    wdiag a (Sum.elim k l) = hmatBlock (wdiag a k) 0 (wdiag a l) := by
  apply HMat.ext_apply; rintro (i|i) (j|j) <;> simp [wdiag_apply]

lemma wdiag_vaug (a : ℕ) (k : ι → ℝ) (t : ℝ) :
    wdiag a (vaug k t) = hmatAug (wdiag a k) 0 (t/a) := by
  apply HMat.ext_apply; rintro (i|⟨⟩) (j|⟨⟩) <;> simp [wdiag_apply, hmatAug, QMat.diag_apply]

namespace Raw.Edges

/-- Matrix of a packet addition and effective widths. Off-diagonal mixed
degree `q` on orientation `i → j` is placed in entry `(j,i)`. -/
def coeff (A : Edges ι Packet) (a : ℕ) (k : ι → ℝ) : HMat ι where
  mat := .ofMatrix (Matrix.of fun i j => wdiag a k i j + (A j i).q)
  adj_mat := by
    apply QMat.ext; intro i j
    simp [QMat.ofMatrix_apply, HMat.star_apply, ← Packet.q_star, flip]

lemma coeff_apply (A : Edges ι Packet) (a : ℕ) (k : ι → ℝ) (i j : ι) :
    A.coeff a k i j = wdiag a k i j + (A j i).q := rfl

@[simp] lemma coeff_diag (A : Edges ι Packet) (a : ℕ) (k : ι → ℝ) (i : ι) :
    A.coeff a k i i = ((k i / a : ℝ) : ℍ) := by simp [coeff_apply]

@[simp] lemma coeff_of_ne (A : Edges ι Packet) (a : ℕ) (k : ι → ℝ) {i j : ι} (h : i ≠ j) :
    A.coeff a k i j = (A j i).q := by simp [coeff_apply, h]

lemma widths_coeff (A : Edges ι Packet) (ha : 0 < a) (k : ι → ℝ) :
    widths a (A.coeff a k) = k := by
  funext i; rw [widths, HMat.diagonal, coeff_diag, Quaternion.re_coe]
  exact mul_div_cancel₀ _ (by positivity)

@[simp] lemma coeff_zero (a : ℕ) (k : ι → ℝ) :
    (0 : Edges ι Packet).coeff a k = wdiag a k :=
  HMat.ext_apply fun i j => by simp [coeff_apply]

lemma coeff_add (A B : Edges ι Packet) (a : ℕ) (k l : ι → ℝ) :
    (A + B).coeff a (k+l) = A.coeff a k + B.coeff a l := by
  apply HMat.ext_apply; intro i j
  simpa [coeff_apply] using add_add_add_comm (wdiag a k i j) (wdiag a l i j)
    (A j i).q (B j i).q

lemma coeff_shift (A : Edges ι Packet) (a : ℕ) (k l : ι → ℝ) :
    A.coeff a (k+l) = A.coeff a k + wdiag a l := by
  simpa using coeff_add A 0 a k l

end Raw.Edges


variable {α β : Type}

lemma continuous_widths (a : ℕ) :
    Continuous (widths a : HMat ι → ι → ℝ) := by
  refine continuous_iff_continuousAt.mpr fun D => tendsto_pi_nhds.mpr fun i => ?_
  exact ((Quaternion.continuous_re.tendsto _).comp
    (tendsto_entries.mp (tendsto_id (x := 𝓝 D)) i i)).const_mul (a : ℝ)

lemma continuous_wdiag (a : ℕ) :
    Continuous (wdiag a : (ι → ℝ) → HMat ι) := by
  refine continuous_iff_continuousAt.mpr fun k => tendsto_entries.mpr fun i j => ?_
  by_cases hij : i = j
  · subst j; simp only [wdiag_diag]
    exact (Quaternion.continuous_coe.tendsto _).comp
      (((continuous_apply i).tendsto k).div_const _)
  · simp [hij, tendsto_const_nhds]

variable {l : Filter α} {r : ι → ℕ} {A : α → Edges ι Packet} {k : α → ι → ℝ} {D : HMat ι}

namespace Centering


lemma coeff_lim (h : Centering a l r A k D) :
    Tendsto (fun n => (A n).coeff a (k n)) l (𝓝 D) :=
  tendsto_entries.mpr h.coeff

lemma δ (h : Centering a l r A k D) (i j : ι) :
    Tendsto (fun n => (A n i j).δ) l (𝓝 0) :=
  ((Edges.tendsto_err_iff ..).mp h.err).1 i j

lemma comass (h : Centering a l r A k D) {i j : ι} (hij : r i ≤ r j) :
    Tendsto (fun n => (A n i j).comass) l (𝓝 0) :=
  ((Edges.tendsto_err_iff ..).mp h.err).2 i j hij

lemma q (h : Centering a l r A k D) {i j : ι} (hij : i ≠ j) :
    Tendsto (fun n => (A n i j).q) l (𝓝 (D j i)) := by
  simpa [Ne.symm hij] using tendsto_entries.mp h.coeff_lim j i

lemma diagonal (h : Centering a l r A k D) (i : ι) :
    Tendsto (fun n => ((k n i / a : ℝ) : ℍ)) l (𝓝 (D i i)) := by
  simpa only [Edges.coeff_diag] using tendsto_entries.mp h.coeff_lim i i

lemma tendsto_widths (h : Centering a l r A k D) (ha : 0 < a) :
    Tendsto k l (𝓝 (widths a D)) := by
  simpa only [Function.comp_def, Edges.widths_coeff _ ha] using
    ((continuous_widths a).tendsto D).comp h.coeff_lim

lemma of_entries'
    (hk : ∀ i, Tendsto (fun n => ((k n i / a : ℝ) : ℍ)) l (𝓝 (D i i)))
    (hq : ∀ i j, i ≠ j → Tendsto (fun n => (A n i j).q) l (𝓝 (D j i)))
    (he : ∀ i j, Tendsto (fun n => (A n i j).δ) l (𝓝 0))
    (hm : ∀ i j, r i ≤ r j → Tendsto (fun n => (A n i j).comass) l (𝓝 0)) :
    Centering a l r A k D := by
  refine ⟨(Edges.tendsto_err_iff ..).mpr ⟨he, hm⟩, fun i j => ?_⟩
  change Tendsto (fun n => (A n).coeff a (k n) i j) l (𝓝 (D i j))
  by_cases hij : i = j
  · subst j; simpa only [Edges.coeff_diag] using hk i
  · simpa only [Edges.coeff_of_ne _ _ _ hij] using hq j i (Ne.symm hij)

lemma of_entries (ha : 0 < a) (hk : Tendsto k l (𝓝 (widths a D)))
    (hq : ∀ i j, i ≠ j → Tendsto (fun n => (A n i j).q) l (𝓝 (D j i)))
    (he : ∀ i j, Tendsto (fun n => (A n i j).δ) l (𝓝 0))
    (hm : ∀ i j, r i ≤ r j → Tendsto (fun n => (A n i j).comass) l (𝓝 0)) :
    Centering a l r A k D := by
  refine of_entries' (fun i => ?_) hq he hm
  rw [← coe_widths_div ha]
  exact (Quaternion.continuous_coe.tendsto _).comp
    ((tendsto_pi_nhds.mp hk i).div_const _)

lemma comp (h : Centering a l r A k D) {m : Filter β} {f : β → α} (hf : Tendsto f m l) :
    Centering a m r (fun n => A (f n)) (fun n => k (f n)) D :=
  ⟨h.err.comp hf, fun i j => (h.coeff i j).comp hf⟩

lemma finer (h : Centering a l r A k D) {s : ι → ℕ}
    (hs : ∀ i j, s i ≤ s j → r i ≤ r j) :
    Centering a l s A k D :=
  ⟨(Edges.tendsto_err_iff ..).mpr ⟨h.δ, fun i j hij => h.comass (hs i j hij)⟩, h.coeff⟩

lemma zero_edges {w : ι → ℝ} (hk : Tendsto k l (𝓝 w)) :
    Centering a l r 0 k (wdiag a w) := by
  constructor
  · simp [tendsto_const_nhds]
  · intro i j
    simpa using tendsto_entries.mp (((continuous_wdiag a).tendsto w).comp hk) i j

lemma add (h : Centering a l r A k D) {A' k' D'}
    (h' : Centering a l r A' k' D') :
    Centering a l r (fun n => A n + A' n) (fun n => k n + k' n) (D+D') := by
  constructor
  · simpa only [Edges.err_add, add_zero] using h.err.add h'.err
  · intro i j
    change Tendsto (fun n => (A n + A' n).coeff a (k n + k' n) i j) l (𝓝 ((D+D') i j))
    simpa only [Edges.coeff_add, HMat.mat_add, QMat.add_apply] using
      (tendsto_entries.mp h.coeff_lim i j).add (tendsto_entries.mp h'.coeff_lim i j)

lemma shift (h : Centering a l r A k D) {e : α → ι → ℝ} {d}
    (he : Tendsto e l (𝓝 d)) :
    Centering a l r A (fun n => k n + e n) (D + wdiag a d) := by
  simpa using h.add (zero_edges he)

lemma shift_const (h : Centering a l r A k D) (d : ι → ℝ) :
    Centering a l r A (fun n => k n + d) (D + wdiag a d) :=
  h.shift tendsto_const_nhds

lemma submatrix [Finite κ] (h : Centering a l r A k D) (f : κ → ι) (hf : f.Injective) :
    Centering a l (r ∘ f) (fun n => (A n).submatrix f) (fun n => k n ∘ f) (D.select f) :=
  of_entries'
    (fun i => by rw [entry_select]; exact h.diagonal (f i))
    (fun i j hij => by rw [entry_select]; exact h.q (hf.ne hij))
    (fun i j => h.δ (f i) (f j))
    (fun _ _ hij => h.comass hij)

lemma erase (h : Centering a l r A k D) (i : ι) :
    Centering a l (verase r i) (fun n => (A n).erase i)
      (fun n => verase (k n) i) (D.select Subtype.val) :=
  h.submatrix _ Subtype.val_injective

section
variable [Finite κ] {s : κ → ℕ} {B : α → Edges κ Packet} {w : α → κ → ℝ} {E : HMat κ}

lemma block (h : Centering a l r A k D) (h' : Centering a l s B w E)
    (x : QMat ι κ) {p : α → ι → κ → Packet}
    (hq : ∀ i j, Tendsto (fun n => star (p n i j).q) l (𝓝 (x i j)))
    (he : ∀ i j, Tendsto (fun n => (p n i j).δ) l (𝓝 0))
    (hl : ∀ i j, r i ≤ s j → Tendsto (fun n => (p n i j).comass) l (𝓝 0))
    (hr : ∀ i j, s j ≤ r i → Tendsto (fun n => (p n i j).mass) l (𝓝 0)) :
    Centering a l (Sum.elim r s) (fun n => (A n).block (B n) (p n))
      (fun n => Sum.elim (k n) (w n)) (hmatBlock D x E) := by
  apply of_entries'
  · rintro (i|i)
    · exact h.diagonal i
    · exact h'.diagonal i
  · rintro (i|i) (j|j) hij
    · exact h.q (fun e => hij (congrArg _ e))
    · simpa using (hq i j).star
    · simpa using hq j i
    · exact h'.q (fun e => hij (congrArg _ e))
  · rintro (i|i) (j|j)
    · exact h.δ i j
    · exact he i j
    · simpa using he j i
    · exact h'.δ i j
  · rintro (i|i) (j|j) hij
    · exact h.comass (i := i) (j := j) hij
    · exact hl i j hij
    · simpa using hr j i hij
    · exact h'.comass (i := i) (j := j) hij

lemma block_zero (h : Centering a l r A k D) (h' : Centering a l s B w E) :
    Centering a l (Sum.elim r s) (fun n => (A n).block (B n) 0)
      (fun n => Sum.elim (k n) (w n)) (hmatBlock D 0 E) := by
  apply h.block h' 0 (p := fun _ => 0) <;> simp [tendsto_const_nhds]

end

lemma aug (h : Centering a l r A k D) (R : ℕ) (x : QCol ι) {T : α → ℝ} {t : ℝ}
    (hT : Tendsto T l (𝓝 t)) {p : α → ι → Packet}
    (hq : ∀ i, Tendsto (fun n => star (p n i).q) l (𝓝 (x i ())))
    (he : ∀ i, Tendsto (fun n => (p n i).δ) l (𝓝 0))
    (hl : ∀ i, r i ≤ R → Tendsto (fun n => (p n i).comass) l (𝓝 0))
    (hr : ∀ i, R ≤ r i → Tendsto (fun n => (p n i).mass) l (𝓝 0)) :
    Centering a l (vaug r R) (fun n => (A n).aug (p n))
      (fun n => vaug (k n) (T n)) (hmatAug D x (t/a)) := by
  have hw : Centering a l (fun _ : Unit => R) 0 (fun n _ => T n)
      (wdiag a (fun _ => t)) :=
    zero_edges (tendsto_pi_nhds.mpr fun _ => hT)
  exact h.block hw x (p := fun n i _ => p n i)
    (fun i _ => hq i) (fun i _ => he i) (fun i _ => hl i) (fun i _ => hr i)

end Centering

lemma centering_iff (ha : 0 < a) :
    Centering a l r A k D ↔
      Tendsto k l (𝓝 (widths a D)) ∧
      (∀ i j, i ≠ j → Tendsto (fun n => (A n i j).q) l (𝓝 (D j i))) ∧
      (∀ i j, Tendsto (fun n => (A n i j).δ) l (𝓝 0)) ∧
      (∀ i j, r i ≤ r j → Tendsto (fun n => (A n i j).comass) l (𝓝 0)) :=
  ⟨fun h => ⟨h.tendsto_widths ha, fun _ _ => h.q, h.δ, fun _ _ => h.comass⟩,
    fun ⟨hk,hq,he,hm⟩ => .of_entries ha hk hq he hm⟩

lemma exists_higher_rank (r : ι → ℕ) : ∃ s, ∀ i, r i < s := by
  let := Fintype.ofFinite ι
  exact ⟨Finset.univ.sup r + 1, fun i =>
    Nat.lt_succ_of_le (Finset.le_sup (f := r) (Finset.mem_univ i))⟩

lemma exists_finer_rank (r : ι → ℕ) :
    ∃ s : ι → ℕ, s.Injective ∧ ∀ i j, s i ≤ s j → r i ≤ r j := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  let s (i : ι) := r i * n + (e i).val
  have lt {i j} (h : r i < r j) : s i < s j :=
    calc
      s i < r i * n + n := Nat.add_lt_add_left (e i).isLt _
      _ = (r i + 1) * n := (Nat.succ_mul _ _).symm
      _ ≤ r j * n := Nat.mul_le_mul_right _ h
      _ ≤ s j := Nat.le_add_right ..
  have le (i j) (h : s i ≤ s j) : r i ≤ r j :=
    le_of_not_gt fun h' => h.not_gt (lt h')
  refine ⟨s, fun i j h => ?_, le⟩
  have heq := (le _ _ h.le).antisymm (le _ _ h.ge)
  unfold s at h
  rw [heq] at h
  exact e.injective (Fin.ext (Nat.add_left_cancel h))

lemma exists_injective_rank (ι : Type) [Finite ι] : ∃ r : ι → ℕ, r.Injective :=
  let ⟨r, hr, _⟩ := exists_finer_rank (0 : ι → ℕ)
  ⟨r, hr⟩

lemma Centering.exists_injective (h : Centering a l r A k D) :
    ∃ s : ι → ℕ, s.Injective ∧ Centering a l s A k D :=
  let ⟨s, hs, hs'⟩ := exists_finer_rank r
  ⟨s, hs, h.finer hs'⟩

end Conjectures.Bsd.SpineP677.C09

namespace Conjectures.Bsd.LowerWaveFV1
namespace Packet

private lemma exists_recover (x : ℍ) (n : ℕ) :
    ∃ p : Packet, p.q = x ∧ p.b = 8 * ‖x‖ ∧ p.δ ≤ 1 / (n+1 : ℝ) ∧
      p.comass ≤ 1 / (n+1 : ℝ) ∧ (x = 0 → p = 0) := by
  have h : 0 < 1 / (n+1 : ℝ) := by positivity
  by_cases hx : x = 0
  · subst x; exact ⟨0, by simp; positivity⟩
  obtain ⟨p,hq,hb,he,hm⟩ := exists_small x h
  exact ⟨p, hq, hb, he.le, hm.le, fun h => (hx h).elim⟩

/-- Forward packet with given mixed degree and small δ and comass. -/
def recover (x : ℍ) (n : ℕ) : Packet :=
  (exists_recover x n).choose

@[simp] lemma q_recover (x : ℍ) (n : ℕ) : (recover x n).q = x :=
  (exists_recover x n).choose_spec.1

@[simp] lemma b_recover (x : ℍ) (n : ℕ) : (recover x n).b = 8 * ‖x‖ :=
  (exists_recover x n).choose_spec.2.1

lemma δ_recover_le (x : ℍ) (n : ℕ) : (recover x n).δ ≤ 1 / (n+1 : ℝ) :=
  (exists_recover x n).choose_spec.2.2.1

lemma comass_recover_le (x : ℍ) (n : ℕ) : (recover x n).comass ≤ 1 / (n+1 : ℝ) :=
  (exists_recover x n).choose_spec.2.2.2.1

@[simp] lemma recover_zero (n : ℕ) : recover 0 n = 0 :=
  (exists_recover 0 n).choose_spec.2.2.2.2 rfl

lemma tendsto_δ_recover (x : ℍ) :
    Tendsto (fun n => (recover x n).δ) atTop (𝓝 0) :=
  squeeze_zero (fun _ => δ_nonneg _) (δ_recover_le x)
    tendsto_one_div_add_atTop_nhds_zero_nat

lemma tendsto_comass_recover (x : ℍ) :
    Tendsto (fun n => (recover x n).comass) atTop (𝓝 0) :=
  squeeze_zero (fun _ => comass_nonneg _) (comass_recover_le x)
    tendsto_one_div_add_atTop_nhds_zero_nat

end Packet
end Conjectures.Bsd.LowerWaveFV1

namespace Conjectures.Bsd.SpineP677.C09
open Raw
variable {ι : Type} {a : ℕ}

namespace Raw.Edges

/-- Recovery packets. Tied ranks have no packet on their edge. -/
def recover (r : ι → ℕ) (D : HMat ι) (n : ℕ) : Edges ι Packet where
  toFun i j :=
    if r i < r j then Packet.recover (D j i) n
    else if r j < r i then star (Packet.recover (D i j) n)
    else 0
  diag _ := by simp
  flip i j := by
    rcases lt_trichotomy (r i) (r j) with h|h|h
    · simp [h, not_lt.mpr h.le]
    · simp [h]
    · simp [h, not_lt.mpr h.le]

variable {r : ι → ℕ}

lemma recover_forward (D : HMat ι) (n : ℕ) {i j} (h : r i < r j) :
    recover r D n i j = Packet.recover (D j i) n := ite_eq_left h

lemma recover_backward (D : HMat ι) (n : ℕ) {i j} (h : r j < r i) :
    recover r D n i j = star (Packet.recover (D i j) n) := by
  rw [← flip, recover_forward D n h]

lemma recover_tie (D : HMat ι) (n : ℕ) {i j} (h : r i = r j) :
    recover r D n i j = 0 := by simp [recover, h]

lemma recover_of_zero (r : ι → ℕ) {D : HMat ι} (n : ℕ) {i j} (h : D j i = 0) :
    recover r D n i j = 0 := by
  have h' : D i j = 0 := by rw [← D.star_apply, h, star_zero]
  simp [recover, h, h']

lemma q_recover (hr : r.Injective) (D : HMat ι) (n : ℕ) {i j} (hij : i ≠ j) :
    (recover r D n i j).q = D j i := by
  rcases lt_or_gt_of_ne (hr.ne hij) with h|h
  · simp [recover_forward D n h]
  · simp [recover_backward D n h, HMat.star_apply]

lemma δ_recover_le (r : ι → ℕ) (D : HMat ι) (n : ℕ) (i j : ι) :
    (recover r D n i j).δ ≤ 1 / (n+1 : ℝ) := by
  rcases lt_trichotomy (r i) (r j) with h|h|h
  · rw [recover_forward D n h]
    exact Packet.δ_recover_le ..
  · rw [recover_tie D n h, Packet.δ_zero]
    positivity
  · rw [recover_backward D n h, Packet.δ_star]
    exact Packet.δ_recover_le ..

lemma comass_recover_le (D : HMat ι) (n : ℕ) {i j} (h : r i ≤ r j) :
    (recover r D n i j).comass ≤ 1 / (n+1 : ℝ) := by
  rcases h.lt_or_eq with h|h
  · rw [recover_forward D n h]
    exact Packet.comass_recover_le ..
  · rw [recover_tie D n h, Packet.comass_zero]
    positivity

variable [Finite ι]

lemma tendsto_err_recover {α : Type*} {l : Filter α}
    (r : ι → ℕ) (D : α → HMat ι) {n : α → ℕ} (hn : Tendsto n l atTop) :
    Tendsto (fun x => (recover r (D x) (n x)).err r) l (𝓝 0) := by
  have ht := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ) |>.comp hn
  rw [tendsto_err_iff]
  constructor
  · exact fun i j => squeeze_zero (fun _ => Packet.δ_nonneg _)
      (fun x => δ_recover_le r (D x) (n x) i j) ht
  · exact fun _ _ hij => squeeze_zero (fun _ => Packet.comass_nonneg _)
      (fun x => comass_recover_le (D x) (n x) hij) ht

lemma coeff_recover (ha : 0 < a) (hr : r.Injective) (D : HMat ι) (n : ℕ) :
    (recover r D n).coeff a (widths a D) = D := by
  apply HMat.ext_apply
  intro j i
  by_cases h : i = j
  · subst j; rw [coeff_diag, coe_widths_div ha]
  · rw [coeff_of_ne _ _ _ (Ne.symm h), q_recover hr D n h]

lemma centering_recover (ha : 0 < a) (hr : r.Injective) (D : HMat ι) :
    Centering a atTop r (recover r D) (fun _ => widths a D) D where
  err := tendsto_err_recover r (fun _ => D) tendsto_id
  coeff := by
    intro i j
    change Tendsto (fun n => (recover r D n).coeff a (widths a D) i j) atTop (𝓝 (D i j))
    simp only [coeff_recover ha hr]
    exact tendsto_const_nhds

end Raw.Edges

variable {G : QGroup}
namespace Raw.Sky

class BaseLaw (S : Sky G a) : Prop extends Laws S where
  isCenter {ι : Type} [Finite ι] (B : Edges ι Packet) (D) :
    S.IsCenter B D (S.center B D)
  continuous_center {ι : Type} [Finite ι] (B : Edges ι Packet) :
    Continuous (S.center B)
  center_nonneg {ι : Type} [Finite ι] (B : Edges ι Packet) (D) :
    0 ≤ S.center B D
  center_bound {ι : Type} [Fintype ι] (B : Edges ι Packet) (D) :
    S.center B D ≤ ∏ i, max (widths a D i) 0
  center_le_budget {ι : Type} [Finite ι] (B : Edges ι Packet) (D) :
    S.center B D ≤ budget (widths a D)
  center_eq_zero {ι : Type} [Finite ι] (B : Edges ι Packet) {D} {i}
      (hi : widths a D i ≤ 0) :
    S.center B D = 0
  center_wdiag {ι : Type} [Finite ι] (B : Edges ι Packet) (k) :
    S.center B (wdiag a k) = S.v B k
  center_wdiag_zero {ι : Type} [Fintype ι] (k : ι → ℝ) :
    S.center 0 (wdiag a k) = ∏ i, max (k i) 0
  center_reindex {ι κ : Type} [Finite ι] [Finite κ] (B : Edges ι Packet)
      (D : HMat ι) (f : κ ≃ ι) :
    S.center (B.submatrix f) (D.select f) = S.center B D
  center_block {ι κ : Type} [Finite ι] [Finite κ]
      (B : Edges ι Packet) (B' : Edges κ Packet) (D D') :
    S.center (B.block B' 0) (hmatBlock D 0 D') = S.center B D * S.center B' D'
  center_secant {ι : Type} [Finite ι] (B : Edges ι Packet)
      (D : HMat ι) (i : ι) {s : ℝ} (hs : 0 ≤ s) :
    S.center B (D + wdiag a (atOne i s)) - S.center B D ∈
      Set.Icc 0 (s * S.center (B.erase i) (D.select Subtype.val))
  center_convex {ι : Type} [Finite ι] (B : Edges ι Packet) (D : HMat ι) (i : ι) :
    ConvexOn ℝ Set.univ (fun s => S.center B (D + wdiag a (atOne i s)))
  center_scale {ι : Type} [Fintype ι] (B : Edges ι Packet) (D : HMat ι)
      (s : ι → ℝ) (hs : 0 ≤ s) (hsupp : ∀ i, s i ≠ 1 → ∀ j, B i j = 0) :
    S.center B (D.push (HMat.diag s).mat) = (∏ i, s i ^ 2) * S.center B D

export BaseLaw (isCenter continuous_center center_nonneg center_bound center_le_budget
  center_eq_zero center_wdiag center_wdiag_zero center_reindex center_block
  center_secant center_convex center_scale)

end Raw.Sky

lemma Centering.vol [Finite ι] {α : Type} {l : Filter α} {r A k} {D : HMat ι}
    (h : Centering a l r A k D) (S : Sky G a) [S.BaseLaw] (B : Edges ι Packet) :
    Tendsto (fun n => S.v (B + A n) (k n)) l (𝓝 (S.center B D)) :=
  S.isCenter _ _ h

end Conjectures.Bsd.SpineP677.C09

/- C09/Center/SolveBase -/
namespace Conjectures.Bsd.SpineP677.C09.Raw.Sky

open Filter
open scoped Topology Quaternion Classical

variable {ι κ α : Type} {G : QGroup} {a : ℕ}
variable (S : Sky G a) [S.Laws]

lemma tendstoZeroCenter [Finite ι] (B : Edges ι Packet) (k : ι → ℝ) (r : ι → ℕ)
    {l : Filter α} (A : α → Edges ι Packet)
    (he : Tendsto (fun n => (A n).err r) l (𝓝 0))
    (hq : ∀ n i j, (A n i j).q = 0) :
    Tendsto (fun n => S.v (B + A n) k) l (𝓝 (S.v B k)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  by_contra hf
  have hf' : ∃ᶠ n in l, ¬ dist (S.v (B + A n) k) (S.v B k) < ε := by
    simpa using hf
  have hx (m : ℕ) := (hf'.and_eventually
    (he.eventually (gt_mem_nhds (show (0:ℝ) < 1 / (m+1:ℝ) by positivity)))).exists
  choose n hn₁ hn₂ using hx
  have he' := squeeze_zero (fun m => (A (n m)).err_nonneg r)
    (fun m => (show (A (n m)).err r < 1 / (m+1:ℝ) from hn₂ m).le)
    tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨m, hm⟩ := (Metric.tendsto_nhds.mp
    (Laws.zeroCenter (S := S) B k r (fun m => A (n m)) he' (fun m => hq (n m)))
    ε hε).exists
  exact hn₁ m hm

def oppo (A : Edges ι Packet) : Edges ι Packet where
  toFun i j := (A i j).oppo
  diag _ := by simp
  flip _ _ := by rw [Packet.star_oppo, Edges.flip]

@[simp] lemma oppo_apply (A : Edges ι Packet) (i j) : oppo A i j = (A i j).oppo := rfl
@[simp] lemma err_oppo (A : Edges ι Packet) (r : ι → ℕ) :
    (oppo A).err r = A.err r := by simp [Edges.err]

def off (D : HMat ι) (i j : ι) : ℍ := if i = j then 0 else D j i

section
variable [Fintype ι]

omit [S.Laws] in
def pen (k : ι → ℝ) (D : HMat ι) (A : Edges ι Packet) : ℝ :=
  (∑ i, ∑ j, (Real.sqrt a * ‖(A i j).q - off D i j‖ + Real.sqrt S.C * (A i j).δ)) *
    budget k * Real.exp 1

omit [S.Laws] in
lemma pen_nonneg (k : ι → ℝ) (D : HMat ι) (A : Edges ι Packet) :
    0 ≤ S.pen k D A := by
  unfold pen; have := budget_pos k
  refine mul_nonneg (mul_nonneg (Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => ?_) this.le) (Real.exp_pos _).le
  have := (A i j).δ_nonneg; positivity

lemma tendsto_inf (B : Edges ι Packet) {l : Filter α} {r A w} {D : HMat ι}
    (h : Centering a l r A w D) (k : ι → ℝ) :
    Tendsto (fun n => S.v (B + A n) k) l
      (𝓝 (⨅ C : Edges ι Packet, (S.v (B + C) k + S.pen k D C))) := by
  let f C := S.v (B+C) k + S.pen k D C
  have hb : BddBelow (Set.range f) :=
    ⟨0, by rintro _ ⟨C,rfl⟩; exact add_nonneg (S.v_nonneg ..) (S.pen_nonneg ..)⟩
  have hq (i j) : Tendsto (fun n => (A n i j).q) l (𝓝 (off D i j)) := by
    by_cases hij : i = j
    · subst j; simp [off, tendsto_const_nhds]
    · simpa [off, hij] using h.q hij
  rw [tendsto_order]
  constructor
  · intro b hb'
    have hterm (i j) : Tendsto (fun n => Real.sqrt a * ‖(A n i j).q - off D i j‖ +
        Real.sqrt S.C * (A n i j).δ) l (𝓝 0) := by
      simpa using ((((hq i j).sub_const (off D i j)).norm.const_mul (Real.sqrt a)).add
        ((h.δ i j).const_mul (Real.sqrt S.C)))
    have hp : Tendsto (fun n => S.pen k D (A n)) l (𝓝 0) := by
      unfold pen
      simpa using (((tendsto_finsetSum _ (fun i _ =>
        tendsto_finsetSum _ (fun j _ => hterm i j))).mul_const (budget k)).mul_const
          (Real.exp 1))
    filter_upwards [hp.eventually_lt_const (sub_pos.mpr hb')] with n hn
    have hn' := ciInf_le hb (A n)
    unfold f at hn'
    linarith only [hn, hn']
  · intro b hb'
    let : Nonempty (Edges ι Packet) := ⟨0⟩
    obtain ⟨C, hC⟩ := exists_lt_of_ciInf_lt hb'
    have hvol := S.tendstoZeroCenter (B+C) k r (l := l)
      (fun n => A n + oppo (A n)) (by simpa using h.err.add h.err) (by simp)
    have hcost : Tendsto
        (fun n => (∑ i, ∑ j, S.p ((C + oppo (A n)) i j)) * budget k * Real.exp 1)
        l (𝓝 (S.pen k D C)) := by
      unfold pen
      refine ((tendsto_finsetSum _ (fun i _ => tendsto_finsetSum _ (fun j _ =>
        ?_))).mul_const _).mul_const _
      unfold p
      apply Tendsto.add
      · apply Tendsto.const_mul
        apply Tendsto.norm
        simpa [sub_eq_add_neg] using (hq i j).neg.const_add (C i j).q
      · apply Tendsto.const_mul
        simpa using (h.δ i j).const_add (C i j).δ
    filter_upwards [(hvol.add hcost).eventually_lt_const hC] with n hn
    refine lt_of_le_of_lt ?_ hn
    have hbound := S.add_bound (B + A n) (C + oppo (A n)) k
    rw [add_add_add_comm B] at hbound
    exact (sub_le_iff_le_add'.mp hbound)

end

lemma isC [Finite ι] (B : Edges ι Packet) (D : HMat ι) :
    S.IsCenter B D (S.center B D) := by
  let := Fintype.ofFinite ι
  unfold center
  apply Classical.epsilon_spec
  refine ⟨⨅ C, (S.v (B+C) (widths a D) + S.pen (widths a D) D C), ?_⟩
  intro α l r A k h
  have hw := S.v_sub_tendsto (fun n => B + A n) (h.tendsto_widths S.pos) tendsto_const_nhds
  simpa using hw.add (S.tendsto_inf B h (widths a D))

lemma ofProd {β : Type} {l : Filter α} {m : Filter β} [m.NeBot]
    {f : α × β → ℝ} {g : α → ℝ} {x : ℝ}
    (h : Tendsto f (l ×ˢ m) (𝓝 x))
    (hf : ∀ i, Tendsto (fun j => f (i,j)) m (𝓝 (g i))) :
    Tendsto g l (𝓝 x) := by
  intro s hs
  change ∀ᶠ i in l, g i ∈ s
  obtain ⟨t, ht, hc, hts⟩ := exists_mem_nhds_isClosed_subset hs
  filter_upwards [eventually_curry_iff.mp ((h.mono_left curry_le_prod).eventually ht)] with i hi
  exact hts (hc.mem_of_tendsto (hf i) hi)

lemma iterCenter [Finite ι] (B : Edges ι Packet)
    {l : Filter α} {r A k} {D : HMat ι} {f : α → HMat ι} {D'}
    (h : Centering a l r A k D) (hf : Tendsto f l (𝓝 D')) :
    Tendsto (fun n => S.center (B + A n) (f n + wdiag a (k n))) l
      (𝓝 (S.center B (D' + D))) := by
  obtain ⟨s, hs, h⟩ := h.exists_injective
  let g (p : α × ℕ) := Edges.recover s (f p.1) p.2
  have hg : Centering a (l ×ˢ atTop) s g (fun p => widths a (f p.1)) D' := by
    constructor
    · exact Edges.tendsto_err_recover s _ tendsto_snd
    · intro i j
      change Tendsto (fun x : α × ℕ => (g x).coeff a (widths a (f x.1)) i j)
        (l ×ˢ atTop) (𝓝 (D' i j))
      simp only [g, Edges.coeff_recover S.pos hs]
      exact (tendsto_entries.mp hf i j).comp tendsto_fst
  rw [add_comm D']
  refine ofProd (S.isC B _ ((h.comp tendsto_fst).add hg)) (fun i => ?_)
  simp only [g, ← add_assoc, add_comm (k i)]
  exact S.isC _ _ ((Edges.centering_recover S.pos hs (f i)).shift_const (k i))

section
variable [Finite ι] (B : Edges ι Packet)

lemma cont : Continuous (S.center B) := by
  refine continuous_iff_continuousAt.mpr fun D => ?_
  simpa [ContinuousAt] using S.iterCenter B (Centering.zero_edges (r := 0)
    (tendsto_const_nhds (x := (0 : ι → ℝ)))) (tendsto_id (x := 𝓝 D))

include S in
lemma recoverD (D : HMat ι) :
    ∃ r A, Centering a (atTop : Filter ℕ) r A (fun _ => widths a D) D := by
  obtain ⟨r,hr⟩ := exists_injective_rank ι
  exact ⟨r, _, Edges.centering_recover S.pos hr D⟩

lemma diagonalCase (k : ι → ℝ) :
    S.center B (wdiag a k) = S.v B k := by
  have h := S.isC B _ (Centering.zero_edges (r := 0)
    (tendsto_const_nhds (x := k) (f := (atTop : Filter ℕ))))
  simp only [Pi.zero_apply, add_zero] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

end

lemma vanish [Finite ι] (B : Edges ι Packet) {D} {i} (h : widths a D i ≤ 0) :
    S.center B D = 0 := by
  obtain ⟨_,_,hD⟩ := S.recoverD D
  exact tendsto_nhds_unique (S.isC B D hD)
    (tendsto_const_nhds.congr' (.of_forall fun _ => (S.v_vanish _ h).symm))

section
variable [Fintype ι]

lemma push_diag (D : HMat ι) (s : ι → ℝ) (i j : ι) :
    D.push (HMat.diag s).mat i j = (s j * s i) • D i j := by
  simp [HMat.mat_push, QMat.mul_apply, QMat.diag_apply, finsum_eq_sum_of_fintype,
    mul_smul, apply_ite star]
  rw [Quaternion.mul_coe_eq_smul, Quaternion.coe_mul_eq_smul]

lemma scale_case (B : Edges ι Packet) (D : HMat ι) (s : ι → ℝ) (hs : 0 ≤ s)
    (hsupp : ∀ i, s i ≠ 1 → ∀ j, B i j = 0) :
    S.center B (D.push (HMat.diag s).mat) = (∏ i, s i ^ 2) * S.center B D := by
  by_cases h : ∃ i, s i = 0
  · obtain ⟨i,hi⟩ := h
    rw [S.vanish B (i := i), Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), zero_mul]
    simp only [widths, HMat.diagonal, push_diag, hi]
    simp
  let r i := Real.log (s i) + Real.log (s i)
  have hs' i := Real.exp_log (lt_of_le_of_ne' (hs i) (fun e => h ⟨i,e⟩))
  have hr i : Real.exp (r i) = s i * s i := by rw [Real.exp_add, hs']
  have hr' i j : Real.exp ((r i + r j)/2) = s i * s j := by
    rw [show (r i + r j)/2 = Real.log (s i) + Real.log (s j) from by unfold r; ring,
      Real.exp_add, hs', hs']
  have hB : B.rescale r = B := by
    apply Edges.ext; intro i j
    by_cases hi : s i = 1
    · by_cases hj : s j = 1
      · simp [r, hi, hj]
      · have hz : B i j = 0 := by rw [← Edges.flip, hsupp _ hj, star_zero]
        simp [hz]
    · simp [hsupp _ hi]
  obtain ⟨g,A,hD⟩ := S.recoverD D
  have hD' : Centering a atTop g (fun n => (A n).rescale r)
      (fun _ i => Real.exp (r i) * widths a D i) (D.push (HMat.diag s).mat) := by
    apply Centering.of_entries'
    · intro i
      rw [push_diag, ← coe_widths_div S.pos D]
      simp only [mul_div_assoc, hr]
      rw [← Quaternion.coe_mul_eq_smul, ← Quaternion.coe_mul]
      exact tendsto_const_nhds
    · intro i j hij
      simp only [push_diag, Edges.rescale_apply, Packet.q_biscale, hr']
      exact (hD.q hij).const_smul _
    · intro i j
      simp only [Edges.rescale_apply, Packet.δ_biscale]
      simpa only [mul_zero] using (hD.δ i j).const_mul (Real.exp ((r i + r j)/2))
    · intro i j hij
      simp only [Edges.rescale_apply, Packet.comass_biscale]
      simpa only [mul_zero] using (hD.comass hij).const_mul (Real.exp (r i))
  apply tendsto_nhds_unique (S.isC B _ hD')
  refine ((S.isC B D hD).const_mul _).congr' (.of_forall fun n => ?_)
  simpa only [Edges.rescale_add,hB,Real.exp_sum,hr,pow_two] using
    (S.v_scale (B + A n) (widths a D) r).symm

end

lemma sec_case [Finite ι] (B : Edges ι Packet)
    (D : HMat ι) (i : ι) {s : ℝ} (hs : 0 ≤ s) :
    S.center B (D + wdiag a (atOne i s)) - S.center B D ∈
      Set.Icc 0 (s * S.center (B.erase i) (D.select Subtype.val)) := by
  obtain ⟨_,A,h⟩ := S.recoverD D
  have ht := (S.isC B _ (h.shift_const (atOne i s))).sub (S.isC B _ h)
  have ht' := (S.isC (B.erase i) _ (h.erase i)).const_mul s
  have hv n := S.v_secant (B + A n) (widths a D) i hs
  constructor
  · exact ge_of_tendsto' ht fun n => (hv n).1
  · exact le_of_tendsto_of_tendsto' ht ht' fun n => (hv n).2

lemma cv_case [Finite ι] (B : Edges ι Packet) (D : HMat ι) (i : ι) :
    ConvexOn ℝ Set.univ (fun s => S.center B (D + wdiag a (atOne i s))) := by
  obtain ⟨_,A,h⟩ := S.recoverD D
  have ht s := S.isC B _ (h.shift_const (atOne i s))
  refine ⟨convex_univ, fun x hx y hy s t hs ht' hst => ?_⟩
  exact le_of_tendsto_of_tendsto' (ht _) (((ht x).const_smul s).add ((ht y).const_smul t))
    fun n => (S.v_convex _ _ i).2 hx hy hs ht' hst

theorem base : S.BaseLaw where
  isCenter := S.isC
  continuous_center := S.cont
  center_nonneg B D := by
    obtain ⟨_,_,h⟩ := S.recoverD D
    exact ge_of_tendsto' (S.isC B _ h) fun _ => S.v_nonneg ..
  center_bound B D := by
    obtain ⟨_,_,h⟩ := S.recoverD D
    exact le_of_tendsto' (S.isC B _ h) fun _ => S.v_bound ..
  center_le_budget B D := by
    obtain ⟨_,_,h⟩ := S.recoverD D
    exact le_of_tendsto' (S.isC B _ h) fun _ => S.v_budget ..
  center_eq_zero := S.vanish
  center_wdiag := S.diagonalCase
  center_wdiag_zero _ := by rw [S.diagonalCase, S.v_zero]
  center_reindex B D f := by
    obtain ⟨_,_,h⟩ := S.recoverD D
    symm
    apply tendsto_nhds_unique (S.isC B _ h)
    exact (S.isC _ _ (h.submatrix f f.injective)).congr'
      (.of_forall fun _ => S.v_reindex _ f _)
  center_block B B' D D' := by
    obtain ⟨_,_,h⟩ := S.recoverD D
    obtain ⟨_,_,h'⟩ := S.recoverD D'
    apply tendsto_nhds_unique (S.isC _ _ (h.block_zero h'))
    refine ((S.isC B _ h).mul (S.isC B' _ h')).congr' (.of_forall fun _ => ?_)
    dsimp only
    rw [← Edges.block_add, add_zero, S.v_block]
  center_secant := S.sec_case
  center_convex := S.cv_case
  center_scale := S.scale_case

end Conjectures.Bsd.SpineP677.C09.Raw.Sky

end
