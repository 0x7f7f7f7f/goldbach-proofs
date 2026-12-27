import Conjectures.Bsd.W28P709RoomTask.RoomLift.Center

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2.
   RADCOM C09, forward and backward recovery probes, internal projection and loss. -/

noncomputable section
open Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Conjectures.Bsd.LowerWaveFV1 (Packet Wave)
open scoped Quaternion

open Conjectures.Bsd.SeedC03 (HMat QMat QCol)
open Filter
open scoped Topology Classical

namespace Conjectures.Bsd.SpineP677.C09
open Raw

variable {ι κ : Type} [Finite ι] [Finite κ]

theorem entry_pick (f : κ → ι) (x : QCol ι) (i : κ) :
    (QMat.select f * x) i () = x (f i) () := by
  let := Fintype.ofFinite ι
  simp [QMat.mul_apply, QMat.select_apply, finsum_eq_sum_of_fintype, ite_mul]

theorem entry_pad_inl (x : QCol ι) (i : ι) :
    ((QMat.select (Sum.inl : ι → ι ⊕ Unit)).adj * x) (.inl i) () = x i () := by
  let := Fintype.ofFinite ι
  simp [QMat.mul_apply, QMat.select_apply, finsum_eq_sum_of_fintype,
    apply_ite star, ite_mul]

theorem entry_pad_inr (x : QCol ι) (i : Unit) :
    ((QMat.select (Sum.inl : ι → ι ⊕ Unit)).adj * x) (.inr i) () = 0 := by
  let := Fintype.ofFinite ι
  simp [QMat.mul_apply, QMat.select_apply, finsum_eq_sum_of_fintype]

theorem block_parts (D : HMat (ι ⊕ κ)) :
    hmatBlock (hmatUl D) (hmatUr D) (hmatLr D) = D := by
  apply HMat.ext_apply
  rintro (i|i) (j|j)
  · exact entry_select D Sum.inl i j
  · rfl
  · exact D.star_apply _ _
  · exact entry_select D Sum.inr i j

end Conjectures.Bsd.SpineP677.C09

/- C09/Volume/ProbeLine -/
namespace Conjectures.Bsd.SpineP677.C09


open Filter
open Raw
open scoped Topology Quaternion

/-- A converging edge for a recovery probe. -/
structure ProbeLine {α : Type} (l : Filter α) (u v : ℕ) (p : α → Packet)
    (x : ℍ) : Prop where
  entry : Tendsto (fun n => star (p n).q) l (𝓝 x)
  error : Tendsto (fun n => (p n).δ) l (𝓝 0)
  comass (h : u ≤ v) : Tendsto (fun n => (p n).comass) l (𝓝 0)
  mass (h : v ≤ u) : Tendsto (fun n => (p n).mass) l (𝓝 0)

namespace ProbeLine
variable {α : Type} {l : Filter α} {u v : ℕ} {p : α → Packet} {x : ℍ}

lemma zero : ProbeLine l u v (fun _ => 0) 0 := by
  constructor
  · simp; exact tendsto_const_nhds
  · simp; exact tendsto_const_nhds
  · intro; simp; exact tendsto_const_nhds
  · intro; simp; exact tendsto_const_nhds

lemma recover (h : u < v) (x : ℍ) :
    ProbeLine atTop u v (Packet.recover (star x)) x where
  entry := by simp only [Packet.q_recover, star_star]; exact tendsto_const_nhds
  error := Packet.tendsto_δ_recover _
  comass _ := Packet.tendsto_comass_recover _
  mass e := False.elim (h.not_ge e)

lemma recover_star (h : v < u) (x : ℍ) :
    ProbeLine atTop u v (fun n => star (Packet.recover x n)) x where
  entry := by simp only [Packet.q_star, Packet.q_recover, star_star]; exact tendsto_const_nhds
  error := by simp only [Packet.δ_star]; exact Packet.tendsto_δ_recover _
  comass e := False.elim (h.not_ge e)
  mass _ := by simp only [Packet.mass_star]; exact Packet.tendsto_comass_recover _

lemma comp {β : Type} {m : Filter β} (h : ProbeLine l u v p x)
    {f : β → α} (hf : Tendsto f m l) :
    ProbeLine m u v (fun n => p (f n)) x where
  entry := h.entry.comp hf
  error := h.error.comp hf
  comass huv := (h.comass huv).comp hf
  mass hvu := (h.mass hvu).comp hf

end ProbeLine

variable {G : QGroup} {a : ℕ} {α ι : Type}

/-- A converging family of edges for a recovery probe. -/
def ProbeLines (l : Filter α) (r : ι → ℕ) (s : ℕ) (p : α → ι → Packet) (x : QCol ι) : Prop :=
  ∀ i, ProbeLine l (r i) s (fun n => p n i) (x i ())

variable {l : Filter α} {r : ι → ℕ} {s : ℕ} {p : α → ι → Packet} {x : QCol ι}

namespace ProbeLines

lemma exists_forward (x : QCol ι) (h : ∀ i, r i < s) :
    ∃ p : ℕ → ι → Packet, ProbeLines atTop r s p x :=
  ⟨fun n i => Packet.recover (star (x i ())) n, fun i => ProbeLine.recover (h i) _⟩

lemma exists_backward (x : QCol ι) (h : ∀ i, s < r i) :
    ∃ p : ℕ → ι → Packet, ProbeLines atTop r s p x :=
  ⟨fun n i => star (Packet.recover (x i ()) n), fun i => ProbeLine.recover_star (h i) _⟩

lemma erase [Finite ι] (hp : ProbeLines l r s p x) (i : ι) :
    ProbeLines l (verase r i) s (fun n => verase (p n) i)
      (QMat.select (Subtype.val : {j // j ≠ i} → ι) * x) := by
  intro j
  rw [entry_pick]
  exact hp j

lemma sum_mass [Fintype ι] (hp : ProbeLines l r s p x) (h : ∀ i, s ≤ r i) :
    Tendsto (fun n => ∑ i, (p n i).mass) l (𝓝 0) := by
  simpa using tendsto_finsetSum Finset.univ (fun i _ => (hp i).mass (h i))

lemma vaug_zero [Finite ι] (hp : ProbeLines l r s p x) (u : ℕ) :
    ProbeLines l (vaug r u) s (fun n => vaug (p n) 0) ((QMat.select (Sum.inl : ι → ι ⊕ Unit)).adj * x) := by
  rintro (i|i)
  · rw [entry_pad_inl]; exact hp i
  · rw [entry_pad_inr]; exact ProbeLine.zero

end ProbeLines

namespace Centering

variable [Finite ι] {A : α → Edges ι Packet} {k : α → ι → ℝ} {D : HMat ι}

lemma probe (h : Centering a l r A k D) (hp : ProbeLines l r s p x) (t : ℝ) :
    Centering a l (vaug r s) (fun n => (A n).aug (p n)) (fun n => vaug (k n) t)
      (hmatAug D x (t/a)) :=
  h.aug s x tendsto_const_nhds (fun i => (hp i).entry) (fun i => (hp i).error)
    (fun i => (hp i).comass) (fun i => (hp i).mass)

lemma probe_vol (h : Centering a l r A k D) (hp : ProbeLines l r s p x) (t : ℝ)
    (S : Sky G a) [S.BaseLaw] (B : Edges ι Packet) :
    Tendsto (fun n => S.v ((B + A n).aug (p n)) (vaug (k n) t))
      l (𝓝 (S.center (B.aug 0) (hmatAug D x (t/a)))) := by
  simpa only [← Edges.aug_add, zero_add] using (h.probe hp t).vol S (B.aug 0)

lemma vol0 (h : Centering a l r A k D) (S : Sky G a) [S.BaseLaw] :
    Tendsto (fun n => S.v (A n) (k n)) l (𝓝 (S.center 0 D)) := by
  simpa only [zero_add] using h.vol S 0

lemma shift_zero (h : Centering a l r A k D) {e : α → ι → ℝ} (he : Tendsto e l (𝓝 0)) :
    Centering a l r A (fun n => k n + e n) D := by simpa using h.shift he

lemma shift_sub (h : Centering a l r A k D) {e : α → ι → ℝ} {d}
    (he : Tendsto e l (𝓝 d)) :
    Centering a l r A (fun n => k n - e n) (D - wdiag a d) := by
  have hn : wdiag a (-d) = -wdiag a d := by simpa using wdiag_sub a 0 d
  simpa only [hn, sub_eq_add_neg] using h.shift he.neg

end Centering
end Conjectures.Bsd.SpineP677.C09

/- C09/Volume/MiddleLaw -/
namespace Conjectures.Bsd.SpineP677.C09.Raw


namespace Sky

variable {G : QGroup} {a : ℕ}

/-- Projection inequalities after passing to centered volumes. -/
class MiddleLaw (S : Sky G a) : Prop extends BaseLaw S where
  center_proj {ι : Type} [Finite ι]
      (B : Edges ι Packet) (D : HMat ι) (x : QCol ι) (i : ι)
      {s t T : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hT : t ≤ T) :
    let D' := D + wdiag a (atOne i s)
    let f : {r // r ≠ i} → ι := Subtype.val
    S.center (B.aug 0) (hmatAug D' x (T/a)) - S.center (B.aug 0) (hmatAug D x (T/a)) ≤
      (T-t) * (S.center B D' - S.center B D) +
        s * S.center ((B.erase i).aug 0)
          (hmatAug (D.select f) (QMat.select f * x) (t/a))
  loss_aug {ι : Type} [Finite ι]
      (B : Edges ι Packet) (D : HMat ι) (x y : QCol ι)
      {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) :
    S.loss (B.aug 0) (hmatAug D x (t/a)) ((QMat.select (Sum.inl : ι → ι ⊕ Unit)).adj * y) u ≤ t * S.loss B D y u
  center_three {ι : Type} [Finite ι]
      (D : HMat ι) (hD : ∀ i, 0 < widths a D i)
      (x : QCol ι) (i j : ι) (hne : i ≠ j) (hcov : ∀ r, r = i ∨ r = j)
      {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t) :
    let D' := D + wdiag a (atOne i s)
    let f : {r // r ≠ i} → ι := Subtype.val
    widths a D j * (S.center 0 (hmatAug D' x (t/a)) - S.center 0 (hmatAug D x (t/a))) ≤
      (S.center 0 D' - S.center 0 D) *
        S.center 0 (hmatAug (D.select f) (QMat.select f * x) (t/a))
  center_internal {ι κ : Type} [Finite ι] [Finite κ]
      (D : HMat (ι ⊕ κ)) (hD : ∀ i, 0 < widths a D i)
      (A : Edges ι Packet) (d : ι → ℝ) (hd : A.fee ≤ d)
      (x : QCol (ι ⊕ κ)) {b t : ℝ} (hb : 0 ≤ b) (ht : b ≤ t)
      (hzero : S.center 0 (hmatAug (hmatLr D) (QMat.select (Sum.inr : κ → ι ⊕ κ) * x) (b/a)) = 0) :
    let D' := D - wdiag a (Sum.elim d 0)
    let B : Edges (ι ⊕ κ) Packet := A.block 0 0
    S.center 0 (hmatAug D x (t/a)) - S.center (B.aug 0) (hmatAug D' x (t/a)) ≤
      (t-b) * (S.center 0 D - S.center B D')

export MiddleLaw (center_proj loss_aug center_three center_internal)

end Sky
end Conjectures.Bsd.SpineP677.C09.Raw

/- C09/Volume/LiftProbe -/
namespace Conjectures.Bsd.SpineP677.C09.Raw


open Filter
open scoped Topology Classical

namespace Sky.Lift

variable {G : QGroup} {a : ℕ} (S : Sky G a) [S.BaseLaw]

lemma center_proj {ι : Type} [Finite ι]
      (B : Edges ι Packet) (D : HMat ι) (x : QCol ι) (i : ι)
      {s t T : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hT : t ≤ T) :
    let D' := D + wdiag a (atOne i s)
    let f : {r // r ≠ i} → ι := Subtype.val
    S.center (B.aug 0) (hmatAug D' x (T/a)) - S.center (B.aug 0) (hmatAug D x (T/a)) ≤
      (T-t) * (S.center B D' - S.center B D) +
        s * S.center ((B.erase i).aug 0)
          (hmatAug (D.select f) (QMat.select f * x) (t/a))
    := by
  obtain ⟨r, hr⟩ := exists_injective_rank ι
  obtain ⟨u, hu⟩ := exists_higher_rank r
  obtain ⟨p,hp⟩ := ProbeLines.exists_forward x hu
  have h := Edges.centering_recover S.pos hr D
  have h' := h.shift_const (atOne i s)
  exact le_of_tendsto_of_tendsto'
    ((h'.probe_vol hp T S B).sub (h.probe_vol hp T S B))
    ((((h'.vol S B).sub (h.vol S B)).const_mul (T-t)).add
      (((h.erase i).probe_vol (hp.erase i) t S (B.erase i)).const_mul s))
    (fun n => Laws.projectTwo _ _ i (p n) hs ht hT)

lemma loss_aug {ι : Type} [Finite ι]
      (B : Edges ι Packet) (D : HMat ι) (x y : QCol ι)
      {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) :
    S.loss (B.aug 0) (hmatAug D x (t/a)) ((QMat.select (Sum.inl : ι → ι ⊕ Unit)).adj * y) u ≤ t * S.loss B D y u
    := by
  let := Fintype.ofFinite ι
  obtain ⟨r0,hr0⟩ := exists_injective_rank ι
  let r i := r0 i + 1
  have hr : Function.Injective r := fun _ _ h => hr0 (Nat.add_right_cancel h)
  have hr' : ∀ i, 0 < r i := fun _ => Nat.succ_pos _
  obtain ⟨p,hp⟩ := ProbeLines.exists_backward x hr'
  obtain ⟨q,hq⟩ := ProbeLines.exists_backward y hr'
  have hm := (hp.sum_mass (fun i => (hr' i).le)).const_add t
  have hm' := (hq.sum_mass (fun i => (hr' i).le)).const_add u
  rw [add_zero] at hm hm'
  have h := Edges.centering_recover S.pos hr D
  have hd := (h.probe hp t).probe_vol (hq.vaug_zero 0) u S (B.aug 0)
  simp only [← Edges.aug_add, zero_add] at hd
  have H := le_of_tendsto_of_tendsto'
    (((hm'.mul (h.probe_vol hp t S B)).add (hm.mul (h.probe_vol hq u S B))).sub
      ((hm.mul hm').mul (h.vol S B))) hd
    (fun n => Laws.probeDouble (S := S) _ _ (p n) (q n) ht hu)
  unfold Sky.loss
  linear_combination H

lemma center_three {ι : Type} [Finite ι]
      (D : HMat ι) (hD : ∀ i, 0 < widths a D i)
      (x : QCol ι) (i j : ι) (hne : i ≠ j) (hcov : ∀ r, r = i ∨ r = j)
      {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t) :
    let D' := D + wdiag a (atOne i s)
    let f : {r // r ≠ i} → ι := Subtype.val
    widths a D j * (S.center 0 (hmatAug D' x (t/a)) - S.center 0 (hmatAug D x (t/a))) ≤
      (S.center 0 D' - S.center 0 D) *
        S.center 0 (hmatAug (D.select f) (QMat.select f * x) (t/a))
    := by
  obtain ⟨r,hr,hri⟩ := exists_finer_rank (fun k => if k = i then 1 else 0)
  obtain ⟨u,hu⟩ := exists_higher_rank r
  obtain ⟨p,hp⟩ := ProbeLines.exists_forward x hu
  have h := Edges.centering_recover S.pos hr D
  have hm : Tendsto (fun n k => (Edges.recover r D n i k).mass) atTop (𝓝 0) := by
    rw [tendsto_pi_nhds]
    intro k
    have hki : r k ≤ r i := by
      by_cases heq : k = i
      · exact heq ▸ le_rfl
      by_contra! H
      simpa [heq] using hri i k H.le
    simp only [← Packet.comass_star, Edges.flip]
    exact h.comass hki
  have hc : Tendsto (fun n k => (p n k).comass) atTop (𝓝 0) :=
    tendsto_pi_nhds.mpr fun k => (hp k).comass (hu k).le
  have hc' := h.shift_zero hc
  let d := atOne i s
  exact le_of_tendsto_of_tendsto'
    ((((h.shift_const d).probe hp t).vol0 S |>.sub ((h.probe hp t).vol0 S)).const_mul _)
    ((((hc'.shift_const d).vol0 S).sub (hc'.vol0 S)).mul
      ((((h.shift_zero hm).erase i).probe (hp.erase i) t).vol0 S))
    (fun n => Laws.three _ _ hD i j hne hcov (p n) hs ht)

end Sky.Lift
end Conjectures.Bsd.SpineP677.C09.Raw

/- C09/Volume/LiftInternal -/
namespace Conjectures.Bsd.SpineP677.C09.Raw


open Filter
open scoped Topology Classical

namespace Sky.Lift

variable {G : QGroup} {a : ℕ} (S : Sky G a) [S.BaseLaw]

section

variable {ι κ α : Type} [Fintype ι] [Fintype κ]

/-- Residue term of internal projection, at width b. -/
def residue (B : Edges (ι ⊕ κ) Packet) (k : ι ⊕ κ → ℝ)
    (p : ι ⊕ κ → Packet) (b : ℝ) : ℝ :=
  let w := fun i : ι => k (.inl i) + B.fee (.inl i) + (p (.inl i)).comass
  let E := (B.aug p).submatrix (Sum.map (Sum.inr (α := ι)) id)
  let l := fun j : κ => k (.inr j) + ∑ i : ι, (B (.inl i) (.inr j)).mass
  budget w * S.v E (vaug l b)

/-- Effective widths compensated for bonus. -/
def compensated (g : ι → κ → Packet) (l : κ → ℝ) : κ → ℝ :=
  l - fun j => ∑ i, (g i j).mass

omit [S.BaseLaw] in
lemma residue_block (B : Edges ι Packet) (C : Edges κ Packet)
    (g : ι → κ → Packet) (k : ι → ℝ) (l : κ → ℝ)
    (p : ι → Packet) (q : κ → Packet) (b : ℝ) :
    residue S (B.block C g) (Sum.elim k (compensated g l)) (Sum.elim p q) b =
      budget (fun i => k i + (B.fee i + ∑ j, (g i j).comass) + (p i).comass) *
        S.v (C.aug q) (vaug l b) := by
  have he : ((B.block C g).aug (Sum.elim p q)).submatrix
      (Sum.map (Sum.inr (α := ι)) id) = C.aug q := by
    apply Edges.ext; intro i j
    cases i <;> cases j <;> rfl
  simp [residue, compensated, he, Edges.fee_block_inl]

private lemma of_recovery
      (D : HMat (ι ⊕ κ)) (hD : ∀ i, 0 < widths a D i)
      (A : Edges ι Packet) (d : ι → ℝ) (hd : A.fee ≤ d)
      (x : QCol (ι ⊕ κ)) {b t : ℝ} (hb : 0 ≤ b) (ht : b ≤ t)
      {l : Filter α} [l.NeBot] {r : ι ⊕ κ → ℕ}
      {R : α → Edges (ι ⊕ κ) Packet} {k : α → ι ⊕ κ → ℝ}
      {s : ℕ} {p : α → ι ⊕ κ → Packet}
      (hrs : ∀ i, s ≤ r (.inl i))
      (h : Centering a l r R k D) (hp : ProbeLines l r s p x)
      (hz : Tendsto (fun n => residue S (R n) (k n) (p n) b) l (𝓝 0)) :
    let D' := D - wdiag a (Sum.elim d 0)
    let B : Edges (ι ⊕ κ) Packet := A.block 0 0
    S.center 0 (hmatAug D x (t/a)) - S.center (B.aug 0) (hmatAug D' x (t/a)) ≤
      (t-b) * (S.center 0 D - S.center B D')
    := by
  intro D' B
  have h' := h.shift_sub (tendsto_const_nhds (x := Sum.elim d 0))
  have hc : Tendsto (fun n => ∑ i : ι, (p n (.inl i)).mass) l (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun i _ => (hp (.inl i)).mass (hrs i))
  have hy := ((((hc.const_add t).sub_const b).mul ((h.vol0 S).sub (h'.vol S B))).add hz)
  rw [add_zero, add_zero] at hy
  refine le_of_tendsto_of_tendsto
    (((h.probe hp t).vol0 S).sub (h'.probe_vol hp t S B)) hy ?_
  have hk : ∀ᶠ n in l, ∀ i, 0 < k n i :=
    eventually_all.mpr fun i =>
      (tendsto_pi_nhds.mp (h.tendsto_widths S.pos) i).eventually (lt_mem_nhds (hD i))
  filter_upwards [hk] with n hn
  rw [add_comm B (R n)]
  exact Laws.internal _ _ hn _ _ hd _ hb ht

end

private lemma two_ranks (ι κ : Type) [Finite ι] [Finite κ] :
    ∃ (r : ι → ℕ) (u : κ → ℕ), r.Injective ∧ u.Injective ∧
      (∀ i, 0 < r i) ∧ (∀ j, 0 < u j) ∧ (∀ i j, u j < r i) := by
  obtain ⟨r, hr⟩ := exists_injective_rank ι
  obtain ⟨u, hu⟩ := exists_injective_rank κ
  obtain ⟨v, hv⟩ := exists_higher_rank u
  refine ⟨fun i => r i + v + 1, fun j => u j + 1, ?_, ?_,
    fun _ => Nat.succ_pos _, fun _ => Nat.succ_pos _, fun i j => ?_⟩
  · exact fun _ _ e => hr (Nat.add_right_cancel (Nat.add_right_cancel e))
  · exact fun _ _ e => hu (Nat.add_right_cancel e)
  · exact Nat.succ_lt_succ ((hv j).trans_le (Nat.le_add_left ..))

lemma center_internal {ι κ : Type} [Finite ι] [Finite κ]
      (D : HMat (ι ⊕ κ)) (hD : ∀ i, 0 < widths a D i)
      (A : Edges ι Packet) (d : ι → ℝ) (hd : A.fee ≤ d)
      (x : QCol (ι ⊕ κ)) {b t : ℝ} (hb : 0 ≤ b) (ht : b ≤ t)
      (hzero : S.center 0 (hmatAug (hmatLr D) (QMat.select (Sum.inr : κ → ι ⊕ κ) * x) (b/a)) = 0) :
    let D' := D - wdiag a (Sum.elim d 0)
    let B : Edges (ι ⊕ κ) Packet := A.block 0 0
    S.center 0 (hmatAug D x (t/a)) - S.center (B.aug 0) (hmatAug D' x (t/a)) ≤
      (t-b) * (S.center 0 D - S.center B D')
    := by
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  obtain ⟨r,u,hr,hu,hr',hu',hru⟩ := two_ranks ι κ
  obtain ⟨p,hp⟩ := ProbeLines.exists_backward (QMat.select (Sum.inl : ι → ι ⊕ κ) * x) hr'
  obtain ⟨q,hq⟩ := ProbeLines.exists_backward (QMat.select (Sum.inr : κ → ι ⊕ κ) * x) hu'
  let B := Edges.recover r (hmatUl D)
  let C := Edges.recover u (hmatLr D)
  let g n i j := star (Packet.recover ((hmatUr D) i j) n)
  let k := widths a (hmatUl D)
  let l := widths a (hmatLr D)
  let m : Filter (ℕ × ℕ) := atTop.curry atTop
  have hf : Tendsto Prod.fst m atTop := tendsto_fst.mono_left curry_le_prod
  have hs : Tendsto Prod.snd m atTop := tendsto_snd.mono_left curry_le_prod
  have hC := Edges.centering_recover S.pos hu (hmatLr D)
  have hg i j : ProbeLine m (r i) (u j) (fun n => g n.1 i j) ((hmatUr D) i j) :=
    (ProbeLine.recover_star (hru i j) _).comp hf
  have hc : Centering a m u (fun n => C n.2)
      (fun n => compensated (g n.1) l) (hmatLr D) := by
    have H : Tendsto (fun n j => ∑ i, (g n.1 i j).mass) m (𝓝 0) := by
      rw [tendsto_pi_nhds]
      intro j
      simpa using tendsto_finsetSum Finset.univ (fun i _ => (hg i j).mass (hru i j).le)
    simpa only [wdiag_zero, sub_zero] using! (hC.comp hs).shift_sub H
  have h : Centering a m (Sum.elim r u) (fun n => (B n.1).block (C n.2) (g n.1))
      (fun n => Sum.elim k (compensated (g n.1) l)) D := by
    simpa only [block_parts] using
      ((Edges.centering_recover S.pos hr (hmatUl D)).comp hf).block hc (hmatUr D)
        (p := fun n => g n.1)
        (fun i j => (hg i j).entry) (fun i j => (hg i j).error)
        (fun i j => (hg i j).comass) (fun i j => (hg i j).mass)
  have hp' : ProbeLines m (Sum.elim r u) 0 (fun n => Sum.elim (p n.1) (q n.2)) x := by
    rintro (i|j)
    · have hv := (hp i).comp hf
      rw [entry_pick] at hv
      exact hv
    · have hv := (hq j).comp hs
      rw [entry_pick] at hv
      exact hv
  have : m.NeBot := by
    constructor
    intro hh
    have e : ∅ ∈ m := by simp [hh]
    obtain ⟨i,hi⟩ := (mem_curry_iff.mp e).exists
    obtain ⟨j,hj⟩ := hi.exists
    exact hj
  refine of_recovery S D hD A d hd x hb ht (fun _ => Nat.zero_le _) h hp' ?_
  simp_rw [residue_block]
  intro s hs'
  rw [mem_map, mem_curry_iff]
  apply Eventually.of_forall
  intro n
  let w i := k i + ((B n).fee i + ∑ j, (g n i j).comass) + (p n i).comass
  have H := ((hC.probe hq b).vol0 S).const_mul (budget w)
  rw [hzero, mul_zero] at H
  exact H.eventually hs'

end Sky.Lift
end Conjectures.Bsd.SpineP677.C09.Raw

/- C09/Volume/MiddleService -/
namespace Conjectures.Bsd.SpineP677.C09.Raw.Sky

/-- Centered volume projection laws from the basic centered laws. -/
class MiddleService : Prop where
  proveMiddle {G : QGroup} {a : ℕ} (S : Sky G a) [S.BaseLaw] : S.MiddleLaw

end Conjectures.Bsd.SpineP677.C09.Raw.Sky

/- C09/Volume/MiddleProof -/
namespace Conjectures.Bsd.SpineP677.C09.Raw.Sky

theorem middleServiceProof : MiddleService where
  proveMiddle S _ := {
    center_proj := Lift.center_proj S
    loss_aug := Lift.loss_aug S
    center_three := Lift.center_three S
    center_internal := Lift.center_internal S
  }

end Conjectures.Bsd.SpineP677.C09.Raw.Sky

/- C09/Center/Loss -/
namespace Conjectures.Bsd.SpineP677.C09.Raw.Sky

open Filter
open scoped Topology

lemma optimize {a b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : ∀ t : ℝ, 0 < t → a ≤ (1+t) * (b^2 + c^2 / t)) : √a ≤ b + c := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro d hd
  obtain ⟨x,hb',hx⟩ := exists_between (lt_sub_iff_add_lt.mpr hd)
  let y := d-x
  have xp := lt_of_le_of_lt hb hb'
  have hc' : c < y := by unfold y; linarith
  have yp := lt_of_le_of_lt hc hc'
  rw [show d = x+y from by unfold y; ring]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ _ := h (y/x) (by positivity)
    _ ≤ (1+y/x) * (x^2 + y^2 / (y/x)) := by gcongr
    _ = (x+y)^2 := by field_simp

variable {ι α : Type} {G : QGroup} {a : ℕ}
variable (S : Sky G a)

section
variable [S.Laws]

lemma sqrt_step [Finite ι] (B : Edges ι Packet) (k : ι → ℝ)
    (p : ι → Packet) (i : ι) (q : Packet) {t : ℝ} (ht : 0 ≤ t) :
    √(S.probeLoss B k (p + atOne i q) t) ≤
      √(S.probeLoss B k p t) + √(budget k * Real.exp 1) * S.p q := by
  have hq := S.p_nonneg q
  rcases ht.eq_or_lt with he|ht'
  · simp [← he]; positivity
  by_cases hi : k i ≤ 0
  · simp [S.probeLoss_vanish _ _ hi]; positivity
  have hb := budget_pos k
  apply optimize (by positivity) (by positivity)
  intro r hr
  rw [Real.sq_sqrt (S.probeLoss_nonneg _ _ _ ht), mul_pow, Real.sq_sqrt (by positivity)]
  let s := r*t
  have hs : 0 < s := by unfold s; positivity
  let v' := S.v (B.aug p) (vaug k t - atOne (.inl i) (S.energy q s/s))
  have he : 0 ≤ S.energy q s/s := div_nonneg (S.energy_nonneg q hs) hs.le
  have hv : S.v (B.aug p) (vaug k t) - v' ≤ budget k * Real.exp 1 * S.p q ^ 2 / r := by
    calc
      _ ≤ _ := (S.v_secant_sub _ _ _ he).2
      _ ≤ (S.energy q s/s) * (t * (budget k * Real.exp 1)) := by
        apply mul_le_mul_of_nonneg_left _ he
        rw [S.v_erase_aug_inl]
        exact (S.v_aug_le _ _ _ ht).trans (mul_le_mul_of_nonneg_left
          ((S.v_budget _ _).trans (budget_verase_le (le_of_not_ge hi))) ht)
      _ ≤ (S.p q ^ 2/s) * (t * (budget k * Real.exp 1)) := by
        gcongr; exact S.energy_le _ hs
      _ = _ := by dsimp [s]; field_simp
  have hw := Layered.width (S := S) (B.aug p) (vaug k t)
    (x := .inl i) (y := .inr ()) (by simp) ht' q hs
  rw [Edges.aug_add_single, vaug_add_atOne_inr, vaug_inr,
    le_div_iff₀ (by positivity)] at hw
  rw [show v' / t * (t+s) = (1+r)*v' by dsimp [s]; field_simp] at hw
  calc
    _ ≤ _ := S.probeLoss_mono _ _ _ (le_add_of_nonneg_right hs.le)
    _ ≤ (t+s)*S.v B k - (1+r)*v' := sub_le_sub_left hw _
    _ = (1+r)*(S.probeLoss B k p t + (S.v (B.aug p) (vaug k t) - v')) := by
      unfold probeLoss s; ring
    _ ≤ _ := by gcongr

lemma many_steps {M : Type} [AddCommMonoid M] [Fintype ι] (f : (ι → M) → ℝ)
    (q : ι → M) (c : ι → ℝ)
    (h : ∀ p i, f (p + atOne i (q i)) ≤ f p + c i) (p : ι → M) :
    f (p + q) ≤ f p + ∑ i, c i := by
  classical
  have aux (s : Finset ι) :
      f (p + ∑ i ∈ s, atOne i (q i)) ≤ f p + ∑ i ∈ s, c i := by
    induction s using Finset.induction with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, add_comm (atOne i (q i)), ← add_assoc,
        (add_comm (c i)), ← add_assoc]
      exact (h _ _).trans (add_le_add_left ih _)
  simpa [sum_atOne] using aux Finset.univ

lemma sqrt_probeLoss_add [Fintype ι] (B : Edges ι Packet) (k : ι → ℝ)
    (p q : ι → Packet) {t : ℝ} (ht : 0 ≤ t) :
    √(S.probeLoss B k (p + q) t) ≤
      √(S.probeLoss B k p t) + √(budget k * Real.exp 1) * ∑ i, S.p (q i) := by
  rw [Finset.mul_sum]
  exact many_steps (fun p => √(S.probeLoss B k p t)) q _
    (fun _ _ => S.sqrt_step _ _ _ _ _ ht) p

lemma probeLoss_bound [Fintype ι] (B : Edges ι Packet) (k : ι → ℝ)
    (p : ι → Packet) {t : ℝ} (ht : 0 ≤ t) :
    S.probeLoss B k p t ≤ budget k * Real.exp 1 * (∑ i, S.p (p i))^2 := by
  have h := S.sqrt_probeLoss_add B k 0 p ht
  rw [zero_add, S.probeLoss_empty _ _ ht, Real.sqrt_zero, zero_add] at h
  have hb := budget_pos k
  simpa only [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ budget k * Real.exp 1)] using
    (Real.sqrt_le_iff.mp h).2

lemma probeLoss_width [Finite ι] (B : Edges ι Packet)
    {k l : ι → ℝ} (h : k ≤ l) (p : ι → Packet) {t : ℝ} (ht : 0 ≤ t) :
    S.probeLoss B k p t ≤ S.probeLoss B l p t := by
  let := Fintype.ofFinite ι
  apply neg_le_neg_iff.mp
  suffices h' : -S.probeLoss B (k+(l-k)) p t ≤ -S.probeLoss B k p t + ∑ _ : ι, (0:ℝ) by
    simpa using h'
  refine many_steps (fun k => -S.probeLoss B k p t) _ _ (fun w i => ?_) _
  have hi := Laws.projectTwo (S := S) B w i p ((sub_nonneg.mpr h) i) le_rfl ht
  rw [sub_zero, S.v_aug_zero_width, mul_zero, add_zero] at hi
  unfold probeLoss
  linarith only [hi]

end

section

section
variable [Fintype ι]

def charge (x : QCol ι) (p : ι → Packet) : ℝ :=
  ∑ i, (Real.sqrt a * ‖star (p i).q - x i ()‖ + Real.sqrt S.C * (p i).δ)

@[simp] lemma charge_zero (p : ι → Packet) : S.charge 0 p = ∑ i, S.p (p i) := by
  simp [charge, Sky.p]

@[simp] lemma charge_empty (x : QCol ι) :
    S.charge x 0 = Real.sqrt a * ∑ i, ‖x i ()‖ := by
  simp [charge, Finset.mul_sum]

lemma tendsto_charge_add {l : Filter α} {p : α → ι → Packet} {x : QCol ι}
    (hq : ∀ i, Tendsto (fun n => star (p n i).q) l (𝓝 (x i ())))
    (hδ : ∀ i, Tendsto (fun n => (p n i).δ) l (𝓝 0))
    (y : QCol ι) (p' : ι → Packet) :
    Tendsto (fun n => S.charge y (p n + p')) l (𝓝 (S.charge (y-x) p')) := by
  unfold charge
  refine tendsto_finsetSum _ fun i _ => Tendsto.add
    (Tendsto.const_mul _ (Tendsto.norm ?_)) (Tendsto.const_mul _ ?_)
  · simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
      ((hq i).add_const (star (p' i).q)).sub_const (y i ())
  · simpa using (hδ i).add_const (p' i).δ

lemma tendsto_p_add {l : Filter α} {p : α → ι → Packet} {r s} {x : QCol ι}
    (hp : ProbeLines l r s p x) (p' : ι → Packet) :
    Tendsto (fun n => ∑ i, S.p ((p n + p') i)) l (𝓝 (S.charge (-x) p')) := by
  simpa only [charge_zero, zero_sub] using S.tendsto_charge_add
    (fun i => (hp i).entry) (fun i => (hp i).error) 0 p'

end

variable [S.BaseLaw]

lemma tendsto_probeLoss [Finite ι] (B : Edges ι Packet)
    {l : Filter α} {r A k} {D : HMat ι} (h : Centering a l r A k D)
    {s p x} (hp : ProbeLines l r s p x) (t : ℝ) :
    Tendsto (fun n => S.probeLoss (B + A n) (k n) (p n) t) l (𝓝 (S.loss B D x t)) :=
  ((h.vol S B).const_mul _).sub (h.probe_vol hp t S B)

include S in
lemma recoverProbe [Finite ι] (D : HMat ι) (x : QCol ι) :
    ∃ r A s p, Centering a (atTop : Filter ℕ) r A (fun _ => widths a D) D ∧
      ProbeLines (atTop : Filter ℕ) r s p x := by
  obtain ⟨r,A,h⟩ := S.recoverD D
  obtain ⟨s,hs⟩ := exists_higher_rank r
  obtain ⟨p,hp⟩ := ProbeLines.exists_forward x hs
  exact ⟨_,_,_,_,h,hp⟩

variable (B : Edges ι Packet) (D : HMat ι) (x : QCol ι)

lemma loss_bound [Fintype ι] {t : ℝ} (ht : 0 ≤ t) :
    S.loss B D x t ≤ budget (widths a D) * Real.exp 1 *
      (Real.sqrt a * ∑ i, ‖x i ()‖)^2 := by
  obtain ⟨_,_,_,p,h,hp⟩ := S.recoverProbe D x
  have hc : Tendsto (fun n => ∑ i, S.p (p n i)) atTop (𝓝 (Real.sqrt a * ∑ i, ‖x i ()‖)) := by
    simpa using S.tendsto_p_add hp 0
  exact le_of_tendsto_of_tendsto' (S.tendsto_probeLoss B h hp t) ((hc.pow 2).const_mul _)
    fun _ => S.probeLoss_bound _ _ _ ht

section
variable [Finite ι]

lemma loss_nonneg' {t : ℝ} (ht : 0 ≤ t) : 0 ≤ S.loss B D x t := by
  obtain ⟨_,_,_,_,h,hp⟩ := S.recoverProbe D x
  exact ge_of_tendsto' (S.tendsto_probeLoss B h hp t) fun _ => S.probeLoss_nonneg _ _ _ ht

lemma loss_monotone : Monotone (S.loss B D x) := by
  obtain ⟨_,_,_,_,h,hp⟩ := S.recoverProbe D x
  exact fun _ _ hle => le_of_tendsto_of_tendsto' (S.tendsto_probeLoss B h hp _)
    (S.tendsto_probeLoss B h hp _) fun _ => S.probeLoss_mono _ _ _ hle

lemma loss_width {k l : ι → ℝ} (hkl : k ≤ l) {t : ℝ} (ht : 0 ≤ t) :
    S.loss B (D + wdiag a k) x t ≤ S.loss B (D + wdiag a l) x t := by
  obtain ⟨_,_,_,_,h,hp⟩ := S.recoverProbe D x
  exact le_of_tendsto_of_tendsto' (S.tendsto_probeLoss B (h.shift_const k) hp t)
    (S.tendsto_probeLoss B (h.shift_const l) hp t) fun _ =>
      S.probeLoss_width _ (add_le_add_right hkl _) _ ht

lemma loss_le' {t : ℝ} (ht : 0 ≤ t) : S.loss B D x t ≤ S.rate B D x := by
  let := Fintype.ofFinite ι
  have hb : BddAbove (Set.range (fun s : Set.Ici (0:ℝ) => S.loss B D x s)) :=
    ⟨_, by rintro _ ⟨s,rfl⟩; exact S.loss_bound _ _ _ s.2⟩
  exact le_ciSup hb ⟨t,ht⟩

lemma loss_limit : Tendsto (S.loss B D x) atTop (𝓝 (S.rate B D x)) := by
  rw [tendsto_order]
  constructor
  · intro b hb
    obtain ⟨t, ht⟩ := exists_lt_of_lt_ciSup hb
    filter_upwards [eventually_ge_atTop (t:ℝ)] with _ hs
    exact ht.trans_le (S.loss_monotone B D x hs)
  · intro b hb
    filter_upwards [eventually_ge_atTop 0] with _ hs
    exact lt_of_le_of_lt (S.loss_le' B D x hs) hb

end

/-- Controlling raw losses by centered ones and discrepancies, uniformly in
the probe width. To prove this we add `q' + p` to `q`, where the q and q'
columns center at `x` and `-x` respectively. -/
lemma raw_le_loss [Fintype ι] (k : ι → ℝ) (p : ι → Packet) {t : ℝ} (ht : 0 ≤ t) :
    √(S.probeLoss B k p t) ≤ √(S.loss B (wdiag a k) x t) +
      √(budget k * Real.exp 1) * S.charge x p := by
  have hr : ∀ _ : ι, (0:ℕ) < 1 := fun _ => Nat.zero_lt_succ _
  obtain ⟨q,hq⟩ := ProbeLines.exists_forward x (r := 0) hr
  obtain ⟨q',hq'⟩ := ProbeLines.exists_forward (-x) (r := 0) hr
  have hqq : ProbeLines atTop 0 1 (fun n => q n + q' n) 0 := by
    intro i
    constructor
    · simpa using (hq i).entry.add (hq' i).entry
    · simpa using (hq i).error.add (hq' i).error
    · exact fun h => by simpa using ((hq i).comass h).add ((hq' i).comass h)
    · exact fun h => ((hr i).not_ge h).elim
  have h : Centering a (atTop : Filter ℕ) 0 0 (fun _ => k) (wdiag a k) :=
    .zero_edges tendsto_const_nhds
  have h₁ := S.tendsto_probeLoss B h hq t
  simp only [Pi.zero_apply,add_zero] at h₁
  have h₂ := S.tendsto_p_add hq' p
  rw [neg_neg] at h₂
  have h₃ : Tendsto (fun n => S.probeLoss B k (q n + (q' n + p)) t) atTop
      (𝓝 (S.probeLoss B k p t)) := by
    unfold probeLoss
    refine tendsto_const_nhds.sub ?_
    have hv := (h.probe hqq t).vol S (B.aug p)
    rw [← wdiag_vaug, S.center_wdiag] at hv
    simpa only [← Edges.aug_add, Pi.zero_apply, add_zero,
      (add_comm p), add_assoc] using hv
  exact le_of_tendsto_of_tendsto' h₃.sqrt (h₁.sqrt.add (h₂.const_mul _))
    fun _ => S.sqrt_probeLoss_add _ _ _ _ ht

end
end Conjectures.Bsd.SpineP677.C09.Raw.Sky

/- C09/Center/Attain -/
namespace Conjectures.Bsd.SpineP677.C09.Raw.Sky
open Filter Real
open scoped Topology

lemma pigeon (f : ℕ → ℝ) {N : ℕ} (hN : 0 < N) {b : ℝ} (hb : f N - f 0 ≤ b) :
    ∃ i < N, f (i+1) - f i ≤ b / N := by
  by_contra! hn
  have h := Finset.sum_lt_sum_of_nonempty
    (Finset.nonempty_range_iff.mpr hN.ne') (fun i hi => hn i (Finset.mem_range.mp hi))
  rw [Finset.sum_range_sub, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_div_cancel₀ _ (by positivity)] at h
  exact hb.not_gt h

variable {G : QGroup} {a : ℕ} {ι : Type} [Fintype ι]
variable (S : Sky G a) [S.BaseLaw] (B : Edges ι Packet)

lemma width_tel {u v k l : ι → ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    {N : ℕ} (hN : 0 < N) (hkl : k + (N:ℝ) • v ≤ l) :
    ∃ w, k ≤ w ∧ w ≤ l ∧
      S.v B w - S.v B (w-u) - S.v B (w-v) + S.v B (w-u-v) ≤
        ((∑ i, u i) * (budget l * exp 1)) / N := by
  let w (j : ℕ) := k + (j:ℝ) • v
  let f j := S.v B (w j) - S.v B (w j - u)
  have hw : Monotone w := fun _ _ h => add_le_add_right
    (smul_le_smul_of_nonneg_right (Nat.cast_le.mpr h) hv) _
  have hf : f N - f 0 ≤ (∑ i, u i) * (budget l * exp 1) := by
    have h₀ : 0 ≤ f 0 := sub_nonneg.mpr (S.v_mono B (sub_le_self _ hu))
    refine (sub_le_self _ h₀).trans ?_
    simpa [f] using ((S.widthFn_v B).box (sub_le_self (w N) hu) hkl).2
  obtain ⟨j,hj,h⟩ := pigeon f hN hf
  refine ⟨w (j+1), ?_, (hw hj).trans hkl, ?_⟩
  · simpa [w] using hw (Nat.zero_le (j+1))
  · rw [sub_right_comm (w (j+1)) u v, show w (j+1) - v = w j from by
      simp [w, add_smul, ← add_assoc]]
    unfold f at h; linarith only [h]

section
variable (p' p'' : ι → Packet)
    (hd : ∀ i, Disjoint ((p' i).profile G).support ((p'' i).profile G).support)
    {t T : ℝ} (ht : 0 ≤ t) (hT : t ≤ T)
    (hm' : (∑ i, (p' i).mass) ≤ t) (hm'' : (∑ i, (p'' i).mass) ≤ t)
    {N : ℕ} (hN : 0 < N)
include hd ht hT hm' hm'' hN

lemma raw_tel {k l : ι → ℝ} (hkl : k + (N:ℝ) • (fun i => (p'' i).comass) ≤ l)
    (p : ι → Packet) :
    S.probeLoss B k p T - S.probeLoss B l p t ≤ budget l * exp 1 *
      ((∑ i, S.p ((p+p') i))^2 + (∑ i, S.p ((p+p'') i))^2 +
       T * (∑ i, (p' i).comass) / N) := by
  have hu : 0 ≤ fun i => (p' i).comass := fun i => Packet.comass_nonneg _
  have hv : 0 ≤ fun i => (p'' i).comass := fun i => Packet.comass_nonneg _
  obtain ⟨w,hkw,hwl,h⟩ := S.width_tel B hu hv hN hkl
  refine (sub_le_sub (S.probeLoss_width B hkw p (ht.trans hT))
    (S.probeLoss_width B hwl p ht)).trans ?_
  refine (Laws.probeSplit B w p p' p'' hd hm' hm'' hT).trans ?_
  rw [mul_add (budget l * exp 1), mul_add (budget l * exp 1)]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · have hτ := sub_nonneg.mpr (hm'.trans hT)
    exact (S.probeLoss_width B ((sub_le_self w hu).trans hwl) _ hτ).trans
      (S.probeLoss_bound _ _ _ hτ)
  · have hτ := sub_nonneg.mpr (hm''.trans hT)
    exact (S.probeLoss_width B ((sub_le_self w hv).trans hwl) _ hτ).trans
      (S.probeLoss_bound _ _ _ hτ)
  · have hsum : 0 ≤ ∑ i, (p' i).comass := Finset.sum_nonneg fun i _ => hu i
    have := budget_pos l
    refine (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hT)).trans ?_
    exact (mul_le_mul_of_nonneg_right (sub_le_self T ht) (by positivity)).trans (le_of_eq (by ring))

lemma center_tel (D : HMat ι) (x : QCol ι)
    {k l : ι → ℝ} (hkl : k + (N:ℝ) • (fun i => (p'' i).comass) ≤ l) :
    S.loss B (D + wdiag a k) x T - S.loss B (D + wdiag a l) x t ≤
      budget (widths a D + l) * exp 1 *
        (S.charge (-x) p' ^ 2 + S.charge (-x) p'' ^ 2 + T * (∑ i, (p' i).comass) / N) := by
  obtain ⟨_,_,_,_,h,hp⟩ := S.recoverProbe D x
  refine le_of_tendsto_of_tendsto'
    ((S.tendsto_probeLoss B (h.shift_const k) hp T).sub
      (S.tendsto_probeLoss B (h.shift_const l) hp t))
    (((((S.tendsto_p_add hp p').pow 2).add ((S.tendsto_p_add hp p'').pow 2)).add_const _).const_mul _)
    fun n => ?_
  refine S.raw_tel _ _ _ hd ht hT hm' hm'' hN ?_ _
  rw [add_assoc]
  exact add_le_add_right hkl _

end

open scoped Quaternion

lemma packetWindow (G : QGroup) (x : ℍ) (u v : ℝ) {s : ℝ} (hs : 1 < s)
    (h : v-u=s) :
    ∃ p : Packet, star p.q = x ∧ p.b = 8 * ‖x‖ ∧ p.δ = 8 * ‖x‖ / √s ∧
      p.mass ≤ exp (-u/2) * (16/s) * ‖x‖ ∧
      p.comass ≤ exp (v/2) * (16/s) * ‖x‖ ∧
      (p.profile G).support ⊆ Z.t ⁻¹' Set.Ioo u v := by
  let w : Wave := ⟨star x,8 * ‖x‖,u,v,by simp,by linarith⟩
  have hw : w.L = s := h
  have hs' : 0 < s := by linarith
  have aux (a b : ℝ) :
      2 * (exp a - exp b) * w.b / s ≤ exp a * (16/s) * ‖x‖ :=
    calc
      _ ≤ 2 * exp a * (8 * ‖x‖) / s := by
        dsimp [w]
        gcongr; exact sub_le_self _ (exp_pos _).le
      _ = _ := by ring
  refine ⟨w.packet, by simp [w], by simp [w], ?_, ?_, ?_, ?_⟩
  · rw [Packet.δ_packet, Wave.δ, hw]
  · rw [Packet.mass_packet, Wave.mass, hw]; exact aux _ _
  · rw [Packet.comass_packet, Wave.comass_eq, hw]; exact aux _ _
  · rw [Packet.profile_packet]; exact w.support_profile_subset G

variable (x : QCol ι) {b : ℝ} (hx : (∑ i, ‖x i ()‖) ≤ b)
include hx

lemma wave_list {s : ℝ} (hs : 1 < s) (hsb : 96*b ≤ s)
    (u v : ℝ) (hu : -8*s ≤ u) (hv : v ≤ -6*s) (huv : v-u=s) :
    ∃ p : ι → Packet,
      S.charge (-x) p ^ 2 ≤ S.C * (8*b)^2 / s ∧
      (∑ i, (p i).mass) ≤ exp (4*s) ∧
      (∀ i, (p i).comass ≤ exp (-(3*s)) * (16/s) * ‖x i ()‖) ∧
      ∀ i, ((p i).profile G).support ⊆ Z.t ⁻¹' Set.Ioo u v := by
  have hs' : 0 < s := by linarith
  choose p hq _ he hm hco hsupp using fun i => packetWindow G (-(x i ())) u v hs huv
  simp only [norm_neg] at he hm hco
  have hx0 : 0 ≤ ∑ i, ‖x i ()‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨p, ?_, ?_, ?_, hsupp⟩
  · unfold charge
    simp [hq, he, ← Finset.mul_sum, ← Finset.sum_div,
      mul_pow, div_pow, Real.sq_sqrt S.C_nonneg, Real.sq_sqrt hs'.le]
    have := S.C_nonneg
    rw [← mul_div_assoc]
    gcongr
  · refine (Finset.sum_le_sum fun i _ => hm i).trans ?_
    rw [← Finset.mul_sum,mul_assoc,div_mul_eq_mul_div]
    conv_rhs => rw [← mul_one (exp _)]
    gcongr
    · linarith
    · rw [div_le_iff₀ hs']; linarith
  · intro i
    refine (hco i).trans ?_
    gcongr; linarith

def shiftAtt (s : ℝ) (i : ι) := 96/s * ‖x i ()‖

lemma co_est (p : ι → Packet) {s : ℝ} (hs : 0 < s)
    (hc : ∀ i, (p i).comass ≤ exp (-(3*s)) * (16/s) * ‖x i ()‖) :
    let N := ⌈exp (3*s)⌉₊
    shiftAtt x (3/2*s) + (N:ℝ) • (fun i => (p i).comass) ≤ shiftAtt x s ∧
      exp (4*(3/2*s)) * (∑ i, (p i).comass) / N ≤ 16*b/s := by
  intro N
  have h₁ : exp (3*s) ≤ (N:ℝ) := Nat.le_ceil _
  have h₂ : (N:ℝ) ≤ 2 * exp (3*s) :=
    (Nat.ceil_lt_add_one (exp_pos _).le).le.trans
      (by linarith [Real.add_one_le_exp (3*s)])
  have hb : 0 ≤ b := (Finset.sum_nonneg fun _ _ => norm_nonneg _).trans hx
  constructor
  · intro i
    simp only [Pi.add_apply, shiftAtt, Pi.smul_apply, smul_eq_mul]
    refine (add_le_add le_rfl (mul_le_mul h₂ (hc i) (p i).comass_nonneg (by positivity))).trans ?_
    apply le_of_eq
    rw [Real.exp_neg]
    field_simp
    ring
  · rw [div_le_iff₀ ((exp_pos _).trans_le h₁)]
    calc
      _ ≤ exp (4*(3/2*s)) * (exp (-(3*s)) * (16/s) * b) := by
        apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
        refine (Finset.sum_le_sum fun i _ => hc i).trans ?_
        rw [← Finset.mul_sum]
        gcongr
      _ = 16*b/s * exp (3*s) := by
        rw [← mul_assoc, ← mul_assoc, ← exp_add, show 4*(3/2*s)+-(3*s) = 3*s from by ring]
        ring
      _ ≤ _ := by gcongr

def K (b : ℝ) := exp 1 * exp 1 * (S.C * (8*b)^2 + S.C * (8*b)^2 + 16*b)

def test (D : HMat ι) (s : ℝ) :=
  S.loss B (D + wdiag a (shiftAtt x s)) x (exp (4*s))

lemma step (D : HMat ι) {s : ℝ} (hs : 1 < s) (hsb : 96*b ≤ s) :
    S.test B x D (3/2*s) - S.test B x D s ≤ budget (widths a D) * (S.K b / s) := by
  have hs' : 0 < s := by linarith
  obtain ⟨p,hc,hm,hco,hp⟩ := S.wave_list x hx hs hsb (-8*s) (-7*s) le_rfl
    (by linarith) (by ring)
  obtain ⟨p',hc',hm',hco',hp'⟩ := S.wave_list x hx hs hsb (-7*s) (-6*s)
    (by linarith) le_rfl (by ring)
  have hd i : Disjoint ((p i).profile G).support ((p' i).profile G).support :=
    Set.disjoint_left.mpr fun _ h h' => (hp i h).2.not_gt (hp' i h').1
  have hn : 0 < ⌈exp (3*s)⌉₊ := by positivity
  have hT : exp (4*s) ≤ exp (4*(3/2*s)) := by gcongr; linarith
  refine (S.center_tel B p p' hd (exp_pos _).le hT hm hm' hn D x
    (co_est x hx p' hs' hco').1).trans ?_
  rw [budget_add]
  have hV := budget_pos (widths a D)
  refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hc hc')
    (co_est x hx p hs' hco).2) (by positivity)).trans ?_
  have hb : 0 ≤ b := (Finset.sum_nonneg fun _ _ => norm_nonneg _).trans hx
  have hC := S.C_nonneg
  have hsh : (∑ i, shiftAtt x s i) ≤ 1 := by
    unfold shiftAtt
    rw [← Finset.mul_sum, div_mul_eq_mul_div, div_le_iff₀ hs']; linarith
  unfold K
  rw [← add_div, ← add_div, mul_div_assoc (exp 1 * _), ← mul_assoc,
    ← mul_assoc (budget _)]
  gcongr

lemma iteration (D : HMat ι) {s : ℝ} (hs : 1 < s) (hsb : 96*b ≤ s) :
    S.rate B D x ≤ S.test B x D s + (3 * S.K b / s) * budget (widths a D) := by
  let r (n : ℕ) := (3/2)^n * s
  have hs' : 0 < s := by linarith
  have hr n : s ≤ r n := le_mul_of_one_le_left hs'.le (one_le_pow₀ (by norm_num))
  have hseq : Antitone (fun n =>
      S.test B x D (r n) + (3 * S.K b / r n) * budget (widths a D)) := by
    apply antitone_nat_of_succ_le; intro n
    rw [show r (n+1) = 3/2 * r n from by unfold r; ring,
        show 3*S.K b / (3/2 * r n) = 2 * (S.K b / r n) from by
          rw [← div_div]; ring,
        mul_div_assoc 3]
    linarith only [S.step B x hx D (hs.trans_le (hr n)) (hsb.trans (hr n))]
  have ht : Tendsto r atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).atTop_mul_const hs'
  apply le_of_tendsto' ((S.loss_limit B D x).comp (tendsto_exp_atTop.comp
    (ht.const_mul_atTop (show (0:ℝ) < 4 by norm_num))))
  intro n
  have hm := hseq (Nat.zero_le n)
  dsimp only at hm
  rw [show r 0 = s from by simp [r]] at hm
  have hnr := hs'.trans_le (hr n)
  have hsh : 0 ≤ shiftAtt x (r n) := fun i => by
    change 0 ≤ 96 / r n * ‖x i ()‖
    positivity
  have hK : 0 ≤ S.K b := by
    have hb : 0 ≤ b := (Finset.sum_nonneg fun _ _ => norm_nonneg _).trans hx
    have := S.C_nonneg; unfold K; positivity
  refine le_trans (le_add_of_le_of_nonneg ?_ (mul_nonneg (by positivity) (budget_nonneg _))) hm
  simpa [test] using S.loss_width B D x hsh (exp_pos (4*r n)).le

omit hx

lemma attainment (b : ℝ) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∃ t : ℝ, 0 < t ∧ ∀ {ι : Type} [Fintype ι]
      (B : Edges ι Packet) (D) (x : QCol ι), (∑ i, ‖x i ()‖) ≤ b →
      S.rate B D x ≤
        S.loss B (D + δ • HMat.diag (fun i => ‖x i ()‖)) x t +
        η * budget (widths a D) := by
  have ha : (0:ℝ) < a := by exact_mod_cast S.pos
  obtain ⟨s, hs, hsb, h₁, h₂⟩ : ∃ s : ℝ, 1 < s ∧ 96*b ≤ s ∧ 96/s < δ*a ∧ 3*S.K b/s < η :=
    ((eventually_gt_atTop _).and ((eventually_ge_atTop _).and
      (((tendsto_const_nhds.div_atTop tendsto_id).eventually_lt_const
          (mul_pos hδ ha)).and
       ((tendsto_const_nhds.div_atTop tendsto_id).eventually_lt_const hη)))).exists
  refine ⟨exp (4*s),exp_pos _, ?_⟩
  intro ι _ B D x hx
  refine (S.iteration B x hx D hs hsb).trans (add_le_add ?_
    (mul_le_mul_of_nonneg_right h₂.le (budget_nonneg _)))
  have he : HMat.diag (fun i => ‖x i ()‖) = wdiag a (fun i => a * ‖x i ()‖) := by
    unfold wdiag
    simp [mul_div_cancel_left₀ _ ha.ne']
  rw [he, ← wdiag_smul]
  refine S.loss_width B D x (fun i => ?_) (exp_pos _).le
  simp only [Pi.smul_apply, smul_eq_mul, shiftAtt, ← mul_assoc]
  gcongr

end Conjectures.Bsd.SpineP677.C09.Raw.Sky

/- C09/Center/CenterLaw -/
namespace Conjectures.Bsd.SpineP677.C09.Raw.Sky
open Filter
open scoped Topology

variable {G : QGroup} {a : ℕ}

/-- Centered loss as probe width increases. -/
class LossLaw (S : Sky G a) : Prop extends MiddleLaw S where
  /-- Iterated centering. -/
  tendsto_center_add {ι α : Type} [Finite ι] (B : Edges ι Packet)
      {l : Filter α} {r A} {D : HMat ι} {f : α → HMat ι} {D'}
      (h : Centering a l r A 0 D) (hf : Tendsto f l (𝓝 D')) :
    Tendsto (fun n => S.center (B + A n) (f n)) l (𝓝 (S.center B (D' + D)))
  loss_nonneg {ι : Type} [Finite ι] (B : Edges ι Packet) (D) (x : QCol ι)
      {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ S.loss B D x t
  loss_mono_width {ι : Type} [Finite ι] (B : Edges ι Packet) (D) (x : QCol ι)
      {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    S.loss B D x s ≤ S.loss B D x t
  rate_nonneg {ι : Type} [Finite ι] (B : Edges ι Packet) (D) (x : QCol ι) :
    0 ≤ S.rate B D x
  loss_le_rate {ι : Type} [Finite ι] (B : Edges ι Packet) (D) (x : QCol ι)
      {t : ℝ} (ht : 0 ≤ t) :
    S.loss B D x t ≤ S.rate B D x
  tendsto_loss {ι : Type} [Finite ι] (B : Edges ι Packet) (D) (x : QCol ι) :
    Tendsto (S.loss B D x) atTop (𝓝 (S.rate B D x))
  rate_le_loss_add (b : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ t : ℝ, 0 < t ∧ ∀ {ι : Type} [Fintype ι]
      (B : Edges ι Packet) (D) (x : QCol ι), (∑ i, ‖x i ()‖) ≤ b →
      S.rate B D x ≤
        S.loss B (D + η • HMat.diag (fun i => ‖x i ()‖)) x t +
        η * budget (widths a D)

export LossLaw (tendsto_center_add loss_nonneg loss_mono_width rate_nonneg
  loss_le_rate tendsto_loss rate_le_loss_add)

end Conjectures.Bsd.SpineP677.C09.Raw.Sky

/- C09/Center/Moving -/
namespace Conjectures.Bsd.SpineP677.C09.Raw.Sky

open Filter
open scoped Topology

variable {ι α : Type} {G : QGroup} {a : ℕ}
variable (S : Sky G a)

theorem solveLoss [S.MiddleLaw] : S.LossLaw where
  tendsto_center_add B _ _ _ _ _ _ h hf := by simpa using S.iterCenter B h hf
  loss_nonneg B D x := S.loss_nonneg' B D x
  loss_mono_width B D x _ _ _ h := S.loss_monotone B D x h
  rate_nonneg B D x :=
    (S.loss_nonneg' B D x le_rfl).trans (S.loss_le' B D x le_rfl)
  loss_le_rate B D x := S.loss_le' B D x
  tendsto_loss B D x := S.loss_limit B D x
  rate_le_loss_add b _ hη := S.attainment b hη hη

end Conjectures.Bsd.SpineP677.C09.Raw.Sky

end
