import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.GraphTransfer
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.OrderSupport
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.LocalWave
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.SievePrelim
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.MarkTheory
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.Separation
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.WordLengths
-- SPDX-License-Identifier: Apache-2.0
-- Integral quartic development for radicand 5. Reuses the Goldbach mini-fleet
-- mixed-signature ports for radicands 2 and 3 under Apache-2.0, based on
-- dhw1225's cubic-81 and cubic-169 proofs (2e79e8c715 and 908d16d379).
-- Shares the quartic-two coordinate and analysis setup from the Goldbach mini-fleet (Apache-2.0).
-- Adapted from dhw1225, AntoCubicCosTwoPiNineAllspaceUniversalConjecture (2e79e8c715).

section

/-!
Mixed translates, with no symmetry assumption on the finite displacement pool.
-/

open Finset
open scoped Classical ComplexConjugate BigOperators
noncomputable section
namespace Quartic5.Overlap

open Edge Balance Twist
variable {N : ℕ} [NeZero N]

def row (N : ℕ) (Q : Finset Quad) (v : Quad) : ℝ :=
  ∑ y ∈ Q, if reduce N (v-y) = 0 then (1:ℝ) else 0

def pairs (N : ℕ) (P Q : Finset Quad) (d : Quad) : ℝ :=
  ∑ x ∈ P, row N Q (x+d)

lemma directed (P Q : Finset Quad) (d : Quad) :
    (𝔼 ξ : Freq N, term (ξ (reduce N d)) (wave P ξ) (wave Q ξ)) = pairs N P Q d := by
  have hp (ξ : Freq N) (x y : Quad) :
      ξ (reduce N d) * ξ (reduce N x) * conj (ξ (reduce N y)) =
        ξ (reduce N (x+d-y)) := by
    rw [map_sub,map_add,AddChar.map_sub_eq_div,AddChar.map_add_eq_mul,
      div_eq_mul_inv,AddChar.inv_apply_eq_conj]
    ring
  unfold term wave pairs row
  rw [← Complex.re_expect]
  simp_rw [map_sum]
  have hsum (ξ : Freq N) : ξ (reduce N d) * (∑ x ∈ P, ξ (reduce N x)) =
      ∑ x ∈ P, ξ (reduce N d) * ξ (reduce N x) := mul_sum _ _ _
  simp_rw [hsum, sum_mul, mul_sum,hp]
  rw [expect_sum_comm,Complex.re_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [expect_sum_comm,Complex.re_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [AddChar.expect_apply_eq_ite]
  split <;> simp

def blend (P Q : Finset Quad) (c : ℝ) (ξ : Freq N) : ℝ :=
  2 * pair (wave P ξ) (c * wave Q ξ) - ‖(c:ℂ) * wave Q ξ‖ ^ 2

lemma blend_re (z f j : ℂ) (c : ℝ) :
    z.re * (2 * pair f (c*j) - ‖(c:ℂ) * j‖ ^ 2) =
      c * (term z f j + term (conj z) f j) - c^2 * (z.re * ‖j‖^2) := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  simp only [pair,term,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.conj_re,Complex.conj_im]
  ring

lemma mixed_shift (P Q : Finset Quad) (d : Quad) (c : ℝ) :
    (𝔼 ξ : Freq N, (ξ (reduce N d)).re * blend P Q c ξ) =
      c * (pairs N P Q d + pairs N P Q (-d)) - c^2 * pairs N Q Q d := by
  have hp (ξ : Freq N) : conj (ξ (reduce N d)) = ξ (reduce N (-d)) := by
    rw [map_neg,AddChar.map_neg_eq_inv,AddChar.inv_apply_eq_conj]
  simp_rw [blend,blend_re,hp,expect_sub_distrib,← mul_expect,expect_add_distrib,
    directed,correlation]
  rfl

theorem main_eq (P Q U : Finset Quad) (z : Quad) (c : ℝ) :
    main (symbol z U : Freq N → ℝ) (wave P) (fun ξ => c * wave Q ξ) =
      𝔼 u ∈ U, (c * (pairs N P Q (prod u z) + pairs N P Q (-prod u z)) -
        c^2 * pairs N Q Q (prod u z)) := by
  unfold main symbol
  simp_rw [expect_mul]
  rw [expect_comm]
  exact expect_congr rfl fun u _ => mixed_shift P Q (prod u z) c

lemma scaled_energy (c : ℝ) (P : Finset Quad) {B : ℝ}
    (hp : ∀ x ∈ P, ‖x‖ ≤ B) (hn : 2*B < (N:ℝ)) :
    energy (fun ξ : Freq N => c * wave P ξ) = c^2 * P.card := by
  simp only [energy,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,← mul_expect]
  rw [parseval hp hn]

omit [NeZero N] in
lemma row_ge {Q : Finset Quad} {x : Quad} (hx : x ∈ Q) : 1 ≤ row N Q x := by
  refine le_trans ?_ (single_le_sum (f := fun y => if reduce N (x-y)=0 then (1:ℝ) else 0)
    (fun _ _ => by split <;> norm_num) hx)
  simp

lemma row_nonneg (N : ℕ) (Q : Finset Quad) (x : Quad) : 0 ≤ row N Q x :=
  sum_nonneg fun _ _ => by split <;> norm_num

omit [NeZero N] in
lemma small_grid {Q : Finset Quad} {B : ℝ}
    (hq : ∀ x ∈ Q, ‖x‖ ≤ B) (hn : 2*B < (N:ℝ)) : Set.InjOn (reduce N) ↑Q := by
  intro x hx y hy he
  apply sub_eq_zero.mp
  exact small_eq_zero (N:=N) ((norm_sub_le _ _).trans_lt (by linarith [hq x hx,hq y hy]))
    (by rw [map_sub,he,sub_self])

omit [NeZero N] in
lemma row_le {Q : Finset Quad} (hi : Set.InjOn (reduce N) ↑Q) (x : Quad) :
    row N Q x ≤ 1 := by
  by_cases h : ∃ y ∈ Q, reduce N x = reduce N y
  · obtain ⟨y,hy,he⟩ := h
    rw [row,sum_eq_single_of_mem y hy]
    · split <;> norm_num
    · intro v hv hvy
      apply ite_eq_right
      rw [map_sub,sub_eq_zero,he]
      exact fun h' => hvy (hi hv hy h'.symm)
  · push Not at h
    rw [row,sum_eq_zero]
    · exact zero_le_one
    · intro v hv
      apply ite_eq_right
      rw [map_sub,sub_eq_zero]
      exact h v hv

omit [NeZero N] in
lemma row_eq {Q : Finset Quad} (hi : Set.InjOn (reduce N) ↑Q) {x : Quad} (hx : x ∈ Q) :
    row N Q x = 1 := le_antisymm (row_le hi _) (row_ge hx)

theorem mixed_box (P Q : Finset Quad) (c : ℝ) (h : P ⊆ Q)
    (hi : Set.InjOn (reduce N) ↑Q) :
    mixed (wave P) (fun ξ : Freq N => c * wave Q ξ) = c * P.card := by
  have he (ξ : Freq N) : pair (wave P ξ) (c*wave Q ξ) =
      c * term (ξ (reduce N 0)) (wave P ξ) (wave Q ξ) := by
    rw [pair, term, map_mul, Complex.conj_ofReal, map_zero, AddChar.map_zero_eq_one, one_mul,
      mul_left_comm, Complex.re_ofReal_mul]
  simp_rw [mixed,he,← mul_expect,directed,pairs,add_zero]
  rw [sum_congr rfl (g:=fun _ => (1:ℝ)) (fun x hx => row_eq hi (h hx))]
  simp

end Quartic5.Overlap

end
end

section

/-!
Counting the admissible residue transitions in a translate.
-/

open Finset
open scoped Classical ComplexConjugate BigOperators
noncomputable section
namespace Quartic5.Overlap

open Edge Cell
variable {N : ℕ} [NeZero N] {X : Type*} [AddCommGroup X] [DecidableEq X]
    {H : Type*} [Fintype H]

def accept (S : Finset X) (d : X) := S.filter fun x => x+d ∈ S

def arcs (S : Finset X) (d : X) : ℝ := (accept S d).card

lemma arcs_neg (S : Finset X) (d : X) : arcs S (-d) = arcs S d := by
  unfold arcs
  congr 1
  refine card_bij' (fun x _ => x-d) (fun y _ => y+d) ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨ha,hb⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨by simpa only [sub_eq_add_neg] using hb, by simpa⟩
  · intro x hx
    obtain ⟨ha,hb⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hb,by simpa⟩
  · intro _ _; simp
  · intro _ _; simp

lemma degree_arcs (S : Finset X) (u : H → X) : Net.degree S u = 𝔼 h, arcs S (u h) := by
  rw [Net.degree,expect_eq_sum_div_card,card_univ]
  congr 1
  have hl : ((Net.edges S u).card:ℝ) = ∑ _ ∈ Net.edges S u, (1:ℝ) := by simp
  have hr (i : H) : arcs S (u i) = ∑ _ ∈ accept S (u i), (1:ℝ) := by simp [arcs]
  simp only [hl,hr]
  rw [Net.edges,sum_filter,sum_product,sum_comm]
  simp only [accept,sum_filter]

omit [NeZero N] in
lemma pairs_ge (r : Quad →+ X) (S : Finset X) (P Q : Finset Quad) (d : Quad)
    (hp : ∀ y ∈ P, r y ∈ S) (hq : ∀ y ∈ P, r y + r d ∈ S → y+d ∈ Q) :
    (∑ x ∈ accept S (r d), ((part r P x).card:ℝ)) ≤ pairs N P Q d := by
  rw [pairs,← sum_fiberwise_of_maps_to hp,accept,sum_filter]
  refine sum_le_sum fun x hx => ?_
  split
  · rename_i h
    have h₁ (y) (hy : y ∈ part r P x) : 1 ≤ row N Q (y+d) := by
      obtain ⟨hy₁,hy₂⟩ := mem_filter.mp hy
      exact row_ge (hq y hy₁ (by rwa [hy₂]))
    simpa [part] using (sum_le_sum (s := part r P x) h₁)
  · exact sum_nonneg fun _ _ => row_nonneg _ _ _

omit [NeZero N] [DecidableEq X] in
lemma row_dead (π : Grid N →+ X) (S : Finset X) (Q : Finset Quad) (x d : Quad)
    (hq : ∀ y ∈ Q, π (reduce N y) ∈ S)
    (hu : π (reduce N x) + π (reduce N d) ∉ S) :
    row N Q (x+d) = 0 := by
  refine sum_eq_zero fun y hy => ite_eq_right ?_
  intro he
  have he' := congrArg π he
  rw [map_sub,map_add,map_sub,map_add,map_zero,sub_eq_zero] at he'
  exact hu (he' ▸ hq y hy)

omit [NeZero N] in
lemma pairs_le (π : Grid N →+ X) (S : Finset X) (Q : Finset Quad) (d : Quad)
    (hq : ∀ y ∈ Q, π (reduce N y) ∈ S) (hi : Set.InjOn (reduce N) ↑Q) :
    pairs N Q Q d ≤
      ∑ x ∈ accept S (π (reduce N d)), ((part (π.comp (reduce N)) Q x).card:ℝ) := by
  rw [pairs,← sum_fiberwise_of_maps_to hq,accept,sum_filter]
  refine sum_le_sum fun x hx => ?_
  split
  · have h₀ (y) (_ : y ∈ part (π.comp (reduce N)) Q x) : row N Q (y+d) ≤ 1 := row_le hi _
    simpa [part] using (sum_le_sum (s := part (π.comp (reduce N)) Q x) h₀)
  · rename_i h
    refine le_of_eq (sum_eq_zero fun y hy => row_dead π S Q y d hq ?_)
    rwa [(mem_filter.mp hy).2]

omit [NeZero N] in
lemma lower (π : Grid N →+ X) (S : Finset X) (P Q : Finset Quad) (d : Quad)
    {c l : ℝ} (hc : 0 ≤ c)
    (hp : ∀ y ∈ P, π (reduce N y) ∈ S)
    (hq : ∀ y ∈ P, π (reduce N y) + π (reduce N d) ∈ S → y+d ∈ Q)
    (hl : ∀ x ∈ S, l ≤ c * (part (π.comp (reduce N)) P x).card) :
    arcs S (π (reduce N d)) * l ≤ c * pairs N P Q d := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pairs_ge (π.comp (reduce N)) S P Q d hp hq) hc)
  rw [mul_sum,arcs,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun x hx => hl x (mem_filter.mp hx).1

omit [NeZero N] in
lemma upper (π : Grid N →+ X) (S : Finset X) (Q : Finset Quad) (d : Quad)
    {c l : ℝ} (hc : 0 ≤ c) (hq : ∀ y ∈ Q, π (reduce N y) ∈ S)
    (hi : Set.InjOn (reduce N) ↑Q)
    (hl : ∀ x ∈ S, c * (part (π.comp (reduce N)) Q x).card ≤ l) :
    c * pairs N Q Q d ≤ arcs S (π (reduce N d)) * l := by
  refine (mul_le_mul_of_nonneg_left (pairs_le π S Q d hq hi) hc).trans ?_
  rw [mul_sum,arcs,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun x hx => hl x (mem_filter.mp hx).1

end Quartic5.Overlap

end
end

section

/-!
Exact main term bounds using a slightly enlarged box for the constant function.
-/

open Finset
open scoped Classical ComplexConjugate BigOperators
noncomputable section
namespace Quartic5.Overlap

open Cell Net Edge Balance

variable {H : Type*} [Fintype H]

lemma unit_arcs {R : Type*} [CommRing R] [Fintype R] [DecidableEq R] (a : R) (v : Rˣ) :
    arcs (univ.filter IsUnit) (a*v) = arcs (univ.filter IsUnit) a := by
  let S := univ.filter (IsUnit : R → Prop)
  have h (w : Rˣ) (x d : R) (hx : x ∈ accept S d) :
      x * w ∈ accept S (d * w) := by
    simp only [S,accept,mem_filter,mem_univ,true_and] at *
    exact ⟨hx.1.mul w.isUnit, by rw [← add_mul]; exact hx.2.mul w.isUnit⟩
  symm
  unfold arcs
  congr 1
  refine card_bij' (fun x _ => x*v) (fun x _ => x*(v⁻¹:Rˣ)) (fun x hx => h v x a hx)
    ?_ (by intros; simp [mul_assoc]) (by intros; simp [mul_assoc])
  intro x hx
  simpa [mul_assoc] using h v⁻¹ x (a*v) hx

lemma unit_degree {R : Type*} [CommRing R] [Fintype R] [DecidableEq R] [Nonempty H]
    (a : R) (v : H → Rˣ) (h : H) :
    arcs (univ.filter IsUnit) (a*(v h)) =
      degree (univ.filter IsUnit) (fun y => a*(v y)) := by
  rw [degree_arcs]
  simp only [unit_arcs,expect_const univ_nonempty]

variable {N : ℕ} [NeZero N] {X : Type*} [AddCommGroup X] [DecidableEq X]
    {S : Finset X} {u : H → X} {s : Trial X H N}

theorem main_lower (hs : s.Valid S u) (hu : s.U.Nonempty)
    (hf : ∀ h, arcs S (u h) = degree S u)
    (hc : 0 ≤ s.c) (hi : Set.InjOn (reduce N) ↑s.J)
    (hk : ∀ y ∈ s.P, ∀ v ∈ s.U, ∀ d : Quad, (d=prod v s.z ∨ d = -(prod v s.z)) →
      s.r y + s.r d ∈ S → y+d ∈ s.J)
    {a C : ℝ}
    (hP : ∀ x ∈ S, (1-a/3)*C ≤ s.c * (part s.r s.P x).card)
    (hJ : ∀ x ∈ S, s.c^2 * (part s.r s.J x).card ≤ (1+a/3)*C) :
    (1-a) * (degree S u*C) ≤ main s.m s.f s.j := by
  unfold Trial.m Trial.f Trial.j
  rw [main_eq]
  apply le_expect hu
  intro v hv
  let d := prod v s.z
  have hd : arcs S (s.π (reduce N d)) = degree S u := by rw [hs.step v hv,hf]
  have hp := lower (N:=N) s.π S s.P s.J d hc hs.p
    (fun y hy => hk y hy v hv d (Or.inl rfl)) hP
  have hm := lower (N:=N) s.π S s.P s.J (-d) hc hs.p
    (fun y hy => hk y hy v hv (-d) (Or.inr rfl)) hP
  have hj := upper (N:=N) s.π S s.J d (sq_nonneg s.c) hs.j hi hJ
  rw [hd] at hp hj
  rw [map_neg,map_neg,arcs_neg,hd] at hm
  change _ ≤ s.c * (pairs N s.P s.J d + pairs N s.P s.J (-d)) - s.c^2 * pairs N s.J s.J d
  linarith only [hp,hm,hj]

end Quartic5.Overlap

end
end

section

/-!
Control of the missing mass of the constant box by translates of a common inner box.
-/

open Finset
open scoped Classical ComplexConjugate BigOperators
noncomputable section
namespace Quartic5.Overlap

open Edge Cell Balance Net

variable {N : ℕ} [NeZero N] {H : Type*}

omit [NeZero N] in
lemma inside {P Q : Finset Quad} (hp : P ⊆ Q) {d : Quad}
    (h : ∀ y ∈ P, y+d ∈ Q) : (P.card:ℝ) ≤ pairs N Q Q d := by
  rw [pairs]
  have he : (P.card:ℝ) = ∑ _ ∈ P, (1:ℝ) := by simp
  rw [he]
  exact (sum_le_sum (fun y hy => row_ge (N:=N) (h y hy))).trans
    (sum_le_sum_of_subset_of_nonneg hp (fun _ _ _ => row_nonneg _ _ _))

lemma anchor_support (z : Quad) (label : Quad → H) (lift : H → Quad)
    {U P Q : Finset Quad} (hu : U.Nonempty) (hp : P ⊆ Q)
    (h : ∀ v ∈ U, ∀ y ∈ P, y + liftDiff z label lift v ∈ Q) (c : ℝ) :
    c^2 * P.card ≤ charge (anchor z label U lift) (fun ξ : Freq N => c * wave Q ξ) := by
  simp only [charge,anchor,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,
    mul_left_comm _ (c^2),← mul_expect]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  simp_rw [expect_mul]
  rw [expect_comm]
  refine le_expect hu fun v hv => ?_
  rw [correlation]
  exact inside hp (h v hv)

lemma leakage (z : Quad) (label : Quad → H) (lift : H → Quad)
    {U P Q : Finset Quad} (hu : U.Nonempty) (hp : P ⊆ Q)
    (h : ∀ v ∈ U, ∀ y ∈ P, y + liftDiff z label lift v ∈ Q) (c : ℝ)
    {B : ℝ} (hq : ∀ x ∈ Q, ‖x‖ ≤ B) (hn : 2*B < (N:ℝ))
    (w : Freq N → ℝ) (hw : ∀ ξ, w ξ ≤ 2 * (1-anchor z label U lift ξ)) :
    charge w (fun ξ => c * wave Q ξ) ≤ 2*c^2 * ((Q.card:ℝ)-P.card) := by
  let j := fun ξ : Freq N => (c:ℂ) * wave Q ξ
  have ha := anchor_support (N:=N) z label lift hu hp h c
  have he := scaled_energy c Q hq hn
  calc
    _ ≤ 𝔼 ξ, 2 * (‖j ξ‖^2 - anchor z label U lift ξ * ‖j ξ‖^2) := by
      refine expect_le_expect fun ξ _ => ?_
      exact (mul_le_mul_of_nonneg_right (hw ξ) (sq_nonneg ‖j ξ‖)).trans (le_of_eq (by ring))
    _ = 2 * (energy j - charge (anchor z label U lift) j) := by
      rw [← mul_expect, expect_sub_distrib]
      rfl
    _ ≤ _ := by unfold j; linarith only [he,ha]

variable {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype H] [DecidableEq H]

def inner (s : Trial X H N) (lift : H → Quad) (x : X) (W : Finset Quad) :=
  W ⊆ part s.r s.J x ∧
    ∀ v ∈ s.U, ∀ y ∈ W, y + liftDiff s.z s.label lift v ∈ part s.r s.J x

omit [Fintype H] [DecidableEq H] in
theorem leak_one (s : Trial X H N) (lift : H → Quad) {x : X} {W : Finset Quad}
    (hu : s.U.Nonempty) (hw : inner s lift x W) {B : ℝ} (hq : ∀ y ∈ s.J, ‖y‖ ≤ B)
    (hn : 2*B < (N:ℝ)) (w : Freq N → ℝ)
    (hd : ∀ ξ, w ξ ≤ 2 * (1-anchor s.z s.label s.U lift ξ)) :
    charge w (s.JX x) ≤ 2*s.c^2 * (((part s.r s.J x).card:ℝ)-W.card) :=
  leakage s.z s.label lift hu hw.1 hw.2 s.c (fun _ hy => hq _ (mem_filter.mp hy).1) hn w hd

variable [Nonempty H]

theorem leak_out (s : Trial X H N) (lift : H → Quad) {x : X} {W : Finset Quad}
    (hu : s.U.Nonempty) (hw : inner s lift x W) {B δ : ℝ} (hq : ∀ y ∈ s.J, ‖y‖ ≤ B)
    (hn : 2*B < (N:ℝ)) (hd : δ ≤ 1/2) :
    charge (1-s.a δ) (s.JX x) ≤ 2*s.c^2 * (((part s.r s.J x).card:ℝ)-W.card) :=
  leak_one s lift hu hw hq hn _ fun ξ =>
    (gate_loss (anchor_le _ _ _ _ ξ hu) hd (min_le_left _ _) le_rfl).1

omit [AddCommGroup X] [DecidableEq X] [Fintype H] [Nonempty H] in
lemma packet_anchor (z : Quad) (q : Quad → H) (U : Finset Quad)
    (l : H → Quad) (j : H) (ξ : Freq N) :
    anchor z q (packet q U j) l ξ ≤ ‖coeff z q U ξ j‖ := by
  have he : anchor z q (packet q U j) l ξ =
      (coeff z q U ξ j * (ξ (reduce N (l j)))⁻¹).re := by
    unfold anchor coeff liftDiff
    rw [expect_mul,Complex.re_expect]
    refine expect_congr rfl fun v hv => ?_
    rw [show q v = j from (mem_filter.mp hv).2,map_sub,AddChar.map_sub_eq_div,div_eq_mul_inv]
  rw [he]
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul,norm_inv,AddChar.norm_apply,inv_one,mul_one]

omit [AddCommGroup X] [DecidableEq X] [Fintype H] [Nonempty H] in
lemma leak_pair (z : Quad) (q : Quad → H) (l : H → Quad) (j : H)
    {U P Q : Finset Quad} (hj : (packet q U j).Nonempty) (hp : P ⊆ Q)
    (h : ∀ v ∈ U, ∀ y ∈ P, y + liftDiff z q l v ∈ Q) (c : ℝ)
    {B : ℝ} (hq : ∀ x ∈ Q, ‖x‖ ≤ B) (hn : 2*B < (N:ℝ))
    (w : Freq N → ℝ)
    (hw : ∀ ξ, w ξ ≤ 2*(1-anchor z q U l ξ) + 2*(1-‖coeff z q U ξ j‖)) :
    charge w (fun ξ => c * wave Q ξ) ≤ 4*c^2 * ((Q.card:ℝ)-P.card) := by
  let A : Freq N → ℝ := fun ξ => 2*(1-anchor z q U l ξ)
  let D : Freq N → ℝ := fun ξ => 2*(1-‖coeff z q U ξ j‖)
  let J : Freq N → ℂ := fun ξ => c * wave Q ξ
  have hsub : packet q U j ⊆ U := filter_subset _ _
  have hA : charge A J ≤ _ :=
    leakage z q l (hj.mono hsub) hp h c hq hn A fun _ => le_rfl
  have hD : charge D J ≤ _ :=
    leakage z q l hj hp (fun v hv => h v (hsub hv)) c hq hn D fun ξ =>
      mul_le_mul_of_nonneg_left (sub_le_sub_left (packet_anchor z q U l j ξ) 1) (by norm_num)
  have hsum : charge w J ≤ charge A J + charge D J := by
    unfold charge
    rw [← expect_add_distrib]
    refine expect_le_expect fun ξ _ => ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (hw ξ) (sq_nonneg _)
  change charge w J ≤ _
  linarith only [hA,hD,hsum]

variable {H : Type} [CommGroup H] [Fintype H] [DecidableEq H]
    {S : Finset X} {u : H → X}
open Net.Packing

omit [AddCommGroup X] [DecidableEq X] [CommGroup H] in
lemma cap_coeff {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1/2) (z : Quad) (q : Quad → H)
    (U : Finset Quad) (j : H) (hj : |ratio q U j-1| < a) (ξ : Freq N) :
    ‖coeff z q U ξ j‖ ≤ cap a j (adjusted z q U ξ) := by
  refine le_min (coeff_bound _ _ _ _ _) ?_
  rw [adjusted,norm_mul,Complex.norm_real,Real.norm_eq_abs,← mul_assoc]
  have hl : 1 ≤ (1+2*a)*|ratio q U j| := by
    have he : 1-a ≤ |ratio q U j| := by
      linarith only [(abs_lt.mp hj).1,le_abs_self (ratio q U j)]
    nlinarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ 1+2*a by positivity),
      mul_le_mul_of_nonneg_left ha' ha.le]
  exact le_mul_of_one_le_left (norm_nonneg _) hl

theorem leak_miss (s : Trial X H N) (l : H → Quad) (i : Post X H) {W : Finset Quad}
    (hu : s.U.Nonempty) (hw : inner s l (owner u i) W)
    {B δ a : ℝ} (hq : ∀ y ∈ s.J, ‖y‖ ≤ B) (hn : 2*B < (N:ℝ)) (hd : δ ≤ 1/2)
    (ha : 0 < a) (ha' : a ≤ 1/2) (hj : (packet s.label s.U i.1.2).Nonempty)
    (hr : |ratio s.label s.U i.1.2 - 1| < a) :
    miss (atPost a δ s i) (s.JX (owner u i)) ≤
      4*s.c^2 * (((part s.r s.J (owner u i)).card:ℝ)-W.card) := by
  refine leak_pair s.z s.label l i.1.2 hj hw.1 hw.2 s.c
    (fun _ hy => hq _ (mem_filter.mp hy).1) hn (fun ξ => (1-atPost a δ s i ξ)^2) ?_
  intro ξ
  have hh := anchor_le s.z s.label s.U l ξ hu
  have h1 : anchor s.z s.label s.U l ξ ≤ 1 := hh.trans (min_le_left _ _)
  have h2 : anchor s.z s.label s.U l ξ ≤ rms (adjusted s.z s.label s.U ξ) := hh.trans (min_le_right _ _)
  have hk := cap_coeff ha ha' s.z s.label s.U i.1.2 hr ξ
  have h0 := norm_nonneg (coeff s.z s.label s.U ξ i.1.2)
  have h3 := coeff_bound s.z s.label s.U ξ i.1.2
  have h4 : cap a i.1.2 (adjusted s.z s.label s.U ξ) ≤ 1 := min_le_left _ _
  unfold atPost ticket Trial.b gate
  split
  · rw [one_mul]
    nlinarith only [h1,hk,h3,mul_nonneg (h0.trans hk) (sub_nonneg.mpr h4)]
  · rename_i h
    rw [zero_mul,sub_zero,one_pow]
    linarith only [h2,h3,hd,not_le.mp h]

end Quartic5.Overlap

end
end

section

/-!
Sufficient conditions in terms of counts of the prime sample and two surrounding boxes.
-/

open Finset
open scoped Classical ComplexConjugate BigOperators
noncomputable section
namespace Quartic5.Net

open Balance Cell Edge Overlap

variable {X Q : Type*} {H : Type} [AddCommGroup X] [DecidableEq X] [CommGroup H]
    [Fintype H] [DecidableEq H] {S : Finset X} {u : H → X} {q : Fejer.Expo →* H}
    {N : ℕ} [NeZero N] {s : Trial X H N} {a B C v Δ : ℝ}

structure Surround (s : Trial X H N) (S : Finset X) (B Δ : ℝ)
    (lift : H → Quad) (W : X → Finset Quad) : Prop where
  sub : s.P ⊆ s.J
  box : ∀ y ∈ s.J, ‖y‖ ≤ B
  grid : 2*B < (N:ℝ)
  trans : ∀ y ∈ s.P, ∀ g ∈ s.U, ∀ d : Quad,
    (d = prod g s.z ∨ d = -(prod g s.z)) → s.r y + s.r d ∈ S → y+d ∈ s.J
  center : ∀ x ∈ S, inner s lift x (W x)
  shell : ∀ x ∈ S, ((part s.r s.J x).card:ℝ) - (W x).card ≤ Δ

structure Counts (s : Trial X H N) (S : Finset X) (a C v Δ : ℝ) : Prop where
  density : ∀ x ∈ S, (1-a/3)*C ≤ s.c * (part s.r s.P x).card
  box : ∀ x ∈ S, s.c^2 * (part s.r s.J x).card ≤ (1+a/3)*C
  sample : ∀ x ∈ S, s.c^2 * (part s.r s.P x).card ≤ v*C
  loss : 2*(s.c^2+1) * Δ ≤ v*C
  nonneg : 0 ≤ Δ

variable {lift : H → Quad} {W : X → Finset Quad}

omit [CommGroup H] [Fintype H] [DecidableEq H] in
lemma energy_split (hs : s.Valid S u) (g : Surround s S B Δ lift W) :
    energy s.f = ∑ x ∈ S, ((part s.r s.P x).card:ℝ) := by
  have h (x : Quad) (hx : x ∈ s.P) : s.r x ∈ S := hs.p x hx
  unfold energy Trial.f
  rw [parseval (fun _ hy => g.box _ (g.sub hy)) g.grid]
  have e (x : X) : ((part s.r s.P x).card:ℝ) = ∑ y ∈ s.P with s.r y = x, (1:ℝ) := by
    simp [part]
  simp_rw [e]
  rw [sum_fiberwise_of_maps_to h]
  simp

omit [CommGroup H] [DecidableEq H] in
lemma whole_F (hs : s.Valid S u) (g : Surround s S B Δ lift W)
    (w : Counts s S a C v Δ) (hC : 0 < C) (hv : (S.card:ℝ)*v ≤ a*degree S u) :
    s.c^2 * energy s.f ≤ a * (degree S u*C) := by
  rw [energy_split hs g,mul_sum]
  refine (sum_le_sum w.sample).trans ?_
  rw [sum_const,nsmul_eq_mul,← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hv hC.le

omit [CommGroup H] [Fintype H] [DecidableEq H] [NeZero N] in
lemma miss_budget (w : Counts s S a C v Δ) (hc : 0 < s.c)
    {t D : ℝ} (ht : t ≤ 2*s.c^2 * D) (hd : D ≤ Δ) :
    (1+(s.c^2)⁻¹)*t ≤ v*C ∧ (s.c^2)⁻¹*t ≤ v*C := by
  have hu : t ≤ 2*s.c^2 * Δ := ht.trans (mul_le_mul_of_nonneg_left hd (by positivity))
  have h1 := mul_le_mul_of_nonneg_left hu (show 0 ≤ 1+(s.c^2)⁻¹ by positivity)
  have h2 := mul_le_mul_of_nonneg_left hu (show 0 ≤ (s.c^2)⁻¹ by positivity)
  have e : (s.c^2)⁻¹ * (2*s.c^2 * Δ) = 2*Δ := by field_simp
  rw [add_mul _ _ (2*s.c^2*Δ),one_mul,e] at h1
  rw [e] at h2
  exact ⟨by linarith only [h1,w.loss],
    by linarith only [h2,w.loss,mul_nonneg (sq_nonneg s.c) w.nonneg]⟩

variable [Fintype X]

lemma whole_J (hs : s.Valid S u) (g : Surround s S B Δ lift W)
    (w : Counts s S a C v Δ) (hc : 0 < s.c) (hu : s.U.Nonempty)
    {δ : ℝ} (hd : δ ≤ 1/2) (hC : 0 < C) (hv : (S.card:ℝ)*v ≤ a*degree S u) :
    (1+(s.c^2)⁻¹) * charge (1-s.a δ) s.j ≤ a * (degree S u*C) := by
  rw [Trial.j_split hs,mul_sum]
  have hh (x : X) (hx : x ∈ S) : (1+(s.c^2)⁻¹)*charge (1-s.a δ) (s.JX x) ≤ v*C :=
    (miss_budget w hc (leak_out s lift hu (g.center x hx) g.box g.grid hd) (g.shell x hx)).1
  refine (sum_le_sum hh).trans ?_
  rw [sum_const,nsmul_eq_mul,← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hv hC.le

omit [AddCommGroup X] [DecidableEq X] [Fintype X] in
lemma tolerance (S : Finset X) {a D : ℝ} (ha : 0 < a) (hd : 0 < D) :
    ∃ v : ℝ, 0 < v ∧ v ≤ a ∧ (S.card:ℝ)*v ≤ a*D := by
  refine ⟨min a (a*D / (S.card+1)),by positivity,min_le_left _ _,?_⟩
  refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg _)).trans ?_
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [mul_pos ha hd]

end Quartic5.Net

end
end

section

/-!
A sufficient condition for a difference of two prime norms along the unit pool.
-/

open Finset
open scoped Classical ComplexConjugate BigOperators
noncomputable section
namespace Quartic5.Net.Packing

open Edge Balance Cell Overlap

variable {X : Type*} {H : Type} [AddCommGroup X] [DecidableEq X] [CommGroup H]
    [Fintype H] [DecidableEq H] [Fintype X] {S : Finset X} {u : H → X}
    {N : ℕ} [NeZero N] {s : Trial X H N} {a B C v Δ δ : ℝ}
    {lift : H → Quad} {W : X → Finset Quad}

theorem scored (hs : s.Valid S u)
    (g : Surround s S B Δ lift W) (w : Counts s S a C v Δ) (hc : 0 < s.c) (hu : s.U.Nonempty)
    (hv : (S.card:ℝ)*v ≤ a*degree S u) (hva : v ≤ a/3)
    (hd : δ ≤ 1/2) (hC : 0 < C) (ha : 0 < a) (ha' : a ≤ 1/2)
    (hp : 0 < degree S u)
    (harc : ∀ h, arcs S (u h) = degree S u)
    (hpos : ∀ j, (packet s.label s.U j).Nonempty)
    (hrat : ∀ j, |ratio s.label s.U j - 1| < a)
    (hlo : -a*(degree S u*C) ≤ charge ((1-s.a δ)*s.m) s.f)
    (hhi : ∀ i ∈ posts S u, charge (atPost a δ s i) (s.FX (owner u i)) ≤ (2-90*a)*C) :
    0 < score N s.P s.U s.z := by
  have hi := small_grid g.box g.grid
  have hh := main_lower hs hu harc hc.le hi g.trans w.density w.box
  have hcap (ξ : Freq N) (j : H) : ‖s.b ξ j‖ ≤ 1+a := by
    rw [Trial.b,adjusted,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    refine (mul_le_of_le_one_right (abs_nonneg _) (coeff_bound _ _ _ _ _)).trans ?_
    rw [abs_le]
    constructor <;> linarith only [ha,(abs_lt.mp (hrat j)).1,(abs_lt.mp (hrat j)).2]
  refine positive hs (sq_pos_of_pos hc) hC ha hp hcap hlo hh
    (whole_F hs g w hC hv) (whole_J hs g w hc hu hd hC hv) hhi ?_ ?_ ?_ ?_
  · intro x hx
    change energy (fun ξ : Freq N => (s.c:ℂ) * wave (part s.r s.J x) ξ) ≤ _
    rw [scaled_energy s.c (part s.r s.J x) (fun _ hy => g.box _ (mem_filter.mp hy).1) g.grid]
    exact (w.box x hx).trans (mul_le_mul_of_nonneg_right (by linarith only [ha]) hC.le)
  · intro x hx
    refine le_trans ?_ (mixed_box (part s.r s.P x) (part s.r s.J x) s.c ?_ ?_).ge
    · exact (mul_le_mul_of_nonneg_right (by linarith only [ha] : 1-a ≤ 1-a/3) hC.le).trans
        (w.density x hx)
    · exact filter_subset_filter _ g.sub
    · exact hi.mono (show (↑(part s.r s.J x) : Set Quad) ⊆ ↑s.J from
        fun y hy => (mem_filter.mp hy).1)
  · intro x hx
    change s.c^2 * (𝔼 ξ : Freq N, ‖wave (part s.r s.P x) ξ‖^2) ≤ _
    rw [parseval (P := part s.r s.P x) (fun _ hy => g.box _ (g.sub (mem_filter.mp hy).1)) g.grid]
    exact (w.sample x hx).trans (mul_le_mul_of_nonneg_right (show v ≤ a by linarith only [hva,ha]) hC.le)
  · intro i hi
    have hx := owner_mem hi
    have h := leak_miss s lift i hu (g.center _ hx) g.box g.grid hd ha ha' (hpos _) (hrat _)
    have h' := (miss_budget w hc (t:=miss (atPost a δ s i) (s.JX (owner u i))/2)
      (by linarith only [h]) (g.shell _ hx)).2
    rw [← mul_div_assoc] at h'
    linarith only [h',mul_le_mul_of_nonneg_right hva hC.le,mul_pos ha hC]

end Quartic5.Net.Packing

end
end

section

/-!
A quantitative shell bound, uniform over the residue classes of a fixed ideal.
-/

open Finset Filter NumberField
open scoped Classical ComplexConjugate BigOperators
noncomputable section
namespace Quartic5.Supply

open Residue Cell Real Quartic5.Field
open scoped Topology

def bulk (m : Level) (T : ℕ) (x : Residue.Ring m) := part (res m) (box4 T) x

def padCost (m : Level) (T D : ℕ) : ℝ := 2000 * (T:ℝ)^3 * ((D:ℝ)+idx m)

lemma padCost_nonneg (m : Level) (T D : ℕ) : 0 ≤ padCost m T D := by unfold padCost; positivity

lemma res_period (m : Level) (g : Residue.Ring m) : idx m • g = 0 := by
  have h : (idx m : Residue.Ring m) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk (modulus m))]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.absNorm_mem m)
  rw [nsmul_eq_mul,h,zero_mul]

lemma bulk_error {m : Level} [NeZero m] (T : ℕ) (x : Residue.Ring m) :
    |((bulk m T x).card:ℝ) - share m T| ≤ 16 * (2*(T:ℝ)+1)^3 * idx m := by
  let _ : Finite (Residue.Ring m) := Residue.finite m
  let _ : Fintype (Residue.Ring m) := Fintype.ofFinite _
  let f := fun y : Residue.Ring m => if y=x then (1:ℝ) else 0
  have hf (y) : |f y| ≤ 1 := by unfold f; split <;> norm_num
  have h := Sieve.box_period_mean (res m) (res_onto _) (idx_pos (level_pos m)) (res_period m) T f hf
  have e : (∑ y ∈ box4 T, f (res m y)) = ((bulk m T x).card:ℝ) := by
    have h' : ((bulk m T x).card:ℝ) = ∑ _ ∈ bulk m T x, (1:ℝ) := by simp
    rw [h',bulk,part,sum_filter]
  have k : (𝔼 g, f g) = 1/(idx m:ℝ) := by
    rw [expect_eq_sum_div_card,card_univ,← Nat.card_eq_fintype_card,ring_card]
    simp [f]
  rw [e,k,mul_one,← mul_div_assoc,mul_one] at h
  exact h

lemma bulk_dif {m : Level} {T D : ℕ} (hT : 0 < T) (hD : D ≤ T) (x : Residue.Ring m) :
    ((bulk m (T+D) x).card:ℝ) - (bulk m (T-D) x).card ≤ 2000 * (T:ℝ)^3 * D := by
  have hb : box4 ((T-D:ℕ):ℝ) ⊆ box4 ((T+D:ℕ):ℝ) := cube_subset (by omega)
  have he : bulk m (T-D) x ⊆ bulk m (T+D) x := filter_subset_filter _ hb
  have he' : bulk m (T+D) x \ bulk m (T-D) x ⊆
      box4 ((T+D:ℕ):ℝ) \ box4 ((T-D:ℕ):ℝ) := by
    intro y hy
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hy
    obtain ⟨hc,hd⟩ := mem_filter.mp ha
    exact mem_sdiff.mpr ⟨hc,fun hx => hb (mem_filter.mpr ⟨hx,hd⟩)⟩
  have h := Nat.cast_le (α := ℝ) |>.mpr (card_le_card he')
  rw [card_sdiff_of_subset he,card_sdiff_of_subset hb,
    Nat.cast_sub (card_le_card he), Nat.cast_sub (card_le_card hb)] at h
  have hl := cube_loss (T+D) (2*D)
  rw [show T+D-2*D = T-D by omega] at hl
  have bd := h.trans hl
  refine bd.trans ?_
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  have h1 : 1 ≤ (T:ℝ) := by exact_mod_cast hT
  have h2 : (D:ℝ) ≤ T := by exact_mod_cast hD
  have hk := pow_le_pow_left₀ (show 0 ≤ 2*((T:ℝ)+D)+1 by positivity)
    (show 2*((T:ℝ)+D)+1 ≤ 5*T by linarith) 3
  linarith only [mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (α:=ℝ) D)]

theorem bulk_upper {m : Level} {T D : ℕ} [NeZero m] (hT : 0 < T) (hD : D ≤ T) (x : Residue.Ring m) :
    ((bulk m (T+D) x).card:ℝ) ≤ share m T + padCost m T D := by
  have h := bulk_dif hT hD x
  have hs : bulk m (T-D) x ⊆ bulk m T x := filter_subset_filter _ (cube_subset (Nat.sub_le _ _))
  have h₁ := (le_abs_self _).trans (bulk_error T x)
  have ht : 1 ≤ (T:ℝ) := by exact_mod_cast hT
  have hk := pow_le_pow_left₀ (show 0 ≤ 2*(T:ℝ)+1 by positivity)
    (show 2*(T:ℝ)+1 ≤ 5*T by linarith) 3
  have he : ((bulk m (T-D) x).card:ℝ) ≤ (bulk m T x).card := Nat.cast_le.mpr (card_le_card hs)
  unfold padCost
  linarith only [h,h₁,he,mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (α:=ℝ) (idx m))]

end Quartic5.Supply

end
end

section

/-!
The boundary for the enlarged cube is negligible on the scale of a pair of primes.
-/

open Finset Filter NumberField
open scoped Classical ComplexConjugate BigOperators
noncomputable section
namespace Quartic5.Supply

open Real Asymptotics
open scoped Topology

def pad (η : ℝ) (T : ℕ) : ℕ := ⌈(T:ℝ)^(1-2*η)⌉₊

theorem pad_le {η : ℝ} (hη : 0 < η) {T : ℕ} (ht : 0 < T) : pad η T ≤ T := by
  apply Nat.ceil_le.mpr
  have ht' : 1 ≤ (T:ℝ) := by exact_mod_cast ht
  exact (rpow_le_rpow_of_exponent_le ht' (show 1-2*η ≤ 1 by linarith)).trans_eq (rpow_one _)

lemma pad_log {η : ℝ} (hη : 0 < η) (m : ℕ) :
    Tendsto (fun T : ℕ => ((pad η T:ℝ)+m) * (log T)^2 / T) atTop (𝓝 0) := by
  have hf := tendsto_natCast_atTop_atTop (R := ℝ)
  have ha := ((isLittleO_log_rpow_rpow_atTop (2:ℝ) (show 0 < 2*η by positivity)).tendsto_div_nhds_zero).comp hf
  have hb := ((Real.isLittleO_pow_log_id_atTop (n:=2)).tendsto_div_nhds_zero.comp hf).const_mul (1+(m:ℝ))
  have hu := ha.add hb
  rw [mul_zero,add_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · filter_upwards with T
    positivity
  filter_upwards [eventually_gt_atTop 1] with T ht
  have ht' : 0 < (T:ℝ) := by positivity
  have hc : (pad η T:ℝ) < (T:ℝ) / (T:ℝ)^(2*η) + 1 := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ (T:ℝ)^(1-2*η) by positivity)
    rw [pad,rpow_sub ht',rpow_one]
    rw [rpow_sub ht', rpow_one] at h
    exact h
  simp only [Function.comp_apply,id_eq,rpow_two]
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (add_le_add_left hc.le (m:ℝ)) (sq_nonneg (log T))) ht'.le).trans_eq ?_
  field_simp
  ring

lemma rate_zero (m : Level) : Tendsto (fun T : ℕ => rate m T) atTop (𝓝 0) :=
  (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).const_div_atTop _

lemma budget_limit {m : Level} (hm : 0 < m) :
    Tendsto (fun T : ℕ => budget m T * log T ^ 2 / (T:ℝ)^4) atTop
      (𝓝 (constant m ^ 2 * (16 / (idx m:ℝ)))) := by
  have h := (scale_volume.div_const ((idx m:ℝ))).const_mul (constant m ^ 2)
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with T ht
  have hl := log_pos (show 1 < (T:ℝ) by exact_mod_cast ht)
  unfold budget share rate
  field_simp

theorem boundary_limit {η : ℝ} (hη : 0 < η) {m : Level} (hm : 0 < m) :
    Tendsto (fun T : ℕ => 2 * (rate m T ^ 2 + 1) * padCost m T (pad η T) / budget m T)
      atTop (𝓝 0) := by
  have hg := (((rate_zero m).pow 2).add_const 1).const_mul 2
  have hp : 0 < constant m ^ 2 * (16 / (idx m:ℝ)) := by
    have hidx := idx_pos hm
    have := constant_pos hm
    positivity
  have h := (hg.mul ((pad_log hη (idx m)).const_mul 2000)).div (budget_limit hm) hp.ne'
  rw [mul_zero, mul_zero, zero_div] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with T ht
  have hl := log_pos (show 1 < (T:ℝ) by exact_mod_cast ht)
  have hb := budget_pos hm ht
  simp only [Pi.div_apply]
  unfold padCost
  field_simp

end Quartic5.Supply

end
end

section

/-!
The prime and reference samples and their comparison on every invertible residue class.
-/

open Finset Filter
open scoped Classical ComplexConjugate BigOperators
noncomputable section
namespace Quartic5.Supply

open Fejer Net Residue Cell Edge
open scoped Topology

variable {m : Level} {N T : ℕ} {H : Type} [CommGroup H] {t η : ℝ}

def outer (m : Level) (R : ℕ) := (box4 R).filter fun y => OrderClass (res m y)

lemma outer_mem {R : ℕ} {y : Quad} :
    y ∈ outer m R ↔ ‖y‖ ≤ (R:ℝ) ∧ OrderClass (res m y) := by
  simp only [outer,mem_filter,box_mem]

lemma outer_part [DecidableEq (Residue.Ring m)] (R : ℕ) {x : Residue.Ring m} (hx : OrderClass x) :
    Cell.part (res m) (outer m R) x = bulk m R x := by
  ext y
  simp only [bulk,Cell.part,mem_filter,outer]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.symm ▸ hx⟩,h.2⟩⟩

variable [NeZero N]

def actual (t η : ℝ) (z : Quad) (q : Expo →* H) (T : ℕ) (hn : level N ≤ m) :
    Trial (Residue.Ring m) H N where
  P := thinBox T
  J := outer m (T+pad η T)
  U := pool3 t η T
  z := z
  c := rate m T
  label := poolLabel q
  π := Residue.project hn

lemma actual_r (z : Quad) (q : Expo →* H) (hn : level N ≤ m) :
    (actual t η z q T hn).r = res m := project_comp hn

variable [NeZero m] [Fintype (Residue.Ring m)] [DecidableEq (Residue.Ring m)]

omit [Fintype (Residue.Ring m)] in
lemma per_class {a v : ℝ} (ha : 0 < a) (hv : 0 < v) {x : Residue.Ring m} (hx : IsUnit x) :
    ∀ᶠ T : ℕ in atTop,
      (1-a/3)*budget m T ≤ rate m T * (Cell.part (res m) (primeBox T) x).card ∧
      rate m T^2 * (Cell.part (res m) (primeBox T) x).card ≤ v*budget m T := by
  have hm := level_pos m
  have hr := cut_relative hm hx
  have he : ∀ T, ((Cell.part (res m) (primeBox T) x).card:ℝ) /
      (rate m T * share m T) = ((@Cell.part _ (Classical.typeDecidableEq _) (res m) (primeBox T) x).card:ℝ) /
        (rate m T * share m T) := by
    intro T
    exact congrArg (fun d : DecidableEq (Residue.Ring m) =>
      ((@Cell.part _ d (res m) (primeBox T) x).card:ℝ) / (rate m T * share m T))
      (Subsingleton.elim _ _)
  have hr : Tendsto (fun T : ℕ => ((Cell.part (res m) (primeBox T) x).card:ℝ) /
      (rate m T * share m T)) atTop (𝓝 1) := hr.congr (fun T => (he T).symm)
  filter_upwards [eventually_gt_atTop 1, hr.eventually (lt_mem_nhds (show 1-a/3 < 1 by linarith)),
    hr.eventually (gt_mem_nhds (show (1:ℝ) < 2 by norm_num)),
    (rate_zero m).eventually (gt_mem_nhds (show 0 < v/2 by positivity))] with T ht h1 h2 hv'
  have hp := rate_pos hm ht
  have hs := share_pos hm T
  have h := (lt_div_iff₀ (mul_pos hp hs)).mp h1
  have j := (div_lt_iff₀ (mul_pos hp hs)).mp h2
  change rate m T < v/2 at hv'
  unfold budget
  constructor
  · linarith only [mul_le_mul_of_nonneg_left h.le hp.le]
  · have hj : ((Cell.part (res m) (primeBox T) x).card:ℝ) ≤ v * share m T := by
      linarith only [j, mul_le_mul_of_nonneg_right hv'.le hs.le]
    linarith only [mul_le_mul_of_nonneg_left hj (sq_nonneg (rate m T))]

theorem actual_counts (h₂ : m ≤ level 2) (hη : 0 < η) {a v : ℝ} (ha : 0 < a) (hv : 0 < v) (hva : v ≤ a/3)
    (t : ℝ) (z : Quad) (q : Expo →* H) :
    ∀ᶠ T : ℕ in atTop, ∀ (N : ℕ) [NeZero N] (hn : level N ≤ m),
      Counts (actual t η z q T hn) (supportSet m) a (budget m T) v (padCost m T (pad η T)) := by
  have hm := level_pos m
  have hh := (supportSet m).eventually_all.mpr fun _ hx => per_class ha hv (in_support.mp hx).1
  filter_upwards [hh,eventually_gt_atTop 1,(boundary_limit hη hm).eventually
    (gt_mem_nhds hv)] with T hp ht h N _ hn
  have hc := budget_pos hm ht
  have hb := (div_lt_iff₀ hc).mp h
  have hδ := padCost_nonneg m T (pad η T)
  constructor
  · rw [actual_r]
    intro x hx
    have hh := hp x hx
    rw [← thin_part h₂ (in_support.mp hx) T] at hh
    exact hh.1
  · rw [actual_r]
    intro x hx
    change rate m T ^ 2 * (Cell.part (res m) (outer m (T+pad η T)) x).card ≤ _
    rw [outer_part _ (in_support.mp hx)]
    have ht' : 0 < T := by omega
    have hbul := bulk_upper ht' (pad_le hη ht') x
    unfold budget at hc hb ⊢
    linarith only [mul_le_mul_of_nonneg_left hbul (sq_nonneg (rate m T)), hb, hδ,
      mul_nonneg (sq_nonneg (rate m T)) hδ, mul_le_mul_of_nonneg_right hva hc.le]
  · rw [actual_r]
    intro x hx
    have hh := hp x hx
    rw [← thin_part h₂ (in_support.mp hx) T] at hh
    exact hh.2
  · exact hb.le
  · exact hδ

end Quartic5.Supply

end
end

section

/-!
A normalized signed piece of the unit pool valid for both low and middle estimates.
-/

open Finset
open scoped Classical ComplexConjugate BigOperators
noncomputable section
namespace Quartic5.Piece

open Fejer Real

def shift (γ : Quad) (U : Finset Quad) := U.image (fun u => prod γ u)

end Quartic5.Piece

namespace Quartic5
open Fejer Real

structure Piece (t b C η θ : ℝ) (z : Quad) (T q : ℕ) (γ : Quad)
    (U : Finset Quad) : Prop where
  neg : ∀ u ∈ U, -u ∈ U
  lower : b * (log T)^2 ≤ (U.card:ℝ)
  upper : (U.card:ℝ) ≤ C * (log T)^2
  window : Word.Window t q (fun u : U => u.val)
  scale : Word.scaleGood t q
  q_le : (q:ℝ) ≤ 20 * log T
  unit : ∀ u ∈ U, (normForm u).natAbs = 1
  small : ∀ u ∈ U, ‖prod u z‖ ≤ (T:ℝ)^θ
  logs : ∀ i u, u ∈ U → |Word.logAt t i u| ≤ θ * log T
  center : (normForm γ).natAbs = 1
  bound : ‖γ‖ ≤ (T:ℝ)^(1-η)
  moved : ∀ u ∈ Piece.shift γ U, ‖prod u z‖ ≤ (T:ℝ)^(1-η)
  source : ∃ V : Finset Expo, U = V.image unitVec ∧
    ∀ v ∈ V, |(v.toAdd.1:ℝ)| ≤ C * log T ∧ |(v.toAdd.2.1:ℝ)| ≤ C * log T

end Quartic5

end
end
