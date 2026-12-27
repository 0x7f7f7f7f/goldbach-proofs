import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.GraphCM
import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.PoolsCM

-- SPDX-License-Identifier: Apache-2.0
/- Adapted to the ninth cyclotomic ring from BoxControl in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/


section

/-!
Mixed translates, with no symmetry assumption on the finite displacement pool.
-/

open Finset
open scoped Classical ComplexConjugate BigOperators
noncomputable section
namespace NineCM.Overlap

open Edge Balance Twist
variable {N : ℕ} [NeZero N]

def row (N : ℕ) (Q : Finset Triple) (v : Triple) : ℝ :=
  ∑ y ∈ Q, if reduce N (v-y) = 0 then (1:ℝ) else 0

def pairs (N : ℕ) (P Q : Finset Triple) (d : Triple) : ℝ :=
  ∑ x ∈ P, row N Q (x+d)

lemma directed (P Q : Finset Triple) (d : Triple) :
    (𝔼 ξ : Freq N, term (ξ (reduce N d)) (wave P ξ) (wave Q ξ)) = pairs N P Q d := by
  have hp (ξ : Freq N) (x y : Triple) :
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

def blend (P Q : Finset Triple) (c : ℝ) (ξ : Freq N) : ℝ :=
  2 * pair (wave P ξ) (c * wave Q ξ) - ‖(c:ℂ) * wave Q ξ‖ ^ 2

lemma blend_re (z f j : ℂ) (c : ℝ) :
    z.re * (2 * pair f (c*j) - ‖(c:ℂ) * j‖ ^ 2) =
      c * (term z f j + term (conj z) f j) - c^2 * (z.re * ‖j‖^2) := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  simp only [pair,term,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.conj_re,Complex.conj_im]
  ring

lemma mixed_shift (P Q : Finset Triple) (d : Triple) (c : ℝ) :
    (𝔼 ξ : Freq N, (ξ (reduce N d)).re * blend P Q c ξ) =
      c * (pairs N P Q d + pairs N P Q (-d)) - c^2 * pairs N Q Q d := by
  have hp (ξ : Freq N) : conj (ξ (reduce N d)) = ξ (reduce N (-d)) := by
    rw [map_neg,AddChar.map_neg_eq_inv,AddChar.inv_apply_eq_conj]
  simp_rw [blend,blend_re,hp,expect_sub_distrib,← mul_expect,expect_add_distrib,
    directed,correlation]
  rfl

theorem main_eq (P Q U : Finset Triple) (z : Triple) (c : ℝ) :
    main (symbol z U : Freq N → ℝ) (wave P) (fun ξ => c * wave Q ξ) =
      𝔼 u ∈ U, (c * (pairs N P Q (prod u z) + pairs N P Q (-prod u z)) -
        c^2 * pairs N Q Q (prod u z)) := by
  unfold main symbol
  simp_rw [expect_mul]
  rw [expect_comm]
  exact expect_congr rfl fun u _ => mixed_shift P Q (prod u z) c

lemma scaled_energy (c : ℝ) (P : Finset Triple) {B : ℝ}
    (hp : ∀ x ∈ P, ‖x‖ ≤ B) (hn : 2*B < (N:ℝ)) :
    energy (fun ξ : Freq N => c * wave P ξ) = c^2 * P.card := by
  simp only [energy,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,← mul_expect]
  rw [parseval hp hn]

omit [NeZero N] in
lemma row_ge {Q : Finset Triple} {x : Triple} (hx : x ∈ Q) : 1 ≤ row N Q x := by
  refine le_trans ?_ (single_le_sum (f := fun y => if reduce N (x-y)=0 then (1:ℝ) else 0)
    (fun _ _ => by split <;> norm_num) hx)
  simp

lemma row_nonneg (N : ℕ) (Q : Finset Triple) (x : Triple) : 0 ≤ row N Q x :=
  sum_nonneg fun _ _ => by split <;> norm_num

omit [NeZero N] in
lemma small_grid {Q : Finset Triple} {B : ℝ}
    (hq : ∀ x ∈ Q, ‖x‖ ≤ B) (hn : 2*B < (N:ℝ)) : Set.InjOn (reduce N) ↑Q := by
  intro x hx y hy he
  apply sub_eq_zero.mp
  exact small_eq_zero (N:=N) ((norm_sub_le _ _).trans_lt (by linarith [hq x hx,hq y hy]))
    (by rw [map_sub,he,sub_self])

omit [NeZero N] in
lemma row_le {Q : Finset Triple} (hi : Set.InjOn (reduce N) ↑Q) (x : Triple) :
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
lemma row_eq {Q : Finset Triple} (hi : Set.InjOn (reduce N) ↑Q) {x : Triple} (hx : x ∈ Q) :
    row N Q x = 1 := le_antisymm (row_le hi _) (row_ge hx)

theorem mixed_box (P Q : Finset Triple) (c : ℝ) (h : P ⊆ Q)
    (hi : Set.InjOn (reduce N) ↑Q) :
    mixed (wave P) (fun ξ : Freq N => c * wave Q ξ) = c * P.card := by
  have he (ξ : Freq N) : pair (wave P ξ) (c*wave Q ξ) =
      c * term (ξ (reduce N 0)) (wave P ξ) (wave Q ξ) := by
    rw [pair, term, map_mul, Complex.conj_ofReal, map_zero, AddChar.map_zero_eq_one, one_mul,
      mul_left_comm, Complex.re_ofReal_mul]
  simp_rw [mixed,he,← mul_expect,directed,pairs,add_zero]
  rw [sum_congr rfl (g:=fun _ => (1:ℝ)) (fun x hx => row_eq hi (h hx))]
  simp

end NineCM.Overlap

end
end

section

/-!
Counting the admissible residue transitions in a translate.
-/

open Finset
open scoped Classical ComplexConjugate BigOperators
noncomputable section
namespace NineCM.Overlap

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
lemma pairs_ge (r : Triple →+ X) (S : Finset X) (P Q : Finset Triple) (d : Triple)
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
lemma row_dead (π : Grid N →+ X) (S : Finset X) (Q : Finset Triple) (x d : Triple)
    (hq : ∀ y ∈ Q, π (reduce N y) ∈ S)
    (hu : π (reduce N x) + π (reduce N d) ∉ S) :
    row N Q (x+d) = 0 := by
  refine sum_eq_zero fun y hy => ite_eq_right ?_
  intro he
  have he' := congrArg π he
  rw [map_sub,map_add,map_sub,map_add,map_zero,sub_eq_zero] at he'
  exact hu (he' ▸ hq y hy)

omit [NeZero N] in
lemma pairs_le (π : Grid N →+ X) (S : Finset X) (Q : Finset Triple) (d : Triple)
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
lemma lower (π : Grid N →+ X) (S : Finset X) (P Q : Finset Triple) (d : Triple)
    {c l : ℝ} (hc : 0 ≤ c)
    (hp : ∀ y ∈ P, π (reduce N y) ∈ S)
    (hq : ∀ y ∈ P, π (reduce N y) + π (reduce N d) ∈ S → y+d ∈ Q)
    (hl : ∀ x ∈ S, l ≤ c * (part (π.comp (reduce N)) P x).card) :
    arcs S (π (reduce N d)) * l ≤ c * pairs N P Q d := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pairs_ge (π.comp (reduce N)) S P Q d hp hq) hc)
  rw [mul_sum,arcs,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun x hx => hl x (mem_filter.mp hx).1

omit [NeZero N] in
lemma upper (π : Grid N →+ X) (S : Finset X) (Q : Finset Triple) (d : Triple)
    {c l : ℝ} (hc : 0 ≤ c) (hq : ∀ y ∈ Q, π (reduce N y) ∈ S)
    (hi : Set.InjOn (reduce N) ↑Q)
    (hl : ∀ x ∈ S, c * (part (π.comp (reduce N)) Q x).card ≤ l) :
    c * pairs N Q Q d ≤ arcs S (π (reduce N d)) * l := by
  refine (mul_le_mul_of_nonneg_left (pairs_le π S Q d hq hi) hc).trans ?_
  rw [mul_sum,arcs,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun x hx => hl x (mem_filter.mp hx).1

end NineCM.Overlap

end
end

section

/-!
Exact main term bounds using a slightly enlarged box for the constant function.
-/

open Finset
open scoped Classical ComplexConjugate BigOperators
noncomputable section
namespace NineCM.Overlap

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
    (hk : ∀ y ∈ s.P, ∀ v ∈ s.U, ∀ d : Triple, (d=prod v s.z ∨ d = -(prod v s.z)) →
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

end NineCM.Overlap

end
end

section

/-!
Control of the missing mass of the constant box by translates of a common inner box.
-/

open Finset
open scoped Classical ComplexConjugate BigOperators
noncomputable section
namespace NineCM.Overlap

open Edge Cell Balance Net

variable {N : ℕ} [NeZero N] {H : Type*}

omit [NeZero N] in
lemma inside {P Q : Finset Triple} (hp : P ⊆ Q) {d : Triple}
    (h : ∀ y ∈ P, y+d ∈ Q) : (P.card:ℝ) ≤ pairs N Q Q d := by
  rw [pairs]
  have he : (P.card:ℝ) = ∑ _ ∈ P, (1:ℝ) := by simp
  rw [he]
  exact (sum_le_sum (fun y hy => row_ge (N:=N) (h y hy))).trans
    (sum_le_sum_of_subset_of_nonneg hp (fun _ _ _ => row_nonneg _ _ _))

lemma anchor_support (z : Triple) (label : Triple → H) (lift : H → Triple)
    {U P Q : Finset Triple} (hu : U.Nonempty) (hp : P ⊆ Q)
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

lemma leakage (z : Triple) (label : Triple → H) (lift : H → Triple)
    {U P Q : Finset Triple} (hu : U.Nonempty) (hp : P ⊆ Q)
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

def inner (s : Trial X H N) (lift : H → Triple) (x : X) (W : Finset Triple) :=
  W ⊆ part s.r s.J x ∧
    ∀ v ∈ s.U, ∀ y ∈ W, y + liftDiff s.z s.label lift v ∈ part s.r s.J x

omit [Fintype H] [DecidableEq H] in
theorem leak_one (s : Trial X H N) (lift : H → Triple) {x : X} {W : Finset Triple}
    (hu : s.U.Nonempty) (hw : inner s lift x W) {B : ℝ} (hq : ∀ y ∈ s.J, ‖y‖ ≤ B)
    (hn : 2*B < (N:ℝ)) (w : Freq N → ℝ)
    (hd : ∀ ξ, w ξ ≤ 2 * (1-anchor s.z s.label s.U lift ξ)) :
    charge w (s.JX x) ≤ 2*s.c^2 * (((part s.r s.J x).card:ℝ)-W.card) :=
  leakage s.z s.label lift hu hw.1 hw.2 s.c (fun _ hy => hq _ (mem_filter.mp hy).1) hn w hd

variable [Nonempty H]

theorem leak_out (s : Trial X H N) (lift : H → Triple) {x : X} {W : Finset Triple}
    (hu : s.U.Nonempty) (hw : inner s lift x W) {B δ : ℝ} (hq : ∀ y ∈ s.J, ‖y‖ ≤ B)
    (hn : 2*B < (N:ℝ)) (hd : δ ≤ 1/2) :
    charge (1-s.a δ) (s.JX x) ≤ 2*s.c^2 * (((part s.r s.J x).card:ℝ)-W.card) :=
  leak_one s lift hu hw hq hn _ fun ξ =>
    (gate_loss (anchor_le _ _ _ _ ξ hu) hd (min_le_left _ _) le_rfl).1

omit [AddCommGroup X] [DecidableEq X] [Fintype H] [Nonempty H] in
lemma packet_anchor (z : Triple) (q : Triple → H) (U : Finset Triple)
    (l : H → Triple) (j : H) (ξ : Freq N) :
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
lemma leak_pair (z : Triple) (q : Triple → H) (l : H → Triple) (j : H)
    {U P Q : Finset Triple} (hj : (packet q U j).Nonempty) (hp : P ⊆ Q)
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
lemma cap_coeff {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1/2) (z : Triple) (q : Triple → H)
    (U : Finset Triple) (j : H) (hj : |ratio q U j-1| < a) (ξ : Freq N) :
    ‖coeff z q U ξ j‖ ≤ cap a j (adjusted z q U ξ) := by
  refine le_min (coeff_bound _ _ _ _ _) ?_
  rw [adjusted,norm_mul,Complex.norm_real,Real.norm_eq_abs,← mul_assoc]
  have hl : 1 ≤ (1+2*a)*|ratio q U j| := by
    have he : 1-a ≤ |ratio q U j| := by
      linarith only [(abs_lt.mp hj).1,le_abs_self (ratio q U j)]
    nlinarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ 1+2*a by positivity),
      mul_le_mul_of_nonneg_left ha' ha.le]
  exact le_mul_of_one_le_left (norm_nonneg _) hl

theorem leak_miss (s : Trial X H N) (l : H → Triple) (i : Post X H) {W : Finset Triple}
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

end NineCM.Overlap

end
end

section

/-!
Sufficient conditions in terms of counts of the prime sample and two surrounding boxes.
-/

open Finset
open scoped Classical ComplexConjugate BigOperators
noncomputable section
namespace NineCM.Net

open Balance Cell Edge Overlap

variable {X Q : Type*} {H : Type} [AddCommGroup X] [DecidableEq X] [CommGroup H]
    [Fintype H] [DecidableEq H] {S : Finset X} {u : H → X} {q : Fejer.Expo →* H}
    {N : ℕ} [NeZero N] {s : Trial X H N} {a B C v Δ : ℝ}

structure Surround (s : Trial X H N) (S : Finset X) (B Δ : ℝ)
    (lift : H → Triple) (W : X → Finset Triple) : Prop where
  sub : s.P ⊆ s.J
  box : ∀ y ∈ s.J, ‖y‖ ≤ B
  grid : 2*B < (N:ℝ)
  trans : ∀ y ∈ s.P, ∀ g ∈ s.U, ∀ d : Triple,
    (d = prod g s.z ∨ d = -(prod g s.z)) → s.r y + s.r d ∈ S → y+d ∈ s.J
  center : ∀ x ∈ S, inner s lift x (W x)
  shell : ∀ x ∈ S, ((part s.r s.J x).card:ℝ) - (W x).card ≤ Δ

structure Counts (s : Trial X H N) (S : Finset X) (a C v Δ : ℝ) : Prop where
  density : ∀ x ∈ S, (1-a/3)*C ≤ s.c * (part s.r s.P x).card
  box : ∀ x ∈ S, s.c^2 * (part s.r s.J x).card ≤ (1+a/3)*C
  sample : ∀ x ∈ S, s.c^2 * (part s.r s.P x).card ≤ v*C
  loss : 2*(s.c^2+1) * Δ ≤ v*C
  nonneg : 0 ≤ Δ

variable {lift : H → Triple} {W : X → Finset Triple}

omit [CommGroup H] [Fintype H] [DecidableEq H] in
lemma energy_split (hs : s.Valid S u) (g : Surround s S B Δ lift W) :
    energy s.f = ∑ x ∈ S, ((part s.r s.P x).card:ℝ) := by
  have h (x : Triple) (hx : x ∈ s.P) : s.r x ∈ S := hs.p x hx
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

end NineCM.Net

end
end

section

/-!
A sufficient condition for a difference of two prime norms along the unit pool.
-/

open Finset
open scoped Classical ComplexConjugate BigOperators
noncomputable section
namespace NineCM.Net.Packing

open Edge Balance Cell Overlap

variable {X : Type*} {H : Type} [AddCommGroup X] [DecidableEq X] [CommGroup H]
    [Fintype H] [DecidableEq H] [Fintype X] {S : Finset X} {u : H → X}
    {N : ℕ} [NeZero N] {s : Trial X H N} {a B C v Δ δ : ℝ}
    {lift : H → Triple} {W : X → Finset Triple}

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
    · exact hi.mono (show (↑(part s.r s.J x) : Set Triple) ⊆ ↑s.J from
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

end NineCM.Net.Packing

end
end
