import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.RateCM
import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.LabelsCM
import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.SectorCM

-- SPDX-License-Identifier: Apache-2.0
/- Adapted to the ninth cyclotomic ring from ScalarTransfer in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/

variable (Ω : Set NineCM.Triple)

section

/-! Cost of removing the exceptional physical coordinates. -/

namespace NineCM.Low
open Finset Real Seven Cubic81.Small Cubic81.Creation NineCM.Edge
open scoped Classical BigOperators MatrixOrder Matrix.Norms.L2Operator ComplexOrder
noncomputable section
open scoped Matrix
open Supply Fock

variable {c v L R : ℝ} {T N : ℕ} [NeZero N] {A P U : Finset Triple} {z : Triple}

theorem young_square {u : ℝ} (hv : 0 < v) (hc : 0 ≤ c)
    (hu : |u| ≤ c) (x y : ℂ) :
    |u * ‖x‖^2 - u * ‖y‖^2| ≤
      v * (‖x‖^2 + ‖y‖^2) + c^2/v*‖x-y‖^2 := by
  rw [← mul_sub,abs_mul,sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _)
    (norm_nonneg _))]
  apply (mul_le_mul hu (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le x y)
    (by positivity : 0 ≤ ‖x‖+‖y‖)) (by positivity) hc).trans
  apply le_of_mul_le_mul_left _ hv
  rw [mul_add,← mul_assoc v _ (‖x-y‖^2),mul_div_cancel₀ _ hv.ne']
  nlinarith only [sq_nonneg (v*‖x‖-c*‖x-y‖/2),sq_nonneg (v*‖y‖-c*‖x-y‖/2),
    sq_nonneg (c*‖x-y‖)]

omit [NeZero N] in
theorem wave_diff (h : A ⊆ P) (ξ : Freq N) :
    wave P ξ - wave A ξ = wave (P \ A) ξ := by
  rw [sub_eq_iff_eq_add,wave,wave,wave,Finset.sum_sdiff h]

theorem delete_diff (hv : 0 < v) (hc : 0 ≤ c)
    (hP : P ⊆ box3 T) (h : A ⊆ P) (hN : 4*T < N) :
    |response N U P z L c - response N U A z L c| ≤
      2*v*(P.card:ℝ) + c^2/v * ((P \ A).card:ℝ) := by
  rw [response,response,← expect_sub_distrib]
  apply (abs_expect_le _ _).trans
  apply (expect_le_expect (s:=univ) fun ξ _ =>
    young_square hv hc (clip_radius hc (L*symbol z U ξ)) (wave P ξ) (wave A ξ)).trans
  simp only [wave_diff h,expect_add_distrib,← mul_expect,
    point_parseval hP hN,point_parseval (h.trans hP) hN,
    point_parseval (show P \ A ⊆ box3 T from sdiff_subset.trans hP) hN]
  have hk : (A.card:ℝ) ≤ P.card := by exact_mod_cast card_le_card h
  linarith only [mul_le_mul_of_nonneg_left hk hv.le]

theorem restore_deleted (hv : 0 < v) (hc : 0 ≤ c)
    (hP : P ⊆ box3 T) (h : A ⊆ P) (hN : 4*T < N)
    {r e : ℝ} (hr : 0 ≤ r)
    (hA : |response N U A z L c| ≤ r*(A.card:ℝ)+e) :
    |response N U P z L c| ≤ (2*v+r)*(P.card:ℝ) +
      c^2/v*((P \ A).card:ℝ) + e := by
  have ht := (abs_sub_abs_le_abs_sub _ _).trans
    (delete_diff (U:=U) (z:=z) (L:=L) hv hc hP h hN)
  have hk : (A.card:ℝ) ≤ P.card := by exact_mod_cast card_le_card h
  linarith only [ht,hA,mul_le_mul_of_nonneg_left hk hr]


open Mid NineCM.Field

variable {J : Finset Label} {γ γinv : Triple} {B C : Finset (LabelSpace J)}
  {j : ℕ}

def allowed (J : Finset Label) : Finset (LabelSpace J) :=
  univ.filter fun x => ∀ i, x i ≠ 0

def restricted (T : ℕ) (γinv : Triple) (C : Finset (LabelSpace J)) :=
  (pruned Ω T).filter fun y => -labelMap J (NineCM.prod γinv y) ∈ C

theorem restricted_sub (γinv : Triple) (C : Finset (LabelSpace J)) (T : ℕ) :
    restricted Ω T γinv C ⊆ pruned Ω T := filter_subset _ _

theorem restricted_mem (γinv : Triple) (C : Finset (LabelSpace J)) (T : ℕ) :
    ∀ y ∈ restricted Ω T γinv C, -labelMap J (NineCM.prod γinv y) ∈ C :=
  fun _ hy => (mem_filter.mp hy).2

theorem inverse_shift (hγ : NineCM.prod γinv γ = one)
    (hg : (normForm γ).natAbs = 1) (x : Triple) :
    reduce N (NineCM.prod γinv x) = (Residue.unitAction N hg).symm (reduce N x) := by
  apply (Residue.unitAction N hg).injective
  rw [Residue.unitAction_reduce,AddEquiv.apply_symm_apply,← NineCM.prod_assoc,
    NineCM.prod_comm γ,hγ,one_prod]

theorem hits_no_label (hn : T.factorial ∣ N)
    (hJ : ∀ P ∈ J, Prime P ∧ P.absNorm ≤ T)
    (hγ : NineCM.prod γinv γ = one) (hg : (normForm γ).natAbs = 1)
    (i : J) (x : Triple) (hx : x ∈ pruned Ω T) :
    residues N J i (reduce N (NineCM.prod γinv x)) ≠ 0 := by
  rw [inverse_shift hγ hg]
  exact shift_avoid Ω hn hg (hJ _ i.property).1 (hJ _ i.property).2 x hx

theorem all_allowed (hn : T.factorial ∣ N)
    (hJ : ∀ P ∈ J, Prime P ∧ P.absNorm ≤ T)
    (hγ : NineCM.prod γinv γ = one) (hg : (normForm γ).natAbs = 1)
    (x : Triple) (hx : x ∈ pruned Ω T) :
    -labelMap J (NineCM.prod γinv x) ∈ allowed J := by
  refine mem_filter.mpr ⟨mem_univ _,fun i => ?_⟩
  change -localMap i.val (NineCM.prod γinv x) ≠ 0
  rw [neg_ne_zero,← gridMap_small hn (hJ _ i.property).1 (hJ _ i.property).2]
  exact hits_no_label Ω hn hJ hγ hg i x hx

theorem exception_count (hn : T.factorial ∣ N)
    (hJ : ∀ P ∈ J, Prime P ∧ P.absNorm ≤ T)
    (hγ : NineCM.prod γinv γ = one) (hg : (normForm γ).natAbs = 1)
    (hg' : (normForm γinv).natAbs = 1) (hh : Fintype.card (LabelSpace J) ≤ T)
    (hc : ((allowed J \ C).card:ℝ) ≤ 9*loss j*Fintype.card (LabelSpace J)) :
    ((pruned Ω T \ restricted Ω T γinv C).card:ℝ) ≤ 6561*loss j*Supply.volume T := by
  let D := allowed J \ C
  let E := (box3 T).filter fun x =>
    (fun i : J => localMap i.val (-(NineCM.prod γinv x))) ∈ D
  have hs : pruned Ω T \ restricted Ω T γinv C ⊆ E := by
    intro x hx
    obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
    refine mem_filter.mpr ⟨(mem_filter.mp (pruned_sub Ω T hx)).1,?_⟩
    change labelMap J (-(NineCM.prod γinv x)) ∈ D
    rw [map_neg]
    exact mem_sdiff.mpr ⟨all_allowed Ω hn hJ hγ hg x hx,
      fun h => hx' (mem_filter.mpr ⟨hx,h⟩)⟩
  have he := bad_card (fun P hP => (hJ P hP).1) hh D hg'
  have hi : 0 < (Fintype.card (LabelSpace J):ℝ) := by positivity
  apply le_of_mul_le_mul_right _ hi
  apply (mul_le_mul_of_nonneg_right (show ((pruned Ω T \ restricted Ω T γinv C).card:ℝ) ≤
    E.card by exact_mod_cast card_le_card hs) hi.le).trans
  apply he.trans
  apply (mul_le_mul_of_nonneg_left hc (by positivity : (0:ℝ) ≤ 729*(2*(T:ℝ)+1)^6)).trans
  unfold Supply.volume
  exact le_of_eq (by ring)

end
end NineCM.Low

end

section

/-!
Complete finite estimate, with a single scalar coefficient. Sizes of
matrix spaces no longer appear in the output.
-/

namespace NineCM.Low
open Finset Real Seven Cubic81.Small Cubic81.Creation NineCM.Edge
open scoped Classical BigOperators MatrixOrder Matrix.Norms.L2Operator ComplexOrder
noncomputable section
open scoped Matrix
open Supply Fock
open Mid (Label)

def smallBox (j D : ℕ) (a : ℝ) :=
  64*windowPrice j*(2*(D:ℝ)+1)^6*exp (-0.018*a)

def coefficient (j D : ℕ) (a L R c v : ℝ) :=
  (2*v + (basePrice j v + drift D L R))*primeCap +
    (c^2/v * (6561*loss j) + smallBox j D a) * L

variable {T N D j : ℕ} [NeZero N] {J : Finset Label} {γ γinv z : Triple}
  {A P U : Finset Triple} {a c v L R : ℝ} {B C : Finset (LabelSpace J)}
  {ρ : Grid N →+ LabelSpace J}
  {X : Steps (Grid N) (LabelSpace J) U}

theorem box_cost (T j D : ℕ) (a : ℝ) : restError T j D a ≤ smallBox j D a * volume T := by
  have ht : ((box3 (2*T:ℝ)).card:ℝ) ≤ 64 * volume T := by
    have hh := box_card_nat (2*T)
    push_cast at hh
    rw [hh,volume,show (64:ℝ) = 2^6 by norm_num,← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) T]) _
  rw [restError,box_card_nat]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht
    (by unfold windowPrice; positivity : 0 ≤ windowPrice j*(2*(D:ℝ)+1)^6)) (exp_pos _).le).trans
  unfold smallBox
  exact le_of_eq (by ring)

theorem use_coefficient (hv : 0 < v) (hL : 0 < L)
    (hP : (P.card:ℝ) ≤ primeCap * (volume T/L))
    (hd : ((P \ A).card:ℝ) ≤ 6561*loss j*volume T) :
    (2*v+(basePrice j v+drift D L R))*(P.card:ℝ) +
      c^2/v*((P \ A).card:ℝ) + restError T j D a ≤
      coefficient j D a L R c v * (volume T/L) := by
  have hb : 0 ≤ 2*v+(basePrice j v+drift D L R) := by unfold basePrice drift; positivity
  apply (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hP hb)
    (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ c^2/v))) (box_cost T j D a)).trans
  conv_rhs => rw [coefficient,add_mul,mul_assoc _ L (volume T/L),mul_div_cancel₀ _ hL.ne']
  exact le_of_eq (by ring)

theorem physical (p : Plan j c v) (hs : X.Symmetric) (hval : ∀ u, incl (X.val u) = u.val)
    (hfreq : ∀ t, X.freq t = reduce N (NineCM.prod (incl t) z))
    (htag : ∀ t, X.tag t = labelMap J (NineCM.prod (incl t) z))
    (hρ : ∀ t, labelMap J t = ρ (reduce N t))
    (hγ : NineCM.prod γinv γ = one) (hg : (normForm γ).natAbs = 1)
    (hg' : (normForm γinv).natAbs = 1)
    (hv : v ≤ 1) (hc : c ≤ 8*(j:ℝ)^60)
    (hN : 4*T < N) (hD : D ≤ T) (hn : T.factorial ∣ N)
    (hW : ∀ w ∈ box3 D, ‖NineCM.prod γ w‖ ≤ T)
    (hU : ∀ u ∈ U, ‖NineCM.prod u z‖ ≤ R) (hR : 0 ≤ R) (hL : 0 < L)
    (hP : ((pruned Ω T).card:ℝ) ≤ primeCap * (volume T / L))
    (hJ : ∀ P ∈ J, Prime P ∧ P.absNorm ≤ T) (hh : Fintype.card (LabelSpace J) ≤ T)
    (hcb : C ⊆ B)
    (hcost : ((allowed J \ C).card:ℝ) ≤ 9*loss j*Fintype.card (LabelSpace J))
    (h : AllCosts X j T a c v (L/U.card) B (box3 D)
      (vecWork γ γinv (restricted Ω T γinv C) (labelMap J))) :
    |response N (Piece.shift γ U) (pruned Ω T) z L c| ≤
      coefficient j D a L R c v * (volume T/L) := by
  have hd := exception_count Ω hn hJ hγ hg hg' hh hcost
  have hA := restricted_sub Ω γinv C T
  have hA' : pruned Ω T ⊆ box3 T := (pruned_sub Ω T).trans (filter_subset _ _)
  have hr : 0 ≤ basePrice j v + drift D L R := by
    have hv' := p.level
    unfold basePrice drift
    positivity
  have hb := recover p hs hval hfreq htag hρ hγ hg
    (fun y hy => hcb (restricted_mem Ω γinv C T y hy)) hv hc
    (hA.trans hA') hN hD hW hU hR hL.le h
  exact (restore_deleted p.level p.radius.le hA' hA hN hr hb).trans
    (use_coefficient p.level hL hP hd)


end
end NineCM.Low

end
