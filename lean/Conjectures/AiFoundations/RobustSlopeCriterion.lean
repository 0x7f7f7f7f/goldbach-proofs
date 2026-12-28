import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Join
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.FieldSimp

section
noncomputable section
namespace ContrastSeparation

open Set
open scoped Pointwise

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {L : ℝ}

private def upper (L : ℝ) : Set (Y × ℝ) := {p | L * ‖p.1‖ < p.2}

private theorem upper_convex (hL : 0 ≤ L) : Convex ℝ (upper (Y := Y) L) := by
  intro x hx y hy a b ha hb hab
  change L * ‖x.1‖ < x.2 at hx
  change L * ‖y.1‖ < y.2 at hy
  change L * ‖a • x.1 + b • y.1‖ < a*x.2 + b*y.2
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (norm_add_le _ _) hL) ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb]
  rcases ha.eq_or_lt with ha | ha
  · subst a
    have e : b = 1 := by simpa using hab
    simpa [e] using hy
  have h := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx ha) (mul_le_mul_of_nonneg_left hy.le hb)
  linarith only [h]

private theorem safe_hull {D : Set (Y × ℝ)} (hd : Convex ℝ D) (hn : D.Nonempty)
    (h : ∀ p ∈ D, p.2 ≤ L * ‖p.1‖) :
    Disjoint (upper L) (convexHull ℝ (insert (0 : Y × ℝ) D)) := by
  rw [convexHull_insert hn, hd.convexHull_eq, convexJoin_singleton_left]
  refine disjoint_left.mpr ?_
  intro x hx he
  obtain ⟨p, ep⟩ := mem_iUnion.mp he
  obtain ⟨hp, a, b, _, hb, _, rfl⟩ := mem_iUnion.mp ep
  rw [smul_zero, zero_add] at hx
  change L * ‖b • p.1‖ < b * p.2 at hx
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hb] at hx
  linarith only [hx, mul_le_mul_of_nonneg_left (h p hp) hb]

theorem dominate {D : Set (Y × ℝ)} (hd : Convex ℝ D) (hn : D.Nonempty)
    (hL : 0 ≤ L) (h : ∀ p ∈ D, p.2 ≤ L * ‖p.1‖) :
    ∃ q : Y →ₗ[ℝ] ℝ, (∀ y, |q y| ≤ L * ‖y‖) ∧ ∀ p ∈ D, p.2 ≤ q p.1 := by
  have hop : IsOpen (upper (Y := Y) L) :=
    isOpen_lt (continuous_const.mul continuous_fst.norm) continuous_snd
  obtain ⟨f, u, hf, hu⟩ := geometric_hahn_banach_open (upper_convex hL) hop
    (convex_convexHull ℝ _) (safe_hull hd hn h)
  have hu0 : u ≤ 0 := by
    have e := hu 0 (subset_convexHull ℝ _ (mem_insert _ _))
    simpa using e
  let c := -f (0, 1)
  have hc : 0 < c := neg_pos.mpr ((hf (0, 1) (by simp [upper])).trans_le hu0)
  have rep (y : Y) (t : ℝ) : f (y, t) = f (y, 0) - c*t := by
    have e : (y, t) = (y, 0) + t • ((0, 1) : Y × ℝ) := by simp
    conv => lhs; rw [e, map_add, map_smul]
    simp only [c, smul_eq_mul]
    ring
  have huz : 0 ≤ u := by
    by_contra! he
    have ht : 0 < (-u)/c := div_pos (neg_pos.mpr he) hc
    have hs := hf (0, (-u)/c) (by simpa [upper] using ht)
    rw [rep, show f (0, 0) = 0 from map_zero f, mul_div_cancel₀ _ hc.ne'] at hs
    linarith only [hs]
  let q : Y →ₗ[ℝ] ℝ := c⁻¹ • (f.toLinearMap.comp (LinearMap.inl ℝ Y ℝ))
  have hq (y : Y) : c*q y = f (y, 0) := by
    change c*(c⁻¹*f (y, 0)) = _
    exact mul_inv_cancel_left₀ hc.ne' _
  have bound (y : Y) : q y ≤ L * ‖y‖ := by
    by_contra! he
    have hs := (hf (y, q y) he).trans_le hu0
    rw [rep, hq, sub_self] at hs
    exact lt_irrefl _ hs
  refine ⟨q, fun y => abs_le.mpr ⟨?_, bound y⟩, ?_⟩
  · have e := bound (-y)
    rw [map_neg, norm_neg] at e
    exact neg_le.mp e
  rintro ⟨y,t⟩ ht
  have e := huz.trans (hu (y,t) (subset_convexHull ℝ _ (mem_insert_of_mem _ ht)))
  rw [rep] at e
  apply le_of_mul_le_mul_left _ hc
  rw [hq]
  exact sub_nonneg.mp e

theorem affine_pair {A B : Set (Y × ℝ)} (ha : Convex ℝ A) (hb : Convex ℝ B)
    (na : A.Nonempty) (nb : B.Nonempty) (hL : 0 ≤ L)
    (h : ∀ x ∈ A, ∀ z ∈ B, x.2-z.2 ≤ L * ‖x.1-z.1‖) :
    ∃ (q : Y →ₗ[ℝ] ℝ) (d : ℝ), (∀ y, |q y| ≤ L * ‖y‖) ∧
       (∀ x ∈ A, x.2 ≤ q x.1+d) ∧ ∀ z ∈ B, q z.1+d ≤ z.2 := by
  obtain ⟨q, hq, bound⟩ := dominate (ha.sub hb) (na.sub nb) hL (by
    intro p hp
    obtain ⟨x, hx, z, hz, rfl⟩ := Set.mem_sub.mp hp
    exact h x hx z hz)
  let S := (fun x : Y × ℝ => x.2-q x.1) '' A
  have upperBound (z) (hz : z ∈ B) : ∀ t ∈ S, t ≤ z.2-q z.1 := by
    rintro _ ⟨x, hx, rfl⟩
    have e := bound (x-z) (Set.mem_sub.mpr ⟨x, hx, z, hz, rfl⟩)
    change x.2-z.2 ≤ q (x.1-z.1) at e
    rw [map_sub] at e
    linarith only [e]
  have bdd : BddAbove S := ⟨_, upperBound _ nb.choose_spec⟩
  refine ⟨q, sSup S, hq, ?_, ?_⟩
  · intro x hx
    have e : x.2-q x.1 ≤ sSup S := le_csSup bdd ⟨x, hx, rfl⟩
    linarith only [e]
  intro z hz
  have e : sSup S ≤ z.2-q z.1 := csSup_le (na.image _) (upperBound z hz)
  linarith only [e]

end ContrastSeparation
end
end

section
noncomputable section
namespace ContrastMatching

open Finset
open scoped Classical

variable {I : Type} (R : I → I → Prop) (x : I → ℝ)

theorem matching_lower (hr : ∀ i j, R i j → x i < x j)
    (ht : ∀ i j k, R i j → R j k → R i k) (s c : Finset I) (f : I → I)
    (hf : Set.InjOn f ↑s) (hedge : ∀ i ∈ s, R i (f i))
    (hc : ∀ i ∈ s, ∀ j ∈ s, R i (f j) → i ∈ c ∨ f j ∈ c) :
    s.card ≤ c.card := by
  induction s using Finset.strongInductionOn generalizing c with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with he | hn
    · simp [he]
    obtain ⟨k, hk, hmax⟩ := exists_max_image s x hn
    have last : f k ∉ s := fun e => (not_lt.mpr (hmax _ e)) (hr _ _ (hedge k hk))
    have smaller (v) (hv : v ∈ c)
        (cov : ∀ i ∈ s.erase k, ∀ j ∈ s.erase k, R i (f j) →
          i ∈ c.erase v ∨ f j ∈ c.erase v) : s.card ≤ c.card := by
      have e := ih (s.erase k) (erase_ssubset hk) (c.erase v)
        (hf.mono (by intro z hz; exact mem_of_mem_erase hz))
        (fun i hi => hedge i (mem_of_mem_erase hi)) cov
      rw [← card_erase_add_one hk, ← card_erase_add_one hv]
      exact Nat.add_le_add_right e 1
    by_cases h : f k ∈ c
    · apply smaller (f k) h
      intro i hi j hj hij
      have hi' := mem_of_mem_erase hi
      have hj' := mem_of_mem_erase hj
      rcases hc i hi' j hj' hij with e | e
      · exact .inl (mem_erase.mpr ⟨fun r => last (r ▸ hi'), e⟩)
      exact .inr (mem_erase.mpr ⟨fun r => (mem_erase.mp hj).1 (hf hj' hk r), e⟩)
    have hk' := (hc k hk k hk (hedge k hk)).resolve_right h
    apply smaller k hk'
    intro i hi j hj hij
    have hi' := mem_of_mem_erase hi
    have hj' := mem_of_mem_erase hj
    have keep (e : i ∈ c) := Or.inl (b := f j ∈ c.erase k)
      (mem_erase.mpr ⟨(mem_erase.mp hi).1, e⟩)
    rcases hc i hi' j hj' hij with e | e
    · exact keep e
    by_cases eq : f j = k
    · rw [eq] at hij
      exact keep ((hc i hi' k hk (ht i k (f k) hij (hedge k hk))).resolve_right h)
    exact .inr (mem_erase.mpr ⟨eq, e⟩)

variable (w z : I → ℝ) (L : ℝ)

def arc (i j : I) := x i < x j ∧ w i+w j ≤ L*(x j-x i) ∧ z i ≤ z j

theorem arc_trans (hw : ∀ i, 0 ≤ w i) (i j k : I)
    (h : arc x w z L i j) (g : arc x w z L j k) : arc x w z L i k := by
  refine ⟨h.1.trans g.1, ?_, h.2.2.trans g.2.2⟩
  linarith only [hw j, h.2.1, g.2.1]

theorem arc_lower (hw : ∀ i, 0 ≤ w i) (s c : Finset I) (f : I → I)
    (hf : Set.InjOn f ↑s) (hedge : ∀ i ∈ s, arc x w z L i (f i))
    (hc : ∀ i j, arc x w z L i j → i ∈ c ∨ j ∈ c) :
    s.card ≤ c.card :=
  matching_lower (arc x w z L) x (fun _ _ h => h.1) (arc_trans x w z L hw)
    s c f hf hedge (fun i _ j _ => hc i (f j))

end ContrastMatching
end
end

section
noncomputable section
namespace ContrastTrimming

open Finset
open scoped Classical

section Formulas

variable {D B : Type} [Fintype D] [Nonempty D]
    (S : D → Finset B) (hn : ∀ i, (S i).Nonempty)

def high (v : B → ℝ) := univ.inf' univ_nonempty (fun i => (S i).sup' (hn i) v)

def low (v : B → ℝ) := univ.sup' univ_nonempty (fun i => (S i).inf' (hn i) v)

def linked := ∀ i j, ∃ b, b ∈ S i ∧ b ∈ S j

include hn in
theorem ordered (h : linked S) (v : B → ℝ) : low S hn v ≤ high S hn v := by
  apply sup'_le
  intro i _
  apply le_inf'
  intro j _
  obtain ⟨b, hi, hj⟩ := h i j
  exact (inf'_le v hi).trans (le_sup' v hj)

theorem guarantee (h : linked S) (v : B → ℝ) (i : D) (t r : ℝ)
    (hv : ∀ b ∈ S i, |v b-t| ≤ r) :
    t-r ≤ low S hn v ∧ low S hn v ≤ high S hn v ∧ high S hn v ≤ t+r := by
  refine ⟨?_, ordered S hn h v, ?_⟩
  · refine le_trans ?_ (le_sup' (fun i => (S i).inf' (hn i) v) (mem_univ i))
    exact le_inf' _ _ fun b hb => by linarith only [(abs_le.mp (hv b hb)).1]
  refine le_trans (inf'_le (fun i => (S i).sup' (hn i) v) (mem_univ i)) ?_
  exact sup'_le _ _ fun b hb => by linarith only [(abs_le.mp (hv b hb)).2]

theorem center_error (h : linked S) (v : B → ℝ) (i : D) (t r : ℝ)
    (hv : ∀ b ∈ S i, |v b-t| ≤ r) :
    |(high S hn v + low S hn v)/2-t| ≤ r - (high S hn v-low S hn v)/2 := by
  obtain ⟨hl, _, hu⟩ := guarantee S hn h v i t r hv
  exact abs_le.mpr ⟨by linarith only [hl], by linarith only [hu]⟩

theorem high_le_iff (v : B → ℝ) (t : ℝ) :
    high S hn v ≤ t ↔ ∃ i, ∀ b ∈ S i, v b ≤ t := by
  constructor
  · intro h
    obtain ⟨i, _, hi⟩ := exists_mem_eq_inf' univ_nonempty (fun i => (S i).sup' (hn i) v)
    change high S hn v = _ at hi
    rw [hi] at h
    exact ⟨i, fun b hb => (le_sup' v hb).trans h⟩
  rintro ⟨i, hi⟩
  exact (inf'_le (fun i => (S i).sup' (hn i) v) (mem_univ i)).trans (sup'_le _ _ hi)

theorem high_stable (v w : B → ℝ) (r : ℝ) (h : ∀ b, |v b-w b| ≤ r) :
    |high S hn v - high S hn w| ≤ r := by
  have step (u z : B → ℝ) (hz : ∀ b, u b-z b ≤ r) : high S hn u ≤ high S hn z+r := by
    obtain ⟨i, hi⟩ := (high_le_iff S hn z _).mp le_rfl
    apply (high_le_iff S hn u _).mpr
    exact ⟨i, fun b hb => by linarith only [hi b hb, hz b]⟩
  exact abs_le.mpr ⟨by linarith only [step w v (fun b => by linarith only [(abs_le.mp (h b)).1])],
    by linarith only [step v w (fun b => (abs_le.mp (h b)).2)]⟩

end Formulas

section Slope

variable {I : Type} (x w y : I → ℝ) (L : ℝ)

theorem one_free (s : Finset I) :
    (∃ p : ℝ, ∀ i ∈ s, |L*x i+p| ≤ w i) ↔
      ∀ i ∈ s, ∀ j ∈ s, L*(x j-x i) ≤ w i+w j := by
  constructor
  · rintro ⟨p, h⟩ i hi j hj
    linarith only [(abs_le.mp (h i hi)).1, (abs_le.mp (h j hj)).2]
  intro h
  rcases s.eq_empty_or_nonempty with e | he
  · exact ⟨0, by simp [e]⟩
  refine ⟨s.sup' he (fun i => -w i-L*x i), fun j hj => abs_le.mpr ⟨?_, ?_⟩⟩
  · linarith only [le_sup' (fun i => -w i-L*x i) hj]
  apply le_sub_iff_add_le'.mp
  exact sup'_le _ _ fun i hi => by linarith only [h i hi j hj]

theorem pair_error {i j : I} (hij : x i < x j) (cheap : w i+w j ≤ L*(x j-x i))
    {t p e : ℝ} (he : 0 ≤ e) (hi : |y i-(x i*t+p)| ≤ w i*e)
    (hj : |y j-(x j*t+p)| ≤ w j*e) :
    |(y j-y i)/(x j-x i)-t| ≤ L*e := by
  have h := mul_le_mul_of_nonneg_right cheap he
  have hp := sub_pos.mpr hij
  rw [abs_le, neg_le_sub_iff_le_add, sub_le_iff_le_add]
  constructor
  · rw [← sub_le_iff_le_add, le_div_iff₀ hp]
    linarith only [h, (abs_le.mp hi).2, (abs_le.mp hj).1]
  rw [div_le_iff₀ hp]
  linarith only [h, (abs_le.mp hj).2, (abs_le.mp hi).1]

theorem residual_order {i j : I} (hij : x i < x j) (t : ℝ) :
    t ≤ (y j-y i)/(x j-x i) ↔ y i-t*x i ≤ y j-t*x j := by
  rw [le_div_iff₀ (sub_pos.mpr hij)]
  constructor <;> intro h <;> linarith only [h]

end Slope
end ContrastTrimming
end
end

theorem Conjectures.AiFoundations.RobustSlopeCriterion :
  (by
  classical
  exact ∀ (I : Type) [Fintype I] [DecidableEq I] (B : Finset (Finset I)) (x w : I → ℝ) (L : ℝ),
    B.Nonempty → (∀ i, 0 < w i) → 0 ≤ L →
    ((∃ D : (I → ℝ) → ℝ, ∀ (y : I → ℝ) (t p ε : ℝ), 0 ≤ ε →
      ∀ A ∈ B, (∀ i, i ∉ A → |y i-(x i*t+p)| ≤ w i*ε) → |D y-t| ≤ L*ε) ↔
     ∀ A ∈ B, ∀ C ∈ B, ∃ i j, i ∉ A ∪ C ∧ j ∉ A ∪ C ∧ x i < x j ∧
      w i+w j ≤ L*(x j-x i))) := by
  classical
  intro I _ _ B x w L hB hw hL
  constructor
  · rintro ⟨D,hD⟩ A ha C hc
    by_contra hn
    let S := Finset.univ \ (A ∪ C)
    have strict (i j : I) (hi : i ∈ S) (hj : j ∈ S) : L*(x j-x i) < w i+w j := by
      rcases lt_or_ge (x i) (x j) with h|h
      · exact lt_of_not_ge (fun le => hn ⟨i,j,(Finset.mem_sdiff.mp hi).2,
          (Finset.mem_sdiff.mp hj).2,h,le⟩)
      · exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos hL (sub_nonpos.mpr h))
          (add_pos (hw i) (hw j))
    have chooseStep (ij : I × I) : ∃ s : ℝ, 0 < s ∧ ∀ t : ℝ, 0 ≤ t → t ≤ s →
        ij.1 ∈ S → ij.2 ∈ S → (L+t)*(x ij.2-x ij.1) ≤ w ij.1+w ij.2 := by
      obtain ⟨i,j⟩ := ij
      by_cases h : i ∈ S ∧ j ∈ S
      · obtain ⟨s,hs,lt⟩ := exists_pos_mul_lt (sub_pos.mpr (strict i j h.1 h.2)) |x j-x i|
        refine ⟨s,hs,?_⟩
        intro t ht ht' _ _
        have b : t*(x j-x i) ≤ |x j-x i| * s := by
          rw [mul_comm t]
          exact mul_le_mul (le_abs_self _) ht' ht (abs_nonneg _)
        dsimp only
        linarith
      · exact ⟨1,one_pos,fun t _ _ i' j' => (h ⟨i',j'⟩).elim⟩
    choose s hs ok using chooseStep
    let T := insert (1:ℝ) (Finset.univ.image s)
    have nt : T.Nonempty := ⟨1,Finset.mem_insert_self _ _⟩
    let a := T.min' nt
    have pos : 0 < a := by
      rcases Finset.mem_insert.mp (T.min'_mem nt) with h|h
      · exact lt_of_lt_of_eq one_pos h.symm
      · obtain ⟨u,_,e⟩ := Finset.mem_image.mp h
        exact lt_of_lt_of_eq (hs u) e
    have bounds (i) (hi : i ∈ S) (j) (hj : j ∈ S) :
        (L+a)*(x j-x i) ≤ w i+w j :=
      ok (i,j) a pos.le (Finset.min'_le T _ (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩))) hi hj
    obtain ⟨p,hp⟩ := (ContrastTrimming.one_free x w (L+a) S).mpr bounds
    let y := fun i => if i ∈ A then -(x i*(L+a)+p) else
      if i ∈ C then x i*(L+a)+p else 0
    have left := hD y (L+a) p 1 (by norm_num) A ha (by
      intro i hi
      by_cases h : i ∈ C
      · simpa [y,hi,h] using (hw i).le
      · have hiS : i ∈ S := by simp [S,hi,h]
        rw [show y i = 0 by simp [y,hi,h],zero_sub,abs_neg,mul_comm (x i),mul_one]
        exact hp i hiS)
    have right := hD y (-(L+a)) (-p) 1 (by norm_num) C hc (by
      intro i hi
      by_cases h : i ∈ A
      · rw [show y i = x i * (-(L+a)) + -p by simp only [y,if_pos h]; ring,
          sub_self,abs_zero,mul_one]
        exact (hw i).le
      · have hiS : i ∈ S := by simp [S,hi,h]
        rw [show y i = 0 by simp [y,h,hi],
          show 0 - (x i * (-(L+a)) + -p) = (L+a)*x i+p by ring,mul_one]
        exact hp i hiS)
    linarith only [(abs_le.mp left).1,(abs_le.mp right).2,pos]
  · intro h
    have pairs (A C : ↥B) := h A A.property C C.property
    choose i j data using pairs
    haveI : Nonempty ↥B := hB.to_subtype
    let val := fun (y : I → ℝ) (A C : ↥B) =>
      (y (j A C)-y (i A C))/(x (j A C)-x (i A C))
    let D := fun y => Finset.univ.sup' Finset.univ_nonempty (fun A =>
      Finset.univ.inf' Finset.univ_nonempty (val y A))
    refine ⟨D,?_⟩
    intro y t p ε he A ha hy
    let a : ↥B := ⟨A,ha⟩
    have ok (u v : ↥B) (hu : u=a ∨ v=a) : |val y u v-t| ≤ L*ε := by
      obtain ⟨hi,hj,hlt,le⟩ := data u v
      apply ContrastTrimming.pair_error x w y L hlt le he (p:=p)
      · apply hy
        intro e
        apply hi
        rcases hu with rfl|rfl
        · exact Finset.mem_union_left _ e
        · exact Finset.mem_union_right _ e
      · apply hy
        intro e
        apply hj
        rcases hu with rfl|rfl
        · exact Finset.mem_union_left _ e
        · exact Finset.mem_union_right _ e
    apply abs_le.mpr
    constructor
    · apply le_sub_iff_add_le.mpr
      refine le_trans ?_ (Finset.le_sup' (fun u => Finset.univ.inf'
        Finset.univ_nonempty (val y u)) (Finset.mem_univ a))
      exact Finset.le_inf' _ _ fun v _ => le_sub_iff_add_le.mp (abs_le.mp (ok a v (.inl rfl))).1
    · apply sub_le_iff_le_add.mpr
      refine Finset.sup'_le _ _ fun u _ => ?_
      exact (Finset.inf'_le (val y u) (Finset.mem_univ a)).trans
        (sub_le_iff_le_add.mp (abs_le.mp (ok u a (.inr rfl))).2)
