import Conjectures.SampleCompression.QuadraticBound.Prices
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Pi

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.Teaching.TraceEntropy

open SampleCompression.Potential SampleCompression.Prices Finset Real

variable {H X Y Z : Type*} [Fintype H]

def determines (x : H → X) (y : H → Y) : Prop :=
  ∀ i j, x i = x j → y i = y j

variable [DecidableEq X] [DecidableEq Y] [DecidableEq Z]

def obs (q : Law H) (x : H → X) :=
  ∑ i, q.prob i * (-log (push q.prob x (x i)))

def cond (q : Law H) (z : H → Z) (x : H → X) :=
  obs q (fun i => (z i, x i)) - obs q z

theorem obs_entropy [Fintype X] (q : Law H) (x : H → X) :
    obs q x = entropy (push q.prob x) := by
  rw [entropy, push_sum]
  rfl

theorem fiber_mono (q : Law H) (x : H → X) (y : H → Y) (h : determines x y) (i : H) :
    push q.prob x (x i) ≤ push q.prob y (y i) := by
  apply sum_le_sum
  intro j _
  by_cases hj : x j = x i
  · simp [cut, hj, h _ _ hj]
  · simpa [cut, hj] using cut_nonneg q.nonneg y (y i) j

theorem obs_mono (q : Law H) {x : H → X} {y : H → Y} (h : determines x y) :
    obs q y ≤ obs q x := by
  apply sum_le_sum
  intro i _
  rcases (q.nonneg i).eq_or_lt with hi|hi
  · simp [← hi]
  exact mul_le_mul_of_nonneg_left
    (neg_le_neg (log_le_log (push_pos q.nonneg x hi) (fiber_mono q x y h i))) hi.le

theorem obs_eq (q : Law H) {x : H → X} {y : H → Y}
    (h : determines x y) (h' : determines y x) : obs q x = obs q y :=
  le_antisymm (obs_mono q h') (obs_mono q h)

def info (q : Law H) (z : H → Z) (x : H → X) (i : H) :=
  if q.prob i = 0 then 0 else
    log (push q.prob z (z i)) - log (push q.prob (fun j => (z j,x j)) (z i,x i))

theorem info_nonneg (q : Law H) (z : H → Z) (x : H → X) (i : H) :
    0 ≤ info q z x i := by
  unfold info
  split
  · exact le_rfl
  next hi =>
    have hp := lt_of_le_of_ne (q.nonneg i) (Ne.symm hi)
    apply sub_nonneg.mpr
    exact log_le_log (push_pos q.nonneg (fun j => (z j,x j)) hp)
      (fiber_mono q (fun j => (z j,x j)) z (fun a b h => congrArg Prod.fst h) i)

theorem info_sum (q : Law H) (z : H → Z) (x : H → X) :
    ∑ i, q.prob i * info q z x i = cond q z x := by
  rw [cond, obs, obs, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  by_cases h : q.prob i = 0
  · simp [h]
  rw [info, ite_eq_right h]
  ring

def conditional (q : Law H) (z : H → Z) (x : H → X) (a : Z) (b : X) :=
  push q.prob (fun i => (z i, x i)) (a,b) / push q.prob z a

theorem conditional_nonneg (q : Law H) (z : H → Z) (x : H → X) (a : Z) (b : X) :
    0 ≤ conditional q z x a b :=
  div_nonneg (push_nonneg q.nonneg _ _) (push_nonneg q.nonneg _ _)

theorem conditional_pos (q : Law H) (z : H → Z) (x : H → X) {i : H} (hi : 0 < q.prob i) :
    0 < conditional q z x (z i) (x i) :=
  div_pos (push_pos q.nonneg (fun j => (z j,x j)) hi) (push_pos q.nonneg z hi)

theorem conditional_info (q : Law H) (z : H → Z) (x : H → X) {i : H} (hi : 0 < q.prob i) :
    -log (conditional q z x (z i) (x i)) = info q z x i := by
  rw [conditional, log_div (push_pos q.nonneg (fun j => (z j,x j)) hi).ne'
    (push_pos q.nonneg z hi).ne', info, ite_eq_right hi.ne', neg_sub]

theorem conditional_sum [Fintype X] (q : Law H) (z : H → Z) (x : H → X) (a : Z) :
    ∑ b, conditional q z x a b ≤ 1 := by
  simp only [conditional, push_pair, div_eq_mul_inv, ← sum_mul]
  change mass (push (cut q.prob z a) x) / mass (cut q.prob z a) ≤ 1
  rw [mass_push]
  by_cases h : mass (cut q.prob z a) = 0
  · simp [h]
  · rw [div_self h]

variable [Fintype X] [Fintype Y] [Fintype Z]

theorem conditional_bound (q : Law H) (z : H → Z) (x : H → X) (r : Z → X → ℝ)
    (hr : ∀ a b, 0 ≤ r a b) (ht : ∀ a, ∑ b, r a b ≤ 1)
    (hs : ∀ i, 0 < q.prob i → 0 < r (z i) (x i)) :
    cond q z x ≤ ∑ i, q.prob i * (-log (r (z i) (x i))) := by
  let f i := (z i, x i)
  let p := push q.prob f
  let s (u : Z × X) := push q.prob z u.1 * r u.1 u.2
  have hp : ∀ u, 0 ≤ p u := push_nonneg q.nonneg _
  have hy : ∀ u, 0 ≤ s u := fun _ => mul_nonneg (push_nonneg q.nonneg _ _) (hr _ _)
  have hb : ∀ u, 0 < p u → 0 < s u := by
    intro u hu
    have hex : ∃ i, 0 < cut q.prob f u i := by
      by_contra! hn
      exact hu.not_ge (sum_nonpos (fun i _ => hn i))
    obtain ⟨i,hi⟩ := hex
    by_cases he : f i = u
    · subst u
      have hi' : 0 < q.prob i := by simpa [cut] using hi
      exact mul_pos (push_pos q.nonneg z hi') (hs i hi')
    · simp [cut, he] at hi
  have hm : mass s ≤ mass p := by
    unfold p
    rw [mass_push, ← mass_push q.prob z]
    unfold mass s
    rw [Fintype.sum_prod_type]
    apply sum_le_sum
    intro a _
    dsimp only
    rw [← mul_sum]
    exact mul_le_of_le_one_right (push_nonneg q.nonneg _ _) (ht a)
  have hk : 0 ≤ kl p s := (sub_nonneg.mpr hm).trans (kl_lower hp hy hb)
  have he : kl p s = (∑ i, q.prob i * (-log (r (z i) (x i)))) - ∑ i, q.prob i * info q z x i := by
    unfold kl
    rw [push_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rcases (q.nonneg i).eq_or_lt with hi|hi
    · simp [← hi]
    · unfold p s f
      rw [log_mul (push_pos q.nonneg z hi).ne' (hs i hi).ne', info, ite_eq_right hi.ne']
      ring
  rw [he, info_sum] at hk
  exact sub_nonneg.mp hk

omit [Fintype Y] in

theorem conditioning (q : Law H) (z : H → Z) (x : H → X) (y : H → Y)
    (h : determines z y) : cond q z x ≤ cond q y x := by
  classical
  have hn : Nonempty H := by
    by_contra h
    haveI : IsEmpty H := not_nonempty_iff.mp h
    have e := q.total
    simp at e
  let a₀ := y (Classical.choice hn)
  let g (a : Z) := if ha : ∃ i, z i = a then y ha.choose else a₀
  have he (i : H) : g (z i) = y i := by
    have hx : ∃ j, z j = z i := ⟨i,rfl⟩
    unfold g
    rw [dite_eq_left hx]
    exact h _ _ hx.choose_spec
  have hs (i : H) (hi : 0 < q.prob i) : 0 < conditional q y x (g (z i)) (x i) := by
    rw [he]
    exact conditional_pos q y x hi
  apply (conditional_bound q z x (fun a => conditional q y x (g a))
    (fun _ => conditional_nonneg _ _ _ _) (fun _ => conditional_sum _ _ _ _) hs).trans
  rw [← info_sum]
  apply sum_le_sum
  intro i _
  rcases (q.nonneg i).eq_or_lt with hi|hi
  · simp [← hi]
  rw [he, conditional_info q y x hi]

omit [Fintype Z] [Fintype Y] in

theorem return_bound {V : Type*} [DecidableEq V]
    (q : Law H) (z : H → Z) (a : H → X) (g : H → Y) (v : H → V)
    {B : Type*} [DecidableEq B] (b : H → B)
    (h : determines a g)
    (hg : determines v g) (hb : determines (fun i => (a i,v i)) b)
    [Fintype V] :
    obs q g - obs q z + cond q a b ≤ cond q z v := by
  have hv := conditioning q a v g h
  have ha : cond q a b ≤ cond q a v := by
    unfold cond
    exact sub_le_sub (obs_mono q (fun i j he => Prod.ext (Prod.mk.inj he).1 (hb i j he))) le_rfl
  have hg' : obs q (fun i => (g i,v i)) = obs q v :=
    obs_eq q (fun _ _ he => congrArg Prod.snd he)
      (fun _ _ he => Prod.ext (hg _ _ he) he)
  have hv' : obs q v ≤ obs q (fun i => (z i,v i)) :=
    obs_mono q (fun _ _ he => congrArg Prod.snd he)
  unfold cond at hv ha ⊢
  rw [hg'] at hv
  linarith

end SampleCompression.Teaching.TraceEntropy
end
