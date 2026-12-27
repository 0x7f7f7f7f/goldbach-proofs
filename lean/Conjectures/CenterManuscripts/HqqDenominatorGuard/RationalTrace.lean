import Mathlib
import Conjectures.CenterManuscripts.HqqDenominatorGuard.PrimePairs

section
namespace HqqTwin
noncomputable section
open WeierstrassCurve Affine

/-- Consecutive cross ratios in a non-backtracking chain of 2-isogenies. -/
def Link (t u : ℂ) : Prop := u^2 * (1-t)^2 = 16*t*(1-u)

/-- Remove the degenerate cross ratios and both exceptional values of the
rational square-root recovery formula, including its reversed version. -/
def Good (t : ℂ) : Prop := t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1 ∧ t ≠ 2

lemma Good.flip {t : ℂ} (h : Good t) : Good (1-t) := by
  obtain ⟨h0,h1,hm,h2⟩ := h
  refine ⟨sub_ne_zero.mpr h1.symm, ?_, ?_, ?_⟩
  · intro e
    apply h0
    linear_combination -e
  · intro e
    apply h2
    linear_combination -e
  · intro e
    apply hm
    linear_combination -e

lemma Link.flip {t u : ℂ} (h : Link t u) : Link (1-u) (1-t) := by
  unfold Link at *
  linear_combination h

namespace Chain

def root (t u : ℂ) : ℂ := (1+t)*u / (2*(2-u))

def half (s t : ℂ) : ℂ := t*(1+s)/2

def coord (a b c : ℂ) : ℂ := half (root a b) (root b c)

def rev (s : ℂ) : ℂ := (1-s)/(1+s)

lemma root_sq {a b : ℂ} (hb : Good b) (hab : Link a b) :
    root a b ^ 2 = a := by
  have h : 2-b ≠ 0 := sub_ne_zero.mpr hb.2.2.2.symm
  unfold Link at hab
  unfold root
  rw [div_pow, div_eq_iff (pow_ne_zero 2 (mul_ne_zero (by norm_num) h))]
  linear_combination hab

lemma root_next {a b : ℂ} (hb : Good b) (hab : Link a b) :
    b*(1+root a b)^2 = 4*root a b := by
  have h : 2-b ≠ 0 := sub_ne_zero.mpr hb.2.2.2.symm
  have e : root a b * (2*(2-b)) = (1+a)*b :=
    div_mul_cancel₀ _ (mul_ne_zero (by norm_num) h)
  linear_combination b * root_sq hb hab - e

lemma root_den {a b : ℂ} (ha : Good a) (hb : Good b) (hab : Link a b) :
    1+root a b ≠ 0 := by
  intro he
  apply ha.2.1
  have hs := root_sq hb hab
  linear_combination (root a b - 1) * he - hs

lemma root_flip {a b : ℂ} (ha : Good a) (hb : Good b) (hab : Link a b) :
    root (1-b) (1-a) = rev (root a b) := by
  have h : 2-b ≠ 0 := sub_ne_zero.mpr hb.2.2.2.symm
  have h' : 1+a ≠ 0 := by
    intro e
    exact ha.2.2.1 (eq_neg_of_add_eq_zero_left (by rwa [add_comm]))
  have he : root a b * (2*(2-b)) = (1+a)*b :=
    div_mul_cancel₀ _ (mul_ne_zero (by norm_num) h)
  unfold rev
  rw [eq_div_iff (root_den ha hb hab)]
  change (1+(1-b))*(1-a)/(2*(2-(1-a))) * (1+root a b) = 1-root a b
  rw [show (2 : ℂ) - (1-a) = 1+a by ring, show (1 : ℂ) + (1-b) = 2-b by ring]
  rw [div_mul_eq_mul_div, div_eq_iff (mul_ne_zero (by norm_num) h')]
  apply mul_right_cancel₀ (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) h)
  unfold Link at hab
  linear_combination hab + ((2-b)*(1-a) + 2*(1+a)) * he

lemma half_sq {s t : ℂ} (h : t^2*(1+s)^2 = 4*s) :
    half s t ^ 2 = s := by
  unfold half
  rw [div_pow, mul_pow, h]
  ring

lemma coord_sq {a b c : ℂ} (hb : Good b) (hc : Good c)
    (hab : Link a b) (hbc : Link b c) : coord a b c ^ 2 = root a b := by
  apply half_sq
  rw [root_sq hc hbc, root_next hb hab]

lemma coord_ne {a b c : ℂ} (ha : Good a) (hb : Good b) (hc : Good c)
    (hab : Link a b) (hbc : Link b c) : coord a b c ≠ 1 ∧ 1 + coord a b c ≠ 0 := by
  have h : coord a b c ^ 2 ≠ 1 := by
    rw [coord_sq hb hc hab hbc]
    intro e
    have hs := root_sq hb hab
    rw [e, one_pow] at hs
    exact ha.2.1 hs.symm
  constructor
  · intro e
    exact h (by rw [e, one_pow])
  · intro e
    have hn : coord a b c = -1 := eq_neg_of_add_eq_zero_left (by rwa [add_comm])
    exact h (by rw [hn]; norm_num)

lemma half_flip {s t : ℂ} (hs : 1+s ≠ 0) (ht : 1+t ≠ 0)
    (hv : 1+half s t ≠ 0) (h : half s t ^ 2 = s) :
    half (rev t) (rev s) = rev (half s t) := by
  have e : half (rev t) (rev s) * ((1+s)*(1+t)) = 1-s := by
    unfold half rev
    field_simp
    ring
  have f : (1+s)*(1+t) = (1+half s t)^2 := by
    have he : 2*half s t = t*(1+s) := by unfold half; ring
    linear_combination -h - he
  rw [f, show 1-s = (1-half s t)*(1+half s t) by linear_combination h] at e
  unfold rev
  rw [eq_div_iff hv]
  apply mul_right_cancel₀ hv
  rw [mul_assoc, ← pow_two]
  exact e

lemma coord_flip {a b c : ℂ} (ha : Good a) (hb : Good b) (hc : Good c)
    (hab : Link a b) (hbc : Link b c) :
    coord (1-c) (1-b) (1-a) = rev (coord a b c) := by
  unfold coord
  rw [root_flip hb hc hbc, root_flip ha hb hab]
  exact half_flip (root_den ha hb hab) (root_den hb hc hbc)
    (coord_ne ha hb hc hab hbc).2 (coord_sq hb hc hab hbc)

lemma curve {a b c d : ℂ} (hb : Good b) (hc : Good c) (hd : Good d)
    (hab : Link a b) (hbc : Link b c) (hcd : Link c d) :
    coord b c d ^ 2 * (1 + coord a b c ^ 2) = 2 * coord a b c := by
  rw [coord_sq hc hd hbc hcd, coord_sq hb hc hab hbc]
  unfold coord half
  ring

lemma coord_map (g : ℂ ≃+* ℂ) (a b c : ℂ) :
    g (coord a b c) = coord (g a) (g b) (g c) := by
  simp only [coord, half, root, map_mul, map_div₀, map_add, map_sub, map_one, map_ofNat]

lemma smooth {u v : ℂ} (h : v^2*(1+u^2) = 2*u) :
    A.Nonsingular (2*u) (2*v*(1+u^2)) := by
  apply smooth_iff.mpr
  linear_combination 4 * (1+u^2) * h

/-- Use the origin off the affine model, so the map is equivariant on all inputs. -/
def point (u v : ℂ) : APt :=
  if h : v^2*(1+u^2) = 2*u then Point.some _ _ (smooth h) else 0

lemma point_action (g : ℂ ≃+* ℂ) (u v : ℂ) :
    action g (point u v) = point (g u) (g v) := by
  have he : (g v)^2*(1+(g u)^2) = 2*g u ↔ v^2*(1+u^2) = 2*u := by
    have e : g (v^2*(1+u^2)) = g (2*u) ↔ v^2*(1+u^2) = 2*u := g.injective.eq_iff
    simpa only [map_mul, map_add, map_pow, map_one, map_ofNat] using e
  unfold point
  by_cases h : v^2*(1+u^2) = 2*u
  · rw [dite_eq_left h, dite_eq_left (he.mpr h), action_some, Point.some.injEq]
    simp only [map_mul, map_add, map_pow, map_one, map_ofNat, and_self]
  · rw [dite_eq_right h, dite_eq_right (mt he.mp h), map_zero]

/-- The line through P and (2,4) has third intersection Q. Using the
fixed cusp as the second summand also covers P = Q. -/
lemma secant {x y X Y : ℂ} (hp : A.Nonsingular x y) (hq : A.Nonsingular X Y)
    (hx : x ≠ 2) (hd : y+2*x ≠ 0)
    (hX : X*(y+2*x) = 2*(y-2*x)) (hY : Y*(2-x) = 2*X*(2+x)) :
    (Point.some x y hp : APt) + Point.some X Y hq = -cusp := by
  have hn := sub_ne_zero.mpr hx
  have hline : (y-4)^2 = (x+2+X)*(x-2)^2 := by
    apply mul_right_cancel₀ hd
    linear_combination (2*x+y-8) * smooth_iff.mp hp - (x-2)^2 * hX
  have hxx : ((y-4)/(x-2))^2-x-2 = X := by
    rw [div_pow, hline, mul_div_cancel_right₀ _ (pow_ne_zero 2 hn)]
    ring
  have hyy : (y-4)/(x-2)*(X-x)+y = Y := by
    field_simp
    linear_combination hX + hY
  have hpq : (Point.some x y hp : APt) + cusp = -Point.some X Y hq := by
    unfold cusp
    rw [Point.add_of_X_ne hx, Point.neg_some, Point.some.injEq]
    simp only [slope_of_X_ne hx, addY, negAddY, addX, negY, model_eq,
      zero_mul, add_zero, sub_zero, hxx, hyy, and_self]
  apply eq_neg_of_add_eq_zero_left
  rw [add_right_comm, hpq, neg_add_cancel]

lemma point_flip {u v U V : ℂ}
    (h : v^2*(1+u^2) = 2*u) (h' : V^2*(1+U^2) = 2*U)
    (hu : u ≠ 1) (hu' : 1+u ≠ 0) (hv : 1+v ≠ 0) (hv0 : v ≠ 0)
    (hU : U = rev v) (hV : V = rev u) :
    point u v + point U V = -cusp := by
  have hx : 2*u ≠ 2 := by
    intro e
    apply hu
    linear_combination e / 2
  have hden : 1+u^2 ≠ 0 := by
    intro e
    rw [e, mul_zero] at h
    have h0 : u = 0 := by linear_combination -h / 2
    rw [h0] at e
    norm_num at e
  have hd : 2*v*(1+u^2)+2*(2*u) ≠ 0 := by
    rw [← h, show 2*v*(1+u^2)+2*(v^2*(1+u^2)) =
      2*v*(1+u^2)*(1+v) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hv0) hden) hv
  have hUv : U*(1+v) = 1-v := by rw [hU, rev, div_mul_cancel₀ _ hv]
  have hVu : V*(1+u) = 1-u := by
    rw [hV, rev, div_mul_cancel₀ _ hu']
  unfold point
  rw [dite_eq_left h, dite_eq_left h']
  apply secant (smooth h) (smooth h') hx hd
  · linear_combination 4*v*(1+u^2) * hUv - 4*(U+1) * h
  · linear_combination 4*(1+u) * h' - 4*V*(1+U^2) * hVu

end Chain

open Chain

/-- The point on y² = x³ + 4x attached to four successive level coordinates. -/
def imagePoint (a b c d : ℂ) : APt := point (coord a b c) (coord b c d)

theorem imagePoint_action (g : ℂ ≃+* ℂ) (a b c d : ℂ) :
    action g (imagePoint a b c d) = imagePoint (g a) (g b) (g c) (g d) := by
  unfold imagePoint
  rw [point_action, coord_map, coord_map]

theorem imagePoint_flip {a b c d : ℂ} (ha : Good a) (hb : Good b) (hc : Good c)
    (hd : Good d) (hab : Link a b) (hbc : Link b c) (hcd : Link c d) :
    imagePoint a b c d + imagePoint (1-d) (1-c) (1-b) (1-a) = -cusp := by
  have hv : coord b c d ≠ 0 := by
    intro e
    have he := coord_sq hc hd hbc hcd
    rw [e, zero_pow (by decide)] at he
    have hs := root_sq hc hbc
    rw [← he, zero_pow (by decide)] at hs
    exact hb.1 hs.symm
  have hu := coord_ne ha hb hc hab hbc
  exact point_flip (curve hb hc hd hab hbc hcd)
    (curve hc.flip hb.flip ha.flip hcd.flip hbc.flip hab.flip)
    hu.1 hu.2 (coord_ne hb hc hd hbc hcd).2 hv
    (coord_flip hb hc hd hbc hcd) (coord_flip ha hb hc hab hbc)

end
end HqqTwin
end

section
/- The only Galois information needed for the trace is permutation of
the two labelled sets. No transitivity or class-field identification is
required. The second permutation reverses the four-term path. -/
namespace HqqTwin
noncomputable section
open Finset
open scoped Classical

lemma odd_fixed {s : Finset ℂ} {u : ℂ} (hu : u ∈ s) (f : ℂ → ℂ)
    (hm : ∀ x ∈ s, f x ∈ s) (hi : ∀ x ∈ s, f (f x) = x)
    (hf : ∀ x ∈ s, f x = x ↔ x = u) : Odd s.card := by
  have hzero : ∑ _x ∈ s.erase u, (1 : ZMod 2) = 0 := by
    refine sum_involution (fun x _ => f x) (fun _ _ => by decide) ?_ ?_ ?_
    · intro x hx _
      obtain ⟨hne,hx⟩ := mem_erase.mp hx
      exact mt (hf x hx).mp hne
    · intro x hx
      obtain ⟨hne,hx⟩ := mem_erase.mp hx
      refine mem_erase.mpr ⟨?_,hm x hx⟩
      intro he
      apply hne
      exact (hi x hx).symm.trans ((congrArg f he).trans ((hf u hu).mpr rfl))
    · exact fun x hx => hi x (mem_of_mem_erase hx)
  rw [← ZMod.natCast_eq_one_iff_odd]
  have h := sum_erase_add _ (fun _ : ℂ => (1 : ZMod 2)) hu
  rw [hzero, zero_add, sum_const, nsmul_eq_mul, mul_one] at h
  exact h.symm

lemma odd_multiple {G : Type} [AddCommGroup G] {x : G} (h : x+x+(x+x) = 0)
    {k : ℕ} (hk : Odd k) : k • (-x) = x ∨ k • (-x) = -x := by
  obtain ⟨n,rfl⟩ := hk
  have htwo : -(x+x) = x+x := neg_eq_of_add_eq_zero_left h
  rw [add_smul, mul_comm 2, mul_smul, two_smul, ← neg_add, htwo, one_smul]
  rcases Nat.even_or_odd n with ⟨j,hj⟩|⟨j,hj⟩
  · right
    rw [hj, add_smul, ← smul_add, h, smul_zero, zero_add]
  · left
    rw [hj, add_smul, mul_comm 2, mul_smul, two_smul, h, smul_zero, zero_add, one_smul]
    abel

private lemma permute_sum {s : Finset ℂ} {f : ℂ → ℂ} (hm : ∀ x ∈ s, f x ∈ s)
    (hi : Set.InjOn f s) (P : ℂ → APt) :
    (∑ x ∈ s, P (f x)) = ∑ x ∈ s, P x := by
  have he := card_image_iff.mpr hi
  have hu : s.image f = s :=
    eq_of_subset_of_card_le (image_subset_iff.mpr hm) he.ge
  rw [← sum_image hi, hu]

/-- A set of CM invariants with the two possible level directions. -/
structure PathData (M : Set ℂ) (C : ℂ → Prop) (nextJ t : ℂ → ℂ) (a b : ℂ) : Prop where
  finite : M.Finite
  odd : Odd ((finite.subset (Set.inter_subset_left (t := {j | C j}))).toFinset.card)
  step : ∀ j ∈ M, nextJ j ∈ M
  swap : ∀ j ∈ M, C (nextJ j) ↔ ¬C j
  inj : Set.InjOn nextJ M
  good : ∀ j ∈ M, Good (t j)
  link : ∀ j ∈ M, Link (t j) (t (nextJ j))
  same : ∀ g : ℂ ≃+* ℂ, g b = b → g a = a → ∀ j ∈ M,
    g j ∈ M ∧ (C (g j) ↔ C j) ∧ nextJ (g j) = g (nextJ j) ∧ t (g j) = g (t j)
  flip : ∀ g : ℂ ≃+* ℂ, g b = b → g a = -a → ∀ j ∈ M,
    g j ∈ M ∧ (C (g j) ↔ ¬C j) ∧ nextJ (g (nextJ j)) = g j ∧ g (t j) = 1 - t (g j)

namespace PathData

variable {p q : ℕ} {M : Set ℂ} {C : ℂ → Prop} {d t : ℂ → ℂ} {a b : ℂ}
variable (h : PathData M C d t a b)

def path (d t : ℂ → ℂ) (j : ℂ) : APt :=
  imagePoint (t j) (t (d j)) (t (d (d j))) (t (d (d (d j))))

include h in
private theorem fixed_path (g : ℂ ≃+* ℂ) (gb : g b = b) (ga : g a = a)
    {j : ℂ} (hj : j ∈ M) : action g (path d t j) = path d t (g j) := by
  have h₁ := h.step _ hj
  have h₂ := h.step _ h₁
  have h₃ := h.step _ h₂
  have eq := h.same g gb ga
  unfold path
  rw [imagePoint_action, (eq _ hj).2.2.1, (eq _ h₁).2.2.1, (eq _ h₂).2.2.1,
    (eq _ hj).2.2.2, (eq _ h₁).2.2.2, (eq _ h₂).2.2.2, (eq _ h₃).2.2.2]

include h in
private theorem reverse_path (g : ℂ ≃+* ℂ) (gb : g b = b) (ga : g a = -a)
    {j : ℂ} (hj : j ∈ M) :
    path d t (g (d (d (d j)))) + action g (path d t j) = -cusp := by
  have h₁ := h.step _ hj
  have h₂ := h.step _ h₁
  have h₃ := h.step _ h₂
  have eq := h.flip g gb ga
  have hstart := (eq _ h₃).1
  have ha := h.step _ hstart
  have hb := h.step _ ha
  have hc := h.step _ hb
  have hw := imagePoint_flip (h.good _ hstart) (h.good _ ha) (h.good _ hb) (h.good _ hc)
    (h.link _ hstart) (h.link _ ha) (h.link _ hb)
  unfold path
  rw [imagePoint_action, (eq _ hj).2.2.2, (eq _ h₁).2.2.2,
    (eq _ h₂).2.2.2, (eq _ h₃).2.2.2]
  rw [(eq _ h₂).2.2.1, (eq _ h₁).2.2.1, (eq _ hj).2.2.1] at hw ⊢
  exact hw

include h in
theorem trace (ha : a^2 = p) (hb : b^2 = -(q : ℂ))
    (hcusp : cusp+cusp+(cusp+cusp) = 0) : Trace p q := by
  let H : (M ∩ {j | C j}).Finite := h.finite.subset Set.inter_subset_left
  let s := H.toFinset
  have mem (j : ℂ) : j ∈ s ↔ j ∈ M ∧ C j := by simp [s]
  have odd : Odd s.card := h.odd
  let P := path d t
  refine ⟨a,b,ha,hb,∑ j ∈ s, P j,s.card • (-cusp),odd_multiple hcusp odd,?_⟩
  intro g gb
  constructor
  · intro ga
    have m (j) (hj : j ∈ s) : g j ∈ s := by
      obtain ⟨h₀,h₁⟩ := (mem j).mp hj
      have h' := h.same g gb ga j h₀
      exact (mem _).mpr ⟨h'.1, h'.2.1.mpr h₁⟩
    rw [map_sum, ← permute_sum m g.injective.injOn P]
    exact sum_congr rfl (fun j hj => h.fixed_path g gb ga ((mem j).mp hj).1)
  · intro ga
    let f := fun j => g (d (d (d j)))
    have m (j) (hj : j ∈ s) : f j ∈ s := by
      obtain ⟨h₀,hc⟩ := (mem j).mp hj
      have h₁ := h.step _ h₀
      have h₂ := h.step _ h₁
      have h' := h.flip g gb ga _ (h.step _ h₂)
      refine (mem _).mpr ⟨h'.1,h'.2.1.mpr ?_⟩
      rw [h.swap _ h₂, h.swap _ h₁, h.swap _ h₀]
      tauto
    have inj : Set.InjOn f s := by
      intro i hi j hj he
      have hi' := ((mem i).mp hi).1
      have hj' := ((mem j).mp hj).1
      exact h.inj hi' hj' (h.inj (h.step _ hi') (h.step _ hj')
        (h.inj (h.step _ (h.step _ hi')) (h.step _ (h.step _ hj')) (g.injective he)))
    rw [map_sum, ← permute_sum m inj P, ← sum_add_distrib, ← sum_const]
    exact sum_congr rfl (fun j hj => h.reverse_path g gb ga ((mem j).mp hj).1)

end PathData
end
end HqqTwin
end
