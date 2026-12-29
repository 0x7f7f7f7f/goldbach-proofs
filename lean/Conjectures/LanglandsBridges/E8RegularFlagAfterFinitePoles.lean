import Mathlib

namespace SF

abbrev Λ := Fin 8 → ℤ

def D (a b : Λ) : ℤ :=
  (∑ i : Fin 8, a i * b i) - a 0 * b 1 - a 0 * b 2 - a 2 * b 3 -
    a 0 * b 4 - a 4 * b 5 - a 5 * b 6 - a 6 * b 7

def θ : Λ := ![6,3,4,2,5,4,3,2]

-- Complete squares along the three arms, starting at their outer ends.
theorem squares (x : Λ) :
    120 * D x x =
      2 * (x 0)^2 + 30 * (2 * x 1 - x 0)^2 +
      10 * (3 * x 2 - 2 * x 0)^2 + 30 * (2 * x 3 - x 2)^2 +
      3 * (5 * x 4 - 4 * x 0)^2 + 5 * (4 * x 5 - 3 * x 4)^2 +
      10 * (3 * x 6 - 2 * x 5)^2 + 30 * (2 * x 7 - x 6)^2 := by
  norm_num [D, Fin.sum_univ_succ]
  ring

private theorem zero_squares (a b c d e f g h : ℤ)
    (hle : 2*a^2 + 30*b^2 + 10*c^2 + 30*d^2 + 3*e^2 + 5*f^2 + 10*g^2 + 30*h^2 ≤ 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 ∧ g = 0 ∧ h = 0 := by
  have ha := sq_nonneg a
  have hb := sq_nonneg b
  have hc := sq_nonneg c
  have hd := sq_nonneg d
  have he := sq_nonneg e
  have hf := sq_nonneg f
  have hg := sq_nonneg g
  have hh := sq_nonneg h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply sq_eq_zero_iff.mp <;> omega

theorem eq_zero_of_nonpos (x : Λ) (hx : D x x ≤ 0) : x = 0 := by
  have h := mul_nonpos_of_nonneg_of_nonpos (by norm_num : (0 : ℤ) ≤ 120) hx
  rw [squares] at h
  obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := zero_squares _ _ _ _ _ _ _ _ h
  have h1 : x 1 = 0 := by omega
  have h2 : x 2 = 0 := by omega
  have h3 : x 3 = 0 := by omega
  have h4 : x 4 = 0 := by omega
  have h5 : x 5 = 0 := by omega
  have h6 : x 6 = 0 := by omega
  have h7 : x 7 = 0 := by omega
  funext i
  fin_cases i
  · exact h₀
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7

theorem shift (x : Λ) : D (x - θ) (x - θ) = D x x + 1 - x 7 := by
  norm_num [D, θ, Fin.sum_univ_succ]
  ring

theorem top (x : Λ) (hx : x = 0 ∨ D x x = 1) (h : 2 ≤ x 7) : x = θ := by
  rcases hx with hx | hx
  · subst x
    norm_num at h
  apply sub_eq_zero.mp
  apply eq_zero_of_nonpos
  rw [shift, hx]
  omega



def e (i j : Fin 8) := if i = j then (1 : ℤ) else 0
def pair (x y : Λ) := D x y + D y x
def height (x : Λ) := ∑ j, x j

theorem simple (j : Fin 8) : D (e j) (e j) = 1 := by
  fin_cases j <;> norm_num [e,D,Fin.sum_univ_succ]

theorem decomp (x y : Λ) : pair x y = ∑ i, x i * pair (e i) y := by
  norm_num [pair,D,e,Fin.sum_univ_succ]
  ring

theorem highest (x : Λ) (hx : D x x = 1) (h : ∀ i, 0 ≤ pair (e i) x) : x = θ := by
  have hv : ∃ i, 0 < pair (e i) x := by
    by_contra! hn
    have hh := decomp x x
    have hz (i) : pair (e i) x = 0 := le_antisymm (hn i) (h i)
    simp only [hz,mul_zero,Finset.sum_const_zero] at hh
    unfold pair at hh
    omega
  obtain ⟨i,hi⟩ := hv
  have hθ (j) : 2 ≤ θ j := by fin_cases j <;> norm_num [θ]
  have he : pair θ x = x 7 := by
    norm_num [pair,D,θ,Fin.sum_univ_succ]
    ring
  apply top x (Or.inr hx)
  rw [← he, decomp]
  have hl : (2 : ℤ) ≤ θ i * pair (e i) x := by
    simpa using mul_le_mul (hθ i) (show 1 ≤ pair (e i) x by omega) (by norm_num) (by have := hθ i; omega)
  exact hl.trans (Finset.single_le_sum
    (f := fun j => θ j * pair (e j) x) (fun j _ => mul_nonneg (by have := hθ j; omega) (h j))
    (Finset.mem_univ i))

-- Raise a root along any simple root of negative pairing.
theorem raise (x : Λ) (hx : D x x = 1) (hpos : ∀ j, 0 ≤ x j)
    (i : Fin 8) (hi : pair (e i) x < 0) : D (x + e i) (x + e i) = 1 := by
  have he : D (x + e i) (x + e i) = 2 + pair (e i) x := by
    have hs := simple i
    simp only [pair,D,Pi.add_apply,Fin.sum_univ_succ] at hx hs ⊢
    linear_combination hx + hs
  have hn : 0 < D (x + e i) (x + e i) := by
    by_contra! ha
    have h := congrFun (eq_zero_of_nonpos _ ha) i
    simp [e] at h
    have := hpos i
    omega
  omega


def pos (r : Λ) := D r r = 1 ∧ ∀ i, 0 ≤ r i
def root (r : Λ) := pos r ∨ pos (-r)

theorem heightAdd (x y : Λ) : height (x+y) = height x + height y := by
  simp [height,Finset.sum_add_distrib]

theorem heightE (j : Fin 8) : height (e j) = 1 := by simp [height,e]

theorem heightNeg (x : Λ) : height (-x) = -height x := by simp [height]

theorem posE (i : Fin 8) : pos (e i) := by
  refine ⟨simple i,fun j => ?_⟩
  simp only [e]
  split <;> norm_num

theorem positive {x : Λ} (hx : pos x) : 0 < height x := by
  obtain ⟨hq,hn⟩ := hx
  have he : ∃ i, 0 < x i := by
    by_contra! hh
    have hz : x = 0 := funext fun i => le_antisymm (hh i) (hn i)
    simp [hz,D] at hq
  obtain ⟨i,hi⟩ := he
  exact hi.trans_le (Finset.single_le_sum (f := x) (fun j _ => hn j) (Finset.mem_univ _))

end SF

namespace SF

private theorem descentIndex {x : Λ} (hx : pos x) :
    ∃ i, 0 < pair (e i) x ∧ ∀ j, 0 ≤ (x - e i) j := by
  obtain ⟨i, hi⟩ : ∃ i, 0 < x i * pair (e i) x := by
    by_contra! hn
    have hs : pair x x ≤ 0 := by
      rw [decomp x x]
      exact Finset.sum_nonpos fun i _ => hn i
    rw [pair, hx.1] at hs
    omega
  have hp : 0 < pair (e i) x := by
    by_contra! h
    exact hi.not_ge (mul_nonpos_of_nonneg_of_nonpos (hx.2 i) h)
  have hn : 0 < x i := by
    by_contra! h
    exact hi.not_ge (mul_nonpos_of_nonpos_of_nonneg h hp.le)
  refine ⟨i, hp, fun j => ?_⟩
  by_cases hij : i = j
  · subst j
    simp only [Pi.sub_apply, e]
    omega
  · simpa [e, hij] using hx.2 j

theorem heightOne {x : Λ} (hx : pos x) (h : height x = 1) : ∃ i, x = e i := by
  obtain ⟨i, _, hn⟩ := descentIndex hx
  have hs := heightAdd (x - e i) (e i)
  rw [sub_add_cancel, h, heightE] at hs
  have hz : height (x - e i) = 0 := by omega
  unfold height at hz
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hn j)] at hz
  exact ⟨i, sub_eq_zero.mp (funext fun j => hz j (Finset.mem_univ j))⟩

theorem lowerRoot {x : Λ} (hx : pos x) (h : 1 < height x) :
    ∃ (i : Fin 8) (d : Λ), pos d ∧ d + e i = x ∧ pair x d = 1 := by
  obtain ⟨i, hp, hn⟩ := descentIndex hx
  have hq := hx.1
  have he : D (x - e i) (x - e i) = 2 - pair (e i) x := by
    have hs := simple i
    simp only [pair, D, Pi.sub_apply, Fin.sum_univ_succ] at hq hs ⊢
    linear_combination hq + hs
  have hd : 0 < D (x - e i) (x - e i) := by
    by_contra! hz
    have heq := sub_eq_zero.mp (eq_zero_of_nonpos _ hz)
    rw [heq, heightE] at h
    omega
  refine ⟨i, x - e i, ⟨by omega, hn⟩, sub_add_cancel _ _, ?_⟩
  have hh : pair x (x - e i) = 2 - pair (e i) x := by
    simp only [pair, D, Pi.sub_apply, Fin.sum_univ_succ] at hq ⊢
    linear_combination 2 * hq
  omega

theorem improve {x : Λ} (hx : root x) (hne : x ≠ θ) :
    ∃ i, pair x (e i) < 0 ∧ (x = -e i ∨ root (e i + x)) := by
  rcases hx with hx | hx
  · obtain ⟨i, hi⟩ : ∃ i, pair (e i) x < 0 := by
      by_contra! hn
      exact hne (highest x hx.1 hn)
    refine ⟨i, ?_, Or.inr (Or.inl ?_)⟩
    · simpa only [pair, add_comm] using hi
    · rw [add_comm (e i) x]
      exact ⟨raise x hx.1 hx.2 i hi, fun j => add_nonneg (hx.2 j) ((posE i).2 j)⟩
  · have hq : D x x = 1 := by
      simpa only [D, Pi.neg_apply, neg_mul_neg] using hx.1
    have hp (i : Fin 8) : pair x (e i) = D (e i + x) (e i + x) - 2 := by
      have hs := simple i
      simp only [pair, D, Pi.add_apply, Fin.sum_univ_succ] at hq hs ⊢
      linear_combination -hq - hs
    have ht := positive hx
    by_cases h : height (-x) = 1
    · obtain ⟨i, hi⟩ := heightOne hx h
      have he : x = -e i := by rw [← hi, neg_neg]
      refine ⟨i, ?_, Or.inl he⟩
      rw [hp, he, add_neg_cancel]
      norm_num [D]
    · obtain ⟨i, d, hd, hi, _⟩ := lowerRoot hx (by omega)
      have he : e i + x = -d := by
        rw [← neg_neg x, ← hi]
        abel
      refine ⟨i, ?_, Or.inr (Or.inr ?_)⟩
      · have hneg : D (-d) (-d) = 1 := by
          simpa only [D, Pi.neg_apply, neg_mul_neg] using hd.1
        rw [hp, he, hneg]
        norm_num
      · rwa [he, neg_neg]

end SF

namespace SF

theorem words {k : Type} [Field k] (sgn : Λ → Λ → k)
    (hs : ∀ r s, root r → root s → root (r+s) → sgn r s ≠ 0) : (by
  classical
  exact
    let f := fun r : Λ => if ∃ i, e i = r then (1 : k) else 0
    let lower := fun (g : Λ → k) (p : Λ × k) (r : Λ) =>
      if pos r then g r + (if pos (r-p.1) then
        p.2 * sgn p.1 (r-p.1) * g (r-p.1) else 0) else 0
    let word := fun w : List (Λ × k) => w.foldl lower f
    let valid := fun w : List (Λ × k) => ∀ p ∈ w, pos p.1
    (∀ w, valid w → ∀ i, word w (e i) = 1) ∧
    (∀ w, valid w → ∀ r, ¬ pos r → word w r = 0) ∧
    (∀ r : Λ, pos r → 1 < height r →
      ∃ (i : Fin 8) (d : Λ), pos d ∧ d + e i = r ∧ pair r d = 1 ∧
        ∀ w, (valid w → ∀ t : k,
          word (w ++ [(d,t)]) r = word w r + t * sgn d (e i)) ∧
          (valid w → ∃! t : k, word (w ++ [(d,t)]) r = 0))) := by
  classical
  intro f lower word valid
  have preserve (w : List (Λ × k)) : valid w → ∀ g : Λ → k,
      (∀ i, g (e i) = 1) → (∀ r, ¬ pos r → g r = 0) →
      (∀ i, w.foldl lower g (e i) = 1) ∧
      (∀ r, ¬ pos r → w.foldl lower g r = 0) := by
    induction w with
    | nil => exact fun _ _ hg hz => ⟨hg,hz⟩
    | cons p w ih =>
      intro hw g hg _
      have hp : pos p.1 := hw p (by simp)
      have hrest : valid w := fun q hq => hw q (List.mem_cons_of_mem _ hq)
      rw [List.foldl_cons]
      refine ih hrest (lower g p) ?_ ?_
      · intro i
        have hn : ¬ pos (e i - p.1) := by
          intro h
          have he := heightAdd (e i - p.1) p.1
          rw [sub_add_cancel,heightE] at he
          have h₁ := positive h
          have h₂ := positive hp
          omega
        simp only [lower,posE i,hn,↓reduceIte,add_zero,hg]
      · intro r hr
        simp only [lower,hr,↓reduceIte]
  have values (w : List (Λ × k)) (hw : valid w) :
      (∀ i, word w (e i) = 1) ∧ (∀ r, ¬ pos r → word w r = 0) := by
    refine preserve w hw f ?_ ?_
    · intro i
      have he : ∃ j, e j = e i := ⟨i,rfl⟩
      simp only [f,he,↓reduceIte]
    · intro r hr
      have hn : ¬ ∃ i, e i = r := by
        rintro ⟨i,rfl⟩
        exact hr (posE i)
      simp only [f,hn,↓reduceIte]
  refine ⟨fun w hw => (values w hw).1, fun w hw => (values w hw).2, ?_⟩
  intro r hr hh
  obtain ⟨i,d,hd,he,hpair⟩ := lowerRoot hr hh
  have hdiff : r-d = e i := by rw [← he,add_sub_cancel_left]
  have hsg : sgn d (e i) ≠ 0 :=
    hs d (e i) (Or.inl hd) (Or.inl (posE i)) (by rw [he]; exact Or.inl hr)
  refine ⟨i,d,hd,he,hpair,?_⟩
  intro w
  have step (hw : valid w) (t : k) :
      word (w ++ [(d,t)]) r = word w r + t * sgn d (e i) := by
    change (w ++ [(d,t)]).foldl lower f r = _
    rw [List.foldl_append]
    change lower (word w) (d,t) r = _
    simp only [lower,hr,hdiff,posE i,↓reduceIte,(values w hw).1,mul_one]
  refine ⟨step,?_⟩
  intro hw
  refine ⟨-(word w r) / sgn d (e i), ?_, ?_⟩
  · dsimp only
    rw [step hw,div_mul_cancel₀ _ hsg,add_neg_cancel]
  · intro t ht
    rw [step hw] at ht
    apply (eq_div_iff hsg).mpr
    linear_combination ht

end SF

namespace SF

theorem normRoot {r : Λ} (hr : root r) : D r r = 1 := by
  rcases hr with hr | hr
  · exact hr.1
  · simpa only [D, Pi.neg_apply, neg_mul_neg] using hr.1

theorem thetaPair (s : Λ) : pair θ s = s 7 := by
  norm_num [θ,pair,D,Fin.sum_univ_succ]
  ring

theorem noRaise {s : Λ} (hs : pos s) : ¬ root (s + θ) := by
  intro h
  have he : D (s + θ) (s + θ) = D s s + 1 + s 7 := by
    norm_num [θ,D,Fin.sum_univ_succ]
    ring
  rw [normRoot h,hs.1] at he
  have := hs.2 7
  omega

theorem negTop {s : Λ} (hs : root s) (hn : s 7 ≤ -2) : s = -θ := by
  have hD : D (-s) (-s) = 1 := by
    simpa only [D,Pi.neg_apply,neg_mul_neg] using normRoot hs
  have he := top (-s) (Or.inr hD) (by rw [Pi.neg_apply]; omega)
  rw [← he,neg_neg]

theorem classify {k : Type} [Field k] (sgn : Λ → Λ → k)
    (hs : ∀ r s, root r → root s → root (r+s) → sgn r s ≠ 0)
    (r : Λ) (g : Λ → k) (a : k) (d : Λ → k) (tail : Λ → Polynomial k)
    (hr : root r) (he : ∀ i, g (e i) = 1) (hz : ∀ s, ¬pos s → g s = 0)
    (hd : ∀ s, 11 < -(height s) → d s = 0) : (by
  classical
  exact
    let X : Polynomial k := Polynomial.X
    let C := fun x : k => (Polynomial.C x : Polynomial k)
    let critical := g (-r) = 0 ∧ d (-r) = 0 ∧
      ∀ s, pos s → root (s+r) → sgn s r * g s = 0
    let jet := fun s : Λ =>
      C (g s) + X * C (d s + (if root (s+r) then
        a * sgn (-r) (s+r) * g (s+r) else 0)) + X^2 * tail s
    let integral := ∀ s, root s → X ^ (-(pair r s)).toNat ∣ jet s
    (critical ↔ r = θ) ∧ (integral ↔ r = θ) ∧
      (critical → r 7 ≠ 0 ∧ (r 6 ≠ 0 ∨ r 7 ≠ 0))) := by
  classical
  intro X C critical jet integral
  have hg : g (-θ) = 0 := hz _ (fun h => by have := h.2 7; norm_num [θ] at this)
  have hd' : d (-θ) = 0 := hd _ (by norm_num [height,θ,Fin.sum_univ_succ])
  have hcrit : critical ↔ r = θ := by
    constructor
    · intro hc
      by_contra hn
      obtain ⟨i,_,h⟩ := improve hr hn
      rcases h with h|h
      · have h' := hc.1
        rw [h, neg_neg, he] at h'
        exact one_ne_zero h'
      · exact mul_ne_zero (hs _ _ (Or.inl (posE i)) hr h) (by rw [he]; exact one_ne_zero)
          (hc.2.2 _ (posE i) h)
    · intro h
      unfold critical
      rw [h]
      exact ⟨hg,hd',fun _ hp ht => (noRaise hp ht).elim⟩
  refine ⟨hcrit,⟨?_,?_⟩,?_⟩
  · intro hn
    by_contra h
    obtain ⟨i,hi,_⟩ := improve hr h
    have hi' : 0 < (-(pair r (e i))).toNat := by omega
    have div : X ∣ jet (e i) := dvd_trans (dvd_pow_self _ hi'.ne') (hn _ (Or.inl (posE i)))
    obtain ⟨q,hq⟩ := div
    have hh := congrArg (Polynomial.eval (0:k)) hq
    simp [jet,C,X,he] at hh
  · intro h
    unfold integral jet
    rw [h]
    intro s hs'
    rw [thetaPair]
    by_cases ht : 0 ≤ s 7
    · rw [show (-(s 7)).toNat = 0 by omega, pow_zero]
      exact one_dvd _
    have gs : g s = 0 := hz s fun hp => ht (hp.2 7)
    by_cases hn : s 7 ≤ -2
    · have heq := negTop hs' hn
      have pow : (-(s 7)).toNat = 2 := by rw [heq]; norm_num [θ]
      have zero : ¬root (0 : Λ) := by
        intro hr'
        have := normRoot hr'
        norm_num [D] at this
      rw [pow,gs,heq,hd',neg_add_cancel]
      simp [zero,C]
    · rw [show (-(s 7)).toNat = 1 by omega, pow_one, gs]
      simp only [C,map_zero,zero_add]
      exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 2 ≠ 0)) _)
  · intro h
    rw [hcrit.mp h]
    norm_num [θ]

end SF

namespace SF

-- Index the seven edges by their larger endpoint.
private def parent (i : Fin 7) : Fin 8 := ![0, 0, 2, 0, 4, 5, 6] i

private def edge (i : Fin 7) : Λ := e i.succ + e (parent i)

private lemma parent_lt (i : Fin 7) : parent i < i.succ := by
  fin_cases i <;> decide

private lemma edge_inj : Function.Injective edge := by
  have aux (i j : Fin 7) (he : edge i = edge j) : i.succ ≤ j.succ := by
    by_contra! h
    have hi := (parent_lt i).ne
    have hj := ((parent_lt j).trans h).ne
    have hh := congrFun he i.succ
    simp [edge, e, hi, hj, h.ne] at hh
  intro i j he
  have hs := le_antisymm (aux i j he) (aux j i he.symm)
  exact Fin.ext (Nat.succ.inj (congrArg Fin.val hs))

private lemma edge_pos (i : Fin 7) : pos (edge i) := by
  constructor
  · fin_cases i <;> norm_num [edge, parent, D, e, Fin.sum_univ_succ]
  · intro j
    exact add_nonneg ((posE i.succ).2 j) ((posE (parent i)).2 j)

private lemma edge_height (i : Fin 7) : height (edge i) = 2 := by
  rw [edge, heightAdd, heightE, heightE]
  norm_num

-- Check the norm on pairs of basis vectors. Both orders give the same edge.
private lemma adjacent (i j : Fin 8) (h : D (e i + e j) (e i + e j) = 1) :
    ∃ k : Fin 7, (i = k.succ ∧ j = parent k) ∨ (j = k.succ ∧ i = parent k) := by
  norm_num [D, Fin.sum_univ_succ, Pi.add_apply] at h
  revert h
  fin_cases i <;> fin_cases j <;> decide

private lemma two_edges {x : Λ} (hx : pos x) (hh : height x = 2) :
    ∃ k, x = edge k := by
  obtain ⟨i, d, hd, he, _⟩ := lowerRoot hx (by omega)
  have hd₁ : height d = 1 := by
    rw [← he, heightAdd, heightE] at hh
    omega
  obtain ⟨j, hj⟩ := heightOne hd hd₁
  rw [hj] at he
  have hnorm := hx.1
  rw [← he] at hnorm
  obtain ⟨k, hk⟩ := adjacent j i hnorm
  refine ⟨k, ?_⟩
  rw [← he, edge]
  rcases hk with ⟨hj', hi'⟩ | ⟨hi', hj'⟩
  · rw [hj', hi']
  · rw [hi', hj', add_comm]

/-- Count a negative height by matching it with an explicit enumeration
of all positive roots of the opposite height. -/
private lemma negative_count {n d : ℕ} (roots : Fin n → Λ)
    (hinj : Function.Injective roots) (hall : ∀ r, SF.root r ↔ ∃ i, roots i = r)
    (k : ℤ) (hk : 0 < k) (u : Fin d → Λ)
    (hu : Function.Injective u) (hp : ∀ i, pos (u i)) (hh : ∀ i, height (u i) = k)
    (hc : ∀ x : Λ, pos x → height x = k → ∃ i, x = u i) :
    (∑ i, if height (roots i) = -k then (1 : ℕ) else 0) = d := by
  have hneg (j : Fin d) : SF.root (-(u j)) := Or.inr (by rw [neg_neg]; exact hp j)
  choose index hindex using fun j => (hall _).mp (hneg j)
  have hidx : Function.Injective index := by
    intro a b he
    apply hu
    apply neg_injective
    rw [← hindex, ← hindex, he]
  have hterm (i : Fin n) : (if height (roots i) = -k then (1 : ℕ) else 0) =
      ∑ j, if index j = i then (1 : ℕ) else 0 := by
    by_cases hi : height (roots i) = -k
    · have hpos : pos (-(roots i)) := by
        have hr : pos (roots i) ∨ pos (-(roots i)) := (hall _).mpr ⟨i, rfl⟩
        apply hr.resolve_left
        intro h
        have := positive h
        omega
      obtain ⟨j, hj⟩ := hc _ hpos (by rw [heightNeg, hi, neg_neg])
      have he : index j = i := hinj (by rw [hindex, ← hj, neg_neg])
      simp only [hi,↓reduceIte]
      rw [← he]
      simp [hidx.eq_iff]
    · have hn (j : Fin d) : index j ≠ i := by
        intro he
        apply hi
        rw [← he, hindex, heightNeg, hh]
      simp [hi, hn]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  simp

theorem counts : (by
  classical
  exact
    ∀ (n : ℕ) (roots : Fin n → Λ),
          Function.Injective roots →
          (∀ r, (SF.root r ↔ ∃ i, roots i = r)) →
          let dim := fun r : Λ =>
            if 0 < height r then 29 - height r else 28 - height r
          let cell := fun (b : Bool) (r : Λ) (j : ℤ) =>
            if b = true ∧ height r = -1 then (0 : ℕ) else
              if j = 2 * (dim r - (if b = true ∧ height r < -1 then 1 else 0))
              then 1 else 0
          ∀ p : Bool → ℕ → ℤ → ℕ,
            (∀ b j, p b 0 j = 0) →
            (∀ b (i : Fin n) (j : ℤ),
              p b (i.val+1) j ≤ p b i.val j + cell b (roots i) j ∧
              p b i.val j + cell b (roots i) j ≤
                p b (i.val+1) j + p b i.val (j-1) + cell b (roots i) (j+1)) →
            (∀ b j, p b n j = ∑ i, cell b (roots i) j) ∧
            (∀ b j, (Odd j → p b n j = 0)) ∧
            p false n 58 = 8 ∧ p false n 60 = 7 ∧ p true n 58 = 7) := by
  classical
  intro n roots hinj hall dim cell p hzero hstep
  have hcell (b : Bool) (x : Λ) (j : ℤ) (hj : Odd j) : cell b x j = 0 := by
    obtain ⟨k, hk⟩ := hj
    unfold cell
    split_ifs <;> omega
  have hodd (b : Bool) (j : ℤ) (hj : Odd j) (m : ℕ) (hm : m ≤ n) : p b m j = 0 := by
    induction m with
    | zero => exact hzero b j
    | succ m ih =>
      let i : Fin n := ⟨m, hm⟩
      have h : p b (m+1) j ≤ p b m j + cell b (roots i) j := (hstep b i j).1
      rw [ih (by omega), hcell b _ j hj] at h
      omega
  -- At even degree the two neighboring terms vanish, so no cancellation occurs.
  have hrec (b : Bool) (i : Fin n) (j : ℤ) :
      p b (i.val+1) j = p b i.val j + cell b (roots i) j := by
    obtain ⟨h₁, h₂⟩ := hstep b i j
    refine le_antisymm h₁ ?_
    by_cases ho : Odd j
    · rw [hodd b j ho i.val i.isLt.le, hcell b _ j ho]
      omega
    · have hmod : j % 2 = 0 := by
        by_contra h
        exact ho ⟨j / 2, by omega⟩
      have hm : Odd (j-1) := ⟨j / 2 - 1, by omega⟩
      have hp : Odd (j+1) := ⟨j / 2, by omega⟩
      rw [hodd b (j-1) hm i.val i.isLt.le, hcell b _ (j+1) hp] at h₂
      omega
  have hsum (b : Bool) (j : ℤ) : p b n j = ∑ i, cell b (roots i) j := by
    let diff := fun i : ℕ => p b (i+1) j - p b i j
    have ht (m : ℕ) (hm : m ≤ n) : p b m j = ∑ i ∈ Finset.range m, diff i := by
      induction m with
      | zero => simp [hzero]
      | succ m ih =>
        rw [Finset.sum_range_succ, ← ih (by omega)]
        have h : p b (m+1) j = p b m j + cell b (roots ⟨m, hm⟩) j := hrec b ⟨m, hm⟩ j
        unfold diff
        omega
    rw [ht n le_rfl, ← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i _
    change p b (i.val+1) j - p b i.val j = _
    rw [hrec]
    omega
  have he : Function.Injective e := by
    intro i j heq
    by_contra hne
    have h := congrFun heq j
    simp [e, hne] at h
  have hone := negative_count roots hinj hall 1 (by decide) e he posE heightE
    (fun _ hx hh => heightOne hx hh)
  have htwo := negative_count roots hinj hall 2 (by decide) edge edge_inj edge_pos edge_height
    (fun _ hx hh => two_edges hx hh)
  refine ⟨hsum, fun b j hj => hodd b j hj n le_rfl, ?_, ?_, ?_⟩
  · rw [hsum, ← hone]
    apply Finset.sum_congr rfl
    intro i _
    simp [cell, dim]
    split_ifs <;> omega
  · rw [hsum, ← htwo]
    apply Finset.sum_congr rfl
    intro i _
    simp [cell, dim]
    split_ifs <;> omega
  · rw [hsum, ← htwo]
    apply Finset.sum_congr rfl
    intro i _
    simp [cell, dim]
    split_ifs <;> omega

end SF

theorem Conjectures.LanglandsBridges.E8RegularFlagAfterFinitePoles : (by
  classical
  exact
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k 3],
      let I := Fin 8
      let V := I → ℤ
      let ht := fun r : V => ∑ i, r i
      let norm := fun r : V =>
        (∑ i, (r i)^2) - r 0*(r 1+r 2+r 4) - r 2*r 3 -
          r 4*r 5 - r 5*r 6 - r 6*r 7
      let pos := fun r : V => norm r = 1 ∧ ∀ i, 0 ≤ r i
      let root := fun r : V => pos r ∨ pos (-r)
      let pairing := fun r s : V => norm (r+s) - norm r - norm s
      let θ : V := ![6,3,4,2,5,4,3,2]
      let θ₆ : V := ![3,2,2,1,2,1,0,0]
      let simple := fun i : I => (Pi.single i (1 : ℤ) : V)
      let f := fun r : V => if ∃ i, simple i = r then (1 : k) else 0
      let R := Polynomial k
      let X : R := Polynomial.X
      let C := fun x : k => (Polynomial.C x : R)
      ∀ (sgn : V → V → k),
        (∀ r s, (root r → root s → root (r+s) → sgn r s ≠ 0)) →
        let lower := fun (g : V → k) (p : V × k) (r : V) =>
          if pos r then g r + (if pos (r-p.1) then
            p.2 * sgn p.1 (r-p.1) * g (r-p.1) else 0) else 0
        let word := fun w : List (V × k) => w.foldl lower f
        let valid := fun w : List (V × k) => ∀ p ∈ w, pos p.1
        let arc := fun (c : R) (s : V) =>
          C (f s) + if s = -θ₆ then c else 0
        let pole := fun (c : R) (z : k) (s : V) =>
          X * arc c s + C (z * sgn θ (s-θ)) * arc c (s-θ)
        (∀ (c : R) (z : k), arc c (-θ) = 0 ∧
          ∀ s, (root s → pole c z s = X * arc c s)) ∧
        (∀ w, (valid w → ∀ i, word w (simple i) = 1)) ∧
        (∀ r : V, (pos r → 1 < ht r →
          ∃ (i : I) (d : V), pos d ∧ d + simple i = r ∧ pairing r d = 1 ∧
            ∀ w, (valid w → ∀ t : k,
              word (w ++ [(d,t)]) r = word w r + t * sgn d (simple i)) ∧
              (valid w → ∃! t : k, word (w ++ [(d,t)]) r = 0))) ∧
        (∀ (r : V) (w : List (V × k)) (a : k) (d : V → k)
          (tail : V → R), (root r → valid w →
          (∀ s, (11 < -(ht s) → d s = 0)) →
          let g := word w
          let critical := g (-r) = 0 ∧ d (-r) = 0 ∧
            ∀ s, (pos s → root (s+r) → sgn s r * g s = 0)
          let jet := fun s : V =>
            C (g s) + X * C (d s + (if root (s+r) then
              a * sgn (-r) (s+r) * g (s+r) else 0)) + X^2 * tail s
          let integral := ∀ s, (root s → X ^ (-(pairing r s)).toNat ∣ jet s)
          (critical ↔ r = θ) ∧ (integral ↔ r = θ) ∧
            (critical → r 7 ≠ 0 ∧ (r 6 ≠ 0 ∨ r 7 ≠ 0)))) ∧
        ∀ (n : ℕ) (roots : Fin n → V),
          Function.Injective roots →
          (∀ r, (root r ↔ ∃ i, roots i = r)) →
          let dim := fun r : V =>
            if 0 < ht r then 29 - ht r else 28 - ht r
          let cell := fun (b : Bool) (r : V) (j : ℤ) =>
            if b = true ∧ ht r = -1 then (0 : ℕ) else
              if j = 2 * (dim r - (if b = true ∧ ht r < -1 then 1 else 0))
              then 1 else 0
          ∀ p : Bool → ℕ → ℤ → ℕ,
            (∀ b j, p b 0 j = 0) →
            (∀ b (i : Fin n) (j : ℤ),
              p b (i.val+1) j ≤ p b i.val j + cell b (roots i) j ∧
              p b i.val j + cell b (roots i) j ≤
                p b (i.val+1) j + p b i.val (j-1) + cell b (roots i) (j+1)) →
            (∀ b j, p b n j = ∑ i, cell b (roots i) j) ∧
            (∀ b j, (Odd j → p b n j = 0)) ∧
            p false n 58 = 8 ∧ p false n 60 = 7 ∧ p true n 58 = 7) := by
  classical
  intro k _ _ _ I V ht norm pos root pairing θ θ₆ simple f R X C sgn hs
    lower word valid arc pole
  have hnorm (x : V) : norm x = SF.D x x := by
    simp only [norm,SF.D,sq]
    ring
  have hp : pos = SF.pos := by
    funext x
    simp only [pos,SF.pos,hnorm,I]
  have hr : root = SF.root := by
    funext x
    simp only [root,hp,SF.root]
  have hpair : pairing = SF.pair := by
    funext x y
    have aux (a b : SF.Λ) : SF.D (a+b) (a+b) - SF.D a a - SF.D b b = SF.pair a b := by
      simp only [SF.pair,SF.D,Pi.add_apply,Fin.sum_univ_succ]
      ring
    simp only [pairing,hnorm]
    exact aux x y
  have he : simple = SF.e := by
    funext i j
    simp only [simple,Pi.single_apply,SF.e,eq_comm]
  rw [hr] at hs
  have hwords := SF.words sgn hs
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro c z
    have notSimple : ¬∃ i, simple i = -θ := by
      rintro ⟨i,hi⟩
      rw [he] at hi
      have h := (SF.posE i).2 7
      rw [hi] at h
      change 0 ≤ (-2:ℤ) at h
      omega
    have distinct : -θ ≠ -θ₆ := by
      intro h
      have := congrFun h 7
      change (-2:ℤ) = 0 at this
      omega
    refine ⟨by simp [arc,C,f,notSimple,distinct],?_⟩
    intro s h
    rw [hr] at h
    have noSimple : ¬∃ i, simple i = s - θ := by
      rintro ⟨i,hi⟩
      rw [he] at hi
      exact SF.noRaise (SF.posE i) (by change SF.root (SF.e i + θ); rw [hi, sub_add_cancel]; exact h)
    have noExtra : s - θ ≠ -θ₆ := by
      intro h'
      have hh : s = -θ₆ + θ := sub_eq_iff_eq_add.mp h'
      have bad := SF.normRoot h
      rw [hh] at bad
      have neq : SF.D (-![3,2,2,1,2,1,0,0]+SF.θ) (-![3,2,2,1,2,1,0,0]+SF.θ) ≠ 1 := by
        norm_num [SF.D,SF.θ,Fin.sum_univ_succ]
      exact neq bad
    have vanish : arc c (s-θ) = 0 := by simp [arc,C,f,noSimple,noExtra]
    simp only [pole,vanish,mul_zero,add_zero]
  · simp only [word,valid,lower,f,he,hp]
    exact hwords.1
  · simp only [word,valid,lower,f,he,hp,hpair]
    exact hwords.2.2
  · simp only [word,valid,lower,f,he,hr,hp,hpair]
    intro r w a d tail h hw hd
    exact SF.classify sgn hs r _ a d tail h (hwords.1 w hw) (hwords.2.1 w hw) hd
  · rw [hr]
    exact SF.counts
