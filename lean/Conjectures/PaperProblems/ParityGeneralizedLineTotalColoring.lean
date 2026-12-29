import Mathlib

/-!
# Locally irregular total coloring with two generalized line graph classes

Source problem: Baudon, Bensmail, Przybyło and Woźniak (2015),
as stated in Flaszczyńska et al., arXiv:2603.13178, Conjecture 4.
Here only the induced graphs of the two degree parities have to be
generalized line graphs. No proper total coloring is required.

The endpoint incidence identity and private-pair columns are described
by Kecai Deng, A cut criterion for total weight choosability, v1, section 3,
proof of Theorem 1.2 (p. 4), https://hexagonmath.org/pdf/2612.10220v1 .
Equation (4) there gives the corresponding quadratic cut identity.
The weight-choosability conclusion there concerns a different coloring
condition. The proof below establishes its own integral cut bounds.

We use alternating trails, an integer Gram factorization, a threshold
labeling on each shore and a degree-bounded orientation of the crossing
edges. A final vertex choice realizes the exact labels.
-/

namespace TotalStars

open Finset

variable {U V : Type*}

private def value (p : V → Bool) (v : V) : ℤ := if p v then -1 else 1

private def row (C : U → Finset V) (p : V → Bool) (u : U) : ℤ :=
  ∑ v ∈ C u, value p v

private def energy [Fintype U] (C : U → Finset V) (p : V → Bool) : ℤ :=
  ∑ u : U, (row C p u) ^ 2

private def optimal [Fintype U] (C : U → Finset V) (p : V → Bool) : Prop :=
  ∀ q, energy C p ≤ energy C q

private def exceptional [Fintype U] (C : U → Finset V) (u : U) : Prop :=
  ∃ p, optimal C p ∧ 2 ≤ row C p u

private theorem even_row (C : U → Finset V) (p : V → Bool) (u : U)
    (h : row C p u = 2) : Even (C u).card := by
  have eq : row C p u + 2 * (((C u).filter fun v => p v).card : ℤ) = ((C u).card : ℤ) := by
    calc
      _ = ∑ _v ∈ C u, (1 : ℤ) := by
        unfold row
        rw [natCast_card_filter, mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun v _ => ?_
        cases hv : p v <;> norm_num [value, hv]
      _ = _ := by simp
  rw [Nat.even_iff]
  omega

private theorem complement [Fintype U] {C : U → Finset V} {p : V → Bool} (h : optimal C p) :
    optimal C (fun v => !(p v)) ∧ ∀ u, row C (fun v => !(p v)) u = -row C p u := by
  have e (u : U) : row C (fun v => !(p v)) u = -row C p u := by
    unfold row
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun v _ => ?_
    cases hv : p v <;> simp [value, hv]
  refine ⟨fun q => ?_, e⟩
  simpa only [energy, e, neg_sq] using h q

variable [DecidableEq V]

private def change (p : V → Bool) (F : Finset V) (v : V) : Bool :=
  if v ∈ F then !(p v) else p v

private def charge (C : U → Finset V) (p : V → Bool) (F : Finset V) (u : U) : ℤ :=
  ∑ v ∈ F, if v ∈ C u then value p v else 0

private theorem charge_row (C : U → Finset V) (p : V → Bool) (F : Finset V) (u : U) :
    charge C p F u = ∑ v ∈ C u, if v ∈ F then value p v else 0 := by
  unfold charge
  rw [← sum_filter, ← sum_filter]
  have he : F.filter (fun v => v ∈ C u) = (C u).filter (fun v => v ∈ F) := by
    ext v
    simp [and_comm]
  rw [he]

private theorem row_change (C : U → Finset V) (p : V → Bool) (F : Finset V) (u : U) :
    row C (change p F) u = row C p u - 2 * charge C p F u := by
  unfold row
  rw [charge_row, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun v _ => ?_
  by_cases hv : v ∈ F <;> cases h : p v <;> norm_num [value, change, hv, h]

private theorem charge_insert (C : U → Finset V) (p : V → Bool) {F : Finset V}
    {v : V} (hv : v ∉ F) (a : U) :
    charge C p (insert v F) a =
      (if v ∈ C a then value p v else 0) + charge C p F a := by
  exact sum_insert hv

variable [DecidableEq U]

/-- Only the two endpoint charges matter. The initial endpoint carries +1. -/
private def trail (C : U → Finset V) (p : V → Bool) (u : U)
    (F : Finset V) (w : U) (t : ℤ) : Prop :=
  ∀ a, charge C p F a = (if a = u then 1 else 0) + (if a = w then t else 0)

/-- Record an initial segment reaching the other endpoint of each used column at the start. -/
private def reachable (C : U → Finset V) (p : V → Bool) (u : U) (F : Finset V) : Prop :=
  (∃ w t, (t = 1 ∨ t = -1) ∧ trail C p u F w t) ∧
    ∀ v ∈ F, v ∈ C u → ∃ y, y ≠ u ∧ v ∈ C y ∧
      ∃ P ⊆ F, ∃ s, (s = 1 ∨ s = -1) ∧ trail C p u P y s

private theorem empty_reachable (C : U → Finset V) (p : V → Bool) (u : U) :
    reachable C p u ∅ := by
  refine ⟨⟨u, -1, Or.inr rfl, fun a => ?_⟩, by simp⟩
  by_cases h : a = u <;> simp [charge, h]

variable [Fintype U]

private theorem energy_trail {C : U → Finset V} {p : V → Bool} {F : Finset V}
    {u w : U} {t : ℤ} (h : trail C p u F w t) :
    energy C (change p F) =
      energy C p + 4 * (1 - row C p u) + 4 * t * (t - row C p w) +
        (if u = w then 8 * t else 0) := by
  have step (a : U) :
      (row C (change p F) a) ^ 2 =
        (row C p a) ^ 2 + (if a = u then 4 * (1 - row C p u) else 0) +
          (if a = w then 4 * t * (t - row C p w) else 0) +
          (if a = u then (if u = w then 8 * t else 0) else 0) := by
    rw [row_change, h a]
    by_cases ha : a = u
    · subst a
      by_cases hw : u = w
      · subst w
        simp
        ring
      · simp [hw]
        ring
    · by_cases hw : a = w
      · subst a
        simp [ha]
        ring
      · simp [ha, hw]
  unfold energy
  simp_rw [step]
  simp [sum_add_distrib]

/-- If the trail cannot be extended, it closes with two positive incidences at u.
Its end cannot be stranded at an odd row, by minimality of the squared imbalance. -/
private theorem stop_or_extend {C : U → Finset V} {p : V → Bool} {F : Finset V}
    {u w : U} {t : ℤ} (hp : optimal C p) (hu : 2 ≤ row C p u)
    (ht : t = 1 ∨ t = -1) (h : trail C p u F w t) :
    (row C p u = 2 ∧ C u ⊆ F ∧ trail C p u F u 1) ∨
      ∃ v ∈ C w, v ∉ F ∧ value p v = -t := by
  by_cases ex : ∃ v ∈ C w, v ∉ F ∧ value p v = -t
  · exact Or.inr ex
  left
  have rem (v : V) (hv : v ∈ C w) (hn : v ∉ F) : value p v = t := by
    have he : value p v ≠ -t := fun ef => ex ⟨v, hv, hn, ef⟩
    have hs : value p v = 1 ∨ value p v = -1 := by
      unfold value
      split <;> simp
    omega
  have eq : row C p w =
      charge C p F w + (((C w).filter fun v => v ∉ F).card : ℤ) * t := by
    unfold row
    rw [charge_row, natCast_card_filter, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun v hv => ?_
    by_cases hn : v ∈ F
    · simp [hn]
    · simp [hn, rem v hv hn]
  rw [h w] at eq
  have cost := hp (change p F)
  rw [energy_trail h] at cost
  by_cases hw : u = w
  · subst w
    rcases ht with rfl | rfl
    · simp at eq cost
      have zero : ((C u).filter fun v => v ∉ F).card = 0 := by omega
      refine ⟨by omega, ?_, h⟩
      intro v hv
      by_contra hn
      have hm : v ∈ (C u).filter (fun x => x ∉ F) := mem_filter.mpr ⟨hv, hn⟩
      rw [card_eq_zero.mp zero] at hm
      exact notMem_empty v hm
    · simp at eq
      omega
  · rcases ht with rfl | rfl <;> simp [hw, Ne.symm hw] at eq cost <;> omega

private theorem two_only {C : U → Finset V}
    (htwo : ∀ v, (univ.filter fun a => v ∈ C a).card ≤ 2)
    {v : V} {w y : U} (hwy : w ≠ y) (hw : v ∈ C w) (hy : v ∈ C y)
    (a : U) (ha : v ∈ C a) : a = w ∨ a = y := by
  by_contra! hn
  have hs : ({a, w, y} : Finset U) ⊆ univ.filter (fun x => v ∈ C x) := by
    intro b hb
    simp only [mem_insert, mem_singleton] at hb
    rcases hb with rfl | rfl | rfl <;> simp [ha, hw, hy]
  have hc := (card_le_card hs).trans (htwo v)
  simp [hn.1, hn.2, hwy] at hc

private theorem extend_reachable {C : U → Finset V}
    (htwo : ∀ v, (univ.filter fun a => v ∈ C a).card ≤ 2)
    {p : V → Bool} {F : Finset V} {u w : U} {t : ℤ}
    (hp : optimal C p) (hu : 2 ≤ row C p u) (ht : t = 1 ∨ t = -1)
    (h : trail C p u F w t) (hr : reachable C p u F)
    {v : V} (hv : v ∈ C w) (hn : v ∉ F) (hs : value p v = -t) :
    reachable C p u (insert v F) := by
  have ex : ∃ y, y ≠ w ∧ v ∈ C y := by
    by_contra! he
    have short : trail C p u (insert v F) u 0 := by
      intro a
      rw [charge_insert C p hn, h a]
      by_cases ha : a = w
      · subst a
        simp [hv, hs]
      · simp [ha, he a ha]
    have cost := hp (change p (insert v F))
    rw [energy_trail short] at cost
    simp at cost
    omega
  obtain ⟨y, hy, hcy⟩ := ex
  have pair := two_only htwo (Ne.symm hy) hv hcy
  have step : trail C p u (insert v F) y (-t) := by
    intro a
    rw [charge_insert C p hn, h a]
    by_cases ha : a = w
    · subst a
      simp [hv, hs, Ne.symm hy]
    · by_cases hb : a = y
      · subst a
        simp [hy, hcy, hs, add_comm]
      · have hne : v ∉ C a := fun hm => (pair a hm).elim ha hb
        simp [ha, hb, hne]
  have neg : -t = 1 ∨ -t = -1 := by omega
  refine ⟨⟨y, -t, neg, step⟩, ?_⟩
  intro b hb hbu
  rcases mem_insert.mp hb with rfl | hb
  · rcases pair u hbu with hwu | hyu
    · subst u
      exact ⟨y, hy, hcy, _, Subset.rfl, -t, neg, step⟩
    · subst u
      exact ⟨w, Ne.symm hy, hv, F, subset_insert _ _, t, ht, h⟩
  · obtain ⟨a, ha, hh, P, hP, s, hs', htrail⟩ := hr.2 b hb hbu
    exact ⟨a, ha, hh, P, hP.trans (subset_insert _ _), s, hs', htrail⟩

/-- Cutting a closed trail at a second row gives two transfers with opposite charges.
Optimality forces the second row to be balanced before either transfer. -/
private theorem transfer {C : U → Finset V} {p : V → Bool} {F P : Finset V}
    {u w : U} {t : ℤ} (hp : optimal C p) (hu : row C p u = 2)
    (closed : trail C p u F u 1) (hw : w ≠ u) (sub : P ⊆ F)
    (ht : t = 1 ∨ t = -1) (initialPart : trail C p u P w t) : exceptional C w := by
  have other : trail C p u (F \ P) w (-t) := by
    intro a
    have diff : charge C p (F \ P) a = charge C p F a - charge C p P a := by
      unfold charge
      exact sum_sdiff_eq_sub sub
    rw [diff, closed a, initialPart a]
    by_cases ha : a = w <;> simp [ha]
    ring
  obtain ⟨L, R, hL, hR⟩ : ∃ L R, trail C p u L w 1 ∧ trail C p u R w (-1) := by
    rcases ht with rfl | rfl
    · exact ⟨P, F \ P, initialPart, other⟩
    · exact ⟨F \ P, P, by simpa using other, initialPart⟩
  have pos := hp (change p L)
  have neg := hp (change p R)
  rw [energy_trail hL] at pos
  rw [energy_trail hR] at neg
  simp [hu, Ne.symm hw] at pos neg
  have zero : row C p w = 0 := by omega
  refine ⟨change p R, fun q => ?_, ?_⟩
  · rw [energy_trail hR]
    have hh := hp q
    simp [hu, zero, Ne.symm hw]
    omega
  · rw [row_change, hR w]
    simp [zero, hw]

private theorem exceptional_row [Fintype V] (C : U → Finset V)
    (htwo : ∀ v, (univ.filter fun a => v ∈ C a).card ≤ 2)
    (u : U) (hu : exceptional C u) :
    Even (C u).card ∧ ∀ v ∈ C u, ∃ w, exceptional C w ∧ w ≠ u ∧ v ∈ C w := by
  classical
  obtain ⟨p, hp, high⟩ := hu
  let candidates := univ.filter (reachable C p u)
  have hn : candidates.Nonempty :=
    ⟨∅, mem_filter.mpr ⟨mem_univ _, empty_reachable C p u⟩⟩
  obtain ⟨F, hF, largest⟩ := exists_max_image candidates Finset.card hn
  have hr : reachable C p u F := (mem_filter.mp hF).2
  obtain ⟨w, t, ht, h⟩ := hr.1
  rcases stop_or_extend hp high ht h with ⟨two, covered, closed⟩ | ⟨v, hv, fresh, sign⟩
  · refine ⟨even_row C p u two, fun v hv => ?_⟩
    obtain ⟨y, hy, hcy, P, sub, s, hs, path⟩ := hr.2 v (covered hv) hv
    exact ⟨y, transfer hp two closed hy sub hs path, hy, hcy⟩
  · have step := extend_reachable htwo hp high ht h hr hv fresh sign
    have bigger := largest (insert v F) (mem_filter.mpr ⟨mem_univ _, step⟩)
    rw [card_insert_of_notMem fresh] at bigger
    omega

/-- All exceptional rows have even size. Every column meeting an exceptional
row joins it to a distinct exceptional row. -/
theorem balance_or_even [Fintype V] (C : U → Finset V)
    (htwo : ∀ v, (univ.filter fun u => v ∈ C u).card ≤ 2) :
    ∃ (p : V → Bool) (R : Finset U),
      (∀ u ∉ R, |∑ v ∈ C u, (if p v then (-1 : ℤ) else 1)| ≤ 1) ∧
      (∀ u ∈ R, Even (C u).card) ∧
      (∀ u ∈ R, ∀ v ∈ C u, ∃ w ∈ R, w ≠ u ∧ v ∈ C w) := by
  classical
  obtain ⟨p, _, least⟩ := exists_min_image univ (energy C) univ_nonempty
  have hp : optimal C p := fun q => least q (mem_univ _)
  let R := univ.filter (exceptional C)
  have mem (u : U) : u ∈ R ↔ exceptional C u := by simp [R]
  refine ⟨p, R, ?_, fun u hu => (exceptional_row C htwo u ((mem u).1 hu)).1, ?_⟩
  · intro u hu
    change |row C p u| ≤ 1
    rw [abs_le]
    have h : ¬ exceptional C u := fun he => hu ((mem u).2 he)
    have upper : ¬ 2 ≤ row C p u := fun hhi => h ⟨p, hp, hhi⟩
    obtain ⟨hc, eq⟩ := complement hp
    have lower : ¬ 2 ≤ row C (fun v => !(p v)) u := fun hlo => h ⟨_, hc, hlo⟩
    rw [eq] at lower
    omega
  · intro u hu v hv
    obtain ⟨w, hw, ne, hc⟩ := (exceptional_row C htwo u ((mem u).1 hu)).2 v hv
    exact ⟨w, (mem w).2 hw, ne, hc⟩

/-- A closed family of rows has each of its incidences paired inside the family.
The hypothesis excludes exactly closed nonempty all-even families. -/
theorem balance [Fintype V] (C : U → Finset V)
    (htwo : ∀ v, (univ.filter fun u => v ∈ C u).card ≤ 2)
    (hopen : ∀ R : Finset U, R.Nonempty →
      (∀ u ∈ R, ∀ v ∈ C u, ∃ w ∈ R, w ≠ u ∧ v ∈ C w) →
        ∃ u ∈ R, Odd (C u).card) :
    ∃ p : V → Bool, ∀ u, |∑ v ∈ C u, (if p v then (-1 : ℤ) else 1)| ≤ 1 := by
  obtain ⟨p, R, hgood, heven, hclosed⟩ := balance_or_even C htwo
  refine ⟨p, fun u => hgood u ?_⟩
  intro hu
  obtain ⟨w, hw, ho⟩ := hopen R ⟨u, hu⟩ hclosed
  exact (Nat.not_even_iff_odd.mpr ho) (heven w hw)

end TotalStars

namespace TotalMaxCut

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The ordered boundary counts just the directions leading out of S. -/
def boundary (E : V → V → Prop) [DecidableRel E] (S : Finset V) : ℕ :=
  ((univ : Finset (V × V)).filter fun e => E e.1 e.2 ∧ e.1 ∈ S ∧ e.2 ∉ S).card

theorem boundary_sum (E : V → V → Prop) [DecidableRel E] (S : Finset V) :
    (boundary E S : ℤ) =
      ∑ v : V, ∑ u : V, if E v u ∧ v ∈ S ∧ u ∉ S then (1 : ℤ) else 0 := by
  unfold boundary
  rw [natCast_card_filter, Fintype.sum_prod_type]

/-- Flipping any set S in a maximum cut can only decrease the cut size.
Both directions of every edge are scored, so each outgoing boundary term occurs twice. -/
theorem exists_max_cut (E : V → V → Prop) [DecidableRel E]
    (hE : ∀ v u, E v u → E u v) :
    ∃ p : V → Bool, ∀ S : Finset V,
      boundary (fun v u => E v u ∧ p v = p u) S ≤
        boundary (fun v u => E v u ∧ p v ≠ p u) S := by
  let w (p : V → Bool) (v u : V) : ℤ := if E v u ∧ p v ≠ p u then 1 else 0
  let score (p : V → Bool) := ∑ v : V, ∑ u : V, w p v u
  obtain ⟨p, _, hmax⟩ := exists_max_image univ score univ_nonempty
  refine ⟨p, fun S => ?_⟩
  let q (v : V) := if v ∈ S then !(p v) else p v
  let a (v u : V) : ℤ := if (E v u ∧ p v = p u) ∧ v ∈ S ∧ u ∉ S then 1 else 0
  let b (v u : V) : ℤ := if (E v u ∧ p v ≠ p u) ∧ v ∈ S ∧ u ∉ S then 1 else 0
  have flip : (∑ v : V, ∑ u : V, (w p v u + a v u + a u v)) =
      ∑ v : V, ∑ u : V, (w q v u + b v u + b u v) := by
    refine sum_congr rfl fun v _ => sum_congr rfl fun u _ => ?_
    by_cases e : E v u
    · have e' := hE v u e
      by_cases hv : v ∈ S <;> by_cases hu : u ∈ S <;>
        cases pv : p v <;> cases pu : p u <;>
        simp [w, a, b, q, hv, hu, e, e', pv, pu]
    · have e' : ¬ E u v := mt (hE u v) e
      simp [w, a, b, e, e']
  have sa : (∑ v : V, ∑ u : V, a u v) = ∑ v : V, ∑ u : V, a v u := sum_comm
  have sb : (∑ v : V, ∑ u : V, b u v) = ∑ v : V, ∑ u : V, b v u := sum_comm
  simp only [sum_add_distrib, sa, sb] at flip
  have best : (∑ v : V, ∑ u : V, w q v u) ≤ ∑ v : V, ∑ u : V, w p v u :=
    hmax q (mem_univ _)
  have ha : (boundary (fun v u => E v u ∧ p v = p u) S : ℤ) =
      ∑ v : V, ∑ u : V, a v u := boundary_sum _ _
  have hb : (boundary (fun v u => E v u ∧ p v ≠ p u) S : ℤ) =
      ∑ v : V, ∑ u : V, b v u := boundary_sum _ _
  omega

private theorem sum_restrict (S : Finset V) (f : V → ℤ) :
    ∑ v ∈ S, f v = ∑ v : V, if v ∈ S then f v else 0 := by
  rw [← sum_filter]
  simp

/-- Antisymmetry cancels every contribution within S. -/
theorem abs_flow_le_boundary (I : V → V → Prop) [DecidableRel I] (f : V → V → ℤ)
    (hanti : ∀ v u, f v u = -f u v)
    (hle : ∀ v u, |f v u| ≤ if I v u then (1 : ℤ) else 0) (S : Finset V) :
    |∑ v ∈ S, ∑ u : V, f v u| ≤ (boundary I S : ℤ) := by
  have cancel : (∑ v ∈ S, ∑ u ∈ S, f v u) = 0 := by
    have eq : (∑ v ∈ S, ∑ u ∈ S, f v u) = -(∑ v ∈ S, ∑ u ∈ S, f v u) := by
      calc
        _ = ∑ v ∈ S, ∑ u ∈ S, -f u v :=
          sum_congr rfl fun v _ => sum_congr rfl fun u _ => hanti v u
        _ = -(∑ v ∈ S, ∑ u ∈ S, f u v) := by simp only [sum_neg_distrib]
        _ = _ := congrArg Neg.neg sum_comm
    omega
  rw [← sub_zero (∑ v ∈ S, ∑ u : V, f v u), ← cancel, ← sum_sub_distrib,
    sum_restrict S, boundary_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ => ?_)
  by_cases hv : v ∈ S
  · rw [ite_eq_left hv, sum_restrict S, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u _ => ?_)
    by_cases hu : u ∈ S
    · simp [hu]
    · simpa [hv, hu] using hle v u
  · simp [hv]

def sign (p : V → Bool) (v : V) : ℤ := if p v then -1 else 1

/-- Within each shore, direct every internal edge toward the larger rank.
Multiplication by the shore sign preserves cancellation on internal edges. -/
theorem imbalance_le (I : V → V → Prop) [DecidableRel I] (p : V → Bool) (r : V → ℤ)
    (hsymm : ∀ v u, I v u → I u v) (hsame : ∀ v u, I v u → p v = p u)
    (hne : ∀ v u, I v u → r v ≠ r u) (S : Finset V) :
    |∑ v ∈ S, sign p v * (2 * ((univ.filter fun u => I v u ∧ r u < r v).card : ℤ)
      - ((univ.filter (I v)).card : ℤ))| ≤ (boundary I S : ℤ) := by
  let f (v u : V) : ℤ := sign p v * (2 * (if I v u ∧ r u < r v then 1 else 0)
      - (if I v u then 1 else 0))
  have hanti (v u : V) : f v u = -f u v := by
    by_cases e : I v u
    · have e' := hsymm v u e
      have hs : sign p v = sign p u := by simp [sign, hsame v u e]
      rcases lt_or_gt_of_ne (hne v u e) with h | h
      · simp [f, e, e', hs, h, not_lt_of_ge h.le]
      · simp [f, e, e', hs, h, not_lt_of_ge h.le]
    · have e' : ¬ I u v := mt (hsymm u v) e
      simp [f, e, e']
  have hle (v u : V) : |f v u| ≤ if I v u then (1 : ℤ) else 0 := by
    by_cases e : I v u
    · by_cases h : r u < r v <;> cases hp : p v <;> norm_num [f, e, h, sign, hp]
    · simp [f, e]
  have row (v : V) : sign p v * (2 * ((univ.filter fun u => I v u ∧ r u < r v).card : ℤ)
      - ((univ.filter (I v)).card : ℤ)) = ∑ u : V, f v u := by
    simp only [f, natCast_card_filter, mul_sum, sum_sub_distrib, mul_sub]
  simp_rw [row]
  exact abs_flow_le_boundary I f hanti hle S

end TotalMaxCut

/-!
# Integer factorizations and cut discrepancy

Small signed row totals in an integral factorization give a simultaneous
parity lift on every cut. Coefficients may have either sign and any magnitude.
-/

namespace TotalMargin

open Finset

variable {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U]

def BoundaryLift (A : V → V → ℤ) (δ : V → ℤ) : Prop :=
  (∀ v, δ v % 2 = (∑ u ∈ univ.erase v, A v u) % 2) ∧
    ∀ S : Finset V, |∑ v ∈ S, δ v| ≤ -∑ v ∈ S, ∑ u ∈ Sᶜ, A v u

theorem BoundaryLift.congr {A B : V → V → ℤ} {δ : V → ℤ} (ha : BoundaryLift A δ)
    (he : ∀ v u, v ≠ u → A v u = B v u) : BoundaryLift B δ := by
  constructor
  · intro v
    rw [ha.1]
    congr 1
    exact sum_congr rfl fun u hu => he v u (mem_erase.mp hu).1.symm
  intro S
  refine le_trans (ha.2 S) ?_
  apply le_of_eq
  congr 1
  refine sum_congr rfl fun v hv => sum_congr rfl fun u hu => he _ _ fun h => ?_
  exact mem_compl.mp hu (h ▸ hv)

theorem many (A : U → V → V → ℤ) (δ : U → V → ℤ)
    (h : ∀ i, BoundaryLift (A i) (δ i)) :
    BoundaryLift (fun v u => ∑ i, A i v u) (fun v => ∑ i, δ i v) := by
  constructor
  · intro v
    rw [sum_comm]
    exact Int.ModEq.sum fun i _ => (h i).1 v
  · intro S
    rw [sum_comm]
    have hswap : (∑ v ∈ S, ∑ u ∈ Sᶜ, ∑ i, A i v u) =
        ∑ i, ∑ v ∈ S, ∑ u ∈ Sᶜ, A i v u := by
      rw [sum_comm (s := (univ : Finset U))]
      exact sum_congr rfl fun v _ => sum_comm
    rw [hswap, ← sum_neg_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => (h i).2 S)


theorem scalar_parity (x y : ℤ) :
    y * (1 - |x|) % 2 = y * (x - y) % 2 := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    rcases Int.even_or_odd y with ⟨k, hk⟩ | ⟨k, hk⟩ <;> rw [hk] <;> ring_nf <;> omega
  · rw [abs_of_nonpos hx]
    rcases Int.even_or_odd y with ⟨k, hk⟩ | ⟨k, hk⟩ <;> rw [hk] <;> ring_nf <;> omega

theorem scalar_cut (x y : ℤ) (h : |x| ≤ 1) :
    |y * (1 - |x|)| ≤ -(y * (x - y)) := by
  obtain ⟨hl, hu⟩ := abs_le.mp h
  have hp : y ≤ -1 ∨ y = 0 ∨ y ≥ 1 := by omega
  rw [abs_le]
  interval_cases x <;> rcases hp with hp | hp | hp <;>
    norm_num <;> (try constructor) <;> nlinarith

theorem one_row (w : V → ℤ) (h : |∑ v, w v| ≤ 1) :
    BoundaryLift (fun v u => w v * w u) (fun v => w v * (1 - |∑ u, w u|)) := by
  constructor
  · intro v
    rw [← Finset.mul_sum]
    have h' := sum_erase_add univ w (mem_univ v)
    convert scalar_parity (∑ u, w u) (w v) using 3
    omega
  · intro S
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
    have hs : ∑ u ∈ Sᶜ, w u = ∑ u, w u - ∑ u ∈ S, w u := by
      have := sum_add_sum_compl S w
      omega
    rw [hs]
    exact scalar_cut _ _ h


/-- A small-total integral Gram representation is only required away from
the diagonal. The number and dimensions of the factors are arbitrary. -/
theorem gram (A : V → V → ℤ) (w : U → V → ℤ)
    (h : ∀ i, |∑ v, w i v| ≤ 1)
    (hA : ∀ v u, v ≠ u → ∑ i, w i v * w i u = A v u) :
    ∃ δ, BoundaryLift A δ :=
  ⟨_, (many _ _ (fun i => one_row (w i) (h i))).congr hA⟩

theorem BoundaryLift.add {A B : V → V → ℤ} {δ γ : V → ℤ}
    (ha : BoundaryLift A δ) (hb : BoundaryLift B γ) :
    BoundaryLift (fun v u => A v u + B v u) (fun v => δ v + γ v) := by
  constructor
  · intro v
    rw [sum_add_distrib]
    exact Int.ModEq.add (ha.1 v) (hb.1 v)
  · intro S
    simp only [sum_add_distrib]
    have he := (abs_add_le _ _).trans (add_le_add (ha.2 S) (hb.2 S))
    omega


open TotalMaxCut

section Graph

variable (E : V → V → Prop) [DecidableRel E] (p : V → Bool)

/-- Switching the adjacency matrix by a sign vector. -/
def signed (v u : V) : ℤ := if E v u then sign p v * sign p u else 0

theorem signed_degree (h : ∀ v, ¬ E v v) (v : V) :
    (∑ u ∈ univ.erase v, signed E p v u) % 2 =
      ((univ.filter (E v)).card : ℤ) % 2 := by
  have hs := sum_erase_add univ (signed E p v) (mem_univ v)
  have hd : signed E p v v = 0 := by simp [signed, h]
  rw [hd, add_zero] at hs
  rw [hs, natCast_card_filter]
  refine Int.ModEq.sum fun u _ => ?_
  change signed E p v u % 2 = (if E v u then (1 : ℤ) else 0) % 2
  unfold signed sign
  split_ifs <;> norm_num

theorem cross_sum (S : Finset V) (f : V → V → ℤ) :
    (∑ v ∈ S, ∑ u ∈ Sᶜ, f v u) =
      ∑ v, ∑ u, if v ∈ S ∧ u ∉ S then f v u else 0 := by
  have h (v) : (∑ u, if v ∈ S ∧ u ∉ S then f v u else 0) =
      if v ∈ S then ∑ u ∈ Sᶜ, f v u else 0 := by
    by_cases hv : v ∈ S
    · have : univ.filter (fun u : V => u ∉ S) = Sᶜ := by ext; simp
      simp only [hv, true_and, ite_true]
      rw [← sum_filter, this]
    · simp [hv]
  simp_rw [h]
  rw [← sum_filter]
  simp

theorem signed_cut (S : Finset V) :
    -(∑ v ∈ S, ∑ u ∈ Sᶜ, signed E p v u) =
    (boundary (fun v u => E v u ∧ p v ≠ p u) S : ℤ) -
      boundary (fun v u => E v u ∧ p v = p u) S := by
  rw [boundary_sum, boundary_sum, cross_sum]
  simp only [← sum_neg_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun v _ => sum_congr rfl fun u _ => ?_
  by_cases h : v ∈ S ∧ u ∉ S
  · by_cases e : E v u <;> cases pv : p v <;> cases pu : p u <;>
      norm_num [signed, sign, h, e, pv, pu]
  · simp [h]

end Graph


theorem even_lift (E : V → V → Prop) [DecidableRel E]
    (h : ∀ v u, E v u → E u v) (h0 : ∀ v, ¬ E v v)
    (he : ∀ v, Even (univ.filter (E v)).card) :
    ∃ p, BoundaryLift (signed E p) (fun _ => 0) := by
  obtain ⟨p, hp⟩ := exists_max_cut E h
  refine ⟨p, fun v => ?_, fun S => ?_⟩
  · rw [signed_degree E p h0]
    simpa only [Int.natCast_mod, Nat.cast_ofNat, Int.natCast_zero, Int.zero_emod] using
      (congrArg Nat.cast (Nat.even_iff.mp (he v)).symm : ((0 : ℕ) : ℤ) = _)
  · rw [signed_cut, sum_const_zero, abs_zero]
    exact sub_nonneg.mpr (Int.ofNat_le.mpr (hp S))

section Cliques

variable (C : U → Finset V)

/-- Each edge belongs to one clique, and nonedges to none. -/
def Covers (E : V → V → Prop) [DecidableRel E] : Prop :=
  ∀ v u, v ≠ u → (∑ i, if v ∈ C i ∧ u ∈ C i then (1 : ℤ) else 0) =
    if E v u then 1 else 0

def col (v : V) := univ.filter fun i => v ∈ C i

omit [Fintype V] in
theorem Covers.adj {E : V → V → Prop} [DecidableRel E] (hc : Covers C E)
    {v u : V} (ne : v ≠ u) (h : E v u) : ∃ i, v ∈ C i ∧ u ∈ C i := by
  by_contra hf
  have hz := hc v u ne
  rw [ite_eq_left h] at hz
  have aux (i : U) : ¬(v ∈ C i ∧ u ∈ C i) := fun t => hf ⟨i, t⟩
  simp [aux] at hz

theorem Covers.degree {E : V → V → Prop} [DecidableRel E] (hc : Covers C E)
    (h0 : ∀ v, ¬ E v v) (v : V) :
    ((univ.filter (E v)).card : ℤ) = ∑ i ∈ col C v, ((C i).card - (1 : ℤ)) := by
  rw [natCast_card_filter]
  have hh := sum_erase_add univ (fun u => if E v u then (1 : ℤ) else 0) (mem_univ v)
  simp only [h0, ite_false, add_zero] at hh
  rw [← hh]
  have hq : (∑ u ∈ univ.erase v, if E v u then (1 : ℤ) else 0) =
      ∑ u ∈ univ.erase v, ∑ i, if v ∈ C i ∧ u ∈ C i then (1 : ℤ) else 0 :=
    sum_congr rfl fun u hu => (hc v u (mem_erase.mp hu).1.symm).symm
  rw [hq, sum_comm, col, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases hv : v ∈ C i
  · have hl := sum_erase_add univ (fun u => if u ∈ C i then (1 : ℤ) else 0) (mem_univ v)
    have hd : (∑ u, if u ∈ C i then (1 : ℤ) else 0) = (C i).card := by simp
    simp only [hv, true_and, ite_true] at hl ⊢
    omega
  · simp [hv]

theorem glue (E : V → V → Prop) [DecidableRel E] (B : V → Prop) [DecidablePred B]
    (same : ∀ v u, E v u → (B v ↔ B u))
    {p q : V → Bool} {δ γ : V → ℤ}
    (h : BoundaryLift (signed (fun v u => E v u ∧ B v) p) δ)
    (g : BoundaryLift (signed (fun v u => E v u ∧ ¬ B v) q) γ) :
    ∃ (r : V → Bool) (θ : V → ℤ), BoundaryLift (signed E r) θ := by
  refine ⟨fun v => if B v then p v else q v, _, (h.add g).congr ?_⟩
  intro v u _
  by_cases e : E v u
  · by_cases hv : B v
    · simp [signed, sign, e, hv, (same v u e).mp hv]
    · simp [signed, sign, e, hv, mt (same v u e).mpr hv]
  · simp [signed, e]

variable [DecidableEq U] (R : Finset U)

def marked (v : V) := ∃ i ∈ R, v ∈ C i

instance (v : V) : Decidable (marked C R v) := by
  unfold marked
  infer_instance

omit [Fintype V] in
theorem marked_pair (h2 : ∀ v, (col C v).card ≤ 2)
    (hr : ∀ i ∈ R, ∀ v ∈ C i, ∃ j ∈ R, j ≠ i ∧ v ∈ C j)
    (v : V) (hv : marked C R v) :
    ∃ i ∈ R, ∃ j ∈ R, j ≠ i ∧ col C v = {i,j} := by
  obtain ⟨i, hi, hvi⟩ := hv
  obtain ⟨j, hj, hne, hvj⟩ := hr i hi v hvi
  refine ⟨i, hi, j, hj, hne, (eq_of_subset_of_card_le ?_ ?_).symm⟩
  · intro a ha
    simp only [mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl <;> simp [col, hvi, hvj]
  · simpa [hne.symm] using h2 v

omit [Fintype V] in
theorem row_sides (h2 : ∀ v, (col C v).card ≤ 2)
    (hr : ∀ i ∈ R, ∀ v ∈ C i, ∃ j ∈ R, j ≠ i ∧ v ∈ C j)
    {i : U} {v : V} (hv : v ∈ C i) : marked C R v ↔ i ∈ R := by
  refine ⟨fun h => ?_, fun hi => ⟨i, hi, hv⟩⟩
  obtain ⟨a, ha, b, hb, _, hc⟩ := marked_pair C R h2 hr v h
  have hm : i ∈ col C v := mem_filter.mpr ⟨mem_univ _, hv⟩
  rw [hc, mem_insert, mem_singleton] at hm
  rcases hm with rfl | rfl <;> assumption

end Cliques

end TotalMargin

/-!
# Orientations with lower and upper degree bounds

The edges have arbitrary labels, each with two specified endpoints. Choosing the
tail amounts to assigning the edge to one endpoint. Parallel edges cause no
special cases, and a loop contributes one outgoing edge.

For each vertex provide as many slots as its upper bound. Placeholders can fill
only optional slots. Hall's test on a set of mandatory slots follows from the
lower bounds on its support. If the set contains an optional slot, it sees all
placeholders and the upper bound on the complementary support suffices.
-/

namespace TotalOrientation

open Finset

variable {E V : Type*} [Fintype E] [DecidableEq V]

/-- Number of edges whose chosen tail is at the specified vertex. -/
def degree (tail : E → V) (v : V) : ℕ :=
  (univ.filter fun e => tail e = v).card

/-- Number of edges with at least one endpoint in the given set. -/
def meeting (a b : E → V) (S : Finset V) : ℕ :=
  (univ.filter fun e => a e ∈ S ∨ b e ∈ S).card

/-- Number of edges with both endpoints in the given set. -/
def contained (a b : E → V) (S : Finset V) : ℕ :=
  (univ.filter fun e => a e ∈ S ∧ b e ∈ S).card

theorem sum_degree (tail : E → V) (S : Finset V) :
    ∑ v ∈ S, (degree tail v : ℤ) = ((univ.filter fun e => tail e ∈ S).card : ℤ) := by
  unfold degree
  rw [← Nat.cast_sum, sum_card_fiberwise_eq_card_filter]

theorem degree_bounds (a b tail : E → V) (h : ∀ e, tail e = a e ∨ tail e = b e)
    (S : Finset V) :
    (contained a b S : ℤ) ≤ ∑ v ∈ S, (degree tail v : ℤ) ∧
      ∑ v ∈ S, (degree tail v : ℤ) ≤ (meeting a b S : ℤ) := by
  rw [sum_degree]
  constructor
  · apply Nat.cast_le.mpr
    apply card_le_card
    intro e he
    obtain ⟨hu, ha, hb⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨hu, (h e).elim (fun t => t.symm ▸ ha) (fun t => t.symm ▸ hb)⟩
  · apply Nat.cast_le.mpr
    apply card_le_card
    intro e he
    obtain ⟨hu, ht⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨hu, (h e).elim (fun t => .inl (t ▸ ht)) (fun t => .inr (t ▸ ht))⟩

section Complement

variable [Fintype V]

theorem meeting_add_contained_compl (a b : E → V) (S : Finset V) :
    meeting a b S + contained a b Sᶜ = Fintype.card E := by
  have h : (univ.filter fun e => a e ∈ Sᶜ ∧ b e ∈ Sᶜ) =
      (univ.filter fun e => ¬(a e ∈ S ∨ b e ∈ S)) := by
    ext e
    simp [not_or]
  unfold meeting contained
  rw [h, card_filter_add_card_filter_not, card_univ]

theorem total_degree (tail : E → V) :
    ∑ v, (degree tail v : ℤ) = (Fintype.card E : ℤ) := by
  simp [sum_degree]

end Complement

section Slots

private abbrev Slot (hi : V → ℤ) := Σ v, Fin (hi v).toNat

variable {hi : V → ℤ}

omit [DecidableEq V] in
private theorem slot_eq {s t : Slot hi} (v : s.1 = t.1) (i : s.2.val = t.2.val) :
    s = t := by
  obtain ⟨x, j⟩ := s
  obtain ⟨y, k⟩ := t
  dsimp only at v i
  subst y
  rw [Fin.ext i]

private theorem fibre_capacity {α : Type*} (T : Finset α)
    (g : α → Slot hi) (hg : Function.Injective g) (r : V → ℤ)
    (hr : ∀ x ∈ T, ((g x).2.val : ℤ) < r (g x).1) (v : V) :
    (T.filter fun x => (g x).1 = v).card ≤ (r v).toNat := by
  rw [← card_range (r v).toNat]
  apply card_le_card_of_injOn (fun x => (g x).2.val)
  · intro x hx
    obtain ⟨ht, hv⟩ := mem_filter.mp hx
    have h := hr x ht
    rw [congrArg r hv] at h
    apply mem_range.mpr
    change (g x).2.val < (r v).toNat
    omega
  · intro x hx y hy hxy
    exact hg (slot_eq ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) hxy)

private theorem capacity (T : Finset (Slot hi)) (r : V → ℤ)
    (hr : ∀ x ∈ T, (x.2.val : ℤ) < r x.1) :
    (T.card : ℤ) ≤ ∑ v ∈ T.image Sigma.fst, r v := by
  have h : ∑ v ∈ T.image Sigma.fst, (T.filter fun x => x.1 = v).card = T.card := by
    rw [sum_card_fiberwise_eq_card_filter]
    rw [filter_true_of_mem (fun x hx => mem_image_of_mem _ hx)]
  rw [← h, Nat.cast_sum]
  apply sum_le_sum
  intro v hv
  have hc := fibre_capacity T id Function.injective_id r hr v
  change (T.filter fun x => x.1 = v).card ≤ (r v).toNat at hc
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hv
  have := hr x hx
  omega

private def allowed (a b : E → V) (lo : V → ℤ) {d : ℕ} (p : Slot hi) :
    E ⊕ Fin d → Prop
  | .inl e => p.1 = a e ∨ p.1 = b e
  | .inr _ => lo p.1 ≤ (p.2.val : ℤ)

variable [Fintype V]

private theorem hall_slots (a b : E → V) (lo : V → ℤ) (d : ℕ)
    (hlo : ∀ S : Finset V, ∑ v ∈ S, lo v ≤ (meeting a b S : ℤ))
    (hhi : ∀ S : Finset V, (contained a b S : ℤ) ≤ ∑ v ∈ S, hi v)
    (hsize : ∑ v, hi v = (Fintype.card E : ℤ) + d) :
    ∃ f : Slot hi → E ⊕ Fin d, Function.Injective f ∧ ∀ p, allowed a b lo p (f p) := by
  classical
  apply (Fintype.all_card_le_filter_rel_iff_exists_injective
    (allowed (hi := hi) (d := d) a b lo)).mp
  intro T
  let S := T.image Sigma.fst
  let B := univ.filter fun e => a e ∈ S ∨ b e ∈ S
  let optional := ∃ p ∈ T, lo p.1 ≤ (p.2.val : ℤ)
  let D : Finset (Fin d) := if optional then univ else ∅
  apply le_trans (b := (B.disjSum D).card)
  · rw [card_disjSum]
    change T.card ≤ meeting a b S + D.card
    by_cases ho : optional
    · have hd : D.card = d := by simp [D, ho]
      have hc : (T.card : ℤ) ≤ ∑ v ∈ S, hi v := by
        apply capacity
        intro p _
        have := p.2.isLt
        omega
      have h₁ := meeting_add_contained_compl a b S
      have h₂ := hhi Sᶜ
      have h₃ := S.sum_add_sum_compl hi
      omega
    · have hc : (T.card : ℤ) ≤ ∑ v ∈ S, lo v :=
        capacity T lo (fun p hp => lt_of_not_ge (fun h => ho ⟨p, hp, h⟩))
      have := hlo S
      omega
  · apply card_le_card
    intro y hy
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rcases mem_disjSum.mp hy with ⟨e, he, rfl⟩ | ⟨j, hj, rfl⟩
    · rcases (mem_filter.mp he).2 with ha | hb
      · obtain ⟨p, hp, ha⟩ := mem_image.mp ha
        exact ⟨p, hp, Or.inl ha⟩
      · obtain ⟨p, hp, hb⟩ := mem_image.mp hb
        exact ⟨p, hp, Or.inr hb⟩
    · have ho : optional := by
        by_contra hn
        simp [D, hn] at hj
      obtain ⟨p, hp, h⟩ := ho
      exact ⟨p, hp, h⟩

omit [Fintype V] in
private theorem orient_slots (a b : E → V) (lo : V → ℤ) {d : ℕ}
    (hle : ∀ v, lo v ≤ hi v) (hpos : ∀ v, 0 ≤ hi v)
    (g : Slot hi ≃ E ⊕ Fin d) (hg : ∀ p, allowed a b lo p (g p)) :
    ∃ tail : E → V, (∀ e, tail e = a e ∨ tail e = b e) ∧
      ∀ v, lo v ≤ (degree tail v : ℤ) ∧ (degree tail v : ℤ) ≤ hi v := by
  let slot : E → Slot hi := fun e => g.symm (.inl e)
  let tail : E → V := fun e => (slot e).1
  have hslot (e : E) : g (slot e) = .inl e := g.apply_symm_apply _
  have hinj : Function.Injective slot := by
    intro x y hxy
    apply Sum.inl.inj (β := Fin d)
    rw [← hslot, ← hslot, hxy]
  refine ⟨tail, fun e => ?_, fun v => ⟨?_, ?_⟩⟩
  · have h := hg (slot e)
    rw [hslot] at h
    exact h
  · let need (i : Fin (lo v).toNat) : Slot hi :=
      ⟨v, ⟨i.val, lt_of_lt_of_le i.isLt (Int.toNat_le_toNat (hle v))⟩⟩
    have real (i) : ∃ e : E, g (need i) = .inl e := by
      cases h : g (need i) with
      | inl e => exact ⟨e, rfl⟩
      | inr j =>
        have h' := hg (need i)
        rw [h] at h'
        change lo v ≤ (i.val : ℤ) at h'
        have := i.isLt
        omega
    choose pick hpick using real
    have hneed (i) : slot (pick i) = need i :=
      g.injective ((hslot _).trans (hpick i).symm)
    have hc : (univ : Finset (Fin (lo v).toNat)).card ≤ degree tail v := by
      apply card_le_card_of_injOn pick
      · intro i _
        exact mem_filter.mpr ⟨mem_univ _, congrArg Sigma.fst (hneed i)⟩
      · intro i _ j _ hij
        have h : need i = need j := by rw [← hneed, ← hneed, hij]
        exact Fin.ext (congrArg (fun x : Slot hi => x.2.val) h)
    rw [card_univ, Fintype.card_fin] at hc
    omega
  · have h : ∀ e ∈ (univ : Finset E), ((slot e).2.val : ℤ) < hi (slot e).1 := by
      intro e _
      have := (slot e).2.isLt
      omega
    have hc : degree tail v ≤ (hi v).toNat := fibre_capacity univ slot hinj hi h v
    have := hpos v
    omega

end Slots

section Bounds

variable [Fintype V]

/-- An edge can be assigned to either endpoint. Integer lower and upper bounds on the
number assigned to each vertex are feasible precisely when every vertex set has enough
incident edges for its lower bounds and enough capacity for its internal edges. -/
theorem orientation_iff (a b : E → V) (lo hi : V → ℤ) (hle : ∀ v, lo v ≤ hi v) :
    (∃ tail : E → V, (∀ e, tail e = a e ∨ tail e = b e) ∧
      ∀ v, lo v ≤ (degree tail v : ℤ) ∧ (degree tail v : ℤ) ≤ hi v) ↔
    (∀ S : Finset V, ∑ v ∈ S, lo v ≤ (meeting a b S : ℤ)) ∧
    (∀ S : Finset V, (contained a b S : ℤ) ≤ ∑ v ∈ S, hi v) := by
  constructor
  · rintro ⟨tail, ht, hb⟩
    constructor
    · intro S
      exact (sum_le_sum fun v _ => (hb v).1).trans (degree_bounds a b tail ht S).2
    · intro S
      exact (degree_bounds a b tail ht S).1.trans (sum_le_sum fun v _ => (hb v).2)
  · rintro ⟨hlo, hhi⟩
    have hpos (v : V) : 0 ≤ hi v := by
      have h := hhi {v}
      rw [sum_singleton] at h
      exact (Int.natCast_nonneg _).trans h
    have htotal : (Fintype.card (Slot hi) : ℤ) = ∑ v, hi v := by
      simp only [Slot, Fintype.card_sigma, Fintype.card_fin, Nat.cast_sum]
      exact sum_congr rfl fun v _ => Int.toNat_of_nonneg (hpos v)
    have hE : (Fintype.card E : ℤ) ≤ ∑ v, hi v := by
      simpa [contained] using hhi univ
    let d := Fintype.card (Slot hi) - Fintype.card E
    have hs : Fintype.card (Slot hi) = Fintype.card E + d := by
      unfold d
      omega
    obtain ⟨f, hf, hvalid⟩ := hall_slots a b lo d hlo hhi (by omega)
    have bij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr
        ⟨hf, by rw [Fintype.card_sum, Fintype.card_fin, hs]⟩
    exact orient_slots a b lo hle hpos (Equiv.ofBijective f bij) hvalid

/-- For exact outdegrees the lower constraints follow by applying the upper
constraints to complementary sets and using the prescribed total. -/
theorem exact_orientation_iff (a b : E → V) (d : V → ℤ) :
    (∃ tail : E → V, (∀ e, tail e = a e ∨ tail e = b e) ∧
      ∀ v, (degree tail v : ℤ) = d v) ↔
    (∑ v, d v) = (Fintype.card E : ℤ) ∧
    (∀ S : Finset V, (contained a b S : ℤ) ≤ ∑ v ∈ S, d v) := by
  constructor
  · rintro ⟨tail, ht, hd⟩
    constructor
    · simpa only [hd] using total_degree tail
    · intro S
      simpa only [hd] using (degree_bounds a b tail ht S).1
  · rintro ⟨htotal, hhi⟩
    have hlo (S : Finset V) : ∑ v ∈ S, d v ≤ (meeting a b S : ℤ) := by
      have h₁ := meeting_add_contained_compl a b S
      have h₂ := hhi Sᶜ
      have h₃ := S.sum_add_sum_compl d
      omega
    obtain ⟨tail, ht, hb⟩ := (orientation_iff a b d d (fun _ => le_rfl)).mpr ⟨hlo, hhi⟩
    exact ⟨tail, ht, fun v => le_antisymm (hb v).2 (hb v).1⟩

/-- Number of endpoint occurrences at a vertex, counting a loop twice. -/
def incidence (a b : E → V) (v : V) : ℕ :=
  degree a v + degree b v

/-- Number of edges with exactly one endpoint in the given set. -/
def boundary (a b : E → V) (S : Finset V) : ℤ :=
  (meeting a b S : ℤ) - contained a b S

omit [Fintype V] in
theorem sum_incidence (a b : E → V) (S : Finset V) :
    ∑ v ∈ S, (incidence a b v : ℤ) = (meeting a b S : ℤ) + contained a b S := by
  classical
  simp only [incidence, Nat.cast_add, sum_add_distrib, sum_degree, meeting, contained]
  rw [filter_or, filter_and, ← Nat.cast_add, ← Nat.cast_add, card_union_add_card_inter]

omit [Fintype V] in
theorem cut_iff (a b : E → V) (d : V → ℤ) (S : Finset V) :
    |∑ v ∈ S, (2 * d v - (incidence a b v : ℤ))| ≤ boundary a b S ↔
    (contained a b S : ℤ) ≤ ∑ v ∈ S, d v ∧ ∑ v ∈ S, d v ≤ (meeting a b S : ℤ) := by
  unfold boundary
  rw [sum_sub_distrib, ← mul_sum, sum_incidence, abs_le]
  omega

/-- Exact outdegrees are feasible iff their aggregate imbalance on every vertex
set is at most the size of its edge boundary. Taking the whole set forces the total. -/
theorem cut_orientation_iff (a b : E → V) (d : V → ℤ) :
    (∃ tail : E → V, (∀ e, tail e = a e ∨ tail e = b e) ∧
      ∀ v, (degree tail v : ℤ) = d v) ↔
    ∀ S : Finset V, |∑ v ∈ S, (2 * d v - (incidence a b v : ℤ))| ≤ boundary a b S := by
  constructor
  · rintro ⟨tail, ht, hd⟩ S
    apply (cut_iff a b d S).mpr
    simpa only [hd] using degree_bounds a b tail ht S
  · intro h
    have hc (S : Finset V) := (cut_iff a b d S).mp (h S)
    obtain ⟨tail, ht, hb⟩ := (orientation_iff a b d d (fun _ => le_rfl)).mpr
      ⟨fun S => (hc S).2, fun S => (hc S).1⟩
    exact ⟨tail, ht, fun v => le_antisymm (hb v).2 (hb v).1⟩

/-- A centered orientation interval permits a unit error at each vertex.
The parity hypothesis makes its two endpoints integral outdegrees. -/
theorem interval_orientation_iff (a b : E → V) (c : V → ℤ)
    (hop : ∀ v, Odd ((incidence a b v : ℤ) + c v)) :
    (∃ tail : E → V, (∀ e, tail e = a e ∨ tail e = b e) ∧
      ∀ v, |2 * (degree tail v : ℤ) - incidence a b v - c v| ≤ 1) ↔
    ∀ S : Finset V, |∑ v ∈ S, c v| ≤ boundary a b S + S.card := by
  choose lo hlo using hop
  have hrel (t : E → V) :
      (∀ v, |2 * (degree t v : ℤ) - incidence a b v - c v| ≤ 1) ↔
      (∀ v, lo v ≤ (degree t v : ℤ) ∧ (degree t v : ℤ) ≤ lo v + 1) := by
    apply forall_congr'
    intro v
    rw [abs_le]
    have := hlo v
    omega
  simp_rw [hrel]
  rw [orientation_iff a b lo (fun v => lo v + 1) (fun v => by omega), ← forall_and]
  apply forall_congr'
  intro S
  have hsum := sum_congr (s₁ := S) rfl (fun v _ => hlo v)
  simp [sum_add_distrib, ← mul_sum, sum_incidence] at hsum
  unfold boundary
  rw [abs_le, sum_add_distrib]
  simp only [sum_const, nsmul_eq_mul, mul_one]
  omega

end Bounds

/-! ## Simple graphs given by an adjacency relation

Use the rank to keep one representative of each unoriented edge. The rank says
nothing about which endpoint the orientation will ultimately choose. -/

section Relations

variable {Y : V → V → Prop} {ρ : V → ℕ}

private abbrev Ranked (Y : V → V → Prop) (ρ : V → ℕ) :=
  {e : V × V // Y e.1 e.2 ∧ ρ e.1 < ρ e.2}

private structure OrderData (Y : V → V → Prop) (ρ : V → ℕ) : Prop where
  symm : ∀ u v, Y u v → Y v u
  irr : ∀ v, ¬ Y v v
  inj : Function.Injective ρ

namespace OrderData

variable (r : OrderData Y ρ)

private def edge (u v : V) (h : Y u v) : Ranked Y ρ :=
  if hlt : ρ u < ρ v then ⟨(u, v), h, hlt⟩
  else ⟨(v, u), r.symm u v h, lt_of_le_of_ne (le_of_not_gt hlt)
    (fun he => r.irr u ((show v = u from r.inj he) ▸ h))⟩

omit [DecidableEq V] in
private theorem edge_spec (u v : V) (h : Y u v) :
    (r.edge u v h).1 = (u, v) ∨ (r.edge u v h).1 = (v, u) := by
  unfold edge
  split
  · exact .inl rfl
  · exact .inr rfl

omit [DecidableEq V] in
private theorem edge_eq (u v : V) (h : Y u v) (e : Ranked Y ρ)
    (he : e.1 = (u, v) ∨ e.1 = (v, u)) : r.edge u v h = e := by
  obtain ⟨⟨x, y⟩, hy, hlt⟩ := e
  change (x, y) = (u, v) ∨ (x, y) = (v, u) at he
  change ρ x < ρ y at hlt
  rcases he with he | he
  · cases he
    simp [edge, hlt]
  · cases he
    simp [edge, not_lt_of_ge hlt.le]

omit [DecidableEq V] in
private theorem edge_unique {u v w z : V} {h : Y u v} {k : Y w z}
    (he : r.edge u v h = r.edge w z k) :
    (u = w ∧ v = z) ∨ (u = z ∧ v = w) := by
  have hp := congrArg Subtype.val he
  rcases r.edge_spec u v h with hu | hu <;>
    rcases r.edge_spec w z k with hw | hw <;>
    rw [hu, hw, Prod.mk.injEq] at hp <;> tauto

variable [Fintype V] [DecidableRel Y]

omit [DecidableEq V] in
/-- Counting any subfamily of the edges at a vertex by the other endpoint. -/
private theorem count_star (v : V) (P : V → Prop) [DecidablePred P]
    (Q : Ranked Y ρ → Prop) [DecidablePred Q]
    (hrel : ∀ u (h : Y v u), P u ↔ Q (r.edge v u h))
    (hstar : ∀ e, Q e → e.1.1 = v ∨ e.1.2 = v) :
    (univ.filter fun u => Y v u ∧ P u).card = (univ.filter Q).card := by
  apply card_bij (fun u hu => r.edge v u (mem_filter.mp hu).2.1)
  · intro u hu
    exact mem_filter.mpr ⟨mem_univ _, (hrel u _).mp (mem_filter.mp hu).2.2⟩
  · intro u _ w _ h
    rcases r.edge_unique h with h' | h'
    · exact h'.2
    · exact h'.2.trans h'.1
  · intro e he
    have hq := (mem_filter.mp he).2
    rcases hstar e hq with hf | hs
    · have h : Y v e.1.2 := hf ▸ e.2.1
      have heq := r.edge_eq v e.1.2 h e (.inl (Prod.ext hf rfl))
      have hp := (hrel e.1.2 h).mpr (heq.symm ▸ hq)
      exact ⟨e.1.2, mem_filter.mpr ⟨mem_univ _, h, hp⟩, heq⟩
    · have h : Y v e.1.1 := hs ▸ r.symm _ _ e.2.1
      have heq := r.edge_eq v e.1.1 h e (.inr (Prod.ext rfl hs))
      have hp := (hrel e.1.1 h).mpr (heq.symm ▸ hq)
      exact ⟨e.1.1, mem_filter.mpr ⟨mem_univ _, h, hp⟩, heq⟩

private abbrev src (e : Ranked Y ρ) := e.1.1
private abbrev dst (e : Ranked Y ρ) := e.1.2

include r in
private theorem incidence_eq (v : V) :
    incidence (src (Y := Y) (ρ := ρ)) dst v = (univ.filter (Y v)).card := by
  have h := r.count_star v (fun _ => True) (fun e => src e = v ∨ dst e = v)
    (by
      intro u hy
      rcases r.edge_spec v u hy with h | h <;> simp [src, dst, h])
    (fun _ h => h)
  simp only [and_true, filter_or] at h
  rw [card_union_of_disjoint] at h
  · exact h.symm
  · refine disjoint_left.mpr ?_
    intro e he he'
    have heq : e.1.1 = e.1.2 := (mem_filter.mp he).2.trans (mem_filter.mp he').2.symm
    exact (ne_of_lt e.2.2) (congrArg ρ heq)

include r in
private theorem boundary_eq (S : Finset V) :
    boundary (src (Y := Y) (ρ := ρ)) dst S =
      (((univ : Finset (V × V)).filter fun e =>
        Y e.1 e.2 ∧ e.1 ∈ S ∧ e.2 ∉ S).card : ℤ) := by
  let B := (univ : Finset (Ranked Y ρ)).filter fun e => src e ∈ S ∨ dst e ∈ S
  have hcut : ((univ : Finset (V × V)).filter fun e =>
      Y e.1 e.2 ∧ e.1 ∈ S ∧ e.2 ∉ S).card =
      (B.filter fun e => ¬ (src e ∈ S ∧ dst e ∈ S)).card := by
    apply card_bij (fun p hp => r.edge p.1 p.2 (mem_filter.mp hp).2.1)
    · intro p hp
      obtain ⟨hy, hin, hout⟩ := (mem_filter.mp hp).2
      rcases r.edge_spec _ _ hy with h | h <;> simp [B, src, dst, h, hin, hout]
    · intro p hp q hq h
      rcases r.edge_unique h with h' | h'
      · exact Prod.ext h'.1 h'.2
      · exact ((mem_filter.mp hq).2.2.2 (h'.1 ▸ (mem_filter.mp hp).2.2.1)).elim
    · intro e he
      obtain ⟨hb, hn⟩ := mem_filter.mp he
      rcases (mem_filter.mp hb).2 with hin | hin
      · refine ⟨(e.1.1, e.1.2), mem_filter.mpr ⟨mem_univ _, e.2.1, hin, ?_⟩, ?_⟩
        · exact fun h => hn ⟨hin, h⟩
        · exact r.edge_eq _ _ _ e (.inl rfl)
      · refine ⟨(e.1.2, e.1.1), mem_filter.mpr ⟨mem_univ _, r.symm _ _ e.2.1, hin, ?_⟩, ?_⟩
        · exact fun h => hn ⟨h, hin⟩
        · exact r.edge_eq _ _ _ e (.inr rfl)
  have hi : (B.filter fun e => src e ∈ S ∧ dst e ∈ S).card =
      contained (src (Y := Y) (ρ := ρ)) dst S := by
    unfold B contained
    rw [filter_filter]
    congr 1
    apply filter_congr
    intro e _
    tauto
  have hsum := card_filter_add_card_filter_not (s := B) (fun e => src e ∈ S ∧ dst e ∈ S)
  rw [hi] at hsum
  rw [hcut]
  change (B.card : ℤ) - _ = _
  omega

end OrderData

variable [Fintype V]

/-- Orient a symmetric irreflexive relation with an error of at most one
around each prescribed imbalance. The boundary counts ordered pairs directed
from a set to its complement, so each crossing edge contributes once. -/
theorem relation_orientation (Y : V → V → Prop) [DecidableRel Y]
    (hsymm : ∀ u v, Y u v → Y v u) (hirr : ∀ v, ¬ Y v v)
    (ρ : V → ℕ) (hρ : Function.Injective ρ) (b : V → ℤ)
    (hop : ∀ v, Odd (((univ.filter (Y v)).card : ℤ) + b v))
    (hcut : ∀ S : Finset V, |∑ v ∈ S, b v| ≤
      (((univ : Finset (V × V)).filter fun e =>
        Y e.1 e.2 ∧ e.1 ∈ S ∧ e.2 ∉ S).card : ℤ) + S.card) :
    ∃ t : V → V → Bool, (∀ u v, Y u v → t u v ≠ t v u) ∧
      ∀ v, |2 * ((univ.filter fun u => Y v u ∧ t v u = true).card : ℤ) -
        (univ.filter (Y v)).card - b v| ≤ 1 := by
  let r : OrderData Y ρ := ⟨hsymm, hirr, hρ⟩
  obtain ⟨tail, ht, hb⟩ :=
    (interval_orientation_iff (OrderData.src (Y := Y) (ρ := ρ)) OrderData.dst b
      (fun v => by rw [r.incidence_eq]; exact hop v)).mpr
      (fun S => by rw [r.boundary_eq]; exact hcut S)
  let t (v u : V) := if h : Y v u then decide (tail (r.edge v u h) = v) else false
  have ht' (v u : V) (h : Y v u) : t v u = true ↔ tail (r.edge v u h) = v := by
    simp [t, h]
  refine ⟨t, ?_, ?_⟩
  · intro u v huv heq
    have hvu := hsymm u v huv
    have hflip : r.edge v u hvu = r.edge u v huv :=
      r.edge_eq v u hvu _ (r.edge_spec u v huv).symm
    have hends : tail (r.edge u v huv) = u ∨ tail (r.edge u v huv) = v := by
      have h := ht (r.edge u v huv)
      rcases r.edge_spec u v huv with h' | h' <;>
        simp only [OrderData.src, OrderData.dst, h'] at h
      · exact h
      · exact h.symm
    have hi := Bool.eq_iff_iff.mp heq
    rw [ht' u v huv, ht' v u hvu, hflip] at hi
    have he : u = v := hends.elim (fun h => h.symm.trans (hi.mp h))
      (fun h => (hi.mpr h).symm.trans h)
    exact hirr v (he ▸ huv)
  · intro v
    have hc := r.count_star v (fun u => t v u = true) (fun e => tail e = v) (ht' v)
      (fun e he => (ht e).elim (fun h => .inl (h.symm.trans he))
        (fun h => .inr (h.symm.trans he)))
    rw [hc, ← r.incidence_eq v]
    exact hb v

end Relations

end TotalOrientation

/-!
# Separated labels with a prescribed step

On an ordered finite graph, each vertex charges a fixed positive price for
each earlier neighbor of lower label. The final label must cover exactly
these charges above a prescribed base. The price and base are allowed to
depend on the vertex.
-/

namespace TotalBalance

open Finset

variable {V : Type*}

/-- A label exists for every list of already assigned values. No previous
value lies in the half-open interval from the label to the next price level. -/
theorem threshold_exists (S : Finset V) (f : V → ℤ) (a h : ℤ) (hh : 0 < h) :
    ∃ b : ℤ, b = a + h * ((S.filter fun u => f u < b).card : ℤ) ∧
      ∀ u ∈ S, f u < b ∨ b + h ≤ f u := by
  let w (k : ℕ) := a + h * (k : ℤ)
  let J (k : ℕ) := S.filter fun u => f u < w k
  let I := (range (S.card + 1)).filter fun k => k ≤ (J k).card
  have hI : I.Nonempty := ⟨0, mem_filter.mpr ⟨mem_range.mpr (by omega), Nat.zero_le _⟩⟩
  let k := I.max' hI
  have hk := (mem_filter.mp (max'_mem I hI)).2
  have hnext : (J (k + 1)).card ≤ k := by
    by_contra! h
    have hb : (J (k + 1)).card ≤ S.card := card_filter_le _ _
    have hm : k + 1 ∈ I := mem_filter.mpr ⟨mem_range.mpr (by omega), h⟩
    exact Nat.not_succ_le_self k (le_max' I _ hm)
  have step : w (k + 1) = w k + h := by simp [w, mul_add, add_assoc]
  have he : J k ⊆ J (k + 1) := by
    intro v hv
    obtain ⟨hu, hl⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨hu, by rw [step]; omega⟩
  have hc : (J k).card = k := le_antisymm ((card_le_card he).trans hnext) hk
  refine ⟨w k, ?_, ?_⟩
  · change w k = a + h * ((J k).card : ℤ)
    rw [hc]
  · have heq : J k = J (k + 1) := eq_of_subset_of_card_le he (hnext.trans hk)
    intro u hu
    by_cases lt : f u < w (k + 1)
    · have hmem : u ∈ J k := heq.symm ▸ (show u ∈ J (k + 1) from mem_filter.mpr ⟨hu, lt⟩)
      exact Or.inl (mem_filter.mp hmem).2
    · exact Or.inr (step ▸ le_of_not_gt lt)

/-- Simultaneous charges are possible for every acyclic list of earlier
neighbors of finite height. The prescribed bases can be negative. -/
theorem ordered_charge (N : V → Finset V) (a h : V → ℤ)
    (hh : ∀ v, 0 < h v) (ρ : V → ℕ) (m : ℕ) (hm : ∀ v, ρ v < m)
    (hN : ∀ v, ∀ u ∈ N v, ρ u < ρ v) :
    ∃ b : V → ℤ, ∀ v,
      b v = a v + h v * (((N v).filter fun u => b u < b v).card : ℤ) ∧
      ∀ u ∈ N v, b u < b v ∨ b v + h v ≤ b u := by
  suffices step : ∀ n : ℕ, ∃ b : V → ℤ, ∀ v, ρ v < n →
      b v = a v + h v * (((N v).filter fun u => b u < b v).card : ℤ) ∧
      ∀ u ∈ N v, b u < b v ∨ b v + h v ≤ b u by
    obtain ⟨b, hb⟩ := step m
    exact ⟨b, fun v => hb v (hm v)⟩
  intro n
  induction n with
  | zero => exact ⟨a, fun _ hv => (Nat.not_lt_zero _ hv).elim⟩
  | succ n ih =>
    obtain ⟨b, hb⟩ := ih
    choose c hc using fun v => threshold_exists (N v) b (a v) (h v) (hh v)
    let f := fun v => if ρ v < n then b v else c v
    refine ⟨f, fun v hv => ?_⟩
    have he : ∀ u ∈ N v, f u = b u := by
      intro u hu
      have hu' := hN v u hu
      exact ite_eq_left (by omega)
    have hfilter : ((N v).filter fun u => f u < f v) =
        ((N v).filter fun u => b u < f v) :=
      filter_congr fun u hu => by rw [he u hu]
    rw [hfilter]
    have hv' : f v = a v + h v * (((N v).filter fun u => b u < f v).card : ℤ) ∧
        ∀ u ∈ N v, b u < f v ∨ f v + h v ≤ b u := by
      by_cases hvc : ρ v < n
      · rw [show f v = b v from ite_eq_left hvc]
        exact hb v hvc
      · rw [show f v = c v from ite_eq_right hvc]
        exact hc v
    exact ⟨hv'.1, fun u hu => by rw [he u hu]; exact hv'.2 u hu⟩

section Incidences

variable [Fintype V]

/-- Finite row count, over the integers to allow signed balances. -/
def count (P : V → Prop) [DecidablePred P] : ℤ := (univ.filter P).card

theorem count_eq (P : V → Prop) [DecidablePred P] :
    count P = ∑ u, if P u then (1 : ℤ) else 0 := by
  simp [count, sum_boole]

variable (I : V → V → Prop) [DecidableRel I] (ρ : V → ℕ)

def before (v : V) := univ.filter fun u => I v u ∧ ρ u < ρ v

/-- Red on an internal edge if the vertex with larger rank also has
a larger label. The rank breaks ties of total degrees. -/
def internalRed (r : V → ℤ) (v u : V) : Prop :=
  (ρ u < ρ v ∧ r u < r v) ∨ (ρ v < ρ u ∧ r v < r u)

instance (r : V → ℤ) (v u : V) : Decidable (internalRed ρ r v u) := by
  unfold internalRed
  infer_instance

omit [Fintype V] in
theorem internal_swap (r : V → ℤ) (v u : V) :
    internalRed ρ r v u ↔ internalRed ρ r u v := or_comm

theorem count_filter (P : V → Prop) [DecidablePred P] :
    ((univ.filter P).card : ℤ) = ∑ u, if P u then (1 : ℤ) else 0 := count_eq P

/-- A later vertex decides the color on each internal edge. The earlier
one gets one unit in total from its red count and its lower-neighbor count,
regardless of the decision. -/
theorem internal_account (r : V → ℤ)
    (ord : ∀ v u, I v u → ρ v ≠ ρ u) (sep : ∀ v u, I v u → r v ≠ r u)
    (v : V) :
    count (fun u => I v u ∧ internalRed ρ r v u) + count (fun u => I v u ∧ r u < r v) =
    count (I v) - ((before I ρ v).card : ℤ) +
    2 * (((before I ρ v).filter fun u => r u < r v).card : ℤ) := by
  simp only [before, filter_filter, count, count_filter, ← sum_add_distrib,
    ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun u _ => ?_
  by_cases e : I v u
  · have o := ord v u e
    have h := sep v u e
    simp only [e, true_and, ite_true, internalRed]
    split_ifs <;> omega
  · simp [e]

theorem rank_comparison {a b i j m : ℕ}
    (hj : j < m) (h : m * a + i < m * b + j) :
    a ≤ b := by
  by_contra! hb
  have := Nat.mul_le_mul_left m (show b + 1 ≤ a by omega)
  rw [Nat.mul_add, Nat.mul_one] at this
  omega

/-- An injective finite rank refining a degree function. -/
theorem order_exists (D : V → ℕ) :
    ∃ ρ : V → ℕ, Function.Injective ρ ∧ ∀ u v, ρ u < ρ v → D u ≤ D v := by
  let e := Fintype.equivFin V
  let m := Fintype.card V
  let q := fun v => m * D v + (e v).val
  refine ⟨q, ?_, fun u v h => rank_comparison (e v).isLt h⟩
  intro u v he
  change m * D u + (e u).val = m * D v + (e v).val at he
  have he' := congrArg (· % m) he
  simp only [m, Nat.mul_add_mod, Nat.mod_eq_of_lt (e u).isLt,
    Nat.mod_eq_of_lt (e v).isLt] at he'
  exact e.injective (Fin.ext he')

/-- The charge equation specialized to edge colors with two counts. -/
theorem assign_internal (D : V → ℕ) (base : V → ℤ)
    (sym : ∀ u v, I u v → I v u) (irr : ∀ v, ¬ I v v)
    (inj : Function.Injective ρ) (inc : ∀ u v, ρ u < ρ v → D u ≤ D v) :
    ∃ r : V → ℤ,
      (∀ v, r v % 2 = base v % 2) ∧
      (∀ v u, I v u → r v ≠ r u) ∧
      (∀ v u, I v u → ¬ internalRed ρ r v u →
        (D v : ℤ) - r v ≠ (D u : ℤ) - r u) ∧
      ∀ v, r v = base v + count (fun u => I v u ∧ internalRed ρ r v u) +
        count (fun u => I v u ∧ r u < r v) - count (I v) + (before I ρ v).card := by
  classical
  have hne : ∀ v u, I v u → ρ v ≠ ρ u := by
    intro v u huv h
    apply irr v
    rwa [← inj h] at huv
  obtain ⟨r, h⟩ := ordered_charge (before I ρ) base (fun _ => 2) (by simp)
    ρ (univ.sup ρ + 1) (fun v => Nat.lt_succ_of_le (le_sup (f := ρ) (mem_univ v)))
    (fun _ _ h => (mem_filter.mp h).2.2)
  have hr : ∀ v u, I v u → r v ≠ r u := by
    intro v u hvu
    rcases lt_or_gt_of_ne (hne _ _ hvu) with hlt | hgt
    · have := (h u).2 v (mem_filter.mpr ⟨mem_univ _, sym _ _ hvu, hlt⟩)
      omega
    · have := (h v).2 u (mem_filter.mpr ⟨mem_univ _, hvu, hgt⟩)
      omega
  refine ⟨r, fun v => ?_, hr, ?_, fun v => ?_⟩
  · have := (h v).1
    omega
  · intro v u hvu hc
    have hsep := hr _ _ hvu
    unfold internalRed at hc
    rcases lt_or_gt_of_ne (hne _ _ hvu) with hlt | hgt
    · have := inc _ _ hlt
      omega
    · have := inc _ _ hgt
      omega
  · have hacc := internal_account I ρ r hne hr v
    have := (h v).1
    omega

end Incidences

/-- The exact total coloring conclusion. -/
def Solved [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ (a : V → Fin 2) (b : Sym2 V → Fin 2),
    let d := fun i : Fin 2 => fun v : V =>
      (univ.filter (fun w => G.Adj v w ∧ b s(v,w) = i)).card + if a v = i then 1 else 0
    ∀ u v, G.Adj u v → d (b s(u,v)) u ≠ d (b s(u,v)) v

variable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- All colored incidences at a vertex, including the vertex itself. -/
def total (v : V) : ℕ := (univ.filter (G.Adj v)).card + 1

theorem complete (R : V → V → Prop) [DecidableRel R] (r : V → ℤ)
    (sym : ∀ v u, R v u ↔ R u v)
    (slack : ∀ v, r v - count (fun u => G.Adj v u ∧ R v u) ∈ ({0,1} : Set ℤ))
    (red : ∀ v u, G.Adj v u → R v u → r v ≠ r u)
    (blue : ∀ v u, G.Adj v u → ¬R v u →
      (total G v : ℤ) - r v ≠ (total G u : ℤ) - r u) :
    Solved G := by
  let a := fun v => if r v = count (fun u => G.Adj v u ∧ R v u)
    then (0 : Fin 2) else 1
  let b : Sym2 V → Fin 2 := Sym2.lift
    ⟨fun v u => if R v u then 1 else 0, fun v u => by simp [sym v u]⟩

  let d := fun i : Fin 2 => fun v : V =>
    (univ.filter (fun w => G.Adj v w ∧ b s(v,w) = i)).card + if a v = i then 1 else 0
  have hr (v : V) : (d 1 v : ℤ) = r v := by
    have hs := slack v
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    have eb : ∀ w, b s(v,w) = 1 ↔ R v w := by
      intro w
      change (if R v w then (1 : Fin 2) else 0) = 1 ↔ _
      by_cases h : R v w <;> simp [h]
    have ed : univ.filter (fun w => G.Adj v w ∧ b s(v,w) = 1) =
        univ.filter (fun w => G.Adj v w ∧ R v w) :=
      filter_congr fun w _ => and_congr_right fun _ => eb w
    simp only [d, ed, Nat.cast_add, a]
    unfold count at *
    split <;> simp <;> omega
  have hb (v : V) : (d 0 v : ℤ) = (total G v : ℤ) - r v := by
    have hs : (d 0 v : ℤ) + (d 1 v : ℤ) = total G v := by
      have hc : count (fun u => G.Adj v u ∧ b s(v,u) = 0) +
          count (fun u => G.Adj v u ∧ b s(v,u) = 1) = count (G.Adj v) := by
        simp only [count_eq, ← sum_add_distrib]
        refine sum_congr rfl fun w _ => ?_
        generalize b s(v,w) = c
        fin_cases c <;> simp
      unfold count at hc
      simp only [d, total, Nat.cast_add, Nat.cast_one]
      generalize a v = c
      fin_cases c <;> simp <;> omega
    rw [hr] at hs
    omega
  refine ⟨a, b, fun v u e h => ?_⟩
  change d (b s(v,u)) v = d (b s(v,u)) u at h
  change d (if R v u then 1 else 0) v = d (if R v u then 1 else 0) u at h
  by_cases hR : R v u
  · rw [ite_eq_left hR] at h
    apply red v u e hR
    rw [← hr, ← hr u, h]
  · rw [ite_eq_right hR] at h
    apply blue v u e hR
    rw [← hb, ← hb u, h]

section EdgeClasses

variable (p : V → Bool) (ρ : V → ℕ) (r : V → ℤ) (t : V → V → Bool)

/-- Color flexibility comes from shores separated within each parity class. -/
abbrev flexible (v w : V) := G.Adj v w ∧ total G v % 2 = total G w % 2

abbrev inside (v w : V) := flexible G v w ∧ p v = p w

abbrev across (v w : V) := flexible G v w ∧ p v ≠ p w

abbrev fixedRed (v w : V) := G.Adj v w ∧ total G v % 2 ≠ total G w % 2 ∧ p v ≠ p w

abbrev marked (v w : V) :=
  fixedRed G p v w ∨ (inside G p v w ∧ internalRed ρ r v w) ∨
    (across G p v w ∧ t v w ≠ p v)

theorem flex_swap (v w : V) : flexible G v w ↔ flexible G w v :=
  and_congr (G.adj_comm v w) eq_comm

theorem inside_swap (v w : V) : inside G p v w ↔ inside G p w v :=
  and_congr (flex_swap G v w) eq_comm

theorem across_swap (v w : V) : across G p v w ↔ across G p w v :=
  and_congr (flex_swap G v w) ne_comm

theorem marked_swap (ht : ∀ v w, across G p v w → t v w ≠ t w v)
    (v w : V) : marked G p ρ r t v w ↔ marked G p ρ r t w v := by
  refine or_congr (and_congr (G.adj_comm v w) (and_congr ne_comm ne_comm))
    (or_congr (and_congr (inside_swap G p v w) (internal_swap ρ r v w)) ?_)
  rw [← across_swap G p v w]
  refine and_congr_right fun h => ?_
  have ht' := ht v w h
  have hp := h.2
  revert ht' hp
  cases t v w <;> cases t w v <;> cases p v <;> cases p w <;> simp

theorem marked_count (v : V) :
    count (fun u => G.Adj v u ∧ marked G p ρ r t v u) =
    count (fixedRed G p v) +
    count (fun u => inside G p v u ∧ internalRed ρ r v u) +
    count (fun u => across G p v u ∧ t v u ≠ p v) := by
  simp only [count_eq, ← sum_add_distrib]
  refine sum_congr rfl fun w _ => ?_
  by_cases ea : G.Adj v w
  · by_cases e : total G v % 2 = total G w % 2 <;> by_cases h : p v = p w <;>
      simp [marked, inside, across, flexible, fixedRed, ea, e, h]
  · simp [marked, inside, across, flexible, fixedRed, ea]

abbrev bit (q : Bool) : ℤ := if q then 1 else 0

theorem marked_red (hp : ∀ v, r v % 2 = bit (p v))
    (hi : ∀ v w, inside G p v w → r v ≠ r w)
    (v w : V) (_ : G.Adj v w) (h : marked G p ρ r t v w) : r v ≠ r w := by
  have hs : p v ≠ p w → r v ≠ r w := by
    intro hne he
    have hb : bit (p v) = bit (p w) := by rw [← hp, ← hp w, he]
    revert hne hb
    cases p v <;> cases p w <;> simp [bit]
  rcases h with h | h | h
  · exact hs h.2.2
  · exact hi _ _ h.1
  · exact hs h.1.2

theorem marked_blue (hp : ∀ v, r v % 2 = bit (p v))
    (hi : ∀ v w, inside G p v w → ¬ internalRed ρ r v w →
      (total G v : ℤ) - r v ≠ (total G w : ℤ) - r w)
    (v w : V) (e : G.Adj v w) (h : ¬ marked G p ρ r t v w) :
    (total G v : ℤ) - r v ≠ (total G w : ℤ) - r w := by
  have hv := hp v
  have hw := hp w
  by_cases he : total G v % 2 = total G w % 2
  · by_cases hq : p v = p w
    · have insideEdge : inside G p v w := ⟨⟨e, he⟩, hq⟩
      exact hi v w insideEdge fun hr => h (.inr (.inl ⟨insideEdge, hr⟩))
    · have hne : bit (p v) ≠ bit (p w) := by
        revert hq
        cases p v <;> cases p w <;> simp [bit]
      rw [← hv, ← hw] at hne
      omega
  · have hq : p v = p w := by
      by_contra hn
      exact h (.inl ⟨e, he, hn⟩)
    rw [hq] at hv
    omega

end EdgeClasses


section Balances

open TotalMaxCut

variable (p : V → Bool) (ρ : V → ℕ) (base r : V → ℤ)

abbrev center (v : V) : ℤ :=
  sign p v * (2 * (base v - count (fixedRed G p v) + (before (inside G p) ρ v).card) -
    count (across G p v) - count (inside G p v) - 1)

abbrev demand (v : V) : ℤ :=
  center G p ρ base v + sign p v *
    (2 * count (fun u => inside G p v u ∧ r u < r v) - count (inside G p v))

theorem demand_odd (v : V) :
    Odd (count (across G p v) + demand G p ρ base r v) := by
  rw [Int.odd_iff]
  simp only [demand, center, sign]
  split <;> omega

variable [DecidableEq V]

/-- Vertex colors buy one unit of slack at every vertex in every cut. -/
def Feasible : Prop := ∀ S : Finset V,
  |∑ v ∈ S, center G p ρ base v| + boundary (inside G p) S ≤
    (boundary (across G p) S : ℤ) + S.card

theorem route (hρ : Function.Injective ρ)
    (hsep : ∀ v u, inside G p v u → r v ≠ r u) (hf : Feasible G p ρ base) :
    ∃ t : V → V → Bool, (∀ v u, across G p v u → t v u ≠ t u v) ∧
      ∀ v, |2 * count (fun u => across G p v u ∧ t v u = true) -
        count (across G p v) - demand G p ρ base r v| ≤ 1 := by
  refine TotalOrientation.relation_orientation (across G p)
    (fun v u => (across_swap G p v u).mp) (fun v h => h.2 rfl)
    ρ hρ _ (demand_odd G p ρ base r) ?_
  intro S
  unfold demand
  rw [sum_add_distrib]
  exact (abs_add_le _ _).trans ((add_le_add le_rfl
    (imbalance_le (inside G p) p r (fun v u => (inside_swap G p v u).mp)
      (fun _ _ h => h.2) hsep S)).trans (hf S))

end Balances


section Realization

open TotalMaxCut

variable (p : V → Bool) (ρ : V → ℕ) (base r : V → ℤ) (t : V → V → Bool)

theorem bit_contrib (B : Prop) [Decidable B] (q a : Bool) :
    2 * (if B ∧ a ≠ q then (1 : ℤ) else 0) - (if B then 1 else 0) =
    (if q then -1 else 1) *
      (2 * (if B ∧ a = true then 1 else 0) - (if B then 1 else 0)) := by
  by_cases h : B <;> cases q <;> cases a <;> norm_num [h]

theorem across_red_count (v : V) :
    2 * count (fun u => across G p v u ∧ t v u ≠ p v) - count (across G p v) =
    sign p v *
      (2 * count (fun u => across G p v u ∧ t v u = true) - count (across G p v)) := by
  simp only [count_eq, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun u _ => ?_
  exact bit_contrib (across G p v u) (p v) (t v u)

theorem gap (v : V)
    (h : r v = base v + count (fun u => inside G p v u ∧ internalRed ρ r v u) +
      count (fun u => inside G p v u ∧ r u < r v) - count (inside G p v) +
      (before (inside G p) ρ v).card)
    (hstep : |2 * count (fun u => across G p v u ∧ t v u = true) -
      count (across G p v) - demand G p ρ base r v| ≤ 1) :
    r v - count (fun u => G.Adj v u ∧ marked G p ρ r t v u) ∈ ({0,1} : Set ℤ) := by
  rw [marked_count, Set.mem_insert_iff, Set.mem_singleton_iff]
  have he := across_red_count G p t v
  rw [abs_le] at hstep
  simp only [demand, center, sign] at he hstep
  by_cases hp : p v = true
  · rw [ite_eq_left hp] at he hstep
    omega
  · rw [ite_eq_right hp] at he hstep
    omega

/-- A signed cut criterion for a locally irregular total two-coloring. -/
theorem solve_of_feasible [DecidableEq V] (hρ : Function.Injective ρ)
    (hinc : ∀ u v, ρ u < ρ v → total G u ≤ total G v)
    (hb : ∀ v, base v % 2 = bit (p v)) (hf : Feasible G p ρ base) :
    Solved G := by
  obtain ⟨r, hbits, hsep, hblue, haccount⟩ :=
    assign_internal (inside G p) ρ (total G) base
      (fun v u => (inside_swap G p v u).mp) (fun v h => G.loopless.irrefl v h.1.1)
      hρ hinc
  obtain ⟨t, hswap, hstep⟩ := route G p ρ base r hρ hsep hf
  have hh := fun v => (hbits v).trans (hb v)
  exact complete G (marked G p ρ r t) r
    (marked_swap G p ρ r t hswap) (fun v => gap G p ρ base r t v (haccount v) (hstep v))
    (marked_red G p ρ r t hh hsep) (marked_blue G p ρ r t hh hblue)

end Realization


section Margins

open TotalMaxCut

abbrev within (v : V) : ℕ := (univ.filter (flexible G v)).card

theorem within_eq (p : V → Bool) (v : V) :
    (within G v : ℤ) = count (across G p v) + count (inside G p v) := by
  simp only [within, count, count_filter, ← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  by_cases hp : p v = p u <;> simp [inside, across, hp]

variable (p : V → Bool) (ρ : V → ℕ)

abbrev phase (v : V) := center G p ρ (fun u => bit (p u)) v

theorem phase_parity (v : V) :
    phase G p ρ v % 2 = (1 + (within G v : ℤ)) % 2 := by
  rw [within_eq G p]
  simp only [phase, center, sign]
  split <;> omega

theorem phase_lift (z : V → ℤ) (hz : ∀ v, z v % 4 = phase G p ρ v % 4) :
    ∃ b : V → ℤ, (∀ v, b v % 2 = bit (p v)) ∧ center G p ρ b = z := by
  refine ⟨fun v => bit (p v) + sign p v * ((z v - phase G p ρ v) / 2), ?_, ?_⟩
  · intro v
    have h := hz v
    simp only [sign, bit]
    split <;> omega
  · funext v
    have h := hz v
    simp only [phase, center, sign] at h ⊢
    split <;> rename_i hp
    · rw [ite_eq_left hp] at h
      omega
    · rw [ite_eq_right hp] at h
      omega

end Margins

end TotalBalance

namespace TotalLine

open Finset

variable {V U A : Type*}

variable [Fintype V] [DecidableEq A] [DecidableEq U]

/-- Only endpoint-label pairs that actually occur are needed. -/
abbrev Index (e : V → Finset U) (tag : V → A) :=
  ↥(univ.biUnion fun v => e v ×ˢ {tag v})

def rows (e : V → Finset U) (tag : V → A) (i : Index e tag) : Finset V :=
  univ.filter fun v => i.val ∈ e v ×ˢ {tag v}

variable [DecidableEq V]

theorem common_rows (e : V → Finset U) (tag : V → A) (v w : V) :
    (univ.filter fun i => v ∈ rows e tag i ∧ w ∈ rows e tag i).card =
      if tag v = tag w then (e v ∩ e w).card else 0 := by
  have hc : (univ.filter fun i => v ∈ rows e tag i ∧ w ∈ rows e tag i).card =
      (e v ×ˢ {tag v} ∩ e w ×ˢ {tag w}).card := by
    apply card_bij (fun i _ => i.val)
    · intro i hi
      simpa only [mem_filter, mem_univ, true_and, rows, mem_inter] using hi
    · intro i _ j _ hij
      exact Subtype.ext hij
    · intro p hp
      have h : p ∈ univ.biUnion (fun x => e x ×ˢ {tag x}) :=
        mem_biUnion.mpr ⟨v, mem_univ _, (mem_inter.mp hp).1⟩
      refine ⟨⟨p, h⟩, ?_, rfl⟩
      simpa only [mem_filter, mem_univ, true_and, rows, mem_inter] using hp
  rw [hc, product_inter_product, card_product]
  by_cases ht : tag v = tag w
  · simp [ht]
  · rw [inter_singleton_of_notMem (by simpa using Ne.symm ht)]
    simp [ht]

end TotalLine


namespace TotalBalance

open Finset TotalMaxCut TotalMargin

variable {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A parity-compatible lift of the signed cut margin suffices. -/
theorem solve_signed (p : V → Bool) (δ : V → ℤ)
    (h : BoundaryLift (signed (flexible G) p) δ) :
    Solved G := by
  obtain ⟨ρ, hρ, hinc⟩ := order_exists (total G)
  have hphase (v : V) : ∃ z : ℤ, z % 4 = phase G p ρ v % 4 ∧ |z - δ v| ≤ 1 := by
    have hd : δ v % 2 = (within G v : ℤ) % 2 := by
      rw [h.1, signed_degree (flexible G) p (fun u hu => G.loopless.irrefl u hu.1)]
    have hp := phase_parity G p ρ v
    by_cases h0 : (δ v + 1) % 4 = phase G p ρ v % 4
    · exact ⟨δ v + 1, h0, by simp⟩
    · exact ⟨δ v - 1, by omega, by simp⟩
  choose z hz hw using hphase
  obtain ⟨b, hb, hc⟩ := phase_lift G p ρ z hz
  apply solve_of_feasible G p ρ b hρ hinc hb
  intro S
  rw [hc]
  have hS := h.2 S
  rw [signed_cut] at hS
  change |∑ v ∈ S, δ v| ≤ (boundary (across G p) S : ℤ) - boundary (inside G p) S at hS
  have hr : |(∑ v ∈ S, z v) - ∑ v ∈ S, δ v| ≤ (S.card : ℤ) := calc
    _ = |∑ v ∈ S, (z v - δ v)| := by rw [sum_sub_distrib]
    _ ≤ ∑ v ∈ S, |z v - δ v| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _v ∈ S, (1 : ℤ) := sum_le_sum fun v _ => hw v
    _ = _ := by simp
  rw [abs_le] at hS hr
  rw [← le_sub_iff_add_le, abs_le]
  omega

end TotalBalance

/-!
# Generalized line graphs and private pairs

A row indexed by an endpoint contains its incident edge vertices and any
number of private vertices. Each private pair in that row is nonadjacent.
All other pairs in the row are adjacent. The two private vertices of each
pair occur in no other row. Ordinary columns may occur in at most two rows.

The auxiliary incidence construction below controls every connected component
at once. The exceptional columns have even degree after the paired edges
are deleted. Everywhere else both ends of each deleted pair have the same
shore, so one signed difference row cancels that pair exactly.
-/

namespace TotalGeneralized

open Finset TotalMaxCut TotalMargin

variable {V U : Type*} [DecidableEq V]

/-- The number of extra incidences needed to enforce the private pair. -/
def extra (m : V → V) (v : V) : ℕ := if m v = v then 0 else 1

/-- A new column indexed by the unordered pair joins the two new rows.
Unused pair labels and the auxiliary rows at fixed points cause no incidences. -/
private def aug (C : U → Finset V) (m : V → V) : U ⊕ V → Finset (V ⊕ Sym2 V)
  | .inl i => (C i).image Sum.inl
  | .inr v => if m v = v then ∅ else {Sum.inl v, Sum.inr s(v,m v)}

private theorem left_inj {A B : Type*} :
    Function.Injective (Sum.inl : A → A ⊕ B) :=
  fun _ _ h => Sum.inl.inj h

variable [Fintype U] [Fintype V]

private theorem aug_count [DecidableEq U] (C : U → Finset V) (m : V → V) (v : V) :
    (col (aug C m) (Sum.inl v)).card = (col C v).card + extra m v := by
  let T : Finset (U ⊕ V) := (col C v).image Sum.inl
  have eq : col (aug C m) (Sum.inl v) =
      if m v = v then T else insert (Sum.inr v) T := by
    ext i
    rw [col, mem_filter]
    cases i with
    | inl i => by_cases hm : m v = v <;> simp [col, aug, hm, T]
    | inr u =>
      by_cases hu : u = v
      · subst u
        by_cases hm : m v = v <;> simp [col, aug, hm, T]
      · by_cases hm : m v = v <;> by_cases hn : m u = u <;>
          simp [col, aug, hm, hn, hu, Ne.symm hu, T]
  have ht : T.card = (col C v).card := card_image_of_injective _ left_inj
  have hn : Sum.inr v ∉ T := by simp [T]
  rw [eq]
  by_cases hm : m v = v <;> simp [hm, extra, hn, ht]

private theorem aug_two [DecidableEq U] (C : U → Finset V) (m : V → V)
    (cap : ∀ v, (col C v).card + extra m v ≤ 2) (x : V ⊕ Sym2 V) :
    (col (aug C m) x).card ≤ 2 := by
  cases x with
  | inl v => rw [aug_count]; exact cap v
  | inr b =>
    refine Sym2.inductionOn b fun v u => ?_
    have sub : col (aug C m) (Sum.inr s(v,u)) ⊆ {Sum.inr v, Sum.inr u} := by
      intro i hi
      have hx := (mem_filter.mp hi).2
      cases i with
      | inl i => simp [aug] at hx
      | inr w =>
        by_cases hm : m w = w
        · simp [aug, hm] at hx
        · have eq : s(v,u) = s(w,m w) := by simpa [aug, hm] using hx
          have hw : w ∈ s(v,u) := by rw [eq]; simp
          simpa using hw
    refine (card_le_card sub).trans ?_
    by_cases h : v = u <;> simp [h]

/-- The signs are used off D. All incidences at D are saturated, including
one auxiliary incidence at each moved point of m. -/
structure Signing (C : U → Finset V) (m : V → V) (p : V → Bool) (D : Finset V) : Prop where
  stable : ∀ i v u, v ∈ C i → u ∈ C i → (v ∈ D ↔ u ∈ D)
  balanced : ∀ i, |∑ v ∈ C i, (if v ∈ D then 0 else sign p v)| ≤ 1
  saturated : ∀ v ∈ D, (col C v).card + extra m v = 2
  even_rows : ∀ i v, v ∈ C i → v ∈ D → Even (C i).card
  together : ∀ v, v ∉ D → p v = p (m v)

/-- Enforce equal signs on each pair using two two-element auxiliary rows.
The statement does not need any assumption on intersections between rows. -/
theorem signing [DecidableEq U] (C : U → Finset V) (m : V → V)
    (inv : Function.Involutive m) (cap : ∀ v, (col C v).card + extra m v ≤ 2) :
    ∃ p D, Signing C m p D := by
  have two := aug_two C m cap
  obtain ⟨P, R, good, he, hr⟩ := TotalStars.balance_or_even (aug C m) two
  let p (v : V) := P (Sum.inl v)
  let D := univ.filter fun v : V => marked (aug C m) R (Sum.inl v)
  have mem (v : V) : v ∈ D ↔ marked (aug C m) R (Sum.inl v) := by simp [D]
  have base (i : U) (v : V) (hv : v ∈ C i) : v ∈ D ↔ Sum.inl i ∈ R :=
    (mem v).trans (row_sides (aug C m) R two hr (by simp [aug, hv]))
  have aux (v : V) (hm : m v ≠ v) : v ∈ D ↔ Sum.inr v ∈ R :=
    (mem v).trans (row_sides (aug C m) R two hr (by simp [aug, hm]))
  have bridge (v : V) (hm : m v ≠ v) :
      v ∈ D ↔ marked (aug C m) R (Sum.inr s(v,m v)) :=
    (aux v hm).trans (row_sides (aug C m) R two hr (by simp [aug, hm])).symm
  have tie (v : V) (hm : m v ≠ v) (hv : v ∉ D) :
      p v = !(P (Sum.inr s(v,m v))) := by
    have hs := good (Sum.inr v) (mt (aux v hm).mpr hv)
    cases h : P (Sum.inl v) <;> cases k : P (Sum.inr s(v,m v)) <;>
      simp [p, h] <;> norm_num [aug, hm, h, k] at hs
  refine ⟨p, D, fun i v u hv hu => (base i v hv).trans (base i u hu).symm, ?_, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : Sum.inl i ∈ R
    · have hz : (∑ v ∈ C i, (if v ∈ D then 0 else sign p v)) = 0 :=
        sum_eq_zero fun v hv => ite_eq_left ((base i v hv).mpr hi)
      simp [hz]
    · have hs := good (Sum.inl i) hi
      rw [aug, sum_image left_inj.injOn] at hs
      have eq : (∑ v ∈ C i, (if v ∈ D then 0 else sign p v)) =
          ∑ v ∈ C i, sign p v :=
        sum_congr rfl fun v hv => ite_eq_right (mt (base i v hv).mp hi)
      rw [eq]
      exact hs
  · intro v hv
    obtain ⟨a, _, b, _, ne, eq⟩ := marked_pair (aug C m) R two hr _ ((mem v).mp hv)
    rw [← aug_count, eq]
    simp [Ne.symm ne]
  · intro i v hv hd
    have hh := he (Sum.inl i) ((base i v hv).mp hd)
    rw [aug, card_image_of_injective _ left_inj] at hh
    exact hh
  · intro v hv
    by_cases hm : m v = v
    · rw [hm]
    have hn : m (m v) ≠ m v := by rw [inv v]; exact Ne.symm hm
    have swap : s(m v,m (m v)) = s(v,m v) := by
      rw [inv v]
      ext x
      simp [or_comm]
    have hw := bridge (m v) hn
    rw [swap] at hw
    have hu : m v ∉ D := mt (hw.trans (bridge v hm).symm).mp hv
    rw [tie v hm hv, tie (m v) hn hu, swap]

/-- Fill the missing pair edges to form ordinary clique rows. -/
abbrev filled (E : V → V → Prop) (m : V → V) (v u : V) : Prop :=
  E v u ∨ (m v ≠ v ∧ m v = u)

/-- The involution fixes the ordinary vertices. Each moved point can appear
in only one row. Filling its missing edge gives an exact clique cover. -/
structure Packing (C : U → Finset V) (m : V → V)
    (E : V → V → Prop) [DecidableRel E] : Prop where
  inv : Function.Involutive m
  apart : ∀ v, ¬ E v (m v)
  cap : ∀ v, (col C v).card + extra m v ≤ 2
  cover : Covers C (filled E m)

section Lift

variable {C : U → Finset V} {m : V → V} {E : V → V → Prop} [DecidableRel E]
  {p : V → Bool} {D : Finset V}

omit [Fintype V] in
theorem Packing.same (h : Packing C m E) (s : Signing C m p D) {v u : V}
    (e : filled E m v u) : v ∈ D ↔ u ∈ D := by
  by_cases ne : v = u
  · rw [ne]
  obtain ⟨i, hv, hu⟩ := Covers.adj C h.cover ne e
  exact s.stable i v u hv hu

omit [Fintype V] in
theorem Packing.same_pair (h : Packing C m E) (s : Signing C m p D) (v : V) :
    v ∈ D ↔ m v ∈ D := by
  by_cases hm : m v = v
  · rw [hm]
  exact h.same s (Or.inr ⟨hm, rfl⟩)

theorem Packing.degree (h : Packing C m E) (v : V) :
    (univ.filter (filled E m v)).card = (univ.filter (E v)).card + extra m v := by
  by_cases hm : m v = v
  · simp [filled, extra, hm]
  have eq : univ.filter (filled E m v) = insert (m v) (univ.filter (E v)) := by
    ext u
    simp [filled, hm, eq_comm, or_comm]
  have hn : m v ∉ univ.filter (E v) := by simp [h.apart]
  rw [eq, card_insert_of_notMem hn, extra, ite_eq_right hm]

/-- Each saturated column loses exactly one degree for each extra incidence.
Its remaining degree is even, even when the column was private. -/
theorem Packing.even (h : Packing C m E) (s : Signing C m p D) (h0 : ∀ v, ¬ E v v)
    (v : V) (hv : v ∈ D) : Even (univ.filter (E v)).card := by
  have zero : ∀ u, ¬ filled E m u u := by simp [filled, h0]
  have par : ((univ.filter (filled E m v)).card : ℤ) % 2 = ((col C v).card : ℤ) % 2 := by
    rw [Covers.degree C h.cover zero]
    have eq : (∑ _i ∈ col C v, (1 : ℤ)) = (col C v).card := by simp
    rw [← eq]
    refine Int.ModEq.sum fun i hi => ?_
    have hi' : v ∈ C i := (mem_filter.mp hi).2
    have he := Nat.even_iff.mp (s.even_rows i v hi' hv)
    change ((C i).card - (1 : ℤ)) % 2 = 1 % 2
    omega
  rw [h.degree v, Nat.cast_add] at par
  have hh := s.saturated v hv
  rw [Nat.even_iff]
  omega

/-- Select the lower rank in a moved pair and add the difference of its
two unit vectors. This removes one positive off-diagonal entry. -/
def correction (D : Finset V) (m : V → V) (r : V → ℕ) (i v : V) : ℤ :=
  if i ∉ D ∧ r i < r (m i) then
    (if i = v then 1 else 0) - (if m i = v then 1 else 0)
  else 0

theorem correction_zero (D : Finset V) (m : V → V) (r : V → ℕ) (i : V) :
    ∑ v, correction D m r i v = 0 := by
  by_cases h : i ∉ D ∧ r i < r (m i) <;> simp [correction, h, sum_sub_distrib]

theorem correction_dot (D : Finset V) (m : V → V) (inv : Function.Involutive m)
    (same : ∀ v, v ∈ D ↔ m v ∈ D) (r : V → ℕ) (hr : Function.Injective r)
    (v u : V) (ne : v ≠ u) :
    ∑ i, correction D m r i v * correction D m r i u =
      if m v = u ∧ v ∉ D then -1 else 0 := by
  have eq : (∑ i, correction D m r i v * correction D m r i u) =
      ∑ i ∈ ({v,u} : Finset V), correction D m r i v * correction D m r i u := by
    refine (sum_subset (subset_univ _) ?_).symm
    intro i _ hi
    simp only [mem_insert, mem_singleton, not_or] at hi
    by_cases hm : m i = v
    · simp [correction, hi.2, hm, ne]
    · simp [correction, hi.1, hm]
  rw [eq, sum_pair ne]
  by_cases hm : m v = u
  · have hn : m u = v := by rw [← hm, inv v]
    have st := same v
    rw [hm] at st
    rcases lt_or_gt_of_ne (hr.ne ne) with hl | hl <;>
      by_cases hv : v ∈ D <;>
        simp [correction, hm, hn, ne, Ne.symm ne, hl, not_lt_of_ge hl.le, ← st, hv]
  · have hn : m u ≠ v := fun hu => hm (by rw [← hu, inv u])
    simp [correction, hm, hn, ne, Ne.symm ne]

/-- Original clique rows on the nonexceptional columns, followed by the
difference rows indexed by possible first endpoints of the missing pairs. -/
def factor (C : U → Finset V) (m : V → V) (D : Finset V)
    (p : V → Bool) (r : V → ℕ) : U ⊕ V → V → ℤ
  | .inl i, v => if v ∈ C i then (if v ∈ D then 0 else sign p v) else 0
  | .inr i, v => correction D m r i v

theorem Signing.factor_bound (s : Signing C m p D) (r : V → ℕ) (i : U ⊕ V) :
    |∑ v, factor C m D p r i v| ≤ 1 := by
  cases i with
  | inl i =>
    have eq : univ.filter (fun v => v ∈ C i) = C i := by ext; simp
    simp only [factor]
    rw [← sum_filter, eq]
    exact s.balanced i
  | inr i => simp [factor, correction_zero]

/-- The exact signed Gram identity away from the diagonal. -/
theorem Packing.factor_dot (h : Packing C m E) (s : Signing C m p D)
    (r : V → ℕ) (hr : Function.Injective r) (v u : V) (ne : v ≠ u) :
    ∑ i, factor C m D p r i v * factor C m D p r i u =
      signed (fun x y => E x y ∧ x ∉ D) p v u := by
  let a (x : V) := if x ∈ D then 0 else sign p x
  have base : (∑ i : U, factor C m D p r (.inl i) v * factor C m D p r (.inl i) u) =
      (if filled E m v u then (1 : ℤ) else 0) * (a v * a u) := by
    rw [← h.cover v u ne, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    by_cases hv : v ∈ C i <;> by_cases hu : u ∈ C i <;> simp [factor, a, hv, hu]
  rw [Fintype.sum_sum_type, base]
  simp only [factor, correction_dot D m h.inv (h.same_pair s) r hr v u ne]
  by_cases e : E v u
  · have hm : m v ≠ u := fun hm => h.apart v (hm.symm ▸ e)
    have st : v ∈ D ↔ u ∈ D := h.same s (Or.inl e)
    by_cases hd : v ∈ D <;> simp [a, signed, filled, e, hm, ← st, hd]
  · by_cases hm : m v = u
    · have st := h.same_pair s v
      rw [hm] at st
      by_cases hd : v ∈ D
      · simp [a, signed, filled, e, hm, hd]
      · have hpu : p v = p u := (s.together v hd).trans (congrArg p hm)
        cases k : p u <;>
          norm_num [a, signed, filled, e, hm, Ne.symm ne, ← st, hd, sign, hpu, k]
    · simp [signed, filled, e, hm]

/-- The full signed cut certificate for a generalized clique-row packing.
No connectivity or parity assumptions on the components are needed. -/
theorem Packing.lift [DecidableEq U] (h : Packing C m E)
    (hs : ∀ v u, E v u → E u v) (h0 : ∀ v, ¬ E v v) :
    ∃ (p : V → Bool) (δ : V → ℤ), BoundaryLift (signed E p) δ := by
  obtain ⟨p, D, s⟩ := signing C m h.inv h.cap
  have same (v u : V) (e : E v u) : v ∈ D ↔ u ∈ D := h.same s (Or.inl e)
  obtain ⟨q, hq⟩ := even_lift (fun v u => E v u ∧ v ∈ D)
    (fun v u e => ⟨hs _ _ e.1, (same v u e.1).mp e.2⟩) (fun v e => h0 v e.1)
    (fun v => by
      by_cases hv : v ∈ D
      · simpa only [hv, and_true] using h.even s h0 v hv
      · simp [hv])
  obtain ⟨r, hr, _⟩ := TotalBalance.order_exists (fun _ : V => 0)
  obtain ⟨δ, hδ⟩ := gram _ (factor C m D p r) (s.factor_bound r) (h.factor_dot s r hr)
  exact glue E (fun v => v ∈ D) same hq hδ

end Lift

end TotalGeneralized

namespace TotalGeneralized

open Finset TotalMargin

variable {V U A : Type*}

/-- Ordinary vertices correspond to distinct two-element endpoint sets.
Singletons are private vertices, with m interchanging the two members of
each missing pair. Empty columns and unpaired singletons are also allowed. -/
structure Model (G : SimpleGraph V) (e : V → Finset U) (m : V → V) : Prop where
  capacity : ∀ v, (e v).card ≤ 2
  simple : ∀ v u, e v = e u → (e v).card = 2 → v = u
  inv : Function.Involutive m
  private_pair : ∀ v, m v ≠ v → ∃ i, e v = {i} ∧ e (m v) = {i}
  adj_iff : ∀ v u, v ≠ u → (G.Adj v u ↔ m v ≠ u ∧ ∃ i, i ∈ e v ∧ i ∈ e u)

variable {G : SimpleGraph V} {e : V → Finset U} {m : V → V} [DecidableEq U]

theorem Model.inter_le_one (h : Model G e m) (v u : V) (ne : v ≠ u) :
    (e v ∩ e u).card ≤ 1 := by
  by_contra! hge
  have hv : e v ∩ e u = e v :=
    eq_of_subset_of_card_le inter_subset_left ((h.capacity v).trans hge)
  have hu : e v ∩ e u = e u :=
    eq_of_subset_of_card_le inter_subset_right ((h.capacity u).trans hge)
  rw [hv] at hge
  exact ne (h.simple v u (hv.symm.trans hu) (le_antisymm (h.capacity v) hge))

variable [DecidableEq A]

/-- A pair crossing two label classes becomes two unpaired private vertices. -/
def matched (m : V → V) (tag : V → A) (v : V) : V :=
  if tag v = tag (m v) then m v else v

theorem matched_inv (inv : Function.Involutive m) (tag : V → A) :
    Function.Involutive (matched m tag) := by
  intro v
  by_cases ht : tag v = tag (m v)
  · have eq : matched m tag v = m v := ite_eq_left ht
    rw [eq]
    have ht' : tag (m v) = tag (m (m v)) := by rw [inv v]; exact ht.symm
    rw [matched, ite_eq_left ht', inv v]
  · simp [matched, ht]

variable [DecidableEq V]

theorem Model.filled_iff (h : Model G e m) (tag : V → A) (v u : V) (ne : v ≠ u) :
    filled (fun x y => G.Adj x y ∧ tag x = tag y) (matched m tag) v u ↔
      tag v = tag u ∧ (e v ∩ e u).Nonempty := by
  have eq : (matched m tag v ≠ v ∧ matched m tag v = u) ↔ tag v = tag u ∧ m v = u := by
    by_cases hm : m v = u
    · by_cases ht : tag v = tag u <;> simp [matched, hm, ht, Ne.symm ne]
    · by_cases ht : tag v = tag (m v) <;> simp [matched, ht, hm]
  rw [filled, h.adj_iff v u ne, eq]
  by_cases hm : m v = u
  · obtain ⟨i, hi, hj⟩ := h.private_pair v (by rw [hm]; exact Ne.symm ne)
    rw [hm] at hj
    simp [hm, hi, hj]
  · simp [hm, Finset.Nonempty, and_comm]

variable [Fintype V] [DecidableRel G.Adj]

/-- Restrict to the edges within label classes. No endpoint finiteness
assumption is necessary since only endpoint-label pairs in use are kept. -/
theorem Model.packing (h : Model G e m) (tag : V → A) :
    Packing (TotalLine.rows e tag) (matched m tag)
      (fun v u => G.Adj v u ∧ tag v = tag u) := by
  refine ⟨matched_inv h.inv tag, ?_, ?_, ?_⟩
  · intro v hv
    by_cases hm : matched m tag v = v
    · exact G.loopless.irrefl v (by simpa only [hm] using hv.1)
    have eq : m v = matched m tag v := by
      by_cases ht : tag v = tag (m v)
      · simp [matched, ht]
      · exact (hm (by simp [matched, ht])).elim
    exact ((h.adj_iff v _ (Ne.symm hm)).mp hv.1).1 eq
  · intro v
    have hx : (col (TotalLine.rows e tag) v).card = (e v).card := by
      simpa [col] using TotalLine.common_rows e tag v v
    rw [hx, extra]
    by_cases hm : matched m tag v = v
    · simpa [hm] using h.capacity v
    · have hn : m v ≠ v := fun k => hm (by simp [matched, k])
      obtain ⟨i, hi, _⟩ := h.private_pair v hn
      simp [hm, hi]
  · intro v u ne
    rw [← natCast_card_filter, TotalLine.common_rows]
    have eq := h.filled_iff tag v u ne
    by_cases ht : tag v = tag u
    · by_cases hp : (e v ∩ e u).Nonempty
      · have one : (e v ∩ e u).card = 1 :=
          le_antisymm (h.inter_le_one v u ne) (card_pos.mpr hp)
        rw [ite_eq_left ht, one, ite_eq_left (eq.mpr ⟨ht, hp⟩)]
        rfl
      · have hn := mt eq.mp (fun k => hp k.2)
        rw [ite_eq_left ht, ite_eq_right hn, not_nonempty_iff_eq_empty.mp hp]
        simp
    · have hn := mt eq.mp (fun k => ht k.1)
      simp [ht, hn]

theorem Model.lift (h : Model G e m) (tag : V → A) :
    ∃ (p : V → Bool) (δ : V → ℤ),
      BoundaryLift (signed (fun v u => G.Adj v u ∧ tag v = tag u) p) δ :=
  (h.packing tag).lift (fun _ _ e => ⟨e.1.symm, e.2.symm⟩)
    (fun v e => G.loopless.irrefl v e.1)

end TotalGeneralized

namespace TotalBalance

open TotalGeneralized TotalMargin

variable {V U : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A generalized row description is needed only on same-parity edges. -/
theorem solve_paired_rows [Fintype U] [DecidableEq U] {C : U → Finset V} {m : V → V}
    (h : Packing C m (flexible G)) : Solved G := by
  obtain ⟨p, δ, hd⟩ := h.lift (fun v u => (flex_swap G v u).mp)
    (fun v e => G.loopless.irrefl v e.1)
  exact solve_signed G p δ hd

open Finset

omit [Fintype V] in
private theorem change_edges [Fintype U] [DecidableEq U] {C : U → Finset V} {m : V → V}
    {E F : V → V → Prop} [DecidableRel E] [DecidableRel F]
    (h : Packing C m E) (hEF : E = F) : Packing C m F := by
  subst F
  convert h using 1

/-- The two degree-parity classes may have separate generalized line graph
representations. Cross-class incidences only affect the original degrees. -/
theorem solve_generalized_classes [DecidableEq U] (e : V → Finset U) (m : V → V)
    (hsize : ∀ v, (e v).card ≤ 2)
    (hsimple : ∀ v w, e v = e w → (e v).card = 2 → v = w)
    (hinv : Function.Involutive m)
    (hp : ∀ v, m v ≠ v → ∃ i, e v = {i} ∧ e (m v) = {i})
    (hadj : ∀ v w, v ≠ w →
      (univ.filter (G.Adj v)).card % 2 = (univ.filter (G.Adj w)).card % 2 →
      (G.Adj v w ↔ m v ≠ w ∧ ∃ i, i ∈ e v ∧ i ∈ e w)) :
    Solved G := by
  classical
  let L : SimpleGraph V :=
    { Adj := fun v w => v ≠ w ∧ m v ≠ w ∧ ∃ i, i ∈ e v ∧ i ∈ e w
      symm := by
        constructor
        rintro v w ⟨ne, nm, i, h, k⟩
        refine ⟨ne.symm, ?_, i, k, h⟩
        intro eq
        exact nm (by rw [← eq, hinv])
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  have hm : Model L e m :=
    ⟨hsize, hsimple, hinv, hp, fun v w ne => and_iff_right ne⟩
  let tag := fun v => total G v % 2
  apply solve_paired_rows G (C := TotalLine.rows e tag) (m := matched m tag)
  apply change_edges (hm.packing tag)
  funext v w
  apply propext
  by_cases ne : v = w
  · subst w
    simp [flexible]
  · refine and_congr_left fun ht => (hm.adj_iff v w ne).trans (hadj v w ne ?_).symm
    unfold tag total at ht
    omega

end TotalBalance

theorem Conjectures.PaperProblems.ParityGeneralizedLineTotalColoring :
  (by
  classical
  exact ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (U : Type) (e : V → Finset U) (m : V → V),
    (∀ v, (e v).card ≤ 2) →
    (∀ v w, e v = e w → (e v).card = 2 → v = w) →
    Function.Involutive m →
    (∀ v, m v ≠ v → ∃ i, e v = {i} ∧ e (m v) = {i}) →
    (∀ v w, v ≠ w →
      (Finset.univ.filter (G.Adj v)).card % 2 =
        (Finset.univ.filter (G.Adj w)).card % 2 →
      (G.Adj v w ↔ m v ≠ w ∧ ∃ i, i ∈ e v ∧ i ∈ e w)) →
      ∃ (a : V → Fin 2) (b : Sym2 V → Fin 2),
        let d := fun i : Fin 2 => fun v : V =>
          (Finset.univ.filter (fun w => G.Adj v w ∧ b s(v,w) = i)).card +
            if a v = i then 1 else 0
        ∀ u v, G.Adj u v → d (b s(u,v)) u ≠ d (b s(u,v)) v) := by
  intro V _ G _ U e m hsize hsimple hinv hp hadj
  classical
  exact TotalBalance.solve_generalized_classes G e m hsize hsimple hinv hp hadj
