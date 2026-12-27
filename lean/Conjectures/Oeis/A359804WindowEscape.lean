import Mathlib

/-!
Finite-memory bounds for greedy multiples.

Motivated by David James Sycamore, OEIS A359804, and its two-step
selector rule. This is a general frequency inequality developed while
studying first visits to prime thresholds. It does not assume a
permutation or decide the ordering of primes in the original sequence.
-/

open Finset
namespace PrimeVisits

/-- A greedy multiple stream, with the initial 1 omitted.
The selector may be composite and need not be the smallest legal one. -/
structure Stream (a s : ℕ → ℕ) : Prop where
  nontrivial : ∀ i, 1 < s i
  greedy : ∀ i, IsLeast {m : ℕ | 0 < m ∧ s i ∣ m ∧ ∀ j < i, a j ≠ m} (a i)
  avoid : ∀ i, ¬ s (i+1) ∣ a i

namespace Stream
variable {a s : ℕ → ℕ} (h : Stream a s)
include h

theorem positive (i : ℕ) : 0 < a i := (h.greedy i).1.1

theorem divides (i : ℕ) : s i ∣ a i := (h.greedy i).1.2.1

theorem inj : Function.Injective a := by
  intro i j e
  rcases lt_trichotomy i j with l|l|l
  · exact False.elim ((h.greedy j).1.2.2 i l e)
  · exact l
  · exact False.elim ((h.greedy i).1.2.2 j l e.symm)

theorem used {m i : ℕ} (hm : 0 < m) (hd : s i ∣ m) (he : m ≤ a i) :
    ∃ j ≤ i, a j = m := by
  by_contra! hx
  have ht : a i ≤ m :=
    (h.greedy i).2 ⟨hm, hd, fun j hj => hx j hj.le⟩
  exact hx i le_rfl (le_antisymm ht he)

theorem positive_blocks (L : Finset ℕ) {d u : ℕ}
    (hd : 0 < d) (mul : ∀ i ∈ L, ¬ d.Coprime (a i))
    (up : ∀ i ∈ L, a i ≤ u*d) : L.card ≤ u * (d - d.totient) := by
  let R := (range d).filter fun x => ¬ d.Coprime x
  have size : R.card = d - d.totient := by
    have e : d.totient + R.card = d := by
      rw [Nat.totient_eq_card_coprime]
      exact (card_filter_add_card_filter_not (s := range d) d.Coprime).trans (card_range d)
    omega
  -- Use residues of the positive interval [1,d]. Its right endpoint
  -- goes to residue zero, in the block immediately to its left.
  have bound : L.card ≤ ((range u) ×ˢ R).card := by
    apply card_le_card_of_injOn (fun i => ((a i - 1)/d, a i % d))
    · intro i hi
      refine mem_product.mpr ⟨mem_range.mpr ?_, mem_filter.mpr ⟨mem_range.mpr
        (Nat.mod_lt _ hd), ?_⟩⟩
      · have := up i hi
        have := h.positive i
        exact (Nat.div_lt_iff_lt_mul hd).mpr (by omega)
      · obtain ⟨t, ht, ht₁, ht₂⟩ := Nat.Prime.not_coprime_iff_dvd.mp (mul i hi)
        exact Nat.not_coprime_of_dvd_of_dvd ht.one_lt ht₁ ((Nat.dvd_mod_iff ht₁).mpr ht₂)
    · intro i _ j _ e
      have hq : (a i - 1)/d = (a j - 1)/d := congrArg Prod.fst e
      have hr : a i % d = a j % d := congrArg Prod.snd e
      have pt (x : ℕ) (hx : 0 < x) :
          (x-1) % d = (x % d + (d-1)) % d := by
        rw [Nat.mod_add_mod, show x+(d-1) = x-1+d by omega, Nat.add_mod_right]
      have eq : (a i - 1) % d = (a j - 1) % d := by
        rw [pt _ (h.positive i), pt _ (h.positive j), hr]
      have ea := Nat.div_add_mod (a i-1) d
      rw [hq, eq, Nat.div_add_mod] at ea
      have := h.positive i
      have := h.positive j
      apply h.inj
      omega
  rw [card_product, card_range, size] at bound
  exact bound

end Stream

namespace Stream

variable {a s : ℕ → ℕ}

/-- Excluding labels that divide any of the last w outputs. -/
def Window (a s : ℕ → ℕ) (w : ℕ) : Prop :=
  ∀ i j, i < j → j ≤ i+w → ¬ s j ∣ a i

/-- A multiple of D forces a label outside the divisors of D and a set E
of exceptional labels before the next selector dividing D. -/
theorem escape_after (h : Stream a s) {E : Finset ℕ} (avoid : Window a s (E.card+1))
    {i j D : ℕ} (hj : j < i) (hd : D ∣ a j) (hs : s i ∣ D) :
    ∃ m, j < m ∧ m ≤ j+(E.card+1) ∧ m < i ∧ ¬ s m ∣ D ∧ s m ∉ E ∧
      ∀ t, j < t → t < m → s t ∈ E := by
  let w := E.card + 1
  have far : j+w < i := lt_of_not_ge fun hi => avoid j i hj hi (hs.trans hd)
  have ex : ∃ t, j < t ∧ t ≤ j+w ∧ s t ∉ E := by
    by_contra! bad
    have diff {x y : ℕ} (lt : x < y) (le : y ≤ x+w) : s x ≠ s y := by
      intro eq
      exact avoid x y lt le (eq ▸ h.divides x)
    have inj : Set.InjOn s (↑(Ioc j (j+w))) := by
      intro x hx y hy eq
      obtain ⟨hx,hu⟩ := mem_Ioc.mp hx
      obtain ⟨hy,hv⟩ := mem_Ioc.mp hy
      rcases lt_trichotomy x y with e|e|e
      · exact False.elim (diff e (by omega) eq)
      · exact e
      · exact False.elim (diff e (by omega) eq.symm)
    have le : (Ioc j (j+w)).card ≤ E.card :=
      card_le_card_of_injOn s (fun x hx => bad x (mem_Ioc.mp hx).1 (mem_Ioc.mp hx).2) inj
    rw [Nat.card_Ioc] at le
    unfold w at le
    omega
  obtain ⟨lo,up,miss⟩ := Nat.find_spec ex
  refine ⟨Nat.find ex, lo, up, lt_of_le_of_lt up far, fun dvd =>
    avoid _ _ lo up (dvd.trans hd), miss, ?_⟩
  exact fun t ht htm => by
    by_contra e
    exact Nat.find_min ex htm ⟨ht, htm.le.trans up, e⟩

/-- Rank bound for the cofactor of every completed base multiple in an initial segment.
The map used here also works for arbitrary finite sets of protected multiples. -/
theorem window_bound (h : Stream a s) {E : Finset ℕ} (avoid : Window a s (E.card+1))
    {i D b n : ℕ} (hi : i < n) (hD : 0 < D) (hs : s i ∣ D)
    (H U : Finset ℕ) (esc : ∀ j < n, ¬ s j ∣ D → s j ∉ E → j ∈ H)
    (hu : ∀ u ∈ U, 0 < u ∧ u ≤ b ∧ ∀ t ∈ E, ¬ t ∣ u * D)
    (many : H.card < U.card) : a i ≤ b * D := by
  by_contra! e
  have jumps : ∀ u ∈ U, ∃ j m, a j = u * D ∧ j < m ∧ m ∈ H ∧
      ∀ t, j < t → t < m → s t ∈ E := by
    intro u hmem
    obtain ⟨pos,ub,_⟩ := hu u hmem
    have lt := lt_of_le_of_lt (Nat.mul_le_mul_right D ub) e
    obtain ⟨j,le,eq⟩ := h.used (Nat.mul_pos pos hD) (dvd_mul_of_dvd_right hs u) lt.le
    have hj : j < i := lt_of_le_of_ne le (by rintro rfl; omega)
    obtain ⟨m,jm,_,mi,md,me,hmid⟩ :=
      h.escape_after avoid hj (show D ∣ a j by rw [eq]; exact dvd_mul_left ..) hs
    exact ⟨j,m,eq,jm,esc m (mi.trans hi) md me,hmid⟩
  choose! j m val lt mem mid using jumps
  have forbid {u v : ℕ} (uU : u ∈ U) (vU : v ∈ U)
      (ltj : j u < j v) (eq : m u = m v) : False := by
    have sel := mid u uU (j v) ltj (eq.symm ▸ lt v vU)
    exact (hu v vU).2.2 _ sel ((val v vU) ▸ h.divides (j v))
  have inj : Set.InjOn m (↑U) := by
    intro u uU v vU eq
    rcases lt_trichotomy (j u) (j v) with l|l|l
    · exact False.elim (forbid uU vU l eq)
    · apply Nat.eq_of_mul_eq_mul_right hD
      rw [← val u uU, ← val v vU, l]
    · exact False.elim (forbid vU uU l eq.symm)
  exact many.not_ge (card_le_card_of_injOn m mem inj)

def freeOf (F : Finset ℕ) (t b : ℕ) : Finset ℕ :=
  (Icc 1 b).filter fun u => ∀ z ∈ F, z ≠ t → ¬ z ∣ u

/-- A uniform frequency inequality for arbitrary finite memory.
Only the special labels in F need be prime. The base D may be 1. -/
theorem finite_memory (h : Stream a s) (F : Finset ℕ)
    (avoid : Window a s F.card) {D q : ℕ} (hD : 0 < D)
    (pr : ∀ t ∈ F, Nat.Prime t ∧ ¬ t ∣ D) (hq : q ∈ F) (n : ℕ) (b : ℕ → ℕ) :
    let k := ((range n).filter fun i => ¬ s i ∣ D ∧ s i ∉ F).card
    (∀ t ∈ F, k < (freeOf F t (b t)).card) →
    n ≤ k + b q * (D*q - (D*q).totient) + ∑ t ∈ F.erase q, b t * D := by
  let H := (range n).filter fun i => ¬ s i ∣ D ∧ s i ∉ F
  intro k large
  have bound {t : ℕ} (ht : t ∈ F) {i : ℕ} (hi : i < n) (hd : s i ∣ D*t) :
      a i ≤ b t * (D*t) := by
    have av : Window a s ((F.erase t).card + 1) := by
      rwa [card_erase_add_one ht]
    refine h.window_bound av hi (Nat.mul_pos hD (pr t ht).1.pos) hd H
      (freeOf F t (b t)) ?_ ?_ (large t ht)
    · intro j hj nd ns
      refine mem_filter.mpr ⟨mem_range.mpr hj, fun dvd => nd (dvd_mul_of_dvd_left dvd _),
        fun mem => ns (mem_erase.mpr ⟨?_, mem⟩)⟩
      rintro eq
      apply nd
      rw [eq]
      exact dvd_mul_left ..
    intro u hu
    obtain ⟨hu,miss⟩ := mem_filter.mp hu
    obtain ⟨low,up⟩ := mem_Icc.mp hu
    refine ⟨low,up,?_⟩
    intro z hz div
    obtain ⟨ne,mem⟩ := mem_erase.mp hz
    obtain ⟨pz,nd⟩ := pr z mem
    have d := (pz.dvd_mul.mp div).resolve_left (miss z mem ne)
    exact ne ((Nat.prime_dvd_prime_iff_eq pz (pr t ht).1).mp ((pz.dvd_mul.mp d).resolve_left nd))
  let V := (range n).filter fun i => s i ∣ D*q
  let J := fun t => (range n).filter fun i => s i = t
  have first : V.card ≤ b q * (D*q - (D*q).totient) := by
    apply h.positive_blocks V (Nat.mul_pos hD (pr q hq).1.pos)
    · intro i hi
      exact Nat.not_coprime_of_dvd_of_dvd (h.nontrivial _) (mem_filter.mp hi).2 (h.divides i)
    exact fun i hi => bound hq (mem_range.mp (mem_filter.mp hi).1) (mem_filter.mp hi).2
  have rest : ∀ t ∈ F.erase q, (J t).card ≤ b t * D := by
    intro t ht
    have mem := (mem_erase.mp ht).2
    have sub : (J t).image a ⊆ (Icc 1 (b t * D)).image (fun u => u*t) := by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      obtain ⟨hi,eq⟩ := mem_filter.mp hi
      have up := bound mem (mem_range.mp hi) (by rw [eq]; exact dvd_mul_left ..)
      rw [← mul_assoc] at up
      have dvd : t ∣ a i := eq ▸ h.divides i
      have pos := (pr t mem).1.pos
      refine mem_image.mpr ⟨a i / t, mem_Icc.mpr ⟨?_,?_⟩, Nat.div_mul_cancel dvd⟩
      · exact Nat.div_pos (Nat.le_of_dvd (h.positive i) dvd) pos
      · apply Nat.le_of_mul_le_mul_right _ pos
        rwa [Nat.div_mul_cancel dvd]
    have le := (card_le_card sub).trans card_image_le
    rwa [card_image_of_injective _ h.inj, Nat.card_Icc, Nat.add_sub_cancel] at le
  have cover : range n ⊆ H ∪ V ∪ (F.erase q).biUnion J := by
    intro i hi
    by_cases hd : s i ∣ D*q
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hi,hd⟩))
    by_cases hf : s i ∈ F
    · have ne : s i ≠ q := fun eq => hd (eq.symm ▸ dvd_mul_left ..)
      exact mem_union_right _ (mem_biUnion.mpr
        ⟨s i, mem_erase.mpr ⟨ne,hf⟩, mem_filter.mpr ⟨hi,rfl⟩⟩)
    exact mem_union_left _ (mem_union_left _ (mem_filter.mpr
      ⟨hi, fun dvd => hd (dvd_mul_of_dvd_left dvd _), hf⟩))
  rw [← card_range n]
  exact (card_le_card cover).trans ((card_union_le ..).trans
    (Nat.add_le_add ((card_union_le ..).trans (Nat.add_le_add_left first _))
      (card_biUnion_le.trans (sum_le_sum rest))))

end Stream

end PrimeVisits

theorem Conjectures.Oeis.A359804WindowEscape : (by
  classical
  exact
    ∀ (a s : ℕ → ℕ) (F : Finset ℕ) (D q n : ℕ) (b : ℕ → ℕ),
      0 < D → q ∈ F →
      (∀ t ∈ F, Nat.Prime t ∧ ¬ t ∣ D) →
      (∀ i, 1 < s i) →
      (∀ i, IsLeast {m : ℕ | 0 < m ∧ s i ∣ m ∧ ∀ j < i, a j ≠ m} (a i)) →
      (∀ i j, i < j → j ≤ i + F.card → ¬ s j ∣ a i) →
      let k := ((Finset.range n).filter fun i => ¬ s i ∣ D ∧ s i ∉ F).card
      (∀ t ∈ F, k < ((Finset.Icc 1 (b t)).filter fun u =>
        ∀ z ∈ F, z ≠ t → ¬ z ∣ u).card) →
      n ≤ k + b q * (D*q - (D*q).totient) + ∑ t ∈ F.erase q, b t * D) := by
  intro a s F D q n b hD hq hF hs hg av
  have hpos := Finset.card_pos.mpr (show F.Nonempty from ⟨q,hq⟩)
  have h : PrimeVisits.Stream a s := ⟨hs, hg, fun i => av i (i+1) (by omega) (by omega)⟩
  exact h.finite_memory F av hD hF hq n b
