import Mathlib

namespace Hy01Moments

open Finset

variable {b : ℕ}

/-- even size and zero vector sum (orthogonal to all affine functions) -/
def LS (E : Finset (Fin b → ZMod 2)) : Prop :=
  ((E.card : ℕ) : ZMod 2) = 0 ∧ ∀ i, ∑ x ∈ E, x i = 0

/-- orthogonal to all polynomials of degree at most two -/
def QS (D : Finset (Fin b → ZMod 2)) : Prop :=
  LS D ∧ ∀ i j, ∑ x ∈ D, x i * x j = 0

/-- closed under the affine triple sum -/
def TC (A : Finset (Fin b → ZMod 2)) : Prop :=
  ∀ a ∈ A, ∀ x ∈ A, ∀ y ∈ A, x + y + a ∈ A

theorem zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

theorem two_vec : (2 : Fin b → ZMod 2) = 0 := by
  funext i; rfl

theorem vadd_self (v : Fin b → ZMod 2) : v + v = 0 := by
  linear_combination v * (two_vec (b := b))

theorem even_of_LS {E : Finset (Fin b → ZMod 2)} (hE : LS E) : Even E.card :=
  (ZMod.natCast_eq_zero_iff_even).mp hE.1

theorem sum_filter_one (D : Finset (Fin b → ZMod 2)) (k : Fin b)
    (g : (Fin b → ZMod 2) → ZMod 2) :
    ∑ x ∈ D.filter (fun x => x k = 1), g x = ∑ x ∈ D, x k * g x := by
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  rcases zmod2_cases (x k) with h | h <;> simp [h]

theorem LS_filter_one {D : Finset (Fin b → ZMod 2)} (hD : QS D) (k : Fin b) :
    LS (D.filter (fun x => x k = 1)) := by
  constructor
  · have h1 : (((D.filter (fun x => x k = 1)).card : ℕ) : ZMod 2) =
        ∑ x ∈ D.filter (fun x => x k = 1), (1 : ZMod 2) := by
      simp
    rw [h1, sum_filter_one]
    simpa using hD.1.2 k
  · intro i
    rw [sum_filter_one]
    exact hD.2 k i

theorem LS_filter_not {D : Finset (Fin b → ZMod 2)} (hD : QS D) (k : Fin b) :
    LS (D.filter (fun x => ¬ x k = 1)) := by
  have h1 := LS_filter_one hD k
  constructor
  · have hc := Finset.card_filter_add_card_filter_not (s := D) (fun x => x k = 1)
    have hc' : ((((D.filter (fun x => x k = 1)).card +
        (D.filter (fun x => ¬ x k = 1)).card : ℕ)) : ZMod 2) = ((D.card : ℕ) : ZMod 2) := by
      rw [hc]
    push_cast at hc'
    rw [h1.1, hD.1.1, zero_add] at hc'
    exact hc'
  · intro i
    have hs := Finset.sum_filter_add_sum_filter_not D (fun x => x k = 1) (fun x => x i)
    rw [h1.2 i, hD.1.2 i, zero_add] at hs
    exact hs

theorem LS_card_ne_two {E : Finset (Fin b → ZMod 2)} (hE : LS E) : E.card ≠ 2 := by
  intro h2
  obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp h2
  apply hpq
  funext i
  have h := hE.2 i
  rw [Finset.sum_pair hpq] at h
  have key : ∀ a c : ZMod 2, a + c = 0 → a = c := by decide
  exact key _ _ h

theorem LS_four_le {E : Finset (Fin b → ZMod 2)} (hE : LS E) (hne : E.Nonempty) :
    4 ≤ E.card := by
  have hev := even_of_LS hE
  have h0 : 0 < E.card := Finset.card_pos.mpr hne
  have h2 := LS_card_ne_two hE
  obtain ⟨m, hm⟩ := hev
  omega

theorem exists_coord {D : Finset (Fin b → ZMod 2)} (hD : LS D) (hne : D.Nonempty) :
    ∃ k : Fin b, ∃ p ∈ D, ∃ q ∈ D, ¬ p k = 1 ∧ q k = 1 := by
  have h1 : 1 < D.card := by
    have h0 : 0 < D.card := Finset.card_pos.mpr hne
    obtain ⟨m, hm⟩ := even_of_LS hD
    omega
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp h1
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hpq
  rcases zmod2_cases (q k) with h | h
  · have hp1 : p k = 1 := by
      rcases zmod2_cases (p k) with h' | h'
      · exact absurd (h'.trans h.symm) hk
      · exact h'
    exact ⟨k, q, hq, p, hp, by rw [h]; decide, hp1⟩
  · exact ⟨k, p, hp, q, hq, by rw [← h]; exact hk, h⟩

theorem exists_split {D : Finset (Fin b → ZMod 2)} (hD : QS D) (hne : D.Nonempty) :
    ∃ D0 D1 : Finset (Fin b → ZMod 2), ∃ u : Fin b → ZMod 2,
      D0 ∪ D1 = D ∧ Disjoint D0 D1 ∧ LS D0 ∧ LS D1 ∧
      (∀ i j, ∑ x ∈ D0, x i * x j + ∑ x ∈ D1, x i * x j = 0) ∧
      D0.Nonempty ∧ D1.Nonempty ∧ (∃ p ∈ D0, p ∈ D1.image (· + u)) := by
  obtain ⟨k, p, hp, q, hq, hpk, hqk⟩ := exists_coord hD.1 hne
  refine ⟨D.filter (fun x => ¬ x k = 1), D.filter (fun x => x k = 1), p + q, ?_, ?_,
    LS_filter_not hD k, LS_filter_one hD k, ?_, ⟨p, ?_⟩, ⟨q, ?_⟩, ⟨p, ?_, ?_⟩⟩
  · rw [Finset.union_comm]; exact Finset.filter_union_filter_not_eq (p := fun x => x k = 1) D
  · exact (Finset.disjoint_filter_filter_not D D (fun x => x k = 1)).symm
  · intro i j
    rw [add_comm]
    rw [Finset.sum_filter_add_sum_filter_not D (fun x => x k = 1) (fun x => x i * x j)]
    exact hD.2 i j
  · exact Finset.mem_filter.mpr ⟨hp, hpk⟩
  · exact Finset.mem_filter.mpr ⟨hq, hqk⟩
  · exact Finset.mem_filter.mpr ⟨hp, hpk⟩
  · rw [Finset.mem_image]
    refine ⟨q, Finset.mem_filter.mpr ⟨hq, hqk⟩, ?_⟩
    show q + (p + q) = p
    rw [add_comm p q, ← add_assoc, vadd_self, zero_add]

theorem QS_eight_le {D : Finset (Fin b → ZMod 2)} (hD : QS D) (hne : D.Nonempty) :
    8 ≤ D.card := by
  obtain ⟨D0, D1, u, hU, hdisj, h0, h1, -, hn0, hn1, -⟩ := exists_split hD hne
  have c0 := LS_four_le h0 hn0
  have c1 := LS_four_le h1 hn1
  have hc : D.card = D0.card + D1.card := by
    rw [← hU]; exact Finset.card_union_of_disjoint hdisj
  omega

theorem sum_symmDiff (X Y : Finset (Fin b → ZMod 2)) (f : (Fin b → ZMod 2) → ZMod 2) :
    ∑ z ∈ (X \ Y) ∪ (Y \ X), f z = ∑ z ∈ X, f z + ∑ z ∈ Y, f z := by
  rw [Finset.sum_union disjoint_sdiff_sdiff]
  rw [← Finset.sum_inter_add_sum_sdiff X Y f, ← Finset.sum_inter_add_sum_sdiff Y X f,
    Finset.inter_comm Y X]
  have key : ∀ s : ZMod 2, s + s = 0 := by decide
  have hS := key (∑ z ∈ X ∩ Y, f z)
  linear_combination -hS

theorem card_symmDiff (X Y : Finset (Fin b → ZMod 2)) :
    ((X \ Y) ∪ (Y \ X)).card + 2 * (X ∩ Y).card = X.card + Y.card := by
  rw [Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
  have h1 := Finset.card_sdiff_add_card_inter X Y
  have h2 := Finset.card_sdiff_add_card_inter Y X
  rw [Finset.inter_comm Y X] at h2
  omega

theorem inter_symmDiff_eq (A D : Finset (Fin b → ZMod 2)) :
    A ∩ ((A \ D) ∪ (D \ A)) = A \ D := by
  ext z
  by_cases hzA : z ∈ A <;> by_cases hzD : z ∈ D <;> simp [hzA, hzD]

theorem symmDiff_symmDiff_eq (A D : Finset (Fin b → ZMod 2)) :
    D = (A \ ((A \ D) ∪ (D \ A))) ∪ (((A \ D) ∪ (D \ A)) \ A) := by
  ext z
  by_cases hzA : z ∈ A <;> by_cases hzD : z ∈ D <;> simp [hzA, hzD]

theorem QS_symmDiff {X Y : Finset (Fin b → ZMod 2)} (hX : QS X) (hY : QS Y) :
    QS ((X \ Y) ∪ (Y \ X)) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have hc := card_symmDiff X Y
    have hc' : (((((X \ Y) ∪ (Y \ X)).card + 2 * (X ∩ Y).card : ℕ)) : ZMod 2) =
        (((X.card + Y.card : ℕ)) : ZMod 2) := by
      rw [hc]
    push_cast at hc'
    rw [hX.1.1, hY.1.1, show (2 : ZMod 2) = 0 by decide, zero_mul, add_zero, add_zero] at hc'
    exact hc'
  · intro i; rw [sum_symmDiff, hX.1.2 i, hY.1.2 i, add_zero]
  · intro i j; rw [sum_symmDiff, hX.2 i j, hY.2 i j, add_zero]

theorem LS_image_add {E : Finset (Fin b → ZMod 2)} (hE : LS E) (t : Fin b → ZMod 2) :
    LS (E.image (· + t)) ∧
      ∀ i j, ∑ z ∈ E.image (· + t), z i * z j = ∑ z ∈ E, z i * z j := by
  have hinj : Function.Injective (fun z : Fin b → ZMod 2 => z + t) := add_left_injective t
  have hinj' : Set.InjOn (fun z : Fin b → ZMod 2 => z + t) E := hinj.injOn
  have hcard : (E.image (· + t)).card = E.card := Finset.card_image_of_injective E hinj
  have hc0 : ∀ c : ZMod 2, ∑ _z ∈ E, c = 0 := by
    intro c; rw [Finset.sum_const, nsmul_eq_mul, hE.1, zero_mul]
  refine ⟨⟨by rw [hcard]; exact hE.1, ?_⟩, ?_⟩
  · intro i
    rw [Finset.sum_image hinj']
    simp only [Pi.add_apply]
    rw [Finset.sum_add_distrib, hE.2 i, hc0, add_zero]
  · intro i j
    rw [Finset.sum_image hinj']
    have e1 : ∑ z ∈ E, z i * t j = 0 := by rw [← Finset.sum_mul, hE.2 i, zero_mul]
    have e2 : ∑ z ∈ E, t i * z j = 0 := by rw [← Finset.mul_sum, hE.2 j, mul_zero]
    have e3 : ∑ _z ∈ E, t i * t j = 0 := hc0 _
    calc ∑ z ∈ E, (z + t) i * (z + t) j
        = ∑ z ∈ E, (z i * z j + z i * t j + t i * z j + t i * t j) := by
          apply Finset.sum_congr rfl; intro z _; simp only [Pi.add_apply]; ring
      _ = ∑ z ∈ E, z i * z j := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, e1, e2, e3]
          ring

theorem QS_shear {D0 D1 : Finset (Fin b → ZMod 2)} (h0 : LS D0) (h1 : LS D1)
    (hq : ∀ i j, ∑ x ∈ D0, x i * x j + ∑ x ∈ D1, x i * x j = 0) (t : Fin b → ZMod 2) :
    QS ((D0 \ D1.image (· + t)) ∪ (D1.image (· + t) \ D0)) := by
  obtain ⟨hE, hEq⟩ := LS_image_add h1 t
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have hc := card_symmDiff D0 (D1.image (· + t))
    have hc' : (((((D0 \ D1.image (· + t)) ∪ (D1.image (· + t) \ D0)).card +
        2 * (D0 ∩ D1.image (· + t)).card : ℕ)) : ZMod 2) =
        (((D0.card + (D1.image (· + t)).card : ℕ)) : ZMod 2) := by
      rw [hc]
    push_cast at hc'
    rw [h0.1, hE.1, show (2 : ZMod 2) = 0 by decide, zero_mul, add_zero, add_zero] at hc'
    exact hc'
  · intro i; rw [sum_symmDiff, h0.2 i, hE.2 i, add_zero]
  · intro i j; rw [sum_symmDiff, hEq i j]; exact hq i j

theorem LS_four_TC {E : Finset (Fin b → ZMod 2)} (hE : LS E) (h4 : E.card = 4) : TC E := by
  intro a ha x hx y hy
  by_cases hxy : x = y
  · subst hxy; rw [vadd_self, zero_add]; exact ha
  by_cases hax : a = x
  · subst hax
    rw [show a + y + a = y + (a + a) by ring, vadd_self, add_zero]; exact hy
  by_cases hay : a = y
  · subst hay
    rw [show x + a + a = x + (a + a) by ring, vadd_self, add_zero]; exact hx
  have hTsub : ({a, x, y} : Finset (Fin b → ZMod 2)) ⊆ E := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with hz | hz | hz <;> rw [hz] <;> assumption
  have hanot : a ∉ ({x, y} : Finset (Fin b → ZMod 2)) := by simp [hax, hay]
  have hTcard : ({a, x, y} : Finset (Fin b → ZMod 2)).card = 3 := by
    rw [Finset.card_insert_of_notMem hanot, Finset.card_pair hxy]
  have hrest : (E \ {a, x, y}).card = 1 := by
    rw [Finset.card_sdiff_of_subset hTsub, h4, hTcard]
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hrest
  have hzE : z ∈ E := by
    have hz' : z ∈ E \ {a, x, y} := by rw [hz]; exact Finset.mem_singleton_self z
    exact (Finset.mem_sdiff.mp hz').1
  have hxyz : x + y + a = z := by
    funext i
    have h : ∑ w ∈ E \ {a, x, y}, w i + ∑ w ∈ ({a, x, y} : Finset (Fin b → ZMod 2)), w i =
        ∑ w ∈ E, w i := Finset.sum_sdiff hTsub
    rw [hz, Finset.sum_singleton, hE.2 i, Finset.sum_insert hanot, Finset.sum_pair hxy] at h
    simp only [Pi.add_apply]
    have key : ∀ p q r s : ZMod 2, s + (p + (q + r)) = 0 → q + r + p = s := by decide
    exact key _ _ _ _ h
  rw [hxyz]; exact hzE

theorem TC_of_translate {P D : Finset (Fin b → ZMod 2)} (u : Fin b → ZMod 2) (hP : TC P)
    (hD : ∀ z ∈ D, z ∈ P ∨ z + u ∈ P) (hP1 : ∀ z ∈ P, z ∈ D) (hP2 : ∀ z ∈ P, z + u ∈ D) :
    TC D := by
  have back : ∀ z, (z ∈ P ∨ z + u ∈ P) → z ∈ D := by
    intro z hz
    rcases hz with hz | hz
    · exact hP1 z hz
    · have h := hP2 _ hz
      rw [show z + u + u = z + (u + u) by ring, vadd_self, add_zero] at h
      exact h
  intro a ha x hx y hy
  apply back
  rcases hD a ha with ha' | ha' <;> rcases hD x hx with hx' | hx' <;>
    rcases hD y hy with hy' | hy'
  · left; exact hP a ha' x hx' y hy'
  · right
    have h := hP a ha' x hx' (y + u) hy'
    rw [show x + (y + u) + a = x + y + a + u by ring] at h; exact h
  · right
    have h := hP a ha' (x + u) hx' y hy'
    rw [show x + u + y + a = x + y + a + u by ring] at h; exact h
  · left
    have h := hP a ha' (x + u) hx' (y + u) hy'
    rw [show x + u + (y + u) + a = x + y + a + (u + u) by ring, vadd_self, add_zero] at h
    exact h
  · right
    have h := hP (a + u) ha' x hx' y hy'
    rw [show x + y + (a + u) = x + y + a + u by ring] at h; exact h
  · left
    have h := hP (a + u) ha' x hx' (y + u) hy'
    rw [show x + (y + u) + (a + u) = x + y + a + (u + u) by ring, vadd_self, add_zero] at h
    exact h
  · left
    have h := hP (a + u) ha' (x + u) hx' y hy'
    rw [show x + u + y + (a + u) = x + y + a + (u + u) by ring, vadd_self, add_zero] at h
    exact h
  · right
    have h := hP (a + u) ha' (x + u) hx' (y + u) hy'
    rw [show x + u + (y + u) + (a + u) = x + y + a + u + (u + u) by ring] at h
    rw [vadd_self, add_zero] at h
    exact h

theorem TC_inter_ne_three {A B : Finset (Fin b → ZMod 2)} (hA : TC A) (hB : TC B) :
    (A ∩ B).card ≠ 3 := by
  intro h3
  obtain ⟨x, y, z, hxy, hxz, hyz, hxyz⟩ := Finset.card_eq_three.mp h3
  have h2 := two_vec (b := b)
  have hx : x ∈ A ∩ B := by rw [hxyz]; simp
  have hy : y ∈ A ∩ B := by rw [hxyz]; simp
  have hz : z ∈ A ∩ B := by rw [hxyz]; simp
  rw [Finset.mem_inter] at hx hy hz
  have hm : x + y + z ∈ A ∩ B :=
    Finset.mem_inter.mpr ⟨hA z hz.1 x hx.1 y hy.1, hB z hz.2 x hx.2 y hy.2⟩
  rw [hxyz] at hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with h | h | h
  · exact hyz (by linear_combination h - z * h2)
  · exact hxz (by linear_combination h - z * h2)
  · exact hxy (by linear_combination h - y * h2)

theorem cube_meet {D P : Finset (Fin b → ZMod 2)} (hPD : P ⊆ D) (hP : LS P) (h4 : P.card = 4)
    {p0 d : Fin b → ZMod 2} (hp0 : p0 ∈ P) (hdD : d ∈ D) (hdP : d ∉ P) :
    ∃ A : Finset (Fin b → ZMod 2), A.card = 8 ∧ TC A ∧ QS A ∧ 5 ≤ (A ∩ D).card := by
  have hTC := LS_four_TC hP h4
  have h2 := two_vec (b := b)
  have hinj : Function.Injective (fun z : Fin b → ZMod 2 => z + (p0 + d)) := by
    exact add_left_injective (p0 + d)
  have hdisj : Disjoint P (P.image (· + (p0 + d))) := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    rw [Finset.mem_image] at hz'
    obtain ⟨w, hw, hwz⟩ := hz'
    apply hdP
    have hm := hTC p0 hp0 z hz w hw
    have e : z + w + p0 = d := by
      have hwz' : w + (p0 + d) = z := hwz
      linear_combination -hwz' + (w + p0) * h2
    rw [e] at hm; exact hm
  have hcardI : (P.image (· + (p0 + d))).card = 4 := by
    rw [Finset.card_image_of_injective P hinj, h4]
  have hA8 : (P ∪ P.image (· + (p0 + d))).card = 8 := by
    rw [Finset.card_union_of_disjoint hdisj, h4, hcardI]
  have hATC : TC (P ∪ P.image (· + (p0 + d))) := by
    apply TC_of_translate (p0 + d) hTC
    · intro z hz
      rw [Finset.mem_union] at hz
      rcases hz with hz | hz
      · exact Or.inl hz
      · right
        rw [Finset.mem_image] at hz
        obtain ⟨w, hw, hwz⟩ := hz
        have e : z + (p0 + d) = w := by
          have hwz' : w + (p0 + d) = z := hwz
          linear_combination -hwz' + (p0 + d) * h2
        rw [e]; exact hw
    · intro z hz; exact Finset.mem_union_left _ hz
    · intro z hz; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz)
  have hAQS : QS (P ∪ P.image (· + (p0 + d))) := by
    obtain ⟨hIL, hIq⟩ := LS_image_add hP (p0 + d)
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [hA8]; decide
    · intro i
      rw [Finset.sum_union hdisj, hP.2 i, hIL.2 i, add_zero]
    · intro i j
      rw [Finset.sum_union hdisj, hIq i j]
      have key : ∀ s : ZMod 2, s + s = 0 := by decide
      exact key _
  have hsub : insert d P ⊆ (P ∪ P.image (· + (p0 + d))) ∩ D := by
    intro z hz
    rw [Finset.mem_insert] at hz
    rw [Finset.mem_inter]
    rcases hz with hz | hz
    · rw [hz]
      refine ⟨?_, hdD⟩
      apply Finset.mem_union_right
      rw [Finset.mem_image]
      refine ⟨p0, hp0, ?_⟩
      show p0 + (p0 + d) = d
      rw [← add_assoc, vadd_self, zero_add]
    · exact ⟨Finset.mem_union_left _ hz, hPD hz⟩
  have h5 : (insert d P).card = 5 := by rw [Finset.card_insert_of_notMem hdP, h4]
  refine ⟨P ∪ P.image (· + (p0 + d)), hA8, hATC, hAQS, ?_⟩
  rw [← h5]
  exact Finset.card_le_card hsub

theorem QS_eight_TC {D : Finset (Fin b → ZMod 2)} (hD : QS D) (h8 : D.card = 8) : TC D := by
  have hne : D.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨D0, D1, u, hU, hdisj, h0, h1, hq, hn0, hn1, p, hp0, hpE⟩ := exists_split hD hne
  have c0 := LS_four_le h0 hn0
  have c1 := LS_four_le h1 hn1
  have hc : D.card = D0.card + D1.card := by
    rw [← hU]; exact Finset.card_union_of_disjoint hdisj
  have hD0 : D0.card = 4 := by omega
  have hD1 : D1.card = 4 := by omega
  have hS := QS_shear h0 h1 hq u
  have hSc := card_symmDiff D0 (D1.image (· + u))
  have hEc : (D1.image (· + u)).card = 4 := by
    rw [Finset.card_image_of_injective D1 (add_left_injective u), hD1]
  have hI : 1 ≤ (D0 ∩ D1.image (· + u)).card :=
    Finset.card_pos.mpr ⟨p, Finset.mem_inter.mpr ⟨hp0, hpE⟩⟩
  have hempty : (D0 \ D1.image (· + u)) ∪ (D1.image (· + u) \ D0) = ∅ := by
    by_contra hne'
    have := QS_eight_le hS (Finset.nonempty_iff_ne_empty.mpr hne')
    omega
  rw [Finset.union_eq_empty, Finset.sdiff_eq_empty_iff_subset,
    Finset.sdiff_eq_empty_iff_subset] at hempty
  obtain ⟨hsub1, hsub2⟩ := hempty
  have h2 := two_vec (b := b)
  apply TC_of_translate u (LS_four_TC h0 hD0)
  · intro z hz
    rw [← hU, Finset.mem_union] at hz
    rcases hz with hz | hz
    · exact Or.inl hz
    · exact Or.inr (hsub2 (Finset.mem_image_of_mem _ hz))
  · intro z hz; rw [← hU]; exact Finset.mem_union_left _ hz
  · intro z hz
    have hz' := hsub1 hz
    rw [Finset.mem_image] at hz'
    obtain ⟨w, hw, hwz⟩ := hz'
    have e : z + u = w := by
      have hwz' : w + u = z := hwz
      linear_combination -hwz' + u * h2
    rw [e, ← hU]; exact Finset.mem_union_right _ hw

theorem QS_card_ne_ten {D : Finset (Fin b → ZMod 2)} (hD : QS D) : D.card ≠ 10 := by
  intro h10
  have hne : D.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨D0, D1, u, hU, hdisj, h0, h1, -, hn0, hn1, -⟩ := exists_split hD hne
  have c0 := LS_four_le h0 hn0
  have c1 := LS_four_le h1 hn1
  have e0 := even_of_LS h0
  have e1 := even_of_LS h1
  have hc : D.card = D0.card + D1.card := by
    rw [← hU]; exact Finset.card_union_of_disjoint hdisj
  have hP : ∃ P, P ⊆ D ∧ LS P ∧ P.card = 4 := by
    obtain ⟨m0, hm0⟩ := e0
    obtain ⟨m1, hm1⟩ := e1
    by_cases h : D0.card = 4
    · exact ⟨D0, by rw [← hU]; exact Finset.subset_union_left, h0, h⟩
    · exact ⟨D1, by rw [← hU]; exact Finset.subset_union_right, h1, by omega⟩
  obtain ⟨P, hPD, hPL, hP4⟩ := hP
  obtain ⟨d, hdD, hdP⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := P) (t := D)
    (by omega)
  obtain ⟨p0, hp0⟩ : P.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨A, hA8, hATC, hAQS, hA5⟩ := cube_meet hPD hPL hP4 hp0 hdD hdP
  have hB := QS_symmDiff hAQS hD
  have hBc := card_symmDiff A D
  have hAD : (A ∩ D).card ≤ 8 := by
    rw [← hA8]; exact Finset.card_le_card Finset.inter_subset_left
  have hBne : ((A \ D) ∪ (D \ A)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hE
    rw [hE, Finset.card_empty] at hBc
    omega
  have hB8 := QS_eight_le hB hBne
  have hB8' : ((A \ D) ∪ (D \ A)).card = 8 := by omega
  have hBTC := QS_eight_TC hB hB8'
  have hAB := inter_symmDiff_eq A D
  have hAD3 : (A \ D).card = 3 := by
    have := Finset.card_sdiff_add_card_inter A D
    omega
  exact TC_inter_ne_three hATC hBTC (by rw [hAB]; exact hAD3)

theorem QS_twelve {D : Finset (Fin b → ZMod 2)} (hD : QS D) (h12 : D.card = 12) :
    ∃ A B : Finset (Fin b → ZMod 2), A.card = 8 ∧ TC A ∧ B.card = 8 ∧ TC B ∧
      (A ∩ B).card = 2 ∧ D = (A \ B) ∪ (B \ A) := by
  have hne : D.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨D0, D1, u, hU, hdisj, h0, h1, hq, hn0, hn1, p, hp0, hpE⟩ := exists_split hD hne
  have hc : D.card = D0.card + D1.card := by
    rw [← hU]; exact Finset.card_union_of_disjoint hdisj
  have hS := QS_shear h0 h1 hq u
  have hSc := card_symmDiff D0 (D1.image (· + u))
  have hEc : (D1.image (· + u)).card = D1.card :=
    Finset.card_image_of_injective D1 (add_left_injective u)
  have hI1 : 1 ≤ (D0 ∩ D1.image (· + u)).card :=
    Finset.card_pos.mpr ⟨p, Finset.mem_inter.mpr ⟨hp0, hpE⟩⟩
  have hS10 := QS_card_ne_ten hS
  have hI2 : 1 < (D0 ∩ D1.image (· + u)).card := by
    rcases Nat.lt_or_ge 1 (D0 ∩ D1.image (· + u)).card with h | h
    · exact h
    · exfalso; apply hS10; omega
  obtain ⟨x, hx, w, hw, hxw⟩ := Finset.one_lt_card.mp hI2
  rw [Finset.mem_inter, Finset.mem_image] at hx hw
  obtain ⟨hx0, x', hx'1, hx'x⟩ := hx
  obtain ⟨hw0, w', hw'1, hw'w⟩ := hw
  have h2 := two_vec (b := b)
  have hxu : x + u ∈ D1 := by
    have e : x + u = x' := by
      have hh : x' + u = x := hx'x
      linear_combination -hh + u * h2
    rw [e]; exact hx'1
  have hwu : w + u ∈ D1 := by
    have e : w + u = w' := by
      have hh : w' + u = w := hw'w
      linear_combination -hh + u * h2
    rw [e]; exact hw'1
  have hD01 : ∀ z, z ∈ D0 → z ∈ D1 → False := fun z hz0 hz1 =>
    Finset.disjoint_left.mp hdisj hz0 hz1
  have hsubD0 : D0 ⊆ D := by rw [← hU]; exact Finset.subset_union_left
  have hsubD1 : D1 ⊆ D := by rw [← hU]; exact Finset.subset_union_right
  have hn_w : w ≠ w + u := fun h => hD01 w hw0 (by rw [h]; exact hwu)
  have hn_xu : x + u ∉ ({w, w + u} : Finset (Fin b → ZMod 2)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => hD01 w hw0 (by rw [← h]; exact hxu), fun h => hxw (add_right_cancel h)⟩
  have hn_x : x ∉ ({x + u, w, w + u} : Finset (Fin b → ZMod 2)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => hD01 x hx0 (by rw [h]; exact hxu), hxw,
      fun h => hD01 x hx0 (by rw [h]; exact hwu)⟩
  have hP4 : ({x, x + u, w, w + u} : Finset (Fin b → ZMod 2)).card = 4 := by
    rw [Finset.card_insert_of_notMem hn_x, Finset.card_insert_of_notMem hn_xu,
      Finset.card_pair hn_w]
  have hPL : LS ({x, x + u, w, w + u} : Finset (Fin b → ZMod 2)) := by
    constructor
    · rw [hP4]; decide
    · intro i
      rw [Finset.sum_insert hn_x, Finset.sum_insert hn_xu, Finset.sum_pair hn_w]
      simp only [Pi.add_apply]
      have key : ∀ X W U : ZMod 2, X + (X + U + (W + (W + U))) = 0 := by decide
      exact key _ _ _
  have hPD : ({x, x + u, w, w + u} : Finset (Fin b → ZMod 2)) ⊆ D := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with hz | hz | hz | hz <;> rw [hz]
    · exact hsubD0 hx0
    · exact hsubD1 hxu
    · exact hsubD0 hw0
    · exact hsubD1 hwu
  obtain ⟨d, hdD, hdP⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ({x, x + u, w, w + u} : Finset (Fin b → ZMod 2))) (t := D) (by omega)
  have hxP : x ∈ ({x, x + u, w, w + u} : Finset (Fin b → ZMod 2)) := by simp
  obtain ⟨A, hA8, hATC, hAQS, hA5⟩ := cube_meet hPD hPL hP4 hxP hdD hdP
  have hB := QS_symmDiff hAQS hD
  have hBc := card_symmDiff A D
  have hAD : (A ∩ D).card ≤ 8 := by
    rw [← hA8]; exact Finset.card_le_card Finset.inter_subset_left
  have hBne : ((A \ D) ∪ (D \ A)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hE
    rw [hE, Finset.card_empty] at hBc
    omega
  have hB8 := QS_eight_le hB hBne
  have hB10 := QS_card_ne_ten hB
  have hB8' : ((A \ D) ∪ (D \ A)).card = 8 := by omega
  have hBTC := QS_eight_TC hB hB8'
  refine ⟨A, (A \ D) ∪ (D \ A), hA8, hATC, hB8', hBTC, ?_, ?_⟩
  · rw [inter_symmDiff_eq A D]
    have := Finset.card_sdiff_add_card_inter A D
    omega
  · exact symmDiff_symmDiff_eq A D

end Hy01Moments

theorem Conjectures.TriangleLogSaving.Hy01 : (open scoped Classical in
∀ b : ℕ, ∀ D : Finset (Fin b → ZMod 2), D.Nonempty → Even D.card →
  (∀ i : Fin b, ∑ x ∈ D, x i = 0) →
  (∀ i j : Fin b, ∑ x ∈ D, x i * x j = 0) →
  let cube := fun A : Finset (Fin b → ZMod 2) =>
    A.card = 8 ∧ ∃ a ∈ A, ∀ x ∈ A, ∀ y ∈ A, x + y + a ∈ A
  cube D ∨ (D.card = 12 ∧ ∃ A B : Finset (Fin b → ZMod 2),
    cube A ∧ cube B ∧ (A ∩ B).card = 2 ∧ D = (A \ B) ∪ (B \ A)) ∨ 14 ≤ D.card) := by
  intro b D hne hev hL hQ cube
  have hQS : Hy01Moments.QS D :=
    ⟨⟨(ZMod.natCast_eq_zero_iff_even).mpr hev, hL⟩, hQ⟩
  have h8 := Hy01Moments.QS_eight_le hQS hne
  have h10 := Hy01Moments.QS_card_ne_ten hQS
  obtain ⟨m, hm⟩ := hev
  by_cases h14 : 14 ≤ D.card
  · exact Or.inr (Or.inr h14)
  · have hcases : D.card = 8 ∨ D.card = 12 := by omega
    rcases hcases with h | h
    · left
      obtain ⟨a, ha⟩ := hne
      exact ⟨h, a, ha, fun x hx y hy => Hy01Moments.QS_eight_TC hQS h a ha x hx y hy⟩
    · right; left
      obtain ⟨A, B, hA8, hATC, hB8, hBTC, hAB, hDeq⟩ := Hy01Moments.QS_twelve hQS h
      obtain ⟨a, ha⟩ : A.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨c, hc⟩ : B.Nonempty := Finset.card_pos.mp (by omega)
      exact ⟨h, A, B, ⟨hA8, a, ha, fun x hx y hy => hATC a ha x hx y hy⟩,
        ⟨hB8, c, hc, fun x hx y hy => hBTC c hc x hx y hy⟩, hAB, hDeq⟩
