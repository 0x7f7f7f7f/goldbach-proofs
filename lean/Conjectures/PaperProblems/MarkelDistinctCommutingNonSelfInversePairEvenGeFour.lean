import Mathlib

open Finset


private theorem card_carrier_mk_eq_one_q53 {G : Type} [Group G] {z : G}
    (hz : ∀ g : G, g * z = z * g) : Nat.card (ConjClasses.mk z).carrier = 1 := by
  have hset : (ConjClasses.mk z).carrier = {z} := by
    ext b
    simp only [ConjClasses.mem_carrier_iff_mk_eq, Set.mem_singleton_iff]
    constructor
    · intro hb
      have hconj : IsConj b z := ConjClasses.mk_eq_mk_iff_isConj.mp hb
      obtain ⟨c, hc⟩ := isConj_iff.mp hconj
      have h1 : b = c⁻¹ * z * c := by
        rw [← hc]; group
      rw [h1, hz c⁻¹]; group
    · intro hb; rw [hb]
  rw [hset]; simp

private theorem exists_not_commute_q53 {G : Type} [Group G] [Fintype G]
    (h : ∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d)
    {z : G} (hz : z ≠ 1) : ∃ g : G, g * z ≠ z * g := by
  by_contra hcon
  push_neg at hcon
  have h1 : Nat.card (ConjClasses.mk z).carrier = 1 :=
    card_carrier_mk_eq_one_q53 hcon
  have h2 : Nat.card (ConjClasses.mk (1 : G)).carrier = 1 :=
    card_carrier_mk_eq_one_q53 (fun g => by simp)
  have hmk : ConjClasses.mk z = ConjClasses.mk (1 : G) := h _ _ (by rw [h1, h2])
  have hconj : IsConj z (1 : G) := ConjClasses.mk_eq_mk_iff_isConj.mp hmk
  obtain ⟨c, hc⟩ := isConj_iff.mp hconj
  apply hz
  have hzz : z = c⁻¹ * (1 : G) * c := by rw [← hc]; group
  rw [hzz]; group

private theorem even_card_filter_invol_q53 {α : Type} [Fintype α] [DecidableEq α]
    {p : α → Prop} [DecidablePred p] {f : α → α}
    (hinv : ∀ x : α, f (f x) = x)
    (hp : ∀ x : α, p x → p (f x)) (hfix : ∀ x : α, p x → f x ≠ x) :
    Even (Finset.univ.filter p).card := by
  have hsum : ∑ x ∈ Finset.univ.filter p, (1 : ZMod 2) = 0 := by
    apply Finset.sum_involution (fun x _ => f x)
    · intro x hx
      decide
    · intro x hx _
      exact hfix x (Finset.mem_filter.mp hx).2
    · intro x hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hp x (Finset.mem_filter.mp hx).2⟩
    · intro x hx
      exact hinv x
  have hz : ((Finset.univ.filter p).card : ZMod 2) = 0 := by
    simpa using hsum
  exact ZMod.natCast_eq_zero_iff_even.mp hz

private theorem isConj_inv_of_isConj_q53 {G : Type} [Group G] {a b : G}
    (hab : IsConj a b) : IsConj a⁻¹ b⁻¹ := by
  obtain ⟨c, hc⟩ := isConj_iff.mp hab
  refine isConj_iff.mpr ⟨c, ?_⟩
  have hcc : c * a⁻¹ * c⁻¹ = (c * a * c⁻¹)⁻¹ := by group
  rw [hcc, hc]

private theorem exists_inverting_q53 {G : Type} [Group G] [Fintype G]
    (h : ∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d)
    (x : G) : ∃ g : G, g * x * g⁻¹ = x⁻¹ := by
  have hcard : Nat.card (ConjClasses.mk x).carrier
      = Nat.card (ConjClasses.mk x⁻¹).carrier := by
    apply Nat.card_congr
    refine ⟨fun b => ⟨b.1⁻¹, ?_⟩, fun b => ⟨b.1⁻¹, ?_⟩, fun b => ?_, fun b => ?_⟩
    · have hb : ConjClasses.mk b.1 = ConjClasses.mk x :=
        ConjClasses.mem_carrier_iff_mk_eq.mp b.2
      have hconj : IsConj b.1⁻¹ x⁻¹ :=
        isConj_inv_of_isConj_q53 (ConjClasses.mk_eq_mk_iff_isConj.mp hb)
      exact ConjClasses.mem_carrier_iff_mk_eq.mpr
        (ConjClasses.mk_eq_mk_iff_isConj.mpr hconj)
    · have hb : ConjClasses.mk b.1 = ConjClasses.mk x⁻¹ :=
        ConjClasses.mem_carrier_iff_mk_eq.mp b.2
      have hconj : IsConj b.1⁻¹ x⁻¹⁻¹ :=
        isConj_inv_of_isConj_q53 (ConjClasses.mk_eq_mk_iff_isConj.mp hb)
      rw [inv_inv] at hconj
      exact ConjClasses.mem_carrier_iff_mk_eq.mpr
        (ConjClasses.mk_eq_mk_iff_isConj.mpr hconj)
    · ext; simp
    · ext; simp
  have hmk : ConjClasses.mk x = ConjClasses.mk x⁻¹ := h _ _ hcard
  have hconj : IsConj x x⁻¹ := ConjClasses.mk_eq_mk_iff_isConj.mp hmk
  exact isConj_iff.mp hconj

private theorem isConj_inv_self_q53 {G : Type} [Group G] [Fintype G]
    (h : ∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d)
    (x : G) : IsConj x x⁻¹ := by
  obtain ⟨g, hg⟩ := exists_inverting_q53 h x
  exact isConj_iff.mpr ⟨g, hg⟩

private theorem even_card_filter_inv_q53 {G : Type} [Group G] [Fintype G] [DecidableEq G]
    {p : G → Prop} [DecidablePred p]
    (hp : ∀ x : G, p x → p x⁻¹) (hfix : ∀ x : G, p x → x⁻¹ ≠ x) :
    Even (Finset.univ.filter p).card :=
  even_card_filter_invol_q53 (fun x => inv_inv x) hp hfix

private theorem exists_involution_of_even_order_q53 {G : Type} [Group G] [Fintype G]
    {z : G} (hz : z ≠ 1) (heven : Even (orderOf z)) :
    ∃ a : G, a ≠ 1 ∧ a ^ 2 = 1 := by
  obtain ⟨k, hk⟩ := heven
  have hpos : 0 < orderOf z := orderOf_pos _
  have hkpos : 0 < k := by omega
  refine ⟨z ^ k, ?_, ?_⟩
  · intro hzk
    have hdvd : orderOf z ∣ k := orderOf_dvd_iff_pow_eq_one.mpr hzk
    have hle : orderOf z ≤ k := Nat.le_of_dvd hkpos hdvd
    omega
  · have h2 : z ^ (2 * k) = 1 := by
      have hkk : 2 * k = orderOf z := by omega
      rw [hkk]; exact pow_orderOf_eq_one z
    calc (z ^ k) ^ 2 = z ^ (2 * k) := by rw [← pow_mul]; ring_nf
      _ = 1 := h2

private theorem conj_pow_inverting_q53 {G : Type} [Group G] {g z : G}
    (hg : g * z * g⁻¹ = z⁻¹) :
    ∀ n : ℕ, g ^ n * z * (g ^ n)⁻¹ = if Even n then z else z⁻¹ := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : g ^ (n + 1) * z * (g ^ (n + 1))⁻¹
        = g * (g ^ n * z * (g ^ n)⁻¹) * g⁻¹ := by
      rw [pow_succ]; group
    rw [hstep, ih]
    by_cases hn : Even n
    · have hnot : ¬ Even (n + 1) := by
        intro hev
        obtain ⟨s, hs⟩ := hev
        obtain ⟨t, ht⟩ := Even.add_one hn
        omega
      rw [if_pos hn, if_neg hnot]
      exact hg
    · have hodd : Even (n + 1) := Nat.even_add_one.mpr hn
      rw [if_neg hn, if_pos hodd]
      have hg2 : g * z⁻¹ * g⁻¹ = (g * z * g⁻¹)⁻¹ := by group
      rw [hg2, hg, inv_inv]

private theorem exists_involution_q53 {G : Type} [Group G] [Fintype G] [Nontrivial G]
    (h : ∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) :
    ∃ a : G, a ≠ 1 ∧ a ^ 2 = 1 := by
  obtain ⟨z, hz⟩ := exists_ne (1 : G)
  rcases Nat.even_or_odd (orderOf z) with heven | hodd
  · exact exists_involution_of_even_order_q53 hz heven
  · obtain ⟨g, hg⟩ := exists_inverting_q53 h z
    have hzne : z ≠ z⁻¹ := by
      intro hzz
      have hz2 : z ^ 2 = 1 := by
        rw [pow_two]; exact inv_eq_iff_mul_eq_one.mp hzz.symm
      have hdvd : orderOf z ∣ 2 := orderOf_dvd_iff_pow_eq_one.mpr hz2
      have hord1 : orderOf z = 1 := by
        have hle : orderOf z ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
        have hpos : 0 < orderOf z := orderOf_pos _
        obtain ⟨t, ht⟩ := hodd
        omega
      exact hz (orderOf_eq_one_iff.mp hord1)
    have hg1 : g ≠ 1 := by
      intro hg1
      rw [hg1] at hg
      simp at hg
      exact hzne hg
    rcases Nat.even_or_odd (orderOf g) with heven | hoddg
    · exact exists_involution_of_even_order_q53 hg1 heven
    · exfalso
      have hform := conj_pow_inverting_q53 hg (orderOf g)
      have hnot : ¬ Even (orderOf g) := by
        intro hev
        obtain ⟨s, hs⟩ := hev
        obtain ⟨t, ht⟩ := hoddg
        omega
      rw [if_neg hnot, pow_orderOf_eq_one] at hform
      simp at hform
      exact hzne hform

private theorem involution_filter_card_q53 {G : Type} [Group G] [Fintype G]
    [Nontrivial G] [DecidableEq G]
    (h : ∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) :
    Odd (Finset.univ.filter (fun x : G => x ≠ 1 ∧ x ^ 2 = 1)).card ∧
      3 ≤ (Finset.univ.filter (fun x : G => x ≠ 1 ∧ x ^ 2 = 1)).card := by
  classical
  obtain ⟨a, ha1, ha2⟩ := exists_involution_q53 h
  obtain ⟨g, hg⟩ := exists_not_commute_q53 h ha1
  set b : G := g * a * g⁻¹ with hbdef
  have hb1 : b ≠ 1 := by
    intro hb
    apply ha1
    have h1 : a = g⁻¹ * b * g := by rw [hbdef]; group
    rw [h1, hb]; group
  have hb2 : b ^ 2 = 1 := by
    have h1 : b ^ 2 = g * a ^ 2 * g⁻¹ := by
      simp only [hbdef, pow_two]; group
    rw [h1, ha2]; group
  have hab : a ≠ b := by
    intro hab
    apply hg
    have h1 : g * a = b * g := by rw [hbdef]; group
    rw [← hab] at h1
    exact h1
  have hge2 : 2 ≤ (Finset.univ.filter
      (fun x : G => x ≠ 1 ∧ x ^ 2 = 1)).card := by
    have hsub : ({a, b} : Finset G) ⊆ Finset.univ.filter
        (fun x : G => x ≠ 1 ∧ x ^ 2 = 1) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [ha1, ha2, hb1, hb2]
    have hcard : ({a, b} : Finset G).card = 2 := Finset.card_pair hab
    calc 2 = ({a, b} : Finset G).card := hcard.symm
      _ ≤ _ := Finset.card_le_card hsub
  have htotal : Even (Fintype.card G) := by
    have hord : orderOf a = 2 := by
      have hdvd : orderOf a ∣ 2 := orderOf_dvd_iff_pow_eq_one.mpr ha2
      have hle : orderOf a ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
      have hpos : 0 < orderOf a := orderOf_pos a
      have hne1 : orderOf a ≠ 1 := by
        intro h1; exact ha1 (orderOf_eq_one_iff.mp h1)
      omega
    obtain ⟨t, ht⟩ : 2 ∣ Fintype.card G := by
      have hdvd : orderOf a ∣ Fintype.card G := orderOf_dvd_card
      rwa [hord] at hdvd
    exact ⟨t, by omega⟩
  have hq : Even (Finset.univ.filter (fun x : G => ¬ x ^ 2 = 1)).card := by
    apply even_card_filter_inv_q53
    · intro x hx hxi
      apply hx
      have h1 : ((x⁻¹) ^ 2)⁻¹ = x ^ 2 := by group
      rw [hxi] at h1
      simpa using h1.symm
    · intro x hx hxx
      apply hx
      rw [pow_two]; exact inv_eq_iff_mul_eq_one.mp hxx
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset G)) (p := fun x : G => x ^ 2 = 1)
  rw [Finset.card_univ] at hpart
  have hsq : Even (Finset.univ.filter (fun x : G => x ^ 2 = 1)).card := by
    obtain ⟨u, hu⟩ := htotal
    obtain ⟨v, hv⟩ := hq
    exact ⟨u - v, by omega⟩
  have hinsert : Finset.univ.filter (fun x : G => x ^ 2 = 1)
      = insert 1 (Finset.univ.filter (fun x : G => x ≠ 1 ∧ x ^ 2 = 1)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro hx
      by_cases hx1 : x = 1
      · exact Or.inl hx1
      · exact Or.inr ⟨hx1, hx⟩
    · rintro (rfl | ⟨-, hx⟩)
      · simp
      · exact hx
  have hcard1 : (Finset.univ.filter (fun x : G => x ^ 2 = 1)).card
      = (Finset.univ.filter (fun x : G => x ≠ 1 ∧ x ^ 2 = 1)).card + 1 := by
    rw [hinsert, Finset.card_insert_of_notMem]
    simp
  obtain ⟨u, hu⟩ := hsq
  have hodd : Odd (Finset.univ.filter
      (fun x : G => x ≠ 1 ∧ x ^ 2 = 1)).card := ⟨u - 1, by omega⟩
  exact ⟨hodd, by omega⟩

private theorem exists_non_self_inverse_q53 {G : Type} [Group G] [Fintype G]
    [Nontrivial G]
    (h : ∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) :
    ∃ z : G, z⁻¹ ≠ z := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨w, hw⟩ := exists_ne (1 : G)
  obtain ⟨g, hg⟩ := exists_not_commute_q53 h hw
  apply hg
  have h1 : (g * w)⁻¹ = g * w := hcon _
  have h2 : (g * w)⁻¹ = w * g := by
    rw [mul_inv_rev, hcon g, hcon w]
  rw [h1] at h2
  exact h2

private theorem card_G_even_ge_six_q53 {G : Type} [Group G] [Fintype G]
    [Nontrivial G] [DecidableEq G]
    (h : ∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) :
    Even (Fintype.card G) ∧ 6 ≤ Fintype.card G := by
  classical
  obtain ⟨a, ha1, ha2⟩ := exists_involution_q53 h
  have heven : Even (Fintype.card G) := by
    have hord : orderOf a = 2 := by
      have hdvd : orderOf a ∣ 2 := orderOf_dvd_iff_pow_eq_one.mpr ha2
      have hle : orderOf a ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
      have hpos : 0 < orderOf a := orderOf_pos a
      have hne1 : orderOf a ≠ 1 := by
        intro h1; exact ha1 (orderOf_eq_one_iff.mp h1)
      omega
    obtain ⟨t, ht⟩ : 2 ∣ Fintype.card G := by
      have hdvd : orderOf a ∣ Fintype.card G := orderOf_dvd_card
      rwa [hord] at hdvd
    exact ⟨t, by omega⟩
  obtain ⟨-, hgeS⟩ := involution_filter_card_q53 h
  obtain ⟨z, hz⟩ := exists_non_self_inverse_q53 h
  have hz1 : z ≠ 1 := fun hh => hz (by rw [hh]; simp)
  have hzi1 : z⁻¹ ≠ 1 := fun hh => hz1 (inv_eq_one.mp hh)
  have hz2 : z ^ 2 ≠ 1 := by
    intro hh
    apply hz
    rw [pow_two] at hh
    exact inv_eq_iff_mul_eq_one.mpr hh
  have hzi2 : (z⁻¹) ^ 2 ≠ 1 := by
    intro hh
    rw [pow_two] at hh
    have h1 : (z⁻¹)⁻¹ = z⁻¹ := inv_eq_iff_mul_eq_one.mpr hh
    rw [inv_inv] at h1
    exact hz h1.symm
  set S := Finset.univ.filter (fun x : G => x ≠ 1 ∧ x ^ 2 = 1) with hS
  have hziS : z⁻¹ ∉ S := by
    intro hx
    rw [hS] at hx
    exact hzi2 (Finset.mem_filter.mp hx).2.2
  have hzS : z ∉ insert z⁻¹ S := by
    intro hx
    simp only [Finset.mem_insert] at hx
    rcases hx with hh | hh
    · exact hz.symm hh
    · rw [hS] at hh
      exact hz2 (Finset.mem_filter.mp hh).2.2
  have h1S : (1 : G) ∉ insert z (insert z⁻¹ S) := by
    intro hx
    simp only [Finset.mem_insert] at hx
    rcases hx with hh | hh | hh
    · exact hz1 hh.symm
    · exact hzi1 hh.symm
    · rw [hS] at hh
      exact (Finset.mem_filter.mp hh).2.1 rfl
  have hcardT : (insert 1 (insert z (insert z⁻¹ S))).card = S.card + 3 := by
    rw [Finset.card_insert_of_notMem h1S, Finset.card_insert_of_notMem hzS,
      Finset.card_insert_of_notMem hziS]
  have hle : (insert 1 (insert z (insert z⁻¹ S))).card ≤ Fintype.card G := by
    have hsub : insert 1 (insert z (insert z⁻¹ S)) ⊆ Finset.univ :=
      Finset.subset_univ _
    calc _ ≤ Finset.univ.card := Finset.card_le_card hsub
      _ = Fintype.card G := Finset.card_univ
  exact ⟨heven, by omega⟩

private theorem card_filter_invol_parity_q53 {α : Type} [Fintype α] [DecidableEq α]
    {p : α → Prop} [DecidablePred p] {f : α → α}
    (hinv : ∀ x : α, f (f x) = x) (hp : ∀ x : α, p x → p (f x)) :
    (Finset.univ.filter p).card % 2
      = (Finset.univ.filter (fun x => p x ∧ f x = x)).card % 2 := by
  classical
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter p) (p := fun x => f x = x)
  have hfixed : (Finset.univ.filter p).filter (fun x => f x = x)
      = Finset.univ.filter (fun x => p x ∧ f x = x) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hrest : (Finset.univ.filter p).filter (fun x => ¬ f x = x)
      = Finset.univ.filter (fun x => p x ∧ f x ≠ x) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
  rw [hfixed, hrest] at hsplit
  have heven : Even (Finset.univ.filter (fun x => p x ∧ f x ≠ x)).card := by
    apply even_card_filter_invol_q53 hinv
    · intro x hx
      refine ⟨hp x hx.1, ?_⟩
      intro hfx
      apply hx.2
      rw [hinv x] at hfx
      exact hfx.symm
    · intro x hx hxx
      exact hx.2 hxx
  obtain ⟨k, hk⟩ := heven
  omega

private theorem diag_filter_card_q53 {G : Type} [Group G] [Fintype G] [DecidableEq G]
    {P : G → Prop} [DecidablePred P] :
    (Finset.univ.filter (fun p : G × G => P p.1 ∧ p.2 = p.1)).card
      = (Finset.univ.filter P).card := by
  classical
  apply Finset.card_bij' (fun p _ => p.1) (fun x _ => (x, x))
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact hp.1
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact Prod.ext_iff.mpr ⟨rfl, hp.2.symm⟩
  · intro x _
    rfl
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact ⟨hx, trivial⟩

private theorem exists_abz_q53 {G : Type} [Group G] [Fintype G] [Nontrivial G]
    (h : ∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) :
    ∃ a b z : G, a ≠ 1 ∧ a ^ 2 = 1 ∧ b ≠ 1 ∧ b ^ 2 = 1 ∧ a ≠ b ∧
      IsConj a b ∧ z⁻¹ ≠ z := by
  obtain ⟨a, ha1, ha2⟩ := exists_involution_q53 h
  obtain ⟨g, hg⟩ := exists_not_commute_q53 h ha1
  set b : G := g * a * g⁻¹ with hbdef
  have hb1 : b ≠ 1 := by
    intro hb
    apply ha1
    have h1 : a = g⁻¹ * b * g := by rw [hbdef]; group
    rw [h1, hb]; group
  have hb2 : b ^ 2 = 1 := by
    have h1 : b ^ 2 = g * a ^ 2 * g⁻¹ := by
      simp only [hbdef, pow_two]; group
    rw [h1, ha2]; group
  have hab : a ≠ b := by
    intro hab
    apply hg
    have h1 : g * a = b * g := by rw [hbdef]; group
    rw [← hab] at h1
    exact h1
  obtain ⟨z, hz⟩ := exists_non_self_inverse_q53 h
  exact ⟨a, b, z, ha1, ha2, hb1, hb2, hab, isConj_iff.mpr ⟨g, hbdef.symm⟩, hz⟩

private theorem not_isConj_one_left_q53 {G : Type} [Group G] {x : G}
    (hx : x ≠ 1) : ¬ IsConj (1 : G) x := by
  intro hc
  obtain ⟨c, hc⟩ := isConj_iff.mp hc
  apply hx
  rw [← hc]
  group

private theorem not_isConj_one_right_q53 {G : Type} [Group G] {x : G}
    (hx : x ≠ 1) : ¬ IsConj x (1 : G) :=
  fun hc => not_isConj_one_left_q53 hx hc.symm

private theorem pow_four_of_sq_q53 {G : Type} [Group G] {x : G}
    (hx : x ^ 2 = 1) : x ^ 4 = 1 := by
  have h1 : x ^ 4 = (x ^ 2) ^ 2 := pow_mul x 2 2
  rw [h1, hx]
  simp

private theorem square_one_filter_card_q53 {G : Type} [Group G] [Fintype G]
    [Nontrivial G] [DecidableEq G]
    (h : ∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) :
    Even (Finset.univ.filter (fun x : G => x ^ 2 = 1)).card ∧
      4 ≤ (Finset.univ.filter (fun x : G => x ^ 2 = 1)).card := by
  classical
  obtain ⟨hSodd, hSge⟩ := involution_filter_card_q53 h
  have hinsert : Finset.univ.filter (fun x : G => x ^ 2 = 1)
      = insert 1 (Finset.univ.filter (fun x : G => x ≠ 1 ∧ x ^ 2 = 1)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro hx
      by_cases hx1 : x = 1
      · exact Or.inl hx1
      · exact Or.inr ⟨hx1, hx⟩
    · rintro (rfl | ⟨-, hx⟩)
      · simp
      · exact hx
  have hcard1 : (Finset.univ.filter (fun x : G => x ^ 2 = 1)).card
      = (Finset.univ.filter (fun x : G => x ≠ 1 ∧ x ^ 2 = 1)).card + 1 := by
    rw [hinsert, Finset.card_insert_of_notMem]
    simp
  obtain ⟨k, hk⟩ := hSodd
  exact ⟨⟨k + 1, by omega⟩, by omega⟩

private theorem fourth_power_filter_card_q53 {G : Type} [Group G] [Fintype G]
    [Nontrivial G] [DecidableEq G]
    (h : ∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) :
    Even (Finset.univ.filter (fun x : G => x ^ 4 = 1)).card ∧
      4 ≤ (Finset.univ.filter (fun x : G => x ^ 4 = 1)).card := by
  classical
  obtain ⟨hQeven, hQge⟩ := square_one_filter_card_q53 h
  have hpar : (Finset.univ.filter (fun x : G => x ^ 4 = 1)).card % 2
      = (Finset.univ.filter (fun x : G => x ^ 4 = 1 ∧ x⁻¹ = x)).card % 2 :=
    card_filter_invol_parity_q53 (fun x => inv_inv x) (by
      intro x hx
      have h1 : ((x⁻¹) ^ 4)⁻¹ = x ^ 4 := by group
      rw [hx] at h1
      exact inv_eq_one.mp h1)
  have hF : Finset.univ.filter (fun x : G => x ^ 4 = 1 ∧ x⁻¹ = x)
      = Finset.univ.filter (fun x : G => x ^ 2 = 1) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨-, hfix⟩
      rw [pow_two]
      exact inv_eq_iff_mul_eq_one.mp hfix
    · intro hx
      refine ⟨pow_four_of_sq_q53 hx, ?_⟩
      rw [pow_two] at hx
      exact inv_eq_iff_mul_eq_one.mpr hx
  rw [hF] at hpar
  obtain ⟨k, hk⟩ := hQeven
  have heven : Even (Finset.univ.filter (fun x : G => x ^ 4 = 1)).card := by
    rw [Nat.even_iff]
    omega
  have hsub : Finset.univ.filter (fun x : G => x ^ 2 = 1)
      ⊆ Finset.univ.filter (fun x : G => x ^ 4 = 1) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact pow_four_of_sq_q53 hx
  have hle := Finset.card_le_card hsub
  exact ⟨heven, by omega⟩

private theorem nonid_filter_card_q53 {G : Type} [Group G] [Fintype G]
    [Nontrivial G] [DecidableEq G]
    (h : ∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) :
    Odd (Finset.univ.filter (fun x : G => x ≠ 1)).card ∧
      5 ≤ (Finset.univ.filter (fun x : G => x ≠ 1)).card := by
  classical
  obtain ⟨hGeven, hGge⟩ := card_G_even_ge_six_q53 h
  have hcard : (Finset.univ.filter (fun x : G => x ≠ 1)).card
      = Fintype.card G - 1 := by
    rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ 1),
      Finset.card_univ]
  obtain ⟨k, hk⟩ := hGeven
  exact ⟨⟨k - 1, by omega⟩, by omega⟩

private theorem pair_product_filter_card_q53 {G : Type} [Group G] [Fintype G]
    [DecidableEq G] {P Q : G → Prop} [DecidablePred P] [DecidablePred Q] :
    (Finset.univ.filter (fun p : G × G => P p.1 ∧ Q p.2)).card
      = (Finset.univ.filter P).card * (Finset.univ.filter Q).card := by
  classical
  calc (Finset.univ.filter (fun p : G × G => P p.1 ∧ Q p.2)).card
      = ((Finset.univ.filter P) ×ˢ (Finset.univ.filter Q)).card := by
        apply Finset.card_bij' (fun p _ => p) (fun p _ => p)
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          exact Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.1⟩,
             Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2⟩⟩
        · intro p hp
          obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩
        · intro p _
          rfl
        · intro p _
          rfl
    _ = (Finset.univ.filter P).card * (Finset.univ.filter Q).card :=
        Finset.card_product _ _

private theorem triple_rel_card_q53 {G : Type} [Group G] [Fintype G]
    [DecidableEq G] {P Q : G → Prop} [DecidablePred P] [DecidablePred Q] :
    (Finset.univ.filter
      (fun p : G × G × G => P p.1 ∧ Q p.2.1 ∧ p.2.2 = p.1 * p.2.1)).card
      = (Finset.univ.filter P).card * (Finset.univ.filter Q).card := by
  classical
  calc (Finset.univ.filter
        (fun p : G × G × G => P p.1 ∧ Q p.2.1 ∧ p.2.2 = p.1 * p.2.1)).card
      = ((Finset.univ.filter P) ×ˢ (Finset.univ.filter Q)).card := by
        refine Finset.card_bij' (i := fun p _ => (p.1, p.2.1))
          (j := fun q _ => (q.1, q.2, q.1 * q.2))
          (hi := ?_) (hj := ?_) (left_inv := ?_) (right_inv := ?_)
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          refine Finset.mk_mem_product ?_ ?_
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ p.1, hp.1⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ p.2.1, hp.2.1⟩
        · intro q hq
          obtain ⟨h1, h2⟩ := Finset.mem_product.mp hq
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, rfl⟩
          · exact (Finset.mem_filter.mp h1).2
          · exact (Finset.mem_filter.mp h2).2
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          obtain ⟨x, y, z⟩ := p
          have hz : z = x * y := hp.2.2
          show (x, y, x * y) = (x, y, z)
          rw [hz]
        · intro q _
          obtain ⟨x, y⟩ := q
          rfl
    _ = (Finset.univ.filter P).card * (Finset.univ.filter Q).card :=
        Finset.card_product _ _

private theorem square_ne_one_filter_card_q53 {G : Type} [Group G] [Fintype G]
    [Nontrivial G] [DecidableEq G]
    (h : ∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) :
    Even (Finset.univ.filter (fun x : G => x ^ 2 ≠ 1)).card ∧
      2 ≤ (Finset.univ.filter (fun x : G => x ^ 2 ≠ 1)).card := by
  classical
  obtain ⟨z, hz⟩ := exists_non_self_inverse_q53 h
  have hz2 : z ^ 2 ≠ 1 := by
    intro hh
    apply hz
    rw [pow_two] at hh
    exact inv_eq_iff_mul_eq_one.mpr hh
  have hzi2 : (z⁻¹) ^ 2 ≠ 1 := by
    intro hh
    rw [pow_two] at hh
    have h1 : (z⁻¹)⁻¹ = z⁻¹ := inv_eq_iff_mul_eq_one.mpr hh
    rw [inv_inv] at h1
    exact hz h1.symm
  have heven : Even (Finset.univ.filter (fun x : G => x ^ 2 ≠ 1)).card := by
    apply even_card_filter_inv_q53
    · intro x hx hxi
      apply hx
      have h1 : ((x⁻¹) ^ 2)⁻¹ = x ^ 2 := by group
      rw [hxi] at h1
      simpa using h1.symm
    · intro x hx hxx
      apply hx
      rw [pow_two]
      exact inv_eq_iff_mul_eq_one.mp hxx
  have hsub : ({z, z⁻¹} : Finset G)
      ⊆ Finset.univ.filter (fun x : G => x ^ 2 ≠ 1) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [hz2, hzi2]
  have hcard : ({z, z⁻¹} : Finset G).card = 2 :=
    Finset.card_pair (Ne.symm hz)
  exact ⟨heven, by
    calc 2 = ({z, z⁻¹} : Finset G).card := hcard.symm
      _ ≤ _ := Finset.card_le_card hsub⟩

private theorem cube_ne_one_filter_card_q53 {G : Type} [Group G] [Fintype G]
    [Nontrivial G] [DecidableEq G]
    (h : ∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) :
    Odd (Finset.univ.filter (fun x : G => x ^ 3 ≠ 1)).card ∧
      3 ≤ (Finset.univ.filter (fun x : G => x ^ 3 ≠ 1)).card := by
  classical
  obtain ⟨hSodd, hSge⟩ := involution_filter_card_q53 h
  obtain ⟨a, b, z, ha1, ha2, hb1, hb2, hab, -, -⟩ := exists_abz_q53 h
  have hpar : (Finset.univ.filter (fun x : G => x ^ 3 ≠ 1)).card % 2
      = (Finset.univ.filter (fun x : G => x ^ 3 ≠ 1 ∧ x⁻¹ = x)).card % 2 :=
    card_filter_invol_parity_q53 (fun x => inv_inv x) (by
      intro x hx hxi
      apply hx
      have h1 : ((x⁻¹) ^ 3)⁻¹ = x ^ 3 := by group
      rw [hxi] at h1
      simpa using h1.symm)
  have hF : Finset.univ.filter (fun x : G => x ^ 3 ≠ 1 ∧ x⁻¹ = x)
      = Finset.univ.filter (fun x : G => x ≠ 1 ∧ x ^ 2 = 1) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hcube, hfix⟩
      have hx2 : x ^ 2 = 1 := by
        rw [pow_two]
        exact inv_eq_iff_mul_eq_one.mp hfix
      refine ⟨?_, hx2⟩
      intro hx1
      apply hcube
      rw [hx1]
      simp
    · rintro ⟨hx1, hx2⟩
      have hfix : x⁻¹ = x := by
        rw [pow_two] at hx2
        exact inv_eq_iff_mul_eq_one.mpr hx2
      refine ⟨?_, hfix⟩
      intro hcube
      apply hx1
      have h3 : x ^ 3 = x := by
        have h1 : x ^ 3 = x ^ 2 * x := pow_succ x 2
        rw [h1, hx2, one_mul]
      rw [hcube] at h3
      exact h3.symm
  rw [hF] at hpar
  have hodd : Odd (Finset.univ.filter (fun x : G => x ^ 3 ≠ 1)).card := by
    obtain ⟨k, hk⟩ := hSodd
    rw [Nat.odd_iff]
    omega
  have hcube_a : a ^ 3 ≠ 1 := by
    intro hh
    apply ha1
    have h3 : a ^ 3 = a := by
      have h1 : a ^ 3 = a ^ 2 * a := pow_succ a 2
      rw [h1, ha2, one_mul]
    rw [hh] at h3
    exact h3.symm
  have hcube_b : b ^ 3 ≠ 1 := by
    intro hh
    apply hb1
    have h3 : b ^ 3 = b := by
      have h1 : b ^ 3 = b ^ 2 * b := pow_succ b 2
      rw [h1, hb2, one_mul]
    rw [hh] at h3
    exact h3.symm
  have hsub : ({a, b} : Finset G)
      ⊆ Finset.univ.filter (fun x : G => x ^ 3 ≠ 1) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [hcube_a, hcube_b]
  have hge2 : 2 ≤ (Finset.univ.filter (fun x : G => x ^ 3 ≠ 1)).card := by
    calc 2 = ({a, b} : Finset G).card := (Finset.card_pair hab).symm
      _ ≤ _ := Finset.card_le_card hsub
  obtain ⟨k, hk⟩ := hodd
  exact ⟨⟨k, hk⟩, by omega⟩

private theorem non_self_inverse_filter_card_q53 {G : Type} [Group G] [Fintype G]
    [Nontrivial G] [DecidableEq G]
    (h : ∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) :
    Even (Finset.univ.filter (fun x : G => x⁻¹ ≠ x)).card ∧
      2 ≤ (Finset.univ.filter (fun x : G => x⁻¹ ≠ x)).card := by
  classical
  obtain ⟨z, hz⟩ := exists_non_self_inverse_q53 h
  have hzi : (z⁻¹)⁻¹ ≠ z⁻¹ := by
    rw [inv_inv]
    exact Ne.symm hz
  have heven : Even (Finset.univ.filter (fun x : G => x⁻¹ ≠ x)).card := by
    apply even_card_filter_inv_q53
    · intro x hx
      rw [inv_inv]
      exact Ne.symm hx
    · intro x hx hxx
      exact hx hxx
  have hsub : ({z, z⁻¹} : Finset G)
      ⊆ Finset.univ.filter (fun x : G => x⁻¹ ≠ x) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hz
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hzi
  have hcard : ({z, z⁻¹} : Finset G).card = 2 :=
    Finset.card_pair (Ne.symm hz)
  exact ⟨heven, by
    calc 2 = ({z, z⁻¹} : Finset G).card := hcard.symm
      _ ≤ _ := Finset.card_le_card hsub⟩





theorem Conjectures.PaperProblems.MarkelDistinctCommutingNonSelfInversePairEvenGeFour : ∀ (G : Type) [Group G] [Fintype G] [Nontrivial G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → Even (Nat.card {p : G × G // p.1⁻¹ ≠ p.1 ∧ p.2⁻¹ ≠ p.2 ∧ p.1 * p.2 = p.2 * p.1}) ∧ 4 ≤ Nat.card {p : G × G // p.1⁻¹ ≠ p.1 ∧ p.2⁻¹ ≠ p.2 ∧ p.1 * p.2 = p.2 * p.1} := by
  intro G _ _ _ h
  classical
  obtain ⟨a, b, z, ha1, ha2, hb1, hb2, hab, hconj_ab, hz⟩ := exists_abz_q53 h
  have hba : b ≠ a := Ne.symm hab
  have hz1 : z ≠ 1 := fun hh => hz (by rw [hh]; simp)
  have hzi1 : z⁻¹ ≠ 1 := fun hh => hz1 (inv_eq_one.mp hh)
  have hz2 : z ^ 2 ≠ 1 := by
    intro hh
    apply hz
    rw [pow_two] at hh
    exact inv_eq_iff_mul_eq_one.mpr hh
  have hzi2 : (z⁻¹) ^ 2 ≠ 1 := by
    intro hh
    rw [pow_two] at hh
    have h1 : (z⁻¹)⁻¹ = z⁻¹ := inv_eq_iff_mul_eq_one.mpr hh
    rw [inv_inv] at h1
    exact hz h1.symm
  have hza : z ≠ a := fun hh => hz2 (by rw [hh]; exact ha2)
  have haz : a ≠ z := Ne.symm hza
  have hzb : z ≠ b := fun hh => hz2 (by rw [hh]; exact hb2)
  have hbz : b ≠ z := Ne.symm hzb
  have hzia : z⁻¹ ≠ a := fun hh => hzi2 (by rw [hh]; exact ha2)
  have haiz : a ≠ z⁻¹ := Ne.symm hzia
  have hzib : z⁻¹ ≠ b := fun hh => hzi2 (by rw [hh]; exact hb2)
  have hbzi : b ≠ z⁻¹ := Ne.symm hzib
  have hziz : z ≠ z⁻¹ := Ne.symm hz
  have h1a : (1 : G) ≠ a := Ne.symm ha1
  have h1b : (1 : G) ≠ b := Ne.symm hb1
  have h1z : (1 : G) ≠ z := Ne.symm hz1
  have h1zi : (1 : G) ≠ z⁻¹ := Ne.symm hzi1
  set U := Finset.univ.filter (fun x : G => x⁻¹ ≠ x) with hU
  obtain ⟨hUeven, hUge⟩ := non_self_inverse_filter_card_q53 h
  rw [← hU] at hUeven hUge
  set A := Finset.univ.filter
    (fun p : G × G => p.1⁻¹ ≠ p.1 ∧ p.2⁻¹ ≠ p.2
      ∧ p.1 * p.2 = p.2 * p.1) with hA
  have hconv : Nat.card {p : G × G // p.1⁻¹ ≠ p.1 ∧ p.2⁻¹ ≠ p.2
        ∧ p.1 * p.2 = p.2 * p.1} = A.card := by
    rw [hA, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hpar : A.card % 2
      = (Finset.univ.filter (fun p : G × G =>
          (p.1⁻¹ ≠ p.1 ∧ p.2⁻¹ ≠ p.2 ∧ p.1 * p.2 = p.2 * p.1)
            ∧ Prod.swap p = p)).card % 2 := by
    rw [hA]
    apply card_filter_invol_parity_q53 (f := Prod.swap)
    · intro ⟨x, y⟩
      rfl
    · intro ⟨x, y⟩ hp
      exact ⟨hp.2.1, hp.1, hp.2.2.symm⟩
  have hF : Finset.univ.filter (fun p : G × G =>
        (p.1⁻¹ ≠ p.1 ∧ p.2⁻¹ ≠ p.2 ∧ p.1 * p.2 = p.2 * p.1)
          ∧ Prod.swap p = p)
      = Finset.univ.filter (fun p : G × G => p.1⁻¹ ≠ p.1 ∧ p.2 = p.1) := by
    ext ⟨x, y⟩
    rw [Finset.mem_filter, Finset.mem_filter]
    constructor
    · rintro ⟨-, ⟨hx, -, -⟩, hswap⟩
      have hyx : y = x := (Prod.ext_iff.mp hswap).1
      exact ⟨Finset.mem_univ _, hx, hyx⟩
    · rintro ⟨-, hx, hyx⟩
      change y = x at hyx
      subst hyx
      exact ⟨Finset.mem_univ _, ⟨hx, hx, rfl⟩, rfl⟩
  rw [hF] at hpar
  have hdiagcard : (Finset.univ.filter
        (fun p : G × G => p.1⁻¹ ≠ p.1 ∧ p.2 = p.1)).card = U.card := by
    rw [hU]
    exact diag_filter_card_q53 (P := fun x : G => x⁻¹ ≠ x)
  rw [hdiagcard] at hpar
  have heven : Even A.card := by
    obtain ⟨k, hk⟩ := hUeven
    rw [Nat.even_iff]
    omega
  set D := Finset.univ.filter
    (fun p : G × G => p.1⁻¹ ≠ p.1 ∧ p.2 = p.1) with hD
  have hDdcard : D.card = U.card := hdiagcard
  have hsub : insert (z, z⁻¹) (insert (z⁻¹, z) D) ⊆ A := by
    intro p hp
    simp only [Finset.mem_insert] at hp
    rcases hp with rfl | rfl | hp
    · rw [hA]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hz, by rw [inv_inv]; exact hziz, by rw [mul_inv_cancel, inv_mul_cancel]⟩
    · rw [hA]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨by rw [inv_inv]; exact hziz, hz, by rw [inv_mul_cancel, mul_inv_cancel]⟩
    · rw [hD] at hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rw [hA]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hp.1, by rw [hp.2]; exact hp.1, by rw [hp.2]⟩
  have hnot1 : (z, z⁻¹) ∉ insert (z⁻¹, z) D := by
    intro hp
    simp only [Finset.mem_insert] at hp
    rcases hp with hp | hp
    · exact (show ((z, z⁻¹) : G × G) ≠ (z⁻¹, z) by simp [Prod.ext_iff, ha1, hb1, hz1, hzi1, h1a, h1b, h1z, h1zi, hab, hba, hza, haz, hzb, hbz, hzia, haiz, hzib, hbzi, hz, hziz]) hp
    · rw [hD] at hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact hz hp.2
  have hnot2 : (z⁻¹, z) ∉ D := by
    intro hp
    · rw [hD] at hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact hziz hp.2
  have hle := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hnot1, Finset.card_insert_of_notMem hnot2, hDdcard] at hle
  rw [hconv]
  exact ⟨heven, by omega⟩
