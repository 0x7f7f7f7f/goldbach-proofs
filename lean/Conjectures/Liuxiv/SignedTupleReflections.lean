import Mathlib

set_option maxHeartbeats 400000 in

theorem Conjectures.Liuxiv.SignedTupleReflections : (∀ (n m : ℕ) (x : Fin n × Bool → Fin m → ℤ),
  let r := fun a : Fin n × Bool => (a.1, !a.2)
  (∀ a, x (r a) = -x a) →
  let S : Set (Equiv.Perm (Fin n × Bool)) :=
    {s | (∃ a, x a = 0 ∧ s = Equiv.swap a (r a)) ∨
      ∃ a b, a.1 ≠ b.1 ∧ x a = x b ∧
        s = Equiv.swap a b * Equiv.swap (r a) (r b)}
  ∀ w : Equiv.Perm (Fin n × Bool), w ∈ Subgroup.closure S ↔
    (∀ a, w (r a) = r (w a)) ∧ ∀ a, x (w a) = x a) := by
  intro n m x r hx S
  classical
  let P := fun w : Equiv.Perm (Fin n × Bool) =>
    (∀ a, w (r a) = r (w a)) ∧ ∀ a, x (w a) = x a
  have rr (a) : r (r a) = a := by simp [r]
  have rn (a) : r a ≠ a := by rcases a with ⟨i,b⟩; cases b <;> simp [r]
  have ri := (show Function.Involutive r from rr).injective
  have sw (a b y) : Equiv.swap (r a) (r b) (r y) = r (Equiv.swap a b y) := by
    simp only [Equiv.swap_apply_def, ri.eq_iff]
    split_ifs <;> rfl
  have pm {u v} (hu : P u) (hv : P v) : P (u * v) := by
    constructor
    · intro a; simp only [Equiv.Perm.mul_apply,hv.1,hu.1]
    · intro a; simp only [Equiv.Perm.mul_apply,hu.2,hv.2]
  have ps : ∀ w ∈ S, P w := by
    rintro _ (⟨a,ha,rfl⟩ | ⟨a,b,hne,hab,rfl⟩)
    · refine ⟨fun y => ?_, Equiv.apply_swap_eq_self (show x a = x (r a) by rw [hx,ha,neg_zero])⟩
      simpa only [rr,Equiv.swap_comm (r a) a] using sw a (r a) y
    · have h1 : r a ≠ b := fun h => hne (by have ht := congrArg Prod.fst h; exact ht)
      have h2 : r b ≠ a := fun h => hne (by have ht := congrArg Prod.fst h.symm; exact ht)
      constructor
      · intro y
        simp only [Equiv.Perm.mul_apply]
        rw [sw, show ∀ z, Equiv.swap a b (r z) = r (Equiv.swap (r a) (r b) z) by
          intro z; simpa only [rr] using sw (r a) (r b) z]
        have na := rn a
        have nb := rn b
        congr 1
        simp only [Equiv.swap_apply_def] <;> split_ifs <;> grind
      · intro y
        have hab' : x (r a) = x (r b) := by rw [hx,hx,hab]
        rw [Equiv.Perm.mul_apply, Equiv.apply_swap_eq_self hab, Equiv.apply_swap_eq_self hab']
  intro w
  constructor
  · intro hw
    change P w
    induction hw using Subgroup.closure_induction with
    | mem s hs => exact ps s hs
    | one => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | mul _ _ _ _ hu hv => exact pm hu hv
    | inv u _ hu =>
      constructor
      · intro a
        apply u.injective
        rw [hu.1]; simp
      · intro a
        simpa using (hu.2 (u⁻¹ a)).symm
  change P w → _
  suffices h : ∀ k : ℕ, ∀ v : Equiv.Perm (Fin n × Bool),
      v.support.card ≤ k → P v → v ∈ Subgroup.closure S from h _ w le_rfl
  intro k
  induction k with
  | zero =>
    intro v hv _
    rw [Equiv.Perm.support_eq_empty_iff.mp (Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hv))]
    exact Subgroup.one_mem _
  | succ k ih =>
    intro v hv pv
    by_cases h : v = 1
    · exact h.symm ▸ (Subgroup.one_mem (Subgroup.closure S))
    obtain ⟨a,ha⟩ := Finset.nonempty_iff_ne_empty.mpr (mt Equiv.Perm.support_eq_empty_iff.mp h)
    have ne := Equiv.Perm.mem_support.mp ha
    have fix : ∀ z, v z = z → v (r z) = r z := fun z hz => by rw [pv.1,hz]
    have off (z) (hz : v z = z) : z ≠ a ∧ z ≠ v a := by
      have za : z ≠ a := by rintro rfl; contradiction
      exact ⟨za, fun h' => za (v.injective (hz.trans h'))⟩
    have step : ∃ s ∈ S, s (v a) = a ∧ ∀ z, v z = z → s z = z := by
      by_cases same : a.1 = (v a).1
      · have eq : v a = r a := by
          have hh : ∀ b : Fin n × Bool, a.1 = b.1 → b ≠ a → b = r a := by
            rcases a with ⟨i,b⟩
            rintro ⟨j,c⟩
            cases b <;> cases c <;> simp [r] <;> grind
          exact hh _ same ne
        have hz : x a = 0 := by
          have he := pv.2 a
          rw [eq,hx] at he
          funext i
          have hi : -(x a i) = x a i := congrFun he i
          change x a i = 0
          omega
        refine ⟨Equiv.swap a (r a),Or.inl ⟨a,hz,rfl⟩,by rw [eq,Equiv.swap_apply_right],?_⟩
        intro z hz
        rw [← eq]
        exact Equiv.swap_apply_of_ne_of_ne (off z hz).1 (off z hz).2
      · refine ⟨Equiv.swap a (v a) * Equiv.swap (r a) (r (v a)),
          Or.inr ⟨a,v a,same,(pv.2 a).symm,rfl⟩,?_,?_⟩
        · have na : v a ≠ r a := fun e => same (by have ht := congrArg Prod.fst e.symm; exact ht)
          rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne na (rn _).symm, Equiv.swap_apply_right]
        · intro z hz
          have h1 := off z hz
          have h2 := off (r z) (fix z hz)
          have n1 : z ≠ r a := fun e => h2.1 (by rw [e,rr])
          have n2 : z ≠ r (v a) := fun e => h2.2 (by rw [e,rr])
          rw [Equiv.Perm.mul_apply,Equiv.swap_apply_of_ne_of_ne n1 n2,
            Equiv.swap_apply_of_ne_of_ne h1.1 h1.2]
    obtain ⟨s,hs,hsva,hsfix⟩ := step
    have lt : (s*v).support ⊂ v.support := by
      constructor
      · intro z hz
        rw [Equiv.Perm.mem_support] at hz ⊢
        exact fun e => hz (by rw [Equiv.Perm.mul_apply,e,hsfix z e])
      · intro sub
        exact Equiv.Perm.mem_support.mp (sub ha) hsva
    have hh := Finset.card_lt_card lt
    have p := ih (s*v) (by omega) (pm (ps _ hs) pv)
    simpa using (Subgroup.closure S).mul_mem
      ((Subgroup.closure S).inv_mem (Subgroup.subset_closure hs)) p

