import Mathlib

theorem Conjectures.Goldbach.TmOddSumLegInjectivity : (by
  classical
  exact (
    ∀ (X : Type) (f : X → Option X) (C : ℕ → ℕ → X) (H : ℕ → X),
      let run := fun (x : X) (t : ℕ) =>
        Nat.rec (motive := fun _ => Option X) (some x)
          (fun _ z => z.bind f) t
      let reach := fun x y : X => ∃ t : ℕ, 0 < t ∧ run x t = some y
      let dest := fun p q : ℕ =>
        if Nat.Prime p ∧ Nat.Prime q then C (p + q) 2 else C (p - 1) (q + 1)
      (∀ p q r s : ℕ, 1 ≤ p → 2 ≤ q → 1 ≤ r → 2 ≤ s →
        C p q = C r s → p = r ∧ q = s) →
      (∀ p q : ℕ, 2 ≤ p → 2 ≤ q → reach (C p q) (dest p q)) →
      (∀ q : ℕ, 2 ≤ q → reach (C 1 q) (H (q + 1))) →
      (∀ j : ℕ, f (H j) = none) →
      ∀ S : ℕ, 9 ≤ S → S % 2 = 1 →
        let inside := fun (p t : ℕ) (x : X) =>
          2 ≤ p ∧ p + 3 ≤ S ∧ run (C p (S - p)) t = some x ∧
            ∀ j : ℕ, j ≤ t → run (C p (S - p)) j ≠ some (dest p (S - p))
        ∀ (p r t u : ℕ) (x : X), inside p t x → inside r u x → p = r ∧ t = u
  )) := by
  classical
  intro X f C H run reach dest _ hstep hfinish hnone S hS hodd inside
  have shift {x y : X} {t u : ℕ} (h : run x t = run y u) (j : ℕ) :
      run x (t+j) = run y (u+j) := by
    induction j with
    | zero => exact h
    | succ j ih =>
      change (run x (t+j)).bind f = (run y (u+j)).bind f
      rw [ih]
  have comp {x y : X} {t : ℕ} (h : run x t = some y) (j : ℕ) :
      run x (t+j) = run y j := by
    simpa only [Nat.zero_add] using shift (y := y) (u := 0) h j
  have down (m : ℕ) (ho : m % 2 = 1) (i : ℕ) (hi : 3 ≤ i) (hi' : i+3 ≤ m) :
      dest i (m-i) = C (i-1) (m-(i-1)) := by
    have hn : ¬ (i.Prime ∧ (m-i).Prime) := by
      rintro ⟨a,b⟩
      have := a.eq_two_or_odd
      have := b.eq_two_or_odd
      omega
    dsimp [dest]
    rw [ite_eq_right hn, show m-i+1 = m-(i-1) by omega]
  have walk (m : ℕ) (ho : m % 2 = 1) (r : ℕ) (hr : 2 ≤ r)
      (p : ℕ) (h : r ≤ p) (hle : p+3 ≤ m) :
      ∃ j : ℕ, run (C p (m-p)) j = some (C r (m-r)) := by
    induction p, h using Nat.le_induction with
    | base => exact ⟨0,rfl⟩
    | succ p h ih =>
      obtain ⟨j,hj⟩ := ih (by omega)
      obtain ⟨t,_,ht⟩ := hstep (p+1) (m-(p+1)) (by omega) (by omega)
      rw [down m ho _ (by omega) hle, Nat.add_sub_cancel] at ht
      exact ⟨t+j, (comp ht j).trans hj⟩
  let stops := fun x => ∃ t : ℕ, run x t = none
  have back {x y : X} {t : ℕ} (h : run x t = some y) (hs : stops y) : stops x := by
    obtain ⟨j,hj⟩ := hs
    exact ⟨t+j,(comp h j).trans hj⟩
  have stepBack (p q : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q)
      (h : stops (dest p q)) : stops (C p q) := by
    obtain ⟨t,_,ht⟩ := hstep p q hp hq
    exact back ht h
  have finalLeg (q : ℕ) (hq : 2 ≤ q) (hn : ¬q.Prime) : stops (C 2 q) := by
    apply stepBack 2 q le_rfl hq
    simp only [dest, hn, and_false, ite_false, Nat.reduceSub]
    obtain ⟨t,_,ht⟩ := hfinish (q+1) (by omega)
    exact back ht ⟨1,hnone _⟩
  have endRow (m : ℕ) (hm : 7 ≤ m) (ho : m % 2 = 1) (hn : ¬m.Prime) :
      stops (C m 2) := by
    apply stepBack m 2 (by omega) le_rfl
    simp only [dest, hn, false_and, ite_false]
    obtain ⟨t,ht⟩ := walk (m+2) (by omega) 2 le_rfl (m-1) (by omega) (by omega)
    rw [show m+2-(m-1) = 3 by omega, Nat.add_sub_cancel] at ht
    exact back ht (finalLeg m (by omega) hn)
  have hstop : stops (C 2 (S-2)) := by
    by_cases h : (S-2).Prime
    · apply stepBack 2 _ le_rfl (by omega)
      simp only [dest, Nat.prime_two, h, and_self, ite_true, show 2+(S-2) = S by omega]
      by_cases hs : S.Prime
      · apply stepBack S 2 (by omega) le_rfl
        simp only [dest, hs, Nat.prime_two, and_self, ite_true]
        apply endRow _ (by omega) (by omega)
        intro hp
        have h₁ : ¬ 3 ∣ S-2 := fun h' => by
          have := h.eq_one_or_self_of_dvd 3 h'
          omega
        have h₂ : ¬ 3 ∣ S := fun h' => by
          have := hs.eq_one_or_self_of_dvd 3 h'
          omega
        have h₃ : ¬ 3 ∣ S+2 := fun h' => by
          have := hp.eq_one_or_self_of_dvd 3 h'
          omega
        have hmod : S % 3 < 3 := Nat.mod_lt S (by decide)
        interval_cases hu : S % 3 <;> omega
      · exact endRow S (by omega) hodd hs
    · exact finalLeg _ (by omega) h
  have no_revisit {y x : X} (hs : stops y) {t u : ℕ}
      (ht : run y t = some x) (hu : run y u = some x) : t = u := by
    have less {i j : ℕ} (hi : run y i = some x) (hj : run y j = some x)
        (hij : i < j) : False := by
      have hd : ∃ d : ℕ, run y (j+d) = none := by
        obtain ⟨m,hm⟩ := hs
        refine ⟨m, ?_⟩
        rw [Nat.add_comm]
        clear hi hj hij
        induction j with
        | zero => exact hm
        | succ j ih =>
          change (run y (m+j)).bind f = none
          rw [ih]
          rfl
      let d := Nat.find hd
      have hz : run y (j+d) = none := Nat.find_spec hd
      have he : run y (i+d) = none := (shift (hi.trans hj.symm) d).trans hz
      have hle : j ≤ i+d := by
        by_contra! hlt
        have hnone' (r : ℕ) : run y (i+d+r) = none := by
          induction r with
          | zero => exact he
          | succ r ih =>
            change (run y (i+d+r)).bind f = none
            rw [ih]
            rfl
        have hh := hnone' (j-(i+d))
        rw [show i+d+(j-(i+d))=j by omega,hj] at hh
        contradiction
      have hh : run y (j+(i+d-j)) = none := by
        rw [show j+(i+d-j)=i+d by omega,he]
      have : d ≤ i+d-j := Nat.find_min' hd hh
      omega
    exact le_antisymm (le_of_not_gt (less hu ht)) (le_of_not_gt (less ht hu))
  have ordered (p r t u : ℕ) (x : X) (a : inside p t x) (b : inside r u x) :
      p ≤ r := by
    by_contra! h
    obtain ⟨hp,hl,ht,hn⟩ := a
    obtain ⟨hr,_,hu,_⟩ := b
    obtain ⟨j,hj⟩ := walk S hodd 2 le_rfl p hp hl
    have stop := back hj hstop
    obtain ⟨v,_,hv⟩ := hstep p (S-p) hp (by omega)
    have htv : t < v := lt_of_not_ge (fun h' => hn v h' hv)
    rw [down S hodd p (by omega) hl] at hv
    obtain ⟨k,hk⟩ := walk S hodd r hr (p-1) (by omega) (by omega)
    have eq := no_revisit stop ht (((comp ((comp hv k).trans hk) u)).trans hu)
    omega
  intro p r t u x hp hr
  have eq := le_antisymm (ordered _ _ _ _ _ hp hr) (ordered _ _ _ _ _ hr hp)
  subst r
  obtain ⟨j,hj⟩ := walk S hodd 2 le_rfl p hp.1 hp.2.1
  exact ⟨rfl,no_revisit (back hj hstop) hp.2.2.1 hr.2.2.1⟩
