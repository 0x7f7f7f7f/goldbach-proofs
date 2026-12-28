import Mathlib
import Conjectures.OddPerfect.ZelinskyZ12Tail353Part929Group4.Intervals

theorem Conjectures.OddPerfect.ZelinskyZ12Tail353Part929Group4 : (∀ y u v : ℕ, ((85302649 ≤ y ∧ y < 85775544) ∨ (84442361 ≤ y ∧ y < 84523770) ∨ (84665573 ≤ y ∧ y < 84821438) ∨ (83712759 ≤ y ∧ y < 83741042) ∨ (84061021 ≤ y ∧ y < 84156406) ∨ (83636155 ≤ y ∧ y < 83639652) ∨ (86716655 ≤ y ∧ y < 86899236) ∨ (83632019 ≤ y ∧ y < 83634590)) → y < u → u < v → y.Prime → u.Prime → v.Prime →
 Nat.gcd 83623935 (y-1) ∣ 3 → 83623935*y*u*v ≠ 83623936*(y-1)*(u-1)*(v-1)+3) := by
  intro y u v r hyu huv py pu pv hg
  rcases r with ⟨hl,hh⟩ | ⟨hl,hh⟩ | ⟨hl,hh⟩ | ⟨hl,hh⟩ | ⟨hl,hh⟩ | ⟨hl,hh⟩ | ⟨hl,hh⟩ | ⟨hl,hh⟩
  · exact Conjectures.OddPerfect.ZelinskyZ12Tail353Part929Group1.Z12Summit.exclude Conjectures.OddPerfect.ZelinskyZ12Tail353Part929Group4.case1 hl hh (by omega) py pu pv hyu huv hg
  · exact Conjectures.OddPerfect.ZelinskyZ12Tail353Part929Group1.Z12Summit.exclude Conjectures.OddPerfect.ZelinskyZ12Tail353Part929Group4.case3 hl hh (by omega) py pu pv hyu huv hg
  · exact Conjectures.OddPerfect.ZelinskyZ12Tail353Part929Group1.Z12Summit.exclude Conjectures.OddPerfect.ZelinskyZ12Tail353Part929Group4.case4 hl hh (by omega) py pu pv hyu huv hg
  · exact Conjectures.OddPerfect.ZelinskyZ12Tail353Part929Group1.Z12Summit.exclude Conjectures.OddPerfect.ZelinskyZ12Tail353Part929Group4.case5 hl hh (by omega) py pu pv hyu huv hg
  · exact Conjectures.OddPerfect.ZelinskyZ12Tail353Part929Group1.Z12Summit.exclude Conjectures.OddPerfect.ZelinskyZ12Tail353Part929Group4.case6 hl hh (by omega) py pu pv hyu huv hg
  · exact Conjectures.OddPerfect.ZelinskyZ12Tail353Part929Group1.Z12Summit.exclude Conjectures.OddPerfect.ZelinskyZ12Tail353Part929Group4.case8 hl hh (by omega) py pu pv hyu huv hg
  · exact Conjectures.OddPerfect.ZelinskyZ12Tail353Part929Group1.Z12Summit.exclude Conjectures.OddPerfect.ZelinskyZ12Tail353Part929Group4.case9 hl hh (by omega) py pu pv hyu huv hg
  · exact Conjectures.OddPerfect.ZelinskyZ12Tail353Part929Group1.Z12Summit.exclude Conjectures.OddPerfect.ZelinskyZ12Tail353Part929Group4.case10 hl hh (by omega) py pu pv hyu huv hg
