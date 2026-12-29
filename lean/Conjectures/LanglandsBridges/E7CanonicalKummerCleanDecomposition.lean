import Mathlib

theorem Conjectures.LanglandsBridges.E7CanonicalKummerCleanDecomposition : (by
  classical
  exact
    ∀ (E I Z : Type) [Field E] [CharZero E] [Fintype I] [DecidableEq I]
      (status : Z → I → Fin 3),
      let A := Finset I
      let onCell := fun (x : Z) (D : A) =>
        ∀ i, status x i = if i ∈ D then 1 else 2
      let inClosure := fun (x : Z) (D : A) =>
        ∀ i, i ∉ D → status x i = 2
      let V := fun n : ℕ => Fin n → E
      ∀ (X : Z → Type) (Y W : Z → A → Type)
        [∀ x, AddCommGroup (X x)] [∀ x, Module E (X x)]
        [∀ x D, AddCommGroup (Y x D)] [∀ x D, Module E (Y x D)]
        [∀ x D, AddCommGroup (W x D)] [∀ x D, Module E (W x D)]
        (res : ∀ x D, X x →ₗ[E] Y x D)
        (cmp : ∀ x D, W x D →ₗ[E] Y x D),
        (∀ x, (∃ i, status x i = 0) → Subsingleton (X x)) →
        (∀ x D, (¬ onCell x D) → Subsingleton (W x D)) →
        (∀ x D, (¬ inClosure x D) → Subsingleton (Y x D)) →
        (∀ x D, onCell x D →
          Function.Bijective (res x D) ∧ Function.Bijective (cmp x D)) →
        (∀ x D, inClosure x D → (¬ onCell x D) →
          ∃ (m : ℕ) (F : ℕ → Submodule E (Y x D)),
            F 0 = ⊥ ∧ F m = ⊤ ∧
            ∀ j : ℕ, j < m →
              ∃ (n : ℕ) (d : Module.End E (V n))
                (p : (V n × V n) →ₗ[E] Y x D),
                d.comp d = 0 ∧
                (∀ a b, p (d a, (-2 : E) • a - d b) ∈ F j) ∧
                (∀ y ∈ F (j+1), ∃ a b, d a = 0 ∧ (-2 : E) • a = d b ∧
                  y - p (a,b) ∈ F j)) →
        (∀ x D, Function.Bijective (cmp x D)) ∧
        (∀ x, Function.Bijective (fun v : X x => fun D : A => res x D v))) := by
  classical
  intro E I Z hE hchar hI hEq status A onCell inClosure V X Y W hX hMX hY hMY hW hMW res cmp hzero hWoff hYoff hon hfil
  have hoff (x : Z) (D : A) (hD : ¬ onCell x D) : Subsingleton (Y x D) := by
    by_cases hc : inClosure x D
    · rcases hfil x D hc hD with ⟨m,F,h0,hm,hF⟩
      have hstep (j : ℕ) (hj : j < m) : F (j+1) ≤ F j := by
        rcases hF j hj with ⟨n,d,p,_hd,hp,hy⟩
        intro y hy'
        rcases hy y hy' with ⟨a,b,_hda,hab,hyp⟩
        have hne : (-2 : E) ≠ 0 := by norm_num
        have hda' : d ((-2 : E)⁻¹ • b) = a := by
          rw [map_smul, ← hab, smul_smul, inv_mul_cancel₀ hne, one_smul]
        have hdb' : (-2 : E) • ((-2 : E)⁻¹ • b) - d 0 = b := by
          rw [map_zero,sub_zero,smul_smul,mul_inv_cancel₀ hne,one_smul]
        have hpab := hp ((-2 : E)⁻¹ • b) 0
        rw [hda',hdb'] at hpab
        have hz := (F j).add_mem hyp hpab
        rwa [sub_add_cancel] at hz
      have hle (j : ℕ) (hj : j ≤ m) : F j ≤ F 0 := by
        induction j with
        | zero => exact le_rfl
        | succ j ih => exact (hstep j (by omega)).trans (ih (by omega))
      have htop : (⊤ : Submodule E (Y x D)) ≤ ⊥ := by
        rw [← hm,← h0]
        exact hle m le_rfl
      have hz (v : Y x D) : v = 0 := htop (Submodule.mem_top)
      exact ⟨fun a b => (hz a).trans (hz b).symm⟩
    · exact hYoff x D hc
  refine ⟨?_,?_⟩
  · intro x D
    by_cases hD : onCell x D
    · exact (hon x D hD).2
    · let := hoff x D hD
      let := hWoff x D hD
      exact ⟨fun _ _ _ => Subsingleton.elim .., fun y => ⟨0,Subsingleton.elim ..⟩⟩
  · intro x
    by_cases hz : ∃ i, status x i = 0
    · let := hzero x hz
      have hnot (D : A) : ¬ onCell x D := by
        intro hD
        obtain ⟨i,hi⟩ := hz
        have he := hD i
        rw [hi] at he
        split at he <;> omega
      refine ⟨fun _ _ _ => Subsingleton.elim .., fun v => ⟨0,?_⟩⟩
      funext D
      let := hoff x D (hnot D)
      exact Subsingleton.elim ..
    · let D₀ : A := Finset.univ.filter (fun i => status x i = 1)
      have hD₀ : onCell x D₀ := by
        intro i
        change status x i = if i ∈ D₀ then 1 else 2
        have hs0 : status x i ≠ 0 := fun he => hz ⟨i,he⟩
        have hm : i ∈ D₀ ↔ status x i = 1 := by
          change i ∈ Finset.univ.filter (fun j => status x j = 1) ↔ _
          simp only [Finset.mem_filter,Finset.mem_univ,true_and]
        by_cases hs1 : status x i = 1
        · rw [if_pos (hm.mpr hs1),hs1]
        · rw [if_neg (fun he => hs1 (hm.mp he))]
          omega
      have huniq (D : A) (hD : onCell x D) : D = D₀ := by
        ext i
        have ha := hD i
        have hb := hD₀ i
        change status x i = (if i ∈ D then 1 else 2) at ha
        change status x i = (if i ∈ D₀ then 1 else 2) at hb
        by_cases ha' : i ∈ D <;> by_cases hb' : i ∈ D₀ <;> simp_all
      have hb := (hon x D₀ hD₀).1
      refine ⟨?_,?_⟩
      · intro a b he
        apply hb.1
        exact congrFun he D₀
      · intro v
        obtain ⟨a,ha⟩ := hb.2 (v D₀)
        refine ⟨a,?_⟩
        funext D
        by_cases hd : D = D₀
        · subst D
          exact ha
        · let := hoff x D fun h => hd (huniq D h)
          exact Subsingleton.elim ..
