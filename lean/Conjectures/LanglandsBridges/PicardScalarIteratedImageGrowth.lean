import Mathlib

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem Conjectures.LanglandsBridges.PicardScalarIteratedImageGrowth : (by
  classical
  exact
    ∀ (E : Type) [Field E] [CharZero E] (w b h : ℕ)
      (d c : ℕ → ℕ),
      let V := fun n : ℕ => Fin (d n) → E
      let U := fun n : ℕ => Fin (c n) → E
      let B := Fin b → E
      let e := fun j : Fin b => fun i : Fin b => if i = j then (1 : E) else 0
      let I := fun n : ℕ => {s : Finset (Fin b) // s.card = n}
      ∀ (D : ∀ n, U n →ₗ[E] V n)
        (L : ∀ n, B → V n →ₗ[E] V (n+1))
        (M : ∀ n, B → U n →ₗ[E] U (n+1))
        (t : ∀ n, Fin h × I n → V n),
        let S := fun n => LinearMap.range (D n)
        let nextSpan := fun n (P : Submodule E (V n)) =>
          ⨆ z : B, P.map (L n z)
        let words := fun (n l : ℕ) (P : ∀ j, Submodule E (V j)) =>
          P n = S n ∧ ∀ j, (n ≤ j → j < n + l → P (j+1) = nextSpan j (P j))
        0 < w → 248*w ≤ b →
        (∀ n z, (30*w < n → n < b → ∀ x, L n z (D n x) = D (n+1) (M n z x))) →
        (∀ n, (30*w < n → n ≤ b →
          LinearIndependent E (t n) ∧ ∀ x, t n x ∈ S n)) →
        (∀ n (a : Fin h) (x : I n) (j : Fin b) (y : I (n+1)),
          (30*w < n → n < b → j ∉ x.val → y.val = insert j x.val →
            L n (e j) (t n (a,x)) =
              ((-1 : E)^((x.val.filter (fun i => j < i)).card)) • t (n+1) (a,y))) →
        (∀ n, (30*w < n → n < b → nextSpan n (S n) ≤ S (n+1))) ∧
        ∀ n l : ℕ, (30*w < n → 1 ≤ l → n+l ≤ b →
          (∃ P, words n l P) ∧
          ∀ P, (words n l P →
            (∀ j, (n ≤ j → j ≤ n+l →
              P j ≤ S j ∧ Submodule.span E (Set.range (t j)) ≤ P j ∧
              h * Nat.choose b j ≤ Module.finrank E ↥(P j))) ∧
            h * Nat.choose b (n+l) ≤ Module.finrank E ↥(P (n+l))))) := by
  classical
  intro E field ce w b h d c V U B e I D L M t S ns words hw hwb hL ht rule
  have sub (n : ℕ) (hn : 30*w < n) (hnb : n < b) : ns n (S n) ≤ S (n+1) := by
    apply iSup_le
    intro z
    rintro y ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨M n z x,(hL n z hn hnb x).symm⟩
  refine ⟨sub,?_⟩
  intro n l hn hl hnb
  constructor
  · let P : ∀ j, Submodule E (V j) := Nat.rec (motive := fun j => Submodule E (V j))
      (S 0) (fun j Q => if j < n then S (j+1) else ns j Q)
    refine ⟨P,?_,?_⟩
    · have hp (j : ℕ) (hj : j ≤ n) : P j = S j := by
        cases j with
        | zero => rfl
        | succ j =>
          change (if j < n then S (j+1) else ns j (P j)) = _
          rw [if_pos (by omega)]
      exact hp n le_rfl
    · intro j hj _
      change (if j < n then S (j+1) else ns j (P j)) = _
      rw [if_neg (by omega)]
  intro P hp
  have all (j : ℕ) (hj : n ≤ j) (uj : j ≤ n+l) :
      P j ≤ S j ∧ ∀ x, t j x ∈ P j := by
    induction j, hj using Nat.le_induction with
    | base =>
      rw [hp.1]
      exact ⟨le_rfl,(ht n hn (by omega)).2⟩
    | succ i hi ih =>
      obtain ⟨hs,ha⟩ := ih (by omega)
      rw [hp.2 i hi (by omega)]
      constructor
      · apply le_trans _ (sub i (by omega) (by omega))
        apply iSup_le
        intro z
        exact le_trans (Submodule.map_mono hs) (le_iSup (fun z => (S i).map (L i z)) z)
      · rintro ⟨a,y⟩
        obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < y.val.card by rw [y.property];omega)
        let x : I i := ⟨y.val.erase j,by rw [Finset.card_erase_of_mem hj,y.property];rfl⟩
        have h1 := rule i a x j y (by omega) (by omega) (Finset.notMem_erase _ _) (Finset.insert_erase hj).symm
        have h2 : L i (e j) (t i (a,x)) ∈ ns i (P i) :=
          (le_iSup (fun z => (P i).map (L i z)) (e j) : (P i).map (L i (e j)) ≤ ns i (P i))
            (Submodule.mem_map_of_mem (ha (a,x)))
        rw [h1] at h2
        exact (Submodule.smul_mem_iff _ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))).mp h2
  have dim (j : ℕ) (hj : n ≤ j) (uj : j ≤ n+l) :
      h * Nat.choose b j ≤ Module.finrank E ↥(P j) := by
    let v : Fin h × I j → ↥(P j) := fun x => ⟨t j x,(all j hj uj).2 x⟩
    have hv : LinearIndependent E v :=
      LinearIndependent.of_comp (P j).subtype (ht j (by omega) (by omega)).1
    simpa [I, Fintype.card_prod,Fintype.card_finset_len] using hv.fintype_card_le_finrank
  refine ⟨?_,dim _ (by omega) le_rfl⟩
  intro j hj uj
  refine ⟨(all j hj uj).1, Submodule.span_le.mpr ?_,dim _ hj uj⟩
  rintro _ ⟨x,rfl⟩
  exact (all j hj uj).2 x
