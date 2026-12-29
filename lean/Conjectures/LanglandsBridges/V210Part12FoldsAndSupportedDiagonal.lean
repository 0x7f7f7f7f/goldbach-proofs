import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Data.Fintype.Basic

private theorem fold_diag {m : ℕ} {Y : Type} (x : Fin (m+1) → Y) :
    (∀ i : Fin m, ∃ j : Fin (m+1), j < i.succ ∧ x i.succ = x j) ↔
      ∀ j, x j = x 0 := by
  constructor
  · intro h
    have aux (b : ℕ) : ∀ j : Fin (m+1), j.val < b → x j = x 0 := by
      induction b with
      | zero => exact fun j hj => (Nat.not_lt_zero _ hj).elim
      | succ b ih =>
        intro j
        refine Fin.cases ?_ ?_ j
        · exact fun _ => rfl
        · intro i hi
          obtain ⟨a, ha, he⟩ := h i
          exact he.trans (ih a (Nat.lt_of_lt_of_le ha (Nat.le_of_lt_succ hi)))
    exact fun j => aux (m+1) j j.isLt
  · exact fun h i => ⟨0, Nat.succ_pos i.val, h _⟩

private theorem fold_prod {I k V : Type} [Field k] [AddCommGroup V] [Module k V]
    (P : I → Module.End k V) (hp : ∀ i, P i * P i = P i)
    (hc : ∀ i j, P i * P j = P j * P i) (l : List I) :
    let Q := (l.map fun i => (1 : Module.End k V) - P i).prod
    (∀ i ∈ l, ∀ x, P i (Q x) = 0) ∧
      (∀ x, (∀ i ∈ l, P i x = 0) → Q x = x) := by
  induction l with
  | nil =>
    simp
  | cons a l ih =>
    let R := (l.map fun i => (1 : Module.End k V) - P i).prod
    have hstep (x : V) :
        ((List.map (fun i => (1 : Module.End k V) - P i) (a :: l)).prod) x =
          R x - P a (R x) := by
      rw [List.map_cons, List.prod_cons]
      rfl
    constructor
    · intro i hi x
      rw [hstep, map_sub]
      rcases List.mem_cons.mp hi with hia | hi
      · subst i
        have e : P a (P a (R x)) = P a (R x) :=
          DFunLike.congr_fun (hp a) (R x)
        rw [e, sub_self]
      · have e : P i (P a (R x)) = P a (P i (R x)) :=
          DFunLike.congr_fun (hc i a) (R x)
        have z : P i (R x) = 0 := ih.1 i hi x
        rw [e, z, map_zero, sub_self]
    · intro x hx
      have e : R x = x := ih.2 x (fun i hi => hx i (List.mem_cons_of_mem a hi))
      rw [hstep, e, hx a (List.mem_cons.mpr (Or.inl rfl)), sub_zero]
set_option maxHeartbeats 1200000 in

theorem Conjectures.LanglandsBridges.V210Part12FoldsAndSupportedDiagonal : (by
  classical
  exact
    ∀ (m : ℕ) (Y : Type),
      (∀ x : Fin (m+1) → Y,
        ((∀ i : Fin m, ∃ j : Fin (m+1), j < i.succ ∧ x i.succ = x j) ↔
          ∀ j, x j = x 0)) ∧
      ∀ (k V : Type) [Field k] [AddCommGroup V] [Module k V],
        let I := Fin m
        let S := Finset I
        let Chart := I → Bool
        let fold := fun (i : I) (a : Chart) (j : I) => if j = i then false else a j
        ∀ (pull : (Chart → Chart) → Module.End k V)
          (K : S → Type) [∀ A, AddCommGroup (K A)] [∀ A, Module k (K A)]
          (ext : ∀ A, K A →ₗ[k] V)
          (M H N : S → I → Type)
          [∀ A i, AddCommGroup (M A i)] [∀ A i, Module k (M A i)]
          [∀ A i, AddCommGroup (H A i)] [∀ A i, Module k (H A i)]
          [∀ A i, AddCommGroup (N A i)] [∀ A i, Module k (N A i)],
          let P := fun i => pull (fold i)
          (∀ i j, pull (fold i ∘ fold j) = P j * P i) →
          Function.Bijective (ext ∅) →
          (∀ A i, i ∉ A →
            ∃ (j : K (insert i A) →ₗ[k] K A)
              (r : K A →ₗ[k] M A i) (s : M A i →ₗ[k] K A)
              (u : H A i →ₗ[k] N A i) (v : N A i →ₗ[k] H A i)
              (d : N A i →ₗ[k] K (insert i A)),
              Function.RightInverse s r ∧ Function.RightInverse v u ∧
              Function.Exact u d ∧ Function.Exact d j ∧ Function.Exact j r ∧
              ext (insert i A) = (ext A).comp j ∧
              ∀ a, P i (ext A a) = ext A (s (r a))) →
          (∀ i, P i * P i = P i) ∧
          (∀ i j, P i * P j = P j * P i) ∧
          (∀ A, Function.Injective (ext A) ∧
            ∀ x : V, x ∈ LinearMap.range (ext A) ↔ ∀ i ∈ A, P i x = 0) ∧
          ∀ l : List I, l.toFinset = Finset.univ →
            let Q := (l.map fun i => (1 : Module.End k V) - P i).prod
            Q * Q = Q ∧
            ∃ ret : V →ₗ[k] K Finset.univ,
              ret.comp (ext Finset.univ) = LinearMap.id ∧
              (ext Finset.univ).comp ret = Q) := by
  intro m Y
  refine ⟨fold_diag, ?_⟩
  intro k V _ _ _ I S Chart fold pull K _ _ ext M H N _ _ _ _ _ _ P
    hpull hzero hstep
  have hp (i : I) : P i * P i = P i := by
    have e : fold i ∘ fold i = fold i := by
      funext a j
      by_cases h : j = i <;> simp [fold, h]
    exact (hpull i i).symm.trans (congrArg pull e)
  have hc (i j : I) : P i * P j = P j * P i := by
    have e : fold j ∘ fold i = fold i ∘ fold j := by
      funext a b
      by_cases hi : b = i <;> by_cases hj : b = j <;> simp [fold, hi, hj]
    rw [← hpull, ← hpull, e]
  have hr (A : S) : Function.Injective (ext A) ∧
      ∀ x : V, x ∈ LinearMap.range (ext A) ↔ ∀ i ∈ A, P i x = 0 := by
    induction A using Finset.induction_on with
    | empty =>
      refine ⟨hzero.1, fun x => ⟨?_, fun _ => hzero.2 x⟩⟩
      exact fun _ i hi => (Finset.notMem_empty i hi).elim
    | @insert i A hi ih =>
      obtain ⟨j, r, s, u, v, d, hs, hv, hud, hdj, hjr, hext, hproj⟩ := hstep A i hi
      have hj : Function.Injective j := by
        apply (LinearMap.injective_iff_eq_zero_of_exact hdj).mpr
        apply LinearMap.ext
        intro y
        exact (hud y).mpr ⟨v y, hv y⟩
      rw [hext]
      refine ⟨ih.1.comp hj, ?_⟩
      intro x
      constructor
      · rintro ⟨b, rfl⟩ t ht
        change P t (ext A (j b)) = 0
        rcases Finset.mem_insert.mp ht with hti | ht
        · subst t
          have hz : r (j b) = 0 := (hjr _).mpr ⟨b, rfl⟩
          rw [hproj, hz, map_zero, map_zero]
        · exact (ih.2 _).mp ⟨j b, rfl⟩ t ht
      · intro hx
        obtain ⟨a, ha⟩ := (ih.2 x).mpr (fun t ht => hx t (Finset.mem_insert_of_mem ht))
        have hz := hx i (Finset.mem_insert_self i A)
        rw [← ha, hproj] at hz
        have hsa : s (r a) = 0 := ih.1 (hz.trans (map_zero (ext A)).symm)
        have hra : r a = 0 := by
          calc
            r a = r (s (r a)) := (hs (r a)).symm
            _ = 0 := by rw [hsa, map_zero]
        obtain ⟨b, hb⟩ := (hjr a).mp hra
        exact ⟨b, (congrArg (ext A) hb).trans ha⟩
  refine ⟨hp, hc, hr, ?_⟩
  intro l hl Q
  obtain ⟨hinj, hrange⟩ := hr Finset.univ
  obtain ⟨hz, hfix⟩ := fold_prod P hp hc l
  have hQ (x : V) : Q x ∈ LinearMap.range (ext Finset.univ) := by
    apply (hrange _).mpr
    intro i hi
    exact hz i (List.mem_toFinset.mp (hl.symm ▸ hi)) x
  have hQfix (x : V) (hx : x ∈ LinearMap.range (ext Finset.univ)) : Q x = x :=
    hfix x (fun i _ => (hrange x).mp hx i (Finset.mem_univ i))
  constructor
  · exact LinearMap.ext (fun x => hQfix (Q x) (hQ x))
  · let ret := LinearMap.codRestrictOfInjective Q (ext Finset.univ) hinj hQ
    have he : (ext Finset.univ).comp ret = Q :=
      LinearMap.codRestrictOfInjective_comp Q (ext Finset.univ) hinj hQ
    refine ⟨ret, ?_, he⟩
    apply LinearMap.ext
    intro a
    apply hinj
    exact (DFunLike.congr_fun he (ext Finset.univ a)).trans
      (hQfix _ ⟨a, rfl⟩)
