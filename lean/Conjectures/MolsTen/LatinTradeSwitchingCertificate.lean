import Mathlib

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
theorem Conjectures.MolsTen.LatinTradeSwitchingCertificate : (∀ (n : ℕ) (A B D : Fin n → Fin n → Fin n)
  (S : Finset (Fin n × Fin n)),
  (∀ x ∉ S, B x.1 x.2 = A x.1 x.2) →
  (∀ i, (S.filter (fun x => x.1 = i)).val.map (fun x => B x.1 x.2)
        = (S.filter (fun x => x.1 = i)).val.map (fun x => A x.1 x.2)) →
  (∀ j, (S.filter (fun x => x.2 = j)).val.map (fun x => B x.1 x.2)
        = (S.filter (fun x => x.2 = j)).val.map (fun x => A x.1 x.2)) →
  (∃ φ : S → S, Function.Bijective φ ∧
    ∀ x : S, (B x.1.1 x.1.2, D x.1.1 x.1.2)
      = (A (φ x).1.1 (φ x).1.2, D (φ x).1.1 (φ x).1.2)) →
  (∀ i, Function.Bijective (A i)) →
  (∀ j, Function.Bijective (fun i => A i j)) →
  Function.Injective (fun x : Fin n × Fin n => (A x.1 x.2, D x.1 x.2)) →
  (∀ i, Function.Bijective (B i)) ∧
  (∀ j, Function.Bijective (fun i => B i j)) ∧
  Function.Injective (fun x : Fin n × Fin n => (B x.1 x.2, D x.1 x.2))) := by
  classical
  intro n A B D S h r c hp ar ac ad
  obtain ⟨φ,f,p⟩ := hp
  refine ⟨?_,?_,?_⟩
  · intro i
    apply Finite.surjective_iff_bijective.mp
    intro y
    obtain ⟨j,rfl⟩ := (ar i).2 y
    by_cases m : (i,j) ∈ S
    · have u : A i j ∈ (S.filter (fun x => x.1 = i)).val.map (fun x => A x.1 x.2) :=
        Multiset.mem_map.mpr ⟨(i,j),Finset.mem_filter.mpr ⟨m,rfl⟩,rfl⟩
      rw [← r i] at u
      obtain ⟨⟨a,b⟩,v,e⟩ := Multiset.mem_map.mp u
      have z : a = i := (Finset.mem_filter.mp v).2
      subst a
      exact ⟨b,e⟩
    · exact ⟨j,h _ m⟩
  · intro j
    apply Finite.surjective_iff_bijective.mp
    intro y
    obtain ⟨i,rfl⟩ := (ac j).2 y
    by_cases m : (i,j) ∈ S
    · have u : A i j ∈ (S.filter (fun x => x.2 = j)).val.map (fun x => A x.1 x.2) :=
        Multiset.mem_map.mpr ⟨(i,j),Finset.mem_filter.mpr ⟨m,rfl⟩,rfl⟩
      rw [← c j] at u
      obtain ⟨⟨a,b⟩,v,e⟩ := Multiset.mem_map.mp u
      have z : b = j := (Finset.mem_filter.mp v).2
      subst b
      exact ⟨a,e⟩
    · exact ⟨i,h _ m⟩
  · intro x y e
    change (B x.1 x.2, D x.1 x.2) = (B y.1 y.2, D y.1 y.2) at e
    by_cases u : x ∈ S
    · rw [p ⟨x,u⟩] at e
      by_cases v : y ∈ S
      · rw [p ⟨y,v⟩] at e
        exact congrArg Subtype.val (f.1 (Subtype.ext (ad e)))
      · rw [h y v] at e
        exact False.elim (v ((ad e) ▸ (φ ⟨x,u⟩).property))
    · rw [h x u] at e
      by_cases v : y ∈ S
      · rw [p ⟨y,v⟩] at e
        exact False.elim (u ((ad e.symm) ▸ (φ ⟨y,v⟩).property))
      · rw [h y v] at e
        exact ad e
