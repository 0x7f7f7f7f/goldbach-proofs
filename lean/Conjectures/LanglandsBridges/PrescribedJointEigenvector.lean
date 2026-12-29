import Mathlib

theorem Conjectures.LanglandsBridges.PrescribedJointEigenvector : (by
  classical
  exact
    ∀ (K V I : Type) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      (A : I → Module.End K V) (c : I → K) (φ : V →ₗ[K] K),
      (∀ i j, Function.Commute (A i) (A j)) →
      φ ≠ 0 →
      (∀ i x, φ (A i x) = c i * φ x) →
      let E := fun (i : I) (x : V) => A i x = c i • x
      (∃ x : V, x ≠ 0 ∧ ∀ i, E i x) ∧
      ∃ J : Finset I, J.card < Module.finrank K V ∧
        ∀ x : V, ((∀ i ∈ J, E i x) ↔ ∀ i, E i x)) := by
  classical
  intro K V I _ _ _ _ A c φ hcomm hφ he
  let B : I → Module.End K V := fun i => A i - c i • (1 : Module.End K V)
  have applyB (i : I) (v : V) : B i v = A i v - c i • v := by simp [B]
  have comm (i j : I) : Commute (B i) (B j) := by
    apply LinearMap.ext
    intro x
    simp only [mul_apply_eq_comp,applyB,map_sub,map_smul,smul_sub]
    rw [hcomm i j x,smul_comm (c i) (c j)]
    abel
  let stable (S : Submodule K V) := ∀ i : I, ∀ x ∈ S, B i x ∈ S
  let P (n : ℕ) := ∃ S : Submodule K V, stable S ∧ (∃ x ∈ S, φ x ≠ 0) ∧ Module.finrank K S = n
  have pex : ∃ n, P n := by
    obtain ⟨x,hx⟩ : ∃ x, φ x ≠ 0 := by
      by_contra! h;exact hφ (LinearMap.ext h)
    exact ⟨_,⊤,fun _ _ _ => trivial,⟨x,trivial,hx⟩,rfl⟩
  obtain ⟨S,hS,⟨x,hx,hφx⟩,hd⟩ := Nat.find_spec pex
  have nil (i : I) : ∃ n : ℕ, ∀ y ∈ S, (B i ^ n) y = 0 := by
    let R (n : ℕ) := S.map (B i ^ n)
    have rex : ∃ d, ∃ n : ℕ, Module.finrank K (R n) = d := ⟨_,0,rfl⟩
    obtain ⟨n,hn⟩ := Nat.find_spec rex
    have eq : R (n+1) = R n := by
      apply Submodule.eq_of_le_of_finrank_le
      · rintro y ⟨z,hz,rfl⟩
        exact ⟨B i z,hS i z hz, by simp [pow_succ]⟩
      · rw [hn]
        exact Nat.find_min' rex ⟨n+1,rfl⟩
    have hy : (B i ^ n) x ∈ R n := ⟨x,hx,rfl⟩
    rw [← eq] at hy
    obtain ⟨z,hz,hz'⟩ := hy
    rw [pow_succ,mul_apply_eq_comp] at hz'
    let U := S ⊓ LinearMap.ker (B i ^ n)
    have su : stable U := by
      intro j y hy
      refine ⟨hS j y hy.1,?_⟩
      have hz0 : (B i ^ n) y = 0 := hy.2
      change (B i ^ n) (B j y) = 0
      rw [← mul_apply_eq_comp,((comm i j).pow_left n).eq,mul_apply_eq_comp,hz0,map_zero]
    have huu : x - B i z ∈ U :=
      ⟨S.sub_mem hx (hS i z hz),LinearMap.mem_ker.mpr (by rw [map_sub,hz',sub_self])⟩
    have ne : φ (x - B i z) ≠ 0 := by
      simpa [applyB,he] using hφx
    have e : U = S := Submodule.eq_of_le_of_finrank_le inf_le_left (by
      rw [hd]; exact Nat.find_min' pex ⟨U,su,⟨_,huu,ne⟩,rfl⟩)
    exact ⟨n,fun y hy => (show y ∈ U from e.symm ▸ hy).2⟩
  let R (J : Finset I) : Submodule K V :=
    ⨅ i ∈ J, LinearMap.ker (B i)
  have mem (J : Finset I) (y : V) : y ∈ R J ↔ ∀ i ∈ J, B i y = 0 := by
    simp [R,Submodule.mem_iInf]
  let Q (d : ℕ) := ∃ J : Finset I, Module.finrank K (R J) = d ∧
    J.card + d ≤ Module.finrank K V ∧ ∃ y ∈ S, y ∈ R J ∧ y ≠ 0
  have qex : ∃ d, Q d := by
    refine ⟨_,∅,rfl,?_,x,hx,(mem _ _).mpr (by simp),?_⟩
    · simpa using (R ∅).finrank_le
    · rintro rfl; simp at hφx
  obtain ⟨J,hJ,hbound,y,hy,yJ,yne⟩ := Nat.find_spec qex
  have allJ (t : V) (ht : t ∈ R J) (i : I) : B i t = 0 := by
    by_contra bad
    have sub : R (insert i J) < R J := by
      refine lt_of_le_not_ge (fun u hu => (mem _ _).mpr fun j hj =>
        (mem _ _).mp hu j (Finset.mem_insert_of_mem hj)) ?_
      intro h;exact bad ((mem _ _).mp (h ht) i (Finset.mem_insert_self _ _))
    have lt := Submodule.finrank_lt_finrank_of_lt sub
    obtain ⟨n,hn⟩ := nil i
    have ex : ∃ m : ℕ, (B i ^ m) y = 0 := ⟨n,hn y hy⟩
    have pd : 0 < Nat.find ex := by
      by_contra! f
      have u := Nat.find_spec ex
      rw [Nat.eq_zero_of_le_zero f,pow_zero,one_apply_eq_self] at u; exact yne u
    let m := Nat.find ex - 1
    have eqm : Nat.find ex = m+1 := by unfold m;omega
    have z := Nat.find_spec ex
    rw [eqm,pow_succ',mul_apply_eq_comp] at z
    have aux (k : ℕ) : (B i ^ k) y ∈ S := by
      induction k with
      | zero => simpa
      | succ k ih => rw [pow_succ',mul_apply_eq_comp];exact hS i _ ih
    apply (not_le_of_gt (show Module.finrank K (R (insert i J)) < Nat.find qex by omega))
    apply Nat.find_min' qex
    refine ⟨insert i J,rfl,?_,_,aux m,(mem _ _).mpr ?_,?_⟩
    · have := Finset.card_insert_le i J;omega
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact z
      rw [← mul_apply_eq_comp,((comm j i).pow_right m).eq,mul_apply_eq_comp,(mem _ _).mp yJ _ hj,map_zero]
    · exact Nat.find_min ex (show m < Nat.find ex by omega)
  have hpos : 0 < Module.finrank K (R J) := by
    have : Nontrivial (R J) := ⟨⟨⟨y,yJ⟩,0,fun h => yne (congrArg Subtype.val h)⟩⟩
    exact Module.finrank_pos
  have conv (i : I) (u : V) : B i u = 0 ↔ A i u = c i • u := by rw [applyB,sub_eq_zero]
  exact ⟨⟨y,yne,fun i => (conv i y).mp (allJ y yJ i)⟩,
    J,by omega,fun u => ⟨fun h i => (conv i u).mp (allJ u ((mem J u).mpr fun j hj => (conv j u).mpr (h j hj)) i), fun h i _ => h i⟩⟩
