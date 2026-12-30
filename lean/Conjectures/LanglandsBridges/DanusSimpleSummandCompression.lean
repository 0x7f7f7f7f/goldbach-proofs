import Mathlib

theorem Conjectures.LanglandsBridges.DanusSimpleSummandCompression : (by
  classical
  exact
    ∀ (R B V : Type) [Ring R] [AddCommGroup B] [Module R B]
      [AddCommGroup V] [Module R V] [IsSimpleModule R V] (n : ℕ)
      (D : Submodule R (Fin n → B)) (q : D →ₗ[R] V),
      Function.Surjective q →
      ∃ (i : Fin n) (U : Submodule R B) (p : U →ₗ[R] V),
        Function.Surjective p ∧
        (U : Set B) = {b | ∃ x : D, x.val i = b ∧ ∀ j, i < j → x.val j = 0} ∧
        ∀ (x : D), (∀ j, i < j → x.val j = 0) →
          ∀ y : U, y.val = x.val i → p y = q x) := by
  classical
  intro R B V _ _ _ _ _ _ n D q hs
  letI := IsSimpleModule.nontrivial R V
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  obtain ⟨x,rfl⟩ := hs v
  let E := fun k : ℕ => ∃ a : D, q a ≠ 0 ∧ ∀ j : Fin n, k ≤ j.val → a.val j = 0
  have ex : ∃ k, E k := ⟨n,x,hv,fun j hj => (not_le.mpr j.isLt hj).elim⟩
  let k := Nat.find ex
  obtain ⟨a,ha,hz⟩ := Nat.find_spec ex
  have hk : k ≤ n := Nat.find_min' ex ⟨x,hv,fun j hj => (not_le.mpr j.isLt hj).elim⟩
  have hp : 0 < k := by
    by_contra! h
    have eq : a = 0 := Subtype.ext (funext (fun j => hz j (by change k ≤ _;omega)))
    exact ha (by rw [eq,map_zero])
  let i : Fin n := ⟨k-1,by omega⟩
  let H := fun b : D => ∀ j, i < j → b.val j = 0
  have va : H a := by
    intro j hj
    apply hz
    change k ≤ _
    change k-1 < j.val at hj
    omega
  have au {x y : D} (hx : H x) (hy : H y) (h : x.val i = y.val i) : q x = q y := by
    by_contra hn
    apply Nat.find_min ex (show k-1 < k by omega)
    refine ⟨x-y,by rw [map_sub]; exact sub_ne_zero.mpr hn,?_⟩
    intro j hj
    by_cases e : i = j
    · subst j
      exact sub_eq_zero.mpr h
    · have lt : i < j := lt_of_le_of_ne (show i ≤ j from hj) e
      exact sub_eq_zero.mpr ((hx j lt).trans (hy j lt).symm)
  let ev (j : Fin n) : D →ₗ[R] B := (LinearMap.proj j).comp D.subtype
  let M := ⨅ j : {j : Fin n // i < j}, LinearMap.ker (ev j)
  let U := M.map (ev i)
  have mem (y : D) : y ∈ M ↔ H y := by
    simp only [M,Submodule.mem_iInf,LinearMap.mem_ker]
    exact ⟨fun h j hj => h ⟨j,hj⟩,fun h j => h j j.property⟩
  have desc (b : B) : b ∈ U ↔ ∃ y : D, y.val i = b ∧ H y := by
    rw [Submodule.mem_map]
    exact ⟨fun ⟨y,hy,eq⟩ => ⟨y,eq,(mem y).mp hy⟩, fun ⟨y,eq,h⟩ => ⟨y,(mem y).mpr h,eq⟩⟩
  have lifts (b : U) : ∃ y : D, y.val i = b.val ∧ H y := (desc _).mp b.property
  choose l hl he using lifts
  let p : U →ₗ[R] V :=
    { toFun := fun y => q (l y)
      map_add' := by
        intro y z
        rw [← map_add]
        exact au (he _) (fun j hj => by simp [he y j hj,he z j hj]) (by simp [hl])
      map_smul' := by
        intro r y
        change q _ = r • q _
        rw [← map_smul]
        exact au (he _) (fun j hj => by simp [he y j hj]) (by simp [hl]) }
  have ep (x : D) (hx : H x) (y : U) (e : y.val = x.val i) : p y = q x :=
    au (he y) hx ((hl y).trans e)
  refine ⟨i,U,p,?_,Set.ext desc,ep⟩
  apply LinearMap.range_eq_top.mp
  rcases eq_bot_or_eq_top (LinearMap.range p) with e|e
  · have h : q a ∈ LinearMap.range p :=
      ⟨⟨a.val i,(desc _).mpr ⟨a,rfl,va⟩⟩,ep a va _ rfl⟩
    rw [e,Submodule.mem_bot] at h
    exact (ha h).elim
  · exact e
