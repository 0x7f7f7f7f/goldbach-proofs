import Mathlib

namespace MovingCuts
variable {k X : Type} [Field k] [Infinite k] [DecidableEq X]
theorem weight (S : Finset X) (f g : X → k) (Q R : Submodule k (X → k))
    (extn : ∀ i ∈ S, ∀ c ∈ Q, ∀ d ∈ R,
      (∀ j ∈ S.erase i, f j * c j + g j * d j = 0) → f i * c i + g i * d i = 0) :
    ∃ v : X → k, (∀ i ∈ S, v i ≠ 0) ∧ (∀ c ∈ Q, ∀ d ∈ R,
          (∑ i ∈ S, v i * (f i * c i + g i * d i)) = 0) := by
  classical
  let T : (↥Q × ↥R) →ₗ[k] (↥S → k) := {
    toFun := fun u i => f i * u.1.val i + g i * u.2.val i
    map_add' := by intro x y;funext i;simp;ring
    map_smul' := by intro a x;funext i;simp;ring }
  let N := LinearMap.range T
  let b (i : ↥S) : ↥S → k := Pi.single i 1
  have bn (i) : N.mkQ (b i) ≠ 0 := by
    intro e
    obtain ⟨⟨c,d⟩,h⟩ := (Submodule.Quotient.mk_eq_zero N).mp e
    have hh (j : ↥S) : f j * c.val j + g j * d.val j = b i j := congrFun h j
    have h0 := extn i i.property _ c.property _ d.property (by
      intro j hj
      obtain ⟨ne,m⟩ := Finset.mem_erase.mp hj
      exact (hh ⟨j,m⟩).trans (Pi.single_eq_of_ne (by exact fun a => ne (congrArg Subtype.val a)) _))
    have one := hh i
    rw [h0] at one
    exact zero_ne_one (one.trans (Pi.single_eq_same i 1))
  obtain ⟨l,hl⟩ := Module.exists_dual_forall_apply_ne_zero (K:=k) _ bn
  let v (i : X) := if m : i ∈ S then l (N.mkQ (b ⟨i,m⟩)) else 0
  refine ⟨v,fun i hi => by simpa [v,hi] using hl ⟨i,hi⟩,?_⟩
  intro c hc d hd
  let a := T (⟨c,hc⟩,⟨d,hd⟩)
  have ea : a = ∑ i : ↥S, a i • b i := by
    funext j
    rw [Finset.sum_apply,Finset.sum_eq_single j]
    · simp [b]
    · intro i _ ne
      simp [b,Pi.single_eq_of_ne ne.symm]
    · simp
  have zero : l (N.mkQ a) = 0 := by
    have m : a ∈ N := ⟨_,rfl⟩
    have e : N.mkQ a = 0 := (Submodule.Quotient.mk_eq_zero N).mpr m
    rw [e,map_zero]
  rw [ea,map_sum,map_sum] at zero
  rw [← Finset.sum_attach]
  refine Eq.trans ?_ zero
  apply Finset.sum_congr rfl
  intro i _
  change v i.val * a i = _
  simp only [map_smul,smul_eq_mul,v,dif_pos i.property,mul_comm]

theorem large [Infinite X] (U : Set X) (cu : (Uᶜ).Finite) (F : Equiv.Perm X)
    (fu : ∀ x, F x ∈ U ↔ x ∈ U) (period : ∀ x, ∃ j : ℕ, 0 < j ∧ (F ^ j) x = x)
    (N : ℕ) : ∃ S : Finset X, N < S.card ∧ (↑S : Set X) ⊆ U ∧ ∀ i, F i ∈ S ↔ i ∈ S := by
  have infU : U.Infinite := by simpa using cu.infinite_compl
  obtain ⟨s,ss,sc⟩ := infU.exists_subset_card_eq (N+1)
  choose n pos ret using period
  let S := s.biUnion (fun x => (Finset.range (n x)).image fun j : ℕ => (F^j) x)
  have sin (x) (hx : x ∈ s) : x ∈ S :=
    Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_image.mpr ⟨0,Finset.mem_range.mpr (pos _),by simp⟩⟩
  have forward (x) (hx : x ∈ S) : F x ∈ S := by
    obtain ⟨i,hi,h⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
    rw [← Equiv.Perm.mul_apply,← pow_succ']
    by_cases lt : j+1 < n i
    · exact Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_image.mpr ⟨_,Finset.mem_range.mpr lt,rfl⟩⟩
    rw [show j+1=n i by have := Finset.mem_range.mp hj;omega,ret]
    exact sin i hi
  refine ⟨S,by have l := Finset.card_le_card (show s ⊆ S from fun x hx => sin x hx);omega,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi,h⟩ := Finset.mem_biUnion.mp (show x ∈ S from hx)
    obtain ⟨j,memj,rfl⟩ := Finset.mem_image.mp h
    clear hx h memj
    induction j with
    | zero => simpa using ss hi
    | succ j ih => rw [pow_succ',Equiv.Perm.mul_apply,fu];exact ih
  intro x
  refine ⟨?_,forward x⟩
  intro hx
  have alln (l : ℕ) : (F^l) (F x) ∈ S := by
    induction l with
    | zero => simpa
    | succ l ih => rw [pow_succ',Equiv.Perm.mul_apply];exact forward _ ih
  have hh := alln (n x - 1)
  rwa [← Equiv.Perm.mul_apply,← pow_succ,Nat.sub_add_cancel (pos x),ret] at hh
end MovingCuts

theorem Conjectures.LanglandsBridges.MovingCutsDistinctReturnLines : (by
  classical
  exact
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k 2]
      (K : Type) [Field K] [Algebra k K] (X : Type) [Infinite X] [DecidableEq X]
      (w : ℕ) (M H : Submodule k K) (Q R : Submodule k (X → k))
      (m h : X → K →ₗ[k] k) (O : X → Subring K)
      (U : Set X) (σ : X → k), 0 < w → (Uᶜ).Finite →
      (∀ t : K, (∀ x, t ∈ O x) → ∃ a : k, t = algebraMap k K a) →
      (∀ x, ∃ a ∈ M, m x a ≠ 0) →
      (∀ b ∈ H, b ≠ 0 → Set.Finite {x | h x b = 0}) →
      (∀ x a a', a ∈ M → a' ∈ M → m x a ≠ 0 → a'/a ∈ O x) →
      (∀ x b b', b ∈ H → b' ∈ H → h x b ≠ 0 → b'/b ∈ O x) →
      (∀ (S : Finset X), 13*w < S.card → ∀ a ∈ M, ∀ b ∈ H, ∀ c ∈ M, ∀ d ∈ H,
        (∀ i ∈ S, m i a * h i d + h i b * m i c = 0) → a*d + b*c = 0) →
      (∀ (S : Finset X), 17*w < S.card → ∀ a ∈ M, ∀ b ∈ H, ∀ c ∈ Q, ∀ d ∈ R,
        (∀ i ∈ S, m i a * c i + h i b * d i = 0) →
        ∀ i, m i a * c i + h i b * d i = 0) →
      let ok := fun (S : Finset X) (a b : K) =>
        a ∈ M ∧ b ∈ H ∧ (∀ i, m i a ≠ 0 ∨ h i b ≠ 0) ∧
        ∀ i ∈ S, m i a + σ i * h i b ≠ 0
      let wt := fun (S : Finset X) (a b : K) (v : X → k) =>
        (∀ i ∈ S, v i ≠ 0) ∧ (∀ c ∈ Q, ∀ d ∈ R,
          (∑ i ∈ S, v i * (m i a * c i + h i b * d i)) = 0)
      let inv := fun (S : Finset X) (a b : K) (v : X → k) =>
        {p : K × K | p.1 ∈ M ∧ p.2 ∈ H ∧
          ∀ i ∈ S, v i * h i b * m i p.1 + v i * m i a * h i p.2 = 0}
      let tangent := fun (S : Finset X) (a b : K) (v : X → k)
          (p : K × K) (d : X → k) =>
        ∀ i ∈ S,
          let z := v i * (m i a + σ i * h i b)
          d i / z = m i p.1 + σ i * h i p.2 ∧ d i * (v i * h i b / z^2) = h i p.2
      (∀ S : Finset X, 21*w+2 < S.card → (↑S : Set X) ⊆ U →
        ∀ a b, ok S a b →
          (∃ v, wt S a b v) ∧
          (∀ v, wt S a b v → inv S a b v = {p | ∃ t : k, p = t • (a,b)}) ∧
          (∀ v u, wt S a b v → wt S a b u → ∀ t : k, t^3 = 1 →
            (∀ p d, tangent S a b v p d → tangent S a b u (t • p) d) →
            ∀ i ∈ S, v i = t * u i)) ∧
      (∀ (F : Equiv.Perm X) (φ : k ≃+* k) (τ : K ≃+* K),
        (∀ t : k, τ (algebraMap k K t) = algebraMap k K (φ t)) →
        (∀ x, (F x ∈ U ↔ x ∈ U)) →
        (∀ x, ∃ j : ℕ, 0 < j ∧ (F ^ j) x = x) →
        (∀ i ∈ U, σ (F i) = φ (σ i)) →
        (∀ a ∈ M, τ a ∈ M ∧ ∀ i, m (F i) (τ a) = φ (m i a)) →
        (∀ b ∈ H, τ b ∈ H ∧ ∀ i, h (F i) (τ b) = φ (h i b)) →
        (∀ c ∈ Q, ∃ d ∈ Q, ∀ i, c (F i) = φ (d i)) →
        (∀ c ∈ R, ∃ d ∈ R, ∀ i, c (F i) = φ (d i)) →
        Set.Finite {a | a ∈ M ∧ τ a = a} →
        (∃ b ∈ H, b ≠ 0 ∧ τ b = b) →
        (∀ (S : Finset X), (↑S : Set X) ⊆ U → (∀ i, (F i ∈ S ↔ i ∈ S)) →
          ∀ a b v, ok S a b → wt S a b v →
            ok S (τ a) (τ b) ∧ wt S (τ a) (τ b) (φ ∘ v ∘ F.symm)) ∧
        (∀ N : ℕ, ∃ (S : Finset X) (a b : K) (v : X → k),
          N < S.card ∧ 21*w+2 < S.card ∧ (↑S : Set X) ⊆ U ∧
          (∀ i, (F i ∈ S ↔ i ∈ S)) ∧ ok S a b ∧ wt S a b v ∧
          ok S (τ a) (τ b) ∧ wt S (τ a) (τ b) (φ ∘ v ∘ F.symm) ∧
          inv S a b v ≠ inv S (τ a) (τ b) (φ ∘ v ∘ F.symm)))) := by
  classical
  intro k _ _ _ K _ _ X _ _ w M H Q R m h O U σ hw cu const mm finiteH rm rh cross interpolate
    ok wt inv tangent
  haveI : CharP K 2 := charP_of_injective_ringHom (algebraMap k K).injective 2
  have first : ∀ S : Finset X, 21*w+2 < S.card → (↑S : Set X) ⊆ U →
        ∀ a b, ok S a b →
          (∃ v, wt S a b v) ∧
          (∀ v, wt S a b v → inv S a b v = {p | ∃ t : k, p = t • (a,b)}) ∧
          (∀ v u, wt S a b v → wt S a b u → ∀ t : k, t^3 = 1 →
            (∀ p d, tangent S a b v p d → tangent S a b u (t • p) d) →
            ∀ i ∈ S, v i = t * u i) := by
    intro S hs _ a b good
    obtain ⟨am,bh,point,np⟩ := good
    refine ⟨MovingCuts.weight S (fun i => m i a) (fun i => h i b) Q R ?_,?_,?_⟩
    · intro i hi c hc d hd ht
      exact interpolate (S.erase i) (by rw [Finset.card_erase_of_mem hi];omega) a am b bh c hc d hd ht i
    · intro v hv
      ext p
      constructor
      · rintro ⟨pc,pd,rel⟩
        have eq := cross S (by omega) a am b bh p.1 pc p.2 pd (by
          intro i hi
          apply (mul_eq_zero.mp (show v i * (m i a * h i p.2 + h i b * m i p.1) = 0 by
            linear_combination rel i hi)).resolve_left (hv.1 _ hi))
        have ep : a*p.2 = b*p.1 := by rwa [← neg_eq_iff_add_eq_zero,CharTwo.neg_eq] at eq
        have nz (i) : (a ≠ 0 ∧ m i a ≠ 0) ∨ (b ≠ 0 ∧ h i b ≠ 0) := by
          rcases point i with l|r
          · exact Or.inl ⟨fun e => l (by rw [e,map_zero]),l⟩
          · exact Or.inr ⟨fun e => r (by rw [e,map_zero]),r⟩
        obtain ⟨i⟩ := (inferInstance : Nonempty X)
        obtain ⟨u,ea,eb⟩ : ∃ u : K, p.1 = u * a ∧ p.2 = u * b := by
          rcases nz i with ⟨na,_⟩|⟨nb,_⟩
          · exact ⟨p.1/a,(div_mul_cancel₀ _ na).symm,by field_simp;linear_combination ep⟩
          · exact ⟨p.2/b,by field_simp;linear_combination -ep,(div_mul_cancel₀ _ nb).symm⟩
        obtain ⟨t,rfl⟩ := const u (by
          intro y
          rcases nz y with ⟨na,ma⟩|⟨nb,hb⟩
          · simpa only [ea,mul_div_cancel_right₀ _ na] using rm y a p.1 am pc ma
          · simpa only [eb,mul_div_cancel_right₀ _ nb] using rh y b p.2 bh pd hb)
        exact ⟨t,Prod.ext (by simpa [Algebra.smul_def] using ea) (by simpa [Algebra.smul_def] using eb)⟩
      · rintro ⟨t,rfl⟩
        refine ⟨M.smul_mem _ am,H.smul_mem _ bh,?_⟩
        intro i _
        simp only [Prod.smul_fst,Prod.smul_snd,map_smul,smul_eq_mul]
        rw [show v i * h i b * (t * m i a) = v i * m i a * (t * h i b) by ring,CharTwo.add_self_eq_zero]
    · intro v u hv hu t _ all i hi
      let s := fun i => m i a + σ i * h i b
      let d := fun i => v i * s i ^ 2
      have tan : tangent S a b v (a,b) d := by
        intro j hj
        have nv := hv.1 j hj
        have ns : s j ≠ 0 := np j hj
        change v j * s j ^ 2 / (v j * s j) = s j ∧
          v j * s j ^ 2 * (v j * h j b / (v j * s j)^2) = h j b
        constructor <;> field_simp
      have r := (all _ _ tan i hi).1
      simp only [Prod.smul_fst,Prod.smul_snd,map_smul,smul_eq_mul] at r
      have nu := hu.1 i hi
      have ns := np i hi
      dsimp only [d,s] at r
      rw [div_eq_iff (mul_ne_zero nu ns)] at r
      apply mul_right_cancel₀ (pow_ne_zero 2 ns)
      linear_combination r
  refine ⟨first,?_⟩
  intro F φ τ ext fu period sf ma hb qf rf fin hasb
  have move (S : Finset X) (incl : (↑S : Set X) ⊆ U) (sfm : ∀ i, F i ∈ S ↔ i ∈ S)
      (a b v) (o : ok S a b) (p : wt S a b v) :
      ok S (τ a) (τ b) ∧ wt S (τ a) (τ b) (φ ∘ v ∘ F.symm) := by
    obtain ⟨am,bh,cover,dn⟩ := o
    obtain ⟨am',em⟩ := ma _ am
    obtain ⟨bh',eh⟩ := hb _ bh
    refine ⟨⟨am',bh',?_,?_⟩,?_,?_⟩
    · intro i
      obtain ⟨j,rfl⟩ := F.surjective i
      rw [em,eh]
      simpa using cover j
    · intro i hi
      obtain ⟨j,rfl⟩ := F.surjective i
      have hj := (sfm j).mp hi
      rw [em,eh,sf _ (incl hj),← map_mul,← map_add]
      exact fun e => dn j hj (φ.injective (e.trans (map_zero φ).symm))
    · intro i hi
      obtain ⟨j,rfl⟩ := F.surjective i
      simpa using p.1 j ((sfm j).mp hi)
    · intro c hc d hd
      obtain ⟨e,he,ce⟩ := qf _ hc
      obtain ⟨l,hl,dl⟩ := rf _ hd
      have z := congrArg φ (p.2 e he l hl)
      rw [map_sum,map_zero] at z
      refine Eq.trans ?_ z
      symm
      refine Finset.sum_nbij F (fun i hi => (sfm i).mpr hi) F.injective.injOn ?_ ?_
      · intro i hi
        obtain ⟨j,rfl⟩ := F.surjective i
        exact ⟨j,(sfm j).mp hi,rfl⟩
      · intro i hi
        simp only [Function.comp_apply,F.symm_apply_apply,em,eh,ce,dl,map_mul,map_add]
  refine ⟨move,?_⟩
  intro N
  obtain ⟨S,large,ss,fs⟩ := MovingCuts.large U cu F fu period (N + 21*w + 2)
  have big : 21*w+2 < S.card := by omega
  obtain ⟨b,bh,bn,bf⟩ := hasb
  let Z := {i | h i b = 0}
  have zf : Z.Finite := finiteH _ bh bn
  let I := (S : Set X) ∪ Z
  have fi : I.Finite := S.finite_toSet.union zf
  letI := fi.fintype
  obtain ⟨c,cm,cn⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists M
    (fun i : ↥I => m i.val) (fun i => mm _)
  have cnS (i) (hi : i ∈ S) := cn ⟨i,Or.inl hi⟩
  have ne : c ≠ 0 := by
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
    exact fun e => cnS i hi (by simp [e])
  let bad := S.image (fun i => -(σ i * h i b) / m i c)
  have finτ : Set.Finite {u : k | u • c ∈ M ∧ τ (u • c) = u • c} :=
    fin.preimage (show Function.Injective (fun u : k => u • c) from smul_left_injective k ne).injOn
  obtain ⟨u,hu⟩ := ((finτ.union bad.finite_toSet).insert 0).exists_notMem
  simp only [Set.mem_insert_iff,Set.mem_union,Set.mem_setOf_eq,not_or] at hu
  let a := u • c
  have am : a ∈ M := M.smul_mem _ cm
  have fixed : τ a ≠ a := fun e => hu.2.1 ⟨am,e⟩
  have ha : ok S a b := by
    refine ⟨am,bh,fun i => or_iff_not_imp_right.mpr (fun hi => ?_),?_⟩
    · have nei := cn ⟨i,Or.inr (not_not.mp hi)⟩
      rw [show a = _ from rfl,map_smul,smul_eq_mul]
      exact mul_ne_zero hu.1 nei
    · intro i hi ei
      apply hu.2.2
      refine Finset.mem_image.mpr ⟨i,hi,?_⟩
      rw [div_eq_iff (cnS i hi)]
      dsimp only [a] at ei
      rw [map_smul,smul_eq_mul,add_eq_zero_iff_eq_neg] at ei
      exact ei.symm
  obtain ⟨⟨v,vw⟩,l,_⟩ := first S big ss a b ha
  obtain ⟨hg,ww⟩ := move S ss fs a b v ha vw
  refine ⟨S,a,b,v,by omega,big,ss,fs,ha,vw,hg,ww,?_⟩
  rw [l _ vw,(first S big ss _ _ hg).2.1 _ ww,bf]
  intro eq
  have mem : (τ a,b) ∈ {p : K × K | ∃ t : k, p = t • (a,b)} := by
    rw [eq]
    exact ⟨1,(one_smul k _).symm⟩
  obtain ⟨t,te⟩ := mem
  have bt : b = t • b := congrArg Prod.snd te
  have et : t = 1 := smul_left_injective k bn (bt.symm.trans (one_smul _ _).symm)
  rw [et,one_smul] at te
  exact fixed (congrArg Prod.fst te)
