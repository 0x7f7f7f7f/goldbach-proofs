import Mathlib
open Matrix Polynomial
open scoped ComplexOrder
namespace EH11

set_option maxHeartbeats 1600000 in
theorem part0 : (∀ (A:Type) [Ring A] (P L Q:A) (W:A →+ ℂ) (x t:Aˣ) (box:Set A),
      let R:=P-L
      let b:=R*Q
      P*P=P → L*L=L → P*L=L → L*P=L → P*Q=Q → Q*P=Q → L*Q=Q*L → Q*Q=Q →
      (∀ a, W (a*Q)=W (Q*a)) →
      (∀ a, W (((↑(t⁻¹)):A)*a*(↑t:A))=W a) →
      (Q*(↑x:A)*Q≠0 → ((↑(t⁻¹)):A)*(↑x:A)*(↑t:A) ∈ box) →
      R*R=R ∧ b=Q-L*Q ∧ b=Q*R*Q ∧ R*b=b ∧ b*R=b ∧ b*b=b ∧ Q*b=b ∧ b*Q=b ∧
      (∀ a, R*a=a*R → W (a*b)=W (R*(Q*a*Q))) ∧
      (R*(↑x:A)=(↑x:A)*R → W ((↑x:A)*b)≠0 → Q*(↑x:A)*Q≠0 ∧ ((↑(t⁻¹)):A)*(↑x:A)*(↑t:A) ∈ box ∧
        W ((((↑(t⁻¹)):A)*(↑x:A)*(↑t:A))*(((↑(t⁻¹)):A)*b*(↑t:A)))=W ((↑x:A)*b))) := by
  classical
  intro A _ P L Q W x t box R b pp ll pl lp pq qp lq qq cyc inv boxh
  have rr : R*R=R := by unfold R; rw [sub_mul, mul_sub, mul_sub, pp, pl, lp, ll, sub_self, sub_zero]
  have rq : R*Q=Q*R := by unfold R; rw [sub_mul, mul_sub, pq, qp, lq]
  have rb : R*b=b := by unfold b; rw [← mul_assoc, rr]
  have br : b*R=b := by unfold b; rw [mul_assoc, ← rq, ← mul_assoc, rr]
  have bq : b*Q=b := by unfold b; rw [mul_assoc, qq]
  have qb : Q*b=b := by unfold b; rw [← mul_assoc, ← rq, mul_assoc, qq]
  have tr (a) (ha : R*a=a*R) : W (a*b)=W (R*(Q*a*Q)) := by
    rw [← mul_assoc R, ← mul_assoc R, rq, mul_assoc Q R, ha,
      cyc, ← mul_assoc Q Q, qq, ← cyc, mul_assoc a R]
  refine ⟨rr, by unfold b R; rw [sub_mul, pq], by rw [← rq, bq], rb, br,
    by change b*(R*Q)=b; rw [← mul_assoc, br, bq], qb, bq, tr, ?_⟩
  intro h hn
  have ne : Q*(↑x:A)*Q ≠ 0 := by
    intro e
    apply hn
    rw [tr _ h, e, mul_zero, map_zero]
  refine ⟨ne, boxh ne, ?_⟩
  rw [← mul_assoc, ← mul_assoc, mul_assoc _ (↑t:A), Units.mul_inv, mul_one,
    mul_assoc ((↑(t⁻¹)):A), inv]

set_option maxHeartbeats 1600000 in
theorem part2 : (∀ (K:Type) [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
      (I:Type) [Finite I] (U:I → Subgroup K),
      (∀ i, IsOpen (U i:Set K)) →
      ∃ N:Subgroup K, N.Normal ∧ IsOpen (N:Set K) ∧ N.FiniteIndex ∧ ∀ i, N≤U i) := by
  classical
  intro K _ _ _ _ I _ U ho
  have hc : IsClopen (⋂ i, (U i : Set K)) :=
    ⟨isClosed_iInter fun i => (U i).isClosed_of_isOpen (ho i), isOpen_iInter_of_finite ho⟩
  obtain ⟨H,h⟩ := IsTopologicalGroup.exist_openNormalSubgroup_sub_clopen_nhds_of_one hc
    (Set.mem_iInter.mpr fun i => (U i).one_mem)
  exact ⟨H.toSubgroup, inferInstance, H.isOpen, H.toOpenSubgroup.finiteIndex_of_finite_quotient,
    fun i _ ha => Set.mem_iInter.mp (h ha) i⟩

set_option maxHeartbeats 1600000 in
theorem part3 : (∀ (A E C:Type) [NonUnitalRing A] [Module ℂ A] [AddCommGroup E] [Module ℂ E]
      (ρ:A →ₗ[ℂ] Module.End ℂ E) (n:ℕ) (pack:E →ₗ[ℂ] (C → Fin n → ℂ))
      (other:Module.End ℂ E) (p q B:A) (M:Matrix (Fin n) (Fin n) ℂ)
      (f:Polynomial ℂ),
      let pow:=fun j:ℕ => (List.replicate j B).foldr (· * ·) B
      Function.Injective ρ → (∀ x y, ρ (x*y)=ρ x*ρ y) →
      (∀ v, pack v=0 → other v=0 → v=0) →
      (∀ v, other (ρ B v)=0 ∧ other (ρ (p-q) v)=0) →
      (∀ v c, pack (ρ B v) c=M.mulVec (pack v c) ∧
        pack (ρ (p-q) v) c=(Polynomial.aeval M f).mulVec (pack v c)) →
      f.eval 0=0 →
      p-q=∑ j∈Finset.range f.natDegree, f.coeff (j+1) • pow j) := by
  classical
  intro A E C _ _ _ _ ρ n pack other p q B M f pow hin hm sep ho hp hf
  have op (v : E) (j : ℕ) : other (ρ (pow j) v) = 0 ∧
      ∀ c, pack (ρ (pow j) v) c = (M^(j+1)).mulVec (pack v c) := by
    induction j with
    | zero => exact ⟨(ho v).1, fun c => by simpa [pow] using (hp v c).1⟩
    | succ j ih =>
      rw [show pow (j+1) = B*pow j by simp [pow, List.replicate_succ], hm,
        mul_apply_eq_comp]
      refine ⟨(ho _).1, fun c => ?_⟩
      rw [(hp _ c).1, ih.2, mulVec_mulVec, pow_succ' M (j+1)]
  apply hin
  apply LinearMap.ext
  intro v
  apply sub_eq_zero.mp
  apply sep
  · rw [map_sub, sub_eq_zero]
    funext c
    rw [(hp v c).2, aeval_eq_sum_range, Finset.sum_range_succ', coeff_zero_eq_eval_zero,
      hf, zero_smul, add_zero, sum_mulVec]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply,
      Pi.smul_apply, smul_mulVec, (op v _).2]
  · rw [map_sub, (ho v).2]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      (op v _).1, smul_zero, Finset.sum_const_zero, sub_zero]

set_option maxHeartbeats 1600000 in
theorem part4 : (∀ (X:Type) (h:X → ℝ) (bound:ℕ → ℝ) (C:ℕ) (l:ℕ → ℕ → ℕ)
      (T:ℕ → ℕ → Set X),
      (∀ b:ℝ, Set.Finite {x | h x≤b}) → Monotone bound →
      (∀ k≥1, ∀ i, k≤l k i ∧ l k i≤k+C) →
      (∀ k≥1, ∀ i, ∀ x ∈ T k i, h x≤bound (l k i-(k-1)+1)) →
      ∃ F:Set X, F.Finite ∧ ∀ k≥1, ∀ i, T k i ⊆ F) := by
  classical
  intro X h b C l T hf hm hl ht
  refine ⟨_, hf (b (C+2)), fun k hk i x hx => (ht k hk i x hx).trans (hm ?_)⟩
  have := hl k hk i
  omega

set_option maxHeartbeats 1600000 in
theorem part5 : ∀ (A G X Y:Type) [NonUnitalRing A] [Module ℂ A] [Group G] [TopologicalSpace G]
      [Finite Y] (K:Subgroup G) (supp:A → Set G) (S:Submodule ℂ A)
      (p:ℕ → X → A) (q e:ℕ → Y → A) (L:ℕ → A → A)
      (sites:Y → Set X) (adj:Y → Set X),
      IsOpen (K:Set G) → IsCompact (K:Set G) →
      (∀ a, (a ∈ S ↔ supp a ⊆ K)) → (∀ a ∈ S, ∀ b ∈ S, a*b ∈ S) →
      (∀ x, ∃ d, ∀ k≥d, supp (p k x) ⊆ K) →
      (∀ y, (sites y).Finite ∧ (adj y).Finite) →
      (∀ y, ∃ d, ∀ k≥d, supp (e k y) ⊆ K) →
      (∀ k y, e k y*q k y=q k y ∧ L k (q k y)=L k (e k y)*q k y) →
      (∀ k y, ∃ (Z:Finset X) (f:Polynomial ℂ), (∀ x∈Z, x∈adj y) ∧ f.eval 0=0 ∧
        let B:=∑ x∈Z, e k y*p k x*e k y
        e k y-q k y=∑ j∈Finset.range f.natDegree,
          f.coeff (j+1) • (List.replicate j B).foldr (· * ·) B) →
      (∀ k y, ∃ (r:ℕ) (a:Fin r → ℂ) (w:Fin r → List X),
        (∀ i, ∀ x∈w i, x∈sites y) ∧
        L k (e k y)=∑ i, a i • (w i).foldr (fun x z => p (k-1) x*z) (e k y)) →
      ∃ d, ∀ k≥d, ∀ y, supp (q k y) ⊆ K ∧ supp (L k (e k y)) ⊆ K ∧
        supp (q k y-L k (q k y)) ⊆ K := by
  classical
  intro A G X Y _ _ _ _ _ K supp S p q e L sites adj _ _ mem mul hp fin he rel poly words
  choose dp hdp using hp
  choose de hde using he
  let T := ⋃ y, sites y ∪ adj y
  have ft : T.Finite := Set.finite_iUnion fun y => (fin y).1.union (fin y).2
  obtain ⟨a,ha⟩ := (ft.image dp).bddAbove
  obtain ⟨b,hb⟩ := Finite.bddAbove_range de
  refine ⟨max (a+1) b, fun k hk y => ?_⟩
  have em : e k y ∈ S := (mem _).mpr (hde y k (le_trans (hb (Set.mem_range_self y))
    ((le_max_right _ _).trans hk)))
  have pm (x) (hx : x ∈ sites y ∪ adj y) (j) (hj : a ≤ j) : p j x ∈ S :=
    (mem _).mpr (hdp x j (le_trans (ha (Set.mem_image_of_mem dp
      (Set.mem_iUnion.mpr ⟨y,hx⟩))) hj))
  have fold {I : Type} (u : I → A) (z : A) (hz : z ∈ S) (w : List I)
      (hw : ∀ i ∈ w, u i ∈ S) : w.foldr (fun i t => u i*t) z ∈ S := by
    induction w with
    | nil => exact hz
    | cons i w ih =>
      exact mul _ (hw i (by simp)) _ (ih fun j hj => hw j (by simp [hj]))
  have qm : q k y ∈ S := by
    obtain ⟨Z,f,hZ,_,h⟩ := poly k y
    let B := ∑ x ∈ Z, e k y*p k x*e k y
    have bm : B ∈ S := S.sum_mem fun x hx =>
      mul _ (mul _ em _ (pm x (Or.inr (hZ x hx)) k (by omega))) _ em
    have sub : e k y - q k y ∈ S := by
      dsimp only at h
      rw [h]
      exact S.sum_mem fun j _ => S.smul_mem _ (fold id B bm (List.replicate j B)
        fun i hi => by rw [(List.mem_replicate.mp hi).2]; exact bm)
    simpa using S.sub_mem em sub
  have lm : L k (e k y) ∈ S := by
    obtain ⟨r,c,w,hw,h⟩ := words k y
    rw [h]
    exact S.sum_mem fun i _ => S.smul_mem _ (fold (p (k-1)) _ em (w i)
      fun x hx => pm x (Or.inl (hw i x hx)) _ (by omega))
  refine ⟨(mem _).mp qm, (mem _).mp lm, (mem _).mp (S.sub_mem qm ?_)⟩
  rw [(rel k y).2]
  exact mul _ lm _ qm

set_option maxHeartbeats 1600000 in
theorem part1 : (∀ (n r:ℕ) (p:Matrix (Fin n) (Fin n) ℂ)
      (z:Fin r → Matrix (Fin n) (Fin n) ℂ)
      (S:Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)),
      let B:=∑ i, p*z i*p
      p.conjTranspose=p → p*p=p → p ∈ S →
      (∀ i, (z i).conjTranspose=z i ∧ z i*z i=z i ∧ z i ∈ S) →
      (∀ a ∈ S, ∀ b ∈ S, a*b ∈ S) →
      (∀ v, (B.mulVec v=0 ↔ ∀ i, (z i*p).mulVec v=0)) ∧
      ∃ f:Polynomial ℂ, let D:=Polynomial.aeval B f
        f.eval 0=0 ∧ (∀ a:ℂ, a≠0 → (∃ v:Fin n → ℂ, v≠0 ∧ B.mulVec v=a • v) →
          f.eval a=1) ∧ D.conjTranspose=D ∧ D*D=D ∧ D ∈ S ∧ p-D ∈ S ∧
        D*p=D ∧ p*D=D ∧ (∀ i, D*(p*z i)=p*z i) ∧
        (∀ v, (D.mulVec v=0 ↔ ∀ i, (z i*p).mulVec v=0)) ∧
        (p-D)*(p-D)=p-D) := by
  classical
  intro n r p z S B hp hpp ps hz hs
  have gram (i) : p*z i*p = (z i*p)ᴴ*(z i*p) := by
    rw [conjTranspose_mul, hp, (hz i).1, ← mul_assoc, mul_assoc p (z i) (z i), (hz i).2.1]
  have ker (v) : B *ᵥ v = 0 ↔ ∀ i, (z i*p) *ᵥ v = 0 := by
    have eq (i) : (p*z i*p) *ᵥ v = (z i*p)ᴴ *ᵥ ((z i*p) *ᵥ v) := by
      rw [gram, mulVec_mulVec]
    unfold B
    rw [sum_mulVec]
    constructor
    · intro h i
      have he : ∑ j, star ((z j*p) *ᵥ v) ⬝ᵥ ((z j*p) *ᵥ v) = 0 := by
        calc
          _ = star v ⬝ᵥ (∑ j, (p*z j*p) *ᵥ v) := by
            rw [dotProduct_sum]
            apply Finset.sum_congr rfl
            intro j hj
            rw [eq, dotProduct_mulVec (star v), vecMul_conjTranspose, star_star]
          _ = 0 := by rw [h, dotProduct_zero]
      apply dotProduct_star_self_eq_zero.mp
      exact (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
        (f := fun j => star ((z j*p) *ᵥ v) ⬝ᵥ ((z j*p) *ᵥ v))
        (fun j _ => dotProduct_star_self_nonneg _)).mp he i (Finset.mem_univ _)
    · intro h
      exact Finset.sum_eq_zero fun i _ => by rw [eq, h, mulVec_zero]
  refine ⟨ker, ?_⟩
  have hb : B.IsHermitian := by
    change Bᴴ = B
    unfold B
    simp only [gram, conjTranspose_sum, conjTranspose_mul, conjTranspose_conjTranspose]
  let u := Unitary.conjStarAlgAut ℂ _ hb.eigenvectorUnitary
  let d : Fin n → ℂ := RCLike.ofReal ∘ hb.eigenvalues
  let s := insert (0:ℂ) (Finset.univ.image d)
  let g : ℂ → ℂ := fun a => if a = 0 then 0 else 1
  let f := Lagrange.interpolate s id g
  have interp (a) (ha : a ∈ s) : f.eval a = g a :=
    Lagrange.eval_interpolate_at_node g (v := id) (Set.injOn_id _) ha
  have f0 : f.eval 0 = 0 := by rw [interp _ (Finset.mem_insert_self ..)]; simp [g]
  let D := aeval B f
  have db : D*B = B := by
    let t := (diagonalAlgHom (n := Fin n) (α := ℂ) ℂ)
    have spec : B = u (t d) := hb.spectral_theorem
    unfold D
    rw [spec, aeval_algHom_apply, aeval_algHom_apply, ← map_mul, ← map_mul]
    apply congrArg u
    apply congrArg t
    funext i
    have ev : aeval d f i = f.eval (d i) := by
      have h := aeval_algHom_apply (Pi.evalAlgHom ℂ (fun _ : Fin n => ℂ) i) d f
      exact h.symm.trans (congrFun (coe_aeval_eq_eval (d i)) f)
    change aeval d f i * d i = d i
    rw [ev, interp _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem d (Finset.mem_univ i)))]
    by_cases h : d i = 0 <;> simp [g, h]
  have expansion : D = ∑ j ∈ Finset.range f.natDegree, f.coeff (j+1) • B^(j+1) := by
    rw [show D = aeval B f from rfl, aeval_eq_sum_range, Finset.sum_range_succ',
      coeff_zero_eq_eval_zero, f0, zero_smul, add_zero]
  have absorb (a : Matrix (Fin n) (Fin n) ℂ) (ha : a*B=B) : a*D=D := by
    rw [expansion, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [mul_smul_comm, pow_succ', ← mul_assoc, ha]
  have bd : B*D=B := by
    calc
      B*D = D*B := by
        rw [expansion, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by
          rw [mul_smul_comm, smul_mul_assoc, ← pow_succ, ← pow_succ']
      _ = B := db
  have hd : Dᴴ = D := by
    have h := congrArg Matrix.conjTranspose bd
    rw [conjTranspose_mul, hb.eq] at h
    have e := absorb _ h
    have e' := congrArg Matrix.conjTranspose e
    rw [conjTranspose_mul, conjTranspose_conjTranspose] at e'
    exact e'.symm.trans e
  have pb : p*B=B := by
    unfold B
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [← mul_assoc, ← mul_assoc, hpp]
  have pd := absorb p pb
  have dp : D*p=D := by simpa only [conjTranspose_mul, hd, hp] using congrArg Matrix.conjTranspose pd
  have dd := absorb D db
  have bm : B ∈ S := S.sum_mem fun i _ => hs _ (hs _ ps _ (hz i).2.2) _ ps
  have dm : D ∈ S := by
    rw [expansion]
    apply S.sum_mem
    intro j hj
    clear hj
    apply S.smul_mem
    induction j with
    | zero => simpa using bm
    | succ j ih => rw [pow_succ]; exact hs _ ih _ bm
  have dk (v) : D *ᵥ v = 0 ↔ ∀ i, (z i*p) *ᵥ v = 0 := by
    rw [← ker]
    constructor
    · intro h
      calc
        _ = (B*D) *ᵥ v := congrArg (fun m => m *ᵥ v) bd.symm
        _ = 0 := by rw [← mulVec_mulVec, h, mulVec_zero]
    · intro h
      rw [expansion, sum_mulVec]
      exact Finset.sum_eq_zero fun j _ => by
        rw [smul_mulVec, pow_succ, ← mulVec_mulVec, h, mulVec_zero, smul_zero]
  refine ⟨f, f0, ?_, hd, dd, dm, S.sub_mem ps dm, dp, pd, ?_, dk, ?_⟩
  · rintro a ha ⟨v,hv,h⟩
    have pow (j : ℕ) : (B^j) *ᵥ v = a^j • v := by
      induction j with
      | zero => simp
      | succ j ih => rw [pow_succ, ← mulVec_mulVec, h, mulVec_smul, ih, smul_smul, pow_succ']
    have ev : D *ᵥ v = f.eval a • v := by
      unfold D
      rw [aeval_eq_sum_range, sum_mulVec, eval_eq_sum_range, Finset.sum_smul]
      simp only [smul_mulVec, pow, smul_smul]
    have eq := congrArg (fun m => m *ᵥ v) db
    rw [← mulVec_mulVec, h, mulVec_smul, ev, smul_smul] at eq
    exact mul_left_cancel₀ ha ((smul_left_injective ℂ hv eq).trans (mul_one a).symm)
  · intro i
    have e : z i*p*D = z i*p := by
      apply Matrix.ext_of_mulVec_single
      intro j
      let v : Fin n → ℂ := Pi.single j 1
      have h := (dk (D *ᵥ v - v)).mp (by rw [mulVec_sub, mulVec_mulVec, dd, sub_self]) i
      rw [mulVec_sub, mulVec_mulVec, sub_eq_zero] at h
      exact h
    simpa only [conjTranspose_mul, hd, hp, (hz i).1] using congrArg Matrix.conjTranspose e
  · rw [sub_mul, mul_sub, mul_sub, hpp, pd, dp, dd, sub_self, sub_zero]

end EH11


theorem Conjectures.EdgePublic.HcAdjacentLayersAndShrinkingSupport : (by
  classical
  exact ((∀ (A:Type) [Ring A] (P L Q:A) (W:A →+ ℂ) (x t:Aˣ) (box:Set A),
      let R:=P-L
      let b:=R*Q
      P*P=P → L*L=L → P*L=L → L*P=L → P*Q=Q → Q*P=Q → L*Q=Q*L → Q*Q=Q →
      (∀ a, W (a*Q)=W (Q*a)) →
      (∀ a, W (((↑(t⁻¹)):A)*a*(↑t:A))=W a) →
      (Q*(↑x:A)*Q≠0 → ((↑(t⁻¹)):A)*(↑x:A)*(↑t:A) ∈ box) →
      R*R=R ∧ b=Q-L*Q ∧ b=Q*R*Q ∧ R*b=b ∧ b*R=b ∧ b*b=b ∧ Q*b=b ∧ b*Q=b ∧
      (∀ a, R*a=a*R → W (a*b)=W (R*(Q*a*Q))) ∧
      (R*(↑x:A)=(↑x:A)*R → W ((↑x:A)*b)≠0 → Q*(↑x:A)*Q≠0 ∧ ((↑(t⁻¹)):A)*(↑x:A)*(↑t:A) ∈ box ∧
        W ((((↑(t⁻¹)):A)*(↑x:A)*(↑t:A))*(((↑(t⁻¹)):A)*b*(↑t:A)))=W ((↑x:A)*b))) ∧
    (∀ (n r:ℕ) (p:Matrix (Fin n) (Fin n) ℂ)
      (z:Fin r → Matrix (Fin n) (Fin n) ℂ)
      (S:Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)),
      let B:=∑ i, p*z i*p
      p.conjTranspose=p → p*p=p → p ∈ S →
      (∀ i, (z i).conjTranspose=z i ∧ z i*z i=z i ∧ z i ∈ S) →
      (∀ a ∈ S, ∀ b ∈ S, a*b ∈ S) →
      (∀ v, (B.mulVec v=0 ↔ ∀ i, (z i*p).mulVec v=0)) ∧
      ∃ f:Polynomial ℂ, let D:=Polynomial.aeval B f
        f.eval 0=0 ∧ (∀ a:ℂ, a≠0 → (∃ v:Fin n → ℂ, v≠0 ∧ B.mulVec v=a • v) →
          f.eval a=1) ∧ D.conjTranspose=D ∧ D*D=D ∧ D ∈ S ∧ p-D ∈ S ∧
        D*p=D ∧ p*D=D ∧ (∀ i, D*(p*z i)=p*z i) ∧
        (∀ v, (D.mulVec v=0 ↔ ∀ i, (z i*p).mulVec v=0)) ∧
        (p-D)*(p-D)=p-D) ∧
    (∀ (K:Type) [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
      (I:Type) [Finite I] (U:I → Subgroup K),
      (∀ i, IsOpen (U i:Set K)) →
      ∃ N:Subgroup K, N.Normal ∧ IsOpen (N:Set K) ∧ N.FiniteIndex ∧ ∀ i, N≤U i) ∧
    (∀ (A E C:Type) [NonUnitalRing A] [Module ℂ A] [AddCommGroup E] [Module ℂ E]
      (ρ:A →ₗ[ℂ] Module.End ℂ E) (n:ℕ) (pack:E →ₗ[ℂ] (C → Fin n → ℂ))
      (other:Module.End ℂ E) (p q B:A) (M:Matrix (Fin n) (Fin n) ℂ)
      (f:Polynomial ℂ),
      let pow:=fun j:ℕ => (List.replicate j B).foldr (· * ·) B
      Function.Injective ρ → (∀ x y, ρ (x*y)=ρ x*ρ y) →
      (∀ v, pack v=0 → other v=0 → v=0) →
      (∀ v, other (ρ B v)=0 ∧ other (ρ (p-q) v)=0) →
      (∀ v c, pack (ρ B v) c=M.mulVec (pack v c) ∧
        pack (ρ (p-q) v) c=(Polynomial.aeval M f).mulVec (pack v c)) →
      f.eval 0=0 →
      p-q=∑ j∈Finset.range f.natDegree, f.coeff (j+1) • pow j) ∧
    (∀ (X:Type) (h:X → ℝ) (bound:ℕ → ℝ) (C:ℕ) (l:ℕ → ℕ → ℕ)
      (T:ℕ → ℕ → Set X),
      (∀ b:ℝ, Set.Finite {x | h x≤b}) → Monotone bound →
      (∀ k≥1, ∀ i, k≤l k i ∧ l k i≤k+C) →
      (∀ k≥1, ∀ i, ∀ x ∈ T k i, h x≤bound (l k i-(k-1)+1)) →
      ∃ F:Set X, F.Finite ∧ ∀ k≥1, ∀ i, T k i ⊆ F) ∧
    ∀ (A G X Y:Type) [NonUnitalRing A] [Module ℂ A] [Group G] [TopologicalSpace G]
      [Finite Y] (K:Subgroup G) (supp:A → Set G) (S:Submodule ℂ A)
      (p:ℕ → X → A) (q e:ℕ → Y → A) (L:ℕ → A → A)
      (sites:Y → Set X) (adj:Y → Set X),
      IsOpen (K:Set G) → IsCompact (K:Set G) →
      (∀ a, (a ∈ S ↔ supp a ⊆ K)) → (∀ a ∈ S, ∀ b ∈ S, a*b ∈ S) →
      (∀ x, ∃ d, ∀ k≥d, supp (p k x) ⊆ K) →
      (∀ y, (sites y).Finite ∧ (adj y).Finite) →
      (∀ y, ∃ d, ∀ k≥d, supp (e k y) ⊆ K) →
      (∀ k y, e k y*q k y=q k y ∧ L k (q k y)=L k (e k y)*q k y) →
      (∀ k y, ∃ (Z:Finset X) (f:Polynomial ℂ), (∀ x∈Z, x∈adj y) ∧ f.eval 0=0 ∧
        let B:=∑ x∈Z, e k y*p k x*e k y
        e k y-q k y=∑ j∈Finset.range f.natDegree,
          f.coeff (j+1) • (List.replicate j B).foldr (· * ·) B) →
      (∀ k y, ∃ (r:ℕ) (a:Fin r → ℂ) (w:Fin r → List X),
        (∀ i, ∀ x∈w i, x∈sites y) ∧
        L k (e k y)=∑ i, a i • (w i).foldr (fun x z => p (k-1) x*z) (e k y)) →
      ∃ d, ∀ k≥d, ∀ y, supp (q k y) ⊆ K ∧ supp (L k (e k y)) ⊆ K ∧
        supp (q k y-L k (q k y)) ⊆ K)) := by
  exact ⟨EH11.part0, EH11.part1, EH11.part2, EH11.part3, EH11.part4, EH11.part5⟩
