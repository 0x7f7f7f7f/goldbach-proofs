import Mathlib
import Conjectures.LanglandsBridges.CosetCoinvariantModulus
import Conjectures.LanglandsBridges.BalancedSplitJacquetDerivatives.Part002

section
noncomputable section
namespace Jac65
open Matrix
variable {K : Type} [Field K] {n N s : ℕ}

def pvTail (q : ℕ) (x : Vec K n) : Vec K n := fun k => if 2*q ≤ k.val then x k else 0

lemma masked_dual (g : Mat K n) (q j : ℕ) (x : Vec K n) (k : Fin n) (hk : k.val < j) :
    ((masked g q j)ᵀ.mulVec x) k = (pvTail q x ᵥ* g) k := by
  rw [mulVec_transpose]
  simp [Matrix.vecMul,dotProduct,masked,hk,pvTail,ite_mul,mul_ite]

lemma pv_dual (g : Mat K n) (q : ℕ) (i : Fin n)
    (h : profile g q i.val < profile g q (i.val+1)) :
    ∃ x, (masked g q (i.val+1))ᵀ.mulVec x = Pi.single i (1:K) := by
  let P := (masked g q i.val).mulVecLin.range
  have hn : pvCol g q i ∉ P := (pv_rank _ _ _).1.mp h
  obtain ⟨f,hf,hi⟩ := LinearMap.exists_extend_of_notMem (0 : P →ₗ[K] K) hn 1
  let x : Vec K n := fun k => f (Pi.single k 1)
  have hx (v : Vec K n) : v ⬝ᵥ x = f v := by
    have he := congrArg f ((Pi.basisFun K (Fin n)).sum_repr v)
    simpa only [dotProduct,x,map_sum, map_smul, Pi.basisFun_repr,Pi.basisFun_apply,smul_eq_mul] using he
  refine ⟨x,?_⟩
  funext k
  change (masked g q (i.val+1)).col k ⬝ᵥ x = _
  rw [hx,masked_col,Pi.single_apply]
  by_cases hk : k=i
  · subst k; simp [hi]
  rw [ite_eq_right hk]
  split
  · next hki =>
    have hp : pvCol g q k ∈ P := by
      unfold P
      rw [Matrix.range_mulVecLin]
      exact Submodule.subset_span ⟨k,by rw [masked_col,ite_eq_left (show k.val < i.val by omega)]⟩
    exact DFunLike.congr_fun hf ⟨_,hp⟩
  exact map_zero f

def pivotU (g : Mat K n) (a : K) (v w : Vec K n) : Mat K n :=
  1 + a • vecMulVec v (w ᵥ* g)

def pivotP (g : Mat K n) (a : K) (v w : Vec K n) : Mat K n :=
  1 + a • vecMulVec (g *ᵥ v) w

lemma pv_transfer (g : Mat K n) (a : K) (v w : Vec K n) :
    g * pivotU g a v w = pivotP g a v w * g := by
  rw [pivotU,pivotP,Matrix.mul_add,Matrix.add_mul,Matrix.mul_one,Matrix.one_mul,
    Matrix.mul_smul, Matrix.smul_mul, mul_vecMulVec, vecMulVec_mul]

lemma pv_uni (g : Mat K n) (a : K) (v w : Vec K n) (i j : Fin n)
    (hi : n-s ≤ i.val) (hij : i.val+1 = j.val)
    (hv : ∀ k : Fin n, i.val < k.val → v k = 0)
    (hw : ∀ k : Fin n, k.val < j.val → (w ᵥ* g) k = 0) :
    Uni s (pivotU g a v w) := by
  intro k l h
  by_cases hk : i.val < k.val
  · simp [pivotU,vecMulVec_apply,hv k hk,Matrix.one_apply]
  simp [pivotU,vecMulVec_apply, hw l (by omega),Matrix.one_apply]

lemma pv_char (ψ : K → ℂ) (g : Mat K n) (a : K) (v w : Vec K n) (i j : Fin n)
    (hi : n-s ≤ i.val) (hij : i.val+1 = j.val)
    (hvi : v i = 1) (hwj : (w ᵥ* g) j = 1)
    (hv : ∀ k : Fin n, i.val < k.val → v k = 0)
    (hw : ∀ k : Fin n, k.val < j.val → (w ᵥ* g) k = 0) :
    uchar ψ s (pivotU g a v w) = ψ a := by
  unfold uchar
  congr 1
  let t : Fin (n-1) := ⟨i.val,by omega⟩
  rw [Finset.sum_eq_single_of_mem t (Finset.mem_univ t)]
  · rw [dite_eq_left (show n-s ≤ t.val ∧ t.val+1 < n from ⟨hi,by change i.val+1 < n; omega⟩)]
    have he : (⟨t.val+1,by change i.val+1 < n; omega⟩ : Fin n) = j := Fin.ext hij
    rw [he]
    change pivotU g a v w i j = _
    simp [pivotU,vecMulVec_apply,Matrix.one_apply,hvi,hwj,show i ≠ j by omega]
  intro k _ hkt
  split
  · next hk =>
    let r : Fin n := ⟨k.val,by omega⟩
    let l : Fin n := ⟨k.val+1,hk.2⟩
    have hrl : r ≠ l := by simp [r,l]
    have ht : t.val = i.val := rfl
    change pivotU g a v w r l = _
    by_cases h : i.val < r.val
    · simp [pivotU,vecMulVec_apply,Matrix.one_apply,hrl,hv _ h]
    have hl : l.val < j.val := by
      have hr : r.val = k.val := rfl
      have hl : l.val = k.val+1 := rfl
      omega
    simp [pivotU,vecMulVec_apply, Matrix.one_apply,hrl,hw _ hl]
  rfl

end Jac65
end
end


section
noncomputable section
namespace Jac65
open Matrix
variable {K : Type} [Field K] {n N s : ℕ}

lemma pv_block (y w : Vec K (N+N)) (q : ℕ) (a : K)
    (hy : ∀ k : Fin (N+N), 2*(q+1) ≤ k.val → y k = 0)
    (hw : ∀ k : Fin (N+N), k.val < 2*q → w k = 0)
    (h0 : w ⬝ᵥ y = 0) (i : Fin N) :
    block 2 (1 + a • vecMulVec y w : Mat K (N+N)) i = 1 := by
  let u : Fin (N+N) := ⟨i.val * 2,by omega⟩
  let v : Fin (N+N) := ⟨i.val * 2+1,by omega⟩
  have hu : u.val = i.val * 2 := rfl
  have hv : v.val = i.val * 2 + 1 := rfl
  have hne : u ≠ v := by omega
  have hh : w u * y u + w v * y v = 0 := by
    by_cases hi : i.val = q
    · have he : (∑ k ∈ ({u,v} : Finset _), w k * y k) = w ⬝ᵥ y := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro k _ hk
        simp only [Finset.mem_insert,Finset.mem_singleton,Fin.ext_iff] at hk
        by_cases h : k.val < 2*q
        · rw [hw _ h, zero_mul]
        rw [hy k (by omega), mul_zero]
      simpa only [Finset.sum_insert (show u ∉ ({v} : Finset _) by simp [hne]),
        Finset.sum_singleton] using he.trans h0
    · rcases lt_or_gt_of_ne hi with h|h
      · rw [hw u (by omega), hw v (by omega), zero_mul,zero_mul,add_zero]
      rw [hy u (by omega), hy v (by omega), mul_zero,mul_zero,add_zero]
  let p := (1 + a • vecMulVec y w : Mat K (N+N))
  have he : block 2 p i = p u u * p v v - p u v * p v u := by
    simp only [block, get, show (2:ℕ) ≠ 1 by decide, ↓reduceIte, ↓reduceDIte,
      show i.val*2 < N+N by omega, show i.val*2+1 < N+N by omega,u,v]
  rw [he]
  calc
    _ = 1 + a * (w u * y u + w v * y v) := by
      simp only [p, Matrix.add_apply,Matrix.one_apply,Matrix.smul_apply,smul_eq_mul,
        vecMulVec_apply, hne, hne.symm, ↓reduceIte]
      ring
    _ = _ := by rw [hh,mul_zero,add_zero]

lemma pv_par {g : Mat K (N+N)} (hg : g.det ≠ 0) (a : K) (v w : Vec K (N+N))
    (i j : Fin (N+N)) (hi : N+N-s ≤ i.val) (hij : i.val+1 = j.val) (q : ℕ)
    (hv : ∀ k : Fin (N+N), i.val < k.val → v k = 0)
    (hw : ∀ k : Fin (N+N), k.val < j.val → (w ᵥ* g) k = 0)
    (hy : ∀ k : Fin (N+N), 2*(q+1) ≤ k.val → (g *ᵥ v) k = 0)
    (hw' : ∀ k : Fin (N+N), k.val < 2*q → w k = 0) :
    IsPar 2 (pivotP g a v w) ∧ ∀ r : Fin N, block 2 (pivotP g a v w) r = 1 := by
  have hu := pv_uni g a v w i j hi hij hv hw
  have he := congrArg Matrix.det (pv_transfer g a v w)
  rw [Matrix.det_mul,Matrix.det_mul] at he
  have hdet : (pivotP g a v w).det ≠ 0 := by
    intro e
    rw [e,zero_mul] at he
    exact (mul_ne_zero hg hu.det) he
  refine ⟨⟨hdet,?_⟩,?_⟩
  · intro k l h
    have hne : k ≠ l := by omega
    by_cases hl : l.val < 2*q
    · simp [pivotP,vecMulVec_apply,hne,hw' l hl]
    simp [pivotP,vecMulVec_apply,hne,hy k (by omega)]
  apply pv_block _ _ q a hy hw'
  rw [dotProduct_mulVec]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : k.val < j.val
  · rw [hw _ hk,zero_mul]
  rw [hv k (by omega),mul_zero]

end Jac65
end
end


section
namespace Jac65
open Matrix Filter Topology
variable {K : Type} [Field K] {n : ℕ}

private theorem genInv (A : Mat K n) : ∃ G : Mat K n, A * G * A = A := by
  let f := A.mulVecLin
  obtain ⟨q,hq⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨g,hg⟩ := q.exists_extend
  obtain ⟨G,hG⟩ := (Matrix.toLin' (R := K) (m := Fin n) (n := Fin n)).surjective g
  refine ⟨G,?_⟩
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_apply',Matrix.toLin'_apply',Matrix.mulVecLin_mul,Matrix.mulVecLin_mul]
  rw [Matrix.toLin'_apply'] at hG
  rw [hG]
  apply LinearMap.ext
  intro x
  have hx := LinearMap.congr_fun hg (f.rangeRestrict x)
  change g (f x) = q (f.rangeRestrict x) at hx
  change f (g (f x)) = f x
  rw [hx]
  exact congrArg Subtype.val (LinearMap.congr_fun hq (f.rangeRestrict x))

variable [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

private theorem auxSolve (A : Mat K n) :
    ∃ (G : Mat K n) (T : Mat K n → Mat K n), Continuous T ∧ T A = 1 ∧
      (∀ B, T B * A = B * (G * A)) ∧ ∀ᶠ B in 𝓝 A, (T B).det ≠ 0 := by
  obtain ⟨G,hG⟩ := genInv A
  let T := fun B : Mat K n => 1 + (B-A)*G
  have ht : Continuous T := continuous_const.add ((continuous_id.sub continuous_const).mul continuous_const)
  have ha : T A = 1 := by simp [T]
  refine ⟨G,T,ht,ha,?_,ht.matrix_det.continuousAt.eventually_ne ?_⟩
  · intro B
    simp only [T,sub_mul,add_mul,one_mul,hG,add_sub_cancel, mul_assoc]
  simp [ha]

theorem rank_lsc (A : Mat K n) : ∀ᶠ B in nhds A, A.rank ≤ B.rank := by
  obtain ⟨G,T,_,_,ht,hd⟩ := auxSolve A
  filter_upwards [hd] with B h
  rw [← Matrix.rank_mul_eq_right_of_det_ne_zero _ A h,ht]
  exact Matrix.rank_mul_le_left _ _

set_option maxHeartbeats 450000 in
theorem local_solve (A : Mat K n) :
    ∃ F : Mat K n → Vec K n → Vec K n, (∀ b, ContinuousAt (Function.uncurry F) (A,b)) ∧
    ∀ᶠ B in 𝓝 A, B.rank = A.rank → ∀ b', (∃ x, B.mulVec x = b') → B.mulVec (F B b') = b' := by
  obtain ⟨G,T,ht,ha,htA,hd⟩ := auxSolve A
  refine ⟨fun B b => G.mulVec ((T B)⁻¹.mulVec b),?_,?_⟩
  · intro b
    have hc : ContinuousAt Inv.inv (T A) := by
      apply continuousAt_matrix_inv
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ (by simp [ha])
    have he : Continuous (fun p : Mat K n × Vec K n => G.mulVec (p.1.mulVec p.2)) :=
      continuous_const.matrix_mulVec (continuous_fst.matrix_mulVec continuous_snd)
    have h1 : ContinuousAt (fun p : Mat K n × Vec K n => T p.1) (A,b) :=
      (ht.comp continuous_fst).continuousAt
    have h2 : ContinuousAt (fun p : Mat K n × Vec K n => (T p.1)⁻¹) (A,b) := ContinuousAt.comp (f := fun p : Mat K n × Vec K n => T p.1) (x := (A,b)) hc h1
    have h3 : ContinuousAt (fun p : Mat K n × Vec K n => p.2) (A,b) := continuous_snd.continuousAt
    exact ContinuousAt.comp (f := fun p : Mat K n × Vec K n => ((T p.1)⁻¹,p.2)) (x := (A,b)) he.continuousAt (h2.prodMk h3)
  filter_upwards [hd] with B hb
  intro hr b h
  have heq : LinearMap.range (T B * A).mulVecLin = LinearMap.range B.mulVecLin := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [htA,Matrix.mulVecLin_mul]
      exact LinearMap.range_comp_le_range _ _
    change (T B * A).rank = B.rank
    rw [Matrix.rank_mul_eq_right_of_det_ne_zero _ _ hb,hr]
  have hmem : b ∈ LinearMap.range B.mulVecLin := h
  rw [← heq] at hmem
  obtain ⟨x,rfl⟩ := hmem
  simp only [Matrix.mulVecLin_apply,Matrix.mulVec_mulVec]
  rw [← mul_assoc (T B)⁻¹ (T B) A,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hb),one_mul,htA]

end Jac65
end


section
noncomputable section
namespace Jac65
open Matrix Filter Topology
variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {n N s : ℕ}

lemma pv_cont (q j : ℕ) : Continuous (fun g : Mat K n => masked g q j) := by
  apply continuous_matrix
  intro i l
  simp only [masked, Matrix.of_apply]
  split
  · exact continuous_id.matrix_elem _ _
  exact continuous_const

lemma profile_lsc (g : Mat K n) (q j : ℕ) : ∀ᶠ x in nhds g, profile g q j ≤ profile x q j :=
  (pv_cont q j).continuousAt.eventually (rank_lsc (masked g q j))

lemma pv_contt (q j : ℕ) (i : Fin n) :
    Continuous (fun g : Mat K n => (masked g q j, pvCol g q i)) := by
  refine (pv_cont q j).prodMk ?_
  apply continuous_pi
  intro l
  simp only [pvCol]
  split
  · exact continuous_id.matrix_elem _ _
  exact continuous_const

lemma pv_contU (a : K) :
    Continuous (fun p : Mat K n × Vec K n × Vec K n => pivotU p.1 a p.2.1 p.2.2) := by
  exact (continuous_const (y := (1 : Mat K n))).add ((continuous_const (y := a)).smul
    ((continuous_fst.comp continuous_snd).matrix_vecMulVec
      ((continuous_snd.comp continuous_snd).matrix_vecMul continuous_fst)))

set_option maxHeartbeats 1400000 in
theorem bad_local (ψ : K → ℂ) (hψ : Char ψ) (N s : ℕ) (hs : N ≤ s) (hs' : s ≤ N+N)
    (g : Mat K (N+N)) (hg : g.det ≠ 0) (hb : ¬GoodOrb N s g) :
    ∃ T : Set (Mat K (N+N)), IsCompact T ∧ ∀ᶠ x in nhds g, x.det ≠ 0 →
      (∀ q j : ℕ, N+N-s ≤ j → profile x q j = profile g q j) →
      ∃ u ∈ T, Uni s u ∧ uchar ψ s u ≠ 1 ∧ ∃ p : Mat K (N+N), IsPar 2 p ∧
        (∀ i : Fin N, block 2 p i = 1) ∧ x*u = p*x := by
  obtain ⟨i,j,hi,hij,hij'⟩ := pv_bad hg hs hs' hb
  obtain ⟨a,ha⟩ := hψ.ne
  let q := pivot g i
  let A := fun x : Mat K (N+N) => masked x (q+1) i.val
  let b := fun x : Mat K (N+N) => pvCol x (q+1) i
  let B := fun x : Mat K (N+N) => (masked x q (j.val+1))ᵀ
  let e : Vec K (N+N) := Pi.single j 1
  obtain ⟨F,hF,hsF⟩ := local_solve (A g)
  obtain ⟨G,hG,hsG⟩ := local_solve (B g)
  let v := fun x => Pi.single i (1:K) - pvTrunc i.val (F (A x) (b x))
  let w := fun x => pvTail q (G (B x) e)
  let u := fun x => pivotU x a (v x) (w x)
  have hA : Continuous A := pv_cont _ _
  have hB : Continuous B := (pv_cont q (j.val+1)).matrix_transpose
  have hv : ContinuousAt v g := by
    have ht : Continuous (pvTrunc (K := K) (n := N+N) i.val) := by
      apply continuous_pi
      intro l
      unfold pvTrunc
      split
      · exact continuous_apply _
      exact continuous_const
    exact (continuousAt_const (y := (Pi.single i (1:K) : Vec K (N+N)))).sub (ht.continuousAt.comp (f := fun x => F (A x) (b x))
      ((hF (b g)).comp (f := fun x => (A x,b x)) (pv_contt (q+1) i.val i).continuousAt))
  have hw : ContinuousAt w g := by
    have ht : Continuous (pvTail (K := K) (n := N+N) q) := by
      apply continuous_pi
      intro l
      unfold pvTail
      split
      · exact continuous_apply _
      exact continuous_const
    exact ht.continuousAt.comp (f := fun x => G (B x) e) ((hG e).comp (f := fun x => (B x,e)) (hB.prodMk (continuous_const (y := e))).continuousAt)
  have hu : ContinuousAt u g :=
    (pv_contU a).continuousAt.comp (f := fun x => (x, v x,w x)) (continuousAt_id.prodMk (hv.prodMk hw))
  have : LocallyCompactSpace (Mat K (N+N)) :=
    inferInstanceAs (LocallyCompactSpace (Fin (N+N) → Fin (N+N) → K))
  obtain ⟨T,hT,hTg⟩ := exists_compact_mem_nhds (u g)
  refine ⟨T,hT,?_⟩
  filter_upwards [hu.preimage_mem_nhds hTg,hA.continuousAt.eventually hsF,
    hB.continuousAt.eventually hsG] with x hx h₁ h₂
  intro hxd hprof
  have hA' : b x ∈ (A x).mulVecLin.range := by
    by_contra hn
    have h := (pv_rank x (q+1) i).1.mpr hn
    rw [hprof _ _ hi,hprof _ _ (by omega),pv_iff hg] at h
    exact Nat.not_succ_le_self _ h
  have hB' : profile x q j.val < profile x q (j.val+1) := by
    rw [hprof _ _ (by omega),hprof _ _ (by omega),pv_iff hg]
    exact hij'
  have hAx := h₁ (hprof _ _ hi) (b x) hA'
  have hBr : (B x).rank = (B g).rank := by
    unfold B
    rw [rank_transpose,rank_transpose]
    exact hprof _ _ (by omega)
  have hBx := h₂ hBr e (pv_dual x q j hB')
  have hvi : v x i = 1 := by simp [v,pvTrunc]
  have hwi (k : Fin (N+N)) (hk : k.val < j.val+1) : (w x ᵥ* x) k = e k := by
    exact (masked_dual x q _ (G (B x) e) k hk).symm.trans (congrFun hBx k)
  have hwj : (w x ᵥ* x) j = 1 := by rw [hwi j (by omega)]; simp [e]
  have hvs (k : Fin (N+N)) (hk : i.val < k.val) : v x k = 0 := by
    simp [v,pvTrunc,hk.not_gt,Pi.single_apply,show k ≠ i by omega]
  have hws (k : Fin (N+N)) (hk : k.val < j.val) : (w x ᵥ* x) k = 0 := by
    rw [hwi k (by omega)]
    simp [e,Pi.single_apply,show k ≠ j by omega]
  have hys (k : Fin (N+N)) (hk : 2*(q+1) ≤ k.val) : (x *ᵥ v x) k = 0 := by
    have hh := congrFun hAx k
    simp only [A,b,masked_apply,pvCol,hk,↓reduceIte] at hh
    simp only [v, mulVec_sub, mulVec_single_one, Pi.sub_apply, sub_eq_zero]
    exact hh.symm
  have hwt (k : Fin (N+N)) (hk : k.val < 2*q) : w x k = 0 := by
    simp [w,pvTail,hk.not_ge]
  have hpar := pv_par hxd a (v x) (w x) i j hi hij q hvs hws hys hwt
  refine ⟨u x,hx,pv_uni x a _ _ i j hi hij hvs hws,?_,_,
    hpar.1,hpar.2,pv_transfer _ _ _ _⟩
  unfold u
  rwa [pv_char ψ x a _ _ i j hi hij hvi hwj hvs hws]

end Jac65
end
end


section
noncomputable section
namespace Jac65
variable {K : Type} [Field K] {n s : ℕ} {u : Mat K n}

theorem Uni.induction (hu : Uni s u) (P : Mat K n → Prop) (h1 : P 1)
    (hs : ∀ i j : Fin n, i.val < j.val → n-s ≤ j.val → P (Jac65.shear i j (u i j)))
    (hm : ∀ x y, Uni s x → Uni s y → P x → P y → P (x*y)) : P u := by
  let D := Finset.univ.filter (fun a : Fin n × Fin n => a.1.val < a.2.val ∧ n-s ≤ a.2.val)
  let F (T : Finset (Fin n × Fin n)) : Mat K n :=
    Matrix.of fun i j => if (i,j) ∈ T then u i j else if i = j then 1 else 0
  have hF (T) : Uni s (F T) := by
    intro a b h
    simp [F,hu a b h]
  have hD : F D = u := by
    ext a b
    simp only [F,D,Matrix.of_apply,Finset.mem_filter,Finset.mem_univ,true_and]
    split
    · rfl
    · exact (hu a b (by assumption)).symm
  have aux (T : Finset (Fin n × Fin n)) (hT : T ⊆ D) : P (F T) := by
    induction T using Finset.strongInductionOn with
    | _ T ih =>
      rcases T.eq_empty_or_nonempty with h | h
      · rw [h,show F ∅ = 1 by ext; simp [F,Matrix.one_apply]]
        exact h1
      obtain ⟨⟨i,j⟩, hij,hmax⟩ := T.exists_max_image (fun a => a.1.val) h
      have he : i.val < j.val ∧ n-s ≤ j.val := (Finset.mem_filter.mp (hT hij)).2
      let T' := T.erase (i,j)
      have hj (b : Fin n) : (j,b) ∉ T' := by
        intro hb
        exact he.1.not_ge (hmax (j,b) (Finset.mem_of_mem_erase hb))
      have hsh : Jac65.shear i j (u i j) = Matrix.transvection i j (u i j) := by
        ext a b
        simp [Jac65.shear,Matrix.transvection,Matrix.single_apply,eq_comm]
      have step : F T = Jac65.shear i j (u i j) * F T' := by
        ext a b
        rw [hsh]
        by_cases ha : a = i
        · subst a
          rw [Matrix.transvection_mul_apply_same]
          have hz : F T' j b = if j = b then 1 else 0 := by simp [F,hj]
          rw [hz]
          by_cases hb : j = b
          · subst b
            simp [F,T',hij,show i ≠ j by omega]
          simp [F,T',hb,Ne.symm hb]
        rw [Matrix.transvection_mul_apply_of_ne _ _ _ _ ha]
        simp [F,T',ha]
      rw [step]
      exact hm _ _ (Uni.shear s i j _ he.1 he.2) (hF T') (hs _ _ he.1 he.2)
        (ih T' (Finset.erase_ssubset hij) ((Finset.erase_subset _ _).trans hT))
  exact hD ▸ aux D (Finset.Subset.refl D)

end Jac65
end
end


section
noncomputable section
namespace Jac65.Exact
open ValuativeRel

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] {n s : ℕ}

theorem uniBound (T : Set (Mat K n)) (hT : IsCompact T) :
    ∃ γ : ValueGroupWithZero K, 1 ≤ γ ∧ ∀ u ∈ T, ∀ i j, valuation K (u i j) ≤ γ := by
  let v := valuation K
  let γ (x : Mat K n) := 1 ⊔ Finset.univ.sup (fun ij : Fin n × Fin n => v (x ij.1 ij.2))
  have hopen (x : Mat K n) : IsOpen ((v.leAddSubgroup (γ x)) : Set K) := by
    refine AddSubgroup.isOpen_of_mem_nhds _ ((IsValuativeTopology.hasBasis_nhds_zero' K).mem_iff.mpr
      ⟨1,one_ne_zero,fun y hy => ?_⟩)
    exact (show v y < 1 from hy).le.trans le_sup_left
  let U (x : Mat K n) := { y : Mat K n | ∀ i j, v (y i j) ≤ γ x }
  have hU (x : Mat K n) : U x ∈ nhds x := by
    have h (i j : Fin n) : ∀ᶠ y : Mat K n in nhds x, v (y i j) ≤ γ x := by
      have hc : Continuous (fun y : Mat K n => y i j) := by fun_prop
      have he : x i j ∈ v.leAddSubgroup (γ x) :=
        (Finset.le_sup (f := fun ij : Fin n × Fin n => v (x ij.1 ij.2))
          (Finset.mem_univ (i,j))).trans le_sup_right
      exact (hc.tendsto x).eventually ((hopen x).eventually_mem he)
    exact Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr (h i))
  obtain ⟨t,_,ht⟩ := hT.elim_nhds_subcover U (fun x _ => hU x)
  refine ⟨1 ⊔ t.sup γ,le_sup_left,?_⟩
  intro u hu i j
  obtain ⟨x,hx,hxu⟩ := Set.mem_iUnion₂.mp (ht hu)
  exact (hxu i j).trans ((Finset.le_sup hx).trans le_sup_right)

omit [ValuativeRel K] [IsNonarchimedeanLocalField K] in
theorem uni_apply (ψ : K → ℂ) (hψ : Char ψ) (s : ℕ) (u : Mat K n) (hu : Uni s u)
    (y : Mat K n → ℂ) (hs : ∀ i j : Fin n, i.val < j.val → n-s ≤ j.val →
      (fun x => y (x * shear i j (u i j))) =
        ψ ((if n-s < j.val ∧ i.val+1 = j.val then 1 else 0) * u i j) • y) :
    ∀ x, y (x*u) = uchar ψ s u * y x := by
  apply hu.induction (fun z => ∀ x, y (x*z) = uchar ψ s z * y x)
  · intro x
    rw [mul_one,uchar_one ψ hψ,one_mul]
  · intro i j hij hj x
    rw [uchar_shear]
    exact congrFun (hs i j hij hj) x
  · intro a b ha hb hA hB x
    rw [← mul_assoc,hB,hA,uchar_mul ψ hψ ha hb,mul_left_comm,mul_assoc]

end Jac65.Exact
end
end


section
noncomputable section
namespace Jac65.Exact
variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] {n s : ℕ}

theorem avg_uni (ψ : K → ℂ) (hψ : Char ψ) {n : ℕ} (s : ℕ)
    (T : Set (Mat K n)) (hT : IsCompact T)
    (A : Submodule ℂ (Mat K n → ℂ)) (hr : Rinv A) (f : Mat K n → ℂ)
    (hf : f ∈ A) (hfix : ∀ᶠ u in nhds (1 : Mat K n), ∀ g, f (g*u)=f g) :
    ∃ y ∈ A, y - f ∈ relDer ψ s A ∧
      (y,(1:ℂ)) ∈ Submodule.span ℂ {p : (Mat K n → ℂ) × ℂ |
        ∃ u, Uni s u ∧ (∀ x, y (x*u) = uchar ψ s u * y x) ∧ p = ((fun x => (uchar ψ s u)⁻¹ * f (x*u)),1)} ∧
      ∀ u ∈ T, Uni s u → ∀ x, y (x*u) = uchar ψ s u * y x := by
  obtain ⟨γ,hγ,hb⟩ := uniBound T hT

  obtain ⟨L,hL,hA,hR⟩ := avg (S ψ s γ n) (inj hψ hγ) _ (finite_orb hψ hγ f hfix) (stab_orb _ f)
  have hy := hR A _ (sta hψ A hr) f hf
  have hfix' (u : Mat K n) (hu : Jac65.Exact.T ψ s u ∈ S ψ s γ n) :
      (fun x => L f (x*u)) = uchar ψ s u • (L f) := by
    have he := (hL _ hu f (mem_orb _ _)).2
    change (uchar ψ s u)⁻¹ • (fun x => L f (x*u)) = L f at he
    exact (inv_smul_eq_iff₀ (show uchar ψ s u ≠ 0 from hψ.nz _)).mp he
  refine ⟨L f,hy.1,hy.2,?_,?_⟩
  · refine (Submodule.span_le.mpr ?_) (hA f)
    rintro _ ⟨g,hg,rfl⟩
    obtain ⟨u,_,hu,rfl⟩ := repr hψ hγ hg
    apply Submodule.subset_span
    exact ⟨u, hu, fun x => congrFun (hfix' u hg) x, rfl⟩
  · intro u hut hu
    refine uni_apply ψ hψ s u hu (L f) ?_
    intro i j hij hj
    rw [← uchar_shear ψ s i j (u i j)]
    exact hfix' _ (Submonoid.subset_closure ⟨i,j,u i j,hij,hj,hb u hut i j,rfl⟩)

end Jac65.Exact
end
end


section
noncomputable section
namespace Jac65
open Filter Topology
variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] {N : ℕ} {ψ : K → ℂ}
    {s : ℕ} {r : K → ℝ} {χ : Fin N → K → ℂ} {f : Mat K (N+N) → ℂ}

def GoodSpace (r : K → ℝ) (χ : Fin N → K → ℂ) :
    Submodule ℂ (Mat K (N+N) → ℂ) := {
  carrier := {y | induced r χ 2 y ∧
    ∀ g, level N g < midlevel N → y g = 0}
  zero_mem' := ⟨(IndSpace r χ 2 _).zero_mem,fun _ _ => rfl⟩, add_mem' := fun hx hy => ⟨(IndSpace r χ 2 _).add_mem hx.1 hy.1,
    fun g h => by simp [hx.2 g h,hy.2 g h]⟩
  smul_mem' := fun a _ hx => ⟨(IndSpace r χ 2 _).smul_mem a hx.1,fun g h => by simp [hx.2 g h]⟩
}

lemma bad_levels (hψ : Char ψ) (hr : r 1 = 1) (hχ : Chars χ)
    (hs : N ≤ s) (hs' : s ≤ N+N) (hf : induced r χ 2 f)
    (k : ℕ) (hc : ∀ g, GoodOrb N s g → level s g < k → f g = 0) :
    ∃ y, induced r χ 2 y ∧ y - f ∈ relDer ψ s {z | induced r χ 2 z} ∧
      (∀ g, level s g < k → y g = 0) ∧
      (∀ g, GoodOrb N s g → y g ≠ 0 → ∃ u, Uni s u ∧ f (g*u) ≠ 0) := by
  induction k with
  | zero =>
    refine ⟨f,hf,by rw [sub_self]; exact Submodule.zero_mem _,fun _ h => by omega,?_⟩
    exact fun g _ hg => ⟨1, Uni.one K _ s,by simpa using hg⟩
  | succ k ih =>
    obtain ⟨y,hy,hm,hl,he⟩ := ih (fun g hg h => hc _ hg (by omega))
    have hcy (g) (hg : GoodOrb N s g) (h : level s g ≤ k) : y g = 0 := by
      by_contra h'
      obtain ⟨u,hu,hn⟩ := he _ hg h'
      apply hn
      apply hc _ (good_mul hg hu)
      rw [level_eq (g := g*u) (h := g) (s := s)
        (fun q j hj => profile_uni g u s q j hu hj)]
      omega
    obtain ⟨z,hz,hzm,hzl,hze⟩ := bad_step (bad_local ψ hψ N s hs hs') profile_lsc
      (Exact.avg_uni ψ hψ s) hr hχ hy hl hcy
    refine ⟨z,hz,?_,fun g hg => hzl g (by omega),?_⟩
    · simpa only [sub_add_sub_cancel] using Submodule.add_mem _ hzm hm
    intro g hg hn
    obtain ⟨u,hu,hu'⟩ := hze _ hg hn
    obtain ⟨v,hv,hv'⟩ := he _ (good_mul hg hu) hu'
    exact ⟨u*v,hu.mul hv,by rwa [← mul_assoc]⟩

lemma van_of_bad (hψ : Char ψ) (hr : r 1 = 1) (hχ : Chars χ)
    (hs : N ≤ s) (hs' : s ≤ N+N) (hf : induced r χ 2 f)
    (hc : ∀ g, GoodOrb N s g → f g = 0) :
    f ∈ relDer ψ s {z | induced r χ 2 z} := by
  obtain ⟨y,_,hm,hl,_⟩ := bad_levels hψ hr hχ hs hs' hf
    ((N+N+1)*(N+N+1)*(N+N)+1) (fun g h _ => hc g h)
  have he : y = 0 := funext fun g => hl g (Nat.lt_succ_of_le (level_bound s g))
  rw [he,zero_sub,Submodule.neg_mem_iff] at hm
  exact hm

theorem above_top (hψ : Char ψ) (hr : r 1 = 1) (hχ : Chars χ)
    (hs : N < s) (hs' : s ≤ N+N) (hf : induced r χ 2 f) :
    f ∈ relDer ψ s {z | induced r χ 2 z} :=
  van_of_bad hψ hr hχ hs.le hs' hf (fun _ hg => (hs.ne hg.1.symm).elim)

lemma reduce_top (hψ : Char ψ) (hr : r 1 = 1) (hχ : Chars χ)
    (hf : induced r χ 2 f) :
    ∃ y ∈ GoodSpace r χ, y - f ∈ relDer ψ N {z | induced r χ 2 z} := by
  obtain ⟨y,hy,hm,hl,_⟩ := bad_levels hψ hr hχ (s := N) le_rfl (by omega) hf
    (midlevel N) (fun g h hl => ((good_level h).not_lt hl).elim)
  exact ⟨y,⟨hy,hl⟩,hm⟩
end Jac65
end
end


section
noncomputable section
namespace Jac65
variable {K : Type} [Field K] {N : ℕ}

lemma profile_lift (g : Mat K (N+N)) (d : Mat K N) (hd : d.det ≠ 0) (q j : ℕ)
    (hj : N ≤ j) : profile (g*lift N d) q j = profile g q j := by
  have hm (d : Mat K N) (g : Mat K (N+N)) :
      masked (g*lift N d) q j = masked g q j * lift N d := by
    ext i k
    by_cases h : k.val < j
    · simp only [masked,Matrix.of_apply,Matrix.mul_apply,h,and_true]
      by_cases hi : 2*q ≤ i.val
      · rw [ite_eq_left hi]
        refine Finset.sum_congr rfl fun t _ => ?_
        by_cases ht : t.val < j
        · simp [ht,hi]
        rw [lift_low _ (show N ≤ t.val by omega),ite_eq_right (show t ≠ k by omega)]
        simp
      simp [hi]
    simp [masked,h,Matrix.mul_apply,lift_right _ _ (show N ≤ k.val by omega),mul_ite]
  unfold profile
  rw [hm]
  apply le_antisymm (Matrix.rank_mul_le_left _ _)
  have h := Matrix.rank_mul_le_left (masked g q j * lift N d) (lift N d⁻¹)
  rw [mul_assoc,← lift_mul,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd),lift_one,
    mul_one] at h
  exact h

variable [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    {ψ : K → ℂ} {r : K → ℝ} {χ : Fin N → K → ℂ}
    {f : Mat K (N+N) → ℂ}

lemma good_lift (hf : f ∈ GoodSpace r χ) (d : Mat K N) (hd : d.det ≠ 0) :
    (fun x => f (x * lift N d)) ∈ GoodSpace r χ := by
  refine ⟨ind_right _ _ _ _ _ (lift_det N hd) _ hf.1,fun g hg => hf.2 _ ?_⟩
  exact (level_eq (s := N) (fun q j hj => profile_lift g d hd q j (by omega))).trans_lt hg

lemma rel_col (hψ : Char ψ) (i : Fin (N+N)) (hi : N ≤ i.val) (x : Vec K N)
    (hf : induced r χ 2 f) :
    (fun z => f (z * col i x)) - f ∈ relDer ψ N {z | induced r χ 2 z} := by
  revert f
  apply vec_ind (P := fun t => ∀ f, induced r χ 2 f →
    (fun z => f (z * col i t)) - f ∈ relDer ψ N {z | induced r χ 2 z})
  · intro f _; simp [col_zero]
  · intro j t f hf
    rw [col_single]
    have hp : ¬ (N+N-N < i.val ∧ (j.castAdd N).val+1 = i.val) := by
      simp only [Fin.val_castAdd]; omega
    apply Submodule.subset_span
    refine ⟨j.castAdd N,i,t,f,hf,⟨by simp;omega,by omega⟩,?_⟩
    rw [ite_eq_right hp,zero_mul,hψ.zero,one_smul]
  intro u v h₁ h₂ f hf
  have h := h₁ (fun z => f (z * col i v)) (ind_right r χ 2 _ _ (col_det _ hi v) _ hf)
  simpa only [col_add _ hi,sub_add_sub_cancel,mul_assoc] using
    Submodule.add_mem _ h (h₂ f hf)

lemma rel_lift (hψ : Char ψ) (d : Mat K N) (hd : d.det ≠ 0)
    (hf : f ∈ relDer ψ N {z | induced r χ 2 z}) :
    (fun x => f (x * lift N d)) ∈ relDer ψ N {z | induced r χ 2 z} := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨i,j,t,v,hv,⟨hi,hj⟩,rfl⟩ := hf
    have hg : induced r χ 2 (fun x => v (x * lift N d)) :=
      ind_right _ _ _ _ _ (lift_det N hd) _ hv
    have hj' : N ≤ j.val := by omega
    by_cases h : N ≤ i.val
    · apply Submodule.subset_span
      refine ⟨i,j,t,_,hg,⟨hi,hj⟩,?_⟩
      funext z
      simp only [Pi.sub_apply,Pi.smul_apply,mul_assoc,GLAux.tail d i j h hj']
    let a : Fin N := ⟨i.val,by omega⟩
    have hs : shear i j t = col j (Pi.single a t) := (col_single j a t).symm
    have hz : ¬ (N+N-N < j.val ∧ i.val+1 = j.val) := by omega
    have hc := rel_col hψ j hj' (d.mulVec (Pi.single a t)) hg
    rw [hs,ite_eq_right hz,zero_mul,hψ.zero,one_smul]
    convert hc using 1
    funext z
    simp only [Pi.sub_apply,mul_assoc,gl_col d _ hj']
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ h₁ h₂ => exact Submodule.add_mem _ h₁ h₂
  | smul c _ _ h => exact Submodule.smul_mem _ c h

def TopCore (r : K → ℝ) (ψ : K → ℂ) (N : ℕ) (χ : Fin N → K → ℂ) :=
  ∃ D : GoodSpace r χ →ₗ[ℂ] (Mat K N → ℂ),
    (∀ f, induced r χ 1 (D f)) ∧
    (∀ y, induced r χ 1 y → ∃ f, D f = y) ∧
    (∀ f, D f = 0 ↔ f.val ∈ relDer ψ N {z | induced r χ 2 z}) ∧
    ∀ g : Mat K N, ∀ hg : g.det ≠ 0, ∀ f : GoodSpace r χ,
      D ⟨_, good_lift f.2 g hg⟩ = twist r N g • (fun x => D f (x*g))


theorem top_of_core (hψ : Char ψ) (hr : r 1 = 1) (hχ : Chars χ)
    (hcore : TopCore r ψ N χ) : TopDerivative r ψ N χ := by
  let S := IndSpace r χ 2 (N+N)
  let W := GoodSpace r χ
  let J := relDer (n := N+N) ψ N {z | induced r χ 2 z}
  obtain ⟨D,himage,honto,hker,hint⟩ := hcore
  have liftRep (f : S) : ∃ y : W, y.val - f.val ∈ J := by
    obtain ⟨y,hy,h⟩ := reduce_top hψ hr hχ (show induced r χ 2 f.val from f.2)
    exact ⟨⟨y,hy⟩,h⟩
  choose rep hrep using liftRep
  have uniq (f : S) (v : W) (h : v.val - f.val ∈ J) : D (rep f) = D v := by
    rw [← sub_eq_zero,← map_sub,hker]
    simpa only [sub_sub_sub_cancel_right] using! J.sub_mem (hrep f) h
  let d : S →ₗ[ℂ] (Mat K N → ℂ) := {
    toFun := fun f => D (rep f)
    map_add' := fun f g => by
      rw [← map_add]
      apply uniq
      change (rep f).val + (rep g).val - (f.val+g.val) ∈ J
      rw [add_sub_add_comm]
      exact J.add_mem (hrep _) (hrep _)
    map_smul' := fun c f => by
      rw [RingHom.id_apply,← map_smul]
      apply uniq
      change c • (rep f).val - c • f.val ∈ J
      rw [← smul_sub]
      exact J.smul_mem _ (hrep _) }
  obtain ⟨D',hD'⟩ := d.exists_extend
  have eq (f : S) : D' f.val = D (rep f) := DFunLike.congr_fun hD' f
  have eq' (f : W) : D' f.val = D f := by
    let g : S := ⟨f.val,f.2.1⟩
    exact (eq g).trans (uniq g f (by simp [g]))
  refine ⟨fun s hs hs' f hf => above_top hψ hr hχ hs hs' hf,D',?_,?_,?_,?_⟩
  · intro f hf
    exact (eq ⟨f,hf⟩).symm ▸ himage (rep ⟨f,hf⟩)
  · intro y hy
    obtain ⟨f,hf⟩ := honto y hy
    exact ⟨f.val,f.2.1,(eq' f).trans hf⟩
  · intro f hf
    let z : S := ⟨f,hf⟩
    change D' z.val = 0 ↔ z.val ∈ J
    rw [eq,hker]
    exact ⟨fun h => by simpa using J.sub_mem h (hrep z),
      fun h => by simpa using J.add_mem (hrep z) h⟩
  intro g hg f hf
  let z : S := ⟨f,hf⟩
  let z' : S := ⟨fun x => f (x * lift N g),ind_right _ _ _ _ _ (lift_det N hg) _ hf⟩
  let y : W := ⟨_,good_lift (rep z).2 g hg⟩
  have hy : y.val - z'.val ∈ J := rel_lift hψ g hg (hrep z)
  change D' z'.val = twist r N g • (fun x => D' z.val (x*g))
  rw [eq,eq,uniq z' y hy]
  exact hint g hg (rep z)

end Jac65
end
end


section
noncomputable section
namespace Jac65
variable {K : Type} [Field K] {N : ℕ}

def evenRow (i : Fin N) : Fin (N+N) := ⟨2*i.val,by omega⟩
def oddRow (i : Fin N) : Fin (N+N) := ⟨2*i.val+1,by omega⟩
def TailShape (T : Mat K N) : Prop := ∀ i j, i.val+j.val < N → T i j = 0

def chart (h T q : Mat K N) : Mat K (N+N) :=
  Matrix.of fun i j =>
    let a : Fin N := ⟨i.val/2,by omega⟩
    if hj : j.val < N then
      if i.val % 2 = 0 then h a ⟨j.val,hj⟩ else 0
    else
      let b : Fin N := ⟨j.val-N,by omega⟩
      if i.val % 2 = 0 then (T*q) a b else q a.rev b

lemma chart_ea (h T q : Mat K N) (i j : Fin N) :
    chart h T q (evenRow i) (j.castAdd N) = h i j := by
  simp [chart,evenRow]
lemma chart_oa (h T q : Mat K N) (i j : Fin N) :
    chart h T q (oddRow i) (j.castAdd N) = 0 := by
  simp [chart,oddRow,Nat.add_mod]
lemma chart_eb (h T q : Mat K N) (i j : Fin N) :
    chart h T q (evenRow i) (j.natAdd N) = (T*q) i j := by
  simp [chart,evenRow]
lemma chart_ob (h T q : Mat K N) (i j : Fin N) :
    chart h T q (oddRow i) (j.natAdd N) = q i.rev j := by
  have hdiv : (2*i.val+1)/2 = i.val := by omega
  simp [chart,oddRow,Nat.add_mod,hdiv]

def ChartLocal (K : Type) [Field K] [TopologicalSpace K] (N : ℕ) :=
  ∀ g : Mat K (N+N), g.det ≠ 0 → GoodOrb N N g →
  ∃ (p : Mat K (N+N) → Mat K (N+N)) (h T q : Mat K (N+N) → Mat K N),
    ContinuousAt p g ∧ ContinuousAt h g ∧ ContinuousAt T g ∧ ContinuousAt q g ∧
    ∀ᶠ x in nhds g, x.det ≠ 0 → GoodOrb N N x →
      IsPar 2 (p x) ∧ (h x).det ≠ 0 ∧ TailShape (T x) ∧ Uni N (q x) ∧
        p x * x = chart (h x) (T x) (q x)
end Jac65
end
end


section
noncomputable section
namespace Jac65
open Matrix
variable {K : Type} [Field K] {N : ℕ}

lemma pv_rows (k : Fin (N+N)) : ∃ i : Fin N, k = evenRow i ∨ k = oddRow i := by
  refine ⟨⟨k.val/2,by omega⟩, ?_⟩
  simp only [evenRow,oddRow,Fin.ext_iff]
  omega

def pvUn (r q : Mat K N) : Mat K (N+N) := Matrix.of fun i j =>
  if hi : i.val < N then
    if hj : j.val < N then (1 : Mat K N) ⟨i.val,hi⟩ ⟨j.val,hj⟩
    else r ⟨i.val,hi⟩ ⟨j.val-N,by omega⟩
  else
    if hj : j.val < N then 0
    else q ⟨i.val-N,by omega⟩ ⟨j.val-N,by omega⟩

lemma pvUn_aa (r q : Mat K N) (i j : Fin N) :
    pvUn r q (i.castAdd N) (j.castAdd N) = (1 : Mat K N) i j := by simp [pvUn]; rfl
lemma pvUn_ab (r q : Mat K N) (i j : Fin N) :
    pvUn r q (i.castAdd N) (j.natAdd N) = r i j := by simp [pvUn]
lemma pvUn_ba (r q : Mat K N) (i j : Fin N) :
    pvUn r q (i.natAdd N) (j.castAdd N) = 0 := by simp [pvUn]
lemma pvUn_bb (r q : Mat K N) (i j : Fin N) :
    pvUn r q (i.natAdd N) (j.natAdd N) = q i j := by simp [pvUn]

lemma pvUn_uni (r q : Mat K N) (hq : Uni N q) : Uni N (pvUn r q) := by
  intro i j h
  induction i using Fin.addCases <;> induction j using Fin.addCases
  · rw [pvUn_aa,Matrix.one_apply]
    simp
  · simp only [Fin.val_castAdd,Fin.val_natAdd] at h
    omega
  · rw [pvUn_ba,ite_eq_right]
    intro h
    have := congrArg Fin.val h
    simp only [Fin.val_natAdd, Fin.val_castAdd] at this
    omega
  rw [pvUn_bb,hq _ _ (by simp only [Fin.val_natAdd] at h; omega)]
  simp

lemma pvUn_factor (h T q : Mat K N) (hh : h.det ≠ 0) :
    chart h T q = chart h 0 1 * pvUn (h⁻¹ * (T*q)) q := by
  ext k l
  obtain ⟨i,rfl|rfl⟩ := pv_rows k
  · induction l using Fin.addCases
    · rw [chart_ea,Matrix.mul_apply,Fin.sum_univ_add]
      simp only [chart_ea,chart_eb,pvUn_aa,pvUn_ba]
      simp [Matrix.one_apply,mul_ite]
    · rw [Matrix.mul_apply,Fin.sum_univ_add,chart_eb]
      simp only [chart_ea,chart_eb,pvUn_ab,pvUn_bb,Matrix.zero_apply,
        zero_mul, Finset.sum_const_zero,add_zero]
      rw [← Matrix.mul_apply,← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hh),
        Matrix.one_mul]
  induction l using Fin.addCases
  · rw [chart_oa,Matrix.mul_apply,Fin.sum_univ_add]
    simp only [chart_oa,pvUn_ba]
    simp
  rw [chart_ob,Matrix.mul_apply,Fin.sum_univ_add]
  simp only [chart_oa,chart_ob,pvUn_bb]
  simp [Matrix.one_apply,ite_mul]

lemma chart_base_det (h : Mat K N) (hh : h.det ≠ 0) : (chart h 0 1).det ≠ 0 := by
  apply IsUnit.ne_zero
  rw [← Matrix.isUnit_iff_isUnit_det,← Matrix.mulVec_injective_iff_isUnit]
  intro v w hvw
  have he : h.mulVec (fun i => v (Fin.castAdd N i)) =
      h.mulVec (fun i => w (Fin.castAdd N i)) := by
    funext i
    have hh' := congrFun hvw (evenRow i)
    simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_add,chart_ea,chart_eb] at hh'
    simpa [Matrix.mulVec,dotProduct] using hh'
  have hinj := (Matrix.mulVec_injective_iff_isUnit.mpr
    (h.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hh))) he
  funext l
  induction l using Fin.addCases with
  | left i => exact congrFun hinj i
  | right i =>
    have hh' := congrFun hvw (oddRow i.rev)
    simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_add,chart_oa,chart_ob] at hh'
    simpa [Matrix.one_apply,ite_mul] using hh'

def chartUni (h T q : Mat K N) : Mat K (N+N) := pvUn (h⁻¹ * (T*q)) q

theorem chart_uniform (h T q : Mat K N) (hh : h.det ≠ 0) (hq : Uni N q) :
    Uni N (chartUni h T q) ∧ chart h T q = chart h 0 1 * chartUni h T q :=
  ⟨pvUn_uni _ _ hq, pvUn_factor _ _ _ hh⟩

theorem chartUni_cont [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (h T q : Mat K N) (hh : h.det ≠ 0) :
    ContinuousAt (fun a : Mat K N × Mat K N × Mat K N => chartUni a.1 a.2.1 a.2.2) (h,T,q) := by
  have hv : Continuous (fun v : Mat K N × Mat K N => pvUn v.1 v.2) := by
    apply continuous_matrix
    intro i j
    simp only [pvUn,Matrix.of_apply]
    split_ifs <;> first | exact continuous_const | exact continuous_fst.matrix_elem _ _
                        | exact continuous_snd.matrix_elem _ _
  have hinv : ContinuousAt Inv.inv h := by
    apply continuousAt_matrix_inv
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hh
  have h1 : ContinuousAt (fun p : Mat K N × Mat K N × Mat K N => p.1⁻¹) (h,T,q) :=
    ContinuousAt.comp (f := Prod.fst) (x := (h,T,q)) hinv continuous_fst.continuousAt
  have h2 : Continuous (fun p : Mat K N × Mat K N × Mat K N => p.2.1 * p.2.2) :=
    continuous_snd.fst.mul continuous_snd.snd
  exact ContinuousAt.comp (x := (h,T,q))
    (f := fun p : Mat K N × Mat K N × Mat K N => (p.1⁻¹ * (p.2.1 * p.2.2),p.2.2))
    hv.continuousAt ((h1.mul h2.continuousAt).prodMk continuous_snd.snd.continuousAt)

theorem chartUni_char (ψ : K → ℂ) (h T q : Mat K N) :
    uchar ψ N (chartUni h T q) = uchar ψ N q := by
  unfold uchar
  congr 1
  let e : Fin (N-1) → Fin (N+N-1) := fun i => ⟨N+i.val,by omega⟩
  have hinj : Function.Injective e := by
    intro i j hij
    simp only [e,Fin.ext_iff] at hij
    omega
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image e))]
  · rw [Finset.sum_image hinj.injOn]
    apply Finset.sum_congr rfl
    intro i _
    simp only [e,dite_eq_left (show N+N-N ≤ N+i.val ∧ N+i.val+1 < N+N by omega),
      dite_eq_left (show N-N ≤ i.val ∧ i.val+1 < N by omega)]
    exact pvUn_bb _ _ ⟨i.val,by omega⟩ ⟨i.val+1,by omega⟩
  intro i _ hi
  rw [dite_eq_right]
  intro h
  apply hi
  exact Finset.mem_image.mpr ⟨⟨i.val-N,by omega⟩,Finset.mem_univ _,Fin.ext (by simp only [e]; omega)⟩

end Jac65
end
end


section
noncomputable section
namespace Jac65
variable {K : Type} [Field K] {N : ℕ}

abbrev TailIdx (N : ℕ) := {ij : Fin N × Fin N // N ≤ ij.1.val + ij.2.val}
abbrev UpIdx (N : ℕ) := {ij : Fin N × Fin N // ij.1.val < ij.2.val}
abbrev Var (K : Type) (N : ℕ) := (TailIdx N → K) × (UpIdx N → K)

def tmat (x : TailIdx N → K) : Mat K N := Matrix.of fun i j =>
  if h : N ≤ i.val + j.val then x ⟨(i,j),h⟩ else 0
def qmat (y : UpIdx N → K) : Mat K N := Matrix.of fun i j =>
  if h : i.val < j.val then y ⟨(i,j),h⟩ else if i = j then 1 else 0
def tvec (T : Mat K N) : TailIdx N → K := fun i => T i.val.1 i.val.2
def qvec (q : Mat K N) : UpIdx N → K := fun i => q i.val.1 i.val.2

lemma tmat_shape (x : TailIdx N → K) : TailShape (tmat x) := by
  intro i j h
  simp [tmat,not_le.mpr h]

lemma qmat_uni (y : UpIdx N → K) : Uni N (qmat y) := by
  intro i j h
  simp only [qmat,Matrix.of_apply,dite_eq_right (show ¬i.val < j.val by omega)]

@[simp] theorem tvec_tmat (x : TailIdx N → K) : tvec (tmat x) = x := by
  funext i; simp [tvec,tmat,i.property]

@[simp] theorem qvec_qmat (y : UpIdx N → K) : qvec (qmat y) = y := by
  funext i; simp only [qvec,qmat,Matrix.of_apply,dite_eq_left i.property]

lemma tmat_tvec {T : Mat K N} (ht : TailShape T) : tmat (tvec T) = T := by
  ext i j
  simp only [tmat,Matrix.of_apply]
  split
  · rfl
  · exact (ht i j (by omega)).symm

lemma qmat_qvec {q : Mat K N} (hq : Uni N q) : qmat (qvec q) = q := by
  ext i j
  simp only [qmat,Matrix.of_apply]
  split
  · rfl
  · exact (hq i j (by omega)).symm

def Var.shear (v : Mat K N) (X : Mat K N → Mat K N) (a : Var K N) : Var K N :=
  (a.1 + tvec (X (qmat a.2)), qvec (qmat a.2 * v))

variable [TopologicalSpace K]
lemma tmat_cont : Continuous (tmat (K := K) (N := N)) := by
  apply continuous_matrix
  intro i j
  simp only [tmat,Matrix.of_apply]
  split
  · exact continuous_apply _
  · exact continuous_const

lemma qmat_cont : Continuous (qmat (K := K) (N := N)) := by
  apply continuous_matrix
  intro i j
  simp only [qmat,Matrix.of_apply]
  split
  · exact continuous_apply _
  · exact continuous_const

omit [Field K] in
lemma tvec_cont : Continuous (tvec (K := K) (N := N)) :=
  continuous_pi fun i => continuous_id.matrix_elem i.val.1 i.val.2

omit [Field K] in
lemma qvec_cont : Continuous (qvec (K := K) (N := N)) :=
  continuous_pi fun i => continuous_id.matrix_elem i.val.1 i.val.2

end Jac65
end
end


section
noncomputable section
namespace Jac65
variable {K : Type} [Field K] {N : ℕ}

def Var.scale (p : Mat K N) (a : Var K N) : Var K N := (tvec (p * tmat a.1), a.2)

def modulus (r : K → ℝ) (p : Mat K N) : ℂ := ∏ i, (r (p i i) : ℂ)^i.val

end Jac65
end
end


section
namespace Osc64
open MeasureTheory Filter Topology Matrix
variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] {n : ℕ}

theorem fix_on {T Y : Type} [TopologicalSpace T] [TopologicalSpace Y]
    (t : T) (f : Y → ℂ) (hl : IsLocallyConstant f)
    (hs : HasCompactSupport f) (v : T → Y → Y)
    (hc : Continuous (fun p : T × Y => v p.1 p.2)) (h : ∀ x, v t x = x) :
    ∀ᶠ a in 𝓝 t, ∀ x ∈ tsupport f, f (v a x) = f x := by
  apply IsCompact.eventually_forall_of_forall_eventually hs
  intro y _
  have hf := (IsLocallyConstant.iff_eventually_eq f).mp hl y
  have hv : Tendsto (fun p : T × Y => v p.1 p.2) (𝓝 (t,y)) (𝓝 y) := by
    simpa only [h] using hc.tendsto (t,y)
  filter_upwards [hv.eventually hf, (continuous_snd.tendsto (t,y)).eventually hf]
    with z h1 h2
  exact h1.trans h2.symm

theorem mat_fix {f : R K n} (hf : S f) :
    ∀ᶠ d in 𝓝 (1 : D K n), d.det ≠ 0 → ∀ x, f (d⁻¹ *ᵥ x) = f x := by
  have hfwd := fix_on (1 : D K n) f hf.1 hf.2 (fun d x => d *ᵥ x)
    (continuous_fst.matrix_mulVec continuous_snd) (fun _ => one_mulVec _)
  have hi : Tendsto (fun d : D K n => d⁻¹) (𝓝 1) (𝓝 1) := by
    have h : ContinuousAt Inv.inv (1 : D K n) :=
      continuousAt_matrix_inv _ (by
        rw [show (Ring.inverse : K → K) = Inv.inv from funext Ring.inverse_eq_inv]
        exact continuousAt_inv₀ (by simp))
    simpa using h.tendsto
  filter_upwards [hfwd,hi.eventually hfwd] with d h1 h2
  intro hd x
  by_cases h : f x = 0
  · by_cases h' : f (d⁻¹ *ᵥ x) = 0
    · exact h'.trans h.symm
    have he := h1 (d⁻¹ *ᵥ x) (subset_tsupport _ h')
    rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd), one_mulVec] at he
    exact he.symm
  exact h2 x (subset_tsupport _ h)

theorem trans_fix {f : R K n} (hf : S f) :
    ∀ᶠ a in 𝓝 (0 : X K n), ∀ x, f (x+a) = f x := by
  have ht := fix_on (0 : X K n) f hf.1 hf.2 (fun a x => x+a)
    (continuous_snd.add continuous_fst) (fun x => add_zero x)
  have hm : Tendsto (fun a : X K n => -a) (𝓝 0) (𝓝 0) := by
    simpa using (show Continuous (fun a : X K n => -a) from continuous_id.neg).tendsto 0
  filter_upwards [ht,hm.eventually ht] with a ha hb
  intro x
  by_cases h : f x = 0
  · by_cases h' : f (x+a) = 0
    · exact h'.trans h.symm
    have he := hb (x+a) (subset_tsupport _ h')
    rw [← sub_eq_add_neg, add_sub_cancel_right] at he
    exact he.symm
  exact ha x (subset_tsupport _ h)

theorem abs_fix [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [μ.IsAddHaarMeasure]
    (U : Set K) (hu : IsOpen U) (hc : IsCompact U) (hn : U.Nonempty) :
    ∀ᶠ d in 𝓝 (1 : K), Osc61.absK μ U d = 1 := by
  have hs : ∀ᶠ d in 𝓝 (1 : K), ∀ x ∈ U, d * x ∈ U := by
    apply hc.eventually_forall_of_forall_eventually
    intro x hx
    exact (continuous_mul.tendsto (1,x)).eventually (hu.mem_nhds (by simpa using hx))
  have hi : Tendsto (fun d : K => d⁻¹) (𝓝 1) (𝓝 1) := by
    simpa using (continuousAt_inv₀ (one_ne_zero : (1 : K) ≠ 0)).tendsto
  filter_upwards [hs,hi.eventually hs,eventually_ne_nhds (one_ne_zero : (1:K) ≠ 0)] with d hd he hd0
  have h : (fun x => d*x) '' U = U := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact hd y hy
    · intro hx
      exact ⟨d⁻¹*x,he x hx,mul_inv_cancel_left₀ hd0 _⟩
  unfold Osc61.absK
  rw [h,div_self]
  exact (ENNReal.toReal_pos (hu.measure_pos μ hn).ne' (hc.measure_lt_top.ne)).ne'

end Osc64
end


section
noncomputable section
namespace Jac65
open MeasureTheory Filter Topology
variable {K : Type} [Field K] {b l N : ℕ}

theorem block_one (h : (b=1 ∧ l=N) ∨ (b=2 ∧ l=N+N)) (i : Fin N) :
    block b (1 : Mat K l) i = 1 := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · simp [block,get]
  · have hi : i.val * 2 < N+N := by omega
    have hi' : i.val * 2 + 1 < N+N := by omega
    simp [block,get,hi,hi',Matrix.one_apply,Fin.ext_iff]

theorem block_mul {p q : Mat K l} (h : (b=1 ∧ l=N) ∨ (b=2 ∧ l=N+N))
    (hp : IsPar b p) (hq : IsPar b q) (i : Fin N) :
    block b (p*q) i = block b p i * block b q i := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · simp only [block,get,mul_one,↓reduceIte,i.isLt, Matrix.mul_apply]
    apply Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
    intro k _ hk
    rcases lt_or_gt_of_ne hk with h|h
    · rw [hp.2 i k (by omega),zero_mul]
    rw [hq.2 k i (by omega),mul_zero]
  · have hi : i.val * 2 < N+N := by omega
    have hi' : i.val * 2 + 1 < N+N := by omega
    let u : Fin (N+N) := ⟨_,hi⟩
    let v : Fin (N+N) := ⟨_,hi'⟩
    have huv : u ≠ v := by simp [u,v,Fin.ext_iff]
    have hm (x y : Fin (N+N)) (hx : x.val/2 = i.val) (hy : y.val/2 = i.val) :
        (p*q) x y = p x u * q u y + p x v * q v y := by
      rw [Matrix.mul_apply,← Finset.sum_subset (Finset.subset_univ ({u,v} : Finset (Fin (N+N))))]
      · simp [huv]
      intro k _ hk
      simp only [Finset.mem_insert,Finset.mem_singleton,u,v,Fin.ext_iff] at hk
      by_cases h : k.val/2 < i.val
      · rw [hp.2 x k (by omega),zero_mul]
      rw [hq.2 k y (by omega),mul_zero]
    have hu : u.val/2 = i.val := by simp [u]
    have hv : v.val/2 = i.val := by simp only [v]; omega
    have hget (g : Mat K (N+N)) : block 2 g i = g u u * g v v - g u v * g v u := by
      simp [block,get,u,v,hi,hi']
    rw [hget,hget,hget,hm u u hu hu,hm v v hv hv,hm u v hu hv,hm v u hv hu]
    ring

theorem block_ne {p : Mat K l} (h : (b=1 ∧ l=N) ∨ (b=2 ∧ l=N+N))
    (hp : IsPar b p) (i : Fin N) : block b p i ≠ 0 := by
  apply left_ne_zero_of_mul_eq_one (b := block b p⁻¹ i)
  rw [←block_mul h hp hp.inv,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hp.1),block_one h]

variable [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]

variable (μ : Measure K) [μ.IsAddHaarMeasure] (U : Set K) (hu : IsOpen U) (huc : IsCompact U)
   (hun : U.Nonempty) (χ : Fin N → K → ℂ) (hχ : Chars χ)

include hu huc hun hχ

theorem mult_mul (hbl : (b=1 ∧ l=N) ∨ (b=2 ∧ l=N+N)) {p q : Mat K l}
    (hp : IsPar b p) (hq : IsPar b q) :
    multiplier (absK μ U) χ b (p*q) = multiplier (absK μ U) χ b p * multiplier (absK μ U) χ b q := by
  unfold multiplier
  rw [←Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl ?_
  intro i _
  have hp' := block_ne hbl hp i
  have hq' := block_ne hbl hq i
  unfold absK
  change χ i _ * (Real.sqrt (Osc61.absK μ U _) : ℂ) ^ _ =
    (χ i _ * (Real.sqrt (Osc61.absK μ U _) : ℂ) ^ _) *
    (χ i _ * (Real.sqrt (Osc61.absK μ U _) : ℂ) ^ _)
  rw [block_mul hbl hp hq,(hχ i).2.2.1 _ _ hp' hq',Osc61.absK_mul μ U hu huc hun hp' hq',
    Real.sqrt_mul (Osc61.absK_pos μ U hu huc hun hp').le,Complex.ofReal_mul,mul_zpow,mul_mul_mul_comm]

theorem mult_ne (hbl : (b=1 ∧ l=N) ∨ (b=2 ∧ l=N+N)) {p : Mat K l} (hp : IsPar b p) :
    multiplier (absK μ U) χ b p ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  have hi := block_ne hbl hp i
  exact mul_ne_zero ((hχ i).2.1 _ hi)
    (zpow_ne_zero _ (Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr (Osc61.absK_pos μ U hu huc hun hi)).ne'))

theorem mult_lc (hbl : (b=1 ∧ l=N) ∨ (b=2 ∧ l=N+N)) :
    ∀ᶠ p in 𝓝 (1 : Mat K l), multiplier (absK μ U) χ b p = 1 := by
  have haux (i : Fin N) : Tendsto (fun p : Mat K l => block b p i) (𝓝 1) (𝓝 1) := by
    have hget (x y : ℕ) : Continuous (fun p : Mat K l => get p x y) := by
      unfold get
      split_ifs <;> first | exact continuous_const | exact continuous_id.matrix_elem _ _
    have he : Continuous (fun p : Mat K l => block b p i) := by
      unfold block
      dsimp only
      split_ifs
      · exact hget _ _
      exact ((hget _ _).mul (hget _ _)).sub ((hget _ _).mul (hget _ _))
    simpa only [block_one hbl] using he.tendsto 1
  have h : ∀ᶠ p in 𝓝 (1 : Mat K l), ∀ i, χ i (block b p i) = 1 ∧ absK μ U (block b p i) = 1 :=
    eventually_all.mpr (fun i => (haux i).eventually
      ((hχ i).2.2.2.and (Osc64.abs_fix μ U hu huc hun)))
  filter_upwards [h] with p hp
  apply Finset.prod_eq_one
  intro i _
  rw [(hp i).1,(hp i).2,Real.sqrt_one,Complex.ofReal_one,one_zpow,one_mul]

end Jac65
end
end


section
noncomputable section
namespace Jac65
open Filter Topology MeasureTheory
variable {K : Type} [Field K] {N : ℕ}

def grid (h : Mat K N) (a : Var K N) := chart h (tmat a.1) (qmat a.2)
def rhythm (ψ : K → ℂ) (a : Var K N) := uchar ψ N (qmat a.2)
def slice (ψ : K → ℂ) (f : Mat K (N+N) → ℂ) (h : Mat K N) (a : Var K N) :=
  (rhythm ψ a)⁻¹ * f (grid h a)
def gridUni (h : Mat K N) (a : Var K N) := chartUni h (tmat a.1) (qmat a.2)

def GridSpec (K : Type) [Field K] (N : ℕ) :=
  ∀ h : Mat K N, h.det ≠ 0 → ∀ a : Var K N, (grid h a).det ≠ 0 ∧ GoodOrb N N (grid h a)
def GridUniq (K : Type) [Field K] (N : ℕ) :=
  ∀ {h k : Mat K N} {a b : Var K N}, h.det ≠ 0 → k.det ≠ 0 →
    ∀ p : Mat K (N+N), IsPar 2 p → grid k b = p * grid h a →
      IsPar 1 (k*h⁻¹) ∧ b = Var.scale (k*h⁻¹) a ∧
        ∀ i : Fin N, block 2 p i = (k*h⁻¹) i i

def gridShape (D : Set (Mat K N)) := ∀ h ∈ D, h.det ≠ 0
def UniformSupp [TopologicalSpace K] (f : Mat K N → Var K N → ℂ) :=
  ∀ D : Set (Mat K N), IsCompact D → gridShape D →
    ∃ A : Set (Var K N), IsCompact A ∧ ∀ h ∈ D, ∀ a, f h a ≠ 0 → a ∈ A

lemma gridUni_mul (h : Mat K N) (hh : h.det ≠ 0) (a : Var K N) :
    Uni N (gridUni h a) ∧ grid h a = chart h 0 1 * gridUni h a :=
  chart_uniform h _ _ hh (qmat_uni _)

lemma gridUni_char (ψ : K → ℂ) (h : Mat K N) (a : Var K N) :
    uchar ψ N (gridUni h a) = rhythm ψ a := chartUni_char ψ h _ _

lemma scale_tvec {p : Mat K N} (hp : IsPar 1 p) (T : Mat K N) :
    tvec (p*tmat (tvec T)) = tvec (p*T) := by
  funext i
  simp only [tvec,Matrix.mul_apply,tmat,Matrix.of_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  split
  · rfl
  · have h := i.property
    rw [hp.2 _ _ (by omega),zero_mul,zero_mul]

lemma scale_scale {p : Mat K N} (hp : IsPar 1 p) (q : Mat K N) (a : Var K N) :
    Var.scale p (Var.scale q a) = Var.scale (p*q) a := by
  simp [Var.scale,scale_tvec hp,mul_assoc]

@[simp] theorem scale_one (a : Var K N) : Var.scale 1 a = a := by simp [Var.scale]

variable [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {ψ : K → ℂ} {r : K → ℝ} {χ : Fin N → K → ℂ}
  {f : Mat K (N+N) → ℂ}

lemma inv_near {l : ℕ} {h : Mat K l} (hh : h.det ≠ 0) : ContinuousAt Inv.inv h := by
  apply continuousAt_matrix_inv
  rw [Ring.inverse_eq_inv']
  exact continuousAt_inv₀ hh

lemma grid_cont : Continuous (fun z : Mat K N × Var K N => grid z.1 z.2) := by
  have ht : Continuous (fun z : Mat K N × Var K N => tmat z.2.1 * qmat z.2.2) :=
    (tmat_cont.comp continuous_snd.fst).mul (qmat_cont.comp continuous_snd.snd)
  apply continuous_matrix
  intro i j
  obtain ⟨u,rfl|rfl⟩ := pv_rows i
  all_goals induction j using Fin.addCases
  · simp only [grid,chart_ea]; exact continuous_fst.matrix_elem _ _
  · simp only [grid,chart_eb]; exact ht.matrix_elem _ _
  · simp only [grid,chart_oa]; exact continuous_const
  · simp only [grid,chart_ob]; exact (qmat_cont.comp continuous_snd.snd).matrix_elem _ _

lemma gridUni_near {h : Mat K N} (hh : h.det ≠ 0) (a : Var K N) :
    ContinuousAt (fun z : Mat K N × Var K N => gridUni z.1 z.2) (h,a) := by
  exact (chartUni_cont h _ _ hh).comp (f := fun z : Mat K N × Var K N =>
    (z.1,tmat z.2.1,qmat z.2.2)) (x := (h,a))
      (continuous_fst.prodMk ((tmat_cont.comp continuous_snd.fst).prodMk
        (qmat_cont.comp continuous_snd.snd))).continuousAt

lemma rhythm_lc (hψ : Char ψ) : IsLocallyConstant (rhythm (N := N) ψ) := by
  apply hψ.lc.comp_continuous
  apply continuous_finsetSum
  intro i _
  split
  · exact (qmat_cont.comp continuous_snd).matrix_elem _ _
  exact continuous_const

lemma slice_lc (hψ : Char ψ) (hgood : GridSpec K N) (hf : induced r χ 2 f)
    (h : Mat K N) (hh : h.det ≠ 0) : IsLocallyConstant (slice ψ f h) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro a
  have hg : Continuous (grid h) :=
    grid_cont.comp (continuous_const.prodMk continuous_id)
  filter_upwards [(rhythm_lc hψ).eventually_eq a,
    hg.continuousAt.eventually (hf.near _ (hgood h hh a).1)] with b hb he
  unfold slice
  rw [hb,he]

omit [ValuativeRel K] [IsNonarchimedeanLocalField K] in
lemma grid_local (hcl : ChartLocal K N) (g : Mat K (N+N))
    (hg : g.det ≠ 0) (ho : GoodOrb N N g) :
    ∃ (p : Mat K (N+N) → Mat K (N+N)) (h : Mat K (N+N) → Mat K N)
        (a : Mat K (N+N) → Var K N),
      ContinuousAt p g ∧ ContinuousAt h g ∧ ContinuousAt a g ∧
      ∀ᶠ x in 𝓝 g, x.det ≠ 0 → GoodOrb N N x →
        IsPar 2 (p x) ∧ (h x).det ≠ 0 ∧ p x * x = grid (h x) (a x) := by
  obtain ⟨p,h,T,q,hp,hh,hT,hq,hx⟩ := hcl g hg ho
  refine ⟨p,h,fun x => (tvec (T x),qvec (q x)),hp,hh,
    (tvec_cont.continuousAt.comp hT).prodMk (qvec_cont.continuousAt.comp hq),?_⟩
  filter_upwards [hx] with x hxx hi hox
  obtain ⟨h1,h2,h3,h4,h5⟩ := hxx hi hox
  exact ⟨h1,h2,by simp [grid,tmat_tvec h3,qmat_qvec h4,h5]⟩
end Jac65
end
end


section
noncomputable section
namespace Jac65
open Filter Topology
variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] {N : ℕ} {ψ : K → ℂ}
    {r : K → ℝ} {χ : Fin N → K → ℂ} {f : Mat K (N+N) → ℂ}

lemma good_closed_at (hf : f ∈ GoodSpace r χ) (g : Mat K (N+N))
    (hg : g.det ≠ 0) (ho : ¬ GoodOrb N N g) :
    ∀ᶠ x in 𝓝 g, GoodOrb N N x → f x = 0 := by
  by_cases hl : level N g < midlevel N
  · exact ((induced.near hf.1 g hg).mono fun x hx _ => hx.trans (hf.2 g hl))
  filter_upwards [near_level profile_lsc N g] with x hx h
  have hh := hx.2 ((good_level h).le.trans (not_lt.mp hl))
  exfalso
  apply ho
  refine ⟨rfl,fun q j hj => ?_⟩
  rw [← hh q j (by omega),h.2 q j hj]

lemma scale_cont : Continuous (fun z : Mat K N × Var K N => Var.scale z.1 z.2) :=
  (tvec_cont.comp (continuous_fst.mul (tmat_cont.comp continuous_snd.fst))).prodMk
    continuous_snd.snd

set_option maxHeartbeats 600000 in
lemma grid_support_aux (hcl : ChartLocal K N) (huni : GridUniq K N) (hs : GridSpec K N)
    (hf : f ∈ GoodSpace r χ)
    (C : Set (Mat K (N+N))) (hc : IsCompact C) (hi : gridShape C)
    (D : Set (Mat K N)) (hd : IsCompact D) :
    ∃ A : Set (Var K N), IsCompact A ∧ ∀ z ∈ C ×ˢ D,
      z.1.det ≠ 0 → z.2.det ≠ 0 → f z.1 ≠ 0 →
      ∀ (p : Mat K (N+N)) (a : Var K N), IsPar 2 p → grid z.2 a = p*z.1 → a ∈ A := by
  let G := Mat K (N+N) × Mat K N
  let P (A : Set (Var K N)) (z : G) :=
    z.1.det ≠ 0 → z.2.det ≠ 0 → f z.1 ≠ 0 →
    ∀ (p : Mat K (N+N)) (a : Var K N), IsPar 2 p → grid z.2 a = p*z.1 → a ∈ A
  have hgood (p : Mat K (N+N)) (hp : IsPar 2 p) (g : Mat K (N+N))
      (h : GoodOrb N N (p*g)) : GoodOrb N N g :=
    ⟨rfl,fun q j hj => (profile_par p g hp q j).symm.trans (h.2 _ _ hj)⟩
  apply (hc.prod hd).induction_on (p := fun L => ∃ A, IsCompact A ∧ ∀ z ∈ L, P A z)
  · exact ⟨∅,isCompact_empty,by simp⟩
  · rintro F H hf' ⟨A,hA,ha⟩
    exact ⟨A,hA,fun z hz => ha z (hf' hz)⟩
  · rintro F H ⟨A,hA,ha⟩ ⟨B,hB,hb⟩
    refine ⟨A ∪ B,hA.union hB,?_⟩
    rintro z (hz|hz) h₁ h₂ h₃ p a hp he
    · exact Or.inl (ha _ hz h₁ h₂ h₃ p a hp he)
    exact Or.inr (hb _ hz h₁ h₂ h₃ p a hp he)
  rintro ⟨g,d⟩ hg
  have hh := hi _ hg.1
  by_cases ho : GoodOrb N N g
  · obtain ⟨p,k,u,hp,hk,hu,hs'⟩ := grid_local hcl g hh ho
    have hkinv := (hs'.self_of_nhds hh ho).2.1
    let Φ : G → Var K N := fun z => Var.scale (z.2*(k z.1)⁻¹) (u z.1)
    have ht : ContinuousAt (fun z : G => z.2 * (k z.1)⁻¹) (g,d) := by
      have hk' : ContinuousAt (fun z : G => k z.1) (g,d) :=
        hk.comp (f := Prod.fst) (x := (g,d)) continuous_fst.continuousAt
      exact continuous_snd.continuousAt.mul
        ((inv_near hkinv).comp (f := fun z : G => k z.1) (x := (g,d)) hk')
    have hΦ : ContinuousAt Φ (g,d) :=
      scale_cont.continuousAt.comp
        (f := fun z : G => (z.2*(k z.1)⁻¹,u z.1)) (x := (g,d))
        (ht.prodMk (hu.comp (f := Prod.fst) (x := (g,d)) continuous_fst.continuousAt))
    obtain ⟨A,hA,hA'⟩ := exists_compact_mem_nhds (Φ (g,d))
    have he : ∀ᶠ z : G in 𝓝 (g,d), P A z := by
      filter_upwards [hΦ.preimage_mem_nhds hA',
        (continuous_fst.tendsto (g,d)).eventually hs'] with z hz hz' hi₁ hi₂ _ q a hq heq
      have hog := hgood q hq z.1 (heq ▸ (hs z.2 hi₂ a).2)
      obtain ⟨h₁,h₂,h₃⟩ := hz' hi₁ hog
      have hmul : grid z.2 a = (q * (p z.1)⁻¹) * grid (k z.1) (u z.1) := by
        rw [heq,← h₃,mul_assoc,← mul_assoc (p z.1)⁻¹,Matrix.nonsing_inv_mul _
          (isUnit_iff_ne_zero.mpr h₁.1),one_mul]
      have he' := (huni h₂ hi₂ _ (hq.mul h₁.inv) hmul).2.1
      rw [he']
      exact hz
    exact ⟨_,mem_nhdsWithin_of_mem_nhds he,A,hA,fun _ h => h⟩
  have he : ∀ᶠ z : G in 𝓝 (g,d), P ∅ z := by
    filter_upwards [(continuous_fst.tendsto (g,d)).eventually (good_closed_at hf g hh ho)]
      with z hz _ hz₂ hfz p a hp he
    exact (hfz (hz (hgood p hp z.1 (he ▸ (hs z.2 hz₂ a).2)))).elim
  exact ⟨_,mem_nhdsWithin_of_mem_nhds he,∅,isCompact_empty,fun _ h => h⟩

lemma grid_support (hcl : ChartLocal K N) (huni : GridUniq K N) (hs : GridSpec K N)
    (hf : f ∈ GoodSpace r χ) :
    UniformSupp (fun h a => f (grid h a)) := by
  intro D hd hi
  obtain ⟨C,hc,hc',hcov⟩ := flag_compact K (N+N)
  obtain ⟨A,hA,ha⟩ := grid_support_aux hcl huni hs hf C hc hc' D hd
  refine ⟨A,hA,?_⟩
  intro h hh a hfa
  obtain ⟨p,hp,hpc⟩ := hcov _ (hs h (hi _ hh) a).1
  have hp2 : IsPar 2 p := ⟨hp.1,fun i j h => hp.2 i j (by omega)⟩
  have he : grid h a = p⁻¹ * (p * grid h a) := by
    rw [← mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hp.1),one_mul]
  refine ha (p * grid h a,h) ⟨hpc,hh⟩ (hc' _ hpc) (hi _ hh) ?_ p⁻¹ a hp2.inv he
  intro hz
  apply hfa
  change f (grid h a) = 0
  rw [he,induced.mult hf.1 _ _ hp2.inv]
  exact mul_eq_zero_of_right _ hz

lemma slice_compact (hcl : ChartLocal K N) (huni : GridUniq K N) (hs : GridSpec K N)
    (hf : f ∈ GoodSpace r χ) (h : Mat K N) (hh : h.det ≠ 0) :
    HasCompactSupport (slice ψ f h) := by
  obtain ⟨A,hA,ha⟩ := grid_support hcl huni hs hf {h} isCompact_singleton (by
    rintro _ rfl; exact hh)
  refine HasCompactSupport.intro hA ?_
  intro a hn
  rw [slice,show f (grid h a) = 0 from by
    by_contra hc
    exact hn (ha _ (Set.mem_singleton _) a hc), mul_zero]
end Jac65
end
end


section
noncomputable section
namespace Jac65
variable {K : Type} [Field K] {N : ℕ}

def trim (T : Mat K N) : Mat K N := Matrix.of fun i j => if i.val+j.val < N then 0 else T i j

theorem chart_lift (h T q g : Mat K N) : chart h T q * lift N g = chart (h*g) T q := by
  ext i j
  induction j using Fin.addCases with
  | left j =>
    have h0 (k : Fin N) : lift N g (k.natAdd N) (j.castAdd N) = 0 := by
      rw [lift_low _ (by simp),ite_eq_right]
      intro hh
      have := congrArg Fin.val hh
      simp only [Fin.val_natAdd,Fin.val_castAdd] at this
      omega
    rw [Matrix.mul_apply,Fin.sum_univ_add]
    obtain ⟨k,rfl|rfl⟩ := pv_rows i <;>
      simp only [h0,lift_both,chart_ea,chart_oa,Matrix.mul_apply,mul_zero,zero_mul,
        Finset.sum_const_zero,add_zero]
  | right j =>
    have hj : N ≤ (j.natAdd N).val := by simp
    rw [Matrix.mul_apply]
    simp only [lift_right g _ hj,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,
      ite_true]
    obtain ⟨k,rfl|rfl⟩ := pv_rows i <;> simp only [chart_eb,chart_ob]

theorem chart_right (u : Mat K (N+N)) (hu : Uni N u) :
    ∃ X v : Mat K N, Uni N v ∧ (∀ ψ : K → ℂ, uchar ψ N u = uchar ψ N v) ∧
      ∀ h T q : Mat K N, Uni N q → chart h T q * u = chart h (T + h * X * q⁻¹) (q * v) := by
  let r := u.submatrix (Fin.castAdd N) (Fin.natAdd N)
  let v := u.submatrix (Fin.natAdd N) (Fin.natAdd N)
  have hv : Uni N v := by
    intro i j h
    dsimp only [v,Matrix.submatrix_apply]
    rw [hu _ _ (by simp only [Fin.val_natAdd]; omega)]
    simp
  have he : u = pvUn r v := by
    ext i j
    induction i using Fin.addCases <;> induction j using Fin.addCases
    · rw [pvUn_aa,hu _ _ (by simp only [Fin.val_castAdd]; omega),Matrix.one_apply]
      simp
    · rw [pvUn_ab]; rfl
    · rw [pvUn_ba,hu _ _ (by simp only [Fin.val_castAdd]; omega),ite_eq_right]
      intro hh
      have := congrArg Fin.val hh
      simp only [Fin.val_natAdd,Fin.val_castAdd] at this
      omega
    · rw [pvUn_bb]; rfl
  let X := r * v⁻¹
  have hx : X * v = r := by
    rw [show X = r * v⁻¹ by rfl, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hv.det),Matrix.mul_one]
  refine ⟨X,v,hv,?_,?_⟩
  · intro ψ
    rw [he]
    simpa [chartUni,hx] using chartUni_char ψ (1:Mat K N) X v
  intro h T q hq
  have hc : (T + h * X * q⁻¹) * (q * v) = h*r + (T*q)*v := by
    rw [←Matrix.mul_assoc,Matrix.add_mul,Matrix.mul_assoc (h*X),
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hq.det),Matrix.mul_one,
      Matrix.add_mul,Matrix.mul_assoc h X v,hx,add_comm]
  rw [he]
  ext i j
  obtain ⟨k,rfl|rfl⟩ := pv_rows i <;> induction j using Fin.addCases
  · rw [Matrix.mul_apply,Fin.sum_univ_add]
    simp only [chart_ea,pvUn_aa,pvUn_ba]
    simp [Matrix.one_apply,mul_ite]
  · rw [Matrix.mul_apply,Fin.sum_univ_add]
    simp only [chart_ea,chart_eb,pvUn_ab,pvUn_bb,hc,Matrix.add_apply,←Matrix.mul_apply]
  · rw [Matrix.mul_apply,Fin.sum_univ_add]
    simp only [chart_oa,pvUn_ba]
    simp
  · rw [Matrix.mul_apply,Fin.sum_univ_add]
    simp only [chart_oa,chart_ob,pvUn_bb,zero_mul,Finset.sum_const_zero,zero_add,←Matrix.mul_apply]

private def mix (u X : Mat K N) : Mat K (N+N) := Matrix.of fun i j =>
  let r : Fin N := ⟨i.val/2,by omega⟩
  let t : Fin N := ⟨j.val/2,by omega⟩
  if i.val % 2=0 then if j.val % 2=0 then u r t else X r t.rev else if i=j then 1 else 0

private lemma mix_ee (u X : Mat K N) (i j : Fin N) :
    mix u X (evenRow i) (evenRow j) = u i j := by simp [mix,evenRow]
private lemma mix_eo (u X : Mat K N) (i j : Fin N) :
    mix u X (evenRow i) (oddRow j) = X i j.rev := by
  simp [mix,evenRow,oddRow,Nat.add_mod,show (2*j.val+1)/2=j.val by omega]
private lemma mix_o (u X : Mat K N) (i : Fin N) (j : Fin (N+N)) :
    mix u X (oddRow i) j = if oddRow i=j then 1 else 0 := by simp [mix,oddRow,Nat.add_mod]; rfl

private lemma mix_par (u X : Mat K N) (hu : IsPar 1 u)
    (hx : ∀ i j, N ≤ i.val+j.val → X i j=0) :
    IsPar 2 (mix u X) ∧ ∀ i : Fin N, block 2 (mix u X) i = u i i := by
  have ht : (mix u X).IsUpperTriangular := by
    intro i k h
    change k < i at h
    obtain ⟨r,rfl|rfl⟩ := pv_rows i
    · obtain ⟨t,rfl|rfl⟩ := pv_rows k
      · rw [mix_ee,hu.2 _ _ (by simp only [evenRow,Fin.lt_def] at h;omega)]
      · rw [mix_eo,hx _ _ (by
          simp only [oddRow,evenRow,Fin.lt_def] at h
          simp only [Fin.val_rev]; omega)]
    rw [mix_o,ite_eq_right h.ne']
  refine ⟨⟨?_,fun i j h => ht (show j < i from by omega)⟩,?_⟩
  · have hu' : u.IsUpperTriangular := fun i k h => hu.2 _ _ (by simpa using (show k < i from h))
    have hn := hu.1
    rw [Matrix.det_of_isUpperTriangular hu', Finset.prod_ne_zero_iff] at hn
    rw [Matrix.det_of_isUpperTriangular ht, Finset.prod_ne_zero_iff]
    intro i _
    obtain ⟨r,rfl|rfl⟩ := pv_rows i
    · rw [mix_ee]; exact hn r (Finset.mem_univ _)
    · simp [mix_o]
  intro i
  simp only [block,get,Nat.mul_comm i.val 2,show ¬(2:ℕ)=1 by decide,ite_false,
    dite_eq_left (show 2*i.val < N+N by omega),dite_eq_left (show 2*i.val+1 < N+N by omega)]
  change mix u X (evenRow i) (evenRow i) * mix u X (oddRow i) (oddRow i) -
    mix u X (evenRow i) (oddRow i) * mix u X (oddRow i) (evenRow i) = _
  simp [mix_ee,mix_o,show oddRow i ≠ evenRow i by simp [oddRow,evenRow]]

private lemma inter_sum (f:Fin (N+N) → K) :
    ∑ k,f k = (∑ k:Fin N,f (evenRow k)) + ∑ k:Fin N,f (oddRow k.rev) := by
  let e : Fin N ⊕ Fin N ≃ Fin (N+N) :=
    Equiv.ofBijective (Sum.elim evenRow (fun k=>oddRow k.rev)) (by
      constructor
      · rintro (a|a) (b|b) h <;>
          simp only [Sum.elim_inl,Sum.elim_inr,evenRow,oddRow,Fin.ext_iff,Fin.val_rev,
            Sum.inl.injEq,Sum.inr.injEq] at h ⊢ <;> omega
      · intro k
        obtain ⟨i,rfl|rfl⟩ := pv_rows k
        · exact ⟨Sum.inl i,rfl⟩
        · exact ⟨Sum.inr i.rev,by simp⟩)
  rw [← Equiv.sum_comp e f,Fintype.sum_sum_type]; rfl

private lemma mix_act (u X h T q : Mat K N) :
    mix u X * chart h T q = chart (u*h) (u*T+X) q := by
  ext i j
  obtain ⟨r,rfl|rfl⟩ := pv_rows i
  · rw [Matrix.mul_apply,inter_sum]
    induction j using Fin.addCases
    · simp only [mix_ee,chart_ea,chart_oa,mul_zero,Finset.sum_const_zero,add_zero,Matrix.mul_apply]
    · simp only [mix_ee,mix_eo,chart_eb,chart_ob,Fin.rev_rev,Matrix.add_mul,
        Matrix.mul_assoc,Matrix.add_apply,←Matrix.mul_apply]
  rw [Matrix.mul_apply]
  simp only [mix_o,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  induction j using Fin.addCases <;> simp only [chart_oa,chart_ob]

theorem chart_trim (h T q : Mat K N) : ∃ p : Mat K (N+N), IsPar 2 p ∧
    (∀ i : Fin N, block 2 p i = 1) ∧ chart h T q = p * chart h (trim T) q := by
  obtain ⟨h1,h2⟩ := mix_par 1 (T-trim T) (by
    exact ⟨by simp,fun i j h => by rw [Matrix.one_apply,ite_eq_right (by omega)]⟩)
    (fun i j hij => by simp [trim,hij.not_gt])
  exact ⟨_,h1,fun i => by simp [h2],by rw [mix_act,Matrix.one_mul,Matrix.one_mul,add_sub_cancel]⟩

theorem chart_scale (h T q u : Mat K N) (hu : IsPar 1 u) :
    ∃ p : Mat K (N+N), IsPar 2 p ∧ (∀ i : Fin N, block 2 p i = u i i) ∧
      chart (u*h) (u*T) q = p * chart h T q := by
  obtain ⟨h1,h2⟩ := mix_par u 0 hu (by simp)
  exact ⟨_,h1,h2,by rw [mix_act,add_zero]⟩

end Jac65
end
end


section
noncomputable section
namespace Jac65
open MeasureTheory Matrix
open scoped Classical NNReal ENNReal
variable {K : Type} [Field K] {N : ℕ}

private def qflip (i j : Fin N) (a : K) (y : UpIdx N → K) (l : UpIdx N) : K :=
  if l.val.2 = j then -y l + (if h : l.val.1.val < i.val then
    a * y ⟨(l.val.1,i),h⟩ else 0) else y l

private lemma qshear_eq (i j : Fin N) (hij : i ≠ j) (a : K) (y : UpIdx N → K) :
    qvec (qmat y * shear i j a) = qflip i j a (qflip i j 0 y) +
      (fun l : UpIdx N => if l.val.2 = j ∧ l.val.1 = i then a else 0) := by
  have hsh : shear i j a = transvection i j a := by
    ext x z
    simp [shear,transvection,single_apply,eq_comm]
  rw [hsh]
  funext l
  obtain ⟨⟨u,v⟩, h⟩ := l
  change u < v at h
  simp only [qvec,Pi.add_apply]
  by_cases hv : v = j
  · subst v
    rw [mul_transvection_apply_same]
    by_cases hu : u = i
    · subst u
      simp [qflip,qmat,h]
    by_cases hui : u < i <;> simp [qflip,qmat,h,hui,hu,hij]
  rw [mul_transvection_apply_of_ne _ _ _ _ hv]
  simp [qmat,qflip,hv,h]

variable [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]

private lemma flip_pres (μ : Measure (UpIdx N → K)) [μ.IsAddHaarMeasure]
    (i j : Fin N) (hij : i ≠ j) (a : K) :
    MeasurePreserving (qflip i j a) μ μ := by
  have hfc : Continuous (qflip i j a) := by
    apply continuous_pi
    intro l
    simp only [qflip]
    split
    · split <;> fun_prop
    · exact continuous_apply _
  have hinv (x : UpIdx N → K) : qflip i j a (qflip i j a x) = x := by
    funext l
    by_cases hl : l.val.2 = j
    · by_cases hu : l.val.1.val < i.val <;> simp [qflip,hl,hu,hij]
    simp [qflip,hl]
  let e : (UpIdx N → K) ≃ₜ+ (UpIdx N → K) :=
    { toFun := qflip i j a
      invFun := qflip i j a
      left_inv := hinv
      right_inv := hinv
      map_add' := by
        intro x y
        funext l
        by_cases hl : l.val.2 = j
        · by_cases hu : l.val.1.val < i.val <;> simp [qflip,hl,hu] <;> ring
        simp [qflip,hl]
      continuous_toFun := hfc
      continuous_invFun := hfc }
  have hc : addEquivAddHaarChar e = 1 := by
    have h : e.trans e = ContinuousAddEquiv.refl _ := ContinuousAddEquiv.ext hinv
    have hm : addEquivAddHaarChar e * addEquivAddHaarChar e = 1 := by
      rw [← addEquivAddHaarChar_trans, h, addEquivAddHaarChar_refl]
    apply NNReal.coe_injective
    apply (mul_self_inj_of_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)).mp
    rw [← NNReal.coe_mul, hm, NNReal.coe_one, one_mul]
  have hreg : μ.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ
  have h := addEquivAddHaarChar_smul_map μ e
  rw [hc, one_smul] at h
  exact ⟨hfc.measurable,h⟩

private lemma q_pres (μ : Measure (UpIdx N → K)) [μ.IsAddHaarMeasure]
    (v : Mat K N) (hv : Uni N v) :
    MeasurePreserving (fun y => qvec (qmat y * v)) μ μ := by
  refine hv.induction (fun v => MeasurePreserving (fun y => qvec (qmat y * v)) μ μ) ?_ ?_ ?_
  · simp only [Matrix.mul_one, qvec_qmat]
    exact MeasurePreserving.id μ
  · intro i j hij _
    have hne : i ≠ j := by omega
    simp only [qshear_eq i j hne]
    exact (measurePreserving_add_right μ
      (fun l : UpIdx N => if l.val.2 = j ∧ l.val.1 = i then v i j else 0)).comp
        ((flip_pres μ i j hne (v i j)).comp (flip_pres μ i j hne 0))
  · intro u w hu hw hpu hpw
    have h := hpw.comp hpu
    simp only [Function.comp_def,qmat_qvec ((qmat_uni _).mul hu),Matrix.mul_assoc] at h
    exact h

theorem var_shear (ν : Measure (Var K N)) [ν.IsAddHaarMeasure]
    (v : Mat K N) (hv : Uni N v) (X : Mat K N → Mat K N)
    (hX : ∀ q, Uni N q → ContinuousAt X q) (f : Var K N → ℂ)
    (hf : IsLocallyConstant f) (_hc : HasCompactSupport f) :
    (∫ a, f (Var.shear v X a) ∂ν) = ∫ a, f a ∂ν := by
  let μ : Measure (UpIdx N → K) := Measure.addHaar
  let ρ : Measure (TailIdx N → K) := Measure.addHaar
  have hxy : Continuous fun y => X (qmat y) :=
    continuous_iff_continuousAt.mpr fun y => (hX _ (qmat_uni y)).comp qmat_cont.continuousAt
  let g := fun y (x : TailIdx N → K) => x + tvec (X (qmat y))
  have hgm : Measurable (Function.uncurry g) :=
    (continuous_snd.add (tvec_cont.comp (hxy.comp continuous_fst))).measurable
  have hg : ∀ᵐ y ∂μ, Measure.map (g y) ρ = ρ :=
    Filter.Eventually.of_forall fun y => (measurePreserving_add_right ρ _).map_eq
  have hp : MeasurePreserving (Var.shear v X) (ρ.prod μ) (ρ.prod μ) :=
    Measure.measurePreserving_swap.comp
      (((q_pres μ v hv).skew_product hgm hg).comp Measure.measurePreserving_swap)
  have he : Measure.map (Var.shear v X) ν = ν := by
    rw [Measure.isAddLeftInvariant_eq_smul ν (ρ.prod μ),
        Measure.map_smul _ hp.measurable.aemeasurable, hp.map_eq]
  have hm := integral_map (μ := ν) hp.measurable.aemeasurable hf.continuous.aestronglyMeasurable
  rw [he] at hm
  exact hm.symm

end Jac65
end
end


section
noncomputable section
namespace Jac65
open MeasureTheory

variable {K : Type} [Field K] {N : ℕ}

theorem par_diag_ne {p : Mat K N} (hp : IsPar 1 p) (i : Fin N) : p i i ≠ 0 := by
  simpa [block,get] using block_ne (N := N) (Or.inl ⟨rfl,rfl⟩) hp i

variable [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]
  (μ : Measure K) [μ.IsAddHaarMeasure] (U : Set K) (hu : IsOpen U) (huc : IsCompact U)
  (hun : U.Nonempty)

include hu huc hun

theorem abs_prod {ι : Type} (s : Finset ι) (x : ι → K) (hx : ∀ i, x i ≠ 0) :
    absK μ U (∏ i ∈ s, x i) = ∏ i ∈ s, absK μ U (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty]; exact Osc61.absK_one μ U hu huc hun
  | insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi,←ih]
    exact Osc61.absK_mul μ U hu huc hun (hx i) (Finset.prod_ne_zero_iff.mpr fun i _ => hx i)

theorem abs_pow (x : K) (hx : x ≠ 0) (m : ℕ) :
    absK μ U (x^m) = absK μ U x ^ m := by
  simpa using abs_prod μ U hu huc hun (Finset.univ : Finset (Fin m)) (fun _ => x) (fun _ => hx)

theorem twist_prod (p : Mat K N) (hp : IsPar 1 p) :
    twist (absK μ U) N p =
      ∏ i, (Real.sqrt (absK μ U (p i i)) : ℂ) ^ ((N : ℤ) - 1) := by
  have ht : p.IsUpperTriangular := by intro i j h; exact hp.2 i j (by simpa using h)
  have hh (s : Finset (Fin N)) :
      (Real.sqrt (absK μ U (∏ i ∈ s, p i i)) : ℂ) ^ ((N : ℤ) - 1) =
        ∏ i ∈ s, (Real.sqrt (absK μ U (p i i)) : ℂ) ^ ((N : ℤ) - 1) := by
    induction s using Finset.induction_on with
    | empty =>
      have h : absK μ U 1 = 1 := Osc61.absK_one μ U hu huc hun
      simp [h]
    | insert i s hi ih =>
      have h : absK μ U (p i i * ∏ j ∈ s, p j j) =
          absK μ U (p i i) * absK μ U (∏ j ∈ s, p j j) :=
        Osc61.absK_mul μ U hu huc hun (par_diag_ne hp i)
          (Finset.prod_ne_zero_iff.mpr fun j _ => par_diag_ne hp j)
      rw [Finset.prod_insert hi,Finset.prod_insert hi,h,
        Real.sqrt_mul (show 0 ≤ absK μ U (p i i) from
          (Osc61.absK_pos μ U hu huc hun (par_diag_ne hp i)).le),Complex.ofReal_mul,mul_zpow,ih]
  rw [twist,Matrix.det_of_isUpperTriangular ht]
  exact hh _

theorem mult_scale (χ : Fin N → K → ℂ) (_hχ : Chars χ) (p : Mat K N) (hp : IsPar 1 p)
    (q : Mat K (N+N)) (h : ∀ i : Fin N, block 2 q i = p i i) :
    modulus (absK μ U) p * multiplier (absK μ U) χ 2 q =
      twist (absK μ U) N p * multiplier (absK μ U) χ 1 p := by
  rw [twist_prod μ U hu huc hun p hp]
  unfold modulus multiplier
  rw [←Finset.prod_mul_distrib,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  have hr : 0 < absK μ U (p i i) := Osc61.absK_pos μ U hu huc hun (par_diag_ne hp i)
  let z : ℂ := Real.sqrt (absK μ U (p i i))
  have hz : z ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hr).ne'
  have hz' : (absK μ U (p i i) : ℂ)^i.val = z ^ (2 * (i.val : ℤ)) := by
    rw [zpow_mul, zpow_natCast]
    have h2 : z ^ (2 : ℤ) = (absK μ U (p i i) : ℂ) := by
      rw [zpow_ofNat]
      exact (Complex.ofReal_pow _ _).symm.trans (congrArg Complex.ofReal (Real.sq_sqrt hr.le))
    rw [h2]
  rw [h, show block 1 p i = p i i by simp [block,get],hz']
  simp only [Nat.cast_ofNat,Nat.cast_one,one_mul]
  rw [mul_left_comm,mul_left_comm (z ^ ((N : ℤ)-1)) (χ i _), ← zpow_add₀ hz,← zpow_add₀ hz]
  ring_nf

end Jac65
end
end


section
noncomputable section
namespace Jac65
open Matrix
variable {K : Type} [Field K] {N n : ℕ}

def scaleMat (p : Mat K N) : Matrix (TailIdx N) (TailIdx N) K :=
  of fun i j => if i.val.2 = j.val.2 then p i.val.1 j.val.1 else 0

lemma scaleMul (p : Mat K N) (x : TailIdx N → K) :
    (scaleMat p).mulVec x = tvec (p * tmat x) := by
  funext i
  let f (j : Fin N × Fin N) := if i.val.2 = j.2 then p i.val.1 j.1 * tmat x j.1 j.2 else 0
  have hh : (scaleMat p).mulVec x i = ∑ j : TailIdx N, f j.val := by
    apply Finset.sum_congr rfl
    intro j _
    simp only [scaleMat,Matrix.of_apply,ite_mul,zero_mul,f,tmat,dite_eq_left j.property]
  rw [hh,← add_zero (∑ j : TailIdx N, f j.val)]
  have hz : (∑ j : {ij : Fin N × Fin N // ¬N ≤ ij.1.val + ij.2.val}, f j.val) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    simp [f,tmat,j.property]
  rw [←hz,Fintype.sum_subtype_add_sum_subtype (fun ij : Fin N × Fin N => N ≤ ij.1.val + ij.2.val) f,
    Fintype.sum_prod_type]
  simp [f,tvec,Matrix.mul_apply]

abbrev tailRow (i : Fin N) := {j : TailIdx N // j.val.1 = i}

def tailRowEquiv (i : Fin N) : tailRow i ≃ Fin i.val where
  toFun j := ⟨j.val.val.2.val + i.val - N,by have h := j.val.property; rw [j.property] at h; omega⟩
  invFun j := ⟨⟨(i,⟨N - i.val + j.val,by omega⟩),by simp only; omega⟩,rfl⟩
  left_inv := by
    intro j
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · exact j.property.symm
    apply Fin.ext
    dsimp
    have h := j.val.property
    rw [j.property] at h
    omega
  right_inv := by intro j; apply Fin.ext; dsimp; omega

lemma scaleDet (p : Mat K N) (hp : IsPar 1 p) :
    (scaleMat p).det = ∏ i : Fin N, (p i i)^i.val := by
  let b : TailIdx N → Fin N := fun i => i.val.1
  have ht : (scaleMat p).BlockTriangular b := by
    intro i j hij
    change j.val.1 < i.val.1 at hij
    simp [scaleMat,hp.2 _ _ (show j.val.1.val / 1 < i.val.1.val / 1 by omega)]
  rw [ht.det_fintype]
  apply Finset.prod_congr rfl
  intro i _
  have hd : (scaleMat p).toSquareBlock b i = diagonal (fun _ : tailRow i => p i i) := by
    ext j k
    have hj : j.val.val.1 = i := j.property
    have hk : k.val.val.1 = i := k.property
    change (if j.val.val.2 = k.val.val.2 then p j.val.val.1 k.val.val.1 else 0) =
      diagonal (fun _ : tailRow i => p i i) j k
    by_cases h : j = k
    · subst k; simp [hj]
    have h' : j.val.val.2 ≠ k.val.val.2 := fun he => h
      (Subtype.ext (Subtype.ext (Prod.ext (hj.trans hk.symm) he)))
    rw [ite_eq_right h', diagonal_apply_ne _ h]
  rw [hd,det_diagonal,Finset.prod_const,Finset.card_univ,Fintype.card_congr (tailRowEquiv i),
    Fintype.card_fin]

abbrev ScaleIdx (N : ℕ) := TailIdx N ⊕ UpIdx N

def vecMat (e : Fin n ≃ ScaleIdx N) (p : Mat K N) : Mat K n :=
  (Matrix.fromBlocks (scaleMat p) 0 0 (1 : Matrix (UpIdx N) (UpIdx N) K)).submatrix e e

lemma vecDet (e : Fin n ≃ ScaleIdx N) (p : Mat K N) (hp : IsPar 1 p) :
    (vecMat e p).det = ∏ i : Fin N, (p i i)^i.val := by
  rw [vecMat,Matrix.det_submatrix_equiv_self,Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,mul_one,
    scaleDet p hp]

lemma vecMul (e : Fin n ≃ ScaleIdx N) (p : Mat K N) (a : Var K N) :
    (vecMat e p).mulVec (Sum.elim a.1 a.2 ∘ e) =
      Sum.elim (Var.scale p a).1 (Var.scale p a).2 ∘ e := by
  let A := Matrix.fromBlocks (scaleMat p) 0 0 (1 : Matrix (UpIdx N) (UpIdx N) K)
  let x := Sum.elim a.1 a.2
  have he (i : Fin n) : (vecMat e p).mulVec (x ∘ e) i = A.mulVec x (e i) :=
    e.sum_comp (fun j => A (e i) j * x j)
  funext i
  rw [he]
  unfold A
  rw [Matrix.fromBlocks_mulVec,Matrix.zero_mulVec,Matrix.zero_mulVec,Matrix.one_mulVec, add_zero,zero_add]
  change Sum.elim ((scaleMat p).mulVec a.1) a.2 (e i) = _
  rw [scaleMul]
  rfl

end Jac65
end
end


section
noncomputable section
namespace Jac65
open MeasureTheory
variable {K : Type} [Field K] {N n : ℕ}

def pack [TopologicalSpace K] (e : Fin n ≃ ScaleIdx N) : Var K N ≃ₜ+ Vec K n where
  toFun a := Sum.elim a.1 a.2 ∘ e
  invFun x := (x ∘ e.symm ∘ Sum.inl, x ∘ e.symm ∘ Sum.inr)
  left_inv := by intro a; ext <;> simp
  right_inv := by
    intro x
    funext i
    change Sum.elim _ _ (e i) = x i
    generalize h : e i = j
    have he : i = e.symm j := (e.eq_symm_apply.mpr h)
    cases j <;> simp [he]
  map_add' := by
    intro a b
    funext i
    simp only [Function.comp_apply,Pi.add_apply]
    cases e i <;> rfl
  continuous_toFun := by
    apply continuous_pi
    intro i
    simp only [Function.comp_apply]
    cases e i
    · exact (continuous_apply _).comp continuous_fst
    exact (continuous_apply _).comp continuous_snd
  continuous_invFun := (continuous_pi fun _ => continuous_apply _).prodMk
    (continuous_pi fun _ => continuous_apply _)

variable [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]
  (μ : Measure K) [μ.IsAddHaarMeasure] (U : Set K) (hu : IsOpen U) (huc : IsCompact U)
  (hun : U.Nonempty)
include hu huc hun

theorem scale_int_aux (ν : Measure (Vec K n)) [ν.IsAddHaarMeasure]
    (d : Mat K n) (hd : d.det ≠ 0) (f : Vec K n → ℂ) :
    (∫ x, f (d.mulVec x) ∂ν) = (absK μ U d.det : ℂ)⁻¹ * ∫ x, f x ∂ν := by
  let T := opEquiv d hd
  have hreg : ν.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure ν
  have h := addEquivAddHaarChar_smul_map ν T
  have h' := congrArg (fun ξ : Measure (Vec K n) => ∫ x, f x ∂ξ) h
  have he : MeasurableEmbedding T := T.toMeasurableEquiv.measurableEmbedding
  rw [integral_smul_nnreal_measure,he.integral_map] at h'
  rw [← matrix_abs μ U hu huc hun d hd T (fun _ => rfl)]
  rw [←h',NNReal.smul_def,Complex.real_smul]
  exact (inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr
    (NNReal.coe_ne_zero.mpr (addEquivAddHaarChar_pos T).ne')) _).symm

theorem var_scale (ν : Measure (Var K N)) [ν.IsAddHaarMeasure]
    (p : Mat K N) (hp : IsPar 1 p) (f : Var K N → ℂ)
    (_hf : IsLocallyConstant f) (_hc : HasCompactSupport f) :
    (∫ a, f (Var.scale p a) ∂ν) = (modulus (absK μ U) p)⁻¹ * ∫ a, f a ∂ν := by
  let e := (Fintype.equivFin (ScaleIdx N)).symm
  let T := pack (K := K) e
  have hd : (vecMat e p).det ≠ 0 := by
    rw [vecDet e p hp]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (par_diag_ne hp i))
  have hmod : (absK μ U (vecMat e p).det : ℂ) = modulus (absK μ U) p := by
    rw [vecDet e p hp,abs_prod μ U hu huc hun _ _ (fun i => pow_ne_zero _ (par_diag_ne hp i)),
      Complex.ofReal_prod]
    apply Finset.prod_congr rfl
    intro i _
    rw [abs_pow μ U hu huc hun _ (par_diag_ne hp i),Complex.ofReal_pow]
  have : (ν.map T).IsAddHaarMeasure := T.isAddHaarMeasure_map ν
  have he := scale_int_aux μ U hu huc hun (ν.map T) (vecMat e p) hd (fun x => f (T.symm x))
  have heq (x : Var K N) : (vecMat e p).mulVec (T x) = T (Var.scale p x) := vecMul e p x
  have he' : MeasurableEmbedding T := T.toMeasurableEquiv.measurableEmbedding
  rw [hmod,he'.integral_map,
    he'.integral_map] at he
  simpa only [heq,T.symm_apply_apply] using he

end Jac65
end
end


section
noncomputable section
namespace Jac65
open Filter Topology MeasureTheory
open scoped Classical
variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {N : ℕ} {ψ : K → ℂ}
  {r : K → ℝ} {χ : Fin N → K → ℂ}
  {f : Mat K (N+N) → ℂ}

omit [ValuativeRel K] [IsNonarchimedeanLocalField K] in
lemma chart_cut (hr : r 1 = 1) (hχ : Chars χ) (hf : induced r χ 2 f)
    (h T q : Mat K N) :
    f (chart h T q) = f (chart h (tmat (tvec T)) q) := by
  have he : tmat (tvec T) = trim T := by
    ext i j
    rcases lt_or_ge (i.val+j.val) N with h|h
    · simp [tmat,tvec,trim,h,h.not_ge]
    simp [tmat,tvec,trim,h,h.not_gt]
  obtain ⟨p,hp,hb,he'⟩ := chart_trim h T q
  rw [he,he',hf.mult _ _ hp]
  have ht : multiplier r χ 2 p = 1 := by
    apply Finset.prod_eq_one
    intro i _
    simp [hb,(hχ i).1,hr]
  rw [ht,one_mul]

omit [ValuativeRel K] [IsNonarchimedeanLocalField K] in
lemma chart_right_cut (hr : r 1 = 1) (hχ : Chars χ) (hf : induced r χ 2 f)
    (h : Mat K N) (u : Mat K (N+N)) (hu : Uni N u) :
    ∃ X v : Mat K N, Uni N v ∧ (∀ ψ : K → ℂ, uchar ψ N u = uchar ψ N v) ∧
      ∀ a : Var K N, f (grid h a * u) =
        f (grid h (Var.shear v (fun q => h * X * q⁻¹) a)) := by
  obtain ⟨X,v,hv,hchar,he⟩ := chart_right u hu
  refine ⟨X,v,hv,hchar,fun a => ?_⟩
  simp only [grid,Var.shear,he _ _ _ (qmat_uni _),qmat_qvec ((qmat_uni _).mul hv)]
  rw [chart_cut hr hχ hf]
  have he' (T : Mat K N) : tvec (tmat a.1 + T) = a.1 + tvec T := by
    change tvec (tmat a.1) + tvec T = a.1 + tvec T
    rw [tvec_tmat]
  rw [he']

omit [ValuativeRel K] [IsNonarchimedeanLocalField K] in
lemma rhythm_shear (hψ : Char ψ) (v : Mat K N) (hv : Uni N v)
    (X : Mat K N → Mat K N) (a : Var K N) :
    rhythm ψ (Var.shear v X a) = rhythm ψ a * uchar ψ N v := by
  rw [rhythm,Var.shear,qmat_qvec ((qmat_uni _).mul hv),
    uchar_mul ψ hψ (qmat_uni _) hv]
  rfl

lemma good_uni (hf : f ∈ GoodSpace r χ) (u : Mat K (N+N)) (hu : Uni N u) :
    (fun x => f (x*u)) ∈ GoodSpace r χ := by
  refine ⟨ind_right _ _ _ _ u hu.det _ hf.1,fun x hx => hf.2 _ ?_⟩
  exact (level_eq (s := N) (fun q j hj => profile_uni x u N q j hu hj)).trans_lt hx

variable [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]
    (ν : Measure (Var K N)) [ν.IsAddHaarMeasure]
    (hcl : ChartLocal K N) (hunq : GridUniq K N) (hs : GridSpec K N)

include hcl hunq hs in
lemma slice_integrable (hψ : Char ψ) (hf : f ∈ GoodSpace r χ)
    {h : Mat K N} (hh : h.det ≠ 0) : Integrable (slice ψ f h) ν :=
  (slice_lc hψ hs hf.1 h hh).continuous.integrable_of_hasCompactSupport
    (slice_compact hcl hunq hs hf _ hh)

def sliceInt (ψ : K → ℂ) (hψ : Char ψ) (r : K → ℝ) (χ : Fin N → K → ℂ)
    (hcl : ChartLocal K N) (hunq : GridUniq K N) (hs : GridSpec K N)
    (h : Mat K N) (hh : h.det ≠ 0) : GoodSpace r χ →ₗ[ℂ] ℂ where
  toFun f := ∫ a, slice ψ f.val h a ∂ν
  map_add' f g := by
    have he : slice ψ (f.val+g.val) h = fun a => slice ψ f.val h a + slice ψ g.val h a := by
      funext a; simp [slice,mul_add]
    simp only [Submodule.coe_add,he]
    exact integral_add (slice_integrable ν hcl hunq hs hψ f.2 hh)
      (slice_integrable ν hcl hunq hs hψ g.2 hh)
  map_smul' c f := by
    have he : slice ψ (c • f.val) h = fun a => c * slice ψ f.val h a := by
      funext a; simp [slice,mul_left_comm c]
    simp only [Submodule.coe_smul_of_tower, he,integral_const_mul,RingHom.id_apply,smul_eq_mul]

include hcl hunq hs in
lemma slice_inv (hψ : Char ψ) (hr : r 1 = 1) (hχ : Chars χ)
    (hf : f ∈ GoodSpace r χ) (h : Mat K N) (hh : h.det ≠ 0)
    (u : Mat K (N+N)) (hu : Uni N u) :
    (∫ a, slice ψ (fun x => (uchar ψ N u)⁻¹ * f (x*u)) h a ∂ν) =
      ∫ a, slice ψ f h a ∂ν := by
  obtain ⟨X,v,hv,hchar,he⟩ := chart_right_cut hr hχ hf.1 h u hu
  let Y := fun q : Mat K N => h * X * q⁻¹
  have hy : ∀ q, Uni N q → ContinuousAt Y q := fun q hq =>
    continuousAt_const.mul (inv_near hq.det)
  rw [← var_shear ν v hv Y hy (slice ψ f h) (slice_lc hψ hs hf.1 h hh)
    (slice_compact hcl hunq hs hf h hh)]
  congr 1
  funext a
  simp only [slice,he,hchar,rhythm_shear hψ _ hv,mul_inv_rev,Y]
  ring

include hcl hunq hs in
lemma slice_zero (hψ : Char ψ) (hr : r 1 = 1) (hχ : Chars χ)
    (hf : f ∈ GoodSpace r χ) (h : Mat K N) (hh : h.det ≠ 0)
    (hrel : f ∈ relDer ψ N {z | induced r χ 2 z}) :
    (∫ a, slice ψ f h a ∂ν) = 0 := by
  let J := sliceInt ν ψ hψ r χ hcl hunq hs h hh
  obtain ⟨L,hL⟩ := J.exists_extend
  have he (g) (hg : g ∈ GoodSpace r χ) :
      L g = ∫ a, slice ψ g h a ∂ν :=
    DFunLike.congr_fun hL (⟨g,hg⟩ : GoodSpace r χ)
  let W : Submodule ℂ ((Mat K (N+N) → ℂ) × ℂ) :=
    LinearMap.ker ((L.comp (LinearMap.fst ℂ _ _)) -
      (L f) • (LinearMap.snd ℂ _ _))
  have hmem : ((0 : Mat K (N+N) → ℂ),(1 : ℂ)) ∈ W := by
    refine (Submodule.span_le.mpr ?_) (Exact.avg_zero ψ hψ N
      {z | induced r χ 2 z} (fun _ hz => hz.2.1) f hrel)
    rintro _ ⟨u,hu,rfl⟩
    change L (fun x => (uchar ψ N u)⁻¹ * f (x*u)) - L f * 1 = 0
    have hm : (fun x => (uchar ψ N u)⁻¹ * f (x*u)) ∈ GoodSpace r χ :=
      (GoodSpace r χ).smul_mem _ (good_uni hf u hu)
    rw [he _ hm,he _ hf,mul_one,slice_inv ν hcl hunq hs hψ hr hχ hf h hh u hu,sub_self]
  change L 0 - L f * 1 = 0 at hmem
  simpa [he _ hf] using hmem
end Jac65
end
end


section
noncomputable section
namespace Jac65
open Filter Topology MeasureTheory
open scoped Classical
variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {N : ℕ} {ψ : K → ℂ}
  {r : K → ℝ} {χ : Fin N → K → ℂ}
  {f y : Mat K (N+N) → ℂ}

omit [ValuativeRel K] [IsNonarchimedeanLocalField K] in
lemma grid_reduce (hcl : ChartLocal K N)
    (hr : r 1 = 1) (hχ : Chars χ) (hf : induced r χ 2 f)
    {D : Set (Mat K N)}
    (hcov : ∀ h : Mat K N, h.det ≠ 0 → ∃ p, IsPar 1 p ∧ p*h ∈ D)
    (hz : ∀ h ∈ D, ∀ a, f (grid h a) = 0) :
    ∀ g, GoodOrb N N g → f g = 0 := by
  intro g hg
  by_cases hi : g.det = 0
  · exact hf.1 _ hi
  obtain ⟨p,h,a,_,_,_,he⟩ := grid_local hcl g hi hg
  obtain ⟨hp,hh,hg'⟩ := he.self_of_nhds hi hg
  obtain ⟨u,hu,hd⟩ := hcov _ hh
  obtain ⟨q,hq,_,hq'⟩ := chart_scale (h g) (tmat (a g).1) (qmat (a g).2) u hu
  have hz' : f (q * grid (h g) (a g)) = 0 := by
    unfold grid
    rw [← hq',chart_cut hr hχ hf]
    exact hz _ hd (Var.scale u (a g))
  have heq : (q*p g)⁻¹ * (q*grid (h g) (a g)) = g := by
    rw [← hg',← mul_assoc q,← mul_assoc,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hq.mul hp).1),one_mul]
  exact (congrArg f heq).symm.trans ((hf.mult _ _ (hq.mul hp).inv).trans
    (mul_eq_zero_of_right _ hz'))

lemma grid_avg (hψ : Char ψ) (hr : r 1 = 1) (hχ : Chars χ)
    (hf : induced r χ 2 f) (hy : induced r χ 2 y)
    (hspan : (y, (1:ℂ)) ∈ Submodule.span ℂ {p : (Mat K (N+N) → ℂ) × ℂ |
        ∃ u, Uni N u ∧ (∀ x, y (x*u) = uchar ψ N u * y x) ∧
          p = ((fun x => (uchar ψ N u)⁻¹ * f (x*u)),1)})
    (h : Mat K N)
    (he : ∀ b, f (grid h b) ≠ 0 →
        y (grid h b) = rhythm ψ b * y (chart h 0 1))
    (a : Var K N) (ha : y (grid h a) ≠ 0) :
    slice ψ y h a = y (chart h 0 1) := by
  have hh' : ∃ u, Uni N u ∧ f (grid h a * u) ≠ 0 ∧
      y (grid h a * u) = uchar ψ N u * y (grid h a) := by
    by_contra hn
    apply ha
    change (y,(1:ℂ)).1 (grid h a) = 0
    generalize hp : (y,(1:ℂ)) = z at hspan ⊢
    clear hp
    induction hspan using Submodule.span_induction with
    | mem p hp =>
      obtain ⟨u,hu,hact,rfl⟩ := hp
      change (uchar ψ N u)⁻¹ * f (grid h a * u) = 0
      rw [show f (grid h a * u) = 0 from by
        by_contra hh
        exact hn ⟨u,hu,hh,hact _⟩,mul_zero]
    | zero => rfl
    | add _ _ _ _ hx hy => simp [hx,hy]
    | smul _ _ _ hx => simp [hx]
  obtain ⟨u,hu,hfu,hyu⟩ := hh'
  obtain ⟨X,v,hv,hc,hact⟩ := chart_right u hu
  let Y := fun q : Mat K N => h * X * q⁻¹
  let b := Var.shear v Y a
  have hEq (w : Mat K (N+N) → ℂ) (hw : induced r χ 2 w) :
      w (grid h a * u) = w (grid h b) := by
    simp only [grid,b,Var.shear,hact _ _ _ (qmat_uni _),qmat_qvec ((qmat_uni _).mul hv)]
    rw [chart_cut hr hχ hw]
    have he' (T : Mat K N) : tvec (tmat a.1 + T) = a.1 + tvec T := by
      change tvec (tmat a.1) + tvec T = a.1 + tvec T
      rw [tvec_tmat]
    rw [he']
  have hf' : f (grid h b) ≠ 0 := (hEq f hf) ▸ hfu

  have hn : uchar ψ N v ≠ 0 := hψ.nz _
  have hd : rhythm ψ a ≠ 0 := hψ.nz _
  rw [hEq y hy,he b hf',hc ψ] at hyu
  change rhythm ψ (Var.shear v Y a) * _ = _ at hyu
  rw [rhythm_shear hψ v hv,mul_comm (rhythm ψ a),mul_assoc] at hyu
  rw [slice,← mul_left_cancel₀ hn hyu,inv_mul_cancel_left₀ hd]

variable [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]
    (ν : Measure (Var K N)) [ν.IsAddHaarMeasure]
    (hcl : ChartLocal K N) (hunq : GridUniq K N) (hs : GridSpec K N)

omit [ValuativeRel K] [IsNonarchimedeanLocalField K] in
lemma zero_constant (w : Var K N → ℂ) (hl : IsLocallyConstant w)
    (hk : HasCompactSupport w) (c : ℂ)
    (h : ∀ a, w a ≠ 0 → w a = c) (hz : (∫ a, w a ∂ν) = 0) : ∀ a, w a = 0 := by
  intro a
  by_contra ha
  have ho : IsOpen (Function.support w) := hl.continuous.isOpen_support
  have hv : ν.real (Function.support w) ≠ 0 := by
    apply ENNReal.toReal_ne_zero.mpr
    exact ⟨(ho.measure_pos ν ⟨a,ha⟩).ne', (lt_of_le_of_lt
      (measure_mono (subset_tsupport w)) hk.measure_lt_top).ne⟩
  have he : w = (Function.support w).indicator (fun _ => c) := by
    funext t
    by_cases ht : w t = 0
    · simp [ht,Set.indicator,Function.mem_support]
    exact (h t ht).trans (Set.indicator_of_mem (show t ∈ Function.support w from ht) (fun _ => c)).symm
  conv_lhs at hz => rw [he]
  rw [integral_indicator_const c ho.measurableSet] at hz
  exact ha ((h a ha).trans ((smul_eq_zero.mp hz).resolve_left hv))

include hcl hunq hs in
lemma top_kernel (hψ : Char ψ) (hr : r 1 = 1) (hχ : Chars χ)
    (hf : f ∈ GoodSpace r χ)
    (hz : ∀ h : Mat K N, h.det ≠ 0 → (∫ a, slice ψ f h a ∂ν) = 0) :
    f ∈ relDer ψ N {z | induced r χ 2 z} := by
  obtain ⟨D,hD,hdi,hcov⟩ := flag_compact K N
  obtain ⟨A,hA,ha⟩ := grid_support hcl hunq hs hf D hD hdi
  let T := (fun z : Mat K N × Var K N => gridUni z.1 z.2) '' (D ×ˢ A)
  have hT : IsCompact T :=
    (hD.prod hA).image_of_continuousOn fun z h =>
      (gridUni_near (hdi z.1 h.1) z.2).continuousWithinAt
  have hR : Rinv (IndSpace r χ 2 (N+N)) := ind_right r χ 2 _
  obtain ⟨y,hy,hm,hspan,hu⟩ := Exact.avg_uni ψ hψ N T hT _ hR f hf.1 hf.1.2.1
  have hy' : y ∈ GoodSpace r χ := by
    refine ⟨hy,fun g hg => ?_⟩
    by_contra hh
    obtain ⟨u,hu,hfu,_⟩ := avg_witness hspan _ hh
    apply hfu
    exact hf.2 _ ((level_eq (s := N) (fun q j hj => profile_uni g u N q j hu hj)).trans_lt hg)
  have hzy (h : Mat K N) (hh : h.det ≠ 0) : (∫ a, slice ψ y h a ∂ν) = 0 := by
    have h₁ := slice_zero ν hcl hunq hs hψ hr hχ ((GoodSpace r χ).sub_mem hy' hf) h hh hm
    let L := sliceInt ν ψ hψ r χ hcl hunq hs h hh
    have h₂ : L (⟨y,hy'⟩ - ⟨f,hf⟩) = 0 := h₁
    rw [map_sub,sub_eq_zero] at h₂
    exact h₂.trans (hz h hh)
  have hgrid : ∀ h ∈ D, ∀ a, y (grid h a) = 0 := by
    intro h hh
    have he (a : Var K N) (ha' : f (grid h a) ≠ 0) :
        y (grid h a) = rhythm ψ a * y (chart h 0 1) := by
      obtain ⟨h₁,h₂⟩ := gridUni_mul h (hdi _ hh) a
      rw [h₂,hu _ (Set.mem_image_of_mem _ (show (h,a) ∈ D ×ˢ A from
        ⟨hh,ha h hh a ha'⟩)) h₁,gridUni_char]
    have hzero := zero_constant ν _ (slice_lc hψ hs hy h (hdi _ hh))
      (slice_compact hcl hunq hs hy' h (hdi _ hh)) (y (chart h 0 1))
      (fun a hA => grid_avg hψ hr hχ hf.1 hy hspan h he a (right_ne_zero_of_mul hA))
      (hzy h (hdi _ hh))
    intro a
    exact (mul_eq_zero.mp (hzero a)).resolve_left (inv_ne_zero (hψ.nz _))
  have hrel := van_of_bad hψ hr hχ (s := N) le_rfl (by omega) (show induced r χ 2 y from hy)
    (grid_reduce hcl hr hχ hy hcov hgrid)
  simpa using Submodule.sub_mem _ hrel hm
end Jac65
end
end


section
noncomputable section
namespace Jac65
open MeasureTheory Filter Topology
variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {l : ℕ}

theorem near_one {W : Set (Mat K l)} (hw : W ∈ 𝓝 1) :
    ∃ C : Set (Mat K l), IsCompact C ∧ IsOpen C ∧ 1 ∈ C ∧ C ⊆ W := by
  have ha : Tendsto (fun x : Mat K l => x + 1) (𝓝 0) (𝓝 1) := by
    simpa using (show Continuous (fun x : Mat K l => x+1) from
      continuous_id.add continuous_const).tendsto 0
  have h : (fun x : Fin l → Fin l → K => Matrix.of x + 1) ⁻¹' W ∈ 𝓝 (0 : Fin l → Fin l → K) := ha hw
  rw [nhds_pi] at h
  change _ ∈ Filter.pi (fun _ : Fin l => 𝓝 (0 : Fin l → K)) at h
  simp only [nhds_pi] at h
  have hh := ((IsValuativeTopology.hasBasis_nhds_zero K).pi_self
    (ι := Fin l)).pi_self (ι := Fin l)
  obtain ⟨⟨_,_,r⟩,_,hr⟩ := hh.mem_iff.mp h
  let B := (ValuativeRel.valuation K).ltAddSubgroup r
  have ho : IsOpen (B : Set K) := B.isOpen_of_mem_nhds (g := 0)
    ((IsValuativeTopology.hasBasis_nhds_zero K).mem_of_mem (i := r) trivial)
  have hc : IsCompact (B : Set K) :=
    (IsNonarchimedeanLocalField.isCompact_closedBall K r).of_isClosed_subset
      (B.isClosed_of_isOpen ho) (fun x hx => (show ValuativeRel.valuation K x < r.val from hx).le)
  let C : Set (Mat K l) := (B : Set K).matrix
  refine ⟨(fun x : Mat K l => x+1) '' C,
    hc.matrix.image (continuous_id.add continuous_const),
    (Homeomorph.addRight (1 : Mat K l)).isOpenMap C ho.matrix,⟨0,fun _ _ => B.zero_mem,zero_add _⟩,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  exact @hr (fun i j => x i j) (fun i _ j _ => hx i j)

theorem inv_one_tendsto (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (l : ℕ) :
    Tendsto (fun g : Mat K l => g⁻¹) (𝓝 1) (𝓝 1) := by
  have hi : ContinuousAt Ring.inverse (1 : Mat K l).det := by
    rw [Matrix.det_one,show (Ring.inverse : K → K) = Inv.inv by funext x; exact Ring.inverse_eq_inv x]
    exact continuousAt_inv₀ one_ne_zero
  simpa using (continuousAt_matrix_inv _ hi).tendsto

theorem near_mul_set {C : Set (Mat K l)} (ho : IsOpen C) (hc : IsCompact C) :
    ∀ᶠ x in 𝓝 (1 : Mat K l), x.det ≠ 0 ∧ (∀ y ∈ C, x*y ∈ C) ∧ ∀ y ∈ C, x⁻¹*y ∈ C := by
  have he : ∀ᶠ x in 𝓝 (1 : Mat K l), ∀ y ∈ C, x*y ∈ C := by
    apply hc.eventually_forall_of_forall_eventually
    intro y hy
    exact (continuous_mul.tendsto (1,y)).eventually (ho.mem_nhds (by simpa using hy))
  exact ((continuous_id.matrix_det.tendsto (1 : Mat K l)).eventually
    (eventually_ne_nhds (by simp))).and (he.and ((inv_one_tendsto K l).eventually he))

end Jac65
end
end
