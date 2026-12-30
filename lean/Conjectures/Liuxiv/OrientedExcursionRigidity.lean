import Mathlib

noncomputable section
namespace OrthoRig
open Matrix
abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℂ
def SO {d : ℕ} (A : Mat d) := A.transpose * A = 1 ∧ A.det = 1
def rot (x y z : ℂ) : Mat 6 :=
    !![0,x,0,0,0,0; -x,0,0,0,0,0; 0,0,0,y,0,0; 0,0,-y,0,0,0;
      0,0,0,0,0,z; 0,0,0,0,-z,0]
def A := rot 1 0 1 + Matrix.diagonal ![0,0,1,1,0,0]
def B := rot 0 1 1 + Matrix.diagonal ![1,1,0,0,0,0]
def C := rot (-1) 0 1 + Matrix.diagonal ![0,0,1,1,0,0]
def D (X Y Z : Mat 6) :=
    let T := (X + Y) * Z.transpose
    ∑ s : Equiv.Perm (Fin 6), ((Equiv.Perm.sign s).val : ℂ) *
      T (s 0) (s 1) * T (s 2) (s 3) * T (s 4) (s 5)
abbrev GP := Multiplicative (ZMod 4 × ZMod 4)
def x : GP := Multiplicative.ofAdd ((1,0) : ZMod 4 × ZMod 4)
def y : GP := Multiplicative.ofAdd ((0,1) : ZMod 4 × ZMod 4)
variable {d : ℕ} {J : Type}
def Pol (f : (J → Mat d) → ℂ) :=
  ∃ p : MvPolynomial (J × Fin d × Fin d) ℂ, ∀ z, f z =
    MvPolynomial.eval (fun a => z a.1 a.2.1 a.2.2) p
def Orb (z w : J → Mat d) :=
  ∃ s : Mat d, SO s ∧ ∀ j, s * z j = w j * s
def Cls (z : J → Mat d) := ∀ w, ¬ Orb z w →
  ∃ f, Pol f ∧ f w ≠ 0 ∧ ∀ v, Orb z v → f v = 0
def act (s : Mat d) (z : J → Mat d) : J → Mat d := fun j => s * z j * s.transpose
def Sep (z w : J → Mat d) :=
  ∃ f, Pol f ∧ f z ≠ f w ∧ ∀ s : Mat d, SO s → ∀ u, f (act s u) = f u


theorem soR {s : Mat d} (h : SO s) : s * sᵀ = 1 := mul_eq_one_comm.mp h.1

theorem soMul {s t : Mat d} (h : SO s) (k : SO t) : SO (s*t) := by
  constructor
  · rw [transpose_mul,mul_assoc,← mul_assoc sᵀ s,h.1,one_mul,k.1]
  · rw [det_mul,h.2,k.2,one_mul]

theorem soStar {s : Mat d} (h : SO s) : SO (sᴴ) := by
  constructor
  · have he := congrArg Matrix.conjTranspose (soR h)
    simpa only [Matrix.conjTranspose_mul,transpose_conjTranspose,conjTranspose_transpose,
      conjTranspose_one] using he
  · rw [det_conjTranspose,h.2,star_one]

theorem soId : SO (1 : Mat d) := ⟨by simp,Matrix.det_one⟩

theorem orbDis {z w u : J → Mat d} (hz : Orb z u) (hw : Orb w u) : Orb z w := by
  obtain ⟨s,hs,he⟩ := hz
  obtain ⟨t,ht,hg⟩ := hw
  refine ⟨tᵀ*s,soMul (t := s) (s := tᵀ) ⟨by rw [transpose_transpose,soR ht],
    by rw [det_transpose,ht.2]⟩ hs,?_⟩
  intro j
  have hu : tᵀ * u j = w j * tᵀ := by
    calc
      _ = tᵀ * (u j * t) * tᵀ := by rw [mul_assoc, mul_assoc, soR ht, mul_one]
      _ = _ := by rw [← hg, ← mul_assoc,ht.1,one_mul]
  rw [mul_assoc,he,← mul_assoc,hu,mul_assoc]

theorem orbAct {z w : J → Mat d} (hw : Orb z w) (s : Mat d) (hs : SO s) :
    Orb z (act s w) := by
  obtain ⟨t,ht,h⟩ := hw
  refine ⟨s*t,soMul hs ht,fun j => ?_⟩
  unfold act
  rw [mul_assoc,h,mul_assoc (s*w j),← mul_assoc sᵀ s,hs.1,one_mul,mul_assoc]

abbrev Idx (d : ℕ) (J : Type) := J × Fin d × Fin d
def coord (z : J → Mat d) (a : Idx d J) := z a.1 a.2.1 a.2.2
def zeroId (z : J → Mat d) : Ideal (MvPolynomial (Idx d J) ℂ) :=
  MvPolynomial.vanishingIdeal ℂ (coord '' {v | Orb z v})

theorem zeroMem (z : J → Mat d) (p : MvPolynomial (Idx d J) ℂ) :
    p ∈ zeroId z ↔ ∀ v, Orb z v → MvPolynomial.eval (coord v) p = 0 := by
  unfold zeroId
  simp [MvPolynomial.mem_vanishingIdeal_iff,MvPolynomial.aeval_eq_eval]

theorem getSep [Fintype J] (z w : J → Mat d) (h : Cls z) (g : Cls w) (ne : ¬ Orb z w) :
    ∃ p : MvPolynomial (Idx d J) ℂ,
      (∀ v, Orb z v → MvPolynomial.eval (coord v) p = 0) ∧
      (∀ v, Orb w v → MvPolynomial.eval (coord v) p = 1) := by
  have hi : zeroId z ⊔ zeroId w = ⊤ := by
    by_contra hn
    obtain ⟨M,hM,hsub⟩ := Ideal.exists_le_maximal _ hn
    obtain ⟨f,hf⟩ := MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton.mp hM
    let v : J → Mat d := fun j => Matrix.of fun i k => f (j,i,k)
    have hv : coord v = f := rfl
    have inOrbit (u : J → Mat d) (hc : Cls u) (hle : zeroId u ≤ M) : Orb u v := by
      by_contra hno
      obtain ⟨a,⟨p,hp⟩,hh,hz⟩ := hc v hno
      have hm : p ∈ M := hle ((zeroMem u p).mpr fun x hx => (hp x).symm.trans (hz x hx))
      rw [hf, MvPolynomial.mem_vanishingIdeal_singleton_iff,
        MvPolynomial.aeval_eq_eval,← hv] at hm
      exact hh ((hp v).trans hm)
    exact ne (orbDis (inOrbit z h (le_sup_left.trans hsub)) (inOrbit w g (le_sup_right.trans hsub)))
  have h1 : (1 : MvPolynomial (Idx d J) ℂ) ∈ zeroId z ⊔ zeroId w := hi.symm ▸ Submodule.mem_top
  obtain ⟨p,hp,r,hr,he⟩ := Submodule.mem_sup.mp h1
  refine ⟨p,(zeroMem z p).mp hp,?_⟩
  intro v hv
  have hh := congrArg (MvPolynomial.eval (coord v)) he
  rwa [map_add,(zeroMem w r).mp hr v hv,add_zero,map_one] at hh


abbrev Poly (d : ℕ) (J : Type) := MvPolynomial (Idx d J) ℂ
def Fit (p : Poly d J) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (t : ι → Poly d J) (a : ι → ℂ),
    p = ∑ i, MvPolynomial.C (a i) * t i ∧
    ∀ (s : Mat d) (z w : J → Mat d),
      (∑ i, MvPolynomial.eval (coord (act s w)) (t i) *
        star (MvPolynomial.eval (coord z) (t i))) =
      (∑ i, MvPolynomial.eval (coord w) (t i) *
        star (MvPolynomial.eval (coord (act sᴴ z)) (t i)))

theorem fitAdd {p r : Poly d J} (hp : Fit p) (hr : Fit r) : Fit (p+r) := by
  obtain ⟨ι,_,t,a,rfl,h⟩ := hp
  obtain ⟨κ,_,v,b,rfl,g⟩ := hr
  refine ⟨ι ⊕ κ,inferInstance,Sum.elim t v,Sum.elim a b,?_,?_⟩
  · simp [Fintype.sum_sum_type]
  · intro s z w
    simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,h s z w,g s z w]

theorem fitMul {p r : Poly d J} (hp : Fit p) (hr : Fit r) : Fit (p*r) := by
  obtain ⟨ι,_,t,a,rfl,h⟩ := hp
  obtain ⟨κ,_,v,b,rfl,g⟩ := hr
  refine ⟨ι × κ,inferInstance,fun i => t i.1 * v i.2,fun i => a i.1 * b i.2,?_,?_⟩
  · rw [Finset.sum_mul]
    simp only [Fintype.sum_prod_type, Finset.mul_sum, map_mul]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  · intro s z w
    have eq := congrArg₂ (· * ·) (h s z w) (g s z w)
    simp only [Finset.sum_mul] at eq
    simp only [Finset.mul_sum] at eq
    simp only [Fintype.sum_prod_type, map_mul,star_mul]
    convert eq using 1 <;>
      apply Finset.sum_congr rfl <;> intro i _ <;>
      apply Finset.sum_congr rfl <;> intro j _ <;> ring

theorem frob (u v : Mat d) :
    (∑ i, ∑ j, u i j * star (v i j)) = (u * vᴴ).trace := by
  simp [Matrix.trace,Matrix.mul_apply]

theorem fitX [Fintype J] (a : Idx d J) : Fit (MvPolynomial.X a) := by
  classical
  refine ⟨Idx d J,inferInstance,MvPolynomial.X,fun i => if a = i then 1 else 0,?_,?_⟩
  · rw [Fintype.sum_eq_single a]
    · simp
    · intro b hb
      simp [Ne.symm hb]
  · intro s z w
    simp only [MvPolynomial.eval_X, Fintype.sum_prod_type,coord]
    apply Finset.sum_congr rfl
    intro i _
    rw [frob,frob]
    unfold act
    rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
      show sᴴᵀᴴ = sᵀ by ext; simp]
    simp only [mul_assoc]
    rw [Matrix.trace_mul_comm s]
    simp only [mul_assoc]

theorem fitAll [Fintype J] (p : Poly d J) : Fit p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨Unit,inferInstance,fun _ => 1,fun _ => a,?_,?_⟩
    · simp
    · intro s z w; simp
  | add p q hp hq => exact fitAdd hp hq
  | mul_X p i hp => exact fitMul hp (fitX i)


theorem invariantForm {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (u : (J → Mat d) → E)
    (hu : ∀ (s : Mat d) (v w : J → Mat d),
      inner ℂ (u v) (u (act s w)) = inner ℂ (u (act sᴴ v)) (u w))
    (S : Set (J → Mat d)) (hS : ∀ (s : Mat d), SO s → ∀ v ∈ S, act s v ∈ S)
    (a : E) (ha : ∀ (s : Mat d), SO s → ∀ v ∈ S, inner ℂ a (u (act s v)) = inner ℂ a (u v)) :
    ∃ b : E, (∀ v ∈ S, inner ℂ b (u v) = inner ℂ a (u v)) ∧
      ∀ (s : Mat d), SO s → ∀ v, inner ℂ b (u (act s v)) = inner ℂ b (u v) := by
  let L := Submodule.span ℂ (u '' S)
  let b := L.starProjection a
  have hb : b ∈ L := (L.orthogonalProjectionOnto a).property
  have mem (v) (hv : v ∈ S) : u v ∈ L := Submodule.subset_span ⟨v,hv,rfl⟩
  have he (v) (hv : v ∈ S) : inner ℂ b (u v) = inner ℂ a (u v) := by
    unfold b
    rw [Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr (mem v hv)]
  refine ⟨b,he,?_⟩
  intro s hs
  have aux (c : E) (hc : c ∈ L) :
      ∃ t ∈ L, ∀ v, inner ℂ c (u (act s v)) = inner ℂ t (u v) := by
    induction hc using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨v,hv,rfl⟩ := hy
      exact ⟨_,mem _ (hS _ (soStar hs) _ hv),hu s v⟩
    | zero => exact ⟨0,L.zero_mem,fun _ => by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨w,hw,he⟩ := hx
      obtain ⟨w',hw',he'⟩ := hy
      exact ⟨_,L.add_mem hw hw',fun v => by rw [inner_add_left,he,he',inner_add_left]⟩
    | smul c x _ hx =>
      obtain ⟨w,hw,he⟩ := hx
      exact ⟨_,L.smul_mem c hw,fun v => by rw [inner_smul_left,he,inner_smul_left]⟩
  obtain ⟨t,ht,het⟩ := aux b hb
  have ortho (x : E) (hx : x ∈ L) : inner ℂ (t-b) x = 0 := by
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨v,hv,rfl⟩ := hy
      rw [inner_sub_left, ← het,he _ (hS _ hs _ hv),he _ hv,ha _ hs _ hv,sub_self]
    | zero => simp
    | add _ _ _ _ h₁ h₂ => rw [inner_add_right,h₁,h₂,add_zero]
    | smul _ _ _ h => rw [inner_smul_right,h,mul_zero]
  have htb := sub_eq_zero.mp (inner_self_eq_zero.mp (ortho _ (L.sub_mem ht hb)))
  exact fun v => (het v).trans (by rw [htb])


theorem sepAll [Fintype J] (z w : J → Mat d)
    (hz : Cls z) (hw : Cls w) (hn : ¬ Orb z w) : Sep z w := by
  obtain ⟨p,hp,hq⟩ := getSep z w hz hw hn
  obtain ⟨ι,_,t,a,he,hk⟩ := fitAll p
  let u : (J → Mat d) → EuclideanSpace ℂ ι := fun v =>
    WithLp.toLp 2 (fun i => MvPolynomial.eval (coord v) (t i))
  let b : EuclideanSpace ℂ ι := WithLp.toLp 2 (fun i => star (a i))
  have pair (y : EuclideanSpace ℂ ι) (v : J → Mat d) :
      inner ℂ y (u v) = MvPolynomial.eval (coord v)
        (∑ i, MvPolynomial.C (star (y i)) * t i) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul,MvPolynomial.eval_C,mul_comm]
    rfl
  have ha (v : J → Mat d) : inner ℂ b (u v) = MvPolynomial.eval (coord v) p := by
    rw [pair,he]
    simp [b]
  have hu (s : Mat d) (i j : J → Mat d) :
      inner ℂ (u i) (u (act s j)) = inner ℂ (u (act sᴴ i)) (u j) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct,EuclideanSpace.inner_eq_star_dotProduct]
    exact hk s i j
  let S := {v | Orb z v ∨ Orb w v}
  have hS : ∀ (s : Mat d), SO s → ∀ v ∈ S, act s v ∈ S :=
    fun s hs _ hv => Or.imp (fun h => orbAct h s hs) (fun h => orbAct h s hs) hv
  have hin (s : Mat d) (hs : SO s) (v) (hv : v ∈ S) :
      inner ℂ b (u (act s v)) = inner ℂ b (u v) := by
    rw [ha,ha]
    rcases hv with h|h
    · rw [hp _ (orbAct h s hs),hp _ h]
    · rw [hq _ (orbAct h s hs),hq _ h]
  obtain ⟨c,hc,hinv⟩ := invariantForm u hu S hS b hin
  refine ⟨fun v => inner ℂ c (u v),⟨_,pair c⟩,?_,hinv⟩
  have hr (v : J → Mat d) : Orb v v := ⟨1,soId,by simp⟩
  change inner ℂ c (u z) ≠ inner ℂ c (u w)
  rw [hc z (Or.inl (hr z)),hc w (Or.inr (hr w)),ha,ha,hp z (hr z),hq w (hr w)]
  exact zero_ne_one

section avRotation

def avR : Mat 2 := !![0,1;-1,0]
def avD : Mat 2 := !![1,0;0,-1]
def avP (a : ZMod 4) := avR ^ a.val
lemma avR2 : avR * avR = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [avR,Matrix.mul_apply,Fin.sum_univ_two]
lemma avR4 : avR ^ 4 = 1 := by
  rw [show 4 = 2*2 from rfl,pow_mul,show avR ^ 2 = -1 from (pow_two _).trans avR2,
    neg_one_sq]
lemma avPadd (a b : ZMod 4) : avP (a+b) = avP a * avP b := by
  unfold avP
  rw [ZMod.val_add,← pow_add]
  conv_rhs => rw [← Nat.mod_add_div (a.val+b.val) 4, pow_add, pow_mul, avR4, one_pow,mul_one]
lemma avP0 : avP 0 = 1 := pow_zero _
lemma avP1 : avP 1 = avR := pow_one _
lemma avPm1 : avP (-1) = -avR := by
  change avR ^ 3 = _
  rw [pow_succ,pow_two,avR2,neg_one_mul]
lemma avSO (a : ZMod 4) : SO (avP a) := by
  have ht : avRᵀ = -avR := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [avR]
  have hd : avR.det = 1 := by simp [avR,det_fin_two]
  constructor
  · rw [avP,transpose_pow,ht,← (Commute.neg_left (Commute.refl avR)).mul_pow,
      neg_mul,avR2,neg_neg,one_pow]
  · rw [avP,det_pow,hd,one_pow]
lemma avReflect (a : ZMod 4) : avD * avP a = avP (-a) * avD := by
  have e : SemiconjBy avD avR (-avR) := by
    unfold SemiconjBy
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [avD,avR,Matrix.mul_apply,Fin.sum_univ_two]
  have hp (m : ℕ) : avP (-(m:ZMod 4)) = (-avR)^m := by
    induction m with
    | zero => rw [Nat.cast_zero,neg_zero,avP0,pow_zero]
    | succ m ih => rw [Nat.cast_succ,neg_add,avPadd,ih,avPm1,pow_succ]
  have hf := hp a.val
  rw [ZMod.natCast_zmod_val] at hf
  rw [hf]
  exact e.pow_right _

def avE : Fin 2 × Fin 3 ≃ Fin 6 :=
  (Equiv.prodComm (Fin 2) (Fin 3)).trans finProdFinEquiv

def avBlk : (Fin 3 → Mat 2) →+* Mat 6 :=
  (reindexAlgEquiv ℂ ℂ avE).toAlgHom.toRingHom.comp (blockDiagonalRingHom _ _ _)

lemma avBlkSO (M : Fin 3 → Mat 2) (ht : ∀ i, (M i)ᵀ * M i = 1)
    (hd : ∏ i, (M i).det = 1) : SO (avBlk M) := by
  constructor
  · have e : (avBlk M)ᵀ = avBlk (fun i => (M i)ᵀ) := by
      change ((reindex avE avE) (blockDiagonal M))ᵀ = _
      rw [transpose_reindex,blockDiagonal_transpose]
      rfl
    rw [e,← map_mul,← map_one avBlk]
    exact congrArg avBlk (funext ht)
  · change (reindex avE avE (blockDiagonal M)).det = 1
    rw [det_reindex_self,det_blockDiagonal,hd]

def avTriple (s a b : ZMod 4) : Fin 3 → Mat 2 := ![avP (s*a),avP b,avP (a+b)]

def avRep (s : ZMod 4) : GP →* Mat 6 where
  toFun g := avBlk (avTriple s g.toAdd.1 g.toAdd.2)
  map_one' := by
    change avBlk (avTriple s 0 0) = _
    rw [← map_one avBlk]
    congr 1
    ext1 i
    fin_cases i <;> simp [avTriple,avP0]
  map_mul' := by
    intro g h
    change avBlk (avTriple s (g.toAdd.1+h.toAdd.1) (g.toAdd.2+h.toAdd.2)) = _
    rw [← map_mul]
    congr 1
    ext1 i
    fin_cases i <;> simp only [avTriple,Pi.mul_apply,mul_add,add_add_add_comm g.toAdd.1, avPadd] <;> rfl

lemma avForm (x y z u v w : ℂ) : avBlk ![!![u,x;-x,u],!![v,y;-y,v],!![w,z;-z,w]] =
    rot x y z + Matrix.diagonal ![u,u,v,v,w,w] := by
  change reindex avE avE (blockDiagonal ![!![u,x;-x,u],!![v,y;-y,v],!![w,z;-z,w]]) = _
  ext i j
  rw [reindex_apply,Matrix.submatrix_apply,blockDiagonal_apply,Matrix.add_apply,Matrix.diagonal_apply]
  have E : ⇑avE.symm = ![(0,0),(1,0),(0,1),(1,1),(0,2),(1,2)] := by
    funext k
    fin_cases k <;> rfl
  rw [E]
  fin_cases i <;> fin_cases j <;> simp [rot]

lemma avGen : avRep 1 x = A ∧ avRep (-1) x = C ∧ avRep 1 y = B ∧ avRep (-1) y = B := by
  have e0 : (!![1,0;-(0:ℂ),1] : Mat 2) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have e1 : (!![0,-1;-(-1:ℂ),0] : Mat 2) = -avR := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [avR]
  have hx (s : ZMod 4) : avRep s x = avBlk ![avP s,1,avR] := by
    change avBlk (avTriple s 1 0) = _
    rw [avTriple,mul_one,add_zero,avP0,avP1]
  have hy (s : ZMod 4) : avRep s y = B := by
    change avBlk (avTriple s 0 1) = _
    rw [avTriple,mul_zero,zero_add,avP0,avP1]
    simpa only [B,e0,avR] using avForm 0 1 1 1 0 0
  refine ⟨?_,?_,hy _,hy _⟩
  · rw [hx,avP1]
    simpa only [A,e0,avR] using avForm 1 0 1 0 1 0
  · rw [hx,avPm1]
    simpa only [C,e0,e1,avR] using avForm (-1) 0 1 0 1 0

lemma avRepSO (s : ZMod 4) (g : GP) : SO (avRep s g) := by
  have h (i : Fin 3) : SO (avTriple s g.toAdd.1 g.toAdd.2 i) := by
    fin_cases i
    · exact avSO (s * g.toAdd.1)
    · exact avSO g.toAdd.2
    · exact avSO (g.toAdd.1 + g.toAdd.2)
  exact avBlkSO _ (fun i => (h i).1) (Finset.prod_eq_one fun i _ => (h i).2)

lemma avDorth : avDᵀ * avD = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [avD,Matrix.mul_apply,Fin.sum_univ_two]

lemma avChoice (a b : ZMod 4) :
    ∃ s, SO s ∧ s * avBlk (avTriple 1 a b) = avBlk (avTriple (-1) a b) * s := by
  have h : ∀ a b : ZMod 4, -a = a ∨ -b = b ∨ -(a+b) = a+b := by decide
  have hd : avD.det = -1 := by simp [avD,det_fin_two]
  simp only [avTriple,one_mul,neg_one_mul]
  rcases h a b with ha|hb|hc
  · exact ⟨1,⟨by simp, by simp⟩,by rw [ha,one_mul,mul_one]⟩
  · refine ⟨avBlk ![avD,avD,1], avBlkSO _ ?_ ?_, ?_⟩
    · intro i
      fin_cases i <;> simp [avDorth]
    · simp [Fin.prod_univ_three,hd]
    · rw [← map_mul,← map_mul]
      apply congrArg avBlk
      funext i
      have e := avReflect b
      rw [hb] at e
      fin_cases i <;> simp [e,avReflect a]
  · refine ⟨avBlk ![avD,1,avD], avBlkSO _ ?_ ?_, ?_⟩
    · intro i
      fin_cases i <;> simp [avDorth]
    · simp [Fin.prod_univ_three,hd]
    · rw [← map_mul,← map_mul]
      apply congrArg avBlk
      funext i
      have e := avReflect (a+b)
      rw [hc] at e
      fin_cases i <;> simp [e,avReflect a]

lemma avTest (a b : GP →* Mat 6) (ha : ∀ g, SO (a g)) (hb : ∀ g, SO (b g))
    (hc : ∀ g, ∃ s, SO s ∧ s * a g = b g * s)
    (f : Mat 6 → Mat 6 → ℂ)
    (hf : ∀ l r u v, SO l → SO r → SO u → SO v → f (l * u * r) (l * v * r) = f u v)
    (g h : GP) : f (a g) (a h) = f (b g) (b h) := by
  have h1 : SO (1 : Mat 6) := ⟨by simp,by simp⟩
  have e (p : GP →* Mat 6) (hp : ∀ i, SO (p i)) :
      f (p g) (p h) = f 1 (p (g⁻¹*h)) := by
    have h' := hf (p g⁻¹) 1 (p g) (p h) (hp _) h1 (hp _) (hp _)
    rwa [mul_one,mul_one,← map_mul,inv_mul_cancel,map_one,← map_mul,eq_comm] at h'
  rw [e a ha,e b hb]
  obtain ⟨s,hs,he⟩ := hc (g⁻¹*h)
  have hst : s*sᵀ = 1 := mul_eq_one_comm.mp hs.1
  have hs' : SO sᵀ := ⟨by rw [transpose_transpose,hst],by rw [det_transpose,hs.2]⟩
  have hd := hf s sᵀ 1 (a (g⁻¹*h)) hs hs' h1 (ha _)
  rwa [mul_one,hst,he,mul_assoc,hst,mul_one,eq_comm] at hd

theorem avPair : ∃ a b : GP →* Mat 6, a x = A ∧ b x = C ∧ a y = B ∧ b y = B ∧
    (∀ g, SO (a g) ∧ SO (b g) ∧ ∃ s, SO s ∧ s * a g = b g * s) ∧
    (∀ f : Mat 6 → Mat 6 → ℂ, (∀ l r u v, SO l → SO r → SO u → SO v →
      f (l * u * r) (l * v * r) = f u v) → ∀ g h, f (a g) (a h) = f (b g) (b h)) := by
  have hc (g : GP) : ∃ s, SO s ∧ s * avRep 1 g = avRep (-1) g * s :=
    avChoice g.toAdd.1 g.toAdd.2
  obtain ⟨ha,hb,hx,hy⟩ := avGen
  exact ⟨_,_,ha,hb,hx,hy,fun g => ⟨avRepSO _ g,avRepSO _ g,hc g⟩,
    avTest _ _ (avRepSO _) (avRepSO _) hc⟩

end avRotation

section

theorem wsFrame {H : Type} [Group H] (a b : H →* Mat d) :
    ∃ u : Fin (2*d^2) → H,
      ∀ g, (a g,b g) ∈ Submodule.span ℂ (Set.range fun j => (a (u j),b (u j))) := by
  let v := fun g => (a g,b g)
  let r := Module.finrank ℂ (Submodule.span ℂ (Set.range v))
  have hr : r ≤ 2*d^2 := by
    apply (Submodule.finrank_le (Submodule.span ℂ (Set.range v))).trans
    simp [Mat,Module.finrank_prod,Module.finrank_matrix,sq,two_mul]
  obtain ⟨f,hf,hsp,_⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ (Set.range v)
  choose g hg using hf
  let u : Fin (2*d^2) → H := fun j => if h : j.val < r then g ⟨j.val,h⟩ else 1
  have hsu : Set.range f ⊆ Set.range (fun j => (a (u j),b (u j))) := by
    rintro _ ⟨j,rfl⟩
    refine ⟨j.castLE hr,?_⟩
    change v (u (j.castLE hr)) = f j
    simpa only [u,Fin.val_castLE,dite_eq_left (show j.val < r from j.isLt)] using hg j
  refine ⟨u,fun x => Submodule.span_mono hsu ?_⟩
  rw [hsp]
  exact Submodule.subset_span ⟨x,rfl⟩

theorem wsTotal {H : Type} [Group H] (a b : H →* Mat d) (u : J → H)
    (h : ∀ g, (a g,b g) ∈ Submodule.span ℂ (Set.range fun j => (a (u j), b (u j))))
    (s : Mat d) (hs : ∀ j, s * a (u j) = b (u j) * s) : ∀ g, s * a g = b g * s := by
  intro g
  apply Submodule.span_induction (p := fun z _ => s * z.1 = z.2 * s) _ _ _ _ (h g)
  · rintro _ ⟨j,rfl⟩
    exact hs j
  · simp
  · intro z w _ _ hz hw
    simp [mul_add,add_mul,hz,hw]
  · intro t z _ hz
    simp [hz]

def wsDiff (z : Option J → Mat d) : J → Mat d :=
  fun j => z (some j) * (z none).transpose

theorem wsPol {f : (J → Mat d) → ℂ} (hf : Pol f) : Pol (fun z => f (wsDiff z)) := by
  obtain ⟨p,hp⟩ := hf
  let h : J × Fin d × Fin d → MvPolynomial (Option J × Fin d × Fin d) ℂ :=
    fun a => ∑ k : Fin d, MvPolynomial.X (some a.1,a.2.1,k) *
      MvPolynomial.X (none,a.2.2,k)
  refine ⟨MvPolynomial.bind₁ h p,fun z => ?_⟩
  let e := fun a : Option J × Fin d × Fin d => z a.1 a.2.1 a.2.2
  have he : MvPolynomial.eval e (MvPolynomial.bind₁ h p) =
      MvPolynomial.eval (fun a => MvPolynomial.eval e (h a)) p := by
    simpa only [MvPolynomial.aeval_eq_eval] using MvPolynomial.aeval_bind₁ e h p
  change f (wsDiff z) = MvPolynomial.eval e (MvPolynomial.bind₁ h p)
  rw [hp,he]
  congr 2
  funext a
  simp [h,e,wsDiff,Matrix.mul_apply]

theorem wsCont {H : Type} [TopologicalSpace H] (a : H → Mat d) (ha : Continuous a)
    {f : (J → Mat d) → ℂ} (hf : Pol f) : Continuous (fun u : J → H => f (a ∘ u)) := by
  obtain ⟨p,hp⟩ := hf
  simp_rw [hp]
  exact (MvPolynomial.continuous_eval p).comp (continuous_pi (fun j : J × Fin d × Fin d =>
    (ha.comp (continuous_apply j.1)).matrix_elem j.2.1 j.2.2))

theorem wsRight {s : Mat d} (hs : SO s) : s * s.transpose = 1 :=
  mul_eq_one_comm.mp hs.1

theorem wsBi {f : (J → Mat d) → ℂ}
    (hf : ∀ l : Mat d, SO l → ∀ z, f (act l z) = f z)
    (l r : Mat d) (hl : SO l) (hr : SO r) (z : Option J → Mat d) :
    f (wsDiff (fun i => l * z i * r)) = f (wsDiff z) := by
  rw [← hf l hl (wsDiff z)]
  congr 1
  funext j
  simp only [wsDiff,act,Matrix.transpose_mul,mul_assoc]
  rw [← mul_assoc r,wsRight hr,one_mul]

end

theorem wsRig (n : ℕ) (H : Type) [Group H] [TopologicalSpace H]
    (sep : ∀ z w : Fin (2*(2*n)^2) → Mat (2*n), Cls z → Cls w → ¬ Orb z w → Sep z w) :
    let I := Fin (2*n)
    let N := Matrix I I ℂ
    let J := Fin (2*(2*n)^2)
    let pol := fun (K : Type) (f : (K → N) → ℂ) =>
      ∃ p : MvPolynomial (K × I × I) ℂ, ∀ z, f z =
        MvPolynomial.eval (fun a => z a.1 a.2.1 a.2.2) p
    let orbit := fun (z : J → N) (w : J → N) =>
      ∃ s : N, SO s ∧ ∀ j, s * z j = w j * s
    let closed := fun z => ∀ w, ¬ orbit z w →
      ∃ f, pol J f ∧ f w ≠ 0 ∧ ∀ v, orbit z v → f v = 0
    ∀ (a b : H →* N) (S : Set (J → H)), Continuous a → Continuous b →
      (∀ g, SO (a g) ∧ SO (b g)) → Dense S →
      (∀ u : J → H,
        (∀ g, (a g,b g) ∈ Submodule.span ℂ (Set.range fun j => (a (u j), b (u j)))) →
        closed (a ∘ u) ∧ closed (b ∘ u)) →
      let lift := fun (c : H →* N) (u : J → H) => (fun i : Option J =>
        Option.elim i (1 : N) (fun j => c (u j)))
      ((∀ f, pol (Option J) f →
        (∀ l r : N, SO l → SO r → ∀ z, f (fun i => l * z i * r) = f z) →
        ∀ u ∈ S, f (lift a u) = f (lift b u)) ↔
        ∃ s : N, SO s ∧ ∀ g, s * a g = b g * s) := by
  intro I N J pol orbit closed a b S ha hb _hSO hS hc lift
  constructor
  · intro he
    obtain ⟨u,hu⟩ := wsFrame a b
    obtain ⟨hca,hcb⟩ := hc u hu
    have horb : Orb (a ∘ u) (b ∘ u) := by
      by_contra hn
      obtain ⟨f,hf,hne,hinv⟩ := sep _ _ hca hcb hn
      have hh := he (fun z => f (wsDiff z)) (wsPol hf) (wsBi hinv)
      have hd (c : H →* N) (v : J → H) : wsDiff (lift c v) = c ∘ v := by
        funext j
        change c (v j) * (1 : N).transpose = c (v j)
        rw [Matrix.transpose_one,mul_one]
      apply hne
      have hs : Set.EqOn (fun v : J → H => f (a ∘ v)) (fun v => f (b ∘ v)) S := by
        intro v hv
        simpa only [hd] using hh v hv
      exact congrFun (Continuous.ext_on hS (wsCont a ha hf) (wsCont b hb hf) hs) u
    obtain ⟨s,hs,hj⟩ := horb
    exact ⟨s,hs,wsTotal a b u hu s hj⟩
  · rintro ⟨s,hs,hg⟩ f _ hI u _
    have hst : SO s.transpose := by
      exact ⟨by rw [Matrix.transpose_transpose]; exact wsRight hs,
        (Matrix.det_transpose s).trans hs.2⟩
    have ht : (fun i => s * lift a u i * s.transpose) = lift b u := by
      funext i
      cases i with
      | none =>
        change s * 1 * s.transpose = 1
        rw [mul_one,wsRight hs]
      | some j =>
        change s * a (u j) * s.transpose = b (u j)
        rw [hg,mul_assoc,wsRight hs,mul_one]
    exact (hI s s.transpose hs hst (lift a u)).symm.trans (congrArg f ht)

section

def ocTri (M N P : Mat 6) : ℂ :=
  ∑ s : Equiv.Perm (Fin 6), ((Equiv.Perm.sign s).val : ℂ) *
    M (s 0) (s 1) * N (s 2) (s 3) * P (s 4) (s 5)

theorem ocDet (a b c d e f : Fin 6 → ℂ) :
    ocTri (vecMulVec a b) (vecMulVec c d) (vecMulVec e f) =
      (Matrix.of ![a,b,c,d,e,f]).transpose.det := by
  rw [ocTri, det_apply']
  apply Finset.sum_congr rfl
  intro s _
  simp only [Fin.prod_univ_six, transpose_apply, of_apply, vecMulVec_apply]
  change _ = ((s.sign).val : ℂ) * (a (s 0) * b (s 1) * c (s 2) * d (s 3) * e (s 4) * f (s 5))
  ac_rfl

theorem ocRank (l : Mat 6) (hl : SO l) (a b c d e f : Fin 6 → ℂ) :
    ocTri (l * vecMulVec a b * l.transpose) (l * vecMulVec c d * l.transpose)
      (l * vecMulVec e f * l.transpose) = ocTri (vecMulVec a b) (vecMulVec c d) (vecMulVec e f) := by
  simp only [mul_vecMulVec, vecMulVec_mul, vecMul_transpose, ocDet]
  have he : (Matrix.of ![l *ᵥ a,l *ᵥ b,l *ᵥ c,l *ᵥ d,l *ᵥ e,l *ᵥ f]).transpose =
      l * (Matrix.of ![a,b,c,d,e,f]).transpose := by
    ext i j
    fin_cases j <;> rfl
  rw [he, det_mul, hl.2, one_mul]

theorem ocSum (M N P : Fin 6 → Mat 6) :
    ocTri (∑ i, M i) (∑ j, N j) (∑ k, P k) =
      ∑ i, ∑ j, ∑ k, ocTri (M i) (N j) (P k) := by
  have h1 (a b : Mat 6) : ocTri (∑ i, M i) a b = ∑ i, ocTri (M i) a b := by
    unfold ocTri
    simp only [Matrix.sum_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
  have h2 (a b : Mat 6) : ocTri a (∑ j, N j) b = ∑ j, ocTri a (N j) b := by
    unfold ocTri
    simp only [Matrix.sum_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
  have h3 (a b : Mat 6) : ocTri a b (∑ k, P k) = ∑ k, ocTri a b (P k) := by
    unfold ocTri
    simp only [Matrix.sum_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
  simp only [h1, h2, h3]

theorem ocInv (l T : Mat 6) (hl : SO l) :
    ocTri (l*T*l.transpose) (l*T*l.transpose) (l*T*l.transpose) = ocTri T T T := by
  let R (i : Fin 6) := vecMulVec (T.col i) ((1 : Mat 6).row i)
  have hT : T = ∑ i, R i := by
    ext i j
    simp [R, Matrix.sum_apply, Matrix.vecMulVec_apply, Matrix.col_apply, Matrix.row_apply, Matrix.one_apply]
  have hL : l*T*l.transpose = ∑ i, l * R i * l.transpose := by
    rw [hT, Matrix.mul_sum, Matrix.sum_mul]
  rw [hL, ocSum, hT, ocSum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  exact ocRank l hl _ _ _ _ _ _

theorem ocLR (l r : Mat 6) (hl : SO l) (hr : SO r) (u v w : Mat 6) :
    D (l*u*r) (l*v*r) (l*w*r) = D u v w := by
  have hrr : r * r.transpose = 1 := mul_eq_one_comm.mp hr.1
  have he : (l*u*r + l*v*r) * (l*w*r).transpose = l*((u+v)*w.transpose)*l.transpose := by
    rw [← add_mul, ← mul_add, transpose_mul, transpose_mul, mul_assoc,
      ← mul_assoc r, hrr, one_mul, mul_assoc, mul_assoc, mul_assoc]
  unfold D
  rw [he]
  exact ocInv _ _ hl

theorem ocTrans (M N P : Mat 6) : ocTri M.transpose N P = -ocTri M N P := by
  let a : Equiv.Perm (Fin 6) := Equiv.swap 0 1
  have ha : a.sign = -1 := Equiv.Perm.sign_swap (by decide)
  unfold ocTri
  rw [← Finset.sum_neg_distrib]
  refine Fintype.sum_equiv (Equiv.mulRight a) _ _ ?_
  intro s
  simp only [Equiv.coe_mulRight, Equiv.Perm.mul_apply, map_mul, ha, transpose_apply]
  change _ = -(((s.sign * -1).val : ℂ) * M (s 1) (s 0) * N (s 2) (s 3) * P (s 4) (s 5))
  simp

theorem ocCycle (M N P : Mat 6) : ocTri M N P = ocTri N P M := by
  let a : Equiv.Perm (Fin 6) :=
    Equiv.swap 0 2 * Equiv.swap 2 4 * Equiv.swap 1 3 * Equiv.swap 3 5
  have ha : a.sign = 1 := by simp [a, Equiv.Perm.sign_swap']
  unfold ocTri
  refine Fintype.sum_equiv (Equiv.mulRight a) _ _ ?_
  intro s
  simp only [Equiv.coe_mulRight, Equiv.Perm.mul_apply, map_mul, ha, mul_one]
  change _ = ((s.sign).val : ℂ) * N (s 2) (s 3) * P (s 4) (s 5) * M (s 0) (s 1)
  ac_rfl

theorem ocSwap (M N P : Mat 6) : ocTri M N P = ocTri N M P := by
  let a : Equiv.Perm (Fin 6) := Equiv.swap 0 2 * Equiv.swap 1 3
  have ha : a.sign = 1 := by simp [a, Equiv.Perm.sign_swap']
  unfold ocTri
  refine Fintype.sum_equiv (Equiv.mulRight a) _ _ ?_
  intro s
  simp only [Equiv.coe_mulRight, Equiv.Perm.mul_apply, map_mul, ha, mul_one]
  change _ = ((s.sign).val : ℂ) * N (s 2) (s 3) * M (s 0) (s 1) * P (s 4) (s 5)
  ac_rfl

theorem ocAdd (L M N P : Mat 6) :
    ocTri (L+M) N P = ocTri L N P + ocTri M N P := by
  simp only [ocTri, Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

theorem ocSkew (M N : Mat 6) (hm : M - M.transpose = N - N.transpose) :
    ocTri M M M = ocTri N N N := by
  have h (P Q : Mat 6) : ocTri M P Q = ocTri N P Q := by
    have hh := congrArg (fun T => ocTri T P Q) hm
    have hs (T U : Mat 6) : ocTri (T-U) P Q = ocTri T P Q - ocTri U P Q := by
      simp only [ocTri, Matrix.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]
    simp only [hs, ocTrans] at hh
    linear_combination hh / 2
  rw [h, ocCycle, h, ocCycle, h]

theorem ocCube (U V W : Mat 6) (hU : ∀ P, ocTri U U P = 0)
    (hV : ∀ P, ocTri V V P = 0) (hW : ∀ P, ocTri W W P = 0) :
    ocTri (U+V+W) (U+V+W) (U+V+W) = 6 * ocTri U V W := by
  have hc (X Y Z : Mat 6) (hx : ∀ P, ocTri X X P = 0) (hy : ∀ P, ocTri Y Y P = 0)
      (hz : ∀ P, ocTri Z Z P = 0) :
      ocTri X (X+Y+Z) (X+Y+Z) = 2 * ocTri X Y Z := by
    let T := X+Y+Z
    have hxy : ocTri Y T X = ocTri X Y Z := by
      rw [ocSwap, show T = X+Y+Z from rfl, ocAdd, ocAdd, ocCycle X Y X, ocCycle Y X X,
        hx, hy, ocCycle Z Y X, ocSwap Y X Z, zero_add, zero_add]
    have hxz : ocTri Z T X = ocTri X Y Z := by
      rw [ocSwap, show T = X+Y+Z from rfl, ocAdd, ocAdd, ocCycle X Z X, ocCycle Z X X,
        hx, hz, ocCycle Y Z X, ocCycle Z X Y, zero_add, add_zero]
    change ocTri X T T = _
    rw [ocCycle X T T]
    conv_lhs => lhs; rw [show T = X+Y+Z from rfl]
    rw [ocAdd, ocAdd, ocCycle X T X, ocCycle T X X, hx, hxy, hxz, zero_add, two_mul]
  have hu := hc U V W hU hV hW
  have hv := hc V W U hV hW hU
  have hw := hc W U V hW hU hV
  rw [show V+W+U = U+V+W by ac_rfl, ← ocCycle U V W] at hv
  rw [show W+U+V = U+V+W by ac_rfl, ocCycle W U V] at hw
  rw [ocAdd, ocAdd, hu, hv, hw]
  ring

theorem ocSame (i j : Fin 6) (a : ℂ) (P : Mat 6) :
    ocTri (single i j a) (single i j a) P = 0 := by
  apply Finset.sum_eq_zero
  intro s _
  by_cases h : i = s 0
  · have hn : i ≠ s 2 := fun h' => (by decide : (0 : Fin 6) ≠ 2) (s.injective (h.symm.trans h'))
    simp [single_apply, hn]
  · simp [single_apply, h]

theorem ocOne (x y z : ℂ) :
    ocTri (single 0 1 x) (single 2 3 y) (single 4 5 z) = x * y * z := by
  unfold ocTri
  rw [Finset.sum_eq_single 1]
  · simp
  · intro s _ hs
    by_cases h : 0 = s 0 ∧ 1 = s 1
    · by_cases h' : 2 = s 2 ∧ 3 = s 3
      · by_cases h'' : 4 = s 4 ∧ 5 = s 5
        · exfalso
          apply hs
          apply Equiv.ext
          intro i
          fin_cases i
          · exact h.1.symm
          · exact h.2.symm
          · exact h'.1.symm
          · exact h'.2.symm
          · exact h''.1.symm
          · exact h''.2.symm
        · simp only [single_apply, ite_eq_right h'', mul_zero]
      · simp only [single_apply, ite_eq_right h', mul_zero, zero_mul]
    · simp only [single_apply, ite_eq_right h, mul_zero, zero_mul]
  · simp

theorem ocNum (a : ℂ) :
    D (rot a 0 1 + Matrix.diagonal ![0,0,1,1,0,0]) B 1 = 96 * a := by
  let T : Mat 6 := rot a 0 1 + Matrix.diagonal ![0,0,1,1,0,0] + B
  let U : Mat 6 := single 0 1 (2*a)
  let V : Mat 6 := single 2 3 2
  let W : Mat 6 := single 4 5 4
  have hh : T - T.transpose = (U+V+W) - (U+V+W).transpose := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [T, U, V, W, B, rot, Matrix.single_apply, diagonal_apply] <;> ring
  unfold D
  rw [transpose_one, mul_one]
  change ocTri T T T = _
  rw [ocSkew T _ hh, ocCube U V W (ocSame _ _ _) (ocSame _ _ _) (ocSame _ _ _)]
  unfold U V W
  rw [ocOne]
  ring

theorem ocD : (∀ l r : Mat 6, SO l → SO r → ∀ u v w,
    D (l*u*r) (l*v*r) (l*w*r) = D u v w) ∧ D A B 1 = 96 ∧ D C B 1 = -96 := by
  refine ⟨ocLR, ?_, ?_⟩
  · unfold A
    rw [ocNum, mul_one]
  · unfold C
    rw [ocNum, mul_neg_one]

end

end OrthoRig
end

theorem Conjectures.Liuxiv.OrientedExcursionRigidity : (let SO := fun {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) =>
    A.transpose * A = 1 ∧ A.det = 1
  let M := Matrix (Fin 6) (Fin 6) ℂ
  let rot := fun x y z : ℂ =>
    (!![0,x,0,0,0,0; -x,0,0,0,0,0; 0,0,0,y,0,0; 0,0,-y,0,0,0;
      0,0,0,0,0,z; 0,0,0,0,-z,0] : M)
  let A := rot 1 0 1 + Matrix.diagonal ![0,0,1,1,0,0]
  let B := rot 0 1 1 + Matrix.diagonal ![1,1,0,0,0,0]
  let C := rot (-1) 0 1 + Matrix.diagonal ![0,0,1,1,0,0]
  let D := fun (X Y Z : M) =>
    let T := (X + Y) * Z.transpose
    ∑ s : Equiv.Perm (Fin 6), ((Equiv.Perm.sign s).val : ℂ) *
      T (s 0) (s 1) * T (s 2) (s 3) * T (s 4) (s 5)
  let Γ := Multiplicative (ZMod 4 × ZMod 4)
  let x := Multiplicative.ofAdd ((1,0) : ZMod 4 × ZMod 4)
  let y := Multiplicative.ofAdd ((0,1) : ZMod 4 × ZMod 4)
  (∃ a b : Γ →* M, a x = A ∧ b x = C ∧ a y = B ∧ b y = B ∧
    (∀ g, SO (a g) ∧ SO (b g) ∧ ∃ s, SO s ∧ s * a g = b g * s) ∧
    (∀ f : M → M → ℂ, (∀ l r u v, SO l → SO r → SO u → SO v →
      f (l * u * r) (l * v * r) = f u v) → ∀ g h, f (a g) (a h) = f (b g) (b h)) ∧
    (∀ l r : M, SO l → SO r → ∀ u v w, D (l*u*r) (l*v*r) (l*w*r) = D u v w) ∧
    D A B 1 = 96 ∧ D C B 1 = -96 ∧ ¬ ∃ s, SO s ∧ ∀ g, s * a g = b g * s) ∧
  ∀ (n : ℕ) (H : Type) [Group H] [TopologicalSpace H],
    let I := Fin (2*n)
    let N := Matrix I I ℂ
    let J := Fin (2*(2*n)^2)
    let pol := fun (K : Type) (f : (K → N) → ℂ) =>
      ∃ p : MvPolynomial (K × I × I) ℂ, ∀ z, f z =
        MvPolynomial.eval (fun a => z a.1 a.2.1 a.2.2) p
    let orbit := fun (z : J → N) (w : J → N) =>
      ∃ s : N, SO s ∧ ∀ j, s * z j = w j * s
    let closed := fun z => ∀ w, ¬ orbit z w →
      ∃ f, pol J f ∧ f w ≠ 0 ∧ ∀ v, orbit z v → f v = 0
    ∀ (a b : H →* N) (S : Set (J → H)), Continuous a → Continuous b →
      (∀ g, SO (a g) ∧ SO (b g)) → Dense S →
      (∀ u : J → H,
        (∀ g, (a g,b g) ∈ Submodule.span ℂ (Set.range fun j => (a (u j), b (u j)))) →
        closed (a ∘ u) ∧ closed (b ∘ u)) →
      let lift := fun (c : H →* N) (u : J → H) => (fun i : Option J =>
        Option.elim i (1 : N) (fun j => c (u j)))
      ((∀ f, pol (Option J) f →
        (∀ l r : N, SO l → SO r → ∀ z, f (fun i => l * z i * r) = f z) →
        ∀ u ∈ S, f (lift a u) = f (lift b u)) ↔
        ∃ s : N, SO s ∧ ∀ g, s * a g = b g * s)) := by
  intro SO M rot A B C D Γ x y
  constructor
  · obtain ⟨a,b,ha,hb,hc,hd,hg,hf⟩ := OrthoRig.avPair
    obtain ⟨hin,he1,he2⟩ := OrthoRig.ocD
    refine ⟨a,b,ha,hb,hc,hd,hg,hf,hin,he1,he2,?_⟩
    rintro ⟨s,hs,h⟩
    have hx : s * OrthoRig.A = OrthoRig.C * s := by rw [← ha,← hb]; exact h _
    have hy : s * OrthoRig.B = OrthoRig.B * s := by simpa only [hc,hd] using h OrthoRig.y
    have ht : OrthoRig.SO s.transpose :=
      ⟨by rw [Matrix.transpose_transpose]; exact OrthoRig.soR hs, (Matrix.det_transpose s).trans hs.2⟩
    have hz := hin s s.transpose hs ht OrthoRig.A OrthoRig.B 1
    simp only [hx,hy,mul_assoc,OrthoRig.soR hs,mul_one,he1,he2] at hz
    norm_num at hz
  · intro n H _ _
    exact OrthoRig.wsRig n H OrthoRig.sepAll
