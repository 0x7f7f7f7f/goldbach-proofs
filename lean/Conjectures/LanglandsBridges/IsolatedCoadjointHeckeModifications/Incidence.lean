import Conjectures.LanglandsBridges.IsolatedCoadjointHeckeModifications.Panels

noncomputable section
open scoped Classical
namespace WJS.Data
variable (D : Data) {k : Type} [Field k] {R : Type} [CommRing R] [IsDomain R] [CharZero R]

def reversals (ψ : D.V →+ D.V) : Finset D.V :=
  (Finset.univ.image D.a).filter fun v => D.ht (ψ v) < 0

theorem positive_member (v : D.V) :
    v ∈ Finset.univ.image D.a ↔ D.Rt v ∧ 0 < D.ht v := by
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact ⟨D.rt_a i,D.ht_a i⟩
  · rintro ⟨(⟨i,rfl⟩|⟨i,hi⟩),h⟩
    · exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
    · have hh := D.ht_a i
      rw [hi,ht_neg] at hh
      omega

theorem fewer (ψ : D.V →+ D.V) (q : D.H) (hq : D.ht (ψ (D.e q)) < 0) :
    (D.reversals (ψ.comp (D.reflHom q))).card < (D.reversals ψ).card := by
  let A := D.reversals (ψ.comp (D.reflHom q))
  have hinj : Function.Injective (D.refl q) :=
    Function.LeftInverse.injective (show Function.LeftInverse (D.refl q) (D.refl q)
      from fun v => D.refl_refl q v)
  have hsub : A.image (D.refl q) ⊆ (D.reversals ψ).erase (D.e q) := by
    intro w hw
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨h,hv⟩ := Finset.mem_filter.mp hv
    obtain ⟨hr,hp⟩ := (D.positive_member v).mp h
    change D.ht (ψ (D.refl q v)) < 0 at hv
    have hne : v ≠ D.e q := by
      rintro rfl
      rw [refl_e,map_neg,ht_neg] at hv
      omega
    refine Finset.mem_erase.mpr ⟨?_,Finset.mem_filter.mpr ⟨(D.positive_member _).mpr
      ⟨D.rt_refl q hr,D.refl_positive q hr hp hne⟩,hv⟩⟩
    intro e
    have he := congrArg (D.refl q) e
    rw [refl_refl,refl_e] at he
    rw [he,ht_neg,ht_e] at hp
    omega
  have h := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj] at h
  exact h.trans_lt (Finset.card_erase_lt_of_mem (Finset.mem_filter.mpr
    ⟨(D.positive_member _).mpr ⟨D.rt_e q,by simp⟩,hq⟩))

structure Monomial (ψ : D.V →+ D.V) (A : D.Mat k) : Prop where
  weight : ∀ s j, A s j ≠ 0 → D.root j = ψ (D.root s)
  read : ∀ i : D.T, ∃ j : D.T, D.root (.inr j) = ψ (D.root (.inr i)) ∧
    ∀ f : D.J → k, Matrix.vecMul f A (.inr j) = 0 → f (.inr i) = 0

theorem monomial_mul {ψ θ : D.V →+ D.V} {A B : D.Mat k}
    (ha : D.Monomial ψ A) (hb : D.Monomial θ B) : D.Monomial (θ.comp ψ) (A*B) := by
  constructor
  · intro i j h
    rw [Matrix.mul_apply] at h
    obtain ⟨b,_,hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    rw [hb.weight _ _ (right_ne_zero_of_mul hv),ha.weight _ _ (left_ne_zero_of_mul hv)]
    rfl
  · intro i
    obtain ⟨j,hj,ha'⟩ := ha.read i
    obtain ⟨l,hl,hb'⟩ := hb.read j
    refine ⟨l,by rw [hl,hj];rfl,fun x h => ha' x (hb' _ ?_)⟩
    rwa [Matrix.vecMul_vecMul]

variable (φ : R →+* k)
theorem pair_reflect (law : D.Jacobi) (q : D.H) {t u : R} (hu : t * u = 1) :
    D.Monomial (D.reflHom q) (φ.mapMatrix (D.rep q t u)) := by
  refine ⟨?_,fun i => ?_⟩
  · intro s j h
    apply (D.rep_flip law q hu).weight
    intro he
    exact h (by simp only [RingHom.mapMatrix_apply,Matrix.map_apply,he,map_zero])
  have hi := D.rep_flip law q (show (-t)*(-u) = 1 by rw [neg_mul_neg,hu])
  obtain ⟨j,hj,_,hz⟩ := hi.monomial (D.rep_inv q t u) i
  refine ⟨j,hj,?_⟩
  · intro f hf
    have he : Matrix.vecMul f (φ.mapMatrix (D.rep q t u) * φ.mapMatrix (D.rep q (-t) (-u))) =
        f := by rw [← map_mul,rep_inv,map_one,Matrix.vecMul_one]
    conv_lhs => rw [← he,← Matrix.vecMul_vecMul]
    unfold Matrix.vecMul dotProduct
    apply Finset.sum_eq_zero
    intro s _
    by_cases hs : s = .inr j
    · rw [hs]
      exact mul_eq_zero_of_left hf _
    · apply mul_eq_zero_of_right
      change φ (D.rep q (-t) (-u) s (.inr i)) = 0
      rw [hz s hs,map_zero]

def position (ψ : D.V →+ D.V) (g : D.Mat k) :=
  ∃ A : D.Mat R, D.Lower A ∧ ∃ n : D.Mat k, D.Monomial ψ n ∧
    ∃ B : D.Mat R, D.Lower B ∧ g = φ.mapMatrix A * n * φ.mapMatrix B

theorem position_word (law : D.Jacobi) (hs : Function.Surjective φ) (hinv : HasInverses φ)
    (w : D.Word k) : ∃ ψ, D.position φ ψ (D.evalWord w) := by
  have h : D.Split φ (D.evalWord w) := by
    induction w with
    | nil => exact D.split_one φ
    | cons z w ih =>
      obtain ⟨a,ha⟩ := hs z.2.2
      have he := D.split_root φ law hinv (z.1,z.2.1) a ih
      rw [D.map_x,ha] at he
      exact he
  obtain ⟨A,hA,n,⟨ψ,hψ,h⟩,B,hB,he⟩ := h
  refine ⟨ψ,A,hA,n,⟨hψ,?_⟩,B,hB,he⟩
  intro i
  obtain ⟨j,hj,hv,_⟩ := h i
  exact ⟨j,hj,hv⟩

theorem step_position (law : D.Jacobi) {ψ : D.V →+ D.V} {g : D.Mat k}
    (hg : D.position φ ψ g) (q : D.H) :
    ∃ t : k, ∃ g' : D.Mat k, D.position φ (ψ.comp (D.reflHom q)) g' ∧
      g = D.walk q t * g' := by
  obtain ⟨A,hA,n,hn,B,hB,rfl⟩ := hg
  obtain ⟨t,L,hL,he⟩ := D.from_dn law hA q
  have hi := D.pair_reflect φ law q (show (-1:R)* -1 = 1 by simp)
  refine ⟨φ t,_,⟨L,hL,_,D.monomial_mul hi hn,B,hB,rfl⟩,?_⟩
  rw [← D.map_walk,walk,← mul_assoc,← mul_assoc,← map_mul,← he,map_mul]
  conv_rhs => rw [← mul_assoc (φ.mapMatrix A * _),mul_assoc (φ.mapMatrix A),← map_mul,rep_inv,map_one,mul_one]

end WJS.Data
end

noncomputable section
open scoped Classical
namespace WJS.Data
variable (D : Data) {k : Type} [Field k] {R : Type} [CommRing R] [IsDomain R] [CharZero R]
  {φ : R →+* k} {ψ : D.V →+ D.V} {g : D.Mat k}

def finalFrame (g : D.Mat k) :=
  ∀ i j, 0 < D.ht (D.root i) → D.ht (D.root j) ≤ 0 → g i j = 0

def orderOf (ψ : D.V →+ D.V) : D.V →+ ℤ where
  toFun := fun v => D.ht (ψ v)
  map_zero' := by simp [ht]
  map_add' := by intro x y; rw [map_add,ht_add]

theorem end_frame (hg : D.position φ ψ g) (hp : ∀ q, 0 ≤ D.ht (ψ (D.e q))) :
    D.finalFrame g := by
  obtain ⟨a,ha,n,hN,b,hb,rfl⟩ := hg
  let μ := D.orderOf ψ
  intro i j hi hj
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun u _ => ?_
  rw [Matrix.mul_apply,Finset.sum_mul]
  refine Finset.sum_eq_zero fun v _ => ?_
  by_contra hn
  have hv : 0 < D.ht (D.root v) := by
    by_cases he : i = v
    · rwa [← he]
    exact hi.trans (lower_strict ha i v (left_ne_zero_of_mul (left_ne_zero_of_mul hn)) he)
  have hu : D.ht (D.root u) ≤ 0 := by
    by_cases he : u = j
    · rwa [he]
    exact (lower_strict hb u j (right_ne_zero_of_mul hn) he).le.trans hj
  have he := hN.weight v u (right_ne_zero_of_mul (left_ne_zero_of_mul hn))
  have hwv : D.Rt (D.root v) := by
    cases v with
    | inl => simp at hv
    | inr i => exact D.rt_root i
  have hrt : D.Rt (ψ (D.root v)) := by
    obtain ⟨l,hl⟩ := D.root_exists hwv
    obtain ⟨t,ht,_⟩ := hN.read l
    rw [← hl,← ht]
    exact D.rt_root t
  rw [he] at hu
  exact D.ht_ne hrt (le_antisymm hu (D.positive_hom μ hp hwv hv))


theorem read_position {A B : D.Mat R} {n : D.Mat k} (hn : D.Monomial ψ n) (hb : D.Lower B)
    {x : D.J → k} (h : D.kills (Matrix.vecMul x (φ.mapMatrix A * n * φ.mapMatrix B)))
    (i : D.T) (hi : D.ht (ψ (D.root (.inr i))) < 0) :
    Matrix.vecMul x (φ.mapMatrix A) (.inr i) = 0 := by
  obtain ⟨t,ht,hk⟩ := hn.read i
  have hz := lower_vanish (φ := φ) hb (Matrix.vecMul x (φ.mapMatrix A * n))
    (fun v hv => by rw [Matrix.vecMul_vecMul];exact h v hv) (.inr t) (ht.symm ▸ hi)
  rw [← Matrix.vecMul_vecMul] at hz
  exact hk _ hz

def partialFlag (u : D.V) (x : D.J → k) :=
  ∀ j, D.deg u (D.root j) < 0 → x j = 0

theorem order_positive (u : D.V) (hu : ∀ q, 0 ≤ D.deg u (D.e q))
    (hp : ∀ q, D.deg u (D.e q) = 0 → 0 ≤ D.ht (ψ (D.e q)))
    {v : D.V} (hv : D.Rt v) (h : 0 < D.ht v) (hz : D.deg u v = 0) :
    0 ≤ D.ht (ψ v) := by
  let μ := D.orderOf ψ
  have he : ∑ q, v q • D.e q = v := by ext i; simp [Finset.sum_apply,e,unitVec]
  change 0 ≤ μ v
  conv_rhs => rw [← he,map_sum]
  rw [deg_sum] at hz
  have ht := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => mul_nonneg (D.coords hv h i) (hu i))).mp hz
  apply Finset.sum_nonneg
  intro i hi
  rw [map_zsmul,smul_eq_mul]
  rcases mul_eq_zero.mp (ht i hi) with hi|hi
  · rw [hi,zero_mul]
  exact mul_nonneg (D.coords hv h i) (hp i hi)

theorem end_incident (hg : D.position φ ψ g) {x : D.J → k} (h : D.kills (Matrix.vecMul x g))
    (u : D.V) (hu : ∀ q, 0 ≤ D.deg u (D.e q)) (hx : D.partialFlag u x)
    (hp : ∀ q, D.deg u (D.e q) = 0 → 0 ≤ D.ht (ψ (D.e q))) : D.kills x := by
  obtain ⟨A,hA,n,hn,B,hB,rfl⟩ := hg
  apply lower_vanish (φ := φ) hA x
  intro j hj
  by_cases hdeg : D.deg u (D.root j) < 0
  · unfold Matrix.vecMul dotProduct
    apply Finset.sum_eq_zero
    intro i _
    by_contra he
    apply left_ne_zero_of_mul he
    apply hx
    rcases hA.mapped φ u hu i j (right_ne_zero_of_mul he) with rfl|hi
    · exact hdeg
    · exact hi.2.trans_lt hdeg
  cases j with
  | inl => simp at hj
  | inr i =>
    apply D.read_position hn hB h
    have hv := D.rt_neg (D.rt_root i)
    have hht : 0 < D.ht (-D.root (.inr i)) := by rw [ht_neg];omega
    have h0 := D.deg_pos u hu hv hht
    rw [deg_neg] at h0
    have he := D.order_positive u hu hp hv hht (by rw [deg_neg]; omega)
    rw [map_neg,ht_neg] at he
    obtain ⟨l,hl,_⟩ := hn.read i
    have ht := D.ht_ne (D.rt_root l)
    rw [hl] at ht
    omega

theorem end_kills (hg : D.position φ ψ g) {x : D.J → k} (h : D.kills (Matrix.vecMul x g))
    (hp : ∀ q, 0 ≤ D.ht (ψ (D.e q))) : D.kills x := by
  exact D.end_incident hg h 0 (by simp [deg]) (by simp [partialFlag,deg]) fun q _ => hp q

theorem walk_most (law : D.Jacobi) {x : D.J → k} (hx : D.kills x)
    (q : D.H) (t : k) (j : D.J) (hj : D.ht (D.root j) < 0) (hne : j ≠ .inr (D.dn q)) :
    Matrix.vecMul x (D.walk q t) j = 0 := by
  have hy := (D.down x hx q t).1
  rw [walk,← Matrix.vecMul_vecMul]
  have hrep : D.rep q (1:k) 1 = (Int.castRingHom k).mapMatrix (D.rep q (1:ℤ) 1) := by
    simp only [rep,map_mul,map_x,map_one,map_neg]
  rw [hrep]
  unfold Matrix.vecMul dotProduct
  apply Finset.sum_eq_zero
  intro i _
  by_contra he
  have hi := (D.rep_flip law q (one_mul (1:ℤ))).weight
    (show D.rep q (1:ℤ) 1 i j ≠ 0 from fun e => right_ne_zero_of_mul he (by simp [e]))
  apply left_ne_zero_of_mul he
  apply hy
  cases i with
  | inl => rw [hi,root_cart,refl_zero,ht_zero] at hj;omega
  | inr i =>
    by_contra! hgt
    have hs := D.ht_ne (D.rt_root i)
    have hp : D.root (.inr i) ≠ D.e q := by
      intro e
      exact hne (D.root_unique (by rw [hi,e,refl_e,root_dn]))
    rw [hi] at hj
    exact hj.asymm (D.refl_positive q (D.rt_root i) (by omega) hp)

theorem walk_incident (law : D.Jacobi) {x : D.J → k} (hx : D.kills x)
    {q : D.H} (hq : D.ht (ψ (D.e q)) < 0) {t : k}
    (hg : D.position φ (ψ.comp (D.reflHom q)) g)
    (h : D.kills (Matrix.vecMul (Matrix.vecMul x (D.walk q t)) g)) :
    D.kills (Matrix.vecMul x (D.walk q t)) := by
  obtain ⟨A,hA,n,hn,B,hB,rfl⟩ := hg
  intro j hj
  by_cases he : j = .inr (D.dn q)
  · subst j
    have h1 : D.ht (ψ (D.refl q (D.root (.inr (D.dn q))))) < 0 := by simpa
    have hz := D.read_position hn hB h (D.dn q) h1
    rwa [hA.action φ _ _ (fun i hi hne =>
      D.walk_most law hx q t i ((lower_strict hA _ _ hne hi).trans hj) hi)] at hz
  · exact D.walk_most law hx q t j hj he

end WJS.Data
end

noncomputable section
open scoped Classical
namespace WJS.Data
variable (D : Data) {k : Type} [Field k]

def lineWord (q : D.H) (t : k) : D.Word k := [D.letter (D.dn q) t] ++ D.turn q k

theorem line_eval (q : D.H) (t : k) : D.evalWord (D.lineWord q t) = D.walk q t := by
  simp [lineWord,letter,walk,rep,evalWord,turn,mul_assoc]

theorem rep_dn (q : D.H) (s : D.J) :
    D.rep q (1:k) 1 s (.inr (D.dn q)) = -(if s = .inr (D.sm q) then 1 else 0) := by
  have hc (p) : D.cor (D.root (.inr (D.sm q))) p = if q = p then 1 else 0 := by
    rw [root_sm,cor_e]
  have hd (p) : D.cor (D.root (.inr (D.dn q))) p = if q = p then -1 else 0 := by
    rw [root_dn,cor_neg_e]
  have he := D.x_opp q (D.dn q) (-1) hd (1:k) s
  rw [show D.op (D.dn q) = D.sm q from D.op_op _] at he
  rw [rep,mul_x_self,show D.dn q = D.op (D.sm q) from rfl,D.mul_x_opp _ q (D.sm q) 1 hc]
  change D.x (D.dn q) _ s (.inr (D.dn q)) + D.x (D.dn q) _ s (.inl q) * _ -
    D.x (D.dn q) _ s (.inr (D.sm q)) * _ = _
  rw [he,x_cart,x_self,root_dn,w_neg,w_e]
  simp only [Int.cast_neg,Int.cast_one,Int.cast_ofNat,ite_mul,zero_mul,one_mul]
  split_ifs <;> ring

theorem walk_dn (q : D.H) (t : k) (s : D.J) :
    D.walk q t s (.inr (D.dn q)) = -D.x (D.dn q) t s (.inr (D.sm q)) := by
  simp [walk,Matrix.mul_apply,rep_dn]

theorem line_test (law : D.Jacobi) {x : D.J → k} (hx : D.kills x) (q : D.H) (t : k) :
    D.kills (D.move x (D.lineWord q t)) ↔
      x (.inr (D.sm q)) - x (.inl q) * t = 0 := by
  have he : D.move x (D.lineWord q t) (.inr (D.dn q)) =
      -(x (.inr (D.sm q)) - x (.inl q)*t) := by
    rw [move,line_eval,← (D.down x hx q t).2.2]
    simp [Matrix.vecMul,dotProduct,walk_dn]
  constructor
  · intro h
    have hh := h (.inr (D.dn q)) (by simp)
    rwa [he,neg_eq_zero] at hh
  intro h i hi
  by_cases e : i = .inr (D.dn q)
  · rw [e,he,h,neg_zero]
  rw [move,line_eval]
  exact D.walk_most law hx q t _ hi e

theorem rep_vanish (law : D.Jacobi) (q : D.H) (i : D.J) (hi : D.ht (D.root i) ≤ 0) :
    D.rep q (1:k) 1 (.inr (D.dn q)) i = 0 := by
  have h : D.rep q (1:ℤ) 1 (.inr (D.dn q)) i = 0 := by
    by_contra he
    rw [(D.rep_flip law q (one_mul (1:ℤ))).weight he,root_dn,refl_neg,refl_e,
      neg_neg,ht_e] at hi
    omega
  have hr : D.rep q (1:k) 1 = (Int.castRingHom k).mapMatrix (D.rep q (1:ℤ) 1) := by
    simp only [rep,map_mul,map_x,map_one,map_neg]
  rw [hr]
  simp [h]

theorem line_vanish (law : D.Jacobi) (q : D.H) (t : k) {v : D.J → k}
    (hv : v ∈ D.plane (D.lineWord q t)) :
    (D.x (D.dn q) (-t)).mulVec v (.inr (D.dn q)) = 0 := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨j,rfl⟩ := hv
    change (D.x (D.dn q) (-t) * D.evalWord (D.lineWord q t)) _ j.val = 0
    rw [line_eval,walk,← mul_assoc,universal_inv,one_mul]
    exact D.rep_vanish law _ _ j.property
  | zero => simp
  | add v w _ _ hv hw => rw [Matrix.mulVec_add,Pi.add_apply,hv,hw,add_zero]
  | smul a v _ hv => rw [Matrix.mulVec_smul,Pi.smul_apply,hv,smul_zero]

theorem line_injective (law : D.Jacobi) (q : D.H) :
    Function.Injective (fun t : k => D.plane (D.lineWord q t)) := by
  intro a b he
  have h : (fun i => D.x (D.dn q) b i (.inr (D.sm q))) ∈ D.plane (D.lineWord q a) := by
    rw [show D.plane (D.lineWord q a) = D.plane (D.lineWord q b) from he]
    apply (Submodule.neg_mem_iff _).mp
    apply Submodule.subset_span
    refine ⟨⟨.inr (D.dn q),by simp⟩,?_⟩
    ext i
    exact by rw [line_eval];exact D.walk_dn q b i
  have hh := D.line_vanish law _ _ h
  change (D.x (D.dn q) (-a) * D.x (D.dn q) b) (.inr (D.dn q)) (.inr (D.sm q)) = 0 at hh
  have hd (p) : D.cor (D.root (.inr (D.dn q))) p = if q = p then -1 else 0 := by
    rw [root_dn,cor_neg_e]
  have hm := D.mul_x_opp (D.x (D.dn q) (-a)) q (D.dn q) (-1) hd b (.inr (D.dn q))
  have hx := D.x_opp q (D.dn q) (-1) hd (-a) (.inr (D.dn q))
  have hu : D.op (D.dn q) = D.sm q := D.op_op _
  rw [hu] at hm hx
  have hn : D.dn q ≠ D.sm q := by simp [dn,sm,op]
  rw [hm,hx,x_cart,x_self,root_dn,w_neg,w_e] at hh
  simp [hn] at hh
  apply sub_eq_zero.mp
  apply (sq_eq_zero_iff).mp
  linear_combination -hh

theorem bad_infinite (law : D.Jacobi) [IsAlgClosed k] [Infinite k] (x : D.J → k)
    (h : D.bad k x) : ¬ (D.incident x).Finite := by
  rintro hf
  obtain ⟨q,hx,hq,hs⟩ := h
  have hs' : Set.range (fun t : k => D.plane (D.lineWord q t)) ⊆ D.incident x := by
    rintro _ ⟨t,rfl⟩
    exact ⟨_,rfl,(D.line_test law hx q t).mpr (by rw [hs,hq,zero_mul,sub_zero])⟩
  exact (Set.infinite_range_of_injective (D.line_injective (k := k) law q)) (hf.subset hs')

end WJS.Data
end

noncomputable section
open scoped Classical
namespace WJS.Data
variable (D : Data) {k : Type} [Field k] {R : Type} [CommRing R] [IsDomain R] [CharZero R]
  {φ : R →+* k} {ψ : D.V →+ D.V} {g : D.Mat k}

theorem same_plane (w v : D.Word k) (hg : D.finalFrame g)
    (he : D.evalWord w = D.evalWord v * g) : D.plane w = D.plane v := by
  apply Submodule.eq_of_le_of_finrank_le
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨j,rfl⟩
    let z := fun i => g i j.val
    have hz := D.lower_basis z (fun i hi => hg i _ hi j.property)
    have hm : (D.evalWord v).mulVecLin z ∈ D.plane v := by
      have h : (D.plane ([] : D.Word k)).map (D.evalWord v).mulVecLin = D.plane v := by
        rw [← D.plane_append,List.append_nil]
      exact h ▸ (show (D.evalWord v).mulVecLin z ∈
        (D.plane ([] : D.Word k)).map (D.evalWord v).mulVecLin from ⟨z,hz,rfl⟩)
    rw [he]
    exact hm
  have hdim (u : D.Word k) : Module.finrank k (D.plane ([] : D.Word k)) =
      Module.finrank k (D.plane u) := by
    have hh := (Submodule.equivMapOfInjective _ (D.inject_word u)
      (D.plane ([] : D.Word k))).finrank_eq
    rw [← D.plane_append,List.append_nil] at hh
    exact hh
  exact ((hdim v).symm.trans (hdim w)).le

def cap : ℕ := (Finset.univ.image D.a).card

theorem bound (ψ : D.V →+ D.V) : (D.reversals ψ).card ≤ D.cap :=
  Finset.card_le_card (Finset.filter_subset _ _)

theorem walk_step {x : D.J → k} {q : D.H} {t : k}
    (h : D.kills (Matrix.vecMul x (D.walk q t * g))) :
    D.kills (Matrix.vecMul (D.move x (D.lineWord q t)) g) := by
  rwa [move,line_eval,Matrix.vecMul_vecMul]

def lineChoice (x : D.J → k) (q : D.H) := D.lineWord q (x (.inr (D.sm q)) / x (.inl q))

def paths (m : ℕ) (x : D.J → k) : Finset (D.Word k) :=
  match m with
  | 0 => {[]}
  | n+1 => insert [] (Finset.univ.biUnion fun q : D.H =>
      let w := D.lineChoice x q
      (paths n (D.move x w)).image fun v => w ++ v)

theorem nil_path (m : ℕ) (x : D.J → k) : [] ∈ D.paths m x := by
  cases m <;> simp [paths]

variable [IsAlgClosed k]

theorem reach_start {P : Family D.J} (m : ℕ) {x : D.J → k}
    (h : P k x) : D.reach P m k x := by
  induction m with
  | zero => exact h
  | succ _ ih => exact .inl ih

theorem reach_step {P : Family D.J} {m : ℕ} {x : D.J → k} (q : D.H) (t : k)
    (h : D.reach P m k (D.move x (D.lineWord q t))) : D.reach P (m+1) k x := by
  rw [move,line_eval] at h
  exact .inr ⟨q,.inr ⟨t,h⟩⟩

theorem paths_cover (law : D.Jacobi) (m : ℕ) (hm : (D.reversals ψ).card ≤ m)
    (hg : D.position φ ψ g) {x : D.J → k} (hx : D.kills x)
    (h : D.kills (Matrix.vecMul x g)) (hb : ¬ D.reach D.bad m k x) :
    ∃ w ∈ D.paths m x, ∃ A, D.finalFrame A ∧ g = D.evalWord w * A := by
  induction m using Nat.strong_induction_on generalizing ψ g x
  rename_i m ih
  by_cases hp : ∀ q, 0 ≤ D.ht (ψ (D.e q))
  · exact ⟨[],D.nil_path _ _,g,D.end_frame hg hp,(one_mul _).symm⟩
  push Not at hp
  obtain ⟨q,hq⟩ := hp
  have hs := D.fewer ψ q hq
  obtain ⟨t,G,hG,rfl⟩ := D.step_position φ law hg q
  have hstep := D.walk_step h
  have hy : D.kills (D.move x (D.lineWord q t)) := by
    rw [move,line_eval]
    rw [move,line_eval] at hstep
    exact D.walk_incident law hx hq hG hstep
  have hz := (D.line_test law hx q t).mp hy
  have hne : x (.inl q) ≠ 0 := by
    intro he
    rw [he,zero_mul,sub_zero] at hz
    exact hb (D.reach_start m (show D.bad k x from ⟨q,hx,he,hz⟩))
  have he : D.lineChoice x q = D.lineWord q t := by
    rw [lineChoice,sub_eq_zero.mp hz,mul_div_cancel_left₀ _ hne]
  cases m with
  | zero => omega
  | succ m =>
    obtain ⟨v,hv,A,hA,rfl⟩ := ih m (by omega) (by exact Nat.le_of_lt_succ (hs.trans_le hm))
      hG hy hstep (fun h' => hb (D.reach_step q t h'))
    refine ⟨D.lineWord q t ++ v,?_,A,hA,?_⟩
    · rw [paths]
      apply Finset.mem_insert_of_mem
      apply Finset.mem_biUnion.mpr
      refine ⟨q,Finset.mem_univ _,?_⟩
      dsimp only
      rw [he]
      exact Finset.mem_image.mpr ⟨v,hv,rfl⟩
    · rw [word_append,line_eval,mul_assoc]

theorem finite_at_base (law : D.Jacobi) {x : D.J → k} (hx : D.kills x)
    (hb : ¬D.reach D.bad D.cap k x) : (D.incident x).Finite := by
  apply lift_field k
  intro S _ _ _ φ hs hinv
  apply ((D.paths D.cap x).finite_toSet.image D.plane).subset
  rintro _ ⟨w,rfl,hw⟩
  obtain ⟨ψ,hψ⟩ := D.position_word φ law hs hinv w
  obtain ⟨v,hv,A,hA,he⟩ := D.paths_cover law D.cap (D.bound _) hψ hx hw hb
  exact ⟨v,hv,(D.same_plane _ _ hA he).symm⟩

theorem reach_position (law : D.Jacobi) (m : ℕ) (hm : (D.reversals ψ).card ≤ m)
    (hg : D.position φ ψ g) {x : D.J → k} (h : D.kills (Matrix.vecMul x g)) :
    D.reach D.baseFlag m k x := by
  induction m using Nat.strong_induction_on generalizing ψ g x
  rename_i m ih
  by_cases hp : ∀ q, 0 ≤ D.ht (ψ (D.e q))
  · exact D.reach_start m (D.end_kills hg h hp)
  push Not at hp
  obtain ⟨q,hq⟩ := hp
  have hs := D.fewer ψ q hq
  obtain ⟨t,G,hG,rfl⟩ := D.step_position φ law hg q
  cases m with
  | zero => omega
  | succ m =>
    exact D.reach_step q t (ih m (by omega) (Nat.le_of_lt_succ (hs.trans_le hm))
      hG (D.walk_step h))

theorem word_reach (law : D.Jacobi) {x : D.J → k} {w : D.Word k} (h : D.kills (D.move x w)) :
    D.reach D.baseFlag D.cap k x := by
  apply lift_field k
  intro S _ _ _ φ hs hinv
  obtain ⟨ψ,hψ⟩ := D.position_word φ law hs hinv w
  exact D.reach_position law D.cap (D.bound _) hψ h

end WJS.Data
end

noncomputable section
open scoped Classical
namespace WJS.Data
variable (D : Data) {k : Type} [Field k] [IsAlgClosed k]

theorem reach_to_word (P : Family D.J) (n : ℕ) {x : D.J → k} (h : D.reach P n k x) :
    ∃ w, P k (D.move x w) := by
  induction n generalizing x with
  | zero => exact ⟨[],by simpa [move,evalWord] using (show P k x from h)⟩
  | succ n ih =>
    rcases h with h|⟨q,h|⟨t,ht⟩⟩
    · exact ih h
    · exact ih h
    obtain ⟨w,hw⟩ := ih ht
    exact ⟨D.lineWord q t ++ w,by rw [move_join];simp only [move,line_eval] at hw ⊢;exact hw⟩

omit [IsAlgClosed k] in
theorem finite_move (x : D.J → k) (w : D.Word k) :
    (D.incident (D.move x w)).Finite ↔ (D.incident x).Finite := by
  simpa [move] using D.stable x w 1

theorem finite_reach (law : D.Jacobi) (n : ℕ) {x : D.J → k}
    (h : D.reach D.baseFlag n k x) (hb : ¬D.reach D.bad (D.cap + n) k x) :
    (D.incident x).Finite := by
  induction n generalizing x with
  | zero => exact D.finite_at_base law h hb
  | succ n ih =>
    rcases h with h|⟨q,h|⟨t,ht⟩⟩
    · exact ih h (fun h' => hb (.inl h'))
    · exact ih h (fun h' => hb (.inl h'))
    apply (D.finite_move x (D.lineWord q t)).mp
    apply ih
    · rw [move,line_eval]; exact ht
    exact fun hh => hb (D.reach_step q t hh)

theorem relative_open (law : D.Jacobi)
    (hall : ∀ (K : Type) [Field K] [IsAlgClosed K] (x : D.J → K),
      D.reach D.baseFlag D.cap K x)
    (x : D.J → k) (hx : (D.incident x).Finite) :
    ∃ f : Coord D.J, atPoint x f ≠ 0 ∧ ∀ (L : Type) [Field L] [IsAlgClosed L] (y : D.J → L),
      atPoint y f ≠ 0 → (D.incident y).Finite := by
  have hb : ¬D.reach D.bad (D.cap + D.cap) k x := by
    intro h
    obtain ⟨w,hw⟩ := D.reach_to_word _ _ h
    exact D.bad_infinite law _ hw ((D.finite_move _ _).mpr hx)
  obtain ⟨f,hf,he⟩ := (D.reach_closed law D.bad_steady D.bad_closed _).2 k x hb
  exact ⟨f,hf,fun L _ _ y hy => D.finite_reach law D.cap (hall L y)
    (fun h => hy (he L y h))⟩

end WJS.Data
end
