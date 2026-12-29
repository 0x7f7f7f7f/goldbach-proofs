import Conjectures.LanglandsBridges.IsolatedCoadjointHeckeModifications.Incidence
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Data.List.FinRange
import Mathlib.Algebra.BigOperators.Group.List.Lemmas

noncomputable section
open scoped Classical
open PowerSeries
namespace WJS.Data
variable (D : Data) {k : Type} [Field k] {R S : Type} [CommRing R] [CommRing S]

def specialize (y : D.J → R) : Coord D.J →+* R :=
  MvPolynomial.eval₂Hom (Int.castRingHom R) y

theorem specialize_map (φ : R →+* S) (y : D.J → R) (f : Coord D.J) :
    φ (D.specialize y f) = D.specialize (φ ∘ y) f := by
  rw [specialize,MvPolynomial.map_eval₂Hom,
    show φ.comp (Int.castRingHom R) = Int.castRingHom S from Subsingleton.elim _ _]
  rfl

def vanishing (f : Coord D.J) :=
  ∀ (L : Type) [Field L] [IsAlgClosed L] (y : D.J → L),
    D.reach D.baseFlag D.cap L y → atPoint y f = 0

theorem vanishes_dom (law : D.Jacobi) {f : Coord D.J} (hf : D.vanishing f)
    [IsDomain R] (y : D.J → R) (w : D.Loop R)
    (hy : ∀ j, D.ht (D.root j) < 0 → Matrix.vecMul y (D.loop w) j = 0) :
    D.specialize y f = 0 := by
  let L := AlgebraicClosure (FractionRing R)
  let φ : R →+* L := (algebraMap (FractionRing R) L).comp (algebraMap R (FractionRing R))
  have hi : Function.Injective φ :=
    (algebraMap (FractionRing R) L).injective.comp (IsFractionRing.injective R _)
  apply hi
  rw [specialize_map,map_zero]
  apply hf L (φ ∘ y)
  apply D.word_reach law (w := D.transfer φ w)
  change D.kills (Matrix.vecMul (φ ∘ y) (D.loop (D.transfer φ w)))
  rw [← D.vec_map]
  exact fun j hj => by simp [hy j hj]

theorem vanishes_mod (law : D.Jacobi) {f : Coord D.J} (hf : D.vanishing f)
    [IsDomain R] (y : D.J → R) (w : D.Loop R) (r : R)
    (hy : ∀ j, D.ht (D.root j) < 0 → r ∣ Matrix.vecMul y (D.loop w) j) :
    r ∣ D.specialize y f := by
  obtain ⟨v,hu,hv⟩ := D.invert_loop w
  let B := Matrix.vecMul y (D.loop w)
  let A := fun j => if D.ht (D.root j) < 0 then 0 else B j
  let z := Matrix.vecMul A (D.loop v)
  have he : D.specialize z f = 0 := by
    apply D.vanishes_dom law hf _ w
    intro j hj
    unfold z
    rw [Matrix.vecMul_vecMul,hv,Matrix.vecMul_one]
    exact ite_eq_left hj
  let I := Ideal.span ({r} : Set R)
  let φ := Ideal.Quotient.mk I
  have hh : φ ∘ B = φ ∘ A := by
    ext j
    by_cases hj : D.ht (D.root j) < 0
    · have h : φ (B j) = 0 :=
        (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mem_span_singleton.mpr (hy j hj))
      simp [A,hj,h]
    simp [A,hj]
  have eq : φ ∘ y = φ ∘ z := by
    unfold z
    rw [vec_map,← hh,← vec_map]
    unfold B
    rw [Matrix.vecMul_vecMul,hu,Matrix.vecMul_one]
  apply Ideal.mem_span_singleton.mp
  apply (Ideal.Quotient.eq_zero_iff_mem (I := I)).mp
  change φ _ = _
  rw [specialize_map,eq,← specialize_map,he,map_zero]

theorem vanishes_series (law : D.Jacobi) {f : Coord D.J} (hf : D.vanishing f)
    [CharZero k] (A : D.J → PowerSeries k) (hA : D.reduction A = D.initial) :
    D.specialize A f = 0 := by
  ext n
  obtain ⟨w,hw⟩ := D.flat_word A hA (n+1)
  rw [map_zero]
  exact X_pow_dvd_iff.mp (D.vanishes_mod law hf A w _ hw) n (Nat.lt_succ_self n)

theorem generic_point (law : D.Jacobi) {f : Coord D.J} (hf : D.vanishing f)
    [CharZero k] (y : D.J → k) : D.specialize y f = 0 := by
  let A := fun i => Polynomial.C (D.initial i : k) +
    Polynomial.C (y i - D.initial i) * Polynomial.X
  let φ : Polynomial k →+* PowerSeries k := Polynomial.coeToPowerSeries.ringHom
  have h : D.reduction (φ ∘ A) = D.initial := by
    ext i
    simp [reduction,φ,A,coeff_zero_eq_constantCoeff_apply]
  have he : D.specialize A f = 0 := by
    apply Polynomial.coe_injective k
    have hx := D.vanishes_series law hf _ h
    rw [← specialize_map] at hx
    rw [Polynomial.coe_zero]
    exact hx
  have ht := congrArg (Polynomial.evalRingHom (1:k)) he
  rw [D.specialize_map,map_zero] at ht
  have hy : Polynomial.evalRingHom (1:k) ∘ A = y := by ext i; simp [A]
  rwa [hy] at ht

theorem all_flags (law : D.Jacobi) [IsAlgClosed k] (x : D.J → k) :
    D.reach D.baseFlag D.cap k x := by
  by_contra hn
  obtain ⟨f,hf,he⟩ := (D.reach_closed law D.base_steady D.base_closed _).2 k x hn
  have h : f = 0 := by
    apply MvPolynomial.map_injective (f := Int.castRingHom ℚ) (Int.cast_injective (α := ℚ))
    apply MvPolynomial.funext
    intro y
    rw [map_zero,map_zero,MvPolynomial.eval_map]
    exact D.generic_point law he y
  exact hf (by rw [h,map_zero])

theorem all_incident (law : D.Jacobi) [IsAlgClosed k] (x : D.J → k) :
    ∃ w, D.kills (D.move x w) :=
  D.reach_to_word D.baseFlag D.cap (D.all_flags law x)

end WJS.Data
end

noncomputable section
open scoped Classical
namespace WJS.Data
variable (D : Data) {k : Type} [Field k] {R : Type} [CommRing R] [IsDomain R] [CharZero R]
  {φ : R →+* k} {ψ : D.V →+ D.V} {g : D.Mat k}

def neutral (u : D.V) (g : D.Mat k) := ∀ i j, g i j ≠ 0 →
  D.deg u (D.root i) = D.deg u (D.root j)

theorem neutral_one (u : D.V) : D.neutral u (1 : D.Mat k) := by
  intro i j h
  by_cases he : i = j
  · rw [he]
  exact False.elim (h (by simp [he]))

theorem neutral_mul (u : D.V) {A B : D.Mat k} (ha : D.neutral u A) (hb : D.neutral u B) :
    D.neutral u (A * B) := by
  intro i j h
  rw [Matrix.mul_apply] at h
  obtain ⟨l,_,hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact (ha i l (left_ne_zero_of_mul hl)).trans (hb l j (right_ne_zero_of_mul hl))

theorem neutral_root (u : D.V) (i : D.T) (hi : D.deg u (D.root (.inr i)) = 0) (t : k) :
    D.neutral u (D.x i t) := by
  intro l j h
  by_cases he : l = j
  · rw [he]
  obtain ⟨n,_,hn⟩ := D.x_support
    (show D.x i t l j ≠ (1 : D.Mat k) l j from fun e => h (by rw [e];simp [he]))
  change D.degHom u _ = D.degHom u _
  rw [hn,map_add,map_nsmul,show D.degHom u (D.root (.inr i)) = 0 from hi,
    smul_zero,add_zero]

theorem neutral_line (u : D.V) {q : D.H} (hq : D.deg u (D.e q) = 0) (t : k) :
    D.neutral u (D.walk q t) ∧ ∃ G, D.neutral u G ∧ D.walk q t * G = 1 := by
  have dn0 := D.neutral_root (k := k) u (D.dn q) (by simp [hq])
  have sm0 := D.neutral_root (k := k) u (D.sm q) (by simp [hq])
  have nr (a b : k) : D.neutral u (D.rep q a b) :=
    D.neutral_mul _ (D.neutral_mul _ (dn0 _) (sm0 _)) (dn0 _)
  refine ⟨D.neutral_mul _ (dn0 _) (nr _ _),
    _,D.neutral_mul _ (nr (-1) (-1)) (dn0 (-t)),?_⟩
  have hr : D.rep q (1:k) 1 * D.rep q (-1) (-1) = 1 := by
    simp only [rep,neg_neg,mul_assoc]
    rw [← mul_assoc (D.x (D.dn q) (1:k)) (D.x (D.dn q) (-1)),universal_inv',
      one_mul,← mul_assoc (D.x (D.sm q) (-1)),universal_inv,one_mul,universal_inv']
  rw [walk,mul_assoc,← mul_assoc (D.rep q 1 1),hr,one_mul,universal_inv']

theorem extend_position (law : D.Jacobi) (u : D.V) (hu : ∀ q, 0 ≤ D.deg u (D.e q))
    (m : ℕ) (hm : (D.reversals ψ).card ≤ m) (hg : D.position φ ψ g) {x : D.J → k}
    (hx : D.partialFlag u x) (h : D.kills (Matrix.vecMul x g)) :
    ∃ w, D.kills (D.move x w) ∧ D.neutral u (D.evalWord w) ∧
      ∃ G : D.Mat k, D.neutral u G ∧ D.evalWord w * G = 1 := by
  induction m using Nat.strong_induction_on generalizing ψ g x
  rename_i m ih
  by_cases hp : ∀ q, D.deg u (D.e q) = 0 → 0 ≤ D.ht (ψ (D.e q))
  · refine ⟨[],?_,D.neutral_one u,1,D.neutral_one u,one_mul _⟩
    simpa [move,evalWord] using D.end_incident hg h u hu hx hp
  push Not at hp
  obtain ⟨q,hq,hneg⟩ := hp
  have hs := D.fewer ψ q hneg
  obtain ⟨t,G,hG,rfl⟩ := D.step_position φ law hg q
  obtain ⟨hn,L,hL,hl⟩ := D.neutral_line u hq t
  have hy : D.partialFlag u (D.move x (D.lineWord q t)) := by
    intro j hj
    rw [move,line_eval]
    unfold Matrix.vecMul dotProduct
    apply Finset.sum_eq_zero
    intro i _
    by_contra he
    exact left_ne_zero_of_mul he (hx i (by rw [hn i j (right_ne_zero_of_mul he)];exact hj))
  obtain ⟨w,hw,hv,M,hM,e⟩ := ih _ (hs.trans_le hm) le_rfl hG hy (D.walk_step h)
  refine ⟨D.lineWord q t ++ w,by rw [move_join];exact hw,?_⟩
  rw [word_append,line_eval]
  refine ⟨D.neutral_mul _ hn hv,_,D.neutral_mul _ hM hL,?_⟩
  rw [mul_assoc,← mul_assoc (D.evalWord w),e,one_mul,hl]

theorem extend_partial (law : D.Jacobi) [IsAlgClosed k]
    (u : D.V) (hu : ∀ q, 0 ≤ D.deg u (D.e q)) {x : D.J → k} (hx : D.partialFlag u x) :
    ∃ w, D.kills (D.move x w) ∧ D.neutral u (D.evalWord w) ∧
      ∃ G : D.Mat k, D.neutral u G ∧ D.evalWord w * G = 1 := by
  apply lift_field k
  intro S _ _ _ φ hs hi
  obtain ⟨w,hw⟩ := D.all_incident law x
  obtain ⟨ψ,hψ⟩ := D.position_word φ law hs hi w
  exact D.extend_position law u hu _ le_rfl hψ hx hw

end WJS.Data
end

/- Adapted from Paths and Origin by rtchou67, Apache-2.0.
https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/c336ed267e9c13f3ab0fc7085cb8d9ea80d6b754/lean/Conjectures/LanglandsBridges/WhittakerJetSphericalStratum
The extremal entry is used here for an arbitrary incident parabolic flag. -/
noncomputable section
open scoped Classical
namespace WJS.Data
variable (D : Data) {k : Type} [Field k]

def word (z : D.I → k) (l : List D.I) := (l.map fun i => D.x (true,i) (z i)).prod

@[simp] lemma word_nil (z : D.I → k) : D.word z [] = 1 := rfl
lemma word_cons (z : D.I → k) (i : D.I) (l : List D.I) :
    D.word z (i::l) = D.x (true,i) (z i) * D.word z l := rfl

lemma word_path (z : D.I → k) (l : List D.I) (s j : D.J) (h : D.word z l s j ≠ 0) :
    ∃ p : List D.I, (∀ i ∈ p, i ∈ l ∧ z i ≠ 0) ∧
      D.root s = D.root j + (p.map D.a).sum ∧ (p = [] → s = j) := by
  induction l generalizing s with
  | nil =>
    have he : s = j := by
      by_contra he
      exact h (by simp [he])
    exact ⟨[],by simp [he]⟩
  | cons i l ih =>
    rw [word_cons,Matrix.mul_apply] at h
    obtain ⟨b,_,hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨p,hp,he,hp'⟩ := ih b (right_ne_zero_of_mul hb)
    by_cases hsb : s = b
    · subst s
      exact ⟨p,fun r hr => ⟨List.mem_cons_of_mem _ (hp r hr).1,(hp r hr).2⟩,he,hp'⟩
    have hx := left_ne_zero_of_mul hb
    have hn : D.x (true,i) (z i) s b ≠ (1 : D.Mat k) s b := by
      rw [Matrix.one_apply,ite_eq_right hsb]; exact hx
    have hz : z i ≠ 0 := fun h => hn (by rw [h,x_zero])
    obtain ⟨n,hpos,hw⟩ := D.x_support hn
    refine ⟨List.replicate n i ++ p,?_,?_,?_⟩
    · intro r hr
      rcases List.mem_append.mp hr with h|h
      · rw [List.eq_of_mem_replicate h]
        exact ⟨List.mem_cons_self,hz⟩
      · exact ⟨List.mem_cons_of_mem _ (hp r h).1,(hp r h).2⟩
    · rw [hw,he,root_pos,List.map_append,List.map_replicate,List.sum_append,List.sum_replicate]
      abel
    · intro hnil
      have := congrArg List.length hnil
      simp at this
      omega

lemma ht_list_nonneg (p : List D.I) : 0 ≤ D.ht (p.map D.a).sum := by
  induction p with
  | nil => simp
  | cons i p ih =>
    simp only [List.map_cons,List.sum_cons,ht_add]
    exact add_nonneg (D.ht_a i).le ih

lemma word_diag (z : D.I → k) (l : List D.I) (s : D.J) : D.word z l s s = 1 := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [word_cons,Matrix.mul_apply,Finset.sum_eq_single s]
    · rw [D.x_diag,ih,mul_one]
    · intro b _ hb
      by_contra h
      have hx := left_ne_zero_of_mul h
      obtain ⟨n,hn,he⟩ := D.x_support (s := s) (j := b) (i := (true,i)) (t := z i)
        (by rw [Matrix.one_apply,ite_eq_right (Ne.symm hb)]; exact hx)
      obtain ⟨p,_,hp,_⟩ := D.word_path z l b s (right_ne_zero_of_mul h)
      have hh := congrArg D.ht (he.trans (by rw [hp]))
      rw [root_pos,ht_add,ht_add,ht_nmul] at hh
      have hp' := D.ht_list_nonneg p
      have hi := mul_pos (show (0:ℤ) < n by omega) (D.ht_a i)
      omega
    · simp

def Extremal (z : D.I → k) (i : D.I) :=
  z i ≠ 0 ∧ ∀ b, z b ≠ 0 → D.ht (D.a i) ≤ D.ht (D.a b) ∧
    (D.ht (D.a b) = D.ht (D.a i) → D.B (D.a b) (D.a b) ≤ D.B (D.a i) (D.a i))

lemma find_extremal (z : D.I → k) (hz : z ≠ 0) : ∃ i, D.Extremal z i := by
  let S := Finset.univ.filter fun i => z i ≠ 0
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hz
  have hs : S.Nonempty := ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
  obtain ⟨a,ha,hmin⟩ := Finset.exists_min_image S (fun i => D.ht (D.a i)) hs
  let F := S.filter fun i => D.ht (D.a i) = D.ht (D.a a)
  have hf : F.Nonempty := ⟨a,Finset.mem_filter.mpr ⟨ha,rfl⟩⟩
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image F (fun i => D.B (D.a i) (D.a i)) hf
  obtain ⟨hi',he⟩ := Finset.mem_filter.mp hi
  refine ⟨i,(Finset.mem_filter.mp hi').2,fun b hb => ?_⟩
  have hb' : b ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩
  exact ⟨he.trans_le (hmin b hb'),fun h => hmax b (Finset.mem_filter.mpr ⟨hb',h.trans he⟩)⟩

lemma double_ne (i j : D.I) : D.a j ≠ D.a i + D.a i := by
  intro he
  have h := D.pair_bound (D.rt_a j) (D.rt_a i)
  have h' := D.pair_eq (D.rt_a j) (D.rt_a i)
  have hp := D.rt_pos (D.rt_a i)
  have hc : D.pair (D.a j) (D.a i) = 4 := by
    apply mul_right_cancel₀ hp.ne'
    rw [h',he,B_add]
    ring
  omega

lemma double_unique (i b c : D.I) (hb : D.B (D.a b) (D.a b) ≤ D.B (D.a i) (D.a i))
    (hc : D.B (D.a c) (D.a c) ≤ D.B (D.a i) (D.a i))
    (h : D.a b + D.a c = D.a i + D.a i) : b = i ∧ c = i := by
  have ht := congrArg (fun u => D.B u u) h
  rw [B_add,D.B_comm (D.a b) (_+_),B_add,D.B_comm (D.a c) (_+_),B_add,
    D.B_comm (D.a c) (D.a b),B_add,D.B_comm (D.a i) (_+_),B_add] at ht
  have he : D.a b = D.a c := by
    by_contra hn
    have hp := D.rt_pos (D.rt_a b)
    have hq := D.pos _ (sub_ne_zero.mpr hn)
    change 0 < D.B (D.a b - D.a c) (D.a b - D.a c) at hq
    rw [B_sub_self] at hq
    linarith
  rw [he] at h
  have hi : D.a c = D.a i := by
    funext q
    have hh := congrFun h q
    simp only [Pi.add_apply] at hh
    omega
  exact ⟨D.inj (he.trans hi),D.inj hi⟩

lemma extremal_path {z : D.I → k} {i : D.I} (hi : D.Extremal z i) (p : List D.I)
    (hp : ∀ b ∈ p, z b ≠ 0) (hs : (p.map D.a).sum = D.a i + D.a i) :
    ∀ b ∈ p, b = i := by
  rcases p with _|⟨b,_|⟨c,p⟩⟩
  · simp
  · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at hs
    exact False.elim (D.double_ne i b hs)
  have hb := hi.2 b (hp b (by simp))
  have hc := hi.2 c (hp c (by simp))
  have ht := congrArg D.ht hs
  simp only [List.map_cons,List.sum_cons,ht_add] at ht
  rcases p with _|⟨d,p⟩
  · simp only [List.map_nil,List.sum_nil,ht_zero] at ht
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at hs
    obtain ⟨rfl,rfl⟩ := D.double_unique i b c (hb.2 (by omega)) (hc.2 (by omega)) hs
    simp
  · simp only [List.map_cons,List.sum_cons,ht_add] at ht
    have := D.ht_list_nonneg p
    have := D.ht_a d
    omega


lemma extremal_entry {z : D.I → k} {i : D.I} (hi : D.Extremal z i)
    (a b : List D.I) (ha : i ∉ a) (hb : i ∉ b) (u v : D.J)
    (h : D.word z a (.inr (true,i)) u * D.x (true,i) (z i) u v *
      D.word z b v (.inr (false,i)) ≠ 0) :
    u = .inr (true,i) ∧ v = .inr (false,i) := by
  obtain ⟨p,hp,ep,ep'⟩ := D.word_path z a _ _ (left_ne_zero_of_mul (left_ne_zero_of_mul h))
  obtain ⟨q,hq,eq,eq'⟩ := D.word_path z b _ _ (right_ne_zero_of_mul h)
  have hm : D.word z [i] u v ≠ 0 := by
    rw [word_cons,word_nil,mul_one]
    exact right_ne_zero_of_mul (left_ne_zero_of_mul h)
  obtain ⟨r,hr,er,_⟩ := D.word_path z [i] _ _ hm
  have hh : ∀ t ∈ p ++ r ++ q, z t ≠ 0 := by
    intro t ht
    simp only [List.mem_append] at ht
    rcases ht with (h|h)|h
    · exact (hp t h).2
    · exact (hr t h).2
    · exact (hq t h).2
  have hs : ((p ++ r ++ q).map D.a).sum = D.a i + D.a i := by
    rw [root_pos,er,eq,root_neg] at ep
    simp only [List.map_append,List.sum_append]
    calc
      _ = D.a i + (-D.a i + (q.map D.a).sum + (r.map D.a).sum + (p.map D.a).sum) := by abel
      _ = _ := by rw [← ep]
  have he := D.extremal_path hi _ hh hs
  constructor
  · symm
    apply ep'
    cases p with
    | nil => rfl
    | cons t p => exact False.elim (ha ((he t (by simp)) ▸ (hp t List.mem_cons_self).1))
  · apply eq'
    cases q with
    | nil => rfl
    | cons t q => exact False.elim (hb ((he t (by simp)) ▸ (hq t List.mem_cons_self).1))

lemma extremal_coeff {z : D.I → k} {i : D.I} (hi : D.Extremal z i) :
    D.word z (List.finRange D.n) (.inr (true,i)) (.inr (false,i)) = -(z i)^2 := by
  obtain ⟨a,b,he⟩ := List.append_of_mem (show i ∈ List.finRange D.n by simp)
  have hn := List.nodup_finRange D.n
  rw [he] at hn
  have ha : i ∉ a := fun h => hn.disjoint h List.mem_cons_self
  have hb : i ∉ b := (List.nodup_cons.mp (List.nodup_append'.mp hn).2.1).1
  have hw : D.word z (List.finRange D.n) =
      D.word z a * D.x (true,i) (z i) * D.word z b := by
    rw [he]
    simp only [word,List.map_append,List.prod_append,List.map_cons,List.prod_cons,mul_assoc]
  rw [hw,Matrix.mul_apply]
  simp only [Matrix.mul_apply,Finset.sum_mul]
  rw [Finset.sum_eq_single (.inr (false,i))]
  · rw [Finset.sum_eq_single (.inr (true,i))]
    · rw [word_diag,word_diag,one_mul,mul_one]
      have he' : D.root (.inr (false,i)) = -D.root (.inr (true,i)) := rfl
      have hc : (D.E (true,i) ^ 3) (.inr (true,i)) (.inr (false,i)) = 0 :=
        D.E_opp_cube (true,i) _
      rw [x_3,E_opp_sq _ _ _ he',hc]
      simp [br,show (-2:ℤ) / 2 = -1 by decide]
    · intro u _ hu
      by_contra h
      exact hu (D.extremal_entry hi a b ha hb _ _ h).1
    · simp
  · intro v _ hv
    refine Finset.sum_eq_zero fun u _ => ?_
    by_contra h
    exact hv (D.extremal_entry hi a b ha hb _ _ h).2
  · simp

end WJS.Data
end

noncomputable section
open scoped Classical
open MvPolynomial
namespace WJS.Data
variable (D : Data) {k : Type} [Field k] {S : Type} [CommRing S]

theorem neg_degrees (u : D.V) (hu : ∀ q, 0 ≤ D.deg u (D.e q)) (j : D.J)
    (hj : D.deg u (D.root j) < 0) : D.ht (D.root j) < 0 := by
  cases j with
  | inl => simp at hj
  | inr i =>
    have h := D.ht_ne (D.rt_root i)
    by_contra! hn
    exact hj.not_ge (D.deg_pos u hu (D.rt_root i) (by omega))

theorem pos_degrees (u : D.V) (hu : ∀ q, 0 ≤ D.deg u (D.e q)) (j : D.J)
    (hj : 0 < D.deg u (D.root j)) : 0 < D.ht (D.root j) := by
  cases j with
  | inl => simp at hj
  | inr i =>
    have h := D.ht_ne (D.rt_root i)
    by_contra! hn
    have hv := D.deg_pos u hu (D.rt_neg (D.rt_root i)) (by rw [ht_neg];omega)
    rw [deg_neg] at hv
    omega

def constantWord (z : D.I → S) : D.Loop S :=
  (List.finRange D.n).map (fun i => (true,i,z i))
theorem constant_eval (z : D.I → k) :
    D.evalWord (D.constantWord z) = D.word z (List.finRange D.n) := by
  simp [constantWord,word,evalWord,List.map_map,Function.comp_def]

theorem universal_matrix :
    ∃ H : D.Mat (MvPolynomial D.I k), (eval 0).mapMatrix H = 1 ∧
      ∀ z : D.I → k, (eval z).mapMatrix H * D.evalWord (D.constantWord z) = 1 := by
  let w := D.constantWord (X : D.I → MvPolynomial D.I k)
  obtain ⟨v,_,h⟩ := D.invert_loop w
  have h' (z : D.I → k) : (eval z).mapMatrix (D.loop v) * D.evalWord (D.constantWord z) = 1 := by
    have he : D.transfer (eval z) w = D.constantWord z := by
      simp [w,constantWord,transfer,List.map_map,Function.comp_def]
    have h1 := congrArg (eval z).mapMatrix h
    rw [map_mul,map_one,D.loop_map _ w,he] at h1
    exact h1
  refine ⟨_,?_,h'⟩
  have hw : D.evalWord (D.constantWord (0 : D.I → k)) = 1 := by
    rw [constant_eval]
    induction List.finRange D.n with
    | nil => rfl
    | cons i l ih => rw [word_cons,ih,Pi.zero_apply,x_zero,one_mul]
  simpa only [hw,mul_one] using h' 0

def stays (u : D.V) (P : Submodule k (D.J → k)) (B : D.Mat k) :=
  ∀ v ∈ P, ∀ i, 0 < D.deg u (D.root i) → B.mulVec v i = 0

theorem plane_filter (u : D.V) (H : D.Mat (MvPolynomial D.I k)) (hH : (eval 0).mapMatrix H = 1)
    (s : Set (Submodule k (D.J → k))) (hs : s.Finite) :
    ∃ f : MvPolynomial D.I k, eval 0 f ≠ 0 ∧ ∀ z : D.I → k, eval z f ≠ 0 →
      ∀ P ∈ s, D.stays u P ((eval z).mapMatrix H) → D.stays u P 1 := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨1,by simp,by simp⟩
  | @insert P s _ _ ih =>
    obtain ⟨f,hf,ht⟩ := ih
    by_cases h : D.stays u P 1
    · refine ⟨f,hf,fun z hz Q hQ hq => ?_⟩
      rcases Set.mem_insert_iff.mp hQ with rfl|hQ
      · exact h
      exact ht z hz Q hQ hq
    unfold stays at h
    push Not at h
    obtain ⟨v,hv,i,hi,hne⟩ := h
    let g := ∑ j, H i j * C (v j)
    have he (z : D.I → k) : eval z g = ((eval z).mapMatrix H).mulVec v i := by
      simp [g,Matrix.mulVec,dotProduct]
    refine ⟨g*f,?_,?_⟩
    · rw [map_mul,he,hH]
      exact mul_ne_zero hne hf
    intro z hz Q hQ hq
    rw [map_mul] at hz
    rcases Set.mem_insert_iff.mp hQ with rfl|hQ
    · exact False.elim (left_ne_zero_of_mul hz ((he z).trans (hq v hv i hi)))
    exact ht z (right_ne_zero_of_mul hz) Q hQ hq

theorem stays_plane (u : D.V) (hu : ∀ q, 0 ≤ D.deg u (D.e q))
    (w v : D.Word k) (hn : D.neutral u (D.evalWord v)) (B : D.Mat k)
    (he : B * D.evalWord w = 1) : D.stays u (D.plane (w ++ v)) B := by
  intro y hy i hi
  induction hy using Submodule.span_induction with
  | mem y h =>
    obtain ⟨j,rfl⟩ := h
    change (B * D.evalWord (w ++ v)) i j.val = 0
    rw [word_append,← mul_assoc,he,one_mul]
    by_contra hh
    rw [hn _ _ hh] at hi
    exact (D.pos_degrees u hu _ hi).not_ge j.property
  | zero => simp
  | add v w _ _ hv hw => rw [Matrix.mulVec_add,Pi.add_apply,hv,hw,add_zero]
  | smul a v _ hv => rw [Matrix.mulVec_smul,Pi.smul_apply,hv,smul_zero]

theorem filter_entry (u : D.V) (hu : ∀ q, 0 ≤ D.deg u (D.e q))
    (w v : D.Word k) {G : D.Mat k} (hG : D.neutral u G) (he : D.evalWord v * G = 1)
    (h : D.stays u (D.plane (w ++ v)) 1) (i j : D.J)
    (hi : 0 < D.deg u (D.root i)) (hj : D.deg u (D.root j) < 0) : D.evalWord w i j = 0 := by
  have hr : D.evalWord (w ++ v) * G = D.evalWord w := by
    rw [word_append,mul_assoc,he,mul_one]
  rw [← hr,Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro l _
  by_contra hh
  have hl := D.neg_degrees u hu l (by rw [hG _ _ (right_ne_zero_of_mul hh)];exact hj)
  have hm : (fun j => D.evalWord (w ++ v) j l) ∈ D.plane (w ++ v) :=
    Submodule.subset_span ⟨⟨l,hl.le⟩,rfl⟩
  have hz := h _ hm _ hi
  rw [Matrix.one_mulVec] at hz
  exact left_ne_zero_of_mul hh hz

end WJS.Data
end

noncomputable section
open scoped Classical
namespace WJS.Data
variable (D : Data) {k : Type} [Field k] {M : ℕ}

theorem constant_isolation (law : D.Jacobi) [IsAlgClosed k] (x : D.J → k)
    (hx : (D.incident x).Finite) (u : D.V) (hu : ∀ q, 0 ≤ D.deg u (D.e q)) :
    ∃ f : MvPolynomial D.I k, MvPolynomial.eval 0 f ≠ 0 ∧
      ∀ z : D.I → k, (∀ i, ¬ 0 < D.deg u (D.a i) → z i = 0) →
        D.partialFlag u (D.move x (D.constantWord z)) → MvPolynomial.eval z f ≠ 0 → z = 0 := by
  obtain ⟨H,hH,he⟩ := D.universal_matrix (k := k)
  obtain ⟨f,hf,hfilter⟩ := D.plane_filter u H hH _ hx
  refine ⟨f,hf,fun z hz hp hn => ?_⟩
  obtain ⟨w,hw,hv,G,hG,he'⟩ := D.extend_partial law u hu hp
  have hm : D.plane (D.constantWord z ++ w) ∈ D.incident x := by
    have h : D.kills (D.move x (D.constantWord z ++ w)) := by rwa [move_join]
    exact ⟨_,rfl,h⟩
  have hs := hfilter z hn _ hm (D.stays_plane u hu _ _ hv _ (he z))
  by_contra hne
  obtain ⟨i,hi⟩ := D.find_extremal z hne
  have hi' : 0 < D.deg u (D.a i) := by_contra (fun h => hi.1 (hz i h))
  have h := D.filter_entry u hu _ _ hG he' hs (.inr (true,i)) (.inr (false,i))
    hi' (by simpa using hi')
  rw [constant_eval,D.extremal_coeff hi] at h
  exact neg_ne_zero.mpr (pow_ne_zero 2 hi.1) h

def zeroPart (x : Grid M D.I → k) (i : D.I) :=
  if h : 0 < M then x (⟨0,h⟩,i) else 0

open PowerSeries

theorem constant_jet (x : Grid M D.I → k) :
    constantCoeff.mapMatrix (D.g x) = D.evalWord (D.constantWord (D.zeroPart x)) := by
  rw [constant_eval]
  cases M with
  | zero =>
    rw [g,List.ofFn_zero,List.prod_nil,map_one]
    induction List.finRange D.n with
    | nil => rfl
    | cons i l ih =>
      rw [word_cons,← ih,show D.zeroPart x i = 0 by simp [zeroPart],x_zero,one_mul]
  | succ m =>
    rw [g,List.ofFn_succ,List.prod_cons,map_mul]
    have hrest : constantCoeff.mapMatrix
        (List.ofFn (fun j : Fin m => D.level x j.succ)).prod = 1 := by
      rw [List.ofFn_eq_map]
      apply const_list
      intro j
      rw [level,List.ofFn_eq_map]
      apply const_list
      intro i
      rw [step,D.map_root,map_mul,map_pow,constantCoeff_X,zero_pow (by simp),mul_zero,x_zero]
    rw [hrest,mul_one,level,List.ofFn_eq_map,word,← List.prod_hom]
    rw [List.map_map]
    congr 2
    funext i
    simp [step,D.map_root,zeroPart]

theorem partial_test (A : D.J → PowerSeries k) (u : D.V) (hu : ∀ q, 0 ≤ D.deg u (D.e q))
    (x : Grid M D.I → k)
    (he : ∀ i, (X : PowerSeries k) ^ (D.deg u (D.a i)).toNat ∣ D.value A x i) :
    D.partialFlag u (D.move (D.reduction A) (D.constantWord (D.zeroPart x))) := by
  rw [move,← constant_jet]
  rintro (q|⟨b,i⟩) hj
  · simp at hj
  cases b
  · rw [root_neg,deg_neg] at hj
    have h := X_pow_dvd_iff.mp (he i) 0 (by omega)
    rw [cc_value] at h
    exact h
  · exact False.elim ((D.deg_pos u hu (D.rt_a i) (D.ht_a i)).not_gt hj)

theorem project_poly (M : ℕ) (f : MvPolynomial D.I k) :
    ∃ g : MvPolynomial (Grid M D.I) k, ∀ x, MvPolynomial.eval x g = MvPolynomial.eval (D.zeroPart x) f := by
  let Y := fun i : D.I => if h : 0 < M then
    (MvPolynomial.X ((⟨0,h⟩ : Fin M),i) : MvPolynomial (Grid M D.I) k) else 0
  refine ⟨MvPolynomial.eval₂Hom MvPolynomial.C Y f,fun x => ?_⟩
  rw [MvPolynomial.map_eval₂Hom]
  have hh : (MvPolynomial.eval x).comp MvPolynomial.C = RingHom.id k :=
    RingHom.ext fun _ => MvPolynomial.eval_C _
  have he : (fun i => MvPolynomial.eval x (Y i)) = D.zeroPart x := by
    ext i
    by_cases h : 0 < M <;> simp [Y,zeroPart,h]
  rw [hh,he]
  rfl

theorem jet_isolation (law : D.Jacobi) [IsAlgClosed k] (A : D.J → PowerSeries k)
    (hx : (D.incident (D.reduction A)).Finite) (u : D.V) (hu : ∀ q, 0 ≤ D.deg u (D.e q))
    (hp : D.pivots u (D.reduction A)) (ha : D.divides A u) (M : ℕ) :
    ∃ f : MvPolynomial (Grid M D.I) k, MvPolynomial.eval 0 f ≠ 0 ∧
      ∀ x : Grid M D.I → k,
        ((∀ w, ¬ D.actives u w.1.val w.2 → x w = 0) ∧
         ∀ i, (X : PowerSeries k) ^ (D.deg u (D.a i)).toNat ∣ D.value A x i) →
        MvPolynomial.eval x f ≠ 0 → x = 0 := by
  obtain ⟨f,hf,h⟩ := D.constant_isolation law _ hx u hu
  obtain ⟨v,hv⟩ := D.project_poly M f
  refine ⟨v,?_,?_⟩
  · rw [hv,show D.zeroPart (0 : Grid M D.I → k) = 0 by ext; simp [zeroPart]]
    exact hf
  rintro x ⟨hz,he⟩ hvx
  rw [hv] at hvx
  have hzero : D.zeroPart x = 0 := by
    refine h _ ?_ (D.partial_test A u hu x he) hvx
    intro i hi
    unfold zeroPart
    split
    · exact hz _ (by simpa [actives] using hi)
    · rfl
  apply D.rigid_jet A u hp ha x _ hz he
  rintro ⟨⟨n,hn⟩,i⟩ h0
  change n = 0 at h0
  subst n
  simpa [zeroPart,hn] using congrFun hzero i

end WJS.Data
end
