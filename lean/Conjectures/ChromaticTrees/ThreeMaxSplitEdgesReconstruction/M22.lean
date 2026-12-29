import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M03
import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M13
import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M17
import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M21

noncomputable section

-- === StanleyM3.Obstruction.RootValue ===
section
/-! Evaluation and its x derivative at the genuine order-zero root,
as polynomials in y with all nonfree labels independent. -/
namespace StanleyM3.Obstruction
open Polynomial Finset
open MvPolynomial (pderiv)
variable {w : Window} {ν : Exp} {F T D : R} {m d i : ℕ}

abbrev Result := MvPolynomial ℕ ℚ[X]

def rootMap (w : Window) : R →ₐ[ℚ] Result :=
  projectPair w.a (w.a-w.k) (x₀ w.ε) (X-1)

theorem root_select (w : Window) (ν : Exp) (T : R) (d : ℕ) :
    select w.a (w.a-w.k) (x₀ w.ε) (X-1 : ℚ[X]) ν T d = piece w.ε d (pick w ν T d) := by
  rfl

theorem MarkBound.value (ht : MarkBound w m T) (hν : clean w ν) :
    (rootMap w T).coeff ν = ∑ d ∈ range (m+1), piece w.ε d (pick w ν T d) := by
  rw [rootMap,projectPair_coeff w.diff hν _ _ T m (fun _ _ he => ht.tag hν he)]
  exact sum_congr rfl fun d _ => root_select w ν T d

theorem pick_pderiv (hν : clean w ν) (T : R) (hi : i ≤ d) :
    pick w ν (pderiv w.a T) d i = pick w ν T (d+1) i * ((d+1-i:ℕ):ℚ) := by
  have he : marked w ν (d+1) i = marked w ν d i + Finsupp.single w.a 1 := by
    rw [marked,marked,show d+1-i=d-i+1 by omega,Finsupp.single_add]
    ac_rfl
  rw [pick,pick,MvPolynomial.coeff_pderiv,marked_x hν,he,
    show d+1-i=d-i+1 by omega,Nat.cast_add,Nat.cast_one]

theorem piece_pderiv (hν : clean w ν) (T : R) (d : ℕ) :
    piece w.ε d (pick w ν (pderiv w.a T) d) = pieceDx w.ε (d+1) (pick w ν T (d+1)) := by
  rw [piece,pieceDx,sum_range_succ _ (d+1)]
  have hz (a : ℚ) : termDx w.ε (d+1) (d+1) a = 0 := by simp [termDx]
  rw [hz,add_zero]
  refine sum_congr rfl fun i hi => ?_
  have h := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [term,termDx,pick_pderiv hν T h,map_mul,map_natCast,show d+1-i-1=d-i by omega]

theorem MarkBound.derivative (ht : MarkBound w (m+1) T) (hν : clean w ν) :
    (rootMap w (MvPolynomial.pderiv w.a T)).coeff ν =
      ∑ d ∈ range (m+1+1), pieceDx w.ε d (pick w ν T d) := by
  rw [ht.pderiv.value hν,sum_range_succ' _ (m+1)]
  have hz : pieceDx w.ε 0 (pick w ν T 0) = 0 := by simp [pieceDx,termDx]
  rw [hz,add_zero]
  exact sum_congr rfl fun d _ => piece_pderiv hν T d

theorem axis_degree (ε : Bool) : (x₀ ε : ℚ[X]).natDegree ≤ 1 := by
  cases ε <;> simp [x₀]

theorem piece_degree (ε : Bool) (d : ℕ) (a : ℕ → ℚ) :
    (piece ε d a).natDegree ≤ d := by
  apply natDegree_sum_le_of_forall_le
  intro i hi
  have hd := Nat.le_of_lt_succ (mem_range.mp hi)
  unfold term
  refine natDegree_mul_le.trans
    ((Nat.add_le_add ((natDegree_C_mul_le _ _).trans
      (natDegree_pow_le_of_le (d-i) (axis_degree ε))) natDegree_pow_le).trans ?_)
  rw [← C_1,natDegree_X_sub_C]
  simpa using (Nat.sub_add_cancel hd).le

theorem piece_final {A : ℕ → ℚ} (hA : ∀ i < d, A i = 0) (ε : Bool) :
    (piece ε d A).coeff d = A d := by
  rw [piece,sum_eq_single_of_mem d (mem_range.mpr (Nat.lt_succ_self _))]
  · rw [term,Nat.sub_self,pow_zero,mul_one,coeff_C_mul,sub_eq_add_neg,
      ← C_1,← map_neg,coeff_X_add_C_pow,Nat.sub_self,pow_zero,Nat.choose_self,
      Nat.cast_one,one_mul,mul_one]
  intro i hi hne
  rw [term,hA i (by have := mem_range.mp hi; omega),map_zero,zero_mul,zero_mul]

/-- If W > Nk, the weight ceiling ma leaves only z^m as a possible
degree-m term. A degree bound on S therefore erases the entire top. -/
theorem no_top (ht : MarkBound w (w.n+3) T) (hν : clean w ν)
    (hwt : (wt T).natDegree ≤ w.a*(w.n+3)) (hw : w.k*(w.n+2) < orig ν)
    (hs : ((rootMap w T).coeff ν).natDegree ≤ w.n+2) : NoTop w ν T := by
  have ha (i : ℕ) (hi : i < w.n+3) : pick w ν T (w.n+3) i = 0 := by
    by_contra hn
    have hh := coeff_weight_le hwt (show T.coeff (marked w ν (w.n+3) i) ≠ 0 from hn)
    have he := marked_weight w ν hi.le
    have := Nat.mul_le_mul_left w.k (show i ≤ w.n+2 by omega)
    omega
  intro i hi
  rcases hi.eq_or_lt with rfl|he
  · have hz := coeff_eq_zero_of_natDegree_lt (hs.trans_lt (Nat.lt_succ_self _))
    rw [ht.value hν,sum_range_succ,coeff_add,piece_final ha] at hz
    have hd := natDegree_sum_le_of_forall_le (range (w.n+3))
      (fun j => piece w.ε j (pick w ν T j)) (n := w.n+2)
      (fun j hj => (piece_degree ..).trans (Nat.le_of_lt_succ (mem_range.mp hj)))
    rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt (Nat.lt_succ_self _)),zero_add] at hz
    exact hz
  exact ha i he

theorem Equation.root_book (h : Equation w F T D) (hν : clean w ν)
    (ht : MarkBound w (w.n+3) T) (hwt : (wt T).natDegree ≤ w.a*(w.n+3))
    (hw : w.k*(w.n+2) < orig ν)
    (hs : ((rootMap w T).coeff ν).natDegree ≤ w.n+2) :
    Book w (orig ν) ((rootMap w T).coeff ν) ((rootMap w (pderiv w.a T)).coeff ν) := by
  have hz := no_top ht hν hwt hw hs
  have hk := (Nat.le_mul_of_pos_right w.k (show 0 < w.n+2 by omega)).trans hw.le
  have he := h.book hν hk hz
  rw [ht.value hν,ht.derivative hν,sum_range_succ,piece_zero hz,add_zero,
    sum_range_succ _ (w.n+3),pieceDx_zero hz,add_zero]
  exact he

end StanleyM3.Obstruction
end

-- === StanleyM3.Obstruction.Channel ===
section
/-! Extraction at a fixed monomial in the other variables, P=1, v=βU.
Here X=y is the inner variable and Y=v the outer one. -/
namespace StanleyM3.Obstruction
open Polynomial Finset
open scoped Polynomial.Bivariate
variable {w : Window} {c : ℕ → ℕ} {t m j : ℕ} {ν : Exp} {f : R} {β : ℚ}

def HasCost {B : Type} [CommRing B] (c : ℕ → ℕ) (t : ℕ) (f : MvPolynomial ℕ B) : Prop :=
  ∀ ν : Exp, f.coeff ν ≠ 0 → Finsupp.weight c ν = t

theorem cost_part (c : ℕ → ℕ) (t : ℕ) (f : R) : HasCost c t (M3.part c t f) := by
  intro ν hv
  by_contra he
  exact hv (by rw [part_coeff,ite_eq_right he])

theorem HasCost.derivative (h : HasCost c t f) {a : ℕ} (ha : c a = 0) :
    HasCost c t (MvPolynomial.pderiv a f) := by
  intro ν hv
  rw [MvPolynomial.coeff_pderiv] at hv
  have h₁ := h _ (left_ne_zero_of_mul hv)
  simpa only [map_add,Finsupp.weight_single,ha,smul_zero,add_zero] using h₁

theorem tag_cost (c : ℕ → ℕ) (a z : ℕ) (ν : Exp) (j k : ℕ) :
    Finsupp.weight c (tag a z ν j k) = Finsupp.weight c ν + c a*j + c z*k := by
  rw [tag,map_add,map_add,Finsupp.weight_single,Finsupp.weight_single,smul_eq_mul,
    smul_eq_mul,Nat.mul_comm j,Nat.mul_comm k]

/-- Both marked variables are free, both labelled variables have cost one. -/
structure UnitCosts (w : Window) (c : ℕ → ℕ) : Prop where
  x : c w.a = 0
  z : c (w.a-w.k) = 0
  k : c w.k = 1
  r : c w.r = 1

theorem UnitCosts.root (h : UnitCosts w c) (hf : HasCost c t f) :
    HasCost c t (rootMap w f) := by
  intro ν hv
  obtain ⟨i,j,hne⟩ := projectPair_source w.diff hv
  have he := hf _ hne
  simpa only [tag_cost,h.x,h.z,zero_mul,add_zero] using he

abbrev ChannelRing := MvPolynomial ℕ ℚ[X][Y]

def channel (w : Window) (β : ℚ) : Result →ₐ[ℚ[X]] ChannelRing :=
  projectPair w.k w.r 1 (C (C β⁻¹) * Y)

def gather (w : Window) (β : ℚ) : R →+* ChannelRing :=
  (channel w β).toRingHom.comp (rootMap w).toRingHom

theorem gather_apply (w : Window) (β : ℚ) (f : R) :
    gather w β f = channel w β (rootMap w f) := rfl

def eligible (w : Window) (ν : Exp) : Prop := clean w ν ∧ bare w.k w.r ν

theorem Window.kne (w : Window) : w.k ≠ w.r := w.kr.ne

theorem eligible.clean_tag (hν : eligible w ν) (j k : ℕ) :
    clean w (tag w.k w.r ν j k) := by
  have h := w.kr
  have h' := w.ra
  have hn : w.a ≠ w.r := by omega
  have hn' : w.a ≠ w.k := by omega
  have hz : w.a-w.k ≠ w.r := by omega
  have hz' : w.a-w.k ≠ w.k := by omega
  simp only [clean,tag,Finsupp.add_apply,hν.1.1,hν.1.2,Finsupp.single_eq_of_ne hn,
    Finsupp.single_eq_of_ne hn',Finsupp.single_eq_of_ne hz,Finsupp.single_eq_of_ne hz', add_zero,and_self]

theorem gather_eligible (he : (gather w β f).coeff ν ≠ 0) : eligible w ν := by
  rw [gather_apply, channel] at he
  have hne := projectPair_clean_coeff w.kne he
  obtain ⟨j,k,h⟩ := projectPair_source w.kne he
  have h₁ := projectPair_clean_coeff w.diff h
  unfold bare tag at h₁
  simp only [Finsupp.add_apply,Nat.add_eq_zero_iff] at h₁
  exact ⟨⟨h₁.1.1.1,h₁.2.1.1⟩,hne⟩

theorem UnitCosts.tag_weight (h : UnitCosts w c) (hf : HasCost c t f)
    {j k : ℕ} (he : (rootMap w f).coeff (tag w.k w.r ν j k) ≠ 0) :
    Finsupp.weight c ν + j + k = t := by
  have hh := h.root hf _ he
  rwa [tag_cost,h.k,h.r,one_mul,one_mul] at hh

theorem UnitCosts.weight_le (h : UnitCosts w c) (hf : HasCost c t f)
    (he : (gather w β f).coeff ν ≠ 0) : Finsupp.weight c ν ≤ t := by
  rw [gather_apply, channel] at he
  obtain ⟨j,k,hk⟩ := projectPair_source w.kne he
  have := h.tag_weight hf hk
  omega

theorem UnitCosts.channel_select (h : UnitCosts w c) (hf : HasCost c t f)
    (hν : eligible w ν) (hm : Finsupp.weight c ν + m = t) (β : ℚ) :
    (gather w β f).coeff ν =
      select w.k w.r 1 (C (C β⁻¹)*Y) ν (rootMap w f) m := by
  rw [gather_apply, channel]
  apply projectPair_homogeneous w.kne hν.2
  intro j k he
  have := h.tag_weight hf he
  omega

theorem UnitCosts.channel_coeff (h : UnitCosts w c) (hf : HasCost c t f)
    (hν : eligible w ν) (hm : Finsupp.weight c ν + m = t) (β : ℚ) (j : ℕ) :
    ((gather w β f).coeff ν).coeff j =
      if j ≤ m then C (β⁻¹^j) * (rootMap w f).coeff (tag w.k w.r ν (m-j) j) else 0 := by
  rw [h.channel_select hf hν hm,select,finsetSum_coeff]
  have hp (i : ℕ) (a : ℚ[X]) :
      ((algebraMap ℚ[X] ℚ[X][Y] a) * (1:ℚ[X][Y])^(m-i) * (C (C β⁻¹)*Y)^i).coeff j =
        if j=i then C (β⁻¹^i) * a else 0 := by
    rw [one_pow,mul_one,mul_pow,← map_pow,← mul_assoc]
    change (C a * C ((C β⁻¹)^i) * Y^i).coeff j = _
    rw [← map_mul,coeff_C_mul_X_pow,mul_comm a,map_pow]
  simp_rw [hp]
  simp only [sum_ite_eq,mem_range,Nat.lt_succ_iff]

end StanleyM3.Obstruction
end

-- === StanleyM3.Obstruction.ChannelBook ===
section
/-! Passing the actual root equation to a coefficient after fixing all
marks other than P,U and putting P=1, v=βU. -/
namespace StanleyM3.Obstruction
open Polynomial Finset
open MvPolynomial (pderiv)
open scoped Polynomial.Bivariate
variable {w : Window} {W : ℕ} {K : Type*} [Field K] {S H : K[X]}

theorem Book.empty (w : Window) (W : ℕ) : Book w W (0:K[X]) 0 := by
  constructor
  · exact fun _ => ⟨0,by simp,by simp⟩
  intro _
  refine ⟨fun _ _ => 0,fun _ _ _ _ h => (h rfl).elim,?_,?_⟩
  · simp [collected,piece,term]
  simp [collectedDx,pieceDx,termDx]

theorem Book.scale (h : Book w W S H) (a : K) : Book w W (C a * S) (C a * H) := by
  constructor
  · intro hw
    obtain ⟨c,hc,hc'⟩ := h.low hw
    refine ⟨a*c,?_,?_⟩
    · rw [hc,map_mul,mul_assoc]
    rw [hc',map_mul]
    ring
  intro hw
  obtain ⟨A,hA,hS,hH⟩ := h.high hw
  refine ⟨fun d i => a * A d i,fun d hd i hi hh => hA _ hd _ hi (right_ne_zero_of_mul hh),?_,?_⟩
  · simp only [hS,collected,piece,term,mul_sum,map_mul,mul_assoc]
  simp only [hH,collectedDx,pieceDx,termDx,mul_sum,map_mul,mul_assoc]

variable {c : ℕ → ℕ} {m j t : ℕ} {ν : Exp} {β : ℚ} {T : R}

def original (w : Window) (ν : Exp) (m j : ℕ) := orig ν + w.k*m + (w.r-w.k)*j

theorem original_tag (w : Window) (ν : Exp) (hj : j ≤ m) :
    original w ν m j = orig (tag w.k w.r ν (m-j) j) := by
  unfold original
  rw [tag,map_add,map_add,orig_single,orig_single,Nat.mul_sub,Nat.sub_mul]
  have := Nat.mul_le_mul_left w.k hj
  have := Nat.mul_le_mul_right j w.kr.le
  omega

theorem original_step (w : Window) (ν : Exp) (m j : ℕ) :
    original w ν m (j+1) = original w ν m j + (w.r-w.k) := by
  simp only [original,Nat.mul_succ,add_assoc]

structure Signal (w : Window) (c : ℕ → ℕ) (t : ℕ) (T : R) : Prop where
  grade : HasCost c t T
  unit : UnitCosts w c
  marks : MarkBound w (w.n+3) T
  weight : (wt T).natDegree ≤ w.a*(w.n+3)
  equation : ∃ F D, Equation w F T D

theorem Signal.of_book {a m s k r ε η l h u v c'}
    (q : M3.Comparison a m s c' l h u v) (b : M3.Book a m s k l h u v c t ε η)
    (hkr : k < r) (hra : r < a-k) (hk : c k = 1) (hr : c r = 1) :
    Signal (window q b hkr hra) c t (M3.part c t (M3.core l h)) := by
  have hm := q.three
  let w := window q b hkr hra
  have hl : l.card = w.n+3 := q.lenL.trans (Nat.sub_add_cancel hm).symm
  have hh : h.card = w.n+3 := q.lenR.trans (Nat.sub_add_cancel hm).symm
  obtain ⟨hx,hy⟩ := core_bounds (w := w) q.left q.right hl hh c t
  exact ⟨cost_part _ _ _,⟨b.free.x,b.free.z,hk,hr⟩,hx,hy,_,_,equation_of_book q b hkr hra⟩

theorem Signal.root (h : Signal w c t T) (hν : clean w ν) (hw : w.k*(w.n+2) < orig ν)
    (hs : ((rootMap w T).coeff ν).natDegree ≤ w.n+2) :
    Book w (orig ν) ((rootMap w T).coeff ν) ((rootMap w (pderiv w.a T)).coeff ν) := by
  obtain ⟨_,_,he⟩ := h.equation
  exact he.root_book hν h.marks h.weight hw hs

theorem Signal.book (h : Signal w c t T) (hν : eligible w ν)
    (hm : Finsupp.weight c ν + m = t) (hβ : β ≠ 0) (hw : w.k*(w.n+2) < original w ν m j)
    (hs : (((gather w β T).coeff ν).coeff j).natDegree ≤ w.n+2) :
    Book w (original w ν m j) (((gather w β T).coeff ν).coeff j)
      (((gather w β (pderiv w.a T)).coeff ν).coeff j) := by
  rw [h.unit.channel_coeff h.grade hν hm] at hs ⊢
  rw [h.unit.channel_coeff (h.grade.derivative h.unit.x) hν hm]
  by_cases hj : j ≤ m
  · rw [ite_eq_left hj,natDegree_C_mul (pow_ne_zero _ (inv_ne_zero hβ))] at hs
    rw [original_tag w ν hj] at hw ⊢
    rw [ite_eq_left hj,ite_eq_left hj]
    exact (h.root (hν.clean_tag _ _) hw hs).scale _
  rw [ite_eq_right hj,ite_eq_right hj]
  exact Book.empty _ _

end StanleyM3.Obstruction
end

-- === StanleyM3.Obstruction.Block ===
section
/-! Properties of a diagonal coefficient used by the two-degree argument.
The linear z term is supported away from P and U. -/
namespace StanleyM3.Obstruction
open Polynomial Finset
open scoped Polynomial.Bivariate
variable {w : Window} {c : ℕ → ℕ} {t m j : ℕ} {ν : Exp} {f : R} {β : ℚ}

/-- A diagonal coefficient with only one possible free z factor. -/
structure Block (w : Window) (f : R) : Prop where
  bound : MarkBound w 1 f
  noX : ∀ ν : Exp, f.coeff ν ≠ 0 → ν w.a = 0
  onlyLow : ∀ ν : Exp, clean w ν → f.coeff (ν + Finsupp.single (w.a-w.k) 1) ≠ 0 →
    bare w.k w.r ν ∧ orig ν ≤ w.k

theorem Block.root_value (h : Block w f) (hν : clean w ν) :
    (rootMap w f).coeff ν = C (f.coeff ν) +
      C (f.coeff (ν+Finsupp.single (w.a-w.k) 1)) * (X-1) := by
  have hx : pick w ν f 1 0 = 0 := by
    by_contra hn
    have he := h.noX (marked w ν 1 0) hn
    rw [marked_x hν] at he
    exact one_ne_zero he
  have hz : pick w ν f 1 1 = f.coeff (ν+Finsupp.single (w.a-w.k) 1) := by simp [pick,marked]
  rw [h.bound.value hν]
  simp [sum_range_succ,piece,term,hx,hz,pick_zero]

theorem Block.degree (h : Block w f) (hν : clean w ν) :
    ((rootMap w f).coeff ν).natDegree ≤ 1 := by
  rw [h.root_value hν]
  exact natDegree_add_le_of_degree_le (by simp)
    ((natDegree_C_mul_le _ _).trans (by rw [← C_1,natDegree_X_sub_C]))

theorem Block.linear (h : Block w f) (hν : clean w ν) :
    ((rootMap w f).coeff ν).coeff 1 = f.coeff (ν+Finsupp.single (w.a-w.k) 1) := by
  rw [h.root_value hν]
  rw [coeff_add,coeff_C,ite_eq_right (by decide),zero_add,coeff_C_mul,coeff_sub,
    coeff_X_one,coeff_one,ite_eq_right (by decide),sub_zero,mul_one]

theorem Block.point (h : Block w f) (hν : clean w ν) :
    ((rootMap w f).coeff ν).eval 1 = f.coeff ν := by
  rw [h.root_value hν]
  simp

theorem Block.root_ne (h : Block w f) (hf : f ≠ 0) : rootMap w f ≠ 0 := by
  obtain ⟨μ,hμ⟩ := MvPolynomial.ne_zero_iff.mp hf
  obtain ⟨ν,hν,he⟩ := tag_decompose w.diff μ
  have hv := h.bound μ hμ
  have hx := h.noX μ hμ
  have hn : clean w ν := hν
  intro hz
  rcases show μ (w.a-w.k) = 0 ∨ μ (w.a-w.k) = 1 by omega with hi|hi
  · have hu := h.point hn
    simp [hz] at hu
    rw [hx,hi,tag] at he
    simp only [Finsupp.single_zero,add_zero] at he
    exact hμ (he.symm ▸ hu.symm)
  have hu := h.linear hn
  simp [hz] at hu
  rw [hx,hi,tag,Finsupp.single_zero,add_zero] at he
  exact hμ (he.symm ▸ hu.symm)

theorem UnitCosts.gather_ne (hc : UnitCosts w c) (hf : HasCost c t f)
    (hβ : β ≠ 0) (he : rootMap w f ≠ 0) : gather w β f ≠ 0 := by
  obtain ⟨μ,hμ⟩ := MvPolynomial.ne_zero_iff.mp he
  obtain ⟨ν,hν,hv⟩ := tag_decompose w.kne μ
  let i := μ w.k
  let j := μ w.r
  have hn : (rootMap w f).coeff (tag w.k w.r ν i j) ≠ 0 := hv ▸ hμ
  have hm : Finsupp.weight c ν + (i+j) = t := by rw [← add_assoc]; exact hc.tag_weight hf hn
  have hfree := projectPair_clean_coeff w.diff hn
  unfold bare tag at hfree
  simp only [Finsupp.add_apply,Nat.add_eq_zero_iff] at hfree
  have hg : eligible w ν := ⟨⟨hfree.1.1.1,hfree.2.1.1⟩,hν⟩
  have hq : ((gather w β f).coeff ν).coeff j ≠ 0 := by
    rw [hc.channel_coeff hf hg hm,ite_eq_left (by omega),Nat.add_sub_cancel]
    exact mul_ne_zero (C_ne_zero.mpr (pow_ne_zero _ (inv_ne_zero hβ))) hn
  intro hz
  exact hq (by simp [hz])

theorem Block.fixed (h : Block w f) (hν : eligible w ν)
    {i j : ℕ} (hi : 0 < i+j) :
    (rootMap w f).coeff (tag w.k w.r ν i j) =
      C (f.coeff (tag w.k w.r ν i j)) := by
  rw [h.root_value (hν.clean_tag _ _)]
  have hh : f.coeff (tag w.k w.r ν i j + Finsupp.single (w.a-w.k) 1) = 0 := by
    by_contra hn
    have he := (h.onlyLow _ (hν.clean_tag i j) hn).1
    have h₁ := he.1
    have h₂ := he.2
    rw [tag_a w.kne hν.2] at h₁
    rw [tag_z w.kne hν.2] at h₂
    omega
  rw [hh,map_zero,zero_mul,add_zero]

/-- Specializing y=1 in the projected polynomial leaves its v coefficients
equal to the ordinary monomial coefficients times powers of β⁻¹. -/
def flat (w : Window) (β : ℚ) (ν : Exp) (f : R) :=
  ((gather w β f).coeff ν).map (evalRingHom (1:ℚ))

theorem Block.flat_coeff (h : Block w f) (hc : UnitCosts w c) (hf : HasCost c t f)
    (hν : eligible w ν) (hm : Finsupp.weight c ν + m = t) (β : ℚ) (j : ℕ) :
    (flat w β ν f).coeff j =
      if j ≤ m then β⁻¹^j * f.coeff (tag w.k w.r ν (m-j) j) else 0 := by
  rw [flat,coeff_map,hc.channel_coeff hf hν hm]
  split
  · rw [coe_evalRingHom,eval_mul,eval_C,h.point (hν.clean_tag _ _)]
  exact map_zero _

theorem Block.flat_bound (h : Block w f) (hc : UnitCosts w c) (hf : HasCost c t f)
    (hν : eligible w ν) (hm : Finsupp.weight c ν + m = t) (β : ℚ) :
    (flat w β ν f).natDegree ≤ m := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [h.flat_coeff hc hf hν hm,ite_eq_right hi.not_ge]

theorem Block.flat_positive (h : Block w f) (hc : UnitCosts w c) (hf : HasCost c t f)
    (hν : eligible w ν) (hm : Finsupp.weight c ν + m = t) (hp : 0 < m) (β : ℚ) :
    (gather w β f).coeff ν = (flat w β ν f).map C := by
  ext j
  rw [coeff_map,h.flat_coeff hc hf hν hm,hc.channel_coeff hf hν hm]
  split
  · rw [h.fixed hν (by omega),map_mul]
  rw [map_zero]

theorem UnitCosts.flat_zero (h : UnitCosts w c) (hf : HasCost c t f)
    (hν : eligible w ν) (hm : Finsupp.weight c ν = t) (β : ℚ) :
    (gather w β f).coeff ν = C ((rootMap w f).coeff ν) := by
  ext j
  rw [h.channel_coeff hf hν (m := 0) hm,coeff_C]
  cases j <;> simp [tag]

end StanleyM3.Obstruction
end

-- === StanleyM3.Obstruction.FormsAtRoot ===
section
/-! The forced linear and quadratic forms in the original ring. Their
images at P=1 and U=v/β are y+v and the polynomial g of the obstruction. -/
namespace StanleyM3.Obstruction
open Polynomial
open scoped Polynomial.Bivariate
variable {w : Window} {β : ℚ}

def line (w : Window) (β : ℚ) : R :=
  p w.k * (1 + p (w.a-w.k)) + MvPolynomial.C β * p w.r

def quadratic (w : Window) (β δ lam : ℚ) : R :=
  MvPolynomial.C δ * p w.k^2 + MvPolynomial.C lam * p w.k * (MvPolynomial.C β * p w.r) +
    MvPolynomial.C (((w.n+1:ℕ):ℚ)/2) * (MvPolynomial.C β * p w.r)^2

theorem rootMap_x (w : Window) :
    rootMap w (p w.a) = MvPolynomial.C (x₀ w.ε) := by
  rw [rootMap,projectPair_X,ite_eq_left rfl]

theorem rootMap_z (w : Window) :
    rootMap w (p (w.a-w.k)) = MvPolynomial.C (X-1) := by
  rw [rootMap,projectPair_X,ite_eq_right w.diff.symm,ite_eq_left rfl]

theorem rootMap_fixed (w : Window) {i : ℕ} (hi : i ≠ w.a) (hz : i ≠ w.a-w.k) :
    rootMap w (p i) = MvPolynomial.X i := by
  rw [rootMap,projectPair_X,ite_eq_right hi,ite_eq_right hz]

theorem rootMap_origin (w : Window) :
    rootMap w (-factor w w.ε) = rootMap w (p w.a) := by
  rw [rootMap_x,factor]
  cases w.ε <;> simp [x₀,rootMap_z]
  ring

theorem rootMap_subst (w : Window) (F : R) :
    rootMap w (subst w.a (-factor w w.ε) F) = rootMap w F := by
  have he : (rootMap w).comp (subst w.a (-factor w w.ε)) = rootMap w := by
    apply MvPolynomial.algHom_ext
    intro i
    change rootMap w (subst _ _ (p i)) = rootMap w (p i)
    by_cases hi : i = w.a
    · rw [hi,subst_at,rootMap_origin]
    rw [subst_ne _ hi]
  exact DFunLike.congr_fun he F

theorem gather_subst (w : Window) (β : ℚ) (F : R) :
    gather w β (subst w.a (-factor w w.ε) F) = gather w β F := by
  rw [gather_apply,gather_apply,rootMap_subst]

theorem gather_k (w : Window) (β : ℚ) : gather w β (p w.k) = 1 := by
  have := w.half
  rw [gather_apply,rootMap_fixed _ (by omega) (by omega),channel,projectPair_X,ite_eq_left rfl,
    map_one]

theorem gather_r (w : Window) (β : ℚ) :
    gather w β (p w.r) = MvPolynomial.C (C (C β⁻¹) * Y) := by
  have := w.ra
  rw [gather_apply,rootMap_fixed _ (by omega) (by omega),channel,projectPair_X,
    ite_eq_right w.kne.symm,ite_eq_left rfl]

theorem gather_rat (w : Window) (β a : ℚ) :
    gather w β (MvPolynomial.C a) = MvPolynomial.C (C (C a)) := by
  simp [gather_apply,rootMap,projectPair,channel]

theorem gather_z (w : Window) (β : ℚ) :
    gather w β (p (w.a-w.k)) = MvPolynomial.C (C (X-1)) := by
  rw [gather_apply,rootMap_z]
  simp [channel,projectPair]

theorem gather_beta (w : Window) (hβ : β ≠ 0) :
    gather w β (MvPolynomial.C β * p w.r) = MvPolynomial.C (Y : ℚ[X][Y]) := by
  rw [map_mul,gather_rat,gather_r,← map_mul,← mul_assoc,← map_mul,← map_mul,
    mul_inv_cancel₀ hβ,map_one,map_one,one_mul]

theorem gather_line (w : Window) (hβ : β ≠ 0) :
    gather w β (line w β) = MvPolynomial.C (Y + C X) := by
  rw [line,map_add,gather_beta _ hβ,map_mul,gather_k,one_mul,map_add,map_one,gather_z]
  simp only [map_sub,map_one,map_add]
  ring

theorem gather_quadratic (w : Window) (hβ : β ≠ 0) (δ lam : ℚ) :
    gather w β (quadratic w β δ lam) =
      MvPolynomial.C ((quad w.n δ lam).map C) := by
  rw [quadratic,map_add,map_add,map_mul,map_pow,gather_k,one_pow,mul_one,
    map_mul,gather_beta _ hβ,map_mul,gather_k,mul_one,map_mul,map_pow,gather_beta _ hβ]
  simp only [gather_rat,quad,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
    Polynomial.map_C,Polynomial.map_X,map_add,map_mul,map_pow]

theorem column_swap (P : ℚ[X]) (n j : ℕ) :
    (P.map C * (Y+C X)^n).coeff j = column P n j := by
  rw [column,slice,map_mul,Bivariate.swap_C,map_pow,map_add,Bivariate.swap_Y,
    Bivariate.swap_X,add_comm Y]

theorem lower_swap (J E : ℚ[X]) (n : ℕ) (δ lam : ℚ) (j : ℕ) :
    (E.map C * (Y+C X)^(n+1) - J.map C * (quad n δ lam).map C * (Y+C X)^n).coeff j =
      lower J E n δ lam j := by
  rw [coeff_sub,← Polynomial.map_mul,column_swap,column_swap,lower]

theorem end_column {P : ℚ[X]} {b n : ℕ} (hp : P.natDegree ≤ b) :
    (P.map C * (Y+C X)^n).coeff (b+n) = C (P.coeff b) := by
  rw [column_swap]
  have hd : (column P n (b+n)).natDegree ≤ 0 := column_diagonal hp le_rfl
  rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hd),column_coeff,Nat.sub_zero,
    coeff_mul_X_pow,Nat.choose_zero_right,Nat.cast_one,mul_one]

theorem quad_two (n : ℕ) (δ lam : ℚ) : (quad n δ lam).coeff 2 = ((n+1:ℕ):ℚ)/2 := by
  simp [quad]

end StanleyM3.Obstruction
end

-- === StanleyM3.Obstruction.ForcedData ===
section
/-! Passing from the forced identities in the original ring to the two
forms in K[v][y]. The fixed coefficient of D₁ has no z dependence,
because its cost is one higher than that of J. -/
namespace StanleyM3.Obstruction
open Polynomial Finset
open MvPolynomial (pderiv)
open scoped Polynomial.Bivariate

/-- The normalized leading diagonal, the next diagonal difference and
the identities at the root. All polynomials here live in the original ring. -/
structure Forced (w : Window) (c : ℕ → ℕ) (q : ℕ) (β δ lam : ℚ) (T J E : R) : Prop where
  signal : Signal w c (q + (w.n+2)) T
  beta : β ≠ 0
  nonzero : J ≠ 0
  first : Block w J
  second : Block w E
  grade : HasCost c q J
  next : HasCost c (q+1) E
  weights : ∀ ν : Exp, clean w ν → J.coeff ν ≠ 0 → 0 < orig ν ∧ orig ν < w.a
  value : subst w.a (-factor w w.ε) T = J * line w β ^ (w.n+2)
  deriv : subst w.a (-factor w w.ε) (pderiv w.a T) =
    E * line w β ^ (w.n+1) - J * quadratic w β δ lam * line w β ^ w.n

variable {w : Window} {c : ℕ → ℕ} {q j m : ℕ} {β δ lam : ℚ} {T J E : R} {ν : Exp}

theorem Forced.gather_value (h : Forced w c q β δ lam T J E) (ν : Exp) :
    (gather w β T).coeff ν = (gather w β J).coeff ν * (Y + C X)^(w.n+2) := by
  rw [← gather_subst w β T,h.value,map_mul,map_pow,gather_line w h.beta,← map_pow,
    mul_comm,MvPolynomial.coeff_C_mul,mul_comm]

theorem Forced.gather_deriv (h : Forced w c q β δ lam T J E) (ν : Exp) :
    (gather w β (pderiv w.a T)).coeff ν = (gather w β E).coeff ν * (Y+C X)^(w.n+1) -
      (gather w β J).coeff ν * (quad w.n δ lam).map C * (Y+C X)^w.n := by
  rw [← gather_subst w β (pderiv w.a T),h.deriv,map_sub,map_mul,map_mul,map_mul,
    map_pow,map_pow,gather_line w h.beta,gather_quadratic w h.beta,← map_pow,← map_pow,
    AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply]
  simp only [mul_comm (gather w β E),mul_comm (gather w β J),
    mul_comm (_ * gather w β J) (MvPolynomial.C _),MvPolynomial.coeff_C_mul]
  ring

theorem Forced.next_flat (h : Forced w c q β δ lam T J E)
    (hν : eligible w ν) (hm : Finsupp.weight c ν + m = q) :
    (gather w β E).coeff ν = (flat w β ν E).map C :=
  h.second.flat_positive h.signal.unit h.next hν (m := m+1) (by omega) (by omega) β

theorem Forced.mark_value (h : Forced w c q β δ lam T J E)
    (hν : eligible w ν) (hm : Finsupp.weight c ν = q) :
    ((gather w β T).coeff ν).coeff (w.n+2) = (rootMap w J).coeff ν := by
  rw [h.gather_value,h.signal.unit.flat_zero h.grade hν hm,coeff_C_mul,
    coeff_X_add_C_pow,Nat.sub_self,pow_zero,Nat.choose_self,Nat.cast_one,one_mul,mul_one]

theorem Forced.mark_deriv (h : Forced w c q β δ lam T J E)
    (hν : eligible w ν) (hm : Finsupp.weight c ν = q) :
    ((gather w β (pderiv w.a T)).coeff ν).coeff (w.n+2) =
      C ((flat w β ν E).coeff 1) -
        C (((w.n+1:ℕ):ℚ)/2) * (rootMap w J).coeff ν := by
  have hd : (flat w β ν E).natDegree ≤ 1 :=
    h.second.flat_bound h.signal.unit h.next hν (by omega) _
  rw [h.gather_deriv,h.next_flat hν (m := 0) hm,h.signal.unit.flat_zero h.grade hν hm,coeff_sub,
    mul_assoc (C _),coeff_C_mul]
  have h₁ := end_column (n := w.n+1) hd
  have h₂ := end_column (n := w.n) (quad_bound w.n δ lam)
  rw [show 1+(w.n+1) = w.n+2 by omega] at h₁
  rw [show 2+w.n = w.n+2 by omega] at h₂
  rw [h₁,h₂,quad_two,mul_comm]

theorem original_end (w : Window) (ν : Exp) (m : ℕ) :
    original w ν m m = orig ν + w.r*m := by
  rw [original,Nat.sub_mul]
  have := Nat.mul_le_mul_right m w.kr.le
  omega

theorem Forced.no_mark (h : Forced w c q β δ lam T J E) (hp : Packing w)
    (hν : eligible w ν) (hm : Finsupp.weight c ν = q) :
    J.coeff (ν + Finsupp.single (w.a-w.k) 1) = 0 := by
  by_contra hn
  have ht := (h.first.onlyLow ν hν.1 hn).2
  have hw : w.k*(w.n+2) < original w ν (w.n+2) (w.n+2) := by
    rw [original_end]
    have := Nat.mul_lt_mul_of_pos_right w.kr (show 0 < w.n+2 by omega)
    omega
  have hd := h.first.degree hν.1
  have hb := h.signal.book hν (m := w.n+2) (by omega) h.beta hw
    (by rw [h.mark_value hν hm]; omega)
  rw [h.mark_value hν hm] at hb
  have he := independent_of_mark hp hb (by rw [original_end]; omega) hd (h.mark_deriv hν hm)
  apply hn
  rw [← h.first.linear hν.1,he,coeff_C,ite_eq_right (by decide)]

theorem Forced.flat (h : Forced w c q β δ lam T J E) (hp : Packing w)
    (hν : eligible w ν) (hm : Finsupp.weight c ν + m = q) :
    (gather w β J).coeff ν = (Obstruction.flat w β ν J).map C := by
  rcases m.eq_zero_or_pos with rfl|hm'
  · rw [Obstruction.flat,h.signal.unit.flat_zero h.grade hν hm,h.first.root_value hν.1,
      h.no_mark hp hν hm,map_zero,zero_mul,add_zero,Polynomial.map_C,Polynomial.map_C,
      coe_evalRingHom,eval_C]
  exact h.first.flat_positive h.signal.unit h.grade hν hm hm' _

theorem original_add (w : Window) (ν : Exp) (m j n : ℕ) :
    original w ν (m+n) (j+n) = original w ν m j + w.r*n := by
  rw [original,original,Nat.mul_add,Nat.mul_add,Nat.sub_mul,Nat.sub_mul]
  have := Nat.mul_le_mul_right n w.kr.le
  omega

theorem Forced.limits (h : Forced w c q β δ lam T J E) (hν : eligible w ν)
    (hm : Finsupp.weight c ν + m = q) (hf : Obstruction.flat w β ν J ≠ 0) :
    0 < orig ν + w.k*m ∧ Band w (Obstruction.flat w β ν J) (original w ν (m+(w.n+2))) := by
  let b := (Obstruction.flat w β ν J).natDegree
  have hb : b ≤ m := h.first.flat_bound h.signal.unit h.grade hν hm _
  have he : (Obstruction.flat w β ν J).coeff b ≠ 0 := leadingCoeff_ne_zero.mpr hf
  rw [h.first.flat_coeff h.signal.unit h.grade hν hm,ite_eq_left hb] at he
  have hg := h.weights _ (hν.clean_tag (m-b) b) (right_ne_zero_of_mul he)
  rw [← original_tag w ν hb] at hg
  refine ⟨?_,original_step _ _ _,?_⟩
  · rcases m.eq_zero_or_pos with rfl|hm'
    · rw [Nat.eq_zero_of_le_zero hb,original,Nat.mul_zero,Nat.mul_zero,add_zero,add_zero] at hg
      simpa using hg.1
    exact Nat.add_pos_right _ (Nat.mul_pos w.pos hm')
  rw [original_add]
  exact Nat.add_lt_add_right hg.2 _

theorem Forced.books (h : Forced w c q β δ lam T J E) (hp : Packing w)
    (hν : eligible w ν) (hm : Finsupp.weight c ν + m = q)
    (hf : Obstruction.flat w β ν J ≠ 0) (j : ℕ) :
    Book w (original w ν (m+(w.n+2)) j) (upper (Obstruction.flat w β ν J) w.n j)
      (lower (Obstruction.flat w β ν J) (Obstruction.flat w β ν E) w.n δ lam j) := by
  have hw : w.k*(w.n+2) < original w ν (m+(w.n+2)) j := by
    rw [original,Nat.mul_add w.k m (w.n+2)]
    have := (h.limits hν hm hf).1
    omega
  have hs : ((gather w β T).coeff ν).coeff j = upper (Obstruction.flat w β ν J) w.n j := by
    rw [h.gather_value,h.flat hp hν hm,column_swap,upper]
  have hr := h.signal.book hν (by omega) h.beta hw (by rw [hs]; exact column_bound _ _ _)
  rw [hs,h.gather_deriv,h.next_flat hν hm,h.flat hp hν hm,lower_swap] at hr
  exact hr

/-- The two forced identities at the actual free-mark substitution are
incompatible with the original cut window. -/
theorem Forced.impossible (h : Forced w c q β δ lam T J E) (hp : Packing w) : False := by
  have hn := h.signal.unit.gather_ne h.grade h.beta (h.first.root_ne h.nonzero)
  obtain ⟨ν,hν⟩ := MvPolynomial.ne_zero_iff.mp hn
  have he := gather_eligible hν
  have hm := Nat.add_sub_of_le (h.signal.unit.weight_le h.grade hν)
  have hf : Obstruction.flat w β ν J ≠ 0 := by
    intro hz
    rw [h.flat hp he hm,hz,Polynomial.map_zero] at hν
    exact hν rfl
  exact forced_obstruction (h.limits he hm hf).2 hp hf (h.books hp he hm hf)

end StanleyM3.Obstruction
end

-- === StanleyM3.Obstruction.Candidates ===
section
/-! A hypothetical noncommon single-edge table, including the paired
enumeration obtained at the least and greatest varying indices. -/
namespace StanleyM3.Obstruction
open Polynomial Finset RTree
open M3 (Comparison Free tailQ cost part)
open HighCol (Paired Endpoints counts)
open scoped Classical

abbrev sc (u : ℚ) : R := MvPolynomial.C u

structure Candidates where
  a : ℕ
  m : ℕ
  s : ℕ
  c : ℕ
  k : ℕ
  r : ℕ
  l : Multiset RTree
  h : Multiset RTree
  u : Multiset RTree
  v : Multiset RTree
  x : Fin m → RTree
  y : Fin m → RTree
  cmp : Comparison a m s c l h u v
  limits : Endpoints a k r (l+h)
  paired : Paired k l h x y

namespace Candidates
variable (g : Candidates)

abbrev b : Fin g.m → ℚ := counts g.x g.k
abbrev leftLast : Fin g.m → ℚ := counts g.x g.r
abbrev rightLast : Fin g.m → ℚ := counts g.y g.r
abbrev z := g.a-g.k
abbrev n := g.m-3
abbrev B := g.l+g.h

theorem three : 3 ≤ g.m := g.cmp.three
theorem n_add : g.n+3 = g.m := Nat.sub_add_cancel g.three
theorem nk : 0 < g.k := g.limits.pos
theorem kr : g.k < g.r := g.limits.distinct
theorem rz : g.r < g.z := g.limits.last
theorem za : g.z < g.a := Nat.sub_lt g.cmp.pos g.nk
theorem half : 2*g.r < g.a := g.limits.half_last g.cmp
theorem khalf : 2*g.k < g.a := g.limits.half
theorem bound_k : (g.m-1)*g.k < g.a := g.paired.k_bound g.cmp.toPair
theorem b_inj : Function.Injective g.b := g.paired.counts_injective

theorem left (i : Fin g.m) : g.x i ∈ g.B := Multiset.mem_add.mpr (.inl (g.paired.mem_left i))
theorem right (i : Fin g.m) : g.y i ∈ g.B := Multiset.mem_add.mpr (.inr (g.paired.mem_right i))
theorem left_size (i : Fin g.m) : (g.x i).order = g.a := g.cmp.maximal _ (g.left i)
theorem right_size (i : Fin g.m) : (g.y i).order = g.a := g.cmp.maximal _ (g.right i)
theorem left_label (i : Fin g.m) : (Path.number (g.x i) g.k : ℚ) = g.b i := rfl
theorem right_label (i : Fin g.m) : (Path.number (g.y i) g.k : ℚ) = g.b i :=
  congrFun g.paired.counts_eq.symm i

/-- The three cost assignments used in the last-column and forced-term proofs. -/
def price (main outside large : ℕ) (i : ℕ) : ℕ :=
  if i = g.a ∨ i = g.z then 0 else
  if i = g.k ∨ i = g.r then main else if g.r < i then large else outside

def finalCost := g.price 1 3 3
def probeCost := g.price 4 8 3
def lastCost := g.price 1 3 1

theorem price_free {t l h : ℕ} (ht : 0 < t) (hl : 0 < l) (hh : 0 < h) :
    Free g.a g.k (g.price t l h) := by
  refine ⟨g.nk,g.khalf,by simp [price],by simp [price,z],?_⟩
  intro i hi hz
  unfold price z
  split_ifs <;> grind

theorem price_k (t l h : ℕ) : g.price t l h g.k = t := by
  have := g.kr
  have := g.rz
  have := g.za
  simp [price,show g.k ≠ g.a by omega,show g.k ≠ g.z by omega]

theorem price_r (t l h : ℕ) : g.price t l h g.r = t := by
  have := g.rz
  have := g.za
  simp [price,show g.r ≠ g.a by omega,show g.r ≠ g.z by omega]

theorem final_free : Free g.a g.k g.finalCost := g.price_free (by decide) (by decide) (by decide)
theorem probe_free : Free g.a g.k g.probeCost := g.price_free (by decide) (by decide) (by decide)
theorem last_free : Free g.a g.k g.lastCost := g.price_free (by decide) (by decide) (by decide)

structure Run (d : ℕ → ℕ) where
  t : ℕ
  eps : ℕ
  eta : ℕ
  book : M3.Book g.a g.m g.s g.k g.l g.h g.u g.v d t eps eta

theorem run {d : ℕ → ℕ} (hd : Free g.a g.k d) : Nonempty (g.Run d) := by
  obtain ⟨t,ε,η,h⟩ := g.cmp.book hd g.limits.complement
  exact ⟨⟨t,ε,η,h⟩⟩

end Candidates

namespace Candidates.Run
variable {g : Candidates} {d : ℕ → ℕ} (u : g.Run d)

def w : Window := window g.cmp u.book g.kr g.rz

abbrev output : R := part d u.t (M3.core g.l g.h)
def atRoot : R →ₐ[ℚ] R := subst g.a (-M3.origin g.a g.k u.eps)

theorem factor_eq : factor u.w u.w.ε = M3.origin g.a g.k u.eps :=
  factor_origin u.w u.book.eps

theorem signal (hk : d g.k = 1) (hr : d g.r = 1) : Signal u.w d u.t u.output :=
  Signal.of_book g.cmp u.book g.kr g.rz hk hr

theorem first_weight : u.w.n + 3 = g.m := g.n_add

theorem packing {A β : ℚ}
    (he : ∀ i, g.leftLast i = A + β * g.b i ∧ g.rightLast i = A + β * g.b i) :
    Packing u.w := by
  obtain ⟨_,ht,hi⟩ := g.limits.affine_bound g.paired g.cmp.toPair he
  have hm := g.three
  constructor
  · change g.r * (g.m-3+2) < g.a
    rwa [Nat.mul_comm,show g.m-3+2=g.m-1 by omega]
  intro hε
  change decide (u.eps ≠ 0) = true at hε
  change g.r * (g.m-3+2) < g.a-g.k
  rw [Nat.mul_comm,show g.m-3+2=g.m-1 by omega]
  apply hi
  intro i
  rw [u.book.counts _ (g.left i)]
  have := u.book.eps
  have := of_decide_eq_true hε
  omega

end Candidates.Run
end StanleyM3.Obstruction
end

-- === StanleyM3.Obstruction.CostAlgebra ===
section
/-! Detect a positive cost layer by its nonfree pderiv_zero derivatives.
This works even though both marked variables have cost zero. -/
namespace StanleyM3.Obstruction
open Polynomial Finset RTree
open M3 (cost part tailQ Free)
open MvPolynomial (pderiv)
variable {d : ℕ → ℕ} {s t i j : ℕ} {F G : R} {ν : Exp}

theorem HasCost.sub (hf : HasCost d t F) (hg : HasCost d t G) : HasCost d t (F-G) := by
  intro ν hν
  by_contra hh
  rw [AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,not_ne_iff.mp (mt (hf ν) hh),
    not_ne_iff.mp (mt (hg ν) hh),sub_self] at hν
  exact hν rfl

theorem HasCost.add (hf : HasCost d t F) (hg : HasCost d t G) : HasCost d t (F+G) := by
  intro ν hν
  by_contra hh
  rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,not_ne_iff.mp (mt (hf ν) hh),
    not_ne_iff.mp (mt (hg ν) hh),add_zero] at hν
  exact hν rfl

theorem HasCost.scale (hf : HasCost d t F) (a : ℚ) : HasCost d t (sc a * F) := by
  intro ν hν
  rw [MvPolynomial.coeff_C_mul] at hν
  exact hf _ (right_ne_zero_of_mul hν)

theorem HasCost.mul (hf : HasCost d s F) (hg : HasCost d t G) : HasCost d (s+t) (F*G) := by
  intro ν hn
  rw [MvPolynomial.coeff_mul] at hn
  obtain ⟨⟨a,b⟩,hab,hne⟩ := exists_ne_zero_of_sum_ne_zero hn
  rw [← show a+b=ν from mem_antidiagonal.mp hab,map_add,
    hf _ (left_ne_zero_of_mul hne),hg _ (right_ne_zero_of_mul hne)]

theorem cost_pure_var (d : ℕ → ℕ) (i : ℕ) : HasCost d (d i) (p i) := by
  intro ν hν
  rw [MvPolynomial.coeff_X] at hν
  split at hν
  · rename_i he
    rw [← he,Finsupp.weight_single,one_smul]
  exact (hν rfl).elim

theorem cost_one (d : ℕ → ℕ) : HasCost d 0 (1:R) := by
  intro ν hν
  simp [MvPolynomial.coeff_one] at hν
  rw [← hν,map_zero]

theorem no_var_coeff (hf : pderiv i F = 0) (hν : F.coeff ν ≠ 0) : ν i = 0 := by
  by_contra h
  exact M3.avoids hf ((MvPolynomial.mem_vars_iff_mem_support i).mpr
    ⟨ν,MvPolynomial.mem_support_iff.mpr hν,Finsupp.mem_support_iff.mpr h⟩)

theorem HasCost.zero (hf : HasCost d t F) (ht : 0 < t)
    (hd : ∀ i, 0 < d i → pderiv i F = 0) : F = 0 := by
  by_contra hne
  obtain ⟨ν,hν⟩ := MvPolynomial.ne_zero_iff.mp hne
  have h := hf ν hν
  have hh : Finsupp.weight d ν = 0 := by
    rw [Finsupp.weight_apply,Finsupp.sum]
    apply sum_eq_zero
    intro i hi
    have he : d i = 0 := Nat.eq_zero_of_not_pos fun e =>
      Finsupp.mem_support_iff.mp hi (no_var_coeff (hd i e) hν)
    rw [he,smul_zero]
  exact ht.ne (hh.symm.trans h)

theorem HasCost.eq (hf : HasCost d t F) (hg : HasCost d t G) (ht : 0 < t)
    (hd : ∀ i, 0 < d i → pderiv i F = pderiv i G) : F = G := by
  apply sub_eq_zero.mp
  apply (hf.sub hg).zero ht
  intro i hi
  rw [map_sub,hd i hi,sub_self]

theorem pd_part (d : ℕ → ℕ) (t : ℕ) (F : R) (i : ℕ) :
    pderiv i (part d t F) = if d i ≤ t then part d (t-d i) (pderiv i F) else 0 :=
  Pairing.cost_partial d F t i

theorem pd_part_zero (hd : t < d i) (F : R) : pderiv i (part d t F) = 0 := by
  rw [pd_part,ite_eq_right hd.not_ge]

theorem pd_part_eq (hd : d i = t) (F : R) :
    pderiv i (part d t F) = part d 0 (pderiv i F) := by
  rw [pd_part,hd,ite_eq_left le_rfl,Nat.sub_self]

theorem part_gap (hd : ∀ i, 0 < d i → t < d i) (ht : 0 < t) (F : R) :
    part d t F = 0 :=
  (cost_part d t F).zero ht (fun i hi => pd_part_zero (hd i hi) F)

theorem part_const_zero (d : ℕ → ℕ) (ht : 0 < t) (a : ℚ) : part d t (sc a) = 0 := by
  rw [part,cost,sc,MvPolynomial.aeval_C,algebraMap_apply,coeff_C,ite_eq_right ht.ne']

theorem part_extract (d : ℕ → ℕ) (t : ℕ) (F : R) (ν : Exp) (h : Finsupp.weight d ν = t) :
    (part d t F).coeff ν = F.coeff ν := by rw [part_coeff,ite_eq_left h]

theorem part_above (hd : X^t ∣ cost d F) (hi : i < t) : part d i F = 0 :=
  X_pow_dvd_iff.mp hd _ hi

theorem scalar_pd (i : ℕ) (c : ℚ) : pderiv i (sc c) = 0 := MvPolynomial.pderiv_C ..

end StanleyM3.Obstruction
end

-- === StanleyM3.Obstruction.LinearLayers ===
section
/-! First-order parts under the three assignments of costs. The other
linear terms are common and disappear in cross differences. -/
namespace StanleyM3.Obstruction
open Polynomial RTree
open M3 (part cost Free tailQ)
open MvPolynomial (pderiv pderiv_mul pderiv_X_of_ne pderiv_X_self pderiv_comm constantCoeff)
open StanleyM3.Path (number)

variable {g : Candidates} {d : ℕ → ℕ} {i j a k t : ℕ} {x y : RTree}

theorem tail_bound (hx : x.order = a) : (wt (tailQ x)).natDegree ≤ a := by
  rw [tailQ,hx,map_sub,wt_p]
  exact (natDegree_sub_le ..).trans
    (max_le ((bounds x).1.trans_eq hx) (natDegree_C_mul_X_pow_le ..))

theorem tail_no_x (hx : x.order = a) : pderiv a (tailQ x) = 0 := by
  rw [tailQ,hx,map_sub,M3.top_deriv hx,p,pderiv_X_self,sub_self]

theorem tail_pd (x : RTree) (i : ℕ) :
    constantCoeff (pderiv i (tailQ x)) = (number x i : ℚ) := by
  rw [Centroid.single_deriv,tailQ,Q_eq,AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,
    AddMonoidAlgebra.coeff_add,Finsupp.add_apply,Path.number_coeff,Centroid.coeff_U,
    MvPolynomial.coeff_single_X]
  simp [eq_comm]

theorem layer_k (hd : Free a k d) (hk : d k = t) (hx : x.order = a) :
    pderiv k (part d t (tailQ x)) = (number x k : R) +
      ((number x k : R) + number x (a-k)) * p (a-k) := by
  have hh := hd.half
  rw [pd_part_eq hk,hd.affine ((M3.pd_bound (tail_bound hx) _).trans (Nat.sub_le _ _))
    (by rw [pderiv_comm,tail_no_x hx,map_zero]),pderiv_comm,tail_pd,
    HighCol.mixed_on_tail hd.pos hh hx,map_add,map_natCast,map_natCast,map_add,
    map_natCast,map_natCast,map_natCast]

theorem layer_above (hd : Free a k d) (hc : d i = t) (hx : x.order = a) (hi : k < i) :
    pderiv i (part d t (tailQ x)) = (number x i : R) := by
  rw [pd_part_eq hc,hd.low ((M3.pd_bound (tail_bound hx) i).trans_lt
    (by have := hd.half; omega)),tail_pd,map_natCast]

def lin (g : Candidates) (x : RTree) : R :=
  (number x g.k : R) * (p g.k * (1+p g.z)) + (number x g.r : R) * p g.r

structure Direction (g : Candidates) (d : ℕ → ℕ) (t : ℕ) : Prop where
  free : Free g.a g.k d
  pos : 0 < t
  k : d g.k = t
  r : d g.r = t
  loc : ∀ i, d i = t → i = g.k ∨ g.r ≤ i
  gap : ∀ i, 0 < d i → d i < t → ∀ j, 0 < d j → t - d i < d j

theorem Direction.linear (h : Direction g d t) (x : RTree) : HasCost d t (lin g x) := by
  have hk : HasCost d t (p g.k) := h.k ▸ cost_pure_var d _
  have hr : HasCost d t (p g.r) := h.r ▸ cost_pure_var d _
  have hz : HasCost d 0 (p g.z) := h.free.z ▸ cost_pure_var d _
  have ha := hk.mul ((cost_one d).add hz)
  have hs (j : ℕ) : sc j = (j : R) := map_natCast _ _
  unfold lin
  rw [← hs,← hs]
  exact (ha.scale _).add (hr.scale _)

theorem Direction.linear_pd (h : Direction g d t) (x : RTree) (hi : 0 < d i) :
    pderiv i (lin g x) =
      (if i = g.k then (number x g.k : R) * (1+p g.z) else 0) +
      (if i = g.r then (number x g.r : R) else 0) := by
  have hz : g.z ≠ i := by intro e; subst i; exact hi.ne h.free.z.symm
  simp only [lin,map_add,pderiv_mul,p,pderiv_X_of_ne hz,show ∀ j : ℕ, pderiv i (j:R) = 0 by simp,
    MvPolynomial.pderiv_one,add_zero,mul_zero,zero_mul,zero_add]
  by_cases h₁ : i = g.k
  · subst i
    simp [g.kr.ne,g.kr.ne.symm]
  by_cases h₂ : i = g.r
  · subst i
    simp [g.kr.ne,g.kr.ne.symm]
  simp [h₁,h₂,Ne.symm h₁,Ne.symm h₂]

theorem Direction.difference (h : Direction g d t) (hx : x ∈ g.B) (hy : y ∈ g.B) :
    part d t (tailQ y) - part d t (tailQ x) = lin g y - lin g x := by
  apply (HasCost.sub (cost_part d t _) (cost_part d t _)).eq
    ((h.linear _).sub (h.linear _)) h.pos
  intro i hi
  rw [map_sub,map_sub,h.linear_pd _ hi,h.linear_pd _ hi]
  have ho := g.cmp.maximal x hx
  have hp := g.cmp.maximal y hy
  by_cases hik : i = g.k
  · subst i
    rw [layer_k h.free h.k hp,layer_k h.free h.k ho,ite_eq_left rfl,ite_eq_left rfl,
      ite_eq_right g.kr.ne,ite_eq_right g.kr.ne]
    have he : number y (g.a-g.k) = number x (g.a-g.k) := g.limits.complement y hy x hx
    rw [he]
    ring
  rw [ite_eq_right hik,ite_eq_right hik]
  by_cases hir : i = g.r
  · subst i
    rw [layer_above h.free h.r hp g.kr,layer_above h.free h.r ho g.kr]
    simp
  rw [ite_eq_right hir,ite_eq_right hir,add_zero,sub_self]
  rcases lt_trichotomy (d i) t with hh|hh|hh
  · rw [pd_part,pd_part,ite_eq_left hh.le,ite_eq_left hh.le,
      part_gap (h.gap i hi hh) (by omega),part_gap (h.gap i hi hh) (by omega),sub_self]
  · have hi' : g.r < i := lt_of_le_of_ne ((h.loc i hh).resolve_left hik) (Ne.symm hir)
    have he : number y i = number x i := g.limits.above i hi' y hy x hx
    rw [layer_above h.free hh hp (g.kr.trans hi'),layer_above h.free hh ho (g.kr.trans hi'),
      he,sub_self]
  rw [pd_part_zero hh,pd_part_zero hh,sub_self]

theorem Candidates.final_direction (g : Candidates) : Direction g g.finalCost 1 := by
  refine ⟨g.final_free,one_pos,g.price_k ..,g.price_r ..,?_,by intros; omega⟩
  intro i hi
  unfold finalCost Candidates.price at hi
  split_ifs at hi <;> omega

theorem Candidates.last_direction (g : Candidates) : Direction g g.lastCost 1 := by
  refine ⟨g.last_free,one_pos,g.price_k ..,g.price_r ..,?_,by intros; omega⟩
  intro i hi
  unfold lastCost Candidates.price at hi
  split_ifs at hi <;> omega

theorem Candidates.probe_gap (g : Candidates) (i : ℕ) (hi : 0 < g.probeCost i) :
    3 ≤ g.probeCost i := by
  unfold probeCost Candidates.price at *
  split_ifs at * <;> omega

theorem Candidates.probe_direction (g : Candidates) : Direction g g.probeCost 4 := by
  refine ⟨g.probe_free,by decide,g.price_k ..,g.price_r ..,?_,?_⟩
  · intro i hi
    unfold probeCost Candidates.price at hi
    split_ifs at hi <;> omega
  intro i hi _ j hj
  have := g.probe_gap i hi
  have := g.probe_gap j hj
  omega

theorem Candidates.probe_small (g : Candidates) (ht : 0 < t) (ht' : t < 3) (F : R) :
    part g.probeCost t F = 0 :=
  part_gap (fun i hi => ht'.trans_le (g.probe_gap i hi)) ht F

theorem Candidates.probe_three (g : Candidates) (hx : x ∈ g.B) (hy : y ∈ g.B) :
    part g.probeCost 3 (tailQ y) = part g.probeCost 3 (tailQ x) := by
  apply (cost_part g.probeCost 3 _).eq (cost_part _ _ _) (by decide)
  intro i hi
  rcases (g.probe_gap i hi).eq_or_lt with he|he
  · have hi' : g.r < i := by
      unfold probeCost Candidates.price at he
      split_ifs at he <;> omega
    have hv : number y i = number x i := g.limits.above i hi' y hy x hx
    rw [layer_above g.probe_free he.symm (g.cmp.maximal _ hy) (g.kr.trans hi'),
      layer_above g.probe_free he.symm (g.cmp.maximal _ hx) (g.kr.trans hi'),hv]
  rw [pd_part_zero he,pd_part_zero he]

theorem Candidates.probe_five (g : Candidates) (F : R) : part g.probeCost 5 F = 0 := by
  apply (cost_part g.probeCost 5 _).zero (by decide)
  intro i hi
  rw [pd_part]
  split
  · apply g.probe_small
    · unfold probeCost Candidates.price at *
      split_ifs at * <;> omega
    have := g.probe_gap i hi
    omega
  rfl

end StanleyM3.Obstruction
end

-- === StanleyM3.Obstruction.QuadraticLayers ===
section
/-! The quadratic rows do not involve either free mark. Mixed pderiv_zero
derivatives extract their actual two-cut coefficients. -/
namespace StanleyM3.Obstruction
open Polynomial RTree
open M3 (part cost Free tailQ)
open MvPolynomial (pderiv pderiv_mul pderiv_X_of_ne pderiv_X_self pderiv_comm)
variable {g : Candidates} {d : ℕ → ℕ} {i j a k t : ℕ} {x : RTree}

def row (d : ℕ → ℕ) (t : ℕ) (x : RTree) : R := part d t (tailQ x)

theorem row_no_x (d : ℕ → ℕ) (t : ℕ) (hx : x.order = a) :
    pderiv a (row d t x) = 0 := by
  rw [row,pd_part,tail_no_x hx]
  simp [part]

theorem mixed_high (hx : x.order = a) (hk : k < a) (hi : k < i) :
    pderiv i (pderiv (a-k) (tailQ x)) = 0 :=
  Connected.pderiv_of_degree ((M3.pd_bound (tail_bound hx) (a-k)).trans_lt (by omega))

theorem row_no_z (hd : Free a k d) (ht : d k < t) (hl : ∀ i < k, t < d i)
    (hx : x.order = a) : pderiv (a-k) (row d t x) = 0 := by
  apply ((cost_part d t (tailQ x)).derivative hd.z).zero (by omega)
  intro i hi
  rw [pd_part,hd.z,ite_eq_left (Nat.zero_le _),Nat.sub_zero]
  rcases lt_trichotomy i k with h|rfl|h
  · exact pd_part_zero (hl _ h) _
  · rw [pd_part,ite_eq_left ht.le,HighCol.mixed_on_tail hd.pos hd.half hx]
    have he (u v : ℕ) : (u:R) + v = sc ((u:ℚ)+v) := by simp [sc]
    rw [he,part_const_zero _ (by omega)]
  rw [pd_part,mixed_high hx (by have := hd.half; omega) h]
  simp [part]

theorem Candidates.no_z_final (hx : x.order = g.a) :
    pderiv g.z (row g.finalCost 2 x) = 0 := by
  apply row_no_z g.final_free (by rw [Candidates.finalCost,g.price_k]; decide) _ hx
  intro i hi
  have := g.kr
  have := g.rz
  have := g.za
  unfold finalCost Candidates.price
  split_ifs <;> omega

theorem Candidates.no_z_last (hx : x.order = g.a) :
    pderiv g.z (row g.lastCost 2 x) = 0 := by
  apply row_no_z g.last_free (by rw [Candidates.lastCost,g.price_k]; decide) _ hx
  intro i hi
  have := g.kr
  have := g.rz
  have := g.za
  unfold lastCost Candidates.price
  split_ifs <;> omega

theorem Candidates.no_z_probe (ht : t = 6 ∨ t = 7) (hx : x.order = g.a) :
    pderiv g.z (row g.probeCost t x) = 0 := by
  apply row_no_z g.probe_free (by rw [Candidates.probeCost,g.price_k]; omega) _ hx
  intro i hi
  have := g.kr
  have := g.rz
  have := g.za
  unfold probeCost Candidates.price
  split_ifs <;> omega

theorem row_second (hd : Free a k d) (hx : x.order = a) (he : d i + d j = t)
    (hi : i ≠ a) (hij : k < i+j) :
    pderiv j (pderiv i (row d t x)) = sc (Path.second x.Q i j) := by
  have h₀ : pderiv i (tailQ x) = pderiv i x.Q := by
    rw [tailQ,hx,map_sub,p,pderiv_X_of_ne (Ne.symm hi),sub_zero]
  have hh := hd.half
  rw [row,pd_part,ite_eq_left (by omega),h₀,pd_part_eq (show d j = t-d i by omega),
    hd.low ((M3.pd_bound (M3.pd_bound ((bounds x).1.trans_eq hx) i) j).trans_lt (by omega))]
  rfl

theorem row_pair (hd : Free a k d) (hx : x.order = a) (he : d i + d j = t)
    (hi : i ≠ a) (hij : k < i+j) (hne : i ≠ j) :
    pderiv j (pderiv i (row d t x)) = sc (Path.quadratic x i j) := by
  rw [row_second hd hx he hi hij,Path.second_coeff,ite_eq_right hne,mul_one,Path.quadratic]

theorem row_coeff_pair (d : ℕ → ℕ) (hx : x.order = a) (he : d i + d j = t)
    (hi : i ≠ a) :
    (row d t x).coeff (Finsupp.single i 1 + Finsupp.single j 1) = Path.quadratic x i j := by
  rw [row,part_extract _ _ _ _ (by rw [map_add,Finsupp.weight_single,
    Finsupp.weight_single,one_smul,one_smul,he]),tailQ,hx,AddMonoidAlgebra.coeff_sub,
    Finsupp.sub_apply,MvPolynomial.coeff_X,ite_eq_right,sub_zero]
  · rfl
  intro h
  have h₁ := congrArg (fun f : Exp => f i) h
  simp only [Finsupp.single_eq_of_ne hi,Finsupp.add_apply,Finsupp.single_eq_same] at h₁
  omega

variable {F : R}

theorem HasCost.pd (hf : HasCost d t F) (i : ℕ) :
    HasCost d (t-d i) (pderiv i F) := by
  intro ν hv
  rw [MvPolynomial.coeff_pderiv] at hv
  have he := hf _ (left_ne_zero_of_mul hv)
  rw [map_add,Finsupp.weight_single,one_smul] at he
  omega

theorem HasCost.pd_zero (hf : HasCost d t F) (hi : t < d i) : pderiv i F = 0 := by
  by_contra hh
  obtain ⟨ν,hv⟩ := MvPolynomial.ne_zero_iff.mp hh
  rw [MvPolynomial.coeff_pderiv] at hv
  have he := hf _ (left_ne_zero_of_mul hv)
  rw [map_add,Finsupp.weight_single,one_smul] at he
  omega

theorem Candidates.final_loc {i : ℕ} (hi : 0 < g.finalCost i) (hi' : g.finalCost i ≤ 2) :
    i = g.k ∨ i = g.r := by
  unfold finalCost Candidates.price at *
  split_ifs at * <;> omega

theorem final_zero {F : R} (hf : HasCost g.finalCost 2 F)
    (hk : pderiv g.k (pderiv g.k F) = 0)
    (hr : pderiv g.r (pderiv g.r F) = 0)
    (hkr : pderiv g.r (pderiv g.k F) = 0) : F = 0 := by
  apply hf.zero (by decide)
  intro i hi
  by_cases h : g.finalCost i ≤ 2
  · have hi' := Candidates.final_loc hi h
    have h₁ : g.finalCost i = 1 := hi'.elim (fun h => h ▸ g.final_direction.k)
      (fun h => h ▸ g.final_direction.r)
    apply (hf.pd i).zero (by omega)
    intro j hj
    by_cases hh : g.finalCost j ≤ 2
    · rcases hi' with rfl|rfl <;> rcases Candidates.final_loc hj hh with rfl|rfl
      · exact hk
      · exact hkr
      · rw [pderiv_comm]; exact hkr
      exact hr
    exact (hf.pd i).pd_zero (by omega)
  exact hf.pd_zero (by omega)

def quadraticRow (g : Candidates) (x : RTree) : R :=
  sc (Path.quadratic x g.k g.k) * p g.k^2 +
  sc (Path.quadratic x g.k g.r) * (p g.k * p g.r) + sc (Path.quadratic x g.r g.r) * p g.r^2

theorem Candidates.quad_grade (g : Candidates) (x : RTree) :
    HasCost g.finalCost 2 (quadraticRow g x) := by
  have hk : HasCost g.finalCost 1 (p g.k) := g.final_direction.k ▸ cost_pure_var _ _
  have hr : HasCost g.finalCost 1 (p g.r) := g.final_direction.r ▸ cost_pure_var _ _
  rw [quadraticRow,sq,sq]
  exact (((hk.mul hk).scale _).add ((hk.mul hr).scale _)).add ((hr.mul hr).scale _)

theorem final_quad (hx : x.order = g.a) : row g.finalCost 2 x = quadraticRow g x := by
  have hk := g.final_direction.k
  have hr := g.final_direction.r
  have hp := g.nk
  have hkr := g.kr
  have ha := g.half
  have e₁ := row_second g.final_free hx (i := g.k) (j := g.k) (t := 2)
    (by omega) (by omega) (by omega)
  have e₂ := row_second g.final_free hx (i := g.r) (j := g.r) (t := 2)
    (by omega) (by omega) (by omega)
  have e₃ := row_pair g.final_free hx (i := g.k) (j := g.r) (t := 2)
    (by omega) (by omega) (by omega) (by omega)
  rw [Path.second_coeff,ite_eq_left rfl] at e₁ e₂
  unfold row at e₁ e₂ e₃
  apply sub_eq_zero.mp
  apply final_zero ((cost_part _ _ _).sub (g.quad_grade x))
  all_goals
    simp only [map_sub,e₁,e₂,e₃,quadraticRow,sq,pderiv_mul,map_add,scalar_pd,
      zero_mul,zero_add,p,pderiv_X_self,pderiv_X_of_ne g.kr.ne,
      pderiv_X_of_ne g.kr.ne.symm,mul_zero,mul_one,one_mul,add_zero]
    simp [Path.quadratic,sc,map_ofNat,one_add_one_eq_two]

end StanleyM3.Obstruction
end

-- === StanleyM3.Obstruction.Descent ===
section
/-! A common descending induction for the two uses of the nesting
identity. A linear condition holds on the means in the auxiliary
cost argument and on the weighted differences in the last-column argument. -/
namespace StanleyM3.Obstruction
open RTree
open StanleyM3.Path (number nested)
variable {g : Candidates}

def Candidates.first (g : Candidates) : Fin g.m := ⟨0,by have := g.three; omega⟩
def Candidates.second (g : Candidates) : Fin g.m := ⟨1,by have := g.three; omega⟩

theorem Candidates.distinct (g : Candidates) : g.b g.first ≠ g.b g.second :=
  g.b_inj.ne (by intro h; have := congrArg Fin.val h; exact Nat.zero_ne_one this)

abbrev countsAt (v : ℕ) (x : RTree) : ℚ := number x v
abbrev pairAt (v w : ℕ) (x : RTree) : ℚ := Path.quadratic x v w
abbrev nestsAt (v w : ℕ) (x : RTree) : ℚ := nested x v w

structure Rule (g : Candidates) (P : (RTree → ℚ) → Prop) : Prop where
  cong : ∀ {f h}, P f → (∀ x ∈ g.B, f x = h x) → P h
  const : ∀ c, P (fun _ => c)
  last : P (countsAt g.r)
  add : ∀ {f h}, P f → P h → P (fun x => f x + h x)
  sub : ∀ {f h}, P f → P h → P (fun x => f x - h x)
  scale : ∀ c, ∀ {f}, P f → P (fun x => c * f x)
  pair : ∀ v w, g.r ≤ w → w < v → v+w < g.a → P (pairAt v w)

namespace Rule
variable {P : (RTree → ℚ) → Prop} (h : Rule g P) {v w : ℕ}
include h

theorem count (hw : g.r ≤ w) : P (countsAt w) := by
  rcases hw.eq_or_lt with rfl|hw
  · exact h.last
  apply h.cong (h.const (countsAt w (g.x g.first)))
  intro x hx
  exact_mod_cast (g.limits.above w hw _ (g.left g.first) x hx)

theorem product (hw : g.r ≤ w) (hv : w < v) :
    P (fun x => countsAt v x * countsAt w x) := by
  apply h.cong (h.scale (countsAt v (g.x g.first)) (h.count hw))
  intro x hx
  have he : number (g.x g.first) v = number x v := g.limits.above v (hw.trans_lt hv) _ (g.left g.first) x hx
  simp only [countsAt,he]

theorem nests_aux (n : ℕ) (hw : g.r ≤ w) (hv : w < v) (hn : g.a ≤ v+n) :
    P (nestsAt v w) := by
  have hp := g.nk
  have hk := g.kr
  have hh (v w : ℕ) (hw : g.r ≤ w) (hv : w < v) (he : g.a ≤ v+w) : P (nestsAt v w) := by
    refine h.cong (h.product hw hv) fun x hx => ?_
    rw [nestsAt,Path.forced_nesting (by omega) hv (by rw [g.cmp.maximal _ hx]; exact he),
      Nat.cast_mul]
  induction n generalizing v w with
  | zero => exact hh v w hw hv (by omega)
  | succ n ih =>
    by_cases he : g.a ≤ v+w
    · exact hh v w hw hv he
    have h₁ := h.product hw hv
    have h₂ := ih (v := v+w) (w := v) (by omega) (by omega) (by omega)
    have h₃ := ih (v := v+w) (w := w) hw (by omega) (by omega)
    refine h.cong (h.sub (h.add (h.add h₁ h₂) h₃) (h.pair v w hw hv (by omega))) ?_
    intro x hx
    rw [pairAt,Path.nest (by omega) hv (by rw [g.cmp.maximal _ hx]; omega)]
    unfold countsAt nestsAt
    ring

theorem diagonal : P (fun x => 2*pairAt g.r g.r x - countsAt g.r x ^ 2) := by
  have hp := g.nk
  have hk := g.kr
  have hh := h.nests_aux g.a (v := 2*g.r) (w := g.r) le_rfl (by omega) (by omega)
  refine h.cong (h.sub (h.scale 2 hh) h.last) ?_
  intro x hx
  rw [pairAt,Path.nest_diagonal (by omega) (by rw [g.cmp.maximal _ hx]; exact g.half),
    Nat.cast_choose_two]
  unfold countsAt nestsAt
  ring

end Rule
end StanleyM3.Obstruction
end

-- === StanleyM3.Obstruction.Diagonal ===
section
/-! Paired diagonal differences have no x, are at most linear in z,
and their z terms have no P or U. The estimates apply at every cost. -/
namespace StanleyM3.Obstruction
open Polynomial Finset RTree
open M3 (tailQ cost part)
open MvPolynomial (pderiv pderiv_mul)
variable {g : Candidates} {d : ℕ → ℕ} {t k : ℕ} {w : Window} {ν : Exp}
variable {F G : R} {a : ℚ} {i : Fin g.m}

theorem Block.sub (hF : Block w F) (hG : Block w G) : Block w (F-G) := by
  have hor (μ : Exp) (he : (F-G).coeff μ ≠ 0) : F.coeff μ ≠ 0 ∨ G.coeff μ ≠ 0 := by
    by_contra! hn
    rw [AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,hn.1,hn.2,sub_zero] at he
    exact he rfl
  refine ⟨hF.bound.sub hG.bound,?_,?_⟩
  · exact fun μ he => (hor μ he).elim (hF.noX _) (hG.noX _)
  exact fun μ hm he => (hor _ he).elim (hF.onlyLow μ hm) (hG.onlyLow μ hm)

theorem Block.scale (hF : Block w F) (a : ℚ) : Block w (sc a * F) := by
  have hh (μ : Exp) (he : (sc a*F).coeff μ ≠ 0) : F.coeff μ ≠ 0 := by
    rw [MvPolynomial.coeff_C_mul] at he
    exact right_ne_zero_of_mul he
  exact ⟨fun μ h => hF.bound _ (hh μ h),fun μ h => hF.noX _ (hh μ h),
    fun μ hm h => hF.onlyLow μ hm (hh _ h)⟩

theorem block_of_derivatives (hf : (wt F).natDegree ≤ w.a) (hx : pderiv w.a F = 0)
    (hk : pderiv w.k (pderiv (w.a-w.k) F) = 0)
    (hr : pderiv w.r (pderiv (w.a-w.k) F) = 0) : Block w F := by
  refine ⟨markBound_single hf,fun _ => no_var_coeff hx,?_⟩
  intro μ hm he
  have hh : (pderiv (w.a-w.k) F).coeff μ ≠ 0 := by
    rw [MvPolynomial.coeff_pderiv,hm.2,Nat.cast_zero,zero_add,mul_one]
    exact he
  have hu := coeff_weight_le hf he
  rw [map_add,orig_single,Nat.mul_one] at hu
  exact ⟨⟨no_var_coeff hk hh,no_var_coeff hr hh⟩,by have := w.half; omega⟩

def diag (g : Candidates) (d : ℕ → ℕ) (i : Fin g.m) (t : ℕ) : R :=
  row d t (g.y i) - row d t (g.x i)

theorem diag_part (g : Candidates) (d : ℕ → ℕ) (i : Fin g.m) (t : ℕ) :
    diag g d i t = part d t (tailQ (g.y i)-tailQ (g.x i)) := (M3.subcost _ _ _).symm

theorem diag_grade (g : Candidates) (d : ℕ → ℕ) (i : Fin g.m) (t : ℕ) :
    HasCost d t (diag g d i t) := by rw [diag_part]; exact cost_part _ _ _

theorem diag_bound (g : Candidates) (d : ℕ → ℕ) (i : Fin g.m) (t : ℕ) :
    (wt (diag g d i t)).natDegree ≤ g.a := by
  rw [diag_part]
  apply M3.part_upper
  rw [map_sub]
  exact (natDegree_sub_le ..).trans (max_le (tail_bound (g.right_size i)) (tail_bound (g.left_size i)))

theorem diag_mixed (g : Candidates) (d : ℕ → ℕ) (i : Fin g.m) (t : ℕ) :
    pderiv g.k (pderiv g.z (diag g d i t)) = 0 := by
  have hk : Path.number (g.y i) g.k = Path.number (g.x i) g.k := g.paired.same i
  have hz : Path.number (g.y i) (g.a-g.k) = Path.number (g.x i) (g.a-g.k) :=
    g.limits.complement _ (g.right i) _ (g.left i)
  rw [diag_part,pd_part]
  split
  · rw [pd_part,map_sub,map_sub,HighCol.mixed_on_tail g.nk g.khalf (g.right_size i),
      HighCol.mixed_on_tail g.nk g.khalf (g.left_size i),hk,hz,sub_self]
    simp [part]
  exact map_zero _

theorem diag_above (g : Candidates) (d : ℕ → ℕ) (i : Fin g.m) (t : ℕ) :
    pderiv g.r (pderiv g.z (diag g d i t)) = 0 := by
  have hk := g.khalf
  rw [diag_part,pd_part]
  split
  · rw [pd_part,map_sub,map_sub,mixed_high (g.right_size i) (by omega) g.kr,
      mixed_high (g.left_size i) (by omega) g.kr,sub_zero]
    simp [part]
  exact map_zero _

theorem diag_block (u : g.Run d) (i : Fin g.m) (t : ℕ) :
    Block u.w (diag g d i t) := by
  refine block_of_derivatives (diag_bound g d i t) ?_ (diag_mixed g d i t) (diag_above g d i t)
  change pderiv g.a _ = _
  rw [diag,map_sub,row_no_x _ _ (g.right_size i),row_no_x _ _ (g.left_size i),sub_zero]

theorem diag_pos (he : (diag g d i t).coeff ν ≠ 0) : 0 < orig ν := by
  apply Nat.pos_of_ne_zero
  intro hz
  have h₀ : layer (diag g d i t) 0 = 0 := by
    rw [diag_part,part, (M3.cost_graded d).comm]
    have hh : layer (tailQ (g.y i) - tailQ (g.x i)) 0 = 0 := by
      have h₁ := g.left_size i
      have h₂ := g.right_size i
      rw [Path.layer_sub,M3.tail_prefix h₂ _ g.cmp.pos,M3.tail_prefix h₁ _ g.cmp.pos,P_zero,P_zero,sub_self]
    rw [hh,map_zero,coeff_zero]
  have hv := layer_coeff (diag g d i t) 0 ν
  rw [h₀,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply,ite_eq_left hz] at hv
  exact he hv.symm

theorem complete_at_first (w : Window) (hd : M3.Free w.a w.k d)
    (hν : clean w ν) (F : R)
    (hf : ∀ i < w.a, ∀ j < t, part d j (layer F i) = 0) :
    (part d t (complete w.a F)).coeff ν = 0 := by
  rw [complete,part,map_sum,finsetSum_coeff,MvPolynomial.coeff_sum]
  refine sum_eq_zero fun i hi => ?_
  have hi' := mem_range.mp hi
  rw [mul_comm,Pairing.cost_mul_p]
  split
  · rename_i h
    by_cases hx : w.a-i = w.a
    · rw [hx,MvPolynomial.coeff_mul_X',ite_eq_right (by simp [Finsupp.mem_support_iff,hν.1])]
    by_cases hz : w.a-i = w.a-w.k
    · rw [hz,MvPolynomial.coeff_mul_X',ite_eq_right (by simp [Finsupp.mem_support_iff,hν.2])]
    have he := hd.other _ hx hz
    have hz' := hf i hi' (t-d (w.a-i)) (by omega)
    rw [part] at hz'
    rw [hz',zero_mul]
    rfl
  rfl

theorem diag_before (g : Candidates) (i : Fin g.m) {s : ℕ} (hs : s < g.a) :
    layer ((g.y i).P-(g.x i).P) s = layer (tailQ (g.y i)-tailQ (g.x i)) s := by
  rw [Path.layer_sub,Path.layer_sub,M3.tail_prefix (g.right_size i) _ hs,
    M3.tail_prefix (g.left_size i) _ hs]

theorem diag_last (g : Candidates) (i : Fin g.m) :
    layer (tailQ (g.y i)-tailQ (g.x i)) g.a = complete g.a ((g.y i).P-(g.x i).P) := by
  have hy := Connected.layer_Q_top (g.y i)
  have hx := Connected.layer_Q_top (g.x i)
  rw [U,g.right_size] at hy
  rw [U,g.left_size] at hx
  rw [tailQ,tailQ,g.right_size,g.left_size,sub_sub_sub_cancel_right,
    Path.layer_sub,hy,hx]
  simp only [complete,Path.layer_sub,mul_sub,sum_sub_distrib]

/-- A top-weight term without either free variable would have to complete
a lower-cost term in the omitted difference. -/
theorem diag_lt (u : g.Run d) (hν : clean u.w ν) (he : (diag g d i t).coeff ν ≠ 0)
    (h₀ : ∀ j < t, diag g d i j = 0) : orig ν < g.a := by
  refine lt_of_le_of_ne (coeff_weight_le (diag_bound ..) he) ?_
  intro heq
  have hh := layer_coeff (diag g d i t) g.a ν
  rw [ite_eq_left heq,diag_part,part,(M3.cost_graded d).comm,diag_last] at hh
  have hz : (part d t (complete g.a ((g.y i).P-(g.x i).P))).coeff ν = 0 := by
    refine complete_at_first u.w u.book.free hν _ ?_
    intro a ha j hj
    rw [diag_before g i ha,part,← (M3.cost_graded d).comm]
    have he' := h₀ j hj
    rw [diag_part,part] at he'
    rw [he']
    simp [layer]
  rw [diag_part] at he
  exact he (hh.symm.trans hz)

end StanleyM3.Obstruction
end

-- === StanleyM3.Obstruction.Jets ===
section
/-! Finite-order product expansions in the cost variable. -/
namespace StanleyM3.Obstruction
open Polynomial Finset

variable {A : Type} [CommRing A] {ι : Type} [DecidableEq ι]
variable {F G : A[X]} {n e j : ℕ} {u : ι → A[X]} {s : Finset ι} {L : A}

def skipCost (n : ℕ) (F : A[X]) : A[X] := divX^[n] F

theorem skipCost_coeff (n j : ℕ) (F : A[X]) : (skipCost n F).coeff j = F.coeff (n+j) := by
  induction n generalizing j with
  | zero => simp [skipCost]
  | succ n ih =>
    rw [skipCost,Function.iterate_succ_apply',coeff_divX,← skipCost,ih,show n+(j+1) = n+1+j by omega]

theorem skipCost_restore (hf : X^n ∣ F) : X^n * skipCost n F = F := by
  obtain ⟨G,rfl⟩ := hf
  congr 1
  ext j
  rw [skipCost_coeff,Nat.add_comm n j,coeff_X_pow_mul]

theorem mul_0 (F G : A[X]) :
    (F*G).coeff 0 = F.coeff 0 * G.coeff 0 := by
  simp only [coeff_zero_eq_eval_zero,eval_mul]

theorem mul_1 (F G : A[X]) :
    (F*G).coeff 1 = F.coeff 0 * G.coeff 1 + F.coeff 1 * G.coeff 0 := by
  rw [coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => F.coeff i * G.coeff j)]
  simp [sum_range_succ]

theorem mul_2 (F G : A[X]) :
    (F*G).coeff 2 = F.coeff 0 * G.coeff 2 + F.coeff 1 * G.coeff 1 +
      F.coeff 2 * G.coeff 0 := by
  rw [coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => F.coeff i * G.coeff j)]
  simp [sum_range_succ]

theorem mul_3 (F G : A[X]) :
    (F*G).coeff 3 = F.coeff 0 * G.coeff 3 + F.coeff 1 * G.coeff 2 +
      F.coeff 2 * G.coeff 1 + F.coeff 3 * G.coeff 0 := by
  rw [coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => F.coeff i * G.coeff j)]
  simp [sum_range_succ]

omit [DecidableEq ι] in
theorem product_0 (s : Finset ι) (u : ι → A[X]) :
    (∏ i ∈ s, u i).coeff 0 = ∏ i ∈ s, (u i).coeff 0 := by
  simp only [coeff_zero_eq_eval_zero,eval_prod]

theorem product_1 (s : Finset ι) (u : ι → A[X]) :
    (∏ i ∈ s, u i).coeff 1 =
      ∑ i ∈ s, (u i).coeff 1 * ∏ j ∈ s.erase i, (u j).coeff 0 := by
  induction s using Finset.induction_on with
  | empty => simp [Polynomial.coeff_one]
  | @insert i s hi ih =>
    rw [prod_insert hi,mul_1,ih,product_0,sum_insert hi,erase_insert hi,add_comm,mul_sum]
    congr 1
    apply sum_congr rfl
    intro j hj
    have he : j ≠ i := by rintro rfl; contradiction
    rw [erase_insert_of_ne he.symm,prod_insert (by simp [hi])]
    ring

theorem product_gap (hg : ∀ i ∈ s, (u i).coeff 1 = 0) :
    (∏ i ∈ s, u i).coeff 1 = 0 := by
  rw [product_1]
  exact sum_eq_zero fun i hi => by rw [hg i hi,zero_mul]

theorem product_next (hh : 0 < j) (hj : j = 1 ∨ j ≤ 3 ∧ ∀ i ∈ s, (u i).coeff 1 = 0)
    (hz : ∀ i ∈ s, (u i).coeff 0 = L) :
    (∏ i ∈ s, u i).coeff j = L^(s.card-1) * ∑ i ∈ s, (u i).coeff j := by
  induction s using Finset.induction_on with
  | empty => simp [coeff_one,hh.ne']
  | @insert i s hi ih =>
    have hj' : j = 1 ∨ j ≤ 3 ∧ ∀ t ∈ s, (u t).coeff 1 = 0 :=
      hj.imp_right fun h => ⟨h.1,fun t ht => h.2 _ (mem_insert_of_mem ht)⟩
    have hz' (t) (ht : t ∈ s) := hz t (mem_insert_of_mem ht)
    have h₀ : (∏ t ∈ s, u t).coeff 0 = L^s.card := by
      rw [product_0,prod_congr rfl hz',prod_const]
    have h : (u i * ∏ t ∈ s, u t).coeff j =
        (u i).coeff 0 * (∏ t ∈ s, u t).coeff j + (u i).coeff j * (∏ t ∈ s, u t).coeff 0 := by
      rcases hj with rfl|⟨h,hg⟩
      · exact mul_1 ..
      have hi' := hg i (mem_insert_self ..)
      have hg' := product_gap (u := u) (s := s) (fun t ht => hg _ (mem_insert_of_mem ht))
      have : j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases this with rfl|rfl|rfl
      · exact mul_1 ..
      · rw [mul_2,hi',zero_mul,add_zero]
      rw [mul_3,hi',hg',zero_mul,mul_zero,add_zero,add_zero]
    rw [prod_insert hi,h,hz _ (mem_insert_self ..),h₀,ih hj' hz',sum_insert hi,
      card_insert_of_notMem hi,Nat.add_sub_cancel]
    rcases s.eq_empty_or_nonempty with rfl|hs
    · simp [mul_comm]
    have he := Nat.sub_add_cancel (card_pos.mpr hs)
    rw [← mul_assoc,← pow_succ',he]
    ring


open HighCol (At diff diff_eq eval_same_zero)
variable {P : R[X][X]} {U V : R[X]} {b : R}

theorem divided_const (P : R[X][X]) (hu : U.coeff 0 = b) (hv : V.coeff 0 = b) :
    (diff P U V).coeff 0 = ((derivative P).eval (C b)).coeff 0 := by
  have he := congrArg (fun W : R[X][X] => (derivative W).eval V) (diff_eq P V)
  simp only [derivative_mul,derivative_sub,derivative_X,derivative_C,sub_zero,eval_add,eval_mul,
    eval_sub,eval_X,eval_C,sub_self,one_mul,zero_mul,add_zero] at he
  unfold diff
  rw [eval_same_zero _ (hu.trans hv.symm),he]
  exact eval_same_zero _ (hv.trans coeff_C_zero.symm)

theorem eval_increment (hd : C (X^n) ∣ P) (hu : U.coeff 0 = b) (hv : V.coeff 0 = b)
    (hh : X^e ∣ U-V) :
    At (P.eval U - P.eval V) (n+e)
      ((U.coeff e - V.coeff e) * ((derivative P).eval (C b)).coeff n) := by
  obtain ⟨Q,rfl⟩ := hd
  have he := congrArg (eval U) (diff_eq Q V)
  rw [eval_mul,eval_sub,eval_X,eval_C,eval_sub,eval_C] at he
  have ha : At (U-V) e (U.coeff e - V.coeff e) := ⟨hh,coeff_sub ..⟩
  have hb : At (diff Q U V) 0 (((derivative Q).eval (C b)).coeff 0) :=
    ⟨by simp,divided_const _ hu hv⟩
  have hc := ha.mul hb
  rw [Nat.add_zero,diff,he] at hc
  have hx : At (X^n) n (1:R) := ⟨dvd_refl _,by simp⟩
  rw [eval_mul,eval_mul,eval_C,eval_C,← mul_sub,derivative_mul,derivative_C,zero_mul,zero_add,
    eval_mul,eval_C,coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self]
  simpa only [one_mul] using hx.mul hc


end StanleyM3.Obstruction
end

-- === StanleyM3.Obstruction.CoreEval ===
section
/-! Branch lists indexed by the common labels. The two evaluations
at each label have the same signed diagonal factor. -/
namespace StanleyM3.Obstruction
open Polynomial Finset RTree
open M3 (cost tailQ origin mark core part)
open MvPolynomial (pderiv)
open HighCol (scaled At)

namespace Candidates
variable (g : Candidates)

def branch (σ : Bool) (i : Fin g.m) := if σ then g.y i else g.x i
theorem mem (σ : Bool) (i : Fin g.m) : g.branch σ i ∈ g.B := by
  cases σ
  · exact g.left i
  exact g.right i

theorem order (σ : Bool) (i : Fin g.m) : (g.branch σ i).order = g.a :=
  g.cmp.maximal _ (g.mem σ i)

abbrev others (i : Fin g.m) := (univ : Finset (Fin g.m)).erase i
theorem card_others (i : Fin g.m) : (g.others i).card = g.n+2 := by
  rw [others,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  have := g.three
  unfold n
  omega

theorem other {i j : Fin g.m} (hj : j ∈ g.others i) : g.b j-g.b i ≠ 0 :=
  sub_ne_zero.mpr fun e => (mem_erase.mp hj).1 (g.b_inj e)

end Candidates

theorem indexed_factors {m : ℕ} {l : Multiset RTree} {x : Fin m → RTree}
    (h : univ.val.map x = l) (d : ℕ → ℕ) :
    HighCol.factors (scaled (cost d)) l =
      ∏ i : Fin m, (X + C (cost d (tailQ (x i)))) := by
  rw [← h,HighCol.factors,Multiset.map_map]; rfl

namespace Candidates.Run
variable {g : Candidates} {d : ℕ → ℕ} (u : g.Run d)

abbrev A (_u : g.Run d) (σ : Bool) (i : Fin g.m) := cost d (tailQ (g.branch σ i))
abbrev F (_u : g.Run d) : R[X][X] := (mark g.a (core g.l g.h)).map (cost d).toRingHom
abbrev base : R := -origin g.a g.k u.eps
abbrev S := u.atRoot u.output
abbrev Tdot := u.atRoot (pderiv g.a u.output)

theorem A_coeff (σ : Bool) (i : Fin g.m) (t : ℕ) :
    (u.A σ i).coeff t = row d t (g.branch σ i) := rfl

theorem A_zero (σ : Bool) (i : Fin g.m) : (-u.A σ i).coeff 0 = u.base := by
  rw [coeff_neg]
  exact congrArg Neg.neg (u.book.large _ (g.mem σ i))

theorem F_value : (u.F.eval (C u.base)).coeff u.t = u.S :=
  M3.part_evaluation u.book.free.x (by rw [base,map_neg,u.book.free.fixed_origin,map_neg]) _ _

theorem F_deriv : ((derivative u.F).eval (C u.base)).coeff u.t = u.Tdot := by
  rw [F,derivative_map,← M3.mark_deriv,
    M3.part_evaluation u.book.free.x (by rw [base,map_neg,u.book.free.fixed_origin,map_neg])]
  unfold Tdot output
  rw [pd_part,u.book.free.x,ite_eq_left (Nat.zero_le _),Nat.sub_zero]
  rfl

theorem F_ne : u.S ≠ 0 := u.book.nonzero

theorem F_at (σ : Bool) (i : Fin g.m) : At (u.F.eval (-u.A σ i)) u.t u.S := by
  rw [← u.F_value]
  exact u.book.signal.evaluate (u.A_zero σ i)

theorem F_prod : u.F =
    (∏ i, (X+C (u.A false i))) - ∏ i, (X+C (u.A true i)) := by
  rw [F,core,map_sub,Polynomial.map_sub,HighCol.factor_image _ g.cmp.left,
    HighCol.factor_image _ g.cmp.right,indexed_factors g.paired.left,indexed_factors g.paired.right]
  rfl

theorem F_eval (U : R[X]) : u.F.eval U =
    (∏ i, (u.A false i+U)) - ∏ i, (u.A true i+U) := by
  simp only [u.F_prod,eval_sub,eval_prod,eval_add,eval_X,eval_C,add_comm U]

theorem F_cross (σ : Bool) (i : Fin g.m) :
    u.F.eval (-u.A σ i) = (u.A false i - u.A true i) *
      ∏ j ∈ g.others i, (u.A (!σ) j - u.A σ i) := by
  rw [u.F_eval]
  simp only [← sub_eq_add_neg]
  rw [← mul_prod_erase _ (fun j => u.A false j - u.A σ i) (mem_univ i),
    ← mul_prod_erase _ (fun j => u.A true j - u.A σ i) (mem_univ i)]
  cases σ <;> simp only [sub_self,zero_mul,zero_sub,sub_zero,Bool.not_true,Bool.not_false]
  unfold others
  ring

theorem F_increment (σ τ : Bool) (i j : Fin g.m) {e : ℕ}
    (he : X^e ∣ u.A τ j - u.A σ i) :
    At (u.F.eval (-u.A σ i) - u.F.eval (-u.A τ j)) (u.t+e)
      ((row d e (g.branch τ j) - row d e (g.branch σ i)) * u.Tdot) := by
  have hh : X^e ∣ -u.A σ i - -u.A τ j := by rw [neg_sub_neg]; exact he
  have h := eval_increment u.book.signal.dvd (u.A_zero σ i) (u.A_zero τ j) hh
  rw [coeff_neg,coeff_neg,neg_sub_neg,u.F_deriv] at h
  exact h

end Candidates.Run
end StanleyM3.Obstruction
end

-- === StanleyM3.Obstruction.LastInput ===
section
/-! If the last column had a nonzero antisymmetric part, the cost
of the first cross product would be exactly m. -/
namespace StanleyM3.Obstruction
open Polynomial Finset RTree
open Moments (alpha Quadratic)
open MvPolynomial (pderiv)
variable {g : Candidates} {A β γ : ℚ}

/-- The non-affine alternative supplied by the ratios lemma. -/
structure Skew (g : Candidates) (A β γ : ℚ) : Prop where
  nonzero : γ ≠ 0
  form : ∀ i, g.leftLast i = A + β*g.b i + γ*alpha g.b i ∧
    g.rightLast i = A + β*g.b i - γ*alpha g.b i
  polygon : ∃ Q, Quadratic g.b Q

namespace Candidates
variable (g : Candidates)

abbrev last (σ : Bool) (i : Fin g.m) := countsAt g.r (g.branch σ i)
abbrev f (σ : Bool) (i : Fin g.m) := lin g (g.branch σ i)
abbrev M (σ : Bool) (i : Fin g.m) := row g.lastCost 2 (g.branch σ i)
abbrev P (σ : Bool) := ∏ i : Fin g.m, (X+C (g.f σ i))
abbrev omitAt (σ : Bool) (i : Fin g.m) :=
  ∏ j ∈ g.others i, (X+C (g.f σ j))
abbrev W (σ : Bool) (i : Fin g.m) := (g.omitAt σ i).coeff 1

theorem f_form (σ : Bool) (i : Fin g.m) :
    g.f σ i = sc (g.b i) * (p g.k * (1+p g.z)) + sc (g.last σ i) * p g.r := by
  have he : g.b i = (Path.number (g.branch σ i) g.k : ℚ) := by
    cases σ
    · exact (g.left_label i).symm
    exact (g.right_label i).symm
  simp only [f,lin,he,sc,map_natCast,last,countsAt]

theorem f_z (σ : Bool) (i : Fin g.m) :
    pderiv g.z (g.f σ i) = sc (g.b i) * p g.k := by
  have h₁ := (g.kr.trans g.rz).ne
  have h₂ := g.rz.ne
  simp [g.f_form,p,MvPolynomial.pderiv_X_of_ne h₁,MvPolynomial.pderiv_X_of_ne h₂]

theorem f_r (σ : Bool) (i : Fin g.m) :
    pderiv g.r (g.f σ i) = sc (g.last σ i) := by
  simp [g.f_form,p,MvPolynomial.pderiv_X_of_ne g.kr.ne,
    MvPolynomial.pderiv_X_of_ne g.rz.ne.symm]

theorem f_other (σ : Bool) (i : Fin g.m) {v : ℕ} (hv : g.r < v) (hz : v ≠ g.z) :
    pderiv v (g.f σ i) = 0 := by
  simp [g.f_form,p,MvPolynomial.pderiv_X_of_ne (g.kr.trans hv).ne,
    MvPolynomial.pderiv_X_of_ne hv.ne,MvPolynomial.pderiv_X_of_ne hz.symm]

end Candidates

namespace Skew
variable (h : Skew g A β γ)
include h

theorem different (i : Fin g.m) : g.leftLast i ≠ g.rightLast i := by
  intro he
  rw [(h.form i).1,(h.form i).2] at he
  apply mul_ne_zero h.nonzero (Moments.alpha_ne g.b_inj i)
  linear_combination he/2

theorem separate (i j : Fin g.m) : g.f true j ≠ g.f false i := by
  intro he
  have hk := congrArg (pderiv g.z) he
  rw [g.f_z,g.f_z] at hk
  have hji := g.b_inj (MvPolynomial.C_injective ℕ ℚ (mul_right_cancel₀
    (show p g.k ≠ 0 from MvPolynomial.X_ne_zero _) hk))
  subst j
  have hr := congrArg (pderiv g.r) he
  rw [g.f_r,g.f_r] at hr
  exact h.different i (MvPolynomial.C_injective ℕ ℚ hr.symm)

theorem full (u : g.Run g.lastCost) : u.t = g.m := by
  let i := g.first
  let D (j : Fin g.m) := u.A true j - u.A false i
  have hd (j) : X^1 ∣ D j := by
    apply (HighCol.at_one _).dvd
    simp only [D,coeff_sub]
    have he := (u.A_zero true j).trans (u.A_zero false i).symm
    rw [coeff_neg,coeff_neg,neg_inj] at he
    exact sub_eq_zero.mpr he
  have hn (j) : (skipCost 1 (D j)).coeff 0 ≠ 0 := by
    simp only [skipCost_coeff,D,coeff_sub]
    exact (g.last_direction.difference (g.left i) (g.right j)).trans_ne
      (sub_ne_zero.mpr (h.separate i j))
  have he : u.F.eval (-u.A false i) = X^g.m * (-(∏ j, skipCost 1 (D j))) := by
    have h₀ : (∏ j, (u.A false j + -u.A false i)) = 0 :=
      prod_eq_zero (mem_univ i) (add_neg_cancel _)
    have hp : (∏ j, D j) = ∏ j, X^1 * skipCost 1 (D j) :=
      prod_congr rfl fun j _ => (skipCost_restore (hd j)).symm
    rw [u.F_eval,h₀,zero_sub]
    simp only [← sub_eq_add_neg]
    change -(∏ j, D j) = _
    rw [hp,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,pow_one,mul_neg]
  have ht := u.F_at false i
  rw [he] at ht
  rw [← ht.order u.F_ne,natTrailingDegree_mul (by simp) (neg_ne_zero.mpr
    (HighCol.at_zero _ |>.nonzero (by rw [product_0]; exact prod_ne_zero_iff.mpr fun j _ => hn j)))]
  simp only [natTrailingDegree_neg,natTrailingDegree_X_pow]
  have hz := (HighCol.at_zero (∏ j, skipCost 1 (D j))).order
    (by rw [product_0]; exact prod_ne_zero_iff.mpr fun j _ => hn j)
  rw [hz,Nat.add_zero]

end Skew
end StanleyM3.Obstruction
end

-- === StanleyM3.Obstruction.LastWeights ===
section
/-! Antipodal symmetry excludes repeated imaginary coordinates for
even m. These are the packing estimates used at h = 2 and h = 3. -/
namespace StanleyM3.Obstruction
open Polynomial Finset RTree
open Moments (alpha Quadratic turn slope slope_mul)
variable {g : Candidates} {A β γ : ℚ}
variable {K : Type} [Field K] [CharZero K] {m : ℕ} {b : Fin m → K} {Q : K[X]}

theorem even_injective (h : Quadratic b Q) (hm : Even m) {t : K} (ht : t^2 = Q.coeff 2) :
    Function.Injective (alpha b) := by
  intro i j he
  by_contra hij
  obtain ⟨l,hl⟩ := h.turn_onto ht i (show (-1 : K)^m = 1 by rw [hm.neg_pow,one_pow])
  have hil : i ≠ l := by
    intro hi
    rw [(h.turn_eq_one ht).mpr hi] at hl
    norm_num at hl
  rw [turn,ite_eq_right hil,div_eq_iff (h.den_ne ht hil)] at hl
  have hz : slope b i l = 0 := by linear_combination hl/2
  have hs := h.secant hil
  have hs' := h.secant hij
  rw [hz,zero_mul] at hs
  rw [he,sub_self,mul_zero] at hs'
  have hb : b l = b j := by
    apply mul_left_cancel₀ h.top_ne
    linear_combination hs' - hs
  have hh := slope_mul h.inj hil
  rw [hz,zero_mul,h.inj hb,he] at hh
  exact Moments.alpha_ne h.inj j (by linear_combination -hh/2)

theorem alpha_injective {b : Fin m → ℚ} {Q : ℚ[X]} (h : Quadratic b Q) (hm : Even m) :
    Function.Injective (alpha b) := by
  let φ := algebraMap ℚ (AlgebraicClosure ℚ)
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq ((Q.map φ).coeff 2) zero_lt_two
  intro i j he
  apply even_injective (h.map φ) hm ht
  rw [← Moments.alpha_map,← Moments.alpha_map,he]

theorem Skew.injective (h : Skew g A 0 γ) (hm : 4 ≤ g.m) :
    Function.Injective g.leftLast := by
  obtain ⟨q,hq⟩ := h.polygon
  have he : Even g.m := by
    rcases (Moments.polygon_rat hq).2 with ht|ht|ht
    · omega
    · rw [ht]; exact ⟨2,rfl⟩
    rw [ht]; exact ⟨3,rfl⟩
  intro i j hij
  rw [(h.form i).1,(h.form j).1,zero_mul,zero_mul,add_zero,add_right_inj] at hij
  exact alpha_injective hq he (mul_left_cancel₀ h.nonzero hij)

theorem Skew.three_r (h : Skew g A 0 γ) (hm : 4 ≤ g.m) : 3*g.r < g.a := by
  obtain ⟨i,hi⟩ := HighCol.rank_member (by omega) (h.injective hm)
  exact (Nat.mul_le_mul_right g.r (show 3 ≤ Path.number (g.x i) g.r by omega)).trans_lt
    ((Path.packing (g.x i) g.r).trans_eq (g.left_size i))

theorem original_zero (w : Window) (m j : ℕ) (hj : j ≤ m) :
    original w 0 m j = (m-j)*w.k + j*w.r := by
  rw [original_tag _ _ hj,tag,zero_add,map_add,orig_single,orig_single,Nat.mul_comm w.k,
    Nat.mul_comm w.r]

namespace Candidates.Run
variable (u : g.Run g.lastCost)

theorem heavy (j : ℕ) : u.w.k*(u.w.n+2) < original u.w 0 g.m j := by
  change g.k*(g.n+2) < orig 0 + g.k*g.m + (g.r-g.k)*j
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (show g.n+2 < g.m by have := g.n_add; omega) g.nk) (by omega)

theorem bound_two : original u.w 0 g.m 2 < 2*u.w.a := by
  rw [original_zero _ _ _ (by have := g.three; omega)]
  change (g.m-2)*g.k + 2*g.r < 2*g.a
  have := (Nat.mul_le_mul_right g.k (show g.m-2 ≤ g.m-1 by omega)).trans_lt g.bound_k
  have := g.half
  omega

theorem bound_three (h : Skew g A 0 γ) :
    original u.w 0 g.m 3 < 2*u.w.a ∧
    (u.w.n = 1 → original u.w 0 g.m 3 ≤ u.w.a + u.w.k) := by
  rw [original_zero _ _ _ g.three]
  change (g.m-3)*g.k + 3*g.r < 2*g.a ∧ (g.m-3 = 1 → (g.m-3)*g.k + 3*g.r ≤ g.a+g.k)
  rcases g.three.eq_or_lt with hm|hm
  · rw [← hm,show 3-3=0 by decide,zero_mul]
    have := g.half
    omega
  have := h.three_r hm
  have := (Nat.mul_le_mul_right g.k (show g.m-3 ≤ g.m-1 by omega)).trans_lt g.bound_k
  exact ⟨by omega,fun he => by rw [he,one_mul]; omega⟩

end Candidates.Run
end StanleyM3.Obstruction
end

end
