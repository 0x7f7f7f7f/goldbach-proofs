import Mathlib

-- A weighted projection onto the span of the independent rows.

noncomputable section
namespace Steer
open Finset Filter
open scoped Real Topology ComplexConjugate

open scoped Classical
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable [DecidableEq I] [DecidableEq J]
variable {M B H L t u x y δ ε : ℝ} {m N d n k l : ℕ}

open Matrix
variable (A : Matrix I J ℝ) (w : J → ℝ)
def gram := A*diagonal w*Aᵀ
def kn := Aᵀ*(gram A w)⁻¹*A

omit [Fintype I] [DecidableEq I] in
lemma gram_sym : (gram A w).IsSymm := by
  unfold gram IsSymm
  simp [Matrix.mul_assoc]

omit [DecidableEq I] in
lemma pos_gram (hA : LinearIndependent ℝ A.row) (hw : ∀ j,0<w j) :
    (gram A w).PosDef := by
  rw [posDef_iff_dotProduct_mulVec]
  constructor
  · simpa [IsHermitian,IsSymm] using gram_sym A w
  intro v hv
  have hh : Aᵀ *ᵥ v ≠ 0 := by
    intro he
    apply hv
    have h1 : ∑ i,v i • A.row i=0 := by
      ext j
      simpa [sum_apply,mulVec,dotProduct,mul_comm] using congrFun he j
    ext i;exact Fintype.linearIndependent_iff.mp hA v h1 i
  have he : star v ⬝ᵥ (gram A w *ᵥ v)=∑ j,w j*(Aᵀ *ᵥ v) j^2 := by
    rw [gram,Matrix.mul_assoc,← mulVec_mulVec] 
    rw [dotProduct_mulVec,← mulVec_mulVec]
    simp [dotProduct,diagonal_apply,vecMul,mulVec,pow_two,mul_comm,mul_left_comm]
  rw [he]
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hh
  exact sum_pos' (fun i _ => mul_nonneg (hw i).le (sq_nonneg _))
    ⟨j,mem_univ _,mul_pos (hw _) (sq_pos_of_ne_zero hj)⟩
end Steer
end

noncomputable section
namespace Steer
open Finset Filter
open scoped Real Topology ComplexConjugate

open scoped Classical
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable [DecidableEq I] [DecidableEq J]
variable {M B H L t u x y δ ε : ℝ} {m N d n k l : ℕ}

open Matrix
variable (A : Matrix I J ℝ) (w : J → ℝ)
lemma kn_sym (i j : J) : kn A w i j=kn A w j i := by
  have hs : (kn A w).IsSymm := by
    unfold kn IsSymm
    rw [transpose_mul,transpose_mul,transpose_transpose,(gram_sym A w).inv.eq,Matrix.mul_assoc]
  exact congrArg (fun T : Matrix J J ℝ => T j i) hs.eq

lemma knA (hA : LinearIndependent ℝ A.row) (hw : ∀ j,0<w j) :
    A*diagonal w*kn A w=A := by
  have hu : IsUnit (gram A w).det := isUnit_iff_ne_zero.mpr (pos_gram A w hA hw).det_pos.ne'
  rw [kn,← Matrix.mul_assoc,← Matrix.mul_assoc,← gram,mul_nonsing_inv _ hu,Matrix.one_mul]

lemma knK (hA : LinearIndependent ℝ A.row) (hw : ∀ j,0<w j) :
    kn A w*diagonal w*kn A w=kn A w := by
  nth_rw 1 [kn]
  rw [Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc A,knA A w hA hw]
  rfl

lemma kn_square (hA : LinearIndependent ℝ A.row) (hw : ∀ j,0<w j) (j : J) :
    (∑ i,w i*(kn A w j i)^2) = kn A w j j := by
  apply Eq.trans _ (congrArg (fun T : Matrix J J ℝ => T j j) (knK A w hA hw))
  rw [Matrix.mul_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_diagonal]
  rw [kn_sym A w i j]; ring

lemma kn_trace (hA : LinearIndependent ℝ A.row) (hw : ∀ j,0<w j) :
    (∑ i,w i*kn A w i i) = (Fintype.card I:ℝ) := by
  have hu : IsUnit (gram A w).det := isUnit_iff_ne_zero.mpr (pos_gram A w hA hw).det_pos.ne'
  have he : (diagonal w*kn A w).trace=(Fintype.card I:ℝ) := by
    rw [kn,← Matrix.mul_assoc,trace_mul_comm,← Matrix.mul_assoc,← Matrix.mul_assoc,
      ← gram,mul_nonsing_inv _ hu,trace_one]
  simpa [trace] using he
end Steer
end

-- Vary one coordinate. Penalizing dyadic attenuation in the Gram determinant gives simultaneous upper and lower leverage bounds.

noncomputable section
namespace Steer
open Finset Filter
open scoped Real Topology ComplexConjugate

open scoped Classical
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable [DecidableEq I] [DecidableEq J]
variable {M B H L t u x y δ ε : ℝ} {m N d n k l : ℕ}

open Matrix
variable (A : Matrix I J ℝ) (w : J → ℝ)
lemma kn_diag (hA : LinearIndependent ℝ A.row) (hw : ∀ j,0<w j) (j : J) :
    0 ≤ kn A w j j ∧ w j*kn A w j j ≤ 1 := by
  have hn (i) (_ : i ∈ (univ : Finset J)) : 0 ≤ w i*(kn A w j i)^2 :=
    mul_nonneg (hw i).le (sq_nonneg _)
  have he := kn_square A w hA hw j
  have h1 := (single_le_sum hn (mem_univ j)).trans_eq he
  have h2 := (sum_nonneg hn).trans_eq he
  refine ⟨h2,?_⟩
  rcases h2.eq_or_lt with h|h
  · rw [← h,mul_zero];norm_num
  exact le_of_mul_le_mul_right (by rw [one_mul,mul_assoc,← sq];exact h1) h

lemma det_diff (hA : LinearIndependent ℝ A.row) (hw : ∀ j,0<w j)
    (v : J → ℝ) (j : J) (hv : ∀ i,i≠j → v i=w i) :
    (gram A v).det=(gram A w).det*(1+(v j-w j)*kn A w j j) := by
  have he : gram A v=gram A w+replicateCol Unit (fun a => (v j-w j)*A a j)*
      replicateRow Unit (fun a => A a j) := by
    ext a b
    simp only [gram,Matrix.add_apply,Matrix.mul_apply,Matrix.diagonal_apply,transpose_apply,
      replicateCol_apply,replicateRow_apply]
    simp
    rw [← sub_eq_iff_eq_add',← sum_sub_distrib,sum_eq_single j]
    · ring
    · intro i _ hi;rw [hv i hi,sub_self]
    simp
  have hu := isUnit_iff_ne_zero.mpr (pos_gram A w hA hw).det_pos.ne'
  rw [he,det_add_replicateCol_mul_replicateRow hu,det_unique (n:=Unit),
    Matrix.add_apply,Matrix.one_apply_eq]
  congr 2
  simp only [kn,Matrix.mul_apply,replicateCol_apply,replicateRow_apply,transpose_apply]
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  ring
end Steer
end

noncomputable section
namespace Steer
open Finset Filter
open scoped Real Topology ComplexConjugate

open scoped Classical
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable [DecidableEq I] [DecidableEq J]
variable {M B H L t u x y δ ε : ℝ} {m N d n k l : ℕ}

open Matrix
variable (A : Matrix I J ℝ) (w : J → ℝ)
def wt (b : J → Fin (n+1)) (j : J) := ((1:ℝ)/2)^(b j).val
def cost (δ : ℝ) (b : J → Fin (n+1)) := (gram A (wt b)).det*∏ i,(1+δ)^(b i).val

lemma exchange (hA : LinearIndependent ℝ A.row) (hδ : 0<δ)
    (b : J → Fin (n+1)) (hb : ∀ c : J → Fin (n+1),cost A δ b ≤ cost A δ c)
    (j : J) (u : Fin (n+1)) :
    (1+δ)^(b j).val ≤ (1+(((1:ℝ)/2)^u.val-wt b j)*kn A (wt b) j j)*(1+δ)^u.val := by
  let c := Function.update b j u
  have hc : c j=u := Function.update_self ..
  have h1 (i : J) (hi : i≠j) : c i=b i := Function.update_of_ne hi _ _
  have hp : ∀ i,0<wt b i := by intro i;unfold wt;positivity
  have he := det_diff A (wt b) hA hp (wt c) j (fun i hi => by unfold wt;rw [h1 i hi])
  have h := hb c
  unfold cost at h
  rw [he,← mul_prod_erase _ _ (mem_univ j),← mul_prod_erase _ (fun i =>
    (1+δ)^(c i).val) (mem_univ j)] at h
  have h2 : (∏ i ∈ univ.erase j,(1+δ)^(c i).val)=∏ i ∈ univ.erase j,(1+δ)^(b i).val := by
    exact prod_congr rfl fun i hi => by rw [h1 i (mem_erase.mp hi).1]
  rw [h2,hc,show wt c j=((1:ℝ)/2)^u.val by unfold wt;rw [hc],mul_assoc (gram _ _).det,
    ← mul_assoc (1+(_-_)*_)] at h
  have h3 := le_of_mul_le_mul_left h (pos_gram A _ hA hp).det_pos
  exact le_of_mul_le_mul_right h3 (prod_pos fun _ _ => by positivity)
end Steer
end

noncomputable section
namespace Steer
open Finset Filter
open scoped Real Topology ComplexConjugate

open scoped Classical
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable [DecidableEq I] [DecidableEq J]
variable {M B H L t u x y δ ε : ℝ} {m N d n k l : ℕ}

open Matrix
variable (A : Matrix I J ℝ) (w : J → ℝ)
lemma weights (hA : LinearIndependent ℝ A.row) (hδ : 0<δ) :
    ∃ w : J → ℝ,(∀ j,0<w j) ∧ (∀ j,w j ≤ 1) ∧
      (∀ j,w j^2*kn A w j j ≤ 2*δ) ∧
      (∑ j,(1-w j))*δ ≤ Fintype.card I := by
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1:ℝ)/2<1)
  obtain ⟨b,_,hb⟩ := exists_min_image (univ : Finset (J → Fin (n+1))) (cost A δ)
    univ_nonempty
  have he := exchange A hA hδ b (fun c => hb c (mem_univ _))
  have hp : ∀ j,0<wt b j := by intro j;unfold wt;positivity
  have hl : ∀ j,wt b j ≤ 1 := fun j => pow_le_one₀ (by norm_num) (by norm_num)
  refine ⟨wt b,hp,hl,?_,?_⟩
  · intro j
    have h1 := kn_diag A _ hA hp j
    have h2 := mul_nonneg (hp j).le h1.1
    have h3 := mul_le_mul_of_nonneg_left h1.2 (hp j).le
    by_cases h : (b j).val=n
    · have h4 : wt b j<δ := by unfold wt;rwa [h]
      nlinarith
    have hh := he j ⟨(b j).val+1,by omega⟩
    dsimp only at hh
    rw [pow_succ,pow_succ,show (1/2:ℝ)^(b j).val=wt b j by rfl,mul_left_comm] at hh
    nth_rw 1 [← mul_one ((1+δ)^(b j).val)] at hh
    have h4 := le_of_mul_le_mul_left hh (by positivity)
    have h5 := mul_le_of_le_one_left h2 (hl j)
    linarith only [h5,h4,mul_nonneg hδ.le h2]
  rw [sum_mul,← kn_trace A _ hA hp]
  apply sum_le_sum
  intro j _
  by_cases h : (b j).val=0
  · rw [show wt b j=1 by unfold wt;rw [h,pow_zero],sub_self,zero_mul,one_mul]
    exact (kn_diag A _ hA hp j).1
  let k := (b j).val-1
  have hk : (b j).val=k+1 := by unfold k;omega
  have hh := he j ⟨k,by omega⟩
  dsimp only at hh
  rw [hk,pow_succ] at hh
  rw [mul_comm ((1+δ)^k)] at hh
  have h1 := le_of_mul_le_mul_right hh (by positivity)
  have h2 : (1/2:ℝ)^k=2*wt b j := by unfold wt;rw [hk,pow_succ];ring
  rw [h2] at h1
  nlinarith [hp j]
end Steer
end

-- Subtract the weighted projection and normalize. A Bessel estimate controls the aggregate error.

noncomputable section
namespace Steer
open Finset Filter
open scoped Real Topology ComplexConjugate

open scoped Classical
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable [DecidableEq I] [DecidableEq J]
variable {M B H L t u x y δ ε : ℝ} {m N d n k l : ℕ}

open Matrix
variable (A : Matrix I J ℝ) (w : J → ℝ)
variable (s : J → ℝ)
def corr := kn A w *ᵥ (diagonal w *ᵥ s)
def loss := ∑ i,w i*(corr A w s i)^2
lemma corr_sum (j : J) : corr A w s j=∑ i,(kn A w j i*w i)*s i := by
  rw [corr,mulVec_apply];simp only [dotProduct,row_def,mulVec_diagonal,mul_assoc]
lemma loss_nn (hw : ∀ j,0<w j) : 0 ≤ loss A w s :=
  sum_nonneg fun i _ => mul_nonneg (hw i).le (sq_nonneg _)
lemma corr_id (hA : LinearIndependent ℝ A.row) (hw : ∀ j,0<w j) :
    corr A w (corr A w s)=corr A w s := by
  unfold corr
  rw [mulVec_mulVec,mulVec_mulVec,knK A w hA hw]
lemma corr_fit (hA : LinearIndependent ℝ A.row) (hw : ∀ j,0<w j) (i : I) :
    (∑ j,A i j*(w j*(s j-corr A w s j)))=0 := by
  have he : A *ᵥ (diagonal w *ᵥ (s-corr A w s))=0 := by
    rw [mulVec_sub,mulVec_sub,corr,mulVec_mulVec (diagonal w *ᵥ s),
      mulVec_mulVec,mulVec_mulVec,← Matrix.mul_assoc,knA A w hA hw,mulVec_mulVec,sub_self]
  have h1 := congrFun he i
  rw [mulVec_apply] at h1
  simpa only [dotProduct,row_def,mulVec_diagonal,Pi.sub_apply,Pi.zero_apply] using h1

lemma corr_bound (hA : LinearIndependent ℝ A.row) (hw : ∀ j,0<w j) (j : J) :
    (corr A w s j)^2 ≤ kn A w j j*loss A w s := by
  have he := sum_mul_sq_le_sq_mul_sq univ (fun i => kn A w j i*√(w i))
    (fun i => √(w i)*corr A w s i)
  simp only [mul_pow,Real.sq_sqrt (hw _).le,← mul_assoc] at he
  rw [← corr_id A w s hA hw, corr_sum,← kn_square A w hA hw]
  convert he using 2
  · apply sum_congr rfl;intro i _
    rw [mul_assoc _ (√(w i)) (√(w i)),← sq,Real.sq_sqrt (hw i).le]
  · apply sum_congr rfl;intro i _;ring
  rfl
end Steer
end

noncomputable section
namespace Steer
open Finset Filter
open scoped Real Topology ComplexConjugate

open scoped Classical
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable [DecidableEq I] [DecidableEq J]
variable {M B H L t u x y δ ε : ℝ} {m N d n k l : ℕ}

open Matrix
variable (A : Matrix I J ℝ) (w : J → ℝ)
def Bessel (s : S → J → ℝ) (B : ℝ) := ∀ v : J → ℝ,
  (∑ a,(∑ j,v j*s a j)^2) ≤ (B*Fintype.card S)*(∑ j,v j^2)

lemma total_loss (hA : LinearIndependent ℝ A.row) (hw : ∀ j,0<w j) (hl : ∀ j,w j≤1)
    {s : S → J → ℝ} (hs : Bessel s B) (hB : 0 ≤ B) :
    (∑ a,loss A w (s a)) ≤ B*Fintype.card S*Fintype.card I := by
  unfold loss
  rw [sum_comm,← kn_trace A w hA hw,mul_sum]
  apply sum_le_sum
  intro i _
  rw [← mul_sum,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (hw i).le
  simp only [corr_sum]
  refine (hs (fun j => kn A w i j*w j)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine le_trans ?_ (le_of_eq (kn_square A w hA hw i))
  apply sum_le_sum
  intro j _
  rw [mul_pow,mul_comm (w j)]
  exact mul_le_mul_of_nonneg_left (by nlinarith [hw j,hl j]) (sq_nonneg _)

def clean (s : J → ℝ) (ε : ℝ) (j : J) := w j*(s j-corr A w s j)/(1+2*ε)
lemma clean_fit (hA : LinearIndependent ℝ A.row) (hw : ∀ j,0<w j) (s : J → ℝ)
    (ε : ℝ) (i : I) : (∑ j,A i j*clean A w s ε j)=0 := by
  simp only [clean,← mul_div_assoc,← sum_div,corr_fit A w s hA hw,zero_div]

lemma clean_close (hA : LinearIndependent ℝ A.row) (hw : ∀ j,0<w j) (hl : ∀ j,w j≤1)
    (ht : ∀ j,w j^2*kn A w j j ≤ 2*δ) (hε : 0<ε) (s : J → ℝ)
    (hs : ∀ j,|s j|≤1+ε) (hb : 2*δ*loss A w s ≤ ε^2) (j : J) :
    |clean A w s ε j| ≤ 1 ∧ |clean A w s ε j-s j| ≤ 4*ε+(1-w j) := by
  have hc : |w j*corr A w s j| ≤ ε := by
    apply (sq_le_sq₀ (abs_nonneg _) hε.le).mp
    rw [sq_abs,mul_pow]
    refine (mul_le_mul_of_nonneg_left (corr_bound A w s hA hw j) (sq_nonneg _)).trans ?_
    rw [← mul_assoc]; exact (mul_le_mul_of_nonneg_right (ht j) (loss_nn A w s hw)).trans hb
  have h1 := abs_le.mp (hs j)
  have h2 := abs_le.mp hc
  have he : clean A w s ε j*(1+2*ε)=w j*(s j-corr A w s j) :=
    div_mul_cancel₀ _ (by positivity)
  have h3 := hw j; have h4 := hl j
  have h5 : |clean A w s ε j| ≤ 1 := by
    rw [abs_le];constructor <;> nlinarith
  refine ⟨h5,?_⟩
  rw [abs_le]
  have h6 := abs_le.mp h5
  constructor <;> nlinarith
end Steer
end

noncomputable section
namespace Steer
open Finset Filter
open scoped Real Topology ComplexConjugate

open scoped Classical
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable [DecidableEq I] [DecidableEq J]
variable {M B H L t u x y δ ε : ℝ} {m N d n k l : ℕ}

open Matrix
variable (A : Matrix I J ℝ) (w : J → ℝ)
def repair (s : J → ℝ) (ε : ℝ) := ∃ g : J → ℝ,(∀ i,(∑ j,A i j*g j)=0) ∧
  (∀ j,|g j|≤1) ∧ (∑ j, |g j-s j|) ≤ 5*ε*Fintype.card J

lemma bad_count (f : S → ℝ) (hf : ∀ a,0 ≤ f a) (P : S → Prop) [DecidablePred P]
    (hP : ∀ a,¬ P a → t ≤ f a) : ((univ.filter fun a => ¬ P a).card:ℝ)*t ≤ ∑ a,f a := by
  rw [← nsmul_eq_mul,← sum_const]
  refine (sum_le_sum (fun a ha => hP a (mem_filter.mp ha).2)).trans ?_
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => hf i

lemma repair_count (hA : LinearIndependent ℝ A.row) {s : S → J → ℝ}
    (hε : 0<ε) (hB : 0 ≤ B) (hs : Bessel s B) (hu : ∀ a j, |s a j| ≤ 1+ε)
    (hL : 0<L) (hI : (Fintype.card I:ℝ) ≤ L) (hJ : 0<(Fintype.card J:ℝ))
    (hsmall : 2*B*L^2 ≤ ε^4*Fintype.card J) :
    ((univ.filter fun a => ¬ repair A (s a) ε).card:ℝ) ≤ ε*Fintype.card S := by
  let δ := L/(ε*Fintype.card J)
  have hd : 0<δ := by unfold δ;positivity
  obtain ⟨w,hw,hl,ht,hc⟩ := weights A hA hd
  have h1 : (∑ j,(1-w j)) ≤ ε*Fintype.card J := by
    apply le_of_mul_le_mul_right _ hd
    exact hc.trans (hI.trans (le_of_eq (by unfold δ;field_simp)))
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hε)
  apply le_trans (bad_count (fun a => 2*δ*loss A w (s a))
    (fun a => mul_nonneg (by positivity) (loss_nn A w _ hw)) (fun a => repair A (s a) ε) ?_)
  · rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (total_loss A w hA hw hl hs hB) (by positivity)).trans ?_
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hI (by positivity :
      0 ≤ B*Fintype.card S)) (by positivity : 0 ≤ 2*δ)).trans ?_
    unfold δ
    field_simp
    nlinarith only [hsmall,mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg (α:=ℝ) (Fintype.card S))]
  intro a ha
  by_contra! he
  have hh := clean_close A w hA hw hl ht hε (s a) (hu a) he.le
  apply ha
  refine ⟨clean A w (s a) ε,clean_fit A w hA hw _ _,fun j => (hh j).1,?_⟩
  refine (sum_le_sum (fun j _ => (hh j).2)).trans ?_
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
  linarith only [h1]
end Steer
end

-- Pass to an independent spanning set of the given constraints.

noncomputable section
namespace Steer
open Finset Filter
open scoped Real Topology ComplexConjugate

open scoped Classical
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable [DecidableEq I] [DecidableEq J]
variable {M B H L t u x y δ ε : ℝ} {m N d n k l : ℕ}

open Matrix
variable (A : Matrix I J ℝ) (w : J → ℝ)
omit [Fintype I] [DecidableEq I] [DecidableEq J] in
lemma repair_span {T : Set (J → ℝ)} (hT : Submodule.span ℝ T=Submodule.span ℝ (Set.range A.row))
    (s : J → ℝ) (ε : ℝ) (h : repair (Matrix.of (fun u : T => u.val)) s ε) :
    repair A s ε := by
  obtain ⟨g,hg,hg',hs⟩ := h
  refine ⟨g,fun i => ?_,hg',hs⟩
  have h1 : A.row i ∈ Submodule.span ℝ T := by
    rw [hT];exact Submodule.subset_span (Set.mem_range_self i)
  have h2 {x} (hx : x ∈ Submodule.span ℝ T) : (∑ j,x j*g j)=0 := by
    induction hx using Submodule.span_induction with
    | mem x hx => exact hg ⟨x,hx⟩
    | zero => simp
    | add x y _ _ ha hb => simp only [Pi.add_apply,add_mul,sum_add_distrib,ha,hb,zero_add]
    | smul c x _ ha => simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,← mul_sum,ha,mul_zero]
  exact h2 h1

omit [DecidableEq I] in
lemma adjust {s : S → J → ℝ}
    (hε : 0<ε) (hB : 0 ≤ B) (hs : Bessel s B) (hu : ∀ a j, |s a j| ≤ 1+ε)
    (hL : 0<L) (hI : (Fintype.card I:ℝ) ≤ L) (hJ : 0<(Fintype.card J:ℝ))
    (hsmall : 2*B*L^2 ≤ ε^4*Fintype.card J) :
    ((univ.filter fun a => ¬ repair A (s a) ε).card:ℝ) ≤ ε*Fintype.card S := by
  obtain ⟨T,ht,he,hi⟩ := exists_linearIndependent ℝ (Set.range A.row)
  let := ((Set.finite_range A.row).subset ht).fintype
  have h1 : Fintype.card T ≤ Fintype.card I := by
    exact (Fintype.card_le_of_injective (Set.inclusion ht)
      (Set.inclusion_injective ht)).trans (Fintype.card_range_le _)
  have hc := repair_count (Matrix.of (fun u : T => u.val)) hi hε hB hs hu hL
    ((Nat.cast_le.mpr h1).trans hI) hJ hsmall
  apply le_trans _ hc
  apply Nat.cast_le.mpr
  exact card_le_card (monotone_filter_right _ (fun a _ h => fun hf =>
    h (repair_span A he _ _ hf)))
end Steer
end

-- Real polynomials on a projected circle give finite Laurent sums.

noncomputable section
namespace Steer
open Finset Filter
open scoped Real Topology ComplexConjugate

open scoped Classical
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable [DecidableEq I] [DecidableEq J]
variable {M B H L t u x y δ ε : ℝ} {m N d n k l : ℕ}

def Trig (f : ℂ → ℂ) : Prop := ∃ (A : Type) (_ : Fintype A) (c : A → ℂ) (e : A → ℤ),
   ∀ z : ℂ, ‖z‖=1 → f z=∑ i,c i*z^(e i)

lemma Trig.plus {f g} (hf : Trig f) (hg : Trig g) : Trig (fun z => f z+g z) := by
  obtain ⟨A,tA,c,e,h⟩ := hf
  obtain ⟨D,tD,b,d,k⟩ := hg
  refine ⟨A ⊕ D,inferInstance,Sum.elim c b,Sum.elim e d,fun z hz => ?_⟩
  dsimp only
  rw [h z hz,k z hz,Fintype.sum_sum_type]
  rfl

lemma Trig.times {f g} (hf : Trig f) (hg : Trig g) : Trig (fun z => f z*g z) := by
  obtain ⟨A,tA,c,e,h⟩ := hf
  obtain ⟨D,tD,b,d,k⟩ := hg
  refine ⟨A × D,inferInstance,fun i => c i.1*b i.2,fun i => e i.1+d i.2,fun z hz => ?_⟩
  dsimp only
  rw [h z hz,k z hz,Fintype.sum_prod_type,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [zpow_add₀ (norm_ne_zero_iff.mp (by rw [hz];norm_num))]
  ring

lemma unit_inv {z : ℂ} (hz : ‖z‖=1) : z⁻¹=conj z := by
  apply inv_eq_of_mul_eq_one_right
  rw [Complex.mul_conj,← Complex.sq_norm,hz];norm_num

lemma trig_re : Trig (fun z => (z.re:ℂ)) := by
  refine ⟨Bool,inferInstance,fun _ => 1/2,fun b => if b then 1 else -1,fun z hz => ?_⟩
  rw [Fintype.sum_bool]
  simp only [ite_true,Bool.false_eq_true,ite_false,zpow_one,zpow_neg,unit_inv hz]
  have h := Complex.add_conj z
  push_cast at h;linear_combination (norm:=ring) -h/2

open Polynomial
lemma trig_poly (p : ℝ[X]) : Trig (fun z => Complex.ofReal (p.eval z.re)) := by
  induction p using Polynomial.induction_on with
  | C a => exact ⟨Unit,inferInstance,fun _ => a,fun _ => 0,by simp⟩
  | add p q hp hq => simpa using hp.plus hq
  | monomial n a ih =>
    convert ih.times trig_re using 1
    ext1 z
    simp [pow_succ,mul_assoc]
end Steer
end

-- The constant term cancels in a difference of two rotations, even if the rotations vary with the row.

noncomputable section
namespace Steer
open Finset Filter
open scoped Real Topology ComplexConjugate

open scoped Classical
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {z : S → J → ℂ} {a b : S → ℂ} {f : ℝ → ℝ}
variable {M B H L t u x y δ ε : ℝ} {m N d n k l : ℕ}

def powerSum (z : S → J → ℂ) (e : ℤ) (v : J → ℝ) (s : S) :=
  ∑ j,(v j:ℂ)*(z s j)^e
structure Ortho (z : S → J → ℂ) : Prop where
  unit : ∀ s j, ‖z s j‖=1
  bound : ∀ e : ℤ,e≠0 → ∀ v : J → ℝ, (∑ s,‖powerSum z e v s‖^2) ≤
    e.natAbs*(Fintype.card S:ℝ)*(∑ j,v j^2)

lemma harm_bound (hz : Ortho z) (ha : ∀ s,‖a s‖=1) (hb : ∀ s,‖b s‖=1)
    (v : J → ℝ) (c : ℂ) (e : ℤ) :
    (∑ s, ‖c*(a s^e-b s^e)*powerSum z e v s‖^2) ≤
      (2*‖c‖)^2*e.natAbs*Fintype.card S*(∑ j,v j^2) := by
  by_cases h : e=0
  · simp [h]
  refine le_trans (b:=∑ s,(2*‖c‖)^2*‖powerSum z e v s‖^2) (sum_le_sum fun s _ => ?_) ?_
  · simp only [norm_mul,mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have h1 := norm_sub_le (a s^e) (b s^e)
    rw [norm_zpow,norm_zpow,ha,hb,one_zpow] at h1
    nlinarith [mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) h1 2) (sq_nonneg ‖c‖)]
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (hz.bound e h v) (sq_nonneg _)).trans (le_of_eq (by ring))

def gap (z : S → J → ℂ) (f : ℝ → ℝ) (a b : S → ℂ) (s : S) (j : J) :=
  f (a s*z s j).re-f (b s*z s j).re
end Steer
end

noncomputable section
namespace Steer
open Finset Filter
open scoped Real Topology ComplexConjugate

open scoped Classical
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {z : S → J → ℂ} {a b : S → ℂ} {f : ℝ → ℝ}
variable {M B H L t u x y δ ε : ℝ} {m N d n k l : ℕ}

lemma trig_gap (hz : Ortho z) (ha : ∀ s,‖a s‖=1) (hb : ∀ s,‖b s‖=1)
    (v : J → ℝ) (s : S) (c : I → ℂ) (e : I → ℤ)
    (he : ∀ x : ℂ, ‖x‖=1 → (f x.re:ℂ)=∑ i,c i*x^(e i)) :
    ((∑ j,v j*gap z f a b s j : ℝ):ℂ) =
      ∑ i,c i*(a s^e i-b s^e i)*powerSum z (e i) v s := by
  unfold powerSum
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,gap,Complex.ofReal_sub,
    mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [he _ (by rw [norm_mul,ha,hz.unit,one_mul]), he _ (by rw [norm_mul,hb,hz.unit,one_mul]),
    ← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_zpow,mul_zpow];ring

def Stable (f : ℝ → ℝ) (B : ℝ) := ∀ {S J : Type} [Fintype S] [Fintype J]
    {z : S → J → ℂ} {a b : S → ℂ}, Ortho z → (∀ s, ‖a s‖=1) → (∀ s, ‖b s‖=1) →
    Bessel (gap z f a b) B
lemma trig_stable (hf : Trig (fun z => (f z.re:ℂ))) :
    ∃ B : ℝ,0≤B ∧ Stable f B := by
  obtain ⟨I,t,c,e,he⟩ := hf
  refine ⟨(Fintype.card I:ℝ)*(∑ i,(2*‖c i‖)^2*(e i).natAbs),
    by exact mul_nonneg (by positivity) (sum_nonneg fun i _ => by positivity),?_⟩
  intro S J _ _ z a b hz ha hb v
  let h s i := c i*(a s^e i-b s^e i)*powerSum z (e i) v s
  refine le_trans (b:=∑ s,(Fintype.card I:ℝ)*(∑ i, ‖h s i‖^2)) (sum_le_sum fun s _ => ?_) ?_
  · rw [← sq_abs,← Real.norm_eq_abs,← Complex.norm_real,trig_gap hz ha hb v s c e he]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
    simpa [h] using sum_mul_sq_le_sq_mul_sq univ (fun _ : I => (1:ℝ)) (fun i => ‖h s i‖)
  rw [← mul_sum,sum_comm]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (s:=univ) fun i _ =>
    harm_bound hz ha hb v (c i) (e i)) (by positivity : 0≤(Fintype.card I:ℝ))).trans ?_
  rw [← sum_mul,← sum_mul]
  exact le_of_eq (by ring)
end Steer
end

-- Approximate absolute value and a continuous regularization of the sign.

noncomputable section
namespace Steer
open Finset Filter
open scoped Real Topology ComplexConjugate

open scoped Classical
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {z : S → J → ℂ} {a b : S → ℂ} {f : ℝ → ℝ}
variable {M B H L t u x y δ ε : ℝ} {m N d n k l : ℕ}

def StableApprox (g : ℝ → ℝ) (ε B : ℝ) :=
  ∃ f : ℝ → ℝ,Stable f B ∧ ∀ x : ℝ,|x|≤1 → |f x-g x| ≤ ε

lemma approx (g : ℝ → ℝ) (hg : Continuous g) (hε : 0<ε) :
    ∃ B : ℝ, 0≤B ∧ StableApprox g ε B := by
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn (-1) 1 g hg.continuousOn ε hε
  obtain ⟨B,hB,hs⟩ := trig_stable (f:=fun x => p.eval x) (trig_poly p)
  exact ⟨B,hB,_,hs,fun x hx => (hp x (abs_le.mp hx)).le⟩

def sg (ε x : ℝ) := x/(|x|+ε)/2
lemma sg_cont (hε : 0<ε) : Continuous (sg ε) := by
  unfold sg;fun_prop (disch:=intro x;positivity)

lemma sg_quality (hε : 0<ε) (ha : ∀ t : ℝ,|t|≤1 → |f t-sg ε t| ≤ ε/2)
    (hx : |x|≤1) : |f x-f (-x)| ≤ 1+ε ∧ |x|-2*ε ≤ (f x-f (-x))*x := by
  have h1 := abs_le.mp (ha x hx)
  have h2 := abs_le.mp (ha (-x) (by rwa [abs_neg]))
  have hs : sg ε (-x) = -sg ε x := by unfold sg;rw [abs_neg];ring
  rw [hs] at h2
  have hp : 0 < |x|+ε := by positivity
  have hn : |sg ε x|≤1/2 := by
    rw [sg,abs_div,abs_div,abs_of_pos hp,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact div_le_div_of_nonneg_right ((div_le_iff₀ hp).mpr (by linarith)) (by norm_num)
  have h3 := abs_le.mp hn
  refine ⟨abs_le.mpr ⟨by linarith,by linarith⟩,?_⟩
  have h4 : |x|-ε ≤ (2*sg ε x)*x := by
    rw [sg,show 2*(x/(|x|+ε)/2)*x=|x|^2/(|x|+ε) by rw [sq_abs];ring,
      le_div_iff₀ hp]
    nlinarith
  have h5 : |(f x-f (-x)-2*sg ε x)*x| ≤ ε := by
    rw [abs_mul]
    exact (mul_le_mul (abs_le.mpr ⟨by linarith,by linarith⟩) hx (abs_nonneg _) hε.le).trans_eq (mul_one _)
  linarith [(abs_le.mp h5).1]
end Steer
end

-- Projection widths and the half-turn average.

noncomputable section
namespace Steer
open Finset Filter
open scoped Real Topology ComplexConjugate

open scoped Classical
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {z : S → J → ℂ} {a b : S → ℂ} {f : ℝ → ℝ}
variable {M B H L t u x y δ ε : ℝ} {m N d n k l : ℕ}

def rot (x : ℝ) := Complex.exp (x*Complex.I)
lemma rot_unit (x : ℝ) : ‖rot x‖=1 := Complex.norm_exp_ofReal_mul_I _
lemma mean (w : ℂ) (hw : ‖w‖=1) : (∫ x in (0:ℝ)..π, |(rot x*w).re|)=2 := by
  have ha : rot w.arg=w := by
    simpa [hw,rot] using Complex.norm_mul_exp_arg_mul_I w
  let y := w.arg+π/2
  have h1 : (fun x => |(rot x*w).re|)=(fun x => |Real.sin (x+y)|) := by
    ext1 x
    have h2 : rot x*w=rot (x+w.arg) := by
      conv_lhs => rhs;rw [← ha]
      simp [rot,add_mul,Complex.exp_add]
    rw [h2,rot,Complex.exp_ofReal_mul_I_re,← Real.cos_sub_pi_div_two,
      show x+y-π/2=x+w.arg by unfold y;ring]
  have h2 : Function.Periodic (fun x => |Real.sin x|) π :=
    fun x => by simp [Real.sin_add_pi]
  rw [h1,intervalIntegral.integral_comp_add_right (fun x => |Real.sin x|) y,
    zero_add,add_comm π y,h2.intervalIntegral_add_eq y 0,zero_add]
  calc
    _ = ∫ x in (0:ℝ)..π,Real.sin x := by
      apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_le Real.pi_pos.le]
      exact fun i hi => abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hi.1 hi.2)
    _ = _ := by rw [integral_sin,Real.cos_zero,Real.cos_pi];norm_num

def width (v : J → ℂ) (α : ℂ) := ∑ j, |(α*v j).re|
lemma width_mean (v : J → ℂ) (hv : ∀ j,‖v j‖=1) :
    (∫ x in (0:ℝ)..π, width v (rot x)) = (Fintype.card J:ℝ)*2 := by
  unfold width
  rw [intervalIntegral.integral_finsetSum]
  · simp only [mean _ (hv _),sum_const,card_univ,nsmul_eq_mul]
  intro i _
  exact Continuous.intervalIntegrable (by unfold rot;fun_prop) _ _
end Steer
end

noncomputable section
namespace Steer
open Finset Filter
open scoped Real Topology ComplexConjugate

open scoped Classical
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {z : S → J → ℂ} {a b : S → ℂ} {f : ℝ → ℝ}
variable {M B H L t u x y δ ε : ℝ} {m N d n k l : ℕ}

def value (v : J → ℂ) (w : J → ℝ) := ∑ j,(w j:ℂ)*v j
lemma proj_value (v : J → ℂ) (w : J → ℝ) (a : ℂ) :
    (a*value v w).re=∑ j,w j*(a*v j).re := by
  rw [value,mul_sum,Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_left_comm,Complex.re_ofReal_mul]

lemma dir (v : J → ℂ) (hv : ∀ j, ‖v j‖=1) : ∃ a b : ℂ,‖a‖=1 ∧ ‖b‖=1 ∧
    (2/π)*Fintype.card J ≤ width v a ∧ width v b ≤ (2/π)*Fintype.card J ∧
    ∀ w : J → ℝ,(∀ j, |w j|≤1) → ‖value v w‖ ≤ width v a := by
  have ht : (Metric.sphere (0:ℂ) 1).Nonempty := ⟨1,by simp⟩
  have hc : Continuous (width v) := by unfold width;fun_prop
  obtain ⟨a,ha,ham⟩ := (isCompact_sphere _ _).exists_isMaxOn ht hc.continuousOn
  obtain ⟨b,hb,hbm⟩ := (isCompact_sphere _ _).exists_isMinOn ht hc.continuousOn
  have hi : ∀ x, rot x ∈ Metric.sphere (0:ℂ) 1 := fun x => by simp [rot_unit]
  have hh : Continuous (fun x => width v (rot x)) := hc.comp (by unfold rot;fun_prop)
  refine ⟨a,b,by simpa using ha,by simpa using hb,?_,?_,?_⟩
  · have h1 := intervalIntegral.integral_mono_on (μ:=MeasureTheory.volume) Real.pi_pos.le
      (hh.intervalIntegrable _ _) (g:=fun _ => width v a)
      (continuous_const.intervalIntegrable _ _) (fun x _ => ham (hi x))
    rw [width_mean v hv,intervalIntegral.integral_const,sub_zero,smul_eq_mul] at h1
    rw [div_mul_eq_mul_div,div_le_iff₀ Real.pi_pos];linarith
  · have h1 := intervalIntegral.integral_mono_on (μ:=MeasureTheory.volume) Real.pi_pos.le
      (f:=fun _ => width v b) (continuous_const.intervalIntegrable _ _)
      (hh.intervalIntegrable _ _) (fun x _ => hbm (hi x))
    rw [width_mean v hv,intervalIntegral.integral_const,sub_zero,smul_eq_mul] at h1
    rw [div_mul_eq_mul_div,le_div_iff₀ Real.pi_pos];linarith
  intro w hw
  let c := rot (value v w).arg
  have h1 : c⁻¹*value v w=(‖value v w‖:ℂ) := by
    have hne : c≠0 := norm_ne_zero_iff.mp (by unfold c;rw [rot_unit];norm_num)
    apply mul_left_cancel₀ hne
    rw [← mul_assoc,mul_inv_cancel₀ hne,one_mul,mul_comm]
    exact (Complex.norm_mul_exp_arg_mul_I _).symm
  apply le_trans _ (ham (show c⁻¹ ∈ Metric.sphere (0:ℂ) 1 by simp [c,rot_unit]))
  have h2 := congrArg Complex.re h1
  rw [Complex.ofReal_re,proj_value] at h2
  rw [← h2]
  exact sum_le_sum fun j _ => (le_abs_self _).trans (by
    rw [abs_mul];exact mul_le_of_le_one_left (abs_nonneg _) (hw j))
end Steer
end

-- Control the upper and lower extremal scores except for a small proportion of rows.

noncomputable section
namespace Steer
open Finset Filter
open scoped Real Topology ComplexConjugate

open scoped Classical
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {z : S → J → ℂ} {a b : S → ℂ} {f : ℝ → ℝ}
variable {M B H L t u x y δ ε : ℝ} {m N d n k l : ℕ}

lemma real_le {x y : ℂ} (hx : ‖x‖=1) (hy : ‖y‖=1) : |(x*y).re| ≤ 1 :=
  (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul,hx,hy,one_mul])
lemma upper_bad (hz : Ortho z) (ha : ∀ s,‖a s‖=1) (hb : ∀ s,‖b s‖=1)
    (hl : ∀ s,width (z s) (b s) ≤ 2/π*Fintype.card J)
    (hε : 0<ε) (hJ : 0<(Fintype.card J:ℝ)) (hf : StableApprox (fun x => |x|) ε B)
    (hsmall : B≤ε^3*Fintype.card J) :
    ((univ.filter fun s => ¬ width (z s) (a s) ≤ (2/π+3*ε)*Fintype.card J).card:ℝ) ≤
      ε*Fintype.card S := by
  obtain ⟨f,hs,hf⟩ := hf
  have h1 := hs hz ha hb (fun _ => 1)
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] at h1
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos (mul_pos hε hJ))
  refine le_trans (bad_count (fun s => (∑ j,gap z f a b s j)^2) (fun _ => sq_nonneg _)
    (fun s => width (z s) (a s) ≤ (2/π+3*ε)*Fintype.card J) ?_) (h1.trans ?_)
  swap
  · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsmall
      (Nat.cast_nonneg _)) (Nat.cast_nonneg _)).trans (le_of_eq (by ring))
  intro s he
  apply pow_le_pow_left₀ (by positivity)
  have h2 : width (z s) (a s)-width (z s) (b s) ≤
      ∑ j,(gap z f a b s j+2*ε) := by
    rw [width,width,← sum_sub_distrib]
    apply sum_le_sum;intro j _
    unfold gap
    linarith [(abs_le.mp (hf _ (real_le (ha s) (hz.unit s j)))).1,
      (abs_le.mp (hf _ (real_le (hb s) (hz.unit s j)))).2]
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at h2
  linarith [hl s]
end Steer
end

noncomputable section
namespace Steer
open Finset Filter
open scoped Real Topology ComplexConjugate

open scoped Classical
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {z : S → J → ℂ} {a b : S → ℂ} {f : ℝ → ℝ}
variable {M B H L t u x y δ ε : ℝ} {m N d n k l : ℕ}

lemma sg_gap (hz : Ortho z) (ha : ∀ s,‖a s‖=1) (hε : 0<ε)
    (hf : ∀ x : ℝ,|x|≤1 → |f x-sg ε x| ≤ ε/2) (s : S) (j : J) :
    |gap z f a (-a) s j| ≤ 1+ε ∧
    |(a s*z s j).re|-2*ε ≤ gap z f a (-a) s j*(a s*z s j).re := by
  rw [gap,Pi.neg_apply,neg_mul,Complex.neg_re]
  exact sg_quality hε hf (real_le (ha s) (hz.unit s j))

lemma go_lower (hz : Ortho z) (ha : ∀ s,‖a s‖=1) (hε : 0<ε)
    (hf : ∀ x : ℝ,|x|≤1 → |f x-sg ε x| ≤ ε/2) (s : S)
    (h : (2/π)*Fintype.card J ≤ width (z s) (a s)) (w : J → ℝ)
    (hw : (∑ j, |w j-gap z f a (-a) s j|) ≤ 5*ε*Fintype.card J) :
    (2/π-7*ε)*Fintype.card J ≤ ‖value (z s) w‖ := by
  have hu := Complex.re_le_norm (a s*value (z s) w)
  rw [norm_mul,ha,one_mul,proj_value] at hu
  apply le_trans _ hu
  have hh : (∑ j,(|(a s*z s j).re|-2*ε-|w j-gap z f a (-a) s j|)) ≤
      ∑ j,w j*(a s*z s j).re := by
    apply sum_le_sum
    intro j _
    have h1 : |(w j-gap z f a (-a) s j)*(a s*z s j).re| ≤ |w j-gap z f a (-a) s j| := by
      rw [abs_mul];exact mul_le_of_le_one_right (abs_nonneg _) (real_le (ha s) (hz.unit _ _))
    linarith only [(sg_gap hz ha hε hf s j).2,(abs_le.mp h1).1]
  rw [sum_sub_distrib,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,← width] at hh
  linarith only [h,hw,hh]

def enough (v : J → ℂ) (A : Matrix I J ℝ) (ε : ℝ) :=
  (∀ w : J → ℝ,(∀ j, |w j|≤1) → ‖value v w‖ ≤ (2/π+ε)*Fintype.card J) ∧
  (∃ w : J → ℝ,(∀ j, |w j|≤1) ∧ (∀ i,(∑ j,A i j*w j)=0) ∧
    (2/π-ε)*Fintype.card J ≤ ‖value v w‖)
end Steer
end

noncomputable section
namespace Steer
open Finset Filter
open scoped Real Topology ComplexConjugate

open scoped Classical
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {z : S → J → ℂ} {a b : S → ℂ} {f : ℝ → ℝ}
variable {M B H L t u x y δ ε : ℝ} {m N d n k l : ℕ}

lemma few_bad [DecidableEq J] (hz : Ortho z) (A : Matrix I J ℝ)
    (hε : 0<ε) (hu : 7*ε≤x)
    (hL : 0<L) (hI : (Fintype.card I:ℝ) ≤ L) (hJ : 0<(Fintype.card J:ℝ))
    (hB : StableApprox (fun x => |x|) ε B) (hH : 0≤H)
    (hs : StableApprox (sg ε) (ε/2) H)
    (h1 : B≤ε^3*Fintype.card J) (h2 : 2*H*L^2 ≤ ε^4*Fintype.card J) :
    ((univ.filter fun s => ¬ enough (z s) A x).card:ℝ) ≤ 2*ε*Fintype.card S := by
  choose a b ha hb hh hl hw using fun s => dir (z s) (hz.unit s)
  obtain ⟨f,hf,happrox⟩ := hs
  have he := upper_bad hz ha hb hl hε hJ hB h1
  have hr := adjust A hε hH (hf hz ha (show ∀ i, ‖(-a) i‖=1 by simp [ha]))
    (fun s j => (sg_gap hz ha hε happrox s j).1) hL hI hJ h2
  let U := univ.filter fun s => ¬ width (z s) (a s) ≤ (2/π+3*ε)*Fintype.card J
  let V := univ.filter fun s => ¬ repair A (gap z f a (-a) s) ε
  have hsub : (univ.filter fun s => ¬ enough (z s) A x) ⊆ U ∪ V := by
    intro s h
    by_contra hn
    simp only [U,V,mem_union,mem_filter,mem_univ,true_and,not_or,not_not] at hn
    apply (mem_filter.mp h).2
    obtain ⟨g,hg,hg',hd⟩ := hn.2
    refine ⟨fun w h => (hw s w h).trans (hn.1.trans ?_),g,hg',hg,?_⟩
    · exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    exact (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)).trans
      (go_lower hz ha hε happrox s (hh s) g hd)
  have hle := (card_le_card hsub).trans (card_union_le U V)
  refine (Nat.cast_le.mpr hle).trans ?_
  rw [Nat.cast_add]
  exact (add_le_add he hr).trans (le_of_eq (by ring))
end Steer
end

-- Character orthogonality. Taking the kth power has fibers of size at most k.

noncomputable section
namespace Steer
open Finset Filter
open scoped Real Topology ComplexConjugate

open scoped Classical
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {z : S → J → ℂ} {a b : S → ℂ} {f : ℝ → ℝ}
variable {M B H L t u x y δ ε : ℝ} {m N d n k l : ℕ}

open DirichletCharacter
variable [Fact l.Prime]
lemma char_norm (χ : DirichletCharacter ℂ l) {x : ZMod l} (hx : x≠0) : ‖χ x‖=1 := by
  obtain ⟨u,rfl⟩ := isUnit_iff_ne_zero.mpr hx
  exact χ.unit_norm_eq_one u

lemma char_inv (χ : DirichletCharacter ℂ l) {x : ZMod l} (hx : x≠0) :
    conj (χ x) = χ (x⁻¹) := by
  rw [← unit_inv (char_norm χ hx)]
  exact inv_eq_of_mul_eq_one_right (by rw [← map_mul,mul_inv_cancel₀ hx,map_one])

lemma char_card : Fintype.card (DirichletCharacter ℂ l)=l.totient := by
  rw [← Nat.card_eq_fintype_card]
  exact card_eq_totient_of_hasEnoughRootsOfUnity ℂ l

lemma char_pair {x : ZMod l} (hx : x≠0) (y : ZMod l) :
    (∑ χ : DirichletCharacter ℂ l,conj (χ x)*χ y)=if x=y then (l.totient:ℂ) else 0 := by
  simp only [char_inv _ hx]
  exact sum_char_inv_mul_char_eq ℂ (isUnit_iff_ne_zero.mpr hx) y

lemma fibers (v : J → ZMod l) (hin : Function.Injective v) (hk : 0<k) (x : ZMod l) :
    (univ.filter fun i => v i^k=x).card ≤ k := by
  let P := Polynomial.X^k-Polynomial.C x
  have hs : (univ.filter fun i => v i^k=x).image v ⊆ P.roots.toFinset := by
    intro t ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    rw [Multiset.mem_toFinset,Polynomial.mem_roots (Polynomial.X_pow_sub_C_ne_zero hk _)]
    simpa [Polynomial.IsRoot,sub_eq_zero] using (mem_filter.mp hi).2
  have hh := card_le_card hs
  rw [card_image_of_injective _ hin] at hh
  exact hh.trans ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots_X_pow_sub_C hk x))
end Steer
end

noncomputable section
namespace Steer
open Finset Filter
open scoped Real Topology ComplexConjugate

open scoped Classical
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {z : S → J → ℂ} {a b : S → ℂ} {f : ℝ → ℝ}
variable {M B H L t u x y δ ε : ℝ} {m N d n k l : ℕ}

open DirichletCharacter
variable [Fact l.Prime]
def charTab (v : J → ZMod l) (χ : DirichletCharacter ℂ l) (j : J) := χ (v j)
lemma char_parseval (v : J → ZMod l) (hv : ∀ j,v j≠0) (r : J → ℝ) (k : ℕ) :
    (∑ χ, ‖powerSum (charTab v) k r χ‖^2)=
    (l.totient:ℝ)*∑ i, ∑ j, if v i^k=v j^k then r i*r j else 0 := by
  let f (χ : DirichletCharacter ℂ l) (i : J) := (r i:ℂ)*χ (v i^k)
  have h1 (χ) : ((‖powerSum (charTab v) k r χ‖^2:ℝ):ℂ)=
      ∑ i, ∑ j, conj (f χ i)*f χ j := by
    have h2 : powerSum (charTab v) k r χ=∑ j,f χ j := by
      simp only [powerSum,charTab,zpow_natCast,f,map_pow]
    rw [h2,Complex.sq_norm,← Complex.mul_conj,mul_comm,map_sum,sum_mul]
    exact sum_congr rfl fun i _ => mul_sum _ _ _
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,h1,Complex.ofReal_mul,Complex.ofReal_natCast]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  calc
    _ = (r i:ℂ)*r j*(∑ χ : DirichletCharacter ℂ l,conj (χ (v i^k))*χ (v j^k)) := by
      rw [mul_sum]
      refine sum_congr rfl fun χ _ => ?_
      simp only [f,map_mul,Complex.conj_ofReal];ring
    _ = _ := by rw [char_pair (pow_ne_zero k (hv i))];split <;> push_cast <;> ring

lemma char_ineq (v : J → ZMod l) (hin : Function.Injective v) (hk : 0<k) (r : J → ℝ) :
    (∑ i,∑ j,if v i^k=v j^k then r i*r j else 0) ≤ (k:ℝ)*∑ i,r i^2 := by
  let g (i j : J) := if v i^k=v j^k then r i^2 else 0
  have h1 : (∑ i,∑ j,g i j) ≤ (k:ℝ)*∑ i,r i^2 := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    unfold g
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    simp_rw [eq_comm (a:=v i^k)]
    exact_mod_cast fibers v hin hk (v i^k)
  have h2 : (∑ i,∑ j,g j i) ≤ (k:ℝ)*∑ i,r i^2 := by rw [sum_comm];exact h1
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ)<2)
  refine le_trans ?_ (le_trans (add_le_add h1 h2) (le_of_eq (by ring)))
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  unfold g;simp only [eq_comm (a:=v j^k)];split <;> nlinarith [sq_nonneg (r i-r j)]
end Steer
end

noncomputable section
namespace Steer
open Finset Filter
open scoped Real Topology ComplexConjugate

open scoped Classical
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {z : S → J → ℂ} {a b : S → ℂ} {f : ℝ → ℝ}
variable {M B H L t u x y δ ε : ℝ} {m N d n k l : ℕ}

open DirichletCharacter
variable [Fact l.Prime]
lemma char_ortho (v : J → ZMod l) (hv : ∀ j,v j≠0) (hin : Function.Injective v) :
    Ortho (charTab v) := by
  refine ⟨fun χ j => char_norm χ (hv j),?_⟩
  intro e he r
  have hh (χ) : ‖powerSum (charTab v) e r χ‖=‖powerSum (charTab v) e.natAbs r χ‖ := by
    rcases le_total 0 e with h|h
    · rw [Int.natCast_natAbs,abs_of_nonneg h]
    rw [Int.natCast_natAbs,abs_of_nonpos h]
    have h1 : powerSum (charTab v) (-e) r χ=conj (powerSum (charTab v) e r χ) := by
      rw [powerSum,powerSum,map_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [map_mul,Complex.conj_ofReal,zpow_neg,unit_inv]
      rw [norm_zpow]
      exact (congrArg (fun x : ℝ => x^e) (char_norm χ (hv j))).trans (one_zpow e)
    rw [h1,Complex.norm_conj]
  rw [sum_congr rfl (fun χ _ => congrArg (fun x : ℝ => x^2) (hh χ)),
    char_parseval v hv,char_card]
  refine (mul_le_mul_of_nonneg_left (char_ineq v hin (Int.natAbs_pos.mpr he) r)
    (Nat.cast_nonneg (α:=ℝ) l.totient)).trans ?_
  exact le_of_eq (by ring)

lemma tab_ortho (Q : Finset ℕ) (hq : ∀ j ∈ Q,0<j ∧ j<l) :
    Ortho (charTab (fun j : Q => (j.val:ZMod l))) := by
  have h1 (j : Q) := ZMod.val_natCast_of_lt (hq j.val j.property).2
  apply char_ortho
  · intro j he
    have hh := h1 j
    rw [he,ZMod.val_zero] at hh
    exact (hq _ j.property).1.ne hh
  intro i j he
  exact Subtype.ext ((h1 i).symm.trans ((congrArg ZMod.val he).trans (h1 j)))
end Steer
end

-- Enumerate the nontrivial characters, controlling the loss from omitting the trivial character.

noncomputable section
namespace Steer
open Finset Filter
open scoped Real Topology ComplexConjugate

open scoped Classical
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {z : S → J → ℂ} {a b : S → ℂ} {f : ℝ → ℝ}
variable {M B H L t u x y δ ε : ℝ} {m N d n k l : ℕ}

abbrev Pair := Σ l : ℕ,ZMod l → ℂ
def allowed (N : ℕ) (e : Pair) :=
  let l := e.1
  let χ := e.2
  N < l ∧ l < 2*N ∧ Nat.Prime l ∧ χ 0 = 0 ∧ χ 1 = 1 ∧
  (∀ x y, χ (x*y) = χ x * χ y) ∧ (∀ x, x ≠ 0 → ‖χ x‖ = 1) ∧
  (∃ x, x ≠ 0 ∧ χ x ≠ 1)
def pack (l : ℕ) (χ : DirichletCharacter ℂ l) : Pair := ⟨l,fun j => χ j⟩
lemma pack_inj (l : ℕ) : Function.Injective (pack l) := by
  intro χ ψ h
  have hh : (fun j => χ j) = (fun j => ψ j) := eq_of_heq (Sigma.mk.inj h).2
  exact MulChar.ext (fun i => congrFun hh i)

def block (l : ℕ) : Finset Pair := if h : l.Prime then
  let _ : Fact l.Prime := ⟨h⟩
  (univ.erase (1 : DirichletCharacter ℂ l)).image (pack l)
  else ∅

lemma block_eq [h : Fact l.Prime] :
    block l=(univ.erase (1 : DirichletCharacter ℂ l)).image (pack l) := by
  simp only [block,dite_eq_left h.out]

lemma blk_fst {e : Pair} (he : e ∈ block l) : e.1=l := by
  unfold block at he
  split at he
  · obtain ⟨χ,_,rfl⟩ := mem_image.mp he
    rfl
  simp at he

lemma blk_valid [h : Fact l.Prime] (hn : N<l) (hu : l<2*N)
    {e : Pair} (he : e ∈ block l) : allowed N e := by
  rw [block_eq] at he
  obtain ⟨χ,hχ,rfl⟩ := mem_image.mp he
  unfold allowed pack; dsimp only
  refine ⟨hn,hu,h.out,χ.map_nonunit (by simp),map_one χ,map_mul χ,fun _ => char_norm χ,?_⟩
  by_contra! hh
  apply (mem_erase.mp hχ).1
  apply MulChar.ext
  intro u
  exact (hh u u.ne_zero).trans (MulChar.one_apply u.isUnit).symm
end Steer
end

noncomputable section
namespace Steer
open Finset Filter
open scoped Real Topology ComplexConjugate

open scoped Classical
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {z : S → J → ℂ} {a b : S → ℂ} {f : ℝ → ℝ}
variable {M B H L t u x y δ ε : ℝ} {m N d n k l : ℕ}

def moduli (N : ℕ) := (Ioo N (2*N)).filter Nat.Prime
def pool (N : ℕ) := (moduli N).biUnion block
lemma pool_eq (N : ℕ) (e : Pair) : e ∈ pool N ↔ allowed N e := by
  rw [pool,mem_biUnion]
  constructor
  · rintro ⟨l,hl,h⟩
    obtain ⟨h1,h2⟩ := mem_filter.mp hl
    have : Fact l.Prime := ⟨h2⟩
    exact blk_valid (mem_Ioo.mp h1).1 (mem_Ioo.mp h1).2 h
  rcases e with ⟨l,g⟩
  unfold allowed
  dsimp only
  rintro ⟨h1,h2,hp,h0,ho,hm,_,x,hx,hg⟩
  have : Fact l.Prime := ⟨hp⟩
  let χ : DirichletCharacter ℂ l :=
    ⟨{toFun:=g,map_one':=ho,map_mul':=hm},by
      intro y hy
      have he : y=0 := by simpa using hy
      rw [he];exact h0⟩
  have hn : χ≠1 := by
    intro he
    apply hg
    change χ x=1
    rw [he,MulChar.one_apply (isUnit_iff_ne_zero.mpr hx)]
  exact ⟨l,mem_filter.mpr ⟨mem_Ioo.mpr ⟨h1,h2⟩,hp⟩,by
    rw [block_eq];exact mem_image.mpr ⟨χ,mem_erase.mpr ⟨hn,mem_univ _⟩,rfl⟩⟩

lemma block_disjoint (N : ℕ) :
    (↑(moduli N) : Set ℕ).PairwiseDisjoint block := by
  intro a _ b _ h
  exact disjoint_left.mpr fun e ha hb => h ((blk_fst ha).symm.trans (blk_fst hb))

lemma count_pool (P : Pair → Prop) [DecidablePred P]
    (hP : ∀ l ∈ moduli N, ((block l).filter (fun e => ¬ P e)).card ≤
      x*((block l).card:ℝ)) :
    (1-x)*(pool N).card ≤ (((pool N).filter P).card:ℝ) := by
  have he : ((pool N).filter (fun e => ¬ P e)) =
      (moduli N).biUnion (fun l => (block l).filter fun e => ¬ P e) := by
    ext e;simp [pool,mem_biUnion];grind
  have hd : (↑(moduli N) : Set ℕ).PairwiseDisjoint
      (fun l => (block l).filter fun e => ¬ P e) := by
    intro i hi j hj h
    exact Disjoint.mono (filter_subset _ _) (filter_subset _ _) (block_disjoint N hi hj h)
  have h1 : ((((pool N).filter (fun e => ¬ P e)).card):ℝ) ≤ x*(pool N).card := by
    rw [he,card_biUnion hd,pool,card_biUnion (block_disjoint N),Nat.cast_sum,Nat.cast_sum,mul_sum]
    exact sum_le_sum hP
  have h2 := congrArg (Nat.cast : ℕ → ℝ) (card_filter_add_card_filter_not (s:=pool N) P)
  rw [Nat.cast_add] at h2
  linarith
end Steer
end

noncomputable section
namespace Steer
open Finset Filter
open scoped Real Topology ComplexConjugate

open scoped Classical
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {z : S → J → ℂ} {a b : S → ℂ} {f : ℝ → ℝ}
variable {M B H L t u x y δ ε : ℝ} {m N d n k l : ℕ}

open DirichletCharacter
variable [Fact l.Prime]
lemma count_block (hc : 3≤l) (P : Pair → Prop) [DecidablePred P]
    (R : DirichletCharacter ℂ l → Prop) [DecidablePred R]
    (hR : ∀ χ,R χ → P (pack l χ)) (hε : 0<ε) (hx : 4*ε ≤ x)
    (hb : ((univ.filter fun χ => ¬ R χ).card:ℝ) ≤
      2*ε*Fintype.card (DirichletCharacter ℂ l)) :
    (((block l).filter fun e => ¬ P e).card:ℝ) ≤ x*(block l).card := by
  have hsub : ((block l).filter fun e => ¬ P e) ⊆
      (univ.filter fun χ => ¬ R χ).image (pack l) := by
    intro e he
    obtain ⟨h,hp⟩ := mem_filter.mp he
    rw [block_eq] at h
    obtain ⟨χ,_,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨χ,mem_filter.mpr ⟨mem_univ _,fun h => hp (hR χ h)⟩,rfl⟩
  have ht := Nat.totient_prime (Fact.out : l.Prime)
  have hcnt : Fintype.card (DirichletCharacter ℂ l) ≤ 2*(block l).card := by
    rw [block_eq,card_image_of_injective _ (pack_inj _),card_erase_of_mem (mem_univ _),
      card_univ,char_card,ht]
    omega
  have h1 := (card_le_card hsub).trans card_image_le
  refine (Nat.cast_le.mpr h1).trans (hb.trans ?_)
  have h2 : (Fintype.card (DirichletCharacter ℂ l):ℝ) ≤ 2*(block l).card := by exact_mod_cast hcnt
  linarith only [mul_le_mul_of_nonneg_left h2 hε.le,
    mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg (α:=ℝ) (block l).card)]
end Steer
end

-- Return to the sample and its constraints.

noncomputable section
namespace Steer
open Finset Filter
open scoped Real Topology ComplexConjugate

open scoped Classical
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {z : S → J → ℂ} {a b : S → ℂ} {f : ℝ → ℝ}
variable {M B H L t u x y δ ε : ℝ} {m N d n k l : ℕ}

variable (Q : Finset ℕ) (C : Fin m → ℕ → Bool)
def rows : Matrix (Option (Fin m)) Q ℝ := Matrix.of fun i j => match i with
  | none => 1
  | some k => if C k j.val then 1 else 0
def tab (l : ℕ) [Fact l.Prime] (χ : DirichletCharacter ℂ l) := charTab (fun j : Q => (j.val:ZMod l)) χ
def ok (w : ℕ → ℝ) :=
  (∀ q ∈ Q, |w q| ≤ 1) ∧ (∑ q ∈ Q, w q) = 0 ∧
  (∀ i, (∑ q ∈ Q, if C i q then w q else 0) = 0)
def score (e : Pair) (w : ℕ → ℝ) :=
  ‖∑ q ∈ Q, (w q:ℂ)*e.2 (q : ZMod e.1)‖ / Q.card
def good (ε : ℝ) (e : Pair) :=
  (∀ w, ok Q C w → score Q e w ≤ 2/π+ε) ∧ (∃ w, ok Q C w ∧ 2/π-ε ≤ score Q e w)

variable [Fact l.Prime]
lemma score_eq (χ : DirichletCharacter ℂ l) (w : ℕ → ℝ) :
    score Q (pack l χ) w= ‖value (tab Q l χ) (fun j => w j.val)‖ / Q.card := by
  unfold score pack value tab charTab
  rw [← sum_attach Q]
  rfl

lemma transfer (χ : DirichletCharacter ℂ l) (hq : 0<(Q.card:ℝ))
    (hr : enough (tab Q l χ) (rows Q C) ε) : good Q C ε (pack l χ) := by
  obtain ⟨hu,w,hw,he,hl⟩ := hr
  rw [Fintype.card_coe] at hu hl
  constructor
  · intro u h
    rw [score_eq,div_le_iff₀ hq]
    exact hu _ (fun j => h.1 _ j.property)
  let g (j : ℕ) := if h : j ∈ Q then w ⟨j,h⟩ else 0
  have hg (j : Q) : g j.val=w j := by simp [g]
  refine ⟨g,⟨?_,?_,?_⟩,?_⟩
  · exact fun j hj => by simpa [g,hj] using hw ⟨j,hj⟩
  · rw [← sum_attach Q]
    simpa [rows,hg] using he none
  · intro i
    rw [← sum_attach Q]
    simpa [rows,hg,ite_mul] using he (some i)
  rw [score_eq,le_div_iff₀ hq]
  simpa only [hg] using hl
end Steer
end

-- The allowed number of constraints is negligible on the square root scale.

noncomputable section
namespace Steer
open Finset Filter
open scoped Real Topology ComplexConjugate

open scoped Classical
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {z : S → J → ℂ} {a b : S → ℂ} {f : ℝ → ℝ}
variable {M B H L t u x y δ ε : ℝ} {m N d n k l : ℕ}

lemma power_scale (hδ : 0<δ) (hC : 0<x) :
    ∀ᶠ N : ℕ in atTop, x*((N:ℝ)^(1/2-δ))^2 ≤ N/(Real.log N)^2/10 := by
  have h1 := (isLittleO_log_rpow_rpow_atTop 2 (show 0<2*δ by positivity)).bound
    (show 0<1/(10*x) by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h1,eventually_ge_atTop 2] with N hh hN
  have hn : (1:ℝ)<N := by exact_mod_cast hN
  have hp : 0<(N:ℝ) := by linarith
  have hl := Real.log_pos hn
  rw [Real.rpow_two,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg _),abs_of_pos (by positivity)] at hh
  have ha : ((N:ℝ)^(1/2-δ))^2*(N:ℝ)^(2*δ)=N := by
    rw [← Real.rpow_mul_natCast hp.le,← Real.rpow_add hp]
    push_cast
    rw [show (1/2-δ)*2+2*δ=1 by ring,Real.rpow_one]
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<10),le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left hh (by positivity)).trans ?_
  calc
    _ = ((N:ℝ)^(1/2-δ))^2*N^(2*δ) := by field_simp
    _ ≤ _ := ha.le

lemma scales (hδ : 0<δ) (hd : δ<1/2) (hε : 0<ε) (hB : 0≤B) (hH : 0≤H) :
    ∃ N₀ : ℕ, 8≤N₀ ∧ ∀ N : ℕ,N₀≤N → ∀ Q : Finset ℕ,
      (N:ℝ)/(Real.log N)^2/10 ≤ Q.card →
      ∀ m : ℕ,(m:ℝ) ≤ (N:ℝ)^(1/2-δ) →
      0<(Q.card:ℝ) ∧ B≤ε^3*Q.card ∧ 2*H*((m:ℝ)+1)^2 ≤ ε^4*Q.card := by
  let C := B/ε^3+8*H/ε^4+1
  have hc : 0<C := by unfold C;positivity
  obtain ⟨n,hn⟩ := eventually_atTop.1 (power_scale hδ hc)
  refine ⟨max n 8,le_max_right _ _,?_⟩
  intro N hN Q hQ m hm
  have h1 := (hn N (by omega)).trans hQ
  have h2 : 1 ≤ (N:ℝ)^(1/2-δ) :=
    Real.one_le_rpow (by exact_mod_cast (by omega : 1≤N)) (by linarith)
  have h3 : C ≤ Q.card := (le_mul_of_one_le_right hc.le (by nlinarith)).trans h1
  refine ⟨hc.trans_le h3,?_,?_⟩
  · rw [mul_comm,← div_le_iff₀ (by positivity)]
    exact (show B/ε^3≤C by unfold C; have : 0≤8*H/ε^4 := (by positivity);linarith).trans h3
  rw [mul_comm (ε^4),← div_le_iff₀ (by positivity)]
  have h4 : 8*H/ε^4 ≤ C := by unfold C;have : 0≤B/ε^3 := (by positivity);linarith
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right h4 (sq_nonneg _)).trans h1)
  rw [div_mul_eq_mul_div,div_le_div_iff_of_pos_right (by positivity)]
  have h5 := pow_le_pow_left₀ (by positivity : 0≤(m:ℝ)+1)
    (show (m:ℝ)+1≤2*(N:ℝ)^(1/2-δ) by linarith) 2
  linarith only [mul_le_mul_of_nonneg_left h5 hH]
end Steer
end

noncomputable section
namespace Steer
open Finset Filter
open scoped Real Topology ComplexConjugate

open scoped Classical
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {z : S → J → ℂ} {a b : S → ℂ} {f : ℝ → ℝ}
variable {M B H L t u x y δ ε : ℝ} {m N d n k l : ℕ}

lemma finish (Q : Finset ℕ) (C : Fin m → ℕ → Bool)
    (hn : 8≤N) (hq : ∀ j ∈ Q,0<j ∧ j<N)
    (hε : 0<ε) (hu : 7*ε≤x)
    (hB : StableApprox (fun x => |x|) ε B) (hH : 0≤H)
    (hs : StableApprox (sg ε) (ε/2) H)
    (hJ : 0<(Q.card:ℝ)) (h1 : B≤ε^3*Q.card) (h2 : 2*H*((m:ℝ)+1)^2 ≤ ε^4*Q.card) :
    (1-x)*(pool N).card ≤ (((pool N).filter (good Q C x)).card:ℝ) := by
  apply count_pool
  intro l hl
  obtain ⟨h3,h4⟩ := mem_filter.mp hl
  obtain ⟨h5,_⟩ := mem_Ioo.mp h3
  have : Fact l.Prime := ⟨h4⟩
  let v (j : Q) := (j.val:ZMod l)
  have hv := tab_ortho Q (l:=l) fun j hj => ⟨(hq j hj).1,(hq j hj).2.trans h5⟩
  apply count_block (by linarith only [hn,h5]) _ (fun χ => enough (charTab v χ) (rows Q C) x)
    (fun χ => transfer Q C χ hJ) hε (by linarith)
  rw [← Fintype.card_coe] at hJ h1 h2
  exact few_bad hv (rows Q C) hε hu (by positivity : 0 < (m:ℝ)+1)
    (by simp) hJ hB hH hs h1 h2
end Steer
end


theorem Conjectures.TriangleLogSaving.Us02 : (open scoped Classical in
let rough := fun n x : ℕ => ∀ p ∈ Finset.Icc 2 n, Nat.Prime p → p^3 ≤ n → ¬ p ∣ x
let sample := fun N : ℕ => (Finset.range N).filter fun q =>
 N < 2*q ∧ 4*q ≤ 3*N ∧ Nat.Prime q ∧ rough N (N-q)
let Pair := Σ l : ℕ, ZMod l → ℂ
let mem := fun (N : ℕ) (e : Pair) =>
 let l := e.1
 let χ := e.2
 N < l ∧ l < 2*N ∧ Nat.Prime l ∧ χ 0 = 0 ∧ χ 1 = 1 ∧
 (∀ x y, χ (x*y) = χ x * χ y) ∧ (∀ x, x ≠ 0 → ‖χ x‖ = 1) ∧
 (∃ x, x ≠ 0 ∧ χ x ≠ 1)
let val := fun (e : Pair) (q : ℕ) => e.2 (q : ZMod e.1)
∀ δ : ℝ, 0 < δ → δ < 1/2 →
∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, 8 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → Even N →
let Q := sample N
let M : ℝ := Q.card
(N:ℝ)/(Real.log N)^2/10 ≤ M →
∃ X : Finset Pair, (∀ e, e ∈ X ↔ mem N e) ∧
∀ m : ℕ, (m:ℝ) ≤ (N:ℝ)^(1/2-δ) → ∀ B : Fin m → ℕ → Bool,
let ok := fun w : ℕ → ℝ =>
 (∀ q ∈ Q, |w q| ≤ 1) ∧ (∑ q ∈ Q, w q) = 0 ∧
 (∀ i, (∑ q ∈ Q, if B i q then w q else 0) = 0)
let score := fun (e : Pair) (w : ℕ → ℝ) => ‖∑ q ∈ Q, (w q:ℂ)*val e q‖ / M
let good := fun e =>
 (∀ w, ok w → score e w ≤ 2/Real.pi+ε) ∧ (∃ w, ok w ∧ 2/Real.pi-ε ≤ score e w)
(1-ε)*X.card ≤ ((X.filter good).card:ℝ)) := by
  classical
  intro rough sample Pair mem val δ hδ hd ε hε
  let η := ε/10
  have hη : 0<η := by unfold η;positivity
  obtain ⟨B,hB,hb⟩ := Steer.approx (fun x => |x|) (by fun_prop) hη
  obtain ⟨H,hH,hs⟩ := Steer.approx (Steer.sg η) (Steer.sg_cont hη) (show 0 < η/2 by positivity)
  obtain ⟨N₀,hN₀,hN⟩ := Steer.scales hδ hd hη hB hH
  refine ⟨N₀,hN₀,?_⟩
  intro N hn _ Q M hm
  refine ⟨Steer.pool N,Steer.pool_eq N,?_⟩
  intro m h C
  obtain ⟨hp,h1,h2⟩ := hN N hn Q hm m h
  have hq : ∀ j ∈ Q,0<j ∧ j<N := by
    intro j hj
    obtain ⟨hj,hj',_⟩ := Finset.mem_filter.mp hj
    exact ⟨by omega,Finset.mem_range.mp hj⟩
  intro ok score good
  have hfinal := Steer.finish Q C (hN₀.trans hn) hq hη (by unfold η;linarith only [hε] : 7*η≤ε)
    hb hH hs hp h1 h2
  have he : (Steer.pool N).filter (Steer.good Q C ε) = (Steer.pool N).filter good :=
    Finset.filter_congr fun e _ => by rfl
  rw [he] at hfinal
  exact hfinal
