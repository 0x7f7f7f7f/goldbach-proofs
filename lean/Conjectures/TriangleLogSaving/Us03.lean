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

-- Reserve a small set of coordinates. Its subset sum convolution damps the remaining large angles.

noncomputable section
namespace Steer.Exact
open Finset Filter
open scoped Real Topology ComplexConjugate
open scoped Classical
variable {G : Type} [AddCommGroup G] [Fintype G] {J : Type} [Fintype J]
variable {N K n i j : ℕ} {t x y δ ε H T M : ℝ}

def angle (χ : AddChar G ℂ) (g : G) := Complex.arg (χ g)
omit [Fintype G] in
lemma angle_bd (χ : AddChar G ℂ) (g : G) : |angle χ g|≤π :=
  abs_le.mpr ⟨(Complex.neg_pi_lt_arg _).le,Complex.arg_le_pi _⟩
lemma angle_exp (χ : AddChar G ℂ) (g : G) :
    Complex.exp ((angle χ g : ℂ)*Complex.I) = χ g := by
  simpa [angle, AddChar.norm_apply] using Complex.norm_mul_exp_arg_mul_I (χ g)
lemma angle_re (χ : AddChar G ℂ) (g : G) : (χ g).re = Real.cos (angle χ g) := by
  exact (by simpa [Complex.exp_ofReal_mul_I_re] using congrArg Complex.re (angle_exp χ g).symm)
lemma half_norm (χ : AddChar G ℂ) (g : G) :
    ‖(1+χ g)/2‖^2 ≤ 1-angle χ g^2/16 := by
  have h1 := Real.mul_le_sin (x:=|angle χ g|/2) (by positivity) (by linarith [angle_bd χ g])
  have h2 : |angle χ g|/4 ≤ Real.sin (|angle χ g|/2) := by
    apply le_trans _ h1
    field_simp
    nlinarith [abs_nonneg (angle χ g),Real.pi_lt_four]
  have h3 := sq_le_sq₀ (by positivity : 0≤|angle χ g|/4) ((by positivity : 0≤|angle χ g|/4).trans h2) |>.mpr h2
  have h4 := Real.cos_two_mul (|angle χ g|/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ)≠0),Real.cos_abs,← angle_re] at h4
  have hz := Complex.sq_norm (χ g)
  rw [AddChar.norm_apply,one_pow,Complex.normSq_apply] at hz
  rw [norm_div,Complex.norm_ofNat,div_pow,Complex.sq_norm,Complex.normSq_apply,
    Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im]
  rw [div_pow,sq_abs] at h3
  linarith [Real.sin_sq_add_cos_sq (|angle χ g|/2)]
end Steer.Exact
end

noncomputable section
namespace Steer.Exact
open Finset Filter
open scoped Real Topology ComplexConjugate
open scoped Classical
variable {G : Type} [AddCommGroup G] [Fintype G] {J : Type} [Fintype J]
variable {N K n i j : ℕ} {t x y δ ε H T M : ℝ}
variable {b : ℕ → G} {R D Q : Finset ℕ}

def wt (b : ℕ → G) (R : Finset ℕ) (χ : AddChar G ℂ) :=
  ∏ j ∈ R, ‖(1+χ (b j))/2‖^2
def mass (b : ℕ → G) (R : Finset ℕ) := ∑ χ, wt b R χ
omit [Fintype G] in
lemma wt_nn (b : ℕ → G) (R : Finset ℕ) (χ : AddChar G ℂ) : 0 ≤ wt b R χ :=
  prod_nonneg fun _ _ => sq_nonneg _
lemma mass_one (b : ℕ → G) (R : Finset ℕ) : 1 ≤ mass b R := by
  have h := single_le_sum (f:=wt b R) (fun _ _ => wt_nn b R _) (mem_univ 0)
  have h0 : wt b R 0 = 1 := by
    simp [wt,AddChar.zero_apply,show (1:ℂ)+1=2 by norm_num]
  exact h0 ▸ h
lemma choose_R (b : ℕ → G) (Q : Finset ℕ) (_ht : 0<t) :
    ∃ R ⊆ Q, t*R.card ≤ Real.log (Fintype.card G) ∧
      ∀ j ∈ Q \ R, (∑ χ, wt b R χ * angle χ (b j)^2) ≤ 16*t*mass b R := by
  let f := fun R => mass b R * Real.exp (t*R.card)
  obtain ⟨R,hR,hmin⟩ := exists_min_image Q.powerset f ⟨∅,mem_powerset.mpr (empty_subset _)⟩
  refine ⟨R,mem_powerset.mp hR,?_,?_⟩
  · have hh := hmin ∅ (mem_powerset.mpr (empty_subset _))
    have h0 : f ∅ = Fintype.card G := by simp [f,mass,wt,AddChar.card_eq]
    rw [h0] at hh
    apply (Real.le_log_iff_exp_le (by positivity)).mpr
    exact le_trans (le_mul_of_one_le_left (Real.exp_pos _).le (mass_one b R)) hh
  intro j hj
  obtain ⟨hj,hj'⟩ := mem_sdiff.mp hj
  have hm := hmin (insert j R) (mem_powerset.mpr (insert_subset hj (mem_powerset.mp hR)))
  simp only [f,card_insert_of_notMem hj',Nat.cast_add,Nat.cast_one,mul_add,mul_one,Real.exp_add,
    ← mul_assoc] at hm
  have hmul : mass b R * Real.exp (-t) ≤ mass b (insert j R) := by
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    apply le_of_mul_le_mul_right _ (Real.exp_pos (t*R.card))
    convert hm using 1
    ring
  have hh : (∑ χ, wt b R χ * angle χ (b j)^2) ≤
      16*mass b R-16*mass b (insert j R) := by
    simp only [mass,mul_sum,← sum_sub_distrib]
    apply sum_le_sum
    intro χ _
    rw [show wt b (insert j R) χ = ‖(1+χ (b j))/2‖^2 * wt b R χ from prod_insert hj']
    nlinarith only [mul_le_mul_of_nonneg_right (half_norm χ (b j)) (wt_nn b R χ)]
  linarith only [hh,hmul,mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-t)) (by linarith [mass_one b R] : 0 ≤ mass b R)]
end Steer.Exact
end

-- At least half the sign patterns give simultaneous control of all short sums.

noncomputable section
namespace Steer.Exact
open Finset Filter
open scoped Real Topology ComplexConjugate
open scoped Classical
variable {G : Type} [AddCommGroup G] [Fintype G] {J : Type} [Fintype J]
variable {N K n i j : ℕ} {t x y δ ε H T M : ℝ}
variable {b : ℕ → G} {R D Q : Finset ℕ}

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
def sign (b : Bool) : ℝ := if b then 1 else -1
lemma abs_sign (b : Bool) : |sign b|=1 := by cases b <;> simp [sign]
lemma sq_sign (b : Bool) : sign b*sign b=1 := by cases b <;> simp [sign]

def score (v : ι → ℝ) (σ : ι → Bool) := ∑ i, sign (σ i)*v i
lemma mgf (v : ι → ℝ) :
    (∑ σ, Real.exp (score v σ)) ≤ (Fintype.card (ι → Bool):ℝ)*Real.exp (∑ i, v i^2/2) := by
  simp only [score,Real.exp_sum]
  rw [← Fintype.prod_sum (κ:=fun _ : ι => Bool) (fun i b => Real.exp (sign b*v i))]
  rw [Fintype.card_fun,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat,
    ← card_univ (α:=ι),← prod_const,← prod_mul_distrib]
  apply prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => (Real.exp_pos _).le)
  intro i _
  rw [Fintype.sum_bool]
  have h1 := Real.cosh_le_exp_half_sq (v i)
  rw [Real.cosh_eq] at h1
  simp only [sign,Bool.false_eq_true,ite_false,ite_true,one_mul,neg_mul]
  linarith


lemma tilt_mgf (v : Fin K → ℝ) (h : T*(∑ i,v i^2) ≤ 1) (hT : 0<T)
    (z : ℝ) (hz : z^2=T^2) :
    (∑ σ, Real.exp (z*score v σ)) ≤ (2:ℝ)^K*Real.exp (T/2) := by
  have hm := mgf (fun i => z*v i)
  have he (σ : Fin K → Bool) : score (fun i => z*v i) σ = z*score v σ := by
    simp only [score,mul_sum]
    exact sum_congr rfl fun i _ => mul_left_comm _ _ _
  simp only [he,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,
    mul_pow,hz,← sum_div,← mul_sum] at hm
  exact hm.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (by nlinarith only [mul_le_mul_of_nonneg_left h hT.le])) (by positivity))

lemma bad_score (v : Fin K → ℝ) (h : T*(∑ i,v i^2) ≤ 1) (hT : 0<T) :
    ((univ.filter fun σ => 1 < |score v σ|).card:ℝ)*Real.exp T ≤
    2*((2:ℝ)^K*Real.exp (T/2)) := by
  let s := univ.filter fun σ => 1 < |score v σ|
  have hb : (∑ _σ ∈ s, Real.exp T) ≤
      ∑ σ, (Real.exp (T*score v σ)+Real.exp (-T*score v σ)) := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun _ _ _ => by positivity))
    apply sum_le_sum
    intro σ hσ
    rcases lt_abs.mp (mem_filter.mp hσ).2 with hh|hh
    · exact le_add_of_le_of_nonneg (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)
    · exact le_add_of_nonneg_of_le (by positivity) (Real.exp_le_exp.mpr (by nlinarith))
  rw [sum_const,nsmul_eq_mul,sum_add_distrib] at hb
  rw [two_mul]
  exact hb.trans (add_le_add (tilt_mgf _ h hT T rfl) (tilt_mgf _ h hT (-T) (neg_sq _)))
end Steer.Exact
end

noncomputable section
namespace Steer.Exact
open Finset Filter
open scoped Real Topology ComplexConjugate
open scoped Classical
variable {G : Type} [AddCommGroup G] [Fintype G] {J : Type} [Fintype J]
variable {N K n i j : ℕ} {t x y δ ε H T M : ℝ}
variable {b : ℕ → G} {R D Q : Finset ℕ}

lemma safe_score (v : J → Fin K → ℝ) (hT : 0<T)
    (hsize : 4*(Fintype.card J:ℝ)*Real.exp (T/2)<Real.exp T) :
    ∃ S : Finset (Fin K → Bool), 2^K ≤ 2*S.card ∧
      ∀ σ ∈ S, ∀ j : J, T*(∑ i,v j i^2) ≤ 1 → |score (v j) σ| ≤ 1 := by
  let W := univ.filter fun j : J => T*(∑ i,v j i^2) ≤ 1
  let B := fun j => univ.filter fun σ => 1 < |score (v j) σ|
  let U := W.biUnion B
  have hu : (U.card:ℝ)*Real.exp T ≤
      Fintype.card J*(2*((2:ℝ)^K*Real.exp (T/2))) := by
    calc
      _ ≤ ((∑ j ∈ W, (B j).card:ℕ):ℝ)*Real.exp T := by
        gcongr;exact card_biUnion_le
      _ ≤ ∑ _j ∈ W, 2*((2:ℝ)^K*Real.exp (T/2)) := by
        rw [Nat.cast_sum,sum_mul]
        exact sum_le_sum fun j hj => bad_score _ (mem_filter.mp hj).2 hT
      _ ≤ _ := by rw [sum_const,nsmul_eq_mul];gcongr;exact card_le_univ _
  have h2 : 2*U.card ≤ 2^K := by
    have hh : 2*(U.card:ℝ) ≤ 2^K := by
      apply le_of_mul_le_mul_right _ (Real.exp_pos T)
      linarith only [hu,mul_le_mul_of_nonneg_left hsize.le (by positivity : (0:ℝ)≤2^K)]
    exact_mod_cast hh
  refine ⟨univ \ U,?_,?_⟩
  · rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fun,Fintype.card_bool,
      Fintype.card_fin]
    omega
  intro σ hσ j hj
  exact le_of_not_gt fun hgt => (mem_sdiff.mp hσ).2 (mem_biUnion.mpr
    ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩,mem_filter.mpr ⟨mem_univ _,hgt⟩⟩)
end Steer.Exact
end

-- A collision of subset codes forces an exact real relation on the surviving coordinates.

noncomputable section
namespace Steer.Exact
open Finset Filter
open scoped Real Topology ComplexConjugate
open scoped Classical
variable {G : Type} [AddCommGroup G] [Fintype G] {J : Type} [Fintype J]
variable {N K n i j : ℕ} {t x y δ ε H T M : ℝ}
variable {b : ℕ → G} {R D Q : Finset ℕ}

lemma exp_zero (h : |x|<2*π) (he : Complex.exp ((x:ℂ)*Complex.I)=1) : x=0 := by
  have he' : Circle.exp x = Circle.exp 0 := by
    apply Subtype.ext
    simpa [Circle.coe_exp] using he
  obtain ⟨hl,hu⟩ := abs_lt.mp h
  rcases le_total x 0 with hx|hx
  · exact Circle.exp_injOn_Icc (a:=x) (b:=0) (by linarith) ⟨le_rfl,hx⟩ ⟨hx,le_rfl⟩ he'
  · exact Circle.exp_injOn_Icc (a:=0) (b:=x) (by linarith) ⟨hx,le_rfl⟩ ⟨le_rfl,hx⟩ he'

def code (F : Fin K → AddChar G ℂ) (σ : Fin K → Bool) :=
  ∑ i, if σ i then F i else 0
def vAt (F : Fin K → AddChar G ℂ) (g : G) (n : ℕ) (i : Fin K) :=
  if i.val<n then angle (F i) g else 0
def bit (c : Bool) : ℝ := if c then 1 else 0
def phase (F : Fin K → AddChar G ℂ) (σ : Fin K → Bool) (g : G) :=
  ∑ i, bit (σ i)*angle (F i) g
lemma code_exp (F : Fin K → AddChar G ℂ) (σ : Fin K → Bool) (g : G) :
    Complex.exp ((phase F σ g:ℂ)*Complex.I) = code F σ g := by
  rw [code,phase,Complex.ofReal_sum,sum_mul,Complex.exp_sum,AddChar.sum_apply]
  apply prod_congr rfl
  intro i _
  cases h : σ i <;> simp [bit,angle_exp,AddChar.zero_apply]

omit [Fintype G] in
lemma phase_decomp (F : Fin K → AddChar G ℂ) (g : G) (σ τ : Fin K → Bool)
    (k : Fin K) (hl : ∀ i, k < i → σ i=τ i) :
    phase F σ g-phase F τ g =
    (score (vAt F g k.val) σ - score (vAt F g k.val) τ)/2 +
    (bit (σ k)-bit (τ k))*angle (F k) g := by
  have hb : ∀ u, sign u = 2*bit u-1 := by intro u;cases u <;> norm_num [sign,bit]
  have hs : (bit (σ k)-bit (τ k))*angle (F k) g =
      ∑ i, if k=i then (bit (σ i)-bit (τ i))*angle (F i) g else 0 := by simp
  rw [phase,phase,score,score,hs,← sum_sub_distrib,← sum_sub_distrib,sum_div,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rcases lt_trichotomy i k with h|h|h
  · simp [vAt,Fin.lt_def.mp h,ne_of_gt h,hb];ring
  · subst i;simp [vAt];ring
  · simp [hl _ h,ne_of_lt h]
end Steer.Exact
end

noncomputable section
namespace Steer.Exact
open Finset Filter
open scoped Real Topology ComplexConjugate
open scoped Classical
variable {G : Type} [AddCommGroup G] [Fintype G] {J : Type} [Fintype J]
variable {N K n i j : ℕ} {t x y δ ε H T M : ℝ}
variable {b : ℕ → G} {R D Q : Finset ℕ}

lemma collision (F : Fin K → AddChar G ℂ) (g : G) (σ τ : Fin K → Bool)
    (k : Fin K) (hl : ∀ i, k < i → σ i=τ i) (hc : code F σ = code F τ)
    (hs : |score (vAt F g k.val) σ| ≤ 1)
    (ht : |score (vAt F g k.val) τ| ≤ 1) :
    (∑ i : Fin K, (if i.val<k.val then bit (σ i)-bit (τ i) else 0)*angle (F i) g) = -(bit (σ k)-bit (τ k))*angle (F k) g := by
  have hd := phase_decomp F g σ τ k hl
  have hu : |(bit (σ k)-bit (τ k))*angle (F k) g| ≤ π := by
    rw [abs_mul]
    apply le_trans _ (angle_bd (F k) g)
    refine mul_le_of_le_one_left (abs_nonneg _) ?_
    cases σ k <;> cases τ k <;> norm_num [bit]
  have he : phase F σ g-phase F τ g = 0 := by
    apply exp_zero
    · rw [hd]
      apply lt_of_le_of_lt (abs_add_le _ _)
      rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
      linarith [abs_sub _ _ |>.trans (add_le_add hs ht),Real.pi_gt_three]
    rw [Complex.ofReal_sub,sub_mul,Complex.exp_sub,code_exp,code_exp,hc,
      div_self (by exact fun h => by simpa [h] using AddChar.norm_apply (code F τ) g)]
  have h2 : ∀ u, sign u = 2*bit u-1 := by intro u;cases u <;> norm_num [sign,bit]
  have h3 : (∑ i : Fin K, (if i.val<k.val then bit (σ i)-bit (τ i) else 0)*angle (F i) g) =
      (score (vAt F g k.val) σ - score (vAt F g k.val) τ)/2 := by
    rw [score,score,← sum_sub_distrib,sum_div]
    apply sum_congr rfl
    intro i _
    by_cases h : i.val<k.val <;> simp [vAt,h,h2];ring
  rw [h3]
  linarith only [hd,he]
end Steer.Exact
end

noncomputable section
namespace Steer.Exact
open Finset Filter
open scoped Real Topology ComplexConjugate
open scoped Classical
variable {G : Type} [AddCommGroup G] [Fintype G] {J : Type} [Fintype J]
variable {N K n i j : ℕ} {t x y δ ε H T M : ℝ}
variable {b : ℕ → G} {R D Q : Finset ℕ}
variable {F : Fin K → AddChar G ℂ}

def dot (b : ℕ → G) (D : Finset ℕ) (w : D → ℝ) (χ : AddChar G ℂ) :=
  ∑ j : D, angle χ (b j)*w j

def Fresh (Q : Finset ℕ) (b : ℕ → G) (T : ℝ) (F : Fin K → AddChar G ℂ)
    (k : Fin K) :=
  ∃ D ⊆ Q, (∀ j ∈ D,T*(∑ i,vAt F (b j) k.val i ^2) ≤ 1) ∧
    ∃ w : D → ℝ, (∀ i, i < k → dot b D w (F i)=0) ∧ dot b D w (F k)≠0

lemma fresh_inj (hf : ∀ k, Fresh Q b T F k)
    (S : Finset (Fin K → Bool)) (hs : ∀ σ ∈ S, ∀ k : Fin K, ∀ j ∈ Q,
      T*(∑ i,vAt F (b j) k.val i ^2) ≤ 1 → |score (vAt F (b j) k.val) σ| ≤ 1) :
    Set.InjOn (code F) S := by
  intro σ hσ τ hτ hc
  by_contra hne
  let E := univ.filter fun i => σ i≠τ i
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  have hE : E.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  let k := E.max' hE
  have hk : σ k≠τ k := (mem_filter.mp (max'_mem E hE)).2
  have hl : ∀ i, k < i → σ i=τ i := by
    intro i hi'
    by_contra hh
    exact hi'.not_ge (le_max' E i (mem_filter.mpr ⟨mem_univ _,hh⟩))
  obtain ⟨D,hD,hgood,w,hw,hw'⟩ := hf k
  let a := fun i : Fin K => if i.val<k.val then bit (σ i)-bit (τ i) else 0
  have h0 : (∑ i,a i*dot b D w (F i))=0 := by
    apply sum_eq_zero
    intro r _
    by_cases h : r.val<k.val
    · rw [hw _ h,mul_zero]
    · simp only [a,ite_eq_right h,zero_mul]
  have hm (j : D) : (∑ i,a i*angle (F i) (b j)) = -(bit (σ k)-bit (τ k))*angle (F k) (b j) :=
    collision _ _ _ _ _ hl hc (hs σ hσ k j (hD j.property) (hgood j j.property))
      (hs τ hτ k j (hD j.property) (hgood j j.property))
  simp only [dot,mul_sum,← mul_assoc] at h0
  rw [sum_comm] at h0
  simp only [← sum_mul,hm] at h0
  simp only [mul_assoc,← mul_sum] at h0
  apply hw'
  exact (mul_eq_zero.mp h0).resolve_left (by
    revert hk
    cases σ k <;> cases τ k <;> norm_num [bit])
end Steer.Exact
end

-- Select a short list of phases controlling all low energy rows after a small deletion.

noncomputable section
namespace Steer.Exact
open Finset Filter
open scoped Real Topology ComplexConjugate
open scoped Classical
variable {G : Type} [AddCommGroup G] [Fintype G] {J : Type} [Fintype J]
variable {N K n i j : ℕ} {t x y δ ε H T M : ℝ}
variable {b : ℕ → G} {R D Q : Finset ℕ}
variable {F : Fin K → AddChar G ℂ}

lemma fresh_card (hf : ∀ k, Fresh Q b T F k) (hT : 0<T)
    (hsize : 4*(K:ℝ)*Q.card*Real.exp (T/2)<Real.exp T) : 2^K ≤ 2*Fintype.card G := by
  obtain ⟨S,hS,hh⟩ := safe_score (J:=Fin K × Q)
    (fun p => vAt F (b p.2) p.1.val) hT (by
      simpa [Fintype.card_prod,mul_assoc] using hsize)
  have hi := fresh_inj hf S (fun σ hs k j hj => hh σ hs (k,⟨j,hj⟩))
  have h := card_le_univ (S.image (code F))
  rw [card_image_of_injOn hi,AddChar.card_eq] at h
  omega

omit [Fintype G] in
lemma vAt_congr {F' : Fin K → AddChar G ℂ} (k : Fin K)
    (hh : ∀ i, i < k → F' i=F i) (g : G) :
    vAt F' g k.val = vAt F g k.val := by
  funext i
  by_cases h : i < k
  · simp [vAt,hh _ h]
  · simp [vAt,h]

omit [Fintype G] in
lemma fresh_congr {F' : Fin K → AddChar G ℂ} (k : Fin K)
    (hh : ∀ i, i ≤ k → F' i=F i) (h : Fresh Q b T F k) : Fresh Q b T F' k := by
  obtain ⟨D,hD,hd,w,hw,hw'⟩ := h
  refine ⟨D,hD,?_,w,?_,?_⟩
  · intro j hj
    rw [vAt_congr k (fun i hi => hh i hi.le)]
    exact hd j hj
  · intro i hi
    rw [hh _ hi.le]
    exact hw i hi
  rw [hh _ le_rfl];exact hw'

def energy (b : ℕ → G) (Q : Finset ℕ) (χ : AddChar G ℂ) :=
  ∑ j ∈ Q, angle χ (b j)^2
def deck (b : ℕ → G) (Q : Finset ℕ) (T : ℝ) (F : Fin K → AddChar G ℂ) (k : Fin K) :=
  Q.filter fun j => T*(∑ i,vAt F (b j) k.val i ^2) ≤ 1
end Steer.Exact
end

noncomputable section
namespace Steer.Exact
open Finset Filter
open scoped Real Topology ComplexConjugate
open scoped Classical
variable {G : Type} [AddCommGroup G] [Fintype G] {J : Type} [Fintype J]
variable {N K n i j : ℕ} {t x y δ ε H T M : ℝ}
variable {b : ℕ → G} {R D Q : Finset ℕ}
variable {F : Fin K → AddChar G ℂ}

def Covers (b : ℕ → G) (Q D : Finset ℕ) (H : ℝ) (F : Fin K → AddChar G ℂ) :=
  ∀ w : D → ℝ, (∀ i, dot b D w (F i)=0) →
    ∀ χ, energy b Q χ ≤ H → dot b D w χ=0

lemma deck_span (b : ℕ → G) (Q : Finset ℕ) (hH : 0 ≤ H) (hT : 0<T)
    (hsize : 4*(K:ℝ)*Q.card*Real.exp (T/2)<Real.exp T)
    (hG : 2*Fintype.card G < 2^K) :
    ∃ F : Fin K → AddChar G ℂ, (∀ i,energy b Q (F i) ≤ H) ∧
      ∃ k, Covers b Q (deck b Q T F k) H F := by
  by_contra h
  have hh : ∀ n ≤ K, ∃ F : Fin K → AddChar G ℂ, (∀ i,energy b Q (F i) ≤ H) ∧
      ∀ k : Fin K,k.val<n → Fresh Q b T F k := by
    intro n hn
    induction n with
    | zero =>
      refine ⟨fun _ => 0,?_,fun k hk => by omega⟩
      intro i
      simpa [energy,angle,AddChar.zero_apply] using hH
    | succ n ih =>
      obtain ⟨F,hF,hf⟩ := ih (by omega)
      let k : Fin K := ⟨n,hn⟩
      let D := deck b Q T F k
      have hno : ¬ Covers b Q D H F := fun hc => h ⟨F,hF,k,hc⟩
      unfold Covers at hno
      push Not at hno
      obtain ⟨w,hw,χ,hχ,hw'⟩ := hno
      let F' := Function.update F k χ
      have h1 : F' k=χ := Function.update_self ..
      have h2 (i : Fin K) (hi : i < k) : F' i=F i :=
        Function.update_of_ne hi.ne .. 
      refine ⟨F',?_,?_⟩
      · intro i
        by_cases hi : i=k
        · rw [hi,h1];exact hχ
        rw [show F' i=F i from Function.update_of_ne hi ..];exact hF _
      intro r hr
      by_cases he : r=k
      · subst r
        refine ⟨D,filter_subset _ _,?_,w,?_,?_⟩
        · intro j hj
          rw [vAt_congr k h2]
          exact (mem_filter.mp hj).2
        · intro i hi
          rw [h2 _ hi];exact hw _
        rw [h1];exact hw'
      have hrk : r < k := lt_of_le_of_ne (Fin.le_def.mpr (Nat.le_of_lt_succ hr)) he
      exact fresh_congr r (fun i hi => h2 _ (lt_of_le_of_lt hi hrk)) (hf r hrk)
  obtain ⟨F,_,hf⟩ := hh K le_rfl
  exact hG.not_ge (fresh_card (fun k => hf k k.isLt) hT hsize)
end Steer.Exact
end

noncomputable section
namespace Steer.Exact
open Finset Filter
open scoped Real Topology ComplexConjugate
open scoped Classical
variable {G : Type} [AddCommGroup G] [Fintype G] {J : Type} [Fintype J]
variable {N K n i j : ℕ} {t x y δ ε H T M : ℝ}
variable {b : ℕ → G} {R D Q : Finset ℕ}
variable {F : Fin K → AddChar G ℂ}

omit [Fintype G] in
lemma deck_card (hF : ∀ i,energy b Q (F i) ≤ H) (hT : 0<T) (k : Fin K) :
    (Q.card:ℝ) ≤ (deck b Q T F k).card + T*(K*H) := by
  let D := deck b Q T F k
  let f := fun j => T*(∑ i,vAt F (b j) k.val i ^2)
  have h1 : ((Q \ D).card:ℝ) ≤ ∑ j ∈ Q, f j := by
    calc
      _ = ∑ _j ∈ Q \ D, (1:ℝ) := by simp
      _ ≤ ∑ j ∈ Q \ D, f j := by
        apply sum_le_sum
        intro j hj
        obtain ⟨h,h'⟩ := mem_sdiff.mp hj
        exact le_of_not_gt fun hh => h' (mem_filter.mpr ⟨h,hh.le⟩)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sdiff_subset (by intros;unfold f;positivity)
  have h2 : (∑ j ∈ Q,f j) ≤ T*(K*H) := by
    unfold f
    rw [← mul_sum,sum_comm]
    apply mul_le_mul_of_nonneg_left _ hT.le
    rw [show (K:ℝ)*H=∑ _i : Fin K, H by simp]
    apply sum_le_sum
    intro i _
    apply le_trans _ (hF i)
    apply sum_le_sum
    intro j _
    unfold vAt
    split
    · exact le_rfl
    simpa using sq_nonneg (angle (F i) (b j))
  have h3 : ((Q \ D).card:ℝ)+D.card=Q.card := by
    exact_mod_cast card_sdiff_add_card_eq_card (show D ⊆ Q from filter_subset _ _)
  change (Q.card:ℝ) ≤ D.card + _
  linarith only [h1,h2,h3]

lemma high_small (hr : ∀ j ∈ Q, (∑ χ, wt b R χ * angle χ (b j)^2) ≤ 16*t*mass b R)
    (hH : 0 < H) (he : Q.card*(16*t) ≤ ε*H) :
    (∑ χ ∈ univ.filter (fun χ => H < energy b Q χ), wt b R χ) ≤ ε*mass b R := by
  let W := univ.filter (fun χ => H < energy b Q χ)
  apply le_of_mul_le_mul_right _ hH
  calc
    _ ≤ ∑ χ ∈ W,wt b R χ * energy b Q χ := by
      rw [sum_mul]
      exact sum_le_sum fun χ hχ => mul_le_mul_of_nonneg_left (mem_filter.mp hχ).2.le (wt_nn ..)
    _ ≤ ∑ χ,wt b R χ * energy b Q χ :=
      sum_le_sum_of_subset_of_nonneg (subset_univ W) (fun _ _ _ =>
        mul_nonneg (wt_nn ..) (sum_nonneg fun _ _ => sq_nonneg _))
    _ ≤ ∑ _j ∈ Q,16*t*mass b R := by
      simp only [energy,mul_sum]
      rw [sum_comm]
      exact sum_le_sum hr
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      linarith only [mul_le_mul_of_nonneg_right he (zero_le_one.trans (mass_one b R))]
end Steer.Exact
end

-- Move to a vertex preserving the chosen phases and both components of the complex score.

noncomputable section
namespace Steer.Exact
open Finset Filter
open scoped Real Topology ComplexConjugate
open scoped Classical
variable {G : Type} [AddCommGroup G] [Fintype G] {J : Type} [Fintype J]
variable {N K n i j : ℕ} {t x y δ ε H T M : ℝ}
variable {b : ℕ → G} {R D Q : Finset ℕ}
variable {F : Fin K → AddChar G ℂ}
variable {I : Type} [Fintype I] {p q : J → ℝ}

def Box (p : J → ℝ) := ∀ j,0 ≤ p j ∧ p j ≤ 1
def frac (p : J → ℝ) := univ.filter fun j => p j ≠ 0 ∧ p j ≠ 1
def lin (v p : J → ℝ) := ∑ j,v j*p j

lemma tangent (A : I → J → ℝ) (p : J → ℝ) (hf : Fintype.card I < (frac p).card) :
    ∃ v : J → ℝ, (∀ i,lin (A i) v = 0) ∧ (∃ j,v j ≠ 0) ∧
      ∀ j,v j ≠ 0 → j ∈ frac p := by
  let C := fun j : frac p => fun i => A i j
  have hn : ¬ LinearIndependent ℝ C := by
    intro h
    have hle := h.fintype_card_le_finrank
    rw [Fintype.card_coe,Module.finrank_pi] at hle
    exact hf.not_ge hle
  obtain ⟨w,hw,j,hj⟩ := Fintype.not_linearIndependent_iff.mp hn
  let v := fun k => if h : k ∈ frac p then w ⟨k,h⟩ else 0
  refine ⟨v,?_,⟨j,by simpa [v,j.property] using hj⟩,?_⟩
  · intro i
    have hi := congrFun hw i
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,C] at hi
    unfold lin
    rw [← sum_subset (s₁:=frac p) (subset_univ _) (by
      intro k _ hk
      simp [v,hk]),← sum_attach]
    convert hi using 1
    apply sum_congr rfl
    intro k _
    simp [v,k.property,mul_comm]
  intro k hk
  by_contra hn'
  exact hk (by simp [v,hn'])

def stepSize (x v : ℝ) := if 0 < v then (1-x)/v else -x/v
lemma step_spec (hx : 0 < x) (hu : x < 1) (hy : y≠0) :
    0 < stepSize x y ∧ (x+stepSize x y*y=0 ∨ x+stepSize x y*y=1) ∧
    ∀ t, 0≤t → t ≤ stepSize x y → 0≤x+t*y ∧ x+t*y≤1 := by
  unfold stepSize
  split
  · rename_i h
    refine ⟨div_pos (by linarith) h, Or.inr (by field_simp;ring),?_⟩
    intro t ht hle
    exact ⟨by positivity,by linarith [(le_div_iff₀ h).mp hle]⟩
  rename_i h
  have h' : y<0 := lt_of_le_of_ne (le_of_not_gt h) hy
  refine ⟨div_pos_of_neg_of_neg (by linarith) h',Or.inl (by field_simp;ring),?_⟩
  intro t ht hle
  exact ⟨by linarith [(le_div_iff_of_neg h').mp hle],by nlinarith⟩
end Steer.Exact
end

noncomputable section
namespace Steer.Exact
open Finset Filter
open scoped Real Topology ComplexConjugate
open scoped Classical
variable {G : Type} [AddCommGroup G] [Fintype G] {J : Type} [Fintype J]
variable {N K n i j : ℕ} {t x y δ ε H T M : ℝ}
variable {b : ℕ → G} {R D Q : Finset ℕ}
variable {F : Fin K → AddChar G ℂ}
variable {I : Type} [Fintype I] {p q : J → ℝ}

lemma adjust_box (A : I → J → ℝ) (hp : Box p) (hf : Fintype.card I < (frac p).card) :
    ∃ q, Box q ∧ (∀ i,lin (A i) q=lin (A i) p) ∧ (frac q).card < (frac p).card := by
  obtain ⟨v,hv,⟨i,hi⟩,hmem⟩ := tangent A p hf
  let W := univ.filter fun j => v j≠0
  let f := fun j => stepSize (p j) (v j)
  obtain ⟨k,hk,hmin⟩ := exists_min_image W f ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have hspec (j : J) (hj : j ∈ W) : 0 < f j ∧
      (p j+f j*v j=0 ∨ p j+f j*v j=1) ∧
      ∀ t, 0≤t → t ≤ f j → 0≤p j+t*v j ∧ p j+t*v j≤1 := by
    have hn := (mem_filter.mp hj).2
    obtain ⟨h1,h2⟩ := (mem_filter.mp (hmem j hn)).2
    exact step_spec (lt_of_le_of_ne (hp _).1 h1.symm) (lt_of_le_of_ne (hp _).2 h2) hn
  let q := fun j => p j+f k*v j
  refine ⟨q,?_,?_,card_lt_card ⟨?_,?_⟩⟩
  · intro j
    by_cases h : v j=0
    · simpa [q,h] using hp j
    have h' : j ∈ W := mem_filter.mpr ⟨mem_univ j,h⟩
    exact (hspec j h').2.2 _ (hspec k hk).1.le (hmin j h')
  · intro r
    have hh : lin (A r) q=lin (A r) p+f k*lin (A r) v := by
      simp only [lin,q,mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro j _
      ring
    rw [hh,hv,mul_zero,add_zero]
  · intro j hj
    by_cases h : v j=0
    · exact mem_filter.mpr ⟨mem_univ _,by simpa [q,h] using (mem_filter.mp hj).2⟩
    exact hmem j h
  intro h
  obtain ⟨h1,h2⟩ := (mem_filter.mp (h (hmem k (mem_filter.mp hk).2))).2
  exact (hspec k hk).2.1.elim h1 h2

lemma vertex (A : I → J → ℝ) (hp : Box p) :
    ∃ q, Box q ∧ (∀ i,lin (A i) q=lin (A i) p) ∧ (frac q).card ≤ Fintype.card I := by
  let P := fun n => ∃ q, Box q ∧ (∀ i,lin (A i) q=lin (A i) p) ∧ (frac q).card = n
  have h : ∃ n,P n := ⟨_,p,hp,fun _ => rfl,rfl⟩
  obtain ⟨q,hq,hA,hm⟩ := Nat.find_spec h
  refine ⟨q,hq,hA,?_⟩
  by_contra! hbad
  obtain ⟨u,hu,hB,hlt⟩ := adjust_box A hq hbad
  exact (Nat.find_min' h (m:=(frac u).card)
    ⟨u,hu,fun i => (hB i).trans (hA i),rfl⟩).not_gt (hlt.trans_eq hm)
end Steer.Exact
end

-- Round the remaining fractional coordinates using a separately affine cost.

noncomputable section
namespace Steer.Exact
open Finset Filter
open scoped Real Topology ComplexConjugate
open scoped Classical
variable {G : Type} [AddCommGroup G] [Fintype G] {J : Type} [Fintype J]
variable {N K n i j : ℕ} {t x y δ ε H T M : ℝ}
variable {b : ℕ → G} {R D Q : Finset ℕ}
variable {F : Fin K → AddChar G ℂ}
variable {I : Type} [Fintype I] {p q : J → ℝ}

def loss (a p q : J → ℝ) := (lin a q-lin a p)^2 +
  ∑ j, a j^2 * (q j*(1-q j))
def cost (A : I → J → ℝ) (W : I → ℝ) (p q : J → ℝ) :=
  ∑ i, W i * loss (A i) p q

lemma sum_edit [DecidableEq J] (f : J → ℝ → ℝ) (q : J → ℝ) (k : J) (x : ℝ) :
    (∑ j, f j (Function.update q k x j)) =
    (∑ j,f j (q j)) + (f k x - f k (q k)) := by
  have he (j : J) : f j (Function.update q k x j) =
      f j (q j) + if j=k then f k x - f k (q k) else 0 := by
    by_cases hj : j=k
    · subst j;simp
    simp [hj]
  simp_rw [he]
  simp [sum_add_distrib]

lemma loss_edit [DecidableEq J] (a p q : J → ℝ) (k : J) :
    loss a p q = (1-q k)*loss a p (Function.update q k 0) +
      q k*loss a p (Function.update q k 1) := by
  unfold loss lin
  rw [sum_edit (fun j x => a j*x) q k 0,
    sum_edit (fun j x => a j^2*(x*(1-x))) q k 0,
    sum_edit (fun j x => a j*x) q k 1,
    sum_edit (fun j x => a j^2*(x*(1-x))) q k 1]
  ring

lemma cost_edit [DecidableEq J] (A : I → J → ℝ) (W : I → ℝ) (p : J → ℝ)
    (hq : Box q) (k : J) :
    ∃ z : ℝ, (z=0 ∨ z=1) ∧ cost A W p (Function.update q k z) ≤ cost A W p q := by
  have hh : cost A W p q = (1-q k)*cost A W p (Function.update q k 0) +
      q k * cost A W p (Function.update q k 1) := by
    simp only [cost,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [loss_edit _ _ q k]
    ring
  by_cases h : cost A W p (Function.update q k 0) ≤ cost A W p (Function.update q k 1)
  · exact ⟨0,Or.inl rfl,by linarith [mul_le_mul_of_nonneg_left h (hq k).1]⟩
  exact ⟨1,Or.inr rfl,by linarith [mul_le_mul_of_nonneg_left (le_of_not_ge h) (sub_nonneg.mpr (hq k).2)]⟩
end Steer.Exact
end

noncomputable section
namespace Steer.Exact
open Finset Filter
open scoped Real Topology ComplexConjugate
open scoped Classical
variable {G : Type} [AddCommGroup G] [Fintype G] {J : Type} [Fintype J]
variable {N K n i j : ℕ} {t x y δ ε H T M : ℝ}
variable {b : ℕ → G} {R D Q : Finset ℕ}
variable {F : Fin K → AddChar G ℂ}
variable {I : Type} [Fintype I] {p q : J → ℝ}

lemma fixed_iff (q : J → ℝ) (j : J) : j ∉ frac q ↔ q j=0 ∨ q j=1 := by
  simp [frac,imp_iff_not_or]

lemma round_min (A : I → J → ℝ) (W : I → ℝ) (p : J → ℝ) (hq : Box q) :
    ∃ r, (∀ j,r j=0 ∨ r j=1) ∧ (∀ j,j ∉ frac q → r j=q j) ∧
      cost A W p r ≤ cost A W p q := by
  let P := fun n => ∃ r, Box r ∧ (∀ j,j ∉ frac q → r j=q j) ∧
      cost A W p r ≤ cost A W p q ∧ (frac r).card=n
  have h : ∃ n,P n := ⟨_,q,hq,fun _ _ => rfl,le_rfl,rfl⟩
  obtain ⟨r,hr,hf,hc,hm⟩ := Nat.find_spec h
  refine ⟨r,?_,hf,hc⟩
  intro k
  rw [← fixed_iff]
  intro hk
  obtain ⟨z,hz,hz'⟩ := cost_edit A W p hr k
  let u := Function.update r k z
  have hu : u k = z := Function.update_self ..
  have he (j : J) (hj : j≠k) : u j = r j := Function.update_of_ne hj ..
  have hu' : k ∉ frac u := (fixed_iff ..).mpr (by rwa [hu])
  have hlt : frac u ⊂ frac r := by
    refine ⟨?_,fun hh => hu' (hh hk)⟩
    intro j hj
    have hn : j≠k := by rintro rfl; contradiction
    exact mem_filter.mpr ⟨mem_univ _,by simpa only [he j hn] using (mem_filter.mp hj).2⟩
  apply (Nat.find_min' h (m:=(frac u).card) _).not_gt ((card_lt_card hlt).trans_eq hm)
  refine ⟨u,?_,?_,hz'.trans hc,rfl⟩
  · intro j
    by_cases hj : j=k
    · rw [hj,hu];rcases hz with rfl|rfl <;> norm_num
    rw [he j hj];exact hr j
  intro j hj
  have hn : j≠k := by
    rintro rfl
    apply (fixed_iff r j).mpr _ hk
    rw [hf j hj]
    exact (fixed_iff q j).mp hj
  rw [he _ hn,hf j hj]

lemma cost_base (A : I → J → ℝ) (W : I → ℝ) (hq : Box q)
    (hA : ∀ j, (∑ i,W i*(A i j)^2) ≤ t) (hw : ∀ i,0≤W i)
    (he : ∀ i,lin (A i) q = lin (A i) p) :
    cost A W p q ≤ (frac q).card*t := by
  simp only [cost,loss,he,sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
    zero_add,mul_sum]
  rw [sum_comm,← nsmul_eq_mul,← sum_const,← sum_subset (s₁:=frac q) (subset_univ _) (by
    intro j _ hj
    rcases (fixed_iff q j).mp hj with h|h <;> simp [h])]
  apply sum_le_sum
  intro j _
  simp only [← mul_assoc _ (_ ^ 2) (_ * _)]
  rw [← sum_mul]
  have h1 := hq j
  exact le_trans (mul_le_of_le_one_right (sum_nonneg fun i _ =>
    mul_nonneg (hw i) (sq_nonneg _)) (by nlinarith)) (hA j)
end Steer.Exact
end

noncomputable section
namespace Steer.Exact
open Finset Filter
open scoped Real Topology ComplexConjugate
open scoped Classical
variable {G : Type} [AddCommGroup G] [Fintype G] {J : Type} [Fintype J]
variable {N K n i j : ℕ} {t x y δ ε H T M : ℝ}
variable {b : ℕ → G} {R D Q : Finset ℕ}
variable {F : Fin K → AddChar G ℂ}
variable {I : Type} [Fintype I] {p q : J → ℝ}

lemma value_eq {v : J → ℂ} (h₁ : lin (fun j => (v j).re) p=lin (fun j => (v j).re) q)
    (h₂ : lin (fun j => (v j).im) p=lin (fun j => (v j).im) q) :
    value v p=value v q := by
  apply Complex.ext
  · simpa [value,lin,Complex.re_sum,mul_comm] using h₁
  simpa [value,lin,Complex.im_sum,mul_comm] using h₂

lemma val_round (v : J → ℂ) (hv : ∀ j, ‖v j‖ ≤ 1) (hq : Box q)
    (r : J → ℝ) (hr : ∀ j,r j=0 ∨ r j=1) (hf : ∀ j,j ∉ frac q → r j=q j) :
    ‖value v r-value v q‖ ≤ (frac q).card := by
  rw [value,value,← sum_sub_distrib,← sum_subset (s₁:=frac q) (subset_univ _) (by
    intro j _ hj
    rw [hf _ hj,sub_self])]
  apply le_trans (norm_sum_le _ _)
  rw [show ((frac q).card:ℝ)=∑ _j ∈ frac q,(1:ℝ) by simp]
  apply sum_le_sum
  intro j _
  rw [← sub_mul,← Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  apply le_trans (mul_le_of_le_one_right (abs_nonneg _) (hv j))
  rcases hr j with h|h <;> rw [h,abs_le] <;> constructor <;> linarith [hq j]

lemma vertex_more (A : Fin K → J → ℝ) (v : J → ℂ) (hp : Box p) :
    ∃ q, Box q ∧ (∀ i,lin (A i) q=lin (A i) p) ∧ value v q=value v p ∧ (frac q).card ≤ K+2 := by
  let B : (Fin K ⊕ Bool) → J → ℝ := Sum.elim A (fun b j => if b then (v j).re else (v j).im)
  obtain ⟨q,hq,hB,hf⟩ := vertex B hp
  refine ⟨q,hq,fun i => hB (Sum.inl i),value_eq ?_ ?_,?_⟩
  · simpa [B] using hB (Sum.inr true)
  · simpa [B] using hB (Sum.inr false)
  simpa using hf

lemma round_preserve (A : Fin K → J → ℝ) (v : J → ℂ) (hv : ∀ j, ‖v j‖ ≤ 1) (hp : Box p)
    (B : I → J → ℝ) (W : I → ℝ) (hw : ∀ i,0≤W i) (ht : 0≤t)
    (hB : ∀ j, (∑ i,W i*(B i j)^2) ≤ t)
    (hc : ∀ w, (∀ i, lin (A i) w=0) → ∀ i, lin (B i) w=0) :
    ∃ r, (∀ j,r j=0 ∨ r j=1) ∧ ‖value v r-value v p‖ ≤ K+2 ∧
      (∑ i, W i * (lin (B i) r-lin (B i) p)^2) ≤ (K+2)*t := by
  obtain ⟨q,hq,hA,hv',hf⟩ := vertex_more A v hp
  obtain ⟨r,hr,hf',hcost⟩ := round_min B W p hq
  have hk : ((frac q).card:ℝ) ≤ K+2 := by exact_mod_cast hf
  refine ⟨r,hr,by rw [← hv'];exact (val_round v hv hq r hr hf').trans hk,?_⟩
  have he := hc (q-p) (by
    intro i
    simp only [lin,Pi.sub_apply,mul_sub,sum_sub_distrib]
    exact sub_eq_zero.mpr (hA i))
  have hd (i : I) : lin (B i) q = lin (B i) p := by
    simpa only [lin,Pi.sub_apply,mul_sub,sum_sub_distrib,sub_eq_zero] using he i
  refine le_trans ?_ (hcost.trans ((cost_base B W hq hB hw hd).trans
    (mul_le_mul_of_nonneg_right hk ht)))
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (hw i)
  apply le_add_of_nonneg_right
  apply sum_nonneg
  intro j _
  rcases hr j with h|h <;> simp [h]
end Steer.Exact
end

-- Parseval on the histogram group controls the loss of support under translation.

noncomputable section
namespace Steer.Exact
open Finset Filter
open scoped Real Topology ComplexConjugate
open scoped Classical
variable {G : Type} [AddCommGroup G] [Fintype G] {J : Type} [Fintype J]
variable {N K n i j : ℕ} {t x y δ ε H T M : ℝ}
variable {b : ℕ → G} {R D Q : Finset ℕ}
variable {F : Fin K → AddChar G ℂ}
variable {I : Type} [Fintype I] {p q : J → ℝ}

def count (b : ℕ → G) (R : Finset ℕ) (c : G) : ℝ :=
  ((R.powerset.filter fun S => ∑ j ∈ S,b j = c).card:ℝ)

omit [Fintype G] in
lemma count_iff (c : G) : count b R c ≠ 0 ↔ ∃ S ⊆ R, ∑ j ∈ S,b j = c := by
  simp [count]

omit [Fintype G] in
lemma phase_map_sum (χ : AddChar G ℂ) (b : ℕ → G) (R : Finset ℕ) :
    χ (∑ j ∈ R,b j) = ∏ j ∈ R,χ (b j) := by
  induction R using Finset.induction_on with
  | empty => simp [AddChar.map_zero_eq_one]
  | @insert j S hj ih => rw [sum_insert hj,prod_insert hj,AddChar.map_add_eq_mul,ih]

lemma count_sum (b : ℕ → G) (R : Finset ℕ) (χ : AddChar G ℂ) :
    (∑ c,(count b R c:ℂ)*χ c) = ∏ j ∈ R, (1+χ (b j)) := by
  have hh (c : G) : (count b R c:ℂ)*χ c =
      ∑ S ∈ R.powerset, if (∑ j ∈ S,b j)=c then χ c else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,count,Complex.ofReal_natCast]
  simp_rw [hh]
  rw [sum_comm,prod_one_add]
  apply sum_congr rfl
  intro S _
  rw [sum_ite_eq,ite_eq_left (mem_univ _),phase_map_sum]

lemma wt_sq (b : ℕ → G) (R : Finset ℕ) (χ : AddChar G ℂ) :
    (wt b R χ:ℂ)*(2^R.card)^2 =
      (∑ c,(count b R c:ℂ)*χ c) * conj (∑ c,(count b R c:ℂ)*χ c) := by
  rw [count_sum,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  have h : wt b R χ*((2:ℝ)^R.card)^2 = ‖∏ j ∈ R,(1+χ (b j))‖^2 := by
    rw [wt,prod_pow,← norm_prod,prod_div_distrib,prod_const,norm_div,norm_pow,
      Complex.norm_ofNat,div_pow]
    exact div_mul_cancel₀ _ (by positivity)
  exact_mod_cast h
end Steer.Exact
end

noncomputable section
namespace Steer.Exact
open Finset Filter
open scoped Real Topology ComplexConjugate
open scoped Classical
variable {G : Type} [AddCommGroup G] [Fintype G] {J : Type} [Fintype J]
variable {N K n i j : ℕ} {t x y δ ε H T M : ℝ}
variable {b : ℕ → G} {R D Q : Finset ℕ}
variable {F : Fin K → AddChar G ℂ}
variable {I : Type} [Fintype I] {p q : J → ℝ}

lemma char_inverse (f : G → ℝ) (c : G) :
    (∑ χ : AddChar G ℂ, χ c * conj (∑ d,(f d:ℂ)*χ d)) = Fintype.card G*(f c:ℂ) := by
  simp only [map_sum,map_mul,Complex.conj_ofReal,← AddChar.map_neg_eq_conj,mul_sum]
  rw [sum_comm]
  have he (d : G) : (∑ χ : AddChar G ℂ, χ c*((f d:ℂ)*χ (-d))) =
      if c=d then Fintype.card G*(f d:ℂ) else 0 := by
    simp only [mul_left_comm _ (f d:ℂ),← AddChar.map_add_eq_mul,
      ← mul_sum,AddChar.sum_apply_eq_ite,← sub_eq_add_neg,sub_eq_zero]
    split <;> simp [mul_comm]
  simp_rw [he]
  simp

lemma wt_corrC (b : ℕ → G) (R : Finset ℕ) (a : G) :
    ((2:ℂ)^R.card)^2 * (∑ χ : AddChar G ℂ,(wt b R χ:ℂ)*χ a) =
    Fintype.card G* ∑ c, (count b R c:ℂ)*count b R (c+a) := by
  let f := count b R
  let g := fun χ : AddChar G ℂ => conj (∑ d,(f d:ℂ)*χ d)
  have he (χ : AddChar G ℂ) : ((2:ℂ)^R.card)^2*((wt b R χ:ℂ)*χ a) =
      ∑ c,(f c:ℂ)*(χ (c+a)*g χ) := by
    rw [← mul_assoc,mul_comm (((2:ℂ)^R.card)^2),wt_sq]
    simp only [sum_mul,AddChar.map_add_eq_mul]
    exact sum_congr rfl fun c _ => by unfold g f;ring
  rw [mul_sum]
  simp_rw [he]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro c _
  rw [← mul_sum]
  unfold g
  rw [char_inverse]
  unfold f
  ring

lemma wt_corr (b : ℕ → G) (R : Finset ℕ) (a : G) :
    ((2:ℝ)^R.card)^2 * (∑ χ : AddChar G ℂ,wt b R χ*(χ a).re) =
    Fintype.card G* ∑ c, count b R c*count b R (c+a) := by
  have h := wt_corrC b R a
  have h' : ((((2:ℝ)^R.card)^2:ℝ):ℂ) * (∑ χ : AddChar G ℂ,(wt b R χ:ℂ)*χ a) =
      ((Fintype.card G* ∑ c, count b R c*count b R (c+a):ℝ):ℂ) := by
    push_cast
    exact h
  simpa only [Complex.re_sum,Complex.re_ofReal_mul,Complex.ofReal_re] using congrArg Complex.re h'
end Steer.Exact
end

noncomputable section
namespace Steer.Exact
open Finset Filter
open scoped Real Topology ComplexConjugate
open scoped Classical
variable {G : Type} [AddCommGroup G] [Fintype G] {J : Type} [Fintype J]
variable {N K n i j : ℕ} {t x y δ ε H T M : ℝ}
variable {b : ℕ → G} {R D Q : Finset ℕ}
variable {F : Fin K → AddChar G ℂ}
variable {I : Type} [Fintype I] {p q : J → ℝ}

def fault (b : ℕ → G) (R : Finset ℕ) (a : G) :=
  ∑ χ : AddChar G ℂ,wt b R χ*(1-(χ a).re)
lemma shift {a : G} (ha : fault b R a ≤ t*mass b R) :
    (∑ c, (count b R c-count b R (c+a))^2) ≤ 2*t*∑ c, (count b R c)^2 := by
  let f := count b R
  have h0 := wt_corr b R 0
  have h1 := wt_corr b R a
  simp only [AddChar.map_zero_eq_one,Complex.one_re,mul_one,add_zero,← sq] at h0
  unfold fault at ha
  simp only [mul_sub,mul_one,sum_sub_distrib] at ha
  unfold mass at ha
  have he : (∑ c, (f c-f (c+a))^2) =
      2*∑ c, f c^2 - 2*∑ c,f c*f (c+a) := by
    have hh : (∑ c,f (c+a)^2) = ∑ c,f c^2 := Equiv.sum_comp (Equiv.addRight a) (fun c => f c^2)
    simp only [sub_sq,mul_assoc,sum_add_distrib,sum_sub_distrib,← mul_sum,hh]
    ring
  change (∑ c, (f c-f (c+a))^2) ≤ 2*t*∑ c, f c^2
  rw [he]
  unfold f
  apply le_of_mul_le_mul_left _ (by positivity : 0<(Fintype.card G:ℝ))
  linarith only [h0,h1,congrArg (fun x : ℝ => t*x) h0,
    mul_le_mul_of_nonneg_left ha (by positivity : (0:ℝ)≤(2^R.card)^2)]

lemma common (b : ℕ → G) (R : Finset ℕ) (a d : J → G)
    (ha : ∀ j, fault b R (a j) ≤ t*mass b R) (hd : ∀ j, fault b R (d j) ≤ t*mass b R) :
    ∃ c, count b R c ≠ 0 ∧
      (1-4*t)*Fintype.card J ≤ ((univ.filter fun j =>
        count b R (c+a j) ≠ 0 ∧ count b R (c+d j) ≠ 0).card:ℝ) := by
  let f := count b R
  let W := fun c => univ.filter fun j => f (c+a j) ≠ 0 ∧ f (c+d j) ≠ 0
  let L := fun c j => (f c-f (c+a j))^2+(f c-f (c+d j))^2
  have hh (c : G) : (Fintype.card J:ℝ)*(f c)^2- (W c).card*(f c)^2 ≤ ∑ j,L c j := by
    rw [← card_univ,← nsmul_eq_mul,← sum_const,← nsmul_eq_mul,← sum_const]
    unfold W
    rw [sum_filter,← sum_sub_distrib]
    apply sum_le_sum
    intro j _
    unfold L
    split
    · rw [sub_self];positivity
    rename_i h
    by_cases h1 : f (c+a j) = 0
    · rw [h1,sub_zero,sub_zero];exact le_add_of_nonneg_right (sq_nonneg _)
    have h2 := not_ne_iff.mp (fun h2 => h ⟨h1,h2⟩)
    rw [h2,sub_zero,sub_zero]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hu : (∑ c, ∑ j,L c j) ≤ (Fintype.card J:ℝ)*(4*t*∑ c,f c^2) := by
    rw [sum_comm,← card_univ,← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro j _
    unfold L f
    rw [sum_add_distrib]
    linarith only [shift (ha j),shift (hd j)]
  by_contra h
  have hl : (∑ c, 4*t*Fintype.card J*(f c)^2) < ∑ c, ∑ j,L c j := by
    have hh' (c : G) (hc : f c ≠ 0) : 4*t*Fintype.card J*(f c)^2 < ∑ j,L c j := by
      have hn : ((W c).card:ℝ) < (1-4*t)*Fintype.card J := lt_of_not_ge fun hh => h ⟨c,hc,hh⟩
      linarith only [hh c,mul_lt_mul_of_pos_right hn (sq_pos_of_ne_zero hc)]
    apply sum_lt_sum
    · intro c _
      by_cases hc : f c=0
      · rw [hc,zero_pow (by decide : 2≠0),mul_zero]
        exact sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
      exact (hh' c hc).le
    exact ⟨0,mem_univ _,hh' _ ((count_iff _).mpr ⟨∅,empty_subset _,sum_empty⟩)⟩
  rw [← mul_sum] at hl
  linarith only [hl,hu]
end Steer.Exact
end

-- Apply the rounding estimates to translate a common base histogram in either direction.

noncomputable section
namespace Steer.Exact
open Finset Filter
open scoped Real Topology ComplexConjugate
open scoped Classical
variable {G : Type} [AddCommGroup G] [Fintype G] {J : Type} [Fintype J]
variable {N K n i j : ℕ} {t x y δ ε H T M : ℝ}
variable {b : ℕ → G} {R D Q : Finset ℕ}
variable {F : Fin K → AddChar G ℂ}
variable {I : Type} [Fintype I] {p q : J → ℝ}

def pick (D : Finset ℕ) (r : D → ℝ) :=
  (univ.filter fun j : D => r j=1).map (Function.Embedding.subtype (· ∈ D))
lemma pick_sub (r : D → ℝ) : pick D r ⊆ D := by
  intro j hj
  obtain ⟨k,_,rfl⟩ := mem_map.mp hj
  exact k.property

lemma pick_value (v : ℕ → ℂ) {r : D → ℝ} (hr : ∀ j,r j=0 ∨ r j=1) :
    ∑ j ∈ pick D r,v j = value (fun j : D => v j) r := by
  rw [pick,sum_map,sum_filter,value]
  apply sum_congr rfl
  intro j _
  rcases hr j with h|h <;> simp [h]

omit [Fintype G] in
lemma pick_dot (b : ℕ → G) (χ : AddChar G ℂ) {r : D → ℝ} (hr : ∀ j,r j=0 ∨ r j=1) :
    ∑ j ∈ pick D r,angle χ (b j) = dot b D r χ := by
  rw [pick,sum_map,sum_filter,dot]
  apply sum_congr rfl
  intro j _
  rcases hr j with h|h <;> simp [h]

lemma pick_exp (b : ℕ → G) (χ : AddChar G ℂ) {r : D → ℝ} (hr : ∀ j,r j=0 ∨ r j=1) :
    χ (∑ j ∈ pick D r,b j) = Complex.exp ((dot b D r χ:ℂ)*Complex.I) := by
  rw [← pick_dot b χ hr,phase_map_sum,Complex.ofReal_sum,sum_mul,Complex.exp_sum]
  simp only [angle_exp]

lemma pick_cos (b : ℕ → G) (χ : AddChar G ℂ) {r s : D → ℝ}
    (hr : ∀ j,r j=0 ∨ r j=1) (hs : ∀ j,s j=0 ∨ s j=1) :
    1-(χ ((∑ j ∈ pick D r,b j)-(∑ j ∈ pick D s,b j))).re ≤
      (dot b D r χ-dot b D s χ)^2/2 := by
  have hx : χ ((∑ j ∈ pick D r,b j)-(∑ j ∈ pick D s,b j)) =
      Complex.exp (((dot b D r χ-dot b D s χ:ℝ):ℂ)*Complex.I) := by
    rw [Complex.ofReal_sub,sub_mul,Complex.exp_sub,← pick_exp b χ hr,← pick_exp b χ hs,
      eq_div_iff (by exact fun h => by simpa [h] using AddChar.norm_apply χ (∑ j ∈ pick D s,b j)),
      ← AddChar.map_add_eq_mul,sub_add_cancel]
  rw [hx,Complex.exp_ofReal_mul_I_re]
  linarith only [Real.one_sub_sq_div_two_le_cos (x:=dot b D r χ-dot b D s χ)]
end Steer.Exact
end

noncomputable section
namespace Steer.Exact
open Finset Filter
open scoped Real Topology ComplexConjugate
open scoped Classical
variable {G : Type} [AddCommGroup G] [Fintype G] {J : Type} [Fintype J]
variable {N K n i j : ℕ} {t x y δ ε H T M : ℝ}
variable {b : ℕ → G} {R D Q : Finset ℕ}
variable {F : Fin K → AddChar G ℂ}
variable {I : Type} [Fintype I] {p q : J → ℝ}

def row (b : ℕ → G) (D : Finset ℕ) (F : Fin K → AddChar G ℂ) :
    Matrix (Fin K) D ℝ := Matrix.of fun i j => angle (F i) (b j)
def center (D : Finset ℕ) : D → ℝ := fun _ => 1/2
def aligned (b : ℕ → G) (D : Finset ℕ) (F : Fin K → AddChar G ℂ) (p : D → ℝ) :=
  ∀ i, dot b D p (F i) = dot b D (center D) (F i)
def close (b : ℕ → G) (Q R D : Finset ℕ) (H ε : ℝ) (r : D → ℝ) :=
  (∀ j,r j=0 ∨ r j=1) ∧
  (∑ χ ∈ univ.filter (fun χ => energy b Q χ ≤ H),
    wt b R χ * (dot b D r χ-dot b D (center D) χ)^2) ≤ ε*mass b R

lemma round_close (hc : Covers b Q D H F) (hD : D ⊆ Q)
    (hr : ∀ j ∈ Q, (∑ χ, wt b R χ * angle χ (b j)^2) ≤ 16*t*mass b R)
    (ht : 0<t) (hs : (K+2)*(16*t) ≤ ε) (v : D → ℂ) (hv : ∀ j, ‖v j‖ ≤ 1)
    {p : D → ℝ} (hp : Box p) (hA : aligned b D F p) :
    ∃ r, close b Q R D H ε r ∧ ‖value v r-value v p‖ ≤ K+2 := by
  let B := fun χ : AddChar G ℂ => fun j : D =>
    if energy b Q χ ≤ H then angle χ (b j) else 0
  have hB (j : D) : (∑ χ,wt b R χ*(B χ j)^2) ≤ 16*t*mass b R := by
    apply le_trans _ (hr j (hD j.property))
    apply sum_le_sum
    intro χ _
    apply mul_le_mul_of_nonneg_left _ (wt_nn ..)
    unfold B
    split
    · exact le_rfl
    simpa using sq_nonneg (angle χ (b j))
  have hC (w : D → ℝ) (hw : ∀ i, lin (row b D F i) w = 0) (χ : AddChar G ℂ) :
      lin (B χ) w=0 := by
    by_cases h : energy b Q χ ≤ H
    · simpa [lin,B,h,dot] using hc w hw χ h
    simp [lin,B,h]
  have hm := zero_le_one.trans (mass_one b R)
  obtain ⟨r,hr',hv',he⟩ := round_preserve (row b D F) v hv hp B (wt b R) (wt_nn b R)
    (by positivity) hB hC
  refine ⟨r,⟨hr',?_⟩,hv'⟩
  refine le_trans ?_ (he.trans (by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hs hm))
  rw [sum_filter]
  apply sum_le_sum
  intro χ _
  by_cases h : energy b Q χ ≤ H
  · have hw : dot b D p χ=dot b D (center D) χ := by
      have hd (u : AddChar G ℂ) :
          dot b D (p-center D) u=dot b D p u-dot b D (center D) u := by
        simp only [dot,Pi.sub_apply,mul_sub,sum_sub_distrib]
      exact sub_eq_zero.mp ((hd χ).symm.trans
        (hc _ (fun i => by rw [hd,hA i,sub_self]) χ h))
    rw [ite_eq_left h,← hw]
    simp [B,h,dot,lin]
  simp [B,h,lin]
end Steer.Exact
end

noncomputable section
namespace Steer.Exact
open Finset Filter
open scoped Real Topology ComplexConjugate
open scoped Classical
variable {G : Type} [AddCommGroup G] [Fintype G] {J : Type} [Fintype J]
variable {N K n i j : ℕ} {t x y δ ε H T M : ℝ}
variable {b : ℕ → G} {R D Q : Finset ℕ}
variable {F : Fin K → AddChar G ℂ}
variable {I : Type} [Fintype I] {p q : J → ℝ}

def bal (b : ℕ → G) (S : Finset ℕ) := ∑ j ∈ S,b j
def High (b : ℕ → G) (Q R : Finset ℕ) (H ε : ℝ) :=
  (∑ χ ∈ univ.filter (fun χ => H < energy b Q χ), wt b R χ) ≤ ε*mass b R

lemma close_fault {r s : D → ℝ} (h : High b Q R H ε)
    (hr : close b Q R D H ε r) (hs : close b Q R D H ε s) :
    fault b R (bal b (pick D r)-bal b (pick D s)) ≤ (4*ε)*mass b R := by
  let a := bal b (pick D r)-bal b (pick D s)
  let f := fun χ : AddChar G ℂ => wt b R χ*(1-(χ a).re)
  let W := univ.filter fun χ => energy b Q χ ≤ H
  let V := univ.filter fun χ => H < energy b Q χ
  have h1 : (∑ χ ∈ W,f χ) ≤ 2*ε*mass b R := by
    have hh := add_le_add hr.2 hs.2
    rw [← sum_add_distrib] at hh
    apply le_trans _ (hh.trans (by linarith))
    apply sum_le_sum
    intro χ _
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (wt_nn ..)
    refine (pick_cos b χ hr.1 hs.1).trans ?_
    linarith only [sq_nonneg (dot b D r χ + dot b D s χ-2*dot b D (center D) χ)]
  have h2 : (∑ χ ∈ V,f χ) ≤ 2*ε*mass b R := by
    rw [mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_left (show _ ≤ ε*mass b R from h) (by norm_num : (0:ℝ) ≤ 2))
    rw [mul_sum]
    apply sum_le_sum
    intro χ _
    have hh := Complex.abs_re_le_norm (χ a)
    rw [AddChar.norm_apply] at hh
    rw [mul_comm 2]
    exact mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp hh).1]) (wt_nn ..)
  have hh : (∑ χ ∈ W,f χ)+(∑ χ ∈ V,f χ) = fault b R a := by
    simpa only [W,V,not_le,f,fault] using sum_filter_add_sum_filter_not univ
      (fun χ => energy b Q χ ≤ H) f
  change fault b R a ≤ _
  linarith only [hh,h1,h2]

def splitP (w : J → ℝ) := fun j => (1+w j)/2
omit [Fintype J] in
lemma split_box {w : J → ℝ} (hw : ∀ j,|w j| ≤ 1) : Box (splitP w) := by
  intro j
  unfold splitP
  obtain ⟨h₁,h₂⟩ := abs_le.mp (hw j)
  constructor <;> linarith
omit [Fintype G] in
lemma split_aligned {w : D → ℝ} (hw : ∀ i,dot b D w (F i)=0) : aligned b D F (splitP w) := by
  intro i
  have hd : dot b D (splitP w) (F i) =
      dot b D (center D) (F i) + dot b D w (F i)/2 := by
    rw [dot,dot,dot,sum_div,← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    unfold splitP center;ring
  rw [hd,hw,zero_div,add_zero]
lemma split_value (v : J → ℂ) (w : J → ℝ) :
    value v (splitP w) - value v (splitP (-w)) = value v w := by
  rw [value,value,value,← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  simp only [splitP,Pi.neg_apply]
  push_cast
  ring
end Steer.Exact
end

noncomputable section
namespace Steer.Exact
open Finset Filter
open scoped Real Topology ComplexConjugate
open scoped Classical
variable {G : Type} [AddCommGroup G] [Fintype G] {J : Type} [Fintype J]
variable {N K n i j : ℕ} {t x y δ ε H T M : ℝ}
variable {b : ℕ → G} {R D Q : Finset ℕ}
variable {F : Fin K → AddChar G ℂ}
variable {I : Type} [Fintype I] {p q : J → ℝ}

def Rounds (b : ℕ → G) (Q R D : Finset ℕ) (H ε : ℝ) (F : Fin K → AddChar G ℂ) :=
  ∀ v : D → ℂ, (∀ j, ‖v j‖ ≤ 1) →
  ∀ p : D → ℝ, Box p → aligned b D F p →
    ∃ r, close b Q R D H ε r ∧ ‖value v r-value v p‖ ≤ K+2

lemma base_choice (h : Rounds b Q R D H ε F) : ∃ r, close b Q R D H ε r := by
  obtain ⟨r,hr,_⟩ := h 0 (by simp) (center D) (by intro j;norm_num [center]) (fun _ => rfl)
  exact ⟨r,hr⟩

lemma norm_loss {z w z' w' : ℂ} (h₁ : ‖z'-z‖ ≤ x) (h₂ : ‖w'-w‖ ≤ x) :
    ‖z-w‖ ≤ ‖z'-w'‖+2*x := by
  have hh := norm_sub_le (z'-z) (w'-w)
  rw [show z-w = z'-w' - (z'-z-(w'-w)) by abel]
  exact (norm_sub_le _ _).trans (by linarith)

lemma pair_choice (h : Rounds b Q R D H ε F) (v : ℕ → ℂ) (hv : ∀ j ∈ D, ‖v j‖ ≤ 1)
    (he : enough (fun j : D => v j) (row b D F) x) :
    ∃ r s, close b Q R D H ε r ∧ close b Q R D H ε s ∧
      (2/π-x)*D.card ≤ ‖(∑ j ∈ pick D r,v j)-(∑ j ∈ pick D s,v j)‖+2*(K+2) := by
  obtain ⟨_,w,hw,hd,hv'⟩ := he
  have hneg (i : Fin K) : dot b D (-w) (F i)=0 := by
    have hh : dot b D w (F i)=0 := hd i
    simpa [dot] using hh
  have hs := h (fun j : D => v j) (fun j => hv j j.property)
  obtain ⟨r,hr,hr'⟩ := hs _ (split_box hw) (split_aligned hd)
  obtain ⟨s,hs,hs'⟩ := hs _ (split_box (by simpa using hw : ∀ j,|(-w) j|≤1)) (split_aligned hneg)
  refine ⟨r,s,hr,hs,?_⟩
  rw [pick_value v hr.1,pick_value v hs.1]
  rw [Fintype.card_coe] at hv'
  have hn := norm_loss hr' hs'
  rw [split_value] at hn
  exact hv'.trans hn

omit [Fintype G] in
lemma bal_shift (c : G) (P Y : Finset ℕ) (hY : Y ⊆ D) (hd : Disjoint D R)
    (h : count b R (c+(bal b P-bal b Y))≠0) (v : ℕ → ℂ) (hv : ∀ j ∈ R,‖v j‖ ≤ 1) :
    ∃ S ⊆ D ∪ R, bal b S=bal b P+c ∧ ‖(∑ j ∈ S,v j)-(∑ j ∈ Y,v j)‖ ≤ R.card := by
  obtain ⟨W,hW,he⟩ := (count_iff _).mp h
  have hdis := Disjoint.mono hY hW hd
  refine ⟨Y ∪ W,union_subset_union hY hW,?_,?_⟩
  · rw [bal,sum_union hdis,he,← bal]
    abel
  rw [sum_union hdis,add_sub_cancel_left]
  apply le_trans (norm_sum_le _ _)
  calc
    _ ≤ ∑ _j ∈ W,(1:ℝ) := sum_le_sum fun j hj => hv _ (hW hj)
    _ ≤ _ := by simp [card_le_card hW]
end Steer.Exact
end

noncomputable section
namespace Steer.Exact
open Finset Filter
open scoped Real Topology ComplexConjugate
open scoped Classical
variable {G : Type} [AddCommGroup G] [Fintype G] {J : Type} [Fintype J]
variable {N K n i j : ℕ} {t x y δ ε H T M : ℝ}
variable {b : ℕ → G} {R D Q : Finset ℕ}
variable {F : Fin K → AddChar G ℂ}
variable {I : Type} [Fintype I] {p q : J → ℝ}

def success (b : ℕ → G) (Q U : Finset ℕ) (x : ℝ) (v : ℕ → ℂ) :=
  ∃ S T : Finset ℕ, S ⊆ Q ∧ T ⊆ Q ∧ bal b S=bal b U ∧ bal b T=bal b U ∧
    x ≤ ‖(∑ j ∈ S,v j)-(∑ j ∈ T,v j)‖

lemma common_rounds {E : Finset ℕ} (h : Rounds b Q R D H ε F)
    (hhigh : High b Q R H ε) (hd : Disjoint D R) (hsub : D ∪ R ⊆ E)
    (v : J → ℕ → ℂ) (hv : ∀ i,∀ j ∈ E,‖v i j‖≤1)
    (he : ∀ i, enough (fun j : D => v i j) (row b D F) x)
    (hy : y + 2*(K+2) + 2*R.card ≤ (2/π-x)*D.card) :
    ∃ U ⊆ E, (1-16*ε)*Fintype.card J ≤ ((univ.filter fun i => success b E U y (v i)).card:ℝ) := by
  obtain ⟨r₀,hr₀⟩ := base_choice h
  choose r s hr hs hpair using fun i => pair_choice h (v i)
    (fun j hj => hv i j (hsub (mem_union_left R hj))) (he i)
  let P := pick D r₀
  let a := fun i => bal b P-bal b (pick D (r i))
  let d := fun i => bal b P-bal b (pick D (s i))
  obtain ⟨c,hc,hc'⟩ := common b R a d (fun i => close_fault hhigh hr₀ (hr i))
    (fun i => close_fault hhigh hr₀ (hs i))
  obtain ⟨W,hW,hw⟩ := (count_iff _).mp hc
  refine ⟨P ∪ W,(union_subset_union (pick_sub _) hW).trans hsub,?_⟩
  have hp : bal b (P ∪ W) = bal b P+c := by
    rw [bal,sum_union (Disjoint.mono (pick_sub _) hW hd),hw];rfl
  rw [show 16*ε=4*(4*ε) by ring]
  apply le_trans hc'
  apply Nat.cast_le.mpr
  apply card_le_card
  intro i hi
  obtain ⟨h1,h2⟩ := (mem_filter.mp hi).2
  have hR (j : ℕ) (hj : j ∈ R) := hv i j (hsub (mem_union_right D hj))
  obtain ⟨S,hS,hS',hS''⟩ := bal_shift c P _ (pick_sub _) hd h1 (v i) hR
  obtain ⟨T,hT,hT',hT''⟩ := bal_shift c P _ (pick_sub _) hd h2 (v i) hR
  exact mem_filter.mpr ⟨mem_univ _,S,T,hS.trans hsub,hT.trans hsub,hS'.trans hp.symm,
    hT'.trans hp.symm,by linarith only [norm_loss hS'' hT'',hpair i,hy]⟩
end Steer.Exact
end

-- Use the real projection estimates for the surviving coordinates and transfer the count.

noncomputable section
namespace Steer.Exact
open Finset Filter
open scoped Real Topology ComplexConjugate
open scoped Classical
variable {G : Type} [AddCommGroup G] [Fintype G] {J : Type} [Fintype J]
variable {N K n i j : ℕ} {t x y δ ε H T M : ℝ}
variable {b : ℕ → G} {R D Q : Finset ℕ}
variable {F : Fin K → AddChar G ℂ}
variable {I : Type} [Fintype I] {p q : J → ℝ}

def evalE (e : Pair) (q : ℕ) := e.2 (q:ZMod e.1)
def feasible (b : ℕ → G) (D : Finset ℕ) (F : Fin K → AddChar G ℂ) (ε : ℝ) (e : Pair) :=
  enough (fun j : D => evalE e j) (row b D F) (7*ε)
omit [Fintype G] in
lemma feasible_pool (b : ℕ → G) (F : Fin K → AddChar G ℂ)
    (hn : 8≤N) (hq : ∀ j ∈ D,0<j ∧ j<N)
    (hε : 0<ε)
    (hB : StableApprox (fun x => |x|) ε x) (hH : 0≤y)
    (hs : StableApprox (sg ε) (ε/2) y)
    (hJ : 0<(D.card:ℝ)) (h1 : x≤ε^3*D.card) (h2 : 2*y*((K:ℝ)+1)^2 ≤ ε^4*D.card) :
    (1-7*ε)*(pool N).card ≤ (((pool N).filter (feasible b D F ε)).card:ℝ) := by
  apply count_pool
  intro l hl
  obtain ⟨h3,h4⟩ := mem_filter.mp hl
  obtain ⟨h5,_⟩ := mem_Ioo.mp h3
  have : Fact l.Prime := ⟨h4⟩
  let v (j : D) := (j.val:ZMod l)
  have hv := tab_ortho D (l:=l) fun j hj => ⟨(hq j hj).1,(hq j hj).2.trans h5⟩
  apply count_block (by linarith only [hn,h5]) _ (fun χ => enough (charTab v χ) (row b D F) (7*ε))
    (fun _ h => h) hε (by linarith)
  rw [← Fintype.card_coe] at hJ h1 h2
  exact few_bad hv (row b D F) hε le_rfl (by positivity : 0 < (K:ℝ)+1)
    (by simp) hJ hB hH hs h1 h2

lemma eval_norm {e : Pair} (he : e ∈ pool N) (hq : ∀ j ∈ Q, 0<j ∧ j<N)
    (j : ℕ) (hj : j ∈ Q) : ‖evalE e j‖≤1 := by
  obtain ⟨h,_,_,_,_,_,hu,_⟩ := (pool_eq N e).mp he
  apply le_of_eq (hu _ _)
  intro hz
  have hh := ZMod.val_natCast_of_lt ((hq j hj).2.trans h)
  rw [hz,ZMod.val_zero] at hh
  exact (hq j hj).1.ne hh

lemma large_filter {X Y : Finset Pair} (hsub : Y ⊆ X) (P : Pair → Prop) [DecidablePred P] :
    (univ.filter fun e : Y => P e).card ≤ (X.filter P).card := by
  apply card_le_card_of_injOn Subtype.val
  · intro e he
    exact mem_filter.mpr ⟨hsub e.property,(mem_filter.mp he).2⟩
  exact Subtype.val_injective.injOn
end Steer.Exact
end

noncomputable section
namespace Steer.Exact
open Finset Filter
open scoped Real Topology ComplexConjugate
open scoped Classical
variable {G : Type} [AddCommGroup G] [Fintype G] {J : Type} [Fintype J]
variable {N K n i j : ℕ} {t x y δ ε H T M : ℝ}
variable {b : ℕ → G} {R D Q : Finset ℕ}
variable {F : Fin K → AddChar G ℂ}
variable {I : Type} [Fintype I] {p q : J → ℝ}

def goal (b : ℕ → G) (N : ℕ) (E : Finset ℕ) (δ : ℝ) :=
  ∃ U ⊆ E, (1-δ)*(pool N).card ≤
    (((pool N).filter fun e => success b E U ((2/π-δ)*E.card) (evalE e)).card:ℝ)

lemma combine {E : Finset ℕ} (h : Rounds b Q R D H ε F)
    (hhigh : High b Q R H ε) (hd : Disjoint D R) (hsub : D ∪ R ⊆ E)
    (hn : 8≤N) (hq : ∀ j ∈ E,0<j ∧ j<N)
    (hε : 0<ε) (hu : 100*ε≤1) (hδ : 100*ε≤δ)
    (hB : StableApprox (fun x => |x|) ε x) (hH : 0≤y)
    (hs : StableApprox (sg ε) (ε/2) y)
    (hJ : 0<(E.card:ℝ)) (h1 : 2*x≤ε^3*E.card)
    (h2 : 4*y*((K:ℝ)+1)^2 ≤ ε^4*E.card)
    (hK : (K:ℝ)+2≤ε*E.card) (hR : (R.card:ℝ) ≤ ε*E.card)
    (hD : (E.card:ℝ) ≤ D.card+2*ε*E.card) : goal b N E δ := by
  have hd' : D ⊆ E := subset_union_left.trans hsub
  have hD' : (E.card:ℝ) ≤ 2*D.card := by nlinarith
  have hj : 0 < (D.card:ℝ) := by linarith
  have hh := feasible_pool b F hn (fun j hj => hq j (hd' hj)) hε hB hH hs hj
    (by linarith only [h1,mul_le_mul_of_nonneg_left hD' (by positivity : 0≤ε^3)])
    (by linarith only [h2,mul_le_mul_of_nonneg_left hD' (by positivity : 0≤ε^4)])
  let Y := (pool N).filter (feasible b D F ε)
  have hY : Y ⊆ pool N := filter_subset _ _
  have hv (e : Y) := eval_norm (hY e.property) hq
  have hy : (2/π-δ)*E.card + 2*(K+2) + 2*R.card ≤ (2/π-7*ε)*D.card := by
    have hp : 2/π ≤ 1 := (div_le_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_gt_three])
    have hd1 : (D.card:ℝ) ≤ E.card := by exact_mod_cast card_le_card hd'
    have hl := mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr hd1)
    linarith only [hl,hD,hK,hR,mul_le_mul_of_nonneg_left hd1 hε.le,
      mul_le_mul_of_nonneg_right hδ hJ.le,mul_pos hε hJ]
  obtain ⟨U,hU,hscore⟩ := common_rounds h hhigh hd hsub (fun e : Y => evalE e)
    hv (fun e => (mem_filter.mp e.property).2) hy
  rw [Fintype.card_coe] at hscore
  have hcard := large_filter hY (fun e => success b E U ((2/π-δ)*E.card) (evalE e))
  refine ⟨U,hU,le_trans ?_ (hscore.trans (Nat.cast_le.mpr hcard))⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left hh (by linarith : 0≤1-16*ε))
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
end Steer.Exact
end

noncomputable section
namespace Steer.Exact
open Finset Filter
open scoped Real Topology ComplexConjugate
open scoped Classical
variable {G : Type} [AddCommGroup G] [Fintype G] {J : Type} [Fintype J]
variable {N K n i j : ℕ} {t x y δ ε H T M : ℝ}
variable {b : ℕ → G} {R D Q : Finset ℕ}
variable {F : Fin K → AddChar G ℂ}
variable {I : Type} [Fintype I] {p q : J → ℝ}

lemma finite_goal (b : ℕ → G) (E : Finset ℕ)
    (hn : 8≤N) (hq : ∀ j ∈ E,0<j ∧ j<N)
    (hε : 0<ε) (hu : 100*ε≤1) (hδ : 100*ε≤δ)
    (hB : StableApprox (fun x => |x|) ε x) (hH : 0≤y)
    (hs : StableApprox (sg ε) (ε/2) y)
    (hJ : 0<(E.card:ℝ)) (h1 : 2*x≤ε^3*E.card)
    (h2 : 4*y*((K:ℝ)+1)^2 ≤ ε^4*E.card)
    (hK : (K:ℝ)+2≤ε*E.card) (hk : 0<K)
    (hG : 2*Fintype.card G < 2^K) (hlog : Real.log (Fintype.card G) ≤ K)
    (hT : 0<T) (hsize : 4*(K:ℝ)*E.card*Real.exp (T/2)<Real.exp T)
    (h3 : (K+2)*(16*(K:ℝ)) ≤ ε^2*E.card)
    (h4 : T*(K*(16*(K:ℝ))) ≤ ε^3*E.card) : goal b N E δ := by
  let τ := (K:ℝ)/(ε*E.card)
  let L := 16*(K:ℝ)/ε^2
  have ht : 0<τ := by unfold τ;positivity
  have hL : 0<L := by unfold L;positivity
  obtain ⟨R,hR,hr,hr'⟩ := choose_R b E ht
  let Q := E \ R
  have hQ : (Q.card:ℝ) ≤ E.card := by exact_mod_cast card_le_card (sdiff_subset (s:=E) (t:=R))
  have hsize' : 4*(K:ℝ)*Q.card*Real.exp (T/2)<Real.exp T := by
    apply lt_of_le_of_lt _ hsize
    gcongr
  obtain ⟨F,hF,k,hc⟩ := deck_span b Q hL.le hT hsize' hG
  let D := deck b Q T F k
  have hD : D ⊆ Q := filter_subset _ _
  have hh : (K+2)*(16*τ) ≤ ε := by
    unfold τ
    field_simp
    linarith only [h3]
  have hhigh : High b Q R L ε := by
    apply high_small hr' hL
    apply le_trans (mul_le_mul_of_nonneg_right hQ (by positivity))
    unfold τ L
    exact le_of_eq (by field_simp)
  have hd : Disjoint D R := Disjoint.mono_left hD sdiff_disjoint
  have hsub : D ∪ R ⊆ E := union_subset (hD.trans sdiff_subset) hR
  have hR' : (R.card:ℝ) ≤ ε*E.card := by
    apply le_of_mul_le_mul_left _ ht
    apply le_trans (hr.trans hlog)
    unfold τ;exact le_of_eq (by field_simp)
  refine combine (fun v hv p hp ha => round_close hc hD hr' ht hh v hv hp ha)
    hhigh hd hsub hn hq hε hu hδ hB hH hs hJ h1 h2 hK hR' ?_
  have ht' : T*(K*L) ≤ ε*E.card := by
    unfold L;field_simp;linarith only [h4]
  have hE : (Q.card:ℝ)+R.card=E.card := by exact_mod_cast card_sdiff_add_card_eq_card hR
  have hd' : (Q.card:ℝ) ≤ D.card+T*(K*L) := deck_card hF hT k
  linarith only [hd',ht',hE,hR']
end Steer.Exact
end

-- Encode all residue counts and choose a rank cap of order N to the power nine twentieths.

noncomputable section
namespace Steer.Exact
open Finset Filter
open scoped Real Topology ComplexConjugate
open scoped Classical
variable {G : Type} [AddCommGroup G] [Fintype G] {J : Type} [Fintype J]
variable {N K n i j : ℕ} {t x y δ ε H T M : ℝ}
variable {b : ℕ → G} {R D Q : Finset ℕ}
variable {F : Fin K → AddChar G ℂ}
variable {I : Type} [Fintype I] {p q : J → ℝ}

abbrev Histogram (N d : ℕ) := (Fin d × Fin d) → ZMod (N+1)
def column (N d : ℕ) (j : ℕ) : Histogram N d :=
  fun p => if j % p.1.val=p.2.val then 1 else 0

lemma hist_val (E : Finset ℕ) (hE : E.card ≤ N) {d : ℕ} (p : Fin d × Fin d) :
    (bal (column N d) E p).val=(E.filter fun j => j % p.1.val=p.2.val).card := by
  have h : (E.filter fun j => j % p.1.val=p.2.val).card < N+1 :=
    Nat.lt_succ_of_le ((card_filter_le ..).trans hE)
  rw [bal,Finset.sum_apply]
  simp only [column]
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,ZMod.val_natCast_of_lt h]

lemma hist_same {d : ℕ} (hd : ∀ m : ℕ,m^5 ≤ N → m<d)
    (hQ : Q.card ≤ N) {S U : Finset ℕ} (hS : S ⊆ Q) (hU : U ⊆ Q)
    (he : bal (column N d) S=bal (column N d) U) :
    ∀ m j : ℕ, 1 ≤ m → m^5 ≤ N → j < m →
      (S.filter fun q => q % m=j).card=(U.filter fun q => q % m=j).card := by
  intro m j _ hm hj
  let p : Fin d × Fin d := (⟨m,hd _ hm⟩,⟨j,hj.trans (hd _ hm)⟩)
  have h := congrArg ZMod.val (congrFun he p)
  rw [hist_val S ((card_le_card hS).trans hQ),hist_val U ((card_le_card hU).trans hQ)] at h
  exact h

lemma axis_bound (hT : 1 ≤ T) (ht : T^20=N) :
    ∃ d : ℕ,(d:ℝ) ≤ 2*T^4 ∧ ∀ m : ℕ,m^5 ≤ N → m<d := by
  refine ⟨⌊T^4⌋₊+1,?_,?_⟩
  · push_cast
    linarith [Nat.floor_le (by positivity : 0≤T^4),one_le_pow₀ hT (n:=4)]
  intro m hm
  have he : (m:ℝ) ≤ T^4 := by
    apply le_of_pow_le_pow_left₀ (by decide : (5:ℕ)≠0) (by positivity)
    rw [← pow_mul,show 4*5=20 by decide,ht]
    exact_mod_cast hm
  exact Nat.lt_succ_of_le (Nat.le_floor he)
end Steer.Exact
end

noncomputable section
namespace Steer.Exact
open Finset Filter
open scoped Real Topology ComplexConjugate
open scoped Classical
variable {G : Type} [AddCommGroup G] [Fintype G] {J : Type} [Fintype J]
variable {N K n i j : ℕ} {t x y δ ε H T M : ℝ}
variable {b : ℕ → G} {R D Q : Finset ℕ}
variable {F : Fin K → AddChar G ℂ}
variable {I : Type} [Fintype I] {p q : J → ℝ}

lemma hist_size {d : ℕ} (hn : 8≤N) (hd : (d:ℝ) ≤ 2*T^4)
    (hT : 1 ≤ T) (ht : 100*Real.log N ≤ T) (hk : T^9 ≤ K) :
    2*Fintype.card (Histogram N d) < 2^K ∧
    Real.log (Fintype.card (Histogram N d)) ≤ K := by
  have hn' : (8:ℝ) ≤ N := by exact_mod_cast hn
  have hn2 := Real.log_le_log (by norm_num : (0:ℝ)<2) (show (2:ℝ)≤N by linarith)
  have h3 : 3 ≤ (K:ℝ) := by
    linarith only [ht,hk,pow_le_pow_right₀ hT (by decide : 1≤(9:ℕ)),pow_one T,hn2,Real.log_two_gt_d9]
  have hl : Real.log (Fintype.card (Histogram N d)) ≤ (K:ℝ)/10 := by
    simp only [Histogram,Fintype.card_fun,ZMod.card,Fintype.card_prod,Fintype.card_fin,
      Nat.cast_pow,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Real.log_pow]
    have hL : Real.log ((N:ℝ)+1) ≤ T/50 := by
      have he := Real.log_le_log (show (0:ℝ)<N+1 by positivity)
        (show (N:ℝ)+1 ≤ (N:ℝ)^2 by nlinarith)
      rw [Real.log_pow] at he
      push_cast at he
      linarith
    calc
      _ ≤ (2*T^4)*(2*T^4)*(T/50) := by gcongr;exact Real.log_nonneg (by linarith)
      _ ≤ _ := by
        have hn9 := zero_le_one.trans (one_le_pow₀ hT (n:=9))
        linarith only [hk,hn9]
  refine ⟨?_,by linarith⟩
  have h : (2:ℝ)*Fintype.card (Histogram N d)<2^K := by
    rw [← Real.log_lt_log_iff (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity),Real.log_pow]
    nlinarith only [hl,h3,Real.log_two_lt_d9,Real.log_two_gt_d9]
  exact_mod_cast h

lemma union_size (hn : 8≤N) (hQ : Q.card ≤ N) (ht : 100*Real.log N ≤ T)
    (hK : (K:ℝ) ≤ 2*N) :
    4*(K:ℝ)*Q.card*Real.exp (T/2)<Real.exp T := by
  have hn' : (8:ℝ) ≤ N := by exact_mod_cast hn
  have hq : (Q.card:ℝ) ≤ N := by exact_mod_cast hQ
  have hl := Real.log_pos (show (1:ℝ)<N by linarith)
  have he : ((N:ℝ)^3)<Real.exp (T/2) := by
    rw [← Real.log_lt_log_iff (by positivity) (by positivity),Real.log_exp,Real.log_pow]
    push_cast
    linarith
  have hb : 4*(K:ℝ)*Q.card ≤ (N:ℝ)^3 := by
    calc
      _ ≤ 4*(2*(N:ℝ))*N := by gcongr
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hn' (sq_nonneg (N:ℝ))]
  calc
    _ < Real.exp (T/2)*Real.exp (T/2) := mul_lt_mul_of_pos_right (hb.trans_lt he) (Real.exp_pos _)
    _ = _ := by rw [← Real.exp_add,add_halves]
end Steer.Exact
end

noncomputable section
namespace Steer.Exact
open Finset Filter
open scoped Real Topology ComplexConjugate
open scoped Classical
variable {G : Type} [AddCommGroup G] [Fintype G] {J : Type} [Fintype J]
variable {N K n i j : ℕ} {t x y δ ε H T M : ℝ}
variable {b : ℕ → G} {R D Q : Finset ℕ}
variable {F : Fin K → AddChar G ℂ}
variable {I : Type} [Fintype I] {p q : J → ℝ}

lemma large_enough (hε : 0<ε) (hu : 100*ε ≤ 1) (hx : 0≤x) (hy : 0≤y)
    (hT : 1 ≤ T) (hK : (K:ℝ) ≤ 2*T^9)
    (h : (2*x+36*y+200)*T^19 ≤ ε^4*M) (hm : 0≤M) :
    0<M ∧ 2*x≤ε^3*M ∧ 4*y*((K:ℝ)+1)^2 ≤ ε^4*M ∧
    (K:ℝ)+2≤ε*M ∧ (K+2)*(16*(K:ℝ)) ≤ ε^2*M ∧
    T*(K*(16*(K:ℝ))) ≤ ε^3*M := by
  have he : ε ≤ 1 := by linarith
  have h1 := one_le_pow₀ hT (n:=9)
  have h2 := pow_le_pow_right₀ hT (by decide : 9≤(19:ℕ))
  have h3 := pow_le_pow_right₀ hT (by decide : 18≤(19:ℕ))
  have h4 : 200*T^19 ≤ ε^4*M := by
    linarith only [h,mul_nonneg hx (by positivity : 0≤T^19),mul_nonneg hy (by positivity : 0≤T^19)]
  have he1 (n : ℕ) (hn : n≤4) : ε^4*M ≤ ε^n*M :=
    mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hε.le he hn) hm
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · by_contra! hn
    rw [le_antisymm hn hm,mul_zero] at h4
    linarith
  · apply le_trans _ (he1 3 (by decide))
    linarith only [h,one_le_pow₀ hT (n:=19),mul_le_mul_of_nonneg_left (one_le_pow₀ hT (n:=19)) hx,
      mul_nonneg hy (by positivity : 0≤T^19)]
  · calc
      _ ≤ 4*y*(3*T^9)^2 := by gcongr;linarith
      _ ≤ _ := by linarith only [h,mul_le_mul_of_nonneg_left h3 hy,
        mul_nonneg hx (by positivity : 0≤T^19),h1,h2]
  · have h5 := he1 1 (by decide)
    rw [pow_one] at h5
    linarith
  · calc
      _ ≤ (4*T^9)*(16*(2*T^9)) := by gcongr;linarith
      _ ≤ _ := by linarith only [h4,h1,h2,h3,he1 2 (by decide)]
  calc
    _ ≤ T*(2*T^9*(16*(2*T^9))) := by gcongr
    _ ≤ _ := by linarith only [h4,h1,h2,he1 3 (by decide)]
end Steer.Exact
end

noncomputable section
namespace Steer.Exact
open Finset Filter
open scoped Real Topology ComplexConjugate
open scoped Classical
variable {G : Type} [AddCommGroup G] [Fintype G] {J : Type} [Fintype J]
variable {N K n i j : ℕ} {t x y δ ε H T M : ℝ}
variable {b : ℕ → G} {R D Q : Finset ℕ}
variable {F : Fin K → AddChar G ℂ}
variable {I : Type} [Fintype I] {p q : J → ℝ}

lemma grow (hε : 0<ε) (hx : 0≤x) (hy : 0≤y) :
    ∀ᶠ N : ℕ in atTop, ∃ T : ℝ, 1 ≤ T ∧ T^20=N ∧ 100*Real.log N ≤ T ∧
      (2*x+36*y+200)*T^19 ≤ ε^4*(N/(Real.log N)^2/10) := by
  let C := 2*x+36*y+200
  have hc : 0 < C := by unfold C;positivity
  have hh := (isLittleO_log_rpow_rpow_atTop 2 (show (0:ℝ)<1/20 by norm_num)).bound
    (show 0<ε^4/(10*C) by positivity)
  have hl := (isLittleO_log_rpow_rpow_atTop 1 (show (0:ℝ)<1/20 by norm_num)).bound
    (show (0:ℝ)<1/100 by norm_num)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hh,
    tendsto_natCast_atTop_atTop.eventually hl,eventually_ge_atTop 2] with N h1 h2 hN
  have hn : (1:ℝ)<N := by exact_mod_cast hN
  have hp : 0<(N:ℝ) := by linarith
  have hlog := Real.log_pos hn
  let T := (N:ℝ)^(1/20:ℝ)
  have ht : 1≤T := Real.one_le_rpow hn.le (by norm_num)
  have he : T^20=N := by
    unfold T
    rw [← Real.rpow_mul_natCast hp.le]
    norm_num
  rw [Real.rpow_one,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos hlog,abs_of_pos (by positivity)] at h2
  rw [Real.rpow_two,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg _),abs_of_pos (by positivity)] at h1
  refine ⟨T,ht,he,by unfold T;linarith only [h2],?_⟩
  change C*T^19 ≤ _
  have hh' : (Real.log N)^2*(10*C) ≤ ε^4*T := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at h1
    exact h1
  field_simp
  have he' : ε^4*T*T^19=ε^4*N := by rw [← he];ring
  linarith only [he',mul_le_mul_of_nonneg_right hh' (by positivity : 0≤T^19)]
end Steer.Exact
end

noncomputable section
namespace Steer.Exact
open Finset Filter
open scoped Real Topology ComplexConjugate
open scoped Classical
variable {G : Type} [AddCommGroup G] [Fintype G] {J : Type} [Fintype J]
variable {N K n i j : ℕ} {t x y δ ε H T M : ℝ}
variable {b : ℕ → G} {R D Q : Finset ℕ}
variable {F : Fin K → AddChar G ℂ}
variable {I : Type} [Fintype I] {p q : J → ℝ}

lemma sample_goal (hδ : 0<δ) :
    ∃ N₀ : ℕ, 8≤N₀ ∧ ∀ N : ℕ,N₀≤N → ∀ Q : Finset ℕ, (∀ j ∈ Q,0<j ∧ j<N) →
      Q.card ≤ N → (N:ℝ)/(Real.log N)^2/10 ≤ Q.card →
      ∃ d : ℕ,(∀ m : ℕ,m^5 ≤ N → m<d) ∧ goal (column N d) N Q δ := by
  let ε := min 1 δ / 100
  have he : 0<ε := by unfold ε;positivity
  have hu : 100*ε≤1 := by unfold ε;linarith [min_le_left (1:ℝ) δ]
  have hd : 100*ε≤δ := by unfold ε;linarith [min_le_right (1:ℝ) δ]
  obtain ⟨x,hx,hB⟩ := approx (fun x => |x|) (by fun_prop) he
  obtain ⟨y,hy,hs⟩ := approx (sg ε) (sg_cont he) (show 0 < ε/2 by positivity)
  obtain ⟨n,hn⟩ := eventually_atTop.mp (grow he hx hy)
  refine ⟨max 8 n,le_max_left _ _,?_⟩
  intro N hN Q hq hQ hM
  have h8 : 8 ≤ N := by omega
  obtain ⟨T,hT,ht,hl,hlarge⟩ := hn N (by omega)
  obtain ⟨d,h1,h2⟩ := axis_bound hT ht
  let K := ⌊T^9⌋₊+1
  have hk : T^9 ≤ (K:ℝ) := by unfold K;push_cast;exact (Nat.lt_floor_add_one _).le
  have hK : (K:ℝ) ≤ 2*T^9 := by
    unfold K
    push_cast
    linarith [Nat.floor_le (by positivity : 0≤T^9),one_le_pow₀ hT (n:=9)]
  have hnK : (K:ℝ) ≤ 2*N := by
    rw [← ht]
    exact hK.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hT (by decide)) (by norm_num))
  obtain ⟨hG,hlog⟩ := hist_size h8 h1 hT hl hk
  obtain ⟨hJ,h3,h4,h5,h6,h7⟩ := large_enough he hu hx hy hT hK
    (hlarge.trans (mul_le_mul_of_nonneg_left hM (by positivity))) (by positivity)
  exact ⟨d,h2,finite_goal _ Q h8 hq he hu hd hB hy hs hJ h3 h4 h5 (Nat.succ_pos _)
    hG hlog (zero_lt_one.trans_le hT) (union_size h8 hQ hl hnK) h6 h7⟩
end Steer.Exact
end


theorem Conjectures.TriangleLogSaving.Us03 : (open scoped Classical in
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
∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, 8 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → Even N →
let Q := sample N
let M : ℝ := Q.card
(N:ℝ)/(Real.log N)^2/10 ≤ M →
∃ X : Finset Pair, (∀ e, e ∈ X ↔ mem N e) ∧
let same := fun S T : Finset ℕ =>
 ∀ d j : ℕ, 1 ≤ d → d^5 ≤ N → j < d →
 (S.filter fun q => q % d=j).card = (T.filter fun q => q % d=j).card
∃ U : Finset ℕ, U ⊆ Q ∧
let ok := fun e : Pair => ∃ S T : Finset ℕ, S ⊆ Q ∧ T ⊆ Q ∧ same S U ∧ same T U ∧
 (2/Real.pi-ε)*M ≤ ‖(∑ q ∈ S, val e q)-(∑ q ∈ T, val e q)‖
letI : DecidablePred ok := fun e => Classical.propDecidable (ok e)
(1-ε)*X.card ≤ ((X.filter ok).card:ℝ)) := by
  classical
  intro rough sample Pair mem val ε hε
  obtain ⟨N₀,h₀,hN⟩ := Steer.Exact.sample_goal hε
  refine ⟨N₀,h₀,?_⟩
  intro N hn _ Q M hM
  have hq : ∀ j ∈ Q,0<j ∧ j<N := by
    intro j hj
    obtain ⟨hj,hj',_⟩ := Finset.mem_filter.mp hj
    exact ⟨by omega,Finset.mem_range.mp hj⟩
  have hQ : Q.card ≤ N := by
    simpa using Finset.card_le_card (show Q ⊆ Finset.range N from Finset.filter_subset _ _)
  obtain ⟨d,hd,U,hU,hgood⟩ := hN N hn Q hq hQ hM
  refine ⟨Steer.pool N,Steer.pool_eq N,?_⟩
  intro same
  refine ⟨U,hU,?_⟩
  intro ok
  apply le_trans hgood
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro e he
  obtain ⟨he,S,T,hS,hT,h₁,h₂,h₃⟩ := Finset.mem_filter.mp he
  exact Finset.mem_filter.mpr ⟨he,S,T,hS,hT,
    Steer.Exact.hist_same hd hQ hS hU h₁,Steer.Exact.hist_same hd hQ hT hU h₂,h₃⟩
