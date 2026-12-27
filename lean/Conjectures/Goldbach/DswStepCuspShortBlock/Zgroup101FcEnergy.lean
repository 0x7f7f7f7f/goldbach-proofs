import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup100DirIsolate

section zFcEnergy

/-! Adapted from F3bgcWeilTwoFullModulusMoment.Fourier by @zhengjieji (Apache-2.0), in dimension two with arbitrary vertex weights. -/
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace DSWBlock.Phase.Count
variable {F : Type} [Field F] [Fintype F] {I : Type} [Fintype I]

theorem chain_energy (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (h : F) (hh : h ≠ 0)
    (f : Pt F → ℂ) (C : ℝ) (hf : ∀ a, ‖f a‖ ≤ C)
    {k : ℕ} (g : Fin k → Pt F → F) :
    (∑ y, ‖chainValue ψ h f g y‖ ^ 2) ≤
      (C ^ k * (Fintype.card F : ℝ) ^ k * (Fintype.card F:ℝ)) ^ 2 := by
  induction k with
  | zero =>
    simp [chainValue, chainPhase,pt_card,Pt,Nat.cast_pow]
  | succ k ih =>
    let z := chainValue ψ h f (fun i : Fin k => g i.succ)
    let q : ℝ := Fintype.card F
    have hq : 0 ≤ q := Nat.cast_nonneg _
    simp_rw [chain_step ψ h f g]
    rw [chain_parseval ψ hψ h hh,pt_card,Nat.cast_pow]
    refine le_trans (b := q^2 * (C^2 * (∑ a, ‖z a‖ ^ 2))) ?_ ?_
    · refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg q)
      rw [mul_sum]
      refine sum_le_sum fun a _ => ?_
      rw [norm_mul, norm_mul, ψ.norm_apply, mul_one, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hf a) _) (sq_nonneg _)
    · refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (ih (fun i => g i.succ)) (sq_nonneg _)) (sq_nonneg q)).trans ?_
      change q^2 * (C^2 * (C^k * q^k * q)^2) ≤
        (C^(k+1) * q^(k+1) * q)^2
      rw [pow_succ C, pow_succ q]
      simp only [mul_pow]
      exact le_of_eq (by ring)

theorem chain_bound (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (h : F) (hh : h ≠ 0)
    (f : Pt F → ℂ) (C : ℝ) (hC : 0 ≤ C) (hf : ∀ a, ‖f a‖ ≤ C)
    {k : ℕ} (g : Fin k → Pt F → F) (y : Pt F) :
    ‖chainValue ψ h f g y‖ ≤
      C ^ k * (Fintype.card F : ℝ) ^ k * (Fintype.card F:ℝ) := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  exact (single_le_sum (f := fun b => ‖chainValue ψ h f g b‖^2)
    (fun _ _ => sq_nonneg _) (mem_univ y)).trans (chain_energy ψ hψ h hh f C hf g)

end DSWBlock.Phase.Count

end

end zFcEnergy

section zFcLog

/-! Summing the nonzero logarithmic coordinate gives an integer and satisfies the two-dimensional Fourier bound. -/
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace DSWBlock.Phase.Count
variable {F : Type} [Field F] [Fintype F] {I : Type} [Fintype I]

variable {k : ℕ}

def totalLog (ψ : AddChar F ℂ) (f : Pt F → ℂ) (g : Fin k → Pt F → F) : ℂ :=
  -∑ h : F with h≠0, ψ h * chainValue ψ h f g 0

def intLog (f : Pt F → ℕ) (g : Fin k → Pt F → F) : ℤ :=
  ∑ x, (∏ i, (f (x i):ℤ)) * (1 - if 1+chainPhase g 0 x=0 then (Fintype.card F:ℤ) else 0)

lemma orth (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (a : F) :
    -(∑ x : F with x ≠ 0, ψ (x*a)) = 1 - if a=0 then (Fintype.card F:ℂ) else 0 := by
  have he : (∑ x, ψ (x*a))=if a=0 then (Fintype.card F:ℂ) else 0 := by
    rw [AddChar.sum_mulShift _ (AddChar.IsPrimitive.of_ne_one hψ)]
    split <;>simp
  rw [←he,←sum_filter_add_sum_filter_not univ (fun x => x ≠ 0)]
  simp [sum_filter]

lemma totalLog_integer (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (f : Pt F → ℕ)
    (g : Fin k → Pt F → F) :
    totalLog ψ (fun x => f x) g = (intLog f g:ℂ) := by
  rw [totalLog,intLog]
  simp only [chainValue,mul_sum]
  rw [sum_comm,←sum_neg_distrib,Int.cast_sum]
  apply sum_congr rfl
  intro x _
  push_cast
  rw [←orth ψ hψ,mul_neg,mul_sum]
  congr 1
  apply sum_congr rfl
  intro y _
  rw [mul_add,mul_one,ψ.map_add_eq_mul]
  ring

end DSWBlock.Phase.Count

end

end zFcLog

section zFcGrowth

/-! The logarithmic Fourier chain costs one field-size factor per vertex, plus two overall. -/
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace DSWBlock.Phase.Count
variable {F : Type} [Field F] [Fintype F] {I : Type} [Fintype I]

variable {k : ℕ}

lemma intLog_bound (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (f : Pt F → ℕ)
    (g : Fin k → Pt F → F) {B : ℝ} (hB : 0≤B) (h : ∀ x, (f x:ℝ) ≤ B) :
    |(intLog f g:ℝ)| ≤ B^k * (Fintype.card F:ℝ)^k * (Fintype.card F:ℝ)^2 := by
  have hf (a : Pt F) : ‖(f a:ℂ)‖ ≤ B := by simpa using h a
  rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_intCast,
    ←totalLog_integer ψ hψ,totalLog,norm_neg]
  let q : ℝ := Fintype.card F
  have hq : 0 ≤ q := Nat.cast_nonneg _
  refine (norm_sum_le ..).trans (le_trans (b:=∑ _h : F with _h≠0, B^k*q^k*q)
    (sum_le_sum fun a ha => ?_) ?_)
  · rw [norm_mul,ψ.norm_apply,one_mul]
    exact chain_bound ψ hψ a (mem_filter.mp ha).2 _ B hB hf _ _
  rw [sum_const,nsmul_eq_mul]
  have hn : (#(univ.filter fun a : F => a≠0):ℝ) ≤ q := by
    exact Nat.cast_le.mpr ((card_filter_le _ _).trans (card_univ.le))
  exact (mul_le_mul_of_nonneg_right hn (by positivity : 0≤B^k*q^k*q)).trans
    (by change q*(B^k*q^k*q) ≤ B^k*q^k*q^2; exact le_of_eq (by ring))

end DSWBlock.Phase.Count

end

end zFcGrowth

section zFcCharacter

/-! Specialization of the p-adic trace via the chosen complex embedding. -/
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace DSWBlock.Phase.Count
variable {F : Type} [Field F] [Fintype F] {I : Type} [Fintype I]
open Dwork TgfqtLongProof TgfqtLongProof.EvalSum FullMoment DSWBlock.Phase.Germ
variable [BasePrime] {d n k : ℕ} {A : Type} [Fintype A] {a : A → FF pz d 1}
  {W : A → Index I}

def psi (d n : ℕ) : AddChar (FF pz d n) ℂ where
  toFun x := arch (EvalSum.add pz d n x)
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by rw [AddChar.map_add_eq_mul,map_mul]

lemma psi_ne (d n : ℕ) : psi d n≠1 := by
  intro h
  apply canonicalAddChar_ne_one pz d n dworkTheta_one_pow_p dworkTheta_one_ne_one
  ext x
  apply arch.injective
  change psi d n x = arch 1
  rw [h,map_one];rfl

lemma field_count (hd : 0<d) (hn : 0<n) : Fintype.card (FF pz d n)=(pz^d)^n := by
  rw [card_fqSubfield pz d n hd hn,pow_mul]

lemma arch_affine (a : A → FF pz d 1) (W : A → Index I) (n : ℕ) :
    arch (EvalSum.twisted a W ∅ n)=∑ x, psi d n (poly a W x) := by
  simp only [EvalSum.twisted,sign,notMem_empty,ite_false,prod_const_one,one_mul,map_sum]
  rfl

lemma arch_log (a : A → FF pz d 1) (W : A → Index I) (i : I) (n : ℕ) :
    arch (-logTwisted a W ∅ i n)= -∑ x with x i≠0, psi d n (poly a W x) := by
  simp only [logTwisted,sign,notMem_empty,ite_false,prod_const_one,one_mul,map_neg,map_sum]
  rfl

end DSWBlock.Phase.Count

end

end zFcCharacter

section zFcJoin

/-! Evaluation of the lifted tensor phase as a sum of independent rows and one coupling. -/
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace DSWBlock.Phase.Count
variable {F : Type} [Field F] [Fintype F] {I : Type} [Fintype I]
open Dwork TgfqtLongProof TgfqtLongProof.EvalSum FullMoment DSWBlock.Phase.Germ
variable [BasePrime] {d n k : ℕ} {A : Type} [Fintype A] {a : A → FF pz d 1}
  {W : A → Index I}

variable {B : Type} [Fintype B]
abbrev MatrixArgs (k : ℕ) (I F : Type) := Option (Fin k × I) → F

def row (x : MatrixArgs k I F) (i : Fin k) (l : I) := x (some (i,l))
def coords (x : MatrixArgs k I F) (i : Fin k × I) := x (some i)

lemma prod_row (x : MatrixArgs k I F) (j : Fin k) (w : Index I) :
    ∏ i, x i ^ chainEmbIdx j w i = ∏ i, row x j i ^ w i := by
  rw [Fintype.prod_option]
  simp only [chainEmbIdx,pow_zero,one_mul,Fintype.prod_prod_type]
  rw [prod_eq_single j]
  · simp [row]
  · intro i _ hi;simp [hi]
  exact fun h => (h (mem_univ j)).elim

lemma prod_coupling (x : MatrixArgs k I F) (w : Index (Fin k × I)) :
    ∏ i, x i ^ chainHEdge w i = x none * ∏ i, coords x i ^ w i := by
  rw [Fintype.prod_option]
  simp only [chainHEdge,pow_one,coords]

lemma poly_join (a : A → FF pz d 1) (b : B → FF pz d 1)
    (W : A → Index I) (V : B → Index (Fin k × I)) (x : MatrixArgs k I (FF pz d n)) :
    poly (joinCoeff k a b) (joinIndex W V) x =
      (∑ i, poly a W (row x i)) + x none * poly b V (coords x) := by
  rw [poly,Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [poly,joinCoeff,joinIndex,Sum.elim_inl,Sum.elim_inr,prod_row,prod_coupling,mul_sum]
  exact congrArg ((∑ i, poly a W (row x i)) + ·) (sum_congr rfl fun _ _ => mul_left_comm ..)

end DSWBlock.Phase.Count

end

end zFcJoin

section zFcMatrix

/-! Grouping the auxiliary variables by base point and by fiber. -/
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace DSWBlock.Phase.Count
variable {F : Type} [Field F] [Fintype F] {I : Type} [Fintype I]
open Dwork TgfqtLongProof TgfqtLongProof.EvalSum FullMoment DSWBlock.Phase.Germ
variable [BasePrime] {d n k : ℕ} {A : Type} [Fintype A] {a : A → FF pz d 1}
  {W : A → Index I}
variable {B D : Type} [Fintype B] [Fintype D] {b : B → FF pz d 1}
  {V : B → Index (Fin k × I)}

def build (E : (I → F) ≃ Pt F × D)
    (h : F) (x : Fin k → Pt F) (z : Fin k → D) : MatrixArgs k I F
  | none => h
  | some (i,j) => E.symm (x i,z i) j

def matrixEquiv (k : ℕ) (E : (I → F) ≃ Pt F × D) :
    (F × (Fin k → Pt F) × (Fin k → D)) ≃ MatrixArgs k I F where
  toFun p := build E p.1 p.2.1 p.2.2
  invFun x := (x none, fun i => (E (row x i)).1,fun i => (E (row x i)).2)
  left_inv p := by
    rcases p with ⟨h,x,z⟩
    have he (i) : row (build E h x z) i=E.symm (x i,z i) := rfl
    simp only [he,E.apply_symm_apply]
    rfl
  right_inv x := by
    funext i
    rcases i with _|⟨j,l⟩
    · rfl
    change E.symm ((E (row x j)).1,(E (row x j)).2) l=_
    rw [Prod.mk.eta,E.symm_apply_apply];rfl

def Vertex (E : (I → F) ≃ Pt F × D) (ψ : AddChar F ℂ)
    (P : (I → F) → F) (f : Pt F → ℕ) :=
  ∀ x, ∑ z : D, ψ (P (E.symm (x,z)))=(f x:ℂ)

lemma Vertex.sum {E : (I → F) ≃ Pt F × D} {ψ : AddChar F ℂ}
    {P : (I → F) → F} {f : Pt F → ℕ} (h : Vertex E ψ P f) :
    (∑ x, ψ (P x)) = ((∑ y, f y : ℕ) : ℂ) := by
  rw [←E.symm.sum_comp,Fintype.sum_prod_type,Nat.cast_sum]
  exact sum_congr rfl fun x _ => h x

lemma Vertex.tensor {E : (I → F) ≃ Pt F × D} {ψ : AddChar F ℂ}
    {P : (I → F) → F} {f : Pt F → ℕ} (h : Vertex E ψ P f)
    (x : Fin k → Pt F) :
    (∑ z : Fin k → D, ψ (∑ i, P (E.symm (x i,z i)))) = ∏ i, (f (x i):ℂ) := by
  unfold Vertex at h
  simp_rw [add_sum,←h]
  exact (Fintype.prod_sum (fun i z => ψ (P (E.symm (x i,z))))).symm

end DSWBlock.Phase.Count

end

end zFcMatrix

section zFcLogTrace

/-! The joined trace is the integral Fourier chain with the prescribed vertex counts. -/
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace DSWBlock.Phase.Count
variable {F : Type} [Field F] [Fintype F] {I : Type} [Fintype I]
open Dwork TgfqtLongProof TgfqtLongProof.EvalSum FullMoment DSWBlock.Phase.Germ
variable [BasePrime] {d n k : ℕ} {A : Type} [Fintype A] {a : A → FF pz d 1}
  {W : A → Index I}
variable {B D : Type} [Fintype B] [Fintype D] {b : B → FF pz d 1}
  {V : B → Index (Fin k × I)}

def Coupling (E : (I → FF pz d n) ≃ Pt (FF pz d n) × D)
    (b : B → FF pz d 1) (V : B → Index (Fin k × I))
    (g : Fin k → Pt (FF pz d n) → FF pz d n) :=
  ∀ (h : FF pz d n) (x : Fin k → Pt (FF pz d n)) (z : Fin k → D),
    poly b V (coords (build E h x z))=1+chainPhase g 0 x

lemma logVertex {E : (I → FF pz d n) ≃ Pt (FF pz d n) × D}
    {f : Pt (FF pz d n) → ℕ} (h : Vertex E (psi d n) (poly a W) f)
    {g : Fin k → Pt (FF pz d n) → FF pz d n} (hc : Coupling E b V g)
    (y : FF pz d n) :
    (∑ x, ∑ z, psi d n (poly (joinCoeff k a b) (joinIndex W V) (build E y x z))) =
      psi d n y * chainValue (psi d n) y (fun p => f p) g 0 := by
  rw [chainValue,mul_sum]
  apply sum_congr rfl
  intro x _
  have he (z : Fin k → D) (i) : row (build E y x z) i=E.symm (x i,z i) := rfl
  have hn (z : Fin k → D) : build E y x z none=y := rfl
  unfold Coupling at hc
  simp only [poly_join,hc,he,hn,mul_add,mul_one,AddChar.map_add_eq_mul,←sum_mul,h.tensor]
  ring

lemma logTrace {E : (I → FF pz d n) ≃ Pt (FF pz d n) × D}
    {f : Pt (FF pz d n) → ℕ} (h : Vertex E (psi d n) (poly a W) f)
    {g : Fin k → Pt (FF pz d n) → FF pz d n} (hc : Coupling E b V g) :
    -logTwisted (joinCoeff k a b) (joinIndex W V) ∅ none n = (intLog f g:K) := by
  apply arch.injective
  rw [arch_log,map_intCast,←totalLog_integer (psi d n) (psi_ne d n),totalLog,
    sum_filter]
  apply congrArg Neg.neg
  trans ∑ q : FF pz d n × (Fin k → Pt (FF pz d n)) × (Fin k → D), if q.1 ≠ 0 then
    psi d n (poly (joinCoeff k a b) (joinIndex W V) (build E q.1 q.2.1 q.2.2)) else 0
  · symm
    letI : DecidableEq (Option (Fin k × I)) := fun x y => Classical.propDecidable (x=y)
    apply Fintype.sum_equiv (matrixEquiv k E)
    intro q;rfl
  rw [Fintype.sum_prod_type,sum_filter]
  refine sum_congr rfl fun y _ => ?_
  rw [Fintype.sum_prod_type]
  by_cases hy : y=0
  · simp [matrixEquiv,build,hy]
  rw [ite_eq_left hy,←logVertex h hc y]
  exact sum_congr rfl fun x _ => sum_congr rfl fun z _ => ite_eq_left hy

end DSWBlock.Phase.Count

end

end zFcLogTrace

section zFcPackage

/-! Trace integrality and growth from the vertex model. -/
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace DSWBlock.Phase.Count
variable {F : Type} [Field F] [Fintype F] {I : Type} [Fintype I]
open Dwork TgfqtLongProof TgfqtLongProof.EvalSum FullMoment DSWBlock.Phase.Germ
variable [BasePrime] {d n k : ℕ} {A : Type} [Fintype A] {a : A → FF pz d 1}
  {W : A → Index I}
variable {B D : Type} [Fintype B] [Fintype D] {b : B → FF pz d 1}
  {V : B → Index (Fin k × I)}
variable {q C₀ D₀ : ℝ} {f : ℕ → ℂ}

lemma integer_powers {F : ℕ → K} (hD : 0<D₀) (hC : 0≤C₀)
    (h : ∀ n, 0<n → ∃ z : ℤ, F n=(z:K) ∧ |(z:ℝ)|≤C₀*D₀^n) :
    ∃ s, IntegerTrace F s ∧ Growth s D₀ := by
  choose! v hv hb using h
  let s : ℕ → ℤ := fun n => if 0<n then v n else 0
  have hg : Growth s D₀ := ⟨C₀,hC,fun j hj => by simpa [s,hj] using hb j hj⟩
  exact ⟨s,integer_of_growth (by simp [s]) (fun j hj => by simp [s,hj,hv j hj]) hD hg,hg⟩

structure Data (a : A → FF pz d 1) (W : A → Index I) (q C₀ D₀ : ℝ) (f : ℕ → ℂ) where
  hd : 0<d
  hq : q=(pz:ℝ)^d
  base : 0<C₀
  scale : 0<D₀
  Fib : ℕ → Type
  [fin : ∀ n, Fintype (Fib n)]
  E : ∀ n, (I → FF pz d n) ≃ Pt (FF pz d n) × Fib n
  v : ∀ n, Pt (FF pz d n) → ℕ
  fiber : ∀ n, 0<n → Vertex (E n) (psi d n) (poly a W) (v n)
  bound : ∀ n, 0<n → ∀ x, (v n x:ℝ) ≤ C₀ * D₀^n
  mass : ∀ n, 0<n → f n = ((∑ x, v n x:ℕ):ℂ) / (C₀:ℂ) / (D₀:ℂ)^n

instance (T : Data a W q C₀ D₀ f) (n : ℕ) : Fintype (T.Fib n) := T.fin n

variable (M : Data a W q C₀ D₀ f)
include M

lemma Data.positive : 0<q := by
  rw [M.hq]
  exact pow_pos (by exact_mod_cast pprime.pos) _

lemma Data.extension (hn : 0<n) : (Fintype.card (FF pz d n):ℝ)=q^n := by
  rw [field_count M.hd hn,M.hq,Nat.cast_pow,Nat.cast_pow]

lemma Data.trace_eq (hn : 0<n) :
    EvalSum.twisted a W ∅ n=((∑ x, M.v n x:ℕ):K) := by
  apply arch.injective
  rw [arch_affine,map_natCast]
  exact (M.fiber n hn).sum

end DSWBlock.Phase.Count

end

end zFcPackage

section zFcStandard

/-! The affine moment is an integer trace divided by the Fourier scale. -/
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace DSWBlock.Phase.Count
variable {F : Type} [Field F] [Fintype F] {I : Type} [Fintype I]
open Dwork TgfqtLongProof TgfqtLongProof.EvalSum FullMoment DSWBlock.Phase.Germ
variable [BasePrime] {d n k : ℕ} {A : Type} [Fintype A] {a : A → FF pz d 1}
  {W : A → Index I}
variable {B D : Type} [Fintype B] [Fintype D] {b : B → FF pz d 1}
  {V : B → Index (Fin k × I)}
variable {q C₀ D₀ : ℝ} {f : ℕ → ℂ}
variable (M : Data a W q C₀ D₀ f)
include M

lemma Data.standard :
    ∃ s, IntegerTrace (EvalSum.twisted a W ∅) s ∧
      ∀ n, 0<n → f n = (s n:ℂ)/(C₀:ℂ)/(D₀:ℂ)^n := by
  have hq := M.positive
  have hC := M.base
  have hD := M.scale
  have hf (n : ℕ) (hn : 0<n) :
      ∃ z : ℤ, EvalSum.twisted a W ∅ n=(z:K) ∧ |(z:ℝ)|≤C₀*(q^2*D₀)^n := by
    refine ⟨(∑ x, M.v n x:ℕ),by rw [Int.cast_natCast,M.trace_eq hn],?_⟩
    rw [Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg _),Nat.cast_sum]
    refine (sum_le_sum fun x (_ : x ∈ univ) => M.bound n hn x).trans ?_
    rw [sum_const,card_univ,nsmul_eq_mul,pt_card,Nat.cast_pow,M.extension hn,mul_pow,
      ←pow_mul,←pow_mul,mul_comm n]
    exact le_of_eq (by ring)
  obtain ⟨s,hs,_⟩ := integer_powers (by positivity) hC.le hf
  refine ⟨s,hs,fun n hn => ?_⟩
  have he := congrArg arch ((hs.eqn n hn).symm.trans (M.trace_eq hn))
  rw [map_intCast,map_natCast] at he
  rw [he,M.mass n hn]

lemma Data.logarithm (b : B → FF pz d 1) (V : B → Index (Fin k × I))
    (h : ∀ n, 0<n → ∃ g, Coupling (M.E n) b V g) :
    ∃ s, IntegerTrace (fun j => -logTwisted (joinCoeff k a b) (joinIndex W V) ∅ none j) s ∧
      Growth s ((q*D₀)^k*q^2) := by
  have hq := M.positive
  have hC := M.base
  have hD := M.scale
  refine integer_powers (C₀:=C₀^k) (by positivity) (by positivity) fun n hn => ?_
  obtain ⟨g,hg⟩ := h n hn
  refine ⟨_,logTrace (M.fiber n hn) hg,?_⟩
  refine (intLog_bound (psi d n) (psi_ne d n) (M.v n) g (by positivity) (M.bound n hn)).trans ?_
  rw [M.extension hn]
  exact le_of_eq (by simp only [mul_pow,←pow_mul];ring)

end DSWBlock.Phase.Count

end

end zFcStandard

section zFcCertificate

/-! Reduction to affine vanishing and concentration for one family of coupled phases. -/
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace DSWBlock.Phase.Count
variable {F : Type} [Field F] [Fintype F] {I : Type} [Fintype I]
open Dwork TgfqtLongProof TgfqtLongProof.EvalSum FullMoment DSWBlock.Phase.Germ
variable [BasePrime] {d n k : ℕ} {A : Type} [Fintype A] {a : A → FF pz d 1}
  {W : A → Index I}
variable {B D : Type} [Fintype B] [Fintype D] {b : B → FF pz d 1}
  {V : B → Index (Fin k × I)}
variable {q C₀ D₀ : ℝ} {f : ℕ → ℂ}
variable (M : Data a W q C₀ D₀ f)
include M

def Data.Linked (k : ℕ) :=
  ∃ (B : Type) (_b : Fintype B), letI := _b
    ∃ (b : B → FF pz d 1) (V : B → Index (Fin k × I)),
      Nonempty (LogData (joinCoeff k a b) (joinIndex W V) none) ∧
      ∀ n, 0<n → ∃ g, Coupling (M.E n) b V g

lemma Data.aux (h : M.Linked k) : Nonempty (Auxiliary a W k ((q*D₀)^k*q^2)) := by
  obtain ⟨B,hB,b,V,⟨L⟩,h⟩ := h
  obtain ⟨t,ht,hg⟩ := M.logarithm b V h
  exact ⟨{Y:=B, b:=b,V:=V,analytic:=L,t:=t,trace:=ht,growth:=hg}⟩

lemma Data.certificate {c : ℕ} (P : AffineData a W n c) (H : ∀ k, 1≤k → M.Linked k) :
    Nonempty (DSWBlock.Moment.Certificate q C₀ c f) := by
  obtain ⟨s,hs,he⟩ := M.standard
  refine ⟨{d:=d,hd:=M.hd,I:=I,A:=A,a:=a,W:=W,n:=n,P:=P,s:=s,trace:=hs,
             D:=D₀,L:=q^2,hD:=M.scale,hL:=pow_pos M.positive _,eqn:=he,
             chains:=fun k hk => M.aux (H k hk)}⟩

end DSWBlock.Phase.Count

end

end zFcCertificate

section zFcVariables

/-! Two base coordinates, one matrix tuple and one Fourier dual tuple. -/
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace DSWBlock.Phase.Count
variable {F : Type} [Field F] [Fintype F] {I : Type} [Fintype I]
open Dwork TgfqtLongProof TgfqtLongProof.EvalSum FullMoment DSWBlock.Phase.Germ
variable [BasePrime] {d n k : ℕ} {A : Type} [Fintype A] {a : A → FF pz d 1}
  {W : A → Index I}
variable {B D : Type} [Fintype B] [Fintype D] {b : B → FF pz d 1}
  {V : B → Index (Fin k × I)}
open TgfqtLongProof.EvalSum.Action
variable {G : Type} [Fintype G]

abbrev Var (G : Type) := Bool ⊕ G ⊕ G

def base (j : Bool) : Var G := .inl j
def src (i : G) : Var G := .inr (.inl i)
def dst (i : G) : Var G := .inr (.inr i)

def input (x : Pt F) (g y : G → F) : Var G → F :=
  Sum.elim x (Sum.elim g y)

def split (G F : Type) : (Var G → F) ≃ Pt F × (G → F) × (G → F) where
  toFun x := (fun i => x (base i), fun j => x (src j), fun j => x (dst j))
  invFun p := Sum.elim p.1 (Sum.elim p.2.1 p.2.2)
  left_inv x := by funext i;rcases i with j|j|j <;>rfl
  right_inv _ := rfl

def countZeros (P : Pt F → (G → F) → G → F) (x : Pt F) :=
  #(univ.filter (fun g => P x g=0))

lemma standard_vertex (ψ : AddChar F ℂ) (hψ : ψ≠1)
    (P : Pt F → (G → F) → G → F) (Z : (Var G → F) → F)
    (hz : ∀ x g y, Z (input x g y)=Dot G F y (P x g)) :
    Vertex (split G F) ψ Z (fun x => Fintype.card F^Fintype.card G * countZeros P x) := by
  intro x
  rw [Fintype.sum_prod_type]
  have he (g : G → F) :
      ∑ y, ψ (Z ((split G F).symm (x,g,y))) =
        if P x g=0 then (Fintype.card (G → F):ℂ) else 0 := by
    change (∑ y, ψ (Z (input x g y)))=_
    simpa only [hz,one_mul] using sum_dot ψ hψ 1 one_ne_zero (P x g)
  simp only [he,←sum_filter,sum_const,nsmul_eq_mul,countZeros,Fintype.card_fun,
    Nat.cast_mul,Nat.cast_pow]
  ring

end DSWBlock.Phase.Count

end

end zFcVariables

section zFcCoupler

/-! The coupling is the sum of the pure base powers, adjacent dot products and one constant. -/
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace DSWBlock.Phase.Count
variable {F : Type} [Field F] [Fintype F] {I : Type} [Fintype I]
open Dwork TgfqtLongProof TgfqtLongProof.EvalSum FullMoment DSWBlock.Phase.Germ
variable [BasePrime] {d n k : ℕ} {A : Type} [Fintype A] {a : A → FF pz d 1}
  {W : A → Index I}
variable {B D : Type} [Fintype B] [Fintype D] {b : B → FF pz d 1}
  {V : B → Index (Fin k × I)}
open TgfqtLongProof.EvalSum.Action
variable {G : Type} [Fintype G]

abbrev Link (k : ℕ) := Unit ⊕ (Fin (k+1) × Bool) ⊕ (Fin k × Bool)
def links (G : Type) (M : ℕ) : Link k → Index (Fin (k+1) × Var G)
  | .inl _ => 0
  | .inr (.inl (i,j)) => M • coord (i,base j)
  | .inr (.inr (i,j)) => coord (i.castSucc,base j)+coord (i.succ,base j)

def ev (x : I → F) (w : Index I) := ∏ i, x i ^ w i
lemma ev_coord (x : I → F) (i : I) : ev x (coord i) = x i := by simp [ev,coord]
lemma ev_add (x : I → F) (m n : Index I) : ev x (m+n)=ev x m * ev x n := by
  simp [ev,pow_add,prod_mul_distrib]
lemma ev_smul (x : I → F) (k : ℕ) (m : Index I) : ev x (k • m)=ev x m ^ k := by
  simp only [ev,Pi.smul_apply,smul_eq_mul,←Finset.prod_pow]
  exact prod_congr rfl fun i _ => by rw [mul_comm k,pow_mul]

def fieldLink (x : Fin (k+1) → Pt F) (M : ℕ) : F :=
  1 + chainPhase (fun _ y => ∑ j, y j ^ M) 0 x

lemma links_eval (v : Fin (k+1) × Var G → F) (M : ℕ) :
    ∑ a : Link k, ev v (links G M a) =
      fieldLink (fun i j => v (i,base j)) M := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_prod_type,
    Fintype.sum_prod_type (f:=fun p : Fin k × Bool => ev v (links G M (.inr (.inr p)))),
    fieldLink,chainPhase_eq,pair,dot_zero,zero_add]
  simp only [links,ev_smul,ev_add,ev_coord,Fintype.sum_unique,pair,Dot]
  have he : ev v 0=1 := by simp [ev]
  rw [he]

end DSWBlock.Phase.Count

end

end zFcCoupler

section zFcLinkData

/-! Automatic construction of the arithmetic part of every auxiliary certificate. -/
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace DSWBlock.Phase.Count
variable {F : Type} [Field F] [Fintype F] {I : Type} [Fintype I]
open Dwork TgfqtLongProof TgfqtLongProof.EvalSum FullMoment DSWBlock.Phase.Germ
variable [BasePrime] {d n k : ℕ} {A : Type} [Fintype A] {a : A → FF pz d 1}
  {W : A → Index I}
variable {B D : Type} [Fintype B] [Fintype D] {b : B → FF pz d 1}
  {V : B → Index (Fin k × I)}
open TgfqtLongProof.EvalSum.Action
variable {G : Type} [Fintype G]

def ones (d k : ℕ) : Link k → FF pz d 1 := fun _ => 1

lemma link_eq (G : Type) [Fintype G] (d n k M : ℕ) :
    Coupling (split G (FF pz d n)) (ones d k) (links G M)
      (fun _ y => ∑ j, y j ^ M) := by
  intro h x z
  simp only [poly,ones,map_one,one_mul]
  exact links_eval (coords (build _ h x z)) M

variable {a : A → FF pz d 1} {W : A → Index (Var G)}

def LinkedForm (a : A → FF pz d 1) (W : A → Index (Var G)) :=
  ∀ k : ℕ, ∃ M : ℕ, Nonempty (LogData (joinCoeff (k+1) a (ones d k)) (joinIndex W (links G M)) none)

variable {q C₀ D₀ : ℝ} {f : ℕ → ℂ}

def arrange (F : Type) : Pt F ≃ F × F where
  toFun x := (x false,x true)
  invFun p i := if i then p.2 else p.1
  left_inv x := by funext i;cases i <;>rfl
  right_inv _ := rfl

def scale (G : Type) [Fintype G] (q : ℝ) := q ^ Fintype.card G

def onPlane (r : F × F → ℕ) (l : ℕ) (x : Pt F) := r (arrange F x) ^ l

def lifted (G : Type) [Fintype G] (r : F × F → ℕ) (l : ℕ) (x : Pt F) :=
  Fintype.card F^Fintype.card G * onPlane r l x

lemma lifted_le {L : ℕ} (hr : Fintype.card F=(pz^d)^n) (r : F × F → ℕ)
    (hv : ∀ x, r x ≤ L) (l : ℕ) (x : Pt F) :
    (lifted G r l x:ℝ) ≤ (L:ℝ)^l * scale G ((pz:ℝ)^d)^n := by
  simp only [lifted,onPlane,Nat.cast_mul,Nat.cast_pow,hr,scale]
  rw [mul_comm,←pow_mul,mul_comm n,pow_mul]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _)
    (by exact_mod_cast hv _) _) (by positivity)

end DSWBlock.Phase.Count

end

end zFcLinkData

section zFcNormalize

/-! The Fourier normalization cancels in both moment traces and auxiliary growth rates. -/
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace DSWBlock.Phase.Count
variable {F : Type} [Field F] [Fintype F] {I : Type} [Fintype I]
open Dwork TgfqtLongProof TgfqtLongProof.EvalSum FullMoment DSWBlock.Phase.Germ
variable [BasePrime] {d n k : ℕ} {A : Type} [Fintype A] {a : A → FF pz d 1}
  {W : A → Index I}
variable {B D : Type} [Fintype B] [Fintype D] {b : B → FF pz d 1}
  {V : B → Index (Fin k × I)}
open TgfqtLongProof.EvalSum.Action
variable {G : Type} [Fintype G]
variable {a : A → FF pz d 1} {W : A → Index (Var G)}
  {L l c : ℕ} {w : ∀ n, FF pz d n × FF pz d n → ℕ}
open DSWBlock.Moment

lemma lifted_eq (G : Type) [Fintype G] (hr : Fintype.card F=(pz^d)^n)
    (r : F × F → ℕ) (L l : ℕ) :
    (∑ x, ((r x:ℂ) / L)^l) =
      ((∑ x, lifted G r l x:ℕ):ℂ)/(((L:ℝ)^l:ℝ):ℂ)/((scale G ((pz:ℝ)^d):ℝ):ℂ)^n := by
  have h₀ : (pz:ℂ) ≠ 0 := by exact_mod_cast pprime.ne_zero
  rw [←(arrange F).sum_comp]
  simp only [lifted,onPlane,hr,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,scale,
    Complex.ofReal_pow,Complex.ofReal_natCast,div_pow,Finset.sum_div]
  refine sum_congr rfl fun x _ => ?_
  rw [←pow_mul ((pz:ℂ)^d),mul_comm n,pow_mul]
  rw [mul_comm ((((pz:ℂ)^d)^Fintype.card G)^n), mul_div_right_comm, mul_div_cancel_right₀]
  exact pow_ne_zero _ (pow_ne_zero _ (pow_ne_zero _ h₀))

def HasVertices (a : A → FF pz d 1) (W : A → Index (Var G))
    (w : ∀ n, FF pz d n × FF pz d n → ℕ) (l : ℕ) :=
  ∀ n, 0<n → Vertex (split G (FF pz d n)) (psi d n) (poly a W) (lifted G (w n) l)

def data (hd : 0<d) (hL : 0<L) (hw : ∀ n, 0<n → ∀ x, w n x ≤ L)
    (h : HasVertices a W w l) :
    Data a W ((pz:ℝ)^d) ((L:ℝ)^l) (scale G ((pz:ℝ)^d)) (sample w L l) where
  hd := hd
  hq := rfl
  base := by positivity
  scale := pow_pos (pow_pos (by exact_mod_cast pprime.pos) _) _
  Fib n := (G → FF pz d n) × (G → FF pz d n)
  E n := split _ _
  v n := lifted G (w n) l
  fiber := h
  bound n hn := lifted_le (field_count hd hn) _ (hw n hn) _
  mass n hn := lifted_eq G (field_count hd hn) _ _ _

end DSWBlock.Phase.Count

end

end zFcNormalize

section zFcCount

/-! Construction of the spectral certificate from pointwise fiber counts and the two complexes. -/
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace DSWBlock.Phase.Count
variable {F : Type} [Field F] [Fintype F] {I : Type} [Fintype I]
open Dwork TgfqtLongProof TgfqtLongProof.EvalSum FullMoment DSWBlock.Phase.Germ
variable [BasePrime] {d n k : ℕ} {A : Type} [Fintype A] {a : A → FF pz d 1}
  {W : A → Index I}
variable {B D : Type} [Fintype B] [Fintype D] {b : B → FF pz d 1}
  {V : B → Index (Fin k × I)}
open TgfqtLongProof.EvalSum.Action
variable {G : Type} [Fintype G]
variable {a : A → FF pz d 1} {W : A → Index (Var G)}
  {L l c : ℕ} {w : ∀ n, FF pz d n × FF pz d n → ℕ}
open DSWBlock.Moment

lemma HasVertices.certificate (hd : 0<d) (hL : 0<L) (hw : ∀ n, 0<n → ∀ x, w n x ≤ L)
    (h : HasVertices a W w l) {m : ℕ} (P : AffineData a W m c)
    (hh : LinkedForm a W) :
    Nonempty (Certificate ((pz:ℝ)^d) ((L:ℝ)^l) c (sample w L l)) := by
  refine (data hd hL hw h).certificate P ?_
  rintro (_|k) hk
  · omega
  obtain ⟨M,hM⟩ := hh k
  exact ⟨Link k,inferInstance,ones d k,links G M,hM,fun n _ => ⟨_,link_eq G d n k M⟩⟩

lemma vertex_count {Y : Type} [Fintype Y]
    (P : Pt (FF pz d n) → (G → FF pz d n) → G → FF pz d n)
    (R : FF pz d n × FF pz d n → Y → Prop) (J : (G → FF pz d n) ≃ (Fin l → Y))
    (hp : ∀ x g y, poly a W (input x g y)=Dot G _ y (P x g))
    (he : ∀ x g, P x g=0 ↔ ∀ i, R (arrange _ x) (J g i)) :
    Vertex (split G (FF pz d n)) (psi d n) (poly a W)
      (lifted G (fun x => #(univ.filter (R x))) l) := by
  have hf (x) : countZeros P x = onPlane (fun z => #(univ.filter (R z))) l x := by
    rw [countZeros,onPlane,←Fintype.card_piFinset_const]
    exact card_bij' (fun g _ => J g) (fun f _ => J.symm f)
      (fun g hg => Fintype.mem_piFinset.mpr fun i =>
        mem_filter.mpr ⟨mem_univ _,(he x g).mp (by simp only [mem_filter] at hg; exact hg.2) i⟩)
      (fun v hv => by simp only [mem_filter,mem_univ,true_and]; exact (he _ _).mpr (by
        rw [J.apply_symm_apply]
        exact fun i => (mem_filter.mp (Fintype.mem_piFinset.mp hv i)).2))
      (fun _ _ => J.symm_apply_apply _) (fun _ _ => J.apply_symm_apply _)
  have ht := standard_vertex (psi d n) (psi_ne d n) P (poly a W) hp
  simp_rw [hf] at ht
  exact ht

end DSWBlock.Phase.Count

end

end zFcCount
