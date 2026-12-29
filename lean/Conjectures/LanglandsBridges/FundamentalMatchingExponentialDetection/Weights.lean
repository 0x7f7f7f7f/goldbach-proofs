import Mathlib.Algebra.Lie.Sl2
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Lie.AdjointAction.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.LinearAlgebra.Eigenspace.Pi
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.LinearCombination

/- Jihao Liu, Global Langlands functoriality over function fields,
   liuxiv:2612.0205v1, Theorem 31.1.
   Rank-one strings, the F4 weight orbit and the two-dimensional zero space (Theorem 28.9). -/

local instance (priority := 100) matchingAssocWeights {A : Type} [Ring A] : LieRing A := LieRing.ofAssociativeRing

namespace MatchingB
open LieModule

variable {E : Type} [Field E] [CharZero E]
abbrev Mat (E : Type) := Matrix (Fin 26) (Fin 26) E
abbrev Node := Fin 4
def cartan (E : Type) [Field E] (i j : Node) :=
  if i = j then (2 : E)
  else if i = 2 ∧ j = 1 then -2
  else if i.val + 1 = j.val ∨ j.val + 1 = i.val then -1 else 0
def Relations (e f h : Node → Mat E) :=
  ∀ i j, h i * h j = h j * h i ∧
    h i * e j - e j * h i = cartan E i j • e j ∧
    h i * f j - f j * h i = (-cartan E i j) • f j ∧
    e i * f j - f j * e i = (if i = j then h i else 0)
variable {e f h : Node → Mat E}
theorem triple (hr : Relations e f h) (i : Node) (hi : e i ≠ 0) :
    IsSl2Triple (h i) (e i) (f i) := by
  obtain ⟨_,a,b,c⟩ := hr i i
  simp [cartan] at a b c
  refine ⟨?_,c,?_,?_⟩
  · intro he
    rw [he,zero_mul,mul_zero,sub_self] at a
    exact (smul_ne_zero (by norm_num : (2:E) ≠ 0) hi) a.symm
  · rw [show ⁅h i,e i⁆ = (2:E) • e i from a,two_smul,two_smul]
  · rw [show ⁅h i,f i⁆ = -((2:E) • f i) from b,two_smul,two_smul]
theorem serre_pos (hr : Relations e f h) {i j : Node} (hne : i ≠ j)
    {m : ℕ} (hm : -(cartan E i j) = m) :
    ((toEnd E (Mat E) (Mat E) (e i))^(m+1)) (e j) = 0 := by
  by_cases hi : e i = 0
  · simp [hi]
  by_cases hj : e j = 0
  · simp [hj]
  have hp : (triple hr i hi).symm.HasPrimitiveVectorWith (e j) (-(cartan E i j)) := by
    refine ⟨hj,?_,?_⟩
    · rw [neg_lie,neg_smul]
      exact congrArg Neg.neg (hr i j).2.1
    · rw [← lie_skew]
      rw [show ⁅e j,f i⁆ = 0 by rw [show ⁅e j,f i⁆ = _ from (hr j i).2.2.2, if_neg hne.symm],neg_zero]
  exact hp.pow_toEnd_f_eq_zero_of_eq_nat hm
theorem opposite (hr : Relations e f h) : Relations f e (-h) := by
  intro i j
  obtain ⟨a,b,c,_⟩ := hr i j
  refine ⟨by simpa using a,?_,?_,?_⟩
  · rw [Pi.neg_apply,neg_mul,mul_neg,← neg_sub', c,neg_smul,neg_neg]
  · rw [Pi.neg_apply,neg_mul,mul_neg,← neg_sub', b,neg_smul]
  · rw [← neg_sub (e j * f i) (f i * e j), (hr j i).2.2.2]
    by_cases hn : i = j
    · subst j; simp
    · simp [hn,Ne.symm hn]
theorem serre_neg (hr : Relations e f h) {i j : Node} (hne : i ≠ j)
    {m : ℕ} (hm : -(cartan E i j) = m) :
    ((toEnd E (Mat E) (Mat E) (f i))^(m+1)) (f j) = 0 :=
  serre_pos (opposite hr) hne hm
end MatchingB

namespace MatchingB
noncomputable section
open Module End

variable {E V : Type} [Field E] [CharZero E] [AddCommGroup V] [Module E V]
variable [FiniteDimensional E V] [IsAlgClosed E]
theorem eigen_nonzero {H X : End E V} (hx : X ≠ 0) (hc : H * X - X * H = X) :
    ∃ μ, H.HasEigenvalue μ ∧ μ ≠ 0 := by
  by_contra! hh
  have hz : H.maxGenEigenspace 0 = ⊤ := by
    apply top_unique
    rw [← H.iSup_maxGenEigenspace_eq_top]
    refine iSup_le fun μ => ?_
    by_cases h : μ = 0
    · rw [h]
    rw [← iSup_genEigenspace_eq]
    refine iSup_le fun k => ?_
    have hb : H.genEigenspace μ k = ⊥ := by
      by_contra hs
      exact h (hh μ (hasEigenvalue_of_hasGenEigenvalue (k := k) hs))
    rw [hb]; exact bot_le
  have hn : IsNilpotent H := by
    have hz := top_unique (hz ▸ (genEigenspace_le_genEigenspace_finrank H 0 ⊤) : (⊤ : Submodule E V) ≤ H.genEigenspace 0 (finrank E V))
    simp [genEigenspace_nat] at hz
    exact ⟨finrank E V,hz⟩
  have hx' : (LieAlgebra.ad E (End E V) H).HasEigenvalue 1 := by
    apply hasEigenvalue_of_hasEigenvector (x := X)
    exact ⟨mem_eigenspace_iff.mpr (by rw [one_smul];exact hc),hx⟩
  exact one_ne_zero ((hx'.isNilpotent_of_isNilpotent
    (LieAlgebra.ad_nilpotent_of_nilpotent hn)).eq_zero)
theorem edge (H : End E V) (μ : E) (hm : H.HasEigenvalue μ) :
    ∃ m : ℕ, H.HasEigenvalue (μ+m) ∧ ¬H.HasEigenvalue (μ+m+1) := by
  have hn : ∃ m : ℕ, ¬ H.HasEigenvalue (μ+m) := by
    by_contra! hh
    have hi : Function.Injective (fun m : ℕ => μ+(m:E)) :=
      fun _ _ h => Nat.cast_injective (add_left_cancel h)
    exact (Set.infinite_range_of_injective hi).not_finite
      ((finite_spectrum H).subset (Set.range_subset_iff.mpr fun m => (hh m).mem_spectrum))
  obtain ⟨m,h,h'⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists
    (p := fun m : ℕ => ¬H.HasEigenvalue (μ+m)) (by simpa using hm) hn
  exact ⟨m,not_not.mp h,by simpa [add_assoc] using h'⟩
theorem joint (g : Node → End E V) (hc : ∀ i j, g i * g j = g j * g i)
    (P : Submodule E V) (hp : P ≠ ⊥) (hs : ∀ i x, x ∈ P → g i x ∈ P) (s : Finset Node) :
    ∃ (x : V) (wt : Node → E), x ≠ 0 ∧ x ∈ P ∧ ∀ i ∈ s, g i x = wt i • x := by
  induction s using Finset.induction_on generalizing P with
  | empty =>
    obtain ⟨x,hx,hx'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp
    exact ⟨x,0,hx',hx,by simp⟩
  | @insert i s hi ih =>
    letI : Nontrivial P := P.nontrivial_iff_ne_bot.mpr hp
    obtain ⟨μ,hμ⟩ := Module.End.exists_eigenvalue ((g i).restrict (hs i))
    obtain ⟨y,hy,hy'⟩ := hμ.exists_hasEigenvector
    let Q := P ⊓ (g i).eigenspace μ
    have hq : Q ≠ ⊥ := by
      have hyq : y.val ∈ Q := ⟨y.property,mem_eigenspace_iff.mpr
        (congrArg Subtype.val (mem_eigenspace_iff.mp hy))⟩
      intro h
      rw [h,Submodule.mem_bot] at hyq
      exact hy' (Subtype.ext hyq)
    have hqs : ∀ j x, x ∈ Q → g j x ∈ Q := by
      intro j x hx
      refine ⟨hs j x hx.1,mem_eigenspace_iff.mpr ?_⟩
      rw [← Module.End.mul_apply,hc,Module.End.mul_apply,mem_eigenspace_iff.mp hx.2,map_smul]
    obtain ⟨x,μ',hx,hq',hm⟩ := ih Q hq hqs
    refine ⟨x,Function.update μ' i μ,hx,hq'.1,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · rw [Function.update_self];exact mem_eigenspace_iff.mp hq'.2
    · rw [Function.update_of_ne (show j ≠ i by rintro rfl;contradiction)]
      exact hm j hj
end
end MatchingB

namespace MatchingB
noncomputable section
open Module End

variable {E : Type} [Field E] [CharZero E] {e f h : Node → Mat E}
abbrev Vec (E : Type) := Fin 26 → E
def H (h : Node → Mat E) : Mat E :=
  (11:E) • h 0 + (21:E) • h 1 + (15:E) • h 2 + (8:E) • h 3
theorem commuteH (hr : Relations e f h) (i : Node) : H h * h i = h i * H h := by
  simp only [H,add_mul,mul_add,smul_mul_assoc,mul_smul_comm]
  rw [(hr 0 i).1,(hr 1 i).1,(hr 2 i).1,(hr 3 i).1]
theorem raiseH (hr : Relations e f h) (j : Node) : H h * e j - e j * H h = e j := by
  have h0 (i : Node) := sub_eq_iff_eq_add.mp (hr i j).2.1
  simp only [H,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,h0]
  fin_cases j <;> norm_num [cartan,Node] <;> module
theorem act_comm {X Y : Mat E} (hc : X*Y = Y*X) :
    X.toLin' * Y.toLin' = Y.toLin' * X.toLin' := by
  simpa only [Matrix.toLin'_mul,Module.End.mul_eq_comp] using congrArg Matrix.toLin' hc
theorem act_raise (hr : Relations e f h) (j : Node) :
    (H h).toLin' * (e j).toLin' - (e j).toLin' * (H h).toLin' = (e j).toLin' := by
  simpa only [Matrix.toLin'_mul,Module.End.mul_eq_comp,map_sub] using
    congrArg Matrix.toLin' (raiseH hr j)
def Peak (e h : Node → Mat E) := ∃ (x : Vec E) (w : Node → E), x ≠ 0 ∧ w ≠ 0 ∧
  ∀ i, (h i).toLin' x = w i • x ∧ (e i).toLin' x = 0
variable [IsAlgClosed E]
theorem peak_of (hr : Relations e f h) {a : E} (ha : HasEigenvalue (H h).toLin' a)
    (hp : ∀ m : ℕ, a+(m:E) ≠ 0) : Peak e h := by
  obtain ⟨m,hm,hm'⟩ := edge _ _ ha
  have hi (i : Node) (x : Vec E) (hx : x ∈ eigenspace (H h).toLin' (a+m)) :
      (h i).toLin' x ∈ eigenspace (H h).toLin' (a+m) := by
    apply mem_eigenspace_iff.mpr
    rw [← Module.End.mul_apply,act_comm (commuteH hr i),Module.End.mul_apply,
      mem_eigenspace_iff.mp hx,map_smul]
  obtain ⟨x,w,hx,hx',hw⟩ := joint (fun i => (h i).toLin')
    (fun i j => act_comm (hr i j).1) _ hm hi Finset.univ
  have hw' (i : Node) := hw i (Finset.mem_univ _)
  refine ⟨x,w,hx,?_,fun i => ⟨hw' i,?_⟩⟩
  · intro hw0
    have he := mem_eigenspace_iff.mp hx'
    have hz : (H h).toLin' x = 0 := by
      simp only [H,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,hw',hw0,
        Pi.zero_apply,zero_smul,smul_zero,add_zero]
    exact (smul_ne_zero (hp m) hx) (he.symm.trans hz)
  · by_contra he
    apply hm'
    apply hasEigenvalue_of_hasEigenvector (x := (e i).toLin' x)
    refine ⟨mem_eigenspace_iff.mpr ?_,he⟩
    rw [← Module.End.mul_apply,sub_eq_iff_eq_add.mp (act_raise hr i),LinearMap.add_apply,
      Module.End.mul_apply,mem_eigenspace_iff.mp hx',map_smul,add_smul (a+(m:E)) 1,one_smul,add_comm]
theorem one_peak (hr : Relations e f h) (hne : e ≠ 0) : Peak e h ∨ Peak f (-h) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  have hxi : (e i).toLin' ≠ 0 := by
    intro h0; exact hi (Matrix.toLin'.injective (h0.trans (map_zero _).symm))
  obtain ⟨a,ha,ha'⟩ := eigen_nonzero hxi (act_raise hr i)
  by_cases hp : ∀ m : ℕ, a+(m:E) ≠ 0
  · exact Or.inl (peak_of hr ha hp)
  push Not at hp
  obtain ⟨m,hm⟩ := hp
  right
  apply peak_of (opposite hr) (a := -a)
  · have hh : H (-h) = -H h := by simp [H,add_comm,add_left_comm,add_assoc]
    rw [hh,map_neg,hasEigenvalue_neg_iff,neg_neg]
    exact ha
  · intro k hk
    have hm' : -a = (m:E) := (neg_eq_of_add_eq_zero_right hm)
    rw [hm',← Nat.cast_add] at hk
    have hmk := Nat.cast_eq_zero.mp hk
    have : m = 0 := by omega
    exact ha' (by simpa [this] using hm)
end
end MatchingB

namespace MatchingB
noncomputable section
open Module End

variable {E : Type} [Field E] [CharZero E] {e f h : Node → Mat E}
def op (a : Mat E) : End E (Vec E) := a.toLin'
theorem act_triple (hr : Relations e f h) (i : Node) (hi : e i ≠ 0) :
    IsSl2Triple (op (h i)) (op (e i)) (op (f i)) := by
  have t := triple hr i hi
  have hmap (x y : Mat E) : ⁅op x,op y⁆ = op ⁅x,y⁆ := by
    simp only [Ring.lie_def,op,map_sub,Matrix.toLin'_mul,Module.End.mul_eq_comp]
  refine ⟨?_,by rw [hmap,t.lie_e_f],?_,?_⟩
  · intro he
    exact t.h_ne_zero (Matrix.toLin'.injective (he.trans (map_zero _).symm))
  · rw [hmap,t.lie_h_e_nsmul]
    exact map_nsmul Matrix.toLin' _ _
  · rw [hmap,t.lie_h_f_nsmul]
    simp only [op,map_neg,map_nsmul]
def Highest (e h : Node → Mat E) (x : Vec E) (m : Node → ℕ) :=
  x ≠ 0 ∧ m ≠ 0 ∧ ∀ i, op (h i) x = (m i:E) • x ∧ op (e i) x = 0
theorem dominant (hr : Relations e f h) (hp : Peak e h) :
    ∃ x m, Highest e h x m := by
  obtain ⟨x,w,hx,hw,hw'⟩ := hp
  have hex (i : Node) : ∃ n : ℕ, w i = n := by
    by_cases hi : e i = 0
    · have hz : h i = 0 := by simpa [hi] using (hr i i).2.2.2.symm
      have h0 := (hw' i).1
      rw [hz,map_zero,LinearMap.zero_apply] at h0
      exact ⟨0,by rw [Nat.cast_zero];exact (smul_eq_zero.mp h0.symm).resolve_right hx⟩
    · have hv : (act_triple hr i hi).HasPrimitiveVectorWith x (w i) :=
        ⟨hx,(hw' i).1,(hw' i).2⟩
      exact hv.exists_nat
  choose m hm using hex
  refine ⟨x,m,hx,?_,fun i => ?_⟩
  · intro he; apply hw; funext i; simp [hm,he]
  · rw [← hm]; exact hw' i
end
end MatchingB

namespace MatchingB
noncomputable section
open Module End

variable {E : Type} [Field E] [CharZero E] {e f h : Node → Mat E}
abbrev Weight := Node → ℤ
def col (i : Node) : Weight := fun j =>
  if j = i then 2 else if j = 2 ∧ i = 1 then -2
  else if j.val+1 = i.val ∨ i.val+1 = j.val then -1 else 0
theorem cartan_col (i j : Node) : cartan E j i = (col i j:E) := by
  simp [cartan,col,apply_ite (Int.cast : ℤ → E)]
def wt (h : Node → Mat E) (w : Weight) (x : Vec E) :=
  ∀ i, op (h i) x = (w i:E) • x
def occurs (h : Node → Mat E) (w : Weight) := ∃ x, x ≠ 0 ∧ wt h w x
theorem wt_step {w : Weight} {x : Vec E} (hx : wt h w x)
    (u : Mat E) (a : Weight) (hu : ∀ i, h i * u - u * h i = (a i:E) • u) :
    wt h (w+a) (op u x) := by
  intro i
  have he : op (h i) * op u - op u * op (h i) = (a i:E) • op u := by
    simpa only [op,map_sub,map_smul,Matrix.toLin'_mul,Module.End.mul_eq_comp] using
      congrArg Matrix.toLin' (hu i)
  rw [← Module.End.mul_apply,sub_eq_iff_eq_add.mp he,LinearMap.add_apply,
    LinearMap.smul_apply,Module.End.mul_apply,hx i,map_smul,Pi.add_apply,Int.cast_add,add_smul,add_comm]
theorem wt_pow {w : Weight} {x : Vec E} (hx : wt h w x)
    (u : Mat E) (a : Weight) (hu : ∀ i, h i * u - u * h i = (a i:E) • u) (k : ℕ) :
    wt h (w+k • a) ((op u ^ k) x) := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    rw [pow_succ',Module.End.mul_apply,add_smul,one_smul,← add_assoc]
    exact wt_step ih u a hu
theorem max_up (hr : Relations e f h) {w : Weight} (hw : occurs h w) (i : Node) :
    ∃ (k : ℕ) (x : Vec E), x ≠ 0 ∧ wt h (w+k • col i) x ∧ op (e i) x = 0 := by
  obtain ⟨x,hx,hxw⟩ := hw
  have he (k : ℕ) := wt_pow hxw (e i) (col i)
    (fun j => by rw [← cartan_col];exact (hr j i).2.1) k
  have hn : ∃ k : ℕ, (op (e i) ^ k) x = 0 := by
    by_contra! hh
    let g := fun k : ℕ => (w i:E) + (k:E)*2
    have hi : Function.Injective g := by
      intro a b h'
      exact Nat.cast_injective (mul_right_cancel₀ (by norm_num : (2:E) ≠ 0) (add_left_cancel h'))
    apply (Set.infinite_range_of_injective hi).not_finite
    apply (finite_spectrum (op (h i))).subset
    apply Set.range_subset_iff.mpr
    intro k
    apply HasEigenvalue.mem_spectrum
    apply hasEigenvalue_of_hasEigenvector (x := (op (e i)^k) x)
    refine ⟨mem_eigenspace_iff.mpr ?_, hh k⟩
    simpa [g,Pi.add_apply,Pi.smul_apply,nsmul_eq_mul,col] using he k i
  obtain ⟨k,hk,hk'⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists
    (p := fun k : ℕ => (op (e i) ^ k) x = 0) (by simpa using hx) hn
  exact ⟨k,_,hk,he k,by rwa [pow_succ',Module.End.mul_apply] at hk'⟩
end
end MatchingB

namespace MatchingB
noncomputable section
open Module End

variable {E : Type} [Field E] [CharZero E] {e f h : Node → Mat E}
theorem down (hr : Relations e f h) {w : Weight} (hw : occurs h w) (i : Node)
    (z : ℤ) (hz : 0 ≤ z) (hz' : z ≤ w i) : occurs h (w - z • col i) := by
  by_cases h0 : z = 0
  · simpa [h0] using hw
  have hei : e i ≠ 0 := by
    intro he
    have hh : h i = 0 := by simpa [he] using (hr i i).2.2.2.symm
    obtain ⟨x,hx,hxw⟩ := hw
    have ha := hxw i
    simp only [op,hh,map_zero,LinearMap.zero_apply] at ha
    exact smul_ne_zero (by exact_mod_cast (show w i ≠ 0 by omega) : (w i:E) ≠ 0) hx ha.symm
  obtain ⟨k,x,hx,hxw,hxe⟩ := max_up hr hw i
  let m := (w i).toNat + 2*k
  have hi : (w+k • col i) i = (m:ℤ) := by
    simp [m,col,nsmul_eq_mul];omega
  have hv : (act_triple hr i hei).HasPrimitiveVectorWith x (m:E) := by
    refine ⟨hx,?_,hxe⟩
    have ht := hxw i
    rw [hi,Int.cast_natCast] at ht
    exact ht
  let j := k + z.toNat
  have hne : ((op (f i))^j) x ≠ 0 :=
    hv.pow_toEnd_f_ne_zero_of_eq_nat (n := m) rfl (i := j) (by unfold m j;omega)
  have hf := wt_pow hxw (f i) (-col i)
    (fun a => by rw [Pi.neg_apply,Int.cast_neg,← cartan_col];exact (hr a i).2.2.1) j
  have he : w + k • col i + j • (-col i) = w - z • col i := by
    unfold j
    rw [add_smul,smul_neg,smul_neg,← add_assoc,add_neg_cancel_right,
      ← natCast_zsmul (col i) z.toNat,Int.toNat_of_nonneg hz,sub_eq_add_neg]
  rw [he] at hf
  exact ⟨_,hne,hf⟩
theorem opposite_occurs {w : Weight} (hw : occurs h w) : occurs (-h) (-w) := by
  obtain ⟨x,hx,hxw⟩ := hw
  refine ⟨x,hx,fun i => ?_⟩
  simpa only [Pi.neg_apply,op,map_neg,LinearMap.neg_apply,Int.cast_neg,neg_smul] using
    congrArg Neg.neg (hxw i)
def refl (i : Node) (w : Weight) := w - w i • col i
theorem reflected (hr : Relations e f h) {w : Weight} (hw : occurs h w) (i : Node) :
    occurs h (refl i w) := by
  rcases le_total 0 (w i) with hi|hi
  · exact down hr hw i _ hi le_rfl
  · have h1 := down (opposite hr) (opposite_occurs hw) i _ (by simpa) le_rfl
    simpa [refl,sub_eq_add_neg,neg_smul,add_comm] using opposite_occurs h1
end
end MatchingB

namespace MatchingB
noncomputable section
open Module End
variable {E : Type} [Field E] [CharZero E] {e f h : Node → Mat E}
def coeff (w : Weight) : Weight :=
  ![2*w 0+3*w 1+2*w 2+w 3,3*w 0+6*w 1+4*w 2+2*w 3,
    4*w 0+8*w 1+6*w 2+3*w 3,2*w 0+4*w 1+3*w 2+2*w 3]
theorem positive_step (w : Weight) (hw : w ≠ 0) (hc : ∀ i, 0 ≤ coeff w i) :
    ∃ i, 0 < coeff w i ∧ 0 < w i := by
  by_contra! hh
  have a := hh 0
  have b := hh 1
  have c := hh 2
  have d := hh 3
  have a0 := hc 0
  have b0 := hc 1
  have c0 := hc 2
  have d0 := hc 3
  norm_num [coeff,Node] at a b c d a0 b0 c0 d0
  apply hw;funext i;fin_cases i <;> norm_num [Node] <;> omega
theorem coeff_sub (w : Weight) (i j : Node) :
    coeff (w - col i) j = coeff w j - (if i = j then 1 else 0) := by
  fin_cases i <;> fin_cases j <;> norm_num [Node,coeff,col] <;> ring
def ht (w : Weight) := (coeff w 0 + coeff w 1 + coeff w 2 + coeff w 3).toNat
theorem descent (hr : Relations e f h) (u : Weight) (hu : ∀ i, 0 ≤ u i)
    (w : Weight) (hw : occurs h w) (hc : ∀ i, 0 ≤ coeff (w-u) i) : occurs h u := by
  by_cases he : w-u = 0
  · rwa [← sub_eq_zero.mp he]
  obtain ⟨i,hi,hi'⟩ := positive_step _ he hc
  have hwi : 1 ≤ w i := by have := hu i;rw [Pi.sub_apply] at hi'; omega
  have hw' : occurs h (w-col i) := by simpa using down hr hw i 1 (by decide) hwi
  have hh : w-col i-u = w-u-col i := sub_right_comm _ _ _
  apply descent hr u hu _ hw'
  intro j
  rw [hh,coeff_sub]
  split
  · subst j;omega
  · simpa using hc j
termination_by ht (w-u)
decreasing_by
  rw [hh]
  unfold ht
  simp only [coeff_sub]
  have a := hc 0
  have b := hc 1
  have c := hc 2
  have d := hc 3
  fin_cases i <;> norm_num [Node] at hi ⊢ <;> omega
theorem weight_count (hr : Relations e f h) (s : Finset Weight)
    (hs : ∀ w ∈ s, occurs h w) : s.card ≤ 26 := by
  choose v hv hwt using fun i : ↥s => hs i.val i.property
  let χ := fun i : ↥s => fun j => (i.val j : E)
  have hi : Function.Injective χ := by
    intro i k he
    exact Subtype.ext (funext fun j => Int.cast_injective (congrFun he j))
  have hd := independent_iInf_maxGenEigenspace_of_forall_mapsTo (fun i => op (h i))
    (fun i j => mapsTo_maxGenEigenspace_of_comm (show Commute (op (h j)) (op (h i)) from
      act_comm (hr j i).1))
  have hl : LinearIndependent E v := by
    refine (hd.comp hi).linearIndependent _ ?_ hv
    intro i
    simp only [Function.comp_apply,Submodule.mem_iInf]
    intro j
    apply genEigenspace_le_maximal _ _ 1
    exact mem_eigenspace_iff.mpr (hwt i j)
  simpa [Vec] using hl.fintype_card_le_finrank
end
end MatchingB

namespace MatchingB
noncomputable section
open scoped Classical
variable {E : Type} [Field E] [CharZero E] {e f h : Node → Mat E}
abbrev Four := ℤ × ℤ × ℤ × ℤ
def vec4 (p : Four) : Weight := ![p.1,p.2.1,p.2.2.1,p.2.2.2]
theorem vec_inj : Function.Injective vec4 := by
  rintro ⟨a,b,c,d⟩ ⟨e,f,g,h⟩ he
  exact Prod.ext (congrFun he 0) (Prod.ext (congrFun he 1)
    (Prod.ext (congrFun he 2) (congrFun he 3)))
def short : Weight := vec4 (0,0,0,1)
def long : Weight := vec4 (1,0,0,0)
def shorts : List Four := [
  (0, 0, 0, 1),
  (0, 0, 1, -1),
  (0, 1, -1, 0),
  (1, -1, 1, 0),
  (-1, 0, 1, 0),
  (1, 0, -1, 1),
  (-1, 1, -1, 1),
  (1, 0, 0, -1),
  (0, -1, 1, 1),
  (-1, 1, 0, -1),
  (0, 0, -1, 2),
  (0, -1, 2, -1),
  (0, 0, 1, -2),
  (0, 1, -2, 1),
  (0, 1, -1, -1),
  (1, -1, 0, 1),
  (1, -1, 1, -1),
  (-1, 0, 0, 1),
  (-1, 0, 1, -1),
  (1, 0, -1, 0),
  (-1, 1, -1, 0),
  (0, -1, 1, 0),
  (0, 0, -1, 1),
  (0, 0, 0, -1)]
theorem short_orbit (hr : Relations e f h) (h0 : occurs h short) :
    ∀ u ∈ shorts, occurs h (vec4 u) := by
  have h1 : occurs h (vec4 (0, 0, 1, -1)) := by
    have he : refl 3 (vec4 (0, 0, 0, 1)) = vec4 (0, 0, 1, -1) := by
      funext i;fin_cases i <;> rfl
    rw [← he];exact reflected hr h0 3
  have h2 : occurs h (vec4 (0, 1, -1, 0)) := by
    have he : refl 2 (vec4 (0, 0, 1, -1)) = vec4 (0, 1, -1, 0) := by
      funext i;fin_cases i <;> rfl
    rw [← he];exact reflected hr h1 2
  have h3 : occurs h (vec4 (1, -1, 1, 0)) := by
    have he : refl 1 (vec4 (0, 1, -1, 0)) = vec4 (1, -1, 1, 0) := by
      funext i;fin_cases i <;> rfl
    rw [← he];exact reflected hr h2 1
  have h4 : occurs h (vec4 (-1, 0, 1, 0)) := by
    have he : refl 0 (vec4 (1, -1, 1, 0)) = vec4 (-1, 0, 1, 0) := by
      funext i;fin_cases i <;> rfl
    rw [← he];exact reflected hr h3 0
  have h5 : occurs h (vec4 (1, 0, -1, 1)) := by
    have he : refl 2 (vec4 (1, -1, 1, 0)) = vec4 (1, 0, -1, 1) := by
      funext i;fin_cases i <;> rfl
    rw [← he];exact reflected hr h3 2
  have h6 : occurs h (vec4 (-1, 1, -1, 1)) := by
    have he : refl 2 (vec4 (-1, 0, 1, 0)) = vec4 (-1, 1, -1, 1) := by
      funext i;fin_cases i <;> rfl
    rw [← he];exact reflected hr h4 2
  have h7 : occurs h (vec4 (1, 0, 0, -1)) := by
    have he : refl 3 (vec4 (1, 0, -1, 1)) = vec4 (1, 0, 0, -1) := by
      funext i;fin_cases i <;> rfl
    rw [← he];exact reflected hr h5 3
  have h8 : occurs h (vec4 (0, -1, 1, 1)) := by
    have he : refl 1 (vec4 (-1, 1, -1, 1)) = vec4 (0, -1, 1, 1) := by
      funext i;fin_cases i <;> rfl
    rw [← he];exact reflected hr h6 1
  have h9 : occurs h (vec4 (-1, 1, 0, -1)) := by
    have he : refl 3 (vec4 (-1, 1, -1, 1)) = vec4 (-1, 1, 0, -1) := by
      funext i;fin_cases i <;> rfl
    rw [← he];exact reflected hr h6 3
  have h10 : occurs h (vec4 (0, 0, -1, 2)) := by
    have he : refl 2 (vec4 (0, -1, 1, 1)) = vec4 (0, 0, -1, 2) := by
      funext i;fin_cases i <;> rfl
    rw [← he];exact reflected hr h8 2
  have h11 : occurs h (vec4 (0, -1, 2, -1)) := by
    have he : refl 3 (vec4 (0, -1, 1, 1)) = vec4 (0, -1, 2, -1) := by
      funext i;fin_cases i <;> rfl
    rw [← he];exact reflected hr h8 3
  have h12 : occurs h (vec4 (0, 0, 1, -2)) := by
    have he : refl 3 (vec4 (0, 0, -1, 2)) = vec4 (0, 0, 1, -2) := by
      funext i;fin_cases i <;> rfl
    rw [← he];exact reflected hr h10 3
  have h13 : occurs h (vec4 (0, 1, -2, 1)) := by
    have he : refl 2 (vec4 (0, -1, 2, -1)) = vec4 (0, 1, -2, 1) := by
      funext i;fin_cases i <;> rfl
    rw [← he];exact reflected hr h11 2
  have h14 : occurs h (vec4 (0, 1, -1, -1)) := by
    have he : refl 2 (vec4 (0, 0, 1, -2)) = vec4 (0, 1, -1, -1) := by
      funext i;fin_cases i <;> rfl
    rw [← he];exact reflected hr h12 2
  have h15 : occurs h (vec4 (1, -1, 0, 1)) := by
    have he : refl 1 (vec4 (0, 1, -2, 1)) = vec4 (1, -1, 0, 1) := by
      funext i;fin_cases i <;> rfl
    rw [← he];exact reflected hr h13 1
  have h16 : occurs h (vec4 (1, -1, 1, -1)) := by
    have he : refl 1 (vec4 (0, 1, -1, -1)) = vec4 (1, -1, 1, -1) := by
      funext i;fin_cases i <;> rfl
    rw [← he];exact reflected hr h14 1
  have h17 : occurs h (vec4 (-1, 0, 0, 1)) := by
    have he : refl 0 (vec4 (1, -1, 0, 1)) = vec4 (-1, 0, 0, 1) := by
      funext i;fin_cases i <;> rfl
    rw [← he];exact reflected hr h15 0
  have h18 : occurs h (vec4 (-1, 0, 1, -1)) := by
    have he : refl 0 (vec4 (1, -1, 1, -1)) = vec4 (-1, 0, 1, -1) := by
      funext i;fin_cases i <;> rfl
    rw [← he];exact reflected hr h16 0
  have h19 : occurs h (vec4 (1, 0, -1, 0)) := by
    have he : refl 2 (vec4 (1, -1, 1, -1)) = vec4 (1, 0, -1, 0) := by
      funext i;fin_cases i <;> rfl
    rw [← he];exact reflected hr h16 2
  have h20 : occurs h (vec4 (-1, 1, -1, 0)) := by
    have he : refl 2 (vec4 (-1, 0, 1, -1)) = vec4 (-1, 1, -1, 0) := by
      funext i;fin_cases i <;> rfl
    rw [← he];exact reflected hr h18 2
  have h21 : occurs h (vec4 (0, -1, 1, 0)) := by
    have he : refl 1 (vec4 (-1, 1, -1, 0)) = vec4 (0, -1, 1, 0) := by
      funext i;fin_cases i <;> rfl
    rw [← he];exact reflected hr h20 1
  have h22 : occurs h (vec4 (0, 0, -1, 1)) := by
    have he : refl 2 (vec4 (0, -1, 1, 0)) = vec4 (0, 0, -1, 1) := by
      funext i;fin_cases i <;> rfl
    rw [← he];exact reflected hr h21 2
  have h23 : occurs h (vec4 (0, 0, 0, -1)) := by
    have he : refl 3 (vec4 (0, 0, -1, 1)) = vec4 (0, 0, 0, -1) := by
      funext i;fin_cases i <;> rfl
    rw [← he];exact reflected hr h22 3
  simp only [shorts,List.forall_mem_cons]
  exact ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,by simp⟩
def longs : List Four := [
  (1, 0, 0, 0),
  (-1, 1, 0, 0),
  (0, -1, 2, 0)]
theorem long_orbit (hr : Relations e f h) (h0 : occurs h long) :
    ∀ u ∈ longs, occurs h (vec4 u) := by
  have h1 : occurs h (vec4 (-1, 1, 0, 0)) := by
    have he : refl 0 (vec4 (1, 0, 0, 0)) = vec4 (-1, 1, 0, 0) := by
      funext i;fin_cases i <;> rfl
    rw [← he];exact reflected hr h0 0
  have h2 : occurs h (vec4 (0, -1, 2, 0)) := by
    have he : refl 1 (vec4 (-1, 1, 0, 0)) = vec4 (0, -1, 2, 0) := by
      funext i;fin_cases i <;> rfl
    rw [← he];exact reflected hr h1 1
  simp only [longs,List.forall_mem_cons]
  exact ⟨h0,h1,h2,by simp⟩
theorem no_long (hr : Relations e f h) (hl : occurs h long) : False := by
  have hs : occurs h short := by
    apply descent hr short _ long hl
    · intro i;fin_cases i <;> decide
    · intro i;fin_cases i <;> decide
  have hn : (shorts ++ longs).Nodup := by decide
  have hd := hn.map vec_inj
  have hc := weight_count hr ((shorts ++ longs).map vec4).toFinset (by
    intro w hw
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
    rcases List.mem_append.mp hu with hu|hu
    · exact short_orbit hr hs u hu
    · exact long_orbit hr hl u hu)
  rw [List.toFinset_card_of_nodup hd,List.length_map] at hc
  exact (by decide : ¬(shorts ++ longs).length ≤ 26) hc
theorem only_short (hr : Relations e f h) (w : Weight) (hw : occurs h w)
    (hp : ∀ i, 0 ≤ w i) (hne : w ≠ 0) : w = short := by
  by_contra hne'
  apply no_long hr
  apply descent hr long (by intro i;fin_cases i <;> decide) w hw
  have a := hp 0
  have b := hp 1
  have c := hp 2
  have d := hp 3
  have h1 : w 0 ≠ 0 ∨ w 1 ≠ 0 ∨ w 2 ≠ 0 ∨ w 3 ≠ 0 := by
    by_contra! hh; apply hne;funext i;fin_cases i <;> simp [Node,hh]
  have h2 : w 0 ≠ 0 ∨ w 1 ≠ 0 ∨ w 2 ≠ 0 ∨ w 3 ≠ 1 := by
    by_contra! hh; apply hne';funext i;fin_cases i <;> norm_num [Node,hh,short,vec4]
  intro i
  fin_cases i <;> norm_num [Node,coeff,long,vec4] <;> omega
end
end MatchingB

namespace MatchingB
noncomputable section
open scoped Classical
variable {E : Type} [Field E] [CharZero E] {e f h : Node → Mat E}
def cox (w : Weight) := refl 3 (refl 2 (refl 1 (refl 0 w)))
theorem cox_step (hr : Relations e f h) {w : Weight} (hw : occurs h w) :
    occurs h (cox w) := reflected hr (reflected hr (reflected hr (reflected hr hw 0) 1) 2) 3
theorem cox_eval (w : Weight) : cox w = vec4 (w 1,w 0+w 1+w 2,w 3,-2*w 0-2*w 1-w 2-w 3) := by
  funext i;fin_cases i <;> norm_num [Node,cox,refl,col,vec4] <;> ring
theorem negative (hr : Relations e f h) {w : Weight} (hw : occurs h w) : occurs h (-w) := by
  have h3 (v : Weight) : cox (cox (cox v)) =
      vec4 (v 0+2*v 1+v 2+v 3,v 1+v 2,-2*v 1-v 2,-2*v 0-2*v 1-2*v 2-v 3) := by
    simp only [cox_eval]
    funext i;fin_cases i <;> norm_num [Node,vec4] <;> ring
  have h6 : cox (cox (cox (cox (cox (cox w))))) = -w := by
    rw [h3,h3]
    funext i;fin_cases i <;> norm_num [Node,vec4] <;> ring
  rw [← h6]
  iterate 6 apply cox_step hr
  exact hw
def unpack (w : Weight) : Four := (w 0,w 1,w 2,w 3)
theorem repack (w : Weight) : vec4 (unpack w) = w := by funext i; fin_cases i <;> rfl
def allWeights : List Four := (0,0,0,0) :: shorts
theorem in_spectrum (hr : Relations e f h) (hs : occurs h short)
    {w : Weight} (hw : occurs h w) : unpack w ∈ allWeights := by
  by_contra hno
  have hne : w ≠ 0 := by intro he;subst w;exact hno (List.mem_cons_self ..)
  have hz : occurs h 0 := by
    apply descent hr _ (by simp) short hs
    intro i;fin_cases i <;> decide
  have hneg : unpack (-w) ∉ allWeights := by
    intro ha
    have hcl : ∀ p ∈ allWeights, unpack (-(vec4 p)) ∈ allWeights := by decide
    have hb := hcl _ ha
    rw [repack,neg_neg] at hb
    contradiction
  have hd : unpack w ≠ unpack (-w) := by
    intro he
    have h1 := congrArg vec4 he
    rw [repack,repack] at h1
    apply hne;funext i
    have hh := congrFun h1 i
    rw [Pi.neg_apply] at hh
    change w i = 0;omega
  let v := unpack w :: unpack (-w) :: allWeights
  have hn : v.Nodup := List.nodup_cons.mpr ⟨by simp [hd,hno],
    List.nodup_cons.mpr ⟨hneg,by decide⟩⟩
  have hc := weight_count hr (v.map vec4).toFinset (by
    intro x hx
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    simp only [v,allWeights,List.mem_cons] at hu
    rcases hu with rfl|rfl|rfl|hu
    · rwa [repack]
    · rw [repack]; exact negative hr hw
    · rw [show vec4 (0,0,0,0) = 0 by funext i;fin_cases i <;> rfl];exact hz
    · exact short_orbit hr hs u hu)
  rw [List.toFinset_card_of_nodup (hn.map vec_inj),List.length_map] at hc
  exact (by decide : ¬27 ≤ 26) hc
end
end MatchingB

namespace MatchingB
noncomputable section
open Module End
variable {E : Type} [Field E] [CharZero E] {e f h : Node → Mat E}
theorem step_e (hr : Relations e f h) {w : Weight} {x : Vec E} (hx : wt h w x) (i : Node) :
    wt h (w + col i) (op (e i) x) :=
  wt_step hx _ _ (fun j => by rw [← cartan_col];exact (hr j i).2.1)
theorem step_f (hr : Relations e f h) {w : Weight} {x : Vec E} (hx : wt h w x) (i : Node) :
    wt h (w - col i) (op (f i) x) :=
  wt_step hx _ (-col i) (fun j => by rw [Pi.neg_apply,Int.cast_neg,← cartan_col];exact (hr j i).2.2.1)
theorem outside (hr : Relations e f h) (hs : occurs h short)
    {w : Weight} {x : Vec E} (hx : wt h w x) (ho : unpack w ∉ allWeights) : x = 0 := by
  by_contra h0;exact ho (in_spectrum hr hs ⟨x,h0,hx⟩)
theorem raising (hr : Relations e f h) {w : Weight} {x : Vec E} (hx : wt h w x)
    (i : Node) (he : op (e i) x = 0) :
    op (e i) (op (f i) x) = (w i:E) • x := by
  have ha : op (e i) * op (f i) - op (f i) * op (e i) = op (h i) := by
    simpa only [op,map_sub,Matrix.toLin'_mul,Module.End.mul_eq_comp,if_true] using
      congrArg Matrix.toLin' (hr i i).2.2.2
  rw [← Module.End.mul_apply,sub_eq_iff_eq_add.mp ha,LinearMap.add_apply,hx i,
    Module.End.mul_apply,he,map_zero,add_zero]
theorem cross (hr : Relations e f h) {i j : Node} (hne : i ≠ j) (x : Vec E) :
    op (e i) (op (f j) x) = op (f j) (op (e i) x) := by
  have he : e i * f j = f j * e i := sub_eq_zero.mp (by simpa [hne] using (hr i j).2.2.2)
  exact DFunLike.congr_fun (act_comm he) x
theorem zero_indep (hr : Relations e f h) (hs : occurs h short) :
    ∃ a b : Vec E, wt h 0 a ∧ wt h 0 b ∧
      ∀ c d : E, c • a + d • b = 0 → c = 0 ∧ d = 0 := by
  have ha : occurs h (col 2 + col 3) := by
    rw [show col 2 + col 3 = vec4 (0,-1,1,1) by funext i;fin_cases i <;> rfl]
    exact short_orbit hr hs _ (by decide)
  obtain ⟨x,hx,hxw⟩ := ha
  let u := op (f 3) x
  let v := op (f 2) x
  have hu : wt h (col 2) u := by simpa only [add_sub_cancel_right] using step_f hr hxw 3
  have hv : wt h (col 3) v := by simpa only [add_sub_cancel_left] using step_f hr hxw 2
  have hu3 : op (e 3) u = x := by
    have he := raising hr hxw 3 (outside hr hs (step_e hr hxw 3) (by decide))
    rwa [show (col 2 + col 3) 3 = 1 from rfl,Int.cast_one,one_smul] at he
  have hv2 : op (e 2) v = x := by
    have he := raising hr hxw 2 (outside hr hs (step_e hr hxw 2) (by decide))
    rwa [show (col 2 + col 3) 2 = 1 from rfl,Int.cast_one,one_smul] at he
  let a := op (f 2) u
  let b := op (f 3) v
  have ha2 : op (e 2) a = (2:E) • u := by
    have he := raising hr hu 2 (outside hr hs (step_e hr hu 2) (by decide))
    rwa [show (col 2) 2 = 2 from rfl,Int.cast_ofNat] at he
  have hb3 : op (e 3) b = (2:E) • v := by
    have he := raising hr hv 3 (outside hr hs (step_e hr hv 3) (by decide))
    rwa [show (col 3) 3 = 2 from rfl,Int.cast_ofNat] at he
  have ha3 : op (e 3) a = v := by unfold a;rw [cross hr (by decide : (3:Node) ≠ 2),hu3]
  have hb2 : op (e 2) b = u := by unfold b;rw [cross hr (by decide : (2:Node) ≠ 3),hv2]
  refine ⟨a,b,by simpa only [sub_self] using step_f hr hu 2,
    by simpa only [sub_self] using step_f hr hv 3,?_⟩
  intro c d he
  have p := congrArg (fun y => op (e 3) (op (e 2) y)) he
  have q := congrArg (fun y => op (e 2) (op (e 3) y)) he
  simp only [map_add,map_smul,map_zero,ha2,hb2,hu3,smul_smul,← add_smul] at p
  simp only [map_add,map_smul,map_zero,ha3,hb3,hv2,smul_smul,← add_smul] at q
  have p' := (smul_eq_zero.mp p).resolve_right hx
  have q' := (smul_eq_zero.mp q).resolve_right hx
  constructor
  · apply mul_left_cancel₀ (by norm_num : (3:E) ≠ 0)
    linear_combination 2*p' - q'
  · apply mul_left_cancel₀ (by norm_num : (3:E) ≠ 0)
    linear_combination 2*q' - p'
end
end MatchingB

namespace MatchingB
noncomputable section
open Module End
open scoped Classical
variable {E : Type} [Field E] [CharZero E] {e f h : Node → Mat E}
abbrev Root := ↥shorts.toFinset
abbrev Slot := Fin 2 ⊕ Root
def weight : Slot → Weight := Sum.elim (fun _ => 0) (fun i => vec4 i.val)
theorem cardSlot : Fintype.card Slot = 26 := by
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_coe,
    List.toFinset_card_of_nodup (show shorts.Nodup by decide)];rfl
theorem nz_root (i : Root) : vec4 i.val ≠ 0 := by
  intro he
  have hh : i.val = (0,0,0,0) := vec_inj (he.trans (by funext j;fin_cases j <;> rfl))
  have ha := List.mem_toFinset.mp i.property
  rw [hh] at ha
  exact (by decide : (0,0,0,0) ∉ shorts) ha
theorem weight_basis (hr : Relations e f h) (hs : occurs h short) :
    ∃ b : Basis Slot E (Vec E), ∀ i, wt h (weight i) (b i) := by
  obtain ⟨a,b,ha,hb,hab⟩ := zero_indep hr hs
  let z : Fin 2 → Vec E := ![a,b]
  have hz : LinearIndependent E z := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    rw [Fin.sum_univ_two] at hc
    have he := hab _ _ hc
    fin_cases i
    · exact he.1
    · exact he.2
  have hzw (i : Fin 2) : wt h 0 (z i) := by fin_cases i;exact ha;exact hb
  choose x hx hxw using fun i : Root => short_orbit hr hs i.val (List.mem_toFinset.mp i.property)
  let eig := fun χ : Node → E => ⨅ j, (op (h j)).maxGenEigenspace (χ j)
  let χ := fun i : Root => fun j => (vec4 i.val j : E)
  have hi : Function.Injective χ := by
    intro i k he
    exact Subtype.ext (vec_inj (funext fun j => Int.cast_injective (congrFun he j)))
  have hd : iSupIndep eig := independent_iInf_maxGenEigenspace_of_forall_mapsTo (fun i => op (h i))
    (fun i j => mapsTo_maxGenEigenspace_of_comm (show Commute (op (h j)) (op (h i)) from
      act_comm (hr j i).1))
  have hm (i : Root) : x i ∈ eig (χ i) := by
    simp only [eig,Submodule.mem_iInf]
    intro j
    apply genEigenspace_le_maximal _ _ 1
    exact mem_eigenspace_iff.mpr (hxw i j)
  have hl : LinearIndependent E x := (hd.comp hi).linearIndependent _ hm hx
  have hzx : Disjoint (Submodule.span E (Set.range z)) (Submodule.span E (Set.range x)) := by
    apply (hd 0).mono
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      simp only [SetLike.mem_coe,eig,Submodule.mem_iInf]
      intro j
      apply genEigenspace_le_maximal _ _ 1
      exact mem_eigenspace_iff.mpr (by simpa using hzw i j)
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      have hn : χ i ≠ 0 := by
        intro he;apply nz_root i
        funext j
        exact Int.cast_injective (by simpa [χ] using congrFun he j : (vec4 i.val j:E) = ((0:Weight) j:E))
      exact (show eig (χ i) ≤ ⨆ c ≠ 0, eig c from (le_iSup (fun _ : χ i ≠ 0 => eig (χ i)) hn).trans (le_iSup (fun c => ⨆ _ : c ≠ 0, eig c) (χ i))) (hm i)
  have hcard : Fintype.card Slot = finrank E (Vec E) := by rw [cardSlot];simp [Vec]
  let β := basisOfLinearIndependentOfCardEqFinrank' _ (hz.sum_type hl hzx) hcard
  refine ⟨β,?_⟩
  intro i
  change wt h _ ((β : Slot → Vec E) i)
  rw [show (β : Slot → Vec E) = Sum.elim z x from Basis.coe_mk ..]
  cases i with
  | inl i => exact hzw i
  | inr i => exact hxw i
end
end MatchingB
