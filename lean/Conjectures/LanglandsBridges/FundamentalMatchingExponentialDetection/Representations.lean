import Conjectures.LanglandsBridges.FundamentalMatchingExponentialDetection.Weights
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.Abel
import Mathlib.LinearAlgebra.Matrix.DotProduct

/- Jihao Liu, Global Langlands functoriality over function fields,
   liuxiv:2612.0205v1, Theorem 31.1.
   Restricting to the projector image, cyclicity, and normalized highest-weight comparison. -/

local instance (priority := 100) matchingAssocRepresentations {A : Type} [Ring A] : LieRing A := LieRing.ofAssociativeRing

namespace MatchingB
noncomputable section
open Module Matrix
open scoped Kronecker
abbrev Pair := Fin 26 × Fin 26
abbrev Big (E : Type) := Matrix Pair Pair E
abbrev Incl (E : Type) := Matrix Pair (Fin 26) E
abbrev Proj (E : Type) := Matrix (Fin 26) Pair E
variable {E : Type} [Field E] {e f h : Node → Mat E}
def deriv (X : Mat E) : Big E := X ⊗ₖ (1 : Mat E) + (1 : Mat E) ⊗ₖ X
theorem deriv_apply (X : Mat E) (x y : Pair) : deriv X x y =
    (if x.2 = y.2 then X x.1 y.1 else 0) + (if x.1 = y.1 then X x.2 y.2 else 0) := by
  simp [deriv,kroneckerMap_apply,Matrix.one_apply]
theorem deriv_sub (X Y : Mat E) : deriv (X-Y) = deriv X - deriv Y := by
  ext x y; simp only [deriv_apply,Matrix.sub_apply]
  split <;> split <;> abel
theorem deriv_smul (c : E) (X : Mat E) : deriv (c • X) = c • deriv X := by
  simp [deriv,smul_kronecker,kronecker_smul,smul_add]
theorem deriv_bracket (X Y : Mat E) :
    deriv (X*Y-Y*X) = deriv X * deriv Y - deriv Y * deriv X := by
  rw [deriv_sub]
  simp only [deriv,add_mul,mul_add,← mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul]
  abel
theorem decompose {P : Big E} (hp : P * P = P) (hd : P.rank = 26) :
    ∃ (L : Incl E) (R : Proj E), L * R = P ∧ R * L = 1 := by
  let p := P.toLin'
  let A := LinearMap.range p
  have hc : finrank E (Vec E) = finrank E A := by
    rw [show finrank E A = P.rank from rfl,hd];simp [Vec]
  let g := LinearEquiv.ofFinrankEq _ _ hc
  let l := A.subtype.comp g.toLinearMap
  let r := g.symm.toLinearMap.comp p.rangeRestrict
  refine ⟨LinearMap.toMatrix' l,LinearMap.toMatrix' r,?_,?_⟩
  · rw [← LinearMap.toMatrix'_comp,show l.comp r = p by ext x i; simp [l,r,A]]
    exact LinearMap.toMatrix'_toLin' _
  · have he : r.comp l = LinearMap.id := by
      apply LinearMap.ext
      intro x
      change g.symm (p.rangeRestrict (g x).val) = x
      rw [LinearEquiv.symm_apply_eq]
      apply Subtype.ext
      obtain ⟨v,hv⟩ := (g x).property
      change p _ = _
      rw [← hv]
      exact DFunLike.congr_fun (show p.comp p = p by
        unfold p;rw [← Matrix.toLin'_mul,hp]) v
    rw [← LinearMap.toMatrix'_comp,he,LinearMap.toMatrix'_id]
variable (L : Incl E) (R : Proj E)
def cut (X : Mat E) : Mat E := R * deriv X * L
theorem cut_bracket (X Y : Mat E) (hrl : R * L = 1)
    (hx : L * R * deriv X = deriv X * (L * R)) (hy : L * R * deriv Y = deriv Y * (L * R)) :
    cut L R (X*Y-Y*X) = cut L R X * cut L R Y - cut L R Y * cut L R X := by
  have he (x y : Big E) (hy : L*R*y = y*(L*R)) :
      R*x*L*(R*y*L) = R*(x*y)*L := by
    have ht : L*(R*(y*L)) = y*L := by
      rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hy]
      simp only [Matrix.mul_assoc,hrl,Matrix.mul_one]
    simp only [Matrix.mul_assoc,ht]
  rw [cut,deriv_bracket,Matrix.mul_sub,Matrix.sub_mul,← he _ _ hy,← he _ _ hx]
  rfl
end
end MatchingB

namespace MatchingB
noncomputable section
open Module Matrix
variable {E : Type} [Field E] {e f h : Node → Mat E} {L : Incl E} {R : Proj E}
def Central (P : Big E) (X : Mat E) := P * deriv X = deriv X * P
def Compatible (P : Big E) (e f : Node → Mat E) :=
  ∀ i, Central P (e i) ∧ Central P (f i)
theorem centralH {P : Big E} (hr : Relations e f h) (hp : Compatible P e f) (i : Node) :
    Central P (h i) := by
  have hh : h i = e i * f i - f i * e i := by simpa using (hr i i).2.2.2.symm
  rw [hh,Central,deriv_bracket]
  exact ((show Commute P _ from (hp i).1).mul_right (show Commute P _ from (hp i).2)).sub_right
    ((show Commute P _ from (hp i).2).mul_right (show Commute P _ from (hp i).1))
theorem cut_smul (L : Incl E) (R : Proj E) (c : E) (X : Mat E) :
    cut L R (c • X) = c • cut L R X := by
  rw [cut,deriv_smul,Matrix.mul_smul,Matrix.smul_mul];rfl
theorem cut_zero (L : Incl E) (R : Proj E) : cut L R 0 = 0 := by
  rw [← zero_smul E (0 : Mat E),cut_smul,zero_smul,zero_smul]
theorem cut_rel (hr : Relations e f h) (hp : Compatible (L*R) e f) (hl : R*L = 1) :
    Relations (cut L R ∘ e) (cut L R ∘ f) (cut L R ∘ h) := by
  intro i j
  have hh := centralH hr hp
  obtain ⟨ha,hb,hc,hd⟩ := hr i j
  simp only [Function.comp_apply]
  refine ⟨?_,?_,?_,?_⟩
  · rw [← sub_eq_zero,← cut_bracket L R _ _ hl (hh i) (hh j),sub_eq_zero.mpr ha,cut_zero]
  · rw [← cut_bracket L R _ _ hl (hh i) (hp j).1,hb,cut_smul]
  · rw [← cut_bracket L R _ _ hl (hh i) (hp j).2,hc,cut_smul]
  · rw [← cut_bracket L R _ _ hl (hp i).1 (hp j).2,hd]
    split <;> simp [cut_zero]
theorem incl_comm (hl : R*L = 1) {X : Mat E} (hx : Central (L*R) X) :
    L * cut L R X = deriv X * L := by
  rw [cut,← Matrix.mul_assoc,← Matrix.mul_assoc,hx]
  simp only [Matrix.mul_assoc,hl,Matrix.mul_one]
theorem proj_comm (hl : R*L = 1) {X : Mat E} (hx : Central (L*R) X) :
    cut L R X * R = R * deriv X := by
  rw [cut,Matrix.mul_assoc,Matrix.mul_assoc,← hx,← Matrix.mul_assoc,
    ← Matrix.mul_assoc,hl,Matrix.one_mul]
end
end MatchingB

namespace MatchingB
noncomputable section
open Module End
open scoped Classical

variable {E : Type} [Field E] [CharZero E] {e f h : Node → Mat E}
def Stable (f : Node → Mat E) (U : Submodule E (Vec E)) :=
  ∀ i, ∀ x ∈ U, op (f i) x ∈ U
def seen (h : Node → Mat E) (U : Submodule E (Vec E)) (w : Weight) :=
  ∃ x, x ≠ 0 ∧ wt h w x ∧ x ∈ U
variable {U : Submodule E (Vec E)}
theorem seen_down (hr : Relations e f h) (hs : occurs h short) (hu : Stable f U)
    {w : Weight} (hw : seen h U w) (i : Node) (hi : 0 < w i)
    (ho : unpack (w + col i) ∉ allWeights) : seen h U (refl i w) := by
  obtain ⟨x,hx,hxw,hxu⟩ := hw
  have hei : e i ≠ 0 := by
    intro he
    have hh : h i = 0 := by simpa [he] using (hr i i).2.2.2.symm
    have ha := hxw i
    simp only [op,hh,map_zero,LinearMap.zero_apply] at ha
    exact smul_ne_zero (by exact_mod_cast hi.ne' : (w i:E) ≠ 0) hx ha.symm
  have hv : (act_triple hr i hei).HasPrimitiveVectorWith x (w i:E) :=
    ⟨hx,hxw i,outside hr hs (step_e hr hxw i) ho⟩
  let m := (w i).toNat
  have he : (m:ℤ) = w i := Int.toNat_of_nonneg hi.le
  have hne : ((op (f i))^m) x ≠ 0 :=
    hv.pow_toEnd_f_ne_zero_of_eq_nat (n := m) (by exact_mod_cast he.symm) le_rfl
  have hf := wt_pow hxw (f i) (-col i)
    (fun a => by rw [Pi.neg_apply,Int.cast_neg,← cartan_col];exact (hr a i).2.2.1) m
  rw [smul_neg,← natCast_zsmul (col i) m,he] at hf
  refine ⟨_,hne,hf,?_⟩
  suffices ∀ k : ℕ, ((op (f i))^k) x ∈ U from this m
  intro k
  induction k with
  | zero => simpa using hxu
  | succ k ih => rw [pow_succ',Module.End.mul_apply];exact hu i _ ih
theorem seen_orbit (hr : Relations e f h) (hs : occurs h short) (hu : Stable f U) (h0 : seen h U short) :
    ∀ u ∈ shorts, seen h U (vec4 u) := by
  have h1 : seen h U (vec4 (0, 0, 1, -1)) := by
    have he : refl 3 (vec4 (0, 0, 0, 1)) = vec4 (0, 0, 1, -1) := by
      funext i;fin_cases i <;> rfl
    rw [← he];exact seen_down hr hs hu h0 3 (by decide) (by decide)
  have h2 : seen h U (vec4 (0, 1, -1, 0)) := by
    have he : refl 2 (vec4 (0, 0, 1, -1)) = vec4 (0, 1, -1, 0) := by
      funext i;fin_cases i <;> rfl
    rw [← he];exact seen_down hr hs hu h1 2 (by decide) (by decide)
  have h3 : seen h U (vec4 (1, -1, 1, 0)) := by
    have he : refl 1 (vec4 (0, 1, -1, 0)) = vec4 (1, -1, 1, 0) := by
      funext i;fin_cases i <;> rfl
    rw [← he];exact seen_down hr hs hu h2 1 (by decide) (by decide)
  have h4 : seen h U (vec4 (-1, 0, 1, 0)) := by
    have he : refl 0 (vec4 (1, -1, 1, 0)) = vec4 (-1, 0, 1, 0) := by
      funext i;fin_cases i <;> rfl
    rw [← he];exact seen_down hr hs hu h3 0 (by decide) (by decide)
  have h5 : seen h U (vec4 (1, 0, -1, 1)) := by
    have he : refl 2 (vec4 (1, -1, 1, 0)) = vec4 (1, 0, -1, 1) := by
      funext i;fin_cases i <;> rfl
    rw [← he];exact seen_down hr hs hu h3 2 (by decide) (by decide)
  have h6 : seen h U (vec4 (-1, 1, -1, 1)) := by
    have he : refl 2 (vec4 (-1, 0, 1, 0)) = vec4 (-1, 1, -1, 1) := by
      funext i;fin_cases i <;> rfl
    rw [← he];exact seen_down hr hs hu h4 2 (by decide) (by decide)
  have h7 : seen h U (vec4 (1, 0, 0, -1)) := by
    have he : refl 3 (vec4 (1, 0, -1, 1)) = vec4 (1, 0, 0, -1) := by
      funext i;fin_cases i <;> rfl
    rw [← he];exact seen_down hr hs hu h5 3 (by decide) (by decide)
  have h8 : seen h U (vec4 (0, -1, 1, 1)) := by
    have he : refl 1 (vec4 (-1, 1, -1, 1)) = vec4 (0, -1, 1, 1) := by
      funext i;fin_cases i <;> rfl
    rw [← he];exact seen_down hr hs hu h6 1 (by decide) (by decide)
  have h9 : seen h U (vec4 (-1, 1, 0, -1)) := by
    have he : refl 3 (vec4 (-1, 1, -1, 1)) = vec4 (-1, 1, 0, -1) := by
      funext i;fin_cases i <;> rfl
    rw [← he];exact seen_down hr hs hu h6 3 (by decide) (by decide)
  have h10 : seen h U (vec4 (0, 0, -1, 2)) := by
    have he : refl 2 (vec4 (0, -1, 1, 1)) = vec4 (0, 0, -1, 2) := by
      funext i;fin_cases i <;> rfl
    rw [← he];exact seen_down hr hs hu h8 2 (by decide) (by decide)
  have h11 : seen h U (vec4 (0, -1, 2, -1)) := by
    have he : refl 3 (vec4 (0, -1, 1, 1)) = vec4 (0, -1, 2, -1) := by
      funext i;fin_cases i <;> rfl
    rw [← he];exact seen_down hr hs hu h8 3 (by decide) (by decide)
  have h12 : seen h U (vec4 (0, 0, 1, -2)) := by
    have he : refl 3 (vec4 (0, 0, -1, 2)) = vec4 (0, 0, 1, -2) := by
      funext i;fin_cases i <;> rfl
    rw [← he];exact seen_down hr hs hu h10 3 (by decide) (by decide)
  have h13 : seen h U (vec4 (0, 1, -2, 1)) := by
    have he : refl 2 (vec4 (0, -1, 2, -1)) = vec4 (0, 1, -2, 1) := by
      funext i;fin_cases i <;> rfl
    rw [← he];exact seen_down hr hs hu h11 2 (by decide) (by decide)
  have h14 : seen h U (vec4 (0, 1, -1, -1)) := by
    have he : refl 2 (vec4 (0, 0, 1, -2)) = vec4 (0, 1, -1, -1) := by
      funext i;fin_cases i <;> rfl
    rw [← he];exact seen_down hr hs hu h12 2 (by decide) (by decide)
  have h15 : seen h U (vec4 (1, -1, 0, 1)) := by
    have he : refl 1 (vec4 (0, 1, -2, 1)) = vec4 (1, -1, 0, 1) := by
      funext i;fin_cases i <;> rfl
    rw [← he];exact seen_down hr hs hu h13 1 (by decide) (by decide)
  have h16 : seen h U (vec4 (1, -1, 1, -1)) := by
    have he : refl 1 (vec4 (0, 1, -1, -1)) = vec4 (1, -1, 1, -1) := by
      funext i;fin_cases i <;> rfl
    rw [← he];exact seen_down hr hs hu h14 1 (by decide) (by decide)
  have h17 : seen h U (vec4 (-1, 0, 0, 1)) := by
    have he : refl 0 (vec4 (1, -1, 0, 1)) = vec4 (-1, 0, 0, 1) := by
      funext i;fin_cases i <;> rfl
    rw [← he];exact seen_down hr hs hu h15 0 (by decide) (by decide)
  have h18 : seen h U (vec4 (-1, 0, 1, -1)) := by
    have he : refl 0 (vec4 (1, -1, 1, -1)) = vec4 (-1, 0, 1, -1) := by
      funext i;fin_cases i <;> rfl
    rw [← he];exact seen_down hr hs hu h16 0 (by decide) (by decide)
  have h19 : seen h U (vec4 (1, 0, -1, 0)) := by
    have he : refl 2 (vec4 (1, -1, 1, -1)) = vec4 (1, 0, -1, 0) := by
      funext i;fin_cases i <;> rfl
    rw [← he];exact seen_down hr hs hu h16 2 (by decide) (by decide)
  have h20 : seen h U (vec4 (-1, 1, -1, 0)) := by
    have he : refl 2 (vec4 (-1, 0, 1, -1)) = vec4 (-1, 1, -1, 0) := by
      funext i;fin_cases i <;> rfl
    rw [← he];exact seen_down hr hs hu h18 2 (by decide) (by decide)
  have h21 : seen h U (vec4 (0, -1, 1, 0)) := by
    have he : refl 1 (vec4 (-1, 1, -1, 0)) = vec4 (0, -1, 1, 0) := by
      funext i;fin_cases i <;> rfl
    rw [← he];exact seen_down hr hs hu h20 1 (by decide) (by decide)
  have h22 : seen h U (vec4 (0, 0, -1, 1)) := by
    have he : refl 2 (vec4 (0, -1, 1, 0)) = vec4 (0, 0, -1, 1) := by
      funext i;fin_cases i <;> rfl
    rw [← he];exact seen_down hr hs hu h21 2 (by decide) (by decide)
  have h23 : seen h U (vec4 (0, 0, 0, -1)) := by
    have he : refl 3 (vec4 (0, 0, -1, 1)) = vec4 (0, 0, 0, -1) := by
      funext i;fin_cases i <;> rfl
    rw [← he];exact seen_down hr hs hu h22 3 (by decide) (by decide)
  simp only [shorts,List.forall_mem_cons]
  exact ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,by simp⟩

end
end MatchingB

namespace MatchingB
noncomputable section
open Module End
open scoped Classical
variable {E : Type} [Field E] [CharZero E] {e f h : Node → Mat E}
variable {U : Submodule E (Vec E)}
theorem seen_zero (hr : Relations e f h) (hs : occurs h short) (huS : Stable f U) (h0 : seen h U short) :
    ∃ a b : Vec E, a ∈ U ∧ b ∈ U ∧ wt h 0 a ∧ wt h 0 b ∧
      ∀ c d : E, c • a + d • b = 0 → c = 0 ∧ d = 0 := by
  have ha : seen h U (col 2 + col 3) := by
    rw [show col 2 + col 3 = vec4 (0,-1,1,1) by funext i;fin_cases i <;> rfl]
    exact seen_orbit hr hs huS h0 _ (by decide)
  obtain ⟨x,hx,hxw,hxu⟩ := ha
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
  refine ⟨a,b,huS 2 _ (huS 3 _ hxu),huS 3 _ (huS 2 _ hxu),by simpa only [sub_self] using step_f hr hu 2,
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
theorem seen_basis (hr : Relations e f h) (hs : occurs h short) (huS : Stable f U) (h0 : seen h U short) :
    ∃ b : Basis Slot E (Vec E), ∀ i, b i ∈ U ∧ wt h (weight i) (b i) := by
  obtain ⟨a,b,hau,hbu,ha,hb,hab⟩ := seen_zero hr hs huS h0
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
  choose x hx hxw hxu using fun i : Root => seen_orbit hr hs huS h0 i.val (List.mem_toFinset.mp i.property)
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
  change (β : Slot → Vec E) i ∈ U ∧ wt h _ ((β : Slot → Vec E) i)
  rw [show (β : Slot → Vec E) = Sum.elim z x from Basis.coe_mk ..]
  cases i with
  | inl i => exact ⟨by fin_cases i;exact hau;exact hbu,hzw i⟩
  | inr i => exact ⟨hxu i,hxw i⟩
theorem cyclic (hr : Relations e f h) (hu : Stable f U) (h0 : seen h U short) : U = ⊤ := by
  have hs : occurs h short := by obtain ⟨x,hx,hxw,_⟩ := h0;exact ⟨x,hx,hxw⟩
  obtain ⟨b,hb⟩ := seen_basis hr hs hu h0
  apply top_unique
  rw [← b.span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact (hb i).1
end
end MatchingB

namespace MatchingB
noncomputable section
open Module Matrix Finset
open scoped Classical
variable {E : Type} [Field E] [CharZero E] {e f h : Node → Mat E}
def tensor : Vec E →ₗ[E] Vec E →ₗ[E] (Pair → E) where
  toFun x := {
    toFun := fun y a => x a.1 * y a.2
    map_add' := by intros;ext;simp [mul_add]
    map_smul' := by intros;ext;simp [mul_left_comm]}
  map_add' := by intros;ext;simp [add_mul]
  map_smul' := by intros;ext;simp [mul_assoc]
theorem tensor_apply (x y : Vec E) (a : Pair) : tensor x y a = x a.1 * y a.2 := rfl
theorem tensor_deriv (X : Mat E) (x y : Vec E) :
    (deriv X).toLin' (tensor x y) = tensor (op X x) y + tensor x (op X y) := by
  funext a
  simp only [op,Matrix.toLin'_apply,mulVec,dotProduct,deriv_apply,tensor_apply,Pi.add_apply,
    Fintype.sum_prod_type,add_mul,Finset.sum_add_distrib,Finset.sum_mul,Finset.mul_sum]
  simp [ite_mul,mul_assoc,mul_left_comm,mul_comm]
theorem tensor_span : Submodule.span E {v : Pair → E | ∃ x y, v = tensor x y} = ⊤ := by
  apply top_unique
  rw [← (Pi.basisFun E Pair).span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨i,j⟩,rfl⟩
  apply Submodule.subset_span
  refine ⟨Pi.single i 1, Pi.single j 1,?_⟩
  funext a
  simp [tensor_apply,Pi.single_apply,Prod.ext_iff,ite_and];split <;> split <;> simp_all
theorem short_exists (hr : Relations e f h) (hp : Peak e h) : occurs h short := by
  obtain ⟨x,m,hx,hm,hxw⟩ := dominant hr hp
  let w : Weight := fun i => m i
  have hw : occurs h w := ⟨x,hx,fun i => by simpa [w] using (hxw i).1⟩
  have hn : w ≠ 0 := by
    intro he;apply hm;funext i;simpa [w] using congrFun he i
  rwa [← only_short hr w hw (by intro i;unfold w;positivity) hn]
theorem both [IsAlgClosed E] (hr : Relations e f h) (he : e ≠ 0) :
    occurs h short ∧ occurs (-h) short := by
  rcases one_peak hr he with hp|hp
  · have hs := short_exists hr hp
    exact ⟨hs,by simpa using opposite_occurs (negative hr hs)⟩
  · have hs := short_exists (opposite hr) hp
    exact ⟨by simpa using opposite_occurs (negative (opposite hr) hs),hs⟩
theorem highest_annihilated (hr : Relations e f h) {x : Vec E} (hx : x ≠ 0)
    (hw : wt h short x) (i : Node) : op (e i) x = 0 := by
  apply outside hr ⟨x,hx,hw⟩ (step_e hr hw i)
  fin_cases i <;> decide
end
end MatchingB

namespace MatchingB
noncomputable section
open Module Matrix
open scoped Classical
variable {E : Type} [Field E] [CharZero E] {e f h : Node → Mat E} {L : Incl E} {R : Proj E}
theorem trivial_zero (hr : Relations e f h) (he : e = 0) :
    h = 0 ∧ f = 0 := by
  have hh : h = 0 := by funext i;simpa [he] using (hr i i).2.2.2.symm
  refine ⟨hh,?_⟩
  funext i
  have ha := (hr i i).2.2.1
  rw [hh,Pi.zero_apply,zero_mul,mul_zero,sub_self] at ha
  exact (smul_eq_zero.mp ha.symm).resolve_left (by norm_num [cartan])
theorem restricted_nonzero [IsAlgClosed E] (hr : Relations e f h) (he : e ≠ 0)
    (hp : Compatible (L*R) e f) (hl : R*L = 1) : cut L R ∘ e ≠ 0 := by
  intro hz
  obtain ⟨_,hf⟩ := trivial_zero (cut_rel hr hp hl) hz
  obtain ⟨hs,ht⟩ := both hr he
  obtain ⟨a,ha,haw⟩ := hs
  obtain ⟨b,hb,hbw⟩ := ht
  let W := Submodule.span E ({R.toLin' (tensor a b)} : Set (Vec E))
  let U := W.comap R.toLin'
  have hzero (X : Mat E) (hc : Central (L*R) X) (h0 : cut L R X = 0) (x y : Vec E) :
      tensor (op X x) y + tensor x (op X y) ∈ U := by
    rw [← tensor_deriv,show U = W.comap R.toLin' from rfl,Submodule.mem_comap,
      ← Matrix.toLin'_mul_apply,← proj_comm hl hc,h0,Matrix.zero_mul,map_zero,LinearMap.zero_apply]
    exact W.zero_mem
  have h1 : U.comap (tensor a) = ⊤ := by
    apply cyclic (opposite hr)
    · intro i y _
      have hi := hzero (e i) (hp i).1 (congrFun hz i) a y
      rw [highest_annihilated hr ha haw i,map_zero,LinearMap.zero_apply,zero_add] at hi
      exact hi
    · exact ⟨b,hb,hbw,Submodule.subset_span (Set.mem_singleton _)⟩
  let Z := ⨅ y : Vec E, U.comap (tensor.flip y)
  have h2 : Z = ⊤ := by
    apply cyclic hr
    · intro i x hx'
      simp only [Z,Submodule.mem_iInf,Submodule.mem_comap,LinearMap.flip_apply] at hx' ⊢
      intro y
      exact (U.add_mem_iff_left (hx' (op (f i) y))).mp (hzero (f i) (hp i).2 (congrFun hf i) x y)
    · refine ⟨a,ha,haw,?_⟩
      simp only [Z,Submodule.mem_iInf,Submodule.mem_comap,LinearMap.flip_apply]
      intro y
      exact (show y ∈ U.comap (tensor a) by rw [h1];trivial)
  have ht' : U = ⊤ := by
    apply top_unique
    rw [← tensor_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨x,y,rfl⟩
    have hx' : x ∈ Z := by rw [h2];trivial
    simp only [Z,Submodule.mem_iInf] at hx'
    exact hx' y
  have hw : W = ⊤ := by
    apply top_unique
    intro x _
    have hx : L.toLin' x ∈ U := by rw [ht'];trivial
    change R.toLin' (L.toLin' x) ∈ W at hx
    rwa [← Matrix.toLin'_mul_apply,hl,Matrix.toLin'_one,LinearMap.id_apply] at hx
  have hc : finrank E W ≤ 1 := by
    exact (finrank_span_le_card ({R.toLin' (tensor a b)} : Set (Vec E))).trans (by rw [Set.toFinset_card];exact Fintype.card_le_one_iff.mpr (fun _ _ => Subsingleton.elim _ _))
  rw [hw] at hc
  simp [Vec] at hc
end
end MatchingB

namespace MatchingB
noncomputable section
open Module Matrix
variable {E : Type} [Field E] [CharZero E] {e f h : Node → Mat E}
def tr (h : Node → Mat E) (i : Node) := (h i)ᵀ
theorem trans_rel (hr : Relations e f h) : Relations (tr f) (tr e) (tr h) := by
  intro i j
  obtain ⟨ha,hb,hc,_⟩ := hr i j
  have hd := (hr j i).2.2.2
  refine ⟨?_,?_,?_,?_⟩
  · simpa [tr] using congrArg Matrix.transpose ha.symm
  · have he := congrArg Matrix.transpose hc
    rw [transpose_sub,transpose_mul,transpose_mul,transpose_smul,neg_smul] at he
    rw [← neg_sub,show tr f j * tr h i - tr h i * tr f j = _ from he,neg_neg];rfl
  · have he := congrArg Matrix.transpose hb
    rw [transpose_sub,transpose_mul,transpose_mul,transpose_smul] at he
    rw [← neg_sub,show tr e j * tr h i - tr h i * tr e j = _ from he,neg_smul];rfl
  · have he := congrArg Matrix.transpose hd
    by_cases hn : i = j
    · subst j;simpa [tr] using he
    · simpa [tr,hn,Ne.symm hn] using he
theorem adj (X : Mat E) (x y : Vec E) :
    x ⬝ᵥ op Xᵀ y = y ⬝ᵥ op X x := Matrix.dotProduct_transpose_mulVec X x y
def dotL (x : Vec E) : Vec E →ₗ[E] E where
  toFun y := x ⬝ᵥ y
  map_add' _ _ := dotProduct_add _ _ _
  map_smul' _ _ := dotProduct_smul _ _ _
theorem detect (hr : Relations e f h) {a : Vec E} (ha : a ≠ 0) (hwa : wt (tr h) short a)
    {U : Submodule E (Vec E)} (hu : Stable e U) (hz : ∀ x ∈ U, a ⬝ᵥ x = 0) :
    U = ⊥ := by
  let Z := ⨅ x : ↥U, LinearMap.ker (dotL x.val)
  have hz' : Z = ⊤ := by
    apply cyclic (trans_rel hr)
    · intro i y hy
      simp only [Z,Submodule.mem_iInf,LinearMap.mem_ker] at hy ⊢
      intro x
      change x.val ⬝ᵥ op (e i)ᵀ y = 0
      rw [adj,dotProduct_comm]
      exact hy ⟨_,hu i _ x.property⟩
    · refine ⟨a,ha,hwa,?_⟩
      simp only [Z,Submodule.mem_iInf,LinearMap.mem_ker]
      intro x
      exact (dotProduct_comm _ _).trans (hz _ x.property)
  apply bot_unique
  intro x hx
  change x = 0
  apply dotProduct_eq_zero_iff.mp
  intro y
  have hy : y ∈ Z := by rw [hz'];trivial
  simp only [Z,Submodule.mem_iInf,LinearMap.mem_ker] at hy
  exact hy ⟨x,hx⟩
theorem dual_exists [IsAlgClosed E] (hr : Relations e f h) (he : e ≠ 0) :
    occurs (tr h) short := by
  apply (both (trans_rel hr) _).1
  intro hn
  have hf : f = 0 := by
    funext i
    simpa [tr] using congrArg Matrix.transpose (congrFun hn i)
  exact he (trivial_zero (opposite hr) hf).2
end
end MatchingB

namespace MatchingB
noncomputable section
open Module Matrix
variable {E : Type} [Field E] [CharZero E] {e f h : Node → Mat E}
def readout (e : Node → Mat E) (a : Vec E) : List Node → Vec E →ₗ[E] E
  | [] => dotL a
  | i::s => (readout e a s).comp (op (e i))
def codes (e : Node → Mat E) (a : Vec E) : Vec E →ₗ[E] (List Node → E) :=
  LinearMap.pi (readout e a)
theorem code0 (e : Node → Mat E) (a x : Vec E) : codes e a x [] = a ⬝ᵥ x := rfl
theorem step (e : Node → Mat E) (a x : Vec E) (i : Node) (s : List Node) :
    readout e a (i::s) x = readout e a s (op (e i) x) := rfl
variable {a : Vec E}
theorem code_inj (hr : Relations e f h) (ha : a ≠ 0) (hw : wt (tr h) short a) :
    Function.Injective (codes e a) := by
  apply LinearMap.ker_eq_bot.mp
  apply detect hr ha hw
  · intro i x hx
    apply LinearMap.mem_ker.mpr
    exact funext fun s => congrFun (LinearMap.mem_ker.mp hx) (i::s)
  · intro x hx
    exact congrFun (LinearMap.mem_ker.mp hx) []
def label (s : List Node) (i : Node) : ℤ := short i - (s.map fun j => col j i).sum
theorem read_h (hr : Relations e f h) (hw : wt (tr h) short a)
    (s : List Node) (i : Node) (x : Vec E) :
    readout e a s (op (h i) x) = (label s i:E) * readout e a s x := by
  induction s generalizing x with
  | nil =>
    change a ⬝ᵥ op (h i) x = (label [] i:E) * (a ⬝ᵥ x)
    rw [← adj,show op (h i)ᵀ a = _ from hw i,dotProduct_smul,dotProduct_comm]
    simp [label]
  | cons j s ih =>
    have he : op (h i) * op (e j) - op (e j) * op (h i) = (col j i:E) • op (e j) := by
      rw [← cartan_col]
      simpa only [op,map_sub,map_smul,Matrix.toLin'_mul,Module.End.mul_eq_comp] using
        congrArg Matrix.toLin' (hr i j).2.1
    rw [step,← Module.End.mul_apply,← sub_sub_cancel (op (h i) * op (e j)) (op (e j) * op (h i)),he]
    simp only [LinearMap.sub_apply,Module.End.mul_apply,LinearMap.smul_apply,map_sub,map_smul,
      ih,step,smul_eq_mul,label,List.map_cons,List.sum_cons,Int.cast_sub,Int.cast_add]
    ring
theorem read_f0 (hr : Relations e f h) (ha : a ≠ 0) (hw : wt (tr h) short a)
    (i : Node) (x : Vec E) : readout e a [] (op (f i) x) = 0 := by
  change a ⬝ᵥ op (f i) x = 0
  rw [← adj,show op (f i)ᵀ a = 0 from highest_annihilated (trans_rel hr) ha hw i,
    dotProduct_zero]
theorem read_f (hr : Relations e f h) (hw : wt (tr h) short a)
    (s : List Node) (i j : Node) (x : Vec E) :
    readout e a (j::s) (op (f i) x) = readout e a s (op (f i) (op (e j) x)) +
      (if j = i then (label s i:E) * readout e a s x else 0) := by
  rw [step]
  by_cases hij : j = i
  · subst j
    have he : op (e i) * op (f i) - op (f i) * op (e i) = op (h i) := by
      simpa only [op,map_sub,Matrix.toLin'_mul,Module.End.mul_eq_comp,if_true] using
        congrArg Matrix.toLin' (hr i i).2.2.2
    rw [← Module.End.mul_apply, sub_eq_iff_eq_add.mp he, LinearMap.add_apply,
      Module.End.mul_apply,map_add,read_h hr hw,if_pos rfl,add_comm]
  · rw [cross hr hij,if_neg hij,add_zero]
end
end MatchingB

namespace MatchingB
noncomputable section
open Module Matrix
variable {E : Type} [Field E] [CharZero E]
structure RootRep (E : Type) [Field E] where
  e : Node → Mat E
  f : Node → Mat E
  h : Node → Mat E
  hr : Relations e f h
  a : Vec E
  ha : a ≠ 0
  aw : wt (tr h) short a
  x : Vec E
  hx : x ≠ 0
  xw : wt h short x
  norm : a ⬝ᵥ x = 1
namespace RootRep
variable (A B : RootRep E)
def C := codes A.e A.a
theorem inj : Function.Injective A.C := code_inj A.hr A.ha A.aw
theorem start (s : List Node) : A.C A.x s = if s = [] then 1 else 0 := by
  cases s with
  | nil => exact A.norm
  | cons i s =>
    change readout A.e A.a s (op (A.e i) A.x) = 0
    rw [highest_annihilated A.hr A.hx A.xw,map_zero]
theorem e_eq {x y : Vec E} (hc : A.C x = B.C y) (i : Node) :
    A.C (op (A.e i) x) = B.C (op (B.e i) y) := funext fun s => congrFun hc (i::s)
theorem f_eq {x y : Vec E} (hc : A.C x = B.C y) (i : Node) :
    A.C (op (A.f i) x) = B.C (op (B.f i) y) := by
  funext s
  change readout A.e A.a s _ = readout B.e B.a s _
  induction s generalizing x y with
  | nil => rw [read_f0 A.hr A.ha A.aw,read_f0 B.hr B.ha B.aw]
  | cons j s ih =>
    rw [read_f A.hr A.aw,read_f B.hr B.aw,ih (e_eq A B hc j),
      show readout A.e A.a s x = readout B.e B.a s y from congrFun hc s]
theorem same_range : LinearMap.range A.C = LinearMap.range B.C := by
  suffices ∀ A B : RootRep E, LinearMap.range A.C ≤ LinearMap.range B.C from
    le_antisymm (this A B) (this B A)
  intro A B
  have hu : (LinearMap.range B.C).comap A.C = ⊤ := by
    apply cyclic A.hr
    · rintro i x ⟨y,hy⟩
      exact ⟨_,f_eq B A hy i⟩
    · exact ⟨A.x,A.hx,A.xw,B.x,funext fun s => (B.start s).trans (A.start s).symm⟩
  rintro _ ⟨x,rfl⟩
  exact (show x ∈ (LinearMap.range B.C).comap A.C by rw [hu];trivial)
theorem iso : ∃ g : Vec E ≃ₗ[E] Vec E, ∀ x, A.C x = B.C (g x) := by
  let a := LinearEquiv.ofInjective A.C A.inj
  let b := LinearEquiv.ofInjective B.C B.inj
  let t := LinearEquiv.ofEq _ _ (same_range A B)
  refine ⟨(a.trans t).trans b.symm,fun x => ?_⟩
  have he := congrArg Subtype.val (b.apply_symm_apply (t (a x)))
  exact he.symm
end RootRep
theorem normalized [IsAlgClosed E] {e f h : Node → Mat E} (hr : Relations e f h)
    (he : e ≠ 0) : ∃ A : RootRep E, A.e = e ∧ A.f = f ∧ A.h = h := by
  obtain ⟨a,ha,haw⟩ := dual_exists hr he
  obtain ⟨x,hx,hxw⟩ := (both hr he).1
  have hn : a ⬝ᵥ x ≠ 0 := by
    intro hn
    have h0 : codes e a x = 0 := by
      funext s
      cases s with
      | nil => exact hn
      | cons i s =>
        change readout e a s (op (e i) x) = 0
        rw [highest_annihilated hr hx hxw,map_zero]
    exact hx (code_inj hr ha haw (h0.trans (map_zero _).symm))
  let c := (a ⬝ᵥ x)⁻¹
  refine ⟨⟨e,f,h,hr,a,ha,haw,c • x,smul_ne_zero (inv_ne_zero hn) hx,?_,?_⟩,rfl,rfl,rfl⟩
  · intro i;rw [map_smul,hxw i,smul_comm]
  · rw [dotProduct_smul];exact inv_mul_cancel₀ hn
end
end MatchingB

namespace MatchingB
noncomputable section
open Module Matrix
variable {E : Type} [Field E] [CharZero E]
def Along (X Y : Mat E) (g : Vec E →ₗ[E] Vec E) := ∀ x, g (op X x) = op Y (g x)
theorem intertwine [IsAlgClosed E] {e f h e' f' h' : Node → Mat E}
    (hr : Relations e f h) (he : e ≠ 0) (hr' : Relations e' f' h') (he' : e' ≠ 0) :
    ∃ g : Vec E ≃ₗ[E] Vec E, ∀ i,
      Along (e i) (e' i) g ∧ Along (f i) (f' i) g ∧ Along (h i) (h' i) g := by
  obtain ⟨A,rfl,rfl,rfl⟩ := normalized hr he
  obtain ⟨B,rfl,rfl,rfl⟩ := normalized hr' he'
  obtain ⟨g,hg⟩ := A.iso B
  refine ⟨g,fun i => ⟨?_,?_,?_⟩⟩
  · intro x;exact B.inj ((hg _).symm.trans (A.e_eq B (hg x) i))
  · intro x;exact B.inj ((hg _).symm.trans (A.f_eq B (hg x) i))
  · intro x
    apply B.inj
    change B.C (g _) = B.C _
    rw [← hg]
    funext s
    change readout A.e A.a s _ = readout B.e B.a s _
    rw [read_h A.hr A.aw,read_h B.hr B.aw,
      show readout A.e A.a s x = readout B.e B.a s (g x) from congrFun (hg x) s];rfl
def Covariant (X : Mat E) (d : Vec E →ₗ[E] Pair → E) :=
  ∀ x, d (op X x) = (deriv X).toLin' (d x)
def Covectors (X : Mat E) (r : (Pair → E) →ₗ[E] Vec E) :=
  ∀ x, r ((deriv X).toLin' x) = op X (r x)
structure Split (e f h : Node → Mat E) (P : Big E) where
  d : Vec E →ₗ[E] Pair → E
  r : (Pair → E) →ₗ[E] Vec E
  rd : ∀ x, r (d x) = x
  dr : ∀ x, d (r x) = P.toLin' x
  de : ∀ i, Covariant (e i) d
  df : ∀ i, Covariant (f i) d
  dh : ∀ i, Covariant (h i) d
  re : ∀ i, Covectors (e i) r
  rf : ∀ i, Covectors (f i) r
  rh : ∀ i, Covectors (h i) r
theorem splitting [IsAlgClosed E] {e f h : Node → Mat E} {P : Big E}
    (hr : Relations e f h) (he : e ≠ 0) (hp : P*P = P) (hd : P.rank = 26)
    (hc : Compatible P e f) : Nonempty (Split e f h P) := by
  obtain ⟨L,R,rfl,hl⟩ := decompose hp hd
  obtain ⟨g,hg⟩ := intertwine hr he (cut_rel hr hc hl) (restricted_nonzero hr he hc hl)
  let d := L.toLin'.comp g.toLinearMap
  let r := g.symm.toLinearMap.comp R.toLin'
  have hd' (X : Mat E) (hx : Central (L*R) X) (h : Along X (cut L R X) g) :
      Covariant X d := by
    intro x
    change L.toLin' (g (op X x)) = (deriv X).toLin' (L.toLin' (g x))
    rw [show g (op X x) = _ from h x,op,← Matrix.toLin'_mul_apply,incl_comm hl hx,
      Matrix.toLin'_mul_apply];rfl
  have hr' (X : Mat E) (hx : Central (L*R) X) (h : Along X (cut L R X) g) :
      Covectors X r := by
    intro x
    change g.symm (R.toLin' ((deriv X).toLin' x)) = op X (g.symm (R.toLin' x))
    apply g.injective
    rw [g.apply_symm_apply,show g (op X (g.symm (R.toLin' x))) = op (cut L R X) (g (g.symm (R.toLin' x))) from h (g.symm (R.toLin' x)),
      g.apply_symm_apply,op,← Matrix.toLin'_mul_apply,← proj_comm hl hx,Matrix.toLin'_mul_apply]
  refine ⟨⟨d,r,?_,?_,fun i => hd' _ (hc i).1 (hg i).1,
    fun i => hd' _ (hc i).2 (hg i).2.1,fun i => hd' _ (centralH hr hc i) (hg i).2.2,
    fun i => hr' _ (hc i).1 (hg i).1,fun i => hr' _ (hc i).2 (hg i).2.1,
    fun i => hr' _ (centralH hr hc i) (hg i).2.2⟩⟩
  · intro x
    change g.symm (R.toLin' (L.toLin' (g x))) = x
    rw [← Matrix.toLin'_mul_apply,hl,Matrix.toLin'_one,LinearMap.id_apply,g.symm_apply_apply]
  · intro x
    change L.toLin' (g (g.symm (R.toLin' x))) = _
    rw [g.apply_symm_apply,Matrix.toLin'_mul_apply]
end
end MatchingB
