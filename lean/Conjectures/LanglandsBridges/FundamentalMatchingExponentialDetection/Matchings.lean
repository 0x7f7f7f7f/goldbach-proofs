import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Order.PiLex
import Mathlib.Order.Fin.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Sum

/- Jihao Liu, Global Langlands functoriality over function fields,
   liuxiv:2612.0205v1, Theorem 31.1.
   Matching coordinates, paired determinants and the exponential word estimate (pp. 1577–1578). -/

namespace MatchingB
noncomputable section
open scoped Classical
abbrev I := Fin 26
abbrev W (n t : ℕ) := Fin t × (Fin n → I)
abbrev S (n r : ℕ) := ((Fin r × Bool) ⊕ Fin (n-2*r)) ≃ Fin n
variable {E : Type} [Field E] {n r t : ℕ}
def A (P : Matrix (I × I) (I × I) E) (p : S n r) : Matrix (W n t) (W n t) E :=
  Matrix.of fun x y =>
    (if x.1 = y.1 ∧ ∀ j, x.2 (p (Sum.inr j)) = y.2 (p (Sum.inr j))
      then (1 : E) else 0) *
    ∏ i : Fin r,
      P (x.2 (p (Sum.inl (i,false))), x.2 (p (Sum.inl (i,true))))
        (y.2 (p (Sum.inl (i,false))), y.2 (p (Sum.inl (i,true))))
def D (P : Matrix (I × I) (I × I) E) (n r t : ℕ) :=
  Submodule.span E {v : W n t → E | ∃ (p : S n r) (w : W n t → E), v = (A P p).mulVec w}
theorem zero_pairs (P : Matrix (I × I) (I × I) E) : D P n 0 t = ⊤ := by
  let p : S n 0 := Fintype.equivOfCardEq (by simp)
  have ha : A (t := t) P p = 1 := by
    ext x y
    have he : (x.1 = y.1 ∧ ∀ j, x.2 (p (Sum.inr j)) = y.2 (p (Sum.inr j))) ↔ x = y := by
      refine ⟨fun h => Prod.ext h.1 (funext fun i => ?_), by rintro rfl; simp⟩
      obtain ⟨a,rfl⟩ := p.surjective i
      cases a with
      | inl q => exact Fin.elim0 q.1
      | inr j => exact h.2 j
    simp only [A, Matrix.of_apply, Finset.univ_eq_empty, Finset.prod_empty, mul_one,
      Matrix.one_apply, he]
  exact top_unique fun v _ => Submodule.subset_span ⟨p,v,by rw [ha,Matrix.one_mulVec]⟩

end
end MatchingB

namespace MatchingB
noncomputable section
open Finset
open scoped Classical
abbrev Word (n : ℕ) := Fin n → I
variable {n : ℕ}
def hits (s : Finset (Fin n)) (a : I) (x : Word n) := s.filter fun i => x i = a
theorem mgf (s : Finset (Fin n)) (a : I) (v : ℝ) :
    ∑ x : Word n, Real.exp (v*(hits s a x).card) =
    26^n * ((Real.exp v+25)/26)^s.card := by
  let w := fun i : Fin n => fun z : I => if i ∈ s ∧ z = a then Real.exp v else 1
  have he (x : Word n) : Real.exp (v*(hits s a x).card) = ∏ i, w i (x i) := by
    rw [mul_comm,Real.exp_nat_mul,hits,← Finset.prod_const,prod_filter,
      show s = univ.filter (fun i => i ∈ s) by simp,prod_filter]
    apply prod_congr rfl
    intro i _
    by_cases h : i ∈ s <;> simp [w,h]
  simp_rw [he]
  rw [← Fintype.prod_sum w]
  have hs (i : Fin n) : ∑ z, w i z = 26*(if i ∈ s then (Real.exp v + 25)/26 else 1) := by
    by_cases hi : i ∈ s
    · rw [← add_sum_erase _ _ (mem_univ a)]
      have hh : ∑ z ∈ univ.erase a, w i z = (25:ℝ) := by
        rw [sum_congr rfl (g := fun _ => (1:ℝ)) (fun z hz => if_neg
          (fun h => (mem_erase.mp hz).1 h.2)), sum_const,card_erase_of_mem (mem_univ _),
          card_univ,Fintype.card_fin]
        norm_num
      rw [hh];simp [w,hi];ring
    · simp [w,hi,I]
  simp_rw [hs]
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,← prod_filter]
  simp [div_pow]
def fails (δ : ℝ) (s : Finset (Fin n)) (a : I) :=
  univ.filter fun x : Word n => (hits s a x).card < ⌊(1-δ)*s.card/26⌋₊
theorem tail {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1) (s : Finset (Fin n)) (a : I) :
    ((fails δ s a).card:ℝ) ≤ (26:ℝ)^n * Real.exp (-(δ^2)*s.card/104) := by
  let v := -(δ/2)
  let B := Real.exp (v*((1-δ)*s.card/26))
  have hh : ((fails δ s a).card:ℝ) * B ≤ ∑ x : Word n, Real.exp (v*(hits s a x).card) := by
    rw [← nsmul_eq_mul,← sum_const]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (fails δ s a))
      (fun i _ _ => (Real.exp_pos _).le))
    refine sum_le_sum ?_
    intro x hx
    have hm := (mem_filter.mp hx).2
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonpos_left _ (show v ≤ 0 by unfold v;linarith)
    exact (Nat.cast_le.mpr hm.le).trans (Nat.floor_le (div_nonneg
      (mul_nonneg (sub_nonneg.mpr hd') (Nat.cast_nonneg _)) (by norm_num)))
  rw [mgf] at hh
  have hx := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le
    (show |v| ≤ 1 by rw [abs_le];unfold v;constructor <;> linarith))).2
  have h : (Real.exp v+25)/26 ≤ Real.exp ((v+v^2)/26) := by
    nlinarith [Real.add_one_le_exp ((v+v^2)/26)]
  apply le_of_mul_le_mul_right _ (show 0 < B from Real.exp_pos _)
  apply hh.trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (pow_le_pow_left₀ (by positivity) h s.card).trans_eq
  unfold B v
  rw [← Real.exp_nat_mul,← Real.exp_add]
  congr 1
  ring
end
end MatchingB

namespace MatchingB
noncomputable section
open Finset
open scoped Classical
variable {n B m h : ℕ}
def Enough (s : Fin B → Finset (Fin n)) (h : ℕ) (x : Word n) :=
  ∀ i a, h ≤ (hits (s i) a x).card
theorem bad_count {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1) (s : Fin B → Finset (Fin n))
    (hm : ∀ i, (s i).card = m) :
    (Fintype.card {x : Word n // ¬Enough s ⌊(1-δ)*m/26⌋₊ x} : ℝ) ≤
      (B:ℝ)*26 * ((26:ℝ)^n * Real.exp (-(δ^2)*m/104)) := by
  let f := fun p : Fin B × I => fails δ (s p.1) p.2
  have hs : univ.filter (fun x : Word n => ¬Enough s ⌊(1-δ)*m/26⌋₊ x) ⊆ univ.biUnion f := by
    intro x hx
    have ht := (mem_filter.mp hx).2
    unfold Enough at ht
    push Not at ht
    obtain ⟨i,a,hx⟩ := ht
    exact mem_biUnion.mpr ⟨(i,a),mem_univ _,mem_filter.mpr ⟨mem_univ _,by dsimp;rw [hm];exact hx⟩⟩
  rw [Fintype.card_subtype]
  apply le_trans (Nat.cast_le.mpr ((card_le_card hs).trans card_biUnion_le))
  rw [Nat.cast_sum]
  apply le_trans (sum_le_sum (fun p _ => tail hd hd' (s p.1) p.2))
  simp [hm,I]
def bin (hn : B*m ≤ n) (i : Fin B) : Finset (Fin n) :=
  univ.map ⟨fun j : Fin m => ⟨i.val*m+j.val,by
    have := (Nat.mul_le_mul_right m i.isLt).trans hn
    rw [Nat.succ_mul] at this
    omega⟩, by intro a b e; apply Fin.ext; simpa using congrArg Fin.val e⟩
theorem card_bin (hn : B*m ≤ n) (i : Fin B) : (bin hn i).card = m := by simp [bin]
theorem sorted (hn : B*m ≤ n) {i j : Fin B} (hij : i < j)
    {u v : Fin n} (hu : u ∈ bin hn i) (hv : v ∈ bin hn j) : u < v := by
  obtain ⟨a,_,rfl⟩ := mem_map.mp hu
  obtain ⟨b,_,rfl⟩ := mem_map.mp hv
  change i.val*m+a.val < j.val*m+b.val
  have := Nat.mul_le_mul_right m (show i.val+1 ≤ j.val from hij)
  rw [Nat.succ_mul] at this
  omega
abbrev Row (B h : ℕ) := Fin (B-25) × Fin h
def atBin (p : Row B h) (a : I) : Fin B := ⟨p.1.val + a.val, by unfold I at a;omega⟩
theorem lists (hn : B*m ≤ n) {x : Word n} (hx : Enough (bin hn) h x) :
    ∃ u : Row B h × I ↪ Fin n, (∀ p, StrictMono (fun a => u (p,a))) ∧
      ∀ p a, x (u (p,a)) = Fin.rev a := by
  have hex (i : Fin B) (a : I) : Nonempty (Fin h ↪ ↥(hits (bin hn i) a x)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hx i a)
  let e := fun i a => Classical.choice (hex i a)
  let f := fun (q : Row B h × I) => (e (atBin q.1 q.2) (Fin.rev q.2) q.1.2).val
  have hf (q : Row B h × I) : f q ∈ bin hn (atBin q.1 q.2) ∧ x (f q) = Fin.rev q.2 :=
    mem_filter.mp (e _ _ _).property
  have inj : Function.Injective f := by
    rintro ⟨⟨i,l⟩,a⟩ ⟨⟨j,k⟩,b⟩ eq
    have hab : a = b := Fin.rev_injective (by
      exact (hf ((i,l),a)).2.symm.trans ((congrArg x eq).trans (hf ((j,k),b)).2))
    subst b
    have hij : i = j := by
      rcases lt_trichotomy i j with lt|he|gt
      · exact False.elim ((sorted hn (by simpa [atBin] using lt)
          (hf ((i,l),a)).1 (hf ((j,k),a)).1).ne eq)
      · exact he
      · exact False.elim ((sorted hn (by simpa [atBin] using gt)
          (hf ((j,k),a)).1 (hf ((i,l),a)).1).ne eq.symm)
    subst j
    have hlk : l = k := (e (atBin (i,l) a) (Fin.rev a)).injective (Subtype.ext eq)
    rw [hlk]
  refine ⟨⟨f,inj⟩,?_,fun p a => (hf (p,a)).2⟩
  intro p a b hab
  exact sorted hn (by simpa [atBin] using hab) (hf (p,a)).1 (hf (p,b)).1
end
end MatchingB

namespace MatchingB
noncomputable section
open scoped Classical
variable {n B m h : ℕ}
theorem enough_pairs {ε : ℝ} (he : 0 < ε) (he' : ε < 1/2)
    (hb : 50 ≤ ε*B) (hm : 160 ≤ ε*m) (hn : B*m ≤ n) (hn' : n ≤ B*m+B)
    (hh : h = ⌊(1-ε/2)*m/26⌋₊) :
    (1/2-ε)*n ≤ (↑(((B-25)*h)/2) : ℝ)*26 := by
  have b25 : 25 ≤ B := by
    by_contra! hu
    have : (B:ℝ) < 25 := by exact_mod_cast hu
    nlinarith
  have m1 : (1:ℝ) ≤ m := by nlinarith
  have h1 : (1-ε/2)*m/26 < (h:ℝ)+1 := by rw [hh]; exact Nat.lt_floor_add_one _
  have h2 : ((B-25:ℕ):ℝ)*h ≤ ((↑(((B-25)*h)/2) : ℝ)*2+1) := by
    exact_mod_cast (show (B-25)*h ≤ (B-25)*h/2*2+1 by omega)
  rw [Nat.cast_sub b25] at h2
  norm_num at h2
  have nb : (n:ℝ) ≤ (B:ℝ)*m+B := by exact_mod_cast hn'
  have bn : (B:ℝ)*m ≤ n := by exact_mod_cast hn
  have bb : (25:ℝ) ≤ B := by exact_mod_cast b25
  have hb1 := mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg m)
  have hm1 := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg B)
  have bx := mul_le_mul_of_nonneg_left bn he.le
  have h3 := mul_le_mul_of_nonneg_left h1.le (sub_nonneg.mpr bb)
  have he0 := mul_nonneg he.le (Nat.cast_nonneg (α := ℝ) m)
  linarith only [hb1,hm1,bx,h3,h2,nb,bb,he0]
theorem constants {ε : ℝ} (he : 0 < ε) (he' : ε < 1/2) :
    ∃ (B N : ℕ) (c : ℝ), 0 < c ∧ ∀ n : ℕ, N ≤ n →
      let m := n/B
      let h := ⌊(1-ε/2)*m/26⌋₊
      (1/2-ε)*n ≤ (↑(((B-25)*h)/2) : ℝ)*26 ∧
      (B:ℝ)*26 * Real.exp (-((ε/2)^2)*m/104) ≤ Real.exp (-c*n) := by
  obtain ⟨B,hb⟩ := exists_nat_gt (50/ε)
  have hb' := (div_lt_iff₀ he).mp hb
  have bp : 0 < (B:ℝ) := by exact lt_trans (by positivity) hb
  have b : 0 < B := by exact_mod_cast bp
  let c := (ε/2)^2/(416*B)
  have hc : 0 < c := by unfold c;positivity
  obtain ⟨M,hm⟩ := exists_nat_gt (160/ε)
  obtain ⟨K,hk⟩ := exists_nat_gt ((B:ℝ)*26/c)
  refine ⟨B,max (B*(M+1)) K,c,hc,?_⟩
  intro n hn
  obtain ⟨hn,hk'⟩ := max_le_iff.mp hn
  let m := n/B
  have hmn : M+1 ≤ m := (Nat.le_div_iff_mul_le b).mpr (by rwa [Nat.mul_comm])
  have hn' : n ≤ B*m+B := by
    have := Nat.mod_add_div n B
    have := Nat.mod_lt n b
    unfold m
    omega
  constructor
  · apply enough_pairs he he' (by linarith) _ (Nat.mul_div_le n B) hn' rfl
    have : (M:ℝ) ≤ m := by exact_mod_cast (show M ≤ m by omega)
    linarith [(div_lt_iff₀ he).mp hm,mul_le_mul_of_nonneg_left this he.le]
  · have hl : (B:ℝ)*26 ≤ Real.exp (c*n) := by
      have : (K:ℝ) ≤ n := by exact_mod_cast hk'
      linarith [(div_lt_iff₀ hc).mp hk, Real.add_one_le_exp (c*n),
        mul_le_mul_of_nonneg_left this hc.le]
    apply (mul_le_mul_of_nonneg_right hl (Real.exp_pos _).le).trans
    rw [← Real.exp_add,Real.exp_le_exp]
    have hn2 : (n:ℝ) ≤ 2*B*m := by
      exact_mod_cast (show n ≤ 2*B*m by
        have := Nat.mul_le_mul_left B (show 1 ≤ m by omega)
        rw [Nat.mul_one] at this
        rw [mul_assoc];omega)
    have eq : c * (416*B) = (ε/2)^2 := div_mul_cancel₀ _ (by positivity)
    change c*n + -((ε/2)^2)*m/104 ≤ -c*n
    rw [← eq]
    linarith [mul_le_mul_of_nonneg_left hn2 hc.le]
end
end MatchingB

namespace MatchingB
noncomputable section
open Finset
open scoped Classical
variable {n B r t h : ℕ} {E : Type} [Field E]
def Leading (P : Matrix (I × I) (I × I) E) (r : ℕ) (i : Fin t) (x : Word n) :=
  ∃ v : D P n r t, v.val (i,x) = 1 ∧ ∀ j y, v.val (j,y) ≠ 0 → i = j ∧ toLex y ≤ toLex x
theorem independent (P : Matrix (I × I) (I × I) E) (Good : Word n → Prop)
    [DecidablePred Good] (hl : ∀ i : Fin t, ∀ x, Good x → Leading P r i x) :
    Fintype.card {x // Good x} * t ≤ Module.finrank E (D P n r t) := by
  let T := {x // Good x} × Fin t
  let v := fun u : T => (hl u.2 u.1.val u.1.property).choose
  let key := fun u : T => toLex u.1.val
  let point := fun u : T => (u.2,u.1.val)
  have hi : LinearIndependent E v := by
    rw [Fintype.linearIndependent_iff]
    intro f hf i
    by_contra h
    let S := univ.filter (fun u : T => f u ≠ 0)
    obtain ⟨u,hu,hmax⟩ := exists_max_image S key ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩
    have he := congrArg (fun v : D P n r t => v.val (point u)) hf
    simp only [Submodule.coe_sum,Submodule.coe_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
      Submodule.coe_zero,Pi.zero_apply] at he
    rw [sum_eq_single u] at he
    · have hd : (v u).val (point u) = 1 := (hl _ _ u.1.property).choose_spec.1
      rw [hd,mul_one] at he
      exact (mem_filter.mp hu).2 he
    · intro z _ hz
      by_cases hfz : f z = 0
      · rw [hfz,zero_mul]
      apply mul_eq_zero_of_right
      by_contra hn
      obtain ⟨hz1,hz2⟩ := (hl z.2 _ z.1.property).choose_spec.2 u.2 u.1.val hn
      exact hz (Prod.ext (Subtype.ext (toLex.injective
        (le_antisymm (hmax z (mem_filter.mpr ⟨mem_univ _,hfz⟩)) hz2))) hz1)
    · simp
  simpa [T] using hi.fintype_card_le_finrank
def Many (P : Matrix (I × I) (I × I) E) (n r t : ℕ) :=
  ∀ l : ℕ, r ≤ l*26 → ∀ u : Fin (2*l) × I ↪ Fin n,
    (∀ p, StrictMono (fun a => u (p,a))) →
    ∀ x : Word n, (∀ p a, x (u (p,a)) = Fin.rev a) → ∀ i : Fin t, Leading P r i x
theorem lower_bound {ε : ℝ} (he : 0 < ε) (he' : ε < 1/2) :
    ∃ (c : ℝ) (N : ℕ), 0 < c ∧ ∀ (E : Type) [Field E] (P : Matrix (I × I) (I × I) E)
      (n r t : ℕ), Many P n r t → N ≤ n → (r : ℝ) ≤ (1/2-ε)*n →
      (1-Real.exp (-c*n))*26^n*t ≤ (Module.finrank E (D P n r t):ℝ) := by
  obtain ⟨B,N,c,hc,hs⟩ := constants he he'
  refine ⟨c,N,hc,?_⟩
  intro E _ P n r t hm hn hr
  let m := n/B
  let h := ⌊(1-ε/2)*m/26⌋₊
  let l := ((B-25)*h)/2
  have hbm : B*m ≤ n := Nat.mul_div_le n B
  obtain ⟨h1,h2⟩ := hs n hn
  have hr' : r ≤ l*26 := by exact_mod_cast hr.trans h1
  have hl (i : Fin t) (x : Word n) (hx : Enough (bin hbm) h x) : Leading P r i x := by
    obtain ⟨u,hu,hu'⟩ := lists hbm hx
    have hemb : Nonempty (Fin (2*l) ↪ Row B h) := by
      apply Function.Embedding.nonempty_of_card_le
      simp [Row,l]
      omega
    let e := Classical.choice hemb
    exact hm l hr' ((e.prodMap (Function.Embedding.refl I)).trans u)
      (fun p => hu (e p)) x (fun p => hu' (e p)) i
  apply le_trans _ (Nat.cast_le.mpr (independent P _ hl))
  rw [Nat.cast_mul]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  let G := Enough (bin hbm) h
  have hcard : Fintype.card {x // G x} + Fintype.card {x // ¬G x} = 26^n := by
    rw [Fintype.card_subtype_compl, Nat.add_sub_of_le (Fintype.card_subtype_le _)]
    simp [Word,I,Fintype.card_fun]
  have hbad : (Fintype.card {x // ¬G x}:ℝ) ≤ Real.exp (-c*n)*26^n := by
    apply (bad_count (half_pos he) (by linarith) _ (card_bin hbm)).trans
    rw [← mul_assoc, mul_right_comm]
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
  have hd : (Fintype.card {x // G x}:ℝ) + Fintype.card {x // ¬G x} = 26^n := by exact_mod_cast hcard
  change _ ≤ (Fintype.card {x // G x}:ℝ)
  linarith
end
end MatchingB

namespace MatchingB
noncomputable section
open Finset
open scoped Classical
variable {n l r t : ℕ} {E : Type} [Field E]
abbrev Positions (n l : ℕ) := Fin (2*l) × I ↪ Fin n
abbrev Pairing (l : ℕ) := (Fin l × Bool) ≃ Fin (2*l)
def fixed (u : Positions n l) (i : Fin t) (x : Word n) (y : W n t) :=
  i = y.1 ∧ ∀ a, a ∉ Set.range u → x a = y.2 a
def minor (T : Matrix I I E) (u : Positions n l) (q : Pairing l) (x : Word n) (p : Fin l) :=
  T.submatrix (fun a => x (u (q (p,false),a))) (fun a => x (u (q (p,true),a)))
def vol (T : Matrix I I E) (u : Positions n l) (q : Pairing l) (i : Fin t) (x : Word n)
    (y : W n t) : E :=
  if fixed u i x y then ∏ p, (minor T u q y.2 p).det else 0
theorem vol_self {T : Matrix I I E} (ht : T.det ≠ 0) {u : Positions n l} (q : Pairing l)
    (i : Fin t) {x : Word n} (hx : ∀ p a, x (u (p,a)) = Fin.rev a) :
    vol T u q i x (i,x) ≠ 0 := by
  rw [vol,if_pos (by simp [fixed])]
  apply prod_ne_zero_iff.mpr
  intro p _
  have he : minor T u q x p = T.submatrix Fin.revPerm Fin.revPerm := by
    ext; simp [minor,hx]
  rw [he,Matrix.det_submatrix_equiv_self]
  exact ht
theorem vol_top {T : Matrix I I E} {u : Positions n l} {q : Pairing l}
    (hu : ∀ p, StrictMono (fun a => u (p,a))) {x : Word n}
    (hx : ∀ p a, x (u (p,a)) = Fin.rev a)
    {i j : Fin t} {y : Word n} (hv : vol T u q i x (j,y) ≠ 0) :
    i = j ∧ toLex y ≤ toLex x := by
  have hf : fixed u i x (j,y) := by by_contra h;exact hv (if_neg h)
  rw [vol,if_pos hf] at hv
  refine ⟨hf.1,?_⟩
  by_cases hxy : x = y
  · rw [hxy]
  let s := univ.filter (fun a => x a ≠ y a)
  have hs : s.Nonempty := by
    obtain ⟨a,ha⟩ := Function.ne_iff.mp hxy
    exact ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩⟩
  let k := s.min' hs
  have hk : x k ≠ y k := (mem_filter.mp (min'_mem s hs)).2
  have first (a : Fin n) (ha : a < k) : x a = y a := by
    by_contra h
    exact ha.not_ge (min'_le s a (mem_filter.mpr ⟨mem_univ _,h⟩))
  apply le_of_lt
  refine ⟨k,fun a h => (first a h).symm,?_⟩
  change y k < x k
  have hr : k ∈ Set.range u := by by_contra h;exact hk (hf.2 _ h)
  obtain ⟨⟨p,a⟩,ha⟩ := hr
  have hi : Function.Injective (fun b => y (u (p,b))) := by
    obtain ⟨⟨z,b⟩,rfl⟩ := q.surjective p
    have hd := prod_ne_zero_iff.mp hv z (mem_univ _)
    intro c d e
    by_contra h
    cases b
    · exact hd (Matrix.det_zero_of_row_eq h (by ext; simp [minor,show y (u (q (z,false),c)) =
        y (u (q (z,false),d)) from e]))
    · exact hd (Matrix.det_zero_of_column_eq h (by intro; simp [minor,show y (u (q (z,true),c)) =
        y (u (q (z,true),d)) from e]))
  apply lt_of_not_ge
  intro h
  let b := Fin.rev (y k)
  have hb : Fin.rev b = y k := Fin.rev_rev _
  have hba : b < a := by
    have hlt := lt_of_le_of_ne h hk
    have hkx : x k = Fin.rev a := by rw [← ha,hx]
    exact Fin.rev_lt_rev.mp (by rw [hb,← hkx]; exact hlt)
  have hbk : u (p,b) < k := ha ▸ hu p hba
  exact hba.ne (hi (show y (u (p,b)) = y (u (p,a)) by rw [← first _ hbk,hx,hb,ha]))
end
end MatchingB

namespace MatchingB
noncomputable section
open Finset
open scoped Classical
variable {n l r t : ℕ} {E : Type} [Field E]
def coords (p : S n r) (y : W n t) (i : Fin r) : I × I :=
  (y.2 (p (.inl (i,false))),y.2 (p (.inl (i,true))))
def same (p : S n r) (x y : W n t) :=
  x.1 = y.1 ∧ ∀ j, x.2 (p (.inr j)) = y.2 (p (.inr j))
theorem slice (p : S n r) (x : W n t) (F : (Fin r → I × I) → E) :
    ∑ y : W n t with same p x y, F (coords p y) = ∑ z, F z := by
  refine sum_bij (fun y _ => coords p y) (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro y hy z hz e
    have h := (mem_filter.mp hy).2
    have g := (mem_filter.mp hz).2
    refine Prod.ext (h.1.symm.trans g.1) (funext fun a => ?_)
    obtain ⟨a,rfl⟩ := p.surjective a
    rcases a with ⟨i,b⟩|j
    · cases b
      · exact congrArg Prod.fst (congrFun e i)
      · exact congrArg Prod.snd (congrFun e i)
    · exact (h.2 j).symm.trans (g.2 j)
  · intro z _
    let f : ((Fin r × Bool) ⊕ Fin (n-2*r)) → I :=
      Sum.elim (fun a => if a.2 then (z a.1).2 else (z a.1).1) (fun j => x.2 (p (.inr j)))
    refine ⟨(x.1,f ∘ p.symm),mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
    · simp [same,f]
    · funext i; simp [coords,f]
def state (T : Matrix I I E) (a : I × I) := T a.1 a.2
theorem project {T : Matrix I I E} {P : Matrix (I × I) (I × I) E}
    (ht : P.mulVec (state T) = state T) (p : S n r) (v : W n t → E)
    (hv : ∀ x, ∃ k : E, ∀ y, same p x y → v y = k * ∏ i, state T (coords p y i)) :
    v ∈ D P n r t := by
  refine Submodule.subset_span ⟨p,v,?_⟩
  funext x
  obtain ⟨k,hk⟩ := hv x
  let F := fun z : Fin r → I × I => k * ∏ i, P (coords p x i) (z i) * state T (z i)
  calc
    v x = k * ∏ i, state T (coords p x i) := hk x ⟨rfl, fun _ => rfl⟩
    _ = k * ∏ i, ∑ a, P (coords p x i) a * state T a := by
      exact congrArg (k * ·) (prod_congr rfl fun i _ => (congrFun ht _).symm)
    _ = ∑ z, F z := by rw [Fintype.prod_sum,mul_sum]
    _ = ∑ y with same p x y, F (coords p y) := (slice p x F).symm
    _ = (A P p).mulVec v x := by
      rw [sum_filter,Matrix.mulVec,dotProduct]
      apply sum_congr rfl
      intro y _
      by_cases h : same p x y
      · rw [if_pos h,hk y h]
        simp only [A,Matrix.of_apply,if_pos (show x.1 = y.1 ∧ _ from h),one_mul,F,
          prod_mul_distrib,coords]
        ring
      · unfold same at h
        simp [A,h,same]
theorem extend (hn : 2*r ≤ n) (a : Fin r × Bool ↪ Fin n) :
    ∃ p : S n r, ∀ z, p (.inl z) = a z := by
  let f : ((Fin r × Bool) ⊕ Fin (n-2*r)) → Fin n :=
    Sum.elim a (fun i => Fin.castLE (Nat.sub_le _ _) i)
  let s := univ.image (Sum.inl : (Fin r × Bool) → ((Fin r × Bool) ⊕ Fin (n-2*r)))
  have hi : Set.InjOn f s := by
    intro x hx y hy e
    obtain ⟨x,_,rfl⟩ := mem_image.mp hx
    obtain ⟨y,_,rfl⟩ := mem_image.mp hy
    exact congrArg Sum.inl (a.injective e)
  have hc : Fintype.card ((Fin r × Bool) ⊕ Fin (n-2*r)) = (univ : Finset (Fin n)).card := by
    simp;omega
  obtain ⟨g,hg⟩ := Finset.exists_equiv_extend_of_card_eq hc (subset_univ _) hi
  exact ⟨g.trans ⟨Subtype.val,fun z => ⟨z,mem_univ _⟩,fun _ => rfl,fun _ => rfl⟩,fun z => hg _ (mem_image.mpr ⟨z,mem_univ _,rfl⟩)⟩
end
end MatchingB

namespace MatchingB
noncomputable section
open Finset
open scoped Classical
variable {n l r t : ℕ} {E : Type} [Field E]
theorem free {p : S n r} {x y : W n t} (h : same p x y) {k : Fin n}
    (hk : ∀ z, p (.inl z) ≠ k) : x.2 k = y.2 k := by
  obtain ⟨a,rfl⟩ := p.surjective k
  cases a with
  | inl z => exact (hk z rfl).elim
  | inr z => exact h.2 z
theorem drop_pairs {T : Matrix I I E} {P : Matrix (I × I) (I × I) E}
    (ht : P.mulVec (state T) = state T) (hn : 2*r ≤ n) (hr : r ≤ l*26)
    (u : Positions n l) (i : Fin t) (w : Word n)
    (b : (Fin l × I) × Bool ↪ Fin n) (hb : ∀ j, b j ∈ Set.range u) :
    (fun y : W n t => if fixed u i w y then
      ∏ j : Fin l × I, T (y.2 (b (j,false))) (y.2 (b (j,true))) else 0) ∈ D P n r t := by
  have hne : Nonempty (Fin r ↪ Fin l × I) :=
    Function.Embedding.nonempty_of_card_le (by simpa [I] using hr)
  let a := Classical.choice hne
  obtain ⟨p,hp⟩ := extend hn ((a.prodMap (Function.Embedding.refl Bool)).trans b)
  change ∀ z, p (.inl z) = b (a z.1,z.2) at hp
  apply project ht p
  intro x
  let s := univ.map a
  let f := fun (y : W n t) (j : Fin l × I) => T (y.2 (b (j,false))) (y.2 (b (j,true)))
  refine ⟨if fixed u i w x then ∏ j ∈ sᶜ, f x j else 0,?_⟩
  intro y h
  have hf : fixed u i w x ↔ fixed u i w y := by
    have he (k : Fin n) (hk : k ∉ Set.range u) : x.2 k = y.2 k :=
      free h fun z hz => hk (by rw [← hz,hp];apply hb)
    unfold fixed
    rw [h.1]
    exact and_congr_right fun _ => forall_congr' fun k =>
      forall_congr' fun hk => by rw [he k hk]
  rw [← hf]
  split
  · change (∏ j, f y j) = _
    rw [← prod_mul_prod_compl s,mul_comm]
    congr 1
    · refine prod_congr rfl ?_
      intro j hj
      have he (c : Bool) : x.2 (b (j,c)) = y.2 (b (j,c)) := by
        apply free h
        intro z hz
        rw [hp] at hz
        exact (mem_compl.mp hj) (mem_map.mpr ⟨z.1,mem_univ _,congrArg Prod.fst (b.injective hz)⟩)
      simp only [f,he]
    · rw [show s = univ.map a from rfl,prod_map]
      simp only [coords,hp,state,f]
  · rw [zero_mul]
end
end MatchingB

namespace MatchingB
noncomputable section
open Finset Equiv
open scoped Classical
variable {n l r t : ℕ} {E : Type} [Field E]
def indexOf (q : Pairing l) (σ : Fin l → Perm I) : (Fin l × I) × Bool ↪ Fin (2*l) × I where
  toFun z := (q (z.1.1,z.2), if z.2 then z.1.2 else σ z.1.1 z.1.2)
  inj' := by
    rintro ⟨⟨i,a⟩,b⟩ ⟨⟨j,c⟩,d⟩ e
    simp only [Prod.mk.injEq,q.injective.eq_iff] at e
    obtain ⟨⟨rfl,rfl⟩,e⟩ := e
    cases b <;> simp_all
theorem vol_mem {T : Matrix I I E} {P : Matrix (I × I) (I × I) E}
    (ht : P.mulVec (state T) = state T) (hn : 2*r ≤ n) (hr : r ≤ l*26)
    (u : Positions n l) (q : Pairing l) (i : Fin t) (w : Word n) :
    vol T u q i w ∈ D P n r t := by
  let b := fun σ => (indexOf q σ).trans u
  let v := fun (σ : Fin l → Perm I) (y : W n t) => if fixed u i w y then
      ∏ j : Fin l × I, T (y.2 (b σ (j,false))) (y.2 (b σ (j,true))) else 0
  let c := fun (σ : Fin l → Perm I) => ∏ p, (((Perm.sign (σ p) : ℤˣ) : ℤ) : E)
  have e : vol T u q i w = ∑ σ, c σ • v σ := by
    funext y
    simp only [Finset.sum_apply]
    by_cases h : fixed u i w y
    · simp only [vol,if_pos h,v,Pi.smul_apply,smul_eq_mul]
      simp_rw [Matrix.det_apply']
      rw [Fintype.prod_sum]
      refine sum_congr rfl ?_
      intro σ _
      rw [prod_mul_distrib,Fintype.prod_prod_type]
      simp [c,minor,b,indexOf];left;rfl
    · simp [vol,h,v]
  rw [e]
  apply Submodule.sum_mem
  intro σ _
  exact Submodule.smul_mem _ _ (drop_pairs ht hn hr u i w (b σ) (fun j => ⟨_,rfl⟩))
theorem many_of_nonsingular {T : Matrix I I E} {P : Matrix (I × I) (I × I) E}
    (ht : P.mulVec (state T) = state T) (hd : T.det ≠ 0) (hn : 2*r ≤ n) :
    Many P n r t := by
  intro l hr u hu x hx i
  let q : Pairing l := Fintype.equivOfCardEq (by simp [mul_comm])
  let k := vol T u q i x (i,x)
  have hk : k ≠ 0 := vol_self hd q i hx
  refine ⟨⟨k⁻¹ • vol T u q i x,Submodule.smul_mem _ _ (vol_mem ht hn hr u q i x)⟩,?_,?_⟩
  · exact inv_mul_cancel₀ hk
  · intro j y h
    apply vol_top (T := T) (q := q) hu hx
    intro he
    apply h
    change k⁻¹ * vol T u q i x (j,y) = 0
    rw [he,mul_zero]
end
end MatchingB
