import Conjectures.LanglandsBridges.AdjointQuadraticInvariantAsymptotics.Trace

noncomputable section
open scoped Classical
open ACG EIC Matrix
namespace AQ

theorem sum_empty (g : List Letter → ℂ) : ∑ w : NormWord 0, g w.val = g [] := by
  let e : NormWord 0 := ⟨[],rfl,List.isChain_nil⟩
  rw [Finset.sum_eq_single_of_mem e (Finset.mem_univ _)]
  · intro w _ hw
    exact (hw (Subtype.ext (List.length_eq_zero_iff.mp w.property.1))).elim

theorem H_zero (t : Ang) : H t 0 = 1 := by
  rw [H,sum_empty (fun w => psi t (weight w)),weight_nil,psi_zero]

theorem sum_next (g : List Letter → ℂ) (n : ℕ) :
    ∑ w : NormWord (n+1), g w.val = ∑ i : Letter, ∑ w : NormWord n,
      if normal Std (i::w.val) then g (i::w.val) else 0 := by
  let G := fun x : Letter × NormWord n =>
    if normal Std (x.1 :: x.2.val) then g (x.1 :: x.2.val) else 0
  rw [← Fintype.sum_prod_type G]
  unfold G
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun x hx =>
    (⟨x.1 :: x.2.val, by rw [List.length_cons,x.2.property.1],
      (Finset.mem_filter.mp hx).2⟩ : NormWord (n+1))) (fun _ _ => Finset.mem_univ _)
    ?_ ?_ (fun _ _ => rfl)
  · intro x _ y _ h
    have h' : x.1 :: x.2.val = y.1 :: y.2.val := congrArg Subtype.val h
    exact Prod.ext (List.cons.inj h').1 (Subtype.ext (List.cons.inj h').2)
  · rintro ⟨_ | ⟨i,w⟩,h⟩ _
    · simp at h
    · have hw : w.length = n := Nat.succ.inj h.1
      let v : NormWord n := ⟨w,hw,List.IsChain.tail h.2⟩
      exact ⟨(i,v),Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.2⟩,rfl⟩

def allM (t : Ang) : Matrix Letter Letter ℂ :=
  Matrix.of fun i j => if Std i j then 0 else psi t (wtL j)

def compM (t : Ang) : Matrix Letter Letter ℂ :=
  Matrix.of fun i j => if Std i j then -psi t (wtL j) else 0

def rowM (t : Ang) : Matrix Letter Letter ℂ :=
  Matrix.of fun _ j => psi t (wtL j)

theorem rank_one (t : Ang) : allM t - compM t = rowM t := by
  ext i j
  simp only [Matrix.sub_apply,allM,compM,rowM,Matrix.of_apply]
  split <;> simp

def after (t : Ang) (n : ℕ) (i : Letter) : ℂ :=
  ∑ w : NormWord n, if normal Std (i::w.val) then psi t (weight w.val) else 0

theorem H_succ (t : Ang) (n : ℕ) :
    H t (n+1) = ∑ i : Letter, psi t (wtL i) * after t n i := by
  rw [H,sum_next (fun w => psi t (weight w))]
  simp only [weight_cons,psi_add,after,Finset.mul_sum,mul_ite,mul_zero]

theorem after_next (t : Ang) (n : ℕ) :
    after t (n+1) = allM t *ᵥ after t n := by
  funext i
  rw [after,sum_next (fun w => if normal Std (i::w) then psi t (weight w) else 0)]
  change _ = ∑ j, allM t i j * after t n j
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [after, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [normal,List.isChain_cons_cons,weight_cons,psi_add,allM,Matrix.of_apply]
  by_cases h : Std i j <;> by_cases hh : List.IsChain (fun a b => ¬ Std a b) (j :: w.val) <;> simp [h,hh]

theorem after_pow (t : Ang) (n : ℕ) (i : Letter) :
    after t n i = ∑ j, (allM t ^ n) i j := by
  induction n generalizing i with
  | zero =>
    rw [after, sum_empty (fun w => if normal Std (i::w) then psi t (weight w) else 0)]
    simp [normal,weight_nil,psi_zero,Matrix.one_apply]
  | succ n ih =>
    rw [after_next,pow_succ']
    change ∑ j, allM t i j * after t n j = _
    simp_rw [ih,Finset.mul_sum,Matrix.mul_apply]
    exact Finset.sum_comm

theorem H_trace (t : Ang) (n : ℕ) :
    H t (n+1) = Matrix.trace (rowM t * allM t^n) := by
  rw [H_succ,Matrix.trace]
  simp only [after_pow,Finset.mul_sum,Matrix.diag_apply,Matrix.mul_apply,rowM,Matrix.of_apply]
  exact Finset.sum_comm

theorem rowM_mul (t : Ang) (n : ℕ) :
    rowM t * allM t ^ n * rowM t = H t (n+1) • rowM t := by
  ext i j
  rw [Matrix.smul_apply,smul_eq_mul,H_trace,Matrix.trace,Finset.sum_mul,Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ => rfl

end AQ
