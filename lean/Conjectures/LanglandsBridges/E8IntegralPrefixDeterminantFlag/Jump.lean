import Conjectures.LanglandsBridges.E8IntegralPrefixDeterminantFlag.Pole
import Conjectures.LanglandsBridges.E8IntegralPrefixDeterminantFlag.Integral

noncomputable section
open scoped Classical
namespace Flag8.Lab
open EIC Matrix
variable {k : Type} [Field k] {l : Lab} {lam τ u d d' : L} {p q N : Mat (F k)}

theorem forced_mark (h : Bounded τ lam)
    (hp : l.Arc p) (hq : l.Arc q) (hn : l.Neg N)
    (e : l.T u * N = p * l.T lam * q)
    (hz : ∀ a, a = -θ ∨ a = -η → lam 7 + ip (l.root (l.j a)) u = 0) : m lam 7 = 0 := by
  by_contra he
  have hm : 0 < m lam 7 := lt_of_le_of_ne (h 7).1 (Ne.symm he)
  have ht := lower (outside hn)
  have hθ := l.scaled_rank h hm hp hq e (l.j (-θ)) (l.j (-θ))
  have hη := l.scaled_rank h hm hp hq e (l.j (-η)) (l.j (-η))
  have hθη := l.scaled_rank h hm hp hq e (l.j (-η)) (l.j (-θ))
  have he' : l.j (-η) ≠ l.j (-θ) := by
    rw [Ne,l.eq_j_iff (rt_neg θ_rt),l.root_j (rt_neg η_rt)]
    decide +kernel
  have h₀ : N (l.j (-η)) (l.j (-θ)) = 0 := by
    rw [ht.eq _ _ (Or.inl (by rw [l.root_j (rt_neg θ_rt),l.root_j (rt_neg η_rt)];
                               decide +kernel)),Matrix.one_apply,ite_eq_right he']
  rw [hz _ (.inl rfl),mul_zero,mono_zero,ht.diag (by decide),one_mul,
    HahnSeries.coeff_one,ite_eq_left rfl] at hθ
  rw [hz _ (.inr rfl),mul_zero,mono_zero,ht.diag (by decide),one_mul,
    HahnSeries.coeff_one,ite_eq_left rfl] at hη
  rw [h₀,mul_zero,HahnSeries.coeff_zero] at hθη
  rcases mul_eq_zero.mp hθη.symm with h'|h'
  · rw [h',zero_mul] at hη
    exact one_ne_zero hη
  · rw [h',mul_zero] at hθ
    exact one_ne_zero hθ

theorem jump [CharP (F k) 3] (ht : Edge τ) (h : Bounded τ lam)
    (hp : l.Arc p) (hq : l.Arc q) (hn : l.Neg N)
    (e : l.T u * N = p * l.T lam * q) :
    u 6 ≤ τ 6 ∧ (u 6 = τ 6 → lam = τ ∧ u 7 = τ 7 ∧ l.Arc N) := by
  have hd (j : J) : 0 ≤ lam 7 + ip (l.root j) u := by
    have hh := l.scaled_pole h hp hq e j j
    rw [(lower (outside hn)).diag (by decide),mul_one,mono_reg] at hh
    omega
  have h₁ := hd (l.j (-θ))
  have h₂ := hd (l.j (-η))
  rw [l.root_j (rt_neg θ_rt),ip_neg_left,θ_ip] at h₁
  rw [l.root_j (rt_neg η_rt),ip_neg_left,η_ip] at h₂
  have h₃ := (h 7).2
  have h₄ := edge_pair ht
  refine ⟨by omega,?_⟩
  intro he
  have hz (a : L) (ha : a = -θ ∨ a = -η) : lam 7 + ip (l.root (l.j a)) u = 0 := by
    rcases ha with rfl | rfl
    · rw [l.root_j (rt_neg θ_rt),ip_neg_left,θ_ip]; omega
    · rw [l.root_j (rt_neg η_rt),ip_neg_left,η_ip]; omega
  refine ⟨exact_step ht h (by omega) (forced_mark h hp hq hn e hz),by omega,arc_of_test hn ?_⟩
  intro a ha j
  have hi := l.scaled_pole h hp hq e (l.j a) j
  rw [hz a ha,mul_zero,mono_zero,one_mul] at hi
  exact hi

theorem N_move_right (hn : l.Neg N) (d : L) :
    ∃ X, l.Neg X ∧ N * l.T d = l.T d * X := by
  obtain ⟨X,hX,e⟩ := neg_T hn (-d)
  refine ⟨X,hX,?_⟩
  calc
    _ = l.T d * (l.T (-d) * N) * l.T d := by
      rw [← mul_assoc,l.TT,add_neg_cancel,l.T_zero,one_mul]
    _ = _ := by rw [e,mul_assoc,mul_assoc,l.TT,neg_add_cancel,l.T_zero,mul_one]

theorem compare {n n' p' a b : Mat (F k)}
    (hn : l.Neg n) (hn' : l.Neg n') (hp' : l.Arc p')
    (e : n * l.T d * p * (a * l.T lam * b) = n' * l.T d' * p') :
    ∃ N Q, l.Neg N ∧ l.Arc Q ∧
      l.T (d'-d) * N = (p*a) * l.T lam * (b*Q) ∧
      p * (a * l.T lam * b) = l.T (d'-d) * (N*p') := by
  obtain ⟨r,hr,er⟩ := neg_back hn
  obtain ⟨Q,hQ,eq⟩ := arc_back hp'
  obtain ⟨N,hN,hx⟩ := N_move_right (hr.mul hn') d'
  have he : p * (a * l.T lam * b) = l.T (d'-d) * (N*p') := by
    have hv := congrArg (fun z : Mat (F k) => l.T (-d) * (r*z)) e
    rw [← mul_assoc r,← mul_assoc r,← mul_assoc r,mul_eq_one_comm.mp er,one_mul,
      ← mul_assoc (l.T (-d)),← mul_assoc (l.T (-d)),l.TT,neg_add_cancel,l.T_zero,
      one_mul,← mul_assoc r,← mul_assoc r,hx,← mul_assoc (l.T (-d)),← mul_assoc (l.T (-d)),
      l.TT,show -d+d' = d'-d by abel,mul_assoc (l.T (d'-d)) N p'] at hv
    exact hv
  refine ⟨N,Q,hN,hQ,?_,he⟩
  have hf := congrArg (fun z : Mat (F k) => z*Q) he
  simp only [mul_assoc,eq,mul_one] at hf
  simp only [mul_assoc]
  exact hf.symm

end Flag8.Lab
