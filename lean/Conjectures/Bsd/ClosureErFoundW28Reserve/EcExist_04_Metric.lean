import Conjectures.Bsd.ClosureErFoundW28Reserve.EcExist_03_Rational

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

namespace Conjectures.Bsd.ClosureErArithmeticRoot.EcExistLocal.OAI.NumberTheory.RankCircuits.EC.Aut
end Conjectures.Bsd.ClosureErArithmeticRoot.EcExistLocal.OAI.NumberTheory.RankCircuits.EC.Aut
namespace Conjectures.Bsd.ClosureErArithmeticRoot.EcExistLocal.OAI.NumberTheory.RankCircuits.EC.Curve
end Conjectures.Bsd.ClosureErArithmeticRoot.EcExistLocal.OAI.NumberTheory.RankCircuits.EC.Curve
namespace Conjectures.Bsd.ClosureErArithmeticRoot.EcExistLocal.OAI.NumberTheory.RankCircuits.EC.Steps
end Conjectures.Bsd.ClosureErArithmeticRoot.EcExistLocal.OAI.NumberTheory.RankCircuits.EC.Steps
namespace Conjectures.Bsd.ClosureErArithmeticRoot.EcExistLocal.OAI.NumberTheory.Transcendence.MixedTate.Elliptic
end Conjectures.Bsd.ClosureErArithmeticRoot.EcExistLocal.OAI.NumberTheory.Transcendence.MixedTate.Elliptic

section
namespace Conjectures.Bsd.ClosureErArithmeticRoot.EcExistLocal
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.EC
open Curve Polynomial
namespace Curve
variable {a b : ℤ} {F G : Type*} [Field F] [AddCommGroup G] (E : Curve a b F G) {L U V D : F[X]}
lemma rank_one (mon : L.Monic) (e : L*D = U*V) :
    ∃ A B Y T : F[X], A.Monic ∧ Y.Monic ∧ L=A*Y ∧ U=A*T ∧ V=B*Y ∧ D=B*T := by
  classical
  obtain ⟨x,y,h,g,k⟩ := DecompositionMonoid.primal L (show L ∣ U*V from ⟨_,e.symm⟩)
  have kk : x*y ≠ 0 := k ▸ mon.ne_zero
  obtain ⟨T,t⟩ := normalize_dvd_iff.mpr h
  obtain ⟨B,s⟩ := normalize_dvd_iff.mpr g
  have l : L = normalize x * normalize y := by
    rw [←normalize_mul,←k,mon.normalize_eq_self]
  refine ⟨_,B,_,T,monic_normalize (left_ne_zero_of_mul kk),
    monic_normalize (right_ne_zero_of_mul kk),l,t,s.trans (mul_comm ..),?_⟩
  apply mul_left_cancel₀ mon.ne_zero
  rw [e,l,s,t]; ring
lemma rank_tensor [IsAlgClosed F] {f g : G → G} {d}
    (l : Head L d 1) (u : Head U d 0) (v : Head V d 0)
    (ev : ∀ P, P ≠ 0 → E.Tensor (f P) (g P) (L.eval (E.x P)) (U.eval (E.x P))
      (V.eval (E.x P)) (D.eval (E.x P))) :
    ∃ i j A B Y T, E.Represents f A B i ∧ E.Represents g Y T j ∧
      i+j = d ∧ B*T = D := by
  have det : L*D = U*V := E.poly_ext fun P p => by simpa using (ev P p).det
  obtain ⟨A,B,Y,T,ma,my,rfl,rfl,rfl,rfl⟩ := rank_one l.monic det
  simp only [eval_mul] at ev
  have ha := Head.of_monic ma
  have hy := Head.of_monic my
  have dd := l.natDegree one_ne_zero
  rw [natDegree_mul ma.ne_zero my.ne_zero] at dd
  subst d
  rw [mul_comm,add_comm] at u
  exact ⟨_,_,_,_,_,_,⟨ha,v.cancel hy,fun p => (ev _ p).left⟩,
    ⟨hy,u.cancel ha,fun p => (ev _ p).right⟩,rfl,rfl⟩
end Curve
namespace Model.Good
variable {E : Model} {p : Nat.Primes} (h : E.Good p)
lemma frob_represents : h.fiber.Represents h.frob (X^p.val) 1 p.val where
  num := by simpa using (Head.var (F := RF p)).pow p.val
  den := .of_lt (by simpa using p.prop.pos)
  eval {P} hp := by
    simpa [h.frob_x] using Lift.aff h.fiber ((h.frob_zero P).not.mpr hp)
lemma frob_degree : h.fiber.HasDegree h.frob p.val :=
  ⟨map_zero _,_,_,_,rfl,h.frob_represents⟩
lemma ordinate : ∃ W : (RF p)[X], Head W (2*(1+p.val)) 0 ∧ ∀ P, P ≠ 0 →
    W.eval (h.fiber.x P) = 2*h.fiber.y P * h.fiber.y (h.frob P) := by
  obtain ⟨k,hk⟩ := p.prop.odd_of_ne_two (by have := h.1; omega)
  let A : (RF p)[X] := X^3 + C (E.a : RF p)*X + C (E.b : RF p)
  have ad : A.natDegree ≤ 3 := by unfold A; compute_degree!
  have small : (A^(k+1)).natDegree < 2*(1+p.val) :=
    lt_of_le_of_lt (natDegree_pow_le.trans (Nat.mul_le_mul_left _ ad)) (by omega)
  refine ⟨C 2 * A^(k+1), ?_, fun P hp => ?_⟩
  · exact (show Head (C 2 * A^(k+1)) (2*(1+p.val)) 0 by
      simpa using (Head.of_lt small).scale 2)
  · have on : A.eval (h.fiber.x P) = h.fiber.y P^2 := by rw [h.fiber.on hp]; simp [A]
    rw [eval_mul,eval_C,eval_pow,on,←pow_mul,frob_y,
      show 2*(k+1) = 1+p.val by omega,pow_add,pow_one,mul_assoc]
lemma start :
    ∃ i j A B Y T, h.fiber.Represents (fun P => P+h.frob P) A B i ∧
      h.fiber.Represents (fun P => P-h.frob P) Y T j ∧
      i+j = 2*(1+p.val) ∧ B*T = (X-X^p.val)^2 := by
  obtain ⟨W,hw,we⟩ := h.ordinate
  have den : Head (1:(RF p)[X]) 1 0 := .of_lt (by simp)
  have m := kmid_head E.a E.b Head.var den h.frob_represents.num h.frob_represents.den
  have u := m.sub hw
  rw [sub_zero] at u
  have v := m.add hw
  rw [add_zero] at v
  apply h.fiber.rank_tensor (kxx_head E.a E.b Head.var den
    h.frob_represents.num h.frob_represents.den) u v
  intro P hp
  simpa [eval_kxx,eval_kmid,we P hp,frob_x,kss] using
    h.fiber.k_tensor hp ((h.frob_zero P).not.mpr hp)
end Model.Good
end OAI.NumberTheory.RankCircuits.EC
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.EC.Model.Good
open Curve Polynomial
variable {E : Model} {p : Nat.Primes} (h : E.Good p)
lemma fixed_set :
    ∃ S : Finset (E.Fiber p), S.card = E.count p ∧ ∀ P, P ∈ S ↔ h.frob P = P := by
  have := h.small.finite
  let := Fintype.ofFinite (E.Small p)
  exact ⟨Finset.univ.map (⟨h.smallMap,h.smallMap_injective⟩ : E.Small p ↪ E.Fiber p),
    by simp [count,Nat.card_eq_fintype_card],
    fun P => by simp [h.smallMap_range]⟩
lemma diff_sq_degree :
    ((X-X^p.val)^2 : (RF p)[X]).natDegree = 2*p.val := by
  rw [natDegree_pow,natDegree_sub_eq_right_of_natDegree_lt,natDegree_X_pow]
  simpa using p.prop.one_lt
lemma diff_sq_ne : ((X-X^p.val)^2 : (RF p)[X]) ≠ 0 := by
  intro e
  have := diff_sq_degree (p := p)
  rw [e,natDegree_zero] at this
  have := p.prop.pos
  omega
lemma diff_sq_mult {x : RF p} (hx : x^p.val = x) :
    rootMultiplicity x ((X-X^p.val)^2) = 2 := by
  have sep : (X-X^p.val : (RF p)[X]).Separable := by
    unfold Separable
    simp [derivative_X_pow]
    exact ⟨0,1,by simp⟩
  have m := rootMultiplicity_le_one_of_separable sep x
  have pos : 0 < rootMultiplicity x (X-X^p.val) :=
    (rootMultiplicity_pos sep.ne_zero).mpr (by simp [IsRoot,hx])
  rw [sq,rootMultiplicity_mul (mul_ne_zero sep.ne_zero sep.ne_zero)]
  omega
lemma start_degree :
    h.fiber.HasDegree (fun P => P-h.frob P) (E.count p) := by
  classical
  obtain ⟨i,j,A,B,Y,T,r,s,d,e⟩ := h.start
  have ne : B*T ≠ 0 := by rw [e]; exact diff_sq_ne
  have nb := left_ne_zero_of_mul ne
  have nt := right_ne_zero_of_mul ne
  have td : T.natDegree + 1 = j := by
    have := diff_sq_degree (p := p)
    rw [←e,natDegree_mul nb nt] at this
    have := r.den.lt nb
    have := s.den.lt nt
    omega
  obtain ⟨S,c,mem⟩ := h.fixed_set
  have roots : T.roots = (S.erase 0).val.map h.fiber.x := by
    apply Multiset.ext.mpr
    intro x
    obtain ⟨P,hp,rfl⟩ := h.fiber.exists_x x
    rw [count_roots,Multiset.count_map,←Finset.filter_val,←Finset.card_def]
    let H := {Q ∈ S.erase 0 | h.fiber.x P = h.fiber.x Q}
    change rootMultiplicity _ T = H.card
    have pos : 0 < rootMultiplicity (h.fiber.x P) T ↔ h.frob P = P := by
      rw [rootMultiplicity_pos nt,IsRoot,(s.eval hp).zero,sub_eq_zero,eq_comm]
    have hm Q : Q ∈ H ↔ h.frob P = P ∧ (Q=P ∨ Q= -P) := by
      unfold H
      rw [ Finset.mem_filter, Finset.mem_erase, mem]

      constructor
      · rintro ⟨⟨q,f⟩,x⟩
        have z := (h.fiber.x_eq_iff q hp).mp x.symm
        refine ⟨?_,z⟩
        rcases z with rfl|rfl <;> simpa using f
      · rintro ⟨f,rfl|rfl⟩ <;> simp [hp,f]
    rcases ne_or_eq (h.frob P) P with n|fix
    · rw [show H = ∅ by ext; simp [hm,n],Finset.card_empty]
      exact Nat.eq_zero_of_not_pos (mt pos.mp n)
    have mt := pos.mpr fix
    have mb : 0 < rootMultiplicity (h.fiber.x P) B ↔ P = -P := by
      rw [rootMultiplicity_pos nb,IsRoot,(r.eval hp).zero,fix,eq_neg_iff_add_eq_zero]
    have sum := diff_sq_mult ((h.frob_fixed P).mp fix).1
    rw [←e,rootMultiplicity_mul ne] at sum
    rw [show H = {P,-P} by ext; simp [hm,fix]]
    rcases eq_or_ne P (-P) with z|z
    · have := mb.mpr z
      rw [←z]; simp; omega
    · have := mb.not.mpr z
      rw [Finset.card_pair z]; omega
  have deg : j = E.count p := by
    rw [←td,(IsAlgClosed.splits T).natDegree_eq_card_roots,roots, Multiset.card_map,
      ← Finset.card_def, Finset.card_erase_add_one ((mem 0).mpr (map_zero _)),c]
  exact ⟨by simp,_,_,_,by rw [deg],s⟩
end OAI.NumberTheory.RankCircuits.EC.Model.Good
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.EC
open Curve
namespace Curve.HasDegree
variable {a b : ℤ} {F G : Type*} [Field F] [AddCommGroup G] {E : Curve a b F G} {f g : G → G} {i j k : ℤ}
lemma congr (h : E.HasDegree f i) (eq : ∀ P, f P = g P) (d : i = j) : E.HasDegree g j :=
  (funext eq) ▸ (d ▸ h)
variable [IsAlgClosed F]
lemma line (hf : E.HasDegree f i) (hg : E.HasDegree g j)
    (hk : E.HasDegree (fun P => f P-g P) k) (m : ℤ) :
    E.HasDegree (fun P => f P + m • g P) (i + (i+j-k)*m + j*m^2) := by
  let H (n : ℤ) := E.HasDegree (fun P => f P + n • g P) (i + (i+j-k)*n + j*n^2)
  suffices H m ∧ H (m-1) from this.1
  unfold H
  induction m using Int.induction_on with
  | zero =>
    exact ⟨hf.congr (fun _ => by simp) (by ring),
      hk.congr (fun _ => by simp [sub_eq_add_neg]) (by ring)⟩
  | succ n ih =>
    refine ⟨?_,by simpa using ih.1⟩
    exact (ih.1.reflect hg (ih.2.congr (fun _ => by module) rfl)).congr
      (fun _ => by module) (by ring)

  | pred n ih =>
    refine ⟨ih.2,?_⟩
    exact (ih.2.reflect hg.neg (ih.1.congr (fun _ => by module) rfl)).congr
      (fun _ => by module) (by ring)
lemma plane (hf : E.HasDegree f i) (hg : E.HasDegree g j)
    (hk : E.HasDegree (fun P => f P-g P) k) (r m : ℤ) :
    E.HasDegree (fun P => r • f P + m • g P) (i*r^2 + (i+j-k)*r*m + j*m^2) := by
  have axis := (zero E).line hg (hg.neg.congr (fun _ => by simp) rfl) m
  have start := hf.line hg hk m
  exact (start.line hf (axis.congr (fun _ => by abel) rfl) (r-1)).congr
    (fun _ => by module) (by ring)
end Curve.HasDegree
namespace Model.Good
variable {E : Model} {p : Nat.Primes} (h : E.Good p)
theorem degree (r m : ℤ) :
    h.fiber.HasDegree (fun P => r • P + m • h.frob P)
      (r^2 + E.tr p * r * m + p.val*m^2) :=
  ((HasDegree.id _).plane h.frob_degree h.start_degree r m).congr
    (fun _ => rfl) (by rw [tr_count]; ring)
include h in
theorem hasse : E.tr p ^ 2 ≤ 4 * p.val := by
  linarith [(h.degree (-E.tr p) 2).nonneg]
end Model.Good
end OAI.NumberTheory.RankCircuits.EC
end
end
end
end Conjectures.Bsd.ClosureErArithmeticRoot.EcExistLocal
end
section
namespace Conjectures.Bsd.ClosureErArithmeticRoot.EcExistLocal
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.EC
namespace Theta
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic
variable (T : Theta)
lemma add_sigma' {u v} (hu : pr u ≠ 0) (hv : pr v ≠ 0) :
    T.sigma (u+v) * T.sigma (u-v) =
      T.sigma u ^ 2 * T.sigma v ^ 2 * (T.x (pr v) - T.x (pr u)) := by
  have hx := (T.coord_lat _).not.mpr hu
  have hy := (T.coord_lat _).not.mpr hv
  rw [x_coord,x_coord,←sub_div,←Kron.prod_neg hx hy,kron,kron,
    show -T.coord u+T.coord v= -(T.coord u-T.coord v) by abel,
    theta_neg,theta_neg,neg_mul,neg_div_neg_eq]
  simp only [sigma,map_add,map_sub,Bichar.zero_left, Bichar.zero_right, Bichar.add_left, Bichar.add_right, Bichar.sub_left, Bichar.sub_right, Bichar.neg_left, Bichar.neg_right, Bichar.nsmul_left, Bichar.nsmul_right, Bichar.zsmul_left, Bichar.zsmul_right, Bichar.sum_left, Bichar.sum_right]
  show _ = _
  ((apply (Monomial.prove (Monomial.mul (Monomial.mul (Monomial.mul (Monomial.atom T.s) (Monomial.atom (theta (↑T.tau) (T.coord u + T.coord v)))) (Monomial.mul (Monomial.mul (Monomial.atom (T.q u u)) (Monomial.atom (T.q v u))) (Monomial.mul (Monomial.atom (T.q u v)) (Monomial.atom (T.q v v))))) (Monomial.mul (Monomial.mul (Monomial.atom T.s) (Monomial.atom (theta (↑T.tau) (T.coord u - T.coord v)))) (Monomial.div (Monomial.div (Monomial.atom (T.q u u)) (Monomial.atom (T.q v u))) (Monomial.div (Monomial.atom (T.q u v)) (Monomial.atom (T.q v v)))))) (Monomial.mul (Monomial.mul (Monomial.nat_pow (Monomial.mul (Monomial.mul (Monomial.atom T.s) (Monomial.atom (theta (↑T.tau) (T.coord u)))) (Monomial.atom (T.q u u))) 2) (Monomial.nat_pow (Monomial.mul (Monomial.mul (Monomial.atom T.s) (Monomial.atom (theta (↑T.tau) (T.coord v)))) (Monomial.atom (T.q v v))) 2)) (Monomial.div (Monomial.mul (Monomial.div (Monomial.atom (theta (↑T.tau) (T.coord u + T.coord v))) (Monomial.mul (Monomial.atom (theta (↑T.tau) (T.coord u))) (Monomial.atom (theta (↑T.tau) (T.coord v))))) (Monomial.div (Monomial.atom (theta (↑T.tau) (T.coord u - T.coord v))) (Monomial.mul (Monomial.atom (theta (↑T.tau) (T.coord u))) (Monomial.atom (theta (↑T.tau) (T.coord v)))))) (Monomial.nat_pow (Monomial.atom T.s) 2))))) <;> first | (intro; ring1) | simp [div_eq_zero_iff, pow_eq_zero_iff', Monomial.int_pow_eq_zero, or_and_right, or_assoc, or_left_comm, or_comm, theta_ne hx,theta_ne hy,T.sne])
open Classical in
def X (u : Z) : ℂ := if pr u = 0 then 1 else T.sigma u ^ 2 * T.x (pr u)
lemma X_of_ne {u} (hu : pr u ≠ 0) : T.X u = T.sigma u ^ 2 * T.x (pr u) := ite_eq_right hu
lemma X_period {u} (hu : pr u = 0) : T.X u = 1 := ite_eq_left hu
@[simp] lemma X_zero : T.X 0 = 1 := T.X_period (map_zero _)
@[simp] lemma X_neg (u) : T.X (-u) = T.X u := by
  classical
  simp [X]
private lemma add_period_right {l} (hl : pr l = 0) (u) :
    T.sigma (u+l) * T.sigma (u-l) = T.sigma u ^ 2 := by
  rw [add_comm,sub_eq_add_neg,add_comm u,T.sigma_period hl,T.sigma_period (by simp [hl]),
    mult,mult,eps_neg,phase.neg_left]
  conv => rhs; rw [← one_mul (_^2),← eps_sq hl]
  ((apply (Monomial.prove (Monomial.mul (Monomial.mul (Monomial.mul (Monomial.atom (eps l)) (Monomial.atom (phase l u))) (Monomial.atom (T.sigma u))) (Monomial.mul (Monomial.mul (Monomial.atom (eps l)) (Monomial.inv (Monomial.atom (phase l u)))) (Monomial.atom (T.sigma u)))) (Monomial.mul (Monomial.nat_pow (Monomial.atom (eps l)) 2) (Monomial.nat_pow (Monomial.atom (T.sigma u)) 2)))) <;> first | (intro; ring1) | simp [div_eq_zero_iff, pow_eq_zero_iff', Monomial.int_pow_eq_zero, or_and_right, or_assoc, or_left_comm, or_comm])
lemma add_sigma (u v) :
    T.sigma (u+v) * T.sigma (u-v) =
      T.sigma u ^ 2 * T.X v - T.X u * T.sigma v ^ 2 := by
  by_cases hv : pr v = 0
  · rw [T.add_period_right hv,T.X_period hv,(T.sigma_eq_zero _).mpr hv]; ring
  by_cases hu : pr u = 0
  · rw [add_comm,←neg_sub v u,sigma_neg,mul_neg,T.add_period_right hu,
      T.X_period hu,(T.sigma_eq_zero _).mpr hu]; ring
  rw [T.add_sigma' hu hv,T.X_of_ne hu,T.X_of_ne hv]
  ring
abbrev S (u : Z) := T.trace 1 0 T.sigma u
lemma add_local {u v} (t) (hu : pr (u+T.chart.symm t) ≠ 0) (hv : pr v ≠ 0) :
    T.S (u+v) t * T.S (u-v) t =
      T.S u t ^ 2 * T.sigma v ^ 2 * (T.x (pr v) - T.x (pr (u+T.chart.symm t))) := by
  unfold S trace
  rw [add_right_comm, show u-v+T.chart.symm t = u+T.chart.symm t-v by abel,
    div_mul_div_comm, T.add_sigma' hu hv]
  simp only [changeAt,Bichar.zero_left, Bichar.zero_right, Bichar.add_left, Bichar.add_right, Bichar.sub_left, Bichar.sub_right, Bichar.neg_left, Bichar.neg_right, Bichar.nsmul_left, Bichar.nsmul_right, Bichar.zsmul_left, Bichar.zsmul_right, Bichar.sum_left, Bichar.sum_right]
  show _ = _
  ((apply (Monomial.prove (Monomial.div (Monomial.mul (Monomial.mul (Monomial.nat_pow (Monomial.atom (T.sigma (u + T.chart.symm t))) 2) (Monomial.nat_pow (Monomial.atom (T.sigma v)) 2)) (Monomial.atom (T.x (pr v) - T.x (pr (u + T.chart.symm t))))) (Monomial.mul (Monomial.mul (Monomial.int_pow (Monomial.mul (Monomial.atom (T.q (T.chart.symm t) (T.chart.symm t))) (Monomial.mul (Monomial.atom (T.frame u (T.chart.symm t))) (Monomial.atom (T.frame v (T.chart.symm t))))) 1) (Monomial.mul (Monomial.one 1) (Monomial.one 1))) (Monomial.mul (Monomial.int_pow (Monomial.mul (Monomial.atom (T.q (T.chart.symm t) (T.chart.symm t))) (Monomial.div (Monomial.atom (T.frame u (T.chart.symm t))) (Monomial.atom (T.frame v (T.chart.symm t))))) 1) (Monomial.mul (Monomial.one 1) (Monomial.one 1))))) (Monomial.mul (Monomial.mul (Monomial.nat_pow (Monomial.div (Monomial.atom (T.sigma (u + T.chart.symm t))) (Monomial.mul (Monomial.int_pow (Monomial.mul (Monomial.atom (T.q (T.chart.symm t) (T.chart.symm t))) (Monomial.atom (T.frame u (T.chart.symm t)))) 1) (Monomial.mul (Monomial.one 1) (Monomial.one 1)))) 2) (Monomial.nat_pow (Monomial.atom (T.sigma v)) 2)) (Monomial.atom (T.x (pr v) - T.x (pr (u + T.chart.symm t))))))) <;> first | (intro; ring1) | simp [div_eq_zero_iff, pow_eq_zero_iff', Monomial.int_pow_eq_zero, or_and_right, or_assoc, or_left_comm, or_comm])
open Filter Topology
lemma eventually_inc_ne {u} (hu : pr u ≠ 0) :
    ∀ᶠ t in 𝓝 (0:ℂ), pr (u+T.chart.symm t) ≠ 0 :=
  ((continuous_pr.tendsto u).comp (T.tendsto_inc u)).eventually_ne hu
lemma deriv_S (u) : HasDerivAt (T.S u) (T.diff 1 0 T.sigma u) 0 :=
  (T.sec_sigma.hol u).ana.differentiableAt.hasDerivAt
lemma sigma_double (u) : T.sigma (u+u) = -2 * T.y (pr u) * T.sigma u ^ 4 := by
  rcases eq_or_ne (pr u) 0 with h|h
  · simp [h]
  have a := (T.deriv_S (u+u)).mul T.deriv_trace_sigma_zero
  have b := (((T.deriv_S u).pow 2).mul_const (T.sigma u ^ 2)).mul
    ((T.deriv_x h).const_sub (T.x (pr u)))
  have e := a.unique (b.congr_of_eventuallyEq (by
    filter_upwards [T.eventually_inc_ne h] with t ht
    simpa only [sub_self] using! T.add_local t ht h))
  simp [S] at e
  rw [e]; ring
lemma S_double (u t) : T.S (u+u) (t+t) =
    -2 * T.y (pr (u+T.chart.symm t)) * T.S u t ^ 4 := by
  unfold S trace
  rw [map_add,add_add_add_comm,sigma_double]
  simp only [changeAt,Bichar.zero_left, Bichar.zero_right, Bichar.add_left, Bichar.add_right, Bichar.sub_left, Bichar.sub_right, Bichar.neg_left, Bichar.neg_right, Bichar.nsmul_left, Bichar.nsmul_right, Bichar.zsmul_left, Bichar.zsmul_right, Bichar.sum_left, Bichar.sum_right]
  show _ = _
  ((apply (Monomial.prove (Monomial.div (Monomial.mul (Monomial.mul (Monomial.atom (-2)) (Monomial.atom (T.y (pr (u + T.chart.symm t))))) (Monomial.nat_pow (Monomial.atom (T.sigma (u + T.chart.symm t))) 4)) (Monomial.mul (Monomial.int_pow (Monomial.mul (Monomial.mul (Monomial.mul (Monomial.atom (T.q (T.chart.symm t) (T.chart.symm t))) (Monomial.atom (T.q (T.chart.symm t) (T.chart.symm t)))) (Monomial.mul (Monomial.atom (T.q (T.chart.symm t) (T.chart.symm t))) (Monomial.atom (T.q (T.chart.symm t) (T.chart.symm t))))) (Monomial.mul (Monomial.mul (Monomial.atom (T.frame u (T.chart.symm t))) (Monomial.atom (T.frame u (T.chart.symm t)))) (Monomial.mul (Monomial.atom (T.frame u (T.chart.symm t))) (Monomial.atom (T.frame u (T.chart.symm t)))))) 1) (Monomial.mul (Monomial.mul (Monomial.one 1) (Monomial.one 1)) (Monomial.mul (Monomial.one 1) (Monomial.one 1))))) (Monomial.mul (Monomial.mul (Monomial.atom (-2)) (Monomial.atom (T.y (pr (u + T.chart.symm t))))) (Monomial.nat_pow (Monomial.div (Monomial.atom (T.sigma (u + T.chart.symm t))) (Monomial.mul (Monomial.int_pow (Monomial.mul (Monomial.atom (T.q (T.chart.symm t) (T.chart.symm t))) (Monomial.atom (T.frame u (T.chart.symm t)))) 1) (Monomial.mul (Monomial.one 1) (Monomial.one 1)))) 4)))) <;> first | (intro; ring1) | simp [div_eq_zero_iff, pow_eq_zero_iff', Monomial.int_pow_eq_zero, or_and_right, or_assoc, or_left_comm, or_comm])
lemma eps_double {u} (hu : pr u ≠ 0) (h : pr u + pr u = 0) :
    eps (u+u) = -(3*T.x (pr u)^2 + T.A) * T.sigma u ^ 4 := by
  have a := (T.deriv_trace_sigma_period (l := u+u) (by rwa [map_add])).comp_of_eq 0
    ((hasDerivAt_id' (0:ℂ)).add (hasDerivAt_id' 0)) (zero_add _).symm
  have b := ((T.deriv_y hu).const_mul (-2)).mul ((T.deriv_S u).pow 4)
  have e := a.unique (b.congr_of_eventuallyEq (.of_forall fun t ↦ T.S_double u t))
  simp [S,(T.y_eq_zero _).mpr h] at e
  linear_combination e / 2
end Theta
end OAI.NumberTheory.RankCircuits.EC
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.EC
namespace Model
variable (E : Model)
def fiber (g : ℂ ≃+* ℂ) : AddSubgroup (Z × Z) where
        carrier := {x | E.auto g (pr x.1) = pr x.2}
  /- -/ add_mem' := by simp; intros; simp_all
        neg_mem' := by simp
        zero_mem' := by simp
abbrev Match (g : ℂ ≃+* ℂ) := ↥(E.fiber g)
variable {g : ℂ ≃+* ℂ}
def first : E.Match g →+ Z :=
  (AddMonoidHom.fst _ _).comp (E.fiber g).subtype
def second : E.Match g →+ Z :=
  (AddMonoidHom.snd _ _).comp (E.fiber g).subtype
def point : E.Match g →+ Pt := pr.comp E.first
lemma match_eq (x : E.Match g) : E.auto g (pr (E.first x)) = pr (E.second x) := x.property
lemma pr_first (x : E.Match g) : pr (E.first x) = E.point x := rfl
lemma pr_second (x : E.Match g) : pr (E.second x) = E.auto g (E.point x) := (E.match_eq x).symm
def ratio (x : E.Match g) : ℂ :=
  g (E.T.lead (E.first x)) / E.T.lead (E.second x)
@[simp] lemma ratio_ne (x : E.Match g) : E.ratio x ≠ 0 := by simp [ratio]
@[simp] lemma ratio_zero : E.ratio (0 : E.Match g) = 1 := by simp [ratio]
lemma eps_ratio {x : E.Match g} (h : E.point x = 0) :
    E.ratio x = g (eps (E.first x)) / eps (E.second x) := by
  rw [ratio,E.T.lead_of_period h,E.T.lead_of_period (by simp [pr_second,h])]
lemma ratio_sq {x : E.Match g} (h : E.point x = 0) : E.ratio x ^ 2 = 1 := by
  rw [E.eps_ratio h,div_pow,←map_pow,eps_sq h,eps_sq (by simp [pr_second,h]),map_one,div_one]
lemma lead_ratio (x : E.Match g) :
    g (E.T.lead (E.first x)) = E.ratio x * E.T.lead (E.second x) := by simp [ratio]
lemma sigma_ratio (x : E.Match g) :
    g (E.T.sigma (E.first x)) = E.ratio x * E.T.sigma (E.second x) := by
  by_cases h : E.point x = 0
  · rw [(E.T.sigma_eq_zero _).mpr h,
      (E.T.sigma_eq_zero _).mpr (by simp [pr_second,h]),map_zero,mul_zero]
  rw [←E.T.lead_of_ne h,←E.T.lead_of_ne (by simp [pr_second,h]),lead_ratio]
lemma X_ratio (x : E.Match g) :
    g (E.T.X (E.first x)) = E.ratio x ^ 2 * E.T.X (E.second x) := by
  by_cases h : E.point x = 0
  · rw [E.T.X_period h,E.T.X_period (by simp [pr_second,h]),E.ratio_sq h,map_one,mul_one]
  rw [E.T.X_of_ne h,E.T.X_of_ne (by simp [pr_second,h]),map_mul,map_pow,
    sigma_ratio,←match_eq,auto_x]
  ring
@[simp] lemma ratio_neg (x : E.Match g) : E.ratio (-x) = E.ratio x := by
  by_cases h : E.point x = 0
  · rw [E.eps_ratio (by simp [h]), E.eps_ratio h,map_neg,map_neg,eps_neg,eps_neg]
  apply mul_right_cancel₀ (show E.T.sigma (E.second (-x)) ≠ 0 by
    rw [Ne,Theta.sigma_eq_zero,pr_second]; simp [h])
  rw [←sigma_ratio,map_neg,Theta.sigma_neg,map_neg,sigma_ratio,map_neg,Theta.sigma_neg,mul_neg]
lemma ratio_period {l : E.Match g} (hl : E.point l = 0) (x : E.Match g) :
    E.ratio (x+l) = E.ratio x * E.ratio l *
      (g (phase (E.first l) (E.first x)) / phase (E.second l) (E.second x)) := by
  rw [add_comm,E.eps_ratio hl,ratio,map_add,map_add,E.T.lead_period hl,
    E.T.lead_period (by simp [pr_second,hl])]
  simp only [mult,map_mul,ratio]
  ring
lemma ratio_double (x : E.Match g) : E.ratio (x+x) = E.ratio x ^ 4 := by
  by_cases h : E.point (x+x) = 0
  · by_cases hx : E.point x = 0
    · rw [E.ratio_period hx,phase_self,phase_self,map_one,div_one,mul_one,←sq,
        show 4 = 2*2 from rfl,pow_mul,E.ratio_sq hx,one_pow]
    have h2 : pr (E.second x) ≠ 0 := by simp [pr_second,hx]
    rw [E.eps_ratio h,div_eq_iff (eps_ne _),map_add,map_add]
    have e : pr (E.first x) + pr (E.first x) = 0 := (E.point.map_add ..).symm.trans h
    rw [E.T.eps_double hx e,E.T.eps_double h2 (by rw [←match_eq,←map_add,e,map_zero])]
    simp only [map_mul,map_neg,map_add,map_pow,map_ofNat,sigma_ratio,E.fits.A,map_intCast]
    rw [←match_eq,auto_x]
    ring
  · apply mul_right_cancel₀ (show E.T.sigma (E.second (x+x)) ≠ 0 by
      rw [Ne,Theta.sigma_eq_zero,pr_second]; simpa only [map_eq_zero_iff _ (E.auto g).injective])
    rw [←sigma_ratio,map_add,map_add,Theta.sigma_double,Theta.sigma_double,
      map_mul,map_mul,map_pow,map_neg,map_ofNat,sigma_ratio,←match_eq,auto_y]
    ring
lemma ratio_parallelogram (x y : E.Match g) :
    E.ratio (x+y) * E.ratio (x-y) = E.ratio x ^ 2 * E.ratio y ^ 2 := by
  have eqcase (u v : E.Match g) (he : E.point (u-v) = 0) :
      E.ratio (u+v) * E.ratio (u-v) = E.ratio u ^ 2 * E.ratio v ^ 2 := by
    generalize hv : u-v = l at he
    obtain rfl : u = v+l := by rw [←hv]; abel
    rw [add_right_comm,E.ratio_period he (v+v),E.ratio_period he v,ratio_double,
      map_add,map_add,phase.add_right,phase.add_right,map_mul]
    ring
  by_cases h : E.point (x-y) = 0
  · exact eqcase _ _ h
  by_cases h' : E.point (x+y) = 0
  · rw [mul_comm]
    simpa [←sub_eq_add_neg] using eqcase x (-y) (by rwa [sub_neg_eq_add])
  have ne {z : E.Match g} (h : E.point z ≠ 0) : E.T.sigma (E.second z) ≠ 0 := by
    rw [Ne,Theta.sigma_eq_zero,pr_second,map_eq_zero_iff _ (E.auto g).injective]; exact h
  apply mul_right_cancel₀ (mul_ne_zero (ne h') (ne h))
  rw [mul_mul_mul_comm,←sigma_ratio,←sigma_ratio,←map_mul,map_add,map_sub,map_add,map_sub,
    Theta.add_sigma,Theta.add_sigma,map_sub,map_mul,map_mul,map_pow,map_pow,
    sigma_ratio,sigma_ratio,X_ratio,X_ratio]
  ring
def cross (x y : E.Match g) : ℂ := E.ratio (x+y) / (E.ratio x * E.ratio y)
lemma cross_symm (x y : E.Match g) : E.cross x y = E.cross y x := by
  rw [cross,cross,add_comm,mul_comm]
@[simp] lemma cross_ne (x y : E.Match g) : E.cross x y ≠ 0 := by simp [cross]
@[simp] lemma cross_zero (x : E.Match g) : E.cross x 0 = 1 := by simp [cross]
private lemma cross_mid (x y z : E.Match g) :
    E.cross x (y+z) * E.cross x (y-z) = E.cross x y ^ 2 := by
  unfold cross
  rw [div_mul_div_comm,←add_assoc,←add_sub_assoc,E.ratio_parallelogram,
    mul_mul_mul_comm (E.ratio x) _ (E.ratio x) _,E.ratio_parallelogram y z]
  ((apply (Monomial.prove (Monomial.div (Monomial.mul (Monomial.nat_pow (Monomial.atom (E.ratio (x + y))) 2) (Monomial.nat_pow (Monomial.atom (E.ratio z)) 2)) (Monomial.mul (Monomial.mul (Monomial.atom (E.ratio x)) (Monomial.atom (E.ratio x))) (Monomial.mul (Monomial.nat_pow (Monomial.atom (E.ratio y)) 2) (Monomial.nat_pow (Monomial.atom (E.ratio z)) 2)))) (Monomial.nat_pow (Monomial.div (Monomial.atom (E.ratio (x + y))) (Monomial.mul (Monomial.atom (E.ratio x)) (Monomial.atom (E.ratio y)))) 2))) <;> first | (intro; ring1) | simp [div_eq_zero_iff, pow_eq_zero_iff', Monomial.int_pow_eq_zero, or_and_right, or_assoc, or_left_comm, or_comm])
private lemma cross_twice (x y : E.Match g) : E.cross x (y+y) = E.cross x y ^ 2 := by
  rw [←E.cross_mid x y y,sub_self,cross_zero,mul_one]
private lemma cross_add_twice (x y z : E.Match g) :
    E.cross x (y+(z+z)) = E.cross x y * E.cross x (z+z) := by
  apply mul_right_cancel₀ (E.cross_ne x y)
  rw [←add_assoc]
  conv => lhs; rhs; rw [←add_sub_cancel_right y z]
  rw [cross_mid,←E.cross_mid _ _ (y-z),
    show y+z+(y-z) = y+y by abel, show y+z-(y-z) = z+z by abel,cross_twice]
  ring
lemma cross_period (x : E.Match g) {l} (hl : E.point l = 0) :
    E.cross x l = g (phase (E.first l) (E.first x)) / phase (E.second l) (E.second x) := by
  rw [cross,E.ratio_period hl]
  ((apply (Monomial.prove (Monomial.div (Monomial.mul (Monomial.mul (Monomial.atom (E.ratio x)) (Monomial.atom (E.ratio l))) (Monomial.div (Monomial.atom (g (phase (E.first l) (E.first x)))) (Monomial.atom (phase (E.second l) (E.second x))))) (Monomial.mul (Monomial.atom (E.ratio x)) (Monomial.atom (E.ratio l)))) (Monomial.div (Monomial.atom (g (phase (E.first l) (E.first x)))) (Monomial.atom (phase (E.second l) (E.second x)))))) <;> first | (intro; ring1) | simp [div_eq_zero_iff, pow_eq_zero_iff', Monomial.int_pow_eq_zero, or_and_right, or_assoc, or_left_comm, or_comm])
private lemma cross_add_period (x y : E.Match g) {l} (hl : E.point l = 0) :
    E.cross x (y+l) = E.cross x y * E.cross x l := by
  rw [E.cross_period x hl,cross,cross,←add_assoc,E.ratio_period hl,E.ratio_period hl y,
    map_add,map_add,phase.add_right,phase.add_right,map_mul]
  ((apply (Monomial.prove (Monomial.div (Monomial.mul (Monomial.mul (Monomial.atom (E.ratio (x + y))) (Monomial.atom (E.ratio l))) (Monomial.div (Monomial.mul (Monomial.atom (g (phase (E.first l) (E.first x)))) (Monomial.atom (g (phase (E.first l) (E.first y))))) (Monomial.mul (Monomial.atom (phase (E.second l) (E.second x))) (Monomial.atom (phase (E.second l) (E.second y)))))) (Monomial.mul (Monomial.atom (E.ratio x)) (Monomial.mul (Monomial.mul (Monomial.atom (E.ratio y)) (Monomial.atom (E.ratio l))) (Monomial.div (Monomial.atom (g (phase (E.first l) (E.first y)))) (Monomial.atom (phase (E.second l) (E.second y))))))) (Monomial.mul (Monomial.div (Monomial.atom (E.ratio (x + y))) (Monomial.mul (Monomial.atom (E.ratio x)) (Monomial.atom (E.ratio y)))) (Monomial.div (Monomial.atom (g (phase (E.first l) (E.first x)))) (Monomial.atom (phase (E.second l) (E.second x))))))) <;> first | (intro; ring1) | simp [div_eq_zero_iff, pow_eq_zero_iff', Monomial.int_pow_eq_zero, or_and_right, or_assoc, or_left_comm, or_comm])
def transport (g : ℂ ≃+* ℂ) (x : Z) : E.Match g :=
  ⟨(x, (E.auto g (pr x)).up), (pr_up _).symm⟩
@[simp] lemma first_transport (x) : E.first (E.transport g x) = x := rfl
lemma cross_add (x y z : E.Match g) : E.cross x (y+z) = E.cross x y * E.cross x z := by
  let u := E.transport g (Z.frac 2 (E.first z))
  have hu : E.point (z-(u+u)) = 0 := by
    rw [←pr_first,map_sub,map_add]
    simp [u, ←two_nsmul]
  have e : z = (u+u)+(z-(u+u)) := by abel
  rw [e,←add_assoc,E.cross_add_period _ _ hu,E.cross_add_period _ _ hu,cross_add_twice,
    mul_assoc]
def polar (g : ℂ ≃+* ℂ) : Bichar (E.Match g) ℂ where
  toFun := E.cross
  nz := E.cross_ne
  right := E.cross_add
  left x y z := by rw [cross_symm,cross_add,E.cross_symm x,E.cross_symm y]
lemma ratio_add (x y : E.Match g) :
    E.ratio (x+y) = E.ratio x * E.ratio y * E.polar g x y := by
  change _ = _ * E.cross x y
  unfold cross; ((apply (Monomial.prove (Monomial.atom (E.ratio (x + y))) (Monomial.mul (Monomial.mul (Monomial.atom (E.ratio x)) (Monomial.atom (E.ratio y))) (Monomial.div (Monomial.atom (E.ratio (x + y))) (Monomial.mul (Monomial.atom (E.ratio x)) (Monomial.atom (E.ratio y))))))) <;> first | (intro; ring1) | simp [div_eq_zero_iff, pow_eq_zero_iff', Monomial.int_pow_eq_zero, or_and_right, or_assoc, or_left_comm, or_comm])
lemma polar_self (x : E.Match g) : E.polar g x x = E.ratio x ^ 2 := by
  change E.cross _ _ = _
  rw [cross,ratio_double]
  ((apply (Monomial.prove (Monomial.div (Monomial.nat_pow (Monomial.atom (E.ratio x)) 4) (Monomial.mul (Monomial.atom (E.ratio x)) (Monomial.atom (E.ratio x)))) (Monomial.nat_pow (Monomial.atom (E.ratio x)) 2))) <;> first | (intro; ring1) | simp [div_eq_zero_iff, pow_eq_zero_iff', Monomial.int_pow_eq_zero, or_and_right, or_assoc, or_left_comm, or_comm])
lemma ratio_nsmul (n : ℕ) (x : E.Match g) : E.ratio (n • x) = E.ratio x ^ (n^2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul,ratio_add,ih,Bichar.nsmul_left,polar_self]
    ring
end Model
end OAI.NumberTheory.RankCircuits.EC
end
end
end
end Conjectures.Bsd.ClosureErArithmeticRoot.EcExistLocal
end
section
namespace Conjectures.Bsd.ClosureErArithmeticRoot.EcExistLocal
noncomputable section
namespace OAI.NumberTheory.RankCircuits.EC
open AddSubgroup Aut
namespace Model
variable (E : Model) {g : Aut.G} {ι : Type*}
lemma ratio_fixed {b : ι → E.Match g}
    (h : ∀ i, E.ratio (b i) = 1)
    (h' : ∀ i j, i ≠ j → E.ratio (b i + b j) = 1)
    {z} (hz : z ∈ AddSubgroup.closure (Set.range b)) :
    E.ratio z = 1 := by
  have hp : ∀ x ∈ AddSubgroup.closure (Set.range b),
      ∀ y ∈ AddSubgroup.closure (Set.range b), E.polar g x y = 1 := by
    intro x hx y hy
    induction hx,hy using closure_induction₂
    case mem x y hx hy =>
      rcases hx with ⟨i,rfl⟩
      rcases hy with ⟨j,rfl⟩
      by_cases e : i = j
      · rw [e,polar_self,h,one_pow]
      simpa [ratio_add,h] using h' i j e
    all_goals simp [Bichar.add_left,Bichar.add_right, Bichar.neg_left,Bichar.neg_right, *]
  induction hz using closure_induction with
  | mem _ hx => exact hx.elim fun i e => e ▸ h i
  | zero => simp
  | add _ _ hx hy ih jh => rw [ratio_add,hp _ hx _ hy,ih,jh]; simp
  | neg _ _ ih => rw [ratio_neg,ih]
lemma lead_fixed {b : ι → Z}
    (hp : ∀ i, E.auto g (pr (b i)) = pr (b i))
    (h : ∀ i, g (E.T.lead (b i)) = E.T.lead (b i))
    (h' : ∀ i j, i ≠ j → g (E.T.lead (b i + b j)) = E.T.lead (b i + b j))
    {z} (hz : z ∈ AddSubgroup.closure (Set.range b)) :
    g (E.T.lead z) = E.T.lead z := by
  let f (i) : E.Match g := ⟨(b i, b i),hp i⟩
  obtain ⟨x,hx,h₁,h₂⟩ : ∃ x ∈ AddSubgroup.closure (Set.range f),
      E.first x = z ∧ E.second x = z := by
    induction hz using closure_induction with
    | mem _ hb =>
      obtain ⟨i,rfl⟩ := hb
      exact ⟨f i, subset_closure (Set.mem_range_self _),rfl,rfl⟩
    | zero => exact ⟨0,zero_mem _,by simp⟩
    | add _ _ _ _ ih jh =>
      obtain ⟨x,hx,rfl,h₂⟩ := ih
      obtain ⟨y,hy,rfl,k₂⟩ := jh
      exact ⟨_,add_mem hx hy,by simp [h₂,k₂]⟩
    | neg _ _ ih =>
      obtain ⟨x,hx,rfl,h₂⟩ := ih
      exact ⟨_,neg_mem hx,by simp [h₂]⟩
  rw [← h₁, lead_ratio, E.ratio_fixed _ _ hx, one_mul, h₁,h₂]
  · exact fun i => (div_eq_one_iff_eq (E.T.lead_ne _)).mpr (h i)
  · exact fun i j e => (div_eq_one_iff_eq (by simp)).mpr (h' i j e)
end Model
lemma lead_sq_congr (T : Theta) {z w}
    (hz : pr (bar z) = 0) (h : pr z = pr w) :
    T.lead z ^ 2 = T.lead w ^ 2 := by
  have hp : pr (w-z) = 0 := by simp [h]
  have hb : phase (w-z) z ^ 2 = 1 := by
    simpa using phase_sq_period hp hz
  conv => rhs; rw [← sub_add_cancel w z, T.lead_period hp]
  rw [mult,mul_pow,mul_pow,eps_sq hp,hb,one_mul,one_mul]
namespace Base
structure Tune (E : Base) (ι : Type) where
  gen : ι → Z
  generates : AddSubgroup.closure (Set.range gen) = E.seed.comap pr
  bar_ok : ∀ z, pr z ∈ E.seed → pr (bar z) = 0
  fixed : ∀ (g : G) z, pr z ∈ E.seed → g (E.T.lead z) = E.T.lead z
variable (E : Base)
abbrev condN (n : ℕ) := n^2 * 2
inductive Deck (n : ℕ) : ℂ → Prop where
  | root : Deck n E.root
  | unity (z : ℂ) (hz : z ^ condN n = 1) : Deck n z
  | x (P : Pt) (hp : P ∈ E.level n) : Deck n (E.T.x P)
  | y (P : Pt) (hp : P ∈ E.level n) : Deck n (E.T.y P)
  | lead (z : Z) (hz : pr z ∈ E.level n) : Deck n (E.T.lead z)
def field (n : ℕ) := Subfield.closure {z | E.Deck n z}
def Fix (n : ℕ) := fixes (E.field n)
variable {n : ℕ} {g : G}
lemma in_field {z : ℂ} (hz : E.Deck n z) : z ∈ E.field n :=
  Subfield.subset_closure hz
lemma mem_Fix
    (root : g E.root = E.root)
    (unity : ∀ z : ℂ, z ^ condN n = 1 → g z = z)
    (point : ∀ P ∈ E.level n, E.auto g P = P)
    (lead : ∀ z, pr z ∈ E.level n → g (E.T.lead z) = E.T.lead z) :
    g ∈ E.Fix n := by
  apply fixes_closure
  intro x hx
  cases hx with
  | root => exact root
  | unity _ h => exact unity _ h
  | x P h => rw [← E.auto_x, point _ h]
  | y P h => rw [← E.auto_y, point _ h]
  | lead z h => exact lead _ h
lemma of_Fix {z : ℂ} (hg : g ∈ E.Fix n) (hz : E.Deck n z) : g z = z :=
  hg _ (E.in_field hz)
lemma fix_point (hg : g ∈ E.Fix n) {P} (hp : P ∈ E.level n) :
    E.auto g P = P :=
  (E.auto_congr (h:=1) (E.of_Fix hg (.x _ hp)) (E.of_Fix hg (.y _ hp))).trans
    (E.auto_one _)
lemma root_pm (g : G) : g E.root = E.root ∨ g E.root = -E.root := by
  rw [← sq_eq_sq_iff_eq_or_eq_neg, ← map_pow, E.root_sq, map_intCast]
namespace Tune
variable {E} {ι : Type} (T : Tune E ι)
include T
lemma phase_field {z w} (hz : pr z ∈ E.level n) (hw : pr w ∈ E.level n) :
    phase z w ∈ E.field n := by
  apply E.in_field
  apply Deck.unity
  rw [condN,sq]
  apply phase_pow_one <;> rw [← map_nsmul] <;>
    apply T.bar_ok <;> rw [map_nsmul] <;> assumption
lemma ratio_pow (x : E.Match g) (hx : E.point x ∈ E.level n) :
    E.ratio x ^ condN n = 1 := by
  have hx' : pr (E.first (n • x)) ∈ E.seed := by
    rw [Model.pr_first,map_nsmul]
    exact hx
  rw [condN,pow_mul,← Model.ratio_nsmul,Model.ratio,T.fixed _ _ hx',div_pow]
  rw [lead_sq_congr _ (T.bar_ok _ hx')
    (show _ = pr (E.second (n • x)) by rw [← Model.match_eq, E.seed_fixed _ _ hx'])]
  simp
lemma diagonal_pow {z} (hz : pr z ∈ E.level n) (hg : E.auto g (pr z) = pr z) :
    (g (E.T.lead z) / E.T.lead z) ^ condN n = 1 :=
  T.ratio_pow (g:=g) ⟨(z,z),hg⟩ hz
lemma match_in_field (x : E.Match g) (hx : E.point x ∈ E.level n) :
    g (E.T.lead (E.first x)) ∈ E.field n := by
  rw [Model.lead_ratio]
  exact mul_mem (E.in_field (.unity _ (T.ratio_pow _ hx))) (E.in_field
    (.lead _ (by rw [Model.pr_second,E.auto_level]; exact hx)))
lemma stable (n : ℕ) : Stable (E.field n) := by
  apply stable_closure
  intro g x hx
  cases hx with
  | root =>
    rcases E.root_pm g with e|e <;> rw [e]
    · exact E.in_field .root
    · exact (E.field n).neg_mem (E.in_field .root)
  | unity _ h => exact E.in_field (.unity _ (by rw [← map_pow, h, map_one]))
  | x P h => rw [← E.auto_x]; exact E.in_field (.x _ ((E.auto_level _).mpr h))
  | y P h => rw [← E.auto_y]; exact E.in_field (.y _ ((E.auto_level _).mpr h))
  | lead z h => exact T.match_in_field (E.transport g z) h
def gens (n : ℕ) : ι → Z := Z.frac n ∘ T.gen
variable [NeZero n]
lemma mem_closure {z} :
    z ∈ AddSubgroup.closure (Set.range (T.gens n)) ↔ pr z ∈ E.level n := by
  rw [gens, Set.range_comp, ← AddMonoidHom.map_closure,T.generates, E.mem_level,
    ← map_nsmul]
  constructor
  · rintro ⟨w,h,rfl⟩
    rw [Z.nsmul_frac]
    exact h
  · exact fun h => ⟨_,h,Z.frac_nsmul _ _⟩
lemma gens_mem (i) : pr (T.gens n i) ∈ E.level n :=
  T.mem_closure.mp (subset_closure (Set.mem_range_self _))
lemma fixes_level (h : ∀ i, E.auto g (pr (T.gens n i)) = pr (T.gens n i))
    (P) (hp : P ∈ E.level n) : E.auto g P = P := by
  obtain ⟨z,rfl⟩ := pr_surjective P
  rw [← T.mem_closure] at hp
  induction hp using closure_induction with
  | mem _ hx => exact hx.elim fun i e => e ▸ h i
  | zero => simp
  | add _ _ _ _ ih jh => simp [ih,jh]
  | neg _ _ ih => simp [ih]
end Tune
end Base
end OAI.NumberTheory.RankCircuits.EC
end
end Conjectures.Bsd.ClosureErArithmeticRoot.EcExistLocal
end
section
namespace Conjectures.Bsd.ClosureErArithmeticRoot.EcExistLocal
noncomputable section
namespace OAI.NumberTheory.RankCircuits.EC
open Steps
structure Shoots (r : ℕ) where
  lift : Steps r →+ Z
def Shoots.point {r} (S : Shoots r) := pr.comp S.lift
lemma Shoots.pr_lift {r} (S : Shoots r) (x) : pr (S.lift x) = S.point x := rfl
namespace Model
structure Prepared (E : Model) {r} (S : Shoots r) (bad : Finset Nat.Primes) : Prop where
  inj : Function.Injective S.point
  rat : ∀ x, E.Rational (S.point x)
  flat : ∀ x, pr (bar (S.lift x)) = 0
  small : ∀ p ∈ bad, ∀ e : ℂ ≃+* Cp p, ∀ x, E.rho (.fin e) (S.point x) < 1
variable {r : ℕ}
lemma prepare {E : Model} {a : Steps r →+ Pt} (ha : Function.Injective a)
    (rat : ∀ x, E.Rational (a x)) (bad : Finset Nat.Primes) :
    ∃ S : Shoots r, E.Prepared S bad := by
  let z i := (a (step i)).up
  choose b bp bf using fun i => bar_tors (z i)
  choose d dp ds using fun (i : Fin r × bad) => (rat (step i.1)).disk i.2
  let n := (∏ i, b i) * ∏ j, d j
  have pos : 0 < n := mul_pos (Finset.prod_pos fun i _ => bp i) (Finset.prod_pos fun j _ => dp j)
  let S : Shoots r := ⟨combine (fun i => n • z i)⟩
  have step' (i) : S.lift (step i) = n • z i := combine_step _ _
  have point (x) : S.point x = a (n • x) := by
    induction x using Steps.induction with
    | basis i => rw [← S.pr_lift,step',map_nsmul,map_nsmul,pr_up]
    | zero => simp
    | add _ _ hx hy => rw [map_add,hx,hy,smul_add,map_add]
    | neg _ hx => rw [map_neg,hx,smul_neg,map_neg]
  refine ⟨S,?_,?_,?_,?_⟩
  · intro x y h
    rw [point,point] at h
    exact nsmul_right_injective pos.ne' (ha h)
  · intro x; rw [point]; exact rat _
  · intro x
    induction x using Steps.induction with
    | basis i =>
      obtain ⟨m,hm⟩ : b i ∣ n :=
        dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _
      rw [step',map_nsmul, hm, mul_comm,mul_smul,map_nsmul,bf,smul_zero]
    | zero => simp
    | add _ _ hx hy => simp [hx,hy]
    | neg _ hx => simp [hx]
  · intro p hp e x
    induction x using Steps.induction with
    | basis i =>
      let j : Fin r × bad := (i,⟨p,hp⟩)
      obtain ⟨m,hm⟩ : d j ∣ n :=
        dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) _
      rw [point,map_nsmul,hm,mul_comm,mul_smul]
      exact (E.rho_nsmul_le ..).trans_lt (ds j e)
    | zero => simp
    | add _ _ hx hy => rw [map_add]; exact (E.rho_ultra ..).trans_lt (max_lt hx hy)
    | neg _ hx => simpa
inductive Key : Steps r → Prop
  | one (i) : Key (step i)
  | pair (i j) (ne : i ≠ j) : Key (step i + step j)
lemma Key.ne {x : Steps r} (h : Key x) : x ≠ 0 := by
  intro he
  cases h with
  | one i => simpa using congrFun he i
  | pair i j ne => simpa [step,Pi.single_apply,ne,Ne.symm ne] using congrFun he i
lemma set_keys {a : Steps r →+ Pt} (ha : Function.Injective a)
    (f : Steps r → ℂ) (hf : ∀ x, Key x → f x ≠ 0) :
    ∃ B : Bichar Pt ℂ, ∀ x, Key x → B (a x) (a x) = f x := by
  let y x := Complex.log (f x)
  let M i j := if i = j then y (step i) else
    (y (step i + step j) - y (step i) - y (step j))/2
  choose l hl using fun i => extends_hom ha (combine (M i))
  choose k hk using fun i =>
    extends_hom ha (combine (fun j => if i = j then (1:ℂ) else 0))
  let A P Q := ∑ i, k i P * l i Q
  have lft P Q R : A (P+Q) R = A P R + A Q R := by
    simp [A,add_mul,Finset.sum_add_distrib]
  have rgt P Q R : A P (Q+R) = A P Q + A P R := by
    simp [A,mul_add,Finset.sum_add_distrib]
  have m i j : A (a (step i)) (a (step j)) = M i j := by simp [A,hk,hl]
  refine ⟨{
    toFun := fun P Q => Complex.exp (A P Q)
    nz := fun _ _ => Complex.exp_ne_zero _
    left := fun _ _ _ => by rw [lft,Complex.exp_add]
    right := fun _ _ _ => by rw [rgt,Complex.exp_add] }, ?_⟩
  intro x hx
  suffices A (a x) (a x) = y x from
    (congrArg Complex.exp this).trans (Complex.exp_log (hf x hx))
  cases hx with
  | one i => simp [m,M]
  | pair i j ne =>
    simp [lft,rgt,m,M,ne,Ne.symm ne,add_comm (step j) (step i)]
    ring
def multiply (B D : Bichar Pt ℂ) : Bichar Pt ℂ where
  toFun P Q := B P Q * D P Q
  nz := by simp
  left _ _ _ := by rw [B.add_left,D.add_left,mul_mul_mul_comm]
  right _ _ _ := by rw [B.add_right,D.add_right,mul_mul_mul_comm]
def adjust (E : Model) (B : Bichar Pt ℂ) : Model :=
  { E with T := { E.T with gauge := multiply E.T.gauge B } }
lemma sigma_adjust (E : Model) (B : Bichar Pt ℂ) (z) :
    (E.adjust B).T.sigma z = E.T.sigma z * B (pr z) (pr z) := by
  have q : (E.adjust B).T.q z z = E.T.q z z * B (pr z) (pr z) := (mul_assoc ..).symm
  rw [Theta.sigma,q,← mul_assoc]; rfl
variable {E : Model} {S : Shoots r} {bad : Finset Nat.Primes}
lemma Prepared.point_ne (H : E.Prepared S bad) {x} (hx : Key x) :
    pr (S.lift x) ≠ 0 := (map_ne_zero_iff _ H.inj).mpr hx.ne
structure Primed (E : Model) (S : Shoots r) (bad : Finset Nat.Primes) : Prop
    extends E.Prepared S bad where
  fixed : ∀ x, Key x → ∀ g : Aut.G, g (E.T.sigma (S.lift x)) = E.T.sigma (S.lift x)
  norm : ∀ x, Key x → ∀ p : Nat.Primes, ∀ e : ℂ ≃+* Cp p,
    (World.fin e).v (E.T.sigma (S.lift x)) = E.rho (.fin e) (S.point x)
lemma Prepared.prime (H : E.Prepared S bad) :
    ∃ F : Model, F.a = E.a ∧ F.b = E.b ∧ F.Primed S bad := by
  choose! d dn df dv using
    fun x (hx : Key x) => (H.rat x).denominator (H.point_ne hx)
  have ne (x) (hx : Key x) : E.T.sigma (S.lift x) ≠ 0 :=
    mt (E.T.sigma_eq_zero _).mp (H.point_ne hx)
  obtain ⟨B,hB⟩ := set_keys H.inj (fun x => d x / E.T.sigma (S.lift x))
    (fun x hx => div_ne_zero (dn x hx) (ne x hx))
  have eq (x) (hx : Key x) : (E.adjust B).T.sigma (S.lift x) = d x := by
    rw [sigma_adjust,S.pr_lift,hB _ hx,mul_div_cancel₀ _ (ne x hx)]
  refine ⟨E.adjust B,rfl,rfl,⟨H.inj,H.rat,H.flat,H.small⟩,?_,?_⟩
  · intro x hx g; rw [eq x hx]; exact df x hx g
  · intro x hx p e; rw [eq x hx]; exact dv x hx p e
end Model
end OAI.NumberTheory.RankCircuits.EC
end
end Conjectures.Bsd.ClosureErArithmeticRoot.EcExistLocal
end
section
namespace Conjectures.Bsd.ClosureErArithmeticRoot.EcExistLocal
noncomputable section
namespace OAI.NumberTheory.RankCircuits.EC.Base
open Aut
variable (E : Base) {m n : ℕ} {g : G}
lemma drift_step (hg : g ∈ E.Fix n) {P} (hp : P ∈ E.level (n*m)) :
    E.auto g P - P ∈ grid m := by
  rw [← E.nsmul_level] at hp
  rw [mem_grid,smul_sub,← map_nsmul,E.fix_point hg hp,sub_self]
lemma lead_step (hg : g ∈ E.Fix n) {z} (hz : pr z ∈ E.level (n*m))
    (hp : E.auto g (pr z) = pr z) :
    (g (E.T.lead z) / E.T.lead z) ^ (m^2) = 1 := by
  rw [← E.nsmul_level, ← map_nsmul] at hz
  let x : E.Match g := ⟨(z,z), hp⟩
  change E.ratio x ^ _ = 1
  rw [← Model.ratio_nsmul,Model.ratio,map_nsmul,map_nsmul]
  change g (E.T.lead (m • z)) / E.T.lead (m • z) = 1
  exact (div_eq_one_iff_eq (by simp)).mpr (E.of_Fix hg (.lead _ hz))
variable [NeZero n] [NeZero m]
lemma unity_step (hg : g ∈ E.Fix n) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (condN (n*m))) :
    (g ζ / ζ) ^ (m^2) = 1 := by
  rw [div_pow,div_eq_one_iff_eq (pow_ne_zero _ (hζ.ne_zero (NeZero.ne _))), ← map_pow]
  apply E.of_Fix hg
  apply Deck.unity
  rw [← pow_mul, show m^2 * condN n = condN (n*m) by unfold condN; ring]
  exact hζ.pow_eq_one
namespace Tune
variable {E} {ι : Type} [Finite ι] (T : Tune E ι)
include T
lemma point_step {H : Subgroup G} (hle : H ≤ E.Fix n)
    (h : ∀ g ∈ H, ∀ P ∈ grid m, E.auto g P = P) :
    ∃ K : Subgroup G, K ≤ H ∧ K.index ∣ H.index * m ^ (2 * Nat.card ι) ∧
      ∀ g ∈ K, ∀ P ∈ E.level (n*m), E.auto g P = P := by
  let P i := pr (T.gens (n*m) i)
  let d (g : H) (i) : Grid m :=
    ⟨E.auto g (P i) - P i,E.drift_step (hle g.property) (T.gens_mem i)⟩
  obtain ⟨K,hK,D,F⟩ := kill (Multiplicative.ofAdd ∘ d) (by
    intro g k
    change d (g*k) = d g + d k
    funext i
    ext
    have e : E.auto g (E.auto k (P i) - P i) = E.auto k (P i) - P i :=
      h _ g.property _ (d k i).property
    rw [map_sub] at e
    change E.auto (g.val*k.val) _ - _ = _ - _ + (E.auto k (P i) - P i)
    rw [Model.auto_mul, ← e]
    abel)
  change _ ∣ _ * Nat.card (ι → Grid m) at D
  rw [Nat.card_fun,Nat.card_eq_fintype_card (α:=Grid m),Grid.card,← pow_mul] at D
  refine ⟨K,hK,D,fun g hg => T.fixes_level (fun i => sub_eq_zero.mp ?_)⟩
  exact congrArg (fun y => (Multiplicative.toAdd y i).val) (F g hg)
def rate (ι : Type) : ℕ :=
  2 * Nat.card ι + 2 * Nat.card (Option (ι ⊕ ι × ι))
lemma step {H : Subgroup G} (hle : H ≤ E.Fix n)
    (h : ∀ g ∈ H, ∀ P ∈ grid m, E.auto g P = P)
    (μ : ∀ g ∈ H, ∀ z : ℂ, z ^ (m^2) = 1 → g z = z) :
    (E.Fix (n*m)).index ∣ H.index * m ^ rate ι := by
  obtain ⟨K,hK,D,hp⟩ := T.point_step hle h
  obtain ⟨ζ,hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ (condN (n*m)) :=
    ⟨_, Complex.isPrimitiveRoot_exp _ (NeZero.ne _)⟩
  let b := T.gens (n*m)
  let x : Option (ι ⊕ ι × ι) → ℂ
    | none => ζ
    | some (.inl i) => E.T.lead (b i)
    | some (.inr (i,j)) => E.T.lead (b i + b j)
  obtain ⟨L,hL,D',F⟩ := radicals (fun g hg => μ g (hK hg)) x (by
    intro g hg
    have hgn := hle (hK hg)
    have lead {z} (hz : pr z ∈ E.level (n*m)) := E.lead_step hgn hz (hp _ hg _ hz)
    rintro (_ | (i|⟨i,j⟩))
    · exact E.unity_step hgn hζ
    · exact lead (T.gens_mem i)
    · exact lead (z:=b i + b j) (by rw [map_add]; exact add_mem (T.gens_mem i) (T.gens_mem j)))
  have sub : L ≤ E.Fix (n*m) := by
    intro g hg
    refine E.mem_Fix (E.of_Fix (hle (hK (hL hg))) .root) ?_ (hp _ (hL hg)) ?_
    · intro z hz
      have he : g ζ = ζ := F g hg none
      obtain ⟨i,_,rfl⟩ := hζ.eq_pow_of_pow_eq_one hz
      rw [map_pow,he]
    · intro z hz
      exact E.lead_fixed (fun i => hp _ (hL hg) _ (T.gens_mem i))
        (fun i => F g hg (some (.inl i))) (fun i j _ => F g hg (some (.inr (i,j))))
        (T.mem_closure.mpr hz)
  rw [rate,pow_add,← mul_assoc,pow_mul m 2 (Nat.card (Option _))]
  exact (Subgroup.index_dvd_of_le sub).trans (D'.trans (mul_dvd_mul_right D _))
lemma step_dvd (hm : m ∣ n) :
    (E.Fix (n*m)).index ∣ (E.Fix n).index * m ^ rate ι := by
  refine T.step le_rfl (fun _ hg _ hp => E.fix_point hg (E.grid_level n (grid_mono hm hp))) ?_
  intro g hg z hz
  rw [← orderOf_dvd_iff_pow_eq_one] at hz
  exact E.of_Fix hg (.unity _ (orderOf_dvd_iff_pow_eq_one.mp (hz.trans
    (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hm 2) 2))))
lemma finite_index (m : ℕ) [NeZero m] : (E.Fix m).index ≠ 0 := by
  let s : Set ℂ := {E.root, -E.root} ∪ {z | z ^ (m^2) = 1} ∪
    (E.T.x '' grid m) ∪ (E.T.y '' grid m)
  have hs : s.Finite := by
    have hf : (grid m : Set Pt).Finite := inferInstanceAs (Finite (Grid m))
    refine ((((Set.finite_singleton _).insert _).union ?_).union (hf.image _)).union
      (hf.image _)
    exact (Set.finite_range (fun z : rootsOfUnity (m^2) ℂ => z.val.val)).subset
      (fun z hz => ⟨rootsOfUnity.mkOfPowEq _ hz,rfl⟩)
  obtain ⟨H,hH,F⟩ := fixes_finite hs (by
    rintro g z ((((rfl|rfl)|hz)|⟨P,hp,rfl⟩)|⟨P,hp,rfl⟩)
    · exact .inl (.inl (.inl (E.root_pm g)))
    · refine .inl (.inl (.inl ?_))
      rcases E.root_pm g with h|h <;> simp [h]
    · refine .inl (.inl (.inr ?_))
      change _ ^ _ = 1 at hz ⊢
      rw [← map_pow,hz,map_one]
    · exact .inl (.inr ⟨_, (E.auto_grid g).mpr hp,E.auto_x _ _⟩)
    · exact .inr ⟨_, (E.auto_grid g).mpr hp,E.auto_y _ _⟩)
  have h1 : H ≤ E.Fix 1 := by
    have one {P} (hp : P ∈ E.level 1) : P ∈ E.seed := by simpa [E.mem_level] using hp
    intro g hg
    refine E.mem_Fix (F g hg _ (.inl (.inl (.inl (.inl rfl))))) ?_
      (fun P hp => E.seed_fixed g P (one hp)) (fun z hz => T.fixed g z (one hz))
    intro z hz
    change z^2 = 1 at hz
    rcases sq_eq_one_iff.mp hz with rfl|rfl <;> simp
  rw [← one_mul m]
  refine (Nat.pos_of_dvd_of_pos (T.step h1 ?_ ?_)
    (Nat.pos_of_ne_zero (mul_ne_zero hH (pow_ne_zero _ (NeZero.ne _))))).ne'
  · intro g hg P hp
    exact (E.auto_congr (h:=1) (F g hg _ (.inl (.inr ⟨_,hp,rfl⟩)))
      (F g hg _ (.inr ⟨_,hp,rfl⟩))).trans (E.auto_one _)
  · exact fun g hg z hz => F g hg z (.inl (.inl (.inr hz)))
lemma arithmetic (n : ℕ) [NeZero n] :
    NumberField (E.field n) ∧ IsGalois ℚ (E.field n) ∧
      Module.finrank ℚ (E.field n) = (E.Fix n).index :=
  (T.stable n).arithmetic (T.finite_index n)
lemma growth (hm : m ∣ n) (r : ℕ) :
    (E.Fix (n * m^r)).index ∣ (E.Fix n).index * m ^ (r * rate ι) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, ← mul_assoc, Nat.succ_mul,pow_add, ← mul_assoc]
    exact (T.step_dvd (dvd_mul_of_dvd_left hm _)).trans (mul_dvd_mul_right ih _)
end Tune
end OAI.NumberTheory.RankCircuits.EC.Base
end
end Conjectures.Bsd.ClosureErArithmeticRoot.EcExistLocal
end
section
namespace Conjectures.Bsd.ClosureErArithmeticRoot.EcExistLocal
noncomputable section
namespace OAI.NumberTheory.RankCircuits.EC
lemma World.v_eps (w : World) {l} (hl : pr l = 0) : w.v (eps l) = 1 :=
  w.v_of_pow (by decide) (eps_sq hl)
namespace Model
variable (E : Model) (w : World)
lemma v_sigma_congr {z z'} (h : pr z = pr z') : w.v (E.T.sigma z) = w.v (E.T.sigma z') := by
  have h' : pr (z-z') = 0 := by rw [map_sub,h,sub_self]
  nth_rw 1 [←sub_add_cancel z z']
  rw [E.T.sigma_period h',map_mul,mult,map_mul,w.v_eps h',w.v_phase,one_mul,one_mul]
def ExactAt : World → Pt → Prop
  | .inf _, _ => False
  | @World.fin p e, P => E.Good p ∨ E.rho (.fin e) P < 1
structure MetricAt (C : ℝ) (q d : Pt → ℝ) : Prop where
  scale : 1 ≤ C
  quadratic : Quadratic q
  metric : ∀ z, w.v (E.T.sigma z) = d (pr z) * Real.exp (q (pr z))
  lower : ∀ P, E.rho w P ≤ C * d P
  upper : ∀ P, d P ≤ C * E.rho w P
  x : ∀ P, P ≠ 0 → d P ^ 2 * max 1 (w.v (E.T.x P)) ∈ Set.Icc (1/C) C
  exact : ∀ P, E.ExactAt w P → d P = E.rho w P
lemma MetricAt.mono {E : Model} {w} {C C'} {q d}
    (m : E.MetricAt w C q d) (h : C ≤ C') :
    E.MetricAt w C' q d := by
  have dn (P : Pt) : 0 ≤ d P := by
    obtain ⟨z,rfl⟩ := pr_surjective P
    have v := w.v.nonneg (E.T.sigma z)
    rw [m.metric z] at v
    by_contra! hn
    exact (not_lt_of_ge v) (mul_neg_of_neg_of_pos hn (Real.exp_pos _))
  refine { m with scale := m.scale.trans h, lower := ?_, upper := ?_, x := ?_ }
  · intro P
    exact (m.lower P).trans (mul_le_mul_of_nonneg_right h (dn P))
  · intro P
    exact (m.upper P).trans (mul_le_mul_of_nonneg_right h (E.rho_nonneg w P))
  · intro P n
    obtain ⟨l,u⟩ := m.x P n
    exact ⟨(one_div_le_one_div_of_le (lt_of_lt_of_le zero_lt_one m.scale) h).trans l,u.trans h⟩
end Model
end OAI.NumberTheory.RankCircuits.EC
end
end Conjectures.Bsd.ClosureErArithmeticRoot.EcExistLocal
end
section
namespace Conjectures.Bsd.ClosureErArithmeticRoot.EcExistLocal
noncomputable section
namespace OAI.NumberTheory.RankCircuits.EC.Geo
variable (E : Geo) (w : World)
lemma quad : Quadratic (E.logN w) := E.quadratic w
@[simp] lemma logN_zero : E.logN w 0 = 0 := (E.quad w).zero
@[simp] lemma logN_neg (P) : E.logN w (-P) = E.logN w P := (E.quad w).neg P
lemma logN_nsmul (n : ℕ) (P) : E.logN w (n • P) = n^2 * E.logN w P := (E.quad w).nsmul ..
lemma delta_nonneg (P) : 0 ≤ E.delta w P := by
  obtain ⟨z,rfl⟩ := pr_surjective P
  have h := w.v.nonneg (E.T.sigma z)
  rw [E.metric w z] at h
  by_contra! hn
  exact (not_lt_of_ge h) (mul_neg_of_neg_of_pos hn (Real.exp_pos _))
@[simp] lemma delta_eq_zero (P) : E.delta w P = 0 ↔ P = 0 := by
  obtain ⟨z,rfl⟩ := pr_surjective P
  have h : w.v (E.T.sigma z) = 0 ↔ pr z = 0 :=
    w.v.eq_zero.trans (E.T.sigma_eq_zero z)
  rw [E.metric w z,mul_eq_zero] at h
  simpa only [Real.exp_ne_zero,or_false] using h
lemma delta_pos {P} (hp : P ≠ 0) : 0 < E.delta w P :=
  lt_of_le_of_ne (E.delta_nonneg ..) (Ne.symm ((E.delta_eq_zero ..).not.mpr hp))
@[simp] lemma delta_zero : E.delta w 0 = 0 := (E.delta_eq_zero ..).mpr rfl
@[simp] lemma delta_neg (P) : E.delta w (-P) = E.delta w P := by
  obtain ⟨z,rfl⟩ := pr_surjective P
  have a := E.metric w (-z)
  rw [map_neg,logN_neg,Theta.sigma_neg,w.v.map_neg,E.metric w z] at a
  exact (mul_right_cancel₀ (Real.exp_ne_zero _) a).symm
def StandardAt : World → Prop
  | .inf _ => False
  | @World.fin p _ => E.Good p
open Classical in
def slack : ℝ :=
  if E.StandardAt w then 1 else max 2 (E.Cgeo : ℝ)
open Classical in
lemma slack_fin {p : Nat.Primes} (e : ℂ ≃+* Cp p) :
    E.slack (.fin e) = if E.Good p then 1 else max 2 (E.Cgeo : ℝ) := rfl
lemma slack_good {p : Nat.Primes} (e : ℂ ≃+* Cp p) (h : E.Good p) :
    E.slack (.fin e) = 1 := ite_eq_left h
@[simp] lemma slack_inf (g) : E.slack (.inf g) = max 2 (E.Cgeo : ℝ) :=
  ite_eq_right (fun h ↦ h)
lemma slack_basic :
    1 ≤ E.slack w ∧ w.loss 2 ≤ E.slack w := by
  cases w with
  | inf g =>
    rw [slack_inf,World.loss_inf]
    exact ⟨(by norm_num : (1:ℝ) ≤ 2).trans (le_max_left _ _),le_max_left _ _⟩
  | fin e =>
    rw [World.loss_fin,slack_fin]
    split
    · exact ⟨le_rfl,le_rfl⟩
    · have h : (1:ℝ) ≤ max 2 (E.Cgeo : ℝ) :=
        (by norm_num : (1:ℝ) ≤ 2).trans (le_max_left _ _)
      exact ⟨h,h⟩
lemma one_le_slack : 1 ≤ E.slack w := (E.slack_basic w).1
lemma slack_max : E.slack w ≤ max 2 (E.Cgeo : ℝ) := by
  unfold slack
  split
  · exact (by norm_num : (1:ℝ) ≤ 2).trans (le_max_left _ _)
  · exact le_rfl
lemma Cgeo_ge : (1:ℝ) ≤ E.Cgeo := by exact_mod_cast E.Cgeo_pos
lemma delta_x {P} (hp : P ≠ 0) :
    let z := E.delta w P ^ 2 * max 1 (w.v (E.T.x P))
    z ≤ E.slack w ∧ 1 ≤ E.slack w * z := by
  dsimp only
  by_cases h : E.StandardAt w
  · cases w with
    | inf => exact h.elim
    | fin e =>
      rw [World.v_fin,E.x_exact e P hp (.inl h),E.slack_good e h]
      norm_num
  · obtain ⟨l,r⟩ := E.x_metric w P hp
    rw [slack,ite_eq_right h]
    have c0 : (0:ℝ) < E.Cgeo := zero_lt_one.trans_le E.Cgeo_ge
    have z0 : 0 ≤ E.delta w P ^ 2 * max 1 (w.v (E.T.x P)) :=
      mul_nonneg (sq_nonneg _) (zero_le_one.trans (le_max_left _ _))
    have h1 : 1 ≤ (E.Cgeo:ℝ) * (E.delta w P ^ 2 * max 1 (w.v (E.T.x P))) := by
      simpa only [mul_comm] using (div_le_iff₀ c0).mp l
    exact ⟨r.trans (le_max_right _ _),h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) z0)⟩
private lemma metric_compare_squares {d r s X : ℝ}
    (hd : 0 ≤ d) (hr : 0 ≤ r) (hs : 1 ≤ s) (hX : 0 < X)
    (hu : d^2*X ≤ s) (hl : 1 ≤ s*(d^2*X)) (he : r^2*X = 1) :
    d ≤ s*r ∧ r ≤ s*d := by
  have s0 : 0 ≤ s := zero_le_one.trans hs
  have s2 : s ≤ s^2 := by
    nlinarith only [mul_nonneg s0 (sub_nonneg.mpr hs)]
  have h1 : d^2*X ≤ (s*r)^2*X := calc
    _ ≤ s := hu
    _ ≤ s^2 := s2
    _ = _ := by rw [mul_pow,mul_assoc,he,mul_one]
  have h2 : r^2*X ≤ (s*d)^2*X := calc
    _ = 1 := he
    _ ≤ s*(d^2*X) := hl
    _ ≤ s^2*(d^2*X) :=
      mul_le_mul_of_nonneg_right s2 (mul_nonneg (sq_nonneg _) hX.le)
    _ = _ := by ring
  exact ⟨le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (mul_nonneg s0 hr)
      (le_of_mul_le_mul_right h1 hX),
    le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (mul_nonneg s0 hd)
      (le_of_mul_le_mul_right h2 hX)⟩
lemma delta_compare (P) :
    E.delta w P ≤ E.slack w * E.rho w P ∧
    E.rho w P ≤ E.slack w * E.delta w P := by
  rcases eq_or_ne P 0 with rfl|hp
  · simp
  cases w with
  | fin e =>
    exact metric_compare_squares (E.delta_nonneg (.fin e) P) (E.rho_nonneg (.fin e) P)
      (E.one_le_slack (.fin e)) (zero_lt_one.trans_le (le_max_left _ _))
      (E.delta_x (.fin e) hp).1 (E.delta_x (.fin e) hp).2 (E.rho_x (.fin e) hp)
  | inf g =>
    rw [Model.rho_inf,slack_inf]
    exact ⟨(E.arch_upper g P).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)),
      (E.arch_lower g P).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (E.delta_nonneg (.inf g) P))⟩
lemma delta_le (P) : E.delta w P ≤ E.slack w := by
  exact (E.delta_compare w P).1.trans (by
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (E.rho_le_one w P) (zero_le_one.trans (E.one_le_slack w)))
lemma delta_good {p : Nat.Primes} (e : ℂ ≃+* Cp p) (h : E.Good p) (P) :
    E.delta (.fin e) P = E.rho (.fin e) P := by
  have a := E.delta_compare (.fin e) P
  simp only [E.slack_good e h,one_mul] at a
  exact le_antisymm a.1 a.2
lemma delta_small [Mist.Ultra w.v] {P} (h : E.rho w P < 1) :
    E.delta w P = E.rho w P := by
  cases w with
  | inf g => exact (World.not_ultra g inferInstance).elim
  | fin e =>
    rcases eq_or_ne P 0 with rfl|hp
    · simp
    have x := E.rho_x (.fin e) hp
    have lt : 1 < (World.fin e).v (E.T.x P) := by
      by_contra! hh
      rw [max_eq_left hh,mul_one] at x
      have rr := E.rho_nonneg (.fin e) P
      nlinarith only [x,h,mul_nonneg rr (sub_nonneg.mpr h.le)]
    have y := E.x_exact e P hp (.inr (by simpa only [World.v_fin] using lt))
    rw [←World.v_fin] at y
    have mpos : 0 < max 1 ((World.fin e).v (E.T.x P)) :=
      zero_lt_one.trans_le (le_max_left _ _)
    have sq := mul_right_cancel₀ mpos.ne' (y.trans x.symm)
    exact le_antisymm
      (le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (E.rho_nonneg (.fin e) P) sq.le)
      (le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (E.delta_nonneg (.fin e) P) sq.symm.le)
end OAI.NumberTheory.RankCircuits.EC.Geo
end
end Conjectures.Bsd.ClosureErArithmeticRoot.EcExistLocal
end
section
namespace Conjectures.Bsd.ClosureErArithmeticRoot.EcExistLocal
noncomputable section
namespace OAI.NumberTheory.RankCircuits.EC.Geo
variable (E : Geo) (w : World)
lemma v_coeff :
    w.v (E.a:ℂ) ≤ E.slack w ∧ w.v (E.b:ℂ) ≤ E.slack w := by
  cases w with
  | fin e =>
    simp only [World.v_int_fin]
    exact ⟨(IsUltrametricDist.norm_intCast_le_one _ E.a).trans (E.one_le_slack (.fin e)),
      (IsUltrametricDist.norm_intCast_le_one _ E.b).trans (E.one_le_slack (.fin e))⟩
  | inf g =>
    rw [slack_inf,World.inf_int,World.inf_int]
    have h : |(E.a:ℝ)|+|(E.b:ℝ)| ≤ E.Cgeo := by
      simpa using Nat.cast_le (α := ℝ) |>.mpr E.coeff
    exact ⟨(show |(E.a:ℝ)| ≤ E.Cgeo by linarith [abs_nonneg (E.b:ℝ)]).trans
      (le_max_right _ _),
      (show |(E.b:ℝ)| ≤ E.Cgeo by linarith [abs_nonneg (E.a:ℝ)]).trans
      (le_max_right _ _)⟩
private lemma v_add_three (x y z : ℂ) :
    w.v (x+y+z) ≤ E.slack w ^ 2 * max (max (w.v x) (w.v y)) (w.v z) := by
  let s := E.slack w
  let M := max (max (w.v x) (w.v y)) (w.v z)
  have hs : 1 ≤ s := E.one_le_slack w
  have hs0 : 0 ≤ s := zero_le_one.trans hs
  have m0 : 0 ≤ M :=
    (w.v.nonneg x).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hl : w.loss 2 ≤ s := (E.slack_basic w).2
  have hab : w.v (x+y) ≤ s*M :=
    (w.v_add x y).trans (mul_le_mul hl (le_max_left _ _)
      ((w.v.nonneg x).trans (le_max_left _ _)) hs0)
  have hc : w.v z ≤ s*M :=
    (show w.v z ≤ M from le_max_right _ _).trans (by nlinarith only [mul_nonneg (sub_nonneg.mpr hs) m0])
  calc
    _ ≤ w.loss 2 * max (w.v (x+y)) (w.v z) := w.v_add (x+y) z
    _ ≤ s*(s*M) := mul_le_mul hl (max_le hab hc)
      ((w.v.nonneg (x+y)).trans (le_max_left _ _)) hs0
    _ = _ := by dsimp [s,M]; ring
lemma delta_xy (P) :
    E.delta w P ^ 2 * w.v (E.T.x P) ≤ E.slack w ∧
    E.delta w P ^ 3 * w.v (E.T.y P) ≤ E.slack w ^ 5 := by
  rcases eq_or_ne P 0 with rfl|hp
  · simp only [E.delta_zero,zero_pow (by decide : 2 ≠ 0),zero_pow (by decide : 3 ≠ 0),zero_mul]
    exact ⟨zero_le_one.trans (E.one_le_slack w),pow_nonneg (zero_le_one.trans (E.one_le_slack w)) _⟩
  let d := E.delta w P
  let s := E.slack w
  let x := w.v (E.T.x P)
  let y := w.v (E.T.y P)
  let a := w.v (E.a:ℂ)
  let b := w.v (E.b:ℂ)
  have hd0 : 0 ≤ d := E.delta_nonneg w P
  have hdpos : 0 < d := E.delta_pos w hp
  have hs : 1 ≤ s := E.one_le_slack w
  have hs0 : 0 ≤ s := zero_le_one.trans hs
  have hx0 : 0 ≤ x := w.v.nonneg _
  have hy0 : 0 ≤ y := w.v.nonneg _
  have ha0 : 0 ≤ a := w.v.nonneg _
  have hd : d ≤ s := E.delta_le w P
  have hdx : d^2*x ≤ s :=
    (mul_le_mul_of_nonneg_left (le_max_right 1 x) (sq_nonneg d)).trans (E.delta_x w hp).1
  have hva : a ≤ s := (E.v_coeff w).1
  have hvb : b ≤ s := (E.v_coeff w).2
  let M := max (max (x^3) (a*x)) b
  have he : y^2 = w.v (E.T.x P ^ 3 + (E.a:ℂ)*E.T.x P + (E.b:ℂ)) := by
    change w.v (E.T.y P)^2 = _
    rw [←map_pow]
    exact congrArg w.v (show _ = _ from E.on hp)
  have hy : y^2 ≤ s^2*M := he.le.trans (by
    have h3 := v_add_three E w (E.T.x P ^ 3) ((E.a:ℂ)*E.T.x P) (E.b:ℂ)
    rw [map_pow, map_mul] at h3
    exact h3)
  have hM : d^6*M ≤ s^7 := by
    rw [mul_comm]
    apply (le_div_iff₀ (pow_pos hdpos 6)).mp
    refine max_le (max_le ?_ ?_) ?_
    · apply (le_div_iff₀ (pow_pos hdpos 6)).mpr
      calc
        x^3*d^6 = (d^2*x)^3 := by ring
        _ ≤ s^3 := pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) hx0) hdx _
        _ ≤ s^7 := pow_le_pow_right₀ hs (by decide)
    · apply (le_div_iff₀ (pow_pos hdpos 6)).mpr
      have h1 : d^4*a ≤ s^4*s :=
        mul_le_mul (pow_le_pow_left₀ hd0 hd _) hva ha0 (pow_nonneg hs0 _)
      calc
        (a*x)*d^6 = (d^4*a)*(d^2*x) := by ring
        _ ≤ (s^4*s)*s := mul_le_mul h1 hdx
          (mul_nonneg (sq_nonneg _) hx0) (mul_nonneg (pow_nonneg hs0 _) hs0)
        _ = s^6 := by ring
        _ ≤ s^7 := pow_le_pow_right₀ hs (by decide)
    · apply (le_div_iff₀ (pow_pos hdpos 6)).mpr
      calc
        b*d^6 ≤ s*s^6 :=
          mul_le_mul hvb (pow_le_pow_left₀ hd0 hd _) (pow_nonneg hd0 _) hs0
        _ = s^7 := by ring
  have hsq : (d^3*y)^2 ≤ (s^5)^2 := calc
    _ = d^6*y^2 := by ring
    _ ≤ d^6*(s^2*M) := mul_le_mul_of_nonneg_left hy (pow_nonneg hd0 _)
    _ = s^2*(d^6*M) := by ring
    _ ≤ s^2*s^7 := mul_le_mul_of_nonneg_left hM (sq_nonneg _)
    _ = s^9 := by ring
    _ ≤ s^10 := pow_le_pow_right₀ hs (by decide)
    _ = _ := by ring
  exact ⟨hdx,le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (pow_nonneg hs0 5) hsq⟩
end OAI.NumberTheory.RankCircuits.EC.Geo
end
end Conjectures.Bsd.ClosureErArithmeticRoot.EcExistLocal
end
section
namespace Conjectures.Bsd.ClosureErArithmeticRoot.EcExistLocal
noncomputable section
namespace OAI.NumberTheory.RankCircuits.EC.Model
private lemma param_key {a b : ℤ} {x y u v X Y m t : ℂ}
    (h : Chord a x y u v X Y m) (hxy : On a b x y) (ht : t = y-m*x) :
    -(x*v*Y + u*y*Y - X*y*v) = 2*a*m*t - 3*b*m^2 := by
  have dy : y = m*x + t := by rw [ht]; ring
  have dv : v = m*u + t := by linear_combination h.slope - ht
  have dY : Y = -(m*X + t) := by linear_combination h.last + ht
  have prod := h.prod hxy
  have pair := h.pair
  rw [←ht] at prod pair
  rw [dy,dv,dY]
  linear_combination 3*m^2*prod + 2*m*t*pair + t^2*h.sum
private lemma small_power {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) (k : ℕ) :
    r^(k+1) < 1 := by
  calc
    _ = r * r^k := by rw [pow_succ,mul_comm]
    _ ≤ r*1 := mul_le_mul_of_nonneg_left
      (by simpa only [one_pow] using pow_le_pow_left₀ hr0 hr.le k) hr0
    _ < 1 := by simpa only [mul_one] using hr
private lemma close_norm_eq (V : AbsoluteValue ℂ ℝ) [Mist.Ultra V]
    {a b : ℂ} (hd : V (a-b) < V a) : V a = V b := by
  rcases (Mist.Ultra.sub V a b).2.1 with hb|he
  · have h : V (a-b+b) ≤ max (V (a-b)) (V b) := Mist.Ultra.na _ _
    rw [sub_add_cancel,max_eq_left hb] at h
    exact ((not_lt_of_ge h) hd).elim
  · exact he
private lemma param_bound {a b : ℤ} {x y u v X Y m : ℂ}
    (h : Chord a x y u v X Y m) (hxy : On a b x y)
    (V : AbsoluteValue ℂ ℝ) [Mist.Ultra V] (r : ℝ) (hr0 : 0 ≤ r) (hr : r < 1)
    (hx : 1 ≤ r^2 * V x) (hu : 1 ≤ r^2 * V u) (hX : 1 ≤ r^2 * V X)
    (hy : V y ^2 = V x^3) (hv : V v ^2 = V u^3) (hY : V Y ^2 = V X^3) :
    V (x/y + u/v - X/Y) ≤ r^5 := by
  have r2lt : r^2 < 1 := small_power hr0 hr 1
  have large {z : ℂ} (hz : 1 ≤ r^2*V z) : 1 < V z := by
    by_contra! h
    have hle := mul_le_mul_of_nonneg_left h (sq_nonneg r)
    rw [mul_one] at hle
    exact (not_lt_of_ge (hz.trans hle)) r2lt
  have nonzero_y {z t : ℂ} (hz : 1 ≤ r^2*V z)
      (ht : V t^2 = V z^3) : t ≠ 0 := by
    intro he
    have ht' : (0:ℝ) = V z^3 := by simpa [he] using ht
    exact (ne_of_gt (pow_pos (zero_lt_one.trans (large hz)) 3)) ht'.symm
  obtain ⟨ny,nv,nY⟩ : y ≠ 0 ∧ v ≠ 0 ∧ Y ≠ 0 :=
    ⟨nonzero_y hx hy,nonzero_y hu hv,nonzero_y hX hY⟩
  obtain ⟨t,ht⟩ : ∃ t, t = y-m*x := ⟨_,rfl⟩
  rw [show x/y + u/v - X/Y = -(2*a*m*t - 3*b*m^2)/(y*v*Y) by
    rw [←param_key h hxy ht]
    field_simp]
  have prod := h.prod hxy
  rw [←ht] at prod
  have largeProd : 1 < V (x*u*X) := by
    rw [map_mul,map_mul]
    calc
      1 < V x := large hx
      _ = V x*1 := by rw [mul_one]
      _ ≤ V x*V u := mul_le_mul_of_nonneg_left (large hu).le (V.nonneg _)
      _ = V x*V u*1 := by rw [mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left (large hX).le (mul_nonneg (V.nonneg _) (V.nonneg _))
  have tt : t^2 = x*u*X + (b:ℂ) := by linear_combination -prod
  have q0 := (Mist.Ultra.add V (x*u*X) (b:ℂ)).2.2.resolve_left
    (not_le_of_gt ((Mist.Ultra.int V b).trans_lt largeProd))
  rw [←tt,map_pow,map_mul,map_mul] at q0
  have q : V t^2 = V x*V u*V X := q0
  have p : V (y*v*Y) = V t^3 := by
    apply (pow_left_inj₀ (V.nonneg _) (pow_nonneg (V.nonneg _) 3) (by decide : 2 ≠ 0)).mp
    calc
      _ = V y^2 * V v^2 * V Y^2 := by rw [map_mul,map_mul]; ring
      _ = (V x*V u*V X)^3 := by rw [hy,hv,hY]; ring
      _ = _ := by rw [←q]; ring
  have pairBound {z z' : ℂ} (hz : 1 ≤ r^2*V z) (hz' : 1 ≤ r^2*V z') :
      1 ≤ r^4*V z*V z' := by
    calc
      _ ≤ (r^2*V z)*(r^2*V z') := by
        simpa only [one_mul] using mul_le_mul hz hz' zero_le_one (zero_le_one.trans hz)
      _ = _ := by ring
  have bx : V x ≤ (r^2*V t)^2 := by
    calc
      V x = V x*1 := by rw [mul_one]
      _ ≤ V x*(r^4*V u*V X) := mul_le_mul_of_nonneg_left (pairBound hu hX) (V.nonneg _)
      _ = _ := by rw [mul_pow,q]; ring
  have bu : V u ≤ (r^2*V t)^2 := by
    calc
      V u = V u*1 := by rw [mul_one]
      _ ≤ V u*(r^4*V x*V X) := mul_le_mul_of_nonneg_left (pairBound hx hX) (V.nonneg _)
      _ = _ := by rw [mul_pow,q]; ring
  have bX : V X ≤ (r^2*V t)^2 := by
    calc
      V X = V X*1 := by rw [mul_one]
      _ ≤ V X*(r^4*V x*V u) := mul_le_mul_of_nonneg_left (pairBound hx hu) (V.nonneg _)
      _ = _ := by rw [mul_pow,q]; ring
  have sm : m^2 = X+x+u := by linear_combination -h.sum
  have hm : V m^2 ≤ max (max (V X) (V x)) (V u) := by
    rw [←map_pow,sm]
    have hinner : V (X+x) ≤ max (V X) (V x) := Mist.Ultra.na _ _
    have hout : V (X+x+u) ≤ max (V (X+x)) (V u) := Mist.Ultra.na _ _
    exact hout.trans (max_le_max hinner le_rfl)
  have b1 : V m ≤ r^2*V t :=
    le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0)
      (mul_nonneg (sq_nonneg r) (V.nonneg t)) (hm.trans (max_le (max_le bX bx) bu))
  have triple : 1 ≤ (r^2*V x)*(r^2*V u)*(r^2*V X) := by
    have hxu : 1 ≤ (r^2*V x)*(r^2*V u) := by
      simpa only [one_mul] using mul_le_mul hx hu zero_le_one (zero_le_one.trans hx)
    simpa only [one_mul] using mul_le_mul hxu hX zero_le_one (zero_le_one.trans hxu)
  have hs : (1:ℝ)^2 ≤ (r^3*V t)^2 := by
    rw [one_pow,mul_pow,q]
    convert triple using 1
    ring
  have b2 : 1 ≤ r^3*V t := le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0)
    (mul_nonneg (pow_nonneg hr0 3) (V.nonneg t)) hs
  have tpos : 0 < V t := by
    apply lt_of_le_of_ne (V.nonneg _)
    intro he
    rw [←he,mul_zero] at b2
    norm_num at b2
  have hAc : V ((2:ℂ)*a) ≤ 1 := by
    rw [map_mul]
    simpa using mul_le_mul (Mist.Ultra.num V 2) (Mist.Ultra.int V a) (V.nonneg _) zero_le_one
  have hBc : V ((3:ℂ)*b) ≤ 1 := by
    rw [map_mul]
    simpa using mul_le_mul (Mist.Ultra.num V 3) (Mist.Ultra.int V b) (V.nonneg _) zero_le_one
  have hmT : V m ≤ V t := b1.trans (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right r2lt.le (V.nonneg t))
  have hm1 : V m*V t ≤ r^2*(V t)^2 := by
    calc
      _ ≤ (r^2*V t)*V t := mul_le_mul_of_nonneg_right b1 (V.nonneg _)
      _ = _ := by ring
  have hm2 : V m^2 ≤ r^2*(V t)^2 := by
    calc
      _ = V m*V m := sq _
      _ ≤ V m*V t := mul_le_mul_of_nonneg_left hmT (V.nonneg _)
      _ ≤ _ := hm1
  have hA : V (2*a*m*t) ≤ r^2*(V t)^2 := by
    rw [map_mul,map_mul]
    calc
      _ ≤ (1*V m)*V t := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hAc (V.nonneg m)) (V.nonneg t)
      _ ≤ _ := by simpa only [one_mul] using hm1
  have hB : V (3*b*m^2) ≤ r^2*(V t)^2 := by
    rw [map_mul,map_pow]
    calc
      _ ≤ 1*V m^2 := mul_le_mul_of_nonneg_right hBc (sq_nonneg _)
      _ ≤ _ := by simpa only [one_mul] using hm2
  have hnum : V (2*a*m*t - 3*b*m^2) ≤ max (V (2*a*m*t)) (V (3*b*m^2)) := by
    simpa only [sub_eq_add_neg,V.map_neg] using
      (show V (2*a*m*t + -(3*b*m^2)) ≤
        max (V (2*a*m*t)) (V (-(3*b*m^2))) from Mist.Ultra.na _ _)
  rw [map_div₀,V.map_neg,p]
  apply (div_le_iff₀ (pow_pos tpos 3)).mpr
  calc
    _ ≤ _ := hnum
    _ ≤ r^2*(V t)^2 := max_le hA hB
    _ = r^2*(V t)^2 * 1 := by rw [mul_one]
    _ ≤ r^2*(V t)^2 * (r^3*V t) :=
      mul_le_mul_of_nonneg_left b2 (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    _ = _ := by ring
variable (E : Model) (w : World)
def param (P) := E.T.x P / E.T.y P
@[simp] lemma param_zero : E.param 0 = 0 := by simp [param]
@[simp] lemma param_neg (P) : E.param (-P) = -E.param P := by simp [param,div_neg]
section
variable [Mist.Ultra w.v]
private lemma small_coords {P : Pt} (ne : P ≠ 0) (hp : E.rho w P < 1) :
    E.rho w P^2 * w.v (E.T.x P) = 1 ∧ E.rho w P^3 * w.v (E.T.y P) = 1 := by
  have hx := E.rho_x w ne
  have hy := E.rho_y w ne
  have h2 : E.rho w P^2 < 1 := small_power (E.rho_nonneg w P) hp 1
  have h3 : E.rho w P^3 < 1 := small_power (E.rho_nonneg w P) hp 2
  have xgt : 1 < w.v (E.T.x P) := by
    by_contra! h
    rw [max_eq_left h,mul_one] at hx
    exact h2.ne hx
  have ygt : 1 < w.v (E.T.y P) := by
    by_contra! h
    rw [max_eq_left h,mul_one] at hy
    exact h3.ne hy
  exact ⟨by simpa only [max_eq_right xgt.le] using hx,
    by simpa only [max_eq_right ygt.le] using hy⟩
lemma v_param {P} (hp : E.rho w P < 1) : w.v (E.param P) = E.rho w P := by
  rcases eq_or_ne P 0 with rfl|ne
  · simp
  obtain ⟨hx,hy⟩ := small_coords E w ne hp
  have hy0 : w.v (E.T.y P) ≠ 0 := by
    intro h
    rw [h,mul_zero] at hy
    norm_num at hy
  rw [param,map_div₀]
  apply (div_eq_iff hy0).mpr
  apply mul_left_cancel₀ (pow_ne_zero 2 (E.rho_pos w ne).ne')
  calc
    _ = 1 := hx
    _ = _ := by rw [←hy]; ring
lemma param_add {P Q} {r : ℝ} (hp : E.rho w P ≤ r) (hq : E.rho w Q ≤ r) (hr : r < 1) :
    w.v (E.param P + E.param Q - E.param (P+Q)) ≤ r^5 := by
  have hr0 := (E.rho_nonneg w P).trans hp
  rcases eq_or_ne P 0 with rfl|np
  · simpa using pow_nonneg hr0 5
  rcases eq_or_ne Q 0 with rfl|nq
  · simpa using pow_nonneg hr0 5
  rcases eq_or_ne (P+Q) 0 with e|ne
  · rw [e,eq_neg_of_add_eq_zero_left e]
    simpa using pow_nonneg hr0 5
  have bounds {S} (h : E.rho w S ≤ r) (n : S ≠ 0) :
      1 ≤ r^2 * w.v (E.T.x S) ∧ w.v (E.T.y S)^2 = w.v (E.T.x S)^3 := by
    obtain ⟨hx,hy⟩ := small_coords E w n (h.trans_lt hr)
    have hs := pow_le_pow_left₀ (E.rho_nonneg w S) h 2
    refine ⟨hx.symm.trans_le (mul_le_mul_of_nonneg_right hs (w.v.nonneg _)),?_⟩
    apply mul_left_cancel₀ (pow_ne_zero 6 (E.rho_pos w n).ne')
    calc
      _ = (E.rho w S^3 * w.v (E.T.y S))^2 := by ring
      _ = 1 := by rw [hy,one_pow]
      _ = (E.rho w S^2 * w.v (E.T.x S))^3 := by rw [hx,one_pow]
      _ = _ := by ring
  obtain ⟨x,y⟩ := bounds hp np
  obtain ⟨u,v⟩ := bounds hq nq
  obtain ⟨X,Y⟩ := bounds ((E.rho_ultra w P Q).trans (max_le hp hq)) ne
  exact param_bound (E.chord np nq ne) (E.on np) _ _ hr0 hr x u X y v Y
lemma param_nsmul {P} (hp : E.rho w P < 1) (n : ℕ) :
    w.v (n * E.param P - E.param (n • P)) ≤ E.rho w P ^ 5 := by
  induction n with
  | zero => simpa using pow_nonneg (E.rho_nonneg w P) 5
  | succ n ih =>
    have b := E.param_add w (E.rho_nsmul_le w n P) le_rfl hp
    rw [Nat.cast_succ,succ_nsmul]
    rw [show (n+1)*E.param P - E.param (n • P+P) =
      (n * E.param P - E.param (n • P)) +
        (E.param (n • P) + E.param P - E.param (n • P+P)) by ring]
    exact (Mist.Ultra.na _ _).trans (max_le ih b)
lemma rho_exact {P} (n : ℕ) (h : E.rho w P ^ 4 < w.v (n:ℂ)) :
    E.rho w (n • P) = w.v (n:ℂ) * E.rho w P := by
  rcases eq_or_ne P 0 with rfl|ne
  · simp
  have hp : E.rho w P < 1 := by
    by_contra! hp
    have h4 : 1 ≤ E.rho w P ^ 4 := by
      simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hp 4
    exact (not_lt_of_ge ((Mist.Ultra.nat w.v n).trans h4)) h
  have herr := E.param_nsmul w hp n
  have hv : E.rho w P ^ 5 < w.v ((n:ℂ)*E.param P) := by
    rw [map_mul,E.v_param w hp]
    calc
      _ = E.rho w P^4 * E.rho w P := by ring
      _ < _ := mul_lt_mul_of_pos_right h (E.rho_pos w ne)
  have he := close_norm_eq w.v (herr.trans_lt hv)
  rw [map_mul,E.v_param w hp,E.v_param w ((E.rho_nsmul_le w n P).trans_lt hp)] at he
  exact he.symm
lemma rho_unit {P} (hp : E.rho w P < 1) {n : ℕ} (hn : w.v (n:ℂ) = 1) :
    E.rho w (n • P) = E.rho w P := by
  have h4 : E.rho w P ^ 4 < w.v (n:ℂ) := by
    rw [hn]
    exact small_power (E.rho_nonneg w P) hp 3
  rw [E.rho_exact w n h4,hn,one_mul]
lemma rho_grid_unit {P} {n : ℕ} (hn : w.v (n:ℂ) = 1) (h : P ∈ grid n) (ne : P ≠ 0) :
    E.rho w P = 1 := by
  by_contra b
  have hp := (E.rho_le_one w P).lt_of_ne b
  have he := E.rho_unit w hp hn
  rw [mem_grid.mp h,rho_zero] at he
  exact (E.rho_pos w ne).ne' he.symm
end
variable {p : Nat.Primes} (e : ℂ ≃+* Cp p)
lemma rho_exact_deep {P} (hp : E.rho (.fin e) P ^ 4 < (p.val:ℝ)⁻¹) (n : ℕ) :
    E.rho (.fin e) (n • P) = (World.fin e).v (n:ℂ) * E.rho (.fin e) P := by
  have pp := p.prop.one_lt
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n.eq_zero_or_pos with rfl|hn
    · simp
    by_cases d : p.val ∣ n
    · obtain ⟨m,rfl⟩ := d
      have lt : m < p.val*m := lt_mul_of_one_lt_left (Nat.pos_of_mul_pos_left hn) pp
      have hdeepm : E.rho (.fin e) (m • P)^4 < (World.fin e).v (p.val:ℂ) := by
        rw [World.v_p]
        exact (pow_le_pow_left₀ (E.rho_nonneg (.fin e) (m • P))
          (E.rho_nsmul_le (.fin e) m P) 4).trans_lt hp
      rw [mul_smul,E.rho_exact (.fin e) p.val hdeepm,ih m lt,Nat.cast_mul,map_mul,mul_assoc]
    · apply E.rho_exact
      rw [(World.v_nat_unit e n).mpr d]
      have pp' : 1 < (p.val:ℝ) := by exact_mod_cast pp
      exact hp.trans_le (by
        rw [←one_div]
        exact (div_le_one (zero_lt_one.trans pp')).mpr pp'.le)
lemma rho_tors {P} (ne : P ≠ 0) (ht : IsOfFinAddOrder P) :
    (p.val:ℝ)⁻¹ ≤ E.rho (.fin e) P ^ 4 := by
  by_contra! lt
  have h := E.rho_exact_deep e lt (addOrderOf P)
  rw [addOrderOf_nsmul_eq_zero,rho_zero] at h
  have unit := (World.fin e).v_nat_both _ ht.addOrderOf_pos.ne'
  have npos : 0 < (addOrderOf P:ℝ) := by exact_mod_cast ht.addOrderOf_pos
  have hvpos := (inv_pos.mpr npos).trans_le unit.2.1
  exact (mul_ne_zero hvpos.ne' (E.rho_pos (.fin e) ne).ne') h.symm
end OAI.NumberTheory.RankCircuits.EC.Model
end
end Conjectures.Bsd.ClosureErArithmeticRoot.EcExistLocal
end
section
namespace Conjectures.Bsd.ClosureErArithmeticRoot.EcExistLocal
noncomputable section
namespace OAI.NumberTheory.RankCircuits.EC.Base
variable (E : Base)
variable {n : ℕ} [NeZero n] {P : Pt}
lemma logN_fin {p : Nat.Primes} (e : ℂ ≃+* Cp p) (hp : P ∈ E.level n) :
    E.logN (.fin e) P = 0 := by
  apply mul_left_cancel₀ (pow_ne_zero 2 (show (n : ℝ) ≠ 0 by exact_mod_cast NeZero.ne n))
  rw [←E.logN_nsmul, mul_zero]
  exact E.fin_seed _ _ hp
end OAI.NumberTheory.RankCircuits.EC.Base
end
end Conjectures.Bsd.ClosureErArithmeticRoot.EcExistLocal
end
section
namespace Conjectures.Bsd.ClosureErArithmeticRoot.EcExistLocal
noncomputable section
namespace OAI.NumberTheory.RankCircuits.EC
open Aut
variable {p : Nat.Primes} {S : Subfield ℂ} {e : ℂ ≃+* Cp p} {g : G} {n : ℕ}
namespace Aut
def Inertia (S : Subfield ℂ) (e : ℂ ≃+* Cp p) (g : G) : Prop :=
  ∀ x ∈ S, (World.fin e).v x ≤ 1 → (World.fin e).v (g x - x) < 1
lemma unramified [NumberField S]
    (h : ∀ (e : ℂ ≃+* Cp p) g, Inertia S e g → g ∈ fixes S) :
    UnramifiedAt S p := by
  have : Countable S := Cardinal.mk_le_aleph0_iff.mp
    ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ _).trans (max_le Cardinal.mk_le_aleph0 le_rfl))
  intro V σ a
  obtain ⟨e,he⟩ := extend_pair_Cp S.subtype V
  obtain ⟨g,hg⟩ := extend_pair S.subtype (S.subtype.comp σ.toRingHom)
  have f := h e g (by
    intro x hx
    change ‖e (S.subtype ⟨x,hx⟩)‖ ≤ 1 → ‖e (g (S.subtype ⟨x,hx⟩) - S.subtype ⟨x,hx⟩)‖ < 1
    rw [map_sub,he,hg,RingHom.comp_apply,he]
    exact a _)
  exact AlgEquiv.ext fun x => Subtype.ext ((hg x).symm.trans (f _ x.property))
lemma unity_close (hn : (World.fin e).v (n:ℂ) = 1) {z : ℂ} (hz : z ^ n = 1) (hc : (World.fin e).v (z-1) < 1) :
    z = 1 := by
  have hzle : (World.fin e).v z ≤ 1 := by
    have h := World.v_add (World.fin e) (z-1) 1
    rw [sub_add_cancel,World.loss_fin,one_mul,map_one,max_eq_right hc.le] at h
    exact h
  have h (k : ℕ) : (World.fin e).v ((∑ i ∈ Finset.range k, z ^ i) - k) < 1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [geom_sum_succ]
      rw [show ∀ S : ℂ, z * S + 1 - (k.succ:ℂ) = (S-k) * z + k*(z-1) by
        intro S; push_cast; ring]
      let A : ℂ := (∑ i ∈ Finset.range k, z^i) - k
      have hA : (World.fin e).v A < 1 := ih
      have hk : (World.fin e).v (k:ℂ) ≤ 1 := by
        rw [World.v_nat_fin]
        exact IsUltrametricDist.norm_natCast_le_one _ k
      have hAz : (World.fin e).v (A*z) < 1 := by
        rw [map_mul]
        calc
          _ ≤ (World.fin e).v A * 1 := mul_le_mul_of_nonneg_left hzle ((World.fin e).v.nonneg A)
          _ < 1 := by simpa only [mul_one] using hA
      have hK : (World.fin e).v ((k:ℂ)*(z-1)) < 1 := by
        rw [map_mul]
        calc
          _ ≤ 1 * (World.fin e).v (z-1) := mul_le_mul_of_nonneg_right hk ((World.fin e).v.nonneg (z-1))
          _ < 1 := by simpa only [one_mul] using hc
      change (World.fin e).v (A*z + (k:ℂ)*(z-1)) < 1
      have hadd : (World.fin e).v (A*z + (k:ℂ)*(z-1)) ≤
          max ((World.fin e).v (A*z)) ((World.fin e).v ((k:ℂ)*(z-1))) := by
        simpa only [World.loss_fin,one_mul] using World.v_add (World.fin e) (A*z) ((k:ℂ)*(z-1))
      exact hadd.trans_lt (max_lt hAz hK)
  by_contra he
  simpa [geom_sum_eq he,hz,hn] using h n
lemma Inertia.radical (h : Inertia S e g) (hn : (World.fin e).v (n:ℂ) = 1)
    {x : ℂ} (xs : x ∈ S) (unit : (World.fin e).v x = 1)
    (hx : (g x / x) ^ n = 1) : g x = x := by
  have nz : x ≠ 0 := by
    intro hx0
    rw [hx0,map_zero] at unit
    norm_num at unit
  rw [← div_eq_one_iff_eq nz]
  apply unity_close hn hx
  rw [div_sub_one nz,map_div₀,unit,div_one]
  exact h x xs unit.le
lemma Inertia.radical_normalize (h : Inertia S e g) (hn : (World.fin e).v (n:ℂ) = 1)
    {x : ℂ} (xs : x ∈ S) (hx : (g x / x) ^ n = 1) (nz : x ≠ 0)
    {a : ℂ} (am : a ∈ S) (norm : (World.fin e).v a = (World.fin e).v x) (fixed : g a = a) :
    g x = x := by
  have an : a ≠ 0 := by
    intro ha
    have h0 : (World.fin e).v x = 0 := by rw [←norm,ha,map_zero]
    exact nz ((World.fin e).v.eq_zero.mp h0)
  have unit : (World.fin e).v (x/a) = 1 := by
    rw [map_div₀,norm,div_self ((World.fin e).v.pos nz).ne']
  have he : g (x/a) / (x/a) = g x / x := by rw [map_div₀,fixed,div_div_div_cancel_right₀ an]
  rw [← div_eq_one_iff_eq nz, ← he]
  exact (div_eq_one_iff_eq (div_ne_zero nz an)).mpr
    (h.radical hn (S.div_mem xs am) unit (by rwa [he]))
lemma Inertia.integral (h : Inertia S e g) {x : ℂ} (xs : x ∈ S) :
    (World.fin e).v (g x) ≤ 1 ↔ (World.fin e).v x ≤ 1 := by
  constructor
  · intro b
    by_contra! hx
    have hxi : (World.fin e).v (x⁻¹) < 1 := by
      rw [map_inv₀,←one_div]
      exact (div_lt_one (zero_lt_one.trans hx)).mpr hx
    have c := h _ (S.inv_mem xs) hxi.le
    rw [map_inv₀] at c
    have ng : g x ≠ 0 := by
      intro h0
      rw [(map_eq_zero g).mp h0,map_zero] at hx
      norm_num at hx
    have hg := World.v_add (World.fin e) ((g x)⁻¹-x⁻¹) x⁻¹
    rw [sub_add_cancel,World.loss_fin,one_mul] at hg
    have hgi : (World.fin e).v ((g x)⁻¹) < 1 := hg.trans_lt (max_lt c hxi)
    rw [map_inv₀,←one_div] at hgi
    exact (not_lt_of_ge b) ((div_lt_one ((World.fin e).v.pos ng)).mp hgi)
  · intro b
    have hg := World.v_add (World.fin e) (g x-x) x
    rw [sub_add_cancel,World.loss_fin,one_mul] at hg
    exact hg.trans (max_le (h x xs b).le b)
end Aut
namespace Base
variable {E : Base}
lemma inertia_point (h : Inertia (E.field n) e g) (good : E.Good p)
    (hn : (World.fin e).v (n:ℂ) = 1) {P} (hp : P ∈ E.level n) :
    E.auto g P = P := by
  rw [← sub_eq_zero]
  by_contra ne
  have u := E.rho_grid_unit (World.fin e) hn (E.drift_grid g hp) ne
  have x := E.in_field (.x _ hp)
  have y := E.in_field (.y _ hp)
  have eq : E.rho (World.fin e) (E.auto g P) = 1 ↔ E.rho (World.fin e) P = 1 := by
    rw [Model.rho_eq_one,Model.rho_eq_one,E.auto_x,h.integral x]
    simp
  have hmax : 1 ≤ max (E.rho (World.fin e) (E.auto g P)) (E.rho (World.fin e) P) := by
    simpa only [u,World.loss_fin,one_mul] using (E.rho_sub_rules (World.fin e) (E.auto g P) P).1
  have r : E.rho (World.fin e) P = 1 := by
    by_contra hnP
    have hnQ : E.rho (World.fin e) (E.auto g P) ≠ 1 := fun h => hnP (eq.mp h)
    exact (not_lt_of_ge hmax) (max_lt
      ((E.rho_le_one (World.fin e) (E.auto g P)).lt_of_ne hnQ)
      ((E.rho_le_one (World.fin e) P).lt_of_ne hnP))
  have lo := E.xy_lower (World.fin e) (eq.mpr r) r
  rw [good.unit,u,E.auto_x,E.auto_y] at lo
  obtain ⟨bx,by'⟩ := E.xy_int (World.fin e) r
  simp only [Real.sqrt_one,one_mul] at lo
  exact (not_lt_of_ge lo) (max_lt (h _ x bx) (h _ y by'))
namespace Tune
variable {ι : Type} (T : Tune E ι) [NeZero n]
include T
lemma inertia_lead (h : Inertia (E.field n) e g) (good : E.Good p)
    (hn : (World.fin e).v (condN n:ℂ) = 1) {z} (hz : pr z ∈ E.level n)
    (hp : E.auto g (pr z) = pr z) :
    g (E.T.lead z) = E.T.lead z := by
  rcases eq_or_ne (pr z) 0 with zero|ne
  · rw [E.T.lead_of_period zero]
    rcases sq_eq_one_iff.mp (eps_sq zero) with e|e <;> simp [e]
  have norm : (World.fin e).v (E.T.lead z) = E.rho (World.fin e) (pr z) := by
    rw [E.T.lead_of_ne ne,E.metric,E.logN_fin _ hz,Real.exp_zero,mul_one,E.delta_good _ good]
  have pow := T.diagonal_pow hz hp
  have mem := E.in_field (.lead _ hz)
  rcases (E.rho_le_one (World.fin e) (pr z)).eq_or_lt with eq|lt
  · exact h.radical hn mem (norm.trans eq) pow
  refine h.radical_normalize hn mem pow (E.T.lead_ne _) ?_
    ((E.v_param (World.fin e) lt).trans norm.symm) ?_
  · exact (E.field n).div_mem (E.in_field (.x _ hz)) (E.in_field (.y _ hz))
  · rw [Model.param,map_div₀,← E.auto_x,← E.auto_y,hp]
lemma inertia (h : Inertia (E.field n) e g)
    (hp : p ∉ E.bad) (cop : Nat.Coprime p.val n) :
    g ∈ E.Fix n := by
  have good := E.clean_good p hp
  have hn := (World.v_nat_unit e n).mpr (p.prop.coprime_iff_not_dvd.mp cop)
  have two := (World.v_nat_unit e 2).mpr
    (Nat.not_dvd_of_pos_of_lt (by decide) (lt_of_lt_of_le (by decide) good.1))
  have hd : (World.fin e).v (condN n:ℂ) = 1 := by
    rw [condN,Nat.cast_mul,Nat.cast_pow,map_mul,map_pow,two,hn]; simp
  refine E.mem_Fix ?_ ?_ (fun _ => inertia_point h good hn)
    (fun _ hz => T.inertia_lead h good hd hz (inertia_point h good hn hz))
  · have unit : (World.fin e).v E.root ^ 2 = 1 := by
      rw [← map_pow,E.root_sq]
      exact (World.v_int_unit ..).mpr (E.clean_rad _ hp)
    have uroot : (World.fin e).v E.root = 1 :=
      (pow_left_inj₀ ((World.fin e).v.nonneg E.root) zero_le_one (by decide : 2 ≠ 0)).mp
        (by simpa only [one_pow] using unit)
    apply h.radical two (E.in_field .root) uroot
    rw [div_pow,← map_pow,E.root_sq,map_intCast,div_self]
    exact_mod_cast E.rad_ne
  · intro z hz
    apply h.radical hd (E.in_field (.unity _ hz)) (World.v_of_pow (World.fin e) (NeZero.pos _) hz)
    rw [div_pow,← map_pow,hz,map_one,div_one]
lemma unr [Finite ι] (hp : p ∉ E.bad) (cop : Nat.Coprime p.val n) :
    UnramifiedAt (E.field n) p :=
  have := (T.arithmetic n).1
  unramified (fun _ _ h => T.inertia h hp cop)
end Tune
end Base
end OAI.NumberTheory.RankCircuits.EC
end
end Conjectures.Bsd.ClosureErArithmeticRoot.EcExistLocal
end
section
namespace Conjectures.Bsd.ClosureErArithmeticRoot.EcExistLocal
noncomputable section
namespace OAI.NumberTheory.RankCircuits.EC.Base
def inflate (E : Base) (D : ℕ) (h : E.C ≤ D) : Base :=
  { E with
    C := D
    C_large := E.C_large.trans h
    C_dom := E.C_dom.trans h
    bad_le := fun p hp => (E.bad_le p hp).trans h
    dense := fun v =>
      let ⟨P,hp,d⟩ := E.dense v
      ⟨P,hp,d.trans (by exact_mod_cast h)⟩
    sep := fun p hp g P ne ht =>
      (one_div_le_one_div_of_le (by exact_mod_cast E.C_pos)
        (by exact_mod_cast h)).trans (E.sep p hp g P ne ht) }
namespace Tune
variable {E : Base} {ι : Type} [Finite ι] (T : Tune E ι)
include T
lemma adequate_exists :
    ∃ D, ∃ h : E.C ≤ D, ∀ k, ∃ S, Adequate (E.inflate D h) k S := by
  let n := 32 * E.ℓ
  have hn : 0 < n := Nat.mul_pos (by decide) E.ell.property.pos
  letI : NeZero n := ⟨hn.ne'⟩
  letI : NeZero E.ℓ := ⟨E.ell.property.ne_zero⟩
  let r := 256 + E.ℓ
  let a := (E.Fix n).index
  let D := a * (E.C + r * rate ι)
  have hD : E.C + r * rate ι ≤ D :=
    Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (T.finite_index n))
  refine ⟨D,(Nat.le_add_right ..).trans hD, ?_⟩
  intro k
  let N := n * E.ℓ ^ (k*r)
  have hN : 0 < N := Nat.mul_pos hn (pow_pos E.ell.property.pos _)
  letI : NeZero N := ⟨hN.ne'⟩
  have lev : E.level (fullLevel E k) ≤ E.level N := by
    apply E.level_mono
    change 32 * (E.ℓ ^ k)^32 ∣ n * E.ℓ ^ (k*r)
    refine mul_dvd_mul (dvd_mul_right 32 E.ℓ) ?_
    rw [pow_mul]
    exact pow_dvd_pow _ (by dsimp [r]; omega)
  obtain ⟨nf,gal,deg⟩ := T.arithmetic N
  refine ⟨E.field N, {
    nf := nf
    gal := gal
    unr := ?_
    degree := ?_
    roots := ?_
    root := E.in_field .root
    x := fun _ hp => E.in_field (.x _ (lev hp))
    y := fun _ hp => E.in_field (.y _ (lev hp))
    sigma := ?_
    phase := fun _ _ h h' => T.phase_field (lev h) (lev h') }⟩
  · intro p hp
    have two := p.prop.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2)
        (lt_of_lt_of_le (by decide) (E.clean_large _ hp)))
    have cop := E.clean_coprime hp
    exact T.unr hp (((two.pow_right 5).mul_right cop).mul_right (cop.pow_right _))
  · rw [deg]
    change (E.Fix N).index ∣ D * E.ℓ ^ (k*D)
    have hGrow : (E.Fix N).index ∣ a * E.ℓ ^ ((k*r)*rate ι) :=
      T.growth (show E.ℓ ∣ n from dvd_mul_left E.ℓ 32) (k*r)
    refine hGrow.trans (mul_dvd_mul (dvd_mul_right ..) (pow_dvd_pow _ ?_))
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ ((Nat.le_add_left ..).trans hD)
  · intro z hz
    rw [← pow_mul, ← orderOf_dvd_iff_pow_eq_one] at hz
    have h : orderOf z ∣ N := hz.trans (dvd_mul_left ..)
    exact E.in_field (.unity _ (orderOf_dvd_iff_pow_eq_one.mp
      (dvd_mul_of_dvd_left (dvd_pow h (by decide : (2:ℕ) ≠ 0)) _)))
  · intro z hz
    change E.T.sigma z ∈ _
    rcases eq_or_ne (pr z) 0 with zero|ne
    · rw [(E.T.sigma_eq_zero _).mpr zero]
      exact zero_mem _
    · rw [← E.T.lead_of_ne ne]
      exact E.in_field (.lead _ (lev hz))
lemma exists_env_tuned :
    ∃ F : Env, F.a = E.a ∧ F.b = E.b ∧ F.r = E.r ∧ F.rad = E.rad ∧
      ∃ gen : ι → Z, AddSubgroup.closure (Set.range gen) = F.seed.comap pr ∧
        ∀ z, pr z ∈ F.seed → pr (bar z) = 0 := by
  obtain ⟨D,h,fields⟩ := T.adequate_exists
  choose sub adequate using fields
  exact ⟨⟨E.inflate D h,sub,fun k _ => adequate k⟩,rfl,rfl,rfl,rfl,
    T.gen,T.generates,T.bar_ok⟩
end Tune
end OAI.NumberTheory.RankCircuits.EC.Base
end
end Conjectures.Bsd.ClosureErArithmeticRoot.EcExistLocal
end
