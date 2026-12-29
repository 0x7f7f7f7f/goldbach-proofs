import Mathlib

-- Normalize frequencies by log 5. Distinct monomials of 2 and 3 have distinct rotations.
noncomputable section
namespace TripleFlow
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {A B L ε x y h t : ℝ} {z w u v s : ℂ} {N M m n K : ℕ}

def α : ℝ := Real.log 2 / Real.log 5
def β : ℝ := Real.log 3 / Real.log 5

lemma log5p : 0 < Real.log 5 := Real.log_pos (by norm_num)

lemma posA : 0 < α := div_pos (Real.log_pos (by norm_num)) log5p
lemma posB : 0 < β := div_pos (Real.log_pos (by norm_num)) log5p

lemma unique23 (i j k l r d : ℕ)
    (h : i*Real.log 2+j*Real.log 3+r*Real.log 5 =
      k*Real.log 2+l*Real.log 3+d*Real.log 5) : i=k ∧ j=l := by
  have H : (2:ℝ)^i*3^j*5^r = 2^k*3^l*5^d := by
    apply Real.log_injOn_pos (by exact Set.mem_Ioi.mpr (by positivity)) (by exact Set.mem_Ioi.mpr (by positivity))
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity)]
    simp only [Real.log_pow]
    exact h
  have H' : (2:ℕ)^i*3^j*5^r = 2^k*3^l*5^d := by exact_mod_cast H
  have g (a : ℕ) := congrArg (fun b : ℕ => b.factorization a) H'
  have f (a b c : ℕ) : (2^a*3^b*5^c:ℕ).factorization = (2^a:ℕ).factorization + (3^b:ℕ).factorization + (5^c:ℕ).factorization := by
    rw [Nat.factorization_mul (by positivity) (by positivity),Nat.factorization_mul (by positivity) (by positivity)]
  have p3 : Nat.Prime 3 := by decide
  have p5 : Nat.Prime 5 := by decide
  constructor
  · simpa [f,
      Nat.prime_two.factorization_pow,p3.factorization_pow,p5.factorization_pow,
      Finsupp.single_apply] using g 2
  · simpa [f,
      Nat.prime_two.factorization_pow,p3.factorization_pow,p5.factorization_pow,
      Finsupp.single_apply] using g 3

def rot (x : ℝ) : ℂ := Complex.exp (x*Complex.I)

@[simp] lemma rotN (x : ℝ) : ‖rot x‖ = 1 := by simp [rot,Complex.norm_exp]
lemma rotA (x y : ℝ) : rot (x+y) = rot x * rot y := by simp [rot,add_mul,Complex.exp_add]
lemma rotP (x : ℝ) (m : ℕ) : rot x ^ m = rot (m*x) := by
  simp [rot, mul_assoc,Complex.exp_nat_mul]

def step (x : ℝ) := rot (2*π*x)

lemma uniq (i j k l : ℕ)
    (he : step α ^ i * step β ^ j = step α ^ k * step β ^ l) : i=k ∧ j=l := by
  unfold step at he
  simp only [rotP,← rotA] at he
  unfold rot at he
  have he' := (Complex.exp_eq_one_iff.mp
    (by rw [Complex.exp_sub,he,div_self (Complex.exp_ne_zero _)] :
      Complex.exp (((↑((i:ℝ)*(2*π*α)+j*(2*π*β)):ℂ)*Complex.I) -
      (↑((k:ℝ)*(2*π*α)+l*(2*π*β)):ℂ)*Complex.I) = 1))
  obtain ⟨d,hd⟩ := he'
  have hm := congrArg Complex.im hd
  simp at hm
  have hx : i*α+j*β-(k*α+l*β)=(d:ℝ) := by
    apply mul_left_cancel₀ Real.pi_ne_zero
    linear_combination hm/2
  unfold α β at hx
  have hp := log5p
  field_simp at hx
  cases d with
  | ofNat q =>
    change _ = _ * ((q:ℤ):ℝ) at hx
    apply unique23 i j k l 0 q
    push_cast at hx ⊢
    linarith
  | negSucc q =>
    apply unique23 i j k l (q+1) 0
    push_cast at hx ⊢
    linarith
end TripleFlow
end

-- A direct two frequency density argument via mean squares of products of finite geometric sums.
noncomputable section
namespace TripleFlow
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {A B L ε x y h t : ℝ} {z w u v s : ℂ} {N M m n K : ℕ}

lemma geom_bd (hz : ‖z‖ = 1) (N : ℕ) :
    ‖∑ i ∈ range N, z^i‖ * ‖z-1‖ ≤ 2 := by
  rw [← norm_mul,geom_sum_mul]
  exact (norm_sub_le _ _).trans (by simp [hz]; norm_num)

lemma decay (hz : ‖z‖ = 1) (h : z ≠ 1) :
    Tendsto (fun N : ℕ => (∑ i ∈ range N, z^i) / (N:ℂ)) atTop (𝓝 0) := by
  have h0 := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_)
    (show Tendsto (fun N : ℕ => (2/‖z-1‖)/(N:ℝ)) atTop (𝓝 0) from
      ht.const_div_atTop _)
  rw [norm_div,Complex.norm_natCast]
  exact div_le_div_of_nonneg_right ((le_div_iff₀ h0).mpr (geom_bd hz N)) (by positivity)

lemma cross (hz : ‖z‖=1) (hw : ‖w‖=1) (u v : ℂ) :
    Tendsto (fun N : ℕ =>
      (∑ i ∈ range N, (u*z^i) * conj (v*w^i)) / (N:ℂ)) atTop
        (𝓝 (if z=w then u * conj v else 0)) := by
  have hc : w * conj w = 1 := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hw];simp
  by_cases e : z=w
  · subst z
    rw [ite_eq_left rfl]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hn : (N:ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    simp only [map_mul,map_pow,mul_mul_mul_comm u _ (conj v),← mul_pow,hc,one_pow,mul_one,
      sum_const,card_range,nsmul_eq_mul]
    field_simp
  · rw [ite_eq_right e]
    have he : z * conj w ≠ 1 := fun h =>
      e (mul_right_cancel₀ (show conj w ≠ 0 from
        norm_ne_zero_iff.mp (by simp [hw])) (h.trans hc.symm))
    have ht := (decay (by rw [norm_mul,Complex.norm_conj,hz,hw,mul_one]) he).const_mul (u*conj v)
    rw [mul_zero] at ht
    simp only [map_mul,map_pow,mul_mul_mul_comm u _ (conj v),← mul_pow,
      ← mul_sum,mul_div_assoc]
    exact ht
end TripleFlow
end

noncomputable section
namespace TripleFlow
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {A B L ε x y h t : ℝ} {z w u v s : ℂ} {N M m n K : ℕ}

lemma energy {ι : Type} (S : Finset ι) (f g : ι → ℂ)
    (h : Function.Injective g) (hg : ∀ i, ‖g i‖ = 1)
    (hb : ∀ n : ℕ, ‖∑ i ∈ S, f i * g i ^ n‖ ≤ B) :
    ∑ i ∈ S, ‖f i‖^2 ≤ B^2 := by
  have ht := tendsto_finsetSum S (fun i _ => tendsto_finsetSum S
    (fun j _ => cross (hg i) (hg j) (f i) (f j)))
  have H (i : ι) (hi : i ∈ S) :
      (∑ j ∈ S, if g i=g j then f i * conj (f j) else 0) = (‖f i‖^2:ℝ) := by
    simp [h.eq_iff, hi,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rw [sum_congr rfl H] at ht
  have hr := (Complex.continuous_re.tendsto _).comp ht
  rw [← Complex.ofReal_sum,Complex.ofReal_re] at hr
  refine le_of_tendsto hr ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  let F := fun n : ℕ => ∑ i ∈ S, f i * g i ^ n
  have eq : ∑ i ∈ S, ∑ j ∈ S,
      (∑ n ∈ range N, (f i * g i^n) * conj (f j * g j^n))/(N:ℂ) =
      (∑ n ∈ range N, ((‖F n‖^2:ℝ):ℂ))/(N:ℂ) := by
    simp only [← sum_div]
    simp only [sum_comm (s := S) (t := range N)]
    congr 1
    refine sum_congr rfl fun n _ => ?_
    rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
    simp only [F,map_sum,sum_mul,mul_sum]
    exact sum_comm
  simp only [Function.comp_apply,eq]
  rw [← Complex.ofReal_sum,← Complex.ofReal_natCast,← Complex.ofReal_div,Complex.ofReal_re,
    div_le_iff₀ (by exact_mod_cast hN : 0<(N:ℝ))]
  simpa [mul_comm] using (sum_le_sum (s := range N)
    fun n _ => pow_le_pow_left₀ (norm_nonneg _) (hb n) 2)
end TripleFlow
end

noncomputable section
namespace TripleFlow
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {A B L ε x y h t : ℝ} {z w u v s : ℂ} {N M m n K : ℕ}

def num (M i : ℕ) : ℝ :=
  (((range M ×ˢ range M).filter (fun p => p.1+p.2=i)).card:ℝ)

lemma mapped (M : ℕ) (p : ℕ × ℕ) (hp : p ∈ range M ×ˢ range M) :
    p.1+p.2 ∈ range (2*M) := by
  simp at hp ⊢
  omega

lemma enumSq (M : ℕ) :
    (M:ℝ)^3 / 2 ≤ ∑ i ∈ range (2*M), num M i ^ 2 := by
  have he : ∑ i ∈ range (2*M), num M i = (M:ℝ)^2 := by
    simpa [num,sq] using
      sum_fiberwise_of_maps_to' (g := fun p : ℕ × ℕ => p.1+p.2) (mapped M)
        (fun _ => (1:ℝ))
  have H := sum_le_sum (s := range (2*M))
    (fun i _ => show (M:ℝ)*num M i - M^2/4 ≤ num M i^2 by
      nlinarith [sq_nonneg (num M i - (M:ℝ)/2)])
  rw [sum_sub_distrib,← mul_sum,he,sum_const,card_range,nsmul_eq_mul] at H
  push_cast at H
  linarith

def geom (M : ℕ) (z : ℂ) := ∑ i ∈ range M, z^i

lemma expanded (M : ℕ) (z : ℂ) :
    geom M z ^ 2 = ∑ i ∈ range (2*M), (num M i:ℂ) * z^i := by
  have he := sum_fiberwise_of_maps_to' (g := fun p : ℕ × ℕ => p.1+p.2) (mapped M)
    (fun i => z^i)
  simp only [sum_const,nsmul_eq_mul] at he
  rw [geom,sq]
  simpa [num,sum_product,pow_add,← mul_sum,← sum_mul] using he.symm

lemma geom_unit (hz : ‖z‖ = 1) (M : ℕ) : ‖geom M z‖ ≤ M := by
  exact (norm_sum_le _ _).trans (by simp [hz])

lemma geom_small (hz : ‖z‖ = 1) (he : 0 < ε) (hd : ε ≤ ‖z-1‖) (M : ℕ) :
    ‖geom M z‖ ≤ 2 / ε :=
  (le_div_iff₀ he).mpr ((mul_le_mul_of_nonneg_left hd (norm_nonneg _)).trans (geom_bd hz M))
end TripleFlow
end

noncomputable section
namespace TripleFlow
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {A B L ε x y h t : ℝ} {z w u v s : ℂ} {N M m n K : ℕ}

lemma dense_pair (hz : ‖z‖=1) (hw : ‖w‖=1) (he : 0 < ε) :
    ∃ n : ℕ, ‖z * step α ^ n - 1‖ < ε ∧ ‖w * step β ^ n - 1‖ < ε := by
  obtain ⟨M,hM⟩ := exists_nat_gt (2 * (2/ε)^2)
  have hm : 0 < (M:ℝ) := lt_trans (by positivity) hM
  by_contra! bad
  let S := range (2*M) ×ˢ range (2*M)
  let f := fun p : ℕ × ℕ => num M p.1 * z ^ p.1 * (num M p.2 * w ^ p.2)
  let g := fun p : ℕ × ℕ => step α ^ p.1 * step β ^ p.2
  have hg : Function.Injective g := fun p q eq =>
    Prod.ext (uniq _ _ _ _ eq).1 (uniq _ _ _ _ eq).2
  have hf (n : ℕ) : ‖∑ i ∈ S, f i * g i ^ n‖ ≤ ((2/ε)*(M:ℝ))^2 := by
    have h1 : (∑ i ∈ S, f i * g i ^ n) =
        (geom M (z * step α^n) * geom M (w * step β^n))^2 := by
      rw [mul_pow,expanded,expanded,sum_mul,sum_product]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      simp only [f,g,mul_pow,← pow_mul]
      rw [Nat.mul_comm i n,Nat.mul_comm j n]
      ring
    rw [h1,norm_pow,norm_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    have hu : ‖z*step α^n‖=1 := by simp [step,hz]
    have hv : ‖w*step β^n‖=1 := by simp [step,hw]
    by_cases e : ε ≤ ‖z*step α^n-1‖
    · exact mul_le_mul (geom_small hu he e M) (geom_unit hv M) (norm_nonneg _) (by positivity)
    · rw [mul_comm _ (M:ℝ)]
      exact mul_le_mul (geom_unit hu M) (geom_small hv he (bad n (not_le.mp e)) M)
        (norm_nonneg _) hm.le
  have hb := energy S f g hg (by intro i; simp [g,step]) hf
  have hh : (∑ i ∈ range (2*M), num M i ^2)^2 = ∑ i ∈ S, ‖f i‖^2 := by
    rw [sq,sum_mul,sum_product]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp [f,hz,hw,mul_pow]
  rw [← hh] at hb
  have hb' := (sq_le_sq₀ (sum_nonneg (fun _ _ => sq_nonneg _)) (sq_nonneg _)).mp hb
  have hl := mul_lt_mul_of_pos_right hM (sq_pos_of_pos hm)
  linarith [enumSq M]
end TripleFlow
end

-- Finite positive polynomials. The budget bounds each of the three exponents.
noncomputable section
namespace TripleFlow
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {A B L ε x y h t : ℝ} {z w u v s : ℂ} {N M m n K : ℕ}

def Mon (p : ℕ × ℕ × ℕ) (z w v : ℂ) := z^p.1 * w^p.2.1 * v^p.2.2
def Fuel (p : ℕ × ℕ × ℕ) (M : ℕ) : Prop := p.1 ≤ M ∧ p.2.1 ≤ M ∧ p.2.2 ≤ M
def Pack (M : ℕ) (F : ℂ → ℂ → ℂ → ℂ) :=
  ∃ (ι : Type) (S : Finset ι) (p : ι → ℕ × ℕ × ℕ) (a : ι → ℝ),
    (∀ i ∈ S, 0 ≤ a i ∧ Fuel (p i) M) ∧
    ∀ z w v : ℂ, F z w v = ∑ i ∈ S, (a i:ℂ) * Mon (p i) z w v

variable {F G : ℂ → ℂ → ℂ → ℂ}

lemma Pack.mono (hF : Pack M F) (h : M ≤ N) : Pack N F := by
  obtain ⟨ι,S,p,a,ha,e⟩ := hF
  exact ⟨ι,S,p,a,fun i hi =>
    ⟨(ha i hi).1,(ha i hi).2.1.trans h,(ha i hi).2.2.1.trans h,
      (ha i hi).2.2.2.trans h⟩,e⟩

lemma Pack.mul (hF : Pack M F) (hG : Pack N G) :
    Pack (M+N) (fun z w v => F z w v * G z w v) := by
  obtain ⟨ι,S,p,a,ha,e⟩ := hF
  obtain ⟨κ,T,q,b,hb,g⟩ := hG
  refine ⟨ι × κ,S ×ˢ T,fun i => p i.1 + q i.2,fun i => a i.1*b i.2,?_,?_⟩
  · rintro ⟨i,j⟩ hij
    obtain ⟨h1,h2⟩ := mem_product.mp hij
    obtain ⟨h3,h4,h5,h6⟩ := ha i h1
    obtain ⟨h7,h8,h9,h10⟩ := hb j h2
    exact ⟨mul_nonneg h3 h7, Nat.add_le_add h4 h8,Nat.add_le_add h5 h9,Nat.add_le_add h6 h10⟩
  · intro z w v
    dsimp only
    rw [e,g,sum_product,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [Mon,Prod.fst_add,Prod.snd_add,pow_add,Complex.ofReal_mul]
    ring

lemma Pack.add (hF : Pack M F) (hG : Pack N G) :
    Pack (M+N) (fun z w v => F z w v + G z w v) := by
  obtain ⟨ι,S,p,a,ha,e⟩ := hF.mono (Nat.le_add_right M N)
  obtain ⟨κ,T,q,b,hb,g⟩ := hG.mono (Nat.le_add_left N M)
  refine ⟨ι ⊕ κ,S.disjSum T,Sum.elim p q,Sum.elim a b,?_,?_⟩
  · rintro (i|j) hij
    · exact ha i (by simpa using hij)
    · exact hb j (by simpa using hij)
  · intro z w v
    simp [e,g,sum_disjSum]

lemma atom (p : ℕ × ℕ × ℕ) (ha : 0 ≤ A) (h : Fuel p M) :
    Pack M (fun z w v => (A:ℂ) * Mon p z w v) :=
  ⟨Unit,{()},fun _ => p,fun _ => A,fun _ _ => ⟨ha,h⟩,by simp⟩

lemma pc (ha : 0 ≤ A) : Pack 0 (fun _ _ _ => (A:ℂ)) := by
  simpa [Mon] using atom (M:=0) (0,0,0) ha ⟨le_rfl,le_rfl,le_rfl⟩

lemma po : Pack 0 (fun _ _ _ => 1) := by simpa using pc (A:=1) zero_le_one

lemma Pack.pow (hF : Pack M F) (n : ℕ) :
    Pack (M*n) (fun z w v => F z w v ^ n) := by
  induction n with
  | zero => simpa using po
  | succ n ih => simpa only [mul_add,mul_one,pow_succ] using ih.mul hF
end TripleFlow
end

-- We need a polynomial vanishing on finitely many prescribed phase translates of a surface. Choose a common power making all necessary real parts positive.
noncomputable section
namespace TripleFlow
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {A B L ε x y h t : ℝ} {z w u v s : ℂ} {N M m n K : ℕ}

lemma powers_pos (S : Finset ℂ) (hS : ∀ z ∈ S, ‖z‖=1) :
    ∃ m : ℕ, 0 < m ∧ ∀ z ∈ S, 0 < (z^m).re := by
  let f := fun n : ℕ => fun z : S => (z.val)^n
  have hb (n : ℕ) : f n ∈ Metric.closedBall (0 : S → ℂ) 1 := by
    rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
    intro z
    simp [f,hS _ z.property]
  obtain ⟨g,_,φ,hφ,hg⟩ := (isCompact_closedBall _ _).tendsto_subseq hb
  have ha (z : S) := tendsto_pi_nhds.mp hg z
  have hn (z : S) : ‖g z‖ = 1 := by
    refine tendsto_nhds_unique (ha z).norm ?_
    simp [f,hS _ z.property]
  have H : ∀ᶠ n in atTop, ∀ z : S, 0 < ((f (φ (n+1)) z) * conj (f (φ n) z)).re := by
    rw [eventually_all]
    intro z
    have ht := ((ha z).comp (tendsto_add_atTop_nat 1)).mul
      (Complex.continuous_conj.continuousAt.tendsto.comp (ha z))
    apply (Complex.continuous_re.tendsto _ |>.comp ht).eventually (lt_mem_nhds _)
    simp [Complex.mul_conj,Complex.normSq_eq_norm_sq,hn z]
  obtain ⟨n,hn'⟩ := H.exists
  have hlt := hφ (Nat.lt_succ_self n)
  refine ⟨φ (n+1)-φ n, Nat.sub_pos_of_lt hlt,fun z hz => ?_⟩
  have hv := hn' ⟨z,hz⟩
  change 0 < (z ^ (φ (n+1)) * conj (z ^ (φ n))).re at hv
  have he : z ^ (φ (n+1)) = z ^ (φ (n+1)-φ n)*z^(φ n) :=
    by rw [← pow_add,Nat.sub_add_cancel hlt.le]
  rw [he,mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_pow,hS z hz,one_pow,one_pow,Complex.ofReal_one,mul_one] at hv
  exact hv
end TripleFlow
end

-- By a compact cover, finitely many scaled triangle relations suffice for all pairs of radii.
noncomputable section
namespace TripleFlow
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {A B L ε x y h t : ℝ} {z w u v s : ℂ} {N M m n K : ℕ}

def ch (a b : ℝ) := (b^2 - a^2 - 1)/2

lemma tri (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : ch A B ^ 2 < A^2) :
    ∃ z w : ℂ, ‖z‖ = A ∧ ‖w‖ = B ∧ 1+z+w = 0 := by
  let a := ch A B
  let b := Real.sqrt (A^2 - a^2)
  have hs : b*b = A^2-a^2 := Real.mul_self_sqrt (sub_nonneg.mpr hc.le)
  refine ⟨⟨a,b⟩,-(1+(⟨a,b⟩:ℂ)),?_,?_,add_neg_cancel _⟩
  · apply (pow_left_inj₀ (norm_nonneg _) ha two_ne_zero).mp
    rw [Complex.sq_norm,Complex.normSq_apply]
    dsimp
    linarith
  · rw [norm_neg]
    apply (pow_left_inj₀ (norm_nonneg _) hb two_ne_zero).mp
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp
    have : 2*a = B^2 - A^2 - 1 := by unfold a ch; ring
    linarith

lemma rt (ha : 0 < A) (hx : 0 < x) (hm : 0 < m) (he : ‖z‖=A*x^m) :
    ∃ w : ℂ, ‖w‖ = x ∧ (A:ℂ)*w^m=z := by
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq (z/(A:ℂ)) hm
  refine ⟨w,(pow_left_inj₀ (norm_nonneg _) hx.le hm.ne').mp ?_,?_⟩
  · rw [← norm_pow, hw,norm_div, Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha,he]
    field_simp
  · rw [hw]
    exact mul_div_cancel₀ _ (by exact_mod_cast ha.ne')

abbrev Scales := Set.Ioi (0:ℝ) × Set.Ioi (0:ℝ)
def belt := Set.Icc ((1:ℝ)/2) 4

lemma triangles (hm : 0 < m) : ∃ S : Finset Scales, ∀ x ∈ belt, ∀ y ∈ belt,
    ∃ z w : ℂ, ‖z‖=x ∧ ‖w‖=y ∧
      ∃ p ∈ S, 1 + ((p.1.val:ℂ)*z^m) + ((p.2.val:ℂ)*w^m) = 0 := by
  let U := fun p : Scales => {q : ℝ × ℝ |
    ch (p.1.val*q.1^m) (p.2.val*q.2^m) ^ 2 < (p.1.val*q.1^m)^2}
  have ho (p : Scales) : IsOpen (U p) := by
    unfold U ch
    exact isOpen_lt (by fun_prop) (by fun_prop)
  have bp {x : ℝ} (hx : x ∈ belt) : 0 < x := lt_of_lt_of_le (by norm_num) hx.1
  have hc : belt ×ˢ belt ⊆ ⋃ p, U p := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    have h1 := bp hx
    have h2 := bp hy
    refine Set.mem_iUnion.mpr ⟨(⟨(x^m)⁻¹,by exact Set.mem_Ioi.mpr (by positivity)⟩,
      ⟨(y^m)⁻¹,by exact Set.mem_Ioi.mpr (by positivity)⟩),?_⟩
    norm_num [U,ch,inv_mul_cancel₀ (pow_ne_zero m h1.ne'),inv_mul_cancel₀ (pow_ne_zero m h2.ne')]
  have hB : IsCompact belt := isCompact_Icc
  obtain ⟨S,hS⟩ := (hB.prod hB).elim_finite_subcover U ho hc
  refine ⟨S,fun x hx y hy => ?_⟩
  obtain ⟨p,hp⟩ := Set.mem_iUnion.mp (hS (Set.mk_mem_prod hx hy))
  obtain ⟨h,hc'⟩ := Set.mem_iUnion.mp hp
  have hA : 0 < p.1.val := p.1.property
  have hB' : 0 < p.2.val := p.2.property
  have h1 := bp hx
  have h2 := bp hy
  obtain ⟨u,v,hu,hv,e⟩ := tri (A:=p.1.val*x^m) (B:=p.2.val*y^m)
    (by positivity) (by positivity) hc'
  obtain ⟨z,hz,hz'⟩ := rt hA h1 hm hu
  obtain ⟨w,hw,hw'⟩ := rt hB' h2 hm hv
  exact ⟨z,w,hz,hw,p,h,by rw [hz',hw',e]⟩
end TripleFlow
end

-- Multiply each plane by its coefficientwise conjugate. After the choice of power, all six coefficients are nonnegative.
noncomputable section
namespace TripleFlow
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {A B L ε x y h t : ℝ} {z w u v s : ℂ} {N M m n K : ℕ}

def plane (m : ℕ) (a b u v z w : ℂ) :=
  (1 + u*(a*z^m) + v*(b*w^m)) * (1 + conj u*(a*z^m) + conj v*(b*w^m))

lemma plane_pack (m : ℕ) (ha : 0 < A) (hb : 0 < B)
    (hu : 0 < u.re) (hv : 0 < v.re) (hc : 0 < (u*conj v).re) :
    ∃ N, Pack N (fun z w _ => plane m A B u v z w) := by
  have ez : Pack m (fun z _ _ => (A:ℂ) * z^m) := by
    simpa [Mon] using atom (M:=m) (m,0,0) ha.le ⟨le_rfl,Nat.zero_le _,Nat.zero_le _⟩
  have ew : Pack m (fun _ w _ => (B:ℂ) * w^m) := by
    simpa [Mon] using atom (M:=m) (0,m,0) hb.le ⟨Nat.zero_le _,le_rfl,Nat.zero_le _⟩
  have pf := ((((po.add ((pc (A:=2*u.re) (by positivity)).mul ez)).add
    ((pc (A:=2*v.re) (by positivity)).mul ew)).add
    ((pc (Complex.normSq_nonneg u)).mul (ez.pow 2))).add
    ((pc (Complex.normSq_nonneg v)).mul (ew.pow 2))).add
    ((pc (A:=2*(u*conj v).re) (by positivity)).mul (ez.mul ew))
  refine ⟨0+(0+m)+(0+m)+(0+m*2)+(0+m*2)+(0+(m+m)),?_⟩
  convert pf using 1
  funext z w t
  dsimp only [plane]
  rw [← Complex.add_conj,← Complex.add_conj,← Complex.add_conj,
    ← Complex.mul_conj,← Complex.mul_conj,map_mul,starRingEnd_self_apply]
  ring

lemma many {ι : Type} (S : Finset ι) (f : ι → ℂ → ℂ → ℂ → ℂ)
    (h : ∀ i ∈ S, ∃ N, Pack N (f i)) :
    ∃ N, Pack N (fun z w v => ∏ i ∈ S, f i z w v) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simpa using po⟩
  | @insert i S hi ih =>
    obtain ⟨a,ha⟩ := h i (mem_insert_self _ _)
    obtain ⟨b,hb⟩ := ih (fun j hj => h _ (mem_insert_of_mem hj))
    exact ⟨a+b,by simp only [prod_insert hi];exact ha.mul hb⟩
end TripleFlow
end

noncomputable section
namespace TripleFlow
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {A B L ε x y h t : ℝ} {z w u v s : ℂ} {N M m n K : ℕ}

def η (k : ℤ) := 2 * π * (k:ℝ) - π

def chi (k : ℤ) (x : ℝ) := rot (η k * x)

@[simp] lemma chiN (k : ℤ) (x : ℝ) : ‖chi k x‖=1 := rotN _

lemma chi1 (k : ℤ) (x : ℝ) : chi k x * chi k (-x) = 1 := by
  rw [chi,chi,← rotA,mul_neg,add_neg_cancel]
  simp [rot]

lemma hit (m : ℕ) (p : Scales) (k : ℤ)
    (he : 1 + ((p.1.val:ℂ)*z^m) + ((p.2.val:ℂ)*w^m) = 0) :
    plane m p.1.val p.2.val (chi k (-α)^m) (chi k (-β)^m)
      (z*chi k α) (w*chi k β) = 0 := by
  have he' (a z : ℂ) (x : ℝ) :
      chi k (-x)^m * (a * (z*chi k x)^m) = a*z^m := by
    rw [mul_pow]
    calc
      _ = a*z^m * (chi k x * chi k (-x))^m := by rw [mul_pow];ring
      _ = _ := by simp [chi1]
  rw [plane,he',he',he,zero_mul]

lemma vanish_set (J : Finset ℤ) :
    ∃ (M : ℕ) (F : ℂ → ℂ → ℂ → ℂ), Pack M F ∧ F 0 0 1 = 1 ∧
      ∀ x ∈ belt, ∀ y ∈ belt, ∃ z w : ℂ, ‖z‖ = x ∧ ‖w‖ = y ∧
        ∀ k ∈ J, F (z*chi k α) (w*chi k β) 1 = 0 := by
  let a := fun k : ℤ => chi k (-α)
  let b := fun k : ℤ => chi k (-β)
  let c := fun k : ℤ => a k * conj (b k)
  let S := J.image a ∪ J.image b ∪ J.image c
  have hu : ∀ z ∈ S, ‖z‖ = 1 := by
    intro z hz
    simp only [S,mem_union,mem_image] at hz
    rcases hz with ((⟨k,_,rfl⟩|⟨k,_,rfl⟩)|⟨k,_,rfl⟩) <;> simp [c,a,b]
  obtain ⟨m,hm,hp⟩ := powers_pos S hu
  obtain ⟨T,hT⟩ := triangles hm
  let P := fun i : ℤ × Scales =>
    fun z w (_ : ℂ) => plane m i.2.1.val i.2.2.val (a i.1 ^ m) (b i.1 ^ m) z w
  have hP : ∀ i ∈ J ×ˢ T, ∃ N, Pack N (P i) := by
    rintro ⟨k,p⟩ hkp
    have hk := (mem_product.mp hkp).1
    have u := hp (a k) (mem_union_left _ (mem_union_left _ (mem_image_of_mem _ hk)))
    have v := hp (b k) (mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hk)))
    have t := hp (c k) (mem_union_right _ (mem_image_of_mem _ hk))
    simp only [c,mul_pow,← map_pow] at t
    exact plane_pack m p.1.property p.2.property u v t
  obtain ⟨M,hM⟩ := many _ _ hP
  refine ⟨M,_,hM,?_,fun x hx y hy => ?_⟩
  · simp [P,plane,zero_pow hm.ne']
  obtain ⟨z,w,hz,hw,p,hp',e⟩ := hT x hx y hy
  refine ⟨z,w,hz,hw,fun k hk => ?_⟩
  exact prod_eq_zero (mem_product.mpr ⟨hk,hp'⟩ : (k,p) ∈ J ×ˢ T) (hit m p k e)
end TripleFlow
end

-- Apply Poisson summation in the third exponent. Its Gaussian is centered at minus the cost of the first two exponents. The transformed Gaussian is therefore independent of that cost, up to a phase.
noncomputable section
namespace TripleFlow
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {A B L ε x y h t : ℝ} {z w u v s : ℂ} {N M m n K : ℕ}

def gaussian (L h : ℝ) (n : ℤ) :=
  Real.exp (-π * ((n:ℝ)+h)^2 / L)

def wave (L h : ℝ) (s : ℂ) (n : ℤ) :=
  (gaussian L h n:ℂ) * Complex.exp (((n:ℂ)+h)*s + π*Complex.I*n)

def dual (L : ℝ) (s : ℂ) (k : ℤ) :=
  Complex.exp (L / (4*(π:ℂ)) * (s - (η k:ℂ)*Complex.I)^2)

def shift (L h : ℝ) (s : ℂ) :=
  (s + π*Complex.I)/(2*π) - h/L

def base (L h : ℝ) (s : ℂ) :=
  -(π:ℂ)*(h:ℂ)^2/L + h*s

lemma wave_eq (hl : 0 < L) (h : ℝ) (s : ℂ) (n : ℤ) :
    wave L h s n = Complex.exp (base L h s) *
      Complex.exp (-(π:ℂ) * ((1:ℂ)/L) * n^2 + 2*π*shift L h s*n) := by
  unfold wave gaussian base shift
  rw [Complex.ofReal_exp,← Complex.exp_add,← Complex.exp_add]
  congr 1
  push_cast
  have hp : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hn : (L:ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  field_simp
  ring

lemma dual_eq (hl : 0 < L) (h : ℝ) (s : ℂ) (k : ℤ) :
    Complex.exp (base L h s) *
      Complex.exp (-(π:ℂ) / ((1:ℂ)/L) * ((k:ℂ) + Complex.I * shift L h s)^2) =
      dual L s k * chi k h := by
  unfold dual chi rot base shift η
  rw [← Complex.exp_add,← Complex.exp_add]
  congr 1
  push_cast
  have hp : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hn : (L:ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  field_simp
  ring_nf
  rw [Complex.I_sq,show Complex.I^4=(Complex.I^2)^2 from pow_mul _ 2 2,
    show Complex.I^3=Complex.I^2*Complex.I from pow_succ _ 2,Complex.I_sq]
  ring
end TripleFlow
end

noncomputable section
namespace TripleFlow
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {A B L ε x y h t : ℝ} {z w u v s : ℂ} {N M m n K : ℕ}

def pre (L : ℝ) : ℂ := 1 / ((1:ℂ)/L)^(1/2:ℂ)

lemma poisson (hl : 0 < L) (h : ℝ) (s : ℂ) :
    ∑' n : ℤ, wave L h s n = pre L * ∑' k : ℤ, dual L s k * chi k h := by
  have ha : 0 < ((1:ℂ)/L).re := by rw [Complex.div_ofReal_re,Complex.one_re];positivity
  simp_rw [wave_eq hl,← dual_eq hl]
  rw [tsum_mul_left,Complex.tsum_exp_neg_quadratic ha,tsum_mul_left]
  unfold pre
  ring

lemma pre_bound (hl : 1 ≤ L) : ‖pre L‖ ≤ L := by
  have h0 : 0 < L := by linarith
  have he : pre L = (↑(Real.sqrt L):ℂ) := by
    have hr := Complex.ofReal_cpow (show 0 ≤ 1/L by positivity) (1/2)
    rw [← Real.sqrt_eq_rpow] at hr
    simp only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] at hr
    rw [pre,← hr,one_div,one_div,Real.sqrt_inv,Complex.ofReal_inv,inv_inv]
  rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (Real.sqrt_le_iff.mpr ⟨h0.le, by nlinarith⟩)

def decaySum := ∑' n : ℤ, Real.exp (-|(n:ℝ)|)

lemma decayS : Summable (fun n : ℤ => Real.exp (-|(n:ℝ)|)) := by
  rw [summable_int_iff_summable_nat_and_neg]
  constructor <;> simpa using Real.summable_exp_neg_nat

lemma tail_bound (S : Finset ℤ) (f : ℤ → ℂ) (h : ℝ)
    (hf : ∀ i ∉ S, ‖f i‖ ≤ Real.exp h * Real.exp (-|(i:ℝ)|)) :
    ‖(∑' i, f i) - ∑ i ∈ S, f i‖ ≤ Real.exp h * decaySum := by
  let U : Set ℤ := (↑S : Set ℤ)ᶜ
  have hi : ∀ i, ‖U.indicator f i‖ ≤ Real.exp h * Real.exp (-|(i:ℝ)|) := by
    intro i
    by_cases e : i ∈ U
    · rw [Set.indicator_of_mem e]
      exact hf _ e
    · rw [Set.indicator_of_notMem e,norm_zero];positivity
  have hb := decayS.mul_left (Real.exp h)
  have ha : Summable f := .of_norm_bounded_eventually hb
    (Filter.eventually_cofinite.mpr (S.finite_toSet.subset (by
      intro i he;exact by_contra fun hn => he (hf i hn))))
  rw [← ha.sum_add_tsum_compl (s:=S),add_sub_cancel_left,tsum_subtype U f]
  refine (norm_tsum_le_tsum_norm (Summable.of_norm_bounded hb hi).norm).trans ?_
  simpa [decaySum,tsum_mul_left] using (Summable.of_norm_bounded hb hi).norm.tsum_le_tsum hi hb
end TripleFlow
end

-- Exponential tail estimates on both sides of the transformation.
noncomputable section
namespace TripleFlow
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {A B L ε x y h t : ℝ} {z w u v s : ℂ} {N M m n K : ℕ}

def window (m : ℕ) := Finset.Icc (-(m:ℤ)) (m:ℤ)

lemma outside {k : ℤ} (h : k ∉ window M) : (M:ℝ) ≤ |(k:ℝ)| := by
  have ht : (M:ℤ) ≤ |k| := by
    simp only [window,mem_Icc] at h
    rw [le_abs]
    omega
  exact_mod_cast ht

lemma wave_decay (hL : 1 ≤ L) (hK : 100 ≤ A) (hh : |h| ≤ L)
    (hs : |s.re| ≤ 4) (n : ℤ) (hn : A*L ≤ |(n:ℝ)|) :
    ‖wave L h s n‖ ≤ Real.exp (-L*A^2/4) * Real.exp (-|(n:ℝ)|) := by
  rw [wave,norm_mul,Complex.norm_real,Real.norm_eq_abs,gaussian,abs_of_pos (Real.exp_pos _),
    Complex.norm_exp,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  simp
  let x := |(n:ℝ)|
  let y := |(n:ℝ)+h|
  have h1 : x ≤ y + L := by
    have e := abs_sub ((n:ℝ)+h) h
    rw [add_sub_cancel_right] at e
    exact e.trans (add_le_add le_rfl hh)
  have h2 : x ≥ 100 * L := (mul_le_mul_of_nonneg_right hK (by linarith : 0 ≤ L)).trans hn
  have h3 : x ≤ 2*y := by linarith
  have h4 : ((n:ℝ)+h)*s.re ≤ 4*y := by
    rw [mul_comm 4]
    exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hs (abs_nonneg _))
  have h5 : (A*L)^2 ≤ (2*y)^2 := by
    exact pow_le_pow_left₀ (by nlinarith) (hn.trans h3) _
  have h6 : 6*y*L ≤ y^2 := by nlinarith [show 0 ≤ y by unfold y; positivity]
  have h7 : π*((n:ℝ)+h)^2 ≥ 3*y^2 := by
    unfold y
    rw [sq_abs]
    exact mul_le_mul_of_nonneg_right Real.pi_gt_three.le (sq_nonneg _)
  have h8 : -π*((n:ℝ)+h)^2/L ≤ -L*A^2/4 - 6*y := by
    rw [div_le_iff₀ (by linarith : 0 < L)]
    linarith [sq_nonneg y]
  unfold x at h3
  rw [neg_mul] at h8
  linarith
end TripleFlow
end

noncomputable section
namespace TripleFlow
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {A B L ε x y h t : ℝ} {z w u v s : ℂ} {N M m n K : ℕ}

lemma dual_real (L : ℝ) (s : ℂ) (k : ℤ) :
    ‖dual L s k‖ = Real.exp (L/(4*π) * (s.re^2 - (s.im - η k)^2)) := by
  rw [dual,Complex.norm_exp]
  congr 1
  rw [show (L:ℂ)/(4*π)=((L/(4*π):ℝ):ℂ) by push_cast; rfl,Complex.re_ofReal_mul]
  simp [sq]

lemma dual_decay (hL : 1 ≤ L) (hK : 100 ≤ A) (h1 : |s.re| ≤ 4)
    (h2 : |s.im| ≤ 4) (k : ℤ) (hk : A ≤ |(k:ℝ)|) (h : ℝ) :
    ‖dual L s k * chi k h‖ ≤ Real.exp (-L*A^2/4) * Real.exp (-|(k:ℝ)|) := by
  rw [norm_mul,chiN,mul_one,dual_real,← Real.exp_add,Real.exp_le_exp]
  let x := |(k:ℝ)|
  have hp := Real.pi_gt_three
  have hq := Real.pi_lt_four
  have hx : 100 ≤ x := hK.trans hk
  have hy : 4*x ≤ |s.im - η k| := by
    have e := abs_sub (s.im + π) (s.im - η k)
    rw [show s.im + π - (s.im - η k) = 2*π*(k:ℝ) by unfold η;ring,abs_mul,
      abs_of_pos (by positivity : 0 < 2*π)] at e
    have e' := abs_add_le s.im π
    rw [abs_of_pos Real.pi_pos] at e'
    change 2*π*x ≤ _ at e
    nlinarith
  have he : s.re^2 - (s.im - η k)^2 ≤ -(4*π)*(x^2/2) := by
    have h := pow_le_pow_left₀ (show 0 ≤ 4*x by linarith) hy 2
    rw [sq_abs] at h
    have h' := sq_le_sq.mpr (h1.trans (le_abs_self _))
    nlinarith [mul_le_mul_of_nonneg_right hq.le (sq_nonneg x)]
  have h0 : 0 < L := by linarith
  refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ L/(4*π))).trans ?_
  rw [← mul_assoc,show L/(4*π)* -(4*π)= -L by field_simp]
  have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (show 0 ≤ A by linarith) hk 2) h0.le
  have hx' : 4*x ≤ L*x^2 := by nlinarith [mul_le_mul_of_nonneg_right hL (sq_nonneg x)]
  change L*A^2 ≤ L*x^2 at hh
  change _ ≤ _ + -x
  linarith
end TripleFlow
end

noncomputable section
namespace TripleFlow
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {A B L ε x y h t : ℝ} {z w u v s : ℂ} {N M m n K : ℕ}

lemma decay_nonneg : 0 ≤ decaySum :=
  tsum_nonneg (fun _ => (Real.exp_pos _).le)

def small (N K : ℕ) := Real.exp (-(N:ℝ)*K^2/4)
def err (N K : ℕ) := (1+(N:ℝ))*small N K * decaySum

lemma finite_poisson (hN : 1 ≤ N) (hK : 100 ≤ K) (hh : |h| ≤ N)
    (h1 : |s.re| ≤ 4) (h2 : |s.im| ≤ 4) :
    ‖(∑ n ∈ window (K*N), wave N h s n) -
      pre N * (∑ k ∈ window K, dual N s k * chi k h)‖ ≤ err N K := by
  have hL : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hA : 100 ≤ (K:ℝ) := by exact_mod_cast hK
  have e1 : ‖(∑' n, wave N h s n) - ∑ n ∈ window (K*N), wave N h s n‖ ≤
      small N K * decaySum := by
    apply tail_bound
    intro i hi
    exact wave_decay hL hA hh h1 i (by simpa using outside hi)
  have e2 : ‖(∑' k, dual N s k * chi k h) -
      ∑ k ∈ window K, dual N s k * chi k h‖ ≤ small N K * decaySum := by
    apply tail_bound
    intro i hi
    exact dual_decay hL hA h1 h2 i (outside hi) h
  have ep := poisson (by linarith : 0 < (N:ℝ)) h s
  refine (norm_sub_le_norm_sub_add_norm_sub _ (∑' n, wave N h s n) _).trans ?_
  rw [norm_sub_rev _ (∑' n, wave N h s n)]
  refine (add_le_add e1 ?_).trans (show small N K * decaySum +
    (N:ℝ)*(small N K * decaySum) ≤ err N K by unfold err; exact le_of_eq (by ring))
  rw [ep,← mul_sub,norm_mul]
  exact mul_le_mul (pre_bound hL) e2 (norm_nonneg _) (by positivity)

def cost (p : ℕ × ℕ × ℕ) := p.1*α + p.2.1*β
def node (p : ℕ × ℕ × ℕ) (z w : ℂ) := z^p.1 * w^p.2.1

lemma twist (p : ℕ × ℕ × ℕ) (z w : ℂ) (k : ℤ) :
    node p z w * chi k (cost p) = Mon p (z*chi k α) (w*chi k β) 1 := by
  simp only [chi,Mon,node,mul_pow,rotP,one_pow,mul_one,cost]
  rw [show η k * (p.1*α + p.2.1*β) = p.1*(η k * α)+p.2.1*(η k*β) by ring,rotA]
  ring
end TripleFlow
end

-- Every term in the finite dual window cancels by our choice of the two variable polynomial.
noncomputable section
namespace TripleFlow
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {A B L ε x y h t : ℝ} {z w u v s : ℂ} {N M m n K : ℕ}

structure Frame where
  ι : Type
  S : Finset ι
  p : ι → ℕ × ℕ × ℕ
  a : ι → ℝ
  pos : ∀ i ∈ S, 0 ≤ a i

namespace Frame
variable (D : Frame)

def eval (z w : ℂ) : ℂ := ∑ i ∈ D.S, (D.a i:ℂ) * node (D.p i) z w

def Zeros (K : ℕ) :=
  ∀ x ∈ belt, ∀ y ∈ belt, ∃ z w : ℂ, ‖z‖ = x ∧ ‖w‖ = y ∧
    ∀ k ∈ window K, D.eval (z*chi k α) (w*chi k β) = 0

lemma init (K : ℕ) : ∃ D : Frame, D.eval 0 0 = 1 ∧ D.Zeros K := by
  obtain ⟨M,F,⟨ι,S,p,a,ha,e⟩,h0,h⟩ := vanish_set (window K)
  let R : Frame := ⟨ι,S,p,a,fun i hi => (ha i hi).1⟩
  have he (z w : ℂ) : R.eval z w = F z w 1 := by simp [R,eval,e,Mon,node]
  refine ⟨R,(he 0 0).trans h0,?_⟩
  unfold Zeros
  simp_rw [he]
  exact h

def env := ∑ i ∈ D.S, D.a i * ((4:ℝ)^(D.p i).1 * 4^(D.p i).2.1)

def raw (N K : ℕ) (z w s : ℂ) :=
  ∑ i ∈ D.S, (D.a i:ℂ) * node (D.p i) z w *
    ∑ n ∈ window (K*N), wave N (cost (D.p i)) s n

lemma cancel (K N : ℕ) (z w s : ℂ)
    (hz : ∀ k ∈ window K, D.eval (z*chi k α) (w*chi k β)=0) :
    ∑ i ∈ D.S, (D.a i:ℂ) * node (D.p i) z w *
      (pre N * ∑ k ∈ window K, dual N s k * chi k (cost (D.p i))) = 0 := by
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun k hk => ?_
  calc
    _ = pre N * dual N s k * D.eval (z*chi k α) (w*chi k β) := by
      rw [eval,mul_sum]
      refine sum_congr rfl fun i _ => ?_
      have ht := twist (D.p i) z w k
      simp only [Mon,one_pow,mul_one] at ht
      unfold node at ht ⊢
      rw [← ht]
      ring
    _ = 0 := by rw [hz k hk,mul_zero]

lemma raw_bound (hN : 1 ≤ N) (hK : 100 ≤ K)
    (hp : ∀ i ∈ D.S, |cost (D.p i)| ≤ N)
    (h1 : |s.re| ≤ 4) (h2 : |s.im| ≤ 4) (hz : ‖z‖ ≤ 4) (hw : ‖w‖ ≤ 4)
    (hv : ∀ k ∈ window K, D.eval (z*chi k α) (w*chi k β)=0) :
    ‖D.raw N K z w s‖ ≤ D.env * err N K := by
  unfold raw env
  rw [← sub_zero (∑ _ ∈ _, _),← D.cancel K N z w s hv,← sum_sub_distrib,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
  rw [← mul_sub,norm_mul]
  refine mul_le_mul ?_ (finite_poisson hN hK (hp i hi) h1 h2) (norm_nonneg _) ?_
  · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (D.pos i hi),node,
      norm_mul,norm_pow,norm_pow]
    gcongr
    exact D.pos i hi
  · have := D.pos i hi
    positivity

end Frame
end TripleFlow
end

-- Shift the truncated integer exponents by the window radius. The constant term of the original polynomial ensures sufficient mass.
noncomputable section
namespace TripleFlow
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {A B L ε x y h t : ℝ} {z w u v s : ℂ} {N M m n K : ℕ}

def index (M : ℕ) (p : ℕ × ℕ × ℕ) (n : ℤ) :=
  (p.1,p.2.1,(n+M).toNat)

lemma idx (M : ℕ) (n : ℤ) (hn : n ∈ window M) :
    (((n+M).toNat:ℕ):ℂ) = (n:ℂ) + M := by
  have h : 0 ≤ n+M := by simp [window] at hn;omega
  rw [← Int.cast_natCast,Int.toNat_of_nonneg h]
  push_cast
  rfl

namespace Frame
variable (D : Frame)

def poly (N K : ℕ) (z w v : ℂ) := ∑ i ∈ D.S, ∑ n ∈ window (K*N),
  ((D.a i * gaussian N (cost (D.p i)) n:ℝ):ℂ) * Mon (index (K*N) (D.p i) n) z w v

lemma pack (hp : ∀ i ∈ D.S, Fuel (D.p i) (2*(K*N))) :
    Pack (2*(K*N)) (D.poly N K) := by
  refine ⟨D.ι × ℤ,D.S ×ˢ window (K*N),fun i => index (K*N) (D.p i.1) i.2,
    fun i => D.a i.1 * gaussian N (cost (D.p i.1)) i.2,?_,?_⟩
  · rintro ⟨i,n⟩ hi
    obtain ⟨hi,hn⟩ := mem_product.mp hi
    refine ⟨mul_nonneg (D.pos _ hi) (Real.exp_pos _).le,(hp i hi).1,(hp i hi).2.1,?_⟩
    simp only [index]
    simp [window] at hn
    omega
  · intro z w v
    rw [poly,sum_product]

lemma poly_one (hd : D.eval 0 0 = 1) (K N : ℕ) : 1 ≤ ‖D.poly N K 1 1 1‖ := by
  let b := fun i n => D.a i * gaussian N (cost (D.p i)) n
  have hb (i) (hi : i ∈ D.S) (n) : 0 ≤ b i n :=
    mul_nonneg (D.pos _ hi) (Real.exp_pos _).le
  have he : D.poly N K 1 1 1 = ((∑ i ∈ D.S, ∑ n ∈ window (K*N), b i n : ℝ):ℂ) := by
    simp [poly,Mon,b]
  rw [he,Complex.norm_real,Real.norm_eq_abs]
  refine le_trans ?_ (le_abs_self _)
  rw [← norm_one (α:=ℂ),← hd,eval]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
  refine le_trans ?_ (single_le_sum (f:=b i) (fun n _ => hb i hi n)
    (show (0:ℤ) ∈ window (K*N) by simp [window];positivity))
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (D.pos i hi)]
  by_cases ha : (D.p i).1=0
  · by_cases hc : (D.p i).2.1=0
    · simp [b,node,ha,hc,gaussian,cost]
    · simpa [node,zero_pow hc] using hb i hi 0
  · simpa [node,zero_pow ha] using hb i hi 0

end Frame
end TripleFlow
end

noncomputable section
namespace TripleFlow
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {A B L ε x y h t : ℝ} {z w u v s : ℂ} {N M m n K : ℕ}

def push (z : ℂ) (x : ℝ) (s : ℂ) := z * Complex.exp ((x:ℂ)*s)
def gain (M : ℕ) (s : ℂ) := Complex.exp ((M:ℂ)*(s+π*Complex.I))

lemma term (M : ℕ) (p : ℕ × ℕ × ℕ) (z w s : ℂ) (n : ℤ) (hn : n ∈ window M) :
    Mon (index M p n) (push z α s) (push w β s) (-Complex.exp s) =
      gain M s * node p z w * Complex.exp (((n:ℂ)+cost p)*s+π*Complex.I*n) := by
  have hne : -Complex.exp s = Complex.exp (s+π*Complex.I) := by
    rw [Complex.exp_add,Complex.exp_pi_mul_I,mul_neg_one]
  simp only [Mon,index,push,mul_pow,hne,← Complex.exp_nat_mul,idx _ _ hn,gain,node]
  unfold cost
  push_cast
  calc
    _ = z^p.1 * w^p.2.1 * (Complex.exp ((p.1:ℂ)*(α*s)) *
      Complex.exp ((p.2.1:ℂ)*(β*s)) *
      Complex.exp (((n:ℂ)+M)*(s+π*Complex.I))) := by ring
    _ = _ := by
      rw [← Complex.exp_add,← Complex.exp_add,mul_comm (Complex.exp ((M:ℂ)*_)),mul_assoc _ (Complex.exp _),
        ← Complex.exp_add]
      congr 2
      ring

namespace Frame
variable (D : Frame)

lemma scaled (N K : ℕ) (z w s : ℂ) :
    D.poly N K (push z α s) (push w β s) (-Complex.exp s) =
      gain (K*N) s * D.raw N K z w s := by
  simp only [poly,raw,mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun n hn => ?_
  rw [term _ _ _ _ _ n hn,Complex.ofReal_mul,wave]
  ring

end Frame
end TripleFlow
end

-- First choose the dual window, then take the Gaussian scale large enough to absorb all constants of the finite construction.
noncomputable section
namespace TripleFlow
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {A B L ε x y h t : ℝ} {z w u v s : ℂ} {N M m n K : ℕ}

lemma gain_bound (K N : ℕ) (hh : |s.re| ≤ 4) :
    ‖gain (K*N) s‖ ≤ Real.exp (4*(K:ℝ)*N) := by
  rw [gain,Complex.norm_exp,Real.exp_le_exp]
  simp
  have he := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hh)
    (show 0 ≤ (K:ℝ)*N by positivity)
  linarith

lemma scale_bound (hb : 0 < B) (hk : 100 + 16*B < K) (hn : 1 ≤ N)
    (he : A*decaySum ≤ N) :
    Real.exp (4*(K:ℝ)*N) * (A * err N K) < Real.exp (-B * (2*((K:ℝ)*N))) := by
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast hn
  have H : (A*decaySum) * (1+(N:ℝ)) ≤ Real.exp N * Real.exp N := by
    have ht := Real.add_one_le_exp N
    apply mul_le_mul (he.trans (by linarith)) (by linarith) (by positivity) (Real.exp_pos _).le
  have h : 4*(K:ℝ)+2+ -(K:ℝ)^2/4 < -B*(2*K) := by
    nlinarith [(show 0 < (K:ℝ) by linarith)]
  calc
    _ = Real.exp (4*(K:ℝ)*N) * ((A*decaySum) * (1+(N:ℝ))) *
        Real.exp (-(N:ℝ)*K^2/4) := by unfold err small;ring
    _ ≤ Real.exp (4*(K:ℝ)*N) * (Real.exp N * Real.exp N) *
        Real.exp (-(N:ℝ)*K^2/4) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left H (Real.exp_pos _).le) (Real.exp_pos _).le
    _ < _ := by
      rw [← Real.exp_add,← Real.exp_add,← Real.exp_add,Real.exp_lt_exp]
      linarith [mul_lt_mul_of_pos_right h (show 0 < (N:ℝ) by linarith)]

def Tiny (B : ℝ) (M : ℕ) (F : ℂ → ℂ → ℂ → ℂ) :=
  ∀ x ∈ belt, ∀ y ∈ belt, ∃ z w : ℂ, ‖z‖ = x ∧ ‖w‖ = y ∧
    ∀ s : ℂ, |s.re| ≤ 4 → |s.im| ≤ 4 →
      ‖F (push z α s) (push w β s) (-Complex.exp s)‖ < Real.exp (-B*M)

lemma tiny (hb : 0 < B) :
    ∃ (M : ℕ) (F : ℂ → ℂ → ℂ → ℂ), 0 < M ∧ Pack M F ∧ 1 ≤ ‖F 1 1 1‖ ∧ Tiny B M F := by
  obtain ⟨K,hK⟩ := exists_nat_gt (100+16*B)
  have hk : 100 ≤ K := by exact_mod_cast (show 100 ≤ (K:ℝ) by linarith)
  obtain ⟨D,hd,hz⟩ := Frame.init K
  have hev : ∀ᶠ N : ℕ in atTop, ∀ i ∈ D.S,
      Fuel (D.p i) (2*(K*N)) ∧ |cost (D.p i)| ≤ N := by
    refine (eventually_all_finset D.S).mpr fun i _ => ?_
    filter_upwards [eventually_ge_atTop (D.p i).1,eventually_ge_atTop (D.p i).2.1,
      eventually_ge_atTop (D.p i).2.2,tendsto_natCast_atTop_atTop.eventually
        (eventually_ge_atTop |cost (D.p i)|)] with N h1 h2 h3 h4
    have hN : N ≤ K*N := Nat.le_mul_of_pos_left _ (by omega)
    exact ⟨⟨by omega,by omega,by omega⟩,h4⟩
  obtain ⟨N,h1,h2,h3⟩ := (hev.and ((eventually_ge_atTop 1).and
    (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (D.env*decaySum))))).exists
  refine ⟨2*(K*N),D.poly N K,by have : 0<K := (by omega); positivity,
    D.pack (fun i hi => (h1 i hi).1),D.poly_one hd _ _,?_⟩
  intro x hx y hy
  obtain ⟨z,w,ez,ew,h⟩ := hz x hx y hy
  refine ⟨z,w,ez,ew,fun s hs ht => ?_⟩
  rw [D.scaled,norm_mul]
  push_cast
  exact lt_of_le_of_lt (mul_le_mul (gain_bound K N hs)
    (D.raw_bound h2 hk (fun i hi => (h1 i hi).2) hs ht (ez.trans_le hx.2)
      (ew.trans_le hy.2) h) (norm_nonneg _) (Real.exp_pos _).le) (scale_bound hb hK h2 h3)
end TripleFlow
end

-- Strict inequalities on compact sets are stable under small phase errors.
noncomputable section
namespace TripleFlow
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {A B L ε x y h t : ℝ} {z w u v s : ℂ} {N M m n K : ℕ}

lemma tube {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y → ℝ} {S : Set Y} (hs : IsCompact S)
    (hf : Continuous (fun p : X × Y => f p.1 p.2)) (b : ℝ) :
    IsOpen {x : X | ∀ y ∈ S, f x y < b} := by
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  have ht : ({x} : Set X) ×ˢ S ⊆ {p : X × Y | f p.1 p.2 < b} := by
    rintro ⟨u,y⟩ ⟨hu,hy⟩
    obtain rfl : u=x := hu
    exact hx y hy
  obtain ⟨U,V,hU,_,hu,hv,h⟩ := generalized_tube_lemma isCompact_singleton hs
    (isOpen_lt hf continuous_const) ht
  exact ⟨U,fun _ ha y hy => h (Set.mk_mem_prod ha (hv hy)),hU,hu (Set.mem_singleton _)⟩

variable {F : ℂ → ℂ → ℂ → ℂ}

lemma continuousPack (h : Pack M F) {X : Type} [TopologicalSpace X]
    {f g q : X → ℂ} (hf : Continuous f) (hg : Continuous g) (hq : Continuous q) :
    Continuous (fun x => F (f x) (g x) (q x)) := by
  obtain ⟨ι,S,p,a,_,e⟩ := h
  simp only [e,Mon]
  fun_prop

lemma open_tiny (h : Pack M F) {b : ℝ} (hz : ‖z‖ ∈ belt) (hw : ‖w‖ ∈ belt)
    (ht : Tiny b M F) :
    ∃ u v : ℂ, ‖u‖ = ‖z‖ ∧ ‖v‖ = ‖w‖ ∧
    ∃ ε : ℝ, 0 < ε ∧ ∀ a d : ℂ, ‖a-1‖ < ε → ‖d-1‖ < ε →
      ∀ s : ℂ, ‖s‖ ≤ 4 →
      ‖F (push (u*a) α s) (push (v*d) β s) (-Complex.exp s)‖ < Real.exp (-b*M) := by
  obtain ⟨u,v,hu,hv,he⟩ := ht _ hz _ hw
  refine ⟨u,v,hu,hv,?_⟩
  let f := fun p : ℂ × ℂ => fun s : ℂ =>
    ‖F (push (u*p.1) α s) (push (v*p.2) β s) (-Complex.exp s)‖
  let S := Metric.closedBall (0:ℂ) 4
  have hf : Continuous (fun p : (ℂ × ℂ) × ℂ => f p.1 p.2) := by
    unfold f push
    exact (continuousPack h (by fun_prop) (by fun_prop) (by fun_prop)).norm
  have hi : (1,1) ∈ {p | ∀ s ∈ S, f p s < Real.exp (-b*M)} := by
    intro s hs
    have h1 : ‖s‖ ≤ 4 := by simpa [S,Metric.mem_closedBall] using hs
    simpa [f] using he s ((Complex.abs_re_le_norm _).trans h1)
      ((Complex.abs_im_le_norm _).trans h1)
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp ((tube (isCompact_closedBall _ _) hf _).mem_nhds hi)
  refine ⟨ε,hε,fun a d ha hd s hs => ?_⟩
  exact he (show (a,d) ∈ Metric.ball ((1,1):ℂ × ℂ) ε by
    simpa [Metric.mem_ball,Prod.dist_eq,dist_eq_norm] using And.intro ha hd)
    s (by simpa [S,Metric.mem_closedBall] using hs)
end TripleFlow
end

-- Align the third phase exactly. Additional full periods of this phase give dense rotations of the first two phases.
noncomputable section
namespace TripleFlow
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {A B L ε x y h t : ℝ} {z w u v s : ℂ} {N M m n K : ℕ}

def shell := {z : ℂ | ‖z‖ ∈ Set.Icc ((1:ℝ)/2) 1}

def advance (s : ℂ) (n : ℕ) := s + (n:ℂ)*(2*π*Complex.I)

lemma advance_re (s : ℂ) (n : ℕ) : (advance s n).re = s.re := by simp [advance]

lemma advance_im (s : ℂ) (n : ℕ) : s.im ≤ (advance s n).im := by
  simp [advance]; positivity

lemma advance_exp (s : ℂ) (n : ℕ) :
    Complex.exp (advance s n) = Complex.exp s := by
  rw [advance,Complex.exp_add,Complex.exp_nat_mul,Complex.exp_two_pi_mul_I,one_pow,mul_one]

lemma advance_push (s : ℂ) (n : ℕ) (z : ℂ) (a : ℝ) :
    push z a (advance s n) = push z a s * step a ^ n := by
  unfold push advance step rot
  rw [mul_add,Complex.exp_add,mul_assoc z,← Complex.exp_nat_mul]
  push_cast
  rw [show (a:ℂ)*(n*(2*π*Complex.I)) = n*(2*π*a*Complex.I) by ring]

lemma align (hv : v ∈ shell) :
    ∃ s : ℂ, s.re ∈ Set.Icc (0:ℝ) 1 ∧ 0 ≤ s.im ∧ v * Complex.exp s = -1 := by
  have hp : 0 < ‖v‖ := lt_of_lt_of_le (by norm_num) hv.1
  have hh : v ≠ 0 := norm_pos_iff.mp hp
  refine ⟨advance (-Complex.log (-v)) 1,?_,?_,?_⟩
  · rw [advance_re,Complex.neg_re,Complex.log_re,norm_neg]
    have h1 := Real.log_le_log (show (0:ℝ)<1/2 by norm_num) hv.1
    rw [Real.log_div one_ne_zero (by norm_num),Real.log_one] at h1
    have h2 := Real.log_le_log hp hv.2
    rw [Real.log_one] at h2
    constructor <;> linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  · simp [advance,Complex.log_im]
    linarith [Complex.arg_le_pi (-v),Real.pi_pos]
  · rw [advance_exp,Complex.exp_neg,Complex.exp_log (neg_ne_zero.mpr hh),inv_neg,mul_neg,
      mul_inv_cancel₀ hh]

lemma shell_push (hz : z ∈ shell) (hs : s.re ∈ Set.Icc (0:ℝ) 1)
    (ha : 0 < A) (hb : A ≤ 1) : ‖push z A s‖ ∈ belt := by
  rw [push,norm_mul,Complex.norm_exp,Complex.re_ofReal_mul]
  have he := mul_nonneg ha.le hs.1
  have ht := mul_le_mul hb hs.2 hs.1 zero_le_one
  rw [one_mul] at ht
  constructor
  · simpa using mul_le_mul hz.1 (Real.one_le_exp he) (by norm_num) (norm_nonneg _)
  · have : Real.exp (A*s.re) ≤ 4 :=
      (Real.exp_le_exp.mpr ht).trans (by linarith [Real.exp_one_lt_d9])
    simpa using mul_le_mul hz.2 this (Real.exp_pos _).le zero_le_one
end TripleFlow
end

-- Round the continuous time upwards. The rounding error fits in the imaginary part of the disk already controlled by the estimate.
noncomputable section
namespace TripleFlow
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {A B L ε x y h t : ℝ} {z w u v s : ℂ} {N M m n K : ℕ}

def slot (j : ℕ) (x : ℝ) := ((x:ℂ) + Complex.I * j) * Real.log 5

lemma log5_two : Real.log 5 ≤ 2 := by
  have he : (5:ℝ) ≤ Real.exp 2 := by
    rw [show (2:ℝ)=1+1 by norm_num,Real.exp_add]
    nlinarith [Real.exp_one_gt_d9]
  exact (Real.log_le_iff_le_exp (by norm_num)).mpr he

lemma nearest (hs : s.re ∈ Set.Icc (0:ℝ) 1) (ht : 0 ≤ s.im) :
    ∃ j : ℕ, ∀ x ∈ Set.Icc (0:ℝ) 1, ‖slot j x - s‖ ≤ 4 := by
  let j := ⌈s.im / Real.log 5⌉₊
  have hp := log5p
  have hq := log5_two
  have h1 : s.im ≤ j * Real.log 5 := (div_le_iff₀ hp).mp (Nat.le_ceil _)
  have h2 : ((j:ℝ)-1)*Real.log 5 < s.im := by
    rw [← lt_div_iff₀ hp]
    exact sub_lt_iff_lt_add.mpr (Nat.ceil_lt_add_one (div_nonneg ht hp.le))
  refine ⟨j,fun x hx => ?_⟩
  have he : slot j x-s =
      (((x*Real.log 5 - s.re:ℝ):ℂ) +
        (((j:ℝ)*Real.log 5-s.im:ℝ):ℂ)*Complex.I) := by
    apply Complex.ext <;> simp [slot] <;> ring
  have hr : |x*Real.log 5 - s.re| ≤ 2 := by
    rw [abs_le]
    constructor <;> nlinarith [hx.1,hx.2,hs.1,hs.2]
  have hi : |(j:ℝ)*Real.log 5 - s.im| ≤ 2 := by rw [abs_le];constructor <;> linarith
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs]
  linarith

lemma adapt (hz : z ∈ shell) (hw : w ∈ shell) (hv : v ∈ shell)
    {F : ℂ → ℂ → ℂ → ℂ} (hp : Pack M F) (ht : Tiny B M F) :
    ∃ s : ℂ, s.re ∈ Set.Icc (0:ℝ) 1 ∧ 0 ≤ s.im ∧ v * Complex.exp s = -1 ∧
      ∀ t : ℂ, ‖t‖ ≤ 4 → ‖F (push (push z α s) α t) (push (push w β s) β t)
        (-Complex.exp t)‖ < Real.exp (-B*M) := by
  obtain ⟨s,hs,hi,he⟩ := align hv
  have ha : α ≤ 1 := (div_le_one log5p).mpr (Real.log_le_log (by norm_num) (by norm_num))
  have hb : β ≤ 1 := (div_le_one log5p).mpr (Real.log_le_log (by norm_num) (by norm_num))
  have h1 := shell_push hz hs posA ha
  have h2 := shell_push hw hs posB hb
  obtain ⟨u,d,hu,hd,ε,hε,h⟩ := open_tiny hp h1 h2 ht
  have h3 : 0 < ‖push z α s‖ := lt_of_lt_of_le (by norm_num) h1.1
  have h4 : 0 < ‖push w β s‖ := lt_of_lt_of_le (by norm_num) h2.1
  have hu' : u ≠ 0 := norm_ne_zero_iff.mp (hu.trans_ne h3.ne')
  have hd' : d ≠ 0 := norm_ne_zero_iff.mp (hd.trans_ne h4.ne')
  obtain ⟨n,hn,hm⟩ := dense_pair
    (show ‖push z α s/u‖ = 1 by rw [norm_div,hu,div_self h3.ne'])
    (show ‖push w β s/d‖ = 1 by rw [norm_div,hd,div_self h4.ne']) hε
  refine ⟨advance s n,by rw [advance_re];exact hs,hi.trans (advance_im _ _),
    by rw [advance_exp,he],fun t hgt => ?_⟩
  have hv' := h _ _ hn hm t hgt
  rwa [advance_push,advance_push,← mul_div_cancel₀ (push z α s) hu',
    ← mul_div_cancel₀ (push w β s) hd',mul_assoc u,mul_assoc d]
end TripleFlow
end

noncomputable section
namespace TripleFlow
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {A B L ε x y h t : ℝ} {z w u v s : ℂ} {N M m n K : ℕ}

lemma compact_shell : IsCompact shell := by
  refine (isCompact_closedBall (0:ℂ) 1).of_isClosed_subset
    (isClosed_Icc.preimage continuous_norm) ?_
  intro z hz
  rw [Metric.mem_closedBall,dist_zero_right]
  exact hz.2

lemma push_sub (z : ℂ) (a : ℝ) (s t : ℂ) :
    push (push z a s) a (t-s) = push z a t := by
  rw [push,push,push,mul_assoc,← Complex.exp_add,← mul_add,add_sub_cancel]

def orbit (F : ℂ → ℂ → ℂ → ℂ) (z w v : ℂ) (j : ℕ) (x : ℝ) :=
  F (push z α (slot j x)) (push w β (slot j x)) (v*Complex.exp (slot j x))

lemma uniform {F : ℂ → ℂ → ℂ → ℂ} (hp : Pack M F) (ht : Tiny B M F) :
    ∃ J : ℕ, ∀ z ∈ shell, ∀ w ∈ shell, ∀ v ∈ shell, ∃ j : ℕ, j ≤ J ∧
      ∀ x ∈ Set.Icc (0:ℝ) 1, ‖orbit F z w v j x‖ < Real.exp (-B*M) := by
  let U := fun j : ℕ => {p : ℂ × ℂ × ℂ | ∀ x ∈ Set.Icc (0:ℝ) 1,
    ‖orbit F p.1 p.2.1 p.2.2 j x‖ < Real.exp (-B*M)}
  have ho (j : ℕ) : IsOpen (U j) := by
    apply tube (f:=fun (p : ℂ × ℂ × ℂ) x => ‖orbit F p.1 p.2.1 p.2.2 j x‖) isCompact_Icc
    unfold orbit push slot
    exact (continuousPack hp (by fun_prop) (by fun_prop) (by fun_prop)).norm
  have hU : shell ×ˢ (shell ×ˢ shell) ⊆ ⋃ j, U j := by
    rintro ⟨z,w,v⟩ ⟨hz,hw,hv⟩
    obtain ⟨s,hs,hi,he,h⟩ := adapt hz hw hv hp ht
    obtain ⟨j,hj⟩ := nearest hs hi
    refine Set.mem_iUnion.mpr ⟨j,fun x hx => ?_⟩
    have e := h _ (hj x hx)
    have ev : -Complex.exp (slot j x-s) = v*Complex.exp (slot j x) := by
      rw [← neg_one_mul,← he,mul_assoc,← Complex.exp_add,add_sub_cancel]
    rw [push_sub,push_sub,ev] at e
    exact e
  obtain ⟨S,hS⟩ := (compact_shell.prod (compact_shell.prod compact_shell)).elim_finite_subcover U ho hU
  refine ⟨S.sup id,fun z hz w hw v hv => ?_⟩
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (hS (Set.mk_mem_prod hz (Set.mk_mem_prod hw hv)))
  obtain ⟨hj,h⟩ := Set.mem_iUnion.mp hj
  exact ⟨j,le_sup (f:=id) hj,h⟩
end TripleFlow
end

-- Pass from polynomial coefficients to probability weights on the required set.
noncomputable section
namespace TripleFlow
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {A B L ε x y h t : ℝ} {z w u v s : ℂ} {N M m n K : ℕ}

def space (N : ℕ) :=
  let V := Finset.range (N+1)
  (V ×ˢ (V ×ˢ V)).filter (fun t => 2^t.1 * 3^t.2.1 * 5^t.2.2 ≤ N)

lemma in_space {p : ℕ × ℕ × ℕ} (hf : Fuel p M) : p ∈ space (30^M) := by
  obtain ⟨h1,h2,h3⟩ := hf
  have hn := Nat.lt_pow_self (n:=M) (by norm_num : 1 < 30)
  simp only [space,mem_filter,mem_product,mem_range]
  refine ⟨⟨by omega,by omega,by omega⟩,?_⟩
  calc
    _ ≤ 2^M * 3^M * 5^M := Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) h1)
        (Nat.pow_le_pow_right (by norm_num) h2)) (Nat.pow_le_pow_right (by norm_num) h3)
    _ = _ := by rw [← mul_pow,← mul_pow]; rfl

def phase (p : ℕ × ℕ × ℕ) (z w v : ℂ) (j : ℕ) (x : ℝ) :=
  Mon p z w v * Complex.exp (((x:ℂ)+Complex.I*j) *
    Real.log ((2:ℝ)^p.1*3^p.2.1*5^p.2.2))

lemma shifted (p : ℕ × ℕ × ℕ) (z w v : ℂ) (j : ℕ) (x : ℝ) :
    Mon p (push z α (slot j x)) (push w β (slot j x)) (v*Complex.exp (slot j x)) =
      phase p z w v j x := by
  have e : Real.log ((2:ℝ)^p.1*3^p.2.1*5^p.2.2) =
      ((p.1:ℝ)*α + p.2.1*β + p.2.2)*Real.log 5 := by
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_pow,Real.log_pow,Real.log_pow,α,β]
    have := log5p
    field_simp
  unfold phase Mon push
  rw [e]
  simp only [mul_pow,← Complex.exp_nat_mul]
  rw [show ((x:ℂ)+Complex.I*j)*↑(((p.1:ℝ)*α+p.2.1*β+p.2.2)*Real.log 5) =
      p.1*(α*slot j x)+p.2.1*(β*slot j x)+p.2.2*slot j x by
        unfold slot;push_cast;ring,Complex.exp_add,Complex.exp_add]
  ring
end TripleFlow
end

noncomputable section
namespace TripleFlow
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {A B L ε x y h t : ℝ} {z w u v s : ℂ} {N M m n K : ℕ}

lemma weights {F : ℂ → ℂ → ℂ → ℂ} (hp : Pack M F) (hf : 1 ≤ ‖F 1 1 1‖) :
    ∃ u : ℕ × ℕ × ℕ → ℝ, (∀ p ∈ space (30^M), 0 ≤ u p) ∧
      (∑ p ∈ space (30^M), u p) = 1 ∧
      ∀ z w v : ℂ, ∀ j : ℕ, ∀ x : ℝ,
        ‖∑ p ∈ space (30^M), (u p:ℂ) * phase p z w v j x‖ ≤ ‖orbit F z w v j x‖ := by
  obtain ⟨ι,S,p,a,ha,h⟩ := hp
  have hS (i : ι) (hi : i∈S) := in_space (ha i hi).2
  let t := ∑ i ∈ S, a i
  have ht : 1 ≤ t := by
    have h0 : F 1 1 1 = (t:ℂ) := by simp [h,Mon,t]
    have h1 : 0 ≤ t := sum_nonneg fun i hi => (ha _ hi).1
    rwa [h0,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h1] at hf
  have ht' : 0 < t := by linarith
  let u := fun q => (∑ i ∈ S with p i = q, a i)/t
  refine ⟨u,fun q _ => div_nonneg (sum_nonneg fun i hi =>
    (ha i (mem_filter.mp hi).1).1) ht'.le,?_,?_⟩
  · unfold u
    rw [← sum_div,sum_fiberwise_of_maps_to hS a]
    exact div_self ht'.ne'
  intro z w v j x
  have he : (∑ q ∈ space (30^M), (u q:ℂ) * phase q z w v j x) =
      orbit F z w v j x / (t:ℂ) := by
    unfold orbit
    rw [h,← sum_fiberwise_of_maps_to hS, sum_div]
    refine sum_congr rfl fun q _ => ?_
    unfold u
    rw [Complex.ofReal_div,Complex.ofReal_sum,div_mul_eq_mul_div,sum_mul]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    rw [(mem_filter.mp hi).2,shifted]
  rw [he,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht']
  exact div_le_self (norm_nonneg _) ht
end TripleFlow
end

-- A fixed power amplification lets the allowed integer time bound exceed the compactness bound without any quantitative recurrence theorem.
noncomputable section
namespace TripleFlow
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {A B L ε x y h t : ℝ} {z w u v s : ℂ} {N M m n K : ℕ}

lemma witness (hA : 0 < A) :
    ∃ N : ℕ, 2 ≤ N ∧ ∃ u : ℕ × ℕ × ℕ → ℝ,
      (∀ t ∈ space N, 0 ≤ u t) ∧ (∑ t ∈ space N, u t) = 1 ∧
      ∀ z ∈ shell, ∀ w ∈ shell, ∀ v ∈ shell, ∃ j : ℕ, j ≤ N^3 ∧
      ∀ x ∈ Set.Icc (0:ℝ) 1,
        ‖∑ p ∈ space N, (u p:ℂ) * phase p z w v j x‖ < (N:ℝ)^(-A) := by
  let B := A * Real.log 30
  have hb : 0 < B := mul_pos hA (Real.log_pos (by norm_num))
  obtain ⟨M,F,hM,hp,hf,ht⟩ := tiny hb
  obtain ⟨J,hJ⟩ := uniform hp ht
  let n := J+1
  have hn : 0 < n := Nat.succ_pos _
  have hmn : 0 < M*n := Nat.mul_pos hM hn
  have hN : M*n < 30^(M*n) := Nat.lt_pow_self (by norm_num)
  have hf' : 1 ≤ ‖F 1 1 1 ^n‖ := by rw [norm_pow];exact one_le_pow₀ hf
  obtain ⟨u,hu,he,h⟩ := weights (hp.pow n) hf'
  refine ⟨30^(M*n),by omega,u,hu,he,fun z hz w hw v hv => ?_⟩
  obtain ⟨j,hj,hs⟩ := hJ _ hz _ hw _ hv
  have hj' : J ≤ M*n := (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ hM)
  refine ⟨j,hj.trans (hj'.trans (hN.le.trans (Nat.le_self_pow (by decide) _))),
    fun x hx => (h z w v j x).trans_lt ?_⟩
  change ‖orbit F z w v j x ^ n‖ < _
  rw [norm_pow]
  refine (pow_lt_pow_left₀ (hs x hx) (norm_nonneg _) hn.ne').trans_eq ?_
  push_cast
  rw [← Real.exp_nat_mul,Real.rpow_def_of_pos (by positivity),Real.log_pow]
  unfold B
  push_cast
  congr 1
  ring
end TripleFlow
end


theorem Conjectures.Cuts.Refute73775f91b89b5686656d203d : ¬ (open scoped Classical in
∃ A : ℝ, 0 < A ∧ ∀ N : ℕ, 2 ≤ N →
let V := Finset.range (N+1)
let S := (V ×ˢ (V ×ˢ V)).filter (fun t => 2^t.1*3^t.2.1*5^t.2.2 ≤ N)
∀ u : ℕ × ℕ × ℕ → ℝ, (∀ t ∈ S, 0 ≤ u t) → (∑ t ∈ S, u t) = 1 →
∃ z w v : ℂ, ‖z‖ ∈ Set.Icc (1/2:ℝ) 1 ∧ ‖w‖ ∈ Set.Icc (1/2:ℝ) 1 ∧ ‖v‖ ∈ Set.Icc (1/2:ℝ) 1 ∧
∀ j : ℕ, j ≤ N^3 → ∃ x ∈ Set.Icc (0:ℝ) 1,
 (N:ℝ)^(-A) ≤ ‖∑ t ∈ S, (u t:ℂ)*z^t.1*w^t.2.1*v^t.2.2 *
  Complex.exp (((x:ℂ)+Complex.I*j)*Real.log ((2:ℝ)^t.1*3^t.2.1*5^t.2.2))‖) := by
  rintro ⟨A,hA,H⟩
  obtain ⟨N,hN,u,hu,he,h⟩ := TripleFlow.witness hA
  obtain ⟨z,w,v,hz,hw,hv,ht⟩ := H N hN u hu he
  obtain ⟨j,hj,hx⟩ := h z hz w hw v hv
  obtain ⟨x,hx',hl⟩ := ht j hj
  apply (not_lt_of_ge hl)
  simpa only [TripleFlow.space,TripleFlow.phase,TripleFlow.Mon,mul_assoc] using hx x hx'
