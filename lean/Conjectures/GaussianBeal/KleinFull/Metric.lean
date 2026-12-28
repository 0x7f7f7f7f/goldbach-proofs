import Conjectures.GaussianBeal.KleinFull.Reduce

namespace GKlein.Cub

def dy : G := ⟨1,1⟩
def rt : G := ⟨2,1⟩
def lf : G := ⟨1,2⟩

def Usable (c g : G) : Prop :=
  g ∣ c ∧ IsCoprime g 3 ∧ (¬dy ∣ g ∨ ¬dy^6 ∣ c) ∧
    (¬rt ∣ g ∨ ¬rt^2 ∣ c) ∧ (¬lf ∣ g ∨ ¬lf^2 ∣ c)

structure Bound (c x : G) : Prop where
  hc : 1 ≤ N c
  cc : N c ≤ 570^2
  xx : N x ≤ 63000^2
  clean : ∀ g : G, Usable c g → IsCoprime x g
  three : (3:G) ∣ c → ¬(9:G) ∣ c → ¬(3:G) ∣ x

structure Data (c x : G) (f : Form) (p q : G) : Prop extends Bound c x, Hit c x f p q where
  ha : f.a ≠ 0
  high : dy ∣ c → dy ∣ x → dy^10 ∣ x
  low : ∀ l : G, Prime l → l ∣ c → l ∣ x → l^2 ∣ x
  extra3 : (3:G) ∣ c → (3:G) ∣ x → (3:G)^4 ∣ c

namespace Metric

lemma nm (a b : G) : N (a*b) = N a*N b := by simp only [N,Zsqrtd.norm_mul,Int.natAbs_mul]

lemma np (a : G) (n : ℕ) : N (a^n) = N a^n := by
  induction n with
  | zero => simp [N]
  | succ n ih => rw [pow_succ,nm,ih,pow_succ]

lemma nz (z : G) : 0 < N z ↔ z ≠ 0 := by
  rw [Nat.pos_iff_ne_zero,N,Ne,Int.natAbs_eq_zero,GaussianInt.norm_eq_zero]

lemma estimate (C L u v a : ℝ) (hl : 0 ≤ L) (hc : 0 ≤ C) (hu : 0 ≤ u)
    (hv : 0 ≤ v) (ha : 0 ≤ a)
    (eq : 2*L^3 = u+4*C*v+6*L*a)
    (hm : 4*a ≤ L^2)
    (hC : C ≤ 570) (ha' : a ≤ 63000^2)
    (hu' : u ≤ 4*(63000^3+570^5)) (hv' : v ≤ 570^4) :
    L ≤ 134000 := by
  by_contra! h
  have t := Least.compare 134000 L a u (4*C*v) (by norm_num) h.le ha hm eq
  have hw : 4*C*v ≤ 4*570*570^4 := by gcongr
  linarith only [t,ha',hu',hw]

lemma limits (n : ℕ) (C : ℝ) (hc : 0 ≤ C) (he : C^2 = (n:ℝ)) :
    (Nat.sqrt (n * 64^2) : ℝ) ≤ C*64 ∧ C*64 ≤ ((Nat.sqrt (n * 64^2) + 1 : ℕ):ℝ) := by
  have hlo : (Nat.sqrt (n * 64^2) : ℝ)^2 ≤ (C*64)^2 := by
    rw [mul_pow,he]
    exact_mod_cast Nat.sqrt_le' (n * 64^2)
  have hhi : (C*64)^2 ≤ ((Nat.sqrt (n * 64^2) + 1 : ℕ):ℝ)^2 := by
    rw [mul_pow,he]
    exact_mod_cast (Nat.lt_succ_sqrt' (n * 64^2)).le
  constructor
  · exact le_of_sq_le_sq hlo (by positivity)
  · exact le_of_sq_le_sq hhi (by positivity)

private lemma u_bound {c x : G} {f : Form} {p q : G} (h : Data c x f p q) :
    N (UAt f p q) ≤ 4*(63000^3+570^5) := by
  have hs : UAt f p q ^ 2 = 4*x^3 + 4*c^5 := by
    rw [uAt_square,h.dc,h.value,h.hess]
    ring
  have h₁ : ‖(x:ℂ)‖ ≤ 63000 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [← Least.castN]; exact_mod_cast h.xx
  have h₂ : ‖(c:ℂ)‖ ≤ 570 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [← Least.castN]; exact_mod_cast h.cc
  have hh := congrArg GaussianInt.toComplex hs
  simp only [map_pow,map_add,map_mul,map_ofNat] at hh
  apply (Nat.cast_le (α:=ℝ)).mp
  rw [Least.castN,←norm_pow,hh]
  push_cast
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,norm_pow,norm_pow,show ‖(4:ℂ)‖=4 by norm_num,show (1240864822800000:ℝ) = 4*63000^3+4*570^5 by norm_num]
  gcongr

private lemma normH {f : Form} (p q : G) (j k : ℂ) (hh : (H f p q : ℂ)=j*k) :
    4*(N (H f p q) : ℝ) ≤ (‖j‖^2+‖k‖^2)^2 := by
  rw [Least.castN,hh,norm_mul]
  nlinarith only [sq_nonneg (‖j‖^2-‖k‖^2)]

lemma length_control {c x : G} {f : Form} {p q : G} (h : Data c x f p q)
    (r s : G) :
    ∃ C L : ℝ, 0 ≤ C ∧ C^2=(N c:ℝ) ∧ 0 ≤ L ∧
      2*L^3=(N (UAt f r s) : ℝ)+4*C*(N (V f r s) : ℝ)+6*L*(N (H f r s) : ℝ) ∧
      4*(N (H f r s) : ℝ) ≤ L^2 ∧
      4*C*(N (p*s-q*r) : ℝ) ≤ 134000*L := by
  obtain ⟨δ,hδ⟩ := IsAlgClosed.exists_pow_nat_eq (c:ℂ) (n:=2) (by decide)
  have hn : δ ≠ 0 := by
    intro he
    apply (nz _).mp h.hc
    exact GaussianInt.toComplex_eq_zero.mp (by rw [←hδ,he];norm_num)
  have hd := congrArg GaussianInt.toComplex h.dc
  simp only [Disc,map_add,map_sub,map_mul,map_pow,map_ofNat,←hδ] at hd
  obtain ⟨j,k,l,n,det,ha,hb,hD,he⟩ := diagonal (f.a:ℂ) (f.b:ℂ) (f.d:ℂ) (f.e:ℂ) δ
    (mt GaussianInt.toComplex_eq_zero.mp h.ha) hd
  have ff := (cubicFacts c δ j k l n hδ hn det f ha hb hD he).2.2
  let J (u v : G) := j*(u:ℂ)+l*(v:ℂ)
  let K (u v : G) := k*(u:ℂ)+n*(v:ℂ)
  let L (u v : G) := ‖J u v‖^2+‖K u v‖^2
  have hp (u v : G) : 0 ≤ L u v := by dsimp only [L]; positivity
  have lp (u v : G) : 2*(L u v)^3 = (N (UAt f u v):ℝ) +
      4*‖δ‖^2*(N (V f u v):ℝ)+6*(L u v)*(N (H f u v):ℝ) :=
    Least.length_id c f h.dc δ hδ u v (J u v) (K u v) (ff u v).1 (ff u v).2
  have hc : (‖δ‖^2)^2=(N c:ℝ) := by rw [Least.castN,←hδ,norm_pow]
  have hcp := sq_nonneg ‖δ‖
  have hu : L p q ≤ 134000 := by
    apply estimate _ _ _ _ _ (hp p q) hcp (by positivity) (by positivity) (by positivity)
      (lp p q) (normH p q _ _ (ff p q).1)
    · apply le_of_sq_le_sq _ (by norm_num)
      rw [hc];exact_mod_cast h.cc
    · rw [h.hess];exact_mod_cast h.xx
    · exact_mod_cast u_bound h
    · rw [h.value,np,show 4=2*2 by decide,pow_mul]
      exact_mod_cast Nat.pow_le_pow_left h.cc 2
  refine ⟨‖δ‖^2,L r s,hcp,hc,hp r s, lp r s,normH r s _ _ (ff r s).1,?_⟩
  have hv : J p q*K r s-K p q*J r s = (-2*δ)*(↑(p*s-q*r : G):ℂ) := by
    rw [←det,GaussianInt.toComplex_sub,GaussianInt.toComplex_mul,GaussianInt.toComplex_mul]
    unfold J K
    ring
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hu (hp r s))
  have hh := Hermite.det_bound (J p q) (K p q) (J r s) (K r s)
  rw [hv,norm_mul,norm_mul,norm_neg,show ‖(2:ℂ)‖=2 by norm_num,mul_pow,mul_pow,
    ←Least.castN] at hh
  norm_num only [show (2:ℝ)^2=4 by norm_num] at hh
  exact hh

def limit (c : G) (f : Form) (r s D : G) (n : ℕ) : Bool :=
  let a := Nat.sqrt (N c*64^2)
  let t := 4*a*N D*(n+1)
  let B := 134000*64
  decide (B^3*N (UAt f r s)+4*134000^3*64^2*(a+1)*N (V f r s)+
    6*t*B^2*N (H f r s)<2*t^3)

private lemma boundR (C L u v a b t : ℝ)
    (hc : 0 ≤ C) (ht : 0 ≤ t) (hv : 0 ≤ v) (ha : 0 ≤ a)
    (hb : C*64 ≤ b+1)
    (he : 2*L^3=u+4*C*v+6*L*a) (hm : 4*a ≤ L^2)
    (h : (134000*64)^3*u+4*134000^3*64^2*(b+1)*v+
      6*t*(134000*64)^2*a < 2*t^3) :
    134000*64*L < t := by
  by_contra! hi
  have hq := Least.compare (t/(134000*64)) L a u (4*C*v)
    (by positivity) (by linarith) ha hm he
  have hx := mul_le_mul_of_nonneg_right hb hv
  linarith only [hq,hx,h]

lemma limit_sound {c x : G} {f : Form} {p q : G} (h : Data c x f p q)
    (r s D : G) (n : ℕ) (hl : limit c f r s D n = true) :
    N (p*s-q*r) < N D*(n+1) := by
  obtain ⟨C,L,hc,hcc,_,he,hm,hd⟩ := length_control h r s
  let b := Nat.sqrt (N c*64^2)
  let t := 4*b*N D*(n+1)
  obtain ⟨hlo,hhi⟩ := limits (N c) C hc hcc
  have hh : (134000*64:ℝ)^3*(N (UAt f r s):ℝ)+4*134000^3*64^2*((b:ℝ)+1)*(N (V f r s):ℝ)+
      6*(t:ℝ)*(134000*64)^2*(N (H f r s):ℝ) < 2*(t:ℝ)^3 := by
    unfold limit at hl
    exact_mod_cast of_decide_eq_true hl
  have ub := boundR C L _ _ _ (b:ℝ) (t:ℝ) hc (by positivity) (by positivity)
    (by positivity) (by exact_mod_cast hhi) he hm hh
  by_contra! hn
  have hlo' : (b:ℝ) ≤ C*64 := hlo
  have hl' := mul_le_mul_of_nonneg_right hlo' (show (0:ℝ) ≤ (N D:ℝ)*(n+1) by positivity)
  have hn' : (N D:ℝ)*(n+1) ≤ (N (p*s-q*r):ℝ) := by exact_mod_cast hn
  have hm' := mul_le_mul_of_nonneg_left hn' hc
  unfold t at ub
  push_cast at ub
  linarith only [hl',hm',hd,ub]

end Metric
end GKlein.Cub
