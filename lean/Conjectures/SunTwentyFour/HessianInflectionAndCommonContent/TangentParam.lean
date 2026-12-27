import Conjectures.SunTwentyFour.HessianInflectionAndCommonContent.CommonDefs
import Conjectures.SunTwentyFour.HessianInflectionAndCommonContent.HenselContent
import Conjectures.SunTwentyFour.HessianInflectionAndCommonContent.CubicWeil
import Conjectures.SunTwentyFour.HessianInflectionAndCommonContent.StationaryPhaseQuad

namespace SunHessianInflection

open Finset

noncomputable section

lemma norm_cubic_eC_sum_le {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    {a b : ℤ} (ha : ¬ (p : ℤ)∣a) :
    ‖∑ x ∈ range p,eC (((a*(x : ℤ)^3+b*(x : ℤ) : ℤ) : ℝ) / (p : ℝ))‖ ≤ 2*Real.sqrt (p : ℝ) := by
  let : Fact p.Prime := ⟨hp⟩
  have heq : (∑ x ∈ range p,eC (((a*(x : ℤ)^3+b*(x : ℤ) : ℤ) : ℝ) / (p : ℝ)))=∑ x ∈ range p,Complex.exp (2*Real.pi*Complex.I*(((a*(x : ℤ)^3+b*(x : ℤ)) : ℤ) : ℝ) / (p : ℝ)) := by
    refine sum_congr rfl fun x _ => ?_
    unfold eC;congr 1;push_cast;ring
  rw [heq]
  exact cubic_exp_sum_int_bound p hp5 ha

lemma exists_inv_mod_prime_pow {p k : ℕ} (hp : p.Prime) {c : ℤ}
    (hc : ¬ (p : ℤ)∣c) : ∃ u : ℤ,(p : ℤ)^k∣c*u - 1 := by
  have hcop : IsCoprime c ((p : ℤ)^k) :=
    ((Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hp)).mpr hc).symm.pow_right
  obtain ⟨u,v,huv⟩ := hcop
  exact ⟨u,⟨-v,by linear_combination huv⟩⟩

lemma prime_pow_dvd_of_coprime_mul' {p j : ℕ} {c x : ℤ} (hp : p.Prime)
    (hc : ¬ (p : ℤ)∣c) (h : (p : ℤ)^j∣c*x) : (p : ℤ)^j∣x :=
  (((Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hp)).mpr hc).pow_left).dvd_of_dvd_mul_left h

lemma not_dvd_mul_of_prime {p : ℕ} (hp : p.Prime) {a b : ℤ}
    (ha : ¬ (p : ℤ)∣a) (hb : ¬ (p : ℤ)∣b) : ¬ (p : ℤ)∣a*b := fun hd =>
  ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hd).elim ha hb

lemma not_dvd_of_congr {p : ℕ} {a b : ℤ} (ha : ¬ (p : ℤ)∣a)
    (hdiff : (p : ℤ)∣b - a) : ¬ (p : ℤ)∣b := fun hb =>
  ha (by simpa using dvd_sub hb hdiff)

lemma int_emod_nat_rep {p n : ℕ} (hp : 0 < p) (x : ℤ) :
    let r := Int.toNat (x % ((p^n : ℕ) : ℤ))
    r < p^n∧(p : ℤ)^n∣(r : ℤ) - x := by
  intro r
  have hpos : (0 : ℤ) < ((p^n : ℕ) : ℤ) := Nat.cast_pos.mpr (pow_pos hp n)
  have hcast : (r : ℤ)=x % ((p^n : ℕ) : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne')
  have hlt : r < p^n := by have := Int.emod_lt_of_pos x hpos;omega
  refine ⟨hlt,?_⟩
  rw [hcast]
  have heq := Int.mul_ediv_add_emod x ((p^n : ℕ) : ℤ)
  refine ⟨-(x / ((p^n : ℕ) : ℤ)),?_⟩
  push_cast at heq ⊢;linarith

lemma eq_of_dvd_sub_lt {M a b : ℕ} (ha : a < M) (hb : b < M)
    (hd : (M : ℤ)∣(a : ℤ) - (b : ℤ)) : a=b := by
  have haZ : (a : ℤ) < (M : ℤ) := by exact_mod_cast ha
  have hbZ : (b : ℤ) < (M : ℤ) := by exact_mod_cast hb
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · have := Int.le_of_dvd (by omega : (0 : ℤ) < (b : ℤ) - (a : ℤ))
      (by simpa [neg_sub] using hd.neg_right);omega
  · rfl
  · have := Int.le_of_dvd (by omega : (0 : ℤ) < (a : ℤ) - (b : ℤ)) hd;omega

lemma rpow_quarter_prod_le {p a b k e : ℕ} (hp : 1 ≤ p) (h : 4*a+2*b ≤ 2*k+e) :
    ((p^a : ℕ) : ℝ)*Real.sqrt ((p^b : ℕ) : ℝ) ≤ Real.sqrt ((p^k : ℕ) : ℝ)*((p^e : ℕ) : ℝ)^((1 : ℝ) / 4) := by
  have h1 : (0 : ℝ) ≤ ((p^a : ℕ) : ℝ)*Real.sqrt ((p^b : ℕ) : ℝ) := by positivity
  have h2 : (0 : ℝ) ≤ Real.sqrt ((p^k : ℕ) : ℝ)*((p^e : ℕ) : ℝ)^((1 : ℝ) / 4) := by
    positivity
  rw [← pow_le_pow_iff_left₀ h1 h2 (show (4 : ℕ) ≠ 0 by norm_num),mul_pow,mul_pow]
  have hsq : ∀ m : ℕ,(Real.sqrt ((p^m : ℕ) : ℝ))^(4 : ℕ)=(p : ℝ)^(2*m) := fun m => by
    rw [show (4 : ℕ)=2*2 by norm_num,pow_mul,Real.sq_sqrt (Nat.cast_nonneg _)]
    push_cast;rw [← pow_mul,mul_comm]
  have ha : (((p^a : ℕ) : ℝ))^(4 : ℕ)=(p : ℝ)^(4*a) := by
    push_cast;rw [← pow_mul,mul_comm]
  have hr : (((p^e : ℕ) : ℝ)^((1 : ℝ) / 4))^(4 : ℕ)=(p : ℝ)^e := by
    rw [← Real.rpow_natCast,← Real.rpow_mul (Nat.cast_nonneg _)];norm_num
  rw [ha,hsq b,hsq k,hr,← pow_add,← pow_add]
  exact pow_le_pow_right₀ (by exact_mod_cast hp) h

def HaZ (a t : ℤ) : ℤ := 8*a^3+216*a^2*t+862*a*t^2 - 12*t^3
def HtZ (a t : ℤ) : ℤ := 72*a^3+862*a^2*t - 36*a*t^2 - 144*t^3

lemma jac_F0_Hpoly (a t : ℤ) :
    FaZ a t*HtZ a t - FtZ a t*HaZ a t=-24*C3poly a t := by
  simp only [FaZ,FtZ,HaZ,HtZ,C3poly,C3q];ring

lemma F0Z_shift_sq (a t u v P : ℤ) :
    P^2∣F0Z (a+P*u) (t+P*v) - (F0Z a t+P*(u*FaZ a t+v*FtZ a t)) := by
  rw [F0Z_taylor]
  have h4 : F0Z (P*u) (P*v)=P^4*F0Z u v := by simp only [F0Z];ring
  rw [h4]
  refine ⟨(6*a^2*u^2+a^2*v^2+4*a*t*u*v+36*a*t*v^2+t^2*u^2+36*t^2*u*v+216*t^2*v^2)+P*(4*a*u^3+2*t*u^2*v+u*v^2*(2*a+36*t)+v^3*(12*a+144*t))+P^2*F0Z u v,by ring⟩

lemma Hpoly_shift_sq (a t u v P : ℤ) :
    P^2∣Hpoly (a+P*u) (t+P*v) - (Hpoly a t+P*(u*HaZ a t+v*HtZ a t)) := by
  refine ⟨(12*a^2*u^2+216*a*t*u^2+216*a^2*u*v+431*t^2*u^2+1724*a*t*u*v+431*a^2*v^2 - 36*t^2*u*v - 36*a*t*v^2 - 216*t^2*v^2)+P*(8*a*u^3+72*t*u^3+216*a*u^2*v+862*t*u^2*v+862*a*u*v^2 - 36*t*u*v^2 - 12*a*v^3 - 144*t*v^3)+P^2*Hpoly u v,?_⟩
  simp only [Hpoly,HaZ,HtZ];ring

lemma F0Z_sub_dvd {P a1 t1 a2 t2 : ℤ} (ha : P∣a1 - a2) (ht : P∣t1 - t2) :
    P∣F0Z a1 t1 - F0Z a2 t2 := by
  obtain ⟨qa,hqa⟩ := ha;obtain ⟨qt,hqt⟩ := ht
  rw [show a1=a2+P*qa by linarith,show t1=t2+P*qt by linarith]
  have h12 := dvd_add (dvd_trans ⟨P,by ring⟩ (F0Z_shift_sq a2 t2 qa qt P))
    (dvd_mul_right P (qa*FaZ a2 t2+qt*FtZ a2 t2))
  have hid : (F0Z (a2+P*qa) (t2+P*qt) - (F0Z a2 t2+P*(qa*FaZ a2 t2+qt*FtZ a2 t2)))+P*(qa*FaZ a2 t2+qt*FtZ a2 t2)=F0Z (a2+P*qa) (t2+P*qt) - F0Z a2 t2 := by ring
  rwa [hid] at h12

lemma FaZ_sub_dvd {P a1 t1 a2 t2 : ℤ} (ha : P∣a1 - a2) (ht : P∣t1 - t2) :
    P∣FaZ a1 t1 - FaZ a2 t2 := by
  obtain ⟨qa,hqa⟩ := ha;obtain ⟨qt,hqt⟩ := ht
  rw [show a1=a2+P*qa by linarith,show t1=t2+P*qt by linarith]
  refine ⟨qa*(12*a2^2+12*a2*P*qa+4*P^2*qa^2+2*t2^2)+qt*(4*a2*t2+2*a2*P*qt+4*P*qa*t2+2*P^2*qa*qt+36*t2^2+36*t2*P*qt+12*P^2*qt^2),?_⟩
  simp only [FaZ];ring

lemma FtZ_sub_dvd {P a1 t1 a2 t2 : ℤ} (ha : P∣a1 - a2) (ht : P∣t1 - t2) :
    P∣FtZ a1 t1 - FtZ a2 t2 := by
  obtain ⟨qa,hqa⟩ := ha;obtain ⟨qt,hqt⟩ := ht
  rw [show a1=a2+P*qa by linarith,show t1=t2+P*qt by linarith]
  refine ⟨qa*(4*a2*t2+2*P*qa*t2+36*t2^2)+qt*(2*a2^2+4*a2*P*qa+2*P^2*qa^2+72*a2*t2+36*a2*P*qt+72*P*qa*t2+36*P^2*qa*qt+432*t2^2+432*t2*P*qt+144*P^2*qt^2),?_⟩
  simp only [FtZ];ring

lemma Hpoly_sub_dvd {P a1 t1 a2 t2 : ℤ} (ha : P∣a1 - a2) (ht : P∣t1 - t2) :
    P∣Hpoly a1 t1 - Hpoly a2 t2 := by
  obtain ⟨qa,hqa⟩ := ha;obtain ⟨qt,hqt⟩ := ht
  rw [show a1=a2+P*qa by linarith,show t1=t2+P*qt by linarith]
  have h12 := dvd_add (dvd_trans ⟨P,by ring⟩ (Hpoly_shift_sq a2 t2 qa qt P))
    (dvd_mul_right P (qa*HaZ a2 t2+qt*HtZ a2 t2))
  have hid : (Hpoly (a2+P*qa) (t2+P*qt) - (Hpoly a2 t2+P*(qa*HaZ a2 t2+qt*HtZ a2 t2)))+P*(qa*HaZ a2 t2+qt*HtZ a2 t2)=Hpoly (a2+P*qa) (t2+P*qt) - Hpoly a2 t2 := by ring
  rwa [hid] at h12

lemma exists_curve_lift_1d {p N : ℕ} (hp : p.Prime) {a0 t0 u1 u2 : ℤ}
    (hF0 : (p : ℤ)∣F0Z a0 t0 - (N : ℤ))
    (hΔ : ¬ (p : ℤ)∣u1*FaZ a0 t0+u2*FtZ a0 t0) :
    ∀ k : ℕ,1 ≤ k→∃ r : ℤ,(p : ℤ)∣r∧(p : ℤ)^k∣F0Z (a0+r*u1) (t0+r*u2) - (N : ℤ) := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => exact ⟨0,dvd_zero _,by simpa using hF0⟩
    | succ k' =>
      obtain ⟨r,hrp,hrF⟩ := ih (by omega)
      set a' := a0+r*u1;set t' := t0+r*u2;set P : ℤ := (p : ℤ)^(k'+1)
      have ha_d : (p : ℤ)∣a' - a0 := by
        rw [show a' - a0=r*u1 by dsimp only [a'];ring];exact dvd_mul_of_dvd_left hrp _
      have ht_d : (p : ℤ)∣t' - t0 := by
        rw [show t' - t0=r*u2 by dsimp only [t'];ring];exact dvd_mul_of_dvd_left hrp _
      have hΔ' : ¬ (p : ℤ)∣u1*FaZ a' t'+u2*FtZ a' t' := by
        apply not_dvd_of_congr hΔ
        rw [show (u1*FaZ a' t'+u2*FtZ a' t') - (u1*FaZ a0 t0+u2*FtZ a0 t0)=u1*(FaZ a' t' - FaZ a0 t0)+u2*(FtZ a' t' - FtZ a0 t0) by ring]
        exact dvd_add (dvd_mul_of_dvd_right (FaZ_sub_dvd ha_d ht_d) _)
          (dvd_mul_of_dvd_right (FtZ_sub_dvd ha_d ht_d) _)
      obtain ⟨invΔ,hinv⟩ := exists_inv_mod_prime_pow (k := 1) hp hΔ'
      rw [pow_one] at hinv
      obtain ⟨q,hq⟩ := hrF
      set w : ℤ := -invΔ*q
      refine ⟨r+P*w,dvd_add hrp (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _),?_⟩
      rw [show a0+(r+P*w)*u1=a'+P*(w*u1) by dsimp only [a'];ring,show t0+(r+P*w)*u2=t'+P*(w*u2) by dsimp only [t'];ring]
      have hP2 : (p : ℤ)^(k'+1+1)∣P^2 := by
        dsimp only [P];rw [← pow_mul];exact pow_dvd_pow _ (by omega)
      have hrem := dvd_trans hP2 (F0Z_shift_sq a' t' (w*u1) (w*u2) P)
      have hlin : (p : ℤ)^(k'+1+1)∣(F0Z a' t'+P*((w*u1)*FaZ a' t'+(w*u2)*FtZ a' t')) - (N : ℤ) := by
        obtain ⟨c,hc⟩ := hinv
        refine ⟨-q*c,?_⟩
        rw [pow_succ];dsimp only [P,w] at hq ⊢
        linear_combination hq - (p : ℤ)^(k'+1)*q*hc
      simpa [sub_add_sub_cancel] using dvd_add hrem hlin

lemma exists_inflection_lift_2d {p N : ℕ} (hp : p.Prime)
    (hcop : Nat.Coprime p (Lbad N)) {a0 t0 : ℤ}
    (hF0 : (p : ℤ)∣F0Z a0 t0 - (N : ℤ)) (hH0 : (p : ℤ)∣Hpoly a0 t0) :
    ∀ k : ℕ,1 ≤ k→∃ a1 t1 : ℤ,(p : ℤ)∣a1 - a0∧(p : ℤ)∣t1 - t0∧(p : ℤ)^k∣F0Z a1 t1 - (N : ℤ)∧(p : ℤ)^k∣Hpoly a1 t1 := by
  obtain ⟨h2,h3,_,_,_,_,_⟩ := prime_coprime_Lbad_factors hp hcop
  have hbad : ¬ p∣Lbad N := hp.coprime_iff_not_dvd.mp hcop
  have h24 : ¬ (p : ℤ)∣(-24 : ℤ) := by
    intro hd
    have hd' : (p : ℤ)∣(24 : ℤ) := by simpa using hd.neg_right
    have hnat : p∣2*2*2*3 := Int.natCast_dvd_natCast.mp (by exact_mod_cast hd')
    rcases hp.dvd_mul.mp hnat with h8 | h3'
    · rcases hp.dvd_mul.mp h8 with h4 | h2'
      · rcases hp.dvd_mul.mp h4 with h | h <;> exact h2 h
      · exact h2 h2'
    · exact h3 h3'
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => exact ⟨a0,t0,by simp,by simp,by simpa using hF0,by simpa using hH0⟩
    | succ k' =>
      obtain ⟨a',t',ha_d,ht_d,hFk,hHk⟩ := ih (by omega)
      set P : ℤ := (p : ℤ)^(k'+1)
      have hC3 := not_dvd_C3poly_of_dvd_Hpoly hp hbad
        (dvd_trans (dvd_pow_self _ (by omega)) hFk) (dvd_trans (dvd_pow_self _ (by omega)) hHk)
      have hjac : ¬ (p : ℤ)∣FaZ a' t'*HtZ a' t' - FtZ a' t'*HaZ a' t' := by
        rw [jac_F0_Hpoly];exact not_dvd_mul_of_prime hp h24 hC3
      obtain ⟨invJ,hinvJ⟩ := exists_inv_mod_prime_pow (k := 1) hp hjac
      rw [pow_one] at hinvJ
      obtain ⟨q1,hq1⟩ := hFk;obtain ⟨q2,hq2⟩ := hHk
      set du : ℤ := -invJ*(HtZ a' t'*q1 - FtZ a' t'*q2)
      set dv : ℤ := -invJ*(-HaZ a' t'*q1+FaZ a' t'*q2)
      have hP2 : (p : ℤ)^(k'+1+1)∣P^2 := by
        dsimp only [P];rw [← pow_mul];exact pow_dvd_pow _ (by omega)
      refine ⟨a'+P*du,t'+P*dv,?_,?_,?_,?_⟩
      · rw [show (a'+P*du) - a0=(a' - a0)+P*du by ring]
        exact dvd_add ha_d (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _)
      · rw [show (t'+P*dv) - t0=(t' - t0)+P*dv by ring]
        exact dvd_add ht_d (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _)
      · obtain ⟨c,hc⟩ := hinvJ
        have hlin : (p : ℤ)^(k'+1+1)∣(F0Z a' t'+P*(du*FaZ a' t'+dv*FtZ a' t')) - (N : ℤ) :=
          ⟨-q1*c,by rw [pow_succ];dsimp only [P,du,dv] at hq1 ⊢;linear_combination hq1 - (p : ℤ)^(k'+1)*q1*hc⟩
        simpa [sub_add_sub_cancel] using dvd_add (dvd_trans hP2 (F0Z_shift_sq a' t' du dv P)) hlin
      · obtain ⟨c,hc⟩ := hinvJ
        have hlin : (p : ℤ)^(k'+1+1)∣Hpoly a' t'+P*(du*HaZ a' t'+dv*HtZ a' t') :=
          ⟨-q2*c,by rw [pow_succ];dsimp only [P,du,dv] at hq2 ⊢;linear_combination hq2 - (p : ℤ)^(k'+1)*q2*hc⟩
        simpa [sub_add_cancel] using dvd_add (dvd_trans hP2 (Hpoly_shift_sq a' t' du dv P)) hlin

def F0Quad (A T u v : ℤ) : ℤ :=
  6*A^2*u^2+A^2*v^2+4*A*T*u*v+36*A*T*v^2+T^2*u^2+36*T^2*u*v+216*T^2*v^2

def tnA (a0 t0 u1 s r : ℤ) : ℤ := a0 - s*FtZ a0 t0+r*u1
def tnT (a0 t0 u2 s r : ℤ) : ℤ := t0+s*FaZ a0 t0+r*u2
def tnQ (N : ℕ) (a0 t0 u1 u2 s r : ℤ) : ℤ :=
  F0Z (tnA a0 t0 u1 s r) (tnT a0 t0 u2 s r) - (N : ℤ)
def tnQs (a0 t0 u1 u2 s r : ℤ) : ℤ :=
  -FtZ a0 t0*FaZ (tnA a0 t0 u1 s r) (tnT a0 t0 u2 s r)+FaZ a0 t0*FtZ (tnA a0 t0 u1 s r) (tnT a0 t0 u2 s r)
def tnQr (a0 t0 u1 u2 s r : ℤ) : ℤ :=
  u1*FaZ (tnA a0 t0 u1 s r) (tnT a0 t0 u2 s r)+u2*FtZ (tnA a0 t0 u1 s r) (tnT a0 t0 u2 s r)
def tnQss2 (a0 t0 u1 u2 s r : ℤ) : ℤ :=
  F0Quad (tnA a0 t0 u1 s r) (tnT a0 t0 u2 s r) (-FtZ a0 t0) (FaZ a0 t0)

lemma tnQ_zero_r (N : ℕ) (a0 t0 u1 u2 s : ℤ) :
    tnQ N a0 t0 u1 u2 s 0=(F0Z a0 t0 - (N : ℤ))+8*F0Z a0 t0*Hpoly a0 t0*s^2 - 64*F0Z a0 t0*C3poly a0 t0*s^3+F0Z (-FtZ a0 t0) (FaZ a0 t0)*s^4 := by
  simp only [tnQ,tnA,tnT,zero_mul,add_zero];rw [F0Z_tangent_taylor];ring

lemma tnQs_zero_r (a0 t0 u1 u2 s : ℤ) :
    tnQs a0 t0 u1 u2 s 0=16*F0Z a0 t0*Hpoly a0 t0*s - 192*F0Z a0 t0*C3poly a0 t0*s^2+4*F0Z (-FtZ a0 t0) (FaZ a0 t0)*s^3 := by
  simp only [tnQs,tnA,tnT,zero_mul,add_zero,F0Z,FaZ,FtZ,Hpoly,C3poly,C3q];ring

lemma tnQss2_zero_r (a0 t0 u1 u2 s : ℤ) :
    tnQss2 a0 t0 u1 u2 s 0=8*F0Z a0 t0*Hpoly a0 t0 - 192*F0Z a0 t0*C3poly a0 t0*s+6*F0Z (-FtZ a0 t0) (FaZ a0 t0)*s^2 := by
  simp only [tnQss2,F0Quad,tnA,tnT,zero_mul,add_zero,F0Z,FaZ,FtZ,Hpoly,C3poly,C3q];ring

lemma F0Quad_sub_dvd {P A1 T1 A2 T2 u v : ℤ} (hA : P∣A1 - A2) (hT : P∣T1 - T2) :
    P∣F0Quad A1 T1 u v - F0Quad A2 T2 u v := by
  obtain ⟨qa,hqa⟩ := hA;obtain ⟨qt,hqt⟩ := hT
  rw [show A1=A2+P*qa by linarith,show T1=T2+P*qt by linarith]
  refine ⟨qa*((12*A2+6*P*qa)*u^2+(2*A2+P*qa)*v^2+4*T2*u*v+36*T2*v^2)+qt*(4*(A2+P*qa)*u*v+36*(A2+P*qa)*v^2+(2*T2+P*qt)*u^2+(72*T2+36*P*qt)*u*v+(432*T2+216*P*qt)*v^2),?_⟩
  simp only [F0Quad];ring

lemma tnA_sub_dvd {P a0 t0 u1 s1 s2 r1 r2 : ℤ} (hs : P∣s1 - s2) (hr : P∣r1 - r2) :
    P∣tnA a0 t0 u1 s1 r1 - tnA a0 t0 u1 s2 r2 := by
  rw [show tnA a0 t0 u1 s1 r1 - tnA a0 t0 u1 s2 r2=-(s1 - s2)*FtZ a0 t0+(r1 - r2)*u1 by
    simp only [tnA];ring]
  exact dvd_add (dvd_mul_of_dvd_left hs.neg_right _) (dvd_mul_of_dvd_left hr _)

lemma tnT_sub_dvd {P a0 t0 u2 s1 s2 r1 r2 : ℤ} (hs : P∣s1 - s2) (hr : P∣r1 - r2) :
    P∣tnT a0 t0 u2 s1 r1 - tnT a0 t0 u2 s2 r2 := by
  rw [show tnT a0 t0 u2 s1 r1 - tnT a0 t0 u2 s2 r2=(s1 - s2)*FaZ a0 t0+(r1 - r2)*u2 by
    simp only [tnT];ring]
  exact dvd_add (dvd_mul_of_dvd_left hs _) (dvd_mul_of_dvd_left hr _)

lemma tnA_sub_a0_dvd (a0 t0 u1 : ℤ) {P s r : ℤ} (hs : P∣s) (hr : P∣r) :
    P∣tnA a0 t0 u1 s r - a0 := by
  simpa [tnA] using tnA_sub_dvd (a0 := a0) (t0 := t0) (u1 := u1) (s2 := 0) (r2 := 0)
    (by simpa using hs) (by simpa using hr)

lemma tnT_sub_t0_dvd (a0 t0 u2 : ℤ) {P s r : ℤ} (hs : P∣s) (hr : P∣r) :
    P∣tnT a0 t0 u2 s r - t0 := by
  simpa [tnT] using tnT_sub_dvd (a0 := a0) (t0 := t0) (u2 := u2) (s2 := 0) (r2 := 0)
    (by simpa using hs) (by simpa using hr)

lemma tnQs_sub_dvd {P a0 t0 u1 u2 s1 s2 r1 r2 : ℤ} (hs : P∣s1 - s2) (hr : P∣r1 - r2) :
    P∣tnQs a0 t0 u1 u2 s1 r1 - tnQs a0 t0 u1 u2 s2 r2 := by
  have hA := tnA_sub_dvd (a0 := a0) (t0 := t0) (u1 := u1) hs hr
  have hT := tnT_sub_dvd (a0 := a0) (t0 := t0) (u2 := u2) hs hr
  rw [show tnQs a0 t0 u1 u2 s1 r1 - tnQs a0 t0 u1 u2 s2 r2=-FtZ a0 t0*(FaZ (tnA a0 t0 u1 s1 r1) (tnT a0 t0 u2 s1 r1) - FaZ (tnA a0 t0 u1 s2 r2) (tnT a0 t0 u2 s2 r2))+FaZ a0 t0*(FtZ (tnA a0 t0 u1 s1 r1) (tnT a0 t0 u2 s1 r1) - FtZ (tnA a0 t0 u1 s2 r2) (tnT a0 t0 u2 s2 r2)) by simp only [tnQs];ring]
  exact dvd_add (dvd_mul_of_dvd_right (FaZ_sub_dvd hA hT) _)
    (dvd_mul_of_dvd_right (FtZ_sub_dvd hA hT) _)

lemma tnQr_sub_dvd {P a0 t0 u1 u2 s1 s2 r1 r2 : ℤ} (hs : P∣s1 - s2) (hr : P∣r1 - r2) :
    P∣tnQr a0 t0 u1 u2 s1 r1 - tnQr a0 t0 u1 u2 s2 r2 := by
  have hA := tnA_sub_dvd (a0 := a0) (t0 := t0) (u1 := u1) hs hr
  have hT := tnT_sub_dvd (a0 := a0) (t0 := t0) (u2 := u2) hs hr
  rw [show tnQr a0 t0 u1 u2 s1 r1 - tnQr a0 t0 u1 u2 s2 r2=u1*(FaZ (tnA a0 t0 u1 s1 r1) (tnT a0 t0 u2 s1 r1) - FaZ (tnA a0 t0 u1 s2 r2) (tnT a0 t0 u2 s2 r2))+u2*(FtZ (tnA a0 t0 u1 s1 r1) (tnT a0 t0 u2 s1 r1) - FtZ (tnA a0 t0 u1 s2 r2) (tnT a0 t0 u2 s2 r2)) by simp only [tnQr];ring]
  exact dvd_add (dvd_mul_of_dvd_right (FaZ_sub_dvd hA hT) _)
    (dvd_mul_of_dvd_right (FtZ_sub_dvd hA hT) _)

lemma tnQr_sub_Delta_dvd {P a0 t0 u1 u2 s r : ℤ} (hs : P∣s) (hr : P∣r) :
    P∣tnQr a0 t0 u1 u2 s r - (u1*FaZ a0 t0+u2*FtZ a0 t0) := by
  simpa [tnQr,tnA,tnT] using tnQr_sub_dvd (a0 := a0) (t0 := t0) (u1 := u1) (u2 := u2)
    (s2 := 0) (r2 := 0) (by simpa using hs) (by simpa using hr)

lemma tnQr_not_dvd {p : ℕ} {a0 t0 u1 u2 s r : ℤ}
    (hΔ : ¬ (p : ℤ)∣u1*FaZ a0 t0+u2*FtZ a0 t0)
    (hs : (p : ℤ)∣s) (hr : (p : ℤ)∣r) :
    ¬ (p : ℤ)∣tnQr a0 t0 u1 u2 s r :=
  not_dvd_of_congr hΔ (tnQr_sub_Delta_dvd hs hr)

lemma tnQs_dvd_p {p : ℕ} {a0 t0 u1 u2 s r : ℤ} (hs : (p : ℤ)∣s) (hr : (p : ℤ)∣r) :
    (p : ℤ)∣tnQs a0 t0 u1 u2 s r := by
  have := tnQs_sub_dvd (a0 := a0) (t0 := t0) (u1 := u1) (u2 := u2) (s2 := 0) (r2 := 0)
    (by simpa using hs) (by simpa using hr)
  have h0 : tnQs a0 t0 u1 u2 0 0=0 := by rw [tnQs_zero_r];simp
  simpa [h0] using this

lemma invQr_sub_invΔ_dvd {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) {Δ Qr invΔ invQr : ℤ}
    (hΔ : ¬ (p : ℤ)∣Δ) (hQr : (p : ℤ)∣Qr - Δ)
    (hinvΔ : (p : ℤ)^k∣Δ*invΔ - 1) (hinvQr : (p : ℤ)^k∣Qr*invQr - 1) :
    (p : ℤ)∣invQr - invΔ := by
  have h1 := dvd_trans (dvd_pow_self _ (by omega)) hinvQr
  have h2 := dvd_trans (dvd_pow_self _ (by omega)) hinvΔ
  have hprod : (p : ℤ)∣Δ*(invQr - invΔ) := by
    rw [show Δ*(invQr - invΔ)=(Qr*invQr - 1) - (Δ*invΔ - 1) - (Qr - Δ)*invQr by ring]
    exact dvd_sub (dvd_sub h1 h2) (dvd_mul_of_dvd_left hQr _)
  simpa [pow_one] using prime_pow_dvd_of_coprime_mul' (j := 1) hp hΔ (by simpa [pow_one] using hprod)

lemma tnQs_shift_s_sq (a0 t0 u1 u2 s r δ : ℤ) :
    δ^2∣tnQs a0 t0 u1 u2 (s+δ) r - tnQs a0 t0 u1 u2 s r - 2*δ*tnQss2 a0 t0 u1 u2 s r := by
  set A := tnA a0 t0 u1 s r;set T := tnT a0 t0 u2 s r
  set fa := FaZ a0 t0;set ft := FtZ a0 t0
  have hA : tnA a0 t0 u1 (s+δ) r=A - δ*ft := by dsimp only [A,tnA,ft];ring
  have hT : tnT a0 t0 u2 (s+δ) r=T+δ*fa := by dsimp only [T,tnT,fa];ring
  change δ^2∣(-ft*FaZ (tnA a0 t0 u1 (s+δ) r) (tnT a0 t0 u2 (s+δ) r)+fa*FtZ (tnA a0 t0 u1 (s+δ) r) (tnT a0 t0 u2 (s+δ) r)) - (-ft*FaZ A T+fa*FtZ A T) - 2*δ*F0Quad A T (-ft) fa
  rw [hA,hT]
  refine ⟨-ft*(12*A*ft^2 - 4*δ*ft^3+2*A*fa^2 - 4*ft*T*fa - 2*δ*ft*fa^2+36*T*fa^2+12*δ*fa^3)+fa*(2*T*ft^2 - 4*A*ft*fa+2*δ*ft^2*fa+36*A*fa^2 - 72*ft*T*fa - 36*δ*ft*fa^2+432*T*fa^2+144*δ*fa^3),?_⟩
  simp only [FaZ,FtZ,F0Quad];ring

lemma tnQ_shift_remainder (N : ℕ) (a0 t0 u1 u2 s r δ ρ : ℤ) :
    ∃ Csr Crr C3d C2d1r C1d2r C3r : ℤ,tnQ N a0 t0 u1 u2 (s+δ) (r+ρ) - tnQ N a0 t0 u1 u2 s r - (δ*tnQs a0 t0 u1 u2 s r+ρ*tnQr a0 t0 u1 u2 s r+δ^2*tnQss2 a0 t0 u1 u2 s r)=δ*ρ*Csr+ρ^2*Crr+δ^3*C3d+δ^2*ρ*C2d1r+δ*ρ^2*C1d2r+ρ^3*C3r := by
  set A := tnA a0 t0 u1 s r;set T := tnT a0 t0 u2 s r
  set fa := FaZ a0 t0;set ft := FtZ a0 t0
  have hA : tnA a0 t0 u1 (s+δ) (r+ρ)=A+(-δ*ft+ρ*u1) := by dsimp only [A,tnA,ft];ring
  have hT : tnT a0 t0 u2 (s+δ) (r+ρ)=T+(δ*fa+ρ*u2) := by dsimp only [T,tnT,fa];ring
  have hdiff : tnQ N a0 t0 u1 u2 (s+δ) (r+ρ) - tnQ N a0 t0 u1 u2 s r=F0Z (A+(-δ*ft+ρ*u1)) (T+(δ*fa+ρ*u2)) - F0Z A T := by
    simp only [tnQ,hA,hT,A,T];ring
  rw [hdiff,F0Z_taylor]
  change ∃ Csr Crr C3d C2d1r C1d2r C3r : ℤ,F0Z A T+((-δ*ft+ρ*u1)*FaZ A T+(δ*fa+ρ*u2)*FtZ A T)+F0Quad A T (-δ*ft+ρ*u1) (δ*fa+ρ*u2)+(4*A*(-δ*ft+ρ*u1)^3+2*T*(-δ*ft+ρ*u1)^2*(δ*fa+ρ*u2)+(-δ*ft+ρ*u1)*(δ*fa+ρ*u2)^2*(2*A+36*T)+(δ*fa+ρ*u2)^3*(12*A+144*T))+F0Z (-δ*ft+ρ*u1) (δ*fa+ρ*u2) - F0Z A T - (δ*(-ft*FaZ A T+fa*FtZ A T)+ρ*(u1*FaZ A T+u2*FtZ A T)+δ^2*F0Quad A T (-ft) fa)=δ*ρ*Csr+ρ^2*Crr+δ^3*C3d+δ^2*ρ*C2d1r+δ*ρ^2*C1d2r+ρ^3*C3r
  refine ⟨
    (-12*A^2*ft*u1+2*A^2*fa*u2+4*A*T*(-ft*u2+fa*u1)+72*A*T*fa*u2 - 2*T^2*ft*u1+36*T^2*(-ft*u2+fa*u1)+432*T^2*fa*u2),
    F0Quad A T u1 u2,
    (-4*A*ft^3+2*T*ft^2*fa - ft*fa^2*(2*A+36*T)+fa^3*(12*A+144*T))+δ*F0Z (-ft) fa,
    (12*A*ft^2*u1+2*T*(ft^2*u2 - 2*ft*u1*fa)+(u1*fa^2 - 2*ft*fa*u2)*(2*A+36*T)+3*fa^2*u2*(12*A+144*T))+δ*(-4*ft^3*u1+2*(-ft*fa+6*fa^2)*(-ft*u2+fa*u1+12*fa*u2)),
    (-12*A*ft*u1^2+2*T*(u1^2*fa - 2*ft*u1*u2)+(2*u1*fa*u2 - ft*u2^2)*(2*A+36*T)+3*fa*u2^2*(12*A+144*T))+δ*(6*ft^2*u1^2+(-ft*u2+fa*u1+12*fa*u2)^2+2*(-ft*fa+6*fa^2)*(u1*u2+6*u2^2)),
    (4*A*u1^3+2*T*u1^2*u2+u1*u2^2*(2*A+36*T)+u2^3*(12*A+144*T))+δ*(-4*ft*u1^3+2*(-ft*u2+fa*u1+12*fa*u2)*(u1*u2+6*u2^2))+ρ*F0Z u1 u2,?_⟩
  simp only [F0Quad,F0Z];ring

lemma exists_rLift_and_unique {p k N : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    {a0 t0 u1 u2 : ℤ} (hF : (p : ℤ)^k∣F0Z a0 t0 - (N : ℤ))
    (hΔ : ¬ (p : ℤ)∣u1*FaZ a0 t0+u2*FtZ a0 t0) {s : ℤ} (hs : (p : ℤ)∣s) :
    (∃ r : ℕ,r < p^k∧(p : ℤ)∣(r : ℤ)∧(p : ℤ)^k∣tnQ N a0 t0 u1 u2 s (r : ℤ)) ∧
    (∀ r1 r2 : ℤ,(p : ℤ)∣r1→(p : ℤ)∣r2→(p : ℤ)^k∣tnQ N a0 t0 u1 u2 s r1→(p : ℤ)^k∣tnQ N a0 t0 u1 u2 s r2→(p : ℤ)^k∣r1 - r2) := by
  constructor
  · have hF0s : (p : ℤ)∣F0Z (tnA a0 t0 u1 s 0) (tnT a0 t0 u2 s 0) - (N : ℤ) := by
      have h1 := dvd_trans (dvd_pow_self _ (by omega)) hF
      have h2 := F0Z_sub_dvd (tnA_sub_a0_dvd a0 t0 u1 hs (dvd_zero _)) (tnT_sub_t0_dvd a0 t0 u2 hs (dvd_zero _))
      simpa [sub_add_sub_cancel] using dvd_add h2 h1
    obtain ⟨rZ,hrZp,hrZF⟩ :=
      exists_curve_lift_1d hp hF0s (tnQr_not_dvd hΔ hs (dvd_zero _)) k hk
    obtain ⟨hrN_lt,hdiff⟩ := int_emod_nat_rep (n := k) hp.pos rZ
    set rN := Int.toNat (rZ % ((p^k : ℕ) : ℤ))
    refine ⟨rN,hrN_lt,by simpa [sub_add_cancel] using dvd_add (dvd_trans (dvd_pow_self _ (by omega)) hdiff) hrZp,?_⟩
    have hA : (p : ℤ)^k∣tnA a0 t0 u1 s (rN : ℤ) - (tnA a0 t0 u1 s 0+rZ*u1) := by
      rw [show tnA a0 t0 u1 s (rN : ℤ) - (tnA a0 t0 u1 s 0+rZ*u1)=((rN : ℤ) - rZ)*u1 by
        simp only [tnA];ring];exact dvd_mul_of_dvd_left hdiff _
    have hT : (p : ℤ)^k∣tnT a0 t0 u2 s (rN : ℤ) - (tnT a0 t0 u2 s 0+rZ*u2) := by
      rw [show tnT a0 t0 u2 s (rN : ℤ) - (tnT a0 t0 u2 s 0+rZ*u2)=((rN : ℤ) - rZ)*u2 by
        simp only [tnT];ring];exact dvd_mul_of_dvd_left hdiff _
    simpa [tnQ,sub_add_sub_cancel] using dvd_add (F0Z_sub_dvd hA hT) hrZF
  · intro r1 r2 hr1 hr2 hQ1 hQ2
    suffices ∀ n : ℕ,1 ≤ n→n ≤ k→(p : ℤ)^n∣r1 - r2 from this k hk (le_refl k)
    intro n hn hnk
    induction n with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero => rw [pow_one];exact dvd_sub hr1 hr2
      | succ m' =>
        have hm := ih (by omega) (by omega)
        set ρ := r1 - r2
        obtain ⟨Csr,Crr,C3d,C2d1r,C1d2r,C3r,hrem⟩ :=
          tnQ_shift_remainder N a0 t0 u1 u2 s r2 0 ρ
        simp only [add_zero,zero_mul,zero_pow (show (2 : ℕ) ≠ 0 by norm_num),zero_pow (show (3 : ℕ) ≠ 0 by norm_num),zero_add] at hrem
        have hQdiff : (p : ℤ)^(m'+1+1)∣tnQ N a0 t0 u1 u2 s (r2+ρ) - tnQ N a0 t0 u1 u2 s r2 := by
          rw [show r2+ρ=r1 by dsimp only [ρ];ring]
          exact dvd_trans (pow_dvd_pow _ hnk) (dvd_sub hQ1 hQ2)
        have hρ2 : (p : ℤ)^(m'+1+1)∣ρ^2 :=
          dvd_trans (pow_dvd_pow _ (by omega : m'+1+1 ≤ 2*(m'+1)))
            (by rw [mul_comm,pow_mul];exact pow_dvd_pow_of_dvd hm 2)
        have hρ3 : (p : ℤ)^(m'+1+1)∣ρ^3 := by
          rw [show ρ^3=ρ^2*ρ by ring];exact dvd_mul_of_dvd_left hρ2 ρ
        have hprod : (p : ℤ)^(m'+1+1)∣tnQr a0 t0 u1 u2 s r2*ρ := by
          rw [show tnQr a0 t0 u1 u2 s r2*ρ=(tnQ N a0 t0 u1 u2 s (r2+ρ) - tnQ N a0 t0 u1 u2 s r2) - (ρ^2*Crr+ρ^3*C3r) by
            linear_combination -hrem]
          exact dvd_sub hQdiff (dvd_add (dvd_mul_of_dvd_left hρ2 _) (dvd_mul_of_dvd_left hρ3 _))
        exact prime_pow_dvd_of_coprime_mul' hp (tnQr_not_dvd hΔ hs hr2) hprod

lemma rLift_sub_dvd {p k N : ℕ} (hp : p.Prime)
    {a0 t0 u1 u2 s1 s2 r1 r2 : ℤ}
    (hΔ : ¬ (p : ℤ)∣u1*FaZ a0 t0+u2*FtZ a0 t0)
    (hs2 : (p : ℤ)∣s2) (hr1 : (p : ℤ)∣r1) (hr2 : (p : ℤ)∣r2)
    (hQ1 : (p : ℤ)^k∣tnQ N a0 t0 u1 u2 s1 r1)
    (hQ2 : (p : ℤ)^k∣tnQ N a0 t0 u1 u2 s2 r2)
    {j b c M : ℕ} (_hj : 1 ≤ j) (hMk : M ≤ k)
    (hM1 : M ≤ j+b) (hM2 : M ≤ 2*j+c) (hM3 : M ≤ 3*j)
    (hδ : (p : ℤ)^j∣s1 - s2)
    (hQs : (p : ℤ)^b∣tnQs a0 t0 u1 u2 s2 r2)
    (hQss : (p : ℤ)^c∣tnQss2 a0 t0 u1 u2 s2 r2) :
    (p : ℤ)^M∣r1 - r2 := by
  by_cases hM0 : M=0
  · subst hM0;simp
  suffices ∀ n : ℕ,1 ≤ n→n ≤ M→(p : ℤ)^n∣r1 - r2 from this M (by omega) (le_refl M)
  intro n hn hnm
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => rw [pow_one];exact dvd_sub hr1 hr2
    | succ m' =>
      have hm := ih (by omega) (by omega)
      set δ := s1 - s2;set ρ := r1 - r2
      obtain ⟨Csr,Crr,C3d,C2d1r,C1d2r,C3r,hrem⟩ :=
        tnQ_shift_remainder N a0 t0 u1 u2 s2 r2 δ ρ
      have hQdiff : (p : ℤ)^(m'+1+1)∣tnQ N a0 t0 u1 u2 (s2+δ) (r2+ρ) - tnQ N a0 t0 u1 u2 s2 r2 := by
        rw [show s2+δ=s1 by dsimp only [δ];ring,show r2+ρ=r1 by dsimp only [ρ];ring]
        exact dvd_trans (pow_dvd_pow _ (by omega)) (dvd_sub hQ1 hQ2)
      have h1 : (p : ℤ)^(m'+1+1)∣δ*tnQs a0 t0 u1 u2 s2 r2 :=
        dvd_trans (pow_dvd_pow _ (by omega : m'+1+1 ≤ j+b)) (by rw [pow_add];exact mul_dvd_mul hδ hQs)
      have h2 : (p : ℤ)^(m'+1+1)∣δ^2*tnQss2 a0 t0 u1 u2 s2 r2 :=
        dvd_trans (pow_dvd_pow _ (by omega : m'+1+1 ≤ 2*j+c))
          (by rw [pow_add];exact mul_dvd_mul (by rw [mul_comm,pow_mul];exact pow_dvd_pow_of_dvd hδ 2) hQss)
      have hδρ : (p : ℤ)^(m'+1+1)∣δ*ρ :=
        dvd_trans (pow_dvd_pow _ (by omega : m'+1+1 ≤ j+(m'+1))) (by rw [pow_add];exact mul_dvd_mul hδ hm)
      have hρ2 : (p : ℤ)^(m'+1+1)∣ρ^2 :=
        dvd_trans (pow_dvd_pow _ (by omega : m'+1+1 ≤ 2*(m'+1)))
          (by rw [mul_comm,pow_mul];exact pow_dvd_pow_of_dvd hm 2)
      have hδ3 : (p : ℤ)^(m'+1+1)∣δ^3 :=
        dvd_trans (pow_dvd_pow _ (by omega : m'+1+1 ≤ 3*j))
          (by rw [mul_comm,pow_mul];exact pow_dvd_pow_of_dvd hδ 3)
      have hprod : (p : ℤ)^(m'+1+1)∣tnQr a0 t0 u1 u2 s2 r2*ρ := by
        rw [show tnQr a0 t0 u1 u2 s2 r2*ρ=(tnQ N a0 t0 u1 u2 (s2+δ) (r2+ρ) - tnQ N a0 t0 u1 u2 s2 r2) - (δ*tnQs a0 t0 u1 u2 s2 r2+δ^2*tnQss2 a0 t0 u1 u2 s2 r2+(δ*ρ*Csr+ρ^2*Crr+δ^3*C3d+δ^2*ρ*C2d1r+δ*ρ^2*C1d2r+ρ^3*C3r)) by linear_combination -hrem]
        refine dvd_sub hQdiff (dvd_add (dvd_add h1 h2) ?_)
        refine dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_left hδρ _)
          (dvd_mul_of_dvd_left hρ2 _)) (dvd_mul_of_dvd_left hδ3 _)) ?_) ?_) ?_
        · rw [show δ^2*ρ*C2d1r=(δ*ρ)*(δ*C2d1r) by ring];exact dvd_mul_of_dvd_left hδρ _
        · rw [show δ*ρ^2*C1d2r=ρ^2*(δ*C1d2r) by ring];exact dvd_mul_of_dvd_left hρ2 _
        · rw [show ρ^3*C3r=ρ^2*(ρ*C3r) by ring];exact dvd_mul_of_dvd_left hρ2 _
      exact prime_pow_dvd_of_coprime_mul' hp (tnQr_not_dvd hΔ hs2 hr2) hprod

lemma rLift_shift_quad_rel {p k N : ℕ} {a0 t0 u1 u2 s r1 r2 δ : ℤ}
    (hQ1 : (p : ℤ)^k∣tnQ N a0 t0 u1 u2 (s+δ) r1)
    (hQ2 : (p : ℤ)^k∣tnQ N a0 t0 u1 u2 s r2)
    {j M : ℕ} (h1 : k ≤ j+M) (h2 : k ≤ 2*M) (h3 : k ≤ 3*j)
    (hδ : (p : ℤ)^j∣δ) (hρ : (p : ℤ)^M∣r1 - r2) :
    (p : ℤ)^k∣δ*tnQs a0 t0 u1 u2 s r2+(r1 - r2)*tnQr a0 t0 u1 u2 s r2+δ^2*tnQss2 a0 t0 u1 u2 s r2 := by
  set ρ := r1 - r2
  obtain ⟨Csr,Crr,C3d,C2d1r,C1d2r,C3r,hrem⟩ :=
    tnQ_shift_remainder N a0 t0 u1 u2 s r2 δ ρ
  have hQdiff : (p : ℤ)^k∣tnQ N a0 t0 u1 u2 (s+δ) (r2+ρ) - tnQ N a0 t0 u1 u2 s r2 := by
    rw [show r2+ρ=r1 by dsimp only [ρ];ring];exact dvd_sub hQ1 hQ2
  have hδρ : (p : ℤ)^k∣δ*ρ :=
    dvd_trans (pow_dvd_pow _ h1) (by rw [pow_add];exact mul_dvd_mul hδ hρ)
  have hρ2 : (p : ℤ)^k∣ρ^2 :=
    dvd_trans (pow_dvd_pow _ h2) (by rw [mul_comm,pow_mul];exact pow_dvd_pow_of_dvd hρ 2)
  have hδ3 : (p : ℤ)^k∣δ^3 :=
    dvd_trans (pow_dvd_pow _ h3) (by rw [mul_comm,pow_mul];exact pow_dvd_pow_of_dvd hδ 3)
  rw [show δ*tnQs a0 t0 u1 u2 s r2+ρ*tnQr a0 t0 u1 u2 s r2+δ^2*tnQss2 a0 t0 u1 u2 s r2=(tnQ N a0 t0 u1 u2 (s+δ) (r2+ρ) - tnQ N a0 t0 u1 u2 s r2) - (δ*ρ*Csr+ρ^2*Crr+δ^3*C3d+δ^2*ρ*C2d1r+δ*ρ^2*C1d2r+ρ^3*C3r) by linear_combination -hrem]
  refine dvd_sub hQdiff (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_left hδρ _)
    (dvd_mul_of_dvd_left hρ2 _)) (dvd_mul_of_dvd_left hδ3 _)) ?_) ?_) ?_)
  · rw [show δ^2*ρ*C2d1r=(δ*ρ)*(δ*C2d1r) by ring];exact dvd_mul_of_dvd_left hδρ _
  · rw [show δ*ρ^2*C1d2r=ρ^2*(δ*C1d2r) by ring];exact dvd_mul_of_dvd_left hρ2 _
  · rw [show ρ^3*C3r=ρ^2*(ρ*C3r) by ring];exact dvd_mul_of_dvd_left hρ2 _

lemma rho_solve_mod {P ρ Qr invQr X : ℤ}
    (hrel : P∣X+ρ*Qr) (hinv : P∣Qr*invQr - 1) : P∣ρ+invQr*X := by
  rw [show ρ+invQr*X=invQr*(X+ρ*Qr) - ρ*(Qr*invQr - 1) by ring]
  exact dvd_sub (dvd_mul_of_dvd_right hrel _) (dvd_mul_of_dvd_right hinv _)

lemma fiber_sum_eq_param {p k N : ℕ} (hp : p.Prime) (hk : 2 ≤ k)
    (h : ℤ × ℤ) {z0 : ℕ × ℕ} (hz0 : z0 ∈ range p ×ˢ range p)
    {a0 t0 u1 u2 : ℤ}
    (ha_cong : (p : ℤ)∣a0 - (z0.1 : ℤ)) (ht_cong : (p : ℤ)∣t0 - (z0.2 : ℤ))
    (hF : (p : ℤ)^k∣F0Z a0 t0 - (N : ℤ))
    (hΔ : ¬ (p : ℤ)∣u1*FaZ a0 t0+u2*FtZ a0 t0)
    (rLift : ℤ→ℕ)
    (hr_dvd : ∀ s : ℤ,(p : ℤ)∣s→(p : ℤ)∣(rLift s : ℤ))
    (hr_sol : ∀ s : ℤ,(p : ℤ)∣s→(p : ℤ)^k∣tnQ N a0 t0 u1 u2 s (rLift s : ℤ)) :
    (∑ z ∈ (range (p^k) ×ˢ range (p^k)).filter
        (fun z => z.1 % p=z0.1∧z.2 % p=z0.2∧F0 z.1 z.2 % p^k=N % p^k),
        eC ((((h.1*(z.1 : ℤ)+h.2*(z.2 : ℤ)) : ℤ) : ℝ) / ((p^k : ℕ) : ℝ))) =
      ∑ u ∈ range (p^(k - 1)),eC ((((h.1*tnA a0 t0 u1 ((p : ℤ)*(u : ℤ)) (rLift ((p : ℤ)*(u : ℤ)) : ℤ)+h.2*tnT a0 t0 u2 ((p : ℤ)*(u : ℤ)) (rLift ((p : ℤ)*(u : ℤ)) : ℤ)) : ℤ) : ℝ) / ((p^k : ℕ) : ℝ)) := by
  have hp_pos : 0 < p := hp.pos
  have hpk1 : 1 ≤ p^k := pow_pos hp_pos k
  have hz0_lt : z0.1 < p∧z0.2 < p := by
    simpa [mem_product,mem_range] using hz0
  set Δ := u1*FaZ a0 t0+u2*FtZ a0 t0
  obtain ⟨invΔ,hinvΔ⟩ := exists_inv_mod_prime_pow (k := k) hp hΔ
  let mapU (u : ℕ) : ℕ × ℕ :=
    (Int.toNat (tnA a0 t0 u1 ((p : ℤ)*(u : ℤ)) (rLift ((p : ℤ)*(u : ℤ)) : ℤ) % ((p^k : ℕ) : ℤ)),Int.toNat (tnT a0 t0 u2 ((p : ℤ)*(u : ℤ)) (rLift ((p : ℤ)*(u : ℤ)) : ℤ) % ((p^k : ℕ) : ℤ)))
  have hmap_rep (u : ℕ) :
      ((mapU u).1 < p^k∧(p : ℤ)^k∣((mapU u).1 : ℤ) - tnA a0 t0 u1 ((p : ℤ)*(u : ℤ)) (rLift ((p : ℤ)*(u : ℤ)) : ℤ)) ∧
      ((mapU u).2 < p^k∧(p : ℤ)^k∣((mapU u).2 : ℤ) - tnT a0 t0 u2 ((p : ℤ)*(u : ℤ)) (rLift ((p : ℤ)*(u : ℤ)) : ℤ)) :=
    ⟨int_emod_nat_rep (n := k) hp_pos _,int_emod_nat_rep (n := k) hp_pos _⟩
  symm
  refine sum_bij (fun u _ => mapU u) ?_ ?_ ?_ ?_
  · intro u _
    obtain ⟨⟨hlt1,hd1⟩,⟨hlt2,hd2⟩⟩ := hmap_rep u
    have hs_p : (p : ℤ)∣(p : ℤ)*(u : ℤ) := dvd_mul_right _ _
    have hr_p := hr_dvd _ hs_p
    have hm1 : (mapU u).1 % p=z0.1 := by
      have h12 := dvd_add (dvd_trans (dvd_pow_self _ (by omega)) hd1) (tnA_sub_a0_dvd a0 t0 u1 hs_p hr_p)
      rw [sub_add_sub_cancel] at h12
      have h123 := dvd_add h12 ha_cong;rw [sub_add_sub_cancel] at h123
      have hnat : (mapU u).1 % p=z0.1 % p :=
        Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr h123).symm
      rwa [Nat.mod_eq_of_lt hz0_lt.1] at hnat
    have hm2 : (mapU u).2 % p=z0.2 := by
      have h12 := dvd_add (dvd_trans (dvd_pow_self _ (by omega)) hd2) (tnT_sub_t0_dvd a0 t0 u2 hs_p hr_p)
      rw [sub_add_sub_cancel] at h12
      have h123 := dvd_add h12 ht_cong;rw [sub_add_sub_cancel] at h123
      have hnat : (mapU u).2 % p=z0.2 % p :=
        Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr h123).symm
      rwa [Nat.mod_eq_of_lt hz0_lt.2] at hnat
    have hFmod : F0 (mapU u).1 (mapU u).2 % p^k=N % p^k := by
      have htot : (p : ℤ)^k∣F0Z ((mapU u).1 : ℤ) ((mapU u).2 : ℤ) - (N : ℤ) := by
        simpa [tnQ,sub_add_sub_cancel] using dvd_add (F0Z_sub_dvd hd1 hd2) (hr_sol _ hs_p)
      rw [F0Z_natCast] at htot
      exact Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr (by exact_mod_cast htot)).symm
    simp only [mem_filter,mem_product,mem_range]
    exact ⟨⟨hlt1,hlt2⟩,hm1,hm2,hFmod⟩
  · intro u1_n hu1 u2_n hu2 heq
    obtain ⟨⟨_,hd1a⟩,⟨_,hd1t⟩⟩ := hmap_rep u1_n
    obtain ⟨⟨_,hd2a⟩,⟨_,hd2t⟩⟩ := hmap_rep u2_n
    rw [heq] at hd1a hd1t
    have hda := by simpa using dvd_sub hd2a hd1a
    have hdt := by simpa using dvd_sub hd2t hd1t
    have hΔs : (p : ℤ)^k∣Δ*((p : ℤ)*((u1_n : ℤ) - (u2_n : ℤ))) := by
      rw [show Δ*((p : ℤ)*((u1_n : ℤ) - (u2_n : ℤ)))=-u2*(tnA a0 t0 u1 ((p : ℤ)*(u1_n : ℤ)) (rLift ((p : ℤ)*(u1_n : ℤ)) : ℤ) - tnA a0 t0 u1 ((p : ℤ)*(u2_n : ℤ)) (rLift ((p : ℤ)*(u2_n : ℤ)) : ℤ))+u1*(tnT a0 t0 u2 ((p : ℤ)*(u1_n : ℤ)) (rLift ((p : ℤ)*(u1_n : ℤ)) : ℤ) - tnT a0 t0 u2 ((p : ℤ)*(u2_n : ℤ)) (rLift ((p : ℤ)*(u2_n : ℤ)) : ℤ)) by
        simp only [Δ,tnA,tnT];ring]
      exact dvd_add (dvd_mul_of_dvd_right hda _) (dvd_mul_of_dvd_right hdt _)
    have hs := prime_pow_dvd_of_coprime_mul' hp hΔ hΔs
    rw [show (p : ℤ)^k=(p : ℤ)*(p : ℤ)^(k - 1) by
      conv_lhs => rw [show k=(k - 1)+1 by omega,pow_succ']] at hs
    have hu := (mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr hp.ne_zero)).mp hs
    exact eq_of_dvd_sub_lt (mem_range.mp hu1) (mem_range.mp hu2) (by exact_mod_cast hu)
  · intro z hz
    simp only [mem_filter,mem_product,mem_range] at hz
    obtain ⟨⟨hz1_lt,hz2_lt⟩,hz1m,hz2m,hFmod⟩ := hz
    have hza : (p : ℤ)∣(z.1 : ℤ) - a0 := by
      have hme : ((z.1 : ℕ) : ℤ) ≡ (z0.1 : ℤ) [ZMOD (p : ℤ)] := by
        exact_mod_cast (show z.1 ≡ z0.1 [MOD p] by rw [Nat.ModEq,hz1m,Nat.mod_eq_of_lt hz0_lt.1])
      simpa using dvd_sub (Int.modEq_iff_dvd.mp hme.symm) ha_cong
    have hzt : (p : ℤ)∣(z.2 : ℤ) - t0 := by
      have hme : ((z.2 : ℕ) : ℤ) ≡ (z0.2 : ℤ) [ZMOD (p : ℤ)] := by
        exact_mod_cast (show z.2 ≡ z0.2 [MOD p] by rw [Nat.ModEq,hz2m,Nat.mod_eq_of_lt hz0_lt.2])
      simpa using dvd_sub (Int.modEq_iff_dvd.mp hme.symm) ht_cong
    set sZ : ℤ := invΔ*(-u2*((z.1 : ℤ) - a0)+u1*((z.2 : ℤ) - t0))
    set rZ : ℤ := invΔ*(FaZ a0 t0*((z.1 : ℤ) - a0)+FtZ a0 t0*((z.2 : ℤ) - t0))
    have hsZ_p : (p : ℤ)∣sZ :=
      dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_right hza _) (dvd_mul_of_dvd_right hzt _)) _
    have hrZ_p : (p : ℤ)∣rZ :=
      dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_right hza _) (dvd_mul_of_dvd_right hzt _)) _
    obtain ⟨q_s,hq_s⟩ := hsZ_p
    obtain ⟨huN_lt,huN_div⟩ := int_emod_nat_rep (n := k - 1) hp_pos q_s
    set uN := Int.toNat (q_s % ((p^(k - 1) : ℕ) : ℤ))
    have hs_eq : (p : ℤ)^k∣(p : ℤ)*(uN : ℤ) - sZ := by
      rw [hq_s,← mul_sub,show (p : ℤ)^k=(p : ℤ)*(p : ℤ)^(k - 1) by
        conv_lhs => rw [show k=(k - 1)+1 by omega,pow_succ']]
      exact mul_dvd_mul_left (p : ℤ) huN_div
    obtain ⟨cΔ,hcΔ⟩ := hinvΔ
    have htnA_z : (p : ℤ)^k∣tnA a0 t0 u1 ((p : ℤ)*(uN : ℤ)) rZ - (z.1 : ℤ) := by
      have h1 : (p : ℤ)^k∣tnA a0 t0 u1 sZ rZ - (z.1 : ℤ) :=
        ⟨((z.1 : ℤ) - a0)*cΔ,by dsimp only [tnA,sZ,rZ,Δ] at hcΔ ⊢;linear_combination ((z.1 : ℤ) - a0)*hcΔ⟩
      have h2 := tnA_sub_dvd (a0 := a0) (t0 := t0) (u1 := u1) hs_eq (by simp : (p : ℤ)^k∣rZ - rZ)
      simpa [sub_add_sub_cancel] using dvd_add h2 h1
    have htnT_z : (p : ℤ)^k∣tnT a0 t0 u2 ((p : ℤ)*(uN : ℤ)) rZ - (z.2 : ℤ) := by
      have h1 : (p : ℤ)^k∣tnT a0 t0 u2 sZ rZ - (z.2 : ℤ) :=
        ⟨((z.2 : ℤ) - t0)*cΔ,by dsimp only [tnT,sZ,rZ,Δ] at hcΔ ⊢;linear_combination ((z.2 : ℤ) - t0)*hcΔ⟩
      have h2 := tnT_sub_dvd (a0 := a0) (t0 := t0) (u2 := u2) hs_eq (by simp : (p : ℤ)^k∣rZ - rZ)
      simpa [sub_add_sub_cancel] using dvd_add h2 h1
    have hQz : (p : ℤ)^k∣F0Z (z.1 : ℤ) (z.2 : ℤ) - (N : ℤ) := by
      rw [F0Z_natCast]
      have hme : ((F0 z.1 z.2 : ℕ) : ℤ) ≡ (N : ℤ) [ZMOD ((p^k : ℕ) : ℤ)] := by
        exact_mod_cast (hFmod : F0 z.1 z.2 ≡ N [MOD p^k])
      exact_mod_cast Int.modEq_iff_dvd.mp hme.symm
    have hQrZ : (p : ℤ)^k∣tnQ N a0 t0 u1 u2 ((p : ℤ)*(uN : ℤ)) rZ := by
      simpa [tnQ,sub_add_sub_cancel] using dvd_add (F0Z_sub_dvd htnA_z htnT_z) hQz
    have hr_diff : (p : ℤ)^k∣rZ - (rLift ((p : ℤ)*(uN : ℤ)) : ℤ) :=
      (exists_rLift_and_unique hp (by omega) hF hΔ (dvd_mul_right _ _)).2
        rZ _ hrZ_p (hr_dvd _ (dvd_mul_right _ _)) hQrZ (hr_sol _ (dvd_mul_right _ _))
    refine ⟨uN,mem_range.mpr huN_lt,?_⟩
    obtain ⟨⟨hm1_lt,hd1⟩,⟨hm2_lt,hd2⟩⟩ := hmap_rep uN
    have hza_pk : (p : ℤ)^k∣((mapU uN).1 : ℤ) - (z.1 : ℤ) := by
      have h1 := tnA_sub_dvd (a0 := a0) (t0 := t0) (u1 := u1) (s1 := (p : ℤ)*(uN : ℤ))
        (s2 := (p : ℤ)*(uN : ℤ)) (by simp) (by simpa [neg_sub] using hr_diff.neg_right)
      have h12 := dvd_add hd1 h1;rw [sub_add_sub_cancel] at h12
      have h123 := dvd_add h12 htnA_z;rwa [sub_add_sub_cancel] at h123
    have hzt_pk : (p : ℤ)^k∣((mapU uN).2 : ℤ) - (z.2 : ℤ) := by
      have h1 := tnT_sub_dvd (a0 := a0) (t0 := t0) (u2 := u2) (s1 := (p : ℤ)*(uN : ℤ))
        (s2 := (p : ℤ)*(uN : ℤ)) (by simp) (by simpa [neg_sub] using hr_diff.neg_right)
      have h12 := dvd_add hd2 h1;rw [sub_add_sub_cancel] at h12
      have h123 := dvd_add h12 htnT_z;rwa [sub_add_sub_cancel] at h123
    exact Prod.ext (eq_of_dvd_sub_lt hm1_lt hz1_lt (by exact_mod_cast hza_pk))
      (eq_of_dvd_sub_lt hm2_lt hz2_lt (by exact_mod_cast hzt_pk))
  · intro u _
    obtain ⟨⟨_,hd1⟩,⟨_,hd2⟩⟩ := hmap_rep u
    symm;apply eC_div_eq_of_dvd hpk1
    rw [show (h.1*((mapU u).1 : ℤ)+h.2*((mapU u).2 : ℤ)) - (h.1*tnA a0 t0 u1 ((p : ℤ)*(u : ℤ)) (rLift ((p : ℤ)*(u : ℤ)) : ℤ)+h.2*tnT a0 t0 u2 ((p : ℤ)*(u : ℤ)) (rLift ((p : ℤ)*(u : ℤ)) : ℤ))=h.1*(((mapU u).1 : ℤ) - tnA a0 t0 u1 ((p : ℤ)*(u : ℤ)) (rLift ((p : ℤ)*(u : ℤ)) : ℤ))+h.2*(((mapU u).2 : ℤ) - tnT a0 t0 u2 ((p : ℤ)*(u : ℤ)) (rLift ((p : ℤ)*(u : ℤ)) : ℤ)) by ring]
    exact_mod_cast dvd_add (dvd_mul_of_dvd_right hd1 h.1) (dvd_mul_of_dvd_right hd2 h.2)

lemma sum_range_split_last {p n : ℕ} (f : ℕ→ℂ) :
    ∑ u ∈ range (p^(n+1)),f u=∑ u0 ∈ range (p^n),∑ w ∈ range p,f (u0+p^n*w) := by
  have hre : ∀ a b : ℕ,∀ g : ℕ→ℂ,∑ u ∈ range (a*b),g u=∑ w ∈ range b,∑ u0 ∈ range a,g (u0+a*w) := by
    intro a b g
    induction b with
    | zero => simp
    | succ b ih =>
      rw [Nat.mul_succ,sum_range_add,sum_range_succ,ih]
      congr 1;exact sum_congr rfl fun u0 _ => by ring_nf
  rw [pow_succ,hre (p^n) p f,sum_comm]

lemma phase_eq_linear_form (h : ℤ × ℤ) (a0 t0 u1 u2 s r : ℤ) :
    h.1*tnA a0 t0 u1 s r+h.2*tnT a0 t0 u2 s r=(h.1*a0+h.2*t0) - (h.1*FtZ a0 t0 - h.2*FaZ a0 t0)*s+(h.1*u1+h.2*u2)*r := by
  simp only [tnA,tnT];ring

lemma mu_not_dvd_of_stat {p : ℕ} (hp : p.Prime) {h : ℤ × ℤ}
    (hprim : ¬ ((p : ℤ)∣h.1∧(p : ℤ)∣h.2)) {a0 t0 u1 u2 : ℤ}
    (hΔ : ¬ (p : ℤ)∣u1*FaZ a0 t0+u2*FtZ a0 t0)
    (hstat : (p : ℤ)∣h.1*FtZ a0 t0 - h.2*FaZ a0 t0) :
    ¬ (p : ℤ)∣h.1*u1+h.2*u2 := by
  intro hμ
  have h1 : (p : ℤ)∣(u1*FaZ a0 t0+u2*FtZ a0 t0)*h.1 := by
    rw [show (u1*FaZ a0 t0+u2*FtZ a0 t0)*h.1=FaZ a0 t0*(h.1*u1+h.2*u2)+u2*(h.1*FtZ a0 t0 - h.2*FaZ a0 t0) by ring]
    exact dvd_add (dvd_mul_of_dvd_right hμ _) (dvd_mul_of_dvd_right hstat _)
  have h2 : (p : ℤ)∣(u1*FaZ a0 t0+u2*FtZ a0 t0)*h.2 := by
    rw [show (u1*FaZ a0 t0+u2*FtZ a0 t0)*h.2=FtZ a0 t0*(h.1*u1+h.2*u2) - u1*(h.1*FtZ a0 t0 - h.2*FaZ a0 t0) by ring]
    exact dvd_sub (dvd_mul_of_dvd_right hμ _) (dvd_mul_of_dvd_right hstat _)
  exact hprim ⟨by simpa [pow_one] using prime_pow_dvd_of_coprime_mul' (j := 1) hp hΔ (by simpa [pow_one] using h1),by simpa [pow_one] using prime_pow_dvd_of_coprime_mul' (j := 1) hp hΔ (by simpa [pow_one] using h2)⟩

lemma non_stationary_fiber_eq_zero {p k N : ℕ} (hp : p.Prime) (hk : 2 ≤ k)
    (h : ℤ × ℤ) {a0 t0 u1 u2 : ℤ}
    (hΔ : ¬ (p : ℤ)∣u1*FaZ a0 t0+u2*FtZ a0 t0)
    (hns : ¬ (p : ℤ)∣h.1*FtZ a0 t0 - h.2*FaZ a0 t0)
    (rLift : ℤ→ℕ)
    (hr_dvd : ∀ s : ℤ,(p : ℤ)∣s→(p : ℤ)∣(rLift s : ℤ))
    (hr_sol : ∀ s : ℤ,(p : ℤ)∣s→(p : ℤ)^k∣tnQ N a0 t0 u1 u2 s (rLift s : ℤ)) :
    (∑ u ∈ range (p^(k - 1)),eC ((((h.1*tnA a0 t0 u1 ((p : ℤ)*(u : ℤ)) (rLift ((p : ℤ)*(u : ℤ)) : ℤ)+h.2*tnT a0 t0 u2 ((p : ℤ)*(u : ℤ)) (rLift ((p : ℤ)*(u : ℤ)) : ℤ)) : ℤ) : ℝ) / ((p^k : ℕ) : ℝ)))=0 := by
  have hpk1 : 1 ≤ p^k := Nat.one_le_pow k p hp.pos
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  set α := h.1*FtZ a0 t0 - h.2*FaZ a0 t0;set μ := h.1*u1+h.2*u2
  rw [show k - 1=(k - 2)+1 by omega,sum_range_split_last]
  refine sum_eq_zero fun u0 _ => ?_
  set s0 : ℤ := (p : ℤ)*(u0 : ℤ)
  have hs0 : (p : ℤ)∣s0 := dvd_mul_right _ _
  have hterm : ∀ w ∈ range p,eC ((((h.1*tnA a0 t0 u1 ((p : ℤ)*((u0+p^(k - 2)*w : ℕ) : ℤ))
          (rLift ((p : ℤ)*((u0+p^(k - 2)*w : ℕ) : ℤ)) : ℤ) +
        h.2*tnT a0 t0 u2 ((p : ℤ)*((u0+p^(k - 2)*w : ℕ) : ℤ))
          (rLift ((p : ℤ)*((u0+p^(k - 2)*w : ℕ) : ℤ)) : ℤ)) : ℤ) : ℝ) /
        ((p^k : ℕ) : ℝ)) =
      eC ((((h.1*tnA a0 t0 u1 s0 (rLift s0 : ℤ)+h.2*tnT a0 t0 u2 s0 (rLift s0 : ℤ)) : ℤ) : ℝ) / ((p^k : ℕ) : ℝ))*eC ((((-α)*(w : ℤ) : ℤ) : ℝ) / (p : ℝ)) := by
    intro w _
    set s1 : ℤ := (p : ℤ)*((u0+p^(k - 2)*w : ℕ) : ℤ)
    have hs1 : (p : ℤ)∣s1 := dvd_mul_right _ _
    have hs_diff : s1 - s0=(p : ℤ)^(k - 1)*(w : ℤ) := by
      dsimp only [s1,s0];push_cast
      rw [show (p : ℤ)^(k - 1)=(p : ℤ)*(p : ℤ)^(k - 2) by
        conv_lhs => rw [show k - 1=(k - 2)+1 by omega,pow_succ']];ring
    have hr_eq := rLift_sub_dvd hp hΔ hs0 (hr_dvd s1 hs1) (hr_dvd s0 hs0) (hr_sol s1 hs1) (hr_sol s0 hs0)
      (j := k - 1) (b := 1) (c := 0) (M := k) (by omega) (le_refl k) (by omega) (by omega)
      (by omega) ⟨(w : ℤ),hs_diff⟩ (by rw [pow_one];exact tnQs_dvd_p hs0 (hr_dvd s0 hs0)) (by simp)
    have hΦ_diff : ((p^k : ℕ) : ℤ)∣(h.1*tnA a0 t0 u1 s1 (rLift s1 : ℤ)+h.2*tnT a0 t0 u2 s1 (rLift s1 : ℤ)) - ((h.1*tnA a0 t0 u1 s0 (rLift s0 : ℤ)+h.2*tnT a0 t0 u2 s0 (rLift s0 : ℤ))+(p : ℤ)^(k - 1)*(-α*(w : ℤ))) := by
      rw [phase_eq_linear_form,phase_eq_linear_form]
      rw [show ((h.1*a0+h.2*t0) - α*s1+μ*(rLift s1 : ℤ)) - (((h.1*a0+h.2*t0) - α*s0+μ*(rLift s0 : ℤ))+(p : ℤ)^(k - 1)*(-α*(w : ℤ)))=μ*((rLift s1 : ℤ) - (rLift s0 : ℤ)) by linear_combination -α*hs_diff]
      exact_mod_cast dvd_mul_of_dvd_right hr_eq μ
    rw [eC_div_eq_of_dvd hpk1 hΦ_diff,← eC_add];congr 1;push_cast
    rw [show (p : ℝ)^k=(p : ℝ)^(k - 1)*(p : ℝ) by
      conv_lhs => rw [show k=(k - 1)+1 by omega,pow_succ]]
    field_simp [hp0]
  rw [sum_congr rfl hterm,← mul_sum,sum_eC_linear_eq_zero hp.one_le (fun hd => hns (by simpa using hd.neg_right)),mul_zero]

lemma non_inflection_fiber_bound {p k N : ℕ} (hp : p.Prime) (hk : 2 ≤ k)
    (hcop : Nat.Coprime p (Lbad N)) {h : ℤ × ℤ} (hprim : ¬ ((p : ℤ)∣h.1∧(p : ℤ)∣h.2))
    {a0 t0 u1 u2 : ℤ}
    (hF : (p : ℤ)^k∣F0Z a0 t0 - (N : ℤ))
    (hΔ : ¬ (p : ℤ)∣u1*FaZ a0 t0+u2*FtZ a0 t0)
    (hstat : (p : ℤ)∣h.1*FtZ a0 t0 - h.2*FaZ a0 t0)
    (hH : ¬ (p : ℤ)∣Hpoly a0 t0)
    (rLift : ℤ→ℕ)
    (hr_dvd : ∀ s : ℤ,(p : ℤ)∣s→(p : ℤ)∣(rLift s : ℤ))
    (hr_sol : ∀ s : ℤ,(p : ℤ)∣s→(p : ℤ)^k∣tnQ N a0 t0 u1 u2 s (rLift s : ℤ)) :
    ‖∑ u ∈ range (p^(k - 1)),eC ((((h.1*tnA a0 t0 u1 ((p : ℤ)*(u : ℤ)) (rLift ((p : ℤ)*(u : ℤ)) : ℤ)+h.2*tnT a0 t0 u2 ((p : ℤ)*(u : ℤ)) (rLift ((p : ℤ)*(u : ℤ)) : ℤ)) : ℤ) : ℝ) / ((p^k : ℕ) : ℝ))‖ ≤ Real.sqrt ((p^k : ℕ) : ℝ) := by
  obtain ⟨h2,_,_,_,_,hN,_⟩ := prime_coprime_Lbad_factors hp hcop
  have hp2 : p ≠ 2 := fun h2e => h2 (by rw [h2e])
  set α := h.1*FtZ a0 t0 - h.2*FaZ a0 t0;set μ := h.1*u1+h.2*u2
  set Δ := u1*FaZ a0 t0+u2*FtZ a0 t0
  have hμ := mu_not_dvd_of_stat hp hprim hΔ hstat
  obtain ⟨invΔ,hinvΔ⟩ := exists_inv_mod_prime_pow (k := k) hp hΔ
  have hinvΔ_nd : ¬ (p : ℤ)∣invΔ := fun hd => by
    have h2' := dvd_sub (dvd_mul_of_dvd_right hd Δ) (dvd_trans (dvd_pow_self _ (by omega)) hinvΔ)
    rw [sub_sub_cancel] at h2';exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp (by exact_mod_cast h2'))
  let invQr (s : ℤ) : ℤ :=
    if hs : (p : ℤ)∣s then
      Classical.choose (exists_inv_mod_prime_pow (k := k) hp (tnQr_not_dvd hΔ hs (hr_dvd s hs)))
    else 0
  have hinvQr : ∀ s : ℤ,(p : ℤ)∣s→(p : ℤ)^k∣tnQr a0 t0 u1 u2 s (rLift s : ℤ)*invQr s - 1 := fun s hs => by
    simp only [invQr,hs,↓reduceDIte]
    exact Classical.choose_spec (exists_inv_mod_prime_pow (k := k) hp (tnQr_not_dvd hΔ hs (hr_dvd s hs)))
  let Φ (s : ℤ) : ℤ := h.1*tnA a0 t0 u1 s (rLift s : ℤ)+h.2*tnT a0 t0 u2 s (rLift s : ℤ)
  let D1 (s : ℤ) : ℤ := -α - μ*invQr s*tnQs a0 t0 u1 u2 s (rLift s : ℤ)
  let D2half : ℤ := -μ*invΔ*(8*(N : ℤ)*Hpoly a0 t0)
  have h2Z : ¬ (p : ℤ)∣(2 : ℤ) := fun hd => h2 (Int.natCast_dvd_natCast.mp (by exact_mod_cast hd))
  have h8 : ¬ (p : ℤ)∣(8 : ℤ) := fun hd => h2Z ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow (by simpa using hd : (p : ℤ)∣(2 : ℤ)^3))
  have h16 : ¬ (p : ℤ)∣(16 : ℤ) := fun hd => h2Z ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow (by simpa using hd : (p : ℤ)∣(2 : ℤ)^4))
  have hNZ : ¬ (p : ℤ)∣(N : ℤ) := fun hd => hN (Int.natCast_dvd_natCast.mp hd)
  have hD2 : ¬ (p : ℤ)∣D2half :=
    not_dvd_mul_of_prime hp (not_dvd_mul_of_prime hp (fun hd => hμ (by simpa using hd.neg_right)) hinvΔ_nd)
      (not_dvd_mul_of_prime hp (not_dvd_mul_of_prime hp h8 hNZ) hH)
  have hQss_cong : ∀ s : ℤ,(p : ℤ)∣s→(p : ℤ)∣tnQss2 a0 t0 u1 u2 s (rLift s : ℤ) - 8*(N : ℤ)*Hpoly a0 t0 := by
    intro s hs
    have h1 := F0Quad_sub_dvd (u := -FtZ a0 t0) (v := FaZ a0 t0)
      (tnA_sub_a0_dvd a0 t0 u1 hs (hr_dvd s hs)) (tnT_sub_t0_dvd a0 t0 u2 hs (hr_dvd s hs))
    have h0 : F0Quad a0 t0 (-FtZ a0 t0) (FaZ a0 t0)=8*F0Z a0 t0*Hpoly a0 t0 := by
      simpa [tnQss2,tnA,tnT] using tnQss2_zero_r a0 t0 u1 u2 0
    rw [h0] at h1
    have h2' : (p : ℤ)∣8*F0Z a0 t0*Hpoly a0 t0 - 8*(N : ℤ)*Hpoly a0 t0 := by
      rw [show 8*F0Z a0 t0*Hpoly a0 t0 - 8*(N : ℤ)*Hpoly a0 t0=8*Hpoly a0 t0*(F0Z a0 t0 - (N : ℤ)) by ring]
      exact dvd_mul_of_dvd_right (dvd_trans (dvd_pow_self _ (by omega)) hF) _
    simpa [tnQss2,sub_add_sub_cancel] using dvd_add h1 h2'
  refine stationary_phase_quad_1d hp hp2 hk Φ D1 D2half hD2 ?_ ?_ ?_
  · intro m hm hkm s w hs
    set δ : ℤ := (p : ℤ)^m*w
    have hs1 : (p : ℤ)∣s+δ := dvd_add hs (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _)
    have hρ := rLift_sub_dvd hp hΔ hs (hr_dvd _ hs1) (hr_dvd _ hs) (hr_sol _ hs1) (hr_sol _ hs)
      (j := m) (b := 1) (c := 0) (M := min k (m+1)) hm (min_le_left _ _) (min_le_right _ _)
      (le_trans (min_le_right _ _) (by omega)) (le_trans (min_le_right _ _) (by omega)) ⟨w,by ring⟩
      (by rw [pow_one];exact tnQs_dvd_p hs (hr_dvd _ hs)) (by simp)
    have hrel := rLift_shift_quad_rel (hr_sol _ hs1) (hr_sol _ hs)
      (j := m) (M := min k (m+1)) (by omega) (by omega) (by omega) (dvd_mul_right _ _) hρ
    have hδ2 : (p : ℤ)^k∣δ^2 :=
      dvd_trans (pow_dvd_pow _ hkm) (by rw [mul_comm,pow_mul];exact pow_dvd_pow_of_dvd (dvd_mul_right _ w) 2)
    have hlin : (p : ℤ)^k∣δ*tnQs a0 t0 u1 u2 s (rLift s : ℤ)+((rLift (s+δ) : ℤ) - (rLift s : ℤ))*tnQr a0 t0 u1 u2 s (rLift s : ℤ) := by
      simpa using dvd_sub hrel (dvd_mul_of_dvd_left hδ2 (tnQss2 a0 t0 u1 u2 s (rLift s : ℤ)))
    have hρ_sol := rho_solve_mod hlin (hinvQr s hs)
    dsimp only [Φ,D1];rw [phase_eq_linear_form,phase_eq_linear_form]
    rw [show ((h.1*a0+h.2*t0) - α*(s+δ)+μ*(rLift (s+δ) : ℤ)) - (((h.1*a0+h.2*t0) - α*s+μ*(rLift s : ℤ))+δ*(-α - μ*invQr s*tnQs a0 t0 u1 u2 s (rLift s : ℤ)))=μ*(((rLift (s+δ) : ℤ) - (rLift s : ℤ))+invQr s*(δ*tnQs a0 t0 u1 u2 s (rLift s : ℤ))) by ring]
    exact dvd_mul_of_dvd_right hρ_sol μ
  · intro m hm hkm s w hs
    set δ : ℤ := (p : ℤ)^m*w
    have hs1 : (p : ℤ)∣s+δ := dvd_add hs (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _)
    have hρ := rLift_sub_dvd hp hΔ hs (hr_dvd _ hs1) (hr_dvd _ hs) (hr_sol _ hs1) (hr_sol _ hs)
      (j := m) (b := 1) (c := 0) (M := m+1) hm (by omega) (le_refl _) (by omega) (by omega)
      ⟨w,by ring⟩ (by rw [pow_one];exact tnQs_dvd_p hs (hr_dvd _ hs)) (by simp)
    have hrel := rLift_shift_quad_rel (hr_sol _ hs1) (hr_sol _ hs)
      (j := m) (M := m+1) (by omega) (by omega) (by omega) (dvd_mul_right _ _) hρ
    have hρ_sol := rho_solve_mod
      (X := δ*tnQs a0 t0 u1 u2 s (rLift s : ℤ)+δ^2*tnQss2 a0 t0 u1 u2 s (rLift s : ℤ))
      (by simpa [add_assoc,add_left_comm,add_comm] using hrel) (hinvQr s hs)
    have hinv_c := invQr_sub_invΔ_dvd hp (by omega) hΔ (tnQr_sub_Delta_dvd hs (hr_dvd _ hs)) hinvΔ (hinvQr s hs)
    have hq_adj : (p : ℤ)∣invQr s*tnQss2 a0 t0 u1 u2 s (rLift s : ℤ) - invΔ*(8*(N : ℤ)*Hpoly a0 t0) := by
      rw [show invQr s*tnQss2 a0 t0 u1 u2 s (rLift s : ℤ) - invΔ*(8*(N : ℤ)*Hpoly a0 t0)=(invQr s - invΔ)*tnQss2 a0 t0 u1 u2 s (rLift s : ℤ)+invΔ*(tnQss2 a0 t0 u1 u2 s (rLift s : ℤ) - 8*(N : ℤ)*Hpoly a0 t0) by ring]
      exact dvd_add (dvd_mul_of_dvd_left hinv_c _) (dvd_mul_of_dvd_right (hQss_cong s hs) _)
    have hδ2_adj : (p : ℤ)^k∣δ^2*(invQr s*tnQss2 a0 t0 u1 u2 s (rLift s : ℤ) - invΔ*(8*(N : ℤ)*Hpoly a0 t0)) := by
      rw [hkm,pow_succ]
      exact mul_dvd_mul (by rw [mul_comm,pow_mul];exact pow_dvd_pow_of_dvd (dvd_mul_right _ w) 2) hq_adj
    dsimp only [Φ,D1,D2half];rw [phase_eq_linear_form,phase_eq_linear_form]
    rw [show ((h.1*a0+h.2*t0) - α*(s+δ)+μ*(rLift (s+δ) : ℤ)) - (((h.1*a0+h.2*t0) - α*s+μ*(rLift s : ℤ))+δ*(-α - μ*invQr s*tnQs a0 t0 u1 u2 s (rLift s : ℤ))+(p : ℤ)^(2*m)*w^2*(-μ*invΔ*(8*(N : ℤ)*Hpoly a0 t0)))=μ*(((rLift (s+δ) : ℤ) - (rLift s : ℤ))+invQr s*(δ*tnQs a0 t0 u1 u2 s (rLift s : ℤ)+δ^2*tnQss2 a0 t0 u1 u2 s (rLift s : ℤ))) - μ*(δ^2*(invQr s*tnQss2 a0 t0 u1 u2 s (rLift s : ℤ) - invΔ*(8*(N : ℤ)*Hpoly a0 t0))) by dsimp only [δ];ring]
    exact dvd_sub (dvd_mul_of_dvd_right hρ_sol μ) (dvd_mul_of_dvd_right hδ2_adj μ)
  · intro s1 s2 hs1 hs2 j hjk
    have hstep : ∀ v : ℕ,1 ≤ v→v+1 ≤ k→(p : ℤ)^v∣s1 - s2→((p : ℤ)^(v+1)∣D1 s1 - D1 s2↔(p : ℤ)^(v+1)∣s1 - s2) := by
      intro v hv hvk hsv
      set r1 : ℤ := (rLift s1 : ℤ);set r2 : ℤ := (rLift s2 : ℤ)
      set Qr1 := tnQr a0 t0 u1 u2 s1 r1;set Qr2 := tnQr a0 t0 u1 u2 s2 r2
      set Qs1 := tnQs a0 t0 u1 u2 s1 r1;set Qs2 := tnQs a0 t0 u1 u2 s2 r2
      have hrv := rLift_sub_dvd hp hΔ hs2 (hr_dvd s1 hs1) (hr_dvd s2 hs2) (hr_sol s1 hs1) (hr_sol s2 hs2)
        (j := v) (b := 1) (c := 0) (M := v+1) hv hvk (le_refl _) (by omega) (by omega) hsv
        (by rw [pow_one];exact tnQs_dvd_p hs2 (hr_dvd s2 hs2)) (by simp)
      have hQs_r : (p : ℤ)^(v+1)∣Qs1 - tnQs a0 t0 u1 u2 s1 r2 :=
        tnQs_sub_dvd (by simp) hrv
      have hQs_s : (p : ℤ)^(v+1)∣tnQs a0 t0 u1 u2 s1 r2 - Qs2 - 2*(s1 - s2)*tnQss2 a0 t0 u1 u2 s2 r2 := by
        have hsq := tnQs_shift_s_sq a0 t0 u1 u2 s2 r2 (s1 - s2);rw [add_sub_cancel] at hsq
        exact dvd_trans (dvd_trans (pow_dvd_pow _ (by omega : v+1 ≤ 2*v))
          (by rw [mul_comm,pow_mul];exact pow_dvd_pow_of_dvd hsv 2)) hsq
      have hQs_main : (p : ℤ)^(v+1)∣Qs1 - Qs2 - 16*(N : ℤ)*Hpoly a0 t0*(s1 - s2) := by
        have h3 : (p : ℤ)^(v+1)∣2*(s1 - s2)*(tnQss2 a0 t0 u1 u2 s2 r2 - 8*(N : ℤ)*Hpoly a0 t0) := by
          rw [pow_succ,show 2*(s1 - s2)*(tnQss2 a0 t0 u1 u2 s2 r2 - 8*(N : ℤ)*Hpoly a0 t0)=2*((s1 - s2)*(tnQss2 a0 t0 u1 u2 s2 r2 - 8*(N : ℤ)*Hpoly a0 t0)) by ring]
          exact dvd_mul_of_dvd_right (mul_dvd_mul hsv (hQss_cong s2 hs2)) 2
        have htot := dvd_add (dvd_add hQs_r hQs_s) h3
        rwa [show (Qs1 - tnQs a0 t0 u1 u2 s1 r2)+(tnQs a0 t0 u1 u2 s1 r2 - Qs2 - 2*(s1 - s2)*tnQss2 a0 t0 u1 u2 s2 r2)+2*(s1 - s2)*(tnQss2 a0 t0 u1 u2 s2 r2 - 8*(N : ℤ)*Hpoly a0 t0)=Qs1 - Qs2 - 16*(N : ℤ)*Hpoly a0 t0*(s1 - s2) by ring] at htot
      have hQs_v : (p : ℤ)^v∣Qs1 - Qs2 :=
        tnQs_sub_dvd hsv (dvd_trans (pow_dvd_pow _ (by omega)) hrv)
      have hQr_v : (p : ℤ)^v∣Qr1 - Qr2 :=
        tnQr_sub_dvd hsv (dvd_trans (pow_dvd_pow _ (by omega)) hrv)
      have hD1_rel : (p : ℤ)^(v+1)∣Qr1*Qr2*(D1 s1 - D1 s2) - (-μ*Δ*16*(N : ℤ)*Hpoly a0 t0)*(s1 - s2) := by
        have hinv1 := dvd_trans (pow_dvd_pow _ hvk) (hinvQr s1 hs1)
        have hinv2 := dvd_trans (pow_dvd_pow _ hvk) (hinvQr s2 hs2)
        have hc1 : (p : ℤ)^(v+1)∣Qs2*(Qr1 - Qr2) := by
          rw [pow_succ,mul_comm];exact mul_dvd_mul (tnQs_dvd_p hs2 (hr_dvd s2 hs2)) hQr_v
        have hc2 : (p : ℤ)^(v+1)∣(Qr2 - Δ)*(Qs1 - Qs2) := by
          rw [pow_succ,mul_comm];exact mul_dvd_mul (tnQr_sub_Delta_dvd hs2 (hr_dvd s2 hs2)) hQs_v
        rw [show Qr1*Qr2*(D1 s1 - D1 s2) - (-μ*Δ*16*(N : ℤ)*Hpoly a0 t0)*(s1 - s2)=-μ*(Qr2*Qs1*(Qr1*invQr s1 - 1) - Qr1*Qs2*(Qr2*invQr s2 - 1)+(Qr2 - Δ)*(Qs1 - Qs2) - Qs2*(Qr1 - Qr2)+Δ*(Qs1 - Qs2 - 16*(N : ℤ)*Hpoly a0 t0*(s1 - s2))) by dsimp only [D1];ring]
        exact dvd_mul_of_dvd_right (dvd_add (dvd_sub (dvd_add (dvd_sub (dvd_mul_of_dvd_right hinv1 _)
          (dvd_mul_of_dvd_right hinv2 _)) hc2) hc1) (dvd_mul_of_dvd_right hQs_main _)) _
      have hQr_nd := not_dvd_mul_of_prime hp (tnQr_not_dvd hΔ hs1 (hr_dvd s1 hs1)) (tnQr_not_dvd hΔ hs2 (hr_dvd s2 hs2))
      have hc_nd := not_dvd_mul_of_prime hp (not_dvd_mul_of_prime hp
        (not_dvd_mul_of_prime hp (not_dvd_mul_of_prime hp (fun hd => hμ (by simpa using hd.neg_right)) hΔ) h16) hNZ) hH
      refine ⟨fun hD => prime_pow_dvd_of_coprime_mul' hp hc_nd ?_,fun hs' => prime_pow_dvd_of_coprime_mul' hp hQr_nd ?_⟩
      · simpa [sub_sub_cancel] using dvd_sub (dvd_mul_of_dvd_right hD (Qr1*Qr2)) hD1_rel
      · simpa [sub_add_cancel] using dvd_add hD1_rel (dvd_mul_of_dvd_right hs' (-μ*Δ*16*(N : ℤ)*Hpoly a0 t0))
    induction j with
    | zero => simp
    | succ v ih =>
      cases v with
      | zero =>
        rw [pow_one]
        refine ⟨fun _ => dvd_sub hs1 hs2,fun _ => ?_⟩
        dsimp only [D1]
        rw [show (-α - μ*invQr s1*tnQs a0 t0 u1 u2 s1 (rLift s1 : ℤ)) - (-α - μ*invQr s2*tnQs a0 t0 u1 u2 s2 (rLift s2 : ℤ))=-μ*invQr s1*tnQs a0 t0 u1 u2 s1 (rLift s1 : ℤ)+μ*invQr s2*tnQs a0 t0 u1 u2 s2 (rLift s2 : ℤ) by ring]
        exact dvd_add (dvd_mul_of_dvd_right (tnQs_dvd_p hs1 (hr_dvd s1 hs1)) _)
          (dvd_mul_of_dvd_right (tnQs_dvd_p hs2 (hr_dvd s2 hs2)) _)
      | succ v' =>
        have ih' := ih (by omega)
        exact ⟨fun hD => (hstep (v'+1) (by omega) hjk (ih'.mp (dvd_trans (pow_dvd_pow _ (by omega)) hD))).mp hD,fun hs' => (hstep (v'+1) (by omega) hjk (dvd_trans (pow_dvd_pow _ (by omega)) hs')).mpr hs'⟩

end

end SunHessianInflection
