import Conjectures.GaussianBeal.KleinFull.RecoverZ
import Conjectures.GaussianBeal.KleinFull.Normalize
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.IntervalCases

/- Evaluate the dodecic and its Hessian on the last lattice vectors.
   At the selected projections all possible values of the squared scale
   are quadratic residues. The syzygy therefore gives a fourth power. -/
open OAI.NumberTheory.Beal.Edwards
namespace GKlein.Ed.Finish

theorem values (s : State) (e : G) (he : s.η^2 = (e:ℂ))
    (Q : Point) (m : G) (hd : det s.P Q = 1) (f : Form G)
    (hf : f.map GaussianInt.toComplex = polar s.P Q)
    (hm : dil s.η s.R = add (dil (m:ℂ) s.P) (dil (s.n:ℂ) Q)) :
    Ed.eval f m s.n = (e^6 * (-s.c), e^10 * s.a) := by
  have h := map_eval f m s.n
  rw [hf,eval_polar,←hm,hd,one_pow,mul_one,Z_dil,Y_dil,s.ec,s.ea] at h
  apply Prod.ext
  · apply GaussianInt.toComplex_injective
    change _ = GaussianInt.toComplex (e^6 * (-s.c))
    rw [map_mul,map_pow,map_neg,←he,←pow_mul]
    exact congrArg Prod.fst h
  · apply GaussianInt.toComplex_injective
    change _ = GaussianInt.toComplex (e^10 * s.a)
    rw [map_mul,map_pow,←he,←pow_mul]
    exact congrArg Prod.snd h

private def residual (z y : G) := -(z^5+y^3)

private theorem fourth (s : State) (e : G) :
    residual (e^6 * (-s.c)) (e^10 * s.a) = e^30 * s.b^4 := by
  have h := syzygy s.R
  rw [s.ec,s.ea,s.eb,←pow_mul] at h
  have eq : -((-s.c)^5+s.a^3) = s.b^4 := by
    apply GaussianInt.toComplex_injective
    simp only [map_neg,map_add,map_pow]
    exact (eq_neg_of_add_eq_zero_right h).symm
  rw [residual,mul_pow,mul_pow,←pow_mul,←pow_mul]
  change -(e^30 * (-s.c)^5 + e^30 * s.a^3) = _
  rw [←mul_add,←mul_neg,eq]

private def N (z : G) := z.norm.natAbs

private lemma nm (z y : G) : N (z*y) = N z * N y := by
  rw [N,Zsqrtd.norm_mul,Int.natAbs_mul]
  rfl

private lemma np (z : G) (n : ℕ) : N (z^n) = N z ^ n := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; decide
  | succ n ih => rw [pow_succ,nm,ih,pow_succ]

private lemma odd (a b : G) (hab : IsCoprime a b) : N a % 2 ≠ 0 ∨ N b % 2 ≠ 0 := by
  by_contra! h
  obtain ⟨u,v,e⟩ := hab
  have plus (x y : G) : (x+y).norm = x.norm + y.norm + 2*(x*star y).re := by
    simp only [Zsqrtd.norm,Zsqrtd.re_add,Zsqrtd.im_add,Zsqrtd.re_mul,Zsqrtd.im_star,
      Zsqrtd.re_star]
    ring
  have eq := plus (u*a) (v*b)
  rw [e,Zsqrtd.norm_one,Zsqrtd.norm_mul,Zsqrtd.norm_mul,
    ←GaussianInt.abs_natCast_norm a,←GaussianInt.abs_natCast_norm b] at eq
  obtain ⟨i,hi⟩ := Nat.dvd_of_mod_eq_zero h.1
  obtain ⟨j,hj⟩ := Nat.dvd_of_mod_eq_zero h.2
  unfold N at hi hj
  rw [hi,hj,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat] at eq
  have hd : (2:ℤ) ∣ 1 := by
    refine ⟨u.norm*i + v.norm*j + (u*a*star (v*b)).re,?_⟩
    exact eq.trans (by ring)
  exact (by decide : ¬(2:ℤ) ∣ 1) hd

private def sizes (d z y u : ℕ) : Bool :=
  decide (d^6*2 ≤ z ∧ d^10*2 ≤ y ∧
    (z % (d^6*2) ≠ 0 ∨ y % (d^10*2) ≠ 0) ∧ d^30*16 ≤ u)

private theorem sizes_true (s : State) (e : G) (hl : 1 ≤ N e) :
    sizes (N e) (N (e^6 * (-s.c))) (N (e^10 * s.a)) (N (e^30 * s.b^4)) = true := by
  have hn : N (-s.c) = N s.c := by unfold N; rw [Zsqrtd.norm_neg]
  have hb : 16 ≤ N s.b ^ 4 := Nat.pow_le_pow_left s.hb 4
  have hne : N e ≠ 0 := Nat.ne_of_gt hl
  simp only [sizes,nm,np,hn,decide_eq_true_eq,Nat.mul_mod_mul_left]
  refine ⟨Nat.mul_le_mul_left _ s.hc,Nat.mul_le_mul_left _ s.ha,?_,Nat.mul_le_mul_left _ hb⟩
  rcases odd s.c s.a s.hac.symm with h | h
  · exact .inl (mul_ne_zero (pow_ne_zero _ hne) h)
  · exact .inr (mul_ne_zero (pow_ne_zero _ hne) h)

private def small : List G :=
  [⟨-1,-1⟩,⟨-1,0⟩,⟨-1,1⟩,⟨0,-1⟩,⟨0,0⟩,⟨0,1⟩,⟨1,-1⟩,⟨1,0⟩,⟨1,1⟩]

private lemma mem_small (e : G) (hu : e.norm.natAbs ≤ 2) : e ∈ small := by
  rw [GaussianInt.natAbs_norm_eq] at hu
  have le (a : ℕ) (h : a*a ≤ 2) : a ≤ 1 := by
    by_contra! H
    have := Nat.mul_le_mul H H
    omega
  have hr := le e.re.natAbs (by omega)
  have hi := le e.im.natAbs (by omega)
  obtain ⟨i,j⟩ := e
  change i.natAbs ≤ 1 at hr
  change j.natAbs ≤ 1 at hi
  have h₁ : -1 ≤ i := by omega
  have h₂ : i ≤ 1 := by omega
  have h₃ : -1 ≤ j := by omega
  have h₄ : j ≤ 1 := by omega
  interval_cases i <;> interval_cases j <;> decide

private structure Gate where
  p : ℕ
  r : ℤ
  mask : ℕ
  roots : List ℤ

private def proj (r : ℤ) (z : G) : ℤ := z.re + r*z.im

private def hit (g : Gate) (x : ℤ) : Bool :=
  ((g.mask >>> (x % (g.p:ℤ)).toNat) &&& 1) == 1

private def valid (g : Gate) : Prop :=
  0 < g.p ∧ g.r^2 % (g.p:ℤ) = (-1:ℤ) % (g.p:ℤ) ∧
  small.all (fun s => g.roots.any (fun j =>
    proj g.r s % (g.p:ℤ) == j^2 % (g.p:ℤ))) = true ∧
  ∀ i : Fin g.p, hit g ((i.val:ℤ)^4) = true

private instance (g : Gate) : Decidable (valid g) := by unfold valid; infer_instance

private lemma proj_mul (g : Gate) (h : valid g) (x y : G) :
    proj g.r (x*y) ≡ proj g.r x * proj g.r y [ZMOD (g.p:ℤ)] := by
  have hr : g.r^2 ≡ -1 [ZMOD (g.p:ℤ)] := h.2.1
  unfold proj
  simp only [Zsqrtd.re_mul,Zsqrtd.im_mul]
  convert (hr.symm.mul_right (x.im*y.im)).add_left
    (x.re*y.re+g.r*(x.re*y.im+x.im*y.re)) using 1 <;> ring

private lemma proj_pow (g : Gate) (h : valid g) (x : G) (k : ℕ) :
    proj g.r (x^k) ≡ proj g.r x ^ k [ZMOD (g.p:ℤ)] := by
  induction k with
  | zero => simp [proj]
  | succ k ih =>
    rw [pow_succ,pow_succ]
    exact (proj_mul _ h _ _).trans (ih.mul_right _)

private theorem gate_true (g : Gate) (h : valid g) (e b : G) (he : e ∈ small) :
    hit g (proj g.r (e^30*b^4)) = true := by
  obtain ⟨j,_,hj⟩ := List.any_eq_true.mp (List.all_eq_true.mp h.2.2.1 e he)
  have he' : proj g.r e ≡ j^2 [ZMOD (g.p:ℤ)] := eq_of_beq hj
  let w := j^15 * proj g.r b
  have eq : proj g.r (e^30*b^4) ≡ w^4 [ZMOD (g.p:ℤ)] := by
    unfold w
    rw [mul_pow,←pow_mul]
    refine (proj_mul _ h _ _).trans (Int.ModEq.mul ?_ (proj_pow g h b 4))
    have ht := (proj_pow g h e 30).trans (he'.pow 30)
    rw [←pow_mul] at ht
    exact ht
  let k := w % (g.p:ℤ)
  have hk : 0 ≤ k := Int.emod_nonneg _ (by exact_mod_cast h.1.ne')
  have ht : k < (g.p:ℤ) := Int.emod_lt_of_pos _ (by exact_mod_cast h.1)
  have hk' : k.toNat < g.p := by omega
  have hw : w ≡ (k.toNat:ℤ) [ZMOD (g.p:ℤ)] := by
    rw [Int.toNat_of_nonneg hk]
    exact (Int.emod_emod _ _).symm
  have hw' : proj g.r (e^30*b^4) % (g.p:ℤ) = (k.toNat:ℤ)^4 % (g.p:ℤ) :=
    eq.trans (hw.pow 4)
  unfold hit
  rw [hw']
  exact h.2.2.2 ⟨k.toNat,hk'⟩

private def gates : List Gate := [
  ⟨41,9,1239140336659,[20, 9, 7, 14, 0, 3, 19, 1, 16]⟩,
  ⟨41,-9,1239140336659,[7, 9, 20, 3, 0, 14, 16, 1, 19]⟩,
  ⟨113,15,8560286097791108868854990271267223,[53, 15, 50, 18, 0, 44, 41, 1, 4]⟩,
  ⟨113,-15,8560286097791108868854990271267223,[50, 15, 53, 44, 0, 18, 4, 1, 41]⟩,
  ⟨137,37,98020637028319524270006456015101668737043,[28, 37, 6, 10, 0, 41, 52, 1, 60]⟩,
  ⟨257,16,189192299960196659047654100245889412466658426487769404853752789549026409416983,[92, 16, 23, 64, 0, 4, 111, 1, 70]⟩,
  ⟨257,-16,189192299960196659047654100245889412466658426487769404853752789549026409416983,[23, 16, 92, 4, 0, 64, 70, 1, 111]⟩,
  ⟨313,25,11517688243558309030300951285522515895713553481372922811384046836182611946256185875192840002075,[66, 25, 112, 125, 0, 5, 17, 1, 85]⟩,
  ⟨337,148,229154166923712259073515741244403944802884465308212486168244775302787574463412010194070340574629929751,[152, 148, 22, 111, 0, 85, 114, 1, 83]⟩,
  ⟨337,-148,229154166923712259073515741244403944802884465308212486168244775302787574463412010194070340574629929751,[22, 148, 152, 85, 0, 111, 83, 1, 114]⟩,
  ⟨353,42,14988804930352344621716762267771423667634877996453865119984661354303416862543014307625358174265334556723479,[37, 42, 119, 70, 0, 116, 56, 1, 142]⟩,
  ⟨409,143,808275852902786633081336423717750240300475608032507129288790396056234983006950265986837781474214148725905945038758903743091,[80, 143, 37, 66, 0, 31, 26, 1, 12]⟩]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 18000000 in
private theorem valid_all : gates.all (fun g => decide (valid g)) = true := by decide +kernel

private def pass (u : G) : Bool :=
  gates.all fun g => hit g (proj g.r u)

private theorem pass_true (e b : G) (hu : e.norm.natAbs ≤ 2) : pass (e^30*b^4) = true := by
  exact List.all_eq_true.mpr fun g hg =>
    gate_true g (of_decide_eq_true (List.all_eq_true.mp valid_all g hg)) _ _ (mem_small _ hu)

def test (f : Form G) (m n : G) : Bool :=
  let v := Decimal.value f m n
  let u := residual v.1 v.2
  !((sizes 1 (Cub.Rapid.fastN v.1) (Cub.Rapid.fastN v.2) (Cub.Rapid.fastN u) ||
    sizes 2 (Cub.Rapid.fastN v.1) (Cub.Rapid.fastN v.2) (Cub.Rapid.fastN u)) && pass u)

theorem sound (s : State) (e : G) (he : s.η^2 = (e:ℂ))
    (hl : 1 ≤ e.norm.natAbs) (hu : e.norm.natAbs ≤ 2)
    (Q : Point) (m : G) (hd : det s.P Q = 1) (f : Form G)
    (hf : f.map GaussianInt.toComplex = polar s.P Q)
    (hm : dil s.η s.R = add (dil (m:ℂ) s.P) (dil (s.n:ℂ) Q))
    (ht : test f m s.n = true) : False := by
  have h := sizes_true s e hl
  simp only [test,Decimal.value_eq,show ∀ z, Cub.Rapid.fastN z=N z from Cub.Rapid.fastN_eq,
    values s e he Q m hd f hf hm,fourth,pass_true e s.b hu] at ht
  rcases (by unfold N;omega : N e = 1 ∨ N e = 2) with h1 | h2
  · rw [h1] at h
    rw [h] at ht
    simp at ht
  · rw [h2] at h
    rw [h] at ht
    simp at ht

end GKlein.Ed.Finish
