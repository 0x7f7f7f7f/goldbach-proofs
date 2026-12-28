import Conjectures.GaussianBeal.KleinFull.RecoverZ
import Conjectures.GaussianBeal.KleinFull.Angles
import Conjectures.GaussianBeal.KleinFull.Normalize
import Mathlib.Data.Nat.Sqrt

open OAI.NumberTheory.Beal.Edwards
open scoped ComplexConjugate
namespace GKlein.Ed.Scope

private def N (x : G) := x.norm.natAbs

private def score (x : G) := Cub.Rapid.fastN x

private lemma score_eq (x : G) : score x = N x := Cub.Rapid.fastN_eq x

/- Binary interval search, using a coarse upper bound if the finite
   input unexpectedly exceeds the nine-bit search window. -/
private def root (H : ℕ) : ℕ → ℕ → ℕ
  | 0, a => a
  | j+1, a =>
    let t := a+2^j
    if t^60 ≤ H then root H j t else root H j a

private lemma root_ok (H j a x : ℕ) (hx : x^60 ≤ H) (h : x < a+2^j) :
    x ≤ root H j a := by
  induction j generalizing a with
  | zero => rw [pow_zero] at h;exact Nat.le_of_lt_succ h
  | succ j ih =>
    rw [pow_succ] at h
    rw [root]
    split
    · exact ih _ (by omega)
    · rename_i ht
      apply ih
      by_contra! hg
      exact ht ((Nat.pow_le_pow_left hg 60).trans hx)

private def radius (f : Form G) (k : G) : ℕ :=
  let q := Decimal.value f k 1
  let H := (50^30 * max (score q.1 ^ 5) (score q.2 ^ 3)) / 10^18
  if H < 512^60 then root H 9 0 else H

private lemma radius_ok (f : Form G) (k : G) (x : ℕ)
    (h : x^60 * 10^18 ≤ 50^30 * max (N (eval f k 1).1 ^ 5) (N (eval f k 1).2 ^ 3)) :
    x ≤ radius f k := by
  have hx := (Nat.le_div_iff_mul_le (by decide : 0 < 10^18)).mpr h
  unfold radius
  simp only [Decimal.value_eq,score_eq]
  split
  · rename_i ht
    apply root_ok _ _ _ _ hx
    by_contra! hg
    exact ht.not_ge ((Nat.pow_le_pow_left hg 60).trans hx)
  · exact (Nat.le_self_pow (by decide : 60 ≠ 0) x).trans hx

private def row (r : ℕ) : List ℤ :=
  (List.range (2*r+1)).map fun (i : ℕ) => (i:ℤ) - r

private lemma in_row {z : ℤ} {r : ℕ} (h : z.natAbs ≤ r) : z ∈ row r := by
  unfold row
  apply List.mem_map.mpr
  refine ⟨(z+r).toNat,List.mem_range.mpr ?_,?_⟩ <;> omega

private def disk (r : ℕ) : List G :=
  let ls := row r.sqrt
  (ls.flatMap fun x => ls.map fun y => (⟨x,y⟩:G)).filter (fun m => decide (score m ≤ r))

private lemma in_disk {m : G} {r : ℕ} (h : N m ≤ r) : m ∈ disk r := by
  refine List.mem_filter.mpr ⟨?_,decide_eq_true (by rw [score_eq];exact h)⟩
  change m.norm.natAbs ≤ r at h
  rw [GaussianInt.natAbs_norm_eq] at h
  exact List.mem_flatMap.mpr ⟨m.re,in_row (Nat.le_sqrt.mpr ((Nat.le_add_right _ _).trans h)),
    List.mem_map.mpr ⟨m.im,in_row (Nat.le_sqrt.mpr ((Nat.le_add_left _ _).trans h)),rfl⟩⟩

private def ii : G := ⟨0,1⟩
private def dy : G := ⟨1,1⟩
private def rt : G := ⟨2,1⟩
private def lf : G := ⟨1,2⟩

private def cop (n m : G) : Bool :=
  if n=dy ∨ n=2 then decide ((m.re+m.im) % 2 ≠ 0) else
  if n=rt then decide ((2*m.re+m.im) % 5 ≠ 0) else
  if n=lf then decide ((m.re+2*m.im) % 5 ≠ 0) else true

private def Pr (m n : G) : Prop := ∀ d : G, d ∣ m → d ∣ n → N d = 1

private lemma cop_ok {m n : G} (hp : Pr m n) : cop n m = true := by
  unfold cop
  split
  · rename_i h
    have hn : dy ∣ n := by
      rcases h with rfl|rfl
      · exact dvd_refl _
      · exact ⟨⟨1,-1⟩,by decide⟩
    apply decide_eq_true
    intro h
    refine (show N dy ≠ 1 by decide) (hp dy ?_ hn)
    refine ⟨⟨(m.re+m.im)/2,(m.im-m.re)/2⟩,?_⟩
    apply Zsqrtd.ext <;> simp only [dy,Zsqrtd.re_mul,Zsqrtd.im_mul,one_mul,neg_one_mul] <;> omega
  split
  · rename_i hn
    subst n
    apply decide_eq_true
    intro h
    refine (show N rt ≠ 1 by decide) (hp rt ?_ (dvd_refl _))
    refine ⟨⟨(2*m.re+m.im)/5,(2*m.im-m.re)/5⟩,?_⟩
    apply Zsqrtd.ext <;> simp only [rt,Zsqrtd.re_mul,Zsqrtd.im_mul,one_mul,neg_one_mul] <;> omega
  split
  · rename_i hn
    subst n
    apply decide_eq_true
    intro h
    refine (show N lf ≠ 1 by decide) (hp lf ?_ (dvd_refl _))
    refine ⟨⟨(m.re+2*m.im)/5,(m.im-2*m.re)/5⟩,?_⟩
    apply Zsqrtd.ext <;> simp only [lf,Zsqrtd.re_mul,Zsqrtd.im_mul,one_mul,neg_one_mul] <;> omega
  · rfl

/- The choice of origin is free. Recenter the few very skew
   reduced forms before forming the search disk. -/
private def pivot (f : Form G) : G :=
  if radius f 0 < 18 then 0 else
  if f.a0 = ⟨-6,0⟩ ∧ f.a1 = ⟨0,-1⟩ ∧ f.a2 = ⟨-192,0⟩ then ⟨0,5⟩ else
  if f.a0 = ⟨0,-48⟩ ∧ f.a1 = ⟨20,20⟩ ∧ f.a2 = ⟨752,0⟩ then ⟨3,-3⟩ else
  if f.a0 = ⟨-57,0⟩ ∧ f.a1 = ⟨-23,0⟩ ∧ f.a2 = ⟨915,0⟩ then ⟨-4,0⟩ else
  if f.a0 = ⟨0,-1⟩ ∧ f.a1 = ⟨0,0⟩ ∧ f.a2 = ⟨-23,0⟩ then ⟨-3,-3⟩ else
  if f.a0 = ⟨-8,0⟩ ∧ f.a1 = ⟨-4,-4⟩ ∧ f.a2 = ⟨92,-4⟩ then ⟨-4,0⟩ else
  if f.a0 = ⟨-7,0⟩ ∧ f.a1 = ⟨1,0⟩ ∧ f.a2 = ⟨56,0⟩ then ⟨-3,0⟩ else
  if f.a0 = ⟨-36,0⟩ ∧ f.a1 = ⟨0,6⟩ ∧ f.a2 = ⟨-192,0⟩ then ⟨0,2⟩ else
  if f.a0 = ⟨0,-200⟩ ∧ f.a1 = ⟨100,-100⟩ ∧ f.a2 = ⟨-200,0⟩ then ⟨-1,-1⟩ else
  if f.a0 = ⟨0,-56⟩ ∧ f.a1 = ⟨-4,4⟩ ∧ f.a2 = ⟨-224,0⟩ then ⟨-1,-1⟩ else
  if f.a0 = ⟨-81,0⟩ ∧ f.a1 = ⟨27,0⟩ ∧ f.a2 = ⟨351,0⟩ then ⟨-2,0⟩ else
  if f.a0 = ⟨-25,0⟩ ∧ f.a1 = ⟨0,0⟩ ∧ f.a2 = ⟨75,0⟩ then ⟨-2,0⟩ else
  if f.a0 = ⟨-56,-8⟩ ∧ f.a1 = ⟨-30,10⟩ ∧ f.a2 = ⟨92,156⟩ then ⟨1,1⟩ else
  if f.a0 = ⟨0,-9⟩ ∧ f.a1 = ⟨3,3⟩ ∧ f.a2 = ⟨9,0⟩ then ⟨1,-1⟩ else
  if f.a0 = ⟨-9,-63⟩ ∧ f.a1 = ⟨30,-15⟩ ∧ f.a2 = ⟨81,117⟩ then ⟨1,-1⟩ else
  if f.a0 = ⟨-80,-8⟩ ∧ f.a1 = ⟨0,40⟩ ∧ f.a2 = ⟨-4,68⟩ then ⟨1,1⟩ else
  if f.a0 = ⟨-27,-27⟩ ∧ f.a1 = ⟨-18,-9⟩ ∧ f.a2 = ⟨36,0⟩ then ⟨-1,1⟩ else
  if f.a0 = ⟨0,-27⟩ ∧ f.a1 = ⟨9,9⟩ ∧ f.a2 = ⟨9,0⟩ then ⟨1,-1⟩ else
  if f.a0 = ⟨-1,-10⟩ ∧ f.a1 = ⟨4,-5⟩ ∧ f.a2 = ⟨10,17⟩ then ⟨1,-1⟩ else
  if f.a0 = ⟨0,-256⟩ ∧ f.a1 = ⟨32,-32⟩ ∧ f.a2 = ⟨-128,0⟩ then ⟨-1,-1⟩ else
  if f.a0 = ⟨0,-128⟩ ∧ f.a1 = ⟨32,32⟩ ∧ f.a2 = ⟨64,0⟩ then ⟨1,-1⟩ else
  if f.a0 = ⟨-32,0⟩ ∧ f.a1 = ⟨8,8⟩ ∧ f.a2 = ⟨-16,16⟩ then ⟨1,1⟩ else
  if f.a0 = ⟨-32,0⟩ ∧ f.a1 = ⟨8,-8⟩ ∧ f.a2 = ⟨-16,-16⟩ then ⟨1,-1⟩ else
  if f.a0 = ⟨-16,-64⟩ ∧ f.a1 = ⟨-6,-30⟩ ∧ f.a2 = ⟨-44,-44⟩ then ⟨-1,-1⟩ else
  if f.a0 = ⟨0,-3⟩ ∧ f.a1 = ⟨-1,-1⟩ ∧ f.a2 = ⟨11,0⟩ then ⟨1,-1⟩ else
  0


def ms (f : Form G) (n : G) : List G :=
  if n=0 then (disk 1).filter (fun m => decide (N m = 1)) else
  let t := pivot f
  let cuts := [1,ii,-1,-ii].map fun k => (k*n,radius f (k+t))
  ((disk (radius f t)).filter fun u =>
    cop n (u+t*n) && cuts.all (fun c => decide (score (u-c.1) ≤ c.2))).map fun u => u+t*n

private lemma cast (z : G) : (N z : ℝ) = ‖(z:ℂ)‖^2 := by
  rw [N,GaussianInt.natCast_natAbs_norm,GaussianInt.intCast_real_norm,Complex.normSq_eq_norm_sq]

private lemma gram (P Q : Point) : ‖det P Q‖^2 ≤ len P * len Q := by
  have h : len P * len Q =
      ‖det P Q‖^2 + ‖conj P.u*Q.u + conj P.v*Q.v‖^2 := by
    apply Complex.ofReal_injective
    simp only [len,det,Complex.ofReal_mul,Complex.ofReal_add,Complex.sq_norm,
      Complex.normSq_eq_conj_mul_self,map_add,map_sub,map_mul,starRingEnd_self_apply]
    ring
  rw [h]
  exact le_add_of_nonneg_right (sq_nonneg _)

private lemma small (s : State) (e : G) (he : s.η^2=(e:ℂ)) (hu : e.norm.natAbs≤2) :
    len (dil s.η s.R)^2 ≤ 50 := by
  have hp : 0 ≤ len s.R := by unfold len; positivity
  have hs : len (dil s.η s.R) = ‖s.η‖^2 * len s.R := by
    simp only [len,dil,norm_mul,mul_pow,mul_add]
  rw [hs,mul_pow,← norm_pow,he,← cast]
  have h : (N e:ℝ) ≤ 2 := by
    change N e ≤ 2 at hu
    exact_mod_cast hu
  exact (mul_le_mul h (pow_le_pow_left₀ hp s.hr 2) (sq_nonneg _) (by norm_num)).trans
    (by norm_num)

set_option maxHeartbeats 750000 in
private lemma bound (A T : Point) (g z y : G) (hA : len A^2 ≤ 50) (hg : (g:ℂ)=det A T)
    (hz : (z:ℂ)=Z T) (hy : (y:ℂ)=Y T) :
    N g ^ 60 * 10^18 ≤ 50^30 * max (N z ^ 5) (N y ^ 3) := by
  have lp : 0 ≤ len T := by unfold len; positivity
  have h₀ : (N g:ℝ)^2 ≤ 50 * len T^2 := by
    rw [cast,hg]
    apply (pow_le_pow_left₀ (sq_nonneg _) (gram A T) 2).trans
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right hA (sq_nonneg _)
  have h₁ := pow_le_pow_left₀ (sq_nonneg _) h₀ 30
  rw [mul_pow,← pow_mul,← pow_mul] at h₁
  have h₂ := pow_le_pow_left₀ (by positivity) (angleLow T) 2
  rw [mul_pow,← pow_mul,← pow_mul,←hz,←hy,max_pow_of_nonneg (by positivity) (by positivity),
    ←pow_mul ‖(z:ℂ)‖,←pow_mul ‖(y:ℂ)‖,mul_comm 5 (2:ℕ),mul_comm 3 (2:ℕ),
    pow_mul ‖(z:ℂ)‖,pow_mul ‖(y:ℂ)‖,←cast,←cast] at h₂
  have goal : (N g:ℝ)^60 * 10^18 ≤ 50^30 * max ((N z:ℝ)^5) ((N y:ℝ)^3) := by
    refine (mul_le_mul_of_nonneg_right h₁ (by positivity : (0:ℝ) ≤ 10^18)).trans ?_
    rw [mul_assoc,mul_comm (len T ^ _)]
    exact mul_le_mul_of_nonneg_left h₂ (by positivity)
  exact_mod_cast goal

private lemma evaluated {P Q : Point} (hd : det P Q=1) (f : Form G)
    (hf : f.map GaussianInt.toComplex=polar P Q) (p q : G) :
    ((eval f p q).1:ℂ) = Z (add (dil p P) (dil q Q)) ∧
    ((eval f p q).2:ℂ) = Y (add (dil p P) (dil q Q)) := by
  have h := map_eval f p q
  rw [hf,eval_polar,hd,one_pow,mul_one] at h
  exact Prod.mk.inj h

private lemma offset (s : State) (Q : Point) (m : G) (hd : det s.P Q=1) (f : Form G)
    (hf : f.map GaussianInt.toComplex=polar s.P Q)
    (hm : dil s.η s.R=add (dil (m:ℂ) s.P) (dil (s.n:ℂ) Q))
    (hA : len (dil s.η s.R)^2 ≤ 50) (k : G) :
    N (m-k*s.n) ≤ radius f k := by
  obtain ⟨hz,hy⟩ := evaluated hd f hf k 1
  apply radius_ok
  refine bound _ _ _ _ _ hA ?_ hz hy
  rw [hm,map_sub,map_mul,map_one]
  unfold det at hd
  simp only [det,add,dil]
  linear_combination ((k:ℂ)*(s.n:ℂ)-(m:ℂ))*hd

private lemma common {d e a c : G} (hc : d^12 ∣ e^6 * (-c)) (ha : d^20 ∣ e^10 * a)
    (hp : IsCoprime a c) (hl : 1 ≤ e.norm.natAbs) (hu : e.norm.natAbs ≤ 2) :
    N d = 1 := by
  have u := pow_dvd_pow_of_dvd hc 5
  have v := pow_dvd_pow_of_dvd ha 3
  rw [mul_pow,← pow_mul,← pow_mul] at u v
  have hi : IsCoprime (a^3) ((-c)^5) := hp.neg_right.pow
  obtain ⟨i,j,hij⟩ := hi
  have hh : (d^2)^30 ∣ e^30 := by
    rw [← pow_mul]
    change d^60 ∣ e^30
    rw [← mul_one (e^30),← hij,mul_add,mul_left_comm (e^30) i,mul_left_comm (e^30) j]
    exact dvd_add (dvd_mul_of_dvd_right v i) (dvd_mul_of_dvd_right u j)
  obtain ⟨w,hw⟩ := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd
    (by decide : 30 ≠ 0)).mp hh
  have ne : e.norm.natAbs = N d * N d * N w := by
    rw [hw,pow_two,Zsqrtd.norm_mul,Zsqrtd.norm_mul,Int.natAbs_mul,Int.natAbs_mul]
    rfl
  have hb := (Nat.le_of_dvd hl (show N d * N d ∣ e.norm.natAbs from ⟨_,ne⟩)).trans hu
  have h₀ : N d ≠ 0 := by intro h; rw [ne,h,zero_mul,zero_mul] at hl; omega
  have h₁ : N d ≤ 1 := by nlinarith only [hb]
  omega

set_option maxHeartbeats 600000 in
private lemma primitive (s : State) (e : G) (he : s.η^2=(e:ℂ)) (hl : 1 ≤ e.norm.natAbs)
    (hu : e.norm.natAbs≤2) (Q : Point) (m : G) (hd : det s.P Q=1) (f : Form G)
    (hf : f.map GaussianInt.toComplex=polar s.P Q)
    (hm : dil s.η s.R=add (dil (m:ℂ) s.P) (dil (s.n:ℂ) Q)) : Pr m s.n := by
  intro d hp hq
  obtain ⟨p,hp⟩ := hp
  obtain ⟨q,hq⟩ := hq
  have ht : dil s.η s.R = dil d (add (dil p s.P) (dil q Q)) := by
    rw [hm,hp,hq,map_mul,map_mul]
    apply Point.ext <;> simp only [add,dil] <;> ring
  obtain ⟨hz,hy⟩ := evaluated hd f hf p q
  refine common (a:=s.a) (c:=s.c) (e:=e) ?_ ?_ s.hac hl hu
  · refine ⟨(eval f p q).1,?_⟩
    apply GaussianInt.toComplex_injective
    have h := congrArg Z ht
    rw [Z_dil,Z_dil,s.ec,show s.η^12=(s.η^2)^6 by rw [←pow_mul],he] at h
    rw [map_mul,map_pow,map_neg,map_mul,map_pow,hz,h]
  · refine ⟨(eval f p q).2,?_⟩
    apply GaussianInt.toComplex_injective
    have h := congrArg Y ht
    rw [Y_dil,Y_dil,s.ea,show s.η^20=(s.η^2)^10 by rw [←pow_mul],he] at h
    rw [map_mul,map_pow,map_mul,map_pow,hy,h]

theorem mem (s : State) (e : G) (he : s.η^2=(e:ℂ)) (hl : 1 ≤ e.norm.natAbs)
    (hu : e.norm.natAbs≤2) (Q : Point) (m : G) (hd : det s.P Q=1) (f : Form G)
    (hf : f.map GaussianInt.toComplex=polar s.P Q)
    (hm : dil s.η s.R=add (dil (m:ℂ) s.P) (dil (s.n:ℂ) Q)) : m ∈ ms f s.n := by
  have hp := primitive s e he hl hu Q m hd f hf hm
  unfold ms
  split
  · rename_i hz
    have h := hp m (dvd_refl _) (by rw [hz];exact dvd_zero _)
    exact List.mem_filter.mpr ⟨in_disk h.le,decide_eq_true h⟩
  · have hs := offset s Q m hd f hf hm (small s e he hu)
    let t := pivot f
    refine List.mem_map.mpr ⟨m-t*s.n,List.mem_filter.mpr ⟨in_disk (hs t),?_⟩,sub_add_cancel _ _⟩
    rw [Bool.and_eq_true,sub_add_cancel]
    refine ⟨cop_ok hp,List.all_eq_true.mpr ?_⟩
    intro c hc
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hc
    apply decide_eq_true
    rw [score_eq]
    simpa only [add_mul,← sub_add_eq_sub_sub,add_comm (t*s.n) (k*s.n)] using hs (k+t)

end GKlein.Ed.Scope
