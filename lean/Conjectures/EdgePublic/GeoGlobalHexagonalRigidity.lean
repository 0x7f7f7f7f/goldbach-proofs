import Mathlib

namespace HexJ
open Finset
open scoped Classical
section

noncomputable def b : ℝ := Real.sqrt 3/2
noncomputable def w : ℂ := 1/2+Complex.I*(b:ℂ)

lemma bpos : 0 < b := by unfold b;positivity
lemma b_sq : b*b = 3/4 := by
  unfold b
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

lemma wr : w.re = 1/2 := by norm_num [w]
lemma wi : w.im = b := by norm_num [w]

lemma w_sq : w^2 = w-1 := by
  rw [sq]
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,wr,wi,b_sq] <;> ring

lemma w_cube : w^3 = -1 := by
  calc
    _ = w^2*w := by ring
    _ = w^2-w := by conv_lhs => rw [w_sq]
                    ring
    _ = -1 := by rw [w_sq];ring

lemma w_six : w^6 = 1 := by
  rw [show 6=3*2 by decide,pow_mul,w_cube];norm_num

lemma wu : ‖w‖ = 1 := by
  have hh : ‖w‖^2 = 1 := by
    rw [Complex.sq_norm,Complex.normSq_apply,wr,wi,b_sq];norm_num
  nlinarith [norm_nonneg w]

lemma away {z a : ℂ} (hz : ‖z‖=1) (ha : ‖a‖=1)
    (hp : 1 ≤ ‖z-a‖) (hm : 1 ≤ ‖z- -a‖) :
    |z.re*a.re + z.im*a.im| ≤ 1/2 := by
  have ht : 1 ≤ Complex.normSq (z-a) := by rw [← Complex.sq_norm];nlinarith
  have hu : 1 ≤ Complex.normSq (z- -a) := by rw [← Complex.sq_norm];nlinarith
  rw [Complex.normSq_sub,←Complex.sq_norm,←Complex.sq_norm,hz,ha] at ht
  rw [Complex.normSq_sub,←Complex.sq_norm,←Complex.sq_norm,hz,norm_neg,ha] at hu
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.neg_re,Complex.neg_im] at ht hu
  rw [abs_le];constructor <;> linarith

lemma close (z : ℂ) (hz : ‖z‖ = 1) : ∃ j : Fin 6, ‖z-w^j.val‖ < 1 := by
  by_contra! hh
  have h0 := hh 0
  have h1 := hh 1
  have h2 := hh 2
  have h3 := hh 3
  have h4 := hh 4
  have h5 := hh 5
  change 1 ≤ ‖z-w^0‖ at h0
  change 1 ≤ ‖z-w^1‖ at h1
  change 1 ≤ ‖z-w^2‖ at h2
  change 1 ≤ ‖z-w^3‖ at h3
  change 1 ≤ ‖z-w^4‖ at h4
  change 1 ≤ ‖z-w^5‖ at h5
  rw [pow_zero] at h0
  rw [pow_one] at h1
  rw [w_cube] at h3
  rw [show (4:ℕ)=3+1 by decide,pow_add,w_cube,pow_one,neg_one_mul] at h4
  rw [show (5:ℕ)=3+2 by decide,pow_add,w_cube,neg_one_mul] at h5
  have ha := away hz (norm_one : ‖(1:ℂ)‖=1) h0 h3
  have hb := away hz wu h1 h4
  have hc := away hz (by rw [norm_pow,wu,one_pow]) h2 h5
  simp only [w_sq,Complex.sub_re,Complex.sub_im,wr,wi,Complex.one_re,Complex.one_im,
    abs_le] at ha hb hc
  have he : |z.im*b| ≤ 1/2 := by rw [abs_le];constructor <;>linarith
  have hf : |z.re| ≤ 1/2 := by simpa only [mul_one,mul_zero,add_zero,abs_le] using ha
  have hi := pow_le_pow_left₀ (abs_nonneg _) he 2
  have hr := pow_le_pow_left₀ (abs_nonneg _) hf 2
  rw [sq_abs,mul_pow,show b^2=3/4 by rw [sq,b_sq]] at hi
  rw [sq_abs] at hr
  have hn := Complex.sq_norm z
  rw [hz,Complex.normSq_apply] at hn
  nlinarith


end
end HexJ

namespace HexJ
open Finset
open scoped Classical
section

variable {S : Set ℂ} {x c d : ℂ}

def RingAt (S : Set ℂ) (x c : ℂ) := x ∈ S ∧ ∀ i : ℕ, x+c*w^i ∈ S

def Apart (S : Set ℂ) := ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ ‖x-y‖

def Packed (S : Set ℂ) :=
  ∀ x ∈ S, ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ j : Fin 6, x+c*w^j.val ∈ S

lemma extend (hx : x ∈ S) (h : ∀ j : Fin 6, x+c*w^j.val ∈ S) : RingAt S x c := by
  refine ⟨hx,fun i => ?_⟩
  have ht : w^i = w^(i % 6) := by
    conv_lhs => rw [←Nat.mod_add_div i 6,pow_add,pow_mul,w_six,one_pow,mul_one]
  rw [ht]
  exact h ⟨i % 6,Nat.mod_lt _ (by decide)⟩

lemma RingAt.turn (h : RingAt S x c) (j : ℕ) : RingAt S x (c*w^j) := by
  exact ⟨h.1,fun i => by rw [mul_assoc,←pow_add];exact h.2 (j+i)⟩

lemma RingAt.minus (h : RingAt S x c) : RingAt S x (-c) := by
  simpa only [w_cube,mul_neg_one] using h.turn 3

lemma align (hp : Apart S) (hr : Packed S) (hx : x ∈ S)
    (hd : ‖d‖ = 1) (hy : x+d ∈ S) : RingAt S x d := by
  obtain ⟨c,hc,h⟩ := hr x hx
  have hc0 : c ≠ 0 := norm_pos_iff.mp (by rw [hc];norm_num)
  obtain ⟨j,hj⟩ := close (d/c) (by rw [norm_div,hd,hc,div_one])
  have hlt : ‖x+d-(x+c*w^j.val)‖ < 1 := by
    rw [show x+d-(x+c*w^j.val) = c*(d/c-w^j.val) by
      rw [mul_sub,mul_div_cancel₀ _ hc0];ring,norm_mul,hc,one_mul]
    exact hj
  have he : d = c*w^j.val := add_left_cancel
    (show x+d=x+c*w^j.val from by by_contra hh;exact hlt.not_ge (hp _ hy _ (h j) hh))
  rw [he]
  exact (extend hx h).turn j.val

lemma next (hp : Apart S) (hr : Packed S) (h : RingAt S x c) (hc : ‖c‖ = 1) :
    RingAt S (x+c) c := by
  have hx : x+c ∈ S := by simpa using h.2 0
  have ht := align hp hr hx (show ‖-c‖ = 1 by rw [norm_neg,hc]) (by simpa using h.1)
  simpa only [neg_neg] using ht.minus

lemma prev (hp : Apart S) (hr : Packed S) (h : RingAt S x c) (hc : ‖c‖ = 1) :
    RingAt S (x-c) c := by
  simpa only [sub_eq_add_neg,neg_neg] using (next hp hr h.minus (by rw [norm_neg,hc])).minus

lemma line (hp : Apart S) (hr : Packed S) (h : RingAt S x c) (hc : ‖c‖ = 1) (m : ℤ) :
    RingAt S (x+c*m) c := by
  induction m using Int.induction_on with
  | zero => simpa using h
  | succ i ih =>
    convert next hp hr ih hc using 1
    push_cast
    ring
  | pred i ih =>
    convert prev hp hr ih hc using 1
    push_cast
    ring

lemma grid (hp : Apart S) (hr : Packed S) (h : RingAt S x c) (hc : ‖c‖ = 1)
    (m n : ℤ) : x+c*((m:ℂ)+(n:ℂ)*w) ∈ S := by
  have h' : RingAt S (x+c*m) (c*w) := by simpa using (line hp hr h hc m).turn 1
  rw [show x+c*((m:ℂ)+(n:ℂ)*w) = x+c*m+c*w*n by ring]
  exact (line hp hr h' (by rw [norm_mul,hc,wu,one_mul]) n).1


end
end HexJ

namespace HexJ
open Finset
open scoped Classical
section

theorem cover (z : ℂ) : ∃ m n : ℤ, ‖z-((m:ℂ)+(n:ℂ)*w)‖ < 1 := by
  let n := round (z.im / b)
  let m := round (z.re - n/2)
  refine ⟨m,n,?_⟩
  have hr : |z.re - n/2 - m| ≤ 1/2 := abs_sub_round _
  have hi : |z.im - n*b| ≤ 1/2*b := by
    have h := mul_le_mul_of_nonneg_right (abs_sub_round (z.im / b)) bpos.le
    rw [←abs_of_pos bpos,←abs_mul,abs_of_pos bpos,sub_mul,div_mul_cancel₀ _ bpos.ne'] at h
    exact h
  have h1 := pow_le_pow_left₀ (abs_nonneg _) hr 2
  have h2 := pow_le_pow_left₀ (abs_nonneg _) hi 2
  rw [sq_abs] at h1
  rw [sq_abs,mul_pow,show b^2=3/4 by rw [sq,b_sq]] at h2
  have hv : ‖z-((m:ℂ)+(n:ℂ)*w)‖^2 < 1 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp only [Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,
      Complex.mul_re,Complex.mul_im,Complex.intCast_re,Complex.intCast_im,wr,wi]
    nlinarith only [h1,h2]
  nlinarith only [hv,sq_nonneg (‖z-((m:ℂ)+(n:ℂ)*w)‖-1)]

theorem rigidity (S : Set ℂ) (hs : S.Nonempty) (hp : Apart S) (hr : Packed S) :
    ∃ p c : ℂ, ‖c‖ = 1 ∧ ∀ z : ℂ, (z ∈ S ↔
      ∃ m : ℤ × ℤ, z = p+c*((m.1:ℂ)+(m.2:ℂ)*w)) := by
  obtain ⟨p,hp'⟩ := hs
  obtain ⟨c,hc,h⟩ := hr p hp'
  have hc0 : c ≠ 0 := norm_pos_iff.mp (by rw [hc];norm_num)
  have hg := grid hp hr (extend hp' h) hc
  refine ⟨p,c,hc,fun z => ⟨fun hz => ?_,?_⟩⟩
  · obtain ⟨m,n,he⟩ := cover ((z-p)/c)
    refine ⟨(m,n),?_⟩
    dsimp
    by_contra hn
    apply he.not_ge
    have ht := hp _ hz _ (hg m n) hn
    rw [show z-(p+c*((m:ℂ)+(n:ℂ)*w)) = c*((z-p)/c-((m:ℂ)+(n:ℂ)*w)) by
      rw [mul_sub,mul_div_cancel₀ _ hc0];ring,norm_mul,hc,one_mul] at ht
    exact ht
  rintro ⟨m,rfl⟩
  exact hg m.1 m.2


end
end HexJ

theorem Conjectures.EdgePublic.GeoGlobalHexagonalRigidity : (by
  classical
  exact (let K := fun a : ℝ => ∫ t in Set.Ioi (0:ℝ), Real.exp (-a*Real.cosh t)
let b := Real.sqrt 3/2
let ω := (1:ℂ)/2+Complex.I*(b:ℂ)
let L := fun z : ℤ × ℤ => (z.1:ℂ)+(z.2:ℂ)*ω

∀ S : Set ℂ, S.Nonempty →
 (∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ ‖x-y‖) →
 (∀ x ∈ S, ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ j : Fin 6, x+c*ω^j.val ∈ S) →
 ∃ p c : ℂ, ‖c‖ = 1 ∧ ∀ z : ℂ, (z ∈ S ↔ ∃ m, z = p+c*L m))) := by
  classical
  intro _K b ω L S hS hd hc
  exact HexJ.rigidity S hS hd hc
