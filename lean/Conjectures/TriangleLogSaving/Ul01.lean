import Mathlib

open Set
namespace Ul
abbrev Edge := ℕ × ℕ
abbrev Node := Edge × Bool
abbrev Trip := ℕ × ℕ × ℕ
abbrev Mat := ℕ → ℕ → ℂ
def flip (x : Node) : Node := (x.1, !x.2)
def shape (S : Finset ℕ) (H : Mat) :=
 (∀ i ∈ S, H i i = 0) ∧ ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
  H j i = star (H i j) ∧ ‖H i j‖ = 1
noncomputable def val (H : Mat) (i j l : ℕ) := (H i j * H j l * H l i).re
def path (G : Node → Node → Prop) (m : ℕ) (x y : Node) :=
 ∃ f : ℕ → Node, f 0 = x ∧ f m = y ∧ ∀ i < m, G (f i) (f (i+1))
def edge (E : Finset Edge) (i j : ℕ) := (i,j) ∈ E ∨ (j,i) ∈ E
def dir (E : Finset Edge) (i j : ℕ) := if (i,j) ∈ E then (i,j) else (j,i)
def step (E : Finset Edge) (P : Finset Trip) (x y : Node) := ∃ t ∈ P,
 let u := t.1
 let v := t.2.1
 let w := t.2.2
 x.1 = dir E u v ∧ y.1 = dir E v w ∧
 y.2 = if ((u,v) ∈ E ↔ (v,w) ∈ E) then !x.2 else x.2
def G (E : Finset Edge) (P : Finset Trip) (x y : Node) := step E P x y ∨ step E P y x
def near (R : Node → Node → Prop) (A : Finset Edge) (t : ℕ) (x y : Node) :=
 x.1 ∈ A ∧ y.1 ∈ A ∧ x ≠ y ∧ ∃ m : ℕ, m ≤ t ∧ path R m x y
def clash (R : Node → Node → Prop) (A : Finset Edge) (t : ℕ) :=
 ∃ e ∈ A, ∃ k : ℕ, path (near R A t) k (e,true) (e,false)
def fits (V : Finset ℕ) (A : Finset Edge) (P : Finset Trip) (a x : ℝ) :=
 0 ≤ x ∧ ∃ H, shape (insert 0 V) H ∧
 (∀ e ∈ A, |val H 0 e.1 e.2 - a| ≤ x) ∧
 (∀ t ∈ P, |val H t.1 t.2.1 t.2.2| ≤ x ∧ |val H 0 t.1 t.2.2| ≤ x)
def okE (V : Finset ℕ) (E : Finset Edge) :=
 ∀ e ∈ E, e.1 ∈ V ∧ e.2 ∈ V ∧ e.1 ≠ e.2 ∧ (e.2,e.1) ∉ E
def okP (E : Finset Edge) (P : Finset Trip) :=
 ∀ t ∈ P, t.1 < t.2.2 ∧ edge E t.1 t.2.1 ∧ edge E t.2.1 t.2.2 ∧ ¬edge E t.1 t.2.2
def okU (P : Finset Trip) := ∀ t ∈ P, ∀ r ∈ P, t.1=r.1 → t.2.2=r.2.2 → t=r
end Ul

open Set
namespace Ul

theorem step_flip {E : Finset Edge} {P : Finset Trip} {x y : Node}
    (h : step E P x y) : step E P (flip x) (flip y) := by
  obtain ⟨⟨u,v,w⟩,ht,hu,hv,hw⟩ := h
  refine ⟨(u,v,w),ht,hu,hv,?_⟩
  dsimp [flip] at hw ⊢
  split at hw <;> simp_all

theorem Gflip (E : Finset Edge) (P : Finset Trip) :
    ∀ x y, G E P x y → G E P (flip x) (flip y) :=
  fun _ _ h => Or.imp step_flip step_flip h

theorem zero_safe (R : Node → Node → Prop) (A : Finset Edge) : ¬clash R A 0 := by
  rintro ⟨e,_,k,f,hf,hk,h⟩
  by_cases h0 : k = 0
  · subst k
    simp [hf] at hk
  obtain ⟨_,_,hne,m,hm,g,hg,hg',_⟩ := h 0 (by omega)
  have : m = 0 := by omega
  subst m
  exact hne (hg.symm.trans hg')

theorem path_bound {R : Node → Node → Prop} {g : Node → ℝ} {d : ℝ}
    (hl : ∀ x y, R x y → |g x - g y| ≤ 2*d)
    {m : ℕ} {x y : Node} (h : path R m x y) :
    |g x - g y| ≤ 2 * ((m:ℝ)*d) := by
  obtain ⟨f,rfl,rfl,hf⟩ := h
  induction m with
  | zero => simp
  | succ m ih =>
    have hi := ih (fun i hi => hf i (by omega))
    have hs := hl _ _ (hf m (by omega))
    rw [Nat.cast_succ]
    apply (abs_sub_le (g (f 0)) (g (f m)) (g (f (m+1)))).trans
    linarith

theorem no_clash {R : Node → Node → Prop} {A : Finset Edge}
    {d b : ℝ} (hd : 0 ≤ d) (f : Node → ℝ)
    (hf : ∀ x, f (flip x) = -f x)
    (hb : ∀ e ∈ A, b ≤ |f (e,true)|)
    (hl : ∀ x y, R x y → |f x - f y| ≤ 2*d)
    {L : ℕ} (hL : (L:ℝ)*d < b) : ¬clash R A L := by
  have hbn : 0 < b := lt_of_le_of_lt (by positivity) hL
  have hab (x : Node) (hx : x.1 ∈ A) : b ≤ |f x| := by
    rcases x with ⟨e,_|_⟩
    · change b ≤ |f (flip (e,true))|
      rw [hf,abs_neg]
      exact hb e hx
    · exact hb e hx
  have hs (x y : Node) (h : near R A L x y) : (0 < f x ↔ 0 < f y) := by
    obtain ⟨hx,hy,_,m,hm,hp⟩ := h
    have he := abs_le.mp (path_bound hl hp)
    have hm' := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm : (m:ℝ) ≤ L) hd
    have h1 := le_abs.mp (hab x hx)
    have h2 := le_abs.mp (hab y hy)
    rcases h1 with h1|h1 <;> rcases h2 with h2|h2 <;> constructor <;> intro <;> linarith
  rintro ⟨e,he,k,p,hp,hpk,h⟩
  have hpath (m : ℕ) (hm : m ≤ k) : 0 < f (p 0) ↔ 0 < f (p m) := by
    induction m with
    | zero => rfl
    | succ m ih => exact (ih (by omega)).trans (hs _ _ (h m hm))
  have hv := hpath k le_rfl
  rw [hp,hpk,show (e,false) = flip (e,true) from rfl,hf] at hv
  rcases le_abs.mp (hb e he) with h'|h'
  · linarith [hv.mp (by linarith)]
  · linarith [hv.mpr (by linarith)]
end Ul

open Set
namespace Ul

def root (a : ℝ) (L : ℕ) (x : ℝ) : Prop :=
  0 < x ∧ x ≤ a/2 ∧ L * Real.arcsin x = Real.arcsin (a-x)

theorem root_exists (a : ℝ) (ha : 0 < a) (L : ℕ) (hL : 1 ≤ L) :
    ∃ x, root a L x := by
  let g := fun t : ℝ => (L:ℝ) * Real.arcsin t - Real.arcsin (a-t)
  have hg : Continuous g := by unfold g; fun_prop
  have h0 : g 0 < 0 := by simpa [g] using Real.arcsin_pos.mpr ha
  have h1 : 0 ≤ g (a/2) := by
    unfold g
    rw [show a-a/2 = a/2 by ring]
    exact sub_nonneg.mpr (le_mul_of_one_le_left (Real.arcsin_nonneg.mpr (by positivity))
       (by exact_mod_cast hL))
  obtain ⟨x,hx,hgx⟩ := intermediate_value_Icc (show 0 ≤ a/2 by positivity) hg.continuousOn
    (show (0:ℝ) ∈ Icc (g 0) (g (a/2)) from ⟨h0.le,h1⟩)
  refine ⟨x, lt_of_le_of_ne hx.1 ?_,hx.2, sub_eq_zero.mp hgx⟩
  intro h
  rw [← h] at hgx
  exact h0.ne hgx

theorem below_root {a : ℝ} {L : ℕ} {x y : ℝ} (ha : a ≤ 1/2) (hx : root a L x)
    (hy : 0 ≤ y) (hyx : y < x) : L * Real.arcsin y < Real.arcsin (a-y) := by
  calc
    _ ≤ L * Real.arcsin x := mul_le_mul_of_nonneg_left (Real.arcsin_le_arcsin hyx.le)
      (by positivity)
    _ = Real.arcsin (a-x) := hx.2.2
    _ < _ := Real.arcsin_lt_arcsin (by linarith [hx.2.1]) (by linarith) (by linarith)

theorem root_unique {a : ℝ} {L : ℕ} (ha : a ≤ 1/2) {x y : ℝ} (hx : root a L x)
    (hy : root a L y) : y = x := by
  rcases lt_trichotomy x y with h|h|h
  · exact False.elim ((below_root ha hy hx.1.le h).ne hx.2.2)
  · exact h.symm
  · exact False.elim ((below_root ha hx hy.1.le h).ne hy.2.2)
end Ul

open Set
namespace Ul

noncomputable def gauge (H : Mat) (i j : ℕ) := H 0 i * H i j * H j 0

theorem gauge_props {V : Finset ℕ} {H : Mat} (hV : 0 ∉ V)
    (hs : shape (insert 0 V) H) {i j : ℕ} (hi : i ∈ V) (hj : j ∈ V) (hn : i ≠ j) :
    ‖gauge H i j‖ = 1 ∧ gauge H j i = star (gauge H i j) := by
  have h0 : 0 ∈ insert 0 V := by simp
  have hi' : i ∈ insert 0 V := Finset.mem_insert_of_mem hi
  have hj' : j ∈ insert 0 V := Finset.mem_insert_of_mem hj
  obtain ⟨hi0,hi1⟩ := hs.2 0 h0 i hi' (by rintro rfl; contradiction)
  obtain ⟨hj0,hj1⟩ := hs.2 0 h0 j hj' (by rintro rfl; contradiction)
  obtain ⟨hji,hij⟩ := hs.2 i hi' j hj' hn
  unfold gauge
  constructor
  · simp [hij,hi1,hj0,hj1]
  · rw [hi0,hj0,hji,star_mul,star_mul,star_star]
    ring

theorem gauge_prod {V : Finset ℕ} {H : Mat} (hV : 0 ∉ V)
    (hs : shape (insert 0 V) H) {i j k : ℕ} (hi : i ∈ V) (hj : j ∈ V) (hk : k ∈ V)
    (hik : i ≠ k) :
    gauge H i j * gauge H j k * star (gauge H i k) = H i j * H j k * H k i := by
  have close (t : ℕ) (ht : t ∈ V) : H 0 t * H t 0 = 1 := by
    obtain ⟨he,hn⟩ := hs.2 0 (by simp) t (Finset.mem_insert_of_mem ht) (by rintro rfl; contradiction)
    rw [he, Complex.star_def, Complex.mul_conj',hn]
    simp
  rw [← (gauge_props hV hs hi hk hik).2]
  unfold gauge
  calc
    _ = (H 0 i * H i 0) * (H 0 j * H j 0) * (H 0 k * H k 0) * (H i j * H j k * H k i) := by ring
    _ = _ := by rw [close i hi, close j hj, close k hk]; simp

theorem edge_props {V : Finset ℕ} {E : Finset Edge} (he : okE V E)
    {i j : ℕ} (h : edge E i j) : i ∈ V ∧ j ∈ V ∧ i ≠ j := by
  rcases h with h|h
  · exact ⟨(he _ h).1,(he _ h).2.1,(he _ h).2.2.1⟩
  · exact ⟨(he _ h).2.1,(he _ h).1,Ne.symm (he _ h).2.2.1⟩

noncomputable def signVal (p : ℂ → ℝ) (H : Mat) (u : Node) :=
  if u.2 then p (gauge H u.1.1 u.1.2) else -p (gauge H u.1.1 u.1.2)

theorem sign_flip (p : ℂ → ℝ) (H : Mat) (u : Node) :
    signVal p H (flip u) = -signVal p H u := by
  rcases u with ⟨e,_|_⟩ <;> simp [signVal,flip]

theorem sign_lift {p : ℂ → ℝ} (hp : ∀ z, p (star z) = -p z)
    {V : Finset ℕ} {H : Mat} {E : Finset Edge} (hV : 0 ∉ V)
    (hs : shape (insert 0 V) H) (he : okE V E)
    {i j : ℕ} (h : edge E i j) :
    p (gauge H (dir E i j).1 (dir E i j).2) =
      if (i,j) ∈ E then p (gauge H i j) else -p (gauge H i j) := by
  obtain ⟨hi,hj,hn⟩ := edge_props he h
  by_cases h' : (i,j) ∈ E
  · simp [dir,h']
  · simp only [dir, ite_eq_right h', (gauge_props hV hs hi hj hn).2, hp]
end Ul

namespace Ul
open Real

noncomputable def phase (z : ℂ) : ℝ := Real.arcsin (2*z.re*z.im)/2

theorem phase_star (z : ℂ) : phase (star z) = -phase z := by
  simp [phase, Real.arcsin_neg, neg_div]

private theorem uang_sq (z : ℂ) (hz : ‖z‖ = 1) :
    z.re^2 + z.im^2 = 1 := by
  have h := Complex.sq_norm z
  rw [hz, Complex.normSq_apply] at h
  nlinarith

private theorem uang_phase (z : ℂ) :
    2*phase z = Real.arcsin (z^2).im := by
  rw [phase, sq, Complex.mul_im, show z.re*z.im + z.im*z.re = 2*z.re*z.im by ring]
  ring

private theorem uang_cos (z : ℂ) (hz : ‖z‖ = 1) :
    Real.cos (2*phase z) = |(z^2).re| := by
  have h := uang_sq (z^2) (by simp [norm_pow, hz])
  rw [uang_phase, Real.cos_arcsin, show 1 - (z^2).im^2 = (z^2).re^2 by linarith,
    Real.sqrt_sq_eq_abs]

private theorem uang_sin (z : ℂ) (hz : ‖z‖ = 1) :
    Real.sin (2*phase z) = (z^2).im := by
  have h := Complex.abs_im_le_norm (z^2)
  rw [norm_pow, hz, one_pow, abs_le] at h
  rw [uang_phase, Real.sin_arcsin h.1 h.2]

private theorem uang_cos2 (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    Real.cos (2*Real.arcsin x) = 1 - 2*x^2 := by
  have h := Real.sin_sq_add_cos_sq (Real.arcsin x)
  rw [Real.sin_arcsin (by linarith) h1] at h
  rw [Real.cos_two_mul]
  linarith

private theorem uang_mem (x : ℝ) (hx : 0 ≤ x) :
    2*Real.arcsin x ∈ Set.Icc 0 Real.pi := by
  exact ⟨mul_nonneg (by norm_num) (Real.arcsin_nonneg.mpr hx),
    by linarith [Real.arcsin_le_pi_div_two x]⟩

private theorem uang_bnd (z : ℂ) : |2*phase z| ≤ Real.pi/2 := by
  rw [uang_phase, abs_le]
  exact ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩

theorem phase_anchor (z : ℂ) (hz : ‖z‖ = 1) (a x : ℝ) (ha : 0 < a)
    (ha' : a ≤ 1/2) (hx : 0 ≤ x) (hx' : x ≤ a/2) (h : |z.re-a| ≤ x) :
    Real.arcsin (a-x) ≤ |phase z| := by
  have h0 : 0 ≤ a-x := by linarith
  have h1 : a-x ≤ 1 := by linarith
  obtain ⟨hl,hu⟩ := abs_le.mp h
  have hlo : (a-x)^2 ≤ z.re^2 := by
    exact pow_le_pow_left₀ h0 (by linarith) 2
  have hhi : z.re^2 ≤ (3/4:ℝ)^2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have ha2 : (a-x)^2 ≤ (1/2:ℝ)^2 := pow_le_pow_left₀ h0 (by linarith) 2
  have hbound : |2*phase z| ∈ Set.Icc 0 Real.pi :=
    ⟨abs_nonneg _, by linarith [uang_bnd z, Real.pi_pos]⟩
  have hc : Real.cos |2*phase z| ≤ Real.cos (2*Real.arcsin (a-x)) := by
    rw [Real.cos_abs, uang_cos z hz, uang_cos2 _ h0 h1, sq z, Complex.mul_re, abs_le]
    have hu' := uang_sq z hz
    constructor <;> nlinarith
  have hle := (Real.strictAntiOn_cos.le_iff_ge hbound (uang_mem _ h0)).mp hc
  rw [abs_mul, abs_of_pos (show (0:ℝ) < 2 by norm_num)] at hle
  linarith

private theorem uang_pair (z w : ℂ) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) (h : |(z*w).im| ≤ x) :
    |phase z + phase w| ≤ Real.arcsin x := by
  have h2 : (z*w).im^2 ≤ x^2 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) h 2
  have hwz := uang_sq (z*w) (by rw [norm_mul, hz, hw, one_mul])
  have hbound : |2*(phase z + phase w)| ∈ Set.Icc 0 Real.pi := by
    refine ⟨abs_nonneg _, ?_⟩
    rw [mul_add]
    exact (abs_add_le _ _).trans (by linarith [uang_bnd z, uang_bnd w])
  have hc : Real.cos (2*Real.arcsin x) ≤ Real.cos |2*(phase z + phase w)| := by
    rw [uang_cos2 _ hx hx', Real.cos_abs, mul_add, Real.cos_add,
      uang_cos z hz, uang_cos w hw, uang_sin z hz, uang_sin w hw]
    calc
      1 - 2*x^2 ≤ ((z*w)^2).re := by
        rw [sq (z*w), Complex.mul_re]
        nlinarith
      _ ≤ _ := by
        rw [mul_pow, Complex.mul_re, ← abs_mul]
        linarith [le_abs_self ((z^2).re*(w^2).re)]
  have hle := (Real.strictAntiOn_cos.le_iff_ge (uang_mem _ hx) hbound).mp hc
  rw [abs_mul, abs_of_pos (show (0:ℝ) < 2 by norm_num)] at hle
  linarith

theorem phase_step (z w u : ℂ) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (hu : ‖u‖ = 1)
    (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1/4)
    (h : |(z*w*star u).re| ≤ x) (h' : |u.re| ≤ x) :
    |phase z + phase w| ≤ 2*Real.arcsin x := by
  let v := Complex.I * u * star w
  have hv : ‖v‖ = 1 := by simp [v, hu, hw]
  have h1 : x ≤ 1 := by linarith
  have hzw : |(z * star v).im| ≤ x := by
    have he : z * star v = -Complex.I * (z*w*star u) := by
      simp only [v, star_mul, star_star, show star Complex.I = -Complex.I by simp]
      ring
    rw [he]
    rw [neg_mul, Complex.neg_im, Complex.I_mul_im, abs_neg]
    exact h
  have hwu : |(v*w).im| ≤ x := by
    have he : v*w = Complex.I * u := by
      dsimp only [v]
      rw [mul_assoc (Complex.I * u), Complex.star_def, Complex.conj_mul', hw]
      simp
    rw [he]
    simpa using h'
  have hleft := uang_pair z (star v) hz (by simpa using hv) x hx h1 hzw
  have hright := uang_pair v w hv hw x hx h1 hwu
  rw [phase_star] at hleft
  calc
    |phase z + phase w| = |(phase z + -phase v) + (phase v + phase w)| := by ring_nf
    _ ≤ _ := (abs_add_le _ _).trans (by linarith)

end Ul

open Set
namespace Ul

theorem lower (V : Finset ℕ) (E A : Finset Edge) (P : Finset Trip)
    (hV : 0 ∉ V) (hA : A ⊆ E) (hE : okE V E) (hP : okP E P)
    (a x : ℝ) (ha : 0 < a) (ha' : a ≤ 1/2) (hx' : x ≤ a/2)
    (hfit : fits V A P a x) (L : ℕ) (hL : (L:ℝ)*Real.arcsin x < Real.arcsin (a-x)) :
    ¬clash (G E P) A L := by
  obtain ⟨hx,H,hs,hanc,htrip⟩ := hfit
  have hstep (s t : Node) (hst : step E P s t) :
      |signVal phase H s - signVal phase H t| ≤ 2*Real.arcsin x := by
    obtain ⟨⟨i,j,k⟩,ht,h1,h2,h3⟩ := hst
    obtain ⟨hik,hij,hjk,_⟩ := hP _ ht
    dsimp at h1 h2 h3 hik hij hjk
    obtain ⟨hi,hj,hn⟩ := edge_props hE hij
    obtain ⟨_,hk,hn'⟩ := edge_props hE hjk
    have he := phase_step (gauge H i j) (gauge H j k) (gauge H i k)
      (gauge_props hV hs hi hj hn).1 (gauge_props hV hs hj hk hn').1
      (gauge_props hV hs hi hk hik.ne).1 x hx (by linarith)
      (by rw [gauge_prod hV hs hi hj hk hik.ne]; exact (htrip _ ht).1) (htrip _ ht).2
    unfold signVal
    rw [h1,h2,h3,sign_lift phase_star hV hs hE hij,sign_lift phase_star hV hs hE hjk]
    have he' : |-(phase (gauge H i j) + phase (gauge H j k))| ≤ 2*Real.arcsin x := by
      rw [abs_neg]; exact he
    rw [neg_add_rev] at he'
    cases hb : s.2 <;> by_cases h : (i,j) ∈ E <;> by_cases h' : (j,k) ∈ E <;>
      simp [h, h', sub_eq_add_neg] <;> first | exact he | (rw [add_comm]; exact he')
  refine no_clash (Real.arcsin_nonneg.mpr hx) (signVal phase H) (sign_flip _ _) ?_ ?_ hL
  · intro e he
    obtain ⟨hi,hj,hn,_⟩ := hE e (hA he)
    exact phase_anchor _ (gauge_props hV hs hi hj hn).1 a x ha ha' hx hx' (hanc _ he)
  · intro u v huv
    rcases huv with h|h
    · exact hstep u v h
    · rw [abs_sub_comm]
      exact hstep v u h
end Ul

open Set
namespace Ul

private theorem ueFlip (x : Node) : flip (flip x) = x := by simp [flip]

private theorem ueRefl (R : Node → Node → Prop) (x : Node) : path R 0 x x :=
  ⟨fun _ => x, rfl, rfl, by simp⟩

private theorem ueSnoc {R : Node → Node → Prop} {k : ℕ} {x y z : Node}
    (h : path R k x y) (e : R y z) : path R (k+1) x z := by
  obtain ⟨f,h₀,hk,hs⟩ := h
  refine ⟨fun i => if i ≤ k then f i else z, by simpa, by simp, ?_⟩
  intro i hi
  by_cases hil : i < k
  · simp only [ite_eq_left hil.le, ite_eq_left (show i+1 ≤ k by omega)]
    exact hs i hil
  · obtain rfl : i = k := by omega
    simpa [hk] using e

private theorem ueRev {R : Node → Node → Prop} (hs : ∀ x y, R x y → R y x)
    {k : ℕ} {x y : Node} (h : path R k x y) : path R k y x := by
  obtain ⟨f,h₀,hk,he⟩ := h
  refine ⟨fun i => f (k-i), by simpa, by simpa, ?_⟩
  intro i hi
  have hu := hs _ _ (he (k-(i+1)) (by omega))
  rwa [show k-(i+1)+1 = k-i by omega] at hu

private theorem uePathFlip {R : Node → Node → Prop}
    (hf : ∀ x y, R x y → R (flip x) (flip y))
    {k : ℕ} {x y : Node} (h : path R k x y) : path R k (flip x) (flip y) := by
  obtain ⟨f,h₀,hk,he⟩ := h
  exact ⟨fun i => flip (f i), congrArg flip h₀, congrArg flip hk, fun i hi => hf _ _ (he i hi)⟩

private def ueClass (R : Node → Node → Prop) (A : Finset Edge) (d b : ℝ) (x : Node) : Set Node :=
  {z | ∃ t : ℕ, (t:ℝ)*d < b ∧ ∃ k : ℕ, path (near R A t) k z x}

private theorem ueSub {R : Node → Node → Prop} {A : Finset Edge} {d b : ℝ}
    {x y : Node} (hx : x.1 ∈ A) (hy : y.1 ∈ A) {m : ℕ} (hm : (m:ℝ)*d < b)
    (hp : path R m x y) : ueClass R A d b x ⊆ ueClass R A d b y := by
  by_cases hxy : x = y
  · rw [hxy]
  rintro z ⟨t,ht,k,f,h₀,hk,he⟩
  have hmax : ((max t m : ℕ):ℝ)*d < b := by rcases max_choice t m with h|h <;> simpa [h]
  refine ⟨max t m,hmax,k+1,ueSnoc ?_ ⟨hx,hy,hxy,m,le_max_right _ _,hp⟩⟩
  refine ⟨f,h₀,hk,?_⟩
  intro i hi
  obtain ⟨h₁,h₂,h₃,j,hj,hp'⟩ := he i hi
  exact ⟨h₁,h₂,h₃,j,hj.trans (le_max_left _ _),hp'⟩

private theorem uePositive (R : Node → Node → Prop) (A : Finset Edge)
    (hs : ∀ x y, R x y → R y x) (hf : ∀ x y, R x y → R (flip x) (flip y))
    (d b : ℝ) (hb : 0 < b) (hn : ∀ t : ℕ, (t:ℝ)*d < b → ¬clash R A t) :
    ∃ p : Node → Prop,
      (∀ e ∈ A, (p (e,true) ∧ ¬p (e,false)) ∨ (p (e,false) ∧ ¬p (e,true))) ∧
      (∀ x y : Node, x.1 ∈ A → y.1 ∈ A → ∀ m : ℕ, (m:ℝ)*d < b → path R m x y → p x → p y) := by
  let C := ueClass R A d b
  refine ⟨fun x => WellOrderingRel (C x) (C (flip x)),?_,?_⟩
  · intro e he
    have heq : C (e,true) ≠ C (e,false) := by
      intro h
      have hx : (e,true) ∈ C (e,true) := ⟨0,by simpa,0,ueRefl _ _⟩
      rw [h] at hx
      obtain ⟨t,ht,hk⟩ := hx
      exact hn t ht ⟨e,he,hk⟩
    rcases trichotomous (r := WellOrderingRel) (C (e,true)) (C (e,false)) with h|h|h
    · exact .inl ⟨h,asymm h⟩
    · exact False.elim (heq h)
    · exact .inr ⟨h,asymm h⟩
  · have hEq (x y : Node) (hx : x.1 ∈ A) (hy : y.1 ∈ A)
        (m : ℕ) (hm : (m:ℝ)*d < b) (hp : path R m x y) : C x = C y :=
      Set.Subset.antisymm (ueSub hx hy hm hp) (ueSub hy hx hm (ueRev hs hp))
    intro x y hx hy m hm hp h
    rw [← hEq x y hx hy m hm hp, ← hEq (flip x) (flip y) hx hy m hm (uePathFlip hf hp)]
    exact h

private theorem ueCone (R : Node → Node → Prop) (A : Finset Edge)
    (d b : ℝ) (hd : 0 ≤ d) (hb : 0 < b) (p : Node → Prop)
    (hc : ∀ x y : Node, x.1 ∈ A → y.1 ∈ A → ∀ m : ℕ, (m:ℝ)*d < b → path R m x y → p x → p y) :
    ∃ g : Node → ℝ,
      (∀ x : Node, x.1 ∈ A → p x → g x = b) ∧
      (∀ x : Node, x.1 ∈ A → ¬p x → g x = -b) ∧
      (∀ x y, R x y → g x ≤ g y + 2*d) := by
  let S (x : Node) : Set ℝ := {r | r = -b ∨
    ∃ a : Node, a.1 ∈ A ∧ p a ∧ ∃ m : ℕ, path R m a x ∧ r = b - 2 * ((m:ℝ)*d)}
  let g (x : Node) := sSup (S x)
  have hmin (x : Node) : -b ∈ S x := .inl rfl
  have hne (x : Node) : (S x).Nonempty := ⟨_,hmin x⟩
  have hbd (x : Node) : ∀ r ∈ S x, r ≤ b := by
    rintro _ (rfl | ⟨a,ha,pa,m,hp,rfl⟩)
    · linarith
    · exact sub_le_self _ (by positivity)
  have hle (x : Node) (r : ℝ) (hr : r ∈ S x) : r ≤ g x :=
    le_csSup (show BddAbove (S x) from ⟨b,hbd x⟩) hr
  refine ⟨g,?_,?_,?_⟩
  · intro x hx hpx
    exact le_antisymm (csSup_le (hne x) (hbd x))
      (hle x _ (.inr ⟨x,hx,hpx,0,ueRefl _ _,by simp⟩))
  · intro x hx hpx
    refine le_antisymm (csSup_le (hne x) ?_) (hle x _ (hmin x))
    rintro _ (rfl | ⟨a,ha,pa,m,hp,rfl⟩)
    · exact le_rfl
    · have hma : b ≤ (m:ℝ)*d := le_of_not_gt fun h => hpx (hc a x ha hx m h hp pa)
      linarith
  · intro x y hxy
    apply csSup_le (hne x)
    rintro _ (rfl | ⟨a,ha,pa,m,hp,rfl⟩)
    · linarith [hle y _ (hmin y)]
    · have hh := hle y (b-2*(((m+1:ℕ):ℝ)*d)) (.inr ⟨a,ha,pa,m+1,ueSnoc hp hxy,rfl⟩)
      push_cast at hh
      linarith

theorem extend (R : Node → Node → Prop) (A : Finset Edge)
    (hs : ∀ x y, R x y → R y x) (hf : ∀ x y, R x y → R (flip x) (flip y))
    (d b : ℝ) (hd : 0 ≤ d) (hb : 0 < b)
    (hn : ∀ t : ℕ, (t:ℝ)*d < b → ¬clash R A t) :
    ∃ f : Node → ℝ, (∀ x, f (flip x) = -f x) ∧
      (∀ e ∈ A, |f (e,true)| = b) ∧ (∀ x y, R x y → |f x - f y| ≤ 2*d) := by
  obtain ⟨p,hp,hc⟩ := uePositive R A hs hf d b hb hn
  obtain ⟨g,hplus,hminus,hg⟩ := ueCone R A d b hd hb p hc
  refine ⟨fun x => (g x - g (flip x))/2,?_,?_,?_⟩
  · intro x
    simp only [ueFlip]
    ring
  · intro e he
    change |(g (e,true) - g (e,false))/2| = b
    rcases hp e he with ⟨ht,hf'⟩|⟨hf',ht⟩
    · rw [hplus _ he ht, hminus _ he hf', show (b - -b)/2 = b by ring, abs_of_pos hb]
    · rw [hminus _ he ht, hplus _ he hf', show (-b - b)/2 = -b by ring, abs_neg, abs_of_pos hb]
  · intro x y hxy
    have hyx := hs x y hxy
    apply abs_le.mpr
    constructor
    · linarith [hg y x hyx, hg _ _ (hf x y hxy)]
    · linarith [hg x y hxy, hg _ _ (hf y x hyx)]

end Ul

open Set
namespace Ul
noncomputable section
open scoped Classical

private def urot (p : ℝ) : ℂ := ⟨Real.sin p, Real.cos p⟩
private def ufan (p : ℝ) : ℂ := if 0 ≤ Real.sin p then urot p else -urot p
private theorem urot_norm (p : ℝ) : ‖urot p‖ = 1 := by
  have he : ‖urot p‖^2 = 1 := by
    rw [Complex.sq_norm, urot, Complex.normSq_mk, ← sq, ← sq, Real.sin_sq_add_cos_sq]
  nlinarith [norm_nonneg (urot p)]
private theorem ufan_norm (p : ℝ) : ‖ufan p‖ = 1 := by
  unfold ufan
  split <;> simp [urot_norm]
private theorem ufan_re (p : ℝ) : (ufan p).re = |Real.sin p| := by
  unfold ufan
  split
  · rename_i h
    exact (abs_of_nonneg h).symm
  · rename_i h
    exact (abs_of_neg (lt_of_not_ge h)).symm
private theorem urot_star (p : ℝ) : star (urot p) = -urot (-p) := by
  apply Complex.ext <;> simp [urot]
private theorem urot_val (p q : ℝ) :
    (urot p * urot q * star (urot ((p+q)/2))).re = Real.sin ((p+q)/2) := by
  conv_rhs => rw [show (p+q)/2 = (p+q) - (p+q)/2 by ring, Real.sin_sub, Real.sin_add, Real.cos_add]
  simp only [Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
    urot]
  ring
private theorem urot_abs (p q : ℝ) {z w : ℂ} (hz : z = urot p ∨ z = -urot p)
    (hw : w = urot q ∨ w = -urot q) :
    |(z * w * star (urot ((p+q)/2))).re| = |Real.sin ((p+q)/2)| := by
  rcases hz with rfl | rfl <;> rcases hw with rfl | rfl <;>
    simp only [neg_mul, mul_neg, neg_neg, Complex.neg_re, abs_neg, urot_val]
private theorem urot_bound (s x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hs : |s| ≤ 2*Real.arcsin x) : |Real.sin (s/2)| ≤ x := by
  have hp := Real.arcsin_le_pi_div_two x
  obtain ⟨h₁,h₂⟩ := abs_le.mp hs
  rw [abs_le]
  constructor
  · have h := Real.sin_le_sin_of_le_of_le_pi_div_two
      (show -(Real.pi / 2) ≤ -Real.arcsin x by linarith)
      (show s / 2 ≤ Real.pi / 2 by linarith) (by linarith)
    rwa [Real.sin_neg, Real.sin_arcsin (by linarith) hx'] at h
  · have h := Real.sin_le_sin_of_le_of_le_pi_div_two
      (show -(Real.pi / 2) ≤ s / 2 by linarith) hp (by linarith)
    rwa [Real.sin_arcsin (by linarith) hx'] at h

private def uph (E : Finset Edge) (f : Node → ℝ) (i j : ℕ) :=
  f (dir E i j, decide ((i,j) ∈ E))

private theorem uph_le (E : Finset Edge) (P : Finset Trip) (x : ℝ) (f : Node → ℝ)
    (hf : ∀ y, f (flip y) = -f y)
    (hl : ∀ u v, G E P u v → |f u - f v| ≤ 2*Real.arcsin x)
    (i j k : ℕ) (ht : (i,j,k) ∈ P) :
    |uph E f i j + uph E f j k| ≤ 2 * Real.arcsin x := by
  let u : Node := (dir E i j, decide ((i,j) ∈ E))
  let v : Node := (dir E j k, decide ((j,k) ∈ E))
  have hg : G E P u (flip v) := by
    refine Or.inl ⟨(i,j,k),ht,rfl,rfl,?_⟩
    by_cases h : (i,j) ∈ E <;> by_cases g : (j,k) ∈ E <;> simp [u,v,flip,h,g]
  have h := hl u (flip v) hg
  rw [hf, sub_neg_eq_add] at h
  exact h

private def uchord (E : Finset Edge) (P : Finset Trip) (f : Node → ℝ) (i k : ℕ) : ℂ :=
  if h : ∃ j, (i,j,k) ∈ P then
    urot ((uph E f i h.choose + uph E f h.choose k)/2)
  else 1

private theorem uchord_norm (E : Finset Edge) (P : Finset Trip) (f : Node → ℝ) (i k : ℕ) :
    ‖uchord E P f i k‖ = 1 := by
  unfold uchord
  split <;> simp [urot_norm]

private def umat (E : Finset Edge) (P : Finset Trip) (f : Node → ℝ) (i j : ℕ) : ℂ :=
  if i = j then 0 else if i = 0 ∨ j = 0 then 1 else
  if (i,j) ∈ E then ufan (f ((i,j),true)) else
  if (j,i) ∈ E then star (ufan (f ((j,i),true))) else
  if i < j then uchord E P f i j else star (uchord E P f j i)

private theorem umat_shape (V : Finset ℕ) (E : Finset Edge) (P : Finset Trip)
    (f : Node → ℝ) (hE : okE V E) : shape (insert 0 V) (umat E P f) := by
  refine ⟨fun i _ => by simp [umat], ?_⟩
  intro i _ j _ hij
  constructor
  · by_cases hi : i = 0
    · subst i; simp [umat,hij,hij.symm]
    by_cases hj : j = 0
    · subst j; simp [umat,hij,hij.symm]
    by_cases he : (i,j) ∈ E
    · have hne : (j,i) ∉ E := (hE _ he).2.2.2
      simp [umat,hi,hj,hij,hij.symm,he,hne]
    by_cases he' : (j,i) ∈ E
    · simp [umat,hi,hj,hij,hij.symm,he,he']
    rcases hij.lt_or_gt with h | h
    · simp [umat,hi,hj,hij,hij.symm,he,he',h,not_lt.mpr h.le]
    · simp [umat,hi,hj,hij,hij.symm,he,he',h,not_lt.mpr h.le]
  · simp only [umat, hij, ↓reduceIte]
    split_ifs <;> simp [ufan_norm, uchord_norm]

private theorem uedge_info {V : Finset ℕ} {E : Finset Edge} (hV : 0 ∉ V)
    (hE : okE V E) {i j : ℕ} (h : edge E i j) :
    i ≠ 0 ∧ j ≠ 0 ∧ i ≠ j ∧ i ∈ V ∧ j ∈ V := by
  have hn : ∀ v ∈ V, v ≠ 0 := by rintro _ hv rfl; exact hV hv
  rcases h with h | h
  · obtain ⟨hi,hj,hn',_⟩ := hE _ h
    exact ⟨hn _ hi, hn _ hj, hn', hi, hj⟩
  · obtain ⟨hj,hi,hn',_⟩ := hE _ h
    exact ⟨hn _ hi, hn _ hj, Ne.symm hn', hi, hj⟩

private theorem umat_phase {V : Finset ℕ} {E : Finset Edge} (P : Finset Trip)
    (hV : 0 ∉ V) (hE : okE V E) (f : Node → ℝ) (hf : ∀ y, f (flip y) = -f y)
    {i j : ℕ} (he : edge E i j) :
    umat E P f i j = urot (uph E f i j) ∨ umat E P f i j = -urot (uph E f i j) := by
  obtain ⟨hi,hj,hij,_⟩ := uedge_info hV hE he
  by_cases h : (i,j) ∈ E
  · simp [umat,hi,hj,hij,h,uph,dir]
    unfold ufan
    split <;> simp
  · have h' : (j,i) ∈ E := he.resolve_left h
    have hf' : f ((j,i),false) = -f ((j,i),true) := hf ((j,i),true)
    have hu (p : ℝ) : star (ufan p) = urot (-p) ∨ star (ufan p) = -urot (-p) := by
      unfold ufan
      split <;> simp only [star_neg, urot_star, neg_neg, or_true, true_or]
    simpa [umat,hi,hj,hij,h,h',uph,dir,hf'] using hu (f ((j,i),true))

private theorem umat_zero (E : Finset Edge) (P : Finset Trip) (f : Node → ℝ) {i j : ℕ}
    (hi : i ≠ 0) (hj : j ≠ 0) :
    val (umat E P f) 0 i j = (umat E P f i j).re := by
  have h₁ : umat E P f 0 i = 1 := by simp [umat,hi.symm]
  have h₂ : umat E P f j 0 = 1 := by simp [umat,hj]
  rw [val,h₁,h₂,one_mul,mul_one]

theorem fit_of_potential (V : Finset ℕ) (E A : Finset Edge) (P : Finset Trip)
    (hV : 0 ∉ V) (hA : A ⊆ E) (hE : okE V E) (hP : okP E P) (hU : okU P)
    (a x : ℝ) (ha : 0 < a) (ha' : a ≤ 1/2) (hx : 0 ≤ x) (hx' : x ≤ a/2)
    (f : Node → ℝ) (hf : ∀ y, f (flip y) = -f y)
    (hb : ∀ e ∈ A, |f (e,true)| = Real.arcsin (a-x))
    (hl : ∀ u v, G E P u v → |f u - f v| ≤ 2*Real.arcsin x) : fits V A P a x := by
  have hshape := umat_shape V E P f hE
  refine ⟨hx,umat E P f,hshape,?_,?_⟩
  · rintro ⟨i,j⟩ he
    have h : (i,j) ∈ E := hA he
    obtain ⟨hi,hj,hij,_⟩ := uedge_info hV hE (Or.inl h : edge E i j)
    have hmat : umat E P f i j = ufan (f ((i,j),true)) := by simp [umat,hi,hj,hij,h]
    have ht := hb _ he
    have hs := Real.sin_arcsin (show -1 ≤ a-x by linarith) (show a-x ≤ 1 by linarith)
    have hr : |Real.sin (f ((i,j),true))| = a-x := by
      rcases le_total 0 (f ((i,j),true)) with hp | hp
      · rw [abs_of_nonneg hp] at ht
        rw [ht,hs,abs_of_nonneg (by linarith : 0 ≤ a-x)]
      · rw [abs_of_nonpos hp] at ht
        rw [neg_eq_iff_eq_neg.mp ht, Real.sin_neg, abs_neg, hs,
          abs_of_nonneg (by linarith : 0 ≤ a-x)]
    change |val (umat E P f) 0 i j - a| ≤ x
    rw [umat_zero E P f hi hj,hmat,ufan_re,hr,sub_right_comm,sub_self,zero_sub,abs_neg,
      abs_of_nonneg hx]
  · rintro ⟨i,j,k⟩ ht
    obtain ⟨hik,hij,hjk,hn⟩ := hP _ ht
    change i < k at hik
    change edge E i j at hij
    change edge E j k at hjk
    change ¬edge E i k at hn
    obtain ⟨hi,_,_,hiv,_⟩ := uedge_info hV hE hij
    obtain ⟨_,hk,_,_,hkv⟩ := uedge_info hV hE hjk
    have h₁ : (i,k) ∉ E := fun h => hn (Or.inl h)
    have h₂ : (k,i) ∉ E := fun h => hn (Or.inr h)
    have hex : ∃ l, (i,l,k) ∈ P := ⟨j,ht⟩
    have heq : hex.choose = j := congrArg (fun t : Trip => t.2.1)
      (hU _ hex.choose_spec _ ht rfl rfl)
    have he : umat E P f i k = urot ((uph E f i j + uph E f j k)/2) := by
      simp [umat,hik.ne,hi,hk,h₁,h₂,hik,uchord,hex,heq]
    have hrev := (hshape.2 i (Finset.mem_insert_of_mem hiv) k
      (Finset.mem_insert_of_mem hkv) hik.ne).1
    have hs := urot_bound _ x hx (by linarith) (uph_le E P x f hf hl i j k ht)
    change |val (umat E P f) i j k| ≤ x ∧ |val (umat E P f) 0 i k| ≤ x
    constructor
    · rw [val, hrev, he, urot_abs _ _ (umat_phase P hV hE f hf hij)
        (umat_phase P hV hE f hf hjk)]
      exact hs
    · rw [umat_zero E P f hi hk,he]
      exact hs
end
end Ul

open Ul

theorem Conjectures.TriangleLogSaving.Ul01 :
open scoped Classical in
let shape := fun (S : Finset ℕ) (H : ℕ → ℕ → ℂ) =>
 (∀ i ∈ S, H i i = 0) ∧ ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
  H j i = star (H i j) ∧ ‖H i j‖ = 1
let val := fun (H : ℕ → ℕ → ℂ) (i j l : ℕ) => (H i j * H j l * H l i).re
let path := fun (G : ((ℕ × ℕ) × Bool) → ((ℕ × ℕ) × Bool) → Prop)
 (m : ℕ) (x y : (ℕ × ℕ) × Bool) =>
 ∃ f : ℕ → (ℕ × ℕ) × Bool, f 0 = x ∧ f m = y ∧ ∀ i < m, G (f i) (f (i+1))
∀ V : Finset ℕ, 0 ∉ V →
∀ E A : Finset (ℕ × ℕ), A.Nonempty → A ⊆ E →
(∀ e ∈ E, e.1 ∈ V ∧ e.2 ∈ V ∧ e.1 ≠ e.2 ∧ (e.2,e.1) ∉ E) →
let edge := fun i j : ℕ => (i,j) ∈ E ∨ (j,i) ∈ E
let dir := fun i j : ℕ => if (i,j) ∈ E then (i,j) else (j,i)
∀ P : Finset (ℕ × ℕ × ℕ),
 (∀ t ∈ P, t.1 < t.2.2 ∧ edge t.1 t.2.1 ∧ edge t.2.1 t.2.2 ∧ ¬edge t.1 t.2.2) →
 (∀ t ∈ P, ∀ r ∈ P, t.1=r.1 → t.2.2=r.2.2 → t=r) →
∀ a : ℝ, 0 < a → a ≤ 1/2 →
let step := fun x y : (ℕ × ℕ) × Bool => ∃ t ∈ P,
 let u := t.1
 let v := t.2.1
 let w := t.2.2
 x.1 = dir u v ∧ y.1 = dir v w ∧
 y.2 = if ((u,v) ∈ E ↔ (v,w) ∈ E) then !x.2 else x.2
let G := fun x y => step x y ∨ step y x
let clash := fun t : ℕ =>
 let near := fun x y : (ℕ × ℕ) × Bool =>
  x.1 ∈ A ∧ y.1 ∈ A ∧ x ≠ y ∧ ∃ m : ℕ, m ≤ t ∧ path G m x y
 ∃ e ∈ A, ∃ k : ℕ, path near k (e,true) (e,false)
let fits := fun x : ℝ => 0 ≤ x ∧ ∃ H, shape (insert 0 V) H ∧
 (∀ e ∈ A, |val H 0 e.1 e.2 - a| ≤ x) ∧
 (∀ t ∈ P, |val H t.1 t.2.1 t.2.2| ≤ x ∧ |val H 0 t.1 t.2.2| ≤ x)
((∀ t, ¬clash t) → fits 0) ∧
(∀ L : ℕ, clash L → (∀ t < L, ¬clash t) →
 let root := fun x : ℝ => 0 < x ∧ x ≤ a/2 ∧ L * Real.arcsin x = Real.arcsin (a-x)
 ∃ x, root x ∧ (∀ y, root y → y=x) ∧ fits x ∧ (∀ y, fits y → x ≤ y)) := by
  change ∀ V : Finset ℕ, 0 ∉ V →
    ∀ E A : Finset Edge, A.Nonempty → A ⊆ E → okE V E →
    ∀ P : Finset Trip, okP E P → okU P →
    ∀ a : ℝ, 0 < a → a ≤ 1/2 →
      ((∀ t, ¬clash (G E P) A t) → fits V A P a 0) ∧
      (∀ L : ℕ, clash (G E P) A L → (∀ t < L, ¬clash (G E P) A t) →
        ∃ x, root a L x ∧ (∀ y, root a L y → y=x) ∧ fits V A P a x ∧
          (∀ y, fits V A P a y → x ≤ y))
  intro V hV E A _ hA hE P hP hU a ha ha'
  have build (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ a/2)
      (hn : ∀ t : ℕ, (t:ℝ)*Real.arcsin x < Real.arcsin (a-x) → ¬clash (G E P) A t) :
      fits V A P a x := by
    obtain ⟨f,hf,hb,hl⟩ := Ul.extend (G E P) A (fun _ _ h => Or.symm h) (Gflip E P)
      (Real.arcsin x) (Real.arcsin (a-x)) (Real.arcsin_nonneg.mpr hx)
      (Real.arcsin_pos.mpr (by linarith)) hn
    exact fit_of_potential V E A P hV hA hE hP hU a x ha ha' hx hx' f hf hb hl
  constructor
  · intro hn
    exact build 0 le_rfl (by positivity) (fun t _ => hn t)
  intro L hc hn
  have hL : 1 ≤ L := by
    by_contra! h
    have h0 : L = 0 := by omega
    subst L
    exact zero_safe _ _ hc
  obtain ⟨x,hx⟩ := root_exists a ha L hL
  refine ⟨x,hx,fun y hy => root_unique ha' hx hy,build x hx.1.le hx.2.1 ?_,?_⟩
  · intro t ht
    apply hn t
    by_contra! h
    have hge := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h : (L:ℝ) ≤ (t:ℝ))
      (Real.arcsin_nonneg.mpr hx.1.le)
    exact ht.not_ge (hx.2.2 ▸ hge)
  · intro y hy
    by_contra! hyx
    exact lower V E A P hV hA hE hP a y ha ha' (hyx.le.trans hx.2.1)
      hy L (below_root ha' hx hy.1 hyx) hc
