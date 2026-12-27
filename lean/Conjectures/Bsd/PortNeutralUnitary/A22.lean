import Conjectures.Bsd.PortNeutralUnitary.A21

-- Ported from openai/math (Apache-2.0), BSD/RADCOM at 25d68c071b48.
noncomputable section
open OAI.NumberTheory.BSD.RADCOM
open PortAuxPortNeutralUnitary
open Conjectures.Bsd.SeedC03
open PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03

-- C03.Loc.Window.lean
section
section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Coh.Place
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.Place
open Sheet Arr Ob
variable {W : Coh} [W.Strict] (v : W.Place)
variable (l u : ℝ) {A B : W.C.Ob} {f g : W.C.Arr}

theorem win_eq_red (A) :
    v.win l u A = v.red (u-l) (v.shift u A) :=
  (v.red_shift ..).symm

theorem winArr_eq_redArr (f) :
    v.winArr l u f = v.redArr (u-l) (v.shiftArr u f) :=
  (v.redArr_shiftArr ..).symm

theorem winProj_eq_reduce (A) :
    v.winProj l u A = v.reduce (u-l) (v.shift u A) :=
  (v.reduce_shift ..).symm

@[simp] theorem src_winArr (f) :
    (v.winArr l u f).src = v.win l u f.src := by
  unfold winArr win
  exact Eq.trans (src_shiftArr v u (v.redArr (u - l) f)) (congrArg (fun x => v.shift u x) (src_redArr v (u - l) f))

@[simp] theorem tgt_winArr (f) :
    (v.winArr l u f).tgt = v.win l u f.tgt := by
  unfold winArr win
  exact Eq.trans (tgt_shiftArr v u (v.redArr (u - l) f)) (congrArg (fun x => v.shift u x) (tgt_redArr v (u - l) f))

theorem winArr_on (s : (Sheet.Arr.On f A B)) :
    (Sheet.Arr.On (v.winArr l u f) (v.win l u A) (v.win l u B)) := by exact on_iff.mpr ⟨Eq.trans (src_winArr v l u f) (congrArg (fun x => v.win l u x) (on_iff.mp s).left), Eq.trans (tgt_winArr v l u f) (congrArg (fun x => v.win l u x) (on_iff.mp s).right)⟩

@[simp] theorem src_winProj (A) :
    (v.winProj l u A).src = v.shift u A := by
  unfold winProj; exact Eq.trans (src_shiftArr v u (v.reduce (u - l) A)) (congrArg (fun x => v.shift u x) (src_reduce v (u - l) A))

@[simp] theorem tgt_winProj (A) :
    (v.winProj l u A).tgt = v.win l u A := by
  unfold winProj win; exact Eq.trans (tgt_shiftArr v u (v.reduce (u - l) A)) (congrArg (fun x => v.shift u x) (tgt_reduce v (u - l) A))

theorem winProj_on (A) :
    (Sheet.Arr.On (v.winProj l u A) (v.shift u A) (v.win l u A)) := by exact on_iff.mpr ⟨src_winProj v l u A, tgt_winProj v l u A⟩

theorem epi_winProj (A) : (v.winProj l u A).Epi := by
  unfold winProj; exact epi_shiftArr_of_epi v u (epi_reduce v (u - l) A)

theorem exact_winProj (A) : Exact (v.step l u A) (v.winProj l u A) := by
  rw [step_eq_incoming, winProj_eq_reduce]
  exact v.exact_reduce ..

theorem ker_winProj (A) :
    (v.winProj l u A).ker = (v.step l u A).im :=
  (v.exact_winProj l u A).eq.symm

theorem winProj_eq_proj (A) :
    v.winProj l u A = (v.shift u A).proj (v.step l u A).im := by
  rw [winProj_eq_reduce, reduce_eq_proj, power, step_eq_incoming]

theorem win_eq_quot (A) :
    v.win l u A = (v.shift u A).quot (v.step l u A).im := by
  rw [← tgt_winProj, winProj_eq_proj, Ob.tgt_proj]

@[simp] theorem win_self (A) : v.win l l A = 0 := by simp [win]
variable {l u}

theorem killed_win (p : l ≤ u) (A) : v.Killed (u-l) (v.win l u A) := by
  rw [win_eq_red]
  exact v.killed_red (sub_nonneg.mpr p) _

theorem tor_win (p : l ≤ u) (A) : W.Tor (v.win l u A) :=
  (v.killed_win p A).tor

theorem local_win (p : l ≤ u) (A) : v.Local (v.win l u A) :=
  (v.killed_win p A).isLocal

theorem d_win (p : l ≤ u) (a : W.Bundle A) :
    W.d (v.win l u A) = v.weight * (u-l) * W.r A := by
  (focus (rewrite [win_eq_red, v.d_red (sub_nonneg.mpr p), r_shift]; rotate_left; exact Bundle.shift v u a; try with_reducible rfl))

theorem shortExact_winProj (p : l ≤ u) (a : W.Bundle A) :
    ShortExact (v.step l u A) (v.winProj l u A) :=
  ⟨v.exact_winProj .., by exact mono_step v p a, by exact epi_winProj v l u A⟩

theorem winProj_eq_bandProj (p : l ≤ u) (a : W.Bundle A) :
    v.winProj l u A = W.bandProj (v.shift l A) (v.shift u A) := by
  rw [winProj_eq_proj, v.step_eq_incl p a, bandProj]

theorem win_eq_band (p : l ≤ u) (a : W.Bundle A) :
    v.win l u A = W.band (v.shift l A) (v.shift u A) := by
  rw [win_eq_quot, v.step_eq_incl p a, band]
variable (l u)

@[simp] theorem winArr_id (A : W.C.Ob) :
    v.winArr l u A.id = (v.win l u A).id := by
  rw [winArr, redArr_id, shiftArr_id, win]

theorem winArr_comp (e : f.tgt = g.src) :
    v.winArr l u ((Sheet.Arr.comp g f)) = (Sheet.Arr.comp (v.winArr l u g) (v.winArr l u f)) := by
  unfold winArr
  (focus (rewrite [redArr_comp, shiftArr_comp]; rotate_left; exact Eq.trans (Eq.trans (tgt_redArr v (u - l) f) (congrArg (fun x => v.red (u - l) x) e)) (Eq.symm (src_redArr v (u - l) g)); exact e; try with_reducible rfl))

theorem iso_winArr (i : f.Iso) : (v.winArr l u f).Iso := by
  rw [winArr, iso_shiftArr]; exact iso_redArr v (u - l) i

theorem epi_winArr (i : f.Epi) : (v.winArr l u f).Epi := by
  unfold winArr; exact epi_shiftArr_of_epi v u (epi_redArr v (u - l) i)

theorem shortExact_winArr (h : ShortExact f g) (b : W.Bundle g.tgt) :
    ShortExact (v.winArr l u f) (v.winArr l u g) :=
  (v.shortExact_shiftArr u).mpr (v.shortExact_redArr _ h b)

theorem winArr_winProj (s : (Sheet.Arr.On f A B)) :
    (Sheet.Arr.comp (v.winArr l u f) (v.winProj l u A)) = (Sheet.Arr.comp (v.winProj l u B) (v.shiftArr u f)) := by
  rw [winArr_eq_redArr, winProj_eq_reduce, winProj_eq_reduce]
  exact v.redArr_reduce _ (by exact on_iff.mpr ⟨Eq.trans (src_shiftArr v u f) (congrArg (fun x => v.shift u x) (on_iff.mp s).left), Eq.trans (tgt_shiftArr v u f) (congrArg (fun x => v.shift u x) (on_iff.mp s).right)⟩)

theorem win_plus (a : v.Live A) (b : v.Live B) :
    v.win l u ((Sheet.HasPlus.plus A B)) = (Sheet.HasPlus.plus (v.win l u A) (v.win l u B)) := by
  unfold win
  (focus (rewrite [red_plus, shift_plus]; rotate_left; exact a; exact b; try with_reducible rfl))

theorem winProj_plus (a : v.Live A) (b : v.Live B) :
    v.winProj l u ((Sheet.HasPlus.plus A B)) = (Sheet.HasPlus.plus (v.winProj l u A) (v.winProj l u B)) := by
  unfold winProj
  (focus (rewrite [reduce_plus, shiftArr_plus]; rotate_left; exact a; exact b; try with_reducible rfl))

theorem winArr_plus (a : v.Live f.src) (b : v.Live g.src)
    (c : v.Live f.tgt) (d : v.Live g.tgt) :
    v.winArr l u ((Sheet.HasPlus.plus f g)) = (Sheet.HasPlus.plus (v.winArr l u f) (v.winArr l u g)) := by
  unfold winArr
  (focus (rewrite [redArr_plus, shiftArr_plus]; rotate_left; exact a; exact b; exact c; exact d; try with_reducible rfl))

theorem win_tag (A : W.C.Ob) (r) :
    v.win l u (A.tag r) = (v.win l u A).tag r := by
  unfold win
  rw [red_tag, shift_tag]

theorem winArr_enter (A : W.C.Ob) (r) :
    v.winArr l u (A.enter r) = (v.win l u A).enter r := by
  rw [winArr, redArr_enter, shiftArr_enter, win]

theorem win_mul (A B : W.C.Ob) :
    v.win l u (A * B) = v.win l u A * B := by
  rw [win, red_mul, shift_mul, win]

theorem mul_win (A B : W.C.Ob) :
    v.win l u (A * B) = A * v.win l u B := by
  rw [win, mul_red, mul_shift, win]

theorem winArr_mul (A B : W.C.Arr) :
    v.winArr l u (A * B) = v.winArr l u A * B := by
  rw [winArr, redArr_mul, shiftArr_mul, winArr]

theorem mul_winArr (A B : W.C.Arr) :
    v.winArr l u (A * B) = A * v.winArr l u B := by
  rw [winArr, mul_redArr, mul_shiftArr, winArr]

theorem winProj_mul (A B : W.C.Ob) :
    v.winProj l u (A * B) = v.winProj l u A * B.id := by
  rw [winProj, reduce_mul, shiftArr_mul, winProj]

theorem mul_winProj (A B : W.C.Ob) :
    v.winProj l u (A * B) = A.id * v.winProj l u B := by
  rw [winProj, mul_reduce, mul_shiftArr, winProj]

theorem win_shift (w : W.Place) (t) (A) :
    v.win l u (w.shift t A) = w.shift t (v.win l u A) :=
  v.mul_win ..

theorem shift_win (t) (A) :
    v.shift t (v.win l u A) = v.win (l+t) (u+t) A := by
  unfold win
  rw [← shift_add, add_sub_add_right_eq_sub, add_comm t]

theorem win_neg_zero (h) (A) :
    v.win (-h) 0 A = v.red h A := by
  simp [win]

variable {l u} in
theorem win_mul_win {l' u'} (e : u'-l' = u-l) (A B) :
    v.win l u A * v.win l' u' B = v.win (l+u') (u+u') (A * B) := by
  unfold win
  rw [add_sub_add_right_eq_sub, e, shift_mul_shift, red_mul_red]

theorem winArr_shiftArr (w : W.Place) (t) (A) :
    v.winArr l u (w.shiftArr t A) = w.shiftArr t (v.winArr l u A) :=
  v.mul_winArr ..

theorem shiftArr_winArr (t) (A) :
    v.shiftArr t (v.winArr l u A) = v.winArr (l+t) (u+t) A := by
  unfold winArr
  rw [← shiftArr_add, add_sub_add_right_eq_sub, add_comm t]

theorem winArr_neg_zero (h) (A) :
    v.winArr (-h) 0 A = v.redArr h A := by
  simp [winArr]

variable {l u} in
theorem winArr_mul_winArr {l' u'} (e : u'-l' = u-l) (A B) :
    v.winArr l u A * v.winArr l' u' B = v.winArr (l+u') (u+u') (A * B) := by
  unfold winArr
  rw [add_sub_add_right_eq_sub, e, shiftArr_mul_shiftArr, redArr_mul_redArr]

theorem winProj_shift (w : W.Place) (t) (A) :
    v.winProj l u (w.shift t A) = w.shiftArr t (v.winProj l u A) :=
  v.mul_winProj ..

theorem shiftArr_winProj (t) (A) :
    v.shiftArr t (v.winProj l u A) = v.winProj (l+t) (u+t) A := by
  unfold winProj
  rw [← shiftArr_add, add_sub_add_right_eq_sub, add_comm t]

theorem winProj_neg_zero (h) (A) :
    v.winProj (-h) 0 A = v.reduce h A := by
  simp [winProj]

variable {l u} in
theorem winProj_mul_winProj {l' u'} (e : u'-l' = u-l) (A B) :
    v.winProj l u A * v.winProj l' u' B = v.winProj (l+u') (u+u') (A * B) := by
  unfold winProj
  rw [add_sub_add_right_eq_sub, e, shiftArr_mul_shiftArr, reduce_mul_reduce]
section
variable (i j k : ℝ)

theorem winDown_eq_down (A) :
    v.winDown i j k A = v.down (k-i) (k-j) (v.shift k A) :=
  (v.down_shift ..).symm

theorem winDown_eq_reduce (A) :
    v.winDown i j k A = v.reduce (k-j) (v.win i k A) := by
  rw [winDown_eq_down, down, win_eq_red]

theorem winUp_eq_up (A) :
    v.winUp i j k A = v.up (j-i) (k-i) (v.shift k A) :=
  (v.up_shift ..).symm

@[simp] theorem src_winDown (A) :
    (v.winDown i j k A).src = v.win i k A := by
  rw [winDown_eq_reduce, src_reduce]

theorem epi_winDown (A) :
    (v.winDown i j k A).Epi := by rw [winDown_eq_reduce]; exact epi_reduce v (k - j) (v.win i k A)

theorem ker_winDown (A) :
    (v.winDown i j k A).ker = v.power (k-j) (v.win i k A) := by
  rw [winDown_eq_reduce, ker_reduce]

@[simp] theorem tgt_winUp (A) :
    (v.winUp i j k A).tgt = v.win i k A := by
  rw [winUp_eq_up, tgt_up, win_eq_red]

@[simp] theorem src_winUp (A) :
    (v.winUp i j k A).src = v.win i j A := by
  rw [winUp, src_shiftArr, src_up, ← shift_add,
    show k + (j-i-(k-i)) = j by ring, win]

theorem winUp_on (A) :
    (Sheet.Arr.On (v.winUp i j k A) (v.win i j A) (v.win i k A)) := by exact on_iff.mpr ⟨src_winUp v i j k A, tgt_winUp v i j k A⟩

theorem winUp_winProj (A) :
    (Sheet.Arr.comp (v.winUp i j k A) (v.winProj i j A)) =
      (Sheet.Arr.comp (v.winProj i k A) (v.step j k A)) := by
  have e := v.up_reduce (j-i) (k-i) (v.shift k A)
  rw [reduce_shift, ← shiftArr_add, show j-i-(k-i)+k = j by ring,
      show k-i-(j-i) = k-j by ring] at e
  rw [winUp_eq_up, winProj, e, winProj_eq_reduce, step_eq_incoming]

@[simp] theorem winUp_self (A) :
    v.winUp i k k A = (v.win i k A).id := by
  rw [winUp_eq_up, up_self, win_eq_red]

@[simp] theorem winDown_self (A) :
    v.winDown i i k A = (v.win i k A).id := by
  rw [winDown_eq_down, down_self, win_eq_red]

theorem winUp_mul (A B : W.C.Ob) :
    v.winUp i j k (A * B) = v.winUp i j k A * B.id := by
  rw [winUp, up_mul, shiftArr_mul, winUp]

theorem mul_winUp (A B : W.C.Ob) :
    v.winUp i j k (A * B) = A.id * v.winUp i j k B := by
  rw [winUp, mul_up, mul_shiftArr, winUp]

theorem winUp_shift (w : W.Place) (t) (A) :
    v.winUp i j k (w.shift t A) = w.shiftArr t (v.winUp i j k A) :=
  v.mul_winUp ..

theorem shiftArr_winUp (t) (A) :
    v.shiftArr t (v.winUp i j k A) = v.winUp (i+t) (j+t) (k+t) A := by
  unfold winUp
  rw [← shiftArr_add, add_sub_add_right_eq_sub, add_sub_add_right_eq_sub, add_comm t k]

theorem winDown_mul (A B : W.C.Ob) :
    v.winDown i j k (A * B) = v.winDown i j k A * B.id := by
  rw [winDown, down_mul, shiftArr_mul, winDown]

theorem mul_winDown (A B : W.C.Ob) :
    v.winDown i j k (A * B) = A.id * v.winDown i j k B := by
  rw [winDown, mul_down, mul_shiftArr, winDown]

theorem winDown_shift (w : W.Place) (t) (A) :
    v.winDown i j k (w.shift t A) = w.shiftArr t (v.winDown i j k A) :=
  v.mul_winDown ..

theorem shiftArr_winDown (t) (A) :
    v.shiftArr t (v.winDown i j k A) = v.winDown (i+t) (j+t) (k+t) A := by
  unfold winDown
  rw [← shiftArr_add, add_sub_add_right_eq_sub, add_sub_add_right_eq_sub, add_comm t k]

theorem winUp_winArr (s : (Sheet.Arr.On f A B)) :
    (Sheet.Arr.comp (v.winUp i j k B) (v.winArr i j f)) =
      (Sheet.Arr.comp (v.winArr i k f) (v.winUp i j k A)) := by
  apply (v.epi_winProj i j A).cancel (by exact Eq.trans (tgt_winProj v i j A) (Eq.symm (Eq.trans (src_comp (v.winUp i j k B) (v.winArr i j f)) (Eq.trans (src_winArr v i j f) (congrArg (fun x => v.win i j x) (on_iff.mp s).left))))) (by exact Eq.trans (tgt_winProj v i j A) (Eq.symm (Eq.trans (src_comp (v.winArr i k f) (v.winUp i j k A)) (src_winUp v i j k A))))
  rw [comp_assoc, v.winArr_winProj _ _ s, ← comp_assoc,
    winUp_winProj, comp_assoc, v.step_nat _ _ s]
  rw [comp_assoc (v.winArr ..), winUp_winProj,
      ← comp_assoc (v.winArr ..), v.winArr_winProj _ _ s, comp_assoc]
variable {i j k}

theorem tgt_winDown (p : i ≤ j) (q : j ≤ k) (A) :
    (v.winDown i j k A).tgt = v.win j k A := by
  rw [winDown_eq_down, win_eq_red]
  exact v.tgt_down (sub_nonneg.mpr q) (sub_le_sub_left p k) _

theorem winDown_on (p : i ≤ j) (q : j ≤ k) (A) :
    (Sheet.Arr.On (v.winDown i j k A) (v.win i k A) (v.win j k A)) := by exact on_iff.mpr ⟨src_winDown v i j k A, tgt_winDown v p q A⟩

theorem winDown_winProj (p : i ≤ j) (q : j ≤ k) (A) :
    (Sheet.Arr.comp (v.winDown i j k A) (v.winProj i k A)) = v.winProj j k A := by
  rw [winDown_eq_down, winProj_eq_reduce, winProj_eq_reduce]
  exact v.down_reduce (sub_nonneg.mpr q) (sub_le_sub_left p k) _

theorem winDown_winArr (p : i ≤ j) (q : j ≤ k) (s : (Sheet.Arr.On f A B)) :
    (Sheet.Arr.comp (v.winDown i j k B) (v.winArr i k f)) =
      (Sheet.Arr.comp (v.winArr j k f) (v.winDown i j k A)) := by
  simp only [winDown_eq_down, winArr_eq_redArr]
  exact v.down_redArr (sub_nonneg.mpr q) (sub_le_sub_left p k) (by exact on_iff.mpr ⟨Eq.trans (src_shiftArr v k f) (congrArg (fun x => v.shift k x) (on_iff.mp s).left), Eq.trans (tgt_shiftArr v k f) (congrArg (fun x => v.shift k x) (on_iff.mp s).right)⟩)

theorem im_winUp (p : i ≤ j) (q : j ≤ k) (A) :
    (v.winUp i j k A).im = v.power (k-j) (v.win i k A) := by
  rw [winUp_eq_up, win_eq_red, v.im_up (sub_nonneg.mpr p) (sub_le_sub_right q i),
    show k-i-(j-i) = k-j by ring]

theorem exact_winUp_winDown (p : i ≤ j) (q : j ≤ k) (A) :
    Exact (v.winUp i j k A) (v.winDown i j k A) :=
  ⟨by exact Eq.trans (tgt_winUp v i j k A) (Eq.symm (src_winDown v i j k A)), (v.im_winUp p q A).trans (v.ker_winDown ..).symm⟩

theorem mono_winUp (p : i ≤ j) (q : j ≤ k) (a : W.Bundle A) :
    (v.winUp i j k A).Mono := by
  rw [winUp_eq_up]
  exact v.mono_up (sub_nonneg.mpr p) (sub_le_sub_right q i) (by exact Bundle.shift v k a)

theorem shortExact_winUp_winDown (p : i ≤ j) (q : j ≤ k) (a : W.Bundle A) :
    ShortExact (v.winUp i j k A) (v.winDown i j k A) :=
  ⟨v.exact_winUp_winDown p q A, by exact mono_winUp v p q a, by exact epi_winDown v i j k A⟩
variable {l}

theorem winDown_winDown (p : i ≤ j) (q : j ≤ k) (r : k ≤ l) (A) :
    (Sheet.Arr.comp (v.winDown j k l A) (v.winDown i j l A)) = v.winDown i k l A := by
  apply (v.epi_winProj i l A).cancel (by exact Eq.trans (tgt_winProj v i l A) (Eq.symm (Eq.trans (src_comp (v.winDown j k l A) (v.winDown i j l A)) (src_winDown v i j l A)))) (by exact Eq.trans (tgt_winProj v i l A) (Eq.symm (src_winDown v i k l A)))
  rw [comp_assoc, v.winDown_winProj p (q.trans r), v.winDown_winProj q r,
    v.winDown_winProj (p.trans q) r]

theorem winUp_winUp (p : j ≤ k) (q : k ≤ l) (A) :
    (Sheet.Arr.comp (v.winUp i k l A) (v.winUp i j k A)) = v.winUp i j l A := by
  apply (v.epi_winProj i j A).cancel (by exact Eq.trans (tgt_winProj v i j A) (Eq.symm (Eq.trans (src_comp (v.winUp i k l A) (v.winUp i j k A)) (src_winUp v i j k A)))) (by exact Eq.trans (tgt_winProj v i j A) (Eq.symm (src_winUp v i j l A)))
  rw [comp_assoc, winUp_winProj, ← comp_assoc, winUp_winProj,
      winUp_winProj, comp_assoc, v.step_comp p q]

theorem winDown_winUp (p : i ≤ j) (q : j ≤ k) (r : k ≤ l) (A) :
    (Sheet.Arr.comp (v.winDown i j l A) (v.winUp i k l A)) =
      (Sheet.Arr.comp (v.winUp j k l A) (v.winDown i j k A)) := by
  apply (v.epi_winProj i k A).cancel (by exact Eq.trans (tgt_winProj v i k A) (Eq.symm (Eq.trans (src_comp (v.winDown i j l A) (v.winUp i k l A)) (src_winUp v i k l A)))) (by exact Eq.trans (tgt_winProj v i k A) (Eq.symm (Eq.trans (src_comp (v.winUp j k l A) (v.winDown i j k A)) (src_winDown v i j k A))))
  rw [comp_assoc, winUp_winProj, ← comp_assoc, v.winDown_winProj p (q.trans r),
      comp_assoc, v.winDown_winProj p q, winUp_winProj]
end
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.Place
end
end

-- C03.Loc.Lattice.lean
section
section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Coh.Place
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Coh.Place.Bound
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.Place
open Sheet Arr Ob
variable {W : Coh} [W.Strict] (v : W.Place) {A B C D : W.C.Ob}
  {l u l' u' : ℝ}

theorem bound_shift (a : W.Bundle A) (t) :
    v.Bound t t A (v.shift t A) :=
  ⟨le_rfl, a, (a.shift v t).below, (a.shift v t).below⟩

theorem bound_refl (a : W.Bundle A) : v.Bound 0 0 A A := by
  simpa only [shift_zero] using v.bound_shift a 0
namespace Bound
variable {v} (b : v.Bound l u A B)
include b

theorem left : W.Bundle A := b.bundle

theorem right : W.Bundle B := b.hi.left

theorem eta : W.η.ob B = W.η.ob A := by
  rw [b.hi.eta, eta_shift]

theorem r : W.r B = W.r A :=
  congrArg Ob.rk b.eta

theorem lat : v.Lat A B := ⟨l, u, b⟩

theorem widen (p : l' ≤ l) (q : u ≤ u') : v.Bound l' u' A B :=
  ⟨p.trans (b.le.trans q), b.bundle, (v.shift_mono p b.bundle).trans b.lo,
    b.hi.trans (v.shift_mono q b.bundle)⟩

theorem symm : v.Bound (-u) (-l) B A where
  le := neg_le_neg b.le
  bundle := b.right
  lo := by simpa using b.hi.shift v (-u)
  hi := by simpa using b.lo.shift v (-l)

theorem trans (d : v.Bound l' u' B C) :
    v.Bound (l+l') (u+u') A C where
  le := add_le_add b.le d.le
  bundle := b.bundle
  lo := by rw [add_comm, shift_add]; exact (b.lo.shift v l').trans d.lo
  hi := by rw [add_comm, shift_add]; exact d.hi.trans (b.hi.shift v u')

theorem shift_right (t) :
    v.Bound (l+t) (u+t) A (v.shift t B) :=
  b.trans (v.bound_shift b.right t)

theorem shift (w : W.Place) (t) :
    v.Bound l u (w.shift t A) (w.shift t B) where
  le := b.le
  bundle := b.bundle.shift w t
  lo := by rw [shift_comm]; exact b.lo.shift w t
  hi := by rw [shift_comm]; exact b.hi.shift w t

theorem mul (d : v.Bound l' u' C D) :
    v.Bound (l+l') (u+u') (A * C) (B * D) where
  le := add_le_add b.le d.le
  bundle := b.bundle.mul d.bundle
  lo := by rw [← shift_mul_shift]; exact b.lo.mul d.lo
  hi := by rw [← shift_mul_shift]; exact b.hi.mul d.hi

theorem plus (d : v.Bound l u C D) :
    v.Bound l u ((Sheet.HasPlus.plus A C)) ((Sheet.HasPlus.plus B D)) where
  le := b.le
  bundle := b.bundle.plus d.bundle
  lo := by rw [shift_plus]; exact b.lo.plus d.lo
  hi := by rw [shift_plus]; exact b.hi.plus d.hi

theorem tag (r) : v.Bound l u (A.tag r) (B.tag r) where
  le := b.le
  bundle := b.bundle.tag _
  lo := by rw [shift_tag]; exact b.lo.tag _
  hi := by rw [shift_tag]; exact b.hi.tag _
end Bound

theorem lat_refl (a : W.Bundle A) : v.Lat A A := (v.bound_refl a).lat

theorem lat_shift (a : W.Bundle A) (t) : v.Lat A (v.shift t A) :=
  (v.bound_shift a t).lat
namespace Lat
variable {v} (b : v.Lat A B)
include b

theorem bound : ∃ l u, v.Bound l u A B := b

theorem left : W.Bundle A := by obtain ⟨_,_,h⟩ := b; exact h.left

theorem right : W.Bundle B := by obtain ⟨_,_,h⟩ := b; exact h.right

theorem eta : W.η.ob B = W.η.ob A := by obtain ⟨_,_,h⟩ := b; exact h.eta

theorem r : W.r B = W.r A := congrArg Ob.rk b.eta

theorem symm : v.Lat B A := by
  obtain ⟨_,_,h⟩ := b
  exact h.symm.lat

theorem trans (c : v.Lat B C) : v.Lat A C := by
  obtain ⟨_,_,h⟩ := b
  obtain ⟨_,_,k⟩ := c
  exact (h.trans k).lat

theorem shift_right (t) : v.Lat A (v.shift t B) :=
  b.trans (v.lat_shift b.right t)

theorem shift (w : W.Place) (t) : v.Lat (w.shift t A) (w.shift t B) := by
  obtain ⟨_,_,h⟩ := b
  exact (h.shift w t).lat

theorem common (d : v.Lat C D) :
    ∃ l u, v.Bound l u A B ∧ v.Bound l u C D := by
  obtain ⟨l,u,h⟩ := b
  obtain ⟨l',u',k⟩ := d
  exact ⟨min l l', max u u', h.widen (min_le_left ..) (le_max_left ..),
    k.widen (min_le_right ..) (le_max_right ..)⟩

theorem mul (d : v.Lat C D) : v.Lat (A * C) (B * D) := by
  obtain ⟨_,_,h,k⟩ := b.common d
  exact (h.mul k).lat

theorem plus (d : v.Lat C D) : v.Lat ((Sheet.HasPlus.plus A C)) ((Sheet.HasPlus.plus B D)) := by
  obtain ⟨_,_,h,k⟩ := b.common d
  exact (h.plus k).lat

theorem tag (r) : v.Lat (A.tag r) (B.tag r) := by
  obtain ⟨_,_,h⟩ := b
  exact (h.tag r).lat

theorem between (d : v.Lat A D) (lo : W.Below B C) (hi : W.Below C D) :
    v.Lat A C := by
  obtain ⟨l,u,h,k⟩ := b.common d
  exact ⟨l,u,h.le,h.bundle,h.lo.trans lo,hi.trans k.hi⟩
end Lat
variable {h : ℝ} {U V : W.C.Cut}

theorem modifCut_le (h A B) : v.modifCut h A B ≤ (v.red h A).full := by
  unfold modifCut; exact le_trans (map_le_full (v.reduce h A) (W.incl B A).im) (Eq.mpr (congrArg (fun x => x.full ≤ (v.red h A).full) (tgt_reduce v h A)) (le_refl (v.red h A).full))

theorem modifCut_mono (h) (b : W.Below B C) (c : W.Below C A) :
    v.modifCut h A B ≤ v.modifCut h A C :=
  map_mono _ (b.im_mono c)

theorem modifCut_mul (h) (b : W.Below B A) (d : W.Below D C) :
    v.modifCut h (A * C) (B * D) = v.modifCut h A B * v.modifCut h C D := by
  unfold modifCut
  (focus (rewrite [b.incl_mul d, im_mul, ← reduce_mul_reduce, map_mul_cut]; rotate_left; exact le_trans (im_le_full (W.incl B A)) (Eq.mpr (Eq.trans (congrArg (fun x => x.full ≤ (v.reduce h A).src.full) (tgt_incl_bundle W B A)) (congrArg (fun x => A.full ≤ x.full) (src_reduce v h A))) (le_refl A.full)); exact le_trans (im_le_full (W.incl D C)) (Eq.mpr (Eq.trans (congrArg (fun x => x.full ≤ (v.reduce h C).src.full) (tgt_incl_bundle W D C)) (congrArg (fun x => C.full ≤ x.full) (src_reduce v h C))) (le_refl C.full)); try with_reducible rfl))

theorem modif_shift (h) (w : W.Place) (t) (A U) :
    v.modif h (w.shift t A) (w.shiftCut t U) = w.shift t (v.modif h A U) := by
  unfold modif
  (focus (rewrite [reduce_shift, shift_sub, shiftCut_comap]; rotate_left; exact le_trans (comap_le_full (v.reduce h A) U) (Eq.mpr (congrArg (fun x => x.full ≤ A.full) (src_reduce v h A)) (le_refl A.full)); try with_reducible rfl))

theorem modifCut_shift (h) (w : W.Place) (t) (A B) :
    v.modifCut h (w.shift t A) (w.shift t B) = w.shiftCut t (v.modifCut h A B) := by
  unfold modifCut
  rw [reduce_shift, incl_shift, shiftCut_map, shiftCut_im]
section
variable (p : 0 ≤ h) (a : W.Bundle A)
include p a

theorem modif_eq_bandForm (U) :
    v.modif h A U = W.bandForm (v.shift (-h) A) A U := by
  rw [modif, v.reduce_eq_bandProj p a, bandForm]

theorem modifCut_eq_bandCut (B) :
    v.modifCut h A B = W.bandCut (v.shift (-h) A) A B := by
  rw [modifCut, v.reduce_eq_bandProj p a, bandCut]

theorem fullCut_modif (U) :
    W.FullCut A ((v.reduce h A).comap U) := by
  rw [v.reduce_eq_bandProj p a]
  exact (v.below_incoming p a).fullCut_band _

theorem im_modif (U) :
    (W.incl (v.modif h A U) A).im = (v.reduce h A).comap U :=
  (v.fullCut_modif p a U).im_incl

theorem modif_below (U) :
    W.Below (v.modif h A U) A :=
  (v.fullCut_modif p a U).below

theorem below_modif (U) :
    W.Below (v.shift (-h) A) (v.modif h A U) := by
  rw [v.modif_eq_bandForm p a]
  exact (v.below_incoming p a).bandForm_left _

theorem bound_modif (U) :
    v.Bound (-h) 0 A (v.modif h A U) :=
  ⟨neg_nonpos.mpr p, a, v.below_modif p a U, by
    rw [shift_zero]; exact v.modif_below p a U⟩

theorem bundle_modif (U) : W.Bundle (v.modif h A U) :=
  (v.modif_below p a U).left

theorem modifCut_modif (u : U ≤ (v.red h A).full) :
    v.modifCut h A (v.modif h A U) = U := by
  (focus (rewrite [modifCut, v.im_modif p a, (v.epi_reduce h A).map_comap]; rotate_left; exact le_trans u (Eq.mpr (congrArg (fun x => (v.red h A).full ≤ x.full) (tgt_reduce v h A)) (le_refl (v.red h A).full)); try with_reducible rfl))

theorem modif_mono (le : U ≤ V) :
    W.Below (v.modif h A U) (v.modif h A V) :=
  ((v.fullCut_modif p a U).below_iff (v.fullCut_modif p a V)).mpr (comap_mono _ le)

theorem d_modif (u : U ≤ (v.red h A).full) :
    W.d (v.modif h A U) = W.d (v.shift (-h) A) + W.charge U := by
  rw [v.modif_eq_bandForm p a]
  rw [v.red_eq_band p a] at u
  exact (v.below_incoming p a).d_bandForm u

theorem modif_bot :
    v.modif h A ⊥ = v.shift (-h) A := by
  rw [v.modif_eq_bandForm p a]
  exact (v.below_incoming p a).bandForm_bot

theorem modif_full :
    v.modif h A (v.red h A).full = A := by
  rw [v.modif_eq_bandForm p a, v.red_eq_band p a]
  exact (v.below_incoming p a).bandForm_full
end

theorem below_modif_iff (p : 0 ≤ h) (b : W.Below B A) (U) :
    W.Below B (v.modif h A U) ↔ v.modifCut h A B ≤ U := by
  (focus (rewrite [b.below_iff (v.modif_below p b.right U), v.im_modif p b.right, modifCut,
    map_le_iff_le_comap]; rotate_left; exact le_trans (im_le_full (W.incl B A)) (Eq.mpr (Eq.trans (congrArg (fun x => x.full ≤ (v.reduce h A).src.full) (tgt_incl_bundle W B A)) (congrArg (fun x => A.full ≤ x.full) (src_reduce v h A))) (le_refl A.full)); try with_reducible rfl))

theorem modif_le_modif (p : 0 ≤ h) (a : W.Bundle A)
    (u : U ≤ (v.red h A).full) (V) :
    W.Below (v.modif h A U) (v.modif h A V) ↔ U ≤ V := by
  rw [v.below_modif_iff p (v.modif_below p a _), v.modifCut_modif p a u]

theorem modif_modifCut (p : 0 ≤ h)
    (lo : W.Below (v.shift (-h) A) B) (hi : W.Below B A) :
    v.modif h A (v.modifCut h A B) = B := by
  rw [v.modif_eq_bandForm p hi.right, v.modifCut_eq_bandCut p hi.right]
  exact lo.bandForm_bandCut hi

theorem charge_modifCut (p : 0 ≤ h)
    (lo : W.Below (v.shift (-h) A) B) (hi : W.Below B A) :
    W.charge (v.modifCut h A B) = W.d B - W.d (v.shift (-h) A) := by
  rw [v.modifCut_eq_bandCut p hi.right]
  exact lo.charge_bandCut hi

theorem integral_into_modif {g} (p : 0 ≤ h) (i : W.Integral A B g) (V) :
    W.Integral A (v.modif h B V) g ↔
      (v.redArr h (W.lift A B g)).im ≤ V := by
  (focus (rewrite [(v.modif_below p i.right V).integral_iff i,
    v.im_modif p i.right, ← map_le_iff_le_comap,
    v.im_redArr h (W.tgt_lift ..)]; rotate_left; exact le_trans (im_le_full (W.lift A B g)) (Eq.mpr (Eq.trans (congrArg (fun x => x.full ≤ (v.reduce h B).src.full) (tgt_lift W A B g)) (congrArg (fun x => B.full ≤ x.full) (src_reduce v h B))) (le_refl B.full)); try with_reducible rfl))

theorem integral_modif_iff {g} (p : 0 ≤ h) (i : W.Integral A B g)
    (u : U ≤ (v.red h A).full) (V) :
    W.Integral (v.modif h A U) (v.modif h B V) g ↔
      (v.redArr h (W.lift A B g)).map U ≤ V := by
  unfold modif
  (focus (rewrite [(v.fullCut_modif p i.left U).integral_iff (v.fullCut_modif p i.right V) i,
    ← map_le_iff_le_comap, ← v.map_redArr_reduce h (W.lift_on ..),
    (v.epi_reduce h A).map_comap]; rotate_left; exact le_trans u (Eq.mpr (congrArg (fun x => (v.red h A).full ≤ x.full) (tgt_reduce v h A)) (le_refl (v.red h A).full)); exact le_trans (map_le_full (W.lift A B g) ((v.reduce h A).comap U)) (Eq.mpr (Eq.trans (congrArg (fun x => x.full ≤ (v.reduce h B).src.full) (tgt_lift W A B g)) (congrArg (fun x => B.full ≤ x.full) (src_reduce v h B))) (le_refl B.full)); try with_reducible rfl))

theorem modif_mul_le (p : 0 ≤ h) (a : W.Bundle A) (b : W.Bundle B)
    (u : U ≤ (v.red h A).full) (w : V ≤ (v.red h B).full) :
    W.Below (v.modif h A U * v.modif h B V) (v.modif h (A * B) (U * V)) := by
  have i := v.modif_below p a U
  have j := v.modif_below p b V
  rw [v.below_modif_iff p (i.mul j), v.modifCut_mul h i j,
      v.modifCut_modif p a u, v.modifCut_modif p b w]

theorem modifCut_mul_full (h) (c : W.Below C A) (b : W.Bundle B) :
    v.modifCut h (A * B) (C * B) = v.modifCut h A C * B.full := by
  unfold modifCut
  (focus (rewrite [c.incl_mul b.below, W.incl_self b, im_mul, im_id, reduce_mul, map_mul_id]; rotate_left; exact le_trans (im_le_full (W.incl C A)) (Eq.mpr (Eq.trans (congrArg (fun x => x.full ≤ (v.reduce h A).src.full) (tgt_incl_bundle W C A)) (congrArg (fun x => A.full ≤ x.full) (src_reduce v h A))) (le_refl A.full)); exact le_refl B.full; try with_reducible rfl))

theorem modifCut_full_mul (h) (a : W.Bundle A) (d : W.Below D B) :
    v.modifCut h (A * B) (A * D) = A.full * v.modifCut h B D := by
  unfold modifCut
  (focus (rewrite [a.below.incl_mul d, W.incl_self a, im_mul, im_id, mul_reduce, map_id_mul]; rotate_left; exact le_refl A.full; exact le_trans (im_le_full (W.incl D B)) (Eq.mpr (Eq.trans (congrArg (fun x => x.full ≤ (v.reduce h B).src.full) (tgt_incl_bundle W D B)) (congrArg (fun x => B.full ≤ x.full) (src_reduce v h B))) (le_refl B.full)); try with_reducible rfl))

theorem modif_mul_full (p : 0 ≤ h) (a : W.Bundle A) (b : W.Bundle B)
    (u : U ≤ (v.red h A).full) :
    v.modif h (A * B) (U * B.full) = v.modif h A U * B := by
  have lo : W.Below (v.shift (-h) (A * B)) (v.modif h A U * B) := by
    rw [shift_mul]
    exact (v.below_modif p a U).mul b.below
  have i := v.modif_below p a U
  have eq := v.modif_modifCut p lo (i.mul b.below)
  rwa [v.modifCut_mul_full h i b, v.modifCut_modif p a u] at eq

theorem modif_full_mul (p : 0 ≤ h) (a : W.Bundle A) (b : W.Bundle B)
    (u : U ≤ (v.red h B).full) :
    v.modif h (A * B) (A.full * U) = A * v.modif h B U := by
  have lo : W.Below (v.shift (-h) (A * B)) (A * v.modif h B U) := by
    rw [mul_shift]
    exact a.below.mul (v.below_modif p b U)
  have i := v.modif_below p b U
  have eq := v.modif_modifCut p lo (a.below.mul i)
  rwa [v.modifCut_full_mul h a i, v.modifCut_modif p b u] at eq

theorem modifCut_plus (h) (c : W.Below C A) (d : W.Below D B) :
    v.modifCut h ((Sheet.HasPlus.plus A B)) ((Sheet.HasPlus.plus C D)) =
      (v.red h A).box (v.red h B) (v.modifCut h A C) (v.modifCut h B D) := by
  unfold modifCut
  (focus (rewrite [c.incl_plus d, im_plusP, reduce_plus, map_plus_boxP, tgt_reduce, tgt_reduce]; rotate_left; exact Eq.trans (src_reduce v h A) (Eq.symm (tgt_incl_bundle W C A)); exact Eq.trans (src_reduce v h B) (Eq.symm (tgt_incl_bundle W D B)); exact Bundle.live v c.right; exact Bundle.live v d.right; try with_reducible rfl))

theorem modif_box (p : 0 ≤ h) (a : W.Bundle A) (b : W.Bundle B)
    (u : U ≤ (v.red h A).full) (w : V ≤ (v.red h B).full) :
    v.modif h ((Sheet.HasPlus.plus A B)) ((v.red h A).box (v.red h B) U V) =
      (Sheet.HasPlus.plus (v.modif h A U) (v.modif h B V)) := by
  have lo : W.Below (v.shift (-h) ((Sheet.HasPlus.plus A B))) ((Sheet.HasPlus.plus (v.modif h A U) (v.modif h B V))) := by
    rw [shift_plus]
    exact (v.below_modif p a U).plus (v.below_modif p b V)
  have i := v.modif_below p a U
  have j := v.modif_below p b V
  have eq := v.modif_modifCut p lo (i.plus j)
  rwa [v.modifCut_plus h i j, v.modifCut_modif p a u, v.modifCut_modif p b w] at eq

theorem modif_down {k} (p : 0 ≤ h) (le : h ≤ k) (A U) :
    v.modif k A ((v.down k h A).comap U) = v.modif h A U := by
  unfold modif
  (focus (rewrite [← comap_comp, v.down_reduce p le]; rotate_left; exact Eq.trans (tgt_reduce v k A) (Eq.symm (src_down v k h A)); try with_reducible rfl))

theorem down_modifCut {k} (p : 0 ≤ h) (le : h ≤ k) (A B) :
    (v.down k h A).map (v.modifCut k A B) = v.modifCut h A B := by
  unfold modifCut
  rw [← map_comp, v.down_reduce p le]
section
variable (l u)

theorem latticeCut_le (A B) :
    v.latticeCut l u A B ≤ (v.win l u A).full := by unfold latticeCut; exact le_trans (map_le_full (v.winProj l u A) (W.incl B (v.shift u A)).im) (Eq.mpr (congrArg (fun x => x.full ≤ (v.win l u A).full) (tgt_winProj v l u A)) (le_refl (v.win l u A).full))

theorem latticeOf_eq_modif (A U) :
    v.latticeOf l u A U = v.modif (u-l) (v.shift u A) U := by
  rw [latticeOf, winProj_eq_reduce, modif]

theorem latticeCut_eq_modifCut (A B) :
    v.latticeCut l u A B = v.modifCut (u-l) (v.shift u A) B := by
  rw [latticeCut, winProj_eq_reduce, modifCut]

theorem latticeOf_shift (w : W.Place) (t) (A U) :
    v.latticeOf l u (w.shift t A) (w.shiftCut t U) = w.shift t (v.latticeOf l u A U) := by
  rw [latticeOf_eq_modif, shift_comm, modif_shift, latticeOf_eq_modif]

theorem shift_latticeOf (t) (A U) :
    v.shift t (v.latticeOf l u A U) = v.latticeOf (l+t) (u+t) A (v.shiftCut t U) := by
  rw [latticeOf_eq_modif, ← modif_shift, latticeOf_eq_modif,
      ← shift_add, add_comm t u, add_sub_add_right_eq_sub]

theorem latticeCut_shift (w : W.Place) (t) (A B) :
    v.latticeCut l u (w.shift t A) (w.shift t B) = w.shiftCut t (v.latticeCut l u A B) := by
  rw [latticeCut_eq_modifCut, shift_comm, modifCut_shift, latticeCut_eq_modifCut]

theorem shiftCut_latticeCut (t) (A B) :
    v.shiftCut t (v.latticeCut l u A B) = v.latticeCut (l+t) (u+t) A (v.shift t B) := by
  rw [latticeCut_eq_modifCut, ← modifCut_shift, latticeCut_eq_modifCut,
      ← shift_add, add_comm t u, add_sub_add_right_eq_sub]
end

theorem latticeOf_neg_zero (h A U) : v.latticeOf (-h) 0 A U = v.modif h A U := by
  simp [latticeOf_eq_modif]

theorem latticeCut_neg_zero (h A B) : v.latticeCut (-h) 0 A B = v.modifCut h A B := by
  simp [latticeCut_eq_modifCut]
section
variable (p : l ≤ u) (a : W.Bundle A)
include p a

theorem latticeOf_eq_bandForm (U) :
    v.latticeOf l u A U = W.bandForm (v.shift l A) (v.shift u A) U := by
  rw [latticeOf, winProj_eq_bandProj v p a, bandForm]

theorem latticeCut_eq_bandCut (B) :
    v.latticeCut l u A B = W.bandCut (v.shift l A) (v.shift u A) B := by
  rw [latticeCut, winProj_eq_bandProj v p a, bandCut]

theorem bound_latticeOf (U) :
    v.Bound l u A (v.latticeOf l u A U) := by
  have b := v.shift_mono p a
  rw [v.latticeOf_eq_bandForm p a]
  exact ⟨p,a,b.bandForm_left _, b.bandForm_right _⟩

theorem bundle_latticeOf (U) : W.Bundle (v.latticeOf l u A U) :=
  (v.bound_latticeOf p a U).right

theorem latticeCut_latticeOf (s : U ≤ (v.win l u A).full) :
    v.latticeCut l u A (v.latticeOf l u A U) = U := by
  rw [latticeCut_eq_modifCut, latticeOf_eq_modif]
  rw [win_eq_red] at s
  exact v.modifCut_modif (sub_nonneg.mpr p) (a.shift v _) s

theorem im_latticeOf (U) :
    (W.incl (v.latticeOf l u A U) (v.shift u A)).im = (v.winProj l u A).comap U := by
  rw [v.latticeOf_eq_bandForm p a, (v.shift_mono p a).im_bandForm, v.winProj_eq_bandProj p a]

theorem d_latticeOf (s : U ≤ (v.win l u A).full) :
    W.d (v.latticeOf l u A U) = W.d (v.shift l A) + W.charge U := by
  rw [v.latticeOf_eq_bandForm p a]
  rw [v.win_eq_band p a] at s
  exact (v.shift_mono p a).d_bandForm s

theorem latticeOf_mono (d : U ≤ V) :
    W.Below (v.latticeOf l u A U) (v.latticeOf l u A V) := by
  rw [v.latticeOf_eq_bandForm p a, v.latticeOf_eq_bandForm p a]
  exact (v.shift_mono p a).bandForm_mono d

theorem latticeOf_bot : v.latticeOf l u A ⊥ = v.shift l A := by
  rw [v.latticeOf_eq_bandForm p a, (v.shift_mono p a).bandForm_bot]

theorem latticeOf_full : v.latticeOf l u A (v.win l u A).full = v.shift u A := by
  rw [v.latticeOf_eq_bandForm p a, v.win_eq_band p a, (v.shift_mono p a).bandForm_full]
end
namespace Bound
variable {v} (b : v.Bound l u A B)
include b

theorem latticeOf_latticeCut : v.latticeOf l u A (v.latticeCut l u A B) = B := by
  rw [v.latticeOf_eq_bandForm b.le b.bundle, v.latticeCut_eq_bandCut b.le b.bundle]
  exact b.lo.bandForm_bandCut b.hi

theorem comap_latticeCut :
    (v.winProj l u A).comap (v.latticeCut l u A B) = (W.incl B (v.shift u A)).im := by
  rw [← v.im_latticeOf b.le b.bundle, b.latticeOf_latticeCut]

theorem charge_latticeCut :
    W.charge (v.latticeCut l u A B) = W.d B - W.d (v.shift l A) := by
  rw [v.latticeCut_eq_bandCut b.le b.bundle, b.lo.charge_bandCut b.hi]

theorem latticeCut_le_latticeCut (c : v.Bound l u A C) :
    v.latticeCut l u A B ≤ v.latticeCut l u A C ↔ W.Below B C := by
  rw [v.latticeCut_eq_bandCut b.le b.bundle, v.latticeCut_eq_bandCut b.le b.bundle]
  exact b.hi.bandCut_le_bandCut c.lo c.hi

theorem latticeCut_inj (c : v.Bound l u A C) :
    v.latticeCut l u A B = v.latticeCut l u A C ↔ B = C :=
  ⟨fun e => by rw [← b.latticeOf_latticeCut, e, c.latticeOf_latticeCut], congrArg _⟩
end Bound

theorem below_latticeOf_iff (p : l ≤ u) (b : W.Below B (v.shift u A)) (U) :
    W.Below B (v.latticeOf l u A U) ↔ v.latticeCut l u A B ≤ U := by
  rw [latticeOf_eq_modif, latticeCut_eq_modifCut, v.below_modif_iff (sub_nonneg.mpr p) b]

theorem integral_latticeOf_iff {g} (p : l ≤ u) (i : W.Integral A B g)
    (s : U ≤ (v.win l u A).full) (V) :
    W.Integral (v.latticeOf l u A U) (v.latticeOf l u B V) g ↔
      (v.winArr l u (W.lift A B g)).map U ≤ V := by
  rw [win_eq_red] at s
  rw [latticeOf_eq_modif, latticeOf_eq_modif,
      v.integral_modif_iff (sub_nonneg.mpr p) (i.shift v u) s,
      lift_shift, winArr_eq_redArr]

theorem latticeOf_winDown {m} (p : l ≤ m) (q : m ≤ u) (A U) :
    v.latticeOf l u A ((v.winDown l m u A).comap U) = v.latticeOf m u A U := by
  rw [latticeOf_eq_modif, winDown_eq_down, latticeOf_eq_modif]
  exact v.modif_down (sub_nonneg.mpr q) (sub_le_sub_left p u) _ _

theorem winDown_latticeCut {m} (p : l ≤ m) (q : m ≤ u) (A B) :
    (v.winDown l m u A).map (v.latticeCut l u A B) = v.latticeCut m u A B := by
  rw [winDown_eq_down, latticeCut_eq_modifCut, latticeCut_eq_modifCut]
  exact v.down_modifCut (sub_nonneg.mpr q) (sub_le_sub_left p u) _ _

theorem winUp_latticeCut {m} (q : m ≤ u) (b : W.Below B (v.shift m A)) (l) :
    (v.winUp l m u A).map (v.latticeCut l m A B) = v.latticeCut l u A B := by
  have a := (v.bundle_shift m).mp b.right
  rw [latticeCut, ← map_comp, winUp_winProj, v.step_eq_incl q a,
       map_comp, b.im_trans (v.shift_mono q a), latticeCut]

theorem latticeOf_winUp {m} (p : l ≤ m) (q : m ≤ u) (a : W.Bundle A)
    (s : U ≤ (v.win l m A).full) :
    v.latticeOf l u A ((v.winUp l m u A).map U) = v.latticeOf l m A U := by
  have b := v.bound_latticeOf p a U
  have t := v.winUp_latticeCut q b.hi l
  rw [v.latticeCut_latticeOf p a s] at t
  rw [t, (b.widen le_rfl q).latticeOf_latticeCut]
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.Place
end
end

-- C03.Limit.SpecProof.lean
section
noncomputable section
open Conjectures.Bsd.SeedC03.Coh
open Filter Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.Ultra.PlaceProofs
open Sheet Filter Topology
variable {ι : Type*} [Small.{1} ι] [UPTheory]
variable {U : Ultrafilter ι} {W : ι → Coh} {V : Coh} {L : Ultra U W V}
variable {v : ∀ i, (W i).Place} {w : V.Place}
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable [L.FractionLaws]
variable (p : L.Lines v w) {h : ℝ} (hh : 0 ≤ h) (a : L.BLink)

def Proposal (Y : V.G.Cut) (R : V.C.Cut) : Prop :=
  ∃ X, a.g.Cut X Y ∧ (∀ᶠ i in U, (v i).Dom (a.src i) (X i)) ∧
    (p.red hh a).Cut (fun i => (v i).spec h (a.src i) (X i)) R
variable {p hh a} {b : L.BLink} {Y Y' : V.G.Cut} {R R' : V.C.Cut}

theorem Proposal.host (h : Proposal p hh a Y R) : V.Host a.tgt Y := by
  obtain ⟨_, x, _⟩ := h
  exact a.host_tgt x

theorem Proposal.le (x : Proposal p hh a Y R) :
    R ≤ (w.red h a.tgt).full := by
  obtain ⟨_, _, _, r⟩ := x; exact r.le
variable [L.CutLaws] [∀ i, (W i).Strict]

theorem Proposal.charge (x : Proposal p hh a Y R) :
    V.charge R = w.weight * h * len Y := by
  obtain ⟨X, y, d, c⟩ := x
  refine tendsto_nhds_unique c.charge ((y.len.const_mul (w.weight*h)).congr' ?_)
  filter_upwards [d, p.weight] with i b e
  rw [b.charge_spec hh, e]
variable [L.BundleLaws] [L.ArrowLaws] [V.Strict]

omit [L.BundleLaws] [L.ArrowLaws] in
private theorem Proposal.iso (x : Proposal p hh a Y R) (z : Proposal p hh b Y' R')
    {f} (on : (Sheet.Arr.On f a.tgt b.tgt)) (iso : f.Iso)
    (e : (V.η.arr f).map Y = Y')
    (l : (w.redArr h f).map R ≤ R') :
    (w.redArr h f).map R = R' := by
  have same : len Y = len Y' := by
    have m : (V.η.arr f).Mono := by exact Map.mono_arr V.η (Arr.Iso.mono iso) (Map.dom_all V.η f.src) (Map.dom_all V.η f.tgt)
    rw [← e, m.len_map]
    rw [V.η.src_arr, on.src]; exact x.host.le
  by_contra ne
  have lt := (p.red hh b).tor_tgt.strict.mono_lt z.le (lt_of_le_of_ne l ne)
  rw [Charge.map_mono_arr _ (w.iso_redArr h iso).mono
    ((w.redArr_on h on).src.symm ▸ x.le), x.charge, z.charge, same] at lt
  exact lt_irrefl _ lt

theorem Proposal.map (x : Proposal p hh a Y R) (z : Proposal p hh b Y' R')
    {f} (on : (Sheet.Arr.On f a.tgt b.tgt)) (l : (V.η.arr f).map Y ≤ Y') :
    (w.redArr h f).map R ≤ R' := by
  obtain ⟨c, g, g', k, G, K, iso⟩ := a.span b on
  have mid := G.tgt.trans on.src.symm
  obtain ⟨X, xc, xd, xr⟩ := id x
  obtain ⟨Z, zc, zd, zr⟩ := z
  let T := fun i => ((W i).η.arr (g i)).comap (X i) ⊓ ((W i).η.arr (k i)).comap (Z i)
  have tc : c.g.Cut T ((V.η.arr g').comap Y) := by
    have le : Y ≤ (V.η.arr f).comap Y' :=
      (Arr.map_le_iff_le_comap (by rw [V.η.src_arr, on.src]; exact x.host.le)).mp l
    have cut := (G.eta.comap xc).inf (K.eta.comap zc)
    rw [V.η.arr_compT mid, Arr.comap_comp (by rw [V.η.tgt_arr, V.η.src_arr, mid]),
      inf_eq_left.mpr (Arr.comap_mono _ le)] at cut
    exact cut
  have td : ∀ᶠ i in U, (v i).Dom (c.src i) (T i) := by
    filter_upwards [xd, zd, c.bundle_src, G.host, K.host] with i u v d g k
    exact (u.comap d g).inf (v.comap d k)
  obtain ⟨S, tr⟩ := CutLaws.total (p.red hh c)
    (F := fun i => (v i).spec h (c.src i) (T i))
    (td.mono fun _ d => d.spec_le hh)
  have t : Proposal p hh c ((V.η.arr g').comap Y) S := ⟨T, tc, td, tr⟩
  have gl := ((G.red p hh).map tr).mono xr (by
    filter_upwards [td, xd, G.host] with i d b gi
    exact d.map_spec hh b gi ((Arr.map_mono _ inf_le_left).trans
      (by rw [Arr.map_comap]; exact inf_le_right)))
  have kl := ((K.red p hh).map tr).mono zr (by
    filter_upwards [td, zd, K.host] with i d b ki
    exact d.map_spec hh b ki ((Arr.map_mono _ inf_le_right).trans
      (by rw [Arr.map_comap]; exact inf_le_right)))
  have epi : (V.η.arr g').Epi := by exact Map.epi_arr V.η (Arr.Iso.epi iso) (Map.dom_all V.η g'.src) (Map.dom_all V.η g'.tgt)
  have eq := t.iso x G.on iso
    (epi.map_comap (by rw [V.η.tgt_arr, G.tgt]; exact x.host.le)) gl
  rw [← eq, ← Arr.map_comp, ← w.redArr_comp h mid]
  exact kl

private theorem Proposal.leOf (x : Proposal p hh a Y R) (z : Proposal p hh b Y R')
    (e : a.tgt = b.tgt) : R ≤ R' := by
  have l := x.map z (f := a.tgt.id) (by rw [← e]; exact Arr.on_iff.mpr ⟨Eq.trans (Eq.trans (Ob.src_id a.tgt) e) (Eq.symm e), Eq.trans (Eq.trans (Ob.tgt_id a.tgt) e) (Eq.symm e)⟩)
    (by rw [V.η.arr_idT, Ob.map_id]; exact inf_le_left)
  rwa [w.redArr_id, Ob.map_id, inf_eq_left.mpr x.le] at l

theorem Proposal.unique (x : Proposal p hh a Y R) (z : Proposal p hh b Y R')
    (e : a.tgt = b.tgt) : R = R' :=
  le_antisymm (x.leOf z e) (z.leOf x e.symm)

theorem Proposal.cut (x : Proposal p hh a Y R) {X} (c : a.g.Cut X Y)
    (d : ∀ᶠ i in U, (v i).Dom (a.src i) (X i)) :
    (p.red hh a).Cut (fun i => (v i).spec h (a.src i) (X i)) R := by
  obtain ⟨S, s⟩ := CutLaws.total (p.red hh a)
    (F := fun i => (v i).spec h (a.src i) (X i)) (d.mono fun _ z => z.spec_le hh)
  have e := x.unique (b := a) (R' := S) ⟨X, c, d, s⟩ rfl
  rwa [e]
variable (p hh a)

theorem proposedReg (y : V.Reg a.tgt Y) :
    Proposal p hh a Y (w.spec h a.tgt Y) := by
  obtain ⟨X, k⟩ := a.exists_recover y
  refine ⟨X, k.cut, k.ev.mono fun _ z => z.dom _, ?_⟩
  rw [← y.im_red_inc w hh]
  exact (k.inc.red p hh).im.congr
    (k.ev.mono fun _ z => z.im_red_inc _ hh)

theorem surjRed (l : R ≤ (w.red h a.tgt).full) :
    ∃ F, (p.red hh a).Cut F R := by
  obtain ⟨b, e⟩ := L.surj_tgt (w.bundle_modif hh a.bundle_tgt R)
  let f := V.incl b.tgt a.tgt
  have on : (Sheet.Arr.On f b.tgt a.tgt) := V.incl_bundle_on ..
  obtain ⟨c, g, g', k, G, K, iso⟩ := b.span a on
  have eq : (w.redArr h ((Sheet.Arr.comp f g'))).im = R := by
    rw [w.redArr_comp h (G.tgt.trans on.src.symm),
      (w.iso_redArr h iso).epi.im_comp
        ((w.redArr_on h G.on).tgt.trans (w.redArr_on h on).src.symm),
      ← (w.epi_reduce h b.tgt).im_comp (g := w.redArr h f) (by exact Eq.trans (Eq.trans (Place.tgt_reduce w h b.tgt) (congrArg (fun x => w.red h x) e)) (Eq.symm (Eq.trans (Place.src_redArr w h f) (congrArg (fun x => w.red h x) (Eq.trans (src_incl_bundle V b.tgt a.tgt) e))))),
      w.redArr_reduce h on, Arr.im_comp]
    change w.modifCut h a.tgt b.tgt = R
    rw [e]
    exact w.modifCut_modif hh a.bundle_tgt l
  rw [← eq]
  exact ⟨_, (K.red p hh).im⟩
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.Ultra.PlaceProofs
end
end

-- Cat.UP.Rectangle.lean
section
section
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
open scoped Topology
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.UP
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr
open Conjectures.Bsd.SeedC03.Sheet.Cut
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.UP
variable {ι : Type*} {U : Ultrafilter ι}
variable {C : ι → Sheet} [∀ i, (C i).Length]
variable {X Y Z : ∀ i, (C i).Ob}
variable {A B : ∀ i, (C i).Cut}
variable {f g : ∀ i, (C i).Arr}
variable [∀ i, (C i).Tensor] [∀ i, (C i).Rectangle] [∀ i, (C i).ProductLength]
open Ob Arr Cut

theorem FitsCut.mul (ha : FitsCut U A) (hb : FitsCut U B) :
    FitsCut U (fun i => A i * B i) := by
  induction ha using FitsCut.induction_sup with
  | sup _ _ _ _ h k =>
    simp only [sup_mul_cut]
    exact h.sup k
  | single X A hx a =>
    induction hb using FitsCut.induction_sup with
    | sup _ _ _ _ h k =>
      simp only [mul_sup_cut]
      exact h.sup k
    | single Y B hy b =>
      exact (hx.mul hy).cut ((a.and b).mono fun _ h => mul_le_full h.1 h.2)
variable [Small.{1} ι] [UPTheory]
variable [∀ i, (C i).Reg]

instance instRectangle : (UP U C).Rectangle :=
  regRectangle _

theorem cut_one : cut U (C := C) (fun _ => 1) = 1 := by
  simp_rw [← full_one, cut_full fits_one, ob_one]

theorem cut_mul (ha : FitsCut U A) (hb : FitsCut U B) :
    cut U (fun i => A i * B i) = cut U A * cut U B := by
  induction ha using FitsCut.induction_sup with
  | sup _ _ a b h k =>
    simp only [sup_mul_cut]
    rw [cut_sup (a.mul hb) (b.mul hb), cut_sup a b, h, k, sup_mul_cut]
  | single X A hx a =>
    induction hb using FitsCut.induction_sup with
    | sup _ _ b c h k =>
      simp only [mul_sup_cut]
      rw [cut_sup ((hx.cut a).mul b) ((hx.cut a).mul c), cut_sup b c, h, k, mul_sup_cut]
    | single Y B hy b =>
      rw [← im_arr_incl hx a, ← im_arr_incl hy b, ← im_mul, ← arr_mul hx.incl hy.incl,
        ← cut_im (hx.incl.mul hy.incl)]
      exact cut_congr ((a.and b).mono fun i h => by rw [im_mul, im_incl h.1, im_incl h.2])

instance : (UP U C).ProductLength where
  len_one := by
    rw [← full_one, ← ob_one]
    exact tendsto_nhds_unique (ob_rk fits_one)
      (tendsto_const_nhds.congr fun _ => by rw [Ob.rk, full_one, ProductLength.len_one])
  len_mul hx hy := by
    obtain ⟨f, _, rfl⟩ := exists_im hx
    obtain ⟨g, _, rfl⟩ := exists_im hy
    rw [← im_mul]
    exact tensor_length f g
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.UP
end
end
end

-- Cat.Maps.Hom.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr
open Conjectures.Bsd.SeedC03.Sheet.Map
open Conjectures.Bsd.SeedC03.Sheet.Map.Link
open Conjectures.Bsd.SeedC03.Sheet.Arr.Iso
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
open Ob Arr
variable {C D : Sheet}
namespace Map
variable (F : C.Map D) {X Y Z : C.Ob}

def hom (d : F.Dom X) (e : F.Dom Y) : X.Hom Y →+ (F.ob X).Hom (F.ob Y) where
  toFun f := ⟨F.arr f.arr, F.arr_on f.on⟩
  map_zero' := Hom.ext (F.arr_zero d e)
  map_add' f g := Hom.ext (F.arr_add (f.par g) (by exact Eq.mpr (congrArg (fun x => F.1 x) (Hom.src_arr f)) d) (by exact Eq.mpr (congrArg (fun x => F.1 x) (Hom.tgt_arr f)) e))

@[simp] theorem arr_hom (d : F.Dom X) (e : F.Dom Y) (f : X.Hom Y) :
    (F.hom d e f).arr = F.arr f.arr := rfl

theorem hom_comp (d : F.Dom X) (e : F.Dom Y) (k : F.Dom Z) (g : Y.Hom Z) (f : X.Hom Y) :
    F.hom d k (g.comp f) = (F.hom e k g).comp (F.hom d e f) :=
  Hom.ext (F.arr_comp (by exact Eq.trans (Hom.tgt_arr f) (Eq.symm (Hom.src_arr g))) (by exact Eq.mpr (congrArg (fun x => F.1 x) (Hom.src_arr f)) d) (by exact Eq.mpr (congrArg (fun x => F.1 x) (Hom.tgt_arr f)) e) (by exact Eq.mpr (congrArg (fun x => F.1 x) (Hom.tgt_arr g)) k))

theorem hom_injective [F.Faithful] (d : F.Dom X) (e : F.Dom Y) :
    Function.Injective (F.hom d e) := by
  intro f g h
  apply Hom.ext
  (focus (rewrite [← F.arr_inj, ← F.arr_hom d e, ← F.arr_hom d e, h]; rotate_left; exact par_iff.mpr ⟨Eq.trans (Hom.src_arr f) (Eq.symm (Hom.src_arr g)), Eq.trans (Hom.tgt_arr f) (Eq.symm (Hom.tgt_arr g))⟩; exact Eq.mpr (congrArg (fun x => F.1 x) (Hom.src_arr f)) d; exact Eq.mpr (congrArg (fun x => F.1 x) (Hom.tgt_arr f)) e; try with_reducible rfl))

theorem hom_surjective [F.Full] (d : F.Dom X) (e : F.Dom Y) :
    Function.Surjective (F.hom d e) := by
  intro g
  obtain ⟨f, t, h⟩ := F.arr_surj d e g.on
  exact ⟨⟨f, t⟩, Hom.ext h⟩

def mapEnd (d : F.Dom X) : X.End →+* (F.ob X).End where
  __ := F.hom d d
  map_one' := Hom.ext (F.arr_id d)
  map_mul' := F.hom_comp d d d

@[simp] theorem arr_mapEnd (d : F.Dom X) (f : X.End) :
    (F.mapEnd d f).arr = F.arr f.arr := rfl

theorem mapEnd_injective [F.Faithful] (d : F.Dom X) :
    Function.Injective (F.mapEnd d) := F.hom_injective d d

theorem mapEnd_surjective [F.Full] (d : F.Dom X) :
    Function.Surjective (F.mapEnd d) := F.hom_surjective d d

def endEquiv [F.Faithful] [F.Full] (d : F.Dom X) : X.End ≃+* (F.ob X).End :=
  RingEquiv.ofBijective (F.mapEnd d) ⟨F.mapEnd_injective d, F.mapEnd_surjective d⟩

@[simp] theorem endEquiv_apply [F.Faithful] [F.Full] (d : F.Dom X) (f : X.End) :
    F.endEquiv d f = F.mapEnd d f := rfl
namespace Link
variable {F} (l m n : F.Link)

def hom : l.src.Hom m.src →+ l.tgt.Hom m.tgt where
  toFun f := ⟨l.arr m f.arr, l.arr_on m _⟩
  map_zero' := Hom.ext (l.arr_zero m)
  map_add' f g := Hom.ext (l.arr_add m f.on g.on)

@[simp] theorem arr_hom (f : l.src.Hom m.src) :
    (l.hom m f).arr = l.arr m f.arr := rfl

theorem hom_comp (g : m.src.Hom n.src) (f : l.src.Hom m.src) :
    l.hom n (g.comp f) = (m.hom n g).comp (l.hom m f) :=
  Hom.ext (l.arr_comp m n f.on g.on)

theorem hom_injective [F.Faithful] : Function.Injective (l.hom m) := by
  intro f g h
  apply Hom.ext
  rw [← l.arr_inj m f.on g.on, ← arr_hom, ← arr_hom, h]

theorem hom_surjective [F.Full] : Function.Surjective (l.hom m) := by
  intro g
  obtain ⟨f, t, h⟩ := l.arr_surj m g.on
  exact ⟨⟨f, t⟩, Hom.ext h⟩

def mapEnd : l.src.End →+* l.tgt.End where
  __ := l.hom l
  map_one' := Hom.ext l.arr_id
  map_mul' := l.hom_comp l l

@[simp] theorem arr_mapEnd (f : l.src.End) :
    (l.mapEnd f).arr = l.arr l f.arr := rfl

theorem mapEnd_injective [F.Faithful] : Function.Injective l.mapEnd := l.hom_injective l

theorem mapEnd_surjective [F.Full] : Function.Surjective l.mapEnd := l.hom_surjective l

def endEquiv [F.Faithful] [F.Full] : l.src.End ≃+* l.tgt.End :=
  RingEquiv.ofBijective l.mapEnd ⟨l.mapEnd_injective, l.mapEnd_surjective⟩

@[simp] theorem endEquiv_apply [F.Faithful] [F.Full] (f : l.src.End) :
    l.endEquiv f = l.mapEnd f := rfl
end Link
end Map
namespace Arr.Iso
variable {X Y : C.Ob} {i : C.Arr}

def conjEnd (h : i.Iso) (t : (Sheet.Arr.On i X Y)) : X.End ≃+* Y.End :=
  (⟨X, Y, trivial, i, t, h⟩ : C.idMap.Link).endEquiv

@[simp] theorem arr_conjEnd (h : i.Iso) (t : (Sheet.Arr.On i X Y)) (f : X.End) :
    (h.conjEnd t f).arr = (Sheet.Arr.comp i ((Sheet.Arr.comp f.arr i.inv))) := rfl

@[simp] theorem arr_conjEnd_symm (h : i.Iso) (t : (Sheet.Arr.On i X Y)) (g : Y.End) :
    ((h.conjEnd t).symm g).arr = (Sheet.Arr.comp i.inv ((Sheet.Arr.comp g.arr i))) := by
  obtain ⟨f, rfl⟩ := (h.conjEnd t).surjective g
  (focus (rewrite [RingEquiv.symm_apply_apply, arr_conjEnd, comp_assoc, comp_assoc,
    h.inv_comp, comp_id, ← comp_assoc, h.inv_comp, id_comp]; rotate_left; exact Eq.trans (Hom.tgt_arr f) (Eq.symm (on_iff.mp t).left); exact Eq.trans (Hom.src_arr f) (Eq.symm (on_iff.mp t).left); try with_reducible rfl))
end Arr.Iso
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
end
end
end

-- Cat.Linear.Map.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr
open Conjectures.Bsd.SeedC03.Sheet.Map
open Conjectures.Bsd.SeedC03.Sheet.Map.Link
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
open Ob Arr
universe u v w
variable {K : Type u} [Field K] {L : Type v} [Field L] {R : Type w} [Field R]
variable {C D E : Sheet}
namespace Map
variable {X Y : C.Ob} {f : C.Arr}
namespace SemiLinear
variable {F : C.Map D} [C.Linear K] [D.Linear L]
variable {σ : K →+* L}

theorem arr_sca (h : F.SemiLinear σ) (d : F.Dom X) (a : K) :
    F.arr (X.sca a) = (F.ob X).sca (σ a) := h X d a

theorem arr_smul (h : F.SemiLinear σ) (a : K) (d : F.Dom f.src) (e : F.Dom f.tgt) :
    F.arr (a • f) = σ a • F.arr f := by
  (focus (rewrite [← sca_comp a (rfl : f.tgt = _), arr_comp, h.arr_sca, sca_comp]; rotate_left; exact F.tgt_arr f; exact e; exact Eq.symm (src_sca f.tgt a); exact d; exact e; exact Eq.mpr (congrArg (fun x => F.1 x) (tgt_sca f.tgt a)) e; try with_reducible rfl))

theorem link_sca (h : F.SemiLinear σ) (l : F.Link) (a : K) :
    l.arr l (l.src.sca a) = l.tgt.sca (σ a) := by
  apply Link.arr_eq _ _ (by exact src_sca l.src a) (by exact src_sca l.tgt (σ a))
  (focus (rewrite [h.arr_sca, sca_comp, comp_sca]; rotate_left; exact Link.src_iso l; exact Link.tgt_iso l; exact l.dom; try with_reducible rfl))

theorem link_smul (h : F.SemiLinear σ) (l m : F.Link) (a : K)
    (t : (Sheet.Arr.On f l.src m.src)) :
    l.arr m (a • f) = σ a • l.arr m f := by
  (focus (rewrite [← sca_comp a t.tgt, Link.arr_comp _ m, h.link_sca, sca_comp]; rotate_left; exact Link.tgt_arr l m f; exact on_iff.mpr ⟨(on_iff.mp t).left, (on_iff.mp t).right⟩; exact on_iff.mpr ⟨src_sca m.src a, tgt_sca m.src a⟩; try with_reducible rfl))

theorem comp [E.Linear R] {G : D.Map E} {τ : L →+* R}
    (k : G.SemiLinear τ) (h : F.SemiLinear σ) :
    (G.comp F).SemiLinear (τ.comp σ) := by
  intro X d a
  (focus (rewrite [comp_arr, h.arr_sca, k.arr_sca, comp_ob, RingHom.comp_apply]; rotate_left; exact ((comp_dom G F X).mp d).right; exact ((comp_dom G F X).mp d).left; try with_reducible rfl))
end SemiLinear
section
variable (F : C.Map D) [C.Linear K] [D.Linear K]

theorem linear_iff : F.Linear K ↔ F.SemiLinear (RingHom.id K) :=
  ⟨fun h => h.sca, fun h => ⟨h⟩⟩

variable (K) in
theorem semiLinear_id [F.Linear K] :
    F.SemiLinear (RingHom.id K) := F.linear_iff.mp inferInstance
variable [F.Linear K]

theorem arr_sca (d : F.Dom X) (a : K) :
    F.arr (X.sca a) = (F.ob X).sca a := Linear.sca X d a

theorem arr_smul (a : K) (d : F.Dom f.src) (e : F.Dom f.tgt) :
    F.arr (a • f) = a • F.arr f := (F.semiLinear_id K).arr_smul a d e
variable {F}

theorem Link.arr_sca (l : F.Link) (a : K) :
    l.arr l (l.src.sca a) = l.tgt.sca a := (F.semiLinear_id K).link_sca l a

theorem Link.arr_sca_of (l : F.Link) (h : X = l.src) (a : K) :
    l.arr l (X.sca a) = l.tgt.sca a := by subst X; exact l.arr_sca a

theorem Link.arr_smul (l m : F.Link) (a : K) (t : (Sheet.Arr.On f l.src m.src)) :
    l.arr m (a • f) = a • l.arr m f := (F.semiLinear_id K).link_smul l m a t
variable (K F)

def linearHom (d : F.Dom X) (e : F.Dom Y) :
    X.Hom Y →ₗ[K] (F.ob X).Hom (F.ob Y) where
  __ := F.hom d e
  map_smul' a f := Hom.ext (F.arr_smul a (by exact Eq.mpr (congrArg (fun x => F.1 x) (Hom.src_arr f)) d) (by exact Eq.mpr (congrArg (fun x => F.1 x) (Hom.tgt_arr f)) e))

def mapEndAlg (d : F.Dom X) : X.End →ₐ[K] (F.ob X).End where
  __ := F.mapEnd d
  commutes' a := Hom.ext (F.arr_sca d a)

@[simp] theorem arr_linearHom (d : F.Dom X) (e : F.Dom Y) (f : X.Hom Y) :
    (F.linearHom K d e f).arr = F.arr f.arr := rfl

@[simp] theorem arr_mapEndAlg (d : F.Dom X) (f : X.End) :
    (F.mapEndAlg K d f).arr = F.arr f.arr := rfl
namespace Link
variable {F}

def linearHom (l m : F.Link) : l.src.Hom m.src →ₗ[K] l.tgt.Hom m.tgt where
  __ := l.hom m
  map_smul' a f := Hom.ext (l.arr_smul m a f.on)

def mapEndAlg (l : F.Link) : l.src.End →ₐ[K] l.tgt.End where
  __ := l.mapEnd
  commutes' a := Hom.ext (l.arr_sca a)

@[simp] theorem arr_linearHom (l m : F.Link) (f : l.src.Hom m.src) :
    (l.linearHom K m f).arr = l.arr m f.arr := rfl

@[simp] theorem arr_mapEndAlg (l : F.Link) (f : l.src.End) :
    (l.mapEndAlg K f).arr = l.arr l f.arr := rfl
end Link

instance [E.Linear K] (G : D.Map E) [G.Linear K] : (G.comp F).Linear K where
  sca _ _ _ := by (focus (rewrite [comp_arr, F.arr_sca, G.arr_sca, comp_ob]; rotate_left; (expose_names; exact ((comp_dom G F x).mp h).right); (expose_names; exact ((comp_dom G F x).mp h).left); try with_reducible rfl))
end

instance [C.Linear K] (P : C.Ob → Prop) [AdditiveDomain P] : (inclusion P).Linear K where
  sca _ _ _ := rfl

instance [C.Linear ℚ] [D.Linear ℚ] (F : C.Map D) : F.Linear ℚ where
  sca X d a := by
    have h : (F.mapEnd d).comp (algebraMap ℚ X.End) =
        algebraMap ℚ (F.ob X).End := Subsingleton.elim _ _
    exact congrArg (fun r : ℚ →+* (F.ob X).End => (r a).arr) h
variable (F : C.Map D) [F.PP] [F.Total] [F.Reflects] [F.Full]

def pullCenterOne (z : D.Center) : C.Center where
  app X := F.liftArr X X (z.app (F.ob X))
  on _ := by (expose_names; exact on_iff.mpr ⟨src_liftArr F x x (z.app (F.ob x)), tgt_liftArr F x x (z.app (F.ob x))⟩)
  natural f := by
    (focus (rewrite [← F.arr_inj, arr_comp, arr_comp, arr_liftArr, arr_liftArr, z.natural_on
      (F.arr_on f.on_self)]; rotate_left; exact dom_all F f.tgt; exact dom_all F f.tgt; exact on_iff.mpr ⟨Center.src_app z (F.ob f.tgt), Center.tgt_app z (F.ob f.tgt)⟩; exact dom_all F f.src; exact dom_all F f.src; exact on_iff.mpr ⟨Center.src_app z (F.ob f.src), Center.tgt_app z (F.ob f.src)⟩; exact Eq.symm (src_liftArr F f.tgt f.tgt (z.app (F.ob f.tgt))); exact dom_all F f.src; exact dom_all F f.tgt; exact dom_all F (liftArr F f.tgt f.tgt (z.app (F.ob f.tgt))).tgt; exact tgt_liftArr F f.src f.src (z.app (F.ob f.src)); exact dom_all F (liftArr F f.src f.src (z.app (F.ob f.src))).src; exact dom_all F (liftArr F f.src f.src (z.app (F.ob f.src))).tgt; exact dom_all F f.tgt; exact par_iff.mpr ⟨Eq.trans (Eq.trans (src_comp f (liftArr F f.src f.src (z.app (F.ob f.src)))) (src_liftArr F f.src f.src (z.app (F.ob f.src)))) (Eq.symm (src_comp (liftArr F f.tgt f.tgt (z.app (F.ob f.tgt))) f)), Eq.trans (tgt_comp f (liftArr F f.src f.src (z.app (F.ob f.src)))) (Eq.symm (Eq.trans (tgt_comp (liftArr F f.tgt f.tgt (z.app (F.ob f.tgt))) f) (tgt_liftArr F f.tgt f.tgt (z.app (F.ob f.tgt)))))⟩; exact dom_all F (f.comp (liftArr F f.src f.src (z.app (F.ob f.src)))).src; exact dom_all F (f.comp (liftArr F f.src f.src (z.app (F.ob f.src)))).tgt; try with_reducible rfl))
  stable X U u := by
    (focus (rewrite [← F.cut_le_cut (F.dom_all X), cut_map, arr_liftArr]; rotate_left; exact dom_all F X; exact dom_all F X; exact on_iff.mpr ⟨Center.src_app z (F.ob X), Center.tgt_app z (F.ob X)⟩; exact dom_all F (liftArr F X X (z.app (F.ob X))).src; exact dom_all F (liftArr F X X (z.app (F.ob X))).tgt; exact le_trans u (Eq.mpr (congrArg (fun x => X.full ≤ x.full) (src_liftArr F X X (z.app (F.ob X)))) (le_refl X.full)); exact le_trans (map_le_full (liftArr F X X (z.app (F.ob X))) U) (Eq.mpr (congrArg (fun x => x.full ≤ X.full) (tgt_liftArr F X X (z.app (F.ob X)))) (le_refl X.full)); exact u; try with_reducible rfl))
    exact z.stable _ _ (by exact cut_le_full F (dom_all F X) u)

theorem arr_pullCenterOne (z : D.Center) (X : C.Ob) :
    F.arr ((F.pullCenterOne z).app X) = z.app (F.ob X) :=
  F.arr_liftArr (by exact dom_all F X) (by exact dom_all F X) (by exact on_iff.mpr ⟨Center.src_app z (F.ob X), Center.tgt_app z (F.ob X)⟩)

def pullCenter : D.Center →+* C.Center where
  toFun := F.pullCenterOne
  map_zero' := Center.ext fun _ => by
    (focus (rewrite [← F.arr_inj, arr_pullCenterOne, Center.zero_app, Center.zero_app, arr_zero]; rotate_left; (expose_names; exact dom_all F x); (expose_names; exact dom_all F x); (expose_names; exact par_iff.mpr ⟨Eq.trans (Center.src_app (pullCenterOne F 0) x) (Eq.symm (Center.src_app 0 x)), Eq.trans (Center.tgt_app (pullCenterOne F 0) x) (Eq.symm (Center.tgt_app 0 x))⟩); (expose_names; exact dom_all F ((pullCenterOne F 0).app x).src); (expose_names; exact dom_all F ((pullCenterOne F 0).app x).tgt); try with_reducible rfl))
  map_one' := Center.ext fun _ => by
    (focus (rewrite [← F.arr_inj, arr_pullCenterOne, Center.one_app, Center.one_app, arr_id]; rotate_left; (expose_names; exact dom_all F x); (expose_names; exact par_iff.mpr ⟨Eq.trans (Center.src_app (pullCenterOne F 1) x) (Eq.symm (Center.src_app 1 x)), Eq.trans (Center.tgt_app (pullCenterOne F 1) x) (Eq.symm (Center.tgt_app 1 x))⟩); (expose_names; exact dom_all F ((pullCenterOne F 1).app x).src); (expose_names; exact dom_all F ((pullCenterOne F 1).app x).tgt); try with_reducible rfl))
  map_add' _ _ := Center.ext fun _ => by
    (focus (rewrite [← F.arr_inj, arr_pullCenterOne, Center.add_app, Center.add_app, arr_add,
      arr_pullCenterOne, arr_pullCenterOne]; rotate_left; (expose_names; exact par_iff.mpr ⟨Eq.trans (Center.src_app (pullCenterOne F x) x_2) (Eq.symm (Center.src_app (pullCenterOne F x_1) x_2)), Eq.trans (Center.tgt_app (pullCenterOne F x) x_2) (Eq.symm (Center.tgt_app (pullCenterOne F x_1) x_2))⟩); (expose_names; exact dom_all F ((pullCenterOne F x).app x_2).src); (expose_names; exact dom_all F ((pullCenterOne F x).app x_2).tgt); (expose_names; exact par_iff.mpr ⟨Eq.trans (Center.src_app (pullCenterOne F (x + x_1)) x_2) (Eq.symm (Center.src_app (pullCenterOne F x + pullCenterOne F x_1) x_2)), Eq.trans (Center.tgt_app (pullCenterOne F (x + x_1)) x_2) (Eq.symm (Center.tgt_app (pullCenterOne F x + pullCenterOne F x_1) x_2))⟩); (expose_names; exact dom_all F ((pullCenterOne F (x + x_1)).app x_2).src); (expose_names; exact dom_all F ((pullCenterOne F (x + x_1)).app x_2).tgt); try with_reducible rfl))
  map_mul' _ _ := Center.ext fun _ => by
    (focus (rewrite [← F.arr_inj, arr_pullCenterOne, Center.mul_app, Center.mul_app, arr_comp,
      arr_pullCenterOne, arr_pullCenterOne]; rotate_left; (expose_names; exact Eq.trans (Center.tgt_app (pullCenterOne F x_1) x_2) (Eq.symm (Center.src_app (pullCenterOne F x) x_2))); (expose_names; exact dom_all F ((pullCenterOne F x_1).app x_2).src); (expose_names; exact dom_all F ((pullCenterOne F x_1).app x_2).tgt); (expose_names; exact dom_all F ((pullCenterOne F x).app x_2).tgt); (expose_names; exact par_iff.mpr ⟨Eq.trans (Center.src_app (pullCenterOne F (x * x_1)) x_2) (Eq.symm (Center.src_app (pullCenterOne F x * pullCenterOne F x_1) x_2)), Eq.trans (Center.tgt_app (pullCenterOne F (x * x_1)) x_2) (Eq.symm (Center.tgt_app (pullCenterOne F x * pullCenterOne F x_1) x_2))⟩); (expose_names; exact dom_all F ((pullCenterOne F (x * x_1)).app x_2).src); (expose_names; exact dom_all F ((pullCenterOne F (x * x_1)).app x_2).tgt); try with_reducible rfl))

theorem arr_pullCenter (z : D.Center) (X : C.Ob) :
    F.arr ((F.pullCenter z).app X) = z.app (F.ob X) := F.arr_pullCenterOne ..

variable {F} in
theorem Link.arr_pullCenter (l : F.Link) (z : D.Center) :
    l.arr l ((F.pullCenter z).app l.src) = z.app l.tgt := by
  apply Link.arr_eq _ _ (by exact Center.src_app ((pullCenter F) z) l.src) (by exact Center.src_app z l.tgt)
  rw [F.arr_pullCenter, z.natural_on l.iso_on]
variable (K) [D.Linear K]

abbrev pullLinear : C.Linear K :=
  Sheet.Linear.ofScalar (F.pullCenter.comp (D.scalar K))

theorem linear_pull : let := F.pullLinear K; F.Linear K :=
  let := F.pullLinear K
  ⟨fun X _ a => F.arr_pullCenter (D.scalar K a) X⟩
end Map
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
end
end
end

-- Cat.UP.LinkTensor.lean
section
section
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
open scoped Topology
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Map
open Conjectures.Bsd.SeedC03.Sheet.UP
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map.UPLink
variable {ι : Type*} {U : Ultrafilter ι}
variable {C : ι → Sheet} [∀ i, (C i).Length]
variable {X Y Z : ∀ i, (C i).Ob}
variable {A B : ∀ i, (C i).Cut}
variable {f g : ∀ i, (C i).Arr}
variable [Small.{1} ι] [UPTheory]
open Sheet.UP
variable {D : Sheet} {F : (UP U C).Map D} {l m n p : F.UPLink}
variable {a b : D.Arr} {u v : D.Cut}
variable [∀ i, (C i).Reg]
section
variable {K : Type*} [Field K] [∀ i, (C i).Linear K] [D.Linear K] [F.Linear K]

theorem Arr.sca (l : F.UPLink) (c : K) :
    l.Arr l (fun i => (l.src i).sca c) (l.tgt.sca c) := by
  refine arr_of _ _ (.of_forall fun _ => by (expose_names; exact Arr.on_iff.mpr ⟨Ob.src_sca (l.src x) c, Ob.tgt_sca (l.src x) c⟩)) ?_
  rw [UP.arr_sca l.fits]
  exact Link.arr_sca ..

theorem Arr.smul (h : l.Arr m f a) (c : K) :
    l.Arr m (fun i => c • f i) (c • a) := by
  refine arr_of _ _ (h.host.mono fun i hi => by exact Arr.on_iff.mpr ⟨Eq.trans (Arr.src_smul c (f i)) (Arr.on_iff.mp hi).left, Eq.trans (Arr.tgt_smul c (f i)) (Arr.on_iff.mp hi).right⟩) ?_
  rw [UP.arr_smul h.fits, Link.arr_smul _ _ _ h.up_on, h.transport]
end
variable [∀ i, (C i).Tensor] [∀ i, (C i).Rectangle] [∀ i, (C i).ProductLength]
variable [D.Tensor]
section
variable [F.Sym]

theorem commute_of_apart (l m : F.UPLink)
    (s : ∀ i, (l.src i).Apart (m.src i)) (t : l.tgt.Apart m.tgt) : Commute l m := by
  apply ext_link
  · exact funext fun i => (s i).eq
  · rw [toLink_mul, toLink_mul]
    exact Link.commute_of_apart _ _ (ob_apart l.fits m.fits (.of_forall s)) t
variable [D.Rectangle] [F.PP]

theorem Cut.one : (1 : F.UPLink).Cut (fun _ => 1) 1 := by
  simpa only [src_one, tgt_one, Ob.full_one] using Cut.full (1 : F.UPLink)

theorem Cut.mul [F.Rect] (h : l.Cut A u) (k : m.Cut B v) :
    (l * m).Cut (fun i => A i * B i) (u * v) := by
  refine cut_of _ ((h.host.and k.host).mono fun _ t => Sheet.Cut.mul_le_full t.1 t.2) ?_
  rw [UP.cut_mul h.fits k.fits, toLink_mul, Link.cut_mul _ _ h.up_le k.up_le,
    h.transport, k.transport]
end
variable [∀ i, (C i).Tag] [D.Tag]

def tag (l : F.UPLink) (r : ℝ) : F.UPLink where
  src i := (l.src i).tag r
  tgt := l.tgt.tag r
  fits := l.fits.tag r
  dom := by rw [UP.ob_tag l.fits]; exact F.dom_tag l.dom _
  iso := (l.toLink.tag r).iso
  iso_on := by
    simpa only [Link.src_tag, Link.tgt_tag, src_toLink, tgt_toLink, UP.ob_tag l.fits]
      using (l.toLink.tag r).iso_on
  isIso := Link.isIso _

@[simp] theorem src_tag (l : F.UPLink) (r : ℝ) :
    (l.tag r).src = fun i => (l.src i).tag r := rfl

@[simp] theorem tgt_tag (l : F.UPLink) (r : ℝ) :
    (l.tag r).tgt = l.tgt.tag r := rfl

@[simp] theorem toLink_tag (l : F.UPLink) (r : ℝ) :
    (l.tag r).toLink = l.toLink.tag r :=
  Link.ext (by simp [UP.ob_tag l.fits]) rfl

theorem Arr.enter (l : F.UPLink) (r : ℝ) :
    l.Arr (l.tag r) (fun i => (l.src i).enter r) (l.tgt.enter r) := by
  refine arr_of _ _ (.of_forall fun _ => Ob.enter_on ..) ?_
  rw [UP.arr_enter l.fits, toLink_tag]
  exact Link.arr_enter ..

theorem eq_tag {r : ℝ} (h : m.src = fun i => (l.src i).tag r)
    (e : l.Arr m (fun i => (l.src i).enter r) (l.tgt.enter r)) :
    m = l.tag r :=
  eq_of_epi h e (Arr.enter ..) (by exact Arr.Iso.epi (Ob.iso_enter l.tgt r))

theorem tag_commute [F.Sym] (l m : F.UPLink) {r s : ℝ} (h : r ≠ s) :
    Commute (l.tag r) (m.tag s) :=
  commute_of_apart _ _ (fun _ => Ob.tag_apart _ _ h) (Ob.tag_apart _ _ h)
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map.UPLink
end
end
end

-- C03.Limit.PlaceProof.lean
section
noncomputable section
open Conjectures.Bsd.SeedC03.Coh
open Filter Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.Ultra.PlaceProofs
open Sheet Filter Topology
section
variable {ι : Type*} [Small.{1} ι] [UPTheory]
variable {U : Ultrafilter ι} {W : ι → Coh} {V : Coh} {L : Ultra U W V}
variable {v : ∀ i, (W i).Place} {w : V.Place}
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable [L.FractionLaws]
variable (p : L.Lines v w) {h k : ℝ} {hh : 0 ≤ h} {a b : L.BLink}
variable {Y Y' : V.G.Cut} {R R' S : V.C.Cut}

private def chosen (h : ℝ) (A : V.C.Ob) (Y : V.G.Cut) : V.C.Cut :=
  Classical.epsilon fun R => ∃ (hh : 0 ≤ h) (a : L.BLink),
    A = a.tgt ∧ Proposal p hh a Y R

private def Accepts : Prop :=
  ∀ {h : ℝ} {hh : 0 ≤ h} {a : L.BLink} {Y R},
    Proposal p hh a Y R → w.spec h a.tgt Y = R
variable {p}
variable [∀ i, (W i).Strict] [V.Strict] [L.CutLaws]

private theorem Proposal.mul (x : Proposal p hh a Y R) (y : Proposal p hh b Y' R') :
    Proposal p hh (a * b) (Y * Y') (R * R') := by
  obtain ⟨X, xc, xd, xr⟩ := x
  obtain ⟨Z, yc, yd, yr⟩ := y
  refine ⟨X*Z, xc.mul yc, (xd.and yd).mono fun _ q => q.1.mul q.2, ?_⟩
  rw [← p.red_mul_red]
  exact (xr.mul yr).congr ((xd.and yd).mono fun _ q => (q.1.spec_mul hh q.2).symm)
variable [L.ArrowLaws]

private theorem Proposal.down (x : Proposal p hh a Y R) (hk : 0 ≤ k) (l : k ≤ h) :
    Proposal p hk a Y ((w.down h k a.tgt).map R) := by
  obtain ⟨X, xc, xd, xr⟩ := x
  exact ⟨X, xc, xd, ((p.arr_down hk l a).map xr).congr
    (xd.mono fun _ q => q.down_spec hk l)⟩
variable [L.BundleLaws]

private theorem Proposal.exchange (x : Proposal p hh a Y R)
    (b : L.BLink) (s : S ≤ (w.red h b.tgt).full) :
    R * (w.red h b.tgt).full ⊓ (w.red h a.tgt).full * S = R * S ∧
    V.charge (R * S) = len Y * V.charge S := by
  obtain ⟨X, xc, xd, xr⟩ := x
  obtain ⟨F, f⟩ := surjRed p hh b s
  have ev := (xd.and b.bundle_src).and f.host
  constructor
  · exact ((xr.mul (TLink.Cut.full (p.red hh b))).inf
      ((TLink.Cut.full (p.red hh a)).mul f)).eq_of (xr.mul f)
        (ev.mono fun _ q => q.1.1.exchange hh q.1.2 q.2)
  · exact tendsto_nhds_unique (xr.mul f).charge ((xc.len.mul f.charge).congr'
      (ev.mono fun _ q => (q.1.1.charge_mul hh q.1.2 q.2).symm))

private theorem Proposal.chosen_eq (x : Proposal p hh a Y R) :
    chosen p h a.tgt Y = R := by
  have t : ∃ (hh : 0 ≤ h) (b : L.BLink),
      a.tgt = b.tgt ∧ Proposal p hh b Y (chosen p h a.tgt Y) := by
    unfold chosen
    exact Classical.epsilon_spec (show ∃ R', ∃ (hh : 0 ≤ h) (b : L.BLink),
      a.tgt = b.tgt ∧ Proposal p hh b Y R' from ⟨R, hh, a, rfl, x⟩)
  obtain ⟨_, _, e, z⟩ := t
  exact z.unique x e.symm

private theorem getAccepts (p : L.Lines v w) :
    ∃ (w' : V.Place) (p' : L.Lines v w'), Accepts p' := by
  let w' := { w with
    spec := chosen p
    spec_reg := by
      intro h A X hk x
      obtain ⟨a, rfl⟩ := L.surj_tgt x.bundle
      exact (proposedReg p hk a x).chosen_eq.trans (w.spec_reg hk x)
  }
  exact ⟨w', ⟨p.weight, p.pass⟩, fun {_ hh _ _ _} x => Proposal.chosen_eq (hh := hh) (p := p) x⟩
variable (acc : Accepts p) (e : ∀ᶠ i in U, (v i).Extended)
include acc e

omit [V.Strict] [L.BundleLaws] [L.ArrowLaws] in
private theorem total (hh : 0 ≤ h) (a : L.BLink) (y : V.Host a.tgt Y) :
    Proposal p hh a Y (w.spec h a.tgt Y) := by
  obtain ⟨X, xc⟩ := a.cut_surj y
  have xd := (e.and (a.host_src xc)).mono fun _ q => q.1.dom q.2
  obtain ⟨R, r⟩ := CutLaws.total (p.red hh a)
    (F := fun i => (v i).spec h (a.src i) (X i)) (xd.mono fun _ z => z.spec_le hh)
  have z : Proposal p hh a Y R := ⟨X, xc, xd, r⟩
  rwa [acc z]

private theorem extended : w.Extended where
  spec_le hh x := by
    obtain ⟨a, rfl⟩ := L.surj_tgt x.bundle
    exact (total acc e hh a x).le
  charge_spec hh x := by
    obtain ⟨a, rfl⟩ := L.surj_tgt x.bundle
    exact (total acc e hh a x).charge
  map_spec hh x y f l := by
    obtain ⟨a, rfl⟩ := L.surj_tgt x.bundle
    obtain ⟨b, rfl⟩ := L.surj_tgt y.bundle
    exact (total acc e hh a x).map (total acc e hh b y) f l
  down_spec hk l x := by
    obtain ⟨a, rfl⟩ := L.surj_tgt x.bundle
    exact (acc ((total acc e (hk.trans l) a x).down hk l)).symm
  spec_mul hh x y := by
    obtain ⟨a, rfl⟩ := L.surj_tgt x.bundle
    obtain ⟨b, rfl⟩ := L.surj_tgt y.bundle
    exact acc ((total acc e hh a x).mul (total acc e hh b y))
  exchange hh x bd s := by
    obtain ⟨a, rfl⟩ := L.surj_tgt x.bundle
    obtain ⟨b, rfl⟩ := L.surj_tgt bd
    exact ((total acc e hh a x).exchange b s).1
  charge_mul hh x bd s := by
    obtain ⟨a, rfl⟩ := L.surj_tgt x.bundle
    obtain ⟨b, rfl⟩ := L.surj_tgt bd
    exact ((total acc e hh a x).exchange b s).2

private theorem specializes : L.Specializes v w where
  toLines := p
  left := e
  right := extended acc e
  spec {_} hh a {_ _} xc :=
    (total acc e hh a (a.host_tgt xc)).cut xc
      ((e.and (a.host_src xc)).mono fun _ q => q.1.dom q.2)
end

theorem placeTheory : PlaceTheory := by
  intro ι _ _ U _ W _ V _ L _ _ _ _
  exact {
    exists_lines := getLines L
    coprime := coprime
    red_surj {_ _} p {_} hh a := surjRed p hh a
    spec_reg {_ _} p {_} hh a {_ _} xc xd y := (proposedReg p hh a y).cut xc xd
    exists_specializes v r hr e := by
      obtain ⟨w, p⟩ := getLines L v r hr
      obtain ⟨w', _, acc⟩ := getAccepts p
      exact ⟨w', specializes acc e⟩
  }
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.Ultra.PlaceProofs
end
end

-- C03.Slope.Freshness.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Coh
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh

def InfPlaces (W : Coh) : Prop :=
  ∃ v : ℕ → W.Place, Pairwise fun i j => (v i).Coprime (v j)

theorem InfPlaces.of_infinite {W : Coh} {ι : Type*} [Infinite ι] (v : ι → W.Place)
    (h : Pairwise fun i j => (v i).Coprime (v j)) : W.InfPlaces :=
  ⟨v ∘ Infinite.natEmbedding ι, fun _ _ hne =>
    h ((Infinite.natEmbedding ι).injective.ne hne)⟩

class Freshness : Prop where
  tilt {W : Coh} [W.Strict] [W.Metric] [W.Dense] [W.TensorCompat]
    (h : W.InfPlaces) : W.TiltCompat
  push {W V : Coh} [W.Strict] [V.Strict] (F : W.Map V)
    (h : W.InfPlaces) : V.InfPlaces
  P_fin {W V : Coh} [W.Strict] [W.Metric] [W.Dense] [V.Strict] [V.Metric] (F : W.Map V)
    (h : W.InfPlaces)
    (hs : ∀ ⦃A⦄, W.Bundle A → V.slope (F.c.ob A) = W.slope A)
    {A} (ha : W.Bundle A) {n : ℕ} (p : Pens (Fin n) W.G.Cut) (t : ℝ) :
    p.Nonneg → (∀ i, p.tgt i ≤ (W.η.ob A).full) →
    (V.D (F.c.ob A)).P (p.map F.g.cut) t = (W.D A).P p t

abbrev Map.asStrong [Freshness] {W V : Coh}
    [W.Strict] [W.Metric] [W.Dense] [V.Strict] [V.Metric] (F : W.Map V)
    (h : W.InfPlaces)
    (hs : ∀ ⦃A⦄, W.Bundle A → V.slope (F.c.ob A) = W.slope A) : W.Strong V where
  toMap := F
  P_fin := Freshness.P_fin F h hs
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
end
end
end

-- C03.Slope.Heat.lean
section
section
noncomputable section
open Filter
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Heat
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Topology

structure Step (δ : ℝ) (a : SLaw) (b : ℕ → SLaw) : Prop where
  mass (i) : (b i).mass = a.mass
  moment (i) : (b i).moment = a.moment
  lower (i t) : a.call t ≤ (b i).call t
  upper (t : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in atTop,
      (b i).call t ≤ (a.call (t-2*δ) + a.call (t+2*δ))/2 + ε

private lemma midpoint (a : SLaw) (t δ : ℝ) :
    a.call (t-δ) + a.call (t+δ) ≤
      a.call t + (a.call (t-2*δ) + a.call (t+2*δ))/2 := by
  have m (s : ℝ) := a.call_convex.2 (Set.mem_univ t) (Set.mem_univ s)
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul] at m
  have x := m (t-2*δ)
  have y := m (t+2*δ)
  rw [show 1/2*t+1/2*(t-2*δ) = t-δ by ring] at x
  rw [show 1/2*t+1/2*(t+2*δ) = t+δ by ring] at y
  linear_combination x + y

theorem step {L : Type*} [ValLat L] [OrderBot L] [LenZero L] [MetricSpace L]
    [DistRank L] [IicComplete L]
    {u : L} {D : Deg L ℝ} {E : ℕ → Deg L ℝ}
    (hd : D.FullOn u) (he : ∀ i, (E i).FullOn u)
    (reg : ∀ i x, (E i).Reg x ↔ D.Reg x)
    (top : ∀ i, (E i).deg u = D.deg u)
    (g : ℕ → L → ℝ) (diff : ∀ i x, D.Reg x → (E i).deg x - D.deg x = g i x)
    (nn : ∀ i x, D.Reg x → 0 ≤ g i x)
    {δ : ℝ} (lip : ∀ i x y, D.Reg x → D.Reg y → |g i x - g i y| ≤ δ * dist x y)
    (fresh : ∀ x, D.Reg x → Tendsto (fun i => g i x) atTop (𝓝 0)) :
    Step δ D.slope (fun i => (E i).slope) where
  mass i := by rw [(he i).mass, hd.mass]
  moment i := by rw [(he i).moment, hd.moment, top]
  lower i t := by
    rw [hd.call, (he i).call, hd.H_le_iff]
    intro x hx
    refine le_trans ?_ ((he i).score_le_H t ((reg i x).mpr hx))
    unfold Deg.score
    linear_combination (nn i x hx) - diff i x hx
  upper t ε pos := by
    let x := D.hi t
    have hx : D.Opt t x := hd.hi_opt t
    filter_upwards [(fresh x hx.1).eventually (ge_mem_nhds pos)] with i hi
    rw [(he i).call, (he i).H_le_iff]
    intro y hy
    have y' := (reg i y).mp hy
    have l := (abs_le.mp (lip i x y hx.1 y')).1
    rw [DistRank.eq, d1_eq_sub] at l
    have v := hd.score_supermod hx.1 y' t
    rw [hx.2] at v
    have m := midpoint D.slope t δ
    rw [hd.call, hd.call, hd.call t] at m
    have a := hd.score_le_H (t-δ) (hd.sup hx.1 y')
    have b := hd.score_le_H (t+δ) (hd.inf hx.1 y')
    unfold Deg.score at v a b ⊢
    change g i x ≤ ε at hi
    linear_combination v + m + a + b + l + hi + diff i y y'

def paths : ℕ → Filter (List ℕ)
  | 0 => pure []
  | k+1 => (paths k).bind fun l => atTop.map fun i => i :: l

def schedule : Filter (List ℕ) := atTop.bind paths

theorem eventually_length (k : ℕ) : ∀ᶠ l in paths k, l.length = k := by
  induction k with
  | zero => simp [paths]
  | succ k ih => simpa only [paths, eventually_bind, eventually_map,
      List.length_cons, Nat.succ.injEq, eventually_const] using ih

private lemma bind_nb {α β : Type*} (f : Filter α) (g : α → Filter β)
    [f.NeBot] (h : ∀ a, (g a).NeBot) : (f.bind g).NeBot := by
  rw [← frequently_true_iff_neBot]
  intro hn
  obtain ⟨a,ha⟩ := (eventually_bind.mp hn).exists
  have := h a
  obtain ⟨_,hb⟩ := ha.exists
  exact hb trivial

instance (k : ℕ) : (paths k).NeBot := by
  induction k with
  | zero => rw [paths]; infer_instance
  | succ k ih => rw [paths]; exact bind_nb _ _ fun _ => inferInstance

instance : schedule.NeBot := bind_nb _ _ fun _ => inferInstance

lemma schedule_length_pos : ∀ᶠ l in schedule, 0 < l.length := by
  rw [schedule, eventually_bind]
  filter_upwards [eventually_gt_atTop 0] with N hn
  exact (eventually_length N).mono fun _ h => h.symm ▸ hn

structure HeatFlow (a : SLaw) (f : ℕ → List ℕ → SLaw) (C : ℝ) : Prop where
  start : ∀ ⦃N⦄, 0 < N → f N [] = a
  step : ∀ ⦃N : ℕ⦄ ⦃l : List ℕ⦄, l.length < N → Step (C/N) (f N l) (fun i => f N (i::l))
namespace HeatFlow
variable {a : SLaw} {f : ℕ → List ℕ → SLaw} {C : ℝ}
    (p : HeatFlow a f C) {N : ℕ}
include p

private lemma invariant (hn : 0 < N) {l : List ℕ} (le : l.length ≤ N) :
    (f N l).mass = a.mass ∧ (f N l).moment = a.moment ∧ ∀ t, a.call t ≤ (f N l).call t := by
  induction l with
  | nil => rw [p.start hn]; exact ⟨rfl,rfl,fun _ => le_rfl⟩
  | cons i l ih =>
    have lt : l.length < N := le
    obtain ⟨m,n,h⟩ := ih lt.le
    have s := p.step lt
    exact ⟨(s.mass i).trans m, (s.moment i).trans n, fun t => (h t).trans (s.lower i t)⟩

private lemma quadratic (hn : 0 < N) {M t₀ b : ℝ}
    (h : ∀ t, a.call t ≤ b + M * (t-t₀)^2)
    {k : ℕ} (hk : k ≤ N) (t : ℝ) :
    ∀ᶠ l in paths k, (f N l).call t ≤
      b + M * (t-t₀)^2 + k * (4*M*(C/N)^2 + 1/(N:ℝ)^2) := by
  induction k generalizing t with
  | zero => simpa [paths, p.start hn] using h t
  | succ k ih =>
    have lt : k < N := hk
    rw [paths, eventually_bind]
    filter_upwards [ih lt.le (t - 2*(C/N)), ih lt.le (t + 2*(C/N)), eventually_length k]
      with l hl hr len
    have s := p.step (show l.length < N by omega)
    rw [eventually_map]
    filter_upwards [s.upper t (show 0 < 1/(N:ℝ)^2 by positivity)] with i hi
    push_cast
    linear_combination hi + hl/2 + hr/2

private lemma error (t : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ K : ℝ, ∀ ⦃N : ℕ⦄, 0 < N → ∀ᶠ l in paths N, (f N l).call t ≤ a.call t + ε + K/N := by
  let M := a.mass^2/(4*ε)
  have h (s) : a.call s ≤ a.call t + ε + M * (s-t)^2 := by
    have g : a.mass * |s-t| ≤ ε + M * |s-t|^2 := by
      unfold M
      field_simp
      linear_combination sq_nonneg (2*ε - a.mass * |s-t|)
    rw [sq_abs] at g
    linear_combination g + (abs_le.mp (a.call_lip s t)).2
  refine ⟨4*M*C^2+1, ?_⟩
  intro N hn
  filter_upwards [p.quadratic hn h le_rfl t] with l hl
  refine hl.trans_eq ?_
  rw [sub_self]
  field_simp
  ring

theorem limit : Tendsto (fun l : List ℕ => f l.length l) schedule (𝓝 a) := by
  refine SLaw.tendsto_of_call (tendsto_const_nhds.congr' ?_) (tendsto_const_nhds.congr' ?_) ?_
  · exact schedule_length_pos.mono fun _ hp => (p.invariant hp le_rfl).1.symm
  · exact schedule_length_pos.mono fun _ hp => (p.invariant hp le_rfl).2.1.symm
  intro t
  rw [tendsto_order]
  constructor
  · intro x hx
    exact schedule_length_pos.mono fun _ hp =>
      hx.trans_le ((p.invariant hp le_rfl).2.2 t)
  intro x hx
  have he : 0 < (x - a.call t) / 2 := by linarith
  obtain ⟨K,hK⟩ := p.error t he
  rw [schedule, eventually_bind]
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_const_div_atTop_nhds_zero_nat K).eventually (gt_mem_nhds he)] with N hn hN
  filter_upwards [hK hn, eventually_length N] with l hl len
  rw [len]
  exact hl.trans_lt (by change K/(N:ℝ) < _ at hN; linarith)
end HeatFlow
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Heat
end
end
end
