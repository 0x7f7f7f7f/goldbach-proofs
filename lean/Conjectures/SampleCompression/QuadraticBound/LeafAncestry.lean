import Conjectures.SampleCompression.QuadraticBound.StepTails

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.LeafAncestry

open Finset SampleCompression.Potential SampleCompression.Prefix
  SampleCompression.Drift SampleCompression.LeafMove SampleCompression.SegmentBudget
  SampleCompression.FrozenBudget SampleCompression.CoinEntropy SampleCompression.StepTails
open scoped Classical

abbrev Atom (n : ℕ) (H : Type*) := Mask n × H
abbrev Book (n : ℕ) (H : Type*) := Atom n H → Bool → ℝ

structure Front (n : ℕ) (H : Type*) where
  rates : Fin n → ℝ
  permitted : Atom n H → Prop
  paid : Atom n H → Prop
  same : Atom n H → Atom n H → Prop

variable {n : ℕ} {H J : Type*} {M t B b C : ℝ} {g : Base n}

def first (g : Base n) (H : Type*) : Front n H where
  rates := g.a
  permitted _ := True
  paid _ := False
  same _ _ := True

variable [Fintype H] {s : State H (Mask n)}

def ref (g : Base n) (K : Kernel (Mask n) H) (r : Fin n → ℝ) (x : Atom n H) :=
  reference g.P K g.a r x.1 x.2

def upper (side : Bool) (p q : ℝ) := sign side (Real.log p - Real.log q)

def crosses (p q : ℝ) : Prop := 2*q < p ∨ 2*p < q

lemma crosses_large {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (he : crosses p q) :
    ∃ side, Real.log 2 ≤ upper side p q := by
  rcases he with he | he
  · have h := Real.log_le_log (mul_pos (by norm_num) hq) he.le
    rw [Real.log_mul (by norm_num) hq.ne'] at h
    exact ⟨true,by simp [upper,sign]; linarith only [h]⟩
  · have h := Real.log_le_log (mul_pos (by norm_num) hp) he.le
    rw [Real.log_mul (by norm_num) hp.ne'] at h
    exact ⟨false,by simp [upper,sign]; linarith only [h]⟩

lemma upper_mul {p q x z : ℝ} (hp : 0 < p) (hq : 0 < q) (hx : 0 < x) (hz : 0 < z)
    (side : Bool) : upper side (p*x) (q*z) = upper side p q + upper side x z := by
  simp only [upper,Real.log_mul hp.ne' hx.ne',Real.log_mul hq.ne' hz.ne']
  cases side <;> simp [sign] <;> ring

structure Valid (g : Base n) (K : Kernel (Mask n) H) (s : State H (Mask n))
    (P : Front n H) (L : Book n H) : Prop where
  positive : ∀ x, 0 < atoms s x
  sync : ∀ x y, P.permitted x → P.permitted y → P.same x y → L x = L y
  bound : ∀ x, P.permitted x → ∀ side,
    upper side (atoms s x) (ref g K P.rates x) ≤ L x side

lemma origin (K : Kernel (Mask n) H) (hp : ∀ x, 0 < atoms s x)
    (hr : ∀ x, ref g K g.a x = atoms s x) :
    Valid g K s (first g H) (fun _ _ => 0) := by
  refine ⟨hp,fun _ _ _ _ _ => rfl,?_⟩
  intro x _ side
  cases side <;> simp [first,upper,sign,hr]

variable (F : Frame g J C s)

def live (x : Atom n H) : Prop := F.active (F.f x) = true

lemma live_of_label {x y : Atom n H} (hx : live F x) (hl : F.f x = F.f y) : live F y := by
  unfold live at *
  rwa [← hl]

def nextRates (i : Fin n) (a : Bool) :=
  Function.update F.r i (F.r i + sign a (F.w i))

variable [DecidableEq J] {K : Kernel (Mask n) H} {P : Front n H} {L : Book n H}

structure Control (K : Kernel (Mask n) H) (P : Front n H) (F : Frame g J C s) (b B : ℝ) : Prop where
  guards : Guarded F K b
  steps : ∀ i, |F.w i| ≤ B * g.a i
  rates : F.r = P.rates
  eligible : ∀ x, live F x → P.permitted x
  refine : ∀ x y, live F x → F.f x = F.f y → P.same x y

def center (i : Fin n) (x : Atom n H) := mean (atoms s) F.f (F.step i).z (F.f x)

def nextBook (M : ℝ) (L : Book n H) (i : Fin n) (a : Bool) : Book n H :=
  fun x => advance M (L x) (center F i x) a

variable [Fintype J]

def branch (i : Fin n) (a : Bool) : Move s := if a then F.move i else (F.move i).flip

def fired (K : Kernel (Mask n) H) (i : Fin n) (a : Bool) (x : Atom n H) : Prop :=
  live F x ∧ ∃ y, F.f x = F.f y ∧
    crosses (atoms (branch F i a).next y) (ref g K (nextRates F i a) y)

def child (K : Kernel (Mask n) H) (P : Front n H) (i : Fin n) (a : Bool) : Front n H where
  rates := nextRates F i a
  permitted x := live F x ∧ ¬fired F K i a x
  paid x := P.paid x ∨ fired F K i a x
  same x y := F.f x = F.f y

lemma updated (i : Fin n) (a : Bool) (x : Atom n H) :
    atoms (branch F i a).next x =
      atoms s x * (1 + sign a ((F.move i).x x.1 x.2)) := by
  unfold atoms
  rw [Move.next_P]
  cases a <;> rfl

lemma updated_pos (hp : ∀ x, 0 < atoms s x) (i : Fin n) (a : Bool) (x : Atom n H) :
    0 < atoms (branch F i a).next x := by
  rw [updated]
  exact mul_pos (hp _) (mul_pos_of_bound (by rw [abs_sign]; exact (F.move i).xsmall _ _))

lemma update_live (i : Fin n) (a : Bool) {x : Atom n H} (hx : live F x) :
    atoms (branch F i a).next x =
      atoms s x * (1 + sign a ((F.step i).z x - center F i x)) := by
  rw [updated]
  have he : (F.move i).x x.1 x.2 = (F.step i).z x - center F i x :=
    ite_eq_left (show F.active (F.f x) = true from hx)
  rw [he]

omit [DecidableEq J] [Fintype J] in
lemma update_ref (K : Kernel (Mask n) H) (i : Fin n) (a : Bool) (x : Atom n H) :
    ref g K (nextRates F i a) x =
      ref g K F.r x * (1 + sign a ((F.step i).z x)) := by
  have he := reference_update g.P K g.a F.r i x.1 x.2 (F.w i) (sign a 1) (valid F i x.1)
  have ha (z : ℝ) : sign a 1 * z = sign a z := by cases a <;> simp [sign]
  rw [ha,ha] at he
  exact he

omit [Fintype J] in
lemma z_bound (h : Control K P F b B) (hb : 0 < B) (i : Fin n) (x : Atom n H) :
    |(F.step i).z x| ≤ 12*B :=
  (score_size (g.local_valid F.close i x.1) hb (h.steps i) (x.1 i)).2

omit [Fintype J] in
lemma mean_bound (hz : ∀ i x, |(F.step i).z x| ≤ M) (hM : 0 < M)
    (i : Fin n) (x : Atom n H) : |center F i x| ≤ M := by
  have hc := cut_nonneg (atoms_nonneg s) F.f (F.f x)
  rcases (mass_nonneg hc).eq_or_lt with he | hm
  · simp [center,mean,normLaw,← he,hM.le]
  · exact avg_abs (normalized _ hc hm) (hz i)

lemma actual_bound (hz : ∀ i x, |(F.step i).z x| ≤ M) (hM : 0 < M)
    (i : Fin n) (x : Atom n H) : |(F.move i).x x.1 x.2| ≤ 2*M := by
  change |LeafMove.residual (atoms s) F.f F.active (F.step i).z x| ≤ _
  unfold LeafMove.residual
  split
  · refine (abs_sub _ _).trans ?_
    change |(F.step i).z x| + |center F i x| ≤ _
    linarith only [hz i x,mean_bound F hz hM i x]
  · rw [abs_zero]
    positivity

variable {F}

omit [Fintype J] in
lemma sync_on_leaf (h : Control K P F b B) (hv : Valid g K s P L)
    {x y : Atom n H} (hx : live F x) (hl : F.f x = F.f y) (i : Fin n) (a : Bool) :
    nextBook F M L i a x = nextBook F M L i a y := by
  have he := hv.sync x y (h.eligible x hx) (h.eligible y (live_of_label F hx hl))
    (h.refine x y hx hl)
  simp only [nextBook,center,he,hl]

omit [Fintype J] in
lemma ref_new_pos (h : Control K P F b B) (i : Fin n) (a : Bool) (x : Atom n H) :
    0 < ref g K (nextRates F i a) x := by
  rw [update_ref]
  refine mul_pos (positive F K h.guards.positive x) (mul_pos_of_bound ?_)
  rw [abs_sign]
  exact ((F.step i).z_small _).trans (by norm_num)

lemma new_bound (h : Control K P F b B) (hv : Valid g K s P L) (ht : Params (12*B) t)
    (i : Fin n) (a : Bool) {x : Atom n H} (hx : live F x) (side : Bool) :
    upper side (atoms (branch F i a).next x) (ref g K (nextRates F i a) x) ≤
      nextBook F (12*B) L i a x side := by
  have hb : 0 < B := by linarith only [ht.Mpos]
  have hz := z_bound F h hb
  have hm := mean_bound F hz ht.Mpos i x
  have h1 : 0 < 1 + sign a ((F.step i).z x - center F i x) := by
    refine mul_pos_of_bound ?_
    rw [abs_sign]
    exact (abs_sub _ _).trans (by linarith only [ht.small,hz i x,hm])
  have h2 : 0 < 1 + sign a ((F.step i).z x) := by
    refine mul_pos_of_bound ?_
    rw [abs_sign]
    linarith only [ht.small,hz i x]
  have hp : 0 < ref g K F.r x := positive F K h.guards.positive x
  rw [update_live F i a hx, update_ref, upper_mul (hv.positive x) hp h1 h2]
  have ho := hv.bound x (h.eligible x hx) side
  rw [← h.rates] at ho
  exact add_le_add ho (step_upper ht (hz i x) hm side a)

theorem valid_child (h : Control K P F b B) (hv : Valid g K s P L) (ht : Params (12*B) t)
    (i : Fin n) (a : Bool) :
    Valid g K (branch F i a).next (child F K P i a) (nextBook F (12*B) L i a) := by
  refine ⟨updated_pos F hv.positive i a,?_,?_⟩
  · exact fun _ _ hx _ he => sync_on_leaf h hv hx.1 he i a
  · exact fun _ hx => new_bound h hv ht i a hx.1

theorem whole_leaf (h : Control K P F b B) (hv : Valid g K s P L) (ht : Params (12*B) t)
    (i : Fin n) (a : Bool) {x : Atom n H} (hx : fired F K i a x) :
    1 ≤ reserve t (nextBook F (12*B) L i a x) := by
  obtain ⟨hl,y,he,hbad⟩ := hx
  rw [sync_on_leaf h hv hl he i a]
  obtain ⟨side,hs⟩ := crosses_large (updated_pos F hv.positive i a y) (ref_new_pos h i a y) hbad
  exact reserve_exit ht.tpos ⟨side,hs.trans (new_bound h hv ht i a (live_of_label F hl he) side)⟩

end SampleCompression.LeafAncestry
