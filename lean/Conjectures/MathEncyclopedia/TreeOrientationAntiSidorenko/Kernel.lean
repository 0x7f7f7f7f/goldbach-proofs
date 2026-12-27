import Conjectures.MathEncyclopedia.TreeOrientationAntiSidorenko.Three
import Conjectures.MathEncyclopedia.TreeOrientationAntiSidorenko.Potential
import Conjectures.MathEncyclopedia.TreeOrientationAntiSidorenko.Asym

section
noncomputable section
namespace Arbor.LowKernel

abbrev Spec := ℝ → ℝ
abbrev Moment := Spec → ℝ

def neg (a : ℝ) := max (-a) 0
def pos (a : ℝ) := max a 0
def ell (l₁ l₂ : ℝ) := (l₁+l₂)/2
def stdA (l₁ l₂ : ℝ) := neg (ell l₁ l₂)
def actA (l₁ l₂ : ℝ) := neg l₁/2 + neg l₂/2
def actShift (l₁ l₂ : ℝ) := 5/2*(neg l₁/2) - 1/2*(neg l₂/2)
def disc (a : ℝ) := Real.exp (-a)

def mu (I : Moment) (R : Spec) := I (fun z => R z/z)
def h1 (I : Moment) (R : Spec) := I (fun z => (R z)^2/z)
def h2 (I : Moment) (B : Spec) := I (fun z => (B z)^2)
def size (I : Moment) (R B : Spec) := 1 + 2 * mu I R + h1 I R + h2 I B
def quad (I : Moment) (X Y : Spec) := I (fun z => X z ^ 2 + z * Y z ^ 2)
def shifted (I : Moment) (Qr Qi : Spec) (b : ℝ) :=
  quad I Qr Qi + b^2 - 2*b*I Qi
def root (I : Moment) (R B : Spec) :=
  I B + Real.sqrt (quad I (fun z => 1 + R z) B)

def symClip (I : Moment) (R B : Spec) (a : ℝ) :=
  2 / (9 * (1 + a)) * max (size I R B - (1+a)^2) 0

def pairClip (I : Moment) (R B Bj : Spec) (a C D : ℝ) :=
  if a = 0 then
    if 1 < size I R B then C * mu I R + D * h1 I R + h2 I B / 4 else 0
  else C * max (I Bj) 0 + D * h1 I R + h2 I B / 4

def activeTerm (D : ℝ) (R : Spec) (z : ℝ) :=
  if R z ≤ 0 then (R z + z*D)^2/(4*z)
  else (1.2*R z^2 + 0.017*R z) / z

def activeClip (I : Moment) (R B : Spec) (D : ℝ) :=
  I (fun z => activeTerm D R z + B z^2/4)

def yr (R Bj : Spec) (z : ℝ) := (R z + z*Bj z)/2
def yi (B Aj : Spec) (z : ℝ) := (B z + Aj z)/2
def U (I : Moment) (R B Bj Aj : Spec) :=
  I (fun z => yr R Bj z ^ 2/z + yi B Aj z ^ 2)

def qr (R Bj Bi Bl : Spec) (k d z : ℝ) :=
  1 + R z + (k-1)*yr R Bj z + d*z*(Bl z-Bi z)/2
def qi (B Aj Ai Al : Spec) (k d z : ℝ) :=
  B z + (k-1)*yi B Aj z + d*(Ai z-Al z)/2

def loss (I : Moment) (R B Qr Qi : Spec) (a b α β C : ℝ) :=
  (1 - disc a) * root I R B + 2*α*disc a * shifted I Qr Qi b + β*disc a*C

def stdM (m₁ l₁ m₂ l₂ m₃ l₃ u : ℝ) :=
  (m₁-l₁)+(m₂-l₂)+(m₃-l₃)+pos (ell l₁ l₂)/2+u/6
def actM (m₁ l₁ m₂ l₂ m₃ l₃ u : ℝ) :=
  (m₁-l₁)+(m₂-l₂)+(m₃-l₃)+pos l₁/4+pos l₂/2+u/6

structure Config where
  k : ℝ
  d : ℝ
  α : ℝ

def Config.β (c : Config) := 1-4*c.α*c.k
def mixed : Config := ⟨3.5, 0, 0.04835⟩
def zeroThree : Config := ⟨3.6, 0, 0.05⟩
def full : Config := ⟨3.2, 0, 0.05625⟩
def paired : Config := ⟨4.3, 1.5, 0.039⟩
def oe : Config := ⟨4.3, -1.6, 0.0395⟩

def lam (I : Moment) (c : Config) (R B Bj Aj Bi Ai Bl Al : Spec) (a b C : ℝ) :=
  I B - loss I R B (qr R Bj Bi Bl c.k c.d) (qi B Aj Ai Al c.k c.d)
    a b c.α c.β C

variable {n : ℕ} {W : Type*} [Fintype W] {A : W → W → Prop}

def remA (v : Entry) (z : ℝ) := v.a z - 1
def side (t : Bool) (p : Chart) := p.entry.second t

structure Scene (s t : Fin n → Bool) (c : Fin n → Chart) (v : Entry)
    (i l j : Fin n) : Prop where
  triple : Cubic.Triple i l j
  row : v.a = Chart.row c s
  col : v.b = Chart.col c t
  si : s i = true
  sl : s l = true
  sj : s j = false

def parentU (I : Moment) (v : Entry) (t : Fin n → Bool) (c : Fin n → Chart) (j : Fin n) :=
  U I (remA v) v.b (c j).entry.b (side (t j) (c j))

def parentL (I : Moment) (cfg : Config) (v : Entry) (t : Fin n → Bool)
    (c : Fin n → Chart) (i l j : Fin n) (a b C : ℝ) :=
  lam I cfg (remA v) v.b (c j).entry.b (side (t j) (c j))
    (c i).entry.b (side (t i) (c i)) (c l).entry.b (side (t l) (c l)) a b C

end Arbor.LowKernel
end
end

section
noncomputable section
namespace Arbor.LowKernel

def Envelope (p w C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ b t : ℝ, 0 ≤ b → b ≤ 1 → t^2 ≤ (1-2*b/3)*w → 2*b*(t-p) ≤ C

theorem Envelope.weaken {p w C D : ℝ} (h : Envelope p w C) (he : C ≤ D) :
    Envelope p w D :=
  ⟨h.1.trans he, fun b t hb hb1 ht => (h.2 b t hb hb1 ht).trans he⟩

theorem Envelope.shrink {p w q z C : ℝ} (h : Envelope p w C) (hp : p ≤ q) (hw : z ≤ w) :
    Envelope q z C := by
  refine ⟨h.1,fun b t hb hb1 ht => ?_⟩
  have hi : 0 ≤ 1-2*b/3 := by linarith
  have hh := h.2 b t hb hb1 (ht.trans (mul_le_mul_of_nonneg_left hw hi))
  exact le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hp _) (by positivity)) hh

variable {W : Type*}

theorem triangle (A : W → W → Prop) (x y z : W) :
    skew A x y * skew A x z + skew A y x * skew A y z + skew A z x * skew A z y ≤ 1 := by
  let a := skew A x y
  let b := skew A y z
  let c := skew A z x
  have ha : |a| ≤ 1 := skew_abs_le _ _ _
  have hb : |b| ≤ 1 := skew_abs_le _ _ _
  have hc : |c| ≤ 1 := skew_abs_le _ _ _
  rw [abs_le] at ha hb hc
  have h₁ := mul_nonneg
    (mul_nonneg (show 0 ≤ 1+a by linarith only [ha.1])
      (show 0 ≤ 1+b by linarith only [hb.1])) (show 0 ≤ 1+c by linarith only [hc.1])
  have h₂ := mul_nonneg (mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr hb.2))
    (sub_nonneg.mpr hc.2)
  rw [skew_swap A x z,skew_swap A y x,skew_swap A z y]
  change a*(-c)+(-a)*b+c*(-b) ≤ 1
  linarith only [h₁,h₂]

theorem two_mul (A : W → W → Prop) (x y z : W) : skew A x y * skew A x z ≤ 1 := by
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (skew_abs_le A x z)).trans (skew_abs_le A x y)

theorem mass_point (A : W → W → Prop) (x y z : W) (M : W → ℝ)
    (h : ∀ i, M i = 0 ∨ M i = 1) :
    (skew A x y*M y)*(skew A x z*M z) + (skew A y x*M x)*(skew A y z*M z) +
      (skew A z x*M x)*(skew A z y*M y) ≤
      M x*M y + M y*M z + M x*M z - 2*M x*M y*M z := by
  rcases h x with hx|hx <;> rcases h y with hy|hy <;> rcases h z with hz|hz <;>
    norm_num [hx,hy,hz]
  · exact two_mul A x y z
  · exact two_mul A y x z
  · exact two_mul A z x y
  · exact triangle A x y z

variable [Fintype W] [Nonempty W]

def tripleAvg (F : W → W → W → ℝ) : ℝ := avg fun x => avg fun y => avg (F x y)

theorem mass_rhs (M : W → ℝ) :
    tripleAvg (fun x y z => M x*M y + M y*M z + M x*M z - 2*M x*M y*M z) =
    3*(avg M)^2 - 2*(avg M)^3 := by
  simp only [tripleAvg,spe_avg_add,spe_avg_sub,spe_avg_const,spe_avg_mul,spe_avg_smul]
  ring

theorem mass_bound (A : W → W → Prop) (M : W → ℝ)
    (hM : ∀ i, M i = 0 ∨ M i = 1) :
    dot (act (skew A) M) (act (skew A) M) ≤ (avg M)^2*(1-2*avg M/3) := by
  let F := fun x y z => (skew A x y*M y)*(skew A x z*M z)
  have h : tripleAvg (fun x y z => F x y z + F y x z + F z x y) ≤
      3*(avg M)^2 - 2*(avg M)^3 := by
    rw [← mass_rhs]
    exact spe_avg_mono fun x => spe_avg_mono fun y =>
      spe_avg_mono fun z => mass_point A x y z M hM
  have h₁ : tripleAvg (fun x y z => F y x z) = tripleAvg F :=
    spe_avg_swap (fun x y => avg (F y x))
  have h₂ : tripleAvg (fun x y z => F z x y) = tripleAvg F := by
    unfold tripleAvg
    rw [spe_avg_swap (fun x z => avg (F x z))]
    exact spe_avg_congr fun x => spe_avg_swap (fun y z => F z x y)
  have hadd : tripleAvg (fun x y z => F x y z + F y x z + F z x y) =
      tripleAvg F + tripleAvg (fun x y z => F y x z) + tripleAvg (fun x y z => F z x y) := by
    simp only [tripleAvg,spe_avg_add]
  have he : tripleAvg F = dot (act (skew A) M) (act (skew A) M) :=
    spe_avg_congr fun x => spe_avg_mul_pair (fun y => skew A x y*M y) (fun z => skew A x z*M z)
  rw [hadd,h₁,h₂,he] at h
  linarith only [h]

theorem mean_clip (A : W → W → Prop) (g : W → ℝ) {p C : ℝ}
    (h : Envelope p (dot g g) C) :
    2 * avg (fun x => max 0 (-p-act (skew A) g x)) ≤ C := by
  let M (x : W) := if 0 < -p-act (skew A) g x then (1:ℝ) else 0
  have hM (x) : M x = 0 ∨ M x = 1 := by simp only [M]; split <;> simp
  have hb : 0 ≤ avg M := spe_avg_nn fun x => by rcases hM x with h|h <;> simp [h]
  have hb1 : avg M ≤ 1 :=
    le_trans (spe_avg_mono (g := fun _ => 1) fun x => by rcases hM x with h|h <;> simp [h])
      (spe_avg_const _).le
  let v := dot (act (skew A) M) g
  have he : avg (fun x => max 0 (-p-act (skew A) g x)) = v - p * avg M := by
    unfold v
    rw [dot_act_skew, dot, ← spe_avg_neg, ← spe_avg_smul,← spe_avg_sub]
    apply spe_avg_congr
    intro x
    unfold M
    split
    · rw [max_eq_right (by assumption : 0 < -p-act (skew A) g x).le]; ring
    · rw [max_eq_left (le_of_not_gt (by assumption))]; ring
  rw [he]
  have hv : v^2 ≤ (avg M)^2*(1-2*avg M/3)*dot g g :=
    (dot_cauchy _ _).trans (mul_le_mul_of_nonneg_right (mass_bound A M hM) (dot_nn g))
  rcases hb.eq_or_lt with hz|hz
  · rw [← hz] at hv ⊢
    have hv0 : v = 0 := sq_eq_zero_iff.mp (le_antisymm (by simpa using hv) (sq_nonneg _))
    simpa only [hv0,mul_zero,sub_zero] using h.1
  have ht : (v/avg M)^2 ≤ (1-2*avg M/3)*dot g g := by
    rw [div_pow,div_le_iff₀ (by positivity)]
    linarith only [hv]
  have hp := h.2 _ _ hb hb1 ht
  have hv' : 2 * (v - p*avg M) = 2*avg M*(v/avg M-p) := by field_simp
  rwa [hv']

end Arbor.LowKernel
end
end

section
noncomputable section
namespace Arbor.LowKernel

def u (b : ℝ) := Real.sqrt (1-2*b/3)

variable {p r w C b t : ℝ}

theorem u_nn (b : ℝ) : 0 ≤ u b := Real.sqrt_nonneg _

theorem u_sq (hb : b ≤ 1) : u b ^2 = 1-2*b/3 :=
  Real.sq_sqrt (by linarith)

theorem u_range (hb : 0 ≤ b) (hb1 : b ≤ 1) : 1/2 ≤ u b ∧ u b ≤ 1 := by
  constructor <;> nlinarith only [u_sq hb1, u_nn b, hb,hb1]

theorem from_mass (hb1 : b ≤ 1) (hw : 0 ≤ w) (ht : t^2 ≤ (1-2*b/3)*w) :
    t ≤ u b * Real.sqrt w := by
  have hu := u_nn b
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow,u_sq hb1,Real.sq_sqrt hw]
  exact ht

theorem env_small (hp : 0 < p) (hw : 0 ≤ w) (hw' : w ≤ p^2) :
    Envelope p w 0 := by
  refine ⟨le_rfl,fun b t hb _ ht => ?_⟩
  have ht' : t^2 ≤ p^2 := by linarith only [ht,hw',mul_nonneg hb hw]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (le_of_sq_le_sq ht' hp.le))

theorem env_sym (hp : 0 < p) (hw : 0 ≤ w) :
    Envelope p w (2/(9*p)*max (w-p^2) 0) := by
  rcases le_total w (p^2) with hw'|hw'
  · rw [max_eq_right (sub_nonpos.mpr hw'),mul_zero]
    exact env_small hp hw hw'
  rw [max_eq_left (sub_nonneg.mpr hw')]
  refine ⟨mul_nonneg (by positivity) (sub_nonneg.mpr hw'),fun b t hb hb1 ht => ?_⟩
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  have hx := Real.sq_sqrt hw
  rcases le_total b (2/9) with h|h
  · have ht' : t ≤ Real.sqrt w := by
      apply Real.le_sqrt_of_sq_le
      linarith only [ht,mul_nonneg hb hw]
    linarith only [mul_le_mul_of_nonneg_left ht' (show 0 ≤ b*p by positivity),
      mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hw'),
      mul_nonneg hb (sq_nonneg (Real.sqrt w-p)), congrArg (fun x => b*x) hx]
  have h0 := mul_nonneg (show 0 ≤ b-1/6 by linarith) (sq_nonneg (b-2/3))
  have h1 := mul_nonneg (sq_nonneg p) h0
  have h2 := sq_nonneg (9*b*u b*p-2*Real.sqrt w)
  have h3 := mul_le_mul_of_nonneg_left (from_mass hb1 hw ht) (show 0 ≤ b*p by positivity)
  linarith only [h1,h2,h3,hx,congrArg (fun x => x*b^2*p^2) (u_sq hb1)]

def curve (b : ℝ) := 4*b^2*(1-2*b/3)-2*b

theorem curve_down {a b : ℝ} (h : a ≤ b) : curve b ≤ curve a := by
  unfold curve
  linarith only [mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (a+b-1)),
    mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (b-a))]

theorem rise {a : ℝ} (hp : 0 < p) (hr : p ≤ r) (h : r ≤ 4*p*a*u a) :
    ∃ c ∈ Set.Icc (0:ℝ) a, 4*p*c*u c = r := by
  let f := fun x => 4*p*x*u x
  have hf : Continuous f := by unfold f u; fun_prop
  have h0 : 0 ≤ a := by
    by_contra! h0
    have ha := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 4*p by positivity) h0.le) (u_nn a)
    linarith
  have hl : f 0 ≤ r := by simpa [f] using hp.le.trans hr
  exact intermediate_value_Icc h0 hf.continuousOn ⟨hl,h⟩

theorem env_extend (hp : 0 < p) (hr : p ≤ r) (hw : r^2 ≤ w)
    (h : ∀ a : ℝ, 0 ≤ a → a ≤ 1 → 2*a*(r*u a-p) ≤ C) :
    Envelope p w (C + (w-r^2)/(4*p)) := by
  have hc : 0 ≤ C := by simpa using h 0 le_rfl zero_le_one
  refine ⟨add_nonneg hc (div_nonneg (sub_nonneg.mpr hw) (by positivity)),fun b t hb hb1 ht => ?_⟩
  have hw0 : 0 ≤ w := (sq_nonneg _).trans hw
  have hq := from_mass hb1 hw0 ht
  have he := Real.sq_sqrt hw0
  apply sub_le_iff_le_add'.mp
  rw [le_div_iff₀ (by positivity)]
  have ht' := mul_le_mul_of_nonneg_left hq (show 0 ≤ b*p by positivity)
  rcases le_total (4*p*b*u b) r with hleft|hright
  · have hroot : r ≤ Real.sqrt w := Real.le_sqrt_of_sq_le hw
    linarith only [mul_le_mul_of_nonneg_right (h b hb hb1) hp.le,ht',he,
      mul_nonneg (sub_nonneg.mpr hleft) (sub_nonneg.mpr hroot),sq_nonneg (Real.sqrt w-r)]
  obtain ⟨c,⟨hc0,hcb⟩,heq⟩ := rise hp hr hright
  have hc1 := hcb.trans hb1
  have h1 : 4*p^2*curve c = 4*p*(2*c*(r*u c-p))-r^2 := by
    rw [← heq,curve,← u_sq hc1]
    ring
  have h2 : 4*p*(2*b*(t-p)) ≤ w + 4*p^2*curve b := by
    unfold curve
    linarith only [ht',he,sq_nonneg (Real.sqrt w-4*p*b*u b),
      congrArg (fun x => x*b^2*p^2) (u_sq hb1)]
  linarith only [h1, h2, mul_le_mul_of_nonneg_left (curve_down hcb) (sq_nonneg p),
    mul_le_mul_of_nonneg_left (h c hc0 hc1) hp.le]

end Arbor.LowKernel
end
end

section
noncomputable section
namespace Arbor.LowKernel

def Capped (C D : ℝ) : Prop :=
  ∀ b d : ℝ, 0 ≤ b → b ≤ 1 → 0 ≤ d →
    2*b*((1+d)*u b-1) ≤ C*d+D*d^2

theorem head_simple {b x a : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1) (hx : 0 < x) :
    2*b*(x*u b-a) ≤ (3/2)*(x-a)^2/x := by
  have hm : u b ≤ 1-b/3 := by
    apply le_of_sq_le_sq _ (by linarith)
    linarith only [u_sq hb1,sq_nonneg b]
  rw [le_div_iff₀ hx]
  linarith only [mul_le_mul_of_nonneg_left hm (show 0 ≤ b*x^2 by positivity),
    sq_nonneg (2*b*x-3*(x-a))]

theorem capped_quad {C D : ℝ} (h : ∀ d : ℝ, 0 ≤ D*d^2+(C+D-3/2)*d+C) : Capped C D := by
  intro b d hb hb1 hd
  refine le_trans (head_simple (a:=1) hb hb1 (by positivity : 0 < 1+d)) ?_
  rw [div_le_iff₀ (by positivity)]
  linarith only [mul_nonneg hd (h d)]

theorem capped_oe : Capped 0.19 0.625 := by
  apply capped_quad
  intro d
  linarith only [sq_nonneg (250*d-137)]

theorem capped_active : Capped 0.017 1.2 := by
  apply capped_quad
  intro d
  linarith only [sq_nonneg (2400*d-283)]

private theorem major_pair {s : ℝ} (hl : 1/2 ≤ s) (hu : s ≤ 1) :
    ∃ y : ℝ, 3*s*(1-s^2)-0.14 ≤ y ∧ y^2 ≤ 7.8*(1-s^2)*(1-s) := by
  rcases le_total s 0.8 with ht|ht
  · refine ⟨(1-s)*(s+2.9),?_,?_⟩
    · linarith only [ht,mul_nonneg (sq_nonneg (s-0.8)) (show 0 ≤ 3*s+3.8 by linarith)]
    · have he : (s+2.9)^2 ≤ 7.8*(1+s) := by
        linarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr ht),hl]
      linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg (1-s))]
  · refine ⟨(1-s)*(s+2.946),?_,?_⟩
    · have hh : 0 ≤ 3*s+4.16-6 := by linarith
      linarith only [mul_nonneg (sq_nonneg (s-0.86)) hh, sq_nonneg (s-0.8608)]
    · have he : (s+2.946)^2 ≤ 7.8*(1+s) := by
        linarith only [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hu),ht]
      linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg (1-s))]

theorem capped_pair : Capped 0.14 0.65 := by
  intro b d hb hb1 hd
  obtain ⟨hl,hu⟩ := u_range hb hb1
  obtain ⟨y,hy,hy'⟩ := major_pair hl hu
  have hs : 1-u b^2 = 2*b/3 := by linarith only [u_sq hb1]
  rw [hs] at hy hy'
  linarith only [mul_le_mul_of_nonneg_right hy hd,hy',sq_nonneg (1.3*d-y)]

variable {p w m a H J C D R : ℝ}

theorem env_base (hw' : w ≤ 1 + 2*m + H + J) (hm : m^2 ≤ H)
    (hJ : 0 ≤ J) (hC' : C ≤ 1/2) (hD : 1/4 ≤ D) (hd : Capped C D)
    (hz : 1 ≤ w) : Envelope 1 w (C*m+D*H+J/4) := by
  have hH := (sq_nonneg m).trans hm
  rcases le_total m 0 with hn|hn
  · have hy := env_extend (r:=1) (C:=0) (show (0:ℝ)<1 by norm_num)
      le_rfl (w:=w) (by simpa) (by
        intro b hb hb1
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
          (sub_nonpos.mpr (by simpa using (u_range hb hb1).2)))
    exact hy.weaken (by linarith only [hw', mul_le_mul_of_nonpos_right hC' hn,
      mul_le_mul_of_nonneg_right hD hH])
  rcases le_total w ((1+m)^2) with hw0|hw0
  · have hy := env_extend (r:=1+m) (show (0:ℝ)<1 by norm_num)
      (by linarith only [hn]) le_rfl (fun b hb hb1 => hd b m hb hb1 hn)
    apply (hy.shrink le_rfl hw0).weaken
    linarith only [mul_le_mul_of_nonneg_left hm (show 0 ≤ D by linarith),hJ]
  have hy := env_extend (r:=1+m) (show (0:ℝ)<1 by norm_num)
    (by linarith only [hn]) hw0 (fun b hb hb1 => hd b m hb hb1 hn)
  exact hy.weaken (by linarith only [hw', mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hD)])

end Arbor.LowKernel
end
end

section
noncomputable section
namespace Arbor.LowKernel

variable {m H J a C D y w : ℝ}

theorem env_half (hm : m^2 ≤ H) (hJ : 0 ≤ J) (hD : 3/8 ≤ D) (hn : 0 ≤ m) :
    Envelope (1+m/2) (1+2*m+H+J) (D*H+J/4) := by
  have hp : 0 < 1+m/2 := by positivity
  have hr : 1+m/2 ≤ 1+m := by linarith only [hn]
  have hw : (1+m)^2 ≤ 1+2*m+H+J := by linarith only [hm,hJ]
  have hh (b : ℝ) (hb : 0 ≤ b) (hb1 : b ≤ 1) :
      2*b*((1+m)*u b-(1+m/2)) ≤ 3/8*m^2 := by
    apply (head_simple (a:=1+m/2) hb hb1 (show 0 < 1+m by positivity)).trans
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_nonneg hn (sq_nonneg m)]
  apply (env_extend hp hr hw hh).weaken
  have hs : (1+2*m+H+J-(1+m)^2)/(4*(1+m/2)) ≤ (H-m^2+J)/4 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_nonneg hn (sub_nonneg.mpr hm),mul_nonneg hn hJ]
  linarith only [hs,hm,mul_le_mul_of_nonneg_right hD ((sq_nonneg _).trans hm)]

theorem env_shift (hm : m^2 ≤ H) (hJ : 0 ≤ J) (ha : 0 ≤ a) (hy : m ≤ y+2*a)
    (hC : 0 ≤ C) (hC' : C ≤ 1/2) (hD : 3/8 ≤ D) (hd : Capped C D) :
    Envelope (1+a) (1+2*m+H+J) (C*max y 0+D*H+J/4) := by
  have hH := (sq_nonneg m).trans hm
  have hc := mul_nonneg hC (le_max_right y 0)
  have hD' : 1/4 ≤ D := by linarith only [hD]
  rcases le_total m 0 with hm0|hm0
  · have h := env_base (m:=0) (H:=H) (w:=1+H+J) (by linarith) (by linarith only [hH])
      hJ hC' hD' hd (by linarith only [hH,hJ])
    apply (h.shrink (show (1:ℝ) ≤ 1+a by linarith only [ha]) (by linarith only [hm0])).weaken
    linarith only [hc]
  have half := env_half hm hJ hD hm0
  rcases le_total m (2*a) with hl|hl
  · apply (half.shrink (by linarith only [hl]) le_rfl).weaken
    linarith only [hc]
  by_cases hz : m = 0
  · apply (half.shrink (by linarith only [hz,ha]) le_rfl).weaken
    linarith only [hc]
  have h0 := env_base le_rfl hm hJ hC' hD' hd (by linarith only [hm0,hH,hJ])
  refine ⟨by linarith only [half.1,hc],fun b t hb hb1 ht => ?_⟩
  apply le_of_mul_le_mul_left _ (lt_of_le_of_ne hm0 (Ne.symm hz))
  have h₁ := mul_le_mul_of_nonneg_left (h0.2 b t hb hb1 ht) (sub_nonneg.mpr hl)
  have h₂ := mul_le_mul_of_nonneg_left (half.2 b t hb hb1 ht) ha
  have hg : m-2*a ≤ max y 0 := le_trans (by linarith only [hy]) (le_max_left _ _)
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left hg (mul_nonneg hm0 hC)]

variable {W : Type*} [Fintype W] {A : W → W → Prop} (sp : SpeSplit A (bias A))

def inverse (R B : Spec) := sp.pair B (fun z => -(R z/z))

theorem inverse_mean (R B : Spec) : avg (inverse sp R B) = mu sp.moment R := by
  rw [inverse,sp.avg_pair,mu]
  unfold SpeSplit.moment
  simp only [neg_mul, Finset.sum_neg_distrib, neg_neg]

theorem inverse_sq (R B : Spec) :
    avg (fun x => (inverse sp R B x)^2) = h1 sp.moment R + h2 sp.moment B := by
  rw [inverse,sp.sq_pair,h1,h2,← sp.moment_add]
  apply Fund.moment_eq_pos
  intro z hz _
  field_simp
  ring

theorem mu_square [Nonempty W] (R : Spec) :
    (mu sp.moment R)^2 ≤ h1 sp.moment R := by
  have h := dot_cauchy (inverse sp R (fun _ => 0)) (fun _ => 1)
  rw [dot_one,dot_self,dot_self,inverse_mean,inverse_sq] at h
  norm_num [h2, sp.moment_const,spe_avg_const] at h
  exact h

theorem size_eq [Nonempty W] (R B : Spec) :
    size sp.moment R B = dot (fun x => 1+inverse sp R B x) (fun x => 1+inverse sp R B x) := by
  rw [dot_self]
  have he (x : W) : (1 + inverse sp R B x)^2 =
      1 + 2 * inverse sp R B x + (inverse sp R B x)^2 := by ring
  simp only [he,spe_avg_add,spe_avg_const,spe_avg_smul,inverse_mean,inverse_sq,size]
  ring

theorem inverse_act (R B : Spec) (h0 : R 0 = 0) :
    act (skew A) (fun x => 1 + inverse sp R B x) = sp.pair (fun z => 1+R z) B := by
  have hr : (fun z => -z * -(R z / z)) = R := by
    funext z
    rcases eq_or_ne z 0 with hz|hz
    · simp [hz,h0]
    rw [neg_mul_neg,mul_div_cancel₀ _ hz]
  have hn : B = (fun z => 0+B z) := by simp
  conv_rhs => arg 3; rw [hn]
  rw [sp.pair_add,sp.pair_one_zero]
  funext x
  rw [act_add (skew A) (fun _ => 1) (inverse sp R B) x,inverse,sp.act_pair,hr]
  rfl

theorem sym_env [Nonempty W] (R B : Spec) (ha : 0 ≤ a) :
    Envelope (1+a) (size sp.moment R B) (symClip sp.moment R B a) :=
  env_sym (by positivity) ((size_eq sp R B).symm ▸ dot_nn _)

theorem pair_env [Nonempty W] (R B Bj : Spec) (ha : 0 ≤ a)
    (hy : mu sp.moment R ≤ sp.moment Bj+2*a)
    (hC : 0 ≤ C) (hC' : C ≤ 1/2) (hD : 3/8 ≤ D) (hd : Capped C D) :
    Envelope (1+a) (size sp.moment R B) (pairClip sp.moment R B Bj a C D) := by
  have hJ : 0 ≤ h2 sp.moment B := Fund.moment_nonneg_pos sp (fun _ _ _ => sq_nonneg _)
  have hm := mu_square sp R
  unfold pairClip
  split <;> rename_i h
  · subst a
    rw [add_zero]
    split <;> rename_i ht
    · exact env_base le_rfl hm hJ hC' (by linarith only [hD]) hd ht.le
    · exact env_small one_pos ((size_eq sp R B).symm ▸ dot_nn _) (by simpa using le_of_not_gt ht)
  exact env_shift hm hJ ha hy hC hC' hD hd

end Arbor.LowKernel
end
end

section
noncomputable section
namespace Arbor.LowKernel

variable {W : Type*} [Fintype W] {A : W → W → Prop} (sp : SpeSplit A (bias A))

def extra (D : ℝ) (R : Spec) (z : ℝ) :=
  if R z ≤ 0 then (R z + z*D)^2/z else 0

def upper (R : Spec) (z : ℝ) := max (R z) 0

theorem size_raise (R B : Spec) {D : ℝ} (hx : D ≤ 2) :
    size sp.moment R B ≤
    1+2*mu sp.moment (upper R)+h1 sp.moment (upper R) +
      (h2 sp.moment B+sp.moment (extra D R)) := by
  have ht : sp.moment (fun z => 2*(R z/z)+R z^2/z) ≤
      sp.moment (fun z => 2*(upper R z/z)+upper R z^2/z+extra D R z) := by
    apply Fund.moment_mono_pos
    intro z hz hq
    unfold upper extra
    split <;> rename_i h
    · rw [max_eq_right h]
      have h1 : z*D ≤ 1 := by
        unfold Fund.q at hq
        linarith only [hq,mul_le_mul_of_nonneg_left hx hz.le]
      field_simp
      linarith only [mul_le_mul_of_nonpos_left h1 h,sq_nonneg (z*D)]
    rw [max_eq_left (le_of_not_ge h),add_zero]
  rw [sp.moment_add,sp.moment_add,sp.moment_add,sp.moment_smul,sp.moment_smul] at ht
  unfold size mu h1 h2
  linarith only [ht]

theorem active_id (R B : Spec) (D : ℝ) :
    0.017*mu sp.moment (upper R)+1.2*h1 sp.moment (upper R) +
      (h2 sp.moment B+sp.moment (extra D R))/4 = activeClip sp.moment R B D := by
  unfold mu h1 h2 activeClip
  rw [div_eq_mul_one_div, mul_comm (_+_), ← sp.moment_add,
    ← sp.moment_smul, ← sp.moment_smul, ← sp.moment_smul, ← sp.moment_add, ← sp.moment_add]
  apply Fund.moment_eq_pos
  intro z hz _
  unfold extra upper activeTerm
  by_cases h : R z ≤ 0
  · simp only [ite_eq_left h,max_eq_right h]
    ring
  simp only [ite_eq_right h,max_eq_left (le_of_not_ge h)]
  ring

theorem active_env [Nonempty W] (R B : Spec) {a D : ℝ} (ha : 0 ≤ a) (hx : D ≤ 2) :
    Envelope (1+a) (size sp.moment R B) (activeClip sp.moment R B D) := by
  have hm : 0 ≤ mu sp.moment (upper R) :=
    Fund.moment_nonneg_pos sp (fun z hz _ => div_nonneg (le_max_right _ _) hz.le)
  have hH : 0 ≤ h1 sp.moment (upper R) :=
    Fund.moment_nonneg_pos sp (fun _ hz _ => div_nonneg (sq_nonneg _) hz.le)
  have hJ : 0 ≤ h2 sp.moment B + sp.moment (extra D R) := by
    apply add_nonneg
    · exact Fund.moment_nonneg_pos sp (fun _ _ _ => sq_nonneg _)
    apply Fund.moment_nonneg_pos
    intro z hz _
    unfold extra
    split <;> positivity
  rw [← active_id]
  have h := env_base le_rfl (mu_square sp (upper R)) hJ (by norm_num) (by norm_num)
    capped_active (by linarith only [hm,hH,hJ])
  exact h.shrink (by linarith only [ha]) (size_raise sp R B hx)

end Arbor.LowKernel
end
end

section
noncomputable section
namespace Arbor.LowKernel

variable {W : Type*} [Fintype W] {A : W → W → Prop} (sp : SpeSplit A (bias A))

theorem quad_nn (P B : Spec) : 0 ≤ quad sp.moment P B := by
  rw [quad,←sp.sq_pair]
  exact spe_avg_nn fun _ => sq_nonneg _

theorem root_le (R B : Spec) {τ : ℝ} (hτ : 0 < τ) :
    root sp.moment R B ≤ sp.moment B+1/(4*τ)+τ*quad sp.moment (fun z => 1+R z) B := by
  let H := quad sp.moment (fun z => 1+R z) B
  have hh : 0 ≤ H := quad_nn sp _ _
  have he : Real.sqrt H - τ*H ≤ 1/(4*τ) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [sq_nonneg (1-2*τ*Real.sqrt H),
      congrArg (fun t => t*τ^2) (Real.sq_sqrt hh)]
  unfold root
  change sp.moment B + Real.sqrt H ≤ sp.moment B + 1/(4*τ) + τ*H
  linarith only [he]

theorem root_avg (R B : Spec) [Nonempty W] :
    2*avg (fun x => max (-(sp.pair (fun z => 1+R z) B x)) 0) ≤ root sp.moment R B := by
  have h := Cubic.negpart_avg (sp.pair (fun z => 1+R z) B)
  rw [sp.avg_pair,sp.sq_pair,sub_neg_eq_add,add_comm] at h
  exact h

theorem root_nn (R B : Spec) [Nonempty W] : 0 ≤ root sp.moment R B :=
  le_trans (mul_nonneg (by norm_num) (spe_avg_nn fun _ => le_max_right _ _)) (root_avg sp R B)

theorem shifted_avg [Nonempty W] (Qr Qi : Spec) (b : ℝ) :
    avg (fun x => (sp.pair Qr Qi x + b)^2) = shifted sp.moment Qr Qi b := by
  have h (x : W) : (sp.pair Qr Qi x+b)^2 =
      sp.pair Qr Qi x ^2 + 2*b*sp.pair Qr Qi x + b^2 := by ring
  simp only [h,spe_avg_add,spe_avg_const,spe_avg_smul,sp.sq_pair,sp.avg_pair,shifted,quad]
  ring

theorem shifted_nn [Nonempty W] (Qr Qi : Spec) (b : ℝ) : 0 ≤ shifted sp.moment Qr Qi b := by
  rw [← shifted_avg]
  exact spe_avg_nn fun _ => sq_nonneg _

theorem disc_range {a : ℝ} (ha : 0 ≤ a) : 0 ≤ disc a ∧ disc a ≤ 1 :=
  ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha)⟩

theorem loss_nn [Nonempty W] (R B Qr Qi : Spec) {a b α β C : ℝ}
    (ha : 0 ≤ a) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hc : 0 ≤ C) :
    0 ≤ loss sp.moment R B Qr Qi a b α β C := by
  have hu := sub_nonneg.mpr (disc_range ha).2
  have hv := (disc_range ha).1
  have hq := shifted_nn sp Qr Qi b
  have hz := root_nn sp R B
  unfold loss
  positivity

def penalty (a b α β : ℝ) (L Q : W → ℝ) (x : W) :=
  (1 - disc a) * max (-L x) 0 + disc a *
    (α * (Q x + b)^2 + β*max 0 (-(1+a) - L x))

omit [Fintype W] in
theorem penalty_nn {a b α β : ℝ} (L Q : W → ℝ) (ha : 0 ≤ a)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (x : W) : 0 ≤ penalty a b α β L Q x := by
  have hu := sub_nonneg.mpr (disc_range ha).2
  have hv := (disc_range ha).1
  unfold penalty
  exact add_nonneg (mul_nonneg hu (le_max_right _ _)) (mul_nonneg hv
    (add_nonneg (mul_nonneg hα (sq_nonneg _)) (mul_nonneg hβ (le_max_left _ _))))

theorem avg_penalty [Nonempty W] (R B Qr Qi : Spec) {a b α β C : ℝ}
    (ha : 0 ≤ a) (hβ : 0 ≤ β) (hR : R 0 = 0)
    (hc : Envelope (1+a) (size sp.moment R B) C) :
    2 * avg (penalty a b α β (sp.pair (fun z => 1+R z) B) (sp.pair Qr Qi)) ≤
      loss sp.moment R B Qr Qi a b α β C := by
  have hu := sub_nonneg.mpr (disc_range ha).2
  have hv := (disc_range ha).1
  rw [size_eq] at hc
  have hh := mean_clip A _ hc
  rw [inverse_act sp R B hR] at hh
  unfold penalty
  simp only [spe_avg_add,spe_avg_smul,shifted_avg,loss]
  linarith only [mul_le_mul_of_nonneg_left (root_avg sp R B) hu,
    mul_le_mul_of_nonneg_left hh (mul_nonneg hv hβ)]

theorem bound_row [Nonempty W] {f : W → ℝ} (R B Qr Qi : Spec) {a b m α β C : ℝ}
    (ha : 0 ≤ a) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hR : R 0 = 0)
    (hc : Envelope (1+a) (size sp.moment R B) C)
    (h : ∀ x, f x ≤ Real.exp m *
      (1 + sp.pair (fun z => 1+R z) B x +
        penalty a b α β (sp.pair (fun z => 1+R z) B) (sp.pair Qr Qi) x)) :
    Bound A f m (sp.pair (fun z => 1+R z) B)
      (sp.moment B - loss sp.moment R B Qr Qi a b α β C) := by
  refine bound_weaken (affine_bound (penalty_nn _ _ ha hα hβ) h) ?_
  rw [sp.avg_pair,neg_neg]
  exact sub_le_sub_left (avg_penalty sp R B Qr Qi ha hβ hR hc) _

end Arbor.LowKernel
end
end

section
noncomputable section
namespace Arbor.LowKernel

def Qval (cfg : Config) (i l j : ℝ) :=
  i+l+j + (cfg.k-1)*((i+l)/2+j)+cfg.d*(i-l)/2

def Pen (cfg : Config) (a b L Q : ℝ) :=
  (1-disc a) * max (-L) 0 + disc a * (cfg.α * (Q+b)^2 + cfg.β * max 0 (-(1+a)-L))

def Lifts (cfg : Config) (l₁ l₂ a b corr : ℝ) : Prop :=
  ∀ i l j : ℝ, |i| ≤ 1-l₁ → |l| ≤ 1-l₂ →
    (1+i-l₁)*(1+l-l₂)*Real.exp (j+l₁+l₂-corr-((i+l)/2+j)^2/6) ≤
      1+(i+l+j)+Pen cfg a b (i+l+j) (Qval cfg i l j)

def SymCore (cfg : Config) : Prop :=
  cfg.d = 0 ∧ ∀ x b y : ℝ, 0 ≤ x → 0 ≤ b → (b=0 ∨ b ≤ min x (2-x)) →
    (x-b)^2 * Real.exp (1-x+3/2*b+y-y^2/6) ≤
      x+y+cfg.α*(x-1+cfg.k*y)^2+cfg.β*max 0 (-x-y)

theorem mixed_core : SymCore mixed := by
  refine ⟨rfl,fun x b y hx hb h => ?_⟩
  norm_num [mixed,Config.β]
  exact LowScalar.sym35 x b y hx hb h

theorem zero_core : SymCore zeroThree := by
  refine ⟨rfl,fun x b y hx hb h => ?_⟩
  norm_num [zeroThree,Config.β]
  exact LowScalar.sym36 x b y hx hb h

theorem full_core : SymCore full := by
  refine ⟨rfl,fun x b y hx hb h => ?_⟩
  norm_num [full,Config.β]
  exact LowScalar.sym32 x b y hx hb h

theorem pos_neq_neg (a : ℝ) : a = pos a - neg a := by
  unfold pos neg
  rcases le_total a 0 with h|h
  · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]; ring
  rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]; ring

theorem param_shift {x b : ℝ} (hx : |x| ≤ 1-b) :
    0 ≤ 1+x+neg b ∧ (pos b=0 ∨ pos b ≤ min (1+x+neg b) (2-(1+x+neg b))) := by
  rw [abs_le] at hx
  unfold pos neg
  rcases le_total b 0 with h|h
  · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]
    exact ⟨by linarith,Or.inl rfl⟩
  rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]
  exact ⟨by linarith, Or.inr (le_min (by linarith) (by linarith))⟩

theorem discard (cfg : Config) {a b L Q x y : ℝ} (ha : 0 ≤ a) (h : x+y=1+a+L) :
    disc a * (x+y+cfg.α*(Q+b)^2+cfg.β*max 0 (-x-y)) ≤
      1+L+Pen cfg a b L Q := by
  have hd := mul_le_mul_of_nonneg_left (Real.add_one_le_exp a) (disc_range ha).1
  rw [show disc a * Real.exp a = 1 by rw [disc,←Real.exp_add,neg_add_cancel,Real.exp_zero]] at hd
  have hu := mul_le_mul_of_nonneg_left (le_max_left (-L) 0) (sub_nonneg.mpr (disc_range ha).2)
  rw [h,show -x-y = -(1+a)-L by linarith only [h],Pen]
  linarith only [hd,hu]

theorem sym_lifts {cfg : Config} (h : SymCore cfg) (l₁ l₂ : ℝ) :
    Lifts cfg l₁ l₂ (stdA l₁ l₂) (stdA l₁ l₂) (pos (ell l₁ l₂)/2) := by
  intro i l j hi hl
  let a := stdA l₁ l₂
  let b := pos (ell l₁ l₂)
  let x := 1+(i+l)/2+a
  let y := (i+l)/2+j
  have ha : 0 ≤ a := le_max_right _ _
  have hb : 0 ≤ b := le_max_right _ _
  have hab : (l₁+l₂)/2 = b-a := pos_neq_neg _
  have hxl : |(i+l)/2| ≤ 1-ell l₁ l₂ := by
    rw [abs_le] at hi hl ⊢
    unfold ell
    constructor <;> linarith only [hi.1,hi.2,hl.1,hl.2]
  obtain ⟨hx,hb'⟩ := param_shift hxl
  have h₁ : (1+i-l₁)*(1+l-l₂) ≤ (x-b)^2 := by
    have he : x-b = ((1+i-l₁)+(1+l-l₂))/2 := by unfold x; linarith only [hab]
    rw [he]
    linarith only [sq_nonneg ((1+i-l₁)-(1+l-l₂))]
  have he : j+l₁+l₂-b/2-y^2/6 = -a + (1-x+3/2*b+y-y^2/6) := by
    unfold x y
    linarith only [hab]
  have hd : x-1+cfg.k*y = Qval cfg i l j + a := by
    unfold Qval x y
    rw [h.1]
    ring
  change (1+i-l₁)*(1+l-l₂)*Real.exp (j+l₁+l₂-b/2-y^2/6) ≤ _
  refine le_trans (mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le) ?_
  rw [he,Real.exp_add,mul_left_comm,← disc]
  have hf := h.2 x b y hx hb hb'
  rw [hd] at hf
  refine (mul_le_mul_of_nonneg_left hf (disc_range ha).1).trans ?_
  exact discard cfg ha (by unfold x y; ring)

end Arbor.LowKernel
end
end

section
noncomputable section
namespace Arbor.LowKernel

def AsymCore (cfg : Config) : Prop :=
  ∀ S P b y : ℝ, 0 ≤ S → 0 ≤ P → 0 ≤ b → (b=0 ∨ b ≤ min P (2-P)) →
    let x := (S+P)/2
    let r := x-1+cfg.d*((P-S)/2)
    S*(P-b)*Real.exp (1-x+3/4*b+y-y^2/6) ≤
      x+y+cfg.α*(r+cfg.k*y)^2+cfg.β*max 0 (-x-y)

theorem paired_core : AsymCore paired := by
  intro S P b y hS hP hb hb'
  norm_num [paired, Config.β]
  exact LowScalar.asym150 S P b y hS hP hb hb'

theorem oe_core : AsymCore oe := by
  intro S P b y hS hP hb hb'
  have h := LowScalar.asymNeg160 S P b y hS hP hb hb'
  norm_num [oe,Config.β] at h ⊢
  exact h

theorem shifted_reserve {l x : ℝ} (h : |x| ≤ 1-l) :
    1+x-l ≤ Real.exp (-(pos l)/2)*(1+x+neg l) := by
  rcases le_total 0 l with hl|hl
  · rw [pos,neg,max_eq_left hl,max_eq_right (neg_nonpos.mpr hl),add_zero]
    exact linear_reserve h hl
  rw [pos,neg,max_eq_right hl,max_eq_left (neg_nonneg.mpr hl)]
  simp [sub_eq_add_neg]

def asShift (cfg : Config) (l₁ l₂ : ℝ) :=
  actA l₁ l₂ + cfg.d * ((neg l₁-neg l₂)/2)

theorem asym_lifts {cfg : Config} (h : AsymCore cfg) (l₁ l₂ : ℝ) :
    Lifts cfg l₁ l₂ (actA l₁ l₂) (asShift cfg l₁ l₂) (pos l₁/4+pos l₂/2) := by
  intro i l j hi hl
  let S := 1+l+neg l₂
  let P := 1+i+neg l₁
  let a := actA l₁ l₂
  let x := (S+P)/2
  let y := (i+l)/2+j
  let b := pos l₁
  let r := x-1+cfg.d*((P-S)/2)
  have ha : 0 ≤ a := add_nonneg
    (div_nonneg (le_max_right _ _) (by norm_num)) (div_nonneg (le_max_right _ _) (by norm_num))
  have hb : 0 ≤ b := le_max_right _ _
  have ht : 0 ≤ 1+i-l₁ := by linarith only [(abs_le.mp hi).1]
  have hp : 1+i-l₁ = P-b := by
    unfold P b
    linarith only [pos_neq_neg l₁]
  have hx : x+y=1+a+(i+l+j) := by
    unfold x y S P a actA
    ring
  have he : -(pos l₂)/2+(j+l₁+l₂-(pos l₁/4+pos l₂/2)-y^2/6) =
      -a + (1-x+3/4*b+y-y^2/6) := by
    unfold a actA b x S P y
    linarith only [pos_neq_neg l₁, pos_neq_neg l₂]
  have hq : r + cfg.k*y = Qval cfg i l j + asShift cfg l₁ l₂ := by
    unfold r x S P y Qval asShift actA
    ring
  have hh := h S P b y (param_shift hl).1 (param_shift hi).1 hb (param_shift hi).2
  change S*(P-b)*Real.exp (1-x+3/4*b+y-y^2/6) ≤
    x+y+cfg.α*(r+cfg.k*y)^2+cfg.β*max 0 (-x-y) at hh
  rw [hq] at hh
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (shifted_reserve hl) ht) (Real.exp_pos _).le).trans ?_
  have he' (E : ℝ) : (1+i-l₁)*(Real.exp (-(pos l₂)/2)*S)*Real.exp E =
      S*(P-b)*Real.exp (-(pos l₂)/2+E) := by
    rw [hp,Real.exp_add]
    ring
  rw [he',he,Real.exp_add,mul_left_comm,←disc]
  exact (mul_le_mul_of_nonneg_left hh (disc_range ha).1).trans (discard cfg ha hx)

theorem act_lifts (l₁ l₂ : ℝ) :
    Lifts paired l₁ l₂ (actA l₁ l₂) (actShift l₁ l₂) (pos l₁/4+pos l₂/2) := by
  rw [show actShift l₁ l₂ = asShift paired l₁ l₂ by
    unfold actShift asShift actA paired; dsimp only; ring]
  exact asym_lifts paired_core l₁ l₂

theorem fixed_lifts {cfg : Config} (h : AsymCore cfg) (l₁ : ℝ) :
    Lifts cfg l₁ 0 (stdA l₁ 0) ((1+cfg.d)*stdA l₁ 0) (pos (ell l₁ 0)/2) := by
  have hp : pos (ell l₁ 0)/2 = pos l₁/4+pos 0/2 := by
    unfold pos ell
    rw [add_zero,max_self]
    rcases le_total l₁ 0 with hn|hn
    · rw [max_eq_right hn,max_eq_right (by linarith : l₁/2 ≤ 0)]
      ring
    · rw [max_eq_left hn,max_eq_left (by linarith : 0 ≤ l₁/2)]
      ring
  have ha : stdA l₁ 0 = actA l₁ 0 := by
    unfold stdA actA neg ell
    rw [add_zero, neg_zero,max_self]
    rcases le_total (-l₁) 0 with hn|hn
    · rw [max_eq_right hn,max_eq_right (by linarith : -(l₁/2) ≤ 0)]
      ring
    · rw [max_eq_left hn,max_eq_left (by linarith : 0 ≤ -(l₁/2))]
      ring
  have hs : (1+cfg.d)*actA l₁ 0 = asShift cfg l₁ 0 := by
    unfold asShift actA neg
    rw [neg_zero,max_self]
    ring
  rw [ha,hs,hp]
  exact asym_lifts h _ _

end Arbor.LowKernel
end
end

section
noncomputable section
namespace Arbor.LowKernel

def mass (m₁ l₁ m₂ l₂ m₃ l₃ corr u : ℝ) :=
  (m₁-l₁)+(m₂-l₂)+(m₃-l₃)+corr+u/6

theorem Lifts.product {cfg : Config} {l₁ l₂ a b corr m₁ m₂ m₃ l₃ i l j u f : ℝ}
    (h : Lifts cfg l₁ l₂ a b corr)
    (hi : |i| ≤ 1-l₁) (hl : |l| ≤ 1-l₂) (hu : ((i+l)/2+j)^2 ≤ u)
    (hf : f ≤ Real.exp m₁*(1+i-l₁) * (Real.exp m₂*(1+l-l₂)) * (Real.exp m₃*(1+j-l₃))) :
    f ≤ Real.exp (mass m₁ l₁ m₂ l₂ m₃ l₃ corr u) * (1+(i+l+j)+Pen cfg a b (i+l+j) (Qval cfg i l j)) := by
  have hp : 0 ≤ 1+i-l₁ := by linarith only [(abs_le.mp hi).1]
  have hq : 0 ≤ 1+l-l₂ := by linarith only [(abs_le.mp hl).1]
  have hj : 1+j-l₃ ≤ Real.exp (j-l₃) := by linarith only [Real.add_one_le_exp (j-l₃)]
  let m := mass m₁ l₁ m₂ l₂ m₃ l₃ corr u
  let y := (i+l)/2+j
  have hm : m₁+m₂+m₃+(j-l₃) ≤ m+(j+l₁+l₂-corr-y^2/6) := by
    unfold m mass y
    linarith only [hu]
  have h₁ := hf.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hj (Real.exp_pos m₃).le) (by positivity))
  have h₂ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hm)
    (mul_nonneg hp hq)
  simp only [Real.exp_add] at h₂
  have h₃ := mul_le_mul_of_nonneg_left (h i l j hi hl) (Real.exp_pos m).le
  change f ≤ Real.exp m * _
  unfold y at h₂
  linarith only [h₁,h₂,h₃]

variable {n : ℕ} {W : Type*} [Fintype W] {A : W → W → Prop}
    {s t : Fin n → Bool} {c : Fin n → Chart} {v : Entry} {i l j : Fin n}

theorem Scene.rem (hs : Scene s t c v i l j) (z : ℝ) :
    remA v z = z*((c j).entry.b z-(c i).entry.b z-(c l).entry.b z) := by
  rw [remA,hs.row,Chart.row,hs.triple.sum,hs.si,hs.sl,hs.sj,bandSign_true,bandSign_false]
  ring

theorem Scene.rem_zero (hs : Scene s t c v i l j) : remA v 0 = 0 := by
  rw [hs.rem,zero_mul]

theorem Scene.mu_eq (hs : Scene s t c v i l j) (sp : SpeSplit A (bias A)) :
    mu sp.moment (remA v) =
      sp.moment (c j).entry.b - sp.moment (c i).entry.b - sp.moment (c l).entry.b := by
  rw [mu,← sp.moment_sub,← sp.moment_sub]
  apply Fund.moment_eq_pos
  intro z hz _
  rw [hs.rem,mul_div_cancel_left₀ _ hz.ne']

theorem a_eq (v : Entry) : (fun z => 1+remA v z) = v.a := by
  funext z
  unfold remA
  ring

theorem Scene.total (hs : Scene s t c v i l j) (sp : SpeSplit A (bias A)) (x : W) :
    (c i).outFun sp (s i) (t i) x + (c l).outFun sp (s l) (t l) x +
      (c j).outFun sp (s j) (t j) x = sp.pair (fun z => 1+remA v z) v.b x := by
  rw [a_eq,hs.row,hs.col,← Chart.outFun_sum,hs.triple.sum]

theorem Scene.y (hs : Scene s t c v i l j) (sp : SpeSplit A (bias A)) (x : W) :
    ((c i).outFun sp (s i) (t i) x + (c l).outFun sp (s l) (t l) x)/2 +
      (c j).outFun sp (s j) (t j) x =
      sp.pair (yr (remA v) (c j).entry.b) (yi v.b (side (t j) (c j))) x := by
  have hr : yr (remA v) (c j).entry.b = fun z => 1/2*((1+remA v z)+(c j).entry.first (s j) z) := by
    funext z
    rw [yr,Entry.first,hs.sj,bandSign_false]
    ring
  have hi : yi v.b (side (t j) (c j)) = fun z => 1/2*(v.b z+(c j).entry.second (t j) z) := by
    funext z
    rw [yi,side]
    ring
  rw [hr,hi,sp.pair_smul,sp.pair_add,Pi.smul_apply,Pi.add_apply,smul_eq_mul,← hs.total]
  unfold Chart.outFun
  ring

theorem Scene.y_bound [Nonempty W] (hs : Scene s t c v i l j) (sp : SpeSplit A (bias A)) (x : W) :
    (((c i).outFun sp (s i) (t i) x + (c l).outFun sp (s l) (t l) x)/2 +
      (c j).outFun sp (s j) (t j) x)^2 ≤ parentU sp.moment v t c j := by
  rw [hs.y]
  exact sp.point_sq_pair _ _ (by simp [yr,hs.rem_zero]) x

end Arbor.LowKernel
end
end

section
noncomputable section
namespace Arbor.LowKernel

variable {n : ℕ} {W : Type*} [Fintype W] {A : W → W → Prop}
    {s t : Fin n → Bool} {c : Fin n → Chart} {v : Entry} {i l j : Fin n}

def qReal (cfg : Config) (v : Entry) (c : Fin n → Chart) (i l j : Fin n) :=
  qr (remA v) (c j).entry.b (c i).entry.b (c l).entry.b cfg.k cfg.d

def qImag (cfg : Config) (v : Entry) (t : Fin n → Bool) (c : Fin n → Chart)
    (i l j : Fin n) :=
  qi v.b (side (t j) (c j)) (side (t i) (c i)) (side (t l) (c l)) cfg.k cfg.d

theorem Scene.q_real (hs : Scene s t c v i l j) (cfg : Config) :
    qReal cfg v c i l j = fun z => ((1+remA v z) + (cfg.k-1)*yr (remA v) (c j).entry.b z)
      + (cfg.d/2)*((c i).entry.first (s i) z - (c l).entry.first (s l) z) := by
  funext z
  unfold qReal qr Entry.first
  rw [hs.si,hs.sl,bandSign_true]
  ring

theorem q_imag (cfg : Config) (v : Entry) (t : Fin n → Bool) (c : Fin n → Chart)
    (i l j : Fin n) :
    qImag cfg v t c i l j = fun z => (v.b z+(cfg.k-1)*yi v.b (side (t j) (c j)) z)
      + (cfg.d/2)*((c i).entry.second (t i) z - (c l).entry.second (t l) z) := by
  funext z
  unfold qImag qi side
  ring

theorem Scene.q_eq (hs : Scene s t c v i l j) (sp : SpeSplit A (bias A)) (cfg : Config)
    (x : W) :
    Qval cfg ((c i).outFun sp (s i) (t i) x) ((c l).outFun sp (s l) (t l) x)
      ((c j).outFun sp (s j) (t j) x) =
      sp.pair (qReal cfg v c i l j) (qImag cfg v t c i l j) x := by
  rw [hs.q_real,q_imag,sp.pair_add,sp.pair_add,sp.pair_smul,sp.pair_smul,sp.pair_sub]
  simp only [Pi.add_apply,Pi.smul_apply, Pi.sub_apply,smul_eq_mul]
  rw [← hs.total, ← hs.y]
  unfold Qval Chart.outFun
  ring

variable [Nonempty W]
variable {sp : SpeSplit A (bias A)} {cfg : Config} {m₁ l₁ m₂ l₂ m₃ l₃ a b corr C : ℝ}

theorem Scene.bounded (hs : Scene s t c v i l j)
    (hi : Duo sp (c i) m₁ l₁) (hl : Duo sp (c l) m₂ l₂) (hj : Duo sp (c j) m₃ l₃)
    (ha : 0 ≤ a) (hα : 0 ≤ cfg.α) (hβ : 0 ≤ cfg.β)
    (hc : Envelope (1+a) (size sp.moment (remA v) v.b) C)
    (hr : Lifts cfg l₁ l₂ a b corr) :
    Bound A (msg (skew A) (Chart.node n s t c v).signed)
      (mass m₁ l₁ m₂ l₂ m₃ l₃ corr (parentU sp.moment v t c j)) (sp.pair v.a v.b)
      (parentL sp.moment cfg v t c i l j a b C) := by
  have h : sp.pair v.a v.b = sp.pair (fun z => 1+remA v z) v.b := by rw [a_eq]
  rw [h]
  refine bound_row sp (remA v) v.b (qReal cfg v c i l j) (qImag cfg v t c i l j)
    ha hα hβ hs.rem_zero hc ?_
  intro x
  rw [Chart.input_prod, hs.triple.prod]
  obtain ⟨hin,hi',hmi⟩ := hi.out (s i) (t i) x
  obtain ⟨hln,hl',hml⟩ := hl.out (s l) (t l) x
  obtain ⟨hjn,hj',_⟩ := hj.out (s j) (t j) x
  have hprod := Cubic.three_prod hin hln hjn hi' hl' hj'
  have hp := hr.product hmi hml (hs.y_bound sp x) hprod
  rw [hs.total sp x, hs.q_eq sp cfg x] at hp
  exact hp

theorem Scene.duo (hs : Scene s t c v i l j)
    (hi : Duo sp (c i) m₁ l₁) (hl : Duo sp (c l) m₂ l₂) (hj : Duo sp (c j) m₃ l₃)
    (ha : 0 ≤ a) (hα : 0 ≤ cfg.α) (hβ : 0 ≤ cfg.β)
    (hc : Envelope (1+a) (size sp.moment (remA v) v.b) C)
    (hr : Lifts cfg l₁ l₂ a b corr) :
    Duo sp (Chart.node n s t c v)
      (mass m₁ l₁ m₂ l₂ m₃ l₃ corr (parentU sp.moment v t c j))
      (parentL sp.moment cfg v t c i l j a b C) ∧
      parentL sp.moment cfg v t c i l j a b C ≤ sp.moment v.b := by
  refine ⟨⟨hs.bounded hi hl hj ha hα hβ hc hr,?_⟩,?_⟩
  · have he : sp.opposite.moment = sp.moment := funext sp.opposite_moment
    have hc' : Envelope (1+a) (size sp.opposite.moment (remA v) v.b) C := by rwa [he]
    have h' := hs.bounded hi.swap hl.swap hj.swap ha hα hβ hc' hr
    rw [he] at h'
    exact h'
  · unfold parentL lam
    apply sub_le_self
    exact loss_nn sp _ _ _ _ ha hα hβ hc.1

end Arbor.LowKernel
end
end

section
noncomputable section
namespace Arbor.LowKernel

variable {n : ℕ} {W : Type*} [Fintype W] [Nonempty W] {A : W → W → Prop}
    {s t : Fin n → Bool} {c : Fin n → Chart} {v : Entry} {i l j : Fin n}
    {sp : SpeSplit A (bias A)} {m₁ l₁ m₂ l₂ m₃ l₃ : ℝ}

theorem stdA_nn (l₁ l₂ : ℝ) : 0 ≤ stdA l₁ l₂ := le_max_right _ _

theorem actA_nn (l₁ l₂ : ℝ) : 0 ≤ actA l₁ l₂ := by
  unfold actA neg
  exact add_nonneg (div_nonneg (le_max_right _ _) (by norm_num))
    (div_nonneg (le_max_right _ _) (by norm_num))

omit [Nonempty W] in
theorem Scene.mu_le (hs : Scene s t c v i l j)
    (h₁ : l₁ ≤ sp.moment (c i).entry.b) (h₂ : l₂ ≤ sp.moment (c l).entry.b) :
    mu sp.moment (remA v) ≤ sp.moment (c j).entry.b+2*stdA l₁ l₂ := by
  rw [hs.mu_eq]
  have h : -((l₁+l₂)/2) ≤ stdA l₁ l₂ := le_max_left _ _
  linarith only [h,h₁,h₂]

theorem Scene.mixed_duo (hs : Scene s t c v i l j)
    (hi : Duo sp (c i) m₁ l₁) (hl : Duo sp (c l) m₂ l₂) (hj : Duo sp (c j) m₃ l₃) :
    Duo sp (Chart.node n s t c v)
      (stdM m₁ l₁ m₂ l₂ m₃ l₃ (parentU sp.moment v t c j))
      (parentL sp.moment mixed v t c i l j (stdA l₁ l₂) (stdA l₁ l₂)
        (symClip sp.moment (remA v) v.b (stdA l₁ l₂))) ∧
    parentL sp.moment mixed v t c i l j (stdA l₁ l₂) (stdA l₁ l₂)
        (symClip sp.moment (remA v) v.b (stdA l₁ l₂)) ≤ sp.moment v.b := by
  refine hs.duo (cfg:=mixed) hi hl hj (stdA_nn _ _)
    (by norm_num [mixed]) (by norm_num [Config.β,mixed]) ?_ ?_
  · exact sym_env sp _ _ (stdA_nn _ _)
  · exact sym_lifts mixed_core _ _

theorem Scene.zero_duo (hs : Scene s t c v i l j)
    (hi : Duo sp (c i) m₁ l₁) (hl : Duo sp (c l) m₂ l₂) (hj : Duo sp (c j) m₃ l₃) :
    Duo sp (Chart.node n s t c v)
      (stdM m₁ l₁ m₂ l₂ m₃ l₃ (parentU sp.moment v t c j))
      (parentL sp.moment zeroThree v t c i l j (stdA l₁ l₂) (stdA l₁ l₂)
        (symClip sp.moment (remA v) v.b (stdA l₁ l₂))) ∧
    parentL sp.moment zeroThree v t c i l j (stdA l₁ l₂) (stdA l₁ l₂)
        (symClip sp.moment (remA v) v.b (stdA l₁ l₂)) ≤ sp.moment v.b := by
  refine hs.duo (cfg:=zeroThree) hi hl hj (stdA_nn _ _)
    (by norm_num [zeroThree]) (by norm_num [Config.β,zeroThree]) ?_ ?_
  · exact sym_env sp _ _ (stdA_nn _ _)
  · exact sym_lifts zero_core _ _

theorem Scene.full_duo (hs : Scene s t c v i l j)
    (hi : Duo sp (c i) m₁ l₁) (hl : Duo sp (c l) m₂ l₂) (hj : Duo sp (c j) m₃ l₃) :
    Duo sp (Chart.node n s t c v)
      (stdM m₁ l₁ m₂ l₂ m₃ l₃ (parentU sp.moment v t c j))
      (parentL sp.moment full v t c i l j (stdA l₁ l₂) (stdA l₁ l₂)
        (symClip sp.moment (remA v) v.b (stdA l₁ l₂))) ∧
    parentL sp.moment full v t c i l j (stdA l₁ l₂) (stdA l₁ l₂)
        (symClip sp.moment (remA v) v.b (stdA l₁ l₂)) ≤ sp.moment v.b := by
  refine hs.duo (cfg:=full) hi hl hj (stdA_nn _ _)
    (by norm_num [full]) (by norm_num [Config.β,full]) ?_ ?_
  · exact sym_env sp _ _ (stdA_nn _ _)
  · exact sym_lifts full_core _ _

theorem Scene.pair_duo (hs : Scene s t c v i l j)
    (hi : Duo sp (c i) m₁ l₁) (hl : Duo sp (c l) m₂ l₂) (hj : Duo sp (c j) m₃ l₃)
    (h0 : l₂ = 0) (h₁ : l₁ ≤ sp.moment (c i).entry.b) (h₂ : l₂ ≤ sp.moment (c l).entry.b) :
    Duo sp (Chart.node n s t c v)
      (stdM m₁ l₁ m₂ l₂ m₃ l₃ (parentU sp.moment v t c j))
      (parentL sp.moment paired v t c i l j (stdA l₁ l₂) (5/2*stdA l₁ l₂)
        (pairClip sp.moment (remA v) v.b (c j).entry.b (stdA l₁ l₂) 0.14 0.65)) ∧
    parentL sp.moment paired v t c i l j (stdA l₁ l₂) (5/2*stdA l₁ l₂)
        (pairClip sp.moment (remA v) v.b (c j).entry.b (stdA l₁ l₂) 0.14 0.65) ≤ sp.moment v.b := by
  refine hs.duo (cfg:=paired) hi hl hj (stdA_nn _ _)
    (by norm_num [paired]) (by norm_num [Config.β,paired]) ?_ ?_
  · exact pair_env sp _ _ _ (stdA_nn _ _) (hs.mu_le h₁ h₂) (by norm_num) (by norm_num)
      (by norm_num) capped_pair
  · subst l₂
    have hh := fixed_lifts paired_core l₁
    norm_num [paired] at hh ⊢
    exact hh

theorem Scene.oe_duo (hs : Scene s t c v i l j)
    (hi : Duo sp (c i) m₁ l₁) (hl : Duo sp (c l) m₂ l₂) (hj : Duo sp (c j) m₃ l₃)
    (h0 : l₂ = 0) (h₁ : l₁ ≤ sp.moment (c i).entry.b) (h₂ : l₂ ≤ sp.moment (c l).entry.b) :
    Duo sp (Chart.node n s t c v)
      (stdM m₁ l₁ m₂ l₂ m₃ l₃ (parentU sp.moment v t c j))
      (parentL sp.moment oe v t c i l j (stdA l₁ l₂) (-3/5*stdA l₁ l₂)
        (pairClip sp.moment (remA v) v.b (c j).entry.b (stdA l₁ l₂) 0.19 0.625)) ∧
    parentL sp.moment oe v t c i l j (stdA l₁ l₂) (-3/5*stdA l₁ l₂)
        (pairClip sp.moment (remA v) v.b (c j).entry.b (stdA l₁ l₂) 0.19 0.625) ≤ sp.moment v.b := by
  refine hs.duo (cfg:=oe) hi hl hj (stdA_nn _ _)
    (by norm_num [oe]) (by norm_num [Config.β,oe]) ?_ ?_
  · exact pair_env sp _ _ _ (stdA_nn _ _) (hs.mu_le h₁ h₂) (by norm_num) (by norm_num)
      (by norm_num) capped_oe
  · subst l₂
    have hh := fixed_lifts oe_core l₁
    norm_num [oe] at hh ⊢
    exact hh

theorem Scene.active_duo (hs : Scene s t c v i l j)
    (hi : Duo sp (c i) m₁ l₁) (hl : Duo sp (c l) m₂ l₂) (hj : Duo sp (c j) m₃ l₃)
    {D : ℝ} (_hD : 0 ≤ D) (hD2 : D ≤ 2) :
    Duo sp (Chart.node n s t c v)
      (actM m₁ l₁ m₂ l₂ m₃ l₃ (parentU sp.moment v t c j))
      (parentL sp.moment paired v t c i l j (actA l₁ l₂) (actShift l₁ l₂)
        (activeClip sp.moment (remA v) v.b D)) ∧
    parentL sp.moment paired v t c i l j (actA l₁ l₂) (actShift l₁ l₂)
        (activeClip sp.moment (remA v) v.b D) ≤ sp.moment v.b := by
  have he (u : ℝ) : actM m₁ l₁ m₂ l₂ m₃ l₃ u = mass m₁ l₁ m₂ l₂ m₃ l₃ (pos l₁/4+pos l₂/2) u := by unfold mass actM; ring
  rw [he]
  refine hs.duo (cfg:=paired) hi hl hj (actA_nn _ _)
    (by norm_num [paired]) (by norm_num [Config.β,paired]) ?_ ?_
  · exact active_env sp _ _ (actA_nn _ _) hD2
  · exact act_lifts _ _

end Arbor.LowKernel
end
end
