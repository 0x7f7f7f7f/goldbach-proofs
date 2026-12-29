import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.B015
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2

-- OAI.NumberTheory.RankCircuits.Analytic.Gauge
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.GScan

open Real Set

lemma exp_pair (x : ℝ) : exp x * exp (-x) = 1 := by rw [← exp_add]; simp

def free (s : ℝ) : ℝ := (s * log s - s) / 2

def plane (s h : ℝ) : ℝ := s * h - (exp h)^2 / 2

def gauge (g s : ℝ) : ℝ :=
  sSup (plane s '' Icc (-g) g)

lemma gauge_support {g : ℝ} (hg : 0 ≤ g) (s : ℝ) :
    ∃ h, |h| ≤ g ∧ gauge g s = plane s h ∧
      ∀ k, |k| ≤ g → plane s k ≤ gauge g s := by
  obtain ⟨h,hh,hm⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (show -g ≤ g by letI : ∀ {K : Type _} [Field K] [LinearOrder K] [IsStrictOrderedRing K], OAI.NumberTheory.RankCircuits.Cash.Proof.Setup K := fun {_} f o h => ⟨f, o, h⟩; exact (let _s0 := Cash.Proof.z;
let _s1 := Cash.Proof.eps;
let _s2 := Cash.Proof.normAtom g;
let _s3 := Cash.Proof.pre g (nat_lit 1) _s1;
let _s4 := Cash.Proof.leaf (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) _s3;
let _s5 := Cash.Proof.leaf (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) _s3;
let _s6 := Cash.Proof.leaf (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 2) (nat_lit 0)) _s3;
let _s7 := Cash.Proof.cLeaf _s3 (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (Eq.refl true);
let _s8 := Cash.Proof.normNeg g _s4 _s5 _s2 _s7;
Classical.byContradiction fun (h : ¬-g ≤ g) => Cash.Proof.hfalse (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _s4 _s5 _s0 (Cash.Proof.certify Cash.Proof.Kind.ge (OfNat.ofNat (nat_lit 0)) g _s4 (Cash.Proof.normSub g (OfNat.ofNat (nat_lit 0)) _s4 _s0 _s4 _s2 (Cash.Proof.normNeg (OfNat.ofNat (nat_lit 0)) _s0 _s0 Cash.Proof.normZero (Cash.Proof.azl _s0)) (Cash.Proof.azr _s4)) hg) (Cash.Proof.hmul Cash.Proof.Kind.gt Cash.Proof.Kind.gt _s6 (Cash.Proof.leaf (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 1)) _s1) _s5 (Cash.Proof.certify Cash.Proof.Kind.gt g (-g) _s6 (Cash.Proof.normSub (-g) g _s5 _s5 _s6 _s8 _s8 (Cash.Proof.aLeaf _s3 (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 2) (nat_lit 0)) (Eq.refl true))) (Cash.Proof.negLE ℝ (-g) g h)) (Cash.Proof.hpos (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 1)) (Eq.refl true)) (Cash.Proof.mLeaf _s3 _s1 _s3 (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 2) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 1)) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (Cash.Proof.epsR _s3) (Eq.refl true))) _s7))))
    (f := plane s) (by unfold plane; fun_prop)
  have hi : IsGreatest (plane s '' Icc (-g) g) (plane s h) :=
    ⟨⟨h,hh,rfl⟩, by rintro _ ⟨k,hk,rfl⟩; exact hm hk⟩
  unfold gauge
  rw [hi.csSup_eq]
  exact ⟨h,abs_le.mpr hh,rfl,fun _ hk ↦ hm (abs_le.mp hk)⟩

lemma le_gauge (s : ℝ) {g h : ℝ} (hh : |h| ≤ g) :
    plane s h ≤ gauge g s :=
  (gauge_support (g := g) (by letI : ∀ {K : Type _} [Field K] [LinearOrder K] [IsStrictOrderedRing K], OAI.NumberTheory.RankCircuits.Cash.Proof.Setup K := fun {_} f o h => ⟨f, o, h⟩; exact (let _s0 := Cash.Proof.eps;
let _s1 := Cash.Proof.normZero;
let _s2 := Cash.Proof.z;
let _s3 := Cash.Proof.normAtom g;
let _s4 := Cash.Proof.normAtom |h|;
let _s5 := Cash.Proof.pre g (nat_lit 1) _s0;
let _s6 := Cash.Proof.pre |h| (nat_lit 1) _s0;
let _s7 := Cash.Proof.leaf (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) _s5;
let _s8 := Cash.Proof.leaf (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) _s5;
let _s9 := Cash.Proof.leaf (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) _s6;
let _s10 := Cash.Proof.leaf (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) _s6;
let _s11 := Cash.Proof.cLeaf _s5 (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (Eq.refl true);
let _s12 := Cash.Proof.cLeaf _s6 (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (Eq.refl true);
let _s13 := Cash.Proof.node _s9 _s8;
Classical.byContradiction fun (h_1 : ¬OfNat.ofNat (nat_lit 0) ≤ g) => Cash.Proof.hfalse (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _s10 _s9 _s2 (Cash.Proof.certify Cash.Proof.Kind.ge (OfNat.ofNat (nat_lit 0)) |h| _s10 (Cash.Proof.normSub |h| (OfNat.ofNat (nat_lit 0)) _s10 _s2 _s10 _s4 (Cash.Proof.normNeg (OfNat.ofNat (nat_lit 0)) _s2 _s2 _s1 (Cash.Proof.azl _s2)) (Cash.Proof.azr _s10)) (Cash.Rules.abs_rule h).1) (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _s13 _s7 _s9 (Cash.Proof.certify Cash.Proof.Kind.ge |h| g _s13 (Cash.Proof.normSub g |h| _s8 _s9 _s13 _s3 (Cash.Proof.normNeg |h| _s10 _s9 _s4 _s12) (Cash.Proof.ajs _s8 _s9)) hh) (Cash.Proof.certify Cash.Proof.Kind.gt g (OfNat.ofNat (nat_lit 0)) _s7 (Cash.Proof.normSub (OfNat.ofNat (nat_lit 0)) g _s2 _s7 _s7 _s1 (Cash.Proof.normNeg g _s8 _s7 _s3 _s11) (Cash.Proof.azl _s7)) (Cash.Proof.negLE ℝ (OfNat.ofNat (nat_lit 0)) g h_1)) (Cash.Proof.left1 _s9 _s8 _s7 _s2 _s9 _s11 (Cash.Proof.azr _s9))) _s12))) s).choose_spec.2.2 _ hh

lemma gauge_lip {g : ℝ} (hg : 0 ≤ g) (x y : ℝ) :
    |gauge g x - gauge g y| ≤ g * |x-y| := by
  obtain ⟨hx,hx1,hx2,-⟩ := gauge_support hg x
  obtain ⟨hy,hy1,hy2,-⟩ := gauge_support hg y
  have bound (z : ℝ) (hz : |z| ≤ g) : |(x-y)*z| ≤ g * |x-y| := by
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right hz (abs_nonneg _)
  have ax := le_gauge y hx1
  have ay := le_gauge x hy1
  unfold plane at hx2 hy2 ax ay
  exact abs_le.mpr ⟨by linarith [(abs_le.mp (bound hy hy1)).1],
    by linarith [(abs_le.mp (bound hx hx1)).2]⟩

lemma gauge_lipschitz {g : ℝ} (hg : 0 ≤ g) : LipschitzWith ⟨g,hg⟩ (gauge g) :=
  LipschitzWith.of_dist_le_mul (gauge_lip hg)

lemma gauge_le_free {g x : ℝ} (hg : 0 ≤ g) (hx : 0 < x) :
    gauge g x ≤ free x := by
  obtain ⟨h,-,e,-⟩ := gauge_support hg x
  have han := add_one_le_exp (2*h - log x)
  rw [exp_sub, exp_log hx, two_mul, exp_add] at han
  rw [le_div_iff₀ hx] at han
  rw [e, plane, free]
  linarith

lemma free_le_gauge {g x : ℝ} (hg : 0 ≤ g) (hx : 0 < x) :
    free x ≤ gauge g x + exp (-g) * (1 + x^2) / 2 := by
  let v := (x + exp (-g)) / (1 + x * exp (-g))
  have pos := exp_pos (-g)
  have hden : 0 < 1 + x * exp (-g) := by positivity
  have hnum : 0 < x + exp (-g) := by positivity
  have hv : 0 < v := div_pos hnum hden
  have el : exp (-g) ≤ v := by
    have hm := exp_le_one_iff.mpr (neg_nonpos.mpr hg)
    have sq : exp (-g) ^ 2 ≤ 1 := by nlinarith
    exact (le_div_iff₀ hden).mpr (by linarith [mul_le_mul_of_nonneg_left sq hx.le])
  have eh : v ≤ exp g := by
    have hp : exp (-g) ≤ exp g := exp_le_exp.mpr (by linarith)
    exact (div_le_iff₀ hden).mpr (by linarith [congrArg (fun y : ℝ => x * y) (exp_pair g)])
  have e : |log v / 2| ≤ g := by
    have lo : -g ≤ log v := (le_log_iff_exp_le hv).mpr el
    have hi : log v ≤ g := (log_le_iff_le_exp hv).mpr eh
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have ha := le_gauge x e
  rw [plane, pow_two, ← exp_add, add_halves, exp_log hv] at ha
  have iv : v ≤ x + exp (-g) := by
    apply (div_le_iff₀ hden).mpr
    nlinarith [mul_nonneg hnum.le (mul_nonneg hx.le pos.le)]
  have hv' : log x - x * exp (-g) ≤ log v := by
    unfold v
    rw [log_div hnum.ne' hden.ne']
    linarith [log_le_log hx (show x ≤ x + exp (-g) by linarith), log_le_sub_one_of_pos hden]
  unfold free
  linarith [mul_le_mul_of_nonneg_left hv' hx.le]

variable {t g : ℝ}

def G (t g : ℝ) (n : ℕ) := t * gauge g (n / t)

lemma G_lip (ht : 0 < t) (hg : 0 ≤ g) {m n : ℕ} (h : m ≤ n) :
    |G t g m - G t g n| ≤ g * (n - (m : ℝ)) := by
  unfold G
  rw [← mul_sub, abs_mul, abs_of_pos ht]
  refine (mul_le_mul_of_nonneg_left (gauge_lip hg (m/t) (n/t)) ht.le).trans ?_
  have hmn : (m : ℝ) ≤ n := by exact_mod_cast h
  rw [← sub_div, abs_div, abs_of_pos ht, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hmn)]
  exact le_of_eq (by field_simp)

lemma G_support (ht : 0 < t) (hg : 0 ≤ g) (m : ℕ) :
    ∃ h, |h| ≤ g ∧ G t g m = m*h - t*((exp h)^2/2) := by
  obtain ⟨h,hh,e,-⟩ := gauge_support hg (m/t)
  exact ⟨h,hh,by (simp -failIfUnchanged only [G, plane] at *; first | nlinarith [m*h] | (field_simp; nlinarith [m*h]) | grind)⟩

lemma pow_bound (ht : 0 < t) (hg : 0 ≤ g) (m : ℕ) {r : ℝ} (hr : 0 ≤ r)
    (he : r ≤ exp g) :
    r^m ≤ exp (G t g m + t*(r^2 + exp (-g))/2) := by
  let s := max r (exp (-g))
  have hs : 0 < s := (exp_pos _).trans_le (le_max_right _ _)
  have hl : |log s| ≤ g :=
    abs_le.mpr ⟨(le_log_iff_exp_le hs).mpr (le_max_right _ _),
      (log_le_iff_le_exp hs).mpr (max_le he (exp_le_exp.mpr (by linarith)))⟩
  refine (pow_le_pow_left₀ hr (show r ≤ s from le_max_left _ _) _).trans ?_
  nth_rw 1 [← exp_log hs, ← exp_nat_mul]
  apply exp_le_exp.mpr
  have sh : s^2 ≤ r^2 + exp (-g) := by
    have h0 := exp_pos (-g)
    have h1 := exp_le_one_iff.mpr (neg_nonpos.mpr hg)
    unfold s
    rcases le_total r (exp (-g)) with h | h
    · rw [max_eq_right h]
      nlinarith [sq_nonneg r]
    · rw [max_eq_left h]
      linarith
  have a := mul_le_mul_of_nonneg_left (le_gauge (m/t) hl) ht.le
  have hm : t * ((m : ℝ) / t) = m := by field_simp
  rw [plane, exp_log hs, mul_sub, ← mul_assoc, hm] at a
  unfold G
  linarith [mul_le_mul_of_nonneg_left sh ht.le]

end OAI.NumberTheory.RankCircuits.GScan
end
end

-- OAI.NumberTheory.RankCircuits.Config.Basic
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Config

private lemma cabExt {S : Scene} {K α : Type} [Field K] {x y : Config S K α}
    (a : x.records = y.records) (b : x.sensors = y.sensors) : x = y := by
  cases x
  cases y
  simp_all

open NumberField

variable {S : Scene} {K α β γ : Type} [Field K]
variable {x y : Config S K α} {B C : Type*} {f : α → B} {p : S.Site}
variable {I : Type*}

@[simp] theorem records_record :
    (record (K := K) p f).records = {⟨p, Setoid.ker f⟩} := rfl
@[simp] theorem sensors_record : (record (K := K) p f).sensors = 0 := rfl
@[simp] theorem records_sensor (z : Sensor K α) : (sensor (S := S) z).records = 0 := rfl
@[simp] theorem sensors_sensor (z : Sensor K α) : (sensor (S := S) z).sensors = {z} := rfl

@[simp] theorem records_map (r z) :
    (map (β := β) r z x).records = x.records.map r := rfl
@[simp] theorem sensors_map (r z) :
    (map (β := β) r z x).sensors = x.sensors.map z := rfl

@[simp] theorem records_sum (s : Finset I) (w : I → Config S K α) :
    (∑ i ∈ s, w i).records = ∑ i ∈ s, (w i).records :=
  map_sum (⟨⟨records,rfl⟩,fun _ _ => rfl⟩ : Config S K α →+ _) _ _

@[simp] theorem sensors_sum (s : Finset I) (w : I → Config S K α) :
    (∑ i ∈ s, w i).sensors = ∑ i ∈ s, (w i).sensors :=
  map_sum (⟨⟨sensors,rfl⟩,fun _ _ => rfl⟩ : Config S K α →+ _) _ _

theorem record_congr (g : α → C) (h : ∀ a b, f a = f b ↔ g a = g b) :
    record (K := K) p f = record p g := by
  simpa [record] using (Setoid.ext h : Setoid.ker f = Setoid.ker g)

theorem induction_on {P : Config S K α → Prop}
    (x : Config S K α) (zero : P 0)
    (add : ∀ x y, P x → P y → P (x+y))
    (record : ∀ p {B : Type} (f : α → B), P (record p f))
    (mask : ∀ b f c s, P (mask b f c s)) : P x := by
  obtain ⟨rs,ss⟩ := x
  induction rs using Multiset.induction_on with
  | empty =>
    induction ss using Multiset.induction_on with
    | empty => exact zero
    | cons z ss ih =>
      convert add _ _ (mask z.band z.read z.center z.size) ih using 2
      all_goals simp [Config.mask]
  | cons r rs ih =>
    convert add _ _ (record r.site (Quotient.mk r.eqv)) ih using 2
    all_goals simp

@[simp] theorem good_zero : (0 : Config S K α).Good := by simp [Good]

@[simp] theorem good_add : (x+y).Good ↔ x.Good ∧ y.Good := by
  simp [Good, or_imp, forall_and]

theorem Good.add (hx : x.Good) (hy : y.Good) : (x+y).Good :=
  good_add.mpr ⟨hx,hy⟩

@[simp] theorem good_record : (record (K := K) p f).Good := by simp [Good]

@[simp] theorem good_sensor {z : Sensor K α} :
    (sensor (S := S) z).Good ↔ 0 ≤ z.size := by simp [Good]

@[simp] theorem good_mask {b} {f : α → 𝓞 K} {c s} :
    (mask (S := S) b f c s).Good ↔ 0 ≤ s := good_sensor

@[simp] theorem good_sum (s : Finset I) (w : I → Config S K α) :
    (∑ i ∈ s, w i).Good ↔ ∀ i ∈ s, (w i).Good := by
  classical
  induction s using Finset.induction_on <;> simp [*]

def Same (x : Config S K α) (a b : α) : Prop :=
  ∀ r ∈ x.records, r.eqv.r a b

variable {a b : α}

@[simp] theorem same_add : (x+y).Same a b ↔ x.Same a b ∧ y.Same a b := by
  simp [Same, or_imp, forall_and]

@[simp] theorem same_record : (record (K := K) p f).Same a b ↔ f a = f b := by
  simp [Same]

@[simp] theorem same_sensor {z : Sensor K α} :
    (sensor (S := S) z).Same a b := by simp [Same]

theorem sep_iff : x.Sep ↔ ∀ a b, x.Same a b → a = b := .rfl

theorem Sep.add (hx : x.Sep) : (x+y).Sep :=
  fun _ _ h => hx (same_add.mp h).1

theorem valid_zero [Subsingleton α] : (0 : Config S K α).Valid :=
  ⟨fun _ _ _ => Subsingleton.elim .., good_zero⟩

theorem Valid.add (hx : x.Valid) (hy : y.Good) : (x+y).Valid :=
  ⟨hx.sep.add,hx.good.add hy⟩

theorem Valid.record (hx : x.Valid) : (x + record p f).Valid :=
  hx.add good_record

@[simp] theorem valid_record_iff :
    (record (K := K) p f).Valid ↔ Function.Injective f := by
  constructor
  · intro h a b hab
    exact h.sep (same_record.mpr hab)
  · exact fun h => ⟨fun _ _ hab => h (same_record.mp hab), good_record⟩

theorem valid_id : (record (K := K) p (@id α)).Valid :=
  valid_record_iff.mpr Function.injective_id

theorem valid_iff : x.Valid ↔ x.Sep ∧ x.Good :=
  ⟨fun h => ⟨h.sep,h.good⟩,fun h => ⟨h.1,h.2⟩⟩

theorem valid_move_record (q : S.Site) :
    (x + record p f).Valid ↔ (x + record q f).Valid := by
  simp [valid_iff, sep_iff]

@[simp] theorem holds_record : (record (K := K) p f).Holds p f :=
  fun _ _ h => h ⟨p, Setoid.ker f⟩ (by simp) rfl

theorem Holds.mono (h : x.Holds p f) {g : α → C}
    (hg : ∀ ⦃a b⦄, f a = f b → g a = g b) : x.Holds p g :=
  fun _ _ hab => hg (h hab)

theorem Holds.comp (h : x.Holds p f) (g : B → C) : x.Holds p (g ∘ f) :=
  h.mono fun _ _ => congrArg g

theorem Holds.add (h : x.Holds p f) : (x+y).Holds p f :=
  fun _ _ hab => h fun r hr => hab r (by simp [hr])

theorem Holds.add_left (h : y.Holds p f) : (x+y).Holds p f :=
  (add_comm) y x ▸ h.add

theorem holds_sum {s : Finset I} {w : I → Config S K α} {i : I} (hi : i ∈ s)
    (h : (w i).Holds p f) : (∑ j ∈ s, w j).Holds p f :=
  fun _ _ hab => h fun r hr => hab r (by rw [records_sum]; exact Multiset.mem_sum.mpr ⟨_,hi,hr⟩)

section pull

@[simp] theorem pull_record (g : β → α) :
    pull g (record (K := K) p f) = record p (f ∘ g) := by
  apply cabExt <;> simp [pull]
  rfl

@[simp] theorem pull_mask (g : β → α) (b : Band) (f : α → 𝓞 K) (c s) :
    pull g (mask (S := S) b f c s) = mask b (f ∘ g) c s := by
  apply cabExt <;> simp [pull, mask]

@[simp] theorem pull_id : pull id x = x := by
  induction x using Config.induction_on <;> simp [*]

theorem pull_pull (g : β → α) (h : γ → β) : pull h (pull g x) = pull (g ∘ h) x := by
  induction x using Config.induction_on <;> simp [*, Function.comp_assoc]

@[simp] theorem good_pull (g : β → α) : (pull g x).Good ↔ x.Good := by
  simp [Good, pull]

@[simp] theorem same_pull (g : β → α) {a b : β} :
    (pull g x).Same a b ↔ x.Same (g a) (g b) := by
  simp [Same, pull]
  rfl

theorem Valid.pull (hx : x.Valid) {g : β → α} (hg : Function.Injective g) :
    (pull g x).Valid :=
  ⟨fun _ _ hab => hg (hx.sep ((same_pull g).mp hab)), (good_pull g).mpr hx.good⟩

theorem Holds.pull (h : x.Holds p f) (g : β → α) :
    (pull g x).Holds p (f ∘ g) :=
  fun _ _ hab => h fun r hr => hab ⟨_, r.eqv.comap g⟩ (Multiset.mem_map.mpr ⟨r,hr,rfl⟩)

theorem Valid.prod {y : Config S K β} (hx : x.Valid) (hy : y.Valid) :
    (x.prod y).Valid := by
  simp [Config.prod, valid_iff, sep_iff, hx.good, hy.good]
  exact fun _ _ _ _ h1 h2 => ⟨hx.sep h1, hy.sep h2⟩

end pull

@[simp] theorem shift_record (d : ℝ) :
    shift d (record (K := K) p f) = record (Scene.shift d p) f := by
  apply cabExt <;> simp [shift]

@[simp] theorem shift_mask (d : ℝ) (b : Band) (f : α → 𝓞 K) (c s) :
    shift d (mask (S := S) b f c s) = mask b f (c+d) s := by
  apply cabExt <;> simp [shift, mask]

@[simp] theorem scale_record (d : ℝ) :
    scale d (record (K := K) p f) = record (d • p) f := by
  apply cabExt <;> simp [scale]

@[simp] theorem scale_mask (d : ℝ) (b : Band) (f : α → 𝓞 K) (c s) :
    scale d (mask (S := S) b f c s) = mask b f (d*c) (d*s) := by
  apply cabExt <;> simp [scale, mask]

@[simp] theorem shift_zero : shift 0 x = x := by
  induction x using Config.induction_on <;> simp [*]

@[simp] theorem scale_one : scale 1 x = x := by
  induction x using Config.induction_on <;> simp [*]

theorem shift_shift (a b) : shift b (shift a x) = shift (a+b) x := by
  induction x using Config.induction_on <;> simp [*,Scene.shift_shift,add_assoc]

theorem scale_scale {a b} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    scale a (scale b x) = scale (a*b) x := by
  induction x using Config.induction_on <;> simp [*,Scene.mul_smul_site ha hb,mul_assoc]

theorem scale_shift (a b) : scale a (shift b x) = shift (a*b) (scale a x) := by
  induction x using Config.induction_on <;> simp [*,Scene.smul_shift,mul_add]

theorem pull_shift (g : β → α) (d) : pull g (shift d x) = shift d (pull g x) := by
  induction x using Config.induction_on <;> simp [*]

theorem pull_scale (g : β → α) (d) : pull g (scale d x) = scale d (pull g x) := by
  induction x using Config.induction_on <;> simp [*]

@[simp] theorem same_shift (d) : (shift d x).Same a b ↔ x.Same a b := by
  simp [Same, shift]

@[simp] theorem same_scale (d) : (scale d x).Same a b ↔ x.Same a b := by
  simp [Same, scale]

@[simp] theorem good_shift (d) : (shift d x).Good ↔ x.Good := by simp [Good,shift]

theorem Good.scale (hx : x.Good) {d} (hd : 0 ≤ d) : (scale d x).Good := by
  simp [Good,Config.scale]
  exact fun z hz => mul_nonneg hd (hx _ hz)

@[simp] theorem valid_shift (d) : (shift d x).Valid ↔ x.Valid := by
  simp [valid_iff, sep_iff]

theorem Valid.scale (hx : x.Valid) {d} (hd : 0 ≤ d) : (scale d x).Valid :=
  ⟨fun _ _ hab => hx.sep ((same_scale d).mp hab), hx.good.scale hd⟩

theorem Holds.shift (h : x.Holds p f) (d) : (shift d x).Holds (Scene.shift d p) f :=
  fun _ _ hab => h fun r hr he =>
    hab ⟨Scene.shift d r.site, r.eqv⟩ (Multiset.mem_map.mpr ⟨r,hr,rfl⟩) (congrArg (Scene.shift d) he)

theorem Holds.scale (h : x.Holds p f) (d) : (scale d x).Holds (d • p) f :=
  fun _ _ hab => h fun r hr he =>
    hab ⟨d • r.site,r.eqv⟩ (Multiset.mem_map.mpr ⟨r,hr,rfl⟩) (congrArg (d • ·) he)

variable {t : ℝ} {z : Config S K α}

theorem Mix.sum {s : Finset I} {x y z : I → Config S K α}
    (h : ∀ i ∈ s, Mix t (x i) (y i) (z i)) :
    Mix t (∑ i ∈ s, x i) (∑ i ∈ s, y i) (∑ i ∈ s, z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Mix.refl _
  | insert _ _ hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.sum_insert hi]
    exact add (h _ (Finset.mem_insert_self ..)) (ih fun _ hj => h _ (Finset.mem_insert_of_mem hj))

theorem Mix.pull (h : Mix t x y z) (g : β → α) :
    Mix t (pull g x) (pull g y) (pull g z) := by
  induction h with
  | refl => exact refl _
  | add _ _ hx hy => simpa using add hx hy
  | record f h => simp only [pull_record]; exact record _ h
  | mask => simp only [pull_mask]; exact mask

theorem Mix.same (h : Mix t x y z) :
    (x.Same a b ↔ y.Same a b) ∧ (x.Same a b ↔ z.Same a b) := by
  induction h with
  | add _ _ hx hy =>
    simp only [same_add]
    exact ⟨and_congr hx.1 hy.1, and_congr hx.2 hy.2⟩
  | _ => simp [Config.mask]

theorem Mix.good (h : Mix t x y z) (ht : t ∈ Set.Icc 0 1)
    (hx : x.Good) (hy : y.Good) : z.Good := by
  induction h with
  | refl => exact hx
  | record => simp
  | mask =>
    simp only [good_mask] at *
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hx) (mul_nonneg ht.1 hy)
  | add _ _ ix iy =>
    rw [good_add] at hx hy ⊢
    exact ⟨ix hx.1 hy.1, iy hx.2 hy.2⟩

theorem Mix.valid (h : Mix t x y z) (ht : t ∈ Set.Icc 0 1)
    (hx : x.Valid) (hy : y.Valid) : z.Valid :=
  ⟨fun _ _ hab => hx.sep (h.same.2.mpr hab), h.good ht hx.good hy.good⟩

end OAI.NumberTheory.RankCircuits.Config
end
end

-- OAI.NumberTheory.RankCircuits.DeskTheory.Clock
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof

open Filter
open scoped Topology

abbrev Clock := ℕ → ℝ

namespace Clock

def now (x : Clock) := x 0

def rest (x : Clock) : Clock := fun n => x (n+1)

def cons (t : ℝ) (x : Clock) : Clock
  | 0 => t
  | n+1 => x n

variable (x y : Clock) (s t : ℝ)

@[simp] lemma now_cons : (cons t x).now = t := rfl
@[simp] lemma rest_cons : (cons t x).rest = x := rfl
@[simp] lemma cons_eta : cons x.now x.rest = x := by funext n; cases n <;> rfl

@[simp]
lemma cons_le_cons : cons s x ≤ cons t y ↔ s ≤ t ∧ x ≤ y := by
  constructor
  · exact fun h => ⟨h 0,fun n => h (n+1)⟩
  · rintro ⟨h,k⟩ (_|n)
    · exact h
    · exact k n

lemma le_iff : x ≤ y ↔ x.now ≤ y.now ∧ x.rest ≤ y.rest :=
  (cons_eta x).symm ▸ (cons_eta y).symm ▸ cons_le_cons ..

lemma parts_nonneg : 0 ≤ x ↔ 0 ≤ x.now ∧ 0 ≤ x.rest := le_iff 0 x

@[simp] lemma now_zero : now 0 = 0 := rfl
@[simp] lemma rest_zero : rest 0 = 0 := rfl
@[simp] lemma now_add : now (x+y) = x.now + y.now := rfl
@[simp] lemma rest_add : rest (x+y) = x.rest + y.rest := rfl
@[simp] lemma now_sub : now (x-y) = x.now - y.now := rfl
@[simp] lemma rest_sub : rest (x-y) = x.rest - y.rest := rfl
@[simp] lemma now_smul : now (t • x) = t * x.now := rfl
@[simp] lemma rest_smul : rest (t • x) = t • x.rest := rfl

def slow : Ultrafilter ℝ := Ultrafilter.of atTop

lemma slow_le : (slow : Filter ℝ) ≤ atTop := Ultrafilter.of_le _

def tick (f : Filter Clock) : Filter Clock :=
  (slow : Filter ℝ).bind fun t => f.map (cons t)

instance tick_neBot (f : Filter Clock) [NeBot f] : NeBot (tick f) := by
  refine ⟨fun h => ?_⟩
  have h₀ : ∅ ∈ tick f := h.symm ▸ mem_bot
  change ∀ᶠ _ in (slow : Filter ℝ), ∅ ∈ f at h₀
  exact empty_notMem _ h₀.exists.choose_spec

lemma tick_mono : Monotone tick := by
  intro _ _ h
  exact bind_mono le_rfl (Eventually.of_forall fun _ => map_mono h)

lemma tick_le : tick atTop ≤ atTop := by
  refine le_iInf (fun a => le_principal_iff.mpr ?_)
  change ∀ᶠ t in slow, ∀ᶠ x in atTop, a ≤ cons t x
  filter_upwards [(eventually_ge_atTop a.now).filter_mono slow_le] with t ht
  filter_upwards [eventually_ge_atTop a.rest] with x hx
  exact (le_iff ..).mpr ⟨ht,hx⟩

lemma exists_fixed : ∃ f : Filter Clock, f ≤ atTop ∧ NeBot f ∧ f = tick f := by
  let s : Set (Filter Clock) := {f | NeBot f ∧ tick f ≤ f}
  have chain : ∀ c ⊆ s, IsChain (· ≥ ·) c → ∀ y ∈ c,
      ∃ z ∈ s, ∀ f ∈ c, z ≤ f := by
    intro c sub ord _ _
    refine ⟨sInf c, ⟨?_,?_⟩, fun _ => sInf_le⟩
    · exact sInf_neBot_of_directed ord.directedOn (fun h => (sub h).1.ne rfl)
    · exact le_sInf fun _ h => (tick_mono (sInf_le h)).trans (sub h).2
  obtain ⟨f,le,⟨n,t⟩,mx⟩ := zorn_le_nonempty₀ (α := OrderDual (Filter Clock)) s chain
    (atTop : Filter Clock) ⟨inferInstance, tick_le⟩
  have nt : NeBot (tick f) := @tick_neBot f n
  exact ⟨f,le,n,(show tick f = f from le_antisymm t (mx ⟨nt,tick_mono t⟩ t)).symm⟩

def horizon : Filter Clock := exists_fixed.choose

instance : NeBot horizon := exists_fixed.choose_spec.2.1

lemma horizon_le : horizon ≤ atTop := exists_fixed.choose_spec.1

lemma eventually_ge : ∀ᶠ y in horizon, x ≤ y :=
  (eventually_ge_atTop x).filter_mono horizon_le

lemma horizon_cons {p : Clock → Prop} :
    (∀ᶠ x in horizon, p x) ↔ ∀ᶠ t in slow, ∀ᶠ x in horizon, p (cons t x) := by
  change (∀ᶠ x in _, _) ↔ ∀ᶠ x in tick horizon, p x
  rw [← show horizon = tick horizon from exists_fixed.choose_spec.2.2]

lemma rest_tendsto : Tendsto rest horizon horizon := by
  intro p h
  change ∀ᶠ x in horizon, x.rest ∈ p
  exact horizon_cons.mpr (Eventually.of_forall fun _ => h)

lemma tendsto_cons {A : Type*} [TopologicalSpace A] {a : A} {f : Clock → A} {g : ℝ → A}
    (h : ∀ᶠ t : ℝ in slow, Tendsto (fun x => f (cons t x)) horizon (𝓝 (g t)))
    (ha : Tendsto g slow (𝓝 a)) :
    Tendsto f horizon (𝓝 a) := by
  intro U hU
  obtain ⟨V,hv,hopen,haV⟩ := mem_nhds_iff.mp hU
  change ∀ᶠ x in horizon, f x ∈ U
  rw [horizon_cons]
  filter_upwards [h,ha.eventually (hopen.mem_nhds haV)] with t h gt
  exact h.eventually (mem_of_superset (hopen.mem_nhds gt) hv)

inductive Light {A : Type*} : (Clock → A) → Prop
  | const (a) : Light (fun _ => a)
  | step {g} : (∀ t, Light (fun x => g (cons t x))) → Light g

namespace Light

variable {A B C : Type*} {f : Clock → A}

lemma map (h : Light f) (g : A → B) : Light (fun x => g (f x)) := by
  induction h with
  | const => exact .const _
  | step _ ih => exact .step ih

lemma partial_left (h : Light f) (t : ℝ) : Light (fun x => f (cons t x)) := by
  cases h with
  | const => exact .const _
  | step h => exact h t

lemma tail (h : Light f) : Light (fun x => f x.rest) := .step (fun _ => h)

lemma combine (h : Light f) {g : Clock → B} (k : Light g) (u : A → B → C) :
    Light (fun x => u (f x) (g x)) := by
  induction h generalizing g with
  | const => exact k.map _
  | step _ ih => exact .step (fun t => ih t (k.partial_left t))

lemma ultra (h : Light f) (p : A → Prop) :
    (∀ᶠ x in horizon, p (f x)) ∨ (∀ᶠ x in horizon, ¬p (f x)) := by
  induction h with
  | const a =>
    exact (em (p a)).imp (fun h => Eventually.of_forall (fun _ => h))
      (fun h => Eventually.of_forall (fun _ => h))
  | step _ ih =>
    rw [horizon_cons, horizon_cons (p := fun x => ¬p _)]
    exact Ultrafilter.eventually_or.mp (Eventually.of_forall ih)

lemma compact [TopologicalSpace A] (h : Light f) {s : Set A} (k : IsCompact s)
    (e : ∀ᶠ x in horizon, f x ∈ s) :
    ∃ a ∈ s, Tendsto f horizon (𝓝 a) := by
  obtain ⟨a,ha,t⟩ := k.ultrafilter_le_nhds ((Ultrafilter.of horizon).map f)
    (le_principal_iff.mpr (Ultrafilter.of_le horizon e))
  refine ⟨a,ha, fun U hU => ?_⟩
  rcases h.ultra (· ∈ U) with g|g
  · exact g
  · have v : ∀ᶠ x in Ultrafilter.of horizon, f x ∈ U := t hU
    obtain ⟨_,m,n⟩ := (v.and (g.filter_mono (Ultrafilter.of_le _))).exists
    exact (n m).elim

end Light

end Clock
end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end

-- OAI.NumberTheory.RankCircuits.GWidth
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open ProbabilityTheory
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def gwidth (s : Finset E) : ℝ :=
  Real.sqrt (2 * Real.pi) * ∫ g, ⨆ x : s, ⟪(x:E),g⟫ ∂(stdGaussian E)

end OAI.NumberTheory.RankCircuits
end
end

-- OAI.NumberTheory.RankCircuits.Mean
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

namespace Mean

variable {I J : Type*}

def Bounded (f : I → ℝ) : Prop := ∃ C : ℝ, ∀ i, |f i| ≤ C

namespace Bounded

variable {f g : I → ℝ}

lemma const (c : ℝ) : Bounded (fun _ : I => c) := ⟨_, fun _ => le_rfl⟩

lemma comp (h : Bounded f) (m : J → I) : Bounded (fun j => f (m j)) := by
  obtain ⟨C,h⟩ := h
  exact ⟨C, fun j => h _⟩

lemma add (hf : Bounded f) (hg : Bounded g) : Bounded (fun i => f i + g i) := by
  obtain ⟨C,hf⟩ := hf
  obtain ⟨D,hg⟩ := hg
  exact ⟨_, fun i => (abs_add_le ..).trans (add_le_add (hf i) (hg i))⟩

lemma neg (h : Bounded f) : Bounded (fun i => -f i) := by
  simpa [Bounded]

lemma sub (hf : Bounded f) (hg : Bounded g) : Bounded (fun i => f i - g i) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma mul (hf : Bounded f) (hg : Bounded g) : Bounded (fun i => f i * g i) := by
  obtain ⟨C,hf⟩ := hf
  obtain ⟨D,hg⟩ := hg
  refine ⟨C*D, fun i => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hf i) (hg i) (abs_nonneg _) ((abs_nonneg _).trans (hf i))

lemma const_mul (h : Bounded f) (c : ℝ) : Bounded (fun i => c * f i) :=
  (const c).mul h

lemma sum {F : J → I → ℝ} {s : Finset J} (h : ∀ j ∈ s, Bounded (F j)) :
    Bounded (fun i => ∑ j ∈ s, F j i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (const (I:=I) 0)
  | insert j s hj ih =>
    rw [Finset.forall_mem_insert] at h
    simpa only [Finset.sum_insert hj] using h.1.add (ih h.2)

lemma sandwich {u : I → ℝ} (hf : Bounded f) (hg : Bounded g)
    (h : ∀ i, f i ≤ u i) (k : ∀ i, u i ≤ g i) :
    Bounded u := by
  obtain ⟨C,hf⟩ := hf
  obtain ⟨D,hg⟩ := hg
  refine ⟨max C D, fun i => abs_le.mpr ⟨?_,?_⟩⟩
  · exact (neg_le_neg (le_max_left ..)).trans ((abs_le.mp (hf i)).1.trans (h i))
  · exact (k i).trans ((abs_le.mp (hg i)).2.trans (le_max_right ..))

end Bounded
end Mean

structure Mean (I : Type*) where
  avg : (I → ℝ) → ℝ
  const (c : ℝ) : avg (fun _ => c) = c
  add (f g : I → ℝ) : avg (fun i => f i + g i) = avg f + avg g
  const_mul (c : ℝ) (f : I → ℝ) : avg (fun i => c * f i) = c * avg f
  mono {f g} (hf : Mean.Bounded f) (hg : Mean.Bounded g)
    (h : ∀ i, f i ≤ g i) : avg f ≤ avg g

namespace Mean

variable {I J : Type*} (E : Mean I)

include E in
lemma nonempty : Nonempty I := by
  by_contra h
  have : IsEmpty I := not_nonempty_iff.mp h
  exact zero_ne_one ((E.const 0).symm.trans ((congrArg E.avg (Subsingleton.elim ..)).trans (E.const 1)))

@[simp] lemma neg (f : I → ℝ) : E.avg (fun i => -f i) = -E.avg f := by
  simpa using E.const_mul (-1) f

@[simp] lemma sub (f g : I → ℝ) : E.avg (fun i => f i - g i) = E.avg f - E.avg g := by
  simp [sub_eq_add_neg,E.add]

@[simp] lemma mul_const (f : I → ℝ) (c : ℝ) : E.avg (fun i => f i * c) = E.avg f * c := by
  simp [mul_comm _ c,E.const_mul]

@[simp] lemma div_const (f : I → ℝ) (c : ℝ) : E.avg (fun i => f i / c) = E.avg f / c := by
  simp [div_eq_mul_inv]

@[simp] lemma sum (s : Finset J) (F : J → I → ℝ) :
    E.avg (fun i => ∑ j ∈ s, F j i) = ∑ j ∈ s, E.avg (F j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [E.const]
  | insert j s h ih => simp [h, ih,E.add]

lemma le_const {f : I → ℝ} {c : ℝ} (hf : Bounded f) (h : ∀ i, f i ≤ c) :
    E.avg f ≤ c :=
  (E.mono hf (.const c) h).trans_eq (E.const c)

lemma ge_const {f : I → ℝ} {c : ℝ} (hf : Bounded f) (h : ∀ i, c ≤ f i) :
    c ≤ E.avg f :=
  (E.const c).symm.trans_le (E.mono (.const c) hf h)

def map (m : I → J) : Mean J where
  avg f := E.avg fun i => f (m i)
  const c := E.const c
  add _ _ := E.add _ _
  const_mul _ _ := E.const_mul _ _
  mono hf hg h := E.mono (hf.comp m) (hg.comp m) fun _ => h _

lemma map_avg (m : I → J) (f : J → ℝ) :
    (E.map m).avg f = E.avg (fun i => f (m i)) := rfl

theorem exists_by_tests (Test : (I → ℝ) → Prop)
    (h0 : Test 0)
    (hadd : ∀ f g, Test f → Test g → Test (f + g))
    (hsup : ∀ f, Test f → ∀ b : ℝ, (∀ i, f i ≤ b) → 0 ≤ b) :
    ∃ E : Mean I, ∀ f, Test f → Bounded f → 0 ≤ E.avg f := by
  obtain ⟨i⟩ : Nonempty I := by
    by_contra h
    have : IsEmpty I := not_nonempty_iff.mp h
    exact (neg_lt_zero.mpr zero_lt_one).not_ge (hsup 0 h0 (-1) (fun i => isEmptyElim i))

  let B : Submodule ℝ (I → ℝ) := {
    carrier := {f | Bounded f}
    zero_mem' := .const 0
  , add_mem' := Bounded.add
    smul_mem' := fun c _ h => Bounded.const_mul h c }
  let p : B →ₗ.[ℝ] ℝ := {
    domain := {
      carrier := {f | ∀ j, f.val j = f.val i}
      zero_mem' := fun _ => rfl
    , add_mem' := fun hf hg j => congrArg₂ (· + ·) (hf j) (hg j)
      smul_mem' := fun c _ hf j => congrArg (c * ·) (hf j) }
    toFun := {
      toFun := fun f => f.val.val i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } }

  let C : PointedCone ℝ B := {
    carrier := {x | ∃ c : ℝ, ∀ r : ℝ, 0 ≤ r →
      ∃ f, Test f ∧ ∀ j, f j ≤ r * x.val j + c}
    zero_mem' := ⟨0, fun _ _ => ⟨0, h0, by simp⟩⟩
  , add_mem' := by
      rintro x y ⟨c,h⟩ ⟨d,k⟩
      refine ⟨c+d, fun r hr => ?_⟩
      obtain ⟨f,hf,lf⟩ := h r hr
      obtain ⟨g,hg,lg⟩ := k r hr
      refine ⟨_, hadd f g hf hg, fun j => ?_⟩
      change f j + g j ≤ r * (x.val j + y.val j) + _
      rw [mul_add, add_add_add_comm]
      exact add_le_add (lf _) (lg _)
    smul_mem' := by
      rintro ⟨a,ha⟩ x ⟨c,h⟩
      refine ⟨c, fun r hr => ?_⟩
      obtain ⟨f,hf,lf⟩ := h _ (mul_nonneg hr ha)
      exact ⟨f, hf, fun j => (lf j).trans_eq (congrArg (· + c) (mul_assoc ..))⟩ }

  let pc (c : ℝ) : p.domain := ⟨⟨fun _ => c, Bounded.const c⟩, fun _ => rfl⟩
  have good (x : B) (hx : ∀ j, 0 ≤ x.val j) : x ∈ C :=
    ⟨0, fun r hr => ⟨0, h0, fun j => by rw [add_zero]; exact mul_nonneg hr (hx j)⟩⟩

  obtain ⟨g,hp,hg⟩ := riesz_extension C p
    (by
      rintro x ⟨c,h⟩
      by_contra! hn
      obtain ⟨r, hr, lt⟩ : ∃ r : ℝ, 0 ≤ r ∧ r * p x + c < 0 := by
        obtain ⟨r,hr⟩ := exists_nat_gt (c / (-p x))
        refine ⟨r, Nat.cast_nonneg _, ?_⟩
        rw [div_lt_iff₀ (neg_pos.mpr hn), mul_neg] at hr
        linarith only [hr]
      obtain ⟨f,hf,lf⟩ := h r hr
      refine lt.not_ge (hsup f hf _ (fun j => ?_))
      exact (lf j).trans_eq (by rw [x.property j]; rfl))
    (by
      intro y
      obtain ⟨c,hc⟩ := y.property
      exact ⟨pc c, good _ fun j => neg_le_iff_add_nonneg'.mp (abs_le.mp (hc j)).1⟩)
  obtain ⟨e,he⟩ := g.exists_extend
  have ok (x : B) : e x.val = g x := LinearMap.congr_fun he x
  refine ⟨{
    avg := e
    const := fun c => (ok (pc c).val).trans (hp (pc c))
    add := fun _ _ => map_add e ..
    const_mul := fun c _ => map_smul e c _
    mono := fun {f g} hf hg' h => sub_nonneg.mp (by
      rw [← map_sub]
      exact ((ok ⟨g-f,hg'.sub hf⟩).ge).trans' (hg _ (good _ fun j => sub_nonneg.mpr (h j))))
  }, fun f hf hb => ?_⟩
  refine (ok ⟨f,hb⟩).ge.trans' (hg _ ?_)
  obtain ⟨c,hc⟩ := hb
  refine ⟨c, fun r hr => ⟨⌊r⌋₊ • f, ?_, fun j => ?_⟩⟩
  · generalize ⌊r⌋₊ = n
    induction n with
    | zero => rwa [zero_smul]
    | succ n ih => rw [succ_nsmul]; exact hadd _ _ ih hf
  · rw [Pi.smul_apply, nsmul_eq_mul]
    change _ ≤ r * f j + c
    rw [add_comm, ← sub_le_iff_le_add, ← sub_mul]
    apply le_trans (le_abs_self _)
    rw [abs_mul, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le hr))]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith only [Nat.lt_floor_add_one r])).trans (hc j)

section Invariant

variable [AddCommMonoid I]

private inductive Cob : ℕ → (I → ℝ) → Prop
  | nil : Cob 0 0
  | cons {n f} (h : Cob n f) {g} (hg : Bounded g) (a : I) :
      Cob (n+1) (fun x => f x + (g (x+a)-g x))

private lemma cob_sum {f : I → ℝ} {n} (h : Cob n f) (s : Finset J) (y : J → I) :
    Cob n (fun x => ∑ j ∈ s, f (x+y j)) := by
  induction h with
  | nil => simp; exact Cob.nil
  | @cons n f _ g hg a ih =>
    have h : Bounded (fun x => ∑ j ∈ s, g (x+y j)) :=
      Bounded.sum (F := fun j x => g (x+y j)) fun j _ => hg.comp _
    simpa only [Finset.sum_add_distrib, Finset.sum_sub_distrib, add_right_comm _ a] using
      ih.cons h a

private lemma cob_add {f g : I → ℝ} {n m} (hf : Cob n f) (hg : Cob m g) :
    Cob (n+m) (f+g) := by
  induction hg with
  | nil => simpa
  | cons _ h a ih =>
    simp only [← add_assoc]
    convert ih.cons h a using 1
    ext; exact (add_assoc ..).symm

private lemma cob_sup {f : I → ℝ} {n} (h : Cob n f) (b : ℝ) (h' : ∀ i, f i ≤ b) :
    0 ≤ b := by
  induction n generalizing f b with
  | zero => cases h with | nil => exact h' 0
  | succ n ih =>
    cases h with
    | @cons _ u hu g hg a =>
      obtain ⟨c,hc⟩ := hg
      by_contra! hb
      obtain ⟨N,hN⟩ := exists_nat_gt (2*c / -b)
      rw [div_lt_iff₀ (by linarith), mul_neg] at hN
      refine (show N * b + 2*c < (0:ℝ) by linarith only [hN]).not_ge
        (ih (cob_sum hu (Finset.range N) (fun i => i • a)) _ (fun x => ?_))
      have t := Finset.sum_range_sub (fun i => g (x+i • a)) N
      simp only [add_nsmul, one_nsmul, ← add_assoc, zero_nsmul, add_zero] at t
      rw [← sub_le_iff_le_add]
      calc
        _ ≤ (∑ i ∈ Finset.range N, u (x+i • a)) + (g (x+N • a) - g x) := by
          linarith only [(abs_le.mp (hc x)).2, (abs_le.mp (hc (x+N • a))).1]
        _ ≤ _ := by
          rw [← t, ← Finset.sum_add_distrib]
          simpa using (Finset.sum_le_sum (s := Finset.range N) (fun i _ => h' (x+i • a)))

theorem invariant : ∃ E : Mean I, ∀ f, Bounded f → ∀ a, E.avg (fun i => f (i+a)) = E.avg f := by
  obtain ⟨E,hE⟩ := exists_by_tests (I := I) (fun f => ∃ n, Cob n f)
    ⟨_,Cob.nil⟩ (by rintro f g ⟨_,hf⟩ ⟨_,hg⟩; exact ⟨_,cob_add hf hg⟩)
    (by rintro f ⟨_,hf⟩; exact cob_sup hf)
  refine ⟨E, fun f hf a => ?_⟩
  have h {f} (hf : Bounded f) : E.avg f ≤ E.avg (fun i => f (i+a)) := by
    rw [← sub_nonneg, ← E.sub]
    exact hE _ ⟨_, by simpa using Cob.nil.cons hf a⟩ ((hf.comp (·+a)).sub hf)
  exact le_antisymm (by simpa using h hf.neg) (h hf)

end Invariant
end Mean

end OAI.NumberTheory.RankCircuits
end
end

-- OAI.NumberTheory.Transcendence.Shared.GaussianAbsolute
section
namespace OAI.NumberTheory.Transcendence

open MeasureTheory ProbabilityTheory Real Set

section

theorem normalized_integral_abs_gaussianReal :
    √(2 * π) * (∫ x : ℝ, |x| ∂(gaussianReal 0 1)) = 2 := by
  have hpos : (∫ x : ℝ in Ioi 0, x * exp (-(1 / 2) * x ^ 2)) = 1 := by
    have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 1) (b := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num)
    norm_num [Real.Gamma_one] at h
    simpa only [neg_mul] using h
  have hfull : (∫ x : ℝ, |x| * exp (-(1 / 2) * x ^ 2)) = 2 := by
    have h := integral_comp_abs (f := fun x : ℝ ↦ x * exp (-(1 / 2) * x ^ 2))
    change (∫ x : ℝ, |x| * exp (-(1 / 2) * |x| ^ 2)) =
      2 * ∫ x : ℝ in Ioi 0, x * exp (-(1 / 2) * x ^ 2) at h
    simpa only [sq_abs, hpos, mul_one] using h
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero, ← integral_const_mul]
  convert hfull using 1
  congr 1
  ext x
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul]
  rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul, mul_comm]
  congr 2
  ring

end

end OAI.NumberTheory.Transcendence
end

-- OAI.NumberTheory.ExtendedRiemannHypothesis.Price.IRes
section
namespace OAI.NumberTheory.Transcendence.Tensor.Layout

def IRes {K S X Y : Type} [CommRing K] (R : Subring K)
    (L : Layout S X) (T : X → K) (M : Layout S Y) (U : Y → K) : Prop :=
  ∃ f : X × Y → R, (L.prod M).Pure f ∧ ∀ y, U y = ∑ᶠ x, T x * f (x, y)

end OAI.NumberTheory.Transcendence.Tensor.Layout
end

-- OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.Cut
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint

open OAI.NumberTheory.Transcendence.Tensor Real

variable {A Y R K : Type} [Field K] [Fintype A]

section

def HasCut (v : AbsoluteValue K ℝ) (T : A × Y → K)
    (U : (A × Y) × (R × R) → K) (d c : ℝ) : Prop :=
  ∃ (B : Type) (_ : Fintype B) (_ : Nonempty B) (f g : A → R → B → K),
    (∀ i s k, v (f i s k) ≤ 1) ∧ (∀ j t k, v (g j t k) ≤ 1) ∧
    d * (log (Nat.card B) - log (Nat.card R)) ≤ c ∧
    ∀ i y s t, U ((i,y),s,t) = ∑ j, T (j,y) * (∑ k, f i s k * g j t k)

def flipWire {X : Type} (U : X × (R × R) → K) : X × (R × R) → K :=
  fun z => U (z.1,z.2.swap)

end

variable (v : AbsoluteValue K ℝ)

lemma v_create {Q b : ℕ} (i : Fin Q) (u : Level Q (b+1)) (s : Level Q b) :
    v (create K i u s) ≤ 1 := by
  unfold create
  split <;> simp [sign]

lemma v_contract {Q b : ℕ} (j : Fin Q) (u : Level Q b) (s : Level Q (b+1)) :
    v (contract K j u s) ≤ 1 := by
  unfold contract
  split <;> simp [sign]

theorem cut [Nonempty A] (T : A × Y → K) {d c : ℝ}
    (h : |c| < d * log (Nat.card A)) :
    ∃ (R : Type) (_ : Fintype R) (_ : Nonempty R)
      (U V : (A × Y) × (R × R) → K),
      U + flipWire V = tmul T (wire R K) ∧
      HasCut v T U d c ∧ HasCut v T V d (-c) := by
  classical
  rw [Nat.card_eq_fintype_card] at h
  let Q := Fintype.card A
  let e := Fintype.equivFin A
  obtain ⟨b, hb, h₁, h₂⟩ := exists_level Q Fintype.card_pos h
  let R := Level Q (b+1)
  let U : (A × Y) × (R × R) → K := fun ((i,y),s,t) =>
    ∑ j, T (j,y) * (contract (b:=b+1) K (e j) * create (b:=b+1) K (e i)) t s
  let V : (A × Y) × (R × R) → K := fun ((i,y),s,t) =>
    ∑ j, T (j,y) * (create (b:=b) K (e i) * contract (b:=b) K (e j)) s t
  refine ⟨R, inferInstance, nonempty_Level (by omega), U, V, ?_, ?_, ?_⟩
  · funext ⟨⟨i,y⟩,s,t⟩
    dsimp [flipWire, U, V]
    simp only [← Finset.sum_add_distrib, ← mul_add]
    rw [Finset.sum_eq_single i]
    · erw [← Matrix.add_apply, anticommutator]
      simp [Matrix.one_apply, wire, eq_comm]
    · intro j _ hj
      erw [← Matrix.add_apply, anticommutator]
      simp [Ne.symm hj]
    · simp
  · refine ⟨Level Q (b+2), inferInstance, nonempty_Level hb,
      (fun i s k => create K (e i) k s), (fun j t k => contract K (e j) t k),
      (fun _ _ _ => v_create ..), (fun _ _ _ => v_contract ..), h₁, ?_⟩
    intro i y s t
    refine Finset.sum_congr rfl fun j _ => congrArg (T (j,y) * ·) ?_
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  · exact ⟨Level Q b, inferInstance, nonempty_Level (by omega),
      (fun i s k => create K (e i) s k), (fun j t k => contract K (e j) k t),
      (fun _ _ _ => v_create ..), (fun _ _ _ => v_contract ..), h₂, fun _ _ _ _ => rfl⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint
end

-- OAI.NumberTheory.RankCircuits.Aero.Strict
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero

open scoped Classical

open Filter Topology Config NumberField

variable {S : Scene} {K L α β : Type} [Field K] [Field L]

def Strict (x : Config S K α) : Prop := ∀ z ∈ x.sensors, 0 < z.size

def Interior (x : Config S K α) : Prop := x.Sep ∧ Strict x

variable {x y : Config S K α}

lemma Strict.good (h : Strict x) : x.Good := fun z hz => (h z hz).le

lemma Interior.valid (h : Interior x) : x.Valid := ⟨h.1,h.2.good⟩

@[simp] lemma strict_zero : Strict (0 : Config S K α) := by simp [Strict]

@[simp] lemma strict_add : Strict (x+y) ↔ Strict x ∧ Strict y := by
  simp [Strict,or_imp,forall_and]

@[simp] lemma strict_record (p : S.Site) {B : Type*} (f : α → B) :
    Strict (record (K:=K) p f) := by simp [Strict]

@[simp] lemma strict_sensor (z : Sensor K α) :
    Strict (sensor (S:=S) z) ↔ 0 < z.size := by simp [Strict]

@[simp] lemma strict_pull (g : β → α) : Strict (pull g x) ↔ Strict x := by
  simp [Strict,pull]

lemma Interior.add (hx : Interior x) (hy : Strict y) : Interior (x+y) :=
  ⟨hx.1.add,strict_add.mpr ⟨hx.2,hy⟩⟩

lemma Interior.record (hx : Interior x) {p : S.Site} {B : Type*} {f : α → B} :
    Interior (x + record p f) :=
  hx.add (strict_record _ _)

lemma Interior.pull (hx : Interior x) {g : β → α} (hg : Function.Injective g) :
    Interior (pull g x) :=
  ⟨(hx.valid.pull hg).sep,(strict_pull g).mpr hx.2⟩

lemma Interior.prod {y : Config S K β} (hx : Interior x) (hy : Interior y) :
    Interior (x.prod y) :=
  ⟨(hx.valid.prod hy.valid).sep,by simp [Config.prod,hx.2,hy.2]⟩

lemma Interior.scale (hx : Interior x) {t} (ht : 0 < t) :
    Interior (scale t x) := by
  refine ⟨(hx.valid.scale ht.le).sep,?_⟩
  simp [Strict,Config.scale]
  exact fun z hz => mul_pos ht (hx.2 z (by simpa using hz))

lemma Interior.move {p q : S.Site} {B : Type*} {f : α → B}
    (h : Interior (x + Config.record p f)) :
    Interior (x + Config.record q f) :=
  ⟨((valid_move_record _).mp h.valid).sep,by simpa using h.2⟩

variable {t : ℝ} {z : Config S K α}

lemma strict_mix (h : Mix t x y z) (ht : t ∈ Set.Icc 0 1)
    (hx : Strict x) (hy : Strict y) : Strict z := by
  induction h with
  | refl => exact hx
  | record => simp
  | mask =>
    simp only [mask,strict_sensor] at *
    rcases ht.1.eq_or_lt with e|e
    · simpa [← e]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) hx.le) (mul_pos e hy)
  | add _ _ ix iy =>
    rw [strict_add] at hx hy ⊢
    exact ⟨ix hx.1 hy.1,iy hx.2 hy.2⟩

lemma interior_mix (h : Mix t x y z) (ht : t ∈ Set.Icc 0 1)
    (hx : Interior x) (hy : Interior y) : Interior z :=
  ⟨(h.valid ht hx.valid hy.valid).sep,strict_mix h ht hx.2 hy.2⟩

def inflate (r : ℝ) (z : Sensor K α) : Sensor K α :=
  {z with center := z.center - r, size := z.size + r}

def swell (r : ℝ) : Config S K α →+ Config S K α := Config.map id (inflate r)

@[simp] lemma inflate_plus (r) (z : Sensor K α) : (inflate r z).plus = z.plus := by
  unfold Sensor.plus; dsimp [inflate]; ring

@[simp] lemma records_swell (r) : (swell r x).records = x.records := by simp [swell]

@[simp] lemma sensors_swell (r) : (swell r x).sensors = x.sensors.map (inflate r) := rfl

@[simp] lemma swell_record (r) (p : S.Site) {B : Type*} (f : α → B) :
    swell r (record (K:=K) p f) = record p f := by apply Config.cabExt <;> simp

lemma swell_sensor (r) (z : Sensor K α) :
    swell r (sensor (S:=S) z) = sensor (inflate r z) := by apply Config.cabExt <;> simp

@[simp] lemma swell_mask (r) (b : Band) (f : α → 𝓞 K) (c s) :
    swell r (mask (S:=S) b f c s) = mask b f (c-r) (s+r) := swell_sensor ..

@[simp] lemma sep_swell (r) : (swell r x).Sep ↔ x.Sep := by simp [Config.Sep]

@[simp] lemma holds_swell (r) (p : S.Site) {B : Type*} (f : α → B) :
    (swell r x).Holds p f ↔ x.Holds p f := by simp [Holds]

@[simp] lemma swell_zero : swell 0 x = x := by induction x using Config.induction_on <;> simp [*]

lemma swell_pull (r) (g : β → α) : swell r (pull g x) = pull g (swell r x) := by
  induction x using Config.induction_on <;> simp [*]

lemma swell_prod (r) (y : Config S K β) :
    swell r (x.prod y) = (swell r x).prod (swell r y) := by simp [Config.prod,swell_pull]

lemma scale_swell (r a) : scale a (swell r x) = swell (a*r) (scale a x) := by
  induction x using Config.induction_on <;> simp [*,mul_sub,mul_add]

lemma swell_mix (h : Mix t x y z) (a b) :
    Mix t (swell a x) (swell b y) (swell ((1-t)*a+t*b) z) := by
  have md (c s c' s') (r : Band) (f : α → 𝓞 K) :
      Mix t (swell a (mask (S:=S) r f c s)) (swell b (mask r f c' s'))
        (swell ((1-t)*a+t*b) (mask r f ((1-t)*c+t*c') ((1-t)*s+t*s'))) := by
    rw [swell_mask,swell_mask,swell_mask]
    convert Mix.mask using 2 <;> ring
  induction h with
  | add _ _ i j => simpa using i.add j
  | record f h => simp only [swell_record]; exact Mix.record _ h
  | mask => exact md ..
  | refl x =>
    induction x using Config.induction_on with
    | add _ _ i j => simpa using i.add j
    | mask r f c s =>
      simpa [← add_mul] using md c s c s r f
    | _ => simp; exact Mix.refl _

lemma swell_mix' (h : Mix t x y z) (a) :
    Mix t (swell a x) (swell a y) (swell a z) := by
  simpa [← add_mul] using swell_mix h a a

lemma swell_strict (hx : x.Good) {r} (hr : 0 < r) : Strict (swell r x) := by
  simp [Strict,inflate]
  exact fun z hz => add_pos_of_nonneg_of_pos (hx z hz) hr

lemma swell_interior (hx : x.Valid) {r} (hr : 0 < r) : Interior (swell r x) :=
  ⟨(sep_swell r).mpr hx.sep,swell_strict hx.good hr⟩

lemma Interior.nhds (hx : Interior x) : ∀ᶠ r in 𝓝 0, Interior (swell r x) := by
  simp [Interior,hx.1,Strict,inflate]
  simp_rw [← Multiset.mem_toFinset]
  rw [eventually_all_finset]
  intro z hz
  filter_upwards [lt_mem_nhds (neg_lt_zero.mpr (hx.2 z (by simpa using hz)))] with r hr
  exact neg_lt_iff_pos_add'.mp hr
end Aero
end RankCircuits
end NumberTheory
end OAI
end
end

-- OAI.NumberTheory.RankCircuits.Analytic.Factor
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.GScan

open Real
open scoped ComplexConjugate

def T (f : ℂ → ℂ) (n : ℕ) := iteratedDeriv n f 0 / n.factorial

private lemma fact_ne (n : ℕ) : (n.factorial : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)

lemma T_pow (x : ℂ) (j k : ℕ) :
    T (fun z ↦ (x+z)^j) k = (j.choose k : ℂ) * x^(j-k) := by
  rw [T, iteratedDeriv_comp_const_add k (·^j)]
  beta_reduce
  rw [add_zero, iteratedDeriv_pow,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  rw [div_eq_iff (fact_ne _)]
  ring

lemma T_mul (n : ℕ) {f g : ℂ → ℂ} (hf : ContDiffAt ℂ n f 0) (hg : ContDiffAt ℂ n g 0) :
    T (f*g) n = ∑ q ∈ Finset.range (n+1), T f q * T g (n-q) := by
  unfold T
  rw [iteratedDeriv_mul hf hg, Finset.sum_div]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  rw [Nat.cast_choose ℂ (Nat.le_of_lt_succ (Finset.mem_range.mp hq))]
  rw [div_eq_iff (fact_ne _)]
  ring

lemma T_bound {f : ℂ → ℂ} (hf : Differentiable ℂ f) (n : ℕ) (h C : ℝ)
    (hb : ∀ z : ℂ, ‖z‖ = exp h → ‖f z‖ ≤ exp (C+n*h)) :
    ‖T f n‖ ≤ exp C := by
  rw [T, norm_div, Complex.norm_natCast, div_le_iff₀ (by positivity)]
  refine (Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n (exp_pos h)
    hf.diffContOnCl (fun z hz ↦ hb z (by simpa using hz))).trans ?_
  rw [exp_add, exp_nat_mul]
  field_simp; exact le_rfl

lemma T_translate (y v : ℂ) (j k : ℕ) :
    T (fun z ↦ (y + v + z)^j) k =
      ∑ p ∈ Finset.range (j+1),
        ((j.choose p : ℂ) * v^(j-p)) * T (fun z ↦ (y + z)^p) k := by
  let F (p : ℕ) (z : ℂ) := ((j.choose p : ℂ) * v^(j-p)) * (y + z)^p
  have hf : ∀ p, ContDiffAt ℂ k (F p) 0 := by unfold F; intro; fun_prop
  have e : (fun z ↦ (y + v + z)^j) =
      fun z ↦ ∑ p ∈ Finset.range (j+1), F p z := by
    funext z
    rw [add_right_comm, add_pow]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    unfold F; ring
  rw [e, T, iteratedDeriv_fun_sum (fun p _ ↦ hf p), Finset.sum_div]
  unfold F
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [iteratedDeriv_const_mul_field, T]
  ring

def atom (t : ℝ) (y : ℂ) (p : ℕ) (z : ℂ) :=
  (y+z)^p * Complex.exp (-(t * (conj y * z)))

def tail (t : ℝ) (y : ℂ) (z : ℂ) :=
  Complex.exp (t * (conj y * z))

def core (t g : ℝ) (y : ℂ) (p q : ℕ) :=
  (exp (-(G t (2*g) p) + G t g q) : ℂ) * T (atom t y p) q

def left (t g r : ℝ) (v : ℂ) (j p : ℕ) :=
  (exp (r*j + G t (2*g) p) : ℂ) * ((j.choose p : ℂ) * v^(j-p))

def right (t g r : ℝ) (y : ℂ) (k q : ℕ) :=
  (exp (-r*k - G t g q) : ℂ) * T (tail t y) (k-q)

lemma factor {t g r : ℝ} {y v x : ℂ} (hx : x = exp r * (y + v)) (j k : ℕ) :
    (j.choose k : ℂ) * x^(j-k) =
      ∑ p ∈ Finset.range (j+1), ∑ q ∈ Finset.range (k+1),
        core t g y p q * left t g r v j p * right t g r y k q := by
  have e : (j.choose k : ℂ) * x^(j-k) =
      exp (r * (j-k : ℝ)) * T (fun z ↦ (y + v + z)^j) k := by
    rw [T_pow, hx, mul_pow]
    rcases le_or_gt k j with h|h
    · rw [← Nat.cast_sub h, mul_comm r, exp_nat_mul, Complex.ofReal_pow]
      ring
    · rw [Nat.choose_eq_zero_of_lt h]
      simp
  rw [e, T_translate, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have ep : (fun z ↦ (y + z)^p) = atom t y p * tail t y := by
    funext z
    rw [Pi.mul_apply, atom, tail, mul_assoc, ← Complex.exp_add, neg_add_cancel,
      Complex.exp_zero, mul_one]
  rw [ep, T_mul k (by unfold atom; fun_prop) (by unfold tail; fun_prop),
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have eg : exp (r * (j-k : ℝ)) =
      exp (-(G t (2*g) p) + G t g q) * exp (r*j + G t (2*g) p) *
        exp (-r*k - G t g q) := by
    rw [← exp_add, ← exp_add]
    congr 1; ring
  rw [eg, Complex.ofReal_mul, Complex.ofReal_mul, core, left, right]
  ring

variable {t g : ℝ}

lemma core_bound (ht : 0 < t) (hg : 10 ≤ g) {y : ℂ} (hy : ‖y‖ ≤ 2 * exp g)
    (p q : ℕ) :
    ‖core t g y p q‖ ≤ exp (t * (‖y‖^2 + exp (-g))/2) := by
  obtain ⟨h, hh, he⟩ := G_support ht (show 0 ≤ g by letI : ∀ {K : Type _} [Field K] [LinearOrder K] [IsStrictOrderedRing K], OAI.NumberTheory.RankCircuits.Cash.Proof.Setup K := fun {_} f o h => ⟨f, o, h⟩; exact (let _s0 := Cash.Proof.eps;
let _s1 := Cash.Proof.z;
let _s2 := Cash.Proof.normAtom g;
let _s3 := Cash.Proof.pre g (nat_lit 1) _s0;
let _s4 := Cash.Proof.leaf (Cash.Proof.Q.mk (nat_lit 10) (nat_lit 0) (nat_lit 0)) _s0;
let _s5 := Cash.Proof.leaf (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 10) (nat_lit 0)) _s0;
let _s6 := Cash.Proof.leaf (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) _s3;
let _s7 := Cash.Proof.leaf (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) _s3;
let _s8 := Cash.Proof.cLeaf _s3 (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (Eq.refl true);
let _s9 := Cash.Proof.node _s5 _s7;
let _s10 := Cash.Proof.node _s4 _s6;
Classical.byContradiction fun (h : ¬OfNat.ofNat (nat_lit 0) ≤ g) => Cash.Proof.hfalse (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _s9 _s10 _s1 (Cash.Proof.certify Cash.Proof.Kind.ge (OfNat.ofNat (nat_lit 10)) g _s9 (Cash.Proof.normSub g (OfNat.ofNat (nat_lit 10)) _s7 _s5 _s9 _s2 (Cash.Proof.normNeg (OfNat.ofNat (nat_lit 10)) _s4 _s5 (Cash.Proof.normNat (nat_lit 10)) (Cash.Proof.cLeaf _s0 (Cash.Proof.Q.mk (nat_lit 10) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 10) (nat_lit 0)) (Eq.refl true))) (Cash.Proof.ajs _s7 _s5)) hg) (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _s4 _s6 _s10 (Cash.Proof.hmul Cash.Proof.Kind.gt Cash.Proof.Kind.gt (Cash.Proof.leaf (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) _s0) _s4 _s4 (Cash.Proof.hpos (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Eq.refl true)) (Cash.Proof.hpos (Cash.Proof.Q.mk (nat_lit 10) (nat_lit 0) (nat_lit 0)) (Eq.refl true)) (Cash.Proof.mLeaf _s0 _s0 _s0 (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 10) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 10) (nat_lit 0) (nat_lit 0)) (Cash.Proof.epsL _s0) (Eq.refl true))) (Cash.Proof.certify Cash.Proof.Kind.gt g (OfNat.ofNat (nat_lit 0)) _s6 (Cash.Proof.normSub (OfNat.ofNat (nat_lit 0)) g _s1 _s6 _s6 Cash.Proof.normZero (Cash.Proof.normNeg g _s7 _s6 _s2 _s8) (Cash.Proof.azl _s6)) (Cash.Proof.negLE ℝ (OfNat.ofNat (nat_lit 0)) g h)) (Cash.Proof.aj _s4 _s6)) (Cash.Proof.both _s5 _s7 _s4 _s6 _s1 _s1 _s1 (Cash.Proof.cLeaf _s0 (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 10) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 10) (nat_lit 0) (nat_lit 0)) (Eq.refl true)) _s8 (Cash.Proof.azl _s1))))) q
  rw [core, norm_mul, Complex.norm_of_nonneg (exp_pos _).le,
    ← le_div_iff₀' (exp_pos _), ← exp_sub]
  refine T_bound (by unfold atom; fun_prop) q h _ (fun z hz ↦ ?_)
  have e : ‖y+z‖^2 = ‖z‖^2 + ‖y‖^2 + 2 * (conj y * z).re := by
    rw [add_comm, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_add, mul_comm z]
  have bd : ‖y + z‖ ≤ exp (2*g) := by
    rw [two_mul, exp_add]
    (first | nlinarith [norm_add_le y z, exp_le_exp.mpr (show h ≤ g by (first | linarith | nlinarith | ring | positivity | grind)), add_one_le_exp g] | (field_simp; nlinarith [norm_add_le y z, exp_le_exp.mpr (show h ≤ g by (first | linarith | nlinarith | ring | positivity | grind)), add_one_le_exp g]) | grind)
  rw [atom, norm_mul, norm_pow, Complex.norm_exp, Complex.neg_re, Complex.re_ofReal_mul]
  refine (mul_le_mul_of_nonneg_right
    (pow_bound ht (by (first | linarith | nlinarith | ring | positivity | grind)) p (norm_nonneg _) bd) (exp_pos _).le).trans ?_
  rw [e, hz, ← exp_add, exp_le_exp, he]
  (first | nlinarith [ht, exp_le_exp.mpr (show -(2*g) ≤ -g by (first | linarith | nlinarith | ring | positivity | grind))] | (field_simp; nlinarith [ht, exp_le_exp.mpr (show -(2*g) ≤ -g by (first | linarith | nlinarith | ring | positivity | grind))]) | grind)

lemma right_bound (ht : 0 < t) (hg : 10 ≤ g) (r : ℝ)
    {y : ℂ} (hy : ‖y‖ ≤ 2 * exp g) {q k : ℕ} (hq : q ≤ k) :
    ‖right t g r y k q‖ ≤ exp (3*g*(k-q : ℝ) +
      (-r*k - G t g k + t * (2*exp (-g)))) := by
  rw [right, norm_mul, Complex.norm_of_nonneg (exp_pos _).le,
    ← le_div_iff₀' (exp_pos _), ← exp_sub]
  refine T_bound (by unfold tail; fun_prop) _ (-g-g) _ (fun z hz ↦ ?_)
  have h : (conj y * z).re ≤ 2 * exp (-g) := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_conj, hz, exp_sub]
    rw [← mul_div_assoc, div_le_iff₀ (exp_pos _)]
    linarith [mul_le_mul_of_nonneg_right hy (exp_pos (-g)).le]
  rw [tail, Complex.norm_exp, Complex.re_ofReal_mul, exp_le_exp, Nat.cast_sub hq]
  have hqk := (abs_le.mp (G_lip ht (show 0 ≤ g by linarith) hq)).1
  linarith [mul_le_mul_of_nonneg_left h ht.le]

lemma choose_bound (g : ℝ) {p j : ℕ} (hp : p ≤ j) :
    (j.choose p : ℝ) ≤ exp (j * exp (-g) + g * (j-p : ℝ)) := by
  rw [← sub_neg_eq_add, neg_mul_eq_neg_mul, mul_comm (-g), ← Nat.cast_sub hp, exp_sub,
    le_div_iff₀ (exp_pos _), exp_nat_mul, exp_nat_mul]
  refine le_trans (b := (1 + exp (-g))^j) ?_ (by
    gcongr; (first | nlinarith [add_one_le_exp (exp (-g))] | (field_simp; nlinarith [add_one_le_exp (exp (-g))]) | grind))
  rw [add_pow]
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ by positivity)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hp)))
  rw [one_pow, one_mul, mul_comm]

lemma left_bound (ht : 0 < t) (hg : 10 ≤ g) (r : ℝ)
    {v : ℂ} {d : ℝ} (hv : ‖v‖ ≤ exp (d - 3*g)) {p j : ℕ} (hp : p ≤ j) :
    ‖left t g r v j p‖ ≤ exp (d * (j-p : ℝ) +
      (r*j + G t (2*g) j + j * exp (-g))) := by
  rw [left, norm_mul, Complex.norm_of_nonneg (exp_pos _).le, norm_mul,
    Complex.norm_natCast, norm_pow]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (choose_bound g hp)
    (pow_le_pow_left₀ (norm_nonneg _) hv _) (by positivity) (exp_pos _).le)
    (exp_pos _).le).trans ?_
  rw [← exp_nat_mul, Nat.cast_sub hp, ← exp_add, ← exp_add, exp_le_exp]
  linarith [(abs_le.mp (G_lip ht (show 0 ≤ 2*g by linarith) hp)).2]

end OAI.NumberTheory.RankCircuits.GScan
end
end

-- OAI.NumberTheory.RankCircuits.Config.Cost
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Config

open NumberField

inductive Flavor (K : Type) [Field K] where
  | cold
  | fin (v : FinPlace K)
  | arch (σ : Arch K)

variable {K : Type} [Field K]

inductive Flavor.NA : Flavor K → Prop where
  | cold : NA .cold
  | fin {v} : NA (.fin v)

structure Fees (K : Type) [Field K] where
  fee {α : Type} [Finite α] [Nonempty α] (b : Band) (x : α → 𝓞 K) : ℝ
  nonneg {α : Type} [Finite α] [Nonempty α] (b : Band) (x : α → 𝓞 K) : 0 ≤ fee b x

def Fees.total {S : Scene} {α : Type} [Finite α] [Nonempty α] (f : Fees K)
    (x : Config S K α) : ℝ :=
  (x.sensors.map (fun z => f.fee z.band z.read)).sum

def expAvg (a : ℝ) (g : ℝ → ℝ) : ℝ :=
  ∫ x in Set.Ioi (0:ℝ), a * Real.exp (-a*x) * g x

open Filter

section Cluster
variable {α B I : Type} [Fintype I]

def cluster (S : Scene) (b : I → Band) (z : I → α → 𝓞 K) (s : ℝ) : Config S K α :=
  record 0 id + record (S.core (-s)) id + ∑ i, mask (b i) (z i) 0 s

def Gauge (g : ℝ → ℝ) : Prop :=
  ContinuousOn g (Set.Ici 0) ∧ ∃ C : ℝ, ∀ x ≥ 0, |g x| ≤ C*(1+x)

structure Cert (b : I → Band) (z : I → α → 𝓞 K)
    (u : α → B) (σ : Arch K) (d : ℝ) where
  reach : ℝ
  theta : ℝ
  g : I → ℝ → ℝ
  h : I → ℝ → ℝ
  gauge_g (i) : Gauge (g i)
  gauge_h (i) : Gauge (h i)
  factor (M : ℝ) (ε : ℝ) (hM : 0 < M) (hε : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, ∃ (C : I → α → ℕ → ℕ → ℂ)
      (L : I → B → ℕ → ℕ → ℂ) (R : I → α → ℕ → ℕ → ℂ),
      (∀ i x (j k : ℕ),
        (j.choose k : ℂ) * σ (z i x) ^ (j - k) =
        ∑ p ∈ Finset.range (j+1), ∑ q ∈ Finset.range (k+1),
          C i x p q * L i (u x) j p * R i x k q) ∧

      (∀ x (p q : I → ℕ), (∀ i, p i ≤ M*t) → (∀ i, q i ≤ M*t) →
        ‖∏ i, C i x (p i) (q i)‖ ≤ Real.exp (t*(theta + ε))) ∧
      (∀ i x (j p : ℕ), p ≤ j → j ≤ M*t →
        ‖L i (u x) j p‖ ≤ Real.exp (d*(b i).a*(j-p) + t*(g i (j/t) + ε))) ∧
      (∀ i x (k q : ℕ), q ≤ k → k ≤ M*t →
        ‖R i x k q‖ ≤ Real.exp (reach*(k-q) + t*(h i (k/t) + ε)))

def Cert.bound {b : I → Band} {z : I → α → 𝓞 K} {u : α → B}
    {σ : Arch K} {d : ℝ} (c : Cert b z u σ d) : ℝ :=
  c.theta + ∑ i, (expAvg (b i).a (c.g i) + expAvg (b i).b (c.h i))

end Cluster

def rangeLog {α : Type} {B : Type*} (f : α → B) : ℝ := Real.log (Nat.card (Set.range f))

structure Costs (S : Scene) (K : Type) [Field K] [NumberField K] where
  cost {α : Type} [Finite α] [Nonempty α] (v : Flavor K) (x : Config S K α) : ℝ
  nonneg {α : Type} [Finite α] [Nonempty α] (v) {x : Config S K α} (hx : x.Valid) :
    0 ≤ cost v x
  prod {α β : Type} [Finite α] [Nonempty α] [Finite β] [Nonempty β]
    (v) {x : Config S K α} {y : Config S K β} (hx : x.Valid) (hy : y.Valid) :
    cost v (x.prod y) = cost v x + cost v y
  pull {α β : Type} [Finite α] [Nonempty α] [Finite β] [Nonempty β]
    (v) {x : Config S K α} (hx : x.Valid) (e : β ≃ α) :
    cost v (Config.pull e x) = cost v x
  mono {α : Type} [Finite α] [Nonempty α] (v) {x y : Config S K α}
    (hx : x.Valid) (hy : y.Good) :
    cost v x ≤ cost v (x + y)
  free {α : Type} [Finite α] [Nonempty α] (v) {x : Config S K α} (hx : x.Valid)
    {p : S.Site} {B : Type} {f : α → B} (h : x.Holds p f) :
    cost v (x + record p f) = cost v x

  shift {α : Type} [Finite α] [Nonempty α] (v) {x : Config S K α} (hx : x.Valid) (c : ℝ) :
    cost v (Config.shift c x) = cost v x
  convex {α : Type} [Finite α] [Nonempty α] (v) {x y z : Config S K α}
    (hx : x.Valid) (hy : y.Valid) {t : ℝ} (ht : t ∈ Set.Icc 0 1) (hz : Mix t x y z) :
    cost v z ≤ (1-t)*cost v x + t*cost v y
  move {α : Type} [Finite α] [Nonempty α] (v) {x : Config S K α}
    {p q : S.Site} {d} (h : Scene.Step p q d) {B : Type} {f : α → B}
    (hx : (x + record p f).Valid) :
    cost v (x + record q f) ≤ cost v (x + record p f) + d * rangeLog f
  diag {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (v) (α : Type) [Finite α] [Nonempty α] (a : S.Apt E)
    {s : Finset (FloorSpace E)} (hs : s.Nonempty) :
    cost v (∑ p ∈ s, record (a.site p) (@id α)) = gwidth s * Real.log (Nat.card α)
  pair (v) (α : Type) [Finite α] [Nonempty α] {p q : S.Site} {d} (h : Scene.Step p q d) :
    cost v (record p (@id α) + record q id) = d * Real.log (Nat.card α)

  copy {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {α : Type} [Finite α] [Nonempty α]
    {v : Flavor K} (hv : v.NA) {x : Config S K α} (hx : x.Valid) (a : S.Apt E)
    {s r : Finset (FloorSpace E)} (hs : s.Nonempty) (hr : s ⊆ r)
    {B : Type} {f : α → B} (h : ∀ p ∈ s, x.Holds (a.site p) f) :
    cost v (x + ∑ p ∈ r, record (a.site p) f)
      ≤ cost v x + (gwidth r - gwidth s) * rangeLog f
  held_sensor {α : Type} [Finite α] [Nonempty α] {v : Flavor K} (hv : v.NA)
    {x : Config S K α} (hx : x.Valid) {z : Sensor K α} (hz : 0 ≤ z.size)
    (h : x.Holds (S.core z.plus) z.read) :
    cost v (x + sensor z) = cost v x
  mask_zero {α : Type} [Finite α] [Nonempty α] {v : Flavor K} (hv : v.NA)
    {x : Config S K α} (hx : x.Valid) (b f c) :
    cost v (x + mask b f c 0) = cost v (x + record (S.core c) f)
  scale {α : Type} [Finite α] [Nonempty α] {x : Config S K α} (hx : x.Valid)
    {t : ℝ} (ht : 0 ≤ t) : cost .cold (Config.scale t x) = t * cost .cold x
  arch_held {α : Type} [Finite α] [Nonempty α] {x : Config S K α} (hx : x.Valid)
    {z : Sensor K α} (hz : 0 ≤ z.size) (h : x.Holds (S.core z.plus) z.read)
    {σ : Arch K} {β : ℝ} (hβ : 1 ≤ β)
    (hb : ∀ i, β + Real.log (max 1 ‖σ (z.read i)‖) ≤ z.size * z.band.a) :
    cost (.arch σ) (x + sensor z) ≤ cost (.arch σ) x + 100 * Real.exp (-β) / z.band.a
  fees : Fees K
  fin_le {α : Type} [Finite α] [Nonempty α] {x : Config S K α}
    (hx : x.Valid) (v : FinPlace K) : cost (.fin v) x ≤ cost .cold x
  arch_le {α : Type} [Finite α] [Nonempty α] {x : Config S K α}
    (hx : x.Valid) (σ : Arch K) : cost (.arch σ) x ≤ cost .cold x + fees.total x
  pf {α : Type} [Finite α] [Nonempty α] {x : Config S K α} (hx : x.Valid)
    (s : Finset (FinPlace K)) :
    ∑ v ∈ s, (cost .cold x - cost (.fin v) x) ≤ ∑ σ, (cost (.arch σ) x - cost .cold x)
  cert {α B I : Type} [Finite α] [Nonempty α] [Fintype I]
    {b : I → Band} {z : I → α → 𝓞 K} {u : α → B} {σ : Arch K} {d : ℝ}
    (hd : 0 < d) (c : Cert b z u σ d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s : ℝ in atTop,
      cost (.arch σ) (cluster S b z s + record (S.core d) u)
        ≤ s * (Real.log (Nat.card α) + ∑ i, (b i).rate) + d * rangeLog u + c.bound + ε

end OAI.NumberTheory.RankCircuits.Config
end
end

-- OAI.NumberTheory.RankCircuits.DeskTheory.Gaussian
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof.Gaussian

open MeasureTheory ProbabilityTheory Filter Topology OAI.NumberTheory.Transcendence
open scoped RealInnerProductSpace Classical

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def perim3 (a b c : E) := (dist a b + dist b c + dist c a) / 2

lemma integ (x : E) : Integrable (fun g => ⟪x, g⟫) ((stdGaussian E)) :=
  IsGaussian.integrable_dual ((stdGaussian E)) (InnerProductSpace.toDual ℝ _ x)

lemma marginal (x : E) :
    (((stdGaussian E))).map (fun g => ⟪x, g⟫) = gaussianReal 0 (‖x‖^2).toNNReal := by
  simpa only [LinearIsometryEquiv.norm_map, variance_dual_stdGaussian, integral_strongDual_stdGaussian] using!
    (IsGaussian.map_eq_gaussianReal (μ := stdGaussian E)
      (InnerProductSpace.toDual ℝ _ x))

lemma abs_projection (x : E) :
    √(2 * Real.pi) * (∫ g, |⟪x, g⟫| ∂((stdGaussian E))) = 2 * ‖x‖ := by
  have h : (((stdGaussian E))).map (fun g => ⟪x, g⟫) = (gaussianReal 0 1).map (fun t => ‖x‖ * t) := by
    rw [marginal, gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    ext
    exact Real.coe_toNNReal _ (by positivity)
  rw [← integral_map (φ := fun g => ⟪x, g⟫) (f := fun t => |t|) (by fun_prop) (by fun_prop), h,
    integral_map (by fun_prop) (by fun_prop)]
  simp only [abs_mul, abs_norm, integral_const_mul]
  rw [mul_left_comm, normalized_integral_abs_gaussianReal, mul_comm]

lemma projection_ae {x : E} (hx : x ≠ 0) : ∀ᵐ g ∂((stdGaussian E)), ⟪x, g⟫ ≠ 0 := by
  have h : (‖x‖^2).toNNReal ≠ 0 := by positivity
  have := nullSingletonClass_gaussianReal (μ := 0) h
  refine (ae_map_iff (f := fun g => ⟪x, g⟫) (p := (· ≠ 0))
    (by fun_prop) (measurableSet_singleton _).compl).mp ?_
  rw [marginal, ae_iff]
  simp

variable {s : Finset E}

def support (s : Finset E) (g : E) :=
  if h : s.Nonempty then s.sup' h (fun x => ⟪x, g⟫) else 0

omit [BorelSpace E] in
lemma width_eq (s : Finset E) :
    gwidth s = √(2 * Real.pi) * ∫ g, support s g ∂((stdGaussian E)) := by
  unfold gwidth
  refine congrArg (_ * ·) (integral_congr_ae (.of_forall fun g => ?_))
  rcases s.eq_empty_or_nonempty with rfl|h
  · simp [support]
  have := h.to_subtype
  rw [support,dite_eq_left h]
  apply le_antisymm
  · exact ciSup_le fun x => Finset.le_sup' (fun y => ⟪y,g⟫) x.2
  · exact Finset.sup'_le _ _ (fun x hx =>
      le_ciSup (Set.finite_range (fun y : s => ⟪(y:E),g⟫)).bddAbove ⟨x,hx⟩)

section
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

lemma support_one (x g : E) : support {x} g = ⟪x, g⟫ := by simp [support]

lemma ins [DecidableEq E] (hs : s.Nonempty) (x g : E) :
    support (insert x s) g = max ⟪x, g⟫ (support s g) := by
  rw [support, dite_eq_left (Finset.insert_nonempty ..), Finset.sup'_insert hs,
    support, dite_eq_left hs]

lemma le_support {x : E} (hx : x ∈ s) (g : E) : ⟪x, g⟫ ≤ support s g := by
  rw [support, dite_eq_left ⟨x, hx⟩]
  exact Finset.le_sup' (fun x => ⟪x, g⟫) hx

end

lemma integrable (s : Finset E) : Integrable (support s) ((stdGaussian E)) := by
  rcases s.eq_empty_or_nonempty with rfl|hs
  · rw [show support ∅ = (fun _ => 0) from funext (fun _ => by simp [support])]
    exact integrable_zero ..
  induction hs using Finset.Nonempty.cons_induction with
  | singleton x => simp_rw [show support {x} = _ from funext (support_one x)]; exact integ x
  | cons x s h hs ih =>
    rw [Finset.cons_eq_insert, funext (ins hs x)]
    exact (integ x).sup ih

lemma range_three (a b c : ℝ) :
    max a (max b c) + max (-a) (max (-b) (-c)) =
      (|a-b|+|b-c|+|c-a|) / 2 := by
  grind [abs_eq_max_neg]

lemma width_triangle [DecidableEq E] (a b c : E) :
    gwidth {a, b, c} = perim3 a b c := by
  let s : Finset E := {a, b, c}
  have eq (g : E) : support s g + support s (-g) =
      (|⟪a-b, g⟫| + |⟪b-c, g⟫| + |⟪c-a, g⟫|) / 2 := by
    simp [s, ins (Finset.insert_nonempty ..), ins (Finset.singleton_nonempty _),
      support_one, inner_sub_left, range_three]
  have sym : MeasurePreserving (fun g => -g) ((stdGaussian E)) ((stdGaussian E)) :=
    ⟨by fun_prop, stdGaussian_map (LinearIsometryEquiv.neg ℝ)⟩
  have hi := (integrable s).aestronglyMeasurable
  have hn : Integrable (fun g => support s (-g)) ((stdGaussian E)) :=
    (sym.integrable_comp hi).mpr (integrable s)
  have hm : (∫ g, support s (-g) ∂((stdGaussian E))) = ∫ g, support s g ∂((stdGaussian E)) := by
    rw [← integral_map sym.measurable.aemeasurable (f := support s)
      (by rwa [sym.map_eq]), sym.map_eq]
  have heq := integral_congr_ae (μ := ((stdGaussian E))) (.of_forall eq)
  have hab : Integrable (fun g => |⟪a-b, g⟫| + |⟪b-c, g⟫|) ((stdGaussian E)) :=
    (integ _).abs.add (integ _).abs
  rw [integral_add (integrable _) hn, hm, integral_div,
    integral_add hab (integ _).abs,
    integral_add (integ _).abs (integ _).abs] at heq

  have hlin := congrArg (√(2 * Real.pi) * ·) heq
  change gwidth s = _
  rw [width_eq, perim3, dist_eq_norm, dist_eq_norm, dist_eq_norm]
  linarith only [hlin, abs_projection (a-b), abs_projection (b-c), abs_projection (c-a)]

lemma width_pair [DecidableEq E] (a b : E) : gwidth {a, b} = dist a b := by
  simpa [perim3, dist_comm b a] using width_triangle a b b

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

lemma support_le (hs : s.Nonempty) (g : E) (b : ℝ) :
    support s g ≤ b ↔ ∀ x ∈ s, ⟪x,g⟫ ≤ b := by
  rw [support, dite_eq_left hs, Finset.sup'_le_iff]

lemma attains (hs : s.Nonempty) (g : E) :
    ∃ x ∈ s, support s g = ⟪x,g⟫ := by
  rw [support,dite_eq_left hs]
  exact Finset.exists_mem_eq_sup' hs _

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof.Gaussian
end
end

-- OAI.NumberTheory.RankCircuits.Modular.Comparison
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Modular

open OAI.NumberTheory.Transcendence.Tensor

variable {S X Y : Type}

def Small (k : ℕ) (x : ℚ) : Prop :=
  |x| ≤ 2 ^ k ∧ ∃ a : ℤ, x * 2 ^ k = a

def Pure (k : ℕ) (L : Layout S X) (t : X → ℚ) : Prop :=
  ∃ f : S → X → ℚ, (∀ s, L.At s (f s)) ∧ (∀ s x, Small k (f s x)) ∧
    ∀ x, t x = ∏ᶠ s, f s x

def Mixture (k r : ℕ) (L : Layout S X) (t : X → ℚ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (z : I → X → ℚ),
    Fintype.card I ≤ 2 ^ r ∧ (∀ i, Pure k L (z i)) ∧
      ∀ x, t x = ∑ i, z i x

def Error (b : ℕ) (e : ℚ) : Prop :=
  ∃ z : ℤ, |e - 2 ^ b * z| ≤ (2 ^ b)⁻¹

def applyK (f : X × Y → ℚ) (u : Y → ℚ) (x : X) : ℚ :=
  ∑ᶠ y, f (x,y) * u y

def Approx (b k r : ℕ) (L : Layout S X) (t : X → ℚ)
    (M : Layout S Y) (u : Y → ℚ) : Prop :=
  ∃ f : X × Y → ℚ, Mixture k r (L.prod M) f ∧
    ∀ x, Error b (t x - applyK f u x)

def Comparison (L : Layout S X) (t : X → ℚ)
    (M : Layout S Y) (u : Y → ℚ) : Prop :=
  ∀ c : ℕ, 0 < c → ∃ k : ℕ, ∀ᶠ n : ℕ in Filter.atTop,
    Approx (c * n) (k * n) (n / c) (L.pow n) (tpow t n) (M.pow n) (tpow u n)

end OAI.NumberTheory.RankCircuits.Modular
end
end

-- OAI.NumberTheory.Transcendence.Tensor.Layout.Basic
section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Layout

variable {S S' S'' X Y Z I K : Type}
variable {A : I → Type}
variable (L : Layout S X) (M : Layout S Y) (N : Layout S Z) (D : ∀ i, Layout S (A i))

theorem supp_atom (s : S) (X : Type) : (atom s X).supp ⊆ {s} := by
  rintro t ⟨x,y,h⟩
  change t = s
  exact Classical.byContradiction fun h' => h fun e => (h' e).elim

theorem supp_prod : (L.prod M).supp ⊆ L.supp ∪ M.supp := by
  rintro s ⟨x,y,h⟩
  by_cases h1 : L.rel s x.1 y.1
  · exact Or.inr ⟨x.2, y.2, fun h2 => h ⟨h1,h2⟩⟩
  · exact Or.inl ⟨x.1, y.1, h1⟩

theorem supp_pi : (pi D).supp ⊆ ⋃ i, (D i).supp := by
  rintro s ⟨x,y,h⟩
  rw [rel_pi] at h
  obtain ⟨i,hi⟩ := not_forall.mp h
  exact Set.mem_iUnion.mpr ⟨i, x i, y i, hi⟩

theorem supp_pow (n : ℕ) : (L.pow n).supp ⊆ L.supp :=
  (supp_pi _).trans (Set.iUnion_subset fun _ => Set.Subset.rfl)

@[simp]
theorem supp_comap (e : Y ≃ X) : (L.comap e).supp = L.supp := by
  ext s
  constructor
  · rintro ⟨x,y,h⟩
    exact ⟨_, _, h⟩
  · rintro ⟨x,y,h⟩
    exact ⟨e.symm x, e.symm y, by simpa⟩

@[simp]
theorem supp_map (f : S → S') : (L.map f).supp = f '' L.supp := by
  ext t
  constructor
  · rintro ⟨x,y,h⟩
    rw [rel_map] at h
    obtain ⟨s,hs⟩ := not_forall.mp h
    obtain ⟨he, hn⟩ := Classical.not_imp.mp hs
    exact ⟨s, ⟨x,y,hn⟩, he⟩
  · rintro ⟨s,⟨x,y,h⟩,rfl⟩
    exact ⟨x,y, fun h' => h (h' s rfl)⟩

theorem subsingleton_of_supp {L : Layout S X} (h : L.supp = ∅) : Subsingleton X :=
  ⟨fun x y => L.separate fun _ => L.rel_of_notMem (by simp [h]) x y⟩

theorem injOn_rel : Set.InjOn L.rel L.supp := by
  classical
  rintro s ⟨x,y,h⟩ t - e
  by_contra hne
  obtain ⟨z,hz⟩ := L.glue x fun i => if i = s then x else y
  have hs : L.rel s z x := by simpa using hz s
  have ht : L.rel s z y := by rw [e]; simpa [Ne.symm hne] using hz t
  exact h (L.trans (L.symm hs) ht)

theorem finite_supp [Finite X] : L.supp.Finite :=
  Set.finite_univ.of_injOn (fun _ _ => Set.mem_univ _) L.injOn_rel

@[simp] theorem map_id : L.map id = L := by
  apply Layout.ext; intro s x y
  simp

theorem map_comp (f : S → S') (g : S' → S'') : L.map (g ∘ f) = (L.map f).map g := by
  apply Layout.ext; intro s x y
  constructor
  · intro h t ht u hu
    exact h u ((congrArg g hu).trans ht)
  · intro h u hu
    exact h (f u) hu u rfl

@[simp]
theorem map_atom (s : S) (X : Type) (f : S → S') :
    (atom s X).map f = atom (f s) X := by
  apply Layout.ext; intro t x y
  constructor
  · exact fun h e => h s e.symm rfl
  · intro h u e e'
    exact h (e.symm.trans (congrArg f e'))

@[simp]
theorem map_prod (f : S → S') :
    (L.prod M).map f = (L.map f).prod (M.map f) := by
  apply Layout.ext; intro s x y
  exact ⟨fun h => ⟨fun t e => (h t e).1, fun t e => (h t e).2⟩,
    fun h t e => ⟨h.1 t e, h.2 t e⟩⟩

@[simp]
theorem map_pi (f : S → S') :
    (pi D).map f = pi (fun i => (D i).map f) := by
  apply Layout.ext; intro s x y
  exact ⟨fun h i t e => h t e i, fun h t e i => h i t e⟩

@[simp]
theorem map_comap (f : S → S') (e : Y ≃ X) :
    (L.comap e).map f = (L.map f).comap e := by
  apply Layout.ext; intros; exact Iff.rfl

theorem map_congr {f g : S → S'} (h : Set.EqOn f g L.supp) : L.map f = L.map g := by
  apply Layout.ext; intro s x y
  constructor
  · intro a t e
    by_cases ht : t ∈ L.supp
    · exact a t ((h ht).trans e)
    · exact L.rel_of_notMem ht x y
  · intro a t e
    by_cases ht : t ∈ L.supp
    · exact a t ((h ht).symm.trans e)
    · exact L.rel_of_notMem ht x y

theorem rel_map_of_injective (f : S → S') (hf : Function.Injective f) (s : S) (x y : X) :
    (L.map f).rel (f s) x y ↔ L.rel s x y :=
  ⟨fun h => h s rfl, fun h _ e => (hf e).symm ▸ h⟩

theorem local_id : L.Local L id := fun _ _ _ => id

theorem local_const (y : Y) : L.Local M (fun _ => y) := fun s _ _ _ => M.refl s y

theorem local_fst : (L.prod M).Local L Prod.fst := fun _ _ _ h => h.1

theorem local_snd : (L.prod M).Local M Prod.snd := fun _ _ _ h => h.2

theorem local_eval (i : I) : (pi D).Local (D i) (fun x => x i) := fun _ _ _ h => h i

theorem local_comap (e : Y ≃ X) : (L.comap e).Local L e := fun _ _ _ => id

theorem local_comap_symm (e : Y ≃ X) : L.Local (L.comap e) e.symm := by
  intro s x y h
  simpa

theorem local_atom_iff (s : S) (f : X → Y) : L.Local (atom s Y) f ↔ L.At s f := by
  constructor
  · exact fun h x y e => h s e rfl
  · rintro h _ _ _ e rfl
    exact h _ _ e

theorem at_atom (s : S) (f : X → Y) : (atom s X).At s f :=
  fun _ _ e => congrArg f (e rfl)

section
variable {L M N D}

theorem At.local_atom {s : S} {f : X → Y} (h : L.At s f) : L.Local (atom s Y) f :=
  (L.local_atom_iff s f).mpr h

theorem Local.comp {g : Y → Z} {f : X → Y} (hg : M.Local N g) (hf : L.Local M f) :
    L.Local N (fun x => g (f x)) :=
  fun s _ _ e => hg s (hf s e)

theorem At.pull {s : S} {g : Y → K} {f : X → Y} (hg : M.At s g) (hf : L.Local M f) :
    L.At s (fun x => g (f x)) :=
  fun _ _ e => hg _ _ (hf s e)

theorem At.then_apply {s : S} {f : X → Y} (hf : L.At s f) (g : Y → Z) :
    L.At s (fun x => g (f x)) := fun _ _ e => congrArg g (hf _ _ e)

theorem Local.prod {f : X → Y} {g : X → Z} (hf : L.Local M f) (hg : L.Local N g) :
    L.Local (M.prod N) (fun x => (f x, g x)) :=
  fun s _ _ e => ⟨hf s e, hg s e⟩

theorem local_pi {f : X → ∀ i, A i} (h : ∀ i, L.Local (D i) (fun x => f x i)) :
    L.Local (pi D) f :=
  fun s _ _ e i => h i s e

theorem Local.map {f : X → Y} (h : L.Local M f) (g : S → S') :
    (L.map g).Local (M.map g) f := fun _ _ _ e s es => h s (e s es)

theorem At.map {s : S} {f : X → K} (h : L.At s f) (g : S → S') :
    (L.map g).At (g s) f := fun _ _ e => h _ _ (e s rfl)

theorem Local.rel_iff {f : X → Y} (h : L.Local M f) (hf : Function.Injective f)
    (s : S) (x y : X) :
    M.rel s (f x) (f y) ↔ L.rel s x y := by
  refine ⟨?_, fun e => h s e⟩
  intro e
  classical
  obtain ⟨z,hz⟩ := L.glue x fun t => if t = s then x else y
  have hs : L.rel s z x := by simpa using hz s
  have he : f z = f y := by
    apply M.separate
    intro t
    by_cases et : t = s
    · subst t
      exact M.trans (h s hs) e
    · apply h t
      simpa [et] using hz t
  rw [← hf he]
  exact L.symm hs

theorem Local.symm {e : X ≃ Y} (h : L.Local M e) : M.Local L e.symm := by
  intro s x y he
  simpa [← h.rel_iff e.injective]

theorem local_equiv_iff (e : X ≃ Y) : L.Local M e ↔ L = M.comap e := by
  constructor
  · intro h
    apply Layout.ext; intro s x y
    exact (h.rel_iff e.injective s x y).symm
  · rintro rfl
    exact M.local_comap e

end

def setoid (s : S) : Setoid X := ⟨_, L.equivalence s⟩

abbrev Leg (s : S) := Quotient (L.setoid s)

def coord (s : S) (x : X) : L.Leg s := Quotient.mk _ x

@[simp]
theorem coord_eq_iff (s : S) (x y : X) : L.coord s x = L.coord s y ↔ L.rel s x y :=
  ⟨Quotient.exact, @Quotient.sound _ (L.setoid s) x y⟩

theorem coord_surjective (s : S) : Function.Surjective (L.coord s) :=
  Quotient.mk_surjective

theorem at_coord (s : S) : L.At s (L.coord s) := fun x y => (L.coord_eq_iff s x y).mpr

variable {L} in
def At.lift {s : S} {f : X → K} (h : L.At s f) : L.Leg s → K :=
  Quotient.lift f h

variable {L} in
@[simp]
theorem At.lift_coord {s : S} {f : X → K} (h : L.At s f) (x : X) :
    h.lift (L.coord s x) = f x := rfl

theorem coord_out (s : S) (x : L.Leg s) : L.coord s x.out = x :=
  Quotient.out_eq _

instance [Nonempty X] (s : S) : Nonempty (L.Leg s) :=
  ⟨L.coord s (Classical.arbitrary X)⟩

def legEquiv [Nonempty X] : X ≃ ∀ s, L.Leg s :=
  Equiv.ofBijective (fun x s => L.coord s x) (by
    constructor
    · intro x y e
      exact L.separate fun s => (L.coord_eq_iff s x y).mp (congrFun e s)
    · intro f
      obtain ⟨x,hx⟩ := L.glue (Classical.arbitrary X) fun s => (f s).out
      exact ⟨x, funext fun s =>
        ((L.coord_eq_iff s ..).mpr (hx s)).trans (L.coord_out s _)⟩)

@[simp] theorem legEquiv_apply [Nonempty X] (x : X) (s : S) :
    L.legEquiv x s = L.coord s x := rfl

def legEquivOn [Nonempty X] (B : Set S) (hB : L.supp ⊆ B) :
    X ≃ ∀ s : B, L.Leg s :=
  Equiv.ofBijective (fun x s => L.coord s x) (by
    classical
    constructor
    · intro x y e
      apply L.separate
      intro s
      by_cases hs : s ∈ L.supp
      · exact (L.coord_eq_iff s x y).mp (congrFun e ⟨s,hB hs⟩)
      · exact L.rel_of_notMem hs x y
    · intro f
      let g (s : S) : L.Leg s := if hs : s ∈ B then f ⟨s,hs⟩ else Classical.arbitrary _
      obtain ⟨x,e⟩ := L.legEquiv.surjective g
      exact ⟨x, funext fun s => by simpa [g, s.property] using congrFun e s.val⟩)

@[simp] theorem legEquivOn_apply [Nonempty X] (B : Set S) (hB : L.supp ⊆ B)
    (x : X) (s : B) :
    L.legEquivOn B hB x s = L.coord s x := rfl

theorem local_legEquiv [Nonempty X] :
    L.Local (pi fun s => atom s (L.Leg s)) L.legEquiv :=
  local_pi (fun s => (L.at_coord s).local_atom)

theorem local_legEquivOn [Nonempty X] (B : Set S) (hB : L.supp ⊆ B) :
    L.Local (pi fun s : B => atom (s:S) (L.Leg s)) (L.legEquivOn B hB) :=
  local_pi (fun s => (L.at_coord s).local_atom)

end OAI.NumberTheory.Transcendence.Tensor.Layout
end
end

-- OAI.NumberTheory.Transcendence.Tensor.Price
section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor

abbrev Plane := EuclideanSpace ℝ (Fin 2)

variable {S X : Type}

def bits (X : Type) : ℝ := Real.logb 2 (Nat.card X)

def perim3 [Dist S] (a b c : S) := (dist a b + dist b c + dist c a)/2

structure Wires (S : Type) where
  E : Type
  [finE : Fintype E]
  src : E → S
  dst : E → S
  alphabet : E → Type
  [finA : ∀ i, Fintype (alphabet i)]
  [nonempty : ∀ i, Nonempty (alphabet i)]

instance cabLaunchInst0656x1 : (fun {t : Sort _} (_ : t) => t) (@Wires.finE) := @Wires.finE
instance cabLaunchInst0656x2 : (fun {t : Sort _} (_ : t) => t) (@Wires.finA) := @Wires.finA
instance cabLaunchInst0656x3 : (fun {t : Sort _} (_ : t) => t) (@Wires.nonempty) := @Wires.nonempty

namespace Wires

variable (W : Wires S)

abbrev Index := ∀ i, W.alphabet i × W.alphabet i

def layout : Layout S W.Index :=
  Layout.pi fun i => Layout.wire (W.src i) (W.dst i) (W.alphabet i)

def tensor (K : Type) [CommSemiring K] : W.Index → K :=
  tpi fun i => wire (W.alphabet i) K

def cost [Dist S] : ℝ :=
  ∑ i, dist (W.src i) (W.dst i) * bits (W.alphabet i)

end Wires

variable [Dist S]

def Supply (L : Layout S X) (T : X → ℂ) (p : ℝ) : Prop :=
  ∃ W : Wires S, W.cost ≤ p ∧ W.layout.Res (W.tensor ℂ) L T

def ShortSupply (L : Layout S X) (T : X → ℂ) (p r : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (U : I → X → ℂ),
    (Fintype.card I : ℝ) ≤ (2 : ℝ)^r ∧ (∀ i, Supply L (U i) p) ∧ T = ∑ i, U i

def TP (L : Layout S X) (T : X → ℂ) (p : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
    ShortSupply (L.pow n) (tpow T n) ((p + ε) * n) (ε * n)

structure Width (A : Set S) (w : ℝ) : Prop where
  nonneg : 0 ≤ w
  tp {I : Type} [Finite I] (f : I → S) (hf : ∀ i, f i ∈ A)
    (X : Type) [Finite X] :
    TP (Layout.shared f X) (shared I X ℂ) (w * bits X)

end OAI.NumberTheory.Transcendence.Tensor
end
end

-- OAI.NumberTheory.RankCircuits.Analytic.ExpAvg
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.GScan

open Real Set MeasureTheory Filter

def avg (f : ℝ → ℝ) :=
  ∫ x in Ioi (0 : ℝ), exp (-x) * f x

lemma avg_log :
    avg (fun x ↦ x * log x) = 1 - eulerMascheroniConstant := by
  have hg : Complex.Gamma =ᶠ[nhds ((1:ℕ)+1 : ℂ)] Complex.GammaIntegral := by
    filter_upwards [Complex.continuous_re.continuousAt.eventually (Ioi_mem_nhds
      (show 0 < ((1:ℕ)+1 : ℂ).re by norm_num))] using fun _ ↦ Complex.Gamma_eq_integral
  have h := hg.deriv_eq
  rw [Complex.deriv_Gamma_nat, (Complex.hasDerivAt_GammaIntegral
    (show 0 < ((1:ℕ)+1 : ℂ).re by norm_num)).deriv] at h
  norm_num at h
  rw [← Complex.ofReal_inj, avg, Complex.ofReal_sub, Complex.ofReal_one,
    ← integral_complex_ofReal]
  rw [sub_eq_neg_add, h]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  push_cast
  ring

structure Mean (f : ℝ → ℝ) (r : ℝ) : Prop where
  int : IntegrableOn (fun x ↦ exp (-x) * f x) (Ioi 0)
  eq : avg f = r

variable {f g : ℝ → ℝ} {r s : ℝ}

lemma Mean.of_ne_zero (h : avg f = r) (hne : r ≠ 0) : Mean f r :=
  ⟨by by_contra hh; exact hne (h.symm.trans (integral_undef hh)),h⟩

lemma Mean.add (hf : Mean f r) (hg : Mean g s) :
    Mean (fun x ↦ f x + g x) (r+s) := by
  constructor
  · simp_rw [mul_add]
    exact hf.int.add hg.int
  rw [← hf.eq, ← hg.eq, avg, avg, avg, ← integral_add hf.int hg.int]
  simp_rw [mul_add]

lemma Mean.mul (c : ℝ) (hf : Mean f r) :
    Mean (fun x ↦ c * f x) (c*r) := by
  constructor
  · simp_rw [mul_left_comm (exp _) c]
    exact hf.int.const_mul c
  rw [← hf.eq, avg, avg, ← integral_const_mul]
  simp_rw [mul_left_comm (exp _) c]

lemma mean_pow (n : ℕ) : Mean (fun x ↦ x^n) n.factorial := by
  refine Mean.of_ne_zero ?_ (by positivity)
  rw [avg, ← Gamma_nat_eq_factorial, Gamma_eq_integral (by positivity), add_sub_cancel_right]
  simp_rw [Real.rpow_natCast]

lemma mean_const (c : ℝ) : Mean (fun _ ↦ c) c := by
  simpa using (mean_pow 0).mul c

lemma mean_id : Mean (fun x ↦ x) 1 := by simpa using mean_pow 1

lemma mean_sq : Mean (fun x ↦ x^2) 2 := by simpa using mean_pow 2

lemma mean_moment (a b c d : ℝ) :
    Mean (fun x ↦ a + b*x + c*x^2 + d*(x*log x))
      (a + b + c*2 + d*(1 - eulerMascheroniConstant)) := by
  simpa only [mul_one] using ((((mean_const a).add (mean_id.mul b)).add (mean_sq.mul c)).add
    ((Mean.of_ne_zero avg_log (by (first | nlinarith [eulerMascheroniConstant_lt_two_thirds] | (field_simp; nlinarith [eulerMascheroniConstant_lt_two_thirds]) | grind))).mul d))

lemma mean_gauge {a : ℝ} (ha : 0 < a) (hf : Config.Gauge f) :
    Mean (fun x ↦ f (a⁻¹ * x)) (Config.expAvg a f) := by
  constructor
  · obtain ⟨hc,C,hC⟩ := hf
    have hm := ((mean_const 1).add (mean_id.mul a⁻¹)).mul C
    refine Integrable.mono' hm.int (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ ?_)
    · exact (by fun_prop : ContinuousOn (fun x ↦ exp (-x)) _).mul
        (hc.comp' (by fun_prop) (fun x hx ↦ show 0 ≤ a⁻¹ * x by (first | nlinarith [mem_Ioi.mp hx] | (field_simp; nlinarith [mem_Ioi.mp hx]) | grind)))
    rw [norm_mul, Real.norm_of_nonneg (exp_pos _).le]
    gcongr
    exact hC _ (by (first | nlinarith [mem_Ioi.mp hx] | (field_simp; nlinarith [mem_Ioi.mp hx]) | grind))
  · have h := integral_comp_mul_left_Ioi (fun x ↦ exp (-x) * f (a⁻¹ * x)) 0 ha
    simp_rw [mul_zero, smul_eq_mul, inv_mul_cancel_left₀ ha.ne'] at h
    rw [eq_inv_mul_iff_mul_eq₀ ha.ne'] at h
    rw [avg, ← h, ← integral_const_mul, Config.expAvg]
    simp_rw [neg_mul, mul_assoc]

lemma Mean.le (hf : Mean f r) (hg : Mean g s) (h : ∀ x, 0 < x → f x ≤ g x) : r ≤ s := by
  rw [← hf.eq, ← hg.eq]
  exact setIntegral_mono_on hf.int hg.int measurableSet_Ioi fun x hx ↦
    mul_le_mul_of_nonneg_left (h x hx) (exp_pos _).le

lemma gauge_lipschitzWith {K} (hf : LipschitzWith K f) : Config.Gauge f := by
  refine ⟨hf.continuous.continuousOn, |f 0|+K, fun x hx ↦ ?_⟩
  have h := hf.dist_le_mul x 0
  rw [Real.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg hx] at h
  have tr : |f x| ≤ |f x - f 0| + |f 0| := by
    simpa using abs_add_le (f x - f 0) (f 0)
  linarith [K.coe_nonneg, mul_nonneg (abs_nonneg (f 0)) hx]

end OAI.NumberTheory.RankCircuits.GScan
end
end

-- OAI.NumberTheory.RankCircuits.DeskTheory.Push
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof

open Config Filter
open scoped Topology NumberField

variable {S : Scene} {K α β : Type} [Field K]
variable {x y z : Config S K α} {s t : ℝ}

lemma mix_site_shift {p q r : S.Site} (h : Scene.Mix t p q r) (a b : ℝ) :
    Scene.Mix t (Scene.shift a p) (Scene.shift b q) (Scene.shift ((1-t)*a+t*b) r) := by
  cases h with
  | apt A p q =>
    simp only [← Scene.Apt.site_shift]
    rw [show ((1-t) • p + t • q) + ((1-t)*a+t*b) • Scene.up _ =
      (1-t) • (p+a • Scene.up _) + t • (q+b • Scene.up _) by module]
    exact .apt ..

lemma mix_shift_same (x : Config S K α) (t a b : ℝ) :
    Mix t (shift a x) (shift b x) (shift ((1-t)*a+t*b) x) := by
  induction x using Config.induction_on with
  | zero => simpa only [map_zero] using Mix.refl _
  | add _ _ ih ih' => simpa only [map_add] using ih.add ih'
  | record p f =>
    simp only [shift_record]
    exact .record _ (mix_site_shift (.refl ..) a b)
  | mask =>
    simp only [shift_mask]
    convert Mix.mask using 2 <;> ring

lemma mix_shift (h : Mix t x y z) (a b : ℝ) :
    Mix t (shift a x) (shift b y) (shift ((1-t)*a+t*b) z) := by
  induction h with
  | refl x => exact mix_shift_same ..
  | add _ _ ih ih' => simpa only [map_add] using ih.add ih'
  | record _ h =>
    simp only [shift_record]
    exact .record _ (mix_site_shift h a b)
  | mask =>
    simp only [shift_mask]
    convert Mix.mask using 2
    ring

lemma mix_scale (x : Config S K α) (ht : t ∈ Set.Icc 0 1) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Mix t (scale a x) (scale b x) (scale ((1-t)*a+t*b) x) := by
  induction x using Config.induction_on with
  | zero => simpa only [map_zero] using Mix.refl _
  | add _ _ ih ih' => simpa only [map_add] using ih.add ih'
  | record p f =>
    simp only [scale_record]
    apply Mix.record
    obtain ⟨A,q,rfl⟩ := Scene.exists_site p
    rw [← A.site_smul ha, ← A.site_smul hb,
      ← A.site_smul (add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) ha) (mul_nonneg ht.1 hb)),
      (add_smul), mul_smul, mul_smul]
    exact .apt ..
  | mask =>
    simp only [scale_mask]
    convert Mix.mask using 2 <;> ring

def Push (x y z : Config S K α) : Prop :=
  ∀ t ∈ Set.Ioo (0:ℝ) 1, Mix t (scale (1-t)⁻¹ x) (scale t⁻¹ y) z

namespace Push

lemma mix (ht : t ∈ Set.Ioo 0 1) (h : Push (scale (1-t) x) (scale t y) z) :
    Mix t x y z := by
  have hp := ht.1
  have hq := sub_pos.mpr ht.2
  have m := h t ht
  simpa only [scale_scale (inv_pos.mpr hp).le hp.le,
    scale_scale (inv_pos.mpr hq).le hq.le, inv_mul_cancel₀ hp.ne', inv_mul_cancel₀ hq.ne',
    scale_one] using m

lemma add (h : Push x y z) {x' y' z' : Config S K α} (g : Push x' y' z') :
    Push (x+x') (y+y') (z+z') :=
  fun t ht => by simpa only [map_add] using (h t ht).add (g t ht)

private lemma mean {t : ℝ} (ht : t ∈ Set.Ioo 0 1) (u v : ℝ) :
    (1-t) * ((1-t)⁻¹ * u) + t * (t⁻¹ * v) = u + v := by
  rw [mul_inv_cancel_left₀ (sub_pos.mpr ht.2).ne', mul_inv_cancel_left₀ ht.1.ne']

lemma along (x : Config S K α) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    Push (scale s x) (scale t x) (scale (s+t) x) := by
  intro r hr
  have hp := (inv_pos.mpr hr.1).le
  have hq := (inv_pos.mpr (sub_pos.mpr hr.2)).le
  rw [scale_scale hq hs, scale_scale hp ht, ← mean hr s t]
  exact mix_scale _ ⟨hr.1.le,hr.2.le⟩ (mul_nonneg hq hs) (mul_nonneg hp ht)

lemma stationary (x : Config S K α) : Push x (scale 0 x) x := by
  simpa using along x zero_le_one le_rfl

lemma zero : Push (0 : Config S K α) 0 0 := by
  simpa using stationary (0 : Config S K α)

lemma pull (h : Push x y z) (f : β → α) : Push (pull f x) (pull f y) (pull f z) :=
  fun r hr => by simpa only [pull_scale] using (h r hr).pull f

lemma prod (h : Push x y z) {x' y' z' : Config S K β} (g : Push x' y' z') :
    Push (x.prod x') (y.prod y') (z.prod z') :=
  (h.pull _).add (g.pull _)

lemma shift (h : Push x y z) (s t : ℝ) :
    Push (shift s x) (shift t y) (shift (s+t) z) := by
  intro r hr
  rw [scale_shift, scale_shift, ← mean hr s t]
  exact mix_shift (h r hr) ..

lemma shift_left (h : Push x y z) (s : ℝ) : Push (Config.shift s x) y (Config.shift s z) := by
  simpa using h.shift s 0

lemma core (f : α → β) (s t : ℝ) :
    Push (record (K := K) (S.core s) f) (record (S.core t) f) (record (S.core (s+t)) f) := by
  intro r hr
  rw [scale_record, scale_record, Scene.smul_core (inv_pos.mpr (sub_pos.mpr hr.2)).le,
    Scene.smul_core (inv_pos.mpr hr.1).le, ← mean hr s t]
  exact .record _ (.core ..)

lemma mask (b : Band) (f : α → 𝓞 K) (s t u v : ℝ) :
    Push (mask (S := S) b f s t) (mask b f u v) (mask b f (s+u) (t+v)) := by
  intro r hr
  rw [scale_mask, scale_mask, ← mean hr s u, ← mean hr t v]
  exact .mask

end Push

variable [Finite α] [Nonempty α]

lemma fees_add (f : Fees K) (x y : Config S K α) : f.total (x+y) = f.total x + f.total y := by
  simp [Fees.total]

lemma fees_scale (f : Fees K) (x : Config S K α) (t : ℝ) : f.total (scale t x) = f.total x := by
  simp [Fees.total,Config.scale]

lemma fees_nonneg (f : Fees K) (x : Config S K α) : 0 ≤ f.total x := by
  apply Multiset.sum_nonneg
  intro r hr
  obtain ⟨_,_,rfl⟩ := Multiset.mem_map.mp hr
  exact f.nonneg ..

lemma mix_fees (f : Fees K) (h : Mix t x y z) :
    f.total x = f.total y ∧ f.total x = f.total z := by
  induction h with
  | refl => exact ⟨rfl,rfl⟩
  | add _ _ a b =>
    simp only [fees_add]
    exact ⟨congrArg₂ _ a.1 b.1,congrArg₂ _ a.2 b.2⟩
  | record => exact ⟨rfl,rfl⟩
  | mask => simp [Fees.total,mask]

lemma Push.fees (h : Push x y z) (f : Fees K) :
    f.total x = f.total y ∧ f.total x = f.total z := by
  simpa only [fees_scale] using mix_fees f (h (1/2) ⟨by norm_num, by norm_num⟩)

variable [NumberField K] (C : Costs S K)

lemma cost_upper (v : Flavor K) (hx : x.Valid) :
    C.cost v x ≤ C.cost .cold x + C.fees.total x := by
  have h := le_add_of_nonneg_right (a := C.cost .cold x) (fees_nonneg C.fees x)
  cases v with
  | cold => exact h
  | fin v => exact (C.fin_le hx v).trans h
  | arch σ => exact C.arch_le hx σ

lemma cost_lower (v : Flavor K) (hx : x.Valid) :
    C.cost .cold x ≤ C.cost v x + Fintype.card (Arch K) * C.fees.total x := by
  let f (σ : Arch K) := C.cost (.arch σ) x - C.cost .cold x
  have nn := fees_nonneg C.fees x
  have h (σ) : f σ ≤ C.fees.total x := sub_le_iff_le_add'.mpr (C.arch_le hx σ)
  cases v with
  | cold => exact le_add_of_nonneg_right (by positivity)
  | fin v =>
    have p : C.cost .cold x - C.cost (.fin v) x ≤ ∑ σ, f σ := by simpa [f] using C.pf hx {v}
    refine sub_le_iff_le_add'.mp (p.trans ?_)
    simpa using (Finset.sum_le_sum (s := Finset.univ) (fun σ _ => h σ))
  | arch σ =>
    have p : 0 ≤ ∑ i, f i := by simpa [f] using C.pf hx ∅
    have e := Finset.single_le_sum (f := fun i => C.fees.total x - f i)
      (fun i _ => sub_nonneg.mpr (h i)) (Finset.mem_univ σ)
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at e
    unfold f at e p
    linarith only [p,e,nn]

private lemma cost_ramp (v : Flavor K) (hx : x.Valid)
    (ht : 0 < t) (hh : t < 1/2) :
    (1-t) * C.cost v (scale (1-t)⁻¹ x) ≤
      (1-2*t) * C.cost v x + t * C.cost v (scale 2 x) := by
  have hp : 0 < 1-t := by linarith only [hh]
  have hq : t/(1-t) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨(div_pos ht hp).le, (div_le_one hp).mpr (by linarith only [hh])⟩
  have two : (0:ℝ) ≤ 2 := by norm_num
  have m := mix_scale x hq zero_le_one two
  rw [scale_one,
    show (1 - t/(1-t))*1+t/(1-t)*2 = (1-t)⁻¹ by field_simp; ring] at m
  refine (mul_le_mul_of_nonneg_left (C.convex v hx (hx.scale two) hq m) hp.le).trans_eq ?_
  field_simp
  ring

lemma cost_push (v : Flavor K) (hx : x.Valid) (hy : y.Valid)
    (h : Push x y z) :
    C.cost v z ≤ C.cost v x + C.cost .cold y := by
  let f (t : ℝ) :=
    ((1-2*t) * C.cost v x + t * C.cost v (scale 2 x)) +
    (C.cost .cold y + t * C.fees.total y)
  have cont : Continuous f := by unfold f; fun_prop
  have tends : Tendsto f (𝓝[>] 0) (𝓝 (C.cost v x + C.cost .cold y)) := by
    rw [← show f 0 = C.cost v x + C.cost .cold y by simp [f]]
    exact (cont.tendsto 0).mono_left nhdsWithin_le_nhds
  apply ge_of_tendsto tends
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1/2 by norm_num)] with t ht
  have hp : t < 1 := ht.2.trans (by norm_num)
  have hq := (inv_pos.mpr ht.1).le
  have xi := hx.scale (inv_pos.mpr (sub_pos.mpr hp)).le
  have yi := hy.scale hq
  refine (C.convex v xi yi ⟨ht.1.le,hp.le⟩ (h t ⟨ht.1,hp⟩)).trans ?_
  refine add_le_add (cost_ramp C v hx ht.1 ht.2) ?_
  refine (mul_le_mul_of_nonneg_left (cost_upper C v yi) ht.1.le).trans_eq ?_
  rw [C.scale hy hq, fees_scale, mul_add, mul_inv_cancel_left₀ ht.1.ne']

omit [Finite α] [Nonempty α] [NumberField K] in
lemma good_collapse (T : Config S K α) : (scale 0 T).Good := by
  induction T using Config.induction_on <;> simp [*]

lemma cost_collapse (hx : x.Valid) {f : α → β} (hh : x.Holds 0 f)
    (T : Config S K β) :
    C.cost .cold (x + pull f (scale 0 T)) = C.cost .cold x := by
  induction T using Config.induction_on generalizing x with
  | zero => simp
  | add u g ih ik =>
    rw [map_add, map_add, ← add_assoc]
    exact (ik (hx.add ((good_pull _).mpr (good_collapse u))) hh.add).trans (ih hx hh)
  | record p g =>
    rw [scale_record, Scene.zero_smul_site, pull_record]
    exact C.free _ hx (hh.comp g)
  | mask b g =>
    rw [scale_mask, zero_mul, zero_mul, pull_mask, C.mask_zero .cold hx]
    exact C.free _ hx (hh.comp g)

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end

-- OAI.NumberTheory.RankCircuits.DeskTheory.Recover
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof

open Config

variable {S : Scene} {K Ω Ω' α β : Type} [Field K]
variable {x y z : Config S K Ω} {p : S.Site} {f : Ω → α}

inductive Amend : Config S K Ω → Config S K Ω → Prop where
  | chord {x : Config S K Ω} {p q m : S.Site} {A : Type} {g : Ω → A} {t : ℝ}
      (ht : t ∈ Set.Icc 0 1) (hm : Scene.Mix t p q m)
      (hp : x.Holds p g) (hq : x.Holds q g) :
      Amend x (x + record m g)
  | refl (x : Config S K Ω) : Amend x x
  | trans {x y z : Config S K Ω} : Amend x y → Amend y z → Amend x z

namespace Amend

lemma add_right (h : Amend x y) (z : Config S K Ω) : Amend (x+z) (y+z) := by
  induction h with
  | chord ht hm hp hq =>
    rw [add_right_comm _ _ z]
    exact chord ht hm hp.add hq.add
  | refl => exact refl _
  | trans _ _ a b => exact a.trans b

lemma extra (h : Amend x y) : ∃ z : Config S K Ω, z.Good ∧ y = x + z := by
  induction h with
  | chord => exact ⟨_,good_record,rfl⟩
  | refl => exact ⟨_,good_zero,(add_zero _).symm⟩
  | trans _ _ a b =>
    obtain ⟨_,h,rfl⟩ := a
    obtain ⟨_,k,rfl⟩ := b
    exact ⟨_,h.add k,add_assoc ..⟩

lemma join (h : Amend x y) (k : Amend x z) : ∃ w, Amend y w ∧ Amend z w := by
  obtain ⟨u,_,rfl⟩ := h.extra
  obtain ⟨v,_,rfl⟩ := k.extra
  exact ⟨_,k.add_right u,(add_right_comm x u v) ▸ h.add_right v⟩

lemma pull (h : Amend x y) (a : Ω' → Ω) : Amend (pull a x) (pull a y) := by
  induction h with
  | chord ht hm hp hq =>
    rw [map_add,pull_record]
    exact chord ht hm (hp.pull _) (hq.pull _)
  | refl => exact refl _
  | trans _ _ i j => exact i.trans j

lemma shift (h : Amend x y) (d : ℝ) : Amend (shift d x) (shift d y) := by
  induction h with
  | chord ht hm hp hq =>
    rw [map_add,shift_record]
    exact chord ht (by simpa [← add_mul] using mix_site_shift hm d d) (hp.shift d) (hq.shift d)
  | refl => exact refl _
  | trans _ _ i j => exact i.trans j

end Amend

structure ChordCompatible (P : Config S K Ω → Prop) (c : Config S K Ω → ℝ) : Prop where
  valid {x y : Config S K Ω} : P x → y.Good → P (x+y)
  mono {x y : Config S K Ω} : P x → y.Good → c x ≤ c (x+y)
  free {x : Config S K Ω} {p : S.Site} {A : Type} {g : Ω → A} :
    P x → x.Holds p g → c (x + record p g) = c x
  convex {x y z : Config S K Ω} {t : ℝ} :
    P x → P y → P z → t ∈ Set.Icc 0 1 → Mix t x y z → c z ≤ (1-t)*c x + t*c y

namespace ChordCompatible

variable {P : Config S K Ω → Prop} {c : Config S K Ω → ℝ}

lemma config [NumberField K] [Finite Ω] [Nonempty Ω] (C : Costs S K) (v : Flavor K) :
    ChordCompatible (@Valid S K Ω _) (C.cost v) :=
  ⟨.add,C.mono v,fun a h => C.free v a h,fun a b _ => C.convex v a b⟩

lemma step (a : ChordCompatible P c) (hx : P x) (h : Amend x y) : P y := by
  obtain ⟨_,k,rfl⟩ := h.extra
  exact a.valid hx k

lemma amend (a : ChordCompatible P c) (hx : P x) (h : Amend x y) :
    c x = c y := by
  induction h with
  | @chord x p q m A g t ht hm hp hq =>
    refine le_antisymm (a.mono hx good_record) ?_
    have k := a.convex (a.valid hx good_record) (a.valid hx good_record)
      (a.valid hx good_record) ht ((Mix.refl x).add (.record g hm))
    rwa [a.free hx hp, a.free hx hq, ← add_mul, sub_add_cancel, one_mul] at k
  | refl => rfl
  | trans h _ i j => exact (i hx).trans (j (a.step hx h))

end ChordCompatible

def Match (x y : Config S K Ω) : Prop := ∃ z, Amend x z ∧ Amend y z

namespace Match

lemma refl (x : Config S K Ω) : Match x x := ⟨_,.refl _,.refl _⟩
lemma symm (h : Match x y) : Match y x := h.imp fun _ => And.symm

lemma trans (h : Match x y) (k : Match y z) : Match x z := by
  obtain ⟨_,a,b⟩ := h
  obtain ⟨_,c,d⟩ := k
  obtain ⟨_,i,j⟩ := b.join c
  exact ⟨_,a.trans i,d.trans j⟩

lemma add_right (h : Match x y) (z : Config S K Ω) : Match (x+z) (y+z) := by
  obtain ⟨_,a,b⟩ := h
  exact ⟨_,a.add_right z,b.add_right z⟩

lemma add_left (h : Match x y) (z : Config S K Ω) : Match (z+x) (z+y) := by
  simpa [add_comm _ z] using h.add_right z

lemma add (h : Match x y) {x' y' : Config S K Ω} (k : Match x' y') :
    Match (x+x') (y+y') :=
  (h.add_right x').trans (k.add_left y)

lemma pull (h : Match x y) (a : Ω' → Ω) : Match (pull a x) (pull a y) := by
  obtain ⟨_,i,j⟩ := h
  exact ⟨_,i.pull a,j.pull a⟩

lemma shift (h : Match x y) (d : ℝ) : Match (shift d x) (shift d y) := by
  obtain ⟨_,i,j⟩ := h
  exact ⟨_,i.shift d,j.shift d⟩

lemma prod (h : Match x y) {u v : Config S K Ω'} (k : Match u v) :
    Match (x.prod u) (y.prod v) :=
  (h.pull _).add (k.pull _)

lemma eq_of (h : Match x y) {P : Config S K Ω → Prop} {c : Config S K Ω → ℝ}
    (a : ChordCompatible P c) (hx : P x) (hy : P y) :
    c x = c y := by
  obtain ⟨_,i,j⟩ := h
  exact (a.amend hx i).trans (a.amend hy j).symm

lemma cost [NumberField K] [Finite Ω] [Nonempty Ω] (h : Match x y)
    (C : Costs S K) (v : Flavor K) (hx : x.Valid) (hy : y.Valid) :
    C.cost v x = C.cost v y :=
  h.eq_of (.config C v) hx hy
end Match

def RD (x : Config S K Ω) (p : S.Site) (f : Ω → α) : Prop :=
  Match x (x + record p f)

namespace RD

lemma cert (h : RD x p f) : Match x (x + record p f) := h

lemma holds (h : x.Holds p f) : RD x p f :=
  ⟨_,.chord (t := 0) ⟨le_rfl,zero_le_one⟩ (.refl ..) h h,.refl _⟩

lemma record_self : RD (record (K := K) p f) p f := holds holds_record

lemma change_base (h : RD x p f) (k : Match x y) : RD y p f :=
  k.symm.trans (h.cert.trans (k.add_right _))

lemma mono (h : RD x p f) {g : Ω → β}
    (a : ∀ ⦃i j⦄, f i = f j → g i = g j) : RD x p g :=
  (holds (holds_record.add_left.mono a)).change_base h.cert.symm

lemma comp (h : RD x p f) (g : α → β) : RD x p (g ∘ f) :=
  h.mono fun _ _ => congrArg g

lemma add (h : RD x p f) : RD (x+y) p f := by
  unfold RD
  rw [add_right_comm]
  exact h.cert.add_right _

lemma add_left (h : RD y p f) : RD (x+y) p f :=
  (add_comm) y x ▸ h.add

lemma cert_two (h : RD x p f) {g : Ω → β} {q} (k : RD x q g) :
    Match x (x + record p f + record q g) :=
  h.cert.trans k.add.cert

lemma pair (h : RD x p f) {g : Ω → β} (k : RD x p g) :
    RD x p (fun i => (f i,g i)) :=
  change_base
    (holds (fun i j a => Prod.ext
      (show f i = f j from holds_record.add_left.add a)
      (show g i = g j from holds_record.add_left a)))
    (h.cert_two k).symm

lemma pull (h : RD x p f) (g : Ω' → Ω) : RD (pull g x) p (f ∘ g) := by
  simpa [RD] using h.cert.pull g

lemma shift (h : RD x p f) (d : ℝ) :
    RD (shift d x) (Scene.shift d p) f := by
  simpa [RD] using h.cert.shift d

lemma chord {t : ℝ} {q m} (ht : t ∈ Set.Icc 0 1) (hm : Scene.Mix t p q m)
    (hp : RD x p f) (hq : RD x q f) :
    RD x m f :=
  change_base
    ⟨_,.chord ht hm holds_record.add_left.add holds_record.add_left,.refl _⟩
    (hp.cert_two hq).symm

lemma between {a b d : ℝ} (ha : RD x (S.core a) f) (hb : RD x (S.core b) f)
    (hl : a ≤ d) (hr : d ≤ b) :
    RD x (S.core d) f := by
  rcases (hl.trans hr).eq_or_lt with e|h
  · rw [← le_antisymm hl (hr.trans e.ge)]
    exact ha
  have hp := sub_pos.mpr h
  have ht : (d-a)/(b-a) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hl) hp.le, (div_le_one hp).mpr (sub_le_sub_right hr _)⟩
  rw [show d = (1-(d-a)/(b-a))*a+(d-a)/(b-a)*b by field_simp; ring]
  exact chord ht (.core ..) ha hb

lemma separated [Finite Ω]
    (h : ∀ i j, f i ≠ f j →
      ∃ (B : Type) (g : Ω → B), RD x p g ∧ g i ≠ g j) :
    RD x p f := by
  classical
  have key (s : Finset (Ω × Ω)) :
      ∃ (B : Type) (g : Ω → B), RD x p g ∧
        ∀ i j, (i,j) ∈ s → g i = g j → f i = f j := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨Unit,fun _ => (),holds (fun _ _ _ => rfl), by simp⟩
    | @insert k s _ ih =>
      obtain ⟨i,j⟩ := k
      obtain ⟨_,g,hg,d⟩ := ih
      by_cases a : f i = f j
      · refine ⟨_,g,hg,?_⟩
        simp only [Finset.mem_insert,Prod.mk.injEq]
        rintro r t (⟨rfl,rfl⟩|h')
        · exact fun _ => a
        · exact d r t h'
      · obtain ⟨_,b,hb,c⟩ := h i j a
        refine ⟨_,_,hg.pair hb,?_⟩
        simp only [Finset.mem_insert,Prod.mk.injEq]
        rintro r t (⟨rfl,rfl⟩|h') e
        · exact (c e.2).elim
        · exact d r t h' e.1
  let := Fintype.ofFinite Ω
  obtain ⟨_,_,hg,d⟩ := key Finset.univ
  exact hg.mono fun i j => d i j (Finset.mem_univ _)

end RD

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end

-- OAI.NumberTheory.RankCircuits.DeskTheory.Shot
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof

open Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

structure Shot (C : Costs S K) (Ω : Type) where
  cfg : Config S K Ω
  q : ℝ

theorem Shot.ext {x y : Shot C Ω} (hc : x.cfg = y.cfg) (hq : x.q = y.q) : x = y := by
  cases x
  cases y
  simp_all

namespace Shot

variable {x y z : Shot C Ω} {s t : ℝ}

instance : Zero (Shot C Ω) := ⟨⟨0,0⟩⟩
instance : Add (Shot C Ω) := ⟨fun x y => ⟨x.cfg+y.cfg,x.q+y.q⟩⟩

@[simp] lemma cfg_zero : (0 : Shot C Ω).cfg = 0 := rfl
@[simp] lemma q_zero : (0 : Shot C Ω).q = 0 := rfl
@[simp] lemma cfg_add : (x+y).cfg = x.cfg + y.cfg := rfl
@[simp] lemma q_add : (x+y).q = x.q + y.q := rfl

instance : AddCommMonoid (Shot C Ω) := {
  zero_add _ := by apply Shot.ext <;> simp
  nsmul := nsmulRec, add_assoc _ _ _ := by apply Shot.ext <;> simp [add_assoc]
, add_zero _ := by apply Shot.ext <;> simp
, add_comm _ _ := by apply Shot.ext <;> simp [add_comm] }

def pull (f : Ω' → Ω) : Shot C Ω →+ Shot C Ω' where
  toFun x := ⟨Config.pull f x.cfg,x.q⟩
  map_zero' := rfl
  map_add' _ _ := by apply Shot.ext <;> simp

def prod (x : Shot C Ω) (y : Shot C Ω') : Shot C (Ω × Ω') :=
  pull Prod.fst x + pull Prod.snd y

def shift (s : ℝ) : Shot C Ω →+ Shot C Ω where
  toFun x := ⟨Config.shift s x.cfg,x.q⟩
  map_zero' := rfl
  map_add' _ _ := by apply Shot.ext <;> simp

def scale (s : ℝ) : Shot C Ω →+ Shot C Ω where
  toFun x := ⟨Config.scale s x.cfg,s*x.q⟩
  map_zero' := by apply Shot.ext <;> simp
  map_add' _ _ := by apply Shot.ext <;> simp [mul_add]

variable {f : Ω' → Ω}

@[simp] lemma cfg_pull : (pull f x).cfg = Config.pull f x.cfg := rfl
@[simp] lemma q_pull : (pull f x).q = x.q := rfl

@[simp] lemma cfg_shift : (shift s x).cfg = Config.shift s x.cfg := rfl
@[simp] lemma q_shift : (shift s x).q = x.q := rfl

@[simp] lemma cfg_scale : (scale s x).cfg = Config.scale s x.cfg := rfl
@[simp] lemma q_scale : (scale s x).q = s * x.q := rfl

@[simp] lemma cfg_prod {y : Shot C Ω'} : (x.prod y).cfg = x.cfg.prod y.cfg := rfl
@[simp] lemma q_prod {y : Shot C Ω'} : (x.prod y).q = x.q + y.q := rfl

@[simp] lemma pull_id : pull id x = x := by apply Shot.ext <;> simp
@[simp] lemma shift_zero : shift 0 x = x := by apply Shot.ext <;> simp
@[simp] lemma scale_one : scale 1 x = x := by apply Shot.ext <;> simp

lemma pull_pull {g : β → Ω'} : pull g (pull f x) = pull (f ∘ g) x := by
  apply Shot.ext <;> simp [Config.pull_pull]

lemma pull_shift : pull f (shift s x) = shift s (pull f x) := by
  apply Shot.ext <;> simp [Config.pull_shift]

lemma pull_scale : pull f (scale s x) = scale s (pull f x) := by
  apply Shot.ext <;> simp [Config.pull_scale]

lemma scale_shift : scale s (shift t x) = shift (s*t) (scale s x) := by
  apply Shot.ext <;> simp [Config.scale_shift]

lemma shift_shift : shift t (shift s x) = shift (s+t) x := by
  apply Shot.ext <;> simp [Config.shift_shift]

lemma scale_scale (hs : 0 ≤ s) (ht : 0 ≤ t) : scale s (scale t x) = scale (s*t) x := by
  apply Shot.ext <;> simp [Config.scale_scale hs ht, mul_assoc]

lemma scale_prod {y : Shot C Ω'} : scale s (x.prod y) = (scale s x).prod (scale s y) := by
  simp [prod,pull_scale]

lemma shift_prod {y : Shot C Ω'} : shift s (x.prod y) = (shift s x).prod (shift s y) := by
  simp [prod,pull_shift]

structure Adv (x y z : Shot C Ω) : Prop where
  push : Push x.cfg y.cfg z.cfg
  q : z.q = x.q + y.q

namespace Adv

lemma add (h : Adv x y z) {a b c : Shot C Ω} (h' : Adv a b c) :
    Adv (x+a) (y+b) (z+c) :=
  ⟨h.push.add h'.push, by simp only [q_add, h.q, h'.q]; abel⟩

lemma along (x : Shot C Ω) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    Adv (scale s x) (scale t x) (scale (s+t) x) :=
  ⟨Push.along _ hs ht,add_mul ..⟩

lemma stationary (x : Shot C Ω) : Adv x (scale 0 x) x := by
  simpa using along x zero_le_one le_rfl

lemma zero : Adv (0 : Shot C Ω) 0 0 := ⟨Push.zero, (add_zero _).symm⟩

lemma shift (h : Adv x y z) (s t : ℝ) : Adv (shift s x) (shift t y) (shift (s+t) z) :=
  ⟨h.push.shift s t,h.q⟩

lemma shift_left (h : Adv x y z) (s : ℝ) : Adv (Shot.shift s x) y (Shot.shift s z) :=
  ⟨h.push.shift_left _,h.q⟩

lemma pull (h : Adv x y z) (f : Ω' → Ω) : Adv (pull f x) (pull f y) (pull f z) :=
  ⟨h.push.pull _,h.q⟩

lemma prod (h : Adv x y z) {a b c : Shot C Ω'} (h' : Adv a b c) :
    Adv (x.prod a) (y.prod b) (z.prod c) :=
  (h.pull _).add (h'.pull _)

end Adv

variable [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']

def bill (x : Shot C Ω) (v : Flavor K) : ℝ :=
  C.cost v x.cfg - x.q

variable (v : Flavor K)

lemma pull_bill (hx : x.cfg.Valid) (e : Ω' ≃ Ω) :
    (pull e x).bill v = x.bill v := by
  simp [bill, C.pull _ hx]

lemma shift_bill (hx : x.cfg.Valid) (s : ℝ) :
    (shift s x).bill v = x.bill v := by
  simp [bill, C.shift _ hx]

lemma scale_bill (hx : x.cfg.Valid) (hs : 0 ≤ s) :
    (scale s x).bill .cold = s * x.bill .cold := by
  simp [bill, C.scale hx hs, mul_sub]

lemma prod_bill (hx : x.cfg.Valid) {y : Shot C Ω'} (hy : y.cfg.Valid) :
    (x.prod y).bill v = x.bill v + y.bill v := by
  simp [bill, C.prod _ hx hy]
  abel

lemma Adv.bill (h : Adv x y z) (hx : x.cfg.Valid) (hy : y.cfg.Valid) :
    z.bill v ≤ x.bill v + y.bill .cold := by
  rw [Shot.bill, Shot.bill, Shot.bill, h.q, sub_add_sub_comm]
  exact sub_le_sub_right (cost_push C v hx hy h.push) _

lemma upper (hx : x.cfg.Valid) :
    x.bill v ≤ x.bill .cold + C.fees.total x.cfg := by
  rw [bill,bill, sub_add_eq_add_sub]
  exact sub_le_sub_right (cost_upper C v hx) _

lemma lower (hx : x.cfg.Valid) :
    x.bill .cold ≤ x.bill v + Fintype.card (Arch K) * C.fees.total x.cfg := by
  rw [bill,bill, sub_add_eq_add_sub]
  exact sub_le_sub_right (cost_lower C v hx) _

end Shot

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end
