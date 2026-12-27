import Conjectures.SampleCompression.QuadraticBound.LocalRates
import Conjectures.SampleCompression.QuadraticBound.PublicWalk

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.CoordinateWalk

open Finset Real Potential SegmentBudget SharedSegment WalkHistory
    SurvivorSet LocalRates PublicTree
open scoped Classical

variable {N m t : ℕ} {I J : Type} {H : I → Type} [∀ c, Fintype (H c)]
  {g : I → Base N} {B d : ℝ} {s : States N H} [Fintype J] [DecidableEq J]

def follows (d : ℝ) (c : I) :
    {m : ℕ} → {s : States N H} → Walk g J H B m s → Prop
  | _, _, .stop => True
  | _, _, .node F a b =>
    Rule d (F c) ∧ (∀ i, follows d c (a i)) ∧ ∀ i, follows d c (b i)

theorem scheduled (c : I) (T : Walk g J H B m s) (h : follows d c T) :
    Scheduled d (T.project c) := by
  induction T with
  | stop => trivial
  | node F a b up down =>
    obtain ⟨hw, hu, hd⟩ := h
    exact ⟨hw.choice, fun i => up i (hu i), fun i => down i (hd i)⟩

def unused : {m : ℕ} → {s : States N H} → Walk g J H B m s → Paths N m → ℕ
  | m, _, .stop, _ => m
  | _, _, .node _ a b, p =>
    if (p 0).2 then unused (a (p 0).1) (fun i => p i.succ)
    else unused (b (p 0).1) (fun i => p i.succ)

def crossed (c : I) :
    {m : ℕ} → {s : States N H} → Walk g J H B m s → Paths N m → Prop
  | _, s, .stop, _ => outside (g c) (s c)
  | _, s, .node _ a b, p =>
    outside (g c) (s c) ∨
    (if (p 0).2 then crossed c (a (p 0).1) (fun i => p i.succ)
     else crossed c (b (p 0).1) (fun i => p i.succ))

theorem crossing_probability (α : Law (Fin N)) (unif : ∀ i, α.prob i = (N:ℝ)⁻¹)
    (c : I) (T : Walk g J H B m s) :
    ∑ p, (law α m).prob p * (if crossed c T p then 1 else 0) = escaped (T.project c) := by
  induction T with
  | @stop m s => by_cases hx : outside (g c) (s c) <;> simp [crossed, Potential.Law.total, Walk.project, escaped,hx]
  | @node m s F a b up down =>
    erw [Walk.project, escaped.eq_2]
    by_cases hx : outside (g c) (s c)
    · simp [crossed, hx, Potential.Law.total]
    rw [ite_eq_right hx, path_sum]
    refine sum_congr rfl fun i _ => ?_
    erw [← up i, ← down i, (F c).uniform, unif]
    have h1 (p : Paths N m) : crossed c (.node F a b) (Fin.cons (i,true) p) ↔
        crossed c (a i) p := by
      rw [crossed, or_iff_right hx, ite_eq_left (by rfl)]
      rfl
    have h2 (p : Paths N m) : crossed c (.node F a b) (Fin.cons (i,false) p) ↔
        crossed c (b i) p := by
      rw [crossed, or_iff_right hx, ite_eq_right (by exact Bool.false_ne_true)]
      rfl
    simp only [h1,h2]

theorem crossing_bound {C L u R M : ℝ} (h : Finish.Scale C d L u R M N)
    (hm : m ≤ Finish.ticks (Finish.tick d N) (1/u^880))
    (α : Law (Fin N)) (unif : ∀ i, α.prob i = (N:ℝ)⁻¹)
    (c : I) (T : Walk g J H B m s) (rule : follows d c T)
    (start : FinalCost.rates (s c).μ = (g c).a) :
    ∑ p, (law α m).prob p * (if crossed c T p then 1 else 0) ≤ 1/d^8 := by
  rw [crossing_probability α unif c T]
  exact escaped_bound h hm _ (scheduled c T rule) start

variable {Ω : Type} [Fintype Ω] {out : Ω → Fin N → ℝ} {ok : Ω → Prop}

def combine (α : Law (Fin N)) (κ : Paths N m → Law Ω) : Law Ω where
  prob w := ∑ p, (law α m).prob p * (κ p).prob w
  nonneg w := sum_nonneg fun p _ => mul_nonneg ((law α m).nonneg _) ((κ p).nonneg w)
  total := by rw [sum_comm]; simp only [← mul_sum, Law.total, mul_one]

theorem concatenate {D : ℕ} {rem : Ω → ℕ} (α : Law (Fin N)) (unif : ∀ i, α.prob i = (N:ℝ)⁻¹)
    (c : I) (T : Walk g J H B m s) (hw : follows D c T)
    (κ : Paths N m → Law Ω)
    (failed : ∀ p, crossed c T p → ∀ w, 0 < (κ p).prob w → ¬ok w)
    (go : ∀ p, ¬crossed c T p →
      Visits D ok rem out (unused T p + t) (FinalCost.rates (land T p c).μ) (κ p)) :
    Visits D ok rem out (m+t) (FinalCost.rates (s c).μ) (combine α κ) := by
  induction T with
  | @stop m s =>
    refine Visits.extra (law α m) κ ?_ (fun _ => rfl)
    intro p
    by_cases bad : outside (g c) (s c)
    · exact .leaf (fun w hw h => False.elim (failed p bad w hw h))
    · exact go p bad
  | @node m s F a b up down =>
    by_cases hx : outside (g c) (s c)
    · refine Visits.extra (law α (m+1)) κ ?_ (fun _ => rfl)
      exact fun p => .leaf (fun w h h' => False.elim
        (failed p (by rw [crossed]; exact Or.inl hx) w h h'))
    obtain ⟨rule,hp,hm⟩ := hw
    have eq (i) : (F c).w i = Survival.move (lower D) (displacement D) ((F c).r i) := by
      rw [rule i,ite_eq_right]
      intro fr
      apply hx
      refine ⟨i,?_⟩
      rw [shift,read_rate (F c).mask,abs_div,abs_of_pos ((g c).rates i).1,
        lt_div_iff₀ ((g c).rates i).1]
      unfold frozen at fr
      linarith only [fr]
    rw [Nat.succ_add]
    apply Visits.visit
      (fun i => combine α (fun p : Paths N m => κ (Fin.cons (i,true) p)))
      (fun i => combine α (fun p : Paths N m => κ (Fin.cons (i,false) p)))
    · intro i
      rw [← (frame_rates (F c) eq i).1]
      refine up i (hp i) _ ?_ ?_
      · intro p h
        apply failed
        rw [crossed, or_iff_right hx, ite_eq_left (by rfl)]
        exact h
      · intro p no
        have e := go (Fin.cons (i,true) p) (by
          rw [crossed, or_iff_right hx, ite_eq_left (by rfl)]
          exact no)
        simp only [unused,land,Fin.cons_zero,Fin.cons_succ,if_true] at e
        exact e
    · intro i
      rw [← (frame_rates (F c) eq i).2]
      refine down i (hm i) _ ?_ ?_
      · intro p h
        apply failed
        rw [crossed, or_iff_right hx, ite_eq_right (by exact Bool.false_ne_true)]
        exact h
      · intro p no
        have e := go (Fin.cons (i,false) p) (by
          rw [crossed, or_iff_right hx, ite_eq_right (by exact Bool.false_ne_true)]
          exact no)
        simp only [unused,land,Fin.cons_zero,Fin.cons_succ,Bool.false_eq_true,if_false] at e
        exact e
    · intro w
      change (∑ p, (law α (m+1)).prob p * (κ p).prob w) = _
      rw [path_sum]
      simp only [unif]
      rfl

theorem unused_add_elapsed (T : Walk g J H B m s) (p : Paths N m) :
    unused T p + elapsed T p = m := by
  induction T with
  | stop => rfl
  | node F a b up down =>
    rw [unused,elapsed]
    split
    · exact Nat.succ_eq_add_one _ ▸ congrArg Nat.succ (up _ _)
    · exact Nat.succ_eq_add_one _ ▸ congrArg Nat.succ (down _ _)

private theorem hold {A : Type} [Fintype A] {b : Base N}
    {v : Drift.State A (Prefix.Mask N)} (F : Frame b J B v)
    (hw : Rule d F) (bad : outside b v) (i : Fin N) :
    outside b (F.move i).next ∧ outside b (F.move i).flip.next := by
  obtain ⟨j,hj⟩ := bad
  replace hj : frozen b F.r j := by
    rw [shift,read_rate F.mask,abs_div,abs_of_pos (b.rates j).1,lt_div_iff₀ (b.rates j).1] at hj
    unfold frozen
    linarith only [hj]
  have eq :
      Function.update F.r i (F.r i + F.w i) j = F.r j ∧
      Function.update F.r i (F.r i - F.w i) j = F.r j := by
    by_cases he : j = i
    · subst i; simp [hw j, hj]
    · simp [he]
  refine ⟨⟨j,?_⟩,⟨j,?_⟩⟩
  · erw [shift,read_rate (F.step i).new_mask.1,eq.1,abs_div,abs_of_pos (b.rates j).1,
      lt_div_iff₀ (b.rates j).1]
    unfold frozen at hj
    linarith only [hj]
  · erw [shift,read_rate (F.step i).new_mask.2,eq.2,abs_div,abs_of_pos (b.rates j).1,
      lt_div_iff₀ (b.rates j).1]
    unfold frozen at hj
    linarith only [hj]

theorem endpoint (c : I) (T : Walk g J H B m s) (hw : follows d c T)
    (p : Paths N m) :
    crossed c T p ↔ outside (g c) (land T p c) := by
  induction T with
  | stop => rfl
  | node F a b up down =>
    obtain ⟨h,hu,hd⟩ := hw
    rw [crossed,land]
    split
    · rw [← up _ (hu _) _]
      apply or_iff_right_of_imp
      intro bad
      cases a (p 0).1 with
      | stop => exact (hold _ h bad _).1
      | node => exact Or.inl (hold _ h bad _).1
    · rw [← down _ (hd _) _]
      apply or_iff_right_of_imp
      intro bad
      cases b (p 0).1 with
      | stop => exact (hold _ h bad _).2
      | node => exact Or.inl (hold _ h bad _).2

private def point (p : Paths N m) : Law (Paths N m) where
  prob w := if w = p then 1 else 0
  total := by simp
  nonneg w := by split <;> norm_num

theorem public_visits {D : ℕ}
    (α : Law (Fin N)) (unif : ∀ i, α.prob i = (N:ℝ)⁻¹)
    (c : I) (T : Walk g J H B m s) (hw : follows D c T)
    (survives : Paths N m → Prop) (rem : Paths N m → ℕ) (report : Paths N m → Fin N → ℝ)
    (k : ℕ) (hk : m ≤ k)
    (spec : ∀ p, survives p → ¬outside (g c) (land T p c) ∧
      rem p + elapsed T p = k ∧ report p = FinalCost.rates (land T p c).μ) :
    Visits D survives rem report k (FinalCost.rates (s c).μ) (law α m) := by
  have hm : combine α (fun p : Paths N m => point p) = law α m := by
    have eq : (combine α (fun p : Paths N m => point p)).prob = (law α m).prob := by
      funext w
      simp [combine,point]
    exact Law.mk.injEq .. |>.mpr eq
  have hpt {p w : Paths N m} (h : 0 < (point p).prob w) : w = p := by
    by_contra hn
    simp [point,hn] at h
  have moves : Visits D survives rem report (m + (k-m)) (FinalCost.rates (s c).μ)
      (combine α (fun p : Paths N m => point p)) := by
    apply concatenate α unif c T hw
    · intro p h w hw' ok'
      rw [hpt hw'] at ok'
      exact (spec p ok').1 ((endpoint c T hw p).mp h)
    · intro p _
      apply Visits.leaf
      intro w hw' hs
      obtain rfl := hpt hw'
      obtain ⟨_,hc,hr⟩ := spec _ hs
      exact ⟨by have := unused_add_elapsed T w; omega, hr⟩
  rwa [hm,Nat.add_sub_of_le hk] at moves

theorem endpoint_bound {C L u R M : ℝ} (h : Finish.Scale C d L u R M N)
    (hm : m ≤ Finish.ticks (Finish.tick d N) (1/u^880))
    (α : Law (Fin N)) (unif : ∀ i, α.prob i = (N:ℝ)⁻¹)
    (c : I) (T : Walk g J H B m s) (rule : follows d c T)
    (start : FinalCost.rates (s c).μ = (g c).a) :
    (∑ p, if outside (g c) (land T p c) then (law α m).prob p else 0) ≤ 1/d^8 := by
  simpa only [endpoint c T rule,mul_ite,mul_one,mul_zero] using
    crossing_bound h hm α unif c T rule start

structure Policy (N : ℕ) (H : I → Type) [∀ c, Fintype (H c)] (J : Type) where
  stop : ℕ → States N H → Prop
  partition : ℕ → States N H → ∀ c, Prefix.Mask N × H c → J
  active : ℕ → States N H → I → J → Bool

def obeys (P : Policy N H J) :
    {m : ℕ} → {s : States N H} → Walk g J H B m s → Prop
  | m, s, .stop => m = 0 ∨ P.stop m s
  | m+1, s, .node F a b =>
    ¬P.stop (m+1) s ∧
    (∀ c, (F c).f = P.partition (m+1) s c ∧ (F c).active = P.active (m+1) s c) ∧
    ∀ i, obeys P (a i) ∧ obeys P (b i)

theorem build (P : Policy N H J) (hd : 2 ≤ d) (hN : 0 < N)
    (c₀ : I) (common : ∀ c, (g c).a = (g c₀).a)
    (m : ℕ) {r : Fin N → ℝ}
    (close : ∀ c i, |r i - (g c).a i| ≤ 6/100 * (g c).a i)
    (mask : ∀ c, (s c).μ.prob = Prefix.weight (Prefix.productCoins r)) :
    ∃ T : Walk g J H (40 * (1 / d^20)^2) m s,
      T.sameSteps ∧ (∀ c, follows d c T) ∧ obeys P T := by
  induction m generalizing r s with
  | zero => exact ⟨.stop,trivial,fun _ => trivial,Or.inl rfl⟩
  | succ m ih =>
    by_cases done : P.stop (m+1) s
    · exact ⟨.stop,trivial,fun _ => trivial,Or.inr done⟩
    let F : Frames g J (40 * (1 / d^20)^2) s :=
      fun c => localFrame hd hN (close c) (mask c) (P.partition (m+1) s c) (P.active (m+1) s c)
    have rule (c : I) : Rule d (F c) := fun _ => rfl
    have eq (c : I) : (F c).w = (F c₀).w := by
      funext i
      rw [rule c i,rule c₀ i]
      have he : (F c).r = (F c₀).r := rfl
      rw [he]
      simp only [frozen, common c]
      exact if_congr Iff.rfl rfl rfl
    have h (i : Fin N) (b : Bool) :
        ∃ T : Walk g J H (40 * (1 / d^20)^2) m (SharedSegment.next F i b),
          T.sameSteps ∧ (∀ c, follows d c T) ∧ obeys P T := by
      cases b
      · apply ih (r := Function.update r i (r i - (F c₀).w i))
        · intro c; rw [← eq c]; exact ((rule c).close i).2
        · intro c; rw [← eq c]; exact ((F c).step i).new_mask.2
      · apply ih (r := Function.update r i (r i + (F c₀).w i))
        · intro c; rw [← eq c]; exact ((rule c).close i).1
        · intro c; rw [← eq c]; exact ((F c).step i).new_mask.1
    refine ⟨.node F (fun i => (h i true).choose) (fun i => (h i false).choose), ?_, ?_, ?_⟩
    · exact ⟨fun c e => (eq c).trans (eq e).symm,
        fun i => ⟨(h i true).choose_spec.1,(h i false).choose_spec.1⟩⟩
    · exact fun c => ⟨rule c, fun i => (h i true).choose_spec.2.1 c,
        fun i => (h i false).choose_spec.2.1 c⟩
    · exact ⟨done, fun _ => ⟨rfl,rfl⟩,
        fun i => ⟨(h i true).choose_spec.2.2,(h i false).choose_spec.2.2⟩⟩

theorem trial {D k : ℕ} {C L u R M : ℝ}
    (h : Finish.Scale C D L u R M N) (hd : 2 ≤ (D:ℝ))
    (hm : m ≤ Finish.ticks (Finish.tick D N) (1/u^880)) (hk : m ≤ k)
    (P : Policy N H J) (c₀ : I) {a : Fin N → ℝ}
    (common : ∀ c, (g c).a = a)
    (mask : ∀ c, (s c).μ.prob = Prefix.weight (Prefix.productCoins a))
    (α : Law (Fin N)) (unif : ∀ i, α.prob i = (N:ℝ)⁻¹) :
    ∃ T : Walk g J H (40 * (1 / (D:ℝ)^20)^2) m s,
      T.sameSteps ∧ (∀ c, follows D c T) ∧ obeys P T ∧
      (∑ p, if outside (g c₀) (land T p c₀) then (law α m).prob p else 0) ≤ 1/(D:ℝ)^8 ∧
      Visits D (fun p => ¬outside (g c₀) (land T p c₀))
        (fun p => k - elapsed T p) (fun p => FinalCost.rates (land T p c₀).μ)
        k a (law α m) := by
  have close (c : I) (i : Fin N) : |a i - (g c).a i| ≤ 6/100 * (g c).a i := by
    rw [← common c, sub_self, abs_zero]
    exact mul_nonneg (by norm_num) ((g c).rates i).1.le
  obtain ⟨T,same,f,policy⟩ := build P hd (Nat.cast_pos.mp h.np) c₀
    (fun c => (common c).trans (common c₀).symm) m close mask
  have initial := read_rate (mask c₀)
  refine ⟨T,same,f,policy,endpoint_bound h hm α unif c₀ T (f c₀)
    (initial.trans (common c₀).symm), ?_⟩
  rw [← initial]
  apply public_visits α unif c₀ T (f c₀) _ _ _ k hk
  exact fun p hp => ⟨hp,Nat.sub_add_cancel ((elapsed_le T p).trans hk),rfl⟩

end SampleCompression.CoordinateWalk
end
