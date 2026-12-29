import Conjectures.Collatz.InverseUniformGrowth.G029
section
 
noncomputable section
namespace MathFind.Raw
open MathFind.Bridge MathFind.Signed MathFind.Collision MathFind.Prefix Finset Real
open scoped Classical

variable {m d j h : ℕ} {c : Counts}

def weighted (d : ℕ) (f : Counts → ℝ) (p : Counts × Ring3 m) :=
  f p.1 * (pay d p.1 * factor d p.1 p.2)

theorem grouped_phase (x : ℤ) (w : Word) (hh : stopped d j h w) :
    flag d j h x w =
      ∑ v ∈ frequencies j, (phase (v*(output w - (x : Ring3 (j+1))))).re := by
  have he := congrArg Complex.re (flag_phase d j h x w)
  simp only [Complex.ofReal_re,Complex.re_sum,oscillation,ite_eq_left hh] at he
  exact he

theorem grouped_zero (x : ℤ) (w : Word) (hh : ¬stopped d j h w) :
    flag d j h x w = 0 := by
  have he := flag_phase d j h x w
  simpa only [oscillation,ite_eq_right hh,sum_const_zero,Complex.ofReal_eq_zero] using he

theorem one_cell (x : ℤ) (z : Word → ℝ)
    (hz : ∀ u v : Word, u.length = (h+1)*d → v.length = (h+1)*d →
        visible d ((h+1)*d) u v → z u = z v)
    (hc : c ∈ book d (h+1)) (hr : reached j h c) :
    |unitMass ((h+1)*d) c.sum * ∑ w ∈ group d c, z w * flag d j h x w| ≤
      ∑ v ∈ frequencies j, weighted d (fun c => |z (representative d c)|) (c,v) := by
  let f := fun (w : Word) (v : Ring3 (j+1)) => (phase (v*(output w - (x : Ring3 (j+1))))).re
  have he (w) (hw : w ∈ group d c) : z w * flag d j h x w =
      z (representative d c) * ∑ v ∈ frequencies j, f w v := by
    rw [selector_cell z hz hc hw,grouped_phase x w ((reached_iff hw).mpr hr)]
  rw [sum_congr rfl he,← mul_sum,sum_comm,← book_width hc,abs_mul,
    abs_of_nonneg (show 0 ≤ unitMass (width d c) c.sum by unfold unitMass; positivity),abs_mul,
    mul_left_comm]
  simp only [weighted,← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hu : 0 ≤ unitMass (width d c) c.sum := by unfold unitMass; positivity
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hu).trans ?_
  rw [mul_sum,mul_sum]
  exact sum_le_sum (fun v _ => real_cell (book_fits hc) v (x : Ring3 (j+1)))

theorem sample_estimate (d j h : ℕ) (x : ℤ) (z : Word → ℝ)
    (hz : ∀ u v : Word, u.length = (h+1)*d → v.length = (h+1)*d →
        visible d ((h+1)*d) u v → z u = z v) :
    |avg ((h+1)*d) (fun w => z w * flag d j h x w)| ≤
      ∑ p ∈ sample d j h, weighted d (fun c => |z (representative d c)|) p := by
  rw [group_avg,sample,sum_product,sum_filter]
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine sum_le_sum fun c hc => ?_
  split
  next hr => exact one_cell x z hz hc hr
  next hr =>
    have he (w) (hw : w ∈ group d c) : z w * flag d j h x w = 0 := by
      rw [grouped_zero x w (mt (reached_iff hw).mp hr),mul_zero]
    rw [sum_eq_zero he,mul_zero,abs_zero]

end MathFind.Raw
end
end

section
 
noncomputable section
namespace MathFind.Raw
open MathFind.Bridge MathFind.Collision Finset Real
open scoped Classical

def Recover (d H : ℕ) (ε σ η : ℝ) : Prop :=
  ∃ M K : ℝ, 0 ≤ M ∧ ∀ m, ∃ P : Class m, Bound d power P M ∧
    ∀ v s e w, Journey (m:=m) d v s e w →
      view d H ε (flat s++e) < σ*total d s e →
      ∃ z, P (flat s++e) v z ∧ z ≤ K + η*total d s e

def Recovery (d : ℕ) (ε : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ H₀ : ℕ, ∃ σ : ℝ, 0 < σ ∧ ∀ H, H₀ ≤ H → Recover d H ε σ η

variable {d H j h m k : ℕ} {ε σ M K g x : ℝ} {P : Class m} {c : Counts}
  {v w : Ring3 m} {s : Trail m} {e : Counts}

def warrant (d : ℕ) (P : Class m) (x : ℝ) (c : Counts) (v : Ring3 m) : Prop :=
  ∃ z, P c v z ∧ pay d c * factor d c v ≤ cost d power c v z * exp (-x)

theorem warrant_low (hp : ∃ z, P c v z ∧ z ≤ -x) : warrant d P x c v := by
  obtain ⟨z,hz,he⟩ := hp
  have hf := factor_bounds d c v
  have hq : pay d c * factor d c v ≤ pay d c * factor d c v ^ power := by
    simpa [cost] using cost_mono d c v power_pos.le power_lt.le (z:=0) le_rfl
  refine ⟨z,hz,?_⟩
  rw [cost,mul_assoc,← exp_add]
  exact hq.trans
    (le_mul_of_one_le_right
      (mul_nonneg (pay_nonneg ..) (rpow_nonneg hf.1 _))
      (one_le_exp_iff.mpr (by linarith only [he])))

theorem warrant_power (hp : ∃ z, P c v z ∧ z ≤ K-x)
    (hf : factor d c v ≤ factor d c v ^ power * exp (-K)) :
    warrant d P x c v := by
  obtain ⟨z,hz,he⟩ := hp
  refine ⟨z,hz,?_⟩
  rw [cost,mul_assoc,← exp_add]
  refine (mul_le_mul_of_nonneg_left hf (pay_nonneg ..)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [he]))
    (mul_nonneg (pay_nonneg ..) (rpow_nonneg (factor_bounds ..).1 _))

def twoCases (d k : ℕ) (K : ℝ) (P : Class m) : Class m := fun c v z =>
  shift (-fixedCost d) (scarce m d k) c v z ∨ shift (-K) P c v z

def netPrice (d : ℕ) (M K : ℝ) :=
  2*(2:ℝ)^d * exp (-(-fixedCost d)) + M * exp (-(-K))

theorem twoCases_bound (hd : Settings d k) (hp : Bound d power P M) :
    Bound d power (twoCases d k K P) (netPrice d M K) := by
  have hs : Bound d power (shift (-fixedCost d) (scarce m d k))
      (2*(2:ℝ)^d * exp (-(-fixedCost d))) :=
    (scarce_bound hd m).transport le_rfl power_pos.le (fun _ _ _ ⟨y,hy,hz⟩ => ⟨y,hy,hz.ge⟩)
  exact hs.union (hp.shifted power_pos.le (-K)) (fun _ _ _ h => h)

def margin (d : ℕ) (g : ℝ) := min (reserve/2) (MathFind.Raw.rebate d g/2)

theorem margin_pos (hd : 0 < d) (hg : 0 < g) : 0 < margin d g :=
  lt_min (div_pos reserve_pos (by norm_num)) (div_pos (rebate_pos hd hg) (by norm_num))

theorem Journey.warrant (hd : Settings d k) (hg : 0 < g) (hp : PhaseGap d g)
    (h : Journey d v s e w) (hx : x ≤ margin d g * total d s e)
    (hs : ∃ z, P (flat s++e) v z ∧ z ≤ K + MathFind.Raw.rebate d g/2*total d s e) :
    MathFind.Raw.warrant d (twoCases d k K P) x (flat s++e) v := by
  rcases le_total (mass (point d k) s) (fraction d*total d s e) with hh|hh
  · obtain ⟨y,hy,he⟩ := h.scarce hd hh
    have h₁ := hx.trans (mul_le_mul_of_nonneg_right (min_le_left ..) (total_nonneg ..))
    exact warrant_low ⟨y+(-fixedCost d),Or.inl ⟨y,hy,rfl⟩,by linarith only [he,h₁]⟩
  obtain ⟨y,hy,he⟩ := hs
  have h₂ := hx.trans (mul_le_mul_of_nonneg_right (min_le_right ..) (total_nonneg ..))
  exact warrant_power (K:=MathFind.Raw.rebate d g*total d s e)
    ⟨y+(-K),Or.inr ⟨y,hy,rfl⟩,by linarith only [he,h₂]⟩
      (by rw [← neg_mul]; exact h.rebate hg hp hh)

end MathFind.Raw
end
end

section
 
noncomputable section
namespace MathFind.Raw
open MathFind.Bridge MathFind.Collision Finset Real
open scoped Classical

variable {d H j h m k : ℕ} {ε σ M K g x : ℝ} {P : Class m} {c : Counts}
  {v w : Ring3 m} {s : Trail m} {e : Counts}

def rateIndex (d : ℕ) (g : ℝ) := margin d g / coefficient d

theorem rateIndex_pos (hd : 0 < d) (hg : 0 < g) : 0 < rateIndex d g :=
  div_pos (margin_pos hd hg) (coefficient_pos d)

def certified (d H : ℕ) (ε σ : ℝ) (c : Counts) (v : Ring3 m) (n : ℕ) : Prop :=
  σ*n ≤ view d H ε c ∧ ∃ s e w, Journey d v s e w ∧ total d s e ≤ n

theorem index_size (d j h : ℕ) : sizeLog d (j-1) h ^ 2 ≤ sizeLog d j h ^ 2 := by
  unfold sizeLog
  have hx : (((j-1+2:ℕ)):ℝ) ≤ ((j+2:ℕ):ℝ) := by
    exact_mod_cast (show j-1+2 ≤ j+2 by omega)
  apply pow_le_pow_left₀
  · exact log_nonneg (by
      linarith only [Nat.cast_nonneg (α:=ℝ) (j-1+2), Nat.cast_nonneg (α:=ℝ) ((h+1)*d)])
  exact log_le_log (by positivity) (add_le_add (add_le_add le_rfl hx) le_rfl)

theorem sample_size {v : Ring3 (j+1)} (hp : (c,v) ∈ sample d j h) :
    sizeLog d j h ^ 2 ≤ lengthLog d c ^ 2 := by
  obtain ⟨hc,hr,_⟩ := sample_mem.mp hp
  unfold sizeLog lengthLog
  rw [book_width hc]
  apply pow_le_pow_left₀
  · exact log_nonneg (by
      linarith only [Nat.cast_nonneg (α:=ℝ) (j+2), Nat.cast_nonneg (α:=ℝ) ((h+1)*d)])
  have hh : (((j+2:ℕ)):ℝ) ≤ c.sum + 2 := by
    exact_mod_cast (show j+2 ≤ c.sum+2 from Nat.add_le_add_right hr.2.le 2)
  exact log_le_log (by positivity) (by linarith only [hh])

theorem sample_bin (hd : Settings d k) (hg : 0 < g) (hp : PhaseGap d g)
    (hs : 0 < σ) {P : Class (j+1)}
    (hb : ∀ v s e w, Journey d v s e w →
      view d H ε (flat s++e) < σ*total d s e →
      ∃ z, P (flat s++e) v z ∧ z ≤ K + rebate d g/2*total d s e)
    {v : Ring3 (j+1)} (ha : (c,v) ∈ sample d j h)
    (hn : ¬warrant d (twoCases d k K P) (rateIndex d g * sizeLog d j h ^ 2) c v) :
    ∃ n : ℕ, sizeLog d (j-1) h ^ 2 ≤ coefficient d*n ∧ certified d H ε (σ/2) c v n := by
  obtain ⟨s,e,w,rfl,hh⟩ := journey_of_halt (sample_halt ha)
  have he := (sample_size ha).trans (hh.length hd.pos)
  have hu : rateIndex d g * sizeLog d j h ^ 2 ≤ margin d g * total d s e := by
    rw [rateIndex,div_mul_eq_mul_div,div_le_iff₀ (coefficient_pos _)]
    exact (mul_le_mul_of_nonneg_left he (margin_pos hd.pos hg).le).trans_eq (by ring)
  have hv : σ*total d s e ≤ view d H ε (flat s++e) :=
    le_of_not_gt fun ht => hn (hh.warrant hd hg hp hu (hb v s e w hh ht))
  let n := ⌈total d s e⌉₊
  have hl : total d s e ≤ n := Nat.le_ceil _
  have ht : (n:ℝ) ≤ 2*total d s e := by
    have hj : (n:ℝ) < total d s e + 1 := Nat.ceil_lt_add_one (total_nonneg ..)
    linarith only [hj,hh.positive hd.pos]
  exact ⟨n,((index_size d j h).trans he).trans
    (mul_le_mul_of_nonneg_left hl (coefficient_pos _).le),
    le_trans (by linarith only [mul_le_mul_of_nonneg_left ht hs.le]) hv,s,e,w,hh,hl⟩

theorem payment_sum (hP : Bound d power P M)
    (S : Finset (Counts × Ring3 m)) (f : Counts → ℝ)
    (hf : ∀ p ∈ S, f p.1 ≤ 1)
    (hs : ∀ p ∈ S, post d p.1 p.2 = 0 ∧ warrant d P x p.1 p.2) :
    ∑ p ∈ S, weighted d f p ≤ M * exp (-x) := by
  choose! z hz using fun p hh => (hs p hh).2
  have he := hP.test S Prod.fst Prod.snd z 0
    (fun _ _ _ _ h => h) (fun p hh => (hs p hh).1) (fun p hh => (hz p hh).1)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he (exp_pos _).le)
  rw [sum_mul]
  exact sum_le_sum fun p hh =>
    (mul_le_of_le_one_left (mul_nonneg (pay_nonneg ..) (factor_bounds ..).1)
      (hf p hh)).trans (hz p hh).2

end MathFind.Raw
end
end

section
 
noncomputable section
namespace MathFind.Raw
open MathFind.Bridge MathFind.Collision Finset Real
open scoped Classical

variable {d H j h m n : ℕ} {ε σ M x : ℝ}

def reward (d H n : ℕ) (ε σ : ℝ) (f : Counts → ℝ) (c : Counts) :=
  pay d c * (f c * mark (σ*n ≤ view d H ε c))

theorem bin_cell (hd : 0 < d) (S : Finset (Counts × Ring3 m)) (c : Counts)
    (f : Counts → ℝ) (hf : 0 ≤ f c)
    (hs : ∀ p ∈ S, certified d H ε σ p.1 p.2 n) :
    ∑ p ∈ S with p.1 = c, weighted d f p ≤
      exp (multiplier d * n) * reward d H n ε σ f c := by
  let T := S.filter (fun p => p.1 = c)
  have hi : Set.InjOn (fun p : Counts × Ring3 m => p.2) ↑T := by
    intro p hp q hq he
    obtain ⟨_,h₁⟩ := mem_filter.mp (show p ∈ T from hp)
    obtain ⟨_,h₂⟩ := mem_filter.mp (show q ∈ T from hq)
    exact Prod.ext (h₁.trans h₂.symm) he
  have ht : (T.card:ℝ) ≤ exp (multiplier d * n) := by
    rw [← card_image_of_injOn hi]
    apply frequency_count hd
    intro v hv
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
    exact (hs p (mem_filter.mp hp).1).2
  have he (p) (hp : p ∈ T) : weighted d f p ≤ reward d H n ε σ f c := by
    obtain ⟨hh,hu⟩ := mem_filter.mp hp
    rw [← hu,weighted,reward,mark,ite_eq_left (hs _ hh).1,mul_one,mul_comm (pay d p.1) (f p.1)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (pay_nonneg ..) (factor_bounds ..).2) (by rw [hu]; exact hf)
  refine (sum_le_sum he).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right ht
    (mul_nonneg (pay_nonneg ..) (mul_nonneg hf (mark_nonneg _)))

theorem bin_sum (hd : 0 < d) (S : Finset (Counts × Ring3 m)) (f : Counts → ℝ)
    (hf : ∀ c, 0 ≤ f c) (hS : ∀ p ∈ S, p.1 ∈ book d h)
    (hs : ∀ p ∈ S, certified d H ε σ p.1 p.2 n) :
    ∑ p ∈ S, weighted d f p ≤ exp (multiplier d * n) *
      ∑ c ∈ book d h, reward d H n ε σ f c := by
  rw [← sum_fiberwise_of_maps_to (g:=Prod.fst) hS,mul_sum]
  exact sum_le_sum fun c _ => bin_cell hd S c f (hf c) hs

theorem bin_selection {P : Class (j+1)} (hd : 0 < d) (hP : Bound d power P M)
    (f : Counts → ℝ) (hf : ∀ c, 0 ≤ f c) (hn : ∀ c ∈ book d (h+1), f c ≤ 1)
    (hs : ∀ p ∈ sample d j h, ¬warrant d P x p.1 p.2 →
      ∃ n : ℕ, sizeLog d (j-1) h ^ 2 ≤ coefficient d*n ∧ certified d H ε σ p.1 p.2 n) :
    ∃ bins : Finset ℕ, (∀ n ∈ bins, sizeLog d (j-1) h ^ 2 ≤ coefficient d*n) ∧
      ∑ p ∈ sample d j h, weighted d f p ≤ M*exp (-x) +
        ∑ n ∈ bins, exp (multiplier d*n) * ∑ c ∈ book d (h+1), reward d H n ε σ f c := by
  let payNow := fun p : Counts × Ring3 (j+1) => warrant d P x p.1 p.2
  let T := (sample d j h).filter (fun p => ¬payNow p)
  have hm (p) (hp : p ∈ T) := hs p (mem_filter.mp hp).1 (mem_filter.mp hp).2
  choose! u hu using hm
  refine ⟨T.image u,?_,?_⟩
  · intro n hn
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hn
    exact (hu p hp).1
  rw [← sum_filter_add_sum_filter_not (sample d j h) payNow]
  apply add_le_add
  · exact payment_sum hP _ _ (fun p hp => hn _ (sample_mem.mp (mem_filter.mp hp).1).1)
      (fun p hp => ⟨(sample_halt (mem_filter.mp hp).1).endAt,(mem_filter.mp hp).2⟩)
  · rw [← sum_fiberwise_of_maps_to (fun p hp => mem_image_of_mem u hp)]
    refine sum_le_sum fun n _ => bin_sum hd _ f hf ?_ ?_
    · intro p hp
      exact (sample_mem.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
    · intro p hp
      obtain ⟨hp',rfl⟩ := mem_filter.mp hp
      exact (hu p hp').2

end MathFind.Raw
end
end
