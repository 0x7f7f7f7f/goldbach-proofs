import Conjectures.Collatz.InverseUniformGrowth.G001
import Conjectures.Collatz.InverseUniformGrowth.G025
import Conjectures.Collatz.InverseUniformGrowth.G026
import Conjectures.Collatz.InverseUniformGrowth.G058
section
 
noncomputable section
namespace MathFind.Raw
open MathFind.Collision Finset Real
open scoped Classical

variable {m d n B t r : ℕ} {ε M N : ℝ} {P Q R : Class m}

theorem Dom.scale {f : Ring3 m → ℝ} (hf : Dom B ε t r f M) (hN : 0 ≤ N) :
    Dom B ε t r (fun v => f v*N) (M*N) := by
  refine ⟨fun v => mul_nonneg (hf.nonneg _) hN,mul_nonneg hf.charge hN,?_⟩
  intro S y g K hg hk H
  simpa only [sum_mul,mul_assoc] using mul_le_mul_of_nonneg_right (hf.test S y g K hg hk H) hN

theorem Dom.blank (m B t r : ℕ) (ε : ℝ) (hN : 0 ≤ N) :
    Dom B ε t r (fun _ : Ring3 m => 0) N := by
  refine ⟨fun _ => le_rfl,hN,?_⟩
  intro S y g K _ hk _
  simpa only [mul_zero,sum_const_zero] using mul_nonneg hk hN

structure Track (d B : ℕ) (ε : ℝ) (P : Class m) (M : ℝ) : Prop where
  nonneg : 0 ≤ M
  data : ∃ (n : ℕ) (p : Counts → ℝ) (f : Counts → Ring3 m → ℝ),
    (∀ c v z, P c v z → c ∈ book d n ∧ cost d power c v z ≤ f c v) ∧
    (∀ c ∈ book d n, Dom B ε (width d c) c.sum (f c) (p c)) ∧
    ∑ c ∈ book d n, p c ≤ M

theorem cut_eq {e f : Counts} (h : e.length = n) :
    (e++f).take n = e ∧ (e++f).drop n = f := by
  simp [← h]

theorem Track.unit (d m B : ℕ) (ε : ℝ) : Track d B ε (emptyClass m) 1 := by
  refine ⟨zero_le_one,0,fun _ => 1,fun _ _ => 1,?_,?_,by simp [book]⟩
  · rintro _ _ _ ⟨rfl,rfl⟩
    simp [book]
  · intro c hc
    simp only [book,mem_singleton] at hc
    subst c
    simpa using Dom.unit B m ε

theorem Track.append (h : Track d B ε P M) (k : Track d B ε Q N) :
    Track d B ε (cat d P Q) (M*N) := by
  obtain ⟨n,p,f,hp,hf,hM⟩ := h.data
  obtain ⟨l,q,g,hq,hg,hN⟩ := k.data
  let a := fun c : Counts => c.take n
  let b := fun c : Counts => c.drop n
  let r := fun c => p (a c)*q (b c)
  let y := fun c v => f (a c) v * g (b c) (post d (a c) v)
  refine ⟨mul_nonneg h.nonneg k.nonneg,n+l,r,y,?_,?_,?_⟩
  · rintro _ v _ ⟨c,e,z,t,rfl,rfl,he,ht⟩
    obtain ⟨hc,hu⟩ := hp _ _ _ he
    obtain ⟨hl,hv⟩ := hq _ _ _ ht
    obtain ⟨hn,hc'⟩ := book_mem.mp hc
    obtain ⟨hl',he'⟩ := book_mem.mp hl
    refine ⟨book_mem.mpr ⟨by rw [List.length_append,hn,hl'],fits_add.mpr ⟨hc',he'⟩⟩,?_⟩
    obtain ⟨h₁,h₂⟩ := cut_eq (f:=e) hn
    unfold y a b
    rw [cost_add,h₁,h₂]
    exact mul_le_mul hu hv (cost_nonneg ..) ((hf c hc).nonneg v)
  · intro c hc
    have ha : a c ∈ book d n := by
      obtain ⟨he,ht⟩ := book_mem.mp hc
      exact book_mem.mpr ⟨by simp [a,he],fun j hj => ht j (List.mem_of_mem_take hj)⟩
    have hb : b c ∈ book d l := by
      obtain ⟨he,ht⟩ := book_mem.mp hc
      exact book_mem.mpr ⟨by simp [b,he],fun j hj => ht j (List.mem_of_mem_drop hj)⟩
    have hh := (hf _ ha).append (hg _ hb)
    have he : a c ++ b c = c := List.take_append_drop n c
    rw [← width_add,← List.sum_append,he] at hh
    exact hh
  · rw [book_join]
    have h₁ : 0 ≤ ∑ e ∈ book d l, q e := sum_nonneg (fun e he => (hg _ he).charge)
    refine le_trans ?_ (mul_le_mul hM hN h₁ h.nonneg)
    rw [sum_mul]
    apply le_of_eq
    refine sum_congr rfl (fun c hc => ?_)
    rw [mul_sum]
    exact sum_congr rfl fun e _ => by
      obtain ⟨h₁,h₂⟩ := cut_eq (f:=e) (book_mem.mp hc).1
      simp only [r,a,b,h₁,h₂]

theorem Track.shifted (h : Track d B ε P M) (t : ℝ) :
    Track d B ε (shift t P) (M*exp (-t)) := by
  obtain ⟨n,p,f,hp,hf,hM⟩ := h.data
  refine ⟨mul_nonneg h.nonneg (exp_pos _).le,n,fun c => p c*exp (-t),
    fun c v => f c v * exp (-t),?_,fun c hc => (hf c hc).scale (exp_pos _).le,?_⟩
  · rintro c v _ ⟨y,hy,rfl⟩
    obtain ⟨hc,he⟩ := hp _ _ _ hy
    rw [cost_shift]
    exact ⟨hc,mul_le_mul_of_nonneg_right he (exp_pos _).le⟩
  · rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right hM (exp_pos _).le

end MathFind.Raw
end
end

section
 
noncomputable section
namespace MathFind.Raw
open MathFind.Collision Finset Real
open scoped Classical

variable {m d B : ℕ} {ε a M C : ℝ} {P : Class m}

theorem Bound.byCount (L : Finset Counts) (p : Counts → ℝ)
    (hN : ∀ c ∈ L, 0 ≤ p c) (hM : ∑ c ∈ L, p c ≤ M)
    (hL : ∀ c v z, P c v z → c ∈ L)
    (hP : ∀ c ∈ L, ∀ (V : Finset (Ring3 m)) (z : Ring3 m → ℝ) (w : Ring3 m),
      (∀ v ∈ V, post d c v = w) → (∀ v ∈ V, P c v (z v)) →
      ∑ v ∈ V, cost d a c v (z v) ≤ p c) :
    Bound d a P M := by
  refine ⟨(sum_nonneg hN).trans hM,?_⟩
  intro ι S c v z w hi hw hp
  rw [← sum_fiberwise_of_maps_to (fun i hh => hL _ _ _ (hp i hh))]
  refine le_trans (sum_le_sum fun e he => ?_) hM
  let T := S.filter (fun i => c i = e)
  have hj : Set.InjOn v ↑T := by
    intro i h₁ j h₂ ht
    obtain ⟨h₃,h₄⟩ := mem_filter.mp h₁
    obtain ⟨h₅,h₆⟩ := mem_filter.mp h₂
    exact hi h₃ h₅ (Prod.ext (h₄.trans h₆.symm) ht)
  by_cases hT : T.Nonempty
  case neg =>
    change ∑ i ∈ T, _ ≤ _
    rw [not_nonempty_iff_eq_empty.mp hT,sum_empty]
    exact hN _ he
  have : Nonempty ι := ⟨hT.choose⟩
  choose! u hu using fun b hb => mem_image.mp (show b ∈ T.image v from hb)
  let f := fun b => z (u b)
  have hf (i : ι) (hh : i ∈ T) : f (v i) = z i :=
    congrArg z (hj (hu _ (mem_image_of_mem v hh)).1 hh (hu _ (mem_image_of_mem v hh)).2)
  have hw' (b : Ring3 m) (hb : b ∈ T.image v) : post d e b = w := by
    obtain ⟨i,hh,rfl⟩ := mem_image.mp hb
    obtain ⟨hi',rfl⟩ := mem_filter.mp hh
    exact hw i hi'
  have hp' (b : Ring3 m) (hb : b ∈ T.image v) : P e b (f b) := by
    obtain ⟨i,hh,rfl⟩ := mem_image.mp hb
    rw [hf i hh,← (mem_filter.mp hh).2]
    exact hp i (mem_filter.mp hh).1
  have he' := hP e he (T.image v) f w hw' hp'
  rw [sum_image hj] at he'
  refine le_trans (le_of_eq (sum_congr rfl (fun i hh => ?_))) he'
  rw [hf i hh,(mem_filter.mp hh).2]

def guarded (P : Class m) : Class m := fun c v z => P c v z ∧ c.sum ≤ m

def CollisionRate (B : ℕ) (ε C : ℝ) : Prop :=
  ∀ s, Good B s → energy (pack s) ≤ rate ε s + C

theorem Track.bound (h : Track d B ε P M) (hc : CollisionRate B ε C) :
    Bound d power (guarded P) (exp C * M) := by
  obtain ⟨n,p,f,hp,hf,hM⟩ := h.data
  refine Bound.byCount (book d n) (fun c => exp C*p c)
    (fun c hh => mul_nonneg (exp_pos C).le (hf _ hh).charge) ?_
    (fun c v z he => (hp _ _ _ he.1).1) ?_
  · rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left hM (exp_pos _).le
  · intro c hh V z w hw hP
    by_cases hV : V.Nonempty
    case neg =>
      rw [not_nonempty_iff_eq_empty.mp hV,sum_empty]
      exact mul_nonneg (exp_pos C).le (hf _ hh).charge
    obtain ⟨v,hv⟩ := hV
    exact (sum_le_sum (fun x hx => (hp _ _ _ (hP x hx).1).2)).trans
      ((hf _ hh).bound (hP _ hv).2 hc V (w:=w) hw)

end MathFind.Raw
end
end

section
 
noncomputable section
namespace MathFind.Raw
open MathFind.Collision Finset Real
open scoped Classical

inductive Blend (d B : ℕ) (ε : ℝ) {m : ℕ} : Class m → ℝ → Prop
  | track {P M} (h : Track d B ε P M) : Blend d B ε P M
  | cuts {κ : Type} {F : κ → Class m} {p : κ → ℝ} {P M}
      (hM : 0 ≤ M) (h : ∀ k, Blend d B ε (F k) (p k))
      (hp : ∀ S : Finset κ, ∑ k ∈ S, p k ≤ M)
      (he : ∀ c v z, P c v z → ∃ k y, F k c v y ∧ y ≤ z) : Blend d B ε P M

variable {m d B : ℕ} {ε M N C : ℝ} {P Q R : Class m}

theorem Blend.nonneg (h : Blend d B ε P M) : 0 ≤ M := by
  cases h with
  | track hh => exact hh.nonneg
  | cuts hm => exact hm

theorem Blend.restrict (h : Blend d B ε P M) (hM : M ≤ N)
    (he : ∀ c v z, Q c v z → ∃ y, P c v y ∧ y ≤ z) :
    Blend d B ε Q N := by
  refine Blend.cuts (h.nonneg.trans hM) (fun _ : Unit => h) ?_ ?_
  · intro S
    exact le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ S)
      (f:=fun _ => M) (fun _ _ _ => h.nonneg)) (by simpa using hM)
  exact fun c v z hh => ⟨(),he _ _ _ hh⟩

theorem Blend.shifted (h : Blend d B ε P M) (t : ℝ) :
    Blend d B ε (shift t P) (M*exp (-t)) := by
  induction h with
  | track hh => exact Blend.track (hh.shifted t)
  | cuts hm _ hp he ih =>
    refine Blend.cuts (mul_nonneg hm (exp_pos _).le) ih ?_ ?_
    · intro S
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (hp S) (exp_pos _).le
    · rintro c v _ ⟨x,hx,rfl⟩
      obtain ⟨k,y,hk,hy⟩ := he _ _ _ hx
      exact ⟨k,y+t,⟨y,hk,rfl⟩,add_le_add hy le_rfl⟩

theorem Blend.append (h : Blend d B ε P M) (k : Blend d B ε Q N) :
    Blend d B ε (cat d P Q) (M*N) := by
  induction h with
  | track hh =>
    induction k with
    | track kk => exact Blend.track (hh.append kk)
    | cuts hn _ hp he ih =>
      refine Blend.cuts (mul_nonneg hh.nonneg hn) ih ?_ ?_
      · intro S
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (hp S) hh.nonneg
      · rintro _ v _ ⟨e,f,x,t,rfl,rfl,hx,ht⟩
        obtain ⟨i,y,hk,hy⟩ := he _ _ _ ht
        exact ⟨i,x+y,⟨e,f,x,y,rfl,rfl,hx,hk⟩,add_le_add le_rfl hy⟩
  | cuts hm _ hp he ih =>
    refine Blend.cuts (mul_nonneg hm k.nonneg) ih ?_ ?_
    · intro S
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (hp S) k.nonneg
    · rintro _ v _ ⟨e,f,x,t,rfl,rfl,hx,ht⟩
      obtain ⟨i,y,hk,hy⟩ := he _ _ _ hx
      exact ⟨i,y+t,⟨e,f,y,t,rfl,rfl,hk,ht⟩,add_le_add hy le_rfl⟩

theorem Blend.bound (h : Blend d B ε P M) (hc : CollisionRate B ε C) :
    Bound d power (guarded P) (exp C*M) := by
  induction h with
  | track hh => exact hh.bound hc
  | @cuts κ F p P M hm _ hp he ih =>
    let Q : Class m := fun c v z => ∃ k, guarded (F k) c v z
    have hq : Bound d power Q (exp C*M) := by
      refine Bound.byPieces (mul_nonneg (exp_pos _).le hm) ih ?_ (fun _ _ _ hx => hx)
      intro S
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hp S) (exp_pos _).le
    apply hq.include power_pos.le
    intro c v z h
    obtain ⟨k,y,hk,hy⟩ := he _ _ _ h.1
    exact ⟨y,⟨k,hk,h.2⟩,hy⟩

theorem Blend.starBound (h : Blend d B ε P (1/2)) :
    Blend d B ε (star d P) 2 := by
  have hb (n : ℕ) : Blend d B ε (times d P n) ((1/2)^n) := by
    induction n with
    | zero => rw [times,pow_zero]; exact Blend.track (Track.unit ..)
    | succ n ih => rw [times,pow_succ']; exact h.append ih
  refine Blend.cuts (by norm_num) hb ?_ (fun _ _ z ⟨n,hn⟩ => ⟨n,z,hn,le_rfl⟩)
  apply partial_sum (fun i => by positivity)
  intro n
  rw [geom_sum_eq (by norm_num : (1:ℝ)/2 ≠ 1),div_le_iff_of_neg (by norm_num)]
  linarith only [show (0:ℝ) ≤ (1/2)^n by positivity]

end MathFind.Raw
end
end

section
 
noncomputable section
namespace MathFind.Raw
open MathFind.Collision MathFind.Bridge Finset Real
open scoped Classical

variable {m d n H B t : ℕ} {ε M : ℝ} {P : Class m}

theorem Track.void (d B : ℕ) (ε : ℝ) (hm : 0 ≤ M)
    (h : ∀ c v z, ¬P c v z) : Track d B ε P M := by
  refine ⟨hm,0,fun _ => 0,fun _ _ => 0,?_,?_,by simpa using hm⟩
  · exact fun c v z he => (h _ _ _ he).elim
  · exact fun _ _ => Dom.blank _ _ _ _ _ le_rfl

def overhead (d H : ℕ) : ℝ := 10+d+H
def media (t : ℕ) : ℝ := 10+log (1+(t:ℝ))

theorem overhead_le (d H : ℕ) :
    (1+exp (d*log 2+H))*exp 1 ≤ exp (overhead d H - 4) := by
  have hl : log 2 ≤ 1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have h₁ : 1 ≤ exp (d*log 2+H) := one_le_exp_iff.mpr
    (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by norm_num))) (Nat.cast_nonneg _))
  calc
    _ ≤ exp 1 * exp (d*log 2+H) * exp 1 := by
      have h₂ := mul_le_mul_of_nonneg_right (add_one_le_exp 1) (exp_pos (d*log 2+H)).le
      exact mul_le_mul_of_nonneg_right (by linarith only [h₁,h₂]) (exp_pos _).le
    _ ≤ _ := by
      rw [← exp_add,← exp_add,exp_le_exp,overhead]
      linarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg d)]

theorem media_le (hε : ε ≤ 1) (t : ℕ) :
    4*exp (rowPrice ε t) ≤ exp (media t - 4) := by
  have hn : 0 ≤ log (1+(t:ℝ)) := log_nonneg (by simp)
  have hh := mul_le_mul_of_nonneg_right hε (show 0 ≤ 1+log (1+(t:ℝ)) by positivity)
  refine le_trans (mul_le_mul_of_nonneg_right
    (show (4:ℝ) ≤ exp 3 by linarith only [add_one_le_exp 3]) (exp_pos _).le) ?_
  rw [← exp_add,exp_le_exp,media,rowPrice]
  linarith only [hh]

def free (m d H B t : ℕ) : Class m := fun c _ z =>
  fits d c ∧ width d c = t ∧ 0 < t ∧ t ≤ B ∧ z = penalty H t c.sum

def covered (m d t : ℕ) : Class m := fun c v z =>
  fits d c ∧ width d c = t ∧ OpenRun d t v ∧ 8*(d+4) ≤ t ∧
    t ≤ 8*c.sum ∧ 2*c.sum ≤ t ∧ z = 0

theorem width_book {c : Counts} (hd : 0 < d) (hc : fits d c) (ht : width d c = t) :
    c ∈ book d (t/d) := book_mem.mpr ⟨by rw [← ht,width,Nat.mul_div_cancel _ hd],hc⟩

theorem free_track (hd : 0 < d) (hd' : log (d+1:ℝ) ≤ slope*d)
    (hε : ∀ t ≤ B, rowPrice ε t ≤ 1) (m H t : ℕ) :
    Track d B ε (free m d H B t) (exp (overhead d H - 4)) := by
  by_cases ht : 0 < t ∧ t ≤ B ∧ d ∣ t
  case neg =>
    apply Track.void _ _ _ (exp_pos _).le
    rintro c v z ⟨_,he,hh,hb,_⟩
    exact ht ⟨hh,hb,he ▸ dvd_mul_left d c.length⟩
  have he (c : Counts) (hc : c ∈ book d (t/d)) : width d c = t := by
    rw [book_width hc,Nat.div_mul_cancel ht.2.2]
  let y := fun c : Counts => pay d c * exp (-penalty H t c.sum)
  let p := fun c => exp (surcharge d power c + rowPrice ε (width d c))*y c
  let f := fun c (v : Ring3 m) => (factor d c v)^power*y c
  refine ⟨(exp_pos _).le,t/d,p,f,?_,?_,?_⟩
  · rintro c v z ⟨hc,hw,_,_,rfl⟩
    refine ⟨width_book hd hc hw,le_of_eq ?_⟩
    unfold cost f y
    ring
  · intro c hc
    exact (extracted (book_fits hc) (by rw [he _ hc]; exact ht.1)
      (by rw [he _ hc]; exact ht.2.1) power_pos (by norm_num [power]) ε m).scale
        (mul_nonneg (pay_nonneg ..) (exp_pos _).le)
  · refine le_trans ?_ ((mul_le_mul_of_nonneg_right (raw_total hd' H (t/d))
      (exp_pos 1).le).trans (overhead_le ..))
    rw [sum_mul]
    refine sum_le_sum fun c hc => ?_
    calc
      p c = rawPrice d H c * exp (rowPrice ε t) := by
        simp only [p,y,rawPrice,he _ hc,sub_eq_add_neg,exp_add]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (hε _ ht.2.1)) (rawPrice_nonneg ..)

theorem covered_track (hd : 0 < d) (hB : d+4 ≤ B)
    (hε : ε ≤ 1) (m t : ℕ) :
    Track d B ε (covered m d t) (exp (media t - 4)) := by
  let good := fun c => width d c = t ∧ 8*(d+4) ≤ t ∧ t ≤ 8*c.sum ∧ 2*c.sum ≤ t
  let f := fun c (v : Ring3 m) => if good c then gate d t v * pay d c else 0
  let p := fun c => 4*exp (rowPrice ε t)*pay d c
  refine ⟨(exp_pos _).le,t/d,p,f,?_,?_,?_⟩
  · rintro c v _ ⟨hc,hw,hr,ht,h₁,h₂,rfl⟩
    refine ⟨width_book hd hc hw,?_⟩
    simp only [f,ite_eq_left (show good c from ⟨hw,ht,h₁,h₂⟩),gate,ite_eq_left hr,one_mul]
    simpa using cost_mono d c v le_rfl power_pos.le (z:=0) le_rfl
  · intro c hc
    by_cases hh : good c
    · obtain ⟨hw,ht,h₁,h₂⟩ := hh
      simp only [f,ite_eq_left (show good c from ⟨hw,ht,h₁,h₂⟩),hw]
      exact (gate_dom hB ht h₁ h₂ m ε).scale (pay_nonneg ..)
    · simp only [f,ite_eq_right hh]
      exact Dom.blank _ _ _ _ _ (mul_nonneg (by positivity) (pay_nonneg ..))
  · unfold p
    rw [← mul_sum,pay_total,mul_one]
    exact media_le hε t

end MathFind.Raw
end
end

section
 
noncomputable section
namespace MathFind.Raw
open MathFind.Collision MathFind.Bridge Finset Real
open scoped Classical

variable {m d B H : ℕ} {ε M N : ℝ} {P Q R : Class m}

theorem Blend.union (hp : Blend d B ε P M) (hq : Blend d B ε Q N)
    (he : ∀ c v z, R c v z → P c v z ∨ Q c v z) :
    Blend d B ε R (M+N) := by
  let F : Bool → Class m := fun i => if i then P else Q
  let f := fun i : Bool => if i then M else N
  have h (i : Bool) : Blend d B ε (F i) (f i) := by
    cases i
    · exact hq
    · exact hp
  refine Blend.cuts (add_nonneg hp.nonneg hq.nonneg) h ?_ ?_
  · intro S
    exact le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ S)
      (fun i _ _ => (h i).nonneg)) (by simp [f])
  · intro c v z hh
    rcases he c v z hh with e | e
    · exact ⟨true,z,e,le_rfl⟩
    · exact ⟨false,z,e,le_rfl⟩

theorem Blend.labels {F : ℕ → Class m} {g : ℕ → ℝ}
    (hb : ∀ n, Track d B ε (F n) (exp (g n - 4)))
    (hsplit : ∀ c v z, P c v z → ∃ n y, F n c v y ∧ y+(g n + label n) ≤ z) :
    Blend d B ε P (1/8) := by
  refine Blend.cuts (by norm_num)
    (fun n => Blend.track ((hb n).shifted (g n + label n))) ?_ hsplit'
  intro S
  have hh (n : ℕ) : exp (g n - 4) * exp (-(g n+label n)) = exp (-4)*exp (-label n) := by
    rw [← exp_add,← exp_add]; ring_nf
  simp_rw [hh,← mul_sum]
  exact (mul_le_mul head_cost (label_sum S) (sum_nonneg (fun _ _ => (exp_pos _).le))
    (by norm_num)).trans (by norm_num)
where
  hsplit' : ∀ c v z, P c v z → ∃ n y, shift (g n+label n) (F n) c v y ∧ y ≤ z := by
    intro c v z hh
    obtain ⟨n,y,hy,hz⟩ := hsplit _ _ _ hh
    exact ⟨n,_,⟨y,hy,rfl⟩,hz⟩

def smallFee (d H B t : ℕ) := overhead d H + if t = B then 0 else label t
def mediumFee (t : ℕ) := media t + label t

def tile (m d H B : ℕ) : Class m := fun c v z =>
  (∃ t, shift (smallFee d H B t) (free m d H B t) c v z) ∨
  (∃ t, shift (mediumFee t) (covered m d t) c v z)

theorem tile_bound (hd : 0 < d) (hd' : log (d+1:ℝ) ≤ slope*d)
    (hb : d+4 ≤ B) (hε : ∀ t ≤ B, rowPrice ε t ≤ 1) (he : ε ≤ 1) (m H : ℕ) :
    Blend d B ε (tile m d H B) (1/2) := by
  let full := shift (overhead d H) (free m d H B B)
  let tail : Class m := fun c v z =>
    ∃ t, shift (overhead d H + label t) (free m d H B t) c v z
  let medium : Class m := fun c v z =>
    ∃ t, shift (mediumFee t) (covered m d t) c v z
  have h₁ : Blend d B ε full (1/16) := by
    have h := Blend.track ((free_track hd hd' hε m H B).shifted (overhead d H))
    refine h.restrict ?_ (fun _ _ z hh => ⟨z,hh,le_rfl⟩)
    rw [← exp_add,show overhead d H - 4 + -overhead d H = -4 by ring]
    exact head_cost
  have h₂ : Blend d B ε tail (1/8) := by
    apply Blend.labels (g:=fun _ => overhead d H) (free_track hd hd' hε m H)
    rintro c v z ⟨t,y,hh,hz⟩
    exact ⟨t,y,hh,hz.ge⟩
  have h₃ : Blend d B ε medium (1/8) := by
    apply Blend.labels (g:=media) (covered_track hd hb he m)
    rintro c v z ⟨t,y,hh,hz⟩
    exact ⟨t,y,hh,hz.ge⟩
  let both : Class m := fun c v z => tail c v z ∨ medium c v z
  have h : Blend d B ε both (1/8+1/8) := h₂.union h₃ (fun _ _ _ h => h)
  apply (h₁.union h (R:=tile m d H B) ?_).restrict (by norm_num)
    (fun _ _ z hh => ⟨z,hh,le_rfl⟩)
  rintro c v z (⟨t,ht⟩|ht)
  · by_cases hh : t = B
    · left
      subst t
      simpa [smallFee,full] using ht
    · exact Or.inr (Or.inl ⟨t,by simpa only [smallFee,ite_eq_right hh] using ht⟩)
  · exact Or.inr (Or.inr ht)

def strip (m d H B : ℕ) := guarded (star d (tile m d H B))

theorem strip_bound (hd : 0 < d) (hd' : log (d+1:ℝ) ≤ slope*d)
    (hb : d+4 ≤ B) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ m H, Bound d power (strip m d H B) K := by
  let ε : ℝ := 1/(1+B)
  have hε : 0 < ε := by unfold ε; positivity
  have he : ε ≤ 1 := (div_le_one (by positivity : 0 < (1:ℝ)+B)).mpr (by simp)
  have hf (t : ℕ) (ht : t ≤ B) : rowPrice ε t ≤ 1 := by
    rw [rowPrice,show ε = 1/(1+(B:ℝ)) from rfl,div_mul_eq_mul_div,one_mul,div_le_one (by positivity)]
    linarith only [log_le_sub_one_of_pos (by positivity : 0 < 1+(t:ℝ)),
      show (t:ℝ) ≤ B by exact_mod_cast ht]
  obtain ⟨C,hc,h⟩ := collision_bound B hε
  refine ⟨exp C*2,by linarith only [one_le_exp_iff.mpr hc],?_⟩
  exact fun m H => (tile_bound hd hd' hb hf he m H).starBound.bound h

end MathFind.Raw
end
end

section
 
noncomputable section
namespace MathFind.Raw
open MathFind.Collision MathFind.Prefix Finset Real
open scoped Classical

variable {m d t r : ℕ} {v w : Ring3 m}

def spread (d t r : ℕ) : ℝ := (2:ℝ)^d * 3^r / 2^t

theorem spread_pos (d t r : ℕ) : 0 < spread d t r := by unfold spread; positivity

theorem mesh (ht : d ≤ t) (hv : (2:ℤ)^(t-d) ∣ v.valMinAbs) (r : ℕ) :
    ∃ k : ℤ, spread d t r * centre v = scaled d (advance t r v) + k := by
  obtain ⟨a,ha⟩ := hv
  let b := (advance t r v).valMinAbs
  have hd : ((3^m:ℕ):ℤ) ∣ (3:ℤ)^r * a - 2^d * b := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [show (b : Ring3 m) = advance t r v from ZMod.coe_valMinAbs _,
      short_div ht ha,sub_self]
  obtain ⟨c,hc⟩ := hd
  have hf : (3:ℝ)^r * a - 2^d * (b:ℝ) = 3^m * c := by exact_mod_cast hc
  have hp : (2:ℝ)^d * v.valMinAbs = 2^t * (a:ℝ) := by
    rw [ha]
    push_cast
    rw [← mul_assoc,← pow_add,Nat.add_sub_of_le ht]
  refine ⟨c,?_⟩
  unfold spread scaled centre
  change (2:ℝ)^d * 3^r / 2^t * ((v.valMinAbs:ℝ)/3^m) =
    2^d * ((b:ℝ)/3^m) + (c:ℝ)
  field_simp
  linear_combination (3:ℝ)^r * hp + (2:ℝ)^t * hf

theorem integer_card (I : Finset ℤ) {x s : ℝ} (hs : 0 ≤ s)
    (hi : ∀ k ∈ I, |x+k| ≤ s/2) :
    (I.card : ℝ) ≤ 1+s := by
  by_cases h : I.Nonempty
  case neg => simp only [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero]; positivity
  let a := I.min' h
  let b := I.max' h
  have ha := (abs_le.mp (hi a (I.min'_mem h))).1
  have hb := (abs_le.mp (hi b (I.max'_mem h))).2
  have he : I ⊆ Icc a b := fun i hh => mem_Icc.mpr ⟨I.min'_le _ hh,I.le_max' _ hh⟩
  have ht : a ≤ b := I.min'_le b (I.max'_mem h)
  have hh := card_le_card he
  rw [Int.card_Icc] at hh
  have hz : (I.card:ℤ) ≤ b+1-a := by omega
  have hy : (I.card:ℝ) ≤ b+1-a := by exact_mod_cast hz
  linarith only [ha,hb,hy]

theorem mesh_card (V : Finset (Ring3 m)) {x s : ℝ} (hs : 0 < s)
    (hv : ∀ v ∈ V, ∃ k : ℤ, s * centre v = x + k) :
    (V.card:ℝ) ≤ 1+s := by
  choose! f hf using hv
  have hi : Set.InjOn f ↑V := by
    intro u hu v hh he
    exact centre_injective _ (mul_left_cancel₀ hs.ne'
      (by rw [hf u hu,hf v hh,he]))
  rw [← card_image_of_injOn hi]
  apply integer_card _ (x:=x) hs.le
  intro k hk
  obtain ⟨v,he,rfl⟩ := mem_image.mp hk
  rw [← hf v he,abs_mul,abs_of_pos hs]
  exact (mul_le_mul_of_nonneg_left (centre_bound _) hs.le).trans_eq (by ring)

theorem branches (V : Finset (Ring3 m)) (hh : ∀ v ∈ V, OpenRun d t v)
    (hw : ∀ v ∈ V, advance t r v = w) : (V.card:ℝ) ≤ 1+spread d t r := by
  apply mesh_card V (x:=scaled d w) (spread_pos ..)
  intro v hv
  rw [← hw v hv]
  exact mesh (hh v hv).pos (hh v hv).divides _

theorem last_branches (V : Finset (Ring3 m)) (hh : ∀ v ∈ V, OpenRun d t v)
    (hw : ∀ v ∈ V, advance t r v = 0) : (V.card:ℝ) ≤ spread d t r := by
  have hp : (0:Ring3 m) ∉ V := fun hv => (hh 0 hv).nonzero rfl
  have he (v) (hv : v ∈ insert 0 V) :
      ∃ k : ℤ, spread d t r * centre v = scaled d (0:Ring3 m) + k := by
    rcases mem_insert.mp hv with rfl | hv
    · exact ⟨0,by simp [centre_zero,scaled]⟩
    rw [← hw v hv]
    exact mesh (hh v hv).pos (hh v hv).divides _
  have h := mesh_card _ (spread_pos ..) he
  rw [card_insert_of_notMem hp,Nat.cast_add,Nat.cast_one] at h
  linarith only [h]

end MathFind.Raw
end
end

section
 
noncomputable section
namespace MathFind.Raw
open MathFind.Collision Finset Real
open scoped Classical

variable {m d n t : ℕ} {a M : ℝ} {P : Class m}

def runPay (d t : ℕ) (c : Counts) := pay d c * (1+spread d t c.sum)
def zeroPay (d t : ℕ) (c : Counts) := pay d c * spread d t c.sum

theorem zeroPay_nonneg (d t : ℕ) (c : Counts) : 0 ≤ zeroPay d t c :=
  mul_nonneg (pay_nonneg ..) (spread_pos ..).le

theorem runPay_eq (d t : ℕ) (c : Counts) : runPay d t c = pay d c + zeroPay d t c := by
  simp only [runPay,zeroPay,mul_add,mul_one]

theorem runPay_nonneg (d t : ℕ) (c : Counts) : 0 ≤ runPay d t c := by
  rw [runPay_eq]
  exact add_nonneg (pay_nonneg ..) (zeroPay_nonneg ..)

theorem zeroPay_total (d n : ℕ) :
    ∑ c ∈ book d n, zeroPay d (n*d) c = (2:ℝ)^d * (3/4)^(n*d) := by
  calc
    _ = (∑ c ∈ book d n, pay d c * (3:ℝ)^c.sum) * (2^d/2^(n*d)) := by
      rw [sum_mul]
      exact sum_congr rfl fun c _ => by unfold zeroPay spread; ring
    _ = _ := by rw [pay_transform,show (3+3:ℝ)/4=3/2 by norm_num,div_pow,div_pow,
                    show (4:ℝ)^(n*d) = 2^(n*d)*2^(n*d) by rw [← mul_pow]; norm_num]; ring

theorem runPay_total (d n : ℕ) :
    ∑ c ∈ book d n, runPay d (n*d) c = 1 + (2:ℝ)^d * (3/4)^(n*d) := by
  simp only [runPay_eq,sum_add_distrib,pay_total,zeroPay_total]

theorem fibre_cost {c : Counts} (V : Finset (Ring3 m)) (z : Ring3 m → ℝ)
    {x b : ℝ} (hc : (V.card:ℝ) ≤ b) (hz : ∀ v ∈ V, x ≤ z v) :
    ∑ v ∈ V, cost d 0 c v (z v) ≤ (pay d c * b) * exp (-x) := by
  refine le_trans (sum_le_sum fun v hv => cost_mono d c v le_rfl le_rfl (hz v hv)) ?_
  simp only [cost_zero,sum_const,nsmul_eq_mul]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hc (pay_nonneg ..)) (exp_pos _).le)

theorem Bound.ofRuns (n : ℕ) (x : ℝ) (L : Finset Counts)
    (hP : ∀ c v z, P c v z → c ∈ L ∧ width d c = n*d ∧ OpenRun d (n*d) v ∧ x ≤ z)
    (hM : (∑ c ∈ L, runPay d (n*d) c) * exp (-x) ≤ M) :
    Bound d 0 P M := by
  refine Bound.byCount L (fun c => runPay d (n*d) c * exp (-x))
    (fun _ _ => mul_nonneg (runPay_nonneg ..) (exp_pos _).le)
    (by rw [← sum_mul]; exact hM) (fun _ _ _ h => (hP _ _ _ h).1) ?_
  intro c _ V z w hw hp
  refine fibre_cost V z (branches V (fun v hv => (hP _ _ _ (hp v hv)).2.2.1) (w:=w) ?_)
    (fun v hv => (hP _ _ _ (hp v hv)).2.2.2)
  intro v hv
  rw [← (hP _ _ _ (hp v hv)).2.1]
  exact hw v hv

theorem Bound.ofTerminal (n : ℕ) (x : ℝ)
    (hP : ∀ c v z, P c v z → c ∈ book d n ∧ OpenRun d (n*d) v ∧
      post d c v = 0 ∧ x ≤ z)
    (hM : (2:ℝ)^d * (3/4)^(n*d) * exp (-x) ≤ M) :
    Bound d 0 P M := by
  refine Bound.byCount (book d n) (fun c => zeroPay d (n*d) c * exp (-x))
    (fun _ _ => mul_nonneg (zeroPay_nonneg ..) (exp_pos _).le)
    (by rw [← sum_mul,zeroPay_total]; exact hM) (fun _ _ _ h => (hP _ _ _ h).1) ?_
  intro c hc V z w _ hp
  refine fibre_cost V z (last_branches V (fun v hv => (hP _ _ _ (hp v hv)).2.1) ?_)
    (fun v hv => (hP _ _ _ (hp v hv)).2.2.2)
  intro v hv
  rw [← book_width hc]
  exact (hP _ _ _ (hp v hv)).2.2.1

def lengthClass (P : Class m) (n : ℕ) : Class m :=
  fun c v z => P c v z ∧ c.length = n

theorem Bound.lengths {p : ℕ → ℝ} (hM : 0 ≤ M)
    (hb : ∀ n, Bound d a (lengthClass P n) (p n))
    (hs : ∀ S : Finset ℕ, ∑ n ∈ S, p n ≤ M) : Bound d a P M :=
  Bound.byPieces hM hb hs (fun c _ _ h => ⟨c.length,h,rfl⟩)

theorem Bound.void (d : ℕ) (a : ℝ) (hm : 0 ≤ M) (h : ∀ c v z, ¬P c v z) :
    Bound d a P M := by
  refine ⟨hm,?_⟩
  intro ι S c v z w _ _ hp
  have hh : S = ∅ := eq_empty_iff_forall_notMem.mpr (fun i hi => h _ _ _ (hp i hi))
  rw [hh,sum_empty]
  exact hm

end MathFind.Raw
end
end

section
 
noncomputable section
namespace MathFind.Raw
open Finset Real
open scoped Classical

variable {d n t r : ℕ}

def off (t r : ℕ) : Prop := t > 8*r ∨ t < 2*r

theorem off_lower (h : 8*r ≤ t) : 1 ≤ (1/2:ℝ)^r * (11/10)^t := by
  have he : (2:ℝ)^r ≤ (11/10)^t := by
    calc
      _ ≤ ((11/10:ℝ)^8)^r := pow_le_pow_left₀ (by norm_num) (by norm_num) r
      _ ≤ _ := by rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) h
  rw [div_pow,one_pow,one_div,inv_mul_eq_div]
  exact (one_le_div (by positivity)).mpr he

theorem off_upper (h : t ≤ 2*r) : 1 ≤ (2:ℝ)^r * (3/4)^t := by
  have he : (4/3:ℝ)^t ≤ 2^r := by
    calc
      _ ≤ (4/3:ℝ)^(2*r) := pow_le_pow_right₀ (by norm_num) h
      _ ≤ _ := by rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) (by norm_num) r
  rw [show (3/4:ℝ) = (4/3)⁻¹ by norm_num,inv_pow,← div_eq_mul_inv]
  exact (one_le_div (by positivity)).mpr he

theorem tilted (d n : ℕ) (x y : ℝ) :
    (∑ c ∈ book d n, pay d c * (x^c.sum * y^(n*d))) = ((3+x)/4*y)^(n*d) := by
  simp only [← mul_assoc,← sum_mul,pay_transform,mul_pow]

def atypical (d n : ℕ) := (book d n).filter (fun c => off (n*d) c.sum)

theorem atypical_pay (d n : ℕ) :
    ∑ c ∈ atypical d n, pay d c ≤ 2*(31/32:ℝ)^(n*d) := by
  let g := fun c : Counts => pay d c * ((1/2:ℝ)^c.sum * (11/10)^(n*d))
  let h := fun c : Counts => pay d c * ((2:ℝ)^c.sum * (3/4)^(n*d))
  have hg (c) : 0 ≤ g c := mul_nonneg (pay_nonneg ..) (by positivity)
  have hh (c) : 0 ≤ h c := mul_nonneg (pay_nonneg ..) (by positivity)
  have he (c) (hc : c ∈ atypical d n) : pay d c ≤ g c + h c := by
    rcases (mem_filter.mp hc).2 with H|H
    · exact le_add_of_le_of_nonneg (le_mul_of_one_le_right (pay_nonneg ..)
        (off_lower H.le)) (hh _)
    · exact le_add_of_nonneg_of_le (hg _) (le_mul_of_one_le_right (pay_nonneg ..)
        (off_upper H.le))
  refine (sum_le_sum he).trans ((sum_le_sum_of_subset_of_nonneg
    (show atypical d n ⊆ book d n from filter_subset _ _)
    (fun c _ _ => add_nonneg (hg c) (hh c))).trans ?_)
  unfold g h
  rw [sum_add_distrib,tilted,tilted,two_mul]
  exact add_le_add (pow_le_pow_left₀ (by positivity) (by norm_num) _)
    (pow_le_pow_left₀ (by positivity) (by norm_num) _)

theorem spread_small (ht : 8*d ≤ t) : (2:ℝ)^d * (3/4)^t ≤ (31/32)^t := by
  have h : (2:ℝ)^d ≤ (7/6)^t := by
    calc
      _ ≤ ((7/6:ℝ)^8)^d := pow_le_pow_left₀ (by norm_num) (by norm_num) d
      _ ≤ _ := by rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) ht
  refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (3/4:ℝ)^t)).trans ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

theorem runPay_small (ht : 8*d ≤ n*d) :
    ∑ c ∈ book d n, runPay d (n*d) c ≤ 2 := by
  rw [runPay_total]
  linarith only [(spread_small ht).trans
    (pow_le_one₀ (by norm_num : (0:ℝ) ≤ 31/32) (by norm_num))]

theorem atypical_total (ht : 8*d ≤ n*d) :
    ∑ c ∈ atypical d n, runPay d (n*d) c ≤ 3*(31/32:ℝ)^(n*d) := by
  simp only [runPay_eq,sum_add_distrib]
  have he : ∑ c ∈ atypical d n, zeroPay d (n*d) c ≤ (31/32:ℝ)^(n*d) :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => zeroPay_nonneg ..)).trans
      ((zeroPay_total ..).trans_le (spread_small ht))
  linarith only [he,atypical_pay d n]

theorem decay (t : ℕ) :
    (31/32:ℝ)^t * exp ((t:ℝ)/128) ≤ exp (-(t:ℝ)/64) := by
  rw [← log_le_iff_le_exp (by positivity),log_mul (by positivity) (by positivity),log_pow,log_exp]
  linarith only [mul_le_mul_of_nonneg_left
    (log_le_sub_one_of_pos (by norm_num : (0:ℝ)<31/32)) (Nat.cast_nonneg t),
    Nat.cast_nonneg (α:=ℝ) t]

end MathFind.Raw
end
end

section
 
noncomputable section
namespace MathFind.Raw
open MathFind.Bridge MathFind.Collision Finset Real
open scoped Classical

variable {m d n : ℕ}

theorem half_sum (S : Finset ℕ) : ∑ n ∈ S, (1/2:ℝ)^n ≤ 2 := by
  apply partial_sum (fun i => by positivity) _ S
  intro n
  rw [geom_sum_eq (by norm_num : (1:ℝ)/2 ≠ 1),div_le_iff_of_neg (by norm_num)]
  linarith only [show (0:ℝ) ≤ (1/2)^n by positivity]

theorem decade (hd : 1024 ≤ d) (hn : 1 ≤ n) :
    (31/32:ℝ)^(n*d) * exp (((n*d:ℕ):ℝ)/128) ≤ (1/256)*(1/2)^n := by
  have ht : (1024:ℝ)*n ≤ ((n*d:ℕ):ℝ) := by
    exact_mod_cast (show 1024*n ≤ n*d by rw [Nat.mul_comm 1024]; exact Nat.mul_le_mul_left _ hd)
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h₂ : exp (-1) ≤ 1/2 := by
    rw [exp_neg,inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [add_one_le_exp 1])
  refine (decay _).trans ?_
  calc
    _ ≤ exp (-4)*exp (-4)*exp (-1)^n := by
      rw [← exp_nat_mul,← exp_add,← exp_add,exp_le_exp]
      linarith only [ht,hn']
    _ ≤ _ := mul_le_mul ((mul_le_mul head_cost head_cost (exp_pos _).le
      (by norm_num)).trans (by norm_num)) (pow_le_pow_left₀ (exp_pos _).le h₂ _)
        (by positivity) (by norm_num)

def terminal (m d : ℕ) : Class m := fun c v z =>
  fits d c ∧ OpenRun d (width d c) v ∧ post d c v = 0 ∧
   -(width d c:ℝ)/128 ≤ z

def aberrant (m d : ℕ) : Class m := fun c v z =>
  fits d c ∧ OpenRun d (width d c) v ∧ 8*d ≤ width d c ∧
   off (width d c) c.sum ∧ -(width d c:ℝ)/128 ≤ z

theorem terminal_bound (hd : 1024 ≤ d) (m : ℕ) :
    Bound d 0 (terminal m d) ((2:ℝ)^d) := by
  let p := fun n : ℕ => (2:ℝ)^d * (1/256) * (1/2)^n
  refine Bound.lengths (by positivity) (p:=p) ?_ ?_
  · intro n
    by_cases hn : n = 0
    · subst n
      apply Bound.void _ _ (by unfold p; positivity)
      rintro c v _ ⟨⟨_,ho,_⟩,hc⟩
      have hh := ho.pos
      rw [width,hc] at hh
      omega
    apply Bound.ofTerminal n (-((n*d:ℕ):ℝ)/128)
    · rintro c v z ⟨⟨hf,ho,hw,hz⟩,hc⟩
      rw [width,hc] at ho hz
      exact ⟨book_mem.mpr ⟨hc,hf⟩,ho,hw,hz⟩
    · unfold p
      rw [neg_div,neg_neg,mul_assoc,mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num : (3/4:ℝ) ≤ 31/32) _)
        (exp_pos _).le).trans (decade hd (by omega))
  · intro S
    unfold p
    rw [← mul_sum,mul_assoc]
    exact mul_le_of_le_one_right (by positivity) (by linarith only [half_sum S])

theorem aberrant_bound (hd : 1024 ≤ d) (m : ℕ) :
    Bound d 0 (aberrant m d) (1/16) := by
  let p := fun n : ℕ => (3:ℝ)*(1/256)*(1/2)^n
  refine Bound.lengths (by norm_num) (p:=p) ?_ ?_
  · intro n
    by_cases ht : 8*d ≤ n*d
    case neg =>
      apply Bound.void _ _ (by unfold p; positivity)
      rintro c v _ ⟨⟨_,_,hh,_⟩,hc⟩
      exact ht (by simpa only [width,hc] using hh)
    have hn : 1 ≤ n := by by_contra! he; rw [show n = 0 by omega] at ht; omega
    apply Bound.ofRuns n (-((n*d:ℕ):ℝ)/128) (atypical d n)
    · rintro c v z ⟨⟨hf,ho,_,hh,hz⟩,hc⟩
      rw [width,hc] at ho hh hz
      exact ⟨mem_filter.mpr ⟨book_mem.mpr ⟨hc,hf⟩,hh⟩,by rw [width,hc],ho,hz⟩
    · unfold p
      refine (mul_le_mul_of_nonneg_right (atypical_total ht) (exp_pos _).le).trans ?_
      rw [neg_div,neg_neg,mul_assoc,mul_assoc]
      exact mul_le_mul_of_nonneg_left (decade hd hn) (by norm_num)
  · intro S
    unfold p
    rw [← mul_sum]
    linarith only [half_sum S]

end MathFind.Raw
end
end

section
 
noncomputable section
namespace MathFind.Raw
open MathFind.Signed Finset Real
open scoped Classical

def mixed (d : ℕ) (c : Counts) : Prop := ∀ j ∈ c, 0 < j ∧ j < d
def pureBook (d n : ℕ) := (book d n).filter (fun c => ¬mixed d c)
def badTilt (d : ℕ) (x : ℝ) (c : Counts) := if mixed d c then 0 else pay d c*x^c.sum
def rowTilt (d : ℕ) (x : ℝ) (j : ℕ) := rowMass d j*x^j
def badHead (d : ℕ) (x : ℝ) (j : ℕ) := if 0 < j ∧ j < d then 0 else rowTilt d x j

variable {d n : ℕ} {x : ℝ}

theorem rowTilt_nonneg (d : ℕ) (hx : 0 ≤ x) (j : ℕ) : 0 ≤ rowTilt d x j :=
  mul_nonneg (row_nonneg ..) (pow_nonneg hx _)

theorem badHead_total (d : ℕ) (hx : 0 ≤ x) (hy : x ≤ 3) :
    ∑ j ∈ range (d+1), badHead d x j ≤ 2*(3/4:ℝ)^d := by
  have ht : rowTilt d x d ≤ (3/4:ℝ)^d := by
    simp only [rowTilt,rowMass,Nat.choose_self,Nat.cast_one,one_mul,mul_assoc]
    rw [← mul_pow]
    exact mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (by positivity) (by linarith only [hy]))
  have hz : rowTilt d x 0 = (3/4:ℝ)^d := by simp [rowTilt,rowMass]
  have hh (j) (hj : j ∈ range (d+1)) : badHead d x j ≤
      (if j=0 then rowTilt d x 0 else 0) + (if j=d then rowTilt d x d else 0) := by
    have := mem_range.mp hj
    unfold badHead
    split
    · split_ifs <;> exact add_nonneg (by first | exact rowTilt_nonneg _ hx _ | exact le_rfl)
        (by first | exact rowTilt_nonneg _ hx _ | exact le_rfl)
    next he =>
      rcases show j=0 ∨ j=d by omega with rfl|rfl
      · rw [ite_eq_left rfl]
        exact le_add_of_nonneg_right (by split <;> first | exact le_refl _ | exact rowTilt_nonneg _ hx _)
      · rw [ite_eq_left rfl]
        exact le_add_of_nonneg_left (by split <;> first | exact le_refl _ | exact rowTilt_nonneg _ hx _)
  refine (sum_le_sum hh).trans ?_
  rw [sum_add_distrib]
  simp only [sum_ite_eq',mem_range,Nat.lt_succ_self,Nat.zero_lt_succ,↓reduceIte,hz]
  linarith only [ht]

theorem badTilt_step (d : ℕ) (hx : 0 ≤ x) (j : ℕ) (c : Counts) :
    badTilt d x (j::c) ≤ badHead d x j * (pay d c*x^c.sum) + rowTilt d x j * badTilt d x c := by
  have hh : mixed d (j::c) ↔ (0 < j ∧ j < d) ∧ mixed d c := by simp [mixed]
  have hp := mul_nonneg (rowTilt_nonneg d hx j)
    (mul_nonneg (pay_nonneg d c) (pow_nonneg hx c.sum))
  have ht : pay d (j::c)*x^(j::c).sum = rowTilt d x j * (pay d c*x^c.sum) := by
    rw [pay_cons,List.sum_cons,pow_add,rowTilt]; ring
  simp only [badTilt,badHead,hh,ht]
  by_cases h₁ : 0<j ∧ j<d <;> by_cases h₂ : mixed d c <;>
    simp [h₁,h₂]; linarith only [hp]

theorem pure_tilt (d n : ℕ) (hx : 0 ≤ x) (hy : x ≤ 3) :
    (∑ c ∈ pureBook d n, pay d c*x^c.sum) * ((3+x)/4)^d ≤
      (n:ℝ) * (2*(3/4)^d) * ((3+x)/4)^(n*d) := by
  have he : (∑ c ∈ pureBook d n, pay d c*x^c.sum) =
      ∑ c ∈ book d n, badTilt d x c := by simp [pureBook,sum_filter,badTilt]
  rw [he]
  clear he
  induction n with
  | zero => simp [book,badTilt,mixed]
  | succ n ih =>
    let y := (3+x)/4
    have hn : 0 ≤ y^d := by unfold y; positivity
    have ht : ∑ c ∈ book d (n+1), badTilt d x c ≤
        2*(3/4:ℝ)^d * y^(n*d) + y^d * ∑ c ∈ book d n, badTilt d x c := by
      rw [book_sum]
      refine (sum_le_sum (fun j _ => sum_le_sum (fun c _ => badTilt_step d hx j c))).trans ?_
      simp only [sum_add_distrib,← mul_sum,← sum_mul,pay_transform]
      have hr : ∑ j ∈ range (d+1), rowTilt d x j = y^d := row_transform d x
      rw [hr]
      exact add_le_add (mul_le_mul_of_nonneg_right (badHead_total d hx hy) (by positivity)) le_rfl
    refine (mul_le_mul_of_nonneg_right ht hn).trans ?_
    rw [mul_comm (y^d),add_mul,Nat.succ_mul,pow_add,Nat.cast_add,Nat.cast_one]
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right ih hn)).trans_eq (by unfold y; ring)
end MathFind.Raw
end
end

section
 
noncomputable section
namespace MathFind.Raw
open MathFind.Bridge MathFind.Collision Finset Real
open scoped Classical

variable {d n t T : ℕ}

theorem pure_normal (d n : ℕ) :
    (∑ c ∈ pureBook d n, pay d c) ≤ (n:ℝ) * (2*(3/4)^d) := by
  simpa [show (3+1:ℝ)/4=1 by norm_num] using pure_tilt d n
    (by norm_num : (0:ℝ) ≤ 1) (by norm_num)

theorem pure_ternary (ht : d ≤ n*d) :
    ∑ c ∈ pureBook d n, zeroPay d (n*d) c ≤ (n:ℝ) * (2*(3/4)^d) := by
  have hh := pure_tilt d n (by norm_num : (0:ℝ) ≤ 3) (by norm_num)
  rw [show (3+3:ℝ)/4=3/2 by norm_num] at hh
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < (3/2)^d)
  rw [show (∑ c ∈ pureBook d n, zeroPay d (n*d) c) =
     (∑ c ∈ pureBook d n, pay d c*3^c.sum)*(2^d/2^(n*d)) by
       rw [sum_mul]
       exact sum_congr rfl fun c _ => by unfold zeroPay spread; ring]
  rw [mul_right_comm]
  refine (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (2:ℝ)^d/2^(n*d))).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have he : (3/2:ℝ)^(n*d)*(2^d/2^(n*d)) = (3/4)^(n*d)*2^d := by
    rw [div_pow,div_pow,show (4:ℝ)^(n*d) = 2^(n*d)*2^(n*d) by rw [← mul_pow]; norm_num]
    ring
  rw [he]
  refine (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num) ht)
      (by positivity : 0 ≤ (2:ℝ)^d)).trans_eq ?_
  rw [← mul_pow]; norm_num

theorem pure_runs (ht : d ≤ n*d) :
    ∑ c ∈ pureBook d n, runPay d (n*d) c ≤ 4*n*(3/4:ℝ)^d := by
  simp only [runPay_eq,sum_add_distrib]
  linarith only [pure_normal d n,pure_ternary ht]

structure Tiny (d T : ℕ) : Prop where
  wide : 1024 ≤ d
  pos : 0 < T
  log : Real.log (T:ℝ) ≤ (d:ℝ)/64

theorem Tiny.pure_charge (h : Tiny d T) :
    (T:ℝ)*(4*T*(3/4:ℝ)^d*exp ((d:ℝ)/16)) ≤ 1/16 := by
  have hp := h.pos
  refine le_trans ?_ head_cost
  rw [← log_le_iff_le_exp (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_exp,log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow]
  linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4),
    mul_le_mul_of_nonneg_left
      (log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3/4)) (Nat.cast_nonneg d),
    h.log,show (1024:ℝ) ≤ d by exact_mod_cast h.wide]

theorem Tiny.mixed_charge (h : Tiny d T) :
    (T:ℝ)*(2*2^d*exp (-2*d)) ≤ 1/16 := by
  have hp := h.pos
  refine le_trans ?_ head_cost
  rw [← log_le_iff_le_exp (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_exp,log_mul (by positivity) (by positivity),
    log_pow]
  have hl := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  linarith only [hl,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg d),h.log,
    show (1024:ℝ) ≤ d by exact_mod_cast h.wide]

end MathFind.Raw
end
end

section
 
noncomputable section
namespace MathFind.Raw
open MathFind.Bridge MathFind.Collision Finset Real
open scoped Classical

variable {m d n T : ℕ} {a M N : ℝ} {P : Class m}

theorem Bound.finiteLengths (T : ℕ) (hM : 0 ≤ M) (hm : T*M ≤ N)
    (ht : ∀ c v z, P c v z → c.length < T)
    (hb : ∀ n < T, Bound d a (lengthClass P n) M) :
    Bound d a P N := by
  refine Bound.byPieces ((mul_nonneg (Nat.cast_nonneg _) hM).trans hm)
    (fun i : Fin T => hb _ i.isLt) ?_ (fun c _ _ h => ⟨⟨c.length,ht _ _ _ h⟩,h,rfl⟩)
  intro S
  refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _ => hM)) ?_
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using hm

def unmarked (m d T : ℕ) : Class m := fun c v z =>
  fits d c ∧ OpenRun d (width d c) v ∧ width d c < T ∧ ¬mixed d c ∧ -(d:ℝ)/16 ≤ z

def recorded (m d T : ℕ) : Class m := fun c v z =>
  fits d c ∧ OpenRun d (width d c) v ∧ width d c < T ∧ 2*(d:ℝ) ≤ z

theorem width_ge (hd : 0 < d) (c : Counts) : c.length ≤ width d c :=
  Nat.le_mul_of_pos_right _ hd

theorem unmarked_bound (h : Tiny d T) (m : ℕ) :
    Bound d 0 (unmarked m d T) (1/16) := by
  have hd : 0 < d := (by norm_num : 0 < 1024).trans_le h.wide
  refine Bound.finiteLengths T (by positivity) h.pure_charge
    (fun c _ _ hh => (width_ge hd c).trans_lt hh.2.2.1) ?_
  intro n hn
  by_cases ht : d ≤ n*d
  case neg =>
    apply Bound.void _ _ (by positivity)
    rintro c _ _ ⟨⟨_,ho,_⟩,hc⟩
    exact ht (by simpa only [width,hc] using ho.pos)
  apply Bound.ofRuns n (-(d:ℝ)/16) (pureBook d n)
  · rintro c _ _ ⟨⟨hf,ho,_,hp,hz⟩,hc⟩
    rw [width,hc] at ho
    exact ⟨mem_filter.mpr ⟨book_mem.mpr ⟨hc,hf⟩,hp⟩,by rw [width,hc],ho,hz⟩
  · rw [neg_div,neg_neg]
    exact mul_le_mul_of_nonneg_right ((pure_runs ht).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr hn.le) (by norm_num)) (by positivity))) (exp_pos _).le

theorem recorded_bound (h : Tiny d T) (m : ℕ) :
    Bound d 0 (recorded m d T) (1/16) := by
  have hd : 0 < d := (by norm_num : 0 < 1024).trans_le h.wide
  refine Bound.finiteLengths T (by positivity) h.mixed_charge
    (fun c _ _ hh => (width_ge hd c).trans_lt hh.2.2.1) ?_
  intro n _
  apply Bound.ofRuns n (2*(d:ℝ)) (book d n)
  · rintro c _ _ ⟨⟨hf,ho,_,hz⟩,hc⟩
    rw [width,hc] at ho
    exact ⟨book_mem.mpr ⟨hc,hf⟩,by rw [width,hc],ho,hz⟩
  · rw [runPay_total,neg_mul]
    refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
    have he : (2:ℝ)^d*(3/4)^(n*d) ≤ 2^d :=
      mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
    linarith only [he,one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=d)]

end MathFind.Raw
end
end

section
 
noncomputable section
namespace MathFind.Raw
open MathFind.Signed Ternary.Shortcut.Growth Real

def peak (a : ℕ) := rowMass (4*a) a
def numer (x : ℝ) := 9*(4*x+1)*(4*x+2)*(4*x+3)
def denom (x : ℝ) := 64*(3*x+1)*(3*x+2)*(x+1)

theorem atom_term {a j : ℕ} (h : j ≤ 4*a) :
    rowMass (4*a) j = (term a j : ℝ) / 4^(4*a) := by
  simp only [rowMass,term,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,div_pow,one_pow]
  rw [show (3:ℝ)^(4*a)=3^(4*a-j)*3^j by rw [← pow_add,Nat.sub_add_cancel h]]
  field_simp

theorem peak_max {a j : ℕ} (h : j ≤ 4*a) : rowMass (4*a) j ≤ peak a := by
  rw [peak,atom_term h,atom_term (show a ≤ 4*a by omega)]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (modal h)) (by positivity)

theorem coefficient_step (a : ℕ) :
    (4*(a+1)).choose (a+1) * ((a+1)*(3*a+1)*(3*a+2)*(3*a+3)) =
    (4*a).choose a * ((4*a+1)*(4*a+2)*(4*a+3)*(4*a+4)) := by
  have h₁ := Nat.choose_mul_factorial_mul_factorial (show a ≤ 4*a by omega)
  have h₂ := Nat.choose_mul_factorial_mul_factorial (show a+1 ≤ 4*(a+1) by omega)
  rw [show 4*a-a=3*a by omega] at h₁
  rw [show 4*(a+1)-(a+1)=3*a+3 by omega,
    Nat.factorial_succ a,Nat.factorial_succ (3*a+2),Nat.factorial_succ (3*a+1),
    Nat.factorial_succ (3*a),show 4*(a+1)=4*a+4 by omega,Nat.factorial_succ (4*a+3),
    Nat.factorial_succ (4*a+2),Nat.factorial_succ (4*a+1),Nat.factorial_succ (4*a),← h₁] at h₂
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Nat.factorial_pos a) (Nat.factorial_pos (3*a)))
  rw [show 4*(a+1)=4*a+4 by omega]
  ring_nf at h₂ ⊢
  exact h₂

theorem peak_step (a : ℕ) : denom a * peak (a+1) = numer a * peak a := by
  have ht : ((4*(a+1)).choose (a+1):ℝ) * (((a:ℝ)+1)*(3*a+1)*(3*a+2)*(3*a+3)) =
      ((4*a).choose a:ℝ) * ((4*(a:ℝ)+1)*(4*a+2)*(4*a+3)*(4*a+4)) := by
    exact_mod_cast coefficient_step a
  have he : ((4*(a+1)).choose (a+1):ℝ) * ((3*(a:ℝ)+1)*(3*a+2)*(3*a+3)) =
      ((4*a).choose a:ℝ) * ((4*(a:ℝ)+1)*(4*a+2)*(4*a+3)*4) := by
    apply mul_left_cancel₀ (by positivity : ((a:ℝ)+1) ≠ 0)
    linear_combination ht
  unfold peak rowMass denom numer
  rw [show (3/4:ℝ)^(4*(a+1)) = (3/4)^(4*a)*(3/4)^4 by rw [← pow_add]; congr 1,
     pow_succ (1/3:ℝ)]
  linear_combination (64/9 * (3/4)^(4*a) * (3/4)^4 * (1/3)^a) * he

theorem peak_poly {x : ℝ} (h : 0 ≤ x) :
    (x+2)*numer x^2 ≤ (x+1)*denom x^2 := by
  rw [← sub_nonneg,numer,denom]
  ring_nf
  positivity

theorem peak_square (a : ℕ) : ((a:ℝ)+1)*peak a^2 ≤ 1 := by
  induction a with
  | zero => norm_num [peak,rowMass]
  | succ a ih =>
    have hd : 0 < denom a := by unfold denom; positivity
    rw [Nat.cast_succ,add_assoc,show (1:ℝ)+1=2 by norm_num]
    apply le_of_mul_le_mul_left _ (pow_pos hd 2)
    rw [mul_left_comm,← mul_pow,peak_step,mul_pow,← mul_assoc]
    refine (mul_le_mul_of_nonneg_right (peak_poly (Nat.cast_nonneg a)) (sq_nonneg _)).trans ?_
    rw [mul_comm ((a:ℝ)+1),mul_assoc]
    exact mul_le_mul_of_nonneg_left ih (sq_nonneg _)

end MathFind.Raw
end
end

section
 
noncomputable section
namespace MathFind.Raw
open MathFind.Signed MathFind.Full MathFind.Collision Finset Real

variable {d t m k p r : ℕ} {b : Step} {w v u : Ring3 m}

def age (t : ℕ) := 1+log (1+(t:ℝ))

theorem age_pos (t : ℕ) : 0 < age t := by
  exact add_pos_of_pos_of_nonneg one_pos (log_nonneg (by simp))

theorem age_le (t : ℕ) : age t ≤ 1+t := by
  exact add_le_add le_rfl (by linarith only [log_le_sub_one_of_pos (by positivity : 0 < 1+(t:ℝ))])

theorem atom_square (ht : 4 ∣ t) (hr : r ≤ t) :
    (t:ℝ)*rowMass t r ^ 2 ≤ 4 := by
  obtain ⟨a,rfl⟩ := ht
  have h := pow_le_pow_left₀ (row_nonneg ..) (peak_max hr) 2
  push_cast
  linarith only [peak_square a,mul_le_mul_of_nonneg_left h (Nat.cast_nonneg a),
    sq_nonneg (peak a)]

theorem atom_small (ht : 4 ∣ t) (hr : r ≤ t) (hp : 2^(64*p) ≤ t) :
    rowMass t r * (2:ℝ)^(32*p) ≤ 2 := by
  apply le_of_pow_le_pow_left₀ (n:=2) (by norm_num) (by norm_num)
  rw [mul_pow,← pow_mul,show 32*p*2 = 64*p by omega,mul_comm]
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hp : (2:ℝ)^(64*p) ≤ t)
    (sq_nonneg _)).trans ((atom_square ht hr).trans (by norm_num))

theorem age_log (t : ℕ) : age t ≤ 1+((Nat.log 2 t:ℝ)+1)*log 2 := by
  have hh : 1+(t:ℝ) ≤ 2^(Nat.log 2 t+1) := by
    exact_mod_cast (show 1+t ≤ 2^(Nat.log 2 t+1) by
      have := Nat.lt_pow_succ_log_self (by decide : 1 < (2:ℕ)) t; omega)
  have he := log_le_log (by positivity) hh
  rw [log_pow,Nat.cast_add,Nat.cast_one] at he
  exact add_le_add le_rfl he

theorem age_band (h : Eligible k b) (hp : unitSize (ht b) = p) :
    exp (age b.t / 256) ≤ (2:ℝ)^p := by
  have hh := (unitSize_bound h.lower).2
  rw [hp] at hh
  have h₁ : (ht b:ℝ)+1 ≤ 128*p := by exact_mod_cast hh
  have h₂ : (1:ℝ) ≤ p := by rw [← hp]; exact_mod_cast unitSize_pos (ht b)
  have h₃ := mul_le_mul_of_nonneg_right h₁ (log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  have h₄ := mul_le_mul_of_nonneg_left half_log_two (Nat.cast_nonneg p)
  rw [← le_log_iff_exp_le (by positivity),log_pow]
  unfold ht at h₃
  linarith only [age_log b.t,h₂,h₃,h₄]

theorem age_ht (h : 1 ≤ ht b) : age b.t ≤ 3*(ht b:ℝ) := by
  have hh : (1:ℝ) ≤ ht b := by exact_mod_cast h
  have he := mul_le_mul_of_nonneg_left
    (log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2))
    (show 0 ≤ (ht b:ℝ)+1 by positivity)
  unfold ht at *
  linarith only [age_log b.t,hh,he]

theorem motion_unique (h : Motion d (scaled d w) b (scaled d v))
    (g : Motion d (scaled d w) b (scaled d u)) : v = u :=
  scaled_injective d m (mul_left_cancel₀ (by positivity : (3:ℝ)^b.r ≠ 0)
    (h.link.trans g.link.symm))

structure Tick (d k : ℕ) (c : Counts) (v : Ring3 m) (z : ℝ) (b : Step) : Prop where
  fit : fits d c
  time : b.t = width d c
  rank : b.r = c.sum
  reg : regular b
  elig : Eligible k b
  motion : Motion d (scaled d (post d c v)) b (scaled d v)
  witness : ∃ s y, Tape d (scaled d v) s y ∧ Lit b s
  price : -age b.t / 256 ≤ z

def awake (m d k : ℕ) : Class m := fun c v z => ∃ b, Tick d k c v z b

theorem Tick.pay {c : Counts} {z : ℝ} (h : Tick d k c v z b) (hp : unitSize (ht b) = p) :
    cost d 0 c v z ≤ MathFind.Raw.pay d c * (2:ℝ)^p := by
  rw [cost_zero]
  exact mul_le_mul_of_nonneg_left ((exp_le_exp.mpr
    (show -z ≤ age b.t / 256 by linarith only [h.price])).trans (age_band h.elig hp))
    (pay_nonneg ..)

end MathFind.Raw
end
end

section
 
noncomputable section
namespace MathFind.Raw
open MathFind.Signed MathFind.Full MathFind.Collision Finset Real
open scoped Classical

variable {d m k p i : ℕ} {b : Step} {w : Ring3 m}

theorem fixed_tick (hd : 0 < d) {ι : Type} (S : Finset ι)
    (c : ι → Counts) (v : ι → Ring3 m) (z : ι → ℝ)
    (hi : Set.InjOn (fun j => (c j,v j)) ↑S)
    (hw : ∀ j ∈ S, post d (c j) (v j) = w)
    (hh : ∀ j ∈ S, Tick d k (c j) (v j) (z j) b)
    (hp : unitSize (ht b) = p) :
    ∑ j ∈ S, cost d 0 (c j) (v j) (z j) ≤ rowMass b.t b.r * (2:ℝ)^p := by
  by_cases hs : S.Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp hs,sum_empty]
    exact mul_nonneg (row_nonneg ..) (by positivity)
  obtain ⟨l,hl⟩ := hs
  have hb := hh l hl
  have ht : b.t/d*d = b.t := Nat.div_mul_cancel (hb.time.symm ▸ dvd_mul_left d (c l).length)
  have hm (j) (hj : j ∈ S) : Motion d (scaled d w) b (scaled d (v j)) := by
    rw [← hw _ hj]; exact (hh j hj).motion
  have hc : Set.InjOn c ↑S := fun _ h₁ _ h₂ he =>
    hi h₁ h₂ (Prod.ext he (motion_unique (hm _ h₁) (hm _ h₂)))
  have hf : ∑ j ∈ S, pay d (c j) ≤ rowMass b.t b.r := by
    rw [← sum_image hc,← ht]
    apply pay_at_any
    rintro e he
    obtain ⟨j,hj,rfl⟩ := mem_image.mp he
    exact ⟨width_book hd (hh j hj).fit (hh j hj).time.symm,(hh j hj).rank.symm⟩
  refine (sum_le_sum fun j hj => (hh j hj).pay hp).trans ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right hf (by positivity)

def inBand (m d k p i : ℕ) : Class m := fun c v z =>
  ∃ b, Tick d k c v z b ∧ unitSize (ht b) = p ∧ lane (ht b) = i

theorem band_peak (h4 : 4 ∣ d) {v : Ring3 m} {c : Counts} {z : ℝ}
    (h : Tick d k c v z b) (hp : unitSize (ht b) = p) :
    rowMass b.t b.r * (2:ℝ)^p ≤ 2/2^(31*p) := by
  have ht : 4 ∣ b.t := h.time.symm ▸ dvd_mul_of_dvd_right h4 c.length
  have hn := (unitSize_bound h.elig.lower).1
  have hu : b.t ≠ 0 := by
    intro hh
    have := h.elig.lower
    simp [MathFind.Full.ht,hh] at this
  rw [hp] at hn
  have hl : 2^(64*p) ≤ b.t := (pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) hn).trans
    (Nat.pow_log_le_self _ hu)
  rw [le_div_iff₀ (by positivity),mul_assoc,← pow_add,show p+31*p=32*p by omega]
  exact atom_small ht h.motion.hits hl

theorem band_bound (hd : 0 < d) (h4 : 4 ∣ d) (hK : d ≤ 2^(2^k))
    (m p i : ℕ) :
    Bound d 0 (inBand m d k p i) (2/2^(13*p)) := by
  refine ⟨by positivity,?_⟩
  intro ι S c v z w hi hw hh
  by_cases hs : S.Nonempty
  case neg => rw [not_nonempty_iff_eq_empty.mp hs,sum_empty]; positivity
  have : Nonempty Step := ⟨⟨0,0,0⟩⟩
  choose! u hu using hh
  let R := S.image u
  have ht (b) (hb : b ∈ R) : ∃ j ∈ S,
      Tick d k (c j) (v j) (z j) b ∧ unitSize (ht b) = p ∧ lane (ht b) = i := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    exact ⟨j,hj,hu j hj⟩
  obtain ⟨j,hj⟩ := hs
  obtain ⟨h₀,hp,_⟩ := hu j hj
  have hpos : 0 < p := hp ▸ unitSize_pos _
  have hpk : 2^k ≤ p := by
    rw [← hp]
    exact pow_le_pow_right₀ (by decide) (band_ge h₀.elig)
  have hc : R.card ≤ 2^(18*p) := by
    apply branch_bound (x:=scaled d w) (i:=i) hpos hpk hK
    intro b hb
    obtain ⟨j,hj,h,hp,hi⟩ := ht b hb
    obtain ⟨s,y,hs,hf⟩ := h.witness
    exact ⟨h.reg,hp,hi,h.elig,_,s,y,by rw [← hw _ hj]; exact h.motion,hs,hf⟩
  have he (b) (hb : b ∈ R) :
      ∑ j ∈ S with u j=b, cost d 0 (c j) (v j) (z j) ≤ 2/2^(31*p) := by
    obtain ⟨l,hl,h,hp,_⟩ := ht b hb
    refine le_trans (fixed_tick (k:=k) hd _ c v z
      (hi.mono (filter_subset _ _)) (fun j hj => hw j (mem_filter.mp hj).1) ?_ hp)
        (band_peak h4 h hp)
    intro j hj
    obtain ⟨hj',rfl⟩ := mem_filter.mp hj
    exact (hu j hj').1
  rw [← sum_fiberwise_of_maps_to (fun j hj => mem_image_of_mem u hj)]
  refine (sum_le_sum he).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (by exact_mod_cast hc : (R.card:ℝ) ≤ 2^(18*p))
    (by positivity : (0:ℝ) ≤ 2/2^(31*p))).trans_eq ?_
  rw [show 31*p=18*p+13*p by omega,pow_add]
  field_simp

end MathFind.Raw
end
end

section
 
noncomputable section
namespace MathFind.Raw
open MathFind.Full MathFind.Bridge MathFind.Collision Finset Real
open scoped Classical

variable {d m k p i t : ℕ}

def atUnit (m d k p : ℕ) : Class m := fun c v z =>
  ∃ i : Fin 64, inBand m d k p i.val c v z

theorem unit_bound (hd : 0 < d) (h4 : 4 ∣ d) (hK : d ≤ 2^(2^k))
    (m p : ℕ) :
    Bound d 0 (atUnit m d k (p+1)) ((1/64)*(1/2)^p) := by
  refine Bound.byPieces (by positivity) (fun i : Fin 64 => band_bound hd h4 hK m (p+1) i)
    ?_ (fun _ _ _ h => h)
  intro S
  refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ S)
    (fun _ _ _ => by positivity)) ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,one_div,one_div,inv_pow]
  have he : (2:ℝ)^(p+13) ≤ 2^(13*(p+1)) := pow_le_pow_right₀ (by norm_num) (by omega)
  rw [pow_add] at he
  field_simp
  push_cast
  linarith only [he]

theorem awake_bound (hd : 0 < d) (h4 : 4 ∣ d) (hK : d ≤ 2^(2^k)) (m : ℕ) :
    Bound d 0 (awake m d k) (1/16) := by
  refine Bound.byPieces (by norm_num) (unit_bound hd h4 hK m) ?_ ?_
  · intro S
    rw [← mul_sum]
    linarith only [half_sum S]
  · rintro c v z ⟨b,h⟩
    exact ⟨unitSize (ht b)-1,⟨lane _,(lane_bound h.elig.lower).1⟩,b,h,
      (Nat.sub_add_cancel (unitSize_pos _)).symm,rfl⟩

def posted (m d : ℕ) : Class m := fun c v z =>
  fits d c ∧ OpenRun d (width d c) v ∧ 8*d ≤ width d c ∧ 8*age (width d c) ≤ z

theorem label_mono {i j : ℕ} (h : i ≤ j) : label i ≤ label j :=
  mul_le_mul_of_nonneg_left
    (log_le_log (by positivity) (add_le_add le_rfl (Nat.cast_le.mpr h))) (by norm_num)

theorem label_le (t : ℕ) : 8 + label t ≤ 8*age t := by
  unfold label age
  linarith only [log_nonneg (by simp : 1 ≤ 1+(t:ℝ))]

theorem posted_bound (hd : 0 < d) (m : ℕ) : Bound d 0 (posted m d) (1/16) := by
  let F := fun n : ℕ => (fun c (v : Ring3 m) (z : ℝ) =>
    c ∈ book d n ∧ OpenRun d (n*d) v ∧ 8*d ≤ n*d ∧ 8 ≤ z : Class m)
  have hb (n) : Bound d 0 (F n) (2*exp (-8)) := by
    by_cases ht : 8*d ≤ n*d
    case neg => exact Bound.void _ _ (by positivity) (fun _ _ _ h => ht h.2.2.1)
    refine Bound.ofRuns n 8 (book d n) ?_
      (mul_le_mul_of_nonneg_right (runPay_small ht) (exp_pos _).le)
    exact fun _ _ _ h => ⟨h.1,book_width h.1,h.2.1,h.2.2.2⟩
  refine (Bound.labels le_rfl hb (P:=posted m d) ?_).weaken ?_
  · rintro c v z ⟨hf,ho,ht,hz⟩
    exact ⟨c.length,8,⟨in_book hf,ho,ht,le_rfl⟩,
      (add_le_add le_rfl (label_mono (width_ge hd c))).trans ((label_le _).trans hz)⟩

  · rw [show (-8:ℝ) = -4 + -4 by norm_num,exp_add]
    linarith only [mul_le_mul head_cost head_cost (exp_pos _).le (by norm_num)]

def longRow (m d k : ℕ) : Class m := fun c v z =>
  awake m d k c v z ∨ posted m d c v z

theorem longRow_bound (hd : 0 < d) (h4 : 4 ∣ d) (hK : d ≤ 2^(2^k)) (m : ℕ) :
    Bound d 0 (longRow m d k) (1/8) :=
  ((awake_bound hd h4 hK m).union (posted_bound hd m)
    (R:=longRow m d k) (fun _ _ _ h => h)).weaken (by norm_num)

def rowFee (lit : Prop) (t : ℕ) [Decidable lit] : ℝ := if lit then 0 else 16*age t

theorem longRow_fee (c : Counts) (v : Ring3 m) (b : Step) (s : List Step) (y : ℝ)
    (hf : fits d c) (ho : OpenRun d (width d c) v)
    (ht : b.t = width d c) (hr : b.r = c.sum) (he : Eligible k b) (hg : regular b)
    (hw : 8*d ≤ b.t) (hm : Motion d (scaled d (post d c v)) b (scaled d v))
    (hs : Tape d (scaled d v) s y) :
    longRow m d k c v (rowFee (Lit b s) b.t - age b.t / 256) := by
  unfold rowFee
  split
  next hl =>
    exact Or.inl ⟨b,hf,ht,hr,hg,he,hm,⟨s,y,hs,hl⟩,by linarith⟩
  next =>
    exact Or.inr ⟨hf,ho,ht ▸ hw,by rw [← ht]; linarith only [age_pos b.t]⟩

end MathFind.Raw
end
end

section
 
noncomputable section
namespace MathFind.Raw
open MathFind.Collision MathFind.Prefix Finset Real

def wave (x : ℝ) (a : ℕ) := Complex.exp (((x*a*(2*π):ℝ):ℂ)*Complex.I)

theorem wave_norm (x : ℝ) (a : ℕ) : ‖wave x a‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem wave_add (x : ℝ) (a b : ℕ) : wave x (a+b) = wave x a * wave x b := by
  unfold wave
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem wave_diff {x : ℝ} {a b k : ℕ} (he : wave x a = wave x b) (hk : a = b+k) :
    ∃ n : ℤ, x*k = n := by
  rw [hk,wave_add] at he
  have h : wave x k = 1 := mul_left_cancel₀ (Complex.exp_ne_zero _)
    (he.trans (mul_one _).symm)
  obtain ⟨n,hn⟩ := Complex.exp_eq_one_iff.mp h
  have he' : (x:ℂ) * (k:ℂ) = (n:ℂ) := by
    apply mul_right_cancel₀ (show (2*π*Complex.I:ℂ) ≠ 0 by
      exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr pi_ne_zero))
        Complex.I_ne_zero)
    push_cast at hn
    exact (by ring_nf at hn ⊢; exact hn)
  exact ⟨n,by exact_mod_cast he'⟩

theorem unit_pair {z w : ℂ} (hz : ‖z‖=1) (hw : ‖w‖=1) (hh : 2 ≤ ‖z+w‖) : z=w := by
  have he : ‖z+w‖^2 + ‖z-w‖^2 = 2*‖z‖^2+2*‖w‖^2 := by
    simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.add_re,Complex.add_im,
      Complex.sub_re,Complex.sub_im]
    ring
  rw [hz,hw] at he
  have ht := pow_le_pow_left₀ (by norm_num) hh 2
  have ho : ‖z-w‖^2 = 0 := le_antisymm (by linarith only [he,ht]) (sq_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp ho))

theorem phase_lock {I : Finset ℕ} {x : ℝ}
    (h : (I.card:ℝ) ≤ ‖∑ a ∈ I, wave x a‖) {a b : ℕ} (ha : a ∈ I) (hb : b ∈ I) :
    wave x a = wave x b := by
  by_cases he : b=a
  · rw [he]
  let J := I.erase a
  have hb' : b ∈ J := mem_erase.mpr ⟨he,hb⟩
  have h₁ := norm_sum_le (s:=J.erase b) (f:=wave x)
  simp only [wave_norm,sum_const,nsmul_eq_mul,mul_one] at h₁
  have h₂ : ((J.erase b).card:ℝ)+2 = I.card := by
    exact_mod_cast (show (J.erase b).card+2 = I.card by
      have := card_erase_add_one ha
      have := card_erase_add_one hb'
      unfold J at *
      omega)
  rw [← sum_erase_add _ _ ha,← sum_erase_add _ _ hb',add_assoc,add_comm (wave x b)] at h
  apply unit_pair (wave_norm ..) (wave_norm ..)
  exact le_of_add_le_add_left
    (show ((J.erase b).card:ℝ)+2 ≤ (J.erase b).card + ‖wave x a+wave x b‖ by
      rw [h₂]
      exact (h.trans (norm_add_le _ _)).trans (add_le_add h₁ le_rfl))

def modulus (p : Block) (x : ℝ) : ℝ := ‖∑ a ∈ p.alphabet, wave x a‖ / size p

theorem continuous_modulus (p : Block) : Continuous (modulus p) := by
  unfold modulus wave
  exact (continuous_finsetSum _ (fun a _ => by fun_prop)).norm.div_const _

theorem level_eq {m : ℕ} (p : Block) (v : Ring3 m) :
    level p v = modulus p (centre (advance p.t 0 v)) := by
  simp only [signal_norm,rawSum,phase_eval,modulus,wave]

end MathFind.Raw
end
end

section
 
noncomputable section
namespace MathFind.Raw
open MathFind.Bridge MathFind.Collision MathFind.Full Finset Real

variable {d j : ℕ} {x : ℝ}

theorem swap_code (u v : Word) :
    code (u++(true::false::v)) =
      code (u++(false::true::v)) + 2^v.length*3^ones u := by
  simp only [code_add,code,List.length_cons,pow_succ]
  ring

theorem locked_swap (h : 1 ≤ modulus (letter d j) x) (hj : j ≤ d) (u v : Word)
    (hl : u.length+v.length+2=d) (hc : ones u+ones v+1=j) :
    ∃ n : ℤ, x*((2^v.length*3^ones u:ℕ):ℝ) = n := by
  rw [modulus,le_div_iff₀ (size_pos _),one_mul] at h
  have h₁ : u++(true::false::v) ∈ letters d j := by
    rw [letters_mem,ones_append]
    simp only [ones,List.length_append,List.length_cons]
    omega
  have h₂ : u++(false::true::v) ∈ letters d j := by
    rw [letters_mem,ones_append]
    simp only [ones,List.length_append,List.length_cons]
    omega
  unfold size at h
  rw [alphabet_eq hj] at h
  exact wave_diff (phase_lock h (mem_image_of_mem _ h₁) (mem_image_of_mem _ h₂))
    (swap_code u v)

theorem num_integer {a b : ℕ} (h₂ : ∃ n : ℤ, x*((2^a:ℕ):ℝ) = n)
    (h₃ : ∃ n : ℤ, x*((3^b:ℕ):ℝ) = n) : ∃ n : ℤ, x=n := by
  obtain ⟨u,hu⟩ := h₂
  obtain ⟨v,hv⟩ := h₃
  obtain ⟨s,t,hst⟩ := (prime23.pow : IsCoprime ((2:ℤ)^a) ((3:ℤ)^b))
  have he : (s:ℝ)*2^a + t*3^b=1 := by exact_mod_cast hst
  refine ⟨s*u+t*v,?_⟩
  push_cast at hu hv ⊢
  linear_combination (s:ℝ)*hu + (t:ℝ)*hv - x*he

theorem modulus_lt (hj : 0 < j) (hd : j < d) (hx : x ≠ 0) (hs : |x| ≤ 1/2) :
    modulus (letter d j) x < 1 := by
  by_contra! h
  obtain ⟨u,hu⟩ := letters_ne (show 0 ≤ d-j-1 from Nat.zero_le _)
  obtain ⟨v,hv⟩ := letters_ne (show j-1 ≤ j-1 from le_rfl)
  obtain ⟨w,hw⟩ := letters_ne (show j-1 ≤ d-2 by omega)
  obtain ⟨hu₁,hu₂⟩ := letters_mem.mp hu
  obtain ⟨hv₁,hv₂⟩ := letters_mem.mp hv
  obtain ⟨hw₁,hw₂⟩ := letters_mem.mp hw
  have h₁ := locked_swap h hd.le u v (by omega) (by omega)
  have h₂ := locked_swap h hd.le w [] (by simp; omega) (by simp [ones]; omega)
  simp only [hu₂,List.length_nil,pow_zero,mul_one,one_mul] at h₁ h₂
  obtain ⟨n,rfl⟩ := num_integer h₁ h₂
  have hn : n ≠ 0 := by exact_mod_cast hx
  have hh : (1:ℝ) ≤ |(n:ℝ)| := by
    exact_mod_cast (show (1:ℤ) ≤ |n| by have := abs_pos.mpr hn; omega)
  linarith only [hh,hs]

end MathFind.Raw
end
end

section
 
noncomputable section
namespace MathFind.Raw
open MathFind.Collision MathFind.Prefix MathFind.Full Finset Real

variable {d j m : ℕ} {v : Ring3 m}

def radius (d : ℕ) : ℝ := 1/(2*3^d)

theorem radius_pos (d : ℕ) : 0 < radius d := by unfold radius; positivity

theorem gap_at (hj : 0 < j) (hd : j < d) :
    ∃ q : ℝ, q < 1 ∧ ∀ x, radius d ≤ |x| → |x| ≤ 1/2 → modulus (letter d j) x ≤ q := by
  let A : Set ℝ := Set.Icc (-(1/2)) (1/2) ∩ {x | radius d ≤ |x|}
  have hc : IsCompact A := isCompact_Icc.inter_right
    (isClosed_le continuous_const continuous_abs)
  by_cases h : A.Nonempty
  · obtain ⟨x,hx,hm⟩ := hc.exists_isMaxOn h (continuous_modulus (letter d j)).continuousOn
    exact ⟨_,modulus_lt hj hd (abs_pos.mp ((radius_pos d).trans_le hx.2)) (abs_le.mpr hx.1),
      fun _ h₁ h₂ => hm ⟨abs_le.mp h₂,h₁⟩⟩
  exact ⟨0,zero_lt_one,fun x h₁ h₂ => (h ⟨x,abs_le.mp h₂,h₁⟩).elim⟩

def PhaseGap (d : ℕ) (g : ℝ) : Prop :=
  ∀ j, 0 < j → j < d → ∀ x, radius d ≤ |x| → |x| ≤ 1/2 →
    modulus (letter d j) x ≤ exp (-g)

theorem phase_gap (hd : 0 < d) : ∃ g : ℝ, 0 < g ∧ PhaseGap d g := by
  have h (j : ℕ) (_ : j ∈ range d) : ∃ q : ℝ, q < 1 ∧
      (0 < j → j < d → ∀ x, radius d ≤ |x| → |x| ≤ 1/2 → modulus (letter d j) x ≤ q) := by
    by_cases he : 0 < j ∧ j < d
    · obtain ⟨q,hq,hx⟩ := gap_at he.1 he.2
      exact ⟨q,hq,fun _ _ => hx⟩
    exact ⟨0,zero_lt_one,fun h₁ h₂ => (he ⟨h₁,h₂⟩).elim⟩
  choose! q hq using h
  obtain ⟨i,hi,hm⟩ := exists_max_image (range d) q ⟨0,mem_range.mpr hd⟩
  let u := max (q i) (1/2)
  have hu : 0 < u := lt_max_of_lt_right (by norm_num)
  have hv : u < 1 := max_lt (hq i hi).1 (by norm_num)
  refine ⟨-log u,neg_pos.mpr (log_neg hu hv),?_⟩
  intro j hj he x h₁ h₂
  rw [neg_neg,exp_log hu]
  exact ((hq j (mem_range.mpr he)).2 hj he x h₁ h₂).trans
    ((hm j (mem_range.mpr he)).trans (le_max_left ..))

theorem clean_lift (hv : |centre v| < radius d) {k : ℕ} (hk : k ≤ 3^d) :
    ((k:Ring3 m)*v).valMinAbs = (k:ℤ)*v.valMinAbs := by
  rw [ZMod.valMinAbs_spec]
  refine ⟨by rw [Int.cast_mul,ZMod.coe_valMinAbs,Int.cast_natCast],?_⟩
  have he : (k:ℝ)*|centre v| < 1/2 := by
    refine (mul_le_mul_of_nonneg_right (by exact_mod_cast hk : (k:ℝ) ≤ 3^d)
      (abs_nonneg _)).trans_lt ?_
    refine (mul_lt_mul_of_pos_left hv (by positivity : (0:ℝ)<3^d)).trans_eq ?_
    unfold radius
    field_simp
  rw [centre,abs_div,abs_of_pos (by positivity : 0 < (3:ℝ)^m),← mul_div_assoc,
    div_lt_div_iff₀ (by positivity) (by norm_num),one_mul] at he
  have hh : |((k:ℤ)*v.valMinAbs)*2| < ((3^m:ℕ):ℤ) := by
    rw [abs_mul,abs_mul,abs_of_nonneg (Int.natCast_nonneg k),abs_of_pos (by norm_num : (0:ℤ)<2)]
    exact_mod_cast he
  exact ⟨(abs_lt.mp hh).1,(abs_lt.mp hh).2.le⟩

theorem lifts (hj : j ≤ d) (hv : |centre (advance d 0 v)| < radius d) :
    ∃ a : ℤ, v.valMinAbs = 2^d*a ∧ (advance d j v).valMinAbs = 3^j*a := by
  have h₁ := clean_lift hv (pow_le_pow_left₀ (by decide : (0:ℕ) ≤ 2) (by decide) d)
  have h₂ := clean_lift hv (pow_le_pow_right₀ (by decide : (1:ℕ) ≤ 3) hj)
  push_cast at h₁ h₂
  have he : (3:Ring3 m)^j * advance d 0 v = advance d j v := by
    apply scale_cancel d
    rw [mul_left_comm,after_eq,pow_zero,one_mul,after_eq]
  rw [after_eq,pow_zero,one_mul] at h₁
  rw [he] at h₂
  exact ⟨_,h₁,h₂⟩

end MathFind.Raw
end
end

section
 
noncomputable section
namespace MathFind.Raw
open MathFind.Collision MathFind.Prefix MathFind.Full Real

variable {d m j : ℕ} {v : Ring3 m} {c : Counts} {g : ℝ}

theorem tail_failure (hj : j ≤ d) (hv : |centre (advance d 0 v)| < radius d)
    (hf : ¬(2:ℤ)^width d (j::c) ∣ v.valMinAbs) :
    ¬ (2:ℤ)^width d c ∣ (advance d j v).valMinAbs := by
  obtain ⟨a,ha,hb⟩ := lifts hj hv
  rw [hb]
  intro he
  apply hf
  rw [ha,width_cons,pow_add]
  exact mul_dvd_mul_left _ (prime23.pow.dvd_of_dvd_mul_left he)

theorem mark_loss (h : PhaseGap d g) (hc : mixed d c)
    (hv : ¬(2:ℤ)^width d c ∣ v.valMinAbs) : factor d c v ≤ exp (-g) := by
  induction c generalizing v with
  | nil => simp at hv
  | cons j c ih =>
    obtain ⟨hj,hd⟩ := hc j (by simp)
    rw [factor]
    rcases lt_or_ge |centre (advance d 0 v)| (radius d) with hh|hh
    · have ht : mixed d c := fun i hi => hc i (List.mem_cons_of_mem _ hi)
      exact (mul_le_of_le_one_left (factor_bounds ..).1 (level_le ..)).trans
        (ih ht (tail_failure hd.le hh hv))
    · refine (mul_le_of_le_one_right (level_nonneg ..) (factor_bounds ..).2).trans ?_
      rw [level_eq]
      exact h _ hj hd _ hh (centre_bound _)

theorem marked_loss (h : PhaseGap d g) (hc : mixed d c)
    (hv : Canonical d (width d c) v) : factor d c v ≤ exp (-g) :=
  mark_loss h hc hv.stop

end MathFind.Raw
end
end

section
 
noncomputable section
namespace MathFind.Raw
open MathFind.Full MathFind.Collision Real
open scoped Classical

structure Segment (m : ℕ) where
  c : Counts
  v : Ring3 m
  b : Step
  fee : ℝ

abbrev Trail (m : ℕ) := List (Segment m)

variable {m d : ℕ} {a : Segment m} {s u : Trail m} {v w x : Ring3 m}
  {e : Counts} {l : List Step}

def Segment.exit (d : ℕ) (a : Segment m) := post d a.c a.v

structure Checked (d : ℕ) (a : Segment m) : Prop where
  fit : fits d a.c
  canon : Canonical d (width d a.c) a.v
  time : a.b.t = width d a.c
  rank : a.b.r = a.c.sum
  motion : Motion d (scaled d (a.exit d)) a.b (scaled d a.v)

inductive Trace (d : ℕ) {m : ℕ} : List Step → Ring3 m → Trail m → Ring3 m → Prop
  | nil (l : List Step) (v : Ring3 m) : Trace d l v [] v
  | cons {l : List Step} {a : Segment m} {s : Trail m} {w : Ring3 m} :
      Checked d a → a.fee = rowFee (Lit a.b l) a.b.t →
      Trace d (a.b::l) (a.exit d) s w → Trace d l a.v (a::s) w

structure Last (d : ℕ) (w : Ring3 m) (e : Counts) : Prop where
  fit : fits d e
  openRun : OpenRun d (width d e) w
  ending : post d e w = 0

structure Journey (d : ℕ) (v : Ring3 m) (s : Trail m) (e : Counts) (w : Ring3 m) : Prop where
  trace : Trace d [] v s w
  last : Last d w e

def flat (s : Trail m) := s.flatMap Segment.c
def ticks (s : Trail m) := s.map Segment.b
def revs (s : Trail m) := (ticks s).reverse
def fuel (s : Trail m) := budget (revs s)
def total (d : ℕ) (s : Trail m) (e : Counts) := fuel s + width d e
def mass {α : Type} (f : α → ℝ) (s : List α) := (s.map f).sum

@[simp] theorem flat_nil (m : ℕ) : flat ([] : Trail m) = [] := rfl
@[simp] theorem flat_cons (a : Segment m) (s : Trail m) : flat (a::s) = a.c ++ flat s := rfl
@[simp] theorem flat_add (s u : Trail m) : flat (s++u) = flat s ++ flat u :=
  List.flatMap_append
@[simp] theorem revs_nil (m : ℕ) : revs ([] : Trail m) = [] := rfl
@[simp] theorem revs_cons (a : Segment m) (s : Trail m) : revs (a::s) = revs s ++ [a.b] :=
  List.reverse_cons ..
@[simp] theorem revs_add (s u : Trail m) :
    revs (s++u) = revs u ++ revs s := by simp [revs,ticks]
@[simp] theorem fuel_nil (m : ℕ) : fuel ([] : Trail m) = 0 := rfl
@[simp] theorem fuel_step (a : Segment m) (s : Trail m) :
    fuel (a::s) = toll a.b + fuel s := by simp [fuel,budget,add_comm]
@[simp] theorem fuel_add (s u : Trail m) : fuel (s++u) = fuel s + fuel u := by
  simp [fuel,add_comm]
@[simp] theorem mass_nil {α : Type} (f : α → ℝ) : mass f [] = 0 := rfl
@[simp] theorem mass_cons {α : Type} (f : α → ℝ) (a : α) (s : List α) :
    mass f (a::s) = f a + mass f s := rfl
@[simp] theorem mass_add {α : Type} (f : α → ℝ) (s t : List α) :
    mass f (s++t) = mass f s + mass f t := by simp [mass]
theorem mass_nonneg {α : Type} {f : α → ℝ} {s : List α}
    (h : ∀ a ∈ s, 0 ≤ f a) : 0 ≤ mass f s :=
  List.sum_nonneg (fun _ hh => by obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hh; exact h a ha)

theorem fuel_nonneg (s : Trail m) : 0 ≤ fuel s := budget_nonneg _
theorem total_nonneg (d : ℕ) (s : Trail m) (e : Counts) : 0 ≤ total d s e := by
  exact add_nonneg (fuel_nonneg _) (Nat.cast_nonneg _)

theorem Checked.live (h : Checked d a) : a.v ≠ 0 := h.canon.nonzero

theorem Trace.exit (h : Trace d l v s w) : post d (flat s) v = w := by
  induction h with
  | nil => simp
  | cons _ _ _ ih => rw [flat_cons,post_add]; exact ih

theorem Trace.all (h : Trace d l v s w) : ∀ a ∈ s, Checked d a := by
  induction h with
  | nil => simp
  | cons ha _ _ ih => simpa using And.intro ha ih

theorem Trace.tape (h : Trace d l v s w) {y : ℝ} (hl : Tape d (scaled d v) l y) :
    Tape d (scaled d w) (revs s ++ l) y := by
  induction h with
  | nil => exact hl
  | cons ha _ _ ih =>
    rw [revs_cons,List.append_assoc,List.singleton_append]
    exact ih (.cons ha.motion hl)

theorem Journey.tape (h : Journey d v s e w) :
    Tape d (scaled d w) (revs s) (scaled d v) := by
  simpa using h.trace.tape (.nil _)

theorem Trace.elapsed_eq (h : Trace d l v s w) : elapsed (revs s) = width d (flat s) := by
  induction h with
  | nil => simp [elapsed]
  | cons ha _ _ ih => simp only [revs_cons,elapsed_append,elapsed,ih,ha.time,
      flat_cons,width_add,Nat.zero_add,Nat.add_comm]

end MathFind.Raw
end
end

section
 
noncomputable section
namespace MathFind.Raw
open MathFind.Full MathFind.Collision Finset Real
open scoped Classical

variable {m d n : ℕ} {v : Ring3 m} {c p q : Counts}

structure Halt (d : ℕ) (c : Counts) (v : Ring3 m) : Prop where
  fit : fits d c
  endAt : post d c v = 0
  alive : ∀ a b : Counts, c = a++b → b ≠ [] → post d a v ≠ 0
  nonempty : c ≠ []

theorem Halt.live (h : Halt d c v) : v ≠ 0 := by
  simpa using h.alive [] c rfl h.nonempty

theorem Halt.suffix (h : Halt d (p++q) v) (hq : q ≠ []) :
    Halt d q (post d p v) := by
  refine ⟨(fits_add.mp h.fit).2,by rw [← post_add]; exact h.endAt,?_,hq⟩
  intro a b he hb
  rw [← post_add]
  exact h.alive _ b (by rw [List.append_assoc,he]) hb

theorem choose_cut (hv : v ≠ 0) (hn : 0 < n) (d : ℕ) :
    ∃ i, 0 < i ∧ i ≤ n ∧ OpenRun d (i*d) v ∧ (i = n ∨ Canonical d (i*d) v) := by
  let A := (Icc 1 n).filter (fun i => (2:ℤ)^(i*d-d) ∣ v.valMinAbs)
  have hA : A.Nonempty := ⟨1,mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,hn⟩,by simp⟩⟩
  let i := A.max' hA
  obtain ⟨h₁,h₂⟩ := mem_filter.mp (show i ∈ A from max'_mem _ hA)
  obtain ⟨hi,hj⟩ := mem_Icc.mp h₁
  have ho : OpenRun d (i*d) v :=
    ⟨Nat.le_mul_of_pos_left _ hi,dvd_mul_left _ _,hv,h₂⟩
  refine ⟨i,hi,hj,ho,?_⟩
  rcases hj.eq_or_lt with he|he
  · exact Or.inl he
  refine Or.inr ⟨ho,?_⟩
  intro hh
  have hm : i+1 ∈ A := mem_filter.mpr
    ⟨mem_Icc.mpr ⟨by omega,he⟩,by simpa only [Nat.succ_mul,Nat.add_sub_cancel] using hh⟩
  exact (Nat.not_succ_le_self i) (le_max' _ _ hm)

theorem parse {c : Counts} {v : Ring3 m} (h : Halt d c v) (l : List Step) :
    ∃ (s : Trail m) (e : Counts) (w : Ring3 m), c = flat s ++ e ∧
      Trace d l v s w ∧ Last d w e := by
  have hn := List.length_pos_iff.mpr h.nonempty
  obtain ⟨i,hi,hj,ho,he⟩ := choose_cut h.live hn d
  rcases he with rfl|hc
  · exact ⟨[],c,v,rfl,.nil _ v,⟨h.fit,ho,h.endAt⟩⟩
  by_cases he : i = c.length
  · subst i
    exact ⟨[],c,v,rfl,.nil _ v,⟨h.fit,ho,h.endAt⟩⟩
  let p := c.take i
  let q := c.drop i
  have hp : p.length = i := by simp [p,min_eq_left hj]
  have hq : q.length = c.length-i := List.length_drop
  have hq' : q ≠ [] := List.length_pos_iff.mp (by omega)
  have hs : p++q = c := List.take_append_drop i c
  have hall : Halt d (p++q) v := hs.symm ▸ h
  have hf := (fits_add.mp hall.fit).1
  have ht : Canonical d (width d p) v := by rw [width,hp]; exact hc
  obtain ⟨r,hr⟩ := ht.motion hf.bound
  let b : Step := ⟨width d p,p.sum,r⟩
  let a : Segment m := ⟨p,v,b,rowFee (Lit b l) b.t⟩
  have ha : Checked d a := ⟨hf,ht,rfl,rfl,hr⟩
  obtain ⟨s,e,w,he',ht',hl⟩ := parse (hall.suffix hq') (b::l)
  exact ⟨a::s,e,w,by rw [flat_cons,List.append_assoc,← he']; exact hs.symm,
    .cons ha rfl ht',hl⟩
termination_by c.length
decreasing_by rw [List.length_drop]; omega

theorem journey_of_halt (h : Halt d c v) :
    ∃ (s : Trail m) (e : Counts) (w : Ring3 m), c = flat s ++ e ∧ Journey d v s e w := by
  obtain ⟨s,e,w,he,ht,hl⟩ := parse h []
  exact ⟨s,e,w,he,ht,hl⟩

end MathFind.Raw
end
end

section
 
noncomputable section
namespace MathFind.Raw
open MathFind.Full MathFind.Collision MathFind.Prefix Real

variable {m d n t r : ℕ} {v w : Ring3 m} {s : Trail m} {l : List Step} {e : Counts}

theorem kill {u : ℕ} : advance t r v = 0 ↔ advance u r v = 0 := by
  suffices h : ∀ j, advance j r v = 0 ↔ (3:Ring3 m)^r * v = 0 from
    (h t).trans (h u).symm
  intro j
  constructor
  · intro he; rw [← after_eq j,he,mul_zero]
  · intro he; apply scale_cancel j; rw [after_eq,he,mul_zero]

theorem kill_ambient (hr : m ≤ r) (v : Ring3 m) (t : ℕ) : advance t r v = 0 := by
  apply scale_cancel t
  have h : (3:Ring3 m)^m = 0 := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using ZMod.natCast_self (3^m)
  rw [after_eq,show r = m+(r-m) by omega,pow_add,h,zero_mul,zero_mul,mul_zero]

theorem Journey.landed_lt (h : Journey d v s e w) : (flat s).sum < m := by
  by_contra! hn
  exact h.last.openRun.nonzero (h.trace.exit.symm.trans (kill_ambient hn v _))

theorem OpenRun.demand (h : OpenRun d t v) (he : advance t n v = 0) :
    2^t ≤ (2:ℝ)^d*3^n := by
  obtain ⟨k,hk⟩ := mesh h.pos h.divides n
  rw [he,scaled,centre_zero,mul_zero,zero_add] at hk
  have hn : (k:ℝ) ≠ 0 := hk ▸ mul_ne_zero (spread_pos d t n).ne' (centre_nonzero h.nonzero)
  have hi : k ≠ 0 := by exact_mod_cast hn
  have hh : (1:ℝ) ≤ |(k:ℝ)| := by
    exact_mod_cast (show (1:ℤ) ≤ |k| by have := abs_pos.mpr hi; omega)
  rw [← hk,abs_mul,abs_of_pos (spread_pos ..)] at hh
  exact (one_le_div (by positivity)).mp (hh.trans
    (mul_le_of_le_one_right (spread_pos ..).le ((centre_bound _).trans (by norm_num))))

theorem OpenRun.enough (h : OpenRun d t v) (he : advance t n v = 0) :
    5*t ≤ 5*d + 8*n := by
  have hh := pow_le_pow_left₀ (by positivity) (h.demand he) 5
  rw [mul_pow,← pow_mul,← pow_mul,← pow_mul,Nat.mul_comm n 5,pow_mul (3:ℝ)] at hh
  have ht : (2:ℝ)^(t*5) ≤ 2^(d*5+8*n) := by
    rw [pow_add,pow_mul (2:ℝ) 8]
    exact hh.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity))
  have he' := (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp ht
  omega

theorem Checked.demand {a : Segment m} (h : Checked d a)
    (he : post d e (a.exit d) = 0) :
    5*a.b.t ≤ 5*d + 8*(a.b.r+e.sum) := by
  have hh : post d (a.c++e) a.v = 0 := by rw [post_add]; exact he
  rw [post,List.sum_append] at hh
  rw [h.time,h.rank]
  exact h.canon.toOpenRun.enough (kill.mpr hh)

theorem Trace.ending (h : Trace d l v s w) (he : Last d w e) :
    post d (flat s++e) v = 0 := by rw [post_add,h.exit,he.ending]

theorem Trace.fit (h : Trace d l v s w) : fits d (flat s) := by
  induction h with
  | nil => exact fits_nil d
  | cons ha _ _ ih => exact fits_add.mpr ⟨ha.fit,ih⟩

theorem Last.positive (h : Last d w e) (hd : 0 < d) : 1 ≤ width d e :=
  hd.trans_le h.openRun.pos

theorem Journey.positive (h : Journey d v s e w) (hd : 0 < d) :
    1 ≤ total d s e := by
  exact le_add_of_nonneg_of_le (fuel_nonneg _) (by exact_mod_cast h.last.positive hd)

end MathFind.Raw
end
end

section
 
noncomputable section
namespace MathFind.Raw
open MathFind.Full MathFind.Collision Real

variable {d t n r : ℕ} {b : Step}

theorem age_one (t : ℕ) : 1 ≤ age t :=
  le_add_of_nonneg_right (log_nonneg (by simp))

theorem age_mono (h : n ≤ t) : age n ≤ age t := by
  exact add_le_add le_rfl (log_le_log (by positivity) (add_le_add le_rfl (Nat.cast_le.mpr h)))

theorem log_square {x : ℝ} (hx : 1 ≤ x) : (1+log x)^2 ≤ 4*x := by
  have he : 1+log x ≤ 2*exp (log x/2) := by
    linarith only [add_one_le_exp (log x/2)]
  have hp := pow_le_pow_left₀ (add_nonneg zero_le_one (log_nonneg hx)) he 2
  rw [mul_pow,← exp_nat_mul,show ((2:ℕ):ℝ)*(log x/2) = log x by push_cast; ring,
    exp_log (by linarith only [hx])] at hp
  exact hp.trans_eq (by norm_num)

theorem age_square (n : ℕ) : age n ^ 2 ≤ 4*(1+(n:ℝ)) := log_square (by simp)

theorem age_diff (n t : ℕ) :
    (age n-age t)*(1+t) ≤ (n:ℝ)-t := by
  have hp : 0 < 1+(n:ℝ) := by positivity
  have ht : 0 < 1+(t:ℝ) := by positivity
  have hh := log_le_sub_one_of_pos (div_pos hp ht)
  rw [log_div hp.ne' ht.ne',le_sub_iff_add_le,le_div_iff₀ ht] at hh
  unfold age
  linarith only [hh]

theorem age_increment (n r : ℕ) :
    (age (r+n)^2-age n^2)*(1+n) ≤ 2*r*age (r+n) := by
  have h := age_diff (r+n) n
  push_cast at h
  have he : (age (r+n)-age n)*(1+n) ≤ r := by linarith only [h]
  have hu := mul_le_mul_of_nonneg_left he (add_nonneg (age_pos (r+n)).le (age_pos n).le)
  have hv := mul_le_mul_of_nonneg_left (age_mono (Nat.le_add_left n r)) (Nat.cast_nonneg r)
  linarith only [hu,hv]

theorem age_ratio {D : ℝ} (hr : r ≤ t) (ht : (t:ℝ) ≤ D*(1+n)) :
    age (r+n)^2 ≤ age n^2 + 2*(D+1)*age t := by
  have h := age_diff (r+n) t
  push_cast at h
  have he : (r:ℝ)*age (r+n) ≤ r*age t+n := by
    rcases le_total (age (r+n)) (age t) with hl|hl
    · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _))
        (Nat.cast_nonneg _)
    have hr' : (r:ℝ) ≤ t := by exact_mod_cast hr
    have hm := mul_le_mul_of_nonneg_left (show (r:ℝ) ≤ 1+t by linarith)
      (sub_nonneg.mpr hl)
    linarith only [hm,h,hr']
  have hg := mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hr).trans ht) (age_pos t).le
  have ha := mul_le_mul_of_nonneg_left (age_one t) (Nat.cast_nonneg n)
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<1+n)
  linarith only [age_increment n r,he,hg,ha,age_pos t]

def coeff (d : ℕ) : ℝ := 2*((10+5*(d:ℝ))+1)

theorem coeff_ge (d : ℕ) : 12 ≤ coeff d := by unfold coeff; linarith only [Nat.cast_nonneg (α:=ℝ) d]

theorem toll_age (b : Step) : age b.t ≤ toll b := by
  have := age_pos b.t
  unfold toll age at *
  split <;> linarith only [this,Nat.cast_nonneg (α:=ℝ) b.t]

theorem toll_one (b : Step) : 1 ≤ toll b := (age_one _).trans (toll_age b)

theorem potential_step (hr : b.r ≤ b.t) (hd : 5*b.t ≤ 5*d + 8*(b.r+n)) :
    age (b.r+n)^2 ≤ age n^2 + coeff d*toll b := by
  by_cases hh : b.t ≤ 10*n+5*d
  · have ht : (b.t:ℝ) ≤ (10+5*(d:ℝ))*(1+n) := by
      have he : (b.t:ℝ) ≤ 10*n+5*d := by exact_mod_cast hh
      linarith only [he,mul_nonneg (Nat.cast_nonneg d : (0:ℝ) ≤ d) (Nat.cast_nonneg n)]
    exact (age_ratio hr ht).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (toll_age _) (by positivity)))
  have he : ¬regular b := fun hb => by have := hb.2; omega
  have ht : (b.t:ℝ) ≤ toll b := by
    rw [toll,ite_eq_right he]
    exact le_add_of_nonneg_left (mul_nonneg (by norm_num) (age_pos _).le)
  have hu : 1+((b.r+n:ℕ):ℝ) ≤ 3*b.t := by exact_mod_cast (show 1+(b.r+n) ≤ 3*b.t by omega)
  linarith only [age_square (b.r+n),hu,ht,sq_nonneg (age n),
    mul_le_mul_of_nonneg_right (coeff_ge d) (toll_nonneg b)]

end MathFind.Raw
end
end

section
 
noncomputable section
namespace MathFind.Raw
open MathFind.Full MathFind.Collision MathFind.Bridge Real

variable {m d n : ℕ} {v w : Ring3 m} {s : Trail m} {l : List Step} {e c : Counts}

theorem Trace.potential (hd : 0 < d) (h : Trace d l v s w) (he : Last d w e) :
    age (flat s++e).sum ^ 2 ≤ coeff d * total d s e := by
  induction h with
  | nil =>
    simp only [flat_nil,List.nil_append,total,fuel_nil,zero_add]
    have h₁ : (1:ℝ) ≤ width d e := by exact_mod_cast he.positive hd
    have h₂ : (e.sum:ℝ) ≤ width d e := by exact_mod_cast he.fit.bound
    linarith only [h₁,h₂,age_square e.sum,
      mul_le_mul_of_nonneg_right (coeff_ge d) (Nat.cast_nonneg (width d e))]
  | @cons l a s w ha _ ht ih =>
    have hg := potential_step ha.motion.hits (ha.demand (ht.ending he))
    rw [flat_cons,List.append_assoc,List.sum_append,← ha.rank]
    unfold total at *
    rw [fuel_step]
    exact hg.trans (by linarith only [ih he])

theorem Trace.time (h : Trace d l v s w) (he : Last d w e) :
    (width d (flat s++e):ℝ) ≤ (1+d+2*((flat s++e).sum:ℝ))*total d s e := by
  induction h with
  | nil =>
    simp only [flat_nil,List.nil_append,total,fuel_nil,zero_add]
    exact le_mul_of_one_le_left (Nat.cast_nonneg _) (by
      linarith only [Nat.cast_nonneg (α:=ℝ) d,Nat.cast_nonneg (α:=ℝ) e.sum])
  | @cons l a s w ha _ ht ih =>
    have hg := ha.demand (ht.ending he)
    have hp : (a.b.t:ℝ) ≤ d+2*((a.b.r:ℝ)+(flat s++e).sum) := by
      exact_mod_cast (show a.b.t ≤ d+2*(a.b.r+(flat s++e).sum) by omega)
    rw [flat_cons,List.append_assoc,List.sum_append,width_add,← ha.time,← ha.rank]
    simp only [Nat.cast_add]
    have h₁ := mul_le_mul_of_nonneg_left (toll_one a.b)
      (show 0 ≤ 1+(d:ℝ)+2*((a.b.r:ℝ)+(flat s++e).sum) by positivity)
    have h₂ := mul_nonneg (Nat.cast_nonneg (α:=ℝ) a.b.r) (total_nonneg d s e)
    have h₃ := ih he
    unfold total at *
    rw [fuel_step]
    linarith only [h₁,h₂,h₃,hp]

def lengthLog (d : ℕ) (c : Counts) : ℝ := log (4+(c.sum:ℝ)+width d c)
def coefficient (d : ℕ) : ℝ := 3*(4+coeff d + log (8+(d:ℝ))^2)

theorem coefficient_pos (d : ℕ) : 0 < coefficient d := by
  unfold coefficient
  linarith only [coeff_ge d,sq_nonneg (log (8+(d:ℝ)))]

theorem lengthLog_pos (d : ℕ) (c : Counts) : 0 < lengthLog d c :=
  log_pos (by linarith only [Nat.cast_nonneg (α:=ℝ) c.sum,
    Nat.cast_nonneg (α:=ℝ) (width d c)])

theorem Journey.length (hd : 0 < d) (h : Journey d v s e w) :
    lengthLog d (flat s++e) ^ 2 ≤ coefficient d * total d s e := by
  let c := flat s++e
  let q := total d s e
  have hq : 1 ≤ q := h.positive hd
  have hp : 0 < q := zero_lt_one.trans_le hq
  have hu : 4+(c.sum:ℝ)+width d c ≤ (8+d)*(1+(c.sum:ℝ))*q := by
    have hh : (width d c:ℝ) ≤ (1+d+2*(c.sum:ℝ))*q := h.trace.time h.last
    have ht := mul_le_mul_of_nonneg_left hq (show 0 ≤ 4+(c.sum:ℝ) by positivity)
    linarith only [hh,ht,show 0 ≤ (d:ℝ)*c.sum*q by positivity,
      show 0 ≤ (c.sum:ℝ)*q by positivity,hp]
  have he : lengthLog d c ≤ log (8+(d:ℝ)) + age c.sum + (1+log q) := by
    have hh := log_le_log (by positivity) hu
    rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)] at hh
    unfold lengthLog age
    linarith only [hh]
  have hs := pow_le_pow_left₀ (lengthLog_pos ..).le he 2
  have h₁ : age c.sum ^ 2 ≤ coeff d*q := h.trace.potential hd h.last
  have h₂ := log_square hq
  have h₃ := mul_le_mul_of_nonneg_left hq (sq_nonneg (log (8+(d:ℝ))))
  change lengthLog d c ^ 2 ≤ coefficient d * q
  unfold coefficient
  linarith only [hs,h₁,h₂,h₃,sq_nonneg (log (8+(d:ℝ))-age c.sum),
    sq_nonneg (log (8+(d:ℝ))-(1+log q)),sq_nonneg (age c.sum-(1+log q))]

theorem size_le {j h : ℕ} (he : c.length = h+1) (hr : j < c.sum) :
    sizeLog d (j-1) h ^ 2 ≤ lengthLog d c ^ 2 := by
  have hj : (((j-1+2:ℕ)):ℝ) ≤ c.sum + 2 := by
    exact_mod_cast (show j-1+2 ≤ c.sum+2 by omega)
  unfold sizeLog lengthLog
  rw [width,he]
  apply pow_le_pow_left₀
  · exact log_nonneg (by
      linarith only [Nat.cast_nonneg (α:=ℝ) (j-1+2), Nat.cast_nonneg (α:=ℝ) ((h+1)*d)])
  exact log_le_log (by positivity) (by linarith only [hj])

end MathFind.Raw
end
end

section
 
noncomputable section
namespace MathFind.Raw
open MathFind.Full MathFind.Collision Real

def reserve : ℝ := 1/262144
def threshold (k : ℕ) := 2^(64*2^k)

structure Settings (d k : ℕ) : Prop where
  tiny : Tiny d (threshold k)
  exactFour : 4 ∣ d
  entropy : log (d+1:ℝ) ≤ slope*d
  fitsScale : d ≤ 2^(2^k)
  error : 48*33280/(2:ℝ)^k ≤ reserve/8

variable {d k : ℕ} {b : Step}

theorem reserve_pos : 0 < reserve := by norm_num [reserve]

theorem Settings.pos (h : Settings d k) : 0 < d :=
  lt_of_lt_of_le (by decide) h.tiny.wide

theorem Settings.wide (h : Settings d k) : 8*d ≤ threshold k := by
  have hk : 0 < (2:ℕ)^k := by positivity
  calc
    8*d ≤ 8*2^(2^k) := Nat.mul_le_mul_left 8 h.fitsScale
    _ = 2^(3+2^k) := by rw [pow_add]; rfl
    _ ≤ _ := pow_le_pow_right₀ (by decide) (by omega : 3+2^k ≤ 64*2^k)

theorem eligible_iff : Eligible k b ↔ threshold k ≤ b.t := by
  by_cases he : b.t = 0
  · simp only [Eligible,ht,he,Nat.log_zero_right]
    exact iff_of_false (not_le.mpr (by positivity))
      (not_le.mpr (by unfold threshold; positivity))
  exact (Nat.le_log_iff_pow_le (by decide : 1 < (2:ℕ)) he)

theorem entropy_large : log (((2^60:ℕ):ℝ)+1) ≤ slope*((2^60:ℕ):ℝ) := by
  have ht := log_le_log (by positivity : (0:ℝ)< ((2^60:ℕ):ℝ)+1)
    (by norm_num : ((2^60:ℕ):ℝ)+1 ≤ 2^61)
  rw [log_pow] at ht
  have hs : 1/4 ≤ log (4/3) := by
    have hh := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<(4/3)⁻¹)
    rw [log_inv] at hh
    linarith only [hh]
  unfold slope
  norm_num at ht ⊢
  linarith only [ht,hs,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

theorem threshold_log (k : ℕ) :
    log (threshold k:ℝ) ≤ 64*(2:ℝ)^k := by
  unfold threshold
  rw [Nat.cast_pow,Nat.cast_ofNat,log_pow,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  push_cast
  exact mul_le_of_le_one_right (by positivity)
    (by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])

theorem settings_of (d k : ℕ) (hd : 1024 ≤ d) (h₁ : 64*(2:ℝ)^k ≤ d/64)
    (h₂ : 4 ∣ d) (h₃ : log (d+1:ℝ) ≤ slope*d) (h₄ : d ≤ 2^(2^k))
    (h₅ : 48*33280/(2:ℝ)^k ≤ reserve/8) : Settings d k :=
  ⟨⟨hd,pow_pos (by decide : 0 < (2:ℕ)) _,(threshold_log k).trans h₁⟩,
    h₂,h₃,h₄,h₅⟩

theorem settings_scaled (k a : ℕ) (ha : 10 ≤ a) (hb : a ≤ 2^k)
    (h₁ : 64*(2:ℝ)^k ≤ ((2^a:ℕ):ℝ)/64) (h₃ : log (((2^a:ℕ):ℝ)+1) ≤ slope*((2^a:ℕ):ℝ))
    (h₅ : 48*33280/(2:ℝ)^k ≤ reserve/8) : Settings (2^a) k :=
  settings_of _ _ (pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) ha) h₁
    (pow_dvd_pow 2 (by omega : 2 ≤ a)) h₃ (pow_le_pow_right₀ (by decide) hb) h₅

theorem settings_exist : ∃ d k, Settings d k :=
  ⟨2^60,48,settings_scaled 48 60 (by norm_num) (by norm_num) (by norm_num)
    entropy_large (by norm_num [reserve])⟩

end MathFind.Raw
end
end

section
 
noncomputable section
namespace MathFind.Raw
open MathFind.Full MathFind.Collision Real
open scoped Classical

variable {m d k : ℕ} {s : Trail m} {e : Counts} {l : List Step} {v w : Ring3 m}

def extra (k : ℕ) (a : Segment m) : ℝ := if Eligible k a.b then a.fee else 0

theorem rowFee_nonneg (P : Prop) [Decidable P] (t : ℕ) : 0 ≤ rowFee P t := by
  unfold rowFee
  split
  · exact le_rfl
  exact mul_nonneg (by norm_num) (age_pos _).le

theorem Trace.fee_nonneg (h : Trace d l v s w) : ∀ a ∈ s, 0 ≤ a.fee := by
  induction h with
  | nil => simp
  | cons _ he _ ih =>
    rw [List.forall_mem_cons]
    exact ⟨by rw [he]; exact rowFee_nonneg ..,ih⟩

theorem Trace.extra_nonneg (h : Trace d l v s w) (k : ℕ) :
    ∀ a ∈ s, 0 ≤ extra k a := by
  intro a ha
  unfold extra
  split
  · exact h.fee_nonneg a ha
  · exact le_rfl

theorem Trace.exceptions (h : Trace d l v s w) (k : ℕ) :
    mass (extra k) s + 48 * exception k l ≤ 48 * exception k (revs s ++ l) := by
  induction h with
  | nil => simp
  | @cons l a s w ha hf ht ih =>
    rw [mass_cons,revs_cons,List.append_assoc,List.singleton_append]
    refine le_trans ?_ ih
    rw [exception,extra,hf,rowFee]
    by_cases he : Eligible k a.b
    · by_cases hh : Lit a.b l
      · simp [he,hh]
      simp only [he,hh,not_false_eq_true,and_self,↓reduceIte]
      linarith only [age_ht (show 1 ≤ MathFind.Full.ht a.b from
        (by norm_num : 1 ≤ 64).trans he.lower)]
    simp [he]

theorem natLog_length {c : Counts} (e : Counts) :
    1+(Nat.log 2 (width d c):ℝ) ≤ 3*lengthLog d (c++e) := by
  let t := width d c
  have h₁ := log_le_log (by positivity : (0:ℝ)<2^(Nat.log 2 t))
    (show (2:ℝ)^(Nat.log 2 t) ≤ 4+((c++e).sum:ℝ)+width d (c++e) by
      have he := Nat.pow_log_le_add_one 2 t
      have ht : (2:ℝ)^(Nat.log 2 t) ≤ (t:ℝ)+1 := by exact_mod_cast he
      rw [width_add,Nat.cast_add]
      unfold t at *
      linarith only [ht,Nat.cast_nonneg (α:=ℝ) (width d e),Nat.cast_nonneg (α:=ℝ) (c++e).sum])
  rw [log_pow] at h₁
  have h₂ : log ((2:ℝ)^2) ≤ lengthLog d (c++e) := log_le_log (by norm_num)
    (by linarith only [Nat.cast_nonneg (α:=ℝ) (width d (c++e)),Nat.cast_nonneg (α:=ℝ) (c++e).sum])
  rw [log_pow] at h₂
  push_cast at h₂
  unfold lengthLog at *
  unfold t at *
  linarith only [h₁,h₂,half_log_two,
    mul_le_mul_of_nonneg_left half_log_two (Nat.cast_nonneg (Nat.log 2 (width d c)))]

theorem Journey.exceptions (h : Journey d v s e w) (k : ℕ) :
    mass (extra k) s ≤ 2400000*lengthLog d (flat s++e) + 48*33280/(2:ℝ)^k*total d s e := by
  have he := h.trace.exceptions k
  rw [exception,List.append_nil,mul_zero,add_zero] at he
  have hh := exception_bound k (revs s)
  rw [h.trace.elapsed_eq] at hh
  have ht : budget (revs s) ≤ total d s e := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hu := mul_le_mul_of_nonneg_left ht (show (0:ℝ) ≤ 48*33280/2^k by positivity)
  simp only [div_eq_mul_inv] at hh hu ⊢
  linarith only [he,hh,hu,natLog_length (d:=d) (c:=flat s) e,lengthLog_pos d (flat s++e)]

def entryCost (d : ℕ) (η : ℝ) := (2400000:ℝ)^2 * coefficient d / η

theorem Journey.small_extra (hd : 0 < d) (h : Journey d v s e w)
    {η : ℝ} (hη : 0 < η) (he : 48*33280/(2:ℝ)^k ≤ η/2) :
    mass (extra k) s ≤ entryCost d η + η * total d s e := by
  have h₁ := mul_le_mul_of_nonneg_right he (total_nonneg d s e)
  let L := lengthLog d (flat s++e)
  have h₂ : 2400000*L ≤ entryCost d η + (η/2)*total d s e := by
    apply le_of_mul_le_mul_right _ hη
    unfold entryCost
    rw [add_mul,div_mul_cancel₀ _ hη.ne']
    have hc := coefficient_pos d
    have hh : L^2 ≤ coefficient d * total d s e := h.length hd
    have hp := sq_nonneg (η * L - 2400000 * coefficient d)
    apply le_of_mul_le_mul_right _ hc
    linarith only [hp,mul_le_mul_of_nonneg_left hh (sq_nonneg η),
      sq_nonneg ((2400000:ℝ)*coefficient d)]
  unfold L at h₂
  linarith only [h.exceptions k,h₁,h₂]

end MathFind.Raw
end
end

section
 
noncomputable section
namespace MathFind.Raw
open MathFind.Full MathFind.Collision Real
open scoped Classical

variable {m d k : ℕ} {a : Segment m} {b : Step} {l : List Step} {y : ℝ}

def marked (d k : ℕ) (a : Segment m) : Prop := ¬Eligible k a.b ∧ mixed d a.c
def point (d k : ℕ) (a : Segment m) : ℝ := if marked d k a then 1 else 0
def rowCharge (d k : ℕ) (a : Segment m) :=
  4*d*point d k a + extra k a - reserve*toll a.b

def scarceRow (m d k : ℕ) : Class m := fun c v z =>
  ∃ a : Segment m, c=a.c ∧ v=a.v ∧ Checked d a ∧ z=rowCharge d k a ∧
    ∃ l y, a.fee = rowFee (Lit a.b l) a.b.t ∧ Tape d (scaled d a.v) l y

def scarce (m d k : ℕ) := cat d (star d (scarceRow m d k)) (terminal m d)

theorem point_nonneg (d k : ℕ) (a : Segment m) : 0 ≤ point d k a := by
  unfold point
  split <;> norm_num

theorem reserve_len (h : 0 < b.t) : reserve*toll b ≤ (b.t:ℝ)/128 := by
  have hn : (1:ℝ) ≤ b.t := by exact_mod_cast h
  have he := age_le b.t
  unfold reserve toll age at *
  split <;> linarith only [he,hn]

theorem reserve_short (h : Settings d k) (ht : ¬ Eligible k b)
    (hr : regular b ∨ b.t ≤ 8*d) : reserve*toll b ≤ (d:ℝ)/16 := by
  have hl : b.t < threshold k := lt_of_not_ge (mt eligible_iff.mpr ht)
  have hh := log_le_log (by positivity : (0:ℝ)<1+b.t)
    (by exact_mod_cast (show 1+b.t ≤ threshold k by omega) : 1+(b.t:ℝ) ≤ threshold k)
  have hu := hh.trans h.tiny.log
  have hd : (1024:ℝ) ≤ d := by exact_mod_cast h.tiny.wide
  unfold reserve toll
  split
  · linarith only [hu,hd]
  next he =>
    have hb : (b.t:ℝ) ≤ 8*d := by exact_mod_cast hr.resolve_left he
    linarith only [hu,hd,hb]

theorem reserve_long (hr : regular b) : reserve*toll b ≤ age b.t/256 := by
  have h := age_pos b.t
  rw [toll,ite_eq_left hr]
  unfold reserve age at *
  linarith only [h]

theorem scarce_split (h : Settings d k) (c : Counts) (v : Ring3 m) (z : ℝ)
    (hh : scarceRow m d k c v z) :
    ((unmarked m d (threshold k) c v z ∨ recorded m d (threshold k) c v z) ∨
      aberrant m d c v z) ∨
      (∃ y, longRow m d k c v y ∧ y ≤ z) := by
  obtain ⟨a,rfl,rfl,ha,rfl,l,y,hf,hs⟩ := hh
  by_cases he : ¬regular a.b ∧ 8*d ≤ a.b.t
  · left; right
    refine ⟨ha.fit,ha.canon.toOpenRun,ha.time ▸ he.2,?_,?_⟩
    · unfold off
      rw [← ha.time,← ha.rank]
      have hh := he.1
      unfold regular at hh
      omega
    · have hx : 0 ≤ extra k a := by
        rw [extra,hf]; split
        · exact rowFee_nonneg ..
        · exact le_rfl
      have hn := mul_nonneg (show (0:ℝ) ≤ 4*d by positivity) (point_nonneg d k a)
      rw [rowCharge,← ha.time]
      linarith only [hx,hn,reserve_len (h.pos.trans_le ha.motion.wide)]
  by_cases hel : Eligible k a.b
  · right
    have hw := h.wide.trans (eligible_iff.mp hel)
    have hr : regular a.b := by_contra fun hr => he ⟨hr,hw⟩
    refine ⟨_,longRow_fee _ _ _ _ _ ha.fit ha.canon.toOpenRun ha.time ha.rank hel hr hw
      ha.motion hs,?_⟩
    rw [rowCharge,extra,ite_eq_left hel,hf]
    linarith only [reserve_long hr,mul_nonneg (show (0:ℝ) ≤ 4*d by positivity)
      (point_nonneg d k a)]
  have ht : width d a.c < threshold k := by rw [← ha.time]; exact lt_of_not_ge (mt eligible_iff.mpr hel)
  have hg : regular a.b ∨ a.b.t ≤ 8*d := by
    by_cases hr : regular a.b
    · exact Or.inl hr
    · exact Or.inr (le_of_not_ge (fun hw => he ⟨hr,hw⟩))
  have hr := reserve_short h hel hg
  left; left
  rw [rowCharge,extra,ite_eq_right hel]
  by_cases hc : mixed d a.c
  · right
    refine ⟨ha.fit,ha.canon.toOpenRun,ht,?_⟩
    rw [point,ite_eq_left (show marked d k a from ⟨hel,hc⟩)]
    linarith only [hr,Nat.cast_nonneg (α:=ℝ) d]
  · left
    exact ⟨ha.fit,ha.canon.toOpenRun,ht,hc,by
      linarith only [hr,mul_nonneg (show (0:ℝ) ≤ 4*d by positivity) (point_nonneg d k a)]⟩

theorem scarce_bound (h : Settings d k) (m : ℕ) :
    Bound d 0 (scarce m d k) (2*2^d) := by
  let A : Class m := fun c v z => unmarked m d (threshold k) c v z ∨ recorded m d (threshold k) c v z
  let B : Class m := fun c v z => A c v z ∨ aberrant m d c v z
  let C : Class m := fun c v z => ∃ y, longRow m d k c v y ∧ y ≤ z
  have ha := (unmarked_bound h.tiny m).union (recorded_bound h.tiny m) (R:=A) (fun _ _ _ h => h)
  have hb := ha.union (aberrant_bound h.tiny.wide m) (R:=B) (fun _ _ _ h => h)
  have hc := (longRow_bound h.pos h.exactFour h.fitsScale m).include le_rfl (Q:=C)
    (fun _ _ _ h => h)
  have he := (hb.union hc (R:=scarceRow m d k) (scarce_split h)).weaken (by norm_num :
    1/16+1/16+1/16+1/8 ≤ (1:ℝ)/2)
  exact he.starBound.append (terminal_bound h.tiny.wide m)

end MathFind.Raw
end
end

section
 
noncomputable section
namespace MathFind.Raw
open MathFind.Full MathFind.Collision Real
open scoped Classical

variable {d k m : ℕ} {g : ℝ} {v w : Ring3 m} {l : List Step}
  {s : Trail m} {e : Counts} {a : Segment m}

theorem charge_eq (d k : ℕ) (s : Trail m) :
    mass (rowCharge d k) s =
      4*d*mass (point d k) s + mass (extra k) s - reserve*fuel s := by
  induction s with
  | nil => simp
  | cons a s ih => rw [mass_cons,ih,fuel_step,mass_cons,mass_cons,rowCharge]; ring

theorem Trace.paid (h : Trace d l v s w) (k : ℕ) {y : ℝ}
    (hy : Tape d (scaled d v) l y) :
    star d (scarceRow m d k) (flat s) v (mass (rowCharge d k) s) := by
  induction h with
  | nil => exact star_nil ..
  | @cons l a s w ha hf ht ih =>
    exact star_step ⟨a,rfl,rfl,ha,rfl,l,y,hf,hy⟩ (ih (.cons ha.motion hy))

theorem Checked.marked (h : Checked d a) (hg : PhaseGap d g) (k : ℕ) :
    factor d a.c a.v ≤ exp (-g*point d k a) := by
  unfold point
  split
  next hh => rw [mul_one]; exact marked_loss hg hh.2 h.canon
  next => rw [mul_zero,exp_zero]; exact (factor_bounds ..).2

theorem Trace.saving (h : Trace d l v s w) (hg : PhaseGap d g) (k : ℕ) (e : Counts) :
    factor d (flat s++e) v ≤ exp (-g*mass (point d k) s) := by
  induction h with
  | nil =>
    rw [mass_nil,mul_zero,exp_zero]
    exact (factor_bounds ..).2
  | cons ha _ _ ih =>
    rw [flat_cons,List.append_assoc,factor_add,mass_cons,mul_add,exp_add]
    exact mul_le_mul (ha.marked hg k) ih (factor_bounds ..).1 (exp_pos _).le

def fraction (d : ℕ) := reserve / (16*d)
def rebate (d : ℕ) (g : ℝ) := (1-power)*g*fraction d
def fixedCost (d : ℕ) := entryCost d (reserve/4)

theorem fraction_pos (hd : 0 < d) : 0 < fraction d := div_pos reserve_pos (by positivity)
theorem rebate_pos (hd : 0 < d) (hg : 0 < g) : 0 < rebate d g :=
  mul_pos (mul_pos (sub_pos.mpr power_lt) hg) (fraction_pos hd)

theorem Journey.scarce (h : Journey d v s e w) (hd : Settings d k)
    (hp : mass (point d k) s ≤ fraction d * total d s e) :
    ∃ z, MathFind.Raw.scarce m d k (flat s++e) v z ∧ z ≤ fixedCost d - reserve/2*total d s e := by
  have ha := h.trace.paid k (.nil _)
  have ht : terminal m d e w (-reserve*width d e) :=
    ⟨h.last.fit,h.last.openRun,h.last.ending,by
      unfold reserve; linarith only [Nat.cast_nonneg (α:=ℝ) (width d e)]⟩
  refine ⟨_,⟨flat s,e,_,_,rfl,rfl,ha,by rw [h.trace.exit]; exact ht⟩,?_⟩
  have hx := h.small_extra hd.pos (η:=reserve/4) (div_pos reserve_pos (by norm_num))
    (hd.error.trans_eq (by ring))
  have hh := mul_le_mul_of_nonneg_left hp (show (0:ℝ) ≤ 4*d by positivity)
  rw [← mul_assoc,fraction,show (4:ℝ)*d*(reserve/(16*d)) = reserve/4 by
    have := hd.pos
    field_simp
    ring] at hh
  rw [charge_eq]
  unfold fixedCost total at *
  linarith only [hx,hh]

theorem Journey.rebate (h : Journey d v s e w) (hg : 0 < g) (hp : PhaseGap d g)
    (hm : fraction d * total d s e ≤ mass (point d k) s) :
    factor d (flat s++e) v ≤
      factor d (flat s++e) v ^ power * exp (-MathFind.Raw.rebate d g * total d s e) := by
  let q := factor d (flat s++e) v
  have hq : 0 ≤ q := (factor_bounds ..).1
  have ha : 0 < 1-power := sub_pos.mpr power_lt
  have hx : q ≤ exp (-g*mass (point d k) s) := h.trace.saving hp _ _
  have he : q^(1-power) ≤ exp (-MathFind.Raw.rebate d g * total d s e) := by
    refine (rpow_le_rpow hq hx ha.le).trans ?_
    rw [← exp_mul,exp_le_exp,MathFind.Raw.rebate]
    linarith only [mul_le_mul_of_nonneg_left hm (mul_pos ha hg).le]
  have ht : q^power*q^(1-power) = q := by
    rw [← rpow_add' hq (by ring_nf; norm_num),show power+(1-power)=1 by ring,rpow_one]
  exact ht.ge.trans (mul_le_mul_of_nonneg_left he (rpow_nonneg hq _))

end MathFind.Raw
end
end

section
 
noncomputable section
namespace MathFind.Raw
open MathFind.Full MathFind.Bridge Finset Real
open scoped Classical

structure Tokens {α : Type} (w : α → ℝ) (M : ℝ) : Prop where
  nonneg : 0 ≤ M
  test : ∀ I : Finset α, ∑ a ∈ I, exp (-w a) ≤ M

variable {α β : Type} {u : α → ℝ} {v : β → ℝ} {M N : ℝ}

theorem Tokens.weaken (h : Tokens u M) (he : M ≤ N) : Tokens u N :=
  ⟨h.nonneg.trans he,fun I => (h.test I).trans he⟩

theorem Tokens.map (h : Tokens u M) {f : β → α} (hf : Function.Injective f)
    (he : ∀ b, u (f b) ≤ v b) : Tokens v M := by
  refine ⟨h.nonneg,fun I => ?_⟩
  have ht := h.test (I.image f)
  rw [sum_image hf.injOn] at ht
  exact (sum_le_sum (fun b _ => exp_le_exp.mpr (neg_le_neg (he b)))).trans ht

theorem Tokens.raise (h : Tokens u M) (x : ℝ) : Tokens (fun a => x+u a) (exp (-x)*M) := by
  refine ⟨mul_nonneg (exp_pos _).le h.nonneg,fun I => ?_⟩
  simp only [neg_add,exp_add,← mul_sum]
  exact mul_le_mul_of_nonneg_left (h.test I) (exp_pos _).le

theorem token_product (u : α → ℝ) (v : β → ℝ) (I : Finset α) (J : Finset β) :
    (∑ p ∈ I ×ˢ J, exp (-(u p.1+v p.2))) =
      (∑ a ∈ I, exp (-u a))*(∑ b ∈ J, exp (-v b)) := by
  simp only [sum_product,neg_add,exp_add,← mul_sum,← sum_mul]

theorem Tokens.pair (h : Tokens u M) (k : Tokens v N) :
    Tokens (fun p : α × β => u p.1+v p.2) (M*N) := by
  refine ⟨mul_nonneg h.nonneg k.nonneg,fun I => ?_⟩
  have he : I ⊆ (I.image Prod.fst) ×ˢ (I.image Prod.snd) := fun p hp =>
    mem_product.mpr ⟨mem_image_of_mem _ hp,mem_image_of_mem _ hp⟩
  refine (sum_le_sum_of_subset_of_nonneg he (fun _ _ _ => (exp_pos _).le)).trans ?_
  rw [token_product]
  exact mul_le_mul (h.test _) (k.test _) (sum_nonneg (fun _ _ => (exp_pos _).le)) h.nonneg

theorem Tokens.lists (h : Tokens u (1/2)) : Tokens (mass u) 2 := by
  refine ⟨by norm_num,fun I => ?_⟩
  suffices H : ∀ n : ℕ, ∀ J : Finset (List α), (∀ s ∈ J, s.length ≤ n) →
      ∑ s ∈ J, exp (-mass u s) ≤ 2 from H (I.sup List.length) I (fun _ hs => le_sup hs)
  intro n
  induction n with
  | zero =>
    intro J hj
    have he : J ⊆ {[]} := fun s hs => mem_singleton.mpr
      (List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero (hj s hs)))
    exact (sum_le_sum_of_subset_of_nonneg he (fun _ _ _ => (exp_pos _).le)).trans (by norm_num)
  | succ n ih =>
    intro J hj
    let A := J.biUnion (fun s => s.toFinset)
    let B := J.image List.tail
    have hb : ∀ s ∈ B, s.length ≤ n := by
      intro s hs
      obtain ⟨r,hr,rfl⟩ := mem_image.mp hs
      rw [List.length_tail]
      exact Nat.sub_le_iff_le_add.mpr (hj r hr)
    let f := fun p : α × List α => p.1::p.2
    have hf : Function.Injective f := fun _ _ he => Prod.ext
      (List.cons.inj he).1 (List.cons.inj he).2
    have he : J ⊆ insert [] ((A ×ˢ B).image f) := by
      intro s hs
      cases s with
      | nil => exact mem_insert_self ..
      | cons a s =>
        exact mem_insert_of_mem (mem_image.mpr ⟨(a,s),mem_product.mpr
          ⟨mem_biUnion.mpr ⟨a::s,hs,List.mem_toFinset.mpr (List.mem_cons_self ..)⟩,
            mem_image.mpr ⟨a::s,hs,rfl⟩⟩,rfl⟩)
    have hn : [] ∉ (A ×ˢ B).image f := by simp [f]
    refine (sum_le_sum_of_subset_of_nonneg he (fun _ _ _ => (exp_pos _).le)).trans ?_
    rw [sum_insert hn,sum_image hf.injOn,mass_nil,neg_zero,exp_zero]
    simp only [f,mass_cons,token_product]
    linarith only [mul_le_mul (h.test A) (ih B hb) (sum_nonneg (fun _ _ => (exp_pos _).le))
      (by norm_num)]

theorem label_tokens : Tokens label 2 := ⟨by norm_num,label_sum⟩

theorem bit_tokens : Tokens (fun _ : Bool => (0:ℝ)) 2 :=
  ⟨by norm_num,fun I => (sum_le_sum_of_subset_of_nonneg (subset_univ I)
    (fun _ _ _ => (exp_pos _).le)).trans (by simp)⟩

end MathFind.Raw
end
end

section
 
noncomputable section
namespace MathFind.Raw
open MathFind.Full MathFind.Bridge MathFind.Collision Finset Real
open scoped Classical

def describe (b : Step) := 8 + (label b.t + (label b.r + label b.c.natAbs))

theorem clock_tokens : Tokens describe (1/2) := by
  let f := fun b : Step => (b.t,b.r,b.c.natAbs,decide (0 ≤ b.c))
  have hi : Function.Injective f := by
    rintro ⟨t,r,c⟩ ⟨u,s,e⟩ h
    simp only [f,Prod.mk.injEq,decide_eq_decide] at h
    have : t = u := h.1
    have : r = s := h.2.1
    have : c = e := by omega
    congr
  have h := (label_tokens.pair (label_tokens.pair (label_tokens.pair bit_tokens))).raise 8
  refine (h.map (v:=describe) hi (by intro b; simp [f,describe])).weaken ?_
  rw [show (-8:ℝ)= -4 + -4 by norm_num,exp_add]
  linarith only [mul_le_mul head_cost head_cost (exp_pos _).le (by norm_num)]

variable {m d t n : ℕ} {b : Step} {x y : ℝ}

theorem clock_unique (d : ℕ) {x y z : ℝ} {s : List Step}
    (h : Tape d x s y) (k : Tape d x s z) : y=z := by
  have ha := h.identity 0
  have hb := k.identity 0
  simp only [Int.cast_zero,add_zero] at ha hb
  exact mul_left_cancel₀ (by positivity : (3:ℝ)^(landed s) ≠ 0) (ha.symm.trans hb)

theorem carry_estimate (h : (3:ℝ)^b.r * 2^d ≤ 2^b.t*2^n)
    (hx : |x| ≤ 2^n) (hy : |y| ≤ 2^d)
    (he : (3:ℝ)^b.r*y = 2^b.t*(x+(b.c:ℝ))) :
    |(b.c:ℝ)| ≤ 2^(n+1) := by
  have ht := congrArg abs he
  rw [abs_mul,abs_mul,abs_of_pos (by positivity : 0 < (3:ℝ)^b.r),
    abs_of_pos (by positivity : 0 < (2:ℝ)^b.t)] at ht
  have hu : |x+(b.c:ℝ)| ≤ 2^n := le_of_mul_le_mul_left
    (ht.ge.trans ((mul_le_mul_of_nonneg_left hy (by positivity)).trans h)) (by positivity)
  rw [pow_succ]
  have hl := abs_sub (x+(b.c:ℝ)) x
  rw [add_sub_cancel_left] at hl
  linarith only [hl,hx,hu]

theorem describe_le (hr : b.r ≤ b.t) (hc : |(b.c:ℝ)| ≤ 2^(n+1)) :
    describe b ≤ 16*age b.t + 4*n := by
  have he : 1+(b.c.natAbs:ℝ) ≤ 2^(n+2) := by
    rw [pow_succ,← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
    linarith only [hc,one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=n+1)]
  have hh := log_le_log (by positivity) he
  rw [log_pow,Nat.cast_add] at hh
  push_cast at hh
  have hg := label_mono hr
  have hl := mul_le_mul_of_nonneg_left
    (log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)) (show 0 ≤ (n:ℝ)+2 by positivity)
  unfold label at hg
  unfold describe label age
  linarith only [hh,hg,hl,log_nonneg (by simp : 1 ≤ 1+(b.t:ℝ))]

theorem describe_regular (h : Motion d x b y) (hx : |x| ≤ 2^d) (hr : regular b) :
    describe b ≤ 16*age b.t + 4*d := by
  have he : (3:ℝ)^b.r ≤ 2^b.t :=
    (three_pow_le _).trans (pow_le_pow_right₀ (by norm_num) hr.2)
  exact describe_le h.hits (carry_estimate
    (mul_le_mul_of_nonneg_right he (by positivity)) hx h.small h.link)

theorem describe_linear (hr : b.r ≤ b.t) (hx : |x| ≤ 2^d) (hy : |y| ≤ 2^d)
    (he : (3:ℝ)^b.r*y = 2^b.t*(x+(b.c:ℝ))) :
    describe b ≤ 16*age b.t + 4*(d:ℝ) + 4*b.t := by
  have hu : (3:ℝ)^b.r*2^d ≤ 2^b.t*2^(d+b.t) := by
    rw [← pow_add]
    refine (mul_le_mul_of_nonneg_right (three_pow_le _) (by positivity : 0 ≤ (2:ℝ)^d)).trans ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hh := carry_estimate hu
    (hx.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right ..))) hy he
  exact (describe_le hr hh).trans_eq (by rw [Nat.cast_add]; ring)

def multiplier (d : ℕ) : ℝ := 40+4*d

theorem Checked.describe {a : Segment m} (h : Checked d a) :
    MathFind.Raw.describe a.b ≤ multiplier d*toll a.b := by
  have hx := scaled_bound d (a.exit d)
  have hg := mul_le_mul_of_nonneg_left (toll_one a.b) (Nat.cast_nonneg d)
  unfold multiplier
  by_cases hr : regular a.b
  · linarith only [describe_regular h.motion hx hr,hg,toll_age a.b,toll_nonneg a.b]
  have he := describe_linear h.motion.hits hx h.motion.small h.motion.link
  have ht : (a.b.t:ℝ) ≤ toll a.b := by
    rw [toll,ite_eq_right hr]
    exact le_add_of_nonneg_left (mul_nonneg (by norm_num) (age_pos _).le)
  linarith only [he,ht,hg,toll_age a.b,toll_nonneg a.b]

end MathFind.Raw
end
end

section
 
noncomputable section
namespace MathFind.Raw
open MathFind.Full MathFind.Collision Finset Real
open scoped Classical

abbrev Ticket := Step × List Step

def ink (u : Ticket) := describe u.1 + mass describe u.2

def spells {m : ℕ} (d : ℕ) (v : Ring3 m) (u : Ticket) : Prop :=
  ∃ w : Ring3 m, (3:ℝ)^u.1.r * scaled d w = 2^u.1.t * (0+(u.1.c:ℝ)) ∧
    Tape d (scaled d w) u.2 (scaled d v)

variable {m d : ℕ} {v w : Ring3 m} {s : Trail m} {e : Counts} {l : List Step}

theorem ink_budget : Tokens ink 1 :=
  (clock_tokens.pair clock_tokens.lists).weaken (by norm_num)

theorem spells_unique {u : Ticket} (hv : spells d v u) (hw : spells d w u) : v=w := by
  obtain ⟨x,hx,ht⟩ := hv
  obtain ⟨y,hy,hu⟩ := hw
  have hh := mul_left_cancel₀ (by positivity : (3:ℝ)^u.1.r ≠ 0) (hx.trans hy.symm)
  rw [hh] at ht
  exact scaled_injective d m (clock_unique d ht hu)

theorem Trace.ink (h : Trace d l v s w) :
    mass describe (revs s) ≤ multiplier d*fuel s := by
  induction h with
  | nil => simp
  | cons ha _ _ ih =>
    rw [revs_cons,mass_add,mass_cons,mass_nil,add_zero,fuel_step,mul_add,add_comm]
    exact add_le_add ha.describe ih

theorem Last.label (hd : 0 < d) (h : Last d w e) :
    ∃ b : Step, (3:ℝ)^b.r * scaled d w = 2^b.t * (0+(b.c:ℝ)) ∧
      describe b ≤ multiplier d * width d e := by
  obtain ⟨k,hk⟩ := mesh h.openRun.pos h.openRun.divides e.sum
  rw [show MathFind.Prefix.advance (width d e) e.sum w = 0 from h.ending,scaled,centre_zero,
    mul_zero] at hk
  let b : Step := ⟨width d e,e.sum,k⟩
  have he : (3:ℝ)^b.r * scaled d w = 2^b.t*(0+(b.c:ℝ)) := by
    change (3:ℝ)^e.sum * (2^d*centre w) = 2^(width d e)*(0+(k:ℝ))
    rw [← hk,spread]
    field_simp
  have hh := describe_linear (b:=b) h.fit.bound
    (by rw [abs_zero]; positivity : |(0:ℝ)| ≤ 2^d) (scaled_bound ..) he
  have ht : (1:ℝ) ≤ b.t := by exact_mod_cast h.positive hd
  refine ⟨b,he,?_⟩
  change describe b ≤ multiplier d * b.t
  unfold multiplier
  linarith only [hh,age_le b.t,ht,mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg d)]

theorem Journey.ticket (hd : 0 < d) (h : Journey d v s e w) :
    ∃ u, spells d v u ∧ ink u ≤ multiplier d * total d s e := by
  obtain ⟨b,hb,hu⟩ := h.last.label hd
  refine ⟨(b,revs s),⟨w,hb,h.tape⟩,?_⟩
  rw [ink,total,mul_add,add_comm]
  exact add_le_add h.trace.ink hu

theorem multiplier_pos (d : ℕ) : 0 < multiplier d := by unfold multiplier; positivity

theorem frequency_count (hd : 0 < d) (V : Finset (Ring3 m)) (R : ℝ)
    (hv : ∀ v ∈ V, ∃ s e w, Journey d v s e w ∧ total d s e ≤ R) :
    (V.card:ℝ) ≤ exp (multiplier d * R) := by
  have hp (v) (hh : v ∈ V) : ∃ u, spells d v u ∧ ink u ≤ multiplier d * R := by
    obtain ⟨s,e,w,h,hr⟩ := hv v hh
    obtain ⟨u,hu,he⟩ := h.ticket hd
    exact ⟨u,hu,he.trans (mul_le_mul_of_nonneg_left hr (multiplier_pos d).le)⟩
  have : Nonempty Ticket := ⟨⟨0,0,0⟩,[]⟩
  choose! f hf using hp
  have hi : Set.InjOn f ↑V := by
    intro u hu v hv he
    exact spells_unique (hf u hu).1 (by rw [he]; exact (hf v hv).1)
  have h := ink_budget.test (V.image f)
  rw [sum_image hi] at h
  have he := (sum_le_sum (fun v hh => exp_le_exp.mpr (neg_le_neg (hf v hh).2))).trans h
  rw [sum_const,nsmul_eq_mul,exp_neg,← div_eq_mul_inv,div_le_one (exp_pos _)] at he
  exact he

end MathFind.Raw
end
end
