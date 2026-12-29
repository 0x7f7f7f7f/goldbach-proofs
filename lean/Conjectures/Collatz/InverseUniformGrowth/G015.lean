import Conjectures.Collatz.InverseUniformGrowth.G016
section
 
noncomputable section
namespace MathFind.Bridge.High

open Ternary.Words Ternary.Shortcut Ternary.Syracuse Finset
open scoped Classical


 
def encode (w : Word) : List ℕ :=
  w.reverseRecOn [] (fun u b g =>
    if b then (u.length+1-g.sum)::g else g)

theorem encode_nil : encode [] = [] := by
  simp only [encode,List.reverseRecOn_nil]

theorem encode_zero (w : Word) : encode (w++[false]) = encode w := by
  simp [encode]

theorem encode_one (w : Word) :
    encode (w++[true]) = (w.length+1-(encode w).sum)::encode w := by
  simp [encode]

theorem encode_ok (w : Word) :
    Valid (encode w) ∧ (encode w).sum ≤ w.length ∧ (encode w).length = ones w := by
  induction w using List.reverseRecOn with
  | nil => simp [encode_nil,Valid,ones]
  | append_singleton u b ih =>
    obtain ⟨hv,hs,hl⟩ := ih
    cases b with
    | false =>
      rw [encode_zero, ones_append, List.length_append]
      simp only [List.length_singleton,ones,add_zero]
      exact ⟨hv,by omega,hl⟩
    | true =>
      rw [encode_one,ones_append,List.length_append,valid_cons,List.sum_cons,List.length_cons]
      simp only [List.length_cons,ones,hl]
      exact ⟨⟨by omega,hv⟩,by omega,trivial⟩

theorem ones_le_length (w : Word) : ones w ≤ w.length := by
  obtain ⟨hv,hs,hl⟩ := encode_ok w
  rw [← hl]
  exact (length_le hv).trans hs

theorem numeral_snoc (w : Word) (b : Bool) :
    numerator (w++[b]) = 2*numerator w + if b then (3:ℤ)^ones w else 0 := by
  induction w with
  | nil => cases b <;> simp [numerator,ones]
  | cons a w ih =>
    cases a with
    | false => simpa only [List.cons_append,numerator,ones] using ih
    | true =>
      cases b <;>
        simp only [List.cons_append,numerator,ones,List.length_append,List.length_singleton,
          ih,pow_succ,Bool.false_eq_true,ite_false,ite_true] <;> ring

theorem numerator_gap (w : Word) :
    numerator w = (2:ℤ)^(w.length-(encode w).sum) * (num (encode w) : ℤ) := by
  induction w using List.reverseRecOn with
  | nil => simp [numerator,encode_nil]
  | append_singleton w b ih =>
    obtain ⟨_,hs,hl⟩ := encode_ok w
    have hu : w.length+1-(encode w).sum=w.length-(encode w).sum+1 := by omega
    cases b with
    | false =>
      rw [numeral_snoc,encode_zero,List.length_append,List.length_singleton,ih,hu,pow_succ]
      simp
      ring
    | true =>
      rw [numeral_snoc,encode_one,List.length_append,List.length_singleton,ih,
        List.sum_cons,show w.length+1-(encode w).sum + (encode w).sum = w.length+1 by omega,
        Nat.sub_self,num_cons,hu,hl]
      simp only [Nat.cast_add,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,
        pow_zero,one_mul,pow_succ,ite_true]
      ring

 
theorem hit_iff_gap (j : ℕ) (x : ℤ) (w : Word) :
    hit j x w ↔ residue j (encode w) = (x : ZMod (3^j)) := by
  have hi : hit j x w ↔
      (numerator w : ZMod (3^j)) = ((2:ℤ)^w.length*x : ℤ) := by
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
    simp only [hit,Nat.cast_pow,Nat.cast_ofNat]
  have hu : IsUnit ((2:ZMod (3^j)) ^ w.length) := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using unit_two j w.length
  have ht : (numerator w : ZMod (3^j)) =
      2^w.length * residue j (encode w) := by
    have h := residue_clear j (encode w)
    rw [Nat.cast_pow,Nat.cast_ofNat,mul_comm] at h
    rw [numerator_gap,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_natCast,
      ← h,← mul_assoc,← pow_add,Nat.sub_add_cancel (encode_ok w).2.1]
  rw [hi,ht,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,hu.mul_right_inj]

theorem codes_step (k : ℕ) (f : List ℕ → ℝ) :
    ∑ g ∈ codes (k+1), f g =
      ∑ g ∈ codes k, (f g + f ((k+1-g.sum)::g)) := by
  let bump := fun g : List ℕ => (k+1-g.sum)::g
  have hd : Disjoint (codes k) ((codes k).image bump) := by
    apply disjoint_left.mpr
    intro v hv hb
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hb
    have ha := (mem_codes.mp hv).2
    have ht := (mem_codes.mp hu).2
    simp only [bump,List.sum_cons] at ha
    omega
  have hi : Set.InjOn bump ↑(codes k) := by
    intro u _ v _ he
    exact (List.cons.inj he).2
  rw [codes,sum_union hd,sum_image hi,sum_add_distrib]


 
theorem avg_gap (k : ℕ) (f : List ℕ → ℝ) :
    avg k (fun w => (3:ℝ)^ones w * f (encode w)) =
      (3/4:ℝ)^k * ∑ g ∈ codes k, f g := by
  induction k generalizing f with
  | zero => simp [avg,ones,encode_nil,codes]
  | succ k ih =>
    let G := fun g : List ℕ => f g + f ((k+1-g.sum)::g)
    rw [avg_cat]
    refine (avg_eqOn k
      (g := fun w => (3/4:ℝ) * ((3:ℝ)^ones w * G (encode w))) ?_).trans ?_
    · intro w hw
      simp only [avg,ones_append,ones,encode_zero,encode_one,hw,G,add_zero,pow_succ]
      ring
    · rw [avg_mul,ih,codes_step,pow_succ']
      exact (mul_assoc _ _ _).symm

end MathFind.Bridge.High
end
end

section
 
noncomputable section
namespace MathFind.Bridge.High

open Ternary.Words Ternary.Shortcut Ternary.Syracuse Finset
open scoped Classical

def fibre (r j : ℕ) (x : ℤ) (w : Word) := mark (ones w=r) * probe j x w

theorem fibre_nonneg (r j : ℕ) (x : ℤ) (w : Word) : 0 ≤ fibre r j x w :=
  mul_nonneg (mark_nonneg _) (probe_nonneg _ _ _)

theorem count_eq_codes (k r : ℕ) (x : ZMod (3^r)) :
    MathFind.UpperTail.count k r x =
      ((codes k).filter fun g => g.length=r ∧ residue r g=x).card := by
  unfold MathFind.UpperTail.count
  refine card_bij (fun v _ => letters v) ?_ ?_ ?_
  · intro v hv
    obtain ⟨h1,h2⟩ := (mem_filter.mp hv).2
    exact mem_filter.mpr ⟨mem_codes.mpr ⟨valid_letters v,h1⟩,length_letters _,h2⟩
  · intro v _ u _ he
    exact letters_injective he
  · intro g hg
    obtain ⟨hm,hl,hr⟩ := mem_filter.mp hg
    obtain ⟨hv,hs⟩ := mem_codes.mp hm
    obtain ⟨v,rfl⟩ := letters_cover hv hs hl
    exact ⟨v,mem_filter.mpr ⟨mem_univ _,hs,hr⟩,rfl⟩

 
theorem full_fibre (k r : ℕ) (x : ℤ) :
    avg k (fibre r r x) =
      (MathFind.UpperTail.count k r (x : ZMod (3^r)) : ℝ) * (3/4:ℝ)^k := by
  let f := fun g : List ℕ => if g.length=r ∧ residue r g=(x : ZMod (3^r)) then (1:ℝ) else 0
  have he (w : Word) : fibre r r x w = 3^ones w * f (encode w) := by
    by_cases hr : ones w=r
    · by_cases hx : hit r x w
      · have hz := (hit_iff_gap r x w).mp hx
        simp [fibre,mark,probe,f,(encode_ok w).2.2,hr,hx,hz]
      · have hz := mt (hit_iff_gap r x w).mpr hx
        simp [fibre,mark,probe,f,(encode_ok w).2.2,hr,hx,hz]
    · simp [fibre,mark,f,(encode_ok w).2.2,hr]
  rw [show fibre r r x = fun w => 3^ones w * f (encode w) from funext he,avg_gap,
    count_eq_codes,mul_comm ((Finset.card _):ℝ)]
  congr 1
  unfold f
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]

theorem lift_digit {j : ℕ} {x : ℤ} {w : Word} (hx : hit j x w) :
    hit (j+1) x w ∨ hit (j+1) (x+3^j) w ∨ hit (j+1) (x-3^j) w := by
  have hd : ¬(3:ℤ) ∣ 2^w.length := by
    simpa only [mul_one] using mt (cancel_two 1 w.length).mp (by decide)
  obtain ⟨y,hy⟩ := hx
  have ht : (3:ℤ) ∣ y ∨ (3:ℤ) ∣ y+2^w.length ∨ (3:ℤ) ∣ y-2^w.length := by
    have hq : 2^w.length % (3:ℤ) = 1 ∨ 2^w.length % (3:ℤ) = 2 := by omega
    have hm : y % 3=0 ∨ y % 3=1 ∨ y % 3=2 := by omega
    rcases hq with hq|hq <;> rcases hm with hm|hm|hm <;> omega
  rcases ht with h|h|h
  · left
    unfold hit
    rw [hy,pow_succ]
    exact mul_dvd_mul_left _ h
  · right; left
    unfold hit
    rw [show 2^w.length * (x+3^j) - numerator w =
      3^j * (y+2^w.length) by rw [mul_add,← sub_add_eq_add_sub,hy];ring,pow_succ]
    exact mul_dvd_mul_left _ h
  · right; right
    unfold hit
    rw [show 2^w.length * (x-3^j) - numerator w =
      3^j * (y-2^w.length) by rw [mul_sub,sub_right_comm,hy];ring,pow_succ]
    exact mul_dvd_mul_left _ h

theorem split_fibre {r j : ℕ} (hj : j < r) (x : ℤ) (w : Word) :
    3*fibre r j x w ≤ fibre r (j+1) x w + fibre r (j+1) (x+3^j) w +
      fibre r (j+1) (x-3^j) w := by
  have hl (y : ℤ) (hy : hit (j+1) y w) (hr : ones w=r) :
      fibre r (j+1) y w = (3:ℝ)^(j+1) := by simp [fibre,mark,probe,hr,hj,hy]
  have h0 := fibre_nonneg r (j+1) x w
  have h1 := fibre_nonneg r (j+1) (x+3^j) w
  have h2 := fibre_nonneg r (j+1) (x-3^j) w
  by_cases hr : ones w=r
  · by_cases hx : hit j x w
    · have hp : 3*fibre r j x w = (3:ℝ)^(j+1) := by
        simp [fibre,mark,probe,hr,hj.le,hx,pow_succ']
      rcases lift_digit hx with h|h|h
      · linarith only [hl _ h hr,hp,h1,h2]
      · linarith only [hl _ h hr,hp,h0,h2]
      · linarith only [hl _ h hr,hp,h0,h1]
    · have hz : fibre r j x w=0 := by simp [fibre,mark,probe,hx]
      linarith only [hz,h0,h1,h2]
  · have hz : fibre r j x w=0 := by simp [fibre,mark,hr]
    linarith only [hz,h0,h1,h2]


 
theorem lift_fibre (k r j : ℕ) (hj : j ≤ r) (x : ℤ) :
    ∃ y : ℤ, avg k (fibre r j x) ≤ avg k (fibre r r y) := by
  generalize he : r-j=n
  induction n generalizing j x with
  | zero =>
    have : j=r := by omega
    subst j
    exact ⟨x,le_rfl⟩
  | succ n ih =>
    have ht : j < r := by omega
    have hh := avg_mono k (split_fibre ht x)
    rw [avg_mul,avg_add,avg_add] at hh
    have hm : ∃ y : ℤ, avg k (fibre r j x) ≤ avg k (fibre r (j+1) y) := by
      by_contra! h
      linarith only [hh,h x,h (x+3^j),h (x-3^j)]
    obtain ⟨v,hv⟩ := hm
    obtain ⟨u,hu⟩ := ih (j+1) ht v (by omega)
    exact ⟨u,hv.trans hu⟩

theorem clipped_count (k r j : ℕ) (x : ℤ) :
    ∃ y : ZMod (3^r), avg k (fibre r (min j r) x) ≤
      (MathFind.UpperTail.count k r y : ℝ) * (3/4:ℝ)^k := by
  obtain ⟨y,hy⟩ := lift_fibre k r _ (min_le_right j r) x
  exact ⟨y,hy.trans_eq (full_fibre k r y)⟩

end MathFind.Bridge.High
end
end

section
 
noncomputable section
namespace MathFind.Bridge
open Finset Filter Real High
open scoped Classical

def highMark (k : ℕ) (w : Word) : ℝ := mark (13*k ≤ 50*ones w)

 
theorem sum_fibres (k j : ℕ) (x : ℤ) (good : ℕ → Prop) [DecidablePred good] :
    avg k (fun w => mark (good (ones w)) * probe (min j (ones w)) x w) =
      ∑ r ∈ (range (k+1)).filter good,
        avg k (fibre r (min j r) x) := by
  rw [← avg_sum k _ (fun r => fibre r (min j r) x)]
  apply avg_eqOn
  intro w hw
  have h : ones w ∈ range (k+1) := mem_range.mpr (by have := ones_le_length w; omega)
  simp only [fibre,mark]
  simp_rw [ite_mul,one_mul,zero_mul]
  rw [sum_ite_eq]
  simp [h]


 
theorem avg_le_counts (k j : ℕ) (x : ℤ) (good : ℕ → Prop) [DecidablePred good] :
    ∃ y : (r : ℕ) → ZMod (3^r),
      avg k (fun w => mark (good (ones w)) * probe (min j (ones w)) x w) ≤
        ∑ r ∈ (range (k+1)).filter good, (MathFind.UpperTail.count k r (y r) : ℝ) * (3/4:ℝ)^k := by
  rw [sum_fibres]
  choose y hy using fun r => clipped_count k r j x
  exact ⟨y, sum_le_sum fun r _ => hy r⟩

theorem high_word_eventually :
    ∀ᶠ k : ℕ in atTop, ∀ (j : ℕ) (x : ℤ),
      avg k (fun w => highMark k w * probe (min j (ones w)) x w) ≤ exp (-c₀*k) := by
  filter_upwards [MathFind.UpperTail.upper_tail] with k h
  intro j x
  obtain ⟨y,hy⟩ := avg_le_counts k j x (fun r => 13*k ≤ 50*r)
  have h' : -(k:ℝ)/40000 = -c₀*k := by unfold c₀; ring
  exact hy.trans ((h y).trans_eq (by rw [h']))

theorem high_mark_window {d a b : ℕ} (hab : a < b) (ha : d ∣ a) (hb : d ∣ b)
    (u v t : Word) (hu : u.length=a) (hv : v.length=b-a) :
    mark (bad d ((u++v)++t) a b) = highMark (b-a) v := by
  have h := count_window u v t hu (show (u++v).length=b by rw [List.length_append]; omega)
  unfold bad Ternary.Cover.high highMark
  simp only [h,ha,hb,true_and]

theorem high_sections_threshold :
    ∃ J₀ : ℕ, ∀ J ≥ J₀, ∀ d : ℕ, HighSections d J := by
  obtain ⟨J₀,hJ⟩ := eventually_atTop.mp high_word_eventually
  refine ⟨J₀,?_⟩
  intro J hh d a b hab ha hb hlen u hu
  refine ⟨highMark (b-a), fun _ => mark_nonneg _, ?_, hJ _ (hh.trans hlen)⟩
  intro v hv t
  exact (high_mark_window hab ha hb u v t hu hv).le

theorem high_sections_eventually :
    ∀ᶠ J : ℕ in atTop, ∀ d : ℕ, HighSections d J :=
  eventually_atTop.mpr high_sections_threshold

end MathFind.Bridge
end
end
