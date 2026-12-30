import Conjectures.Cuts.Refute7675d03a45357e2a3d7ad569.Block

namespace GS03
noncomputable section
open Finset TH GS03Support
open scoped Classical

def mirrorSum (N : ℕ) (h : Seq) := h + rev N h

variable {m N q W n b a : ℕ} {T : Finset ℕ} {d e f h G w : Seq}

lemma mirror_thin (hs : Sparse q h 4) (N : ℕ) : Thin q N (mirrorSum N h) := by
  intro u v hv hv'
  have hr : (occupied (rev N h) u v).card ≤ 4 := by
    refine le_trans ?_ (hs (N-v) (N-u) (by omega))
    refine card_le_card_of_injOn (fun i => N+1-i) ?_ ?_
    · intro i hi
      obtain ⟨hi,hh⟩ := mem_filter.mp hi
      rw [mem_Ioc] at hi
      exact mem_filter.mpr ⟨mem_Ioc.mpr (by change N-v < N+1-i ∧ N+1-i ≤ N-u;omega),hh⟩
    · intro i hi j hj he
      have := mem_Ioc.mp (mem_filter.mp hi).1
      have := mem_Ioc.mp (mem_filter.mp hj).1
      change N+1-i=N+1-j at he
      omega
  refine (occ_union (a := h) (b := rev N h) u v ?_).trans (Nat.add_le_add (hs u v hv') hr)
  intro i _ hi hj
  rw [mirrorSum,Pi.add_apply,hi,hj,add_zero]

lemma reflect_mass (hf : ∀ i ∈ Icc 1 N, f (N+1-i) = f i) {x : ℕ} (hx : x ≤ N) :
    mass f x = mass f N - mass f (N-x) := by
  rw [← tail_mass f (by omega)]
  refine sum_bij (fun i _ => N+1-i) ?_ ?_ ?_ ?_
  · intro i hi; simp only [mem_Ioc,mem_Icc] at *; omega
  · intro i hi j hj he; simp only [mem_Icc] at *; omega
  · intro i hi; rw [mem_Ioc] at hi;exact ⟨N+1-i,mem_Icc.mpr (by omega),by omega⟩
  · intro i hi; exact (hf i (mem_Icc.mpr ⟨(mem_Icc.mp hi).1,(mem_Icc.mp hi).2.trans hx⟩)).symm

lemma complete (hne : N % 2 = 0) (hq : 3 ≤ q) (hb : b ≤ 1) (hn : 100 ≤ n)
    (hsz : N = (2*n+b)*q) (hd : ∀ i ∈ Icc 1 N, Dig (h i)) (hs : Thin q N h)
    (hr : ∀ i ∈ Icc 1 N, h (N+1-i) = h i) :
    ∃ f : Seq, (∀ i ∈ Icc 1 N, f (N+1-i) = f i) ∧
      (∀ i ∈ Icc 1 N, Ready h f i) ∧ mass f N = 2*(n:ℝ) ∧
      (∀ x ≤ N, |(q:ℝ)*mass f x - (x:ℝ)| ≤ 300*q) := by
  have hsz' : N = 2*(n*q) + b*q := by rw [hsz];ring
  have hq' : b*q ≤ q := (Nat.mul_le_mul_right _ hb).trans_eq (one_mul q)
  obtain ⟨g,hg,hm,hc⟩ := first_half hd hs hq hn (show N/2 ≤ N by omega)
    (by omega) (by omega)
  let f (i : ℕ) := if i ≤ N/2 then g i else g (N+1-i)
  have hf (i : ℕ) (hi : i ∈ Icc 1 N) : f (N+1-i) = f i := by
    rw [mem_Icc] at hi
    unfold f
    rw [show N+1-(N+1-i)=i by omega]
    split_ifs <;> first | rfl | omega
  have hl (x : ℕ) (hx : x ≤ N/2) : mass f x = mass g x :=
    sum_congr rfl fun i hi => ite_eq_left ((mem_Icc.mp hi).2.trans hx)
  have hz : mass f N = 2*(n:ℝ) := by
    have he := reflect_mass hf (x := N/2) (by omega)
    rw [show N-N/2=N/2 by omega,hl _ le_rfl,hm] at he
    linarith only [he]
  refine ⟨f,hf,?_,hz,?_⟩
  · intro i hi
    by_cases hit : i ≤ N/2
    · simp only [Ready,f,ite_eq_left hit]
      exact hg i (mem_Icc.mpr ⟨(mem_Icc.mp hi).1,hit⟩)
    · have := mem_Icc.mp hi
      simp only [Ready,f,ite_eq_right hit,← hr i hi]
      exact hg (N+1-i) (mem_Icc.mpr (by omega))
  · intro x hx
    by_cases hxl : x ≤ N/2
    · rw [hl _ hxl]
      exact (hc x hxl).trans (by linarith only [Nat.cast_nonneg (α := ℝ) q])
    · have ht := abs_le.mp (hc (N-x) (by omega))
      rw [reflect_mass hf hx,hz,hl _ (by omega)]
      rw [Nat.cast_sub hx] at ht
      have h₁ : (N:ℝ) = 2*((n:ℝ)*q)+(b:ℝ)*q := by exact_mod_cast hsz'
      have h₂ : (b:ℝ)*q ≤ q := by exact_mod_cast hq'
      rw [abs_le]; constructor <;> linarith only [ht,h₁,h₂,Nat.cast_nonneg (α := ℝ) q,
        mul_nonneg (Nat.cast_nonneg (α := ℝ) b) (Nat.cast_nonneg (α := ℝ) q)]

lemma mask_digits (hd : Long N q W b a G d T) (he : Short N q w e)
    (hne : N % 2 = 0) (i : ℕ) (hi : i ∈ Icc 1 N) :
    Dig (mirrorSum N (d+e) i) ∧
      ∀ p : Bool, d i + dir N e p i = 0 ∨ d i + dir N e p i = mirrorSum N (d+e) i := by
  let j := N+1-i
  have hi' := mem_Icc.mp hi
  have hj : j ∈ Icc 1 N := mem_Icc.mpr (by unfold j;omega)
  have h₁ := hd.res i hi
  have h₂ := hd.res j hj
  have h₃ := he.res i hi
  have h₄ := he.res j hj
  have hs : i+j=N+1 := by unfold j;omega
  rw [mirrorSum,Pi.add_apply,Pi.add_apply,rev,Pi.add_apply]
  change Dig (d i+e i+(d j+e j)) ∧
    ∀ p : Bool, _ ∨ _ = d i + e i + (d j+e j)
  by_cases hdi : d i ≠ 0
  · have h₅ : d j = 0 := by by_contra h;have := h₁ hdi;have := h₂ h;omega
    have h₆ : e i = 0 := by by_contra h;have := h₁ hdi;have := h₃ h;omega
    have h₇ : e j = 0 := by by_contra h;have := h₁ hdi;have := h₄ h;omega
    simp only [h₅,h₆,h₇,add_zero]
    exact ⟨hd.dig i hi,fun p => by cases p <;> simp [dir,rev,← show j=N+1-i from rfl,h₆,h₇]⟩
  push Not at hdi
  by_cases hdj : d j ≠ 0
  · have h₆ : e i = 0 := by by_contra h;have := h₂ hdj;have := h₃ h;omega
    have h₇ : e j = 0 := by by_contra h;have := h₂ hdj;have := h₄ h;omega
    simp only [hdi,h₆,h₇,zero_add,add_zero]
    exact ⟨hd.dig j hj,fun p => by cases p <;> simp [dir,rev,← show j=N+1-i from rfl,h₆,h₇]⟩
  push Not at hdj
  simp only [hdi,hdj,zero_add]
  by_cases hei : e i ≠ 0
  · have h₇ : e j = 0 := by by_contra h;have := h₃ hei;have := h₄ h;omega
    rw [h₇,add_zero]
    exact ⟨he.dig i hi,fun p => by cases p <;> simp [dir,rev,← show j=N+1-i from rfl,h₇]⟩
  push Not at hei
  rw [hei,zero_add]
  exact ⟨he.dig j hj,fun p => by cases p <;> simp [dir,rev,j,hei]⟩

lemma fill_both (hd : Long N q W b a G d T) (he : Short N q w e)
    (hne : N % 2 = 0) (hq : 3 ≤ q) (hb : b ≤ 1) (hn : 100 ≤ n)
    (hsz : N = (2*n+b)*q) :
    ∃ f : Seq, (∀ i ∈ Icc 1 N, f (N+1-i) = f i) ∧
      (∀ p i, i ∈ Icc 1 N → Bit (f i+d i+dir N e p i)) ∧ mass f N = 2*(n:ℝ) ∧
      (∀ x ≤ N, |(q:ℝ)*mass f x - (x:ℝ)| ≤ 300*q) := by
  have hr (i : ℕ) (hi : i ∈ Icc 1 N) :
      mirrorSum N (d+e) (N+1-i) = mirrorSum N (d+e) i := by
    rw [mem_Icc] at hi
    simp only [mirrorSum,Pi.add_apply,rev,show N+1-(N+1-i)=i by omega]
    ring
  obtain ⟨f,hf,hh,hm,hc⟩ := complete hne hq hb hn hsz
    (fun i hi => (mask_digits hd he hne i hi).1) (mirror_thin (hd.sp.add he.sp) N) hr
  refine ⟨f,hf,?_,hm,hc⟩
  intro p i hi
  rw [add_assoc]
  rcases (mask_digits hd he hne i hi).2 p with h|h
  · rw [h,add_zero]; exact (hh i hi).1
  · rw [h]; exact (hh i hi).2

end
end GS03
