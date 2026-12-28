import Conjectures.TriangleLogSaving.Rv01.CFreeze
import Conjectures.TriangleLogSaving.Rv01.CBoost

noncomputable section
namespace TriangleRv01.Low.Setup
open PrimeRows Finset Osc
open scoped Classical
variable {c : Case} (e : Setup c)

include e in
lemma p_le : c.p ≤ c.K :=
  (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) c.p).trans e.legal.sq

lemma freeze_low (x : Point c) (y : X c.K) {l : ℕ} (hl : l ∈ P e.q) :
    coord (e.freeze x y) l = value x l := by
  have hh := (mem_prime.mp hl).2.trans (e.q_le.trans e.p_le)
  rw [coord,freeze,Osc.num_eq hh,ite_eq_left hl]

lemma freeze_high (x : Point c) (y : X c.K) {r : ℕ} (hr : r ≤ c.K)
    (hf : free e.q r) (hu : 1 < r) :
    coord (e.freeze x y) r = coord y r := by
  rw [coord,freeze,Osc.num_eq hr,ite_eq_right (r_out hf hu)]
  rfl

lemma theta_eq (x : Point c) (y : X c.K) {l : ℕ} (hl : l ∈ P e.q) (k : ℕ) :
    Many.lifted (e.freeze x y) (Many.modify c.S e.twist) l k = e.theta x l k := by
  rw [Many.lifted,e.freeze_low x y hl]
  rfl

lemma phase_eq (x : Point c) (y : X c.K) {n : ℕ} (hn : n ∈ Finset.Icc 1 c.K) :
    c.phase e.q e.twist (e.freeze x y) n = Many.phase e.q (e.theta x) y n := by
  rw [Case.phase,← Many.phase_exact e.twists,Many.phase,Many.phase,Pi.add_apply,Pi.add_apply]
  congr 1
  · rw [Many.spinAngle,Many.spinAngle]
    by_cases h : rough e.q n = 1
    · simp [h]
    have hp := r_pos e.q (mem_Icc.mp hn).1
    rw [e.freeze_high x y ((r_le _ _).trans (mem_Icc.mp hn).2)
      (r_free _ (mem_Icc.mp hn).1) (by omega)]
  exact sum_congr rfl fun l _ => e.theta_eq x y l.property _

lemma phase_row (x : Point c) (y : X c.K) {m : ℕ} (hm : m ∈ Many.roughs e.q c.K)
    {i : Index c} (hi : i ∈ held c m) (hi' : e.q = c.p ∨ (i e.pin).val = 0) :
    c.phase e.q e.twist (e.freeze x y) (m*Many.part i) =
      2*Real.pi*(if m=1 then 0 else coord y m) + Many.pitch (e.theta x) i := by
  obtain ⟨hp,_,hf⟩ := Many.roughs_mem.mp hm
  rw [e.phase_eq x y (mem_Icc.mpr ⟨Nat.mul_pos hp (Many.part_pos i),(held_mem.mp hi).2⟩)]
  rcases hi' with he|he
  · rw [he] at hf ⊢
    rw [← padded_part hp hi,Many.phase_part _ _ hf hp,padded_pitch hp hi]
  have h₁ : smooth e.q (Many.part i) = Many.part i := by
    rcases e.adjacent with h|h
    · rw [h,Many.smooth_part]
    have h₀ : (Many.part i).factorization c.p = 0 := (Many.part_fact i e.pin).trans he
    have hs := Many.smooth_part i
    rw [smooth_step e.legal.prime,h₀,pow_zero,one_mul] at hs
    rw [h,hs]
  let j := Many.encode e.q c.K (Many.part i)
  have hj : Many.part j = Many.part i :=
    (Many.encode_part (label_le hp hi)).trans h₁
  rw [← hj,Many.phase_part _ _ hf hp]
  congr 1
  have hb : Many.pitch (e.theta x) j = Many.biasAngle e.q (e.theta x) (Many.part i) :=
    sum_congr rfl fun l _ => by rw [Many.encode_val (label_le hp hi)]
  have hc : Many.pitch (e.theta x) i = Many.biasAngle c.p (e.theta x) (Many.part i) :=
    sum_congr rfl fun l _ => by rw [Many.part_fact i l]
  rw [hb,hc,Many.biasAngle,Many.biasAngle]
  let f := fun l : ℕ => e.theta x l ((Many.part i).factorization l)
  rw [sum_coe_sort (P e.q) f,sum_coe_sort (P c.p) f]
  apply sum_subset
  · exact fun l hl => mem_prime.mpr ⟨(mem_prime.mp hl).1,(mem_prime.mp hl).2.trans e.q_le⟩
  intro l hl hn
  have h : l=c.p := by
    have hp' := (mem_prime.mp hl).2
    have hq' : ¬l ≤ e.q := fun hu => hn (mem_prime.mpr ⟨(mem_prime.mp hl).1,hu⟩)
    have := e.pred
    omega
  subst l
  change e.theta x e.pin ((Many.part i).factorization e.pin) = 0
  rw [Many.part_fact,he]
  change e.theta x c.p 0 = 0
  rw [e.high_theta x e.legal.next]
  simp

end TriangleRv01.Low.Setup
