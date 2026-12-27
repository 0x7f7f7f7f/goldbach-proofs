import Mathlib

noncomputable section
namespace BxAdaptive

def grid (x : ℝ) := ∃ j : ℤ, ∃ l : ℕ, x = (j:ℝ)/2^l

lemma mid {x y : ℝ} (hx : grid x) (hy : grid y) :
    grid ((13*x+3*y)/16) := by
  obtain ⟨a,m,rfl⟩ := hx
  obtain ⟨b,n,rfl⟩ := hy
  refine ⟨13*a*2^n+3*b*2^m,m+n+4,?_⟩
  push_cast
  rw [pow_add, pow_add]
  field_simp
  ring

def step (η t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  if (p.2-p.1)^2 ≤ 512*η then p
  else if t ≤ (p.2-p.1)^2/64 then (p.1,(13*p.2+3*p.1)/16)
  else ((13*p.1+3*p.2)/16,p.2)

def run (η : ℝ) (h : ℕ → ℝ) : ℕ → ℝ × ℝ
  | 0 => (-1,1)
  | i+1 => step η (h i) (run η h i)

lemma past (η : ℝ) (h g : ℕ → ℝ) (i : ℕ)
    (q : ∀ j < i, h j = g j) : run η h i = run η g i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [run,run,q i (by omega),ih (fun j hj => q j (by omega))]

lemma state (η : ℝ) (hη : 0 ≤ η) (h : ℕ → ℝ) (i : ℕ) :
    let p := run η h i
    grid p.1 ∧ grid p.2 ∧ -1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1 ∧
    p.2-p.1 ≤ max (2*(13/16:ℝ)^i) (16*Real.sqrt (2*η)) := by
  induction i with
  | zero =>
    change grid (-1) ∧ grid 1 ∧ _
    exact ⟨⟨-1,0,by norm_num⟩,⟨1,0,by norm_num⟩,by norm_num [run]⟩
  | succ i ih =>
    obtain ⟨a,b,l,m,u,s⟩ := ih
    rw [run]
    dsimp only [step]
    split
    · rename_i hh
      refine ⟨a,b,l,m,u,le_max_of_le_right ?_⟩
      nlinarith [Real.sqrt_nonneg (2*η), Real.sq_sqrt (show 0 ≤ 2*η by positivity)]
    · rename_i hh
      have hh' : 16*Real.sqrt (2*η) < (run η h i).2 - (run η h i).1 := by
        have hp : 0 ≤ 2*η := by linarith
        nlinarith [Real.sq_sqrt hp,Real.sqrt_nonneg (2*η)]
      have hle := (le_max_iff.mp s).resolve_right (not_le.mpr hh')
      split
      · refine ⟨a,mid b a,l,?_,?_,le_max_of_le_left ?_⟩ <;> dsimp only <;> try rw [pow_succ]
        all_goals linarith
      · refine ⟨mid a b,b,?_,?_,u,le_max_of_le_left ?_⟩ <;> dsimp only <;> try rw [pow_succ]
        all_goals linarith


private theorem bxJ (r : ℝ) (hr : 0 ≤ r) (hu : r ≤ 1) :
    r^2/4 ≤ ((1+r)*Real.log (1+r)+(1-r)*Real.log (1-r))/2 ∧
    ((1+r)*Real.log (1+r)+(1-r)*Real.log (1-r))/2 ≤ r^2 := by
  have bounds (x : ℝ) (hx : 0 ≤ x) :
      2*x - 2*Real.sqrt x ≤ x*Real.log x ∧ x*Real.log x ≤ x*(x-1) := by
    rcases hx.eq_or_lt with h | h
    · subst x
      simp
    refine ⟨?_, mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos h) hx⟩
    have hp := Real.sqrt_pos.2 h
    have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
    rw [Real.log_inv, Real.log_sqrt hx] at hl
    have hm := mul_le_mul_of_nonneg_left hl hx
    have eq : x * (Real.sqrt x)⁻¹ = Real.sqrt x := by
      rw [← div_eq_mul_inv, div_eq_iff hp.ne', ← sq, Real.sq_sqrt hx]
    rw [mul_sub, eq] at hm
    linarith
  have hp : 0 ≤ 1+r := by linarith
  have hm : 0 ≤ 1-r := sub_nonneg.mpr hu
  obtain ⟨lp,up⟩ := bounds _ hp
  obtain ⟨lm,um⟩ := bounds _ hm
  refine ⟨?_, by linarith⟩
  have hprod : (Real.sqrt (1+r) * Real.sqrt (1-r))^2 = 1-r^2 := by
    rw [mul_pow, Real.sq_sqrt hp, Real.sq_sqrt hm]
    ring
  linarith [sq_nonneg (1 - Real.sqrt (1+r) * Real.sqrt (1-r)),
    sq_nonneg (2 - Real.sqrt (1+r) - Real.sqrt (1-r)),
    Real.sq_sqrt hp, Real.sq_sqrt hm]

def signal (c t : ℝ) :=
  let r := (c-t)/2
  ((1+r)*Real.log (1+r)+(1-r)*Real.log (1-r))/2

lemma stays (η c t : ℝ) (p : ℝ × ℝ)
    (hl : -1 ≤ p.1) (hu : p.2 ≤ 1) (hc : p.1 ≤ c ∧ c ≤ p.2)
    (ht : signal c p.1/2 - η ≤ t ∧ t ≤ signal c p.1 + η) :
    (step η t p).1 ≤ c ∧ c ≤ (step η t p).2 := by
  obtain ⟨a,b⟩ := hc
  have hb : ((c-p.1)/2)^2/4 ≤ signal c p.1 ∧ signal c p.1 ≤ ((c-p.1)/2)^2 :=
    bxJ _ (by linarith) (by linarith)
  obtain ⟨s1,s2⟩ := hb
  obtain ⟨t1,t2⟩ := ht
  unfold step
  split
  · exact ⟨a,b⟩
  split
  · refine ⟨a,?_⟩
    dsimp only
    by_contra! he
    nlinarith [sq_le_sq₀ (show 0 ≤ 13*(p.2-p.1) by linarith)
      (show 0 ≤ 16*(c-p.1) by linarith) |>.mpr (by linarith)]
  · refine ⟨?_,b⟩
    dsimp only
    by_contra! he
    nlinarith [sq_le_sq₀ (show 0 ≤ 16*(c-p.1) by linarith)
      (show 0 ≤ 3*(p.2-p.1) by linarith) |>.mpr (by linarith)]

end BxAdaptive
open BxAdaptive




theorem Conjectures.TriangleLogSaving.Bx01 : (open scoped Classical in
let dy := fun t : ℝ => |t| ≤ 1 ∧ ∃ j : ℤ, ∃ l : ℕ, t = (j:ℝ)/2^l
let J := fun c t : ℝ =>
 let r := (c-t)/2
 ((1+r)*Real.log (1+r)+(1-r)*Real.log (1-r))/2
∀ η : ℝ, 0 ≤ η → ∀ k : ℕ,
 let Hist := Fin (2*k) → ℝ
 ∃ Q : Fin (2*k) → Hist → ℝ, ∃ lo hi : Hist → ℝ,
  (∀ i h, dy (Q i h)) ∧
  (∀ i h g, (∀ j, j < i → h j = g j) → Q i h = Q i g) ∧
  ∀ d : ℕ, ∀ X Y : (Fin d → Bool) → ℝ,
   (∀ w, |X w| = 1 ∧ |Y w| = 1) →
   let c := (∑ w, X w * Y w) / (2:ℝ)^d
   ∀ h : Hist, (∀ i, J c (Q i h)/2 - η ≤ h i ∧ h i ≤ J c (Q i h) + η) →
    -1 ≤ lo h ∧ lo h ≤ c ∧ c ≤ hi h ∧ hi h ≤ 1 ∧
    hi h - lo h ≤ max (2 * (3/4:ℝ)^k) (16 * Real.sqrt (2*η))) := by
  classical
  intro dy J η he k Hist
  let extend (h : Hist) (i : ℕ) := if e : i < 2*k then h ⟨i,e⟩ else 0
  let p (h : Hist) := run η (extend h)
  refine ⟨fun i h => (p h i.val).1,fun h => (p h (2*k)).1,fun h => (p h (2*k)).2,?_,?_,?_⟩
  · intro i h
    obtain ⟨a,_,l,m,u,_⟩ := state η he (extend h) i.val
    exact ⟨abs_le.mpr ⟨l,m.trans u⟩,a⟩
  · intro i h g q
    change (run η (extend h) i.val).1 = (run η (extend g) i.val).1
    rw [past η (extend h) (extend g) i.val (by
      intro j hj
      have hji := hj.trans i.isLt
      simp only [extend,dif_pos hji]
      exact q ⟨j,hji⟩ hj)]
  · intro d X Y hxy c h obs
    have h0 : |c| ≤ 1 := by
      unfold c
      rw [abs_div, abs_of_pos (show (0:ℝ) < 2^d by positivity),
        div_le_iff₀ (by positivity),one_mul]
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      simp [abs_mul,fun w => (hxy w).1,fun w => (hxy w).2,Fintype.card_fun]
    have inv (i : ℕ) (hi : i ≤ 2*k) : (p h i).1 ≤ c ∧ c ≤ (p h i).2 := by
      induction i with
      | zero => exact abs_le.mp h0
      | succ i ih =>
        obtain ⟨_,_,l,_,u,_⟩ := state η he (extend h) i
        have hi' : i < 2*k := hi
        change (step η (extend h i) (p h i)).1 ≤ c ∧ c ≤ (step η (extend h i) (p h i)).2
        apply stays η c _ _ l u (ih (by omega))
        rw [show extend h i = h ⟨i,hi'⟩ by simp [extend,hi']]
        exact obs ⟨i,hi'⟩
    obtain ⟨_,_,l,_,u,w⟩ := state η he (extend h) (2*k)
    obtain ⟨a,b⟩ := inv _ le_rfl
    refine ⟨l,a,b,u,w.trans (max_le_max ?_ le_rfl)⟩
    rw [pow_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) k) (by norm_num)
