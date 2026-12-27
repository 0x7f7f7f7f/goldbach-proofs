import Conjectures.OddPerfect.ZelinskyZ12First397.BoxCell397

namespace Conjectures.OddPerfect.ZelinskyZ12First397

namespace Z12Box397
open Z12Reduce

def Rect.ranges (b : Rect) : List (ℕ × ℕ) :=
  [(3,3),(5,5),(17,17),(397,397),(719,719),
   (b.y0,b.y1),(b.uLo,b.uHi),(b.vLo,b.vHi)]

def checkCell (b : Rect) : Bool :=
  if b.uLo ≤ b.uHi ∧ b.vLo ≤ b.vHi ∧
      (A b.y0*(b.uLo-1) ≤ 5*b.vHi+1 ∨ 7*b.vLo < A b.y1*(b.uHi-1)) ∧
      (b.y0 < 24262734 ∨ 24262740 < b.y1) then
    checkBox 100000000 b.lo b.hi b.ranges
  else true

variable {n y u v : ℕ} {b : Rect}

/-- The only composite gap needed by this certificate. -/
private theorem composite_gap (hp : y.Prime) : y < 24262734 ∨ 24262740 < y := by
  by_contra! h
  obtain ⟨hl,hh⟩ := h
  have bad (p : ℕ) (hq : p.Prime) (hm : p < 24262734) : ¬p ∣ y :=
    fun hdiv => (hm.trans_le hl).ne ((Nat.prime_dvd_prime_iff_eq hq hp).mp hdiv)
  have h2 := bad 2 (by decide) (by decide)
  have h3 := bad 3 (by decide) (by decide)
  have h5 := bad 5 (by decide) (by decide)
  have h31 := bad 31 (by decide) (by decide)
  interval_cases y <;> omega

theorem checkCell_sound (s : Case n y u v) (h : b.Holds y (rad n))
    (hy : B < b.y0) (hc : checkCell b = true) : False := by
  obtain ⟨hul,huh,hvl,hvh⟩ := uv_bounds s h hy
  have hw : A b.y0*(b.uLo-1) ≤ 5*b.vHi+1 ∨ 7*b.vLo < A b.y1*(b.uHi-1) := by
    have hp : W y u ≤ 5 ∨ 7 ≤ W y u := by
      obtain ⟨k,hk⟩ := s.wOdd
      omega
    rcases hp with hsmall|hlarge
    · left
      have ha : A b.y0 ≤ A y := Nat.mul_le_mul_left _ (Nat.sub_le_sub_right h.1 1)
      exact (Nat.mul_le_mul ha (Nat.sub_le_sub_right hul 1)).trans
        (s.eq.symm.trans_le (Nat.add_le_add_right (Nat.mul_le_mul hsmall hvh) 1))
    · right
      have ha : A y ≤ A b.y1 := Nat.mul_le_mul_left _ (Nat.sub_le_sub_right h.2.1 1)
      exact (Nat.mul_le_mul hlarge hvl).trans_lt (lt_of_lt_of_le
        ((Nat.lt_succ_self _).trans_eq s.eq) (Nat.mul_le_mul ha (Nat.sub_le_sub_right huh 1)))
  have hgap : b.y0 < 24262734 ∨ 24262740 < b.y1 := by
    rcases composite_gap s.yp with hy'|hy'
    · exact .inl (h.1.trans_lt hy')
    · exact .inr (hy'.trans_le h.2.1)
  rw [checkCell,ite_eq_left ⟨hul.trans huh,hvl.trans hvh,hw,hgap⟩] at hc
  have hbox : List.Forall₂ inBox (support y u v) b.ranges :=
    .cons ⟨le_rfl,le_rfl⟩ (.cons ⟨le_rfl,le_rfl⟩ (.cons ⟨le_rfl,le_rfl⟩
      (.cons ⟨le_rfl,le_rfl⟩ (.cons ⟨le_rfl,le_rfl⟩ (.cons ⟨h.1,h.2.1⟩
        (.cons ⟨hul,huh⟩ (.cons ⟨hvl,hvh⟩ .nil)))))))
  exact screen_box s.n2 s.prim rfl s.bad s.gap s.primes s.nodup hbox h.2.2.1 h.2.2.2
    (by decide : 0 < 100000000) hc

inductive Plan
  | drop
  | keep
  | Y (m : ℕ) (left right : Plan)
  | R (m : ℕ) (left right : Plan)

def check : Plan → Rect → Bool
  | .drop,b => checkCell b
  | .keep,b => boxes.any fun c =>
      decide (c.y0 ≤ b.y0 ∧ b.y1 ≤ c.y1 ∧ c.lo ≤ b.lo ∧ b.hi ≤ c.hi)
  | .Y m l r,b => check l {b with y1 := min b.y1 m} &&
      check r {b with y0 := max b.y0 (m+1)}
  | .R m l r,b => check l {b with hi := min b.hi m} &&
      check r {b with lo := max b.lo (m+1)}

theorem check_sound {t : Plan} (s : Case n y u v) (h : b.Holds y (rad n))
    (hy : B < b.y0) (hc : check t b = true) : ∃ c ∈ boxes, c.Holds y (rad n) := by
  induction t generalizing b with
  | drop => exact (checkCell_sound s h hy hc).elim
  | keep =>
    rw [check] at hc
    obtain ⟨c,hm,hc⟩ := List.any_eq_true.mp hc
    have ht := of_decide_eq_true hc
    refine ⟨c,hm,?_⟩
    unfold Rect.Holds at h ⊢
    omega
  | Y m l r ihl ihr =>
    rw [check, Bool.and_eq_true] at hc
    by_cases ht : y ≤ m
    · apply ihl _ (by exact hy) hc.1
      simp only [Rect.Holds] at h ⊢
      omega
    · apply ihr _ (hy.trans_le (le_max_left _ _)) hc.2
      simp only [Rect.Holds] at h ⊢
      omega
  | R m l r ihl ihr =>
    rw [check, Bool.and_eq_true] at hc
    by_cases ht : rad n ≤ m
    · apply ihl _ (by exact hy) hc.1
      simp only [Rect.Holds] at h ⊢
      omega
    · apply ihr _ (by exact hy) hc.2
      simp only [Rect.Holds] at h ⊢
      omega

def root : Rect := ⟨B+1,3*B,K*B^3,2^210⟩

theorem root_check {t : Plan} (hc : check t root = true)
    (hn : 2 ≤ n) (ho : Odd n) (hk : n.primeFactors.card = 8) (hpr : Primitive n)
    (hb : ∀ p ∈ n.primeFactors, 2*rad n ≤ P n p)
    (hl : [3,5,17,397,719,y,u,v].toFinset = n.primeFactors)
    (hord : [3,5,17,397,719,y,u,v].Pairwise (· < ·)) :
    ∃ r ∈ boxes, r.y0 ≤ y ∧ y ≤ r.y1 ∧ r.lo ≤ rad n ∧ rad n ≤ r.hi := by
  have s := case_of hn ho hk hpr hb hl hord
  exact check_sound s (b := root) (root_bounds s) (Nat.lt_succ_self B) hc

end Z12Box397

end Conjectures.OddPerfect.ZelinskyZ12First397
