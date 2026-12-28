import Conjectures.ArxivProblems.FourHomogeneous.Part02
import Conjectures.ArxivProblems.FourHomogeneous.Part10
import Conjectures.ArxivProblems.FourHomogeneous.Part16
import Conjectures.ArxivProblems.FourHomogeneous.Part26
import Conjectures.ArxivProblems.FourHomogeneous.Part28

/-! Cubic graph colourings. Original proofs by the Codex team. -/

/- EndTheta -/
section
namespace Chroma.Frame
open Finset Chroma.OS

variable {V : Type} [DecidableEq V] {H : Frame V} {T E : Finset V} {L : ℕ}

/-- At most one of the two long arms meets the exceptional set internally. -/
private theorem theta_free_arm (R : H.Routes) (hr : R.Theta) (hs : E.card ≤ 1) :
    ∃ x y l, H.Arm x y l ∧ y ∈ H.nb x ∧ 0 < l.length ∧ l.length % 2 = 0 ∧
      ∀ z ∈ l, z ∉ E := by
  obtain ⟨x,y,_,hj⟩ := card_eq_two.mp hr.1
  have hx : x ∈ H.joints := by rw [hj]; simp
  obtain ⟨hy,he⟩ := R.theta_out hr hj
  have hc : ((H.nb x).erase y).card = 2 := by rw [card_erase_of_mem hy,mem_joints.mp hx]
  obtain ⟨a,ha,hfree⟩ : ∃ a ∈ (H.nb x).erase y, ∀ z ∈ R.path x a, z ∉ E := by
    obtain ⟨a,b,hab,heq⟩ := card_eq_two.mp hc
    have ha : a ∈ (H.nb x).erase y := by rw [heq]; simp
    have hb : b ∈ (H.nb x).erase y := by rw [heq]; simp
    by_cases h : ∃ z ∈ R.path x a, z ∈ E
    · obtain ⟨z,hz,hm⟩ := h
      refine ⟨b,hb,?_⟩
      intro w hw hn
      obtain rfl := card_le_one_iff.mp hs hm hn
      have pa := R.arm hx (mem_erase.mp ha).2
      have pb := R.arm hx (mem_erase.mp hb).2
      rcases pa.overlap pb hz hw with ⟨_,hd,hp⟩ | ⟨_,hd,_⟩
      · apply hab
        rw [← R.head hx (mem_erase.mp ha).2,hp,hd,R.head hx (mem_erase.mp hb).2]
      exact pa.ne hd.symm
    exact ⟨a,ha,fun z hz hn => h ⟨z,hz,hn⟩⟩
  obtain ⟨hne,ha⟩ := mem_erase.mp ha
  have q := R.arm hx ha
  rw [R.pair_dst hj ha] at q
  exact ⟨x,y,_,q,hy,Nat.pos_of_ne_zero ((R.pair_zero hj ha).not.mpr hne),
    Nat.even_iff.mp (he _ ha),hfree⟩

/-- The default value of the list is the vertex following its last entry. -/
private theorem theta_line_edge {x y z : V} {l : List V} (h : H.Line y x l)
    (hz : z ∈ H.nb y) (i : ℕ) (hi : i < l.length + 2) :
    (x :: (l ++ [y])).getD (i+1) z ∈ H.nb ((x :: (l ++ [y])).getD i z) := by
  induction l generalizing x i with
  | nil =>
    change i < 2 at hi
    interval_cases i
    · exact h.head_mem
    · exact hz
  | cons a l ih =>
    cases i with
    | zero => exact h.head_mem
    | succ i =>
      rw [Line] at h
      exact ih h.2.2.2 i (Nat.lt_of_succ_lt_succ hi)

private theorem theta_close_arm {x y : V} {l : List V} (q : H.Arm x y l)
    (hy : y ∈ H.nb x) (hp : 0 < l.length) :
    H.Circuit (l.length + 2) (fun i => (x :: (l ++ [y])).getD i x) := by
  let s := x :: (l ++ [y])
  have hs : s.length = l.length + 2 := by simp [s]
  refine ⟨by omega,?_,?_⟩
  · intro i hi j hj he
    change s.getD i x = s.getD j x at he
    rw [List.getD_eq_getElem _ _ (hs.symm ▸ mem_range.mp hi),
      List.getD_eq_getElem _ _ (hs.symm ▸ mem_range.mp hj)] at he
    exact q.2.2.1.getElem_inj_iff.mp he
  · intro i hi
    have he := theta_line_edge q.line (H.symm hy) i hi
    change s.getD (roll (l.length + 2) i) x ∈ H.nb (s.getD i x)
    rw [roll]
    split
    · exact he
    next hn =>
      change s.getD (i+1) x ∈ H.nb (s.getD i x) at he
      have hlast : s.getD (i+1) x = x := by
        rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega)]
        rfl
      rw [hlast] at he
      exact he

theorem EndBlock.theta_window (d : H.EndBlock T E) (p : H.Shade) (hl : H.Linked 1)
    (hb : ¬ H.Filled) (ht : ¬ (H.restrict T).OddRing) (R : (H.restrict T).Routes)
    (hr : R.Theta) (hf : H.NoEvenBelow L) : ∃ v, H.Pane (L - 2) v v := by
  obtain ⟨x,y,l,q,hy,hp,he,hfree⟩ := theta_free_arm R hr d.small
  let v := fun i => (x :: (l ++ [y])).getD i x
  have c : H.Circuit (l.length + 2) v := by
    have a := theta_close_arm q hy hp
    exact ⟨a.size,a.inj,fun i hi => H.restrict_sub _ _ (a.edge i hi)⟩
  have bound : L ≤ l.length + 2 :=
    le_of_not_gt (fun h => hf _ h (by omega) ⟨v,c⟩)
  have inside (i : ℕ) (hi : i < L - 2) : v (i+1) ∈ l := by
    change (l ++ [y]).getD i x ∈ l
    rw [List.getD_eq_getElem _ _ (by simp; omega),List.getElem_append_left (by omega)]
    exact List.getElem_mem _
  refine ⟨fun i => v (i+1),fun i hi => (mem_inter.mp (q.in_verts (inside i hi))).1,?_,?_,?_⟩
  · intro i hi j hj eq
    replace hi := mem_range.mp hi
    replace hj := mem_range.mp hj
    exact Nat.succ.inj (c.inj (mem_range.mpr (by omega : i+1 < l.length + 2))
      (mem_range.mpr (by omega : j+1 < l.length + 2)) eq)
  · intro i hi
    have h := c.edge (i+1) (by omega)
    rwa [roll,ite_eq_left (by omega)] at h
  · intro i hi
    have hm := inside i hi
    have hv := q.in_verts hm
    have hd := q.degree hm
    have hu : v (i+1) ∈ T := (mem_inter.mp hv).2
    refine Or.inl ⟨rfl,?_⟩
    suffices H.nb (v (i+1)) = (H.restrict T).nb (v (i+1)) by rwa [this]
    refine Subset.antisymm ?_ (H.restrict_sub _ _)
    intro z hz
    refine H.restrict_mem.mpr ⟨hu,hz,?_⟩
    by_contra hn
    have hone := d.tip _ hu (hfree _ hm) z hz hn
    have hbz : H.nb z = {v (i+1)} :=
      (eq_of_subset_of_card_le (singleton_subset_iff.mpr (H.symm hz))
        (by rw [hone,card_singleton])).symm
    exact hl.not_soft_of_leaf p.live hb d.block hu hn hbz (p.nonring hl hb d.block ht _ hv hd.le)

end Chroma.Frame
end

/- EarGrid -/
section
/- Each byte corresponds to one oriented (i,j,t). The top bit records a
comparison. Add/subtract the *entire* arrays before reading the top bits. -/
namespace Chroma.EarGrid

def row (r : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => row r f k + (f k <<< (k*r))

theorem row_add (r : ℕ) (f g : ℕ → ℕ) (m : ℕ) :
    row r f m + row r g m = row r (fun i => f i + g i) m := by
  induction m with
  | zero => rfl
  | succ k ih =>
    rw [row,row,row,← ih,Nat.shiftLeft_eq,Nat.shiftLeft_eq,Nat.shiftLeft_eq,Nat.add_mul]
    omega

theorem row_mul (r c : ℕ) (f : ℕ → ℕ) (m : ℕ) :
    c * row r f m = row r (fun i => c * f i) m := by
  induction m with
  | zero => simp [row]
  | succ k ih =>
    rw [row,row,Nat.mul_add,ih,Nat.shiftLeft_eq,Nat.shiftLeft_eq,Nat.mul_assoc]

theorem row_congr {r m : ℕ} {f g : ℕ → ℕ} (h : ∀ i < m, f i = g i) :
    row r f m = row r g m := by
  induction m with
  | zero => rfl
  | succ k ih =>
    rw [row,row,h _ (Nat.lt_succ_self _),ih fun i hi => h i (Nat.lt_succ_of_lt hi)]

theorem row_lt {r m : ℕ} {f : ℕ → ℕ} (h : ∀ i < m, f i < 2^r) :
    row r f m < 2^(m*r) := by
  induction m with
  | zero => simp [row]
  | succ k ih =>
    have hl := ih fun i hi => h i (Nat.lt_succ_of_lt hi)
    have hu := Nat.mul_le_mul_right (2^(k*r)) (h k (Nat.lt_succ_self _))
    rw [Nat.succ_mul] at hu
    rw [row,Nat.shiftLeft_eq,Nat.succ_mul,pow_add,Nat.mul_comm (2^(k*r))]
    omega

theorem bit_row {r m i d : ℕ} {f : ℕ → ℕ} (h : ∀ j < m, f j < 2^r)
    (hi : i < m) (hd : d < r) :
    (row r f m).testBit (i*r+d) = (f i).testBit d := by
  induction m with
  | zero => omega
  | succ k ih =>
    rw [row,Nat.shiftLeft_eq,Nat.mul_comm (f k)]
    have hk : ∀ j < k, f j < 2^r := fun j hj => h j (Nat.lt_succ_of_lt hj)
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi|rfl
    · have hz : i*r+d < k*r :=
        calc
          _ < (i+1)*r := by rw [Nat.succ_mul]; omega
          _ ≤ _ := Nat.mul_le_mul_right _ hi
      have e := congrArg (fun a : ℕ => a.testBit (i*r+d))
        (Nat.add_mul_mod_self_left (row r f k) (2^(k*r)) (f k))
      simpa only [Nat.testBit_mod_two_pow,decide_eq_true hz,Bool.true_and,ih hk hi] using e
    · rw [Nat.add_comm (i*r),← Nat.testBit_div_two_pow,
        Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt (row_lt hk),Nat.zero_add]

abbrev Func := ℕ → ℕ → ℕ → ℕ

def grid (n : ℕ) (f : Func) : ℕ :=
  row (n*(n*8)) (fun t => row (n*8) (fun i => row 8 (fun j => f i j t) n) n) 6

def code (n i j t : ℕ) := (t*n+i)*n+j
def pos (n i j t : ℕ) := code n i j t * 8+7

theorem grid_add (n : ℕ) (f g : Func) :
    grid n f + grid n g = grid n (fun i j t => f i j t + g i j t) := by
  simp only [grid,row_add]

theorem grid_mul (n c : ℕ) (f : Func) :
    c * grid n f = grid n (fun i j t => c * f i j t) := by
  simp only [grid,row_mul]

theorem grid_sub (n : ℕ) (f g : Func) (h : ∀ i < n, ∀ j < n, ∀ t < 6, g i j t ≤ f i j t) :
    grid n f - grid n g = grid n (fun i j t => f i j t - g i j t) := by
  have eq : grid n f = grid n (fun i j t => f i j t - g i j t) + grid n g := by
    rw [grid_add,grid,grid]
    apply row_congr
    intro t ht
    apply row_congr
    intro i hi
    apply row_congr
    intro j hj
    exact (Nat.sub_add_cancel (h i hi j hj t ht)).symm
  rw [eq,Nat.add_sub_cancel]

theorem bit_grid {n i j t : ℕ} {f : Func} (h : ∀ x < n, ∀ y < n, ∀ p < 6, f x y p < 256)
    (hi : i < n) (hj : j < n) (ht : t < 6) {u : ℕ} (hu : u < 8) :
    (grid n f).testBit (code n i j t * 8+u) = (f i j t).testBit u := by
  have rj : j*8+u < n*8 := by omega
  have ri : i*(n*8)+(j*8+u) < n*(n*8) :=
    calc
      _ < (i+1)*(n*8) := by rw [Nat.succ_mul]; omega
      _ ≤ _ := Nat.mul_le_mul_right _ hi
  rw [show code n i j t * 8+u = t*(n*(n*8))+(i*(n*8)+(j*8+u)) by unfold code; ring,
    grid,bit_row _ ht ri,bit_row _ hi rj,bit_row _ hj hu]
  · exact fun y hy => h _ hi _ hy _ ht
  · exact fun x hx => row_lt fun y hy => h _ hx _ hy _ ht
  · exact fun p hp => row_lt fun x hx => row_lt fun y hy => h _ hx _ hy _ hp

def X (n : ℕ) := grid n (fun i _ _ => i)
def Y (n : ℕ) := grid n (fun _ j _ => j)
def T (n : ℕ) := grid n (fun _ _ t => t)
def U (n : ℕ) := grid n (fun _ _ _ => 1)
def geq (n x y : ℕ) := 128 * U n + x - y

theorem geq_bit {n i j t : ℕ} (hi : i < n) (hj : j < n) (ht : t < 6)
    {f g : Func} (hf : ∀ x < n, ∀ y < n, ∀ p < 6, f x y p < 128)
    (hg : ∀ x < n, ∀ y < n, ∀ p < 6, g x y p < 128) :
    (geq n (grid n f) (grid n g)).testBit (pos n i j t) = true ↔ g i j t ≤ f i j t := by
  have sub (x : ℕ) (hx : x < n) (y : ℕ) (hy : y < n) (p : ℕ) (hp : p < 6) :
      g x y p ≤ 128*1 + f x y p := by have := hg x hx y hy p hp; omega
  have up (x : ℕ) (hx : x < n) (y : ℕ) (hy : y < n) (p : ℕ) (hp : p < 6) :
      128*1 + f x y p - g x y p < 256 := by have := hf x hx y hy p hp; omega
  rw [geq,U,grid_mul,grid_add,grid_sub _ _ _ sub,pos,bit_grid up hi hj ht (by decide),
    Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq]
  have := up i hi j hj t ht
  omega

end Chroma.EarGrid
end

/- EarRacks -/
section
namespace Chroma.EarGrid

structure Rules (n : ℕ) (E : EarFamily) (tight : Bool) : Prop extends EarRules n E where
  lo : 12 ≤ n
  hi : n ≤ 20
  even : n % 2 = 0
  long : tight = true → ∀ i j t, E i j t → 3 ≤ t
  special : tight = true → ∀ a b c d, a < b → b < c → c < d →
    E a c 3 → E b d 3 → c = a+6 ∧ d = b+6

def Covers (n : ℕ) (E : EarFamily) (m : ℕ) : Prop :=
  ∀ i j t, i < j → E i j t → m.testBit (pos n i j t) = true

def start (n : ℕ) (tight : Bool) : ℕ :=
  (128 * U n) &&& geq n (Y n) (X n + U n) &&&
    geq n (T n) ((if tight then 3 else 1) * U n) &&&
    geq n (Y n + T n) (X n + 5*U n) &&&
    geq n (X n + T n + n*U n) (Y n + 5*U n) &&&
    ((X n + Y n + T n) <<< 7)

def short (n : ℕ) :=
  if n = 12 then geq n (2*U n) (T n) else
    geq n (0*U n) (X n) &&& geq n (n*U n) (Y n + Y n)

def priority (n b p : ℕ) :=
  if n = 12 then 128*U n else
    geq n (T n) ((p+1)*U n) |||
      (geq n (T n) (p*U n) &&&
        (geq n (X n + b*U n) (Y n) ||| geq n (Y n + b*U n) (X n + n*U n)))

def separate (n a b p : ℕ) :=
  (geq n (a*U n) (Y n + U n) ||| geq n (X n) ((b+1)*U n)) &&&
    geq n (X n + T n + (a+p)*U n) (Y n + b*U n)

def inside (n a b p : ℕ) :=
  geq n (X n) ((a+1)*U n) &&& geq n (b*U n) (Y n + U n) &&&
    geq n (X n + T n + (b+p)*U n) (Y n + (n+a)*U n)

def outside (n a b p : ℕ) :=
  geq n (a*U n) (X n + U n) &&& geq n (Y n) ((b+1)*U n) &&&
    geq n (Y n + T n + (a+p)*U n) (X n + (n+b)*U n)

def third (n a b p : ℕ) (tight : Bool) :=
  if tight = true ∧ p = 3 then
    geq n (T n) (4*U n) ||| (if b = a+6 then
      geq n (Y n) (X n + 6*U n) &&& geq n (X n + 6*U n) (Y n) else 0)
  else 128*U n

def across (n a b p : ℕ) :=
  (geq n (X n + Y n + T n + p*U n) ((n+a+b)*U n) &&&
    geq n (T n + (a+b+p)*U n) (X n + Y n)) |||
  (geq n (T n + (a+b+p)*U n) (X n + Y n + n*U n) &&&
    geq n (X n + Y n + T n + p*U n) ((a+b)*U n))

def possible (n a b p : ℕ) (tight : Bool) :=
  (1 <<< pos n a b p) ||| separate n a b p ||| inside n a b p ||| outside n a b p |||
    (across n a b p &&& third n a b p tight)

variable {n i j t a b p : ℕ} {E : EarFamily} {tight : Bool}

theorem high (hi : i < n) (hj : j < n) (ht : t < 6) :
    (128 * U n).testBit (pos n i j t) = true := by
  rw [U,grid_mul,pos,bit_grid (by intros; decide) hi hj ht (by decide)]
  decide

theorem odd_bit (hn : n ≤ 20) (hi : i < n) (hj : j < n) (ht : t < 6) :
    ((X n + Y n + T n) <<< 7).testBit (pos n i j t) = true ↔ (i+j+t) % 2=1 := by
  rw [X,Y,T,grid_add,grid_add,pos,Nat.testBit_shiftLeft]
  simp only [Nat.le_add_left,decide_true,Bool.true_and,Nat.add_sub_cancel]
  rw [← Nat.add_zero (code _ _ _ _ * 8),bit_grid (by intros; omega) hi hj ht (by decide),
    Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq]
  simp

theorem start_covers (h : Rules n E tight) : Covers n E (start n tight) := by
  intro i j t ij he
  obtain ⟨hi,hj,_,t0,t5,gap,odd⟩ := h.legal he
  have hn := h.hi
  have ht : t < 6 := by omega
  have bottom : (if tight then 3 else 1) ≤ t := by
    split
    · exact h.long (by assumption) _ _ _ he
    · exact t0
  simp only [start,Nat.testBit_and,Bool.and_eq_true,high hi hj ht,odd_bit hn hi hj ht,
    true_and]
  have ub : (if tight then 3 else 1) ≤ 3 := by split <;> decide
  simp (disch := intros; omega) only [X,Y,T,U,grid_mul,grid_add,geq_bit hi hj ht,Nat.mul_one]
  have ev := h.even
  unfold arcGap Nat.dist at gap odd
  omega

theorem short_bit (hn : n ≤ 20) (ha : a < n) (hb : b < n) (hp : p < 6)
    (hs : if n = 12 then p ≤ 2 else a = 0 ∧ b+b ≤ n) :
    (short n).testBit (pos n a b p) = true := by
  unfold short
  split at hs <;> (split <;> try contradiction)
  all_goals
    simp (disch := intros; omega) only [X,Y,T,U,grid_mul,grid_add,geq_bit ha hb hp,Nat.mul_one,
      Nat.testBit_and,Bool.and_eq_true]
    omega

theorem priority_covers (h : Rules n E tight) (hb : b < n) (hp : p < 6)
    (hr : n ≠ 12 → ∀ i j t, E i j t → p ≤ t ∧ (p=t → arcGap n i j ≤ b)) :
    Covers n E (priority n b p) := by
  intro i j t ij he
  obtain ⟨hi,hj,_,_,t5,_⟩ := h.legal he
  have hn := h.hi
  have ht : t < 6 := by omega
  unfold priority
  split
  · exact high hi hj ht
  next ne =>
    simp (disch := intros; omega) only [X,Y,T,U,grid_mul,grid_add,geq_bit hi hj ht,Nat.mul_one,
      Nat.testBit_and,Nat.testBit_or,Bool.and_eq_true,Bool.or_eq_true]
    have := hr ne _ _ _ he
    unfold arcGap Nat.dist at this
    omega

end Chroma.EarGrid
end

/- EarPairs -/
section
namespace Chroma.EarGrid
variable {n i j t a b p : ℕ} {E : EarFamily} {tight : Bool}

def ArcTest (n a b p i j t : ℕ) : Prop :=
  (n+a+b ≤ i+j+t+p ∧ i+j ≤ t+(a+b+p)) ∨
  (i+j+n ≤ t+(a+b+p) ∧ a+b ≤ i+j+t+p)

theorem across_bit (hn : n ≤ 20) (ha : a < n) (hb : b < n) (hp : p < 6)
    (hi : i < n) (hj : j < n) (ht : t < 6) :
    (across n a b p).testBit (pos n i j t) = true ↔ ArcTest n a b p i j t := by
  simp (disch := intros; omega) only [across,ArcTest,X,Y,T,U,grid_mul,grid_add,
    geq_bit hi hj ht,Nat.mul_one,Nat.testBit_and,Nat.testBit_or,Bool.and_eq_true,Bool.or_eq_true]

theorem third_bit (h : Rules n E tight) (hi : i < n) (hj : j < n) (ht : t < 6) (e : E i j t)
    (s : tight = true → p = 3 → t = 3 → b = a+6 ∧ j = i+6) :
    (third n a b p tight).testBit (pos n i j t) = true := by
  unfold third
  split
  next h3 =>
    have hn := h.hi
    rw [Nat.testBit_or,Bool.or_eq_true]
    rcases Nat.eq_or_lt_of_le (h.long h3.1 _ _ _ e) with eq|lt
    · obtain ⟨ee,ff⟩ := s h3.1 h3.2 eq.symm
      right
      rw [ite_eq_left ee]
      simp (disch := intros; omega) only [X,Y,U,grid_mul,grid_add,
        geq_bit hi hj ht,Nat.mul_one,Nat.testBit_and,Bool.and_eq_true]
      omega
    · left
      simp (disch := intros; omega) only [T,U,grid_mul,geq_bit hi hj ht,Nat.mul_one]
      exact lt
  · exact high hi hj ht

theorem separate_bit (hn : n ≤ 20) (ha : a < n) (hb : b < n) (hp : p < 6)
    (hi : i < n) (hj : j < n) (ht : t < 6) :
    (separate n a b p).testBit (pos n i j t) = true ↔
        (j+1 ≤ a ∨ b+1 ≤ i) ∧ j+b ≤ i+t+(a+p) := by
  simp (disch := intros; omega) only [separate,X,Y,T,U,grid_mul,grid_add,
    geq_bit hi hj ht,Nat.mul_one,Nat.testBit_and,Nat.testBit_or,Bool.and_eq_true,Bool.or_eq_true]

theorem inside_bit (hn : n ≤ 20) (ha : a < n) (hb : b < n) (hp : p < 6)
    (hi : i < n) (hj : j < n) (ht : t < 6) :
    (inside n a b p).testBit (pos n i j t) = true ↔
        (a+1 ≤ i ∧ j+1 ≤ b) ∧ j+(n+a) ≤ i+t+(b+p) := by
  simp (disch := intros; omega) only [inside,X,Y,T,U,grid_mul,grid_add,
    geq_bit hi hj ht,Nat.mul_one,Nat.testBit_and,Bool.and_eq_true]

theorem outside_bit (hn : n ≤ 20) (ha : a < n) (hb : b < n) (hp : p < 6)
    (hi : i < n) (hj : j < n) (ht : t < 6) :
    (outside n a b p).testBit (pos n i j t) = true ↔
        (i+1 ≤ a ∧ b+1 ≤ j) ∧ i+(n+b) ≤ j+t+(a+p) := by
  simp (disch := intros; omega) only [outside,X,Y,T,U,grid_mul,grid_add,
    geq_bit hi hj ht,Nat.mul_one,Nat.testBit_and,Bool.and_eq_true]

theorem common_arc {x y : ℕ} (hn : 12 ≤ n) (hp : p ≤ 5) (ht : t ≤ 5) (met : n+2 ≤ arcGap n x y + p + t)
    (sum : a+b+y = i+j+x) :
    ArcTest n a b p i j t ∧ (p=3 → t=3 → False) := by
  unfold arcGap Nat.dist at met
  unfold ArcTest
  omega

theorem possible_covers (h : Rules n E tight) (ab : a < b) (e : E a b p) :
    Covers n E (possible n a b p tight) := by
  intro i j t ij f
  obtain ⟨ha,hb,_,_,hp,_⟩ := h.legal e
  obtain ⟨hi,hj,_,_,ht,_⟩ := h.legal f
  have hn := h.hi
  simp only [possible,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_and,Bool.and_eq_true,
    separate_bit hn ha hb (Nat.lt_succ_of_le hp) hi hj (Nat.lt_succ_of_le ht),
    inside_bit hn ha hb (Nat.lt_succ_of_le hp) hi hj (Nat.lt_succ_of_le ht),
    outside_bit hn ha hb (Nat.lt_succ_of_le hp) hi hj (Nat.lt_succ_of_le ht),
    across_bit hn ha hb (Nat.lt_succ_of_le hp) hi hj (Nat.lt_succ_of_le ht)]
  have shared {x y : ℕ} (met : n+2 ≤ arcGap n x y + p + t)
      (sum : a+b+y = i+j+x) :
      ArcTest n a b p i j t ∧ (third n a b p tight).testBit (pos n i j t) = true := by
    obtain ⟨ac,no⟩ := common_arc h.lo hp ht met sum
    exact ⟨ac,third_bit h hi hj (Nat.lt_succ_of_le ht) f (fun _ u v => (no u v).elim)⟩
  rcases lt_trichotomy a i with ai|rfl|ia
  · rcases lt_trichotomy b i with bi|rfl|ib
    · have := h.apart ab bi ij e f
      exact .inl (.inl (.inl (.inr ⟨.inr bi,by omega⟩)))
    · exact .inr (shared (h.meet (h.flip e) f (by omega)) (by omega))
    rcases lt_trichotomy b j with bj|rfl|jb
    · have hc := h.cross ai ib bj e f
      right
      refine ⟨.inl (by omega),third_bit h hi hj (Nat.lt_succ_of_le ht) f ?_⟩
      rintro s rfl rfl
      exact h.special s _ _ _ _ ai ib bj e f
    · exact .inr (shared (h.meet (h.flip e) (h.flip f) ai.ne) (by omega))
    · have := h.nested ai ij jb e f
      exact .inl (.inl (.inr ⟨⟨ai,jb⟩,by omega⟩))
  · by_cases eq : b = j
    · subst j
      obtain rfl := h.unique e f
      left; left; left; left
      simp [Nat.one_shiftLeft]
    exact .inr (shared (h.meet e f eq) (by omega))
  · rcases lt_trichotomy j a with ja|rfl|aj
    · have := h.apart ij ja ab f e
      exact .inl (.inl (.inl (.inr ⟨.inl ja,by omega⟩)))
    · exact .inr (shared (h.meet e (h.flip f) (by omega)) (by omega))
    rcases lt_trichotomy j b with jb|rfl|bj
    · have hc := h.cross ia aj jb f e
      right
      refine ⟨.inr (by omega),third_bit h hi hj (Nat.lt_succ_of_le ht) f ?_⟩
      rintro s rfl rfl
      exact (h.special s _ _ _ _ ia aj jb f e).symm
    · exact .inr (shared (h.meet (h.flip e) (h.flip f) ia.ne') (by omega))
    · have := h.nested ia ab bj f e
      exact .inl (.inr ⟨⟨ia,bj⟩,by omega⟩)

end Chroma.EarGrid
end

/- GroveNineA -/
section
namespace Chroma.Short.Graft

theorem stage9_0 : ∃ z, audit 9 ((work 9).take 325) z = true := by
  exact ⟨[
    2666194236260772436,2666475720087194196,2387507913859803726,2387798184669219406,2388096967843523149,2388378434490600013,2667882811486374476,
    2668155490370062924,488817407,382281983,109848831,405963519,488801023,382216447,
    473092863,378350847,3323377321391776607326,3323377611662846069854,3323377928038449687637,3323378209513418263637,3332592838517008370768,
    3332593111195892059216,3341528560152915217488,3341528832831798905936,3341526871560778951799,3341527153044077153399,3332592292876049722454,3332592574351018298454,
    3341248774309532666961,3341249055775919443025,4264067839,3341528832831798905938,36482630399,15544690943,85346232575,
    57957974783,3752015657131089250496083,3752015657403768134184531,4045106453688623518977619,4045106453961302402666067,3341526870453482712164,3055602618828633934969,
    3341527434535956647032,3323378208972520819804,3323378490172619623516,2760744071007117249623,2760744352207216053335,4272030463,81589846783,
    121848867071,107888257279,4044811313945961329593945,4044811314227161428397657,4045106453407423420173912,4045106453688623518977624,120775125247,
    7493272319,113248577791,116486449407,4044811313945961329593947,4044811314227161428397659,3752319731469505416924762,3752319731750705515728474,
    76212753151,2386944371788106319,2387234359389997647,2666748657206037071,2667038644807928399,2388079658572466781,2388352337716202077,
    2667882811226327645,2668155490370062941,4007927048273935955938914,4007927048546614839627362,4017657697346426916572770,4017657697619105800261218,4027102142662331641106017,
    4027102142935010524794465,4036537373612831830462047,4045687238169248101830239,4045669086701470717070949,4045669086982937103847013,4045106452562990453755495,4045106452844456840531559,
    4045401312800760234511975,4045401313082226621288039,17148971263,19304843519,4044811313102043222920809,4044811313383509609696873,3752319730616551235391080,
    3752319730898017622167144,4045401312800760234511976,4045401313082226621288040,3752891580816424129793632,4045687238169248101830240,2515963899194720167677554,2515963899467399051366002,
    2827925714940492530323058,2827925715213171414011506,29502902527,108417059071,125597190399,98223427839,3752015656013943041445484,
    3752015656295409428221548,4045106452562990453755500,4045106452844456840531564,59578159359,83731482879,58504417535,79436515583,
    4044811313102043222920813,4044811313383509609696877,3752319730625072450506347,3752319730906538837282411,85347963135,125603219711,84274219263,
    121308252415,4008212972859803472514673,4008212973141269859290737,4017657697381310640950894,4017657697662777027726958,100371992831,59039582463,
    99298248959,95003281663,4008212972859803472514672,4008212973141269859290736,4017657697381310640950895,4017657697662777027726959,100371992831,
    55822551295,99298251007,95003281663,2465603757105704881269,2465604038572091657333,3332592292859146931302,3341527715986236771443,
    3055603464343931587690,3055603745810318363754,2124974335,3332593690604713806947,4007927048273935695892086,4007927048546614579580534,4027102142081790055288436,
    4027102142354468938976884,29914466559,98621393151,57960075519,57959289087,111414015,112200447,
    407544063,420126975,487239935,474653951,380701439,379865855,54132991,
    49037567,28057855,8997119,2896127,652747007,665329919,2668154666281601584,
    2668154949472619056,2668155223822043694,2668155490370062894,954368255,665329919,2668154674603100723,2667882270588676657,
    2388915004494921775,2667601611389935662,384836351,397445375,2667881978816113202,2668154923988027954,2667320145003159599,
    2667601611389935663,954368255,799310079,2668120589482672180,2668129385827352627,2667320145003159601,2667601611389935664,
    921239807,800096511,2387534001526546483,2387815467913322547,237275391,2667601611389935666,786465023,
    799047935,2387534001526546484,2387815467913322548,924909823,790659327,10450141439,9657417983,
    3323377928021549785141,3323378209487936561205,10580164863,9649029375,652869887,665452799,657588479,
    2388906200608882737,2388914988111970353,2668146952251981874,27304703,343915799576632,625673967042616,907382189260855,
    1189140356726839,1469824010616886,1751565535084598,260180735,2668111793389832764,2668120589742639676,2668129385819146809,
    2668138181651860025,914491647,1048709375,933315327,10445988095,2024055039,2024059135,
    10445996287,10043343103,2091167999,260573951,2668111775950441027,914886911,914884863,
    2388096968103903289,2388378434490679353,1049102591,2542052095,15275835647,6921822463,6921826559,
    6854713599,15275958527,13262692607,4018670335,3037733972653475105863,2760744589968569273418,3055604273559273475145,
    2465325668117187493946,2465325949317286297658,3341528560152915312699,130818815,2666475694855110724,2666757194527883331,2387815485074128956,
    2388096951460905020,112337151,514990335,2676630271,2456670540449612303425,2456670548970827418689,2760744598240659508289,
    2760744606761874623553,3055325067973489331263,3341528832831798905919,1067590399,3055323395643415560263,3055323676843514363975,3341527715470824013895,
    3341527996670922817607,3055324522615722049598,3341528560152915312702,3212976895,3323377646537980870726,3323377928004367646790,3332592574342696894533,
    3332592855809083670597,3055324522615722049600,3341528560152915312703,3886064383,2465324823933581623368,2465325105399968399432,2760744598781556952134,
    3055604282380582652997,3341528278952816508994,3341528560152915312705,7239377663,3055323396734052040779,3055323678209020362827,15946752255,
    12859744511,16080969983,12322873599,2613215999,15479275775,15512830207,6553768191,
    6553780479,13333856511,6822203647,2678620927,3341528789135078722622,3323377927222683074634,3323378208422781878346,
    3332592855559438696521,3332593136759537500233,3055324802725176246333,2750872736487447995149,2750881743686979289613,2382315320114344386828,2391538973626167738380,
    2400762901455933538564,2409986273492528013316,212236619263,212236603391,3025350568490050036494,3034853163987529400846,2382594534769985594122,
    2686957094783138398730,2401041851953165918467,2705404394649262768131],by decide +kernel⟩

end Chroma.Short.Graft
end

/- GroveSmall -/
section
namespace Chroma.Short.Graft

theorem stage4 : ∃ z, audit 4 (work 4) z = true := by
  exact ⟨[
    2303,533248,8913664,17040128,9191424,88098226687,88098210815,
    88097687039],by decide +kernel⟩

theorem stage5 : ∃ z, audit 5 (work 5) z = true := by
  exact ⟨[
    107263,294158338,562331650,1125333090561,105832285183,105832269311],by decide +kernel⟩

theorem stage6 : ∃ z, audit 6 (work 6) z = true := by
  exact ⟨[
    546333955,9396307203,18254406915,26852459779,35182085379,45630815487748,45639397033732,
    54169226708740,54177808254724,8030463,753919,950527,819455,44042222338816,
    44317108371968,44591994659072,44866872819712,45141742592000,159033868799,159033852927,159034426879,
    159034411007,38053352286199810,27797047001348,36584818524164,123566343679],by decide +kernel⟩

theorem stage7 : ∃ z, audit 7 (work 7) z = true := by
  exact ⟨[
    1750441067816973,1750724535388173,1751016315824140,1751291185596428,2024244678756363,2024510966728715,6865663,
    25372927,30550271,23888639,29568255,23646975,2650429963325164046,2650430229613136398,
    2659428933422025230,2659429199709997582,2668155224082090510,2668155490370062862,1706751,318650761225,593788452873,
    867885957128,1143023648776,16261887,1750741430370314,1751016299888650,57155839,65544447,
    56357127230628869,344587769401877509,1749438760510816516,1758445959765303300,176768502271,176768486399,1731423534918224135,
    2028379918538721543,1749711173105770755,2046940218707427331,1209006856438808834,1505962681998778370,212234945023,212234929151,
    212235503103,212235487231,212236061183,212236045311,1732900958257409,335653900943373,617137467318285,
    898646485778444,1180121470607372,1506507677707288838,176767927295,176767911423,176768501759,1218277878681575438],by decide +kernel⟩

theorem stage8 : ∃ z, audit 8 (work 8) z = true := by
  exact ⟨[
    559446271773,9622087304989,18693318010653,27772870215453,36852162373405,45656585013021,54186129753885,
    65303862420711715,65312667103398179,65321480098949408,65330276183836960,74064796286454046,74073583789541662,128484095,
    663274239,430516479,1571825919,935887615,94334686472127646495,94334695259630734111,1504717055,
    1337082623,1732913407,1980508415,76473119538277518113,76473128059492633377,1997286655,1336038143,
    94901822232787446565,85957963668872497962,94901839592768146218,67250028976391326498,67250037497606441762,76752360839399607074,76752369360614722338,
    67250003094683798311,67250011882186885927,76752334443084253991,76752343230587341607,85957991164665416486,94901867337702705958,94901875858917821220,
    85957955972785523496,85957964768870157096,94901840958290397992,94901849754375031592,1065519359,1871218943,1201834239,
    67250003094683544361,67250011882186631977,1838196991,1841604863,1470828799,1470779647,1202391295,
    12067071,15212799,54169226708756,13123839,13115647,3941119,7112959,
    19018955882772,28081068449812,821503,246939903,199753983,254279935,197656831,
    262668543,65145599,74081014100003096,74081289237694744,74081564099086614,74081838716684566,74073583789613077,
    65538815,74080996660611353,74081272334649628,74056000453812247,65339072008495126,65347859511582742,32121599,
    74038382791827482,74047203580911641,65330267862409240,65339055365496856,74073566886567964,266478335,94334660058633035803,
    94334668846136123419,94622626569156648987,94622635356659736603,2543984895,63131776126338304,63413259432674304,63694743007437568,
    63976226842247680,64257710668931328,64539185905942528,64820652553019392,2659394918598616081,11882775751537763345,20547729187368100101,
    29771101224223129605,194502543871,194502527999,58008433075220389890,97177513980273840204815,88028217150356073851918,78592995787600273604871,
    87984117903375345139718,229969054207,229969038335,96303599471624347721732,87956168527818966019088,69076528634012778922764,87974894529969403046930,
    229969561599,229969545727,95990328248378782400519,96303346428083448586246,97106032811555800591371,85392097261411225355529,95123042708937027650313,
    229969037311,229969021439,229969595391,229969579519,229968986623,229968970751,229969544703,
    229969528831,40530732612016781943307,50261398827826772713483,59706131801812400349193,229968986623,229968970751,229969544703,
    229969528831,40530732620537997058570,50261398844869202944010,229970693631,229968986623,229968970751,21336642911384116404240,
    30790311027571344547855,40512033358413009264653,95999551310542423465998,59706131801723903156242,47059177151938848,56057855199690784,20038909536772122,
    29037571997696284,38053292467298332,47059134512128291,56057812552007715,20030380000149785,29046091880079385,38053352286199831,
    66079400368272130344,75581987061068808232,194502018559,194502559743,39264969003555627035,75581986298995163395,75816183047180337191,
    75825190521036161063,75834198048609943586,75843205247856549922,194502560767,75581943633108812037,74140843960313921574,20835675281296752676,
    74717304188421292074,194502019583,194502003711,75861209413866318353,11612303536499482662,20835675298476351525,194502002687,
    194501986815,48505791735139147818,97161373069872596364298,229969003519,229968987647,229969561599,229969545727,
    229970119679,45116827895628552,45398311193838088,45679794760474888,45961270005612552,46242736660815880,1505901047407790339,
    10729264288169543939,20240611596761647363,29463974837523400963,38669903672159324418,28464176668139806,37462854707765278,19457861387821077],by decide +kernel⟩

end Chroma.Short.Graft
end

/- GroveSound -/
section
namespace Chroma.Short.Graft
open Finset OS

variable {V : Type} [DecidableEq V] {H : Frame V} {f : ℕ → V}
  {a : Graft} {t : Table} {p : ℕ → ℕ} {b : ℕ}

structure Realized (a : Graft) (H : Frame V) (f : ℕ → V) : Prop extends Listing H a.count f where
  bound : ∀ i < a.count, (a.row i).toFinset ⊆ range a.count
  adj : ∀ i < a.count, H.nb (f i) = (a.row i).toFinset.image f

private theorem mapped (r : List ℕ) (p : ℕ → ℕ) :
    (r.map p).toFinset = r.toFinset.image p := by
  ext
  simp only [List.mem_toFinset,List.mem_map,mem_image]

/-- Local surjectivity on the rows forces every vertex into the image
because the original frame is connected. The equal cardinalities then
give injectivity, so no pairwise collision test is needed. -/
theorem Realized.has (h : a.Realized H f) (hl : H.Linked 1) (ht : WellFormed t) (hc : a.copy t p) :
    H.Has t := by
  let g := f ∘ p
  have hv : (range t.length).image g ⊆ H.verts := by
    rintro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    rw [h.verts]
    exact mem_image_of_mem f (mem_range.mpr (hc.2 _ (mem_range.mp hi)).1)
  have hn (i : ℕ) (hi : i < t.length) : H.nb (g i) = (typed t i).image g := by
    obtain ⟨hp,hr⟩ := hc.2 i hi
    have he : (a.row (p i)).toFinset = (typed t i).image p := by
      rw [typed,← mapped]
      ext j
      rw [List.mem_toFinset,List.mem_toFinset]
      exact hr.mem_iff
    rw [show g i = f (p i) from rfl,h.adj _ hp,he,image_image]
  have he : H.verts = (range t.length).image g := by
    apply Subset.antisymm _ hv
    by_contra ha
    obtain ⟨x,hx,_⟩ := not_subset.mp ha
    have hs : (range t.length).Nonempty := by
      rw [h.verts] at hx
      rw [← hc.1]
      obtain ⟨j,hj,_⟩ := mem_image.mp hx
      exact ⟨j,hj⟩
    obtain ⟨u,hu,v,hv,hnv⟩ := hl.exists_exit ⟨hv,ha⟩ (hs.image g)
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    rw [hn _ (mem_range.mp hi)] at hv
    exact hnv (image_mono g (ht _ (mem_range.mp hi)) hv)
  refine ⟨g,he,card_image_iff.mp ?_,hn⟩
  rw [← he,h.toListing.card,card_range,hc.1]

theorem Realized.twins (h : a.Realized H f) (ht : a.twin p) : H.Appears House.tt := by
  let P := (range 6).image p
  have hp : P ⊆ range a.count := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    exact mem_range.mpr (ht i (mem_range.mp hi)).1
  have hv : P.image f ⊆ H.verts := by rw [h.verts]; exact image_mono f hp
  refine ⟨P.image f,hv,f ∘ p,⟨?_,?_,?_⟩⟩
  · rw [H.restrict_verts hv,← image_image]
    rfl
  · intro i hi j hj e
    have ei : i < 6 := mem_range.mp hi
    have ej : j < 6 := mem_range.mp hj
    have he := h.inj (mem_range.mpr (ht _ ei).1) (mem_range.mpr (ht _ ej).1) e
    rcases lt_trichotomy i j with le|eq|ge
    · exact ((ht _ ej).2.1 _ le he).elim
    · exact eq
    · exact ((ht _ ei).2.1 _ ge he.symm).elim
  · intro i hi
    have hx : f (p i) ∈ P.image f := mem_image_of_mem _ (mem_image_of_mem _ (mem_range.mpr hi))
    have hh := (ht i hi).1
    have hj : Set.InjOn f (↑(a.row (p i)).toFinset ∪ ↑P) :=
      h.inj.mono (Set.union_subset (coe_subset.mpr (h.bound _ hh)) (coe_subset.mpr hp))
    rw [Function.comp_apply,H.restrict_nb hx,h.adj _ hh,← image_inter_of_injOn _ _ hj]
    unfold P
    rw [(ht i hi).2.2,image_image]

theorem Realized.filled (h : a.Realized H f) {c : ℕ → Hue} (hc : a.fill c) : H.Filled := by
  classical
  let g := Function.invFunOn f (↑(range a.count) : Set ℕ)
  have hg : ∀ i ∈ range a.count, g (f i) = i :=
    fun _ hi => h.inj.leftInvOn_invFunOn hi
  have rowc (i : ℕ) (hi : i < a.count) :
      (H.nb (f i)).image (c ∘ g) = (a.row i).toFinset.image c := by
    rw [h.adj _ hi,image_image]
    exact image_congr fun j hj => congrArg c (hg _ (h.bound _ hi hj))
  refine ⟨c ∘ g,?_,?_⟩
  · intro x y he eq
    have hx := H.src he
    rw [h.verts] at hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have hh := (hc i (mem_range.mp hi)).1
    rw [← rowc _ (mem_range.mp hi)] at hh
    apply hh
    refine mem_image.mpr ⟨y,he,?_⟩
    rw [← eq,Function.comp_apply,hg i hi]
  · intro x hx
    rw [h.verts] at hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have hι := mem_range.mp hi
    rw [rowc _ hι,h.adj _ hι,card_image_of_injOn (h.inj.mono (coe_subset.mpr (h.bound _ hι))),
      Function.comp_apply,hg i hi]
    exact (hc i hι).2

theorem Realized.pass (h : a.Realized H f) (hl : H.Linked 1) (hn : ¬ H.Appears House.tt)
    (hb : ¬ H.Filled) (hu : b ≤ 10) {z : ℕ} (hz : a.check b z = true) :
    ∃ t ∈ out b, H.Has t := by
  unfold check at hz
  split at hz
  · split at hz
    · exact (hn (h.twins (of_decide_eq_true hz))).elim
    · exact (hb (h.filled (of_decide_eq_true hz))).elim
  · split at hz
    next => contradiction
    next he =>
      have ht := List.mem_of_getElem? he
      exact ⟨_,ht,h.has hl (forest_wf hu ht) (of_decide_eq_true hz)⟩

theorem audit_sound {as : List Graft} {xs : List ℕ} (h : audit b as xs = true) (ha : a ∈ as) :
    ∃ z, a.check b z = true := by
  induction as generalizing xs with
  | nil => contradiction
  | cons c cs ih =>
    cases xs with
    | nil => contradiction
    | cons x ys =>
      rw [audit,Bool.and_eq_true] at h
      rcases List.mem_cons.mp ha with rfl|e
      · exact ⟨_,h.1⟩
      · exact ih h.2 e

end Chroma.Short.Graft
end

/- GroveBridge -/
section
namespace Chroma.Short.Graft
open Finset OS

variable {V : Type} [DecidableEq V] {H : Frame V} {X : Finset V} {x y : V}
  {s t : Table} {f g : ℕ → V} {i j : ℕ}

private theorem left (h : j < s.length) :
    (row ⟨s,i,t⟩ j).toFinset = if j = i then insert s.length (typed s j) else typed s j := by
  simp only [row,h,ite_true,typed]
  split <;> simp only [List.toFinset_cons]

private theorem right (j : ℕ) :
    (row ⟨s,i,t⟩ (s.length+j)).toFinset =
      if j = 0 then insert i ((typed t j).image (s.length + ·))
      else (typed t j).image (s.length + ·) := by
  have he : ((t[j]?.getD []).map (s.length + ·)).toFinset = (typed t j).image (s.length + ·) := by
    ext
    simp only [typed,List.mem_toFinset,List.mem_map,mem_image]
  simp only [row,Nat.not_lt.mpr (Nat.le_add_right s.length j),ite_false,Nat.add_sub_cancel_left,
    Nat.add_eq_left]
  split <;> simp only [List.toFinset_cons,he]

private theorem rows_bound (hi : i < s.length) (ht : 0 < t.length)
    (hs : WellFormed s) (hw : WellFormed t) {k : ℕ} (hk : k < s.length+t.length) :
    (row ⟨s,i,t⟩ k).toFinset ⊆ range (s.length+t.length) := by
  by_cases h : k < s.length
  · rw [left h]
    have he : typed s k ⊆ range (s.length+t.length) :=
      (hs _ h).trans (range_mono (Nat.le_add_right _ _))
    split
    · exact insert_subset (mem_range.mpr (by omega)) he
    · exact he
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp h)
  rw [right]
  have he : (typed t j).image (s.length + ·) ⊆ range (s.length+t.length) := by
    intro v hv
    obtain ⟨k,hk',rfl⟩ := mem_image.mp hv
    exact mem_range.mpr (Nat.add_lt_add_left (mem_range.mp (hw _ (by omega) hk')) _)
  split
  · exact insert_subset (mem_range.mpr (by omega)) he
  · exact he

private theorem above (h : H.Bridge X (f i) (g 0)) (m : (H.restrict X).Models s f)
    (hw : WellFormed s) (hi : i < s.length) (hj : j < s.length) :
    H.nb (link s.length f g j) = (row ⟨s,i,t⟩ j).toFinset.image (link s.length f g) := by
  rw [link_left hj,left hj]
  by_cases e : j = i
  · subst j
    rw [h.nb_eq,m.nb _ hi,ite_eq_left rfl,image_insert,link_image_left hw hi]
    exact congrArg (fun z => insert z ((typed s i).image f)) (link_right s.length 0 f g).symm
  · have he : f j ∈ X := by
      rw [← H.restrict_verts h.sub,m.verts]
      exact mem_image_of_mem _ (mem_range.mpr hj)
    have hn : f j ≠ f i := fun q => e (m.inj (mem_range.mpr hj) (mem_range.mpr hi) q)
    rw [h.nb_else he hn,m.nb _ hj,ite_eq_right e,link_image_left hw hj]

private theorem below (h : H.Bridge X (f i) (g 0))
    (m : (H.restrict (H.verts \ X)).Models t g) (hi : i < s.length) (hj : j < t.length) :
    H.nb (link s.length f g (s.length+j)) =
      (row ⟨s,i,t⟩ (s.length+j)).toFinset.image (link s.length f g) := by
  rw [link_right,right]
  by_cases e : j = 0
  · subst j
    rw [h.swap.nb_eq,m.nb _ hj,ite_eq_left rfl,image_insert,link_image_right,link_left hi]
  · have he : g j ∈ H.verts \ X := by
      rw [← H.restrict_verts h.swap.sub,m.verts]
      exact mem_image_of_mem _ (mem_range.mpr hj)
    have hn : g j ≠ g 0 := fun q => e (m.inj (mem_range.mpr hj) (mem_range.mpr (by omega)) q)
    rw [h.swap.nb_else he hn,m.nb _ hj,ite_eq_right e,link_image_right]

theorem realize (h : H.Bridge X x (g 0)) (l : (H.restrict X).Models s f)
    (r : (H.restrict (H.verts \ X)).Models t g) (hs : WellFormed s) (ht : WellFormed t)
    (hr : 0 < t.length) :
    ∃ i ∈ openSites s, Realized ⟨s,i,t⟩ H (link s.length f g) := by
  have hx := h.src_mem
  rw [l.verts] at hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  replace hi := mem_range.mp hi
  refine ⟨i,List.mem_filter.mpr ⟨List.mem_range.mpr hi,decide_eq_true ?_⟩,
    link_list h.sub l r,fun _ => rows_bound hi hr hs ht,?_⟩
  · have hp := h.port
    rw [l.nb _ hi,l.copy.card hi hs] at hp
    exact Nat.lt_succ_of_le hp
  · intro k hk
    by_cases e : k < s.length
    · exact above h l hs hi e
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp e)
      exact below h r hi (Nat.lt_of_add_lt_add_left hk)

end Chroma.Short.Graft
end

/- GroveSquare -/
section
namespace Chroma.Short.Graft
open Finset OS

private def four (s : Table) (p : ℕ → ℕ) : Prop :=
  ∀ i < 4, p i < s.length ∧ (∀ j < i, p j ≠ p i) ∧ p (roll 4 i) ∈ typed s (p i)

private instance (s : Table) (p : ℕ → ℕ) : Decidable (four s p) := by
  unfold four
  infer_instance

private def erase4 : List Table → List Table → List ℕ → Bool
  | [],_,_ => true
  | _::_,_,[] => false
  | s::r,t,z::zs =>
    if z = 0 then decide (t.head? = some s) && erase4 r t.tail zs
    else decide (four s (digit z)) && erase4 r t zs

private def tags : ℕ → List ℕ
  | 3 => [0,0]
  | 4 => [0]
  | 5 => [0,0,0]
  | 6 => [0,203940,0,0,0]
  | 7 => [0,0,337158,239813,0,0,0,272547,0,0,0,0,0,0,0]
  | 8 => [0,271590,0,0,406890,0,406855,437639,0,0,0,0,406758,339108,406887,438631,340132,0,307429,0,0,0,0,0,0,0,0,0,0,0,0,369926,0,271524,0,0,0,0,0,0,0,271457,0]
  | 9 => [0,0,404808,307463,0,0,0,0,340197,0,307430,471367,0,0,306339,340165,0,0,540109,0,340231,0,0,0,0,404808,0,0,0,0,0,508365,475528,406758,508360,505288,406758,0,508328,475527,540104,0,0,0,0,339074,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,440682,0,0,0,0,440647,440647,470439,470439,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,472423,339075,440679,471399,340099,340099,471399,372933,0,340164,0,306339,0,0,0]
  | _ => []

private theorem checked : ∀ b < 10, erase4 (forests false b) (forests true b) (tags b) = true := by
  decide +kernel

private theorem erase4_sound {s : Table} {l r : List Table} {xs : List ℕ}
    (h : erase4 l r xs = true) (hs : s ∈ l) : s ∈ r ∨ ∃ p, four s p := by
  induction l generalizing r xs with
  | nil => contradiction
  | cons t l ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      rw [erase4] at h
      split at h
      · rw [Bool.and_eq_true] at h
        obtain ⟨ht,he⟩ := h
        rcases List.mem_cons.mp hs with rfl|hm
        · have ht1 := of_decide_eq_true ht
          cases r with
          | nil => contradiction
          | cons => exact .inl (List.mem_cons.mpr (.inl (Option.some.inj ht1).symm))
        · exact (ih he hm).imp_left (fun hu => List.mem_of_mem_tail hu)
      · rw [Bool.and_eq_true] at h
        obtain ⟨ht,he⟩ := h
        rcases List.mem_cons.mp hs with rfl|hm
        · exact .inr ⟨_,of_decide_eq_true ht⟩
        · exact ih he hm

theorem long_of_short {V : Type} [DecidableEq V] {H : Frame V} {b : ℕ} {s : Table}
    (hb : b < 10) (hm : s ∈ forests false b) (hh : H.Has s) (hf : ¬ H.HasCircuit 4) :
    s ∈ forests true b := by
  refine (erase4_sound (checked b hb) hm).resolve_right ?_
  obtain ⟨f,m⟩ := hh
  rintro ⟨p,hp⟩
  refine hf ⟨f ∘ p,by decide,?_,?_⟩
  · intro i hi j hj e
    have ei := mem_range.mp hi
    have ej := mem_range.mp hj
    have he := m.inj (mem_range.mpr (hp _ ei).1) (mem_range.mpr (hp _ ej).1) e
    rcases lt_trichotomy i j with le|eq|ge
    · exact ((hp _ ej).2.1 _ le he).elim
    · exact eq
    · exact ((hp _ ei).2.1 _ ge he.symm).elim
  · intro i hi
    rw [Function.comp_apply,Function.comp_apply,m.nb _ (hp _ hi).1]
    exact mem_image_of_mem _ (hp _ hi).2.2

end Chroma.Short.Graft
end

/- EndRing -/
section
namespace Chroma.Frame
open Finset Chroma.OS
variable {V : Type} [DecidableEq V] {H : Frame V}
  {T E : Finset V} {x y : V} {l : List V}

theorem EndBlock.contact (d : H.EndBlock T E) (hx : x ∈ T) (hn : x ∉ E)
    (h₂ : ((H.restrict T).nb x).card = 2) : ∃ y, H.Contact x y := by
  by_cases h : (H.nb x).card = 2
  · exact ⟨x,.inl ⟨rfl,h⟩⟩
  have hs := card_le_card (H.restrict_sub T x)
  have hb := H.bound x
  obtain ⟨y,hy,hm⟩ := exists_mem_notMem_of_card_lt_card
    (show ((H.restrict T).nb x).card < (H.nb x).card by omega)
  exact ⟨y,.inr ⟨hy,by omega,d.tip x hx hn y hy
    (fun hyt => hm (H.restrict_mem.mpr ⟨hx,hy,hyt⟩))⟩⟩

theorem Line.next_getD (p : H.Line y x l) {i : ℕ} (hi : i < l.length) :
    l.getD (i+1) y ∈ H.nb (l.getD i y) := by
  induction l generalizing x i with
  | nil => contradiction
  | cons a l ih =>
    rw [Line] at p
    cases i with
    | zero => cases l <;> exact p.2.2.2.head_mem
    | succ i => exact ih p.2.2.2 (Nat.lt_of_succ_lt_succ hi)

/-- Start immediately after the selected vertex and leave that vertex for last. -/
theorem Circle.last_circuit (p : H.Circle (x :: l)) :
    ∃ v, H.Circuit (l.length+1) v ∧ (x :: l).toFinset = (range (l.length+1)).image v ∧
      v l.length = x := by
  have hp : 2 ≤ l.length ∧ H.Line x x l := by
    obtain ⟨u,a,t,e,ht,_,hl,_⟩ := p
    obtain ⟨rfl,rfl⟩ := List.cons.inj e
    exact ⟨Nat.succ_le_succ (List.length_pos_iff.mpr ht),hl⟩
  let v := fun i => l.getD i x
  have hv : v l.length = x := by
    unfold v
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none le_rfl]
    rfl
  have eq : (x :: l).toFinset = (range (l.length+1)).image v := by
    rw [range_add_one,image_insert,hv,List.toFinset_cons]
    congr 1
    ext a
    rw [List.mem_toFinset,mem_image]
    constructor
    · intro ha
      obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp ha
      exact ⟨i,mem_range.mpr hi,List.getD_eq_getElem _ _ hi⟩
    rintro ⟨i,hi,rfl⟩
    unfold v
    rw [List.getD_eq_getElem _ _ (mem_range.mp hi)]
    exact List.getElem_mem _
  refine ⟨v,⟨Nat.succ_le_succ hp.1,card_image_iff.mp ?_,?_⟩,eq,hv⟩
  · rw [← eq,List.toFinset_card_of_nodup p.nodup,card_range,List.length_cons]
  intro i hi
  by_cases h : i < l.length
  · rw [roll,ite_eq_left (Nat.succ_lt_succ h)]
    exact hp.2.next_getD h
  obtain rfl : i = l.length := by omega
  rw [roll,ite_eq_right (by omega),hv]
  cases l <;> exact hp.2.head_mem

theorem EndBlock.ring_end (d : H.EndBlock T E) (hr : (H.restrict T).OddRing) :
    H.RingEnd T E := by
  have hx : ∃ x ∈ T, ∀ y ∈ E, y = x := by
    by_cases he : E.Nonempty
    · obtain ⟨x,hx⟩ := he
      exact ⟨x,d.sub hx,fun _ hy => card_le_one_iff.mp d.small hy hx⟩
    obtain ⟨x,hx⟩ := card_pos.mp (lt_trans Nat.zero_lt_one d.big)
    exact ⟨x,hx,fun y hy => (he ⟨y,hy⟩).elim⟩
  obtain ⟨x,hx,only⟩ := hx
  obtain ⟨r,p,eq,odd⟩ := hr
  rw [H.restrict_verts d.block.2.1] at eq
  obtain ⟨l,c,ev,en⟩ := p.reroot (List.mem_toFinset.mp (eq.symm ▸ hx : x ∈ r.toFinset))
  rw [List.length_cons] at en
  obtain ⟨v,cyc,im,last⟩ := c.last_circuit
  have cov : T = (range (l.length+1)).image v := (ev.trans eq).symm.trans im
  have ring : H.Circuit (l.length+1) v :=
    ⟨cyc.size,cyc.inj,fun i hi => H.restrict_sub _ _ (cyc.edge i hi)⟩
  have contacts (i : ℕ) (hi : i < l.length+1 - E.card) : ∃ y, H.Contact (v i) y := by
    have hm := mem_range.mpr (show i < l.length+1 by omega)
    have hv : v i ∈ T := cov.symm ▸ mem_image_of_mem v hm
    refine d.contact hv ?_ (c.degree (List.mem_toFinset.mp ((ev.trans eq).symm ▸ hv)))
    intro he
    have hl := card_pos.mpr (show E.Nonempty from ⟨_,he⟩)
    have hi' := cyc.inj hm (mem_range.mpr (Nat.lt_succ_self _)) ((only _ he).trans last.symm)
    omega
  let _ : Nonempty V := ⟨x⟩
  choose! w hw using contacts
  have le := Nat.sub_le (l.length+1) E.card
  refine ⟨_,v,w,en.symm ▸ odd,ring,cov,⟨?_,?_,?_,hw⟩⟩
  · exact fun i hi => H.src (ring.edge i (lt_of_lt_of_le hi le))
  · exact ring.inj.mono (coe_subset.mpr (range_mono le))
  intro i hi
  have e := ring.edge i (by omega)
  rwa [roll,ite_eq_left (lt_of_lt_of_le hi le)] at e

end Chroma.Frame
end

/- PaneContact -/
section
namespace Chroma.Frame
open Finset
variable {V : Type} {H : Frame V} {x y z : V}
  {k i j : ℕ} {v w : ℕ → V}

theorem Contact.degree (h : H.Contact x y) : 2 ≤ (H.nb x).card := by
  rcases h with ⟨_,e⟩ | ⟨_,e,_⟩ <;> omega

theorem Contact.leaf (h : H.Contact x y) (hne : y ≠ x) :
    y ∈ H.nb x ∧ (H.nb x).card = 3 ∧ (H.nb y).card = 1 :=
  h.resolve_left (fun h => hne h.1.symm)

theorem Contact.mem (h : H.Contact x y) (hx : x ∈ H.verts) : y ∈ H.verts := by
  rcases h with ⟨rfl,_⟩ | ⟨e,_⟩
  · exact hx
  exact H.sub e

/-- A contact vertex uniquely determines the position supporting it. -/
theorem Contact.origin (h : H.Contact x y) (g : H.Contact z y) : x = z := by
  rcases h with ⟨rfl,d⟩ | ⟨e,_,d⟩ <;> rcases g with ⟨rfl,a⟩ | ⟨f,_,a⟩
  · rfl
  · omega
  · omega
  exact card_le_one_iff.mp d.le (H.symm e) (H.symm f)

theorem Pane.w_mem (p : H.Pane k v w) (hi : i < k) : w i ∈ H.verts :=
  (p.contact i hi).mem (p.mem i hi)

theorem Pane.w_ne_v (p : H.Pane k v w) (hi : i < k) (hj : j < k)
    (hne : w i ≠ v i) : w i ≠ v j := by
  intro e
  have d := ((p.contact i hi).leaf hne).2.2
  rw [e] at d
  have := (p.contact j hj).degree
  omega

theorem Pane.w_inj (p : H.Pane k v w) : Set.InjOn w (↑(range k) : Set ℕ) := by
  intro i hi j hj h
  apply p.inj hi hj
  exact (p.contact i (mem_range.mp hi)).origin (h.symm ▸ p.contact j (mem_range.mp hj))

end Chroma.Frame
end

/- PaneRing -/
section
namespace Chroma.Frame
open Finset Chroma.OS
variable {V : Type} {H : Frame V} {x y : V}
  {k l m n i j : ℕ} {v w a b : ℕ → V}

theorem Circuit.two_nb (c : H.Circuit m v) (hi : i < m) :
    2 ≤ (H.nb (v i)).card := by
  obtain ⟨j,hj,e⟩ := roll_prev hi
  have back := c.edge j hj
  rw [e] at back
  exact one_lt_card_iff.mpr ⟨_,_,c.edge i hi,H.symm back,c.no_reverse hj hi (congrArg v e)⟩

/-- A leaf avoids the whole circuit, including an omitted position. -/
theorem Contact.off_circuit (h : H.Contact x y) (hne : y ≠ x) (c : H.Circuit m v)
    (hi : i < m) : y ≠ v i := by
  intro e
  have d := (h.leaf hne).2.2
  rw [e] at d
  have := c.two_nb hi
  omega

variable [DecidableEq V]

theorem Pane.w_disjoint (p : H.Pane k v w) (q : H.Pane l a b)
    (hd : Disjoint ((range k).image v) ((range l).image a)) :
    Disjoint ((range k).image w) ((range l).image b) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,e⟩ := mem_image.mp hy
  have h := (p.contact i (mem_range.mp hi)).origin (e ▸ q.contact j (mem_range.mp hj) :
    H.Contact (a j) (w i))
  exact disjoint_left.mp hd (mem_image_of_mem v hi) (mem_image.mpr ⟨j,hj,h.symm⟩)

theorem Pane.off_ring (p : H.Pane k v w) (d : H.Circuit n a)
    (hd : Disjoint ((range k).image v) ((range n).image a)) :
    Disjoint ((range k).image w) ((range n).image a) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  have h : w i ≠ v i := fun e => disjoint_left.mp hd (mem_image_of_mem v hi) (e ▸ hy)
  obtain ⟨j,hj,e⟩ := mem_image.mp hy
  exact (p.contact i (mem_range.mp hi)).off_circuit h d (mem_range.mp hj) e.symm

theorem Circuit.extended_disjoint (c : H.Circuit m v) (d : H.Circuit n a)
    (hd : Disjoint ((range m).image v) ((range n).image a))
    (p : H.Pane k v w) (q : H.Pane l a b) (hk : k ≤ m) (hl : l ≤ n) :
    Disjoint ((range m).image v ∪ (range k).image w)
      ((range n).image a ∪ (range l).image b) := by
  have u := image_mono (f := v) (range_mono hk)
  have t := image_mono (f := a) (range_mono hl)
  rw [disjoint_union_left,disjoint_union_right,disjoint_union_right]
  exact ⟨⟨hd,(q.off_ring c (hd.symm.mono_left t)).symm⟩,
    p.off_ring d (hd.mono_left u),p.w_disjoint q (hd.mono u t)⟩

end Chroma.Frame
end

/- PlainTwelve -/
section
namespace Chroma

def charts12 : List (List ℕ) :=
  [[0,1,1,0,1,1,0,1,1,0,1,1],[0,1,1,0,2,0,1,1,0,2,0,2],[0,1,1,0,1,1,0,2,0,2,0,2]]

def PlainTwelve (d : ℕ → ℕ) : Prop :=
  ∃ u ∈ charts12, ∃ k < 12, ∃ b : Bool, ∀ i < 12,
    d (if b then (k+12-i) % 12 else (k+i) % 12) = u.getD i 0

end Chroma
end

/- EarBits -/
section
namespace Chroma.EarBits
open OS

def depth (w i : ℕ) := (w >>> (2*i)) % 4

def tile (a x b : ℕ) : Bool :=
  decide (x ≤ 2 ∧ (x = 0 → a ≠ 0 ∧ b ≠ 0) ∧
    (x = 1 → (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)) ∧ (x = 2 → a = 0 ∧ b = 0))

def check (n w : ℕ) : Bool :=
  (List.range n).all (fun i =>
    tile (depth w (behind n i)) (depth w i) (depth w (roll n i))) &&
  (if n = 12 then charts12.any fun u => (List.range 12).any fun k =>
    [false,true].any fun b => (List.range 12).all fun i =>
      depth w (if b then (k+12-i) % 12 else (k+i) % 12) == u.getD i 0
   else true)

private theorem tiled {n w : ℕ} (h : check n w = true) : Tiled n (depth w) := by
  rw [check, Bool.and_eq_true] at h
  have hx := h.1
  simp only [List.all_eq_true, List.mem_range, tile, decide_eq_true_eq] at hx
  exact ⟨fun i hi => (hx i hi).1, fun i hi => (hx i hi).2.1,
    fun i hi => (hx i hi).2.2.1, fun i hi => (hx i hi).2.2.2⟩

private theorem plain {w : ℕ} (h : check 12 w = true) : PlainTwelve (depth w) := by
  rw [check, Bool.and_eq_true] at h
  have hx := h.2
  rw [ite_eq_left (rfl : (12 : ℕ) = 12)] at hx
  simp only [List.any_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at hx
  obtain ⟨u, hu, k, hk, b, _, hb⟩ := hx
  exact ⟨u, hu, k, hk, b, hb⟩

def place (r : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 => place r f m ||| (f m <<< (r*m))

private theorem placed {r m i k : ℕ} {f : ℕ → ℕ} (hi : i < m)
    (h : (f i).testBit k = true) : (place r f m).testBit (r*i+k) = true := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [place, Nat.testBit_or, Bool.or_eq_true]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h' | rfl
    · exact Or.inl (ih h')
    · right
      simp [Nat.testBit_shiftLeft, h]

def missing (r s : ℕ) :=
  place r (fun t => if s + 2 ≤ t ∨ s = t then 0 else 128) 6

def row (n w a : ℕ) :=
  place 8 (fun j => missing (n*n*8) (a + depth w j)) n

def block (n w : ℕ) :=
  place (n*8) (fun i => if depth w i = 0 then row n w 0 else
    if depth w i = 1 then row n w 1 else row n w 2) n

theorem sound {n w : ℕ} (_lo : 12 ≤ n) (_hi : n ≤ 20) (hw : check n w = true) :
    ∃ d, Tiled n d ∧ (n = 12 → PlainTwelve d) ∧
      ∀ i j t, i < j → j < n → 1 ≤ t → t ≤ 5 → ¬Respects d i j t →
        (block n w).testBit (((t*n+i)*n+j)*8+7) = true := by
  refine ⟨depth w, tiled hw, fun e => plain (e ▸ hw), ?_⟩
  intro i j t hij hj _ ht bad
  have hi := hij.trans hj
  have he := (tiled hw).small i hi
  rw [show ((t*n+i)*n+j)*8+7 = n*8*i+(8*j+(n*n*8*t+7)) by ring]
  unfold block
  apply placed hi
  rw [show (if depth w i = 0 then row n w 0 else
       if depth w i = 1 then row n w 1 else row n w 2) = row n w (depth w i) by
      split_ifs <;> congr 1 <;> omega]
  apply placed hj
  apply placed (show t < 6 by omega)
  unfold Respects at bad
  rw [ite_eq_right bad]
  decide

end Chroma.EarBits
end

/- DozenRot -/
section
namespace Chroma
open Finset OS

theorem charts12_opposite : ∀ l ∈ charts12, ∀ i < 12, ∀ j < 12,
    arcGap 12 i j = 6 → ¬ (l.getD i 0 = 2 ∧ l.getD j 0 = 2) := by
  decide +kernel

private def reindex12 (k : ℕ) (b : Bool) (i : ℕ) :=
  if b then (k+12-i) % 12 else (k+i) % 12

private theorem sides12 : ∀ k < 12, ∀ b : Bool, ∀ i < 12,
    let f := reindex12 k b
    (f (behind 12 i) = behind 12 (f i) ∧ f (roll 12 i) = roll 12 (f i)) ∨
    (f (behind 12 i) = roll 12 (f i) ∧ f (roll 12 i) = behind 12 (f i)) := by
  decide +kernel

private theorem back12 : ∀ i < 12, behind 12 i < 12 ∧ roll 12 (behind 12 i) = i := by
  decide

private theorem chart12_tiled {k : ℕ} {b : Bool} {d : ℕ → ℕ} {l : List ℕ}
    (hk : k < 12) (hd : Tiled 12 d) (hf : ∀ i, reindex12 k b i < 12)
    (hv : ∀ i < 12, d (reindex12 k b i) = l.getD i 0) :
    Tiled 12 (fun i => l.getD i 0) := by
  constructor
  · intro i hi
    rw [← hv i hi]
    exact hd.small _ (hf i)
  · intro i hi e
    have h := hd.zero _ (hf i) ((hv i hi).trans e)
    rw [← hv _ (back12 i hi).1,← hv _ (roll_lt (by decide) i)]
    rcases sides12 k hk b i hi with ⟨a,z⟩|⟨a,z⟩ <;> rw [a,z]
    · exact h
    · exact h.symm
  · intro i hi e
    have h := hd.one _ (hf i) ((hv i hi).trans e)
    rw [← hv _ (back12 i hi).1,← hv _ (roll_lt (by decide) i)]
    rcases sides12 k hk b i hi with ⟨a,z⟩|⟨a,z⟩ <;> rw [a,z]
    · exact h
    · exact h.elim (fun x => .inr x.symm) (fun x => .inl x.symm)
  · intro i hi e
    have h := hd.two _ (hf i) ((hv i hi).trans e)
    rw [← hv _ (back12 i hi).1,← hv _ (roll_lt (by decide) i)]
    rcases sides12 k hk b i hi with ⟨a,z⟩|⟨a,z⟩ <;> rw [a,z]
    · exact h
    · exact h.symm

namespace Frame
variable {V : Type} [DecidableEq V] {G : Frame V} {v : ℕ → V} {d : ℕ → ℕ}

theorem Circuit.standard_twelve (c : G.Circuit 12 v) (hd : Tiled 12 d)
    (hp : Works (G.ears 12 v) d) (hv : PlainTwelve d) :
    ∃ w l, l ∈ charts12 ∧ G.Circuit 12 w ∧ Tiled 12 (fun i => l.getD i 0) ∧
      G.FitsEars 12 w (fun i => l.getD i 0) := by
  obtain ⟨l,hl,k,hk,b,hb⟩ := hv
  let f := reindex12 k b
  have hf (i : ℕ) : f i < 12 := by unfold f reindex12; split <;> omega
  have hin : Set.InjOn f (↑(range 12) : Set ℕ) := by
    intro i hi j hj e
    have := mem_range.mp hi
    have := mem_range.mp hj
    unfold f reindex12 at e
    split at e <;> omega
  have onto : (range 12).image f = range 12 := by
    refine eq_of_subset_of_card_le ?_ (by rw [card_image_of_injOn hin])
    intro a ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact mem_range.mpr (hf i)
  have fresh (i j : ℕ) (hi : i < 12) (hj : j < 12)
      (x : j ≠ roll 12 i) (y : i ≠ roll 12 j) : f j ≠ roll 12 (f i) := by
    intro e
    rcases sides12 k hk b i hi with ⟨_,z⟩|⟨a,_⟩
    · exact x (hin (mem_range.mpr hj) (mem_range.mpr (roll_lt (by decide) i)) (e.trans z.symm))
    have ee := hin (mem_range.mpr hj) (mem_range.mpr (back12 i hi).1) (e.trans a.symm)
    exact y (by rw [ee,(back12 i hi).2])
  refine ⟨fun i => v (f i),l,hl,⟨c.size,?_,?_⟩,chart12_tiled hk hd hf hb,?_⟩
  · intro i hi j hj e
    exact hin hi hj (c.inj (mem_range.mpr (hf i)) (mem_range.mpr (hf j)) e)
  · intro i hi
    change v (reindex12 k b (roll 12 i)) ∈ G.nb (v (f i))
    rcases sides12 k hk b i hi with ⟨_,z⟩|⟨_,z⟩ <;> rw [z]
    · exact c.edge _ (hf i)
    · have e := c.edge _ (back12 _ (hf i)).1
      rw [(back12 _ (hf i)).2] at e
      exact G.symm e
  rintro i j t ht ⟨u,e⟩
  simp only [Respects,← hb i e.left,← hb j e.right]
  apply hp (f i) (f j) t
  refine ⟨ht,u,hf i,hf j,fun q => e.ne (hin (mem_range.mpr e.left)
    (mem_range.mpr e.right) q),e.pos,e.first,e.last,e.inj,e.edge,?_,?_⟩
  · intro x hx hx' a ha
    obtain ⟨s,hs,rfl⟩ := mem_image.mp (onto.symm ▸ mem_range.mpr ha : a ∈ (range 12).image f)
    exact e.outside x hx hx' s (mem_range.mp hs)
  · intro h
    obtain ⟨x,y⟩ := e.fresh h
    exact ⟨fresh i j e.left e.right x y,fresh j i e.right e.left y x⟩

end Frame
end Chroma
end

/- SpaceBounds -/
section
namespace Chroma.Space

variable {n a b c : ℕ}

/-- The sum of the short distances of three roots is at most one turn. -/
theorem triple_gap (ha : a < n) (hb : b < n) (hc : c < n) :
    arcGap n a b + arcGap n b c + arcGap n a c ≤ n := by
  unfold arcGap Nat.dist
  omega

theorem gap_half (ha : a < n) (hb : b < n) : 2 * arcGap n a b ≤ n := by
  have hd : Nat.dist a b < n := by unfold Nat.dist; omega
  unfold arcGap
  omega

theorem gap_mod (he : n % 2 = 0) (ha : a < n) (hb : b < n) :
    arcGap n a b % 2 = (a + b) % 2 := by
  unfold arcGap Nat.dist
  omega

/-- Parity at a label after continuing to a common point of the line. -/
def beta (e : ℕ → ℕ) (tags : ℕ → ℕ → Tag) (i s : ℕ) :=
  ((tags i s).root + (tags i s).height + i + e i) % 2

variable {k : ℕ} {e : ℕ → ℕ} {tags : ℕ → ℕ → Tag}

theorem beta_lt (e : ℕ → ℕ) (tags : ℕ → ℕ → Tag) (i s : ℕ) :
    beta e tags i s < 2 := Nat.mod_lt _ (by decide)

namespace Trace

theorem twins_diff (h : Trace n k e tags) (hn : 14 ≤ n) (he : n % 2 = 0)
    {i : ℕ} (hi : i < k) (ei : e i = 1) : beta e tags i 0 ≠ beta e tags i 1 := by
  obtain ⟨ha,_,ha'⟩ := h.legal i hi 0 (Nat.zero_le _)
  obtain ⟨hb,_,hb'⟩ := h.legal i hi 1 ei.ge
  have hhalf := gap_half ha hb
  have hm := gap_mod he ha hb
  have ht := h.twins i hi ei
  unfold Spaced at ht
  unfold beta
  omega

theorem pick_beta (h : Trace n k e tags) (hn : 14 ≤ n) (he : n % 2 = 0)
    {i : ℕ} (hi : i < k) (ei : e i = 1) (b : ℕ) (hb : b < 2) :
    ∃ s ≤ e i, beta e tags i s = b := by
  by_cases h0 : beta e tags i 0 = b
  · exact ⟨0, Nat.zero_le _, h0⟩
  have := h.twins_diff hn he hi ei
  have hlt := beta_lt e tags i 0
  have hlt' := beta_lt e tags i 1
  exact ⟨1, ei.ge, by omega⟩

theorem pair_gap (h : Trace n k e tags) (he : n % 2 = 0)
    {i j s t : ℕ} (hj : j < k) (hij : i < j) (hs : s ≤ e i) (ht : t ≤ e j)
    (hβ : beta e tags i s = beta e tags j t) :
    n ≤ 6 + (j-i) + e i + e j + arcGap n (tags i s).root (tags j t).root := by
  have hi := hij.trans hj
  obtain ⟨ha,_,ha'⟩ := h.legal i hi s hs
  obtain ⟨hb,_,hb'⟩ := h.legal j hj t ht
  have hm := gap_mod he ha hb
  have hl := h.line i hi j hj hij s hs t ht
  unfold Spaced at hl
  unfold beta at hβ
  omega

/-- Three labels of equal parity require large span or extra branches. -/
theorem triple_bound (h : Trace n k e tags) (he : n % 2 = 0)
    {i j l s t u : ℕ} (hl : l < k) (hij : i < j) (hjl : j < l)
    (hs : s ≤ e i) (ht : t ≤ e j) (hu : u ≤ e l)
    (hst : beta e tags i s = beta e tags j t) (htu : beta e tags j t = beta e tags l u) :
    n ≤ 9 + (l-i) + e i + e j + e l := by
  have hj := hjl.trans hl
  have hi := hij.trans hj
  have hab := h.pair_gap he hj hij hs ht hst
  have hbc := h.pair_gap he hl hjl ht hu htu
  have hac := h.pair_gap he hl (hij.trans hjl) hs hu (hst.trans htu)
  have hsum := triple_gap (h.legal i hi s hs).1 (h.legal j hj t ht).1 (h.legal l hl u hu).1
  omega

end Trace
end Chroma.Space
end

/- SpaceTurn -/
section
namespace Chroma.Space.Trace
variable {n a b c d : ℕ}

/-- One of the three cyclic orders has total short distance at most one turn. -/
def TurnBound (n a b c d : ℕ) : Prop :=
  arcGap n a b + arcGap n b c + arcGap n c d + arcGap n a d ≤ n ∨
  arcGap n a b + arcGap n b d + arcGap n c d + arcGap n a c ≤ n ∨
  arcGap n a c + arcGap n b c + arcGap n b d + arcGap n a d ≤ n

private theorem turn_cost (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hd : d < n) :
    arcGap n a b + arcGap n b c + arcGap n c d + arcGap n a d ≤ n := by
  unfold arcGap Nat.dist
  omega

private theorem turn_comm (n a b : ℕ) : arcGap n a b = arcGap n b a := by
  unfold arcGap
  rw [Nat.dist_comm a b]

private theorem turn_left (h : TurnBound n b a c d) : TurnBound n a b c d := by
  unfold TurnBound at h ⊢
  rw [turn_comm n b a] at h
  omega

private theorem turn_middle (h : TurnBound n a c b d) : TurnBound n a b c d := by
  unfold TurnBound at h ⊢
  rw [turn_comm n c b] at h
  omega

private theorem turn_insert (hab : a ≤ b) (hbc : b ≤ c) (hc : c < n) (hd : d < n) :
    TurnBound n a b c d := by
  unfold TurnBound
  rcases le_total c d with hcd | hdc
  · exact Or.inl (turn_cost hab hbc hcd hd)
  rcases le_total b d with hbd | hdb
  · have h := turn_cost hab hbd hdc hc
    rw [turn_comm n d c] at h
    omega
  rcases le_total a d with had | hda
  · have h := turn_cost had hdb hbc hc
    rw [turn_comm n d b] at h
    omega
  have h := turn_cost hda hab hbc hc
  rw [turn_comm n d a, turn_comm n d c] at h
  omega

theorem turn_bound (ha : a < n) (hb : b < n) (hc : c < n) (hd : d < n) :
    TurnBound n a b c d := by
  rcases le_total a b with hab | hba
  · rcases le_total b c with hbc | hcb
    · exact turn_insert hab hbc hc hd
    rcases le_total a c with hac | hca
    · exact turn_middle (turn_insert hac hcb hb hd)
    exact turn_middle (turn_left (turn_insert hca hab hb hd))
  apply turn_left
  rcases le_total a c with hac | hca
  · exact turn_insert hba hac hc hd
  rcases le_total b c with hbc | hcb
  · exact turn_middle (turn_insert hbc hca ha hd)
  exact turn_middle (turn_left (turn_insert hcb hba ha hd))

end Chroma.Space.Trace
end

/- SpaceTrace -/
section
namespace Chroma.Space.Trace

variable {n k : ℕ} {e : ℕ → ℕ} {tags : ℕ → ℕ → Tag}

/-- How many labels at one position have the given parity. -/
def mass (e : ℕ → ℕ) (tags : ℕ → ℕ → Tag) (b i : ℕ) : ℕ :=
  if e i = 1 ∨ beta e tags i 0 = b then 1 else 0

theorem mass_sum (h : Trace n k e tags) {i : ℕ} (hi : i < k) :
    mass e tags 0 i + mass e tags 1 i = 1 + e i := by
  have := h.width i hi
  have := beta_lt e tags i 0
  unfold mass
  split_ifs <;> omega

theorem mass_hit (h : Trace n k e tags) (hn : 14 ≤ n) (he : n % 2 = 0)
    {b i : ℕ} (hb : b < 2) (hi : i < k) (hm : mass e tags b i = 1) :
    ∃ s ≤ e i, beta e tags i s = b := by
  unfold mass at hm
  split at hm
  · rename_i h'
    rcases h' with ei | hi'
    · exact h.pick_beta hn he hi ei b hb
    · exact ⟨0, Nat.zero_le _, hi'⟩
  · contradiction

theorem mass_three (h : Trace n k e tags) (hn : 14 ≤ n) (he : n % 2 = 0)
    {b i j l : ℕ} (hb : b < 2) (hl : l < k) (hij : i < j) (hjl : j < l)
    (hsum : l - i + e i + e j + e l ≤ 4) :
    mass e tags b i + mass e tags b j + mass e tags b l ≤ 2 := by
  have one (x : ℕ) : mass e tags b x ≤ 1 := by unfold mass; split <;> decide
  have hi := hij.trans (hjl.trans hl)
  have hj := hjl.trans hl
  have mi := one i
  have mj := one j
  have ml := one l
  by_contra hbig
  obtain ⟨s, hs, hbs⟩ := h.mass_hit hn he hb hi (by omega)
  obtain ⟨t, ht, hbt⟩ := h.mass_hit hn he hb hj (by omega)
  obtain ⟨u, hu, hbu⟩ := h.mass_hit hn he hb hl (by omega)
  have := h.triple_bound he hl hij hjl hs ht hu (hbs.trans hbt.symm) (hbt.trans hbu.symm)
  omega

theorem mass_four (h : Trace n k e tags) (hn : 14 ≤ n) (he : n % 2 = 0)
    {b i j l m : ℕ} (hb : b < 2) (hm : m < k) (hij : i < j) (hjl : j < l) (hlm : l < m)
    (hsum : m - i + e i + e j + e l + e m ≤ 4) :
    mass e tags b i + mass e tags b j + mass e tags b l + mass e tags b m ≤ 2 := by
  have h1 := h.mass_three hn he hb (hlm.trans hm) hij hjl (by omega)
  have h2 := h.mass_three hn he hb hm hij (hjl.trans hlm) (by omega)
  have h3 := h.mass_three hn he hb hm (hij.trans hjl) hlm (by omega)
  have h4 := h.mass_three hn he hb hm hjl hlm (by omega)
  omega

/-- Exactly two double positions in a consecutive triple would give five labels. -/
theorem forbid_two (h : Trace n k e tags) (hn : 14 ≤ n) (he : n % 2 = 0)
    {i j l : ℕ} (hl : l < k) (hij : i < j) (hjl : j < l) (hspan : l - i = 2) :
    e i + e j + e l ≠ 2 := by
  intro heq
  have h0 := h.mass_three hn he (b := 0) (by decide) hl hij hjl (by omega)
  have h1 := h.mass_three hn he (b := 1) (by decide) hl hij hjl (by omega)
  have si := h.mass_sum (hij.trans (hjl.trans hl))
  have sj := h.mass_sum (hjl.trans hl)
  have sl := h.mass_sum hl
  omega

theorem forbid_one (h : Trace n k e tags) (hn : 14 ≤ n) (he : n % 2 = 0)
    {i j l m : ℕ} (hm : m < k) (hij : i < j) (hjl : j < l) (hlm : l < m)
    (hspan : m - i = 3) : e i + e j + e l + e m ≠ 1 := by
  intro heq
  have h0 := h.mass_four hn he (b := 0) (by decide) hm hij hjl hlm (by omega)
  have h1 := h.mass_four hn he (b := 1) (by decide) hm hij hjl hlm (by omega)
  have si := h.mass_sum (hij.trans (hjl.trans (hlm.trans hm)))
  have sj := h.mass_sum (hjl.trans (hlm.trans hm))
  have sl := h.mass_sum (hlm.trans hm)
  have sm := h.mass_sum hm
  omega

/-- The four labels of parity zero would need more than one full turn. -/
theorem forbid_doubles (h : Trace n k e tags) (hn : 14 ≤ n) (he : n % 2 = 0)
    {i j l m : ℕ} (hm : m < k) (hij : i < j) (hjl : j < l) (hlm : l < m)
    (hspan : m - i = 3) (ei : e i = 1) (ej : e j = 1) (el : e l = 1) (em : e m = 1) :
    False := by
  have hl := hlm.trans hm
  have hj := hjl.trans hl
  have hi := hij.trans hj
  obtain ⟨s, hs, hbs⟩ := h.pick_beta hn he hi ei 0 (by decide)
  obtain ⟨t, ht, hbt⟩ := h.pick_beta hn he hj ej 0 (by decide)
  obtain ⟨u, hu, hbu⟩ := h.pick_beta hn he hl el 0 (by decide)
  obtain ⟨v, hv, hbv⟩ := h.pick_beta hn he hm em 0 (by decide)
  have hab := h.pair_gap he hj hij hs ht (hbs.trans hbt.symm)
  have hbc := h.pair_gap he hl hjl ht hu (hbt.trans hbu.symm)
  have hcd := h.pair_gap he hm hlm hu hv (hbu.trans hbv.symm)
  have hac := h.pair_gap he hl (hij.trans hjl) hs hu (hbs.trans hbu.symm)
  have hbd := h.pair_gap he hm (hjl.trans hlm) ht hv (hbt.trans hbv.symm)
  have had := h.pair_gap he hm (hij.trans (hjl.trans hlm)) hs hv (hbs.trans hbv.symm)
  have turn := turn_bound (h.legal i hi s hs).1 (h.legal j hj t ht).1
    (h.legal l hl u hu).1 (h.legal m hm v hv).1
  unfold TurnBound at turn
  omega

theorem consecutive_four (h : Trace n k e tags) (hn : 14 ≤ n) (he : n % 2 = 0)
    {i j l m : ℕ} (hm : m < k) (hij : i < j) (hjl : j < l) (hlm : l < m)
    (hspan : m - i = 3) :
    (e i = 0 ∧ e j = 0 ∧ e l = 0 ∧ e m = 0) ∨
      (e i = 1 ∧ e j = 0 ∧ e l = 0 ∧ e m = 1) := by
  have hl := hlm.trans hm
  have wi := h.width i (hij.trans (hjl.trans hl))
  have wj := h.width j (hjl.trans hl)
  have wl := h.width l hl
  have wm := h.width m hm
  have h1 := h.forbid_one hn he hm hij hjl hlm hspan
  have h2 := h.forbid_two hn he hl hij hjl (by omega)
  have h3 := h.forbid_two hn he hm hjl hlm (by omega)
  have h4 : e i + e j + e l + e m ≠ 4 := by
    intro heq
    exact h.forbid_doubles hn he hm hij hjl hlm hspan (by omega) (by omega) (by omega) (by omega)
  omega

theorem four (h : Trace n 4 e tags) (hn : 14 ≤ n) (he : n % 2 = 0) :
    (e 0 = 0 ∧ e 1 = 0 ∧ e 2 = 0 ∧ e 3 = 0) ∨
      (e 0 = 1 ∧ e 1 = 0 ∧ e 2 = 0 ∧ e 3 = 1) :=
  h.consecutive_four hn he (by decide) (by decide) (by decide) (by decide) (by decide)

theorem mass_five (h : Trace n 5 e tags) (hn : 14 ≤ n) (he : n % 2 = 0)
    (hz : e 0 + e 1 + e 2 + e 3 + e 4 = 0) {b : ℕ} (hb : b < 2) :
    mass e tags b 0 + mass e tags b 1 + mass e tags b 2 + mass e tags b 3 + mass e tags b 4 ≤ 2 := by
  have hf (i j l m : ℕ) := h.mass_four hn he hb (i := i) (j := j) (l := l) (m := m)
  have h0 := hf 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by omega)
  have h1 := hf 0 2 3 4 (by decide) (by decide) (by decide) (by decide) (by omega)
  have h2 := hf 0 1 3 4 (by decide) (by decide) (by decide) (by decide) (by omega)
  have h3 := hf 0 1 2 4 (by decide) (by decide) (by decide) (by decide) (by omega)
  have h4 := hf 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by omega)
  omega

/-- Two overlapping windows of four would leave five single positions. -/
theorem no_five (h : Trace n 5 e tags) (hn : 14 ≤ n) (he : n % 2 = 0) : False := by
  have left := h.consecutive_four hn he (i := 0) (j := 1) (l := 2) (m := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have right := h.consecutive_four hn he (i := 1) (j := 2) (l := 3) (m := 4)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hz : e 0 + e 1 + e 2 + e 3 + e 4 = 0 := by omega
  have c0 := h.mass_five hn he hz (b := 0) (by decide)
  have c1 := h.mass_five hn he hz (b := 1) (by decide)
  have s0 := h.mass_sum (i := 0) (by decide)
  have s1 := h.mass_sum (i := 1) (by decide)
  have s2 := h.mass_sum (i := 2) (by decide)
  have s3 := h.mass_sum (i := 3) (by decide)
  have s4 := h.mass_sum (i := 4) (by decide)
  omega

end Chroma.Space.Trace
end

/- FiveSpace -/
section
namespace Chroma.Space.Trace
variable {n : ℕ} {e : ℕ → ℕ} {tags : ℕ → ℕ → Tag}

/-- The two routes on the five-cycle have opposite parity. -/
private theorem ring_gap (h : Trace n 4 e tags) (ha : Around n 4 e tags)
    {i j s t : ℕ} (hj : j < 4) (hij : i < j) (hs : s ≤ e i) (ht : t ≤ e j) :
    n ≤ 6 + max (j-i) (5+i-j) + e i + e j + arcGap n (tags i s).root (tags j t).root := by
  have hi := hij.trans hj
  have a := (h.legal i hi s hs).2.2
  have b := (h.legal j hj t ht).2.2
  have hl := h.line i hi j hj hij s hs t ht
  have hr := ha i hi j hj hij s hs t ht
  unfold Spaced at hl hr
  omega

/-- In the double-ended case align the first pair. In each cyclic order
the four lower bounds on short distances then sum to at least 4n - 41. -/
theorem no_ring (h : Trace n 4 e tags) (hn : 14 ≤ n) (he : n % 2 = 0)
    (ha : Around n 4 e tags) : False := by
  have z (i : ℕ) := Nat.zero_le (e i)
  obtain ⟨s,hs,align⟩ : ∃ s ≤ e 0, e 0 = 1 → beta e tags 0 s = beta e tags 1 0 := by
    by_cases h0 : e 0 = 1
    · obtain ⟨s,hs,hb⟩ := h.pick_beta hn he (by decide) h0 _ (beta_lt e tags 1 0)
      exact ⟨s,hs,fun _ => hb⟩
    exact ⟨0,z 0,fun hx => (h0 hx).elim⟩
  have turn := turn_bound (h.legal 0 (by decide) s hs).1 (h.legal 1 (by decide) 0 (z 1)).1
    (h.legal 2 (by decide) 0 (z 2)).1 (h.legal 3 (by decide) 0 (z 3)).1
  unfold TurnBound at turn
  have g01 := h.ring_gap ha (by decide) (by decide) hs (z 1)
  have g02 := h.ring_gap ha (by decide) (by decide) hs (z 2)
  have g03 := h.ring_gap ha (by decide) (by decide) hs (z 3)
  have g12 := h.ring_gap ha (by decide) (by decide) (z 1) (z 2)
  have g13 := h.ring_gap ha (by decide) (by decide) (z 1) (z 3)
  have g23 := h.ring_gap ha (by decide) (by decide) (z 2) (z 3)
  rcases h.four hn he with single | ends
  · omega
  have := h.pair_gap he (by decide) (by decide) hs (z 1) (align ends.1)
  omega

end Chroma.Space.Trace
end

/- LampDef -/
section
namespace Chroma.Frame
open Finset
variable {V : Type} [DecidableEq V]

/-- The finite-variable part is a matching with some unmatched vertices.
The complement within H is the set of sum constraints. -/
structure Lamp (H : Frame V) (T : Finset V) : Prop where
  sub : T ⊆ H.verts
  inner : ∀ x ∈ T, (H.nb x ∩ T).card ≤ 1
  exits : ∀ x ∈ T, (H.nb x \ T).card = 2
  enter : ∀ i ∈ H.verts \ T, H.nb i ⊆ T ∧ (H.nb i).Nonempty

def Lit (H : Frame V) (T : Finset V) (bias : V → Law.Ink) (c : V → Law.Ink) : Prop :=
  (∀ x ∈ T, ∀ y ∈ H.nb x ∩ T, c x ≠ c y) ∧
  (∀ x ∈ T, H.nb x ∩ T = ∅ → c x ≠ bias x) ∧
  ∀ i ∈ H.verts \ T, bias i + ∑ x ∈ H.nb i, c x ≠ 0

def Lights (H : Frame V) (T : Finset V) : Prop :=
  ∀ bias : V → Law.Ink, ∃ c : V → Law.Ink, H.Lit T bias c

def ContainsEven (H : Frame V) : Prop :=
  ∃ n, n % 2 = 0 ∧ H.HasCircuit n

end Chroma.Frame
end

/- LampNet -/
section
namespace Chroma.Frame.Lamp
open Finset
variable {V : Type} [DecidableEq V] {H : Frame V} {T : Finset V} {x y : V}

/-- A matched edge or a singleton, indexed without choosing an endpoint. -/
def cell (H : Frame V) (T : Finset V) (x : V) := insert x (H.nb x ∩ T)

theorem cell_sub (H : Frame V) (hx : x ∈ T) : cell H T x ⊆ T :=
  insert_subset hx inter_subset_right

theorem cell_le (h : H.Lamp T) (hx : x ∈ T) : (cell H T x).card ≤ 2 := by
  have hm : x ∉ H.nb x ∩ T := fun e => H.loop x (mem_inter.mp e).1
  rw [cell,card_insert_of_notMem hm]
  exact Nat.succ_le_succ (h.inner x hx)

theorem cell_pair (h : H.Lamp T) (hx : x ∈ T) (hy : y ∈ T) (e : y ∈ H.nb x) :
    cell H T x = {x,y} := by
  have hs : ({x,y} : Finset V) ⊆ cell H T x :=
    insert_subset (mem_insert_self _ _) (singleton_subset_iff.mpr
      (mem_insert_of_mem (mem_inter.mpr ⟨e,hy⟩)))
  exact (eq_of_subset_of_card_le hs (by rw [card_pair (H.ne e)]; exact h.cell_le hx)).symm

theorem cell_eq (h : H.Lamp T) (hx : x ∈ T) (hy : y ∈ cell H T x) :
    cell H T x = cell H T y := by
  rcases mem_insert.mp hy with rfl | hm
  · rfl
  obtain ⟨e,ht⟩ := mem_inter.mp hm
  rw [h.cell_pair hx ht e,h.cell_pair ht hx (H.symm e),pair_comm]

/-- Orient the difference on each pair by choosing one endpoint. -/
noncomputable def stamp (s : Finset V) (x : V) : Law.Ink :=
  if hs : s.Nonempty then if Classical.choose hs = x then 1 else -1 else 1

theorem stamp_unit (s : Finset V) (x : V) : stamp s x ≠ 0 := by
  unfold stamp
  split_ifs <;> simp

theorem stamp_single (x : V) : stamp {x} x = 1 := by
  have h : ({x} : Finset V).Nonempty := singleton_nonempty x
  rw [stamp,dite_eq_left h,ite_eq_left (mem_singleton.mp (Classical.choose_spec h))]

theorem stamp_pair (e : x ≠ y) : stamp {x,y} y = -stamp {x,y} x := by
  have h : ({x,y} : Finset V).Nonempty := ⟨x,mem_insert_self _ _⟩
  have hxy : Classical.choose h = x ∨ Classical.choose h = y := by
    simpa only [mem_insert,mem_singleton] using Classical.choose_spec h
  simp only [stamp,dite_eq_left h]
  rcases hxy with t|t <;> simp [t,e,e.symm]

def rowSet (H : Frame V) (T : Finset V) : Finset (V ⊕ Finset V) :=
  (H.verts \ T).disjSum (T.image (cell H T))

def rowLine (H : Frame V) : V ⊕ Finset V → Finset V
  | .inl i => H.nb i
  | .inr s => s

def rowM : V ⊕ Finset V → Bool
  | .inl _ => false
  | .inr s => decide (s.card = 2)

noncomputable def rowWeight : V ⊕ Finset V → V → Law.Ink
  | .inl _ => fun _ => 1
  | .inr s => stamp s

def rowBias (b : V → Law.Ink) : V ⊕ Finset V → Law.Ink
  | .inl i => b i
  | .inr s => if s.card = 1 then -(∑ x ∈ s, b x) else 0

theorem rows_at (h : H.Lamp T) (hx : x ∈ T) :
    ((rowSet H T).filter fun j => x ∈ rowLine H j) =
      (H.nb x \ T).disjSum {cell H T x} := by
  ext j
  rw [Finset.mem_filter]
  cases j with
  | inl i =>
    simp only [rowSet,inl_mem_disjSum,mem_sdiff,rowLine]
    exact ⟨fun m => ⟨H.symm m.2,m.1.2⟩,fun m => ⟨⟨H.sub m.1,m.2⟩,H.symm m.1⟩⟩
  | inr s =>
    simp only [rowSet,inr_mem_disjSum,mem_image,rowLine,mem_singleton]
    constructor
    · rintro ⟨⟨y,hy,rfl⟩,hm⟩
      exact h.cell_eq hy hm
    · rintro rfl
      exact ⟨⟨x,hx,rfl⟩,mem_insert_self _ _⟩

theorem rowM_eq (h : H.Lamp T) {j : V ⊕ Finset V} (hj : j ∈ rowSet H T)
    (hx : x ∈ rowLine H j) (hm : rowM j = true) : j = Sum.inr (cell H T x) := by
  cases j with
  | inl i => cases hm
  | inr s =>
    obtain ⟨y,hy,rfl⟩ := mem_image.mp (inr_mem_disjSum.mp hj)
    exact congrArg Sum.inr (h.cell_eq hy hx)

noncomputable def net (h : H.Lamp T) (b : V → Law.Ink) : Law.Net V (V ⊕ Finset V) where
  pts := T
  rows := rowSet H T
  line := rowLine H
  isM := rowM
  weight := rowWeight
  bias := rowBias b
  inside := by
    rintro (i|s) hj
    · exact (h.enter i (inl_mem_disjSum.mp hj)).1
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (inr_mem_disjSum.mp hj)
    exact cell_sub H hx
  small := by
    rintro (i|s) hj
    · exact ⟨one_le_card.mpr (h.enter i (inl_mem_disjSum.mp hj)).2,H.bound i⟩
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (inr_mem_disjSum.mp hj)
    exact ⟨one_le_card.mpr ⟨x,mem_insert_self _ _⟩,(h.cell_le hx).trans (by decide)⟩
  full := by
    intro x hx
    rw [h.rows_at hx,card_disjSum,h.exits x hx,card_singleton]
  oneM := by
    intro x _ j hj h1 h2 k hk h3 h4
    exact (h.rowM_eq hj h1 h2).trans (h.rowM_eq hk h3 h4).symm
  double := by
    rintro (i|s) _ hm
    · cases hm
    exact of_decide_eq_true hm
  unit := by
    rintro (i|s) _ x _
    · exact one_ne_zero
    exact stamp_unit s x
  sign := by
    rintro (i|s) hj x hx y hy e
    · rfl
    obtain ⟨z,hz,he⟩ := mem_image.mp (inr_mem_disjSum.mp hj)
    have hsub : ({x,y} : Finset V) ⊆ s :=
      insert_subset hx (singleton_subset_iff.mpr hy)
    have hs : ({x,y} : Finset V) = s := eq_of_subset_of_card_le hsub (by
      rw [card_pair e,← he]
      exact h.cell_le hz)
    rw [← hs]
    simp only [rowWeight,rowM,card_pair e,decide_true,ite_true]
    exact stamp_pair e

@[simp] theorem mem_inl (h : H.Lamp T) (b : V → Law.Ink) (i : V) :
    Sum.inl i ∈ (h.net b).rows ↔ i ∈ H.verts \ T := inl_mem_disjSum

@[simp] theorem mem_inr (h : H.Lamp T) (b : V → Law.Ink) (s : Finset V) :
    Sum.inr s ∈ (h.net b).rows ↔ ∃ x ∈ T, cell H T x = s :=
  inr_mem_disjSum.trans mem_image

end Chroma.Frame.Lamp
end

/- LampWalk -/
section
namespace Chroma.Frame.Lamp
open Finset OS

private theorem first_crossing (n : ℕ) (p : ℕ → ℕ) (h : n ≤ p n) :
    ∃ m, n ≤ p m ∧ ∀ i < m, p i < n := by
  have ex : ∃ i, n ≤ p i := ⟨n,h⟩
  exact ⟨Nat.find ex,Nat.find_spec ex,fun i hi => lt_of_not_ge (Nat.find_min ex hi)⟩

/-- Enumerate the selected positions on a circuit. Every unselected position is
followed by a selected one. A step has length one exactly when the next position
is selected, so the number of such steps has the parity of the circuit. -/
theorem cycle_indices {n : ℕ} (hn : 3 ≤ n) (he : n % 2 = 0)
    (P : ℕ → Prop) [DecidablePred P] (h₀ : P 0)
    (hs : ∀ i < n, ¬ P i → P (roll n i)) :
    ∃ (m : ℕ) (p : ℕ → ℕ), 2 ≤ m ∧ StrictMono p ∧ (∀ i < m, p i < n) ∧
      (∀ i < m, P (p i)) ∧
      (∀ i < m, p (roll m i) =
        if P (roll n (p i)) then roll n (p i) else roll n (roll n (p i))) ∧
      ((range m).filter fun i => P (roll n (p i))).card % 2 = 0 := by
  let p : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) 0 (fun _ x => if P (roll n x) then x+1 else x+2)
  have p₀ : p 0 = 0 := rfl
  have step (i : ℕ) : p (i+1) =
      if P (roll n (p i)) then p i+1 else p i+2 := rfl
  have mono : StrictMono p := by
    apply strictMono_nat_of_lt_succ
    intro i
    rw [step]
    split <;> omega
  have bounds (i : ℕ) : i ≤ p i ∧ p i ≤ 2*i := by
    induction i with
    | zero => rw [p₀]; omega
    | succ i ih => rw [step]; split <;> omega
  obtain ⟨m,last,before⟩ := first_crossing n p (bounds n).1
  have big : 2 ≤ m := by have := bounds m; omega
  have room (i) (hu : ¬ P (roll n (p i))) : p i+1 < n := by
    by_contra hu'
    exact hu (by rw [roll,ite_eq_right hu']; exact h₀)
  have finish : p m = n := by
    have h : p (m-1+1) ≤ n := by
      have := before (m-1) (by omega)
      rw [step]
      split
      · omega
      next hu => have := room _ hu; omega
    rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at h
    exact le_antisymm h last
  have return_pos (i) (hi : i < m) : p (roll m i) =
      if p (i+1) < n then p (i+1) else 0 := by
    by_cases hi' : i+1 < m
    · rw [roll,ite_eq_left hi',ite_eq_left (before _ hi')]
    have eq : i+1 = m := by omega
    rw [roll,ite_eq_right hi',p₀,eq,finish,ite_eq_right (lt_irrefl _)]
  have next_pos (i) (hi : i < m) : p (roll m i) =
      if P (roll n (p i)) then roll n (p i) else roll n (roll n (p i)) := by
    rw [return_pos i hi,step]
    by_cases hu : P (roll n (p i))
    · rw [ite_eq_left hu,ite_eq_left hu]
      rfl
    rw [ite_eq_right hu,ite_eq_right hu,show roll n (p i) = p i+1 from ite_eq_left (room _ hu)]
    rfl
  refine ⟨m,p,big,mono,before,?_,next_pos,?_⟩
  · apply roll_induct (P := fun i => P (p i)) (show 0 < m by omega) (by rw [p₀]; exact h₀)
    intro i hi _
    rw [next_pos i hi]
    split
    · assumption
    next hu => exact hs _ (roll_lt (by omega) _) hu
  have count (k : ℕ) :
      (∑ i ∈ range k, if P (roll n (p i)) then 1 else 0) + p k = 2*k := by
    induction k with
    | zero => simp [p₀]
    | succ k ih =>
      rw [sum_range_succ,step]
      split <;> omega
  rw [card_filter]
  have := count m
  omega

variable {V : Type} [DecidableEq V] {H : Frame V} {T : Finset V}
    {n : ℕ} {v : ℕ → V}

theorem cycle_start (h : H.Lamp T) (he : H.ContainsEven) :
    ∃ n v, n % 2 = 0 ∧ H.Circuit n v ∧ v 0 ∈ T := by
  obtain ⟨k,hk,w,c⟩ := he
  by_cases hw : w 0 ∈ T
  · exact ⟨k,w,hk,c,hw⟩
  have e := c.edge 0 c.pos
  refine ⟨k,fun i => w (roll k i),hk,⟨c.size,?_,fun i _ => c.edge _ (roll_lt c.pos i)⟩,
    (h.enter _ (mem_sdiff.mpr ⟨H.src e,hw⟩)).1 e⟩
  intro i hi j hj eq
  exact Law.Net.roll_unique (mem_range.mp hi) (mem_range.mp hj)
    (c.inj (mem_range.mpr (roll_lt c.pos i)) (mem_range.mpr (roll_lt c.pos j)) eq)

def cycleRow (T : Finset V) (v : ℕ → V) (n i : ℕ) : V ⊕ Finset V :=
  if v (roll n i) ∈ T then .inr {v i,v (roll n i)} else .inl (v (roll n i))

theorem cycleRow_inj (c : H.Circuit n v) (T : Finset V) :
    Set.InjOn (cycleRow T v n) (↑(range n) : Set ℕ) := by
  intro i hi j hj eq
  have hi' := mem_range.mp hi
  have hj' := mem_range.mp hj
  unfold cycleRow at eq
  split at eq <;> split at eq
  · have he := Sum.inr.inj eq
    by_contra hne
    have hv : v i ≠ v j := fun h => hne (c.inj hi hj h)
    have a : v i ∈ ({v j,v (roll n j)} : Finset V) := by rw [← he]; exact mem_insert_self _ _
    have b : v j ∈ ({v i,v (roll n i)} : Finset V) := by rw [he]; exact mem_insert_self _ _
    exact c.no_reverse hi' hj'
      (mem_singleton.mp ((mem_insert.mp b).resolve_left hv.symm)).symm
      (mem_singleton.mp ((mem_insert.mp a).resolve_left hv)).symm
  · contradiction
  · contradiction
  exact Law.Net.roll_unique hi' hj' (c.inj (mem_range.mpr (roll_lt c.pos i))
    (mem_range.mpr (roll_lt c.pos j)) (Sum.inl.inj eq))

end Chroma.Frame.Lamp
end

/- LampDraw -/
section
namespace Chroma.Frame
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V} {S T : Finset V}

def shadeHue (x : Law.Ink) : Hue :=
  ⟨x.val,lt_trans (ZMod.val_lt x) (by decide)⟩

def shadeVal (u : Hue) : Law.Ink := (u.val : Law.Ink)

theorem shade_ne : ∀ x : Law.Ink, shadeHue x ≠ topHue := by decide +kernel
theorem shade_back : ∀ x : Law.Ink, shadeVal (shadeHue x) = x := by decide +kernel

theorem two_nonzero {f : V → Hue} {N : Finset V} (hn : N.card = 3) (ht : topHue ∉ N.image f)
    (hz : ∑ x ∈ N, shadeVal (f x) ≠ 0) : (N.image f).card = 2 := by
  rw [Short.two_iff_nonzero hn ht]
  intro he
  apply hz
  rw [show ∑ x ∈ N, shadeVal (f x) = (↑(∑ x ∈ N, (f x).val) : ZMod 3) by
    simp only [Nat.cast_sum,shadeVal]]
  exact (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero he)

structure LampPatch (G : Frame V) (S T : Finset V) : Prop where
  sub : S ⊆ G.verts
  lamp : (G.restrict S).Lamp T
  full : ∀ x ∈ T, G.nb x ⊆ S
  paired : ∀ x ∈ T, (G.nb x ∩ T).card = 1

namespace LampPatch
variable (h : G.LampPatch S T)
include h

theorem inside : T ⊆ S := h.lamp.sub.trans inter_subset_right

theorem draw (hc : G.Cubic) (ht : (G.restrict S).Lights T)
    (he : (G.restrict (G.verts \ S)).Filled) : G.Filled := by
  obtain ⟨f,hf⟩ := he
  let a x := ∑ y ∈ G.nb x \ S, shadeVal (f y)
  obtain ⟨c,cl,_,ci⟩ := ht a
  let g x := if x ∈ T then shadeHue (c x) else if x ∈ S then topHue else f x
  have ft (x : V) (hx : x ∈ T) : g x = shadeHue (c x) := ite_eq_left hx
  have fi (x : V) (hx : x ∈ S) (hn : x ∉ T) : g x = topHue := by
    simp only [g,ite_eq_right hn,ite_eq_left hx]
  have fo (x : V) (hx : x ∉ S) : g x = f x := by
    simp only [g,ite_eq_right hx,ite_eq_right (show x ∉ T from fun e => hx (h.inside e))]
  have hall (x : V) (hx : x ∈ T) : (G.restrict S).nb x = G.nb x :=
    (G.restrict_nb (h.inside hx)).trans (inter_eq_left.mpr (h.full _ hx))
  refine ⟨g,hf.extend_top (fun x hx => fo x (mem_sdiff.mp hx).2) ?_ ?_⟩
  · intro x hx y hy hn
    apply fi
    · exact by_contra fun e => hn (mem_sdiff.mpr ⟨G.sub hy,e⟩)
    exact fun e => (mem_sdiff.mp hx).2 (h.full y e (G.symm hy))
  intro x hx hn
  have xs : x ∈ S := by_contra fun e => hn (mem_sdiff.mpr ⟨hx,e⟩)
  rw [Local,ite_eq_left (hc x hx)]
  by_cases xt : x ∈ T
  · obtain ⟨y,hy⟩ := card_eq_one.mp (h.paired x xt)
    obtain ⟨ey,yt⟩ := mem_inter.mp (show y ∈ G.nb x ∩ T by rw [hy]; simp)
    have hs : c x ≠ c y := cl x xt y (by rw [hall x xt]; exact mem_inter.mpr ⟨ey,yt⟩)
    have split (z : V) (hz : z ∈ G.nb x) : g z = g y ∨ g z = topHue := by
      by_cases zt : z ∈ T
      · have hzy : z = y := mem_singleton.mp (hy ▸ (mem_inter.mpr ⟨hz,zt⟩ : z ∈ G.nb x ∩ T))
        exact .inl (congrArg g hzy)
      exact .inr (fi z (h.full x xt hz) zt)
    constructor
    · intro z hz
      rw [ft x xt]
      rcases split z hz with hr | hr
      · rw [hr,ft y yt]
        exact fun e => hs (by rw [← shade_back (c x),e,shade_back])
      rw [hr]
      exact shade_ne _
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < ((G.restrict S).nb x \ T).card by rw [h.lamp.exits x xt]; decide)
    rw [hall x xt] at hz
    have htop := fi z (h.full x xt (mem_sdiff.mp hz).1) (mem_sdiff.mp hz).2
    have hset : (G.nb x).image g = {g y,topHue} := by
      refine Subset.antisymm ?_ (insert_subset (mem_image_of_mem _ ey)
        (singleton_subset_iff.mpr (mem_image.mpr ⟨z,(mem_sdiff.mp hz).1,htop⟩)))
      intro k hk
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hk
      rw [mem_insert,mem_singleton]
      exact split w hw
    rw [hset,ft y yt,card_pair (shade_ne _)]
  have xi : x ∈ (G.restrict S).verts \ T := mem_sdiff.mpr ⟨mem_inter.mpr ⟨hx,xs⟩,xt⟩
  have aw := (h.lamp.enter x xi).1
  rw [G.restrict_nb xs] at aw
  have ht' : topHue ∉ (G.nb x).image g := by
    intro e
    obtain ⟨y,hy,he⟩ := mem_image.mp e
    by_cases ys : y ∈ S
    · rw [ft y (aw (mem_inter.mpr ⟨hy,ys⟩))] at he
      exact shade_ne _ he
    rw [fo y ys] at he
    exact hf.far_finite xs (mem_sdiff.mpr ⟨hy,ys⟩) he
  refine ⟨fun y hy e => ht' (mem_image.mpr ⟨y,hy,e.symm.trans (fi x xs xt)⟩),
    two_nonzero (hc x hx) ht' ?_⟩
  have he := ci x xi
  rw [G.restrict_nb xs] at he
  have dis : Disjoint (G.nb x \ S) (G.nb x ∩ S) :=
    disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp ha).2 (mem_inter.mp hb).2
  have big : G.nb x = (G.nb x \ S) ∪ (G.nb x ∩ S) := by
    ext
    simp only [mem_union,mem_sdiff,mem_inter]
    tauto
  have l : (∑ y ∈ G.nb x \ S, shadeVal (g y)) = a x :=
    sum_congr rfl fun y hy => congrArg shadeVal (fo y (mem_sdiff.mp hy).2)
  have r : (∑ y ∈ G.nb x ∩ S, shadeVal (g y)) = ∑ y ∈ G.nb x ∩ S, c y :=
    sum_congr rfl fun y hy => (congrArg shadeVal (ft y (aw hy))).trans (shade_back _)
  rw [big,sum_union dis,l,r]
  exact he

end LampPatch
end Chroma.Frame
end

/- LampMore -/
section
namespace Chroma.Frame
open Finset

variable {V : Type} [DecidableEq V] {H : Frame V} {T : Finset V}

/-- Only the six-cycle alternating two matching edges with two sum vertices
is excluded. Contracting other paths may create unrelated six-cycles. -/
def NoLampSix (H : Frame V) (T : Finset V) : Prop :=
  ∀ v, H.Circuit 6 v → v 0 ∈ T → v 1 ∈ T → v 2 ∉ T →
    v 3 ∈ T → v 4 ∈ T → v 5 ∉ T → False

omit [DecidableEq V] in
theorem NoLampSix.of_free (he : ¬ H.HasCircuit 6) : H.NoLampSix T :=
  fun v hv => (he ⟨v,hv⟩).elim

private theorem NoLampSix.reject (he : H.NoLampSix T) {x y z w i j : V}
    (hd : [x,y,z,w].Nodup) (hx : x ∈ T) (hy : y ∈ T) (hi : i ∉ T)
    (hz : z ∈ T) (hw : w ∈ T) (hj : j ∉ T)
    (xy : y ∈ H.nb x) (iy : y ∈ H.nb i) (iz : z ∈ H.nb i)
    (zw : w ∈ H.nb z) (jw : w ∈ H.nb j) (jx : x ∈ H.nb j) : False := by
  have hij : i ≠ j := by
    rintro rfl
    have hs : [x,y,z,w].toFinset ⊆ H.nb i := by
      intro u hu
      simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl <;> assumption
    have hc := (card_le_card hs).trans (H.bound i)
    rw [List.toFinset_card_of_nodup hd] at hc
    exact (by decide : ¬ 4 ≤ 3) hc
  have diff {a b : V} (ha : a ∈ T) (hb : b ∉ T) : a ≠ b := fun eq => hb (eq ▸ ha)
  let l := [x,y,i,z,w,j]
  have hn : l.Nodup := by
    simpa [l,diff hx hi,diff hy hi,(diff hz hi).symm,(diff hw hi).symm,hij,
      diff hx hj,diff hy hj,diff hz hj,diff hw hj] using hd
  let v := fun a : ℕ => (l[a]?).getD x
  refine he v ⟨by decide,?_,?_⟩ hx hy hi hz hw hj
  · intro a ha b hb eq
    change (l[a]?).getD x = (l[b]?).getD x at eq
    rw [List.getElem?_eq_getElem (show a < l.length from mem_range.mp ha),
      List.getElem?_eq_getElem (show b < l.length from mem_range.mp hb),
      Option.getD_some,Option.getD_some] at eq
    exact hn.getElem_inj_iff.mp eq
  intro k hk
  interval_cases k
  · exact xy
  · exact H.symm iy
  · exact iz
  · exact zw
  · exact H.symm jw
  exact jx

namespace Lamp
variable (h : H.Lamp T)

include h in
/-- Add all sum vertices incident with the chosen side, then lift an exit
from that enlarged set back to one matching edge or a shared sum vertex. -/
private theorem exit {S : Finset V} (hc : H.Linked 1) (hs : S ⊂ T) (hn : S.Nonempty) :
    ∃ x ∈ S, ∃ y ∈ T \ S, y ∈ H.nb x ∨ ∃ i ∈ H.verts \ T, x ∈ H.nb i ∧ y ∈ H.nb i := by
  let U := S ∪ ((H.verts \ T).filter fun i => ∃ x ∈ S, x ∈ H.nb i)
  have us : S ⊆ U := subset_union_left
  have hu : U ⊂ H.verts := by
    refine ⟨union_subset (hs.1.trans h.sub) ((filter_subset _ _).trans sdiff_subset),?_⟩
    intro ha
    apply hs.2
    intro x hx
    rcases mem_union.mp (ha (h.sub hx)) with hm|hm
    · exact hm
    exact ((mem_sdiff.mp (mem_filter.mp hm).1).2 hx).elim
  obtain ⟨u,hu',y,ey,hy⟩ := hc.exists_exit hu (hn.mono us)
  have hys : y ∉ S := fun e => hy (us e)
  rcases mem_union.mp hu' with hu'|hu'
  · have hyt : y ∈ T := by
      by_contra he
      exact hy (mem_union.mpr (.inr (mem_filter.mpr
        ⟨mem_sdiff.mpr ⟨H.sub ey,he⟩,u,hu',H.symm ey⟩)))
    exact ⟨u,hu',y,mem_sdiff.mpr ⟨hyt,hys⟩,.inl ey⟩
  obtain ⟨hi,x,hx,ex⟩ := mem_filter.mp hu'
  exact ⟨x,hx,y,mem_sdiff.mpr ⟨(h.enter u hi).1 ey,hys⟩,.inr ⟨u,hi,ex,ey⟩⟩

variable (b : V → Law.Ink)

theorem net_linked (hc : H.Linked 1) : (h.net b).Linked (h.net b).pts := by
  intro S hs hn
  obtain ⟨x,hx,y,hy,e|⟨i,hi,ix,iy⟩⟩ := h.exit hc hs hn
  · refine ⟨x,hx,y,hy,.inr (cell H T x),(h.mem_inr b _).mpr ⟨x,hs.1 hx,rfl⟩,?_,?_⟩
    · exact mem_insert_self _ _
    exact mem_insert_of_mem (mem_inter.mpr ⟨e,(mem_sdiff.mp hy).1⟩)
  exact ⟨x,hx,y,hy,.inl i,(h.mem_inl b i).mpr hi,ix,iy⟩

private theorem adj_true {x y : V} (hne : x ≠ y) (ha : (h.net b).Adj true x y) :
    x ∈ T ∧ y ∈ T ∧ y ∈ H.nb x := by
  obtain ⟨j,hj,hm,hx,hy⟩ := ha
  refine ⟨(h.net b).inside j hj hx,(h.net b).inside j hj hy,?_⟩
  rw [h.rowM_eq hj hx hm] at hy
  exact (mem_inter.mp ((mem_insert.mp hy).resolve_left hne.symm)).1

private theorem adj_false {x y : V} (hne : x ≠ y) (ha : (h.net b).Adj false x y) :
    ∃ i ∈ H.verts \ T, x ∈ H.nb i ∧ y ∈ H.nb i := by
  obtain ⟨i|s,hj,hm,hx,hy⟩ := ha
  · exact ⟨i,(h.mem_inl b i).mp hj,hx,hy⟩
  have hs : ({x,y} : Finset V) ⊆ s := insert_subset hx (singleton_subset_iff.mpr hy)
  have hc := card_le_card hs
  rw [card_pair hne] at hc
  obtain ⟨z,hz,rfl⟩ := (h.mem_inr b s).mp hj
  have hu : (h.net b).isM (.inr (cell H T z)) = true :=
    decide_eq_true ((h.cell_le hz).antisymm hc)
  exact (Bool.false_ne_true (hm.symm.trans hu)).elim

theorem net_no_box_of_no_six (he : H.NoLampSix T) : (h.net b).NoBox := by
  intro x y z w hd a b' c d
  have hne := hd
  simp at hne
  obtain ⟨⟨xy,_,xw⟩,⟨yz,_⟩,zw⟩ := hne
  obtain ⟨hx,hy,e⟩ := h.adj_true b xy a
  obtain ⟨hz,hw,f⟩ := h.adj_true b zw c
  obtain ⟨i,hi,iy,iz⟩ := h.adj_false b yz b'
  obtain ⟨j,hj,jw,jx⟩ := h.adj_false b (Ne.symm xw) d
  exact he.reject hd hx hy (mem_sdiff.mp hi).2 hz hw (mem_sdiff.mp hj).2 e iy iz f jw jx

theorem net_no_box (he : ¬ H.HasCircuit 6) : (h.net b).NoBox :=
  h.net_no_box_of_no_six b (.of_free he)

end Lamp
end Chroma.Frame
end

/- LampBelt -/
section
namespace Chroma.Frame.Lamp
open Finset OS

variable {V : Type} [DecidableEq V] {H : Frame V} {T : Finset V}

/-- Compress the cycle to its variable vertices. An edge between two variables
uses their pair row, while a skipped vertex contributes its own sum row. -/
theorem contains (h : H.Lamp T) (b : V → Law.Ink) (he : H.ContainsEven) :
    ∃ n, (h.net b).Contains n := by
  obtain ⟨n,v,hn,c,h₀⟩ := h.cycle_start he
  have after (i) (hi : i < n) (hu : v i ∉ T) : v (roll n i) ∈ T :=
    (h.enter _ (mem_sdiff.mpr ⟨H.src (c.edge i hi),hu⟩)).1 (c.edge i hi)
  obtain ⟨m,p,hm,mono,hp,ht,hnxt,even⟩ :=
    cycle_indices c.size hn (fun i => v i ∈ T) h₀ after
  have good (i) (hi : i < m) :
      cycleRow T v n (p i) ∈ (h.net b).rows ∧
      v (p i) ∈ (h.net b).line (cycleRow T v n (p i)) ∧
      v (p (roll m i)) ∈ (h.net b).line (cycleRow T v n (p i)) := by
    have e := c.edge _ (hp i hi)
    rw [hnxt i hi,cycleRow]
    by_cases hu : v (roll n (p i)) ∈ T
    · rw [ite_eq_left hu,ite_eq_left hu]
      exact ⟨(h.mem_inr b _).mpr ⟨_,ht i hi,h.cell_pair (ht i hi) hu e⟩,
        mem_insert_self _ _,mem_insert_of_mem (mem_singleton_self _)⟩
    rw [ite_eq_right hu,ite_eq_right hu]
    exact ⟨(h.mem_inl b _).mpr (mem_sdiff.mpr ⟨H.sub e,hu⟩),
      H.symm e,c.edge _ (roll_lt c.pos _)⟩
  have sub (i) (hi : i ∈ range m) : p i ∈ range n := mem_range.mpr (hp i (mem_range.mp hi))
  refine ⟨m,fun i => v (p i),fun i => cycleRow T v n (p i),hm,?_,?_,
    fun i hi => (good i hi).1,fun i hi => (good i hi).2.1,fun i hi => (good i hi).2.2,?_⟩
  · intro i hi j hj eq
    exact mono.injective (c.inj (sub i hi) (sub j hj) eq)
  · intro i hi j hj eq
    exact mono.injective (cycleRow_inj c T (sub i hi) (sub j hj) eq)
  have rows : ((range m).filter fun i => (h.net b).isM (cycleRow T v n (p i))) =
      (range m).filter fun i => v (roll n (p i)) ∈ T := by
    apply filter_congr
    intro i hi
    have ne := H.ne (c.edge _ (hp i (mem_range.mp hi)))
    change rowM (cycleRow T v n (p i)) = true ↔ _
    by_cases hu : v (roll n (p i)) ∈ T <;> simp [cycleRow,hu,rowM,card_pair ne]
  unfold Law.Net.EvenList
  rw [rows]
  exact even

end Chroma.Frame.Lamp
end

/- LampLit -/
section
namespace Chroma.Frame.Lamp
open Finset
variable {V : Type} [DecidableEq V] {H : Frame V} {T : Finset V}

theorem reserved (h : H.Lamp T) (b : V → Law.Ink) : (h.net b).Reserved := by
  intro x hx
  have hj := (h.mem_inr b (cell H T x)).mpr ⟨x,hx,rfl⟩
  refine ⟨Sum.inr (cell H T x),Finset.mem_filter.mpr ⟨hj,mem_insert_self _ _⟩,?_⟩
  have hl : 1 ≤ (cell H T x).card := one_le_card.mpr ⟨x,mem_insert_self _ _⟩
  have hu := h.cell_le hx
  by_cases he : (cell H T x).card = 2
  · exact .inl (decide_eq_true he)
  exact .inr (show (cell H T x).card = 1 by omega)

theorem lit (h : H.Lamp T) {b c : V → Law.Ink} (g : (h.net b).Good c T) :
    H.Lit T b c := by
  have good : ∀ j ∈ (h.net b).rows, (h.net b).value c j ≠ 0 :=
    fun j hj => g j hj ((h.net b).inside j hj)
  refine ⟨?_,?_,?_⟩
  · intro x hx y hy he
    obtain ⟨e,ht⟩ := mem_inter.mp hy
    have ne := H.ne e
    apply good _ ((h.mem_inr b {x,y}).mpr ⟨x,hx,h.cell_pair hx ht e⟩)
    change rowBias b (.inr {x,y}) + ∑ t ∈ ({x,y} : Finset V), stamp {x,y} t * c t = 0
    rw [sum_pair ne,stamp_pair ne,he]
    simp [rowBias,card_pair ne]
  · intro x hx h0 he
    have hs : cell H T x = {x} := by simp [cell,h0]
    apply good _ ((h.mem_inr b {x}).mpr ⟨x,hx,hs⟩)
    change rowBias b (.inr {x}) + ∑ t ∈ ({x} : Finset V), stamp {x} t * c t = 0
    simp [rowBias,stamp_single,he]
  intro i hi
  have v := good _ ((h.mem_inl b i).mpr hi)
  change b i + ∑ x ∈ H.nb i, (1 : Law.Ink) * c x ≠ 0 at v
  simpa only [one_mul] using v

theorem light (h : H.Lamp T) (b : V → Law.Ink)
    (hc : (h.net b).Linked T) (hb : (h.net b).NoBox)
    (he : ∃ n, (h.net b).Contains n) : ∃ c, H.Lit T b c := by
  obtain ⟨c,g⟩ := Law.Net.solve hc hb (h.reserved b) he
  exact ⟨c,h.lit g⟩

end Chroma.Frame.Lamp
end

/- LampLights -/
section
namespace Chroma.Frame.Lamp
variable {V : Type} [DecidableEq V] {H : Frame V} {T : Finset V}

/-- Solve when six-cycles with the matching pattern have been excluded. -/
theorem lights_of_no_six (h : H.Lamp T) (hc : H.Linked 1) (h6 : H.NoLampSix T)
    (he : H.ContainsEven) : H.Lights T :=
  fun b => h.light b (h.net_linked b hc) (h.net_no_box_of_no_six b h6) (h.contains b he)

theorem lights (h : H.Lamp T) (hc : H.Linked 1) (h6 : ¬ H.HasCircuit 6)
    (he : H.ContainsEven) : H.Lights T :=
  h.lights_of_no_six hc (NoLampSix.of_free h6) he

end Chroma.Frame.Lamp
end
