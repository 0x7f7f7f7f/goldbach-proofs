import Mathlib

noncomputable section
namespace Hist.MetricAux
open HahnSeries
abbrev K (k : Type) [Field k] := HahnSeries ℤ k
abbrev W (k : Type) [Field k] := Fin 4 → K k
variable {k : Type} [Field k]
def t (k : Type) [Field k] : K k := single 1 1
def lo (a : ℤ) (x : K k) := ∀ i : ℤ, i < a → x.coeff i = 0
def tail (x : K k) (n : ℕ) := ∀ i : ℤ, -(n : ℤ) ≤ i → x.coeff i = 0
def p (x : K k) := sInf {n : ℕ | lo 0 (t k ^ n * x)}
def u (w : W k) := t k * (w 0) ^ 2 + (w 1) ^ 2

def good (m : ℕ) (w : W k) :=
  let d := (m+1)/2
  tail (w 0) ((d+1)/2) ∧ tail (w 1) (d/2) ∧ tail (w 2) (m/2) ∧ tail (w 3) m

def step (i j : ℕ) (x : W k) :=
  let m := max i j
  let d := (i-j) + (j-i)
  d ≤ 2 ∧ i+j ≠ 1 ∧
    p (u x) ≤ (if m = 0 then 0 else if d = 2 then (m+1)/2 else m/2+1) ∧
    p (x 2) ≤ (if d = 2 then m/2 else (m+1)/2) ∧
    p (x 3) ≤ m + (if d = 0 then 1 else 0)

def path (n m : ℕ) (w : W k) :=
  ∃ (f : ℕ → ℕ) (X : ℕ → W k), f 0 = 0 ∧ X 0 = 0 ∧ f n = m ∧ X n = w ∧
    (∀ i, i ≤ n → good (f i) (X i)) ∧
    ∀ i, i < n → step (f i) (f (i+1)) (X (i+1)-X i)

def cap (n m : ℕ) (w : W k) :=
  let h := n + m/2
  m ≤ h ∧ (m = 1 → 2 ≤ n) ∧ (n = 1 → m = 0 → p (u w) = 0) ∧
    p (w 3) ≤ h ∧ p (u w) ≤ (if Even m then (h+1)/2 else h/2+1) ∧
    p (w 2) ≤ (if Even m then h/2 else (h+1)/2)

variable {x y : K k} {a : ℤ} {n : ℕ}

lemma lo_order (hx : x ≠ 0) : lo a x ↔ a ≤ x.order := by
  constructor
  · intro h
    exact le_of_not_gt fun hl => hx (coeff_order_eq_zero.mp (h _ hl))
  · exact fun h _ hi => coeff_eq_zero_of_lt_order (hi.trans_le h)

lemma lo_zero (a : ℤ) : lo a (0 : K k) := fun _ _ => rfl

lemma lo.add (hx : lo a x) (hy : lo a y) : lo a (x+y) := by
  intro i hi
  rw [coeff_add,hx _ hi,hy _ hi,zero_add]

lemma t_ne (k : Type) [Field k] : t k ≠ 0 := single_ne_zero one_ne_zero

lemma lo_shift (x : K k) (n : ℕ) : lo 0 (t k ^ n * x) ↔ lo (-(n:ℤ)) x := by
  by_cases hx : x = 0
  · rw [hx,mul_zero]; exact iff_of_true (lo_zero 0) (lo_zero _)
  have ht : (t k).order = 1 := order_single one_ne_zero
  rw [lo_order (mul_ne_zero (pow_ne_zero _ (t_ne k)) hx),lo_order hx,
    order_mul (pow_ne_zero _ (t_ne k)) hx,order_pow,ht,nsmul_eq_mul]
  omega

lemma p_le : p x ≤ n ↔ lo (-(n:ℤ)) x := by
  constructor
  · intro h
    have ha : lo 0 (t k ^ p x * x) := by
      apply Nat.sInf_mem (s := {m : ℕ | lo 0 (t k ^ m * x)})
      refine ⟨(-x.order).toNat,(lo_shift x _).mpr (fun i hi => ?_)⟩
      exact coeff_eq_zero_of_lt_order (by omega)
    exact fun i hi => (lo_shift x _).mp ha i (by omega)
  exact fun h => Nat.sInf_le (s := {m : ℕ | lo 0 (t k ^ m * x)}) ((lo_shift _ _).mpr h)

@[simp] lemma p_zero : p (0 : K k) = 0 := Nat.eq_zero_of_le_zero (p_le.mpr (lo_zero _))

lemma p_add (hx : p x ≤ n) (hy : p y ≤ n) : p (x+y) ≤ n :=
  p_le.mpr ((p_le.mp hx).add (p_le.mp hy))

private lemma order_split (hx : x ≠ 0) (ho : x.order < y.order) (h : lo a (x+y)) :
    a ≤ x.order := by
  by_contra! he
  have hh := h _ he
  rw [coeff_add,coeff_eq_zero_of_lt_order ho,add_zero] at hh
  exact hx (coeff_order_eq_zero.mp hh)

private lemma lo_split (h : x ≠ 0 → y ≠ 0 → x.order ≠ y.order) :
    lo a (x+y) ↔ lo a x ∧ lo a y := by
  refine ⟨?_,fun hh => hh.1.add hh.2⟩
  by_cases hx : x = 0
  · rw [hx,zero_add]; exact fun hy => ⟨lo_zero _,hy⟩
  by_cases hy : y = 0
  · rw [hy,add_zero]; exact fun hh => ⟨hh,lo_zero _⟩
  rw [lo_order hx,lo_order hy]
  intro hh
  rcases lt_or_gt_of_ne (h hx hy) with hl|hl
  · have he := order_split hx hl hh
    exact ⟨he,he.trans hl.le⟩
  rw [add_comm] at hh
  have he := order_split hy hl hh
  exact ⟨he.trans hl.le,he⟩

lemma p_u (w : W k) (n : ℕ) :
    p (u w) ≤ n ↔ p (w 0) ≤ (n+1)/2 ∧ p (w 1) ≤ n/2 := by
  have ht : (t k).order = 1 := order_single one_ne_zero
  have hne : t k * (w 0)^2 ≠ 0 → (w 1)^2 ≠ 0 →
      (t k * (w 0)^2).order ≠ ((w 1)^2).order := by
    intro h _
    have hn : w 0 ^ 2 ≠ 0 := (mul_ne_zero_iff.mp h).2
    rw [order_mul (t_ne k) hn,ht,order_pow,order_pow,two_nsmul,two_nsmul]
    omega
  rw [p_le,p_le,p_le,u,lo_split hne]
  apply and_congr
  · by_cases hx : w 0 = 0
    · rw [hx,zero_pow (by decide : 2 ≠ 0),mul_zero]; exact iff_of_true (lo_zero _) (lo_zero _)
    have hx' := pow_ne_zero 2 hx
    rw [lo_order (mul_ne_zero (t_ne k) hx'),lo_order hx,order_mul (t_ne k) hx',ht,
      order_pow,two_nsmul]
    omega
  by_cases hy : w 1 = 0
  · rw [hy,zero_pow (by decide : 2 ≠ 0)]; exact iff_of_true (lo_zero _) (lo_zero _)
  rw [lo_order (pow_ne_zero 2 hy),lo_order hy,order_pow,two_nsmul]
  omega

end Hist.MetricAux
end

namespace Hist.MetricAux
variable {k : Type} [Field k] {x y : W k} {n i j : ℕ}

@[simp] lemma p_u_zero : p (u (0 : W k)) = 0 := by simp [u]

lemma p_u_add (hx : p (u x) ≤ n) (hy : p (u y) ≤ n) : p (u (x+y)) ≤ n := by
  obtain ⟨hx0,hx1⟩ := (p_u _ _).mp hx
  obtain ⟨hy0,hy1⟩ := (p_u _ _).mp hy
  exact (p_u _ _).mpr ⟨p_add hx0 hy0,p_add hx1 hy1⟩

lemma cap_iff (n i : ℕ) (x : W k) : cap n i x ↔
    i ≤ n + i/2 ∧ (i = 1 → 2 ≤ n) ∧ (n = 1 → i = 0 → p (u x) = 0) ∧
    p (x 3) ≤ n + i/2 ∧ 2*p (u x) ≤ n + (i+1)/2 + 1 ∧ 2*p (x 2) ≤ n + (i+1)/2 := by
  dsimp only [cap]
  simp only [Nat.even_iff]
  split_ifs <;> omega

private lemma cap_step_bounds (hi : i ≤ n+i/2) (hs : step i j x) :
    p (x 3) ≤ n+1+j/2 ∧ 2*p (u x) ≤ n+1+(j+1)/2+1 ∧
    2*p (x 2) ≤ n+1+(j+1)/2 := by
  let m := max i j
  let d := (i-j)+(j-i)
  have hd : d ≤ 2 := hs.1
  have hm : m ≤ n+1+j/2 := by dsimp only [m,d] at hd ⊢; omega
  have hm0 : d = 0 → m+1 ≤ n+1+j/2 := by dsimp [m,d]; omega
  have hm1 : d ≠ 2 → m+1 ≤ n+1+(j+1)/2 := by dsimp only [m,d] at hd ⊢; omega
  have hm2 : m ≤ n+1+(j+1)/2 := by omega
  have h3 : p (x 3) ≤ m + (if d = 0 then 1 else 0) := hs.2.2.2.2
  have hu : p (u x) ≤ (if m = 0 then 0 else if d = 2 then (m+1)/2 else m/2+1) := hs.2.2.1
  have h2 : p (x 2) ≤ (if d = 2 then m/2 else (m+1)/2) := hs.2.2.2.1
  clear hs
  refine ⟨?_,?_,?_⟩
  · split_ifs at h3 <;> omega
  · split_ifs at hu <;> omega
  split_ifs at h2 <;> omega

private lemma cap_step (hc : cap n i x) (hs : step i j (y-x)) : cap (n+1) j y := by
  rw [cap_iff] at hc ⊢
  obtain ⟨hi,_,_,h3,hu,h2⟩ := hc
  have hd : (i-j)+(j-i) ≤ 2 := hs.1
  have hn : i+j ≠ 1 := hs.2.1
  obtain ⟨a3,au,a2⟩ := cap_step_bounds hi hs
  refine ⟨by omega,by omega,?_,?_,?_,?_⟩
  · intro hn1 hj
    have he : i = 0 := by omega
    subst i j
    have hq : p (u (y-x)) ≤ 0 := hs.2.2.1
    have hx : p (u x) ≤ 0 := by omega
    have hw := p_u_add hq hx
    rw [sub_add_cancel] at hw
    omega
  · have hw := p_add a3 (show p (x 3) ≤ n+1+j/2 from by omega)
    rwa [Pi.sub_apply,sub_add_cancel] at hw
  · have hw := p_u_add (show p (u (y-x)) ≤ (n+1+(j+1)/2+1)/2 by omega)
      (show p (u x) ≤ (n+1+(j+1)/2+1)/2 by omega)
    rw [sub_add_cancel] at hw
    omega
  have hw := p_add (show p ((y-x) 2) ≤ (n+1+(j+1)/2)/2 from by omega)
    (show p (x 2) ≤ (n+1+(j+1)/2)/2 by omega)
  rw [Pi.sub_apply,sub_add_cancel] at hw
  omega

theorem cap_of_path (h : path n i x) : cap n i x := by
  obtain ⟨f,X,h0,hX,hf,hx,_,hs⟩ := h
  have hcap (j : ℕ) (hj : j ≤ n) : cap j (f j) (X j) := by
    induction j with
    | zero => simp [h0,hX,cap]
    | succ j ih => exact cap_step (ih (by omega)) (hs j hj)
  rw [← hf,← hx]
  exact hcap n le_rfl
end Hist.MetricAux

noncomputable section
namespace Hist.MetricAux
open HahnSeries
variable {k : Type} [Field k] {x y : W k} {n i j : ℕ}

lemma path_extend (h : path n i x) (hg : good j y) (hs : step i j (y-x)) :
    path (n+1) j y := by
  obtain ⟨f,X,h0,hX,hf,hx,hg0,hs0⟩ := h
  let g (l : ℕ) := if l ≤ n then f l else j
  let Z (l : ℕ) := if l ≤ n then X l else y
  refine ⟨g,Z,by simp [g,h0],by simp [Z,hX],by simp [g],by simp [Z],?_,?_⟩
  · intro l _
    by_cases hl : l ≤ n
    · simpa [g,Z,hl] using hg0 l hl
    simpa [g,Z,hl] using hg
  intro l hl
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ hl) with h|h
  · simpa [g,Z,h.le,show l+1 ≤ n from h] using hs0 l h
  subst l
  simpa [g,Z,hf,hx] using hs

private def cut (d : ℕ) (a : K k) : K k := truncLT (-(d:ℤ)) a

private lemma cut_tail (d : ℕ) (a : K k) : tail (cut d a) d :=
  fun _ hi => coeff_truncLT_of_le hi _

private lemma cut_p (d : ℕ) (a : K k) : p (cut d a) ≤ p a := by
  apply p_le.mpr
  intro i hi
  rw [cut,HahnSeries.coeff_truncLT,p_le.mp (show p a ≤ p a from le_rfl) i hi,ite_self]

private lemma cut_diff (d : ℕ) (a : K k) : p (a-cut d a) ≤ d := by
  apply p_le.mpr
  intro i hi
  rw [coeff_sub,cut,coeff_truncLT_of_lt hi,sub_self]

private lemma tail_zero {d : ℕ} {a : K k} (ht : tail a d) (hp : p a ≤ d) : a = 0 := by
  ext i
  rw [coeff_zero]
  rcases lt_or_ge i (-(d:ℤ)) with hi|hi
  · exact p_le.mp hp i hi
  exact ht i hi

private def cutW (j : ℕ) (x : W k) : W k :=
  let d := (j+1)/2
  ![cut ((d+1)/2) (x 0),cut (d/2) (x 1),cut (j/2) (x 2),cut j (x 3)]

private lemma good_cut (j : ℕ) (x : W k) : good j (cutW j x) :=
  ⟨cut_tail _ _,cut_tail _ _,cut_tail _ _,cut_tail _ _⟩

private lemma cut_u (j : ℕ) (x : W k) : p (u (cutW j x)) ≤ p (u x) := by
  have hh := (p_u x (p (u x))).mp le_rfl
  exact (p_u _ _).mpr ⟨(cut_p _ _).trans hh.1,(cut_p _ _).trans hh.2⟩

private lemma cut_step (j : ℕ) (x : W k) : step (j+2) j (x - cutW (j+2) x) := by
  have hs : j < j+2 := by omega
  dsimp only [step]
  rw [max_eq_left hs.le,show j+2-j+(j-(j+2)) = 2 by omega,ite_eq_right (by omega : j+2 ≠ 0),
    ite_eq_left rfl,ite_eq_left rfl,ite_eq_right (by decide : 2 ≠ 0),add_zero]
  refine ⟨le_rfl,by omega,(p_u _ _).mpr ⟨?_,?_⟩,?_,?_⟩ <;> exact cut_diff _ _

private lemma good_zero (i : ℕ) : good i (0 : W k) :=
  ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩

private lemma cap_double (n : ℕ) : cap n (2*n) (0 : W k) := by
  simp [cap,u]
  omega

private lemma cap_zero_path (hg : good i x) (hc : cap 0 i x) : path 0 i x := by
  have hi : i ≤ 0 + i/2 := hc.1
  have he : i = 0 := by omega
  subst i
  have hu : p (u x) ≤ 0 := by simpa using hc.2.2.2.2.1
  obtain ⟨h0,h1⟩ := (p_u x 0).mp hu
  have h2 : p (x 2) ≤ 0 := by simpa using hc.2.2.2.2.2
  have h3 : p (x 3) ≤ 0 := hc.2.2.2.1
  have hx : x = 0 := by
    obtain ⟨ht0,ht1,ht2,ht3⟩ := hg
    funext q
    fin_cases q
    · exact tail_zero ht0 h0
    · exact tail_zero ht1 h1
    · exact tail_zero ht2 h2
    · exact tail_zero ht3 h3
  subst x
  exact ⟨fun _ => 0,fun _ => 0,rfl,rfl,rfl,rfl,fun _ _ => good_zero _,
    fun _ h => absurd h (Nat.not_lt_zero _)⟩

private lemma cap_cut (hc : cap (n+1) i x) (hh : i+2 ≤ n+1+i/2) :
    cap n (i+2) (cutW (i+2) x) := by
  have hh' : n + (i+2)/2 = n+1 + i/2 := by omega
  have he : Even (i+2) ↔ Even i := by simp only [Nat.even_iff]; omega
  simp only [cap,hh',he]
  exact ⟨hh,by omega,by omega,(cut_p _ _).trans hc.2.2.2.1,(cut_u _ _).trans hc.2.2.2.2.1,
    (cut_p _ _).trans hc.2.2.2.2.2⟩

-- In the two shortest lengths there is enough room in the last move alone.
private lemma short_step (hc : cap (n+1) i x) (hh : i+2 > n+1+i/2) :
    step (2*n) i x := by
  rw [cap_iff] at hc
  obtain ⟨hi,h1,h0,h3,hu,h2⟩ := hc
  dsimp only [step]
  refine ⟨by omega,by omega,?_,?_,?_⟩
  · split_ifs <;> omega
  · split_ifs <;> omega
  split_ifs <;> omega

theorem path_of_cap (hg : good i x) (hc : cap n i x) : path n i x := by
  induction n generalizing i x with
  | zero => exact cap_zero_path hg hc
  | succ n ih =>
    rcases le_or_gt (i+2) (n+1+i/2) with hh|hh
    · exact path_extend (ih (good_cut _ _) (cap_cut hc hh)) hg (cut_step i x)
    apply path_extend (ih (good_zero _) (cap_double n)) hg
    rw [sub_zero]
    exact short_step hc hh

end Hist.MetricAux
end

namespace Hist

theorem metric (k : Type) [Field k] [IsAlgClosed k] [CharP k 2] : (by
  classical
  exact
      let K := HahnSeries ℤ k
      let t : K := HahnSeries.single 1 1
      let reg := fun x : K => ∀ i : ℤ, (i < 0 → x.coeff i = 0)
      (let tail := fun (x : K) (n : ℕ) => ∀ i : ℤ, (-(n : ℤ) ≤ i → x.coeff i = 0)
       let p := fun x : K => sInf {n : ℕ | reg (t ^ n * x)}
       let W := Fin 4 → K
       let u := fun w : W => t * (w 0) ^ 2 + (w 1) ^ 2
       let good := fun (m : ℕ) (w : W) =>
         let d := (m+1)/2
         tail (w 0) ((d+1)/2) ∧ tail (w 1) (d/2) ∧ tail (w 2) (m/2) ∧ tail (w 3) m
       let step := fun (i j : ℕ) (x : W) =>
         let m := max i j
         let d := (i-j) + (j-i)
         d ≤ 2 ∧ i+j ≠ 1 ∧
           p (u x) ≤ (if m = 0 then 0 else if d = 2 then (m+1)/2 else m/2+1) ∧
           p (x 2) ≤ (if d = 2 then m/2 else (m+1)/2) ∧
           p (x 3) ≤ m + (if d = 0 then 1 else 0)
       ∀ (n m : ℕ) (w : W), (good m w →
         let h := n + m/2
         ((∃ (f : ℕ → ℕ) (X : ℕ → W), f 0 = 0 ∧ X 0 = 0 ∧ f n = m ∧ X n = w ∧
           (∀ i, (i ≤ n → good (f i) (X i))) ∧
           ∀ i, (i < n → step (f i) (f (i+1)) (X (i+1)-X i))) ↔
          m ≤ h ∧ (m = 1 → 2 ≤ n) ∧ (n = 1 → m = 0 → p (u w) = 0) ∧
          p (w 3) ≤ h ∧ p (u w) ≤ (if Even m then (h+1)/2 else h/2+1) ∧
          p (w 2) ≤ (if Even m then h/2 else (h+1)/2))))) := by
  change ∀ (n m : ℕ) (w : MetricAux.W k), MetricAux.good m w →
    (MetricAux.path n m w ↔ MetricAux.cap n m w)
  exact fun _ _ _ hg => ⟨MetricAux.cap_of_path,MetricAux.path_of_cap hg⟩

end Hist
