import Conjectures.Collatz.InverseUniformGrowth.G018
import Conjectures.Collatz.InverseUniformGrowth.G038
section
 

noncomputable section
namespace MathFind.Signed
open MathFind.Bridge Finset
open scoped Classical

def aligned (d : ℕ) (p : Layout) := ∀ a ∈ p, d ∣ a.1

theorem counts_drop (w : Word) (t i : ℕ) :
    ones (w.take t) + ones ((w.drop t).take i) = ones (w.take (t+i)) := by
  have h := List.take_append_drop t (w.take (t+i))
  rw [List.take_take, min_eq_left (Nat.le_add_right t i), ← List.take_drop] at h
  rw [← ones_append,h]

theorem agrees_visible {p : Layout} {u v : Word} {d : ℕ}
    (ha : aligned d p) (hv : visible d (span p) u v) :
    agrees p u ↔ agrees p v := by
  induction p generalizing u v with
  | nil => rfl
  | cons tr p ih =>
    obtain ⟨t,r⟩ := tr
    have ht : d ∣ t := ha (t,r) List.mem_cons_self
    have hp : aligned d p := fun a h => ha a (List.mem_cons_of_mem _ h)
    rw [show span ((t,r)::p) = t+span p by simp [span]] at hv
    have hh := hv t (Nat.le_add_right t _) ht
    have hs : visible d (span p) (u.drop t) (v.drop t) := by
      intro i hi hd
      have hw := hv (t+i) (Nat.add_le_add_left hi t) (dvd_add ht hd)
      rw [← counts_drop,← counts_drop,hh] at hw
      exact Nat.add_left_cancel hw
    rw [agrees,agrees,hh,ih hp hs]

theorem refine_realized {p : Layout} {d : ℕ} {w : Word}
    (ha : aligned d p) (hw : agrees p w) :
    refinedMass d p (sig d (span p) w) =
      atom d (span p) (fun _ => 1) (sig d (span p) w) := by
  unfold refinedMass atom
  apply avg_eqOn
  intro v _
  split
  next he =>
    have hv := (agrees_visible ha (visible_iff.mpr he)).mpr hw
    simp [mark,hv]
  next => rfl

theorem restore_mass (d : ℕ) (p : Layout) (c : Cell) :
    conditional d p c * layoutMass p = refinedMass d p c := by
  by_cases hp : layoutMass p = 0
  · have hc := refine_cap d p {c}
    rw [sum_singleton,hp] at hc
    rw [hp,mul_zero,le_antisymm hc (refine_nonneg d p c)]
  · exact div_mul_cancel₀ _ hp

variable {D : ℕ}

abbrev Positions (D : ℕ) := Fin D → ℕ


 
def Causal (base : Fin D → Positions D → ℕ) :=
  ∀ i k l, (∀ j, j.val < i.val → k j = l j) → base i k = base i l

def Window (width left : Fin D → ℕ) (base : Fin D → Positions D → ℕ)
    (k : Positions D) :=
  ∀ i, left i ≤ base i k + width i * k i ∧
       base i k + width i * k i ≤ left i + 64 * width i

def keyOf (k : Positions D) : Fin D → Fin 65 :=
  fun i => ⟨k i % 65, Nat.mod_lt _ (by decide)⟩

theorem slot_unique {b a w k l : ℕ} (hw : 0 < w)
    (hk : a ≤ b+w*k ∧ b+w*k ≤ a+64*w)
    (hl : a ≤ b+w*l ∧ b+w*l ≤ a+64*w)
    (h : k % 65 = l % 65) : k = l := by
  have h1 : w*k ≤ w*(l+64) := by rw [mul_add]; linarith only [hk.2,hl.1]
  have h2 : w*l ≤ w*(k+64) := by rw [mul_add]; linarith only [hl.2,hk.1]
  have h3 := Nat.le_of_mul_le_mul_left h1 hw
  have h4 := Nat.le_of_mul_le_mul_left h2 hw
  omega

theorem grid_unique {width left : Fin D → ℕ} {base : Fin D → Positions D → ℕ}
    (hw : ∀ i, 0 < width i) (hc : Causal base)
    {k l : Positions D} (hk : Window width left base k) (hl : Window width left base l)
    (he : keyOf k = keyOf l) : k = l := by
  have aux (n : ℕ) : ∀ i : Fin D, i.val < n → k i = l i := by
    induction n with
    | zero => intro i hi; omega
    | succ n ih =>
      intro i hi
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h|h
      · exact ih i h
      · have hb := hc i k l (fun j hj => ih j (by omega))
        have ha := hk i
        rw [hb] at ha
        exact slot_unique (hw i) ha (hl i) (congrArg Fin.val (congrFun he i))
  exact funext (fun i => aux D i i.isLt)

variable {A : Type}


 
theorem grid_mass (d : ℕ) (p : Layout) (s : Finset A) (pos : A → Positions D)
    (c : A → Cell) (width left : Fin D → ℕ) (base : Fin D → Positions D → ℕ)
    (hw : ∀ i, 0 < width i) (hc : Causal base)
    (hwin : ∀ i ∈ s, Window width left base (pos i))
    (hinj : ∀ i ∈ s, ∀ j ∈ s, pos i = pos j → c i = c j → i = j) :
    ∑ i ∈ s, conditional d p (c i) ≤ (65:ℝ)^D := by
  let f (i : A) := (keyOf (pos i), c i)
  let labels := s.image c
  let all := (univ : Finset (Fin D → Fin 65)) ×ˢ labels
  have h : ∑ i ∈ s, conditional d p (c i) ≤
      ∑ a ∈ all, conditional d p a.2 := by
    apply sum_le_sum_of_injOn f
    · intro i hi j hj h
      exact hinj i hi j hj
        (grid_unique hw hc (hwin i hi) (hwin j hj) (congrArg Prod.fst h))
        (congrArg Prod.snd h)
    · intro a ha
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      exact mem_product.mpr ⟨mem_univ _,mem_image_of_mem _ hi⟩
    · exact fun _ _ => le_rfl
    · exact fun _ _ _ => cond_nonneg _ _ _
  refine h.trans ?_
  unfold all
  rw [sum_product]
  have hu := cond_cap d p labels
  refine (sum_le_sum (s := (univ : Finset (Fin D → Fin 65))) (fun _ _ => hu)).trans ?_
  simp

end MathFind.Signed
end
end

section
 

noncomputable section
namespace MathFind.Signed
open MathFind.Bridge Finset Real
open scoped Classical

def unitMass (n r : ℕ) : ℝ := (3/4)^n * (1/3)^r

theorem avg_words (n : ℕ) (f : Word → ℝ) :
    avg n f = ∑ w ∈ words n, unitMass n (ones w) * f w := by
  induction n generalizing f with
  | zero => simp [avg,words,unitMass,ones]
  | succ n ih =>
    have hh : Disjoint ((words n).image (fun w => false::w))
        ((words n).image (fun w => true::w)) := by
      rw [disjoint_left]
      intro w h₁ h₂
      obtain ⟨v,_,rfl⟩ := mem_image.mp h₁
      simp at h₂
    rw [words,sum_union hh,sum_image (by intro a _ b _ e; simpa using e),
        sum_image (by intro a _ b _ e; simpa using e),avg,ih,ih,mul_sum,mul_sum]
    apply congrArg₂ (· + ·)
    · apply sum_congr rfl
      intro w _
      rw [ones,unitMass,unitMass,pow_succ]
      ring
    · apply sum_congr rfl
      intro w _
      rw [ones,unitMass,unitMass,pow_succ,pow_succ (1/3:ℝ)]
      ring

def population (d N r : ℕ) (c : Cell) :=
  ((words N).filter (fun w => sig d N w = c ∧ ones w = r)).card

theorem population_mass (d N r : ℕ) (c : Cell) :
    atom d N (fun w => mark (ones w = r)) c =
      (population d N r c : ℝ) * unitMass N r := by
  rw [atom,avg_words,population,← nsmul_eq_mul,← sum_const,sum_filter]
  apply sum_congr rfl
  intro w _
  by_cases he : sig d N w = c
  · by_cases h : ones w = r <;> simp [mark,he,h]
  · simp [he]

theorem population_sum (d N r : ℕ) :
    ∑ c ∈ cells d N, (population d N r c : ℝ) * unitMass N r = rowMass N r := by
  simp_rw [← population_mass]
  exact (atom_sum d N _).trans (row_mass N r)

theorem ones_bound (w : Word) : ones w ≤ w.length := by
  induction w with
  | nil => simp [ones]
  | cons b w ih => cases b <;> simp [ones] <;> omega

def increment (d i : ℕ) (c : Cell) := c ((i+1)*d) - c (i*d)

theorem step_bound {n d : ℕ} {c : Cell} (hc : c ∈ cells d (n*d))
    {i : ℕ} (hi : i < n) :
    increment d i c ≤ d ∧ c ((i+1)*d) = c (i*d) + increment d i c := by
  obtain ⟨w,_,rfl⟩ := mem_image.mp hc
  have h1 : i*d ≤ n*d := Nat.mul_le_mul_right _ hi.le
  have h2 : (i+1)*d ≤ n*d := Nat.mul_le_mul_right _ hi
  have ht := counts_drop w (i*d) d
  have hu := (ones_bound ((w.drop (i*d)).take d)).trans
    (List.length_take_le d _)
  unfold increment sig
  simp only [ite_eq_left (And.intro h1 (dvd_mul_left d i)),
    ite_eq_left (And.intro h2 (dvd_mul_left d (i+1)))]
  rw [Nat.succ_mul]
  omega

def compact (d n : ℕ) (c : Cell) : Fin n → Fin (d+1) :=
  fun i => ⟨increment d i.val c % (d+1), Nat.mod_lt _ (Nat.succ_pos d)⟩

theorem compact_inj {d n : ℕ} (hd : 0 < d) :
    Set.InjOn (compact d n) ↑(cells d (n*d)) := by
  intro c hc e he heq
  have h0 (a : Cell) (ha : a ∈ cells d (n*d)) : a 0 = 0 := by
    obtain ⟨w,_,rfl⟩ := mem_image.mp ha
    simp [sig,ones]
  have hi (i : ℕ) (hin : i ≤ n) : c (i*d) = e (i*d) := by
    induction i with
    | zero => rw [zero_mul,h0 _ hc,h0 _ he]
    | succ i ih =>
      have a := step_bound hc hin
      have b := step_bound he hin
      have hz := congrArg Fin.val (congrFun heq ⟨i,hin⟩)
      change increment d i c % (d+1) = increment d i e % (d+1) at hz
      rw [Nat.mod_eq_of_lt (Nat.lt_succ_of_le a.1),Nat.mod_eq_of_lt (Nat.lt_succ_of_le b.1)] at hz
      rw [a.2,b.2,hz,ih (Nat.le_of_succ_le hin)]
  funext i
  by_cases h : i ≤ n*d ∧ d ∣ i
  · obtain ⟨hu,⟨j,rfl⟩⟩ := h
    rw [Nat.mul_comm d j] at hu ⊢
    exact hi j (Nat.le_of_mul_le_mul_right hu hd)
  · obtain ⟨w,_,rfl⟩ := mem_image.mp hc
    obtain ⟨v,_,rfl⟩ := mem_image.mp he
    simp [sig,h]

theorem number_cells {d : ℕ} (hd : 0 < d) (n : ℕ) :
    (cells d (n*d)).card ≤ (d+1)^n := by
  rw [← card_image_of_injOn (compact_inj hd)]
  exact (card_le_univ _).trans (by simp)

def freePrice (d N r : ℕ) :=
  ∑ c ∈ cells d N, max (population d N r c : ℝ) (3^r) * unitMass N r

theorem free_price_le {d : ℕ} (hd : 0 < d) (n r : ℕ) :
    freePrice d (n*d) r ≤ rowMass (n*d) r + ((d:ℝ)+1)^n * (3/4:ℝ)^(n*d) := by
  have he : (3:ℝ)^r * unitMass (n*d) r = (3/4:ℝ)^(n*d) := by
    rw [unitMass,mul_left_comm,← mul_pow]
    norm_num
  have hh (c : Cell) : max (population d (n*d) r c : ℝ) (3^r) * unitMass (n*d) r ≤
      (population d (n*d) r c : ℝ) * unitMass (n*d) r + (3/4:ℝ)^(n*d) := by
    rw [← he,← add_mul]
    apply mul_le_mul_of_nonneg_right _ (by unfold unitMass; positivity)
    exact max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left (by positivity))
  unfold freePrice
  refine (sum_le_sum (fun c _ => hh c)).trans ?_
  rw [sum_add_distrib,population_sum,sum_const,nsmul_eq_mul]
  exact add_le_add_right (mul_le_mul_of_nonneg_right
    (by exact_mod_cast number_cells hd n) (by positivity)) _

end MathFind.Signed
end
end
