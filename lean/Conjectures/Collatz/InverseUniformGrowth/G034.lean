import Conjectures.Collatz.InverseUniformGrowth.G033
import Mathlib.Analysis.SpecialFunctions.Log.Basic
section
 
noncomputable section
namespace MathFind.Full
open Real

instance (b : Step) : Decidable (regular b) := by unfold regular; infer_instance

def toll (b : Step) : ℝ :=
  512 * (1 + log (1 + (b.t : ℝ))) + if regular b then 0 else (b.t : ℝ)

def budget (s : List Step) : ℝ := (s.map toll).sum

theorem toll_nonneg (b : Step) : 0 ≤ toll b := by
  have := log_nonneg (by simp : (1:ℝ) ≤ 1 + b.t)
  unfold toll
  split <;> positivity

@[simp] theorem budget_nil : budget [] = 0 := rfl
@[simp] theorem budget_cons (b : Step) (s : List Step) :
    budget (b::s) = toll b + budget s := rfl

@[simp] theorem budget_append (s u : List Step) :
    budget (s ++ u) = budget s + budget u := by simp [budget]

theorem budget_nonneg (s : List Step) : 0 ≤ budget s := by
  induction s with
  | nil => exact le_rfl
  | cons b _ ih => exact add_nonneg (toll_nonneg b) ih

theorem half_log_two : (1:ℝ)/2 ≤ log 2 := by
  convert one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2) using 1
  norm_num

variable {X Y p : ℕ} {b : Step} {s u : List Step}

theorem growth_step (hX : 2^(2*p) ≤ X)
    (h : regular b → b.t < 256 * X) :
    p * (log (↑X + (b.t : ℝ)) - log X) ≤ toll b := by
  have hX' : 0 < (X:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by positivity) hX)
  have h1 := log_nonneg (by simp : (1:ℝ) ≤ 1 + b.t)
  have h2 : 0 ≤ ((b.t:ℝ)/X) := by positivity
  have he : log (↑X + (b.t : ℝ)) - log X ≤ b.t / (X:ℝ) := by
    rw [← log_div (by positivity) hX'.ne', add_div, div_self hX'.ne']
    linarith only [log_le_sub_one_of_pos (by positivity : (0:ℝ)<1+(b.t:ℝ)/X)]
  refine (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg p)).trans ?_
  have hpp : p ≤ 2^p := Nat.lt_two_pow_self.le
  have hpow : 2^p * 2^p ≤ X := by rw [← pow_add,← two_mul]; exact hX
  unfold toll
  by_cases hr : regular b
  · rw [ite_eq_left hr]
    by_cases ht : 2^p ≤ b.t
    · have hm : log ((2:ℝ)^p) ≤ log (1+(b.t:ℝ)) :=
        log_le_log (by positivity) (le_trans
          (show (2:ℝ)^p ≤ b.t by exact_mod_cast ht) (by simp))
      rw [log_pow] at hm
      have hu : (b.t:ℝ) / X ≤ 256 :=
        (div_le_iff₀ hX').mpr (by exact_mod_cast (h hr).le)
      linarith only [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg p),hm,
        mul_le_mul_of_nonneg_left half_log_two (Nat.cast_nonneg p)]
    · have hm : (p:ℝ) * b.t ≤ X := by
        exact_mod_cast ((Nat.mul_le_mul hpp (le_of_not_ge ht)).trans hpow)
      rw [← mul_div_assoc]
      linarith only [h1, (div_le_iff₀ hX').mpr
        (show (p:ℝ) * b.t ≤ 1 * X from by rwa [one_mul])]
  · rw [ite_eq_right hr]
    have hp : (p:ℝ) ≤ X := by
      exact_mod_cast (hpp.trans ((pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ))
        (show p ≤ 2*p by omega)).trans hX))
    have hm := mul_le_mul_of_nonneg_right hp h2
    rw [mul_div_cancel₀ _ hX'.ne'] at hm
    linarith only [h1,hm]


 
def escape (X Y : ℕ) (s : List Step) : Prop :=
  ∃ (u : List Step) (b : Step) (v : List Step),
    s = u ++ b::v ∧ elapsed u < Y ∧ regular b ∧ 256*(X+elapsed u) ≤ b.t

theorem escape_append (h : escape X Y s) (v : List Step) : escape X Y (s++v) := by
  obtain ⟨a,b,c,rfl,h₁,h₂,h₃⟩ := h
  exact ⟨a,b,c++v,by simp,h₁,h₂,h₃⟩

theorem escape_mono {X' Y' : ℕ} (h : escape X Y s) (hx : X' ≤ X) (hy : Y ≤ Y') :
    escape X' Y' s := by
  obtain ⟨a,b,c,rfl,h₁,h₂,h₃⟩ := h
  exact ⟨a,b,c,rfl,h₁.trans_le hy,h₂,by omega⟩

theorem no_escape_growth (hX : 2^(2*p) ≤ X) (hY : Y ≤ elapsed s)
    (h : ¬ escape X Y s) :
    p * (log (↑X + (Y : ℝ)) - log X) ≤ budget s := by
  induction s generalizing X Y with
  | nil =>
    simp only [elapsed] at hY
    simp [Nat.eq_zero_of_le_zero hY]
  | cons b s ih =>
    rw [budget_cons]
    by_cases hy : Y = 0
    · simpa [hy] using (add_nonneg (toll_nonneg b) (budget_nonneg s))
    have h₁ := growth_step hX (b := b) (fun hb => lt_of_not_ge fun ht =>
      h ⟨[],b,s,rfl,by simp [elapsed, Nat.pos_of_ne_zero hy],hb,by simpa [elapsed]⟩)
    have hx : 0 < (X:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by positivity) hX)
    by_cases hm : Y ≤ b.t
    · have hs := log_le_log (show (0:ℝ) < X + (Y:ℝ) by positivity)
        (add_le_add_right (Nat.cast_le.mpr hm) (X:ℝ))
      exact (mul_le_mul_of_nonneg_left (sub_le_sub hs (le_refl (log X))) (Nat.cast_nonneg p)).trans
        (h₁.trans (le_add_of_nonneg_right (budget_nonneg s)))
    have ht : 2^(2*p) ≤ X+b.t := by omega
    have hs : Y-b.t ≤ elapsed s := by simp only [elapsed] at hY; omega
    have hf : ¬escape (X+b.t) (Y-b.t) s := by
      rintro ⟨a,b',c,rfl,h₂,h₃,h₄⟩
      exact h ⟨b::a,b',c,rfl,by rw [elapsed]; omega,h₃,by rw [elapsed]; omega⟩
    have h₂ := ih ht hs hf
    rw [Nat.cast_add, Nat.cast_sub (by omega : b.t ≤ Y),
      show (X:ℝ) + b.t + (Y - (b.t:ℝ)) = X + (Y:ℝ) by ring] at h₂
    linarith only [h₁,h₂]

theorem no_escape_cost (hX : 2^(2*p) ≤ X) (hY : X*2^p ≤ elapsed s)
    (h : ¬escape X (X*2^p) s) : (p:ℝ)^2 / 2 ≤ budget s := by
  have hs := no_escape_growth hX hY h
  have hp : 0 < (X:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by positivity) hX)
  have he : log ((X:ℝ)*2^p) ≤ log (↑X + ((X*2^p:ℕ):ℝ)) :=
    log_le_log (by positivity) (by push_cast; simp)
  rw [log_mul hp.ne' (by positivity),log_pow] at he
  linarith only [hs,mul_le_mul_of_nonneg_left he (Nat.cast_nonneg p),
    mul_le_mul_of_nonneg_left half_log_two (sq_nonneg (p:ℝ))]

end MathFind.Full
end
end

section
 
noncomputable section
namespace MathFind.Full
open Real
open scoped Classical

def missCost (X p : ℕ) : List Step → ℝ
  | [] => 0
  | b::s => (if X*2^p ≤ b.t ∧ ¬escape X (X*2^p) s then 1 else 0) + missCost X p s

variable {X Y p : ℕ} {b : Step} {s u : List Step}

theorem miss_short (h : elapsed s < X * 2^p) : missCost X p s = 0 := by
  induction s with
  | nil => rfl
  | cons b s ih =>
    rw [elapsed] at h
    rw [missCost,ite_eq_right (by omega : ¬(X*2^p ≤ b.t ∧ ¬escape X (X*2^p) s)),
      ih (by omega),zero_add]

theorem prefix_reserve (hX : 2^(2*p) ≤ X) (s : List Step) :
    ∃ a v, s = a ++ v ∧ (X*2^p ≤ elapsed a ∨ v = []) ∧
      missCost X p s * ((p:ℝ)^2/2) ≤ (p:ℝ)^2/2 + budget v := by
  induction s with
  | nil =>
    refine ⟨[],[],rfl,Or.inr rfl,?_⟩
    simp only [missCost,budget_nil,zero_mul,add_zero]
    positivity
  | cons b s ih =>
    obtain ⟨a,v,rfl,hen,hc⟩ := ih
    rw [missCost]
    split
    next hg =>
      refine ⟨[b],a++v,rfl,Or.inl (by simpa [elapsed] using hg.1),?_⟩
      by_cases hY : X*2^p ≤ elapsed a
      · have hd := no_escape_cost hX hY (fun h => hg.2 (escape_append h v))
        rw [budget_append]
        linarith only [hd,hc]
      · have hv := hen.resolve_left hY
        subst v
        rw [List.append_nil,miss_short (lt_of_not_ge hY),add_zero,one_mul]
        exact le_add_of_nonneg_right (budget_nonneg a)
    next =>
      refine ⟨b::a,v,rfl,hen.imp_left (fun h => h.trans (Nat.le_add_left ..)),?_⟩
      rw [zero_add]
      exact hc

theorem miss_bound (hX : 2^(2*p) ≤ X) (s : List Step) :
    missCost X p s * ((p:ℝ)^2/2) ≤ (p:ℝ)^2/2 + budget s := by
  obtain ⟨a,v,rfl,_,hc⟩ := prefix_reserve hX s
  rw [budget_append]
  exact hc.trans (by linarith only [budget_nonneg a])

theorem miss_scaled (hp : 0 < p) (hX : 2^(2*p) ≤ X) (s : List Step) :
    p * missCost X p s ≤ p + (2:ℝ)/p * budget s := by
  have h := miss_bound hX s
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < p)
  rw [mul_add,← mul_assoc (p:ℝ) (2 / p),mul_div_cancel₀ _ (by positivity)]
  linarith only [h]


 
def scaleMiss (p : ℕ) (s : List Step) : ℝ :=
  missCost (2^(2*p)) p s + ∑ i ∈ Finset.range 64, missCost (2^((63+i)*p)) p s

theorem scaleMiss_bound (hp : 0 < p) (s : List Step) :
    p * scaleMiss p s ≤ 65 * (p + (2:ℝ)/p * budget s) := by
  unfold scaleMiss
  rw [mul_add,Finset.mul_sum]
  have hm := miss_scaled hp le_rfl s
  have hs : ∑ i ∈ Finset.range 64, p * missCost (2^((63+i)*p)) p s ≤
      ∑ _i ∈ Finset.range 64, (p + (2:ℝ)/p * budget s) := by
    apply Finset.sum_le_sum
    intro i _
    apply miss_scaled hp
    exact pow_le_pow_right₀ (by decide) (Nat.mul_le_mul_right p (by omega))
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_ofNat] at hs
  linarith only [hm,hs]

end MathFind.Full
end
end

section
 
noncomputable section
namespace MathFind.Full
open Real Finset

def smallRange (p : ℕ) := 2^(3*p+2)
def start (p i : ℕ) := 2^((63+i)*p)
def edge (p i : ℕ) := start p i * 2^p
def levels (p i : ℕ) := Icc ((63+i)*p) ((63+i)*p+p+2)

def Fit (p i : ℕ) (s : List Step) : Prop :=
  escape (2^(2*p)) (2^(2*p)*2^p) s ∧ escape (start p i) (edge p i) s

variable {d p i X Y : ℕ} {x y z : ℝ} {s u : List Step} {b : Step}

theorem start_ge (p i : ℕ) : 2^(2*p) ≤ start p i :=
  pow_le_pow_right₀ (by decide) (Nat.mul_le_mul_right _ (by omega))

theorem escape_order {A B : ℕ} (ha : A ≤ X) (hs : escape A B s)
    (hb : escape X Y s) :
    ∃ v c u b w, s = u ++ b :: w ∧ (∃ w', s = v ++ c :: w') ∧ Ordered v c u b ∧
      elapsed v < B ∧ regular c ∧ 256*(A+elapsed v) ≤ c.t ∧
      elapsed u < Y ∧ regular b ∧ 256*(X+elapsed u) ≤ b.t := by
  obtain ⟨u,b,w,rfl,hu,hb,ht⟩ := hb
  obtain ⟨v,c,w',he,hv,hc,hq⟩ := hs
  rcases List.append_eq_append_iff.mp he with ⟨l,rfl,_⟩ | ⟨l,hl,hv'⟩
  · have heu : elapsed u < B := by rw [elapsed_append] at hv; omega
    exact ⟨u,b,u,b,w,rfl,⟨w,rfl⟩,Or.inl ⟨rfl,rfl⟩,heu,hb,by omega,hu,hb,ht⟩
  · refine ⟨v,c,u,b,w,rfl,⟨w',he⟩,?_,hv,hc,hq,hu,hb,ht⟩
    cases l with
    | nil =>
      simp only [List.append_nil] at hl
      simp only [List.nil_append,List.cons.injEq] at hv'
      exact Or.inl ⟨hl.symm,hv'.1⟩
    | cons a l =>
      simp only [List.cons_append,List.cons.injEq] at hv'
      exact Or.inr ⟨l,by rw [hl,hv'.1]⟩

theorem Tape.sees {v : List Step} (h : Tape d x (u ++ b::v) y)
    (hb : regular b) : Sees d x u b := by
  obtain ⟨w,hu,hb'⟩ := h.cut
  cases hb' with
  | cons e _ => exact ⟨hb,w,_,hu,e⟩

theorem near_light (hd : d ≤ 2^p) (h : Sees d x s b)
    (hs : elapsed s < 2^(2*p) * 2^p) (hb : 256*(2^(2*p)+elapsed s) ≤ b.t) :
    NearSight d (smallRange p) x s b := by
  have h₁ : d ≤ 2^(2*p) :=
    hd.trans (pow_le_pow_right₀ (by decide) (by omega))
  have h₂ : 2^(2*p) ≤ 2^(2*p)*2^p := Nat.le_mul_of_pos_right _ (by positivity)
  have h₃ : 0 < (2:ℕ)^(2*p) := by positivity
  have he : smallRange p = 2^(2*p) * 2^p * 4 := by
    unfold smallRange
    rw [show 3*p+2 = 2*p + p + 2 by omega,pow_add,pow_add]
    rfl
  exact ⟨h,by omega,by omega⟩

theorem far_light (hd : d ≤ 2^p) (h : Sees d x s b)
    (hs : elapsed s < edge p i) (hb : 256*(start p i+elapsed s) ≤ b.t) :
    ∃ e ∈ levels p i, FarSight d (2^e) x s b := by
  let Q := start p i + elapsed s
  have hq : 0 < Q := by unfold Q start; positivity
  let e := Nat.log 2 Q + 1
  have he : Q < 2^e := Nat.lt_pow_succ_log_self (by decide) _
  have hu : 2^e ≤ 2*Q := by
    unfold e
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ hq.ne')
  have hl : start p i ≤ Q := Nat.le_add_right _ _
  have h₁ : d ≤ start p i := hd.trans ((pow_le_pow_right₀ (by decide)
    (show p ≤ 2*p by omega)).trans (start_ge p i))
  have h₂ : start p i ≤ edge p i := Nat.le_mul_of_pos_right _ (by positivity)
  have hb' : Q < 2^((63+i)*p+p+1) := by
    rw [pow_succ,pow_add]
    change Q < edge p i * 2
    unfold Q
    omega
  refine ⟨e,mem_Icc.mpr ⟨?_,?_⟩,h,?_,?_⟩
  · have hy := Nat.log_mono_right (b:=2) hl
    rw [start,Nat.log_pow (by decide)] at hy
    unfold e
    omega
  · have hy := Nat.log_lt_of_lt_pow hq.ne' hb'
    unfold e
    omega
  · unfold Q at he
    omega
  · unfold Q at hu
    omega

theorem Tape.locate (h : Tape d x s y) (hd : d ≤ 2^p) (f : Fit p i s) :
    ∃ e ∈ levels p i, Lights d (smallRange p) (2^e) x := by
  obtain ⟨v,c,u,b,w,hu,⟨w',hv⟩,ho,hv₁,hc,hv₂,hu₁,hb,hu₂⟩ :=
    escape_order (start_ge p i) f.1 f.2
  have hv' : Tape d x (v ++ c::w') y := hv ▸ h
  have hu' : Tape d x (u ++ b::w) y := hu ▸ h
  have hnear := near_light hd (hv'.sees hc) hv₁ hv₂
  obtain ⟨e,he,hfar⟩ := far_light hd (hu'.sees hb) hu₁ hu₂
  exact ⟨e,he,v,c,u,b,hnear,hfar,ho⟩

end MathFind.Full
end
end

section
 
noncomputable section
namespace MathFind.Full
open Finset

def bucket (p i : ℕ) (b : Step) : Prop :=
  edge p i ≤ b.t ∧ b.t < edge p (i+1)

def cards (d p i : ℕ) : Finset (ℕ × Tag) :=
  levels p i ×ˢ tags d (smallRange p) (2^(2*p))

def Supported (d p i : ℕ) (x : ℝ) (b : Step) (y : ℝ) : Prop :=
  Motion d x b y ∧ regular b ∧ bucket p i b ∧ ∃ s z, Tape d y s z ∧ Fit p i s

def Matches (d p : ℕ) (b : Step) (y : ℝ) (c : ℕ × Tag) : Prop :=
  c.2 = encode d (smallRange p) (2^c.1) b ∧ Lights d (smallRange p) (2^c.1) y

variable {d p i : ℕ} {x y z : ℝ} {a b : Step}

theorem edge_eq (p i : ℕ) : edge p i = 2^((64+i)*p) := by
  unfold edge start
  rw [← pow_add,show (63+i)*p+p=(64+i)*p by ring]

theorem edge_next (p i : ℕ) : edge p (i+1) = 2^(2*p)*start p i := by
  rw [edge_eq,start,← pow_add,show (64+(i+1))*p=2*p+(63+i)*p by ring]

theorem bucket.large (h : bucket p i b) (hp : 0 < p) (hd : d ≤ 2^p) :
    8*(2+d) ≤ b.t := by
  have h₁ : 2 ≤ (2:ℕ)^p := by
    exact le_trans (by decide : 2 ≤ 2^1) (pow_le_pow_right₀ (by decide) hp)
  have h₂ : p + 4 ≤ (64+i)*p := by
    have := Nat.mul_le_mul_right p (by omega : 64 ≤ 64+i)
    omega
  refine le_trans ?_ h.1
  rw [edge_eq]
  refine le_trans ?_ (pow_le_pow_right₀ (by decide : (1:ℕ)≤2) h₂)
  rw [pow_add]
  omega

theorem cards_bound (hp : 0 < p) (hd : d ≤ 2^p) (i : ℕ) :
    (cards d p i).card ≤ 2^(18*p) := by
  have hl : (levels p i).card ≤ 2^(p+2) := by
    rw [levels,Nat.card_Icc,pow_add]
    have := Nat.lt_two_pow_self (n:=p)
    omega
  have hs : smallRange p + d + 1 ≤ 2^(3*p+3) := by
    have ht : 2^(p+1) ≤ (2:ℕ)^(3*p+2) := pow_le_pow_right₀ (by decide) (by omega)
    have hpos : 0 < (2:ℕ)^p := by positivity
    rw [pow_succ] at ht
    rw [smallRange,show 3*p+3=3*p+2+1 by omega,pow_succ (2:ℕ) (3*p+2)]
    omega
  rw [cards,card_product]
  refine (Nat.mul_le_mul hl (tags_card ..)).trans ?_
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ hs))).trans ?_
  unfold smallRange
  simp only [← pow_add]
  exact pow_le_pow_right₀ (by decide) (by omega)

theorem Supported.has_card (h : Supported d p i x b y) (hd : d ≤ 2^p) :
    ∃ c ∈ cards d p i, Matches d p b y c := by
  obtain ⟨h,_,hb,s,z,hs,hf⟩ := h
  obtain ⟨e,he,hl⟩ := hs.locate hd hf
  have hm : b.t < 2^(2*p) * 2^e := by
    have ht := hb.2
    rw [edge_next] at ht
    exact ht.trans_le (Nat.mul_le_mul_left _ (pow_le_pow_right₀ (by decide)
      (mem_Icc.mp he).1))
  exact ⟨(e,encode d (smallRange p) (2^e) b),mem_product.mpr ⟨he,
    encode_mem h (by unfold smallRange; positivity) (by positivity) hm⟩,rfl,hl⟩

theorem Supported.decode (h : Supported d p i x a y) (g : Supported d p i x b z)
    (hp : 0 < p) (hd : d ≤ 2^p) {c : ℕ × Tag}
    (ha : Matches d p a y c) (hb : Matches d p b z c) :
    a = b ∧ y = z := by
  obtain ⟨ht,hr,hc,he⟩ := reverse_decode h.1 g.1 h.2.1 g.2.1
    (h.2.2.1.large hp hd) (g.2.2.1.large hp hd) (by positivity)
    ha.2 hb.2 (ha.1.symm.trans hb.1)
  exact ⟨by cases a; cases b; congr,he⟩


 
theorem choices_bound (hp : 0 < p) (hd : d ≤ 2^p) (S : Finset Step)
    (h : ∀ b ∈ S, ∃ y, Supported d p i x b y) : S.card ≤ 2^(18*p) := by
  classical
  have hs : ∀ b : Step, ∃ c : ℕ × Tag, b ∈ S →
      c ∈ cards d p i ∧ ∃ y, Supported d p i x b y ∧ Matches d p b y c := by
    intro b
    by_cases hb : b ∈ S
    · obtain ⟨y,hy⟩ := h b hb
      obtain ⟨c,hc,he⟩ := hy.has_card hd
      exact ⟨c,fun _ => ⟨hc,y,hy,he⟩⟩
    · exact ⟨(0,⟨0,0,0,0⟩),fun he => (hb he).elim⟩
  choose f hf using hs
  refine le_trans (card_le_card_of_injOn f (fun b hb => (hf b hb).1) ?_)
    (cards_bound hp hd i)
  intro a ha b hb he
  obtain ⟨_,u,hu,hu'⟩ := hf a ha
  obtain ⟨_,v,hv,hv'⟩ := hf b hb
  rw [he] at hu'
  exact (hu.decode hv hp hd hu' hv').1

end MathFind.Full
end
end

section
 
noncomputable section
namespace MathFind.Full
open Real Finset
open scoped Classical

def ht (b : Step) := Nat.log 2 b.t
def band (h : ℕ) := Nat.log 2 (h/64)
def unitSize (h : ℕ) := 2^band h
def lane (h : ℕ) := h / unitSize h - 64

variable {b : Step} {p i h k l : ℕ} {s : List Step}

theorem unitSize_pos (h : ℕ) : 0 < unitSize h := by unfold unitSize; positivity

theorem band_mono {m n : ℕ} (h : m ≤ n) : band m ≤ band n :=
  Nat.log_mono_right (Nat.div_le_div_right h)

theorem band_ge (hh : 64*2^k ≤ h) : k ≤ band h := by
  have hs : 2^k ≤ h / 64 := (Nat.le_div_iff_mul_le (by decide : 0 < 64)).mpr
    (by rw [Nat.mul_comm]; exact hh)
  have := Nat.log_mono_right (b:=2) hs
  rwa [Nat.log_pow (by decide)] at this

theorem unitSize_bound (hh : 64 ≤ h) : 64*unitSize h ≤ h ∧ h < 128*unitSize h := by
  have hs : 0 < h / 64 := Nat.div_pos hh (by decide)
  have h₁ : unitSize h ≤ h / 64 := Nat.pow_log_le_self _ hs.ne'
  have h₂ : h / 64 < unitSize h * 2 := by
    simpa only [unitSize,band,pow_succ] using Nat.lt_pow_succ_log_self
      (show 1 < (2:ℕ) by decide) (h/64)
  omega

theorem lane_bound (hh : 64 ≤ h) :
    lane h < 64 ∧ (64+lane h)*unitSize h ≤ h ∧ h < (64+(lane h+1))*unitSize h := by
  have hp := unitSize_pos h
  have hi : 64 ≤ h / unitSize h := (Nat.le_div_iff_mul_le hp).mpr (unitSize_bound hh).1
  have hj : h / unitSize h < 128 := (Nat.div_lt_iff_lt_mul hp).mpr (unitSize_bound hh).2
  unfold lane
  refine ⟨by omega,(Nat.le_div_iff_mul_le hp).mp (by omega),
    (Nat.div_lt_iff_lt_mul hp).mp (by omega)⟩

theorem bucket_ht (hh : 64 ≤ ht b) : bucket (unitSize (ht b)) (lane (ht b)) b := by
  have h₀ : b.t ≠ 0 := by intro he; simp [ht,he] at hh
  obtain ⟨_,h₁,h₂⟩ := lane_bound hh
  rw [bucket,edge_eq,edge_eq]
  exact ⟨(pow_le_pow_right₀ (by decide : (1:ℕ) ≤ 2) h₁).trans (Nat.pow_log_le_self _ h₀),
    (Nat.lt_pow_succ_log_self (by decide : 1 < (2:ℕ)) b.t).trans_le
      (pow_le_pow_right₀ (by decide) h₂)⟩

theorem dyadic_sum (h : k ≤ l) :
    (∑ j ∈ Icc k l, (2:ℝ)^j) ≤ 2^(l+1) := by
  induction l, h using Nat.le_induction with
  | base =>
    simp only [Icc_self,sum_singleton]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  | succ l h ih =>
    rw [sum_Icc_succ_top (by omega),pow_succ (2:ℝ) (l+1)]
    linarith only [ih]

theorem dyadic_recip (h : k ≤ l) :
    (∑ j ∈ Icc k l, (2:ℝ) / 2^j) + 2/2^l = 4 / 2^k := by
  induction l, h using Nat.le_induction with
  | base =>
    simp only [Icc_self,sum_singleton]
    ring
  | succ l h ih =>
    rw [sum_Icc_succ_top (by omega),pow_succ]
    trans (∑ j ∈ Icc k l, (2:ℝ)/2^j)+2/2^l
    · ring
    · exact ih

def loss (k l : ℕ) (s : List Step) : ℝ :=
  ∑ j ∈ Icc k l, (2:ℝ)^j * scaleMiss (2^j) s

theorem loss_bound (h : k ≤ l) (s : List Step) :
    loss k l s ≤ 65 * (2^(l+1) + (4:ℝ)/2^k * budget s) := by
  unfold loss
  refine le_trans (sum_le_sum (g := fun j : ℕ => 65*((2:ℝ)^j+2/2^j*budget s))
    (fun j _ => ?_)) ?_
  · simpa only [Nat.cast_pow,Nat.cast_ofNat] using
      (scaleMiss_bound (p:=2^j) (by positivity) s)
  rw [← mul_sum,sum_add_distrib,← sum_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (dyadic_sum h)
    (mul_le_mul_of_nonneg_right
      (by linarith only [dyadic_recip h, show (0:ℝ) ≤ 2 / 2^l by positivity])
      (budget_nonneg s))) (by norm_num)

theorem miss_increase (X p : ℕ) (b : Step) (s : List Step) :
    missCost X p s ≤ missCost X p (b::s) := by
  rw [missCost]
  split <;> linarith

theorem scale_increase (p : ℕ) (b : Step) (s : List Step) :
    scaleMiss p s ≤ scaleMiss p (b::s) := by
  exact add_le_add (miss_increase ..) (sum_le_sum fun _ _ => miss_increase ..)

theorem scale_failure (hi : i < 64) (hb : bucket p i b) (hf : ¬Fit p i s) :
    1 + scaleMiss p s ≤ scaleMiss p (b::s) := by
  unfold scaleMiss
  by_cases hn : escape (2^(2*p)) (2^(2*p)*2^p) s
  · have hg : ¬escape (start p i) (edge p i) s := fun he => hf ⟨hn,he⟩
    let g (j : ℕ) := missCost (start p j) p (b::s) - missCost (start p j) p s
    have hl : 1 ≤ ∑ j ∈ range 64, g j := by
      refine le_trans ?_ (single_le_sum (f:=g) (fun j _ => sub_nonneg.mpr (miss_increase ..))
        (mem_range.mpr hi))
      have hr : start p i*2^p ≤ b.t ∧ ¬escape (start p i) (start p i*2^p) s := ⟨hb.1,hg⟩
      simp [g,missCost,hr.1,hr.2]
    unfold g start at hl
    rw [sum_sub_distrib] at hl
    linarith only [hl,miss_increase (2^(2*p)) p b s]
  · have ht : 2^(2*p)*2^p ≤ b.t := (Nat.mul_le_mul_right _ (start_ge p i)).trans hb.1
    rw [missCost,ite_eq_left (And.intro ht hn),← add_assoc]
    exact add_le_add le_rfl (sum_le_sum fun _ _ => miss_increase ..)

end MathFind.Full
end
end

section
 
noncomputable section
namespace MathFind.Full
open Real Finset
open scoped Classical

def Eligible (k : ℕ) (b : Step) : Prop := 64*2^k ≤ ht b

def Lit (b : Step) (s : List Step) : Prop := Fit (unitSize (ht b)) (lane (ht b)) s

def exception (k : ℕ) : List Step → ℝ
  | [] => 0
  | b::s => (if Eligible k b ∧ ¬Lit b s then (ht b : ℝ) else 0) + exception k s

theorem loss_increase (k l : ℕ) (b : Step) (s : List Step) :
    loss k l s ≤ loss k l (b::s) :=
  sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (scale_increase ..) (by positivity)

theorem Eligible.lower {k : ℕ} {b : Step} (h : Eligible k b) : 64 ≤ ht b :=
  (Nat.le_mul_of_pos_right _ (by positivity : 0 < (2:ℕ)^k)).trans h

theorem loss_failure {k l : ℕ} {s : List Step} {b : Step}
    (h : Eligible k b) (hl : band (ht b) ≤ l) (hf : ¬Lit b s) :
    (ht b : ℝ) + 128 * loss k l s ≤ 128 * loss k l (b::s) := by
  have hi := h.lower
  have hm := scale_failure (lane_bound hi).1 (bucket_ht hi) hf
  have hj : band (ht b) ∈ Icc k l := mem_Icc.mpr ⟨band_ge h,hl⟩
  have hp : ((unitSize (ht b) : ℕ) : ℝ) = 2^band (ht b) := by
    simp only [unitSize,Nat.cast_pow,Nat.cast_ofNat]
  have hq : (ht b:ℝ) ≤ 128*(unitSize (ht b):ℝ) := by
    exact_mod_cast (unitSize_bound hi).2.le
  let F (j : ℕ) := (2:ℝ)^j * scaleMiss (2^j) (b::s) - 2^j * scaleMiss (2^j) s
  have he : (unitSize (ht b):ℝ) ≤ ∑ j ∈ Icc k l, F j := by
    refine le_trans ?_ (single_le_sum (f:=F) (fun j _ => sub_nonneg.mpr
      (mul_le_mul_of_nonneg_left (scale_increase ..) (by positivity))) hj)
    unfold F
    rw [hp, ← mul_sub]
    apply le_mul_of_one_le_right (by positivity)
    exact le_sub_iff_add_le.mpr hm
  unfold F at he
  rw [sum_sub_distrib] at he
  unfold loss
  linarith only [he,hq]

theorem exception_le {k l : ℕ} {s : List Step}
    (hl : ∀ b ∈ s, band (ht b) ≤ l) :
    exception k s ≤ 128 * loss k l s := by
  induction s with
  | nil => simp [exception,loss,scaleMiss,missCost]
  | cons b s ih =>
    have hs := ih (fun b hb => hl b (List.mem_cons_of_mem _ hb))
    rw [exception]
    split
    next h =>
      exact (add_le_add le_rfl hs).trans (loss_failure h.1 (hl b (by simp)) h.2)
    next =>
      rw [zero_add]
      exact hs.trans (mul_le_mul_of_nonneg_left (loss_increase ..) (by norm_num))

theorem elapsed_ge {s : List Step} {b : Step} (h : b ∈ s) : b.t ≤ elapsed s := by
  induction s with
  | nil => simp at h
  | cons a s ih =>
    rw [elapsed]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · exact (ih h).trans (Nat.le_add_left ..)

theorem exception_bound (k : ℕ) (s : List Step) :
    exception k s ≤
      16640 * (1 + Nat.log 2 (elapsed s) : ℝ) + 33280 / (2:ℝ)^k * budget s := by
  let m := Nat.log 2 (elapsed s)
  have hm (b : Step) (hb : b ∈ s) : band (ht b) ≤ band m :=
    band_mono (Nat.log_mono_right (elapsed_ge hb))
  by_cases h : k ≤ band m
  · have he := (exception_le (k:=k) hm).trans
      (mul_le_mul_of_nonneg_left (loss_bound h s) (by norm_num))
    have ht : (2:ℝ)^band m ≤ m+1 := by
      have hy : (2:ℕ)^band m ≤ m+1 := (Nat.pow_log_le_add_one 2 (m/64)).trans (by omega)
      exact_mod_cast hy
    rw [pow_succ] at he
    change _ ≤ 16640 * (1+(m:ℝ)) + _ / _ * _
    simp only [div_eq_mul_inv] at he ⊢
    linarith only [he,ht]
  · have he := exception_le (k:=k) hm
    rw [loss, Icc_eq_empty_of_lt (lt_of_not_ge h),sum_empty,mul_zero] at he
    exact he.trans (by have := budget_nonneg s; positivity)

theorem branch_bound {d k : ℕ} {x : ℝ} {p i : ℕ} (hp : 0 < p) (hpk : 2^k ≤ p)
    (hd : d ≤ 2^(2^k)) (S : Finset Step)
    (h : ∀ b ∈ S, regular b ∧ unitSize (ht b) = p ∧ lane (ht b) = i ∧ Eligible k b ∧
      ∃ y s z, Motion d x b y ∧ Tape d y s z ∧ Lit b s) :
    S.card ≤ 2^(18*p) := by
  refine choices_bound (x:=x) (i:=i) hp (hd.trans (pow_le_pow_right₀ (by decide) hpk)) S ?_
  intro b hb
  obtain ⟨hr,rfl,rfl,he,y,s,z,hy,hs,hf⟩ := h b hb
  exact ⟨y,hy,hr,bucket_ht he.lower,s,z,hs,hf⟩

end MathFind.Full
end
end
