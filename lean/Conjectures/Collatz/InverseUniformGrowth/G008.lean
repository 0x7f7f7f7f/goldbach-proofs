import Conjectures.Collatz.InverseUniformGrowth.G006
import Conjectures.Collatz.InverseUniformGrowth.G067
section
 
noncomputable section
namespace MathFind.Collision
open Ternary Ternary.ModBlock Real Finset

def front (p l : Block) (a : ℕ) : Ring3 p.r := ↑(2^l.t * a)

def turn (p q w : Block) (a : ℕ) : Equiv.Perm (Ring3 q.r) :=
  let u : (Ring3 q.r)ˣ := ZMod.unitOfCoprime (2^w.t) (Nat.Coprime.pow _ _ (by decide))
  (Units.mulLeft u).trans (Equiv.addLeft ↑(2^(join q w).t * a / 3^p.r))

theorem front_digit (p l : Block) (a b : ℕ) :
    low p.r ((digits p l (a,b) : ℕ) : Ring3 (join p l).r) = front p l a := by
  rw [low,ZMod.val_natCast,front,ZMod.natCast_eq_natCast_iff]
  simp only [join_r,pow_add,Nat.ModEq,Nat.mod_mul_right_mod,digits,Nat.add_mul_mod_self_left]

theorem middle_digit (p q w : Block) (a b c : ℕ) :
    block p.r q.r (digits p (join q w) (a,digits q w (b,c)) :
      Ring3 (join p (join q w)).r) = turn p q w a (b : Ring3 q.r) := by
  unfold turn
  simp only [Equiv.trans_apply,show ∀ x y : Ring3 q.r, Equiv.addLeft x y = x+y from fun _ _ => rfl,Units.mulLeft_apply,
    ZMod.coe_unitOfCoprime,← Nat.cast_mul,← Nat.cast_add]
  rw [block,ZMod.val_natCast,ZMod.natCast_eq_natCast_iff]
  simp only [join_r, pow_add (3:ℕ), Nat.ModEq, Nat.mod_mul_right_div_self,Nat.mod_mul_right_mod]
  simp only [digits,Nat.add_mul_div_left _ _ (by positivity : 0 < (3:ℕ)^p.r)]
  rw [← add_assoc,Nat.add_mul_mod_self_left]

def prior (p l : Block) (s : Ring3 p.r) :=
  p.alphabet.filter fun a => front p l a = s

theorem low_mass (p l : Block) (s : Ring3 p.r) :
    push (low p.r) (law (join p l)) s = ((prior p l s).card : ℝ) / size p := by
  rw [law,proj,freq_push,freq,join_sum]
  change _ / size (join p l) = _
  simp only [Function.comp_apply,front_digit,sum_const,nsmul_eq_mul,← mul_sum,sum_boole,
    join_size]
  unfold prior
  have hp := size_pos p
  have hl := size_pos l
  change size l * _ / _ = _
  field_simp

theorem joint_mass (p q w : Block) (s : Ring3 p.r) (x : Ring3 q.r) :
    push (pair (low p.r) (block p.r q.r)) (law (join p (join q w))) (s,x) =
    (∑ a ∈ prior p (join q w) s, law q ((turn p q w a).symm x)) / size p := by
  rw [law,proj,freq_push,freq,join_sum]
  have he (a : ℕ) :
      (∑ u ∈ (join q w).alphabet,
        if (pair (low p.r) (block p.r q.r) ∘
          (fun z : ℕ => (z:Ring3 (join p (join q w)).r))) (digits p (join q w) (a,u)) = (s,x)
        then (1:ℝ) else 0) =
      (if front p (join q w) a = s then law q ((turn p q w a).symm x) else 0) *
        (size q * size w) := by
    rw [join_sum]
    simp only [Function.comp_apply,pair,front_digit,middle_digit,Prod.mk.injEq,
      ← Equiv.eq_symm_apply]
    by_cases hh : front p (join q w) a = s
    · simp only [hh,true_and,ite_true,sum_const,nsmul_eq_mul,← mul_sum]
      rw [law,proj,freq]
      have hq := size_pos q
      change size w * _ = _ / size q * _
      field_simp
    · simp [hh]
  simp_rw [he]
  rw [← sum_mul,← sum_filter]
  change _ / size (join p (join q w)) = _
  rw [join_size,join_size]
  unfold prior
  have hp := size_pos p
  have hq := size_pos q
  have hw := size_pos w
  field_simp

theorem conditional_formula (p q w : Block) (s : Ring3 p.r) (x : Ring3 q.r) :
    cond (law (join p (join q w))) (low p.r) (block p.r q.r) s x =
      (∑ a ∈ prior p (join q w) s, law q ((turn p q w a).symm x)) /
        ((prior p (join q w) s).card : ℝ) := by
  rw [Ternary.cond,joint_mass,low_mass,div_div_div_cancel_right₀ (size_pos p).ne']

theorem conditional_atCost (p q w : Block) {C : ℝ} (hc : energy q ≤ C) :
    AtCost (law (join p (join q w))) p.r q.r C := by
  intro s hs
  have hp : (prior p (join q w) s).Nonempty := by
    rw [low_mass] at hs
    exact card_pos.mp (Nat.cast_pos.mp ((div_pos_iff_of_pos_right (size_pos p)).mp hs))
  let E := fun a => (turn p q w a).symm
  have he : cond (law (join p (join q w))) (low p.r) (block p.r q.r) s =
      fun x => ∑ e, freq (prior p (join q w) s) E e * law q (e x) := by
    funext x
    rw [conditional_formula,freq_eval _ E (fun e => law q (e x))]
  have ht := mixture_of_permutations (valid q) (by norm_num : (1:ℝ)<2)
    (freq_law hp E) id
  rw [he]
  refine le_trans ?_ hc
  change _ + _ ≤ full q.r + log (moment 2 (law q))
  have hl := (valid _).cond (low p.r) (block p.r q.r) hs
  rw [he] at hl
  exact add_le_add le_rfl (log_le_log (moment_pos hl 2) ht)

end MathFind.Collision
end
end

section
 
noncomputable section
namespace MathFind.Collision
open Ternary Ternary.ModBlock Real Finset

theorem energy_nonneg (p : Block) : 0 ≤ energy p := by
  have he := sum_mul_sq_le_sq_mul_sq univ (law p) (fun _ => (1:ℝ))
  simp only [mul_one,(valid p).total,one_pow,sum_const,card_univ,nsmul_eq_mul,
    ZMod.card,Nat.cast_pow,Nat.cast_ofNat] at he
  have hu : (1:ℝ) ≤ moment 2 (law p) * 3^p.r := by
    rw [moment_sq]
    simpa only [← pow_two] using he
  have hh := log_nonneg hu
  rw [log_mul (moment_pos (valid p) 2).ne' (by positivity),log_pow,add_comm] at hh
  exact hh

theorem fibre_bound {S : Finset ℕ} {M L : ℕ}
    (h : ∀ x ∈ S, x ≤ M) (g : ∀ x ∈ S, ∀ y ∈ S, x ≡ y [MOD L]) :
    (S.card : ℝ) ≤ 1 + (M:ℝ) / L := by
  have he : S.card ≤ M/L+1 := by
    rw [← card_range (M/L+1)]
    apply card_le_card_of_injOn (fun x : ℕ => x / L)
    · exact fun x hx => mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (h x hx)))
    · intro x hx y hy hxy
      change x/L = y/L at hxy
      have hg : x % L = y % L := g x hx y hy
      have hy' := Nat.mod_add_div y L
      rw [← hg,← hxy,Nat.mod_add_div] at hy'
      exact hy'
  have hm : (S.card : ℝ) ≤ ((M/L:ℕ):ℝ)+1 := by exact_mod_cast he
  exact hm.trans (by linarith only [Nat.cast_div_le (α:=ℝ) (m:=M) (n:=L)])

variable {M : ℕ} {p q : Block}

theorem atom_cap (h : ∀ x ∈ p.alphabet, x ≤ M) (x : Ring3 p.r) :
    law p x ≤ (1+(M:ℝ)/3^p.r)/size p := by
  rw [law,proj,freq_card]
  apply div_le_div_of_nonneg_right _ (size_pos p).le
  have hh : ∀ i ∈ p.alphabet.filter (fun i : ℕ => (i:Ring3 p.r)=x), i ≤ M :=
    fun _ hi => h _ (mem_filter.mp hi).1
  have hc := fibre_bound (L:=3^p.r) hh (fun i hi j hj =>
    (ZMod.natCast_eq_natCast_iff _ _ _).mp
      ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm))
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using hc

theorem moment_cap (h : ∀ x ∈ p.alphabet, x ≤ M) :
    moment 2 (law p) ≤ (1+(M:ℝ)/3^p.r)/size p := by
  rw [moment_sq]
  refine le_trans (sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left
    (atom_cap h x) ((valid p).nonneg x))) ?_
  rw [← sum_mul,(valid p).total,one_mul]

def selected (p q : Block) (y : Ring3 q.r) (a b : ℕ) : Prop :=
  (a:Ring3 p.r) = b ∧ shift p q (a,b) = y

open scoped Classical in
theorem selected_count (h : ∀ x ∈ p.alphabet, x ≤ M) (y : Ring3 q.r) (b : ℕ) :
    (∑ a ∈ p.alphabet, if selected p q y a b then (1:ℝ) else 0) ≤
    1+(M:ℝ)/3^(p.r+q.r) := by
  rw [sum_boole]
  let F := p.alphabet.filter (fun a => selected p q y a b)
  have hh : ∀ i ∈ F, i ≤ M := fun _ hi => h _ (mem_filter.mp hi).1
  have hg : ∀ i ∈ F, ∀ j ∈ F, i ≡ j [MOD 3^(p.r+q.r)] := by
    intro i hi j hj
    have h₁ : selected p q y i b := (mem_filter.mp hi).2
    have h₂ : selected p q y j b := (mem_filter.mp hj).2
    exact shift_injective h₁.1 h₂.1 (h₁.2.trans h₂.2.symm)
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using fibre_bound hh hg

theorem noise_cap (h : ∀ x ∈ p.alphabet, x ≤ M) (y : Ring3 q.r) :
    noise p q y ≤ size p * (1+(M:ℝ)/3^(p.r+q.r))/pairs p := by
  classical
  rw [noise,freq]
  apply div_le_div_of_nonneg_right _ (pairs_pos p).le
  rw [diag,sum_filter,sum_product,sum_comm]
  have he (a b : ℕ) :
      (if (a:Ring3 p.r)=b then if shift p q (a,b) = y then (1:ℝ) else 0 else 0) =
      if selected p q y a b then 1 else 0 := by
    by_cases hh : (a:Ring3 p.r) = b <;> simp [selected,hh]
  simp_rw [he]
  refine le_trans (sum_le_sum fun b _ => selected_count h y b) ?_
  rw [sum_const,nsmul_eq_mul]
  exact le_rfl

end MathFind.Collision
end
end

section
 
noncomputable section
namespace MathFind.Collision
open Ternary Ternary.ModBlock Real Finset

def SmallRow (B : ℕ) (p : Block) : Prop :=
  p.t ≤ B ∧ ∀ x ∈ p.alphabet, x ≤ 2^(2*B)

def LongRow (B : ℕ) (p : Block) : Prop :=
  p.t ≤ 8*p.r ∧ 2*p.r ≤ p.t ∧ 2^p.t ≤ 2^B*p.alphabet.card ∧
    ∀ x ∈ p.alphabet, x ≤ 2^p.t

structure Row (B : ℕ) (p : Block) : Prop where
  pos : 0 < p.t
  range : p.r ≤ p.t
  form : SmallRow B p ∨ LongRow B p

def Good (B : ℕ) (s : List Block) : Prop := ∀ p ∈ s, Row B p

def sumR (f : Block → ℝ) (s : List Block) := (s.map f).sum
def shortfall (p : Block) := max (full p.r - log (size p)) 0
def weight (p : Block) := 1 + log (1+(p.t:ℝ))
def target (τ δ : ℝ) (p : Block) := shortfall p + τ*weight p + δ
def ceiling (B : ℕ) := (B:ℝ)*log 3 + ((B:ℝ)+1)*log 2
def cut (m : ℕ) (p : Block) := full (min m p.r)

variable {B : ℕ} {p : Block} {s u : List Block} {f g : Block → ℝ}

@[simp] theorem sumR_nil (f : Block → ℝ) : sumR f [] = 0 := rfl
@[simp] theorem sumR_cons (f : Block → ℝ) (p : Block) (s : List Block) :
    sumR f (p::s) = f p + sumR f s := rfl
@[simp] theorem sumR_append (f : Block → ℝ) (s u : List Block) :
    sumR f (s++u) = sumR f s + sumR f u := by simp [sumR]

theorem sumR_nonneg (h : ∀ a, 0 ≤ f a) (s : List Block) : 0 ≤ sumR f s := by
  induction s with
  | nil => exact le_rfl
  | cons p s ih => exact add_nonneg (h p) ih

theorem sumR_le (s : List Block) (h : ∀ p, f p ≤ g p) : sumR f s ≤ sumR g s := by
  induction s with
  | nil => exact le_rfl
  | cons p s ih => exact add_le_add (h p) ih

theorem Good.cons (h : Good B (p::s)) : Row B p ∧ Good B s := by
  simpa only [Good,List.forall_mem_cons] using h

@[simp] theorem good_append : Good B (s++u) ↔ Good B s ∧ Good B u := by
  simp only [Good,List.mem_append]
  grind

theorem Good.nil (B : ℕ) : Good B [] := by simp [Good]

theorem shortfall_nonneg (p : Block) : 0 ≤ shortfall p := le_max_right _ _

theorem weight_one (p : Block) : 1 ≤ weight p :=
  le_add_of_nonneg_right (log_nonneg (by simp))

theorem weight_nonneg (p : Block) : 0 ≤ weight p := zero_le_one.trans (weight_one p)

theorem weight_len (s : List Block) : (s.length:ℝ) ≤ sumR weight s := by
  induction s with
  | nil => simp
  | cons p s ih =>
    rw [sumR_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith only [ih,weight_one p]

theorem target_eq (τ δ : ℝ) (s : List Block) :
    sumR (target τ δ) s = sumR shortfall s + τ*sumR weight s + δ*s.length := by
  induction s with
  | nil => simp
  | cons p s ih =>
    rw [sumR_cons,sumR_cons,sumR_cons,ih,List.length_cons,Nat.cast_add,Nat.cast_one,target]
    ring

theorem shortfall_bound (s : List Block) :
    full (pack s).r - log (size (pack s)) ≤ sumR shortfall s := by
  induction s with
  | nil => simp [pack,blank,size]
  | cons p s ih =>
    rw [pack,join_r,full_add,join_size,log_mul (size_pos _).ne' (size_pos _).ne',sumR_cons]
    linarith only [ih,show full p.r - log (size p) ≤ shortfall p from le_max_left _ _]

theorem target_nonneg {τ δ : ℝ} (hτ : 0 ≤ τ) (hδ : 0 ≤ δ) (p : Block) :
    0 ≤ target τ δ p := add_nonneg
  (add_nonneg (shortfall_nonneg p) (mul_nonneg hτ (weight_nonneg p))) hδ

theorem ceiling_nonneg (B : ℕ) : 0 ≤ ceiling B := by
  exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (log_prime_pos 3).le)
    (mul_nonneg (by positivity) (log_prime_pos 2).le)

theorem Row.height (h : Row B p) : ∀ x ∈ p.alphabet, x ≤ 2^(p.t + 2*B) := by
  intro x hx
  rcases h.form with hs | hl
  · exact (hs.2 x hx).trans (pow_le_pow_right₀ (by decide) (by omega))
  · exact (hl.2.2.2 x hx).trans (pow_le_pow_right₀ (by decide) (by omega))

theorem Row.scale (h : Row B p) :
    2*p.r ≤ p.t+2*B ∧ p.t ≤ 8*p.r+B ∧ 2^p.t ≤ 2^B*p.alphabet.card := by
  have hr := h.range
  rcases h.form with hs | hl
  · have ht := hs.1
    refine ⟨by omega,by omega,?_⟩
    exact (pow_le_pow_right₀ (by decide) ht).trans
      (Nat.le_mul_of_pos_right _ (card_pos.mpr p.inhabited))
  · exact ⟨hl.2.1.trans (Nat.le_add_right ..),hl.1.trans (Nat.le_add_right ..),hl.2.2.1⟩

theorem Good.scale (h : Good B s) :
    2*(pack s).r ≤ (pack s).t+2*B*s.length ∧
    (pack s).t ≤ 8*(pack s).r+B*s.length ∧
    2^(pack s).t ≤ 2^(B*s.length)*(pack s).alphabet.card := by
  induction s with
  | nil => simp [pack,blank]
  | cons p s ih =>
    obtain ⟨hp,hs⟩ := h.cons
    obtain ⟨ht,hr,hc⟩ := ih hs
    obtain ⟨hat,har,hac⟩ := hp.scale
    simp only [pack,join_t,join_r,join_card,List.length_cons,Nat.mul_add,Nat.mul_one]
    refine ⟨by omega,by omega,?_⟩
    rw [pow_add,pow_add]
    exact (Nat.mul_le_mul hac hc).trans_eq (by ring)

theorem Good.height (h : Good B s) :
    ∀ x ∈ (pack s).alphabet, x ≤ 2^((pack s).t + (2*B+1)*s.length) := by
  induction s with
  | nil => simp [pack,blank]
  | cons p s ih =>
    obtain ⟨hp,hs⟩ := h.cons
    intro x hx
    rw [pack,join_mem] at hx
    obtain ⟨a,ha,b,hb,rfl⟩ := hx
    have h₁ := Nat.mul_le_mul_left (2^(pack s).t) (hp.height _ ha)
    have h₂ := Nat.mul_le_mul (show 3^p.r ≤ 2^(p.t+2*B) from by
      refine le_trans ?_ (pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) hp.scale.1)
      rw [pow_mul]; exact Nat.pow_le_pow_left (by decide) _)
      (ih hs _ hb)
    let N := p.t+(pack s).t+(2*B+1)*s.length+2*B
    have he : (pack (p::s)).t+(2*B+1)*(p::s).length = N+1 := by
      rw [pack,join_t,List.length_cons]
      unfold N
      ring
    rw [he,pow_succ,mul_two]
    refine Nat.add_le_add (h₁.trans ?_) (h₂.trans ?_)
    · rw [← pow_add]
      apply pow_le_pow_right₀ (by decide)
      unfold N
      omega
    · rw [← pow_add]
      exact le_of_eq (congrArg ((2:ℕ)^·) (by unfold N; ring))

end MathFind.Collision
end
end

section
 
noncomputable section
namespace MathFind.Collision
open Ternary Ternary.ModBlock Real Finset

def tower (B : ℕ) (s : List Block) := (pack s).t + (2*B+1)*s.length

def strength (B : ℕ) (s : List Block) (q : Block) :=
  energy (pack s) + log (size (pack s)) - full (pack s).r -
  log (1+2^(tower B s)/(3:ℝ)^((pack s).r+q.r))

def net (B : ℕ) := (3*(B:ℝ)+1)*log 2

variable {B : ℕ} {p : Block} {s : List Block}

theorem Row.energy_le (h : Row B p) : energy p ≤ ceiling B := by
  rcases h.form with hs | hl
  · refine (energy_le_full p).trans ((full_mono (h.range.trans hs.1)).trans ?_)
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) (log_prime_pos 2).le)
  have h₁ := moment_cap hl.2.2.2
  push_cast at h₁
  have h₂ : (3:ℝ)^p.r ≤ 2^p.t := by
    refine le_trans ?_ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hl.2.1)
    rw [pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have h₃ : (2:ℝ)^p.t ≤ 2^B * size p := by
    unfold size
    exact_mod_cast hl.2.2.1
  have h₄ : (3:ℝ)^p.r * moment 2 (law p) ≤ 2^(B+1) := by
    refine (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans ?_
    have hp := size_pos p
    rw [pow_succ,← mul_div_assoc,div_le_iff₀ hp,mul_add,mul_div_cancel₀ _ (by positivity)]
    linarith only [h₂,h₃]
  have h₅ := log_le_log (mul_pos (by positivity) (moment_pos (valid p) 2)) h₄
  rw [log_mul (by positivity) (moment_pos (valid p) 2).ne',log_pow,log_pow] at h₅
  push_cast at h₅
  exact h₅.trans (le_add_of_nonneg_left (full_nonneg B))

theorem Good.energy_le (h : Good B s) : energy (pack s) ≤ ceiling B * s.length := by
  induction s with
  | nil => simp [pack]
  | cons p s ih =>
    have hp := h.cons
    rw [pack,List.length_cons,Nat.cast_add,Nat.cast_one,mul_add,mul_one,add_comm _ (ceiling B)]
    exact (energy_join_le ..).trans (add_le_add hp.1.energy_le (ih hp.2))

theorem Good.noise_le (h : Good B s) (q : Block) (y : Ring3 q.r) :
    noise (pack s) q y ≤ exp (-strength B s q) := by
  have hc := noise_cap h.height y
  push_cast at hc
  refine hc.trans ?_
  have hs := size_pos (pack s)
  have hp := pairs_pos (pack s)
  rw [← log_le_iff_le_exp (by positivity),log_div (by positivity) hp.ne',
    log_mul hs.ne' (by positivity),strength,energy_eq,tower]
  exact le_of_eq (by ring)

theorem Good.log_size (h : Good B s) :
    (pack s).t * log (2:ℝ) ≤ (B:ℝ)*s.length*log 2 + log (size (pack s)) := by
  have hg : (2:ℝ)^(pack s).t ≤ 2^(B*s.length)*size (pack s) := by
    unfold size
    exact_mod_cast h.scale.2.2
  have hh := log_le_log (by positivity) hg
  rw [log_pow,log_mul (by positivity) (size_pos _).ne',log_pow,Nat.cast_mul] at hh
  exact hh

theorem three_four {r k : ℕ} (h : 4*k ≤ r) : (3:ℝ)^(r+k) ≤ 2^(2*r) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [show 4*k+j+k=5*k+j by omega,show 2*(4*k+j)=8*k+2*j by omega,pow_add,pow_add,
    pow_mul,pow_mul,pow_mul]
  exact mul_le_mul (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
    (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity) (by positivity)

theorem Good.thin (h : Good B s) (q : Block) (hr : 4*q.r ≤ (pack s).r) :
    full q.r - strength B s q ≤ net B*s.length + log 2 := by
  let r := (pack s).r
  let L := (3:ℝ)^(r+q.r)
  let M := (2:ℝ)^tower B s
  have hh : 2*r ≤ tower B s := by
    unfold tower r
    exact h.scale.1.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)
  have he : L ≤ M := (three_four hr).trans (pow_le_pow_right₀ (by norm_num) hh)
  have hl : 0 < L := by unfold L; positivity
  have hm : 0 < M := by unfold M; positivity
  have hx : log (1+M/L) ≤ log 2 + (tower B s:ℝ)*log 2 - full r - full q.r := by
    have h₁ : 1 ≤ M/L := (one_le_div hl).mpr he
    have h₂ := log_le_log (show 0 < 1+M/L by positivity)
      (show 1+M/L ≤ 2*(M/L) by linarith only [h₁])
    rw [log_mul (by norm_num) (by positivity),log_div hm.ne' hl.ne'] at h₂
    unfold L M at h₂ ⊢
    rw [log_pow,log_pow,Nat.cast_add] at h₂
    unfold full
    linarith only [h₂]
  unfold M L r tower full at hx
  push_cast at hx
  unfold strength net tower full
  linarith only [hx,h.log_size,energy_nonneg (pack s)]

theorem strong (B : ℕ) (s : List Block) (q : Block)
    (hr : (tower B s:ℝ) * log 2 ≤ full q.r) :
    energy (pack s) - sumR shortfall s - log 2 ≤ strength B s q := by
  have h₁ : (2:ℝ)^(tower B s) ≤ 3^q.r := by
    rw [← log_le_log_iff (by positivity) (by positivity),log_pow,log_pow]
    exact hr
  have h₂ : (2:ℝ)^tower B s / 3^((pack s).r+q.r) ≤ 1 :=
    (div_le_one (by positivity)).mpr
      (h₁.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_add_left ..)))
  have h₃ := log_le_log
    (show 0 < 1 + (2:ℝ)^tower B s / 3^((pack s).r+q.r) by positivity)
    (show 1 + (2:ℝ)^tower B s / 3^((pack s).r+q.r) ≤ 2 by linarith only [h₂])
  unfold strength
  linarith only [h₃,shortfall_bound s]

end MathFind.Collision
end
end

section
 
noncomputable section
namespace MathFind.Collision
open Ternary Ternary.ModBlock Real Finset

abbrev Rows := List Block
def slice (s : Rows) (i l : ℕ) := (s.drop i).take l
def steps (f : Block → ℝ) (s : Rows) (i : ℕ) := sumR f (s.take i)
def clock (s : Rows) (i : ℕ) := (pack (s.take i)).r
def exposed (m : ℕ) (s : Rows) (i : ℕ) := min m (span (clock s) i 1)
def height (m : ℕ) := full m + 1

variable {B m i l : ℕ} {s : Rows} {f : Block → ℝ} {τ δ : ℝ}

theorem height_pos (m : ℕ) : 0 < height m := by
  exact add_pos_of_nonneg_of_pos (full_nonneg _) one_pos

theorem slice_len (h : i+l ≤ s.length) : (slice s i l).length = l := by
  rw [slice,List.length_take,List.length_drop,min_eq_left (by omega)]

theorem slice_decomp (s : Rows) (i l : ℕ) :
    s.take i ++ (slice s i l ++ s.drop (i+l)) = s := by
  rw [← List.append_assoc, slice,← List.take_add,List.take_append_drop]

theorem Good.slice (h : Good B s) (i l : ℕ) : Good B (Collision.slice s i l) := by
  have he := h
  rw [← slice_decomp s i l,good_append,good_append] at he
  exact he.2.1

theorem step_diff (f : Block → ℝ) (s : Rows) (i l : ℕ) :
    diff (steps f s) i l = sumR f (slice s i l) := by
  simp only [diff,steps,List.take_add,sumR_append,slice,add_sub_cancel_left]

@[simp] theorem steps_zero (f : Block → ℝ) (s : Rows) : steps f s 0 = 0 := by simp [steps]
@[simp] theorem steps_end (f : Block → ℝ) (s : Rows) :
    steps f s s.length = sumR f s := by simp [steps]

theorem steps_mono (hf : ∀ a, 0 ≤ f a) (s : Rows) : Monotone (steps f s) := by
  intro i j hij
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hij
  exact sub_nonneg.mp ((sumR_nonneg hf _).trans_eq (step_diff f s i l).symm)

theorem clock_mono (s : Rows) : Monotone (clock s) := by
  intro i j hij
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hij
  simp only [clock,List.take_add,pack_append,join_r]
  exact Nat.le_add_right ..

theorem span_eq (s : Rows) (i l : ℕ) :
    span (clock s) i l = (pack (slice s i l)).r := by
  simp only [span,clock,List.take_add,slice,pack_append,join_r,Nat.add_sub_cancel_left]

theorem step_cost (s : Rows) (i l : ℕ) {C : ℝ} (hc : energy (pack (slice s i l)) ≤ C) :
    AtCost (law (pack s)) (clock s i) (span (clock s) i l) C := by
  have he : pack s = join (pack (s.take i)) (join (pack (slice s i l))
      (pack (s.drop (i+l)))) := by
    rw [← pack_append,← pack_append,slice_decomp]
  rw [he,clock,span_eq]
  exact conditional_atCost _ _ _ hc

theorem Good.profile (h : Good B s) (m : ℕ) (hτ : 0 ≤ τ) (hδ : 0 ≤ δ) :
    Profile (law (pack s)) s.length (clock s) (exposed m s) (steps (target τ δ) s)
      (steps weight s) (steps (cut m) s) (ceiling B) (Collision.height m) := by
  refine ⟨valid _,clock_mono _,rfl,by simp [clock],steps_zero ..,
    steps_mono (target_nonneg hτ hδ) _,steps_zero ..,steps_mono weight_nonneg _,
    steps_zero ..,?_,?_⟩
  · intro i hi
    have hh : Collision.slice s i 1 = [s[i]] := by rw [Collision.slice,List.drop_eq_getElem_cons hi,List.take_succ_cons,List.take_zero]
    refine ⟨min_le_right ..,?_,add_le_add (full_mono (min_le_left ..)) le_rfl⟩
    rw [exposed,span_eq,step_diff,hh,pack_singleton,sumR_cons,sumR_nil,add_zero,cut]
  · intro i t ht
    apply step_cost
    simpa only [slice_len ht] using (h.slice i t).energy_le

theorem Good.r_le (h : Good B s) : (pack s).r ≤ (pack s).t := by
  induction s with
  | nil => exact le_rfl
  | cons b s ih => exact Nat.add_le_add h.cons.1.range (ih h.cons.2)

theorem log_time (s : Rows) : log (1 + ((pack s).t:ℝ)) ≤ sumR weight s := by
  induction s with
  | nil => simp [pack,blank]
  | cons b s ih =>
    rw [pack,join_t,Nat.cast_add,sumR_cons,weight]
    have he : 1 + ((b.t:ℝ)+(pack s).t) ≤ (1+(b.t:ℝ))*(1+((pack s).t:ℝ)) := by
      linarith only [show 0 ≤ (b.t:ℝ)*(pack s).t by positivity]
    have ht := log_le_log (by positivity) he
    rw [log_mul (by positivity) (by positivity)] at ht
    linarith only [ht,ih]

end MathFind.Collision
end
end

section
 
noncomputable section
namespace MathFind.Collision
open Ternary Ternary.ModBlock Real Finset

def F (s : Rows) := energy (pack s)

def Pace (B : ℕ) (a : Block → ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ s, Good B s →
    F s ≤ sumR a s + η * s.length + C

def regime (B m : ℕ) (a : Block → ℝ) (α D : ℝ) : Prop :=
  ∀ s t, Good B s → Good B t →
    sumR (cut m) t ≤ full (pack t).r - strength B s (pack t) +
      α*(t.length + sumR weight t) +
      D*(1 + 2*(F s + F t - F (s++t)) + max (sumR a t - F t) 0)

variable {B m l K : ℕ} {τ δ α η γ C : ℝ} {s t : Rows}

@[simp] theorem F_nil : F [] = 0 := by simp [F,pack]
theorem F_nonneg (s : Rows) : 0 ≤ F s := energy_nonneg _
theorem F_append (s t : Rows) : F (s++t) ≤ F s + F t := by
  rw [F,pack_append]
  exact energy_join_le _ _

theorem long_window (M C γ α δ : ℝ) (hγ : 0 < γ) (hα : 0 < α)
    (hδ : γ*M < δ) :
    ∃ l : ℕ, 0 < l ∧ M+γ*l*M ≤ δ*l ∧ C ≤ γ*l*(α/4) := by
  obtain ⟨l,hl⟩ := exists_nat_gt (max 0 (max (M/(δ-γ*M)) (C/(γ*(α/4)))))
  have h₀ := (le_max_left _ _).trans_lt hl
  have h₁ := (le_max_left _ _).trans ((le_max_right _ _).trans hl.le)
  have h₂ := (le_max_right _ _).trans ((le_max_right _ _).trans hl.le)
  exact ⟨l,Nat.cast_pos.mp h₀,by linarith only [(div_le_iff₀ (by linarith only [hδ])).mp h₁],
    by linarith only [(div_le_iff₀ (by positivity)).mp h₂]⟩

theorem width_control (M : ℝ) (l : ℕ) (hα : 0 < α) :
    ∃ K : ℕ, ∀ (s : Rows), Good B s → K < (pack s).r →
      l*M ≤ α*sumR weight s := by
  obtain ⟨K,hK⟩ := exists_nat_gt (exp (l*M/α))
  refine ⟨K,?_⟩
  intro s hs hr
  have he : exp (l*M/α) ≤ 1 + ((pack s).t:ℝ) := hK.le.trans
    ((Nat.cast_le.mpr (hr.le.trans hs.r_le)).trans (by simp))
  rw [mul_comm α,← div_le_iff₀ hα]
  exact ((le_log_iff_exp_le (by positivity)).mpr he).trans (log_time s)

theorem common_price (hτ : 0 ≤ τ) (hδ : 0 < δ) (hα : 0 < α)
    (hP : Pace B (target τ δ)) (m : ℕ) :
    ∃ (l K : ℕ) (γ : ℝ), 0 < γ ∧ ∀ s, Good B s →
      Pricing (law (pack s)) s.length l K (clock s) (steps (target τ δ) s)
        (steps weight s) (height m) α γ := by
  let γ := δ / 2 / height m
  have hM := height_pos m
  have hg : 0 < γ := by unfold γ; positivity
  have hgm : γ*height m < δ := by
    unfold γ
    rw [div_mul_cancel₀ _ hM.ne']
    exact half_lt_self hδ
  obtain ⟨C,_,hc⟩ := hP (γ*(α/4)) (by positivity)
  obtain ⟨l,hl,hm,hc'⟩ := long_window _ C _ _ _ hg hα hgm
  obtain ⟨K,hK⟩ := width_control (B:=B) (height m) l hα
  refine ⟨l,K,γ,hg,?_⟩
  intro s hs
  refine ⟨hl,?_,?_,?_⟩
  · intro i hi
    rw [step_diff,target_eq,slice_len hi]
    exact hm.trans (le_add_of_nonneg_left
      (add_nonneg (sumR_nonneg shortfall_nonneg _)
      (mul_nonneg hτ (sumR_nonneg weight_nonneg _))))
  · intro i hi
    apply step_cost
    rw [step_diff]
    have hh := hc _ (hs.slice i l)
    rw [slice_len hi] at hh
    unfold F at hh
    linarith only [hh,hc']
  · intro i hi hu
    rw [span_eq] at hu
    rw [step_diff]
    exact hK _ (hs.slice i l) hu

theorem uniform_noise (hτ : 0 ≤ τ) (hδ : 0 < δ) (hα : 0 < α)
    (hP : Pace B (target τ δ)) (m : ℕ) :
    ∃ D, 0 < D ∧ regime B m (target τ δ) α D := by
  obtain ⟨l,K,γ,hγ,hg⟩ := common_price hτ hδ hα hP m
  obtain ⟨T,hT,hr⟩ := uniform_rigid K (half_pos hα)
  have hM := height_pos m
  have hB := ceiling_nonneg B
  have he := excessRate_pos hB hM hγ hT l
  refine ⟨_,he,?_⟩
  intro s t hs ht
  have hh := (ht.profile m hτ hδ.le).noise (hg _ ht)
    hα hγ hT hM hB hr (noise_law _ _) (hs.noise_le (pack t))
  simp only [steps_end] at hh
  apply hh.trans
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ he.le
  have hl := energy_gain (pack s) (pack t)
  rw [← pack_append] at hl
  exact add_le_add (add_le_add le_rfl hl) le_rfl

end MathFind.Collision
end
end

section
 
noncomputable section
namespace MathFind.Collision
open Real

def slack (a : Block → ℝ) (η K : ℝ) (s : Rows) :=
  sumR a s + η*s.length + K - F s

def Covers (B : ℕ) (a : Block → ℝ) (η K : ℝ) : Prop :=
  ∀ s, Good B s → 0 ≤ slack a η K s

structure LimitCase (B : ℕ) (τ δ : ℝ) (s : ℕ → Rows) : Prop where
  tax : 0 < τ
  gain : 0 < δ
  pace : Pace B (target τ δ)
  length : ∀ n, (s n).length = n
  good : ∀ n, Good B (s n)
  large : ∀ n, sumR (target τ δ) (s n) ≤ F (s n) + 1

def rowsR (s : Rows) := (pack s).r
def rowsT (s : Rows) := (pack s).t

@[simp] theorem rowsR_nil : rowsR [] = 0 := rfl
@[simp] theorem rowsT_nil : rowsT [] = 0 := rfl
@[simp] theorem rowsR_cons (p : Block) (s : Rows) : rowsR (p::s) = p.r + rowsR s := rfl
@[simp] theorem rowsT_cons (p : Block) (s : Rows) : rowsT (p::s) = p.t + rowsT s := rfl
@[simp] theorem rowsR_append (s t : Rows) : rowsR (s++t) = rowsR s + rowsR t := by simp [rowsR]
@[simp] theorem rowsT_append (s t : Rows) : rowsT (s++t) = rowsT s + rowsT t := by simp [rowsT]

variable {B m : ℕ} {a : Block → ℝ} {η K α D τ δ : ℝ} {s t u v : Rows}

theorem Pace.covers (h : Pace B a) (hη : 0 < η) :
    ∃ K : ℝ, 0 ≤ K ∧ Covers B a η K := by
  obtain ⟨K,hK,hk⟩ := h η hη
  exact ⟨K,hK,fun s hs => sub_nonneg.mpr (hk s hs)⟩

theorem slack_add (a : Block → ℝ) (η K : ℝ) (s t : Rows) :
    slack a η K s + slack a η K t + (F s + F t - F (s++t)) =
    slack a η K (s++t) + K := by
  simp only [slack,sumR_append,List.length_append,Nat.cast_add]
  ring

theorem slack_le (a : Block → ℝ) (η K : ℝ) (s t : Rows) :
    slack a η K s + slack a η K t ≤ slack a η K (s++t) + K := by
  linarith only [slack_add a η K s t,F_append s t]

theorem Covers.front (h : Covers B a η K) (ht : Good B t) (s : Rows) :
    slack a η K s ≤ slack a η K (s++t) + K := by
  linarith only [h t ht,slack_le a η K s t]

theorem Covers.back (h : Covers B a η K) (hs : Good B s) (t : Rows) :
    slack a η K t ≤ slack a η K (s++t) + K := by
  linarith only [h s hs,slack_le a η K s t]

theorem Covers.middle (h : Covers B a η K) (hs : Good B s) (hu : Good B u) (t : Rows) :
    slack a η K t ≤ slack a η K (s++t++u) + 2*K := by
  linarith only [h.front hu (s++t),h.back hs t]

theorem Covers.join_loss (h : Covers B a η K) (hs : Good B s) (ht : Good B t) :
    F s + F t - F (s++t) ≤ slack a η K (s++t) + K := by
  linarith only [h s hs,h t ht,slack_add a η K s t]

theorem departure (hη : 0 ≤ η) (hK : 0 ≤ K) (s : Rows) (a : Block → ℝ) :
    sumR a s - F s ≤ slack a η K s := by
  unfold slack
  linarith only [hK,mul_nonneg hη (Nat.cast_nonneg s.length)]

theorem Covers.estimate (h : Covers B a η K) (hη : 0 ≤ η) (hK : 0 ≤ K)
    (hr : regime B m a α D) (hD : 0 ≤ D) (hs : Good B s) (ht : Good B t) :
    sumR (cut m) t ≤ full (pack t).r - strength B s (pack t) +
      α*(t.length + sumR weight t) +
      D * (1 + 3*(slack a η K (s++t) + K)) := by
  refine (hr s t hs ht).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hD))
  have hx := (max_le (departure hη hK t a) (h _ ht)).trans (h.back hs t)
  linarith only [h.join_loss hs ht,hx]

theorem cut_le (m : ℕ) (s : Rows) : sumR (cut m) s ≤ full (rowsR s) := by
  induction s with
  | nil => simp
  | cons p s ih =>
    rw [sumR_cons,rowsR_cons,full_add]
    exact add_le_add (full_mono (min_le_right ..)) ih

theorem cut_mono {m M : ℕ} (hm : m ≤ M) (s : Rows) :
    sumR (cut m) s ≤ sumR (cut M) s :=
  sumR_le s (fun _ => full_mono (min_le_min hm le_rfl))

theorem cut_complete {M : ℕ} (h : sumR (cut M) s < full M) :
    sumR (cut M) s = full (rowsR s) := by
  induction s with
  | nil => simp
  | cons p s ih =>
    rw [sumR_cons,cut] at h
    have hu := sumR_nonneg (fun b => full_nonneg (min M b.r)) s
    change 0 ≤ sumR (cut M) s at hu
    have hk : p.r < M := by
      by_contra! hh
      rw [min_eq_left hh] at h
      linarith only [h,hu]
    rw [sumR_cons,rowsR_cons,full_add,cut,min_eq_right hk.le,
      ih (by linarith only [h,full_nonneg (min M p.r)])]

theorem LimitCase.global {s : ℕ → Rows} (h : LimitCase B τ δ s)
    (η K : ℝ) (n : ℕ) : slack (target τ δ) η K (s n) ≤ 1+η*n+K := by
  rw [slack,h.length]
  linarith only [h.large n]

end MathFind.Collision
end
end

section
 
noncomputable section
namespace MathFind.Collision
open Ternary Real

inductive Chunk (R : ℕ) : Rows → Prop where
  | short {s : Rows} : rowsR s < R → Chunk R s
  | last {s : Rows} (b : Block) : rowsR s < R → Chunk R (s ++ [b])

inductive Packet (R : ℕ) : ℕ → Rows → Prop where
  | nil : Packet R 0 []
  | cons {k : ℕ} {s t : Rows} : Chunk R s → Packet R k t → Packet R (k+1) (s++t)

variable {R k m : ℕ} {s t : Rows}

theorem first_crossing (s : Rows) {R : ℕ} (hR : 0 < R) (h : R ≤ rowsR s) :
    ∃ t b u, s=t++[b]++u ∧ rowsR t < R ∧ R ≤ rowsR (t++[b]) := by
  induction s generalizing R with
  | nil => simp only [rowsR_nil] at h; omega
  | cons a s ih =>
    by_cases ha : R ≤ a.r
    · exact ⟨[],a,s,rfl,hR,by simpa using ha⟩
    rw [rowsR_cons] at h
    obtain ⟨t,b,u,rfl,ht,hb⟩ :=
      ih (R:=R-a.r) (by omega) (by omega)
    exact ⟨a::t,b,u,rfl,by rw [rowsR_cons]; omega,
      by rw [List.cons_append,rowsR_cons]; omega⟩

theorem packet_take (hR : 0 < R) (k : ℕ) (s : Rows) :
    ∃ t u, s=t++u ∧ Packet R k t ∧ (u=[] ∨ k*R ≤ rowsR t) := by
  induction k generalizing s with
  | zero => exact ⟨[],s,rfl,.nil,Or.inr (by simp)⟩
  | succ k ih =>
    by_cases h : R ≤ rowsR s
    · obtain ⟨t,b,u,rfl,ht,hb⟩ := first_crossing s hR h
      obtain ⟨v,z,rfl,hv,hz⟩ := ih u
      refine ⟨t++[b]++v,z,(List.append_assoc ..).symm,
        .cons (.last b ht) hv,hz.imp_right ?_⟩
      intro hz
      rw [rowsR_append,Nat.succ_mul]
      omega
    · obtain ⟨t,u,he,ht,_⟩ := ih []
      obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp he.symm
      exact ⟨s++[],[],by simp,.cons (.short (lt_of_not_ge h)) ht,Or.inl rfl⟩

theorem Chunk.bound (h : Chunk R s) (m : ℕ) :
    sumR (cut m) s ≤ full R + full m := by
  cases h with
  | short hs => exact (cut_le _ _).trans ((full_mono hs.le).trans
      (le_add_of_nonneg_right (full_nonneg _)))
  | @last t b hs =>
    rw [sumR_append,sumR_cons,sumR_nil,add_zero]
    exact add_le_add ((cut_le _ _).trans (full_mono hs.le)) (full_mono (min_le_left ..))

theorem Packet.bound (h : Packet R k s) (m : ℕ) :
    sumR (cut m) s ≤ k*(full R + full m) := by
  induction h with
  | nil => simp
  | cons hc _ ih =>
    rw [sumR_append,Nat.cast_succ,add_mul,one_mul,add_comm (_ * _)]
    exact add_le_add (hc.bound m) ih



 
def rowRate (B : ℕ) := net B + 2

def fixed (m : ℕ) (D K : ℝ) := log 2 + full m + D*(1+6*K)

variable {B : ℕ} {a : Block → ℝ} {η K D : ℝ}

theorem net_nonneg (B : ℕ) : 0 ≤ net B :=
  mul_nonneg (by positivity) (log_prime_pos 2).le

theorem fixed_nonneg (m : ℕ) (hD : 0 ≤ D) (hK : 0 ≤ K) : 0 ≤ fixed m D K := by
  exact add_nonneg (add_nonneg (log_prime_pos 2).le (full_nonneg _))
    (mul_nonneg hD (by positivity))

theorem rowRate_pos (B : ℕ) : 0 < rowRate B := by
  unfold rowRate
  linarith only [net_nonneg B]

theorem Covers.chunk (hc : Covers B a η K) (hη : 0 ≤ η) (hK : 0 ≤ K)
    (hr : regime B m a 1 D) (hD : 0 ≤ D)
    (hs : Good B s) (ht : Good B t)
    (hR : 4*R ≤ rowsR s) (h : Chunk R t) :
    sumR (cut m) t ≤ rowRate B * sumR weight (s++t) +
      3*D*slack a η K (s++t) + fixed m D K := by
  have H (u v : Rows) (hu : rowsR u < R) (hg : Good B (u++v))
      (hv : sumR (cut m) v ≤ full m) :
      sumR (cut m) (u++v) ≤ rowRate B * sumR weight (s++(u++v)) +
         3*D*slack a η K (s++(u++v)) + fixed m D K := by
    obtain ⟨hu',hv'⟩ := good_append.mp hg
    have he := hc.estimate hη hK hr hD hs hu'
    have hh := hs.thin (pack u) (show 4*rowsR u ≤ rowsR s by omega)
    have h₁ := mul_le_mul_of_nonneg_left (weight_len s) (net_nonneg B)
    have h₂ := mul_le_mul_of_nonneg_left (hc.front hv' (s++u)) hD
    rw [List.append_assoc] at h₂
    rw [sumR_append,sumR_append,sumR_append]
    unfold rowRate fixed
    have hn := sumR_nonneg weight_nonneg v
    have hn' := sumR_nonneg weight_nonneg u
    linarith only [he,hh,h₁,h₂,hv,weight_len u,hn,
      mul_nonneg (net_nonneg B) hn,mul_nonneg (net_nonneg B) hn',
      sumR_nonneg weight_nonneg s]
  cases h with
  | short hu =>
    simpa using H _ [] hu (by simpa using ht) (by simpa using full_nonneg m)
  | last b hu =>
    exact H _ [b] hu ht (by rw [sumR_cons,sumR_nil,add_zero]; exact full_mono (min_le_left ..))

end MathFind.Collision
end
end

section
 
noncomputable section
namespace MathFind.Collision
open Ternary Real

def single (B : ℕ) := 4 * rowRate B + 1

def perPacket (m : ℕ) (D K : ℝ) := 4 * fixed m D K + 24 * D * K

variable {B m R k : ℕ} {a : Block → ℝ} {η K D : ℝ} {s t : Rows}

theorem single_pos (B : ℕ) : 0 < single B := by
  have := rowRate_pos B
  unfold single
  positivity

theorem perPacket_nonneg (m : ℕ) (hD : 0 ≤ D) (hK : 0 ≤ K) : 0 ≤ perPacket m D K := by
  have := fixed_nonneg m hD hK
  unfold perPacket
  positivity

theorem Covers.packet (hc : Covers B a η K) (hη : 0 ≤ η) (hK : 0 ≤ K)
    (hr : regime B m a 1 D) (hD : 0 ≤ D)
    (hs : Good B s) (ht : Good B t)
    (hR : 4*R ≤ rowsR s) (h : Packet R k t) :
    sumR (cut m) t ≤ k*(rowRate B * sumR weight (s++t) +
      3*D*slack a η K (s++t) + fixed m D K + 3*D*K) := by
  induction h generalizing s with
  | nil => simp
  | @cons k t u h _ ih =>
    obtain ⟨ht,hu⟩ := good_append.mp ht
    have he := ih (s:=s++t) (good_append.mpr ⟨hs,ht⟩) hu
      (by rw [rowsR_append]; omega)
    have hh := hc.chunk hη hK hr hD hs ht hR h
    rw [List.append_assoc] at he
    rw [sumR_append,Nat.cast_succ,add_mul,one_mul,add_comm (_ * _)]
    refine add_le_add (hh.trans ?_) he
    rw [← List.append_assoc,sumR_append weight (s++t)]
    linarith only [mul_nonneg (rowRate_pos B).le (sumR_nonneg weight_nonneg u),
      mul_le_mul_of_nonneg_left (hc.front hu (s++t)) hD]

theorem Covers.four (hc : Covers B a η K) (hη : 0 ≤ η) (hK : 0 ≤ K)
    (hr : regime B m a 1 D) (hD : 0 ≤ D)
    (hs : Good B s) (ht : Good B t)
    (hR : 4*R ≤ rowsR s) (h : Packet R 4 t) :
    sumR (cut m) t ≤ 4 * rowRate B * (sumR weight s + sumR weight t) +
      12*D*slack a η K (s++t) + 4*fixed m D K + 12*D*K := by
  have he := hc.packet hη hK hr hD hs ht hR h
  rw [sumR_append] at he
  push_cast at he
  linarith only [he]

theorem Covers.chain {s t : Rows} (hc : Covers B a η K) (hη : 0 ≤ η) (hK : 0 ≤ K)
    (hr : regime B m a 1 D) (hD : 0 ≤ D)
    (hR : 0 < R) (hpay : perPacket m D K ≤ log (1+(R:ℝ)))
    (hs : Good B s) (ht : Good B t) (hx : 4*R ≤ rowsR s) :
    sumR (cut m) t ≤ single B * (sumR weight s + 2*sumR weight t) +
      12*D*(slack a η K (s++t) + slack a η K t) + perPacket m D K := by
  obtain ⟨u,v,rfl,hp,hv⟩ := packet_take hR 4 t
  obtain ⟨hu,hv'⟩ := good_append.mp ht
  have hh := hc.four hη hK hr hD hs hu hx hp
  have hsw := sumR_nonneg weight_nonneg s
  have huw := sumR_nonneg weight_nonneg u
  rcases hv with rfl | hv
  · rw [List.append_nil]
    unfold single perPacket
    linarith only [hh,hsw,huw,mul_nonneg hD (hc u hu),mul_nonneg hD hK,
      mul_nonneg (rowRate_pos B).le huw]
  have hu₀ : 0 < u.length := by
    by_contra! he
    have he' : u = [] := List.length_eq_zero_iff.mp (by omega)
    rw [he',rowsR_nil] at hv
    omega
  have hvec : v.length < (u++v).length := by rw [List.length_append]; omega
  have hi := Covers.chain hc hη hK hr hD hR hpay hu hv' hv
  have hw : perPacket m D K ≤ sumR weight u := by
    refine hpay.trans (le_trans (log_le_log (by positivity) ?_) (log_time u))
    exact add_le_add le_rfl (Nat.cast_le.mpr ((show R ≤ rowsR u by omega).trans hu.r_le))
  have hl := mul_le_mul_of_nonneg_left (slack_le a η K (s++u) v) hD
  rw [List.append_assoc] at hl
  rw [sumR_append,sumR_append]
  unfold single perPacket at hi hw ⊢
  linarith only [hi,hw,hl,hh,hsw,huw]
termination_by t.length
decreasing_by simp_all only [List.length_append]

theorem Covers.total_cut (hc : Covers B a η K) (hη : 0 ≤ η) (hK : 0 ≤ K)
    (hr : regime B m a 1 D) (hD : 0 ≤ D)
    (hR : 0 < R) (hpay : perPacket m D K ≤ log (1+(R:ℝ)))
    (hs : Good B s) :
    sumR (cut m) s ≤ 2 * single B * sumR weight s + 24*D*slack a η K s +
      (perPacket m D K + 12*D*K + 4*(full R + full m)) := by
  obtain ⟨u,v,rfl,hp,hv⟩ := packet_take hR 4 s
  obtain ⟨hu,hv'⟩ := good_append.mp hs
  have hh := hp.bound m
  push_cast at hh
  have hw := mul_nonneg (single_pos B).le (sumR_nonneg weight_nonneg u)
  rcases hv with rfl | hv
  · rw [List.append_nil]
    linarith only [hh,hw,mul_nonneg hD (hc u hu),mul_nonneg hD hK,perPacket_nonneg m hD hK]
  have hi := hc.chain hη hK hr hD hR hpay hu hv' hv
  rw [sumR_append,sumR_append]
  linarith only [hh,hw,hi,mul_le_mul_of_nonneg_left (hc.back hu v) hD]

end MathFind.Collision
end
end

section
 
noncomputable section
namespace MathFind.Collision
open Ternary Real Filter

def wRate (B : ℕ) (τ : ℝ) := (ceiling B + 1) / τ
def cRate (B : ℕ) (τ : ℝ) := 2 * single B * wRate B τ + 2

theorem wRate_pos (B : ℕ) {τ : ℝ} (hτ : 0 < τ) : 0 < wRate B τ :=
  div_pos (add_pos_of_nonneg_of_pos (ceiling_nonneg B) one_pos) hτ

theorem cRate_pos (B : ℕ) {τ : ℝ} (hτ : 0 < τ) : 0 < cRate B τ := by
  have := single_pos B
  have := wRate_pos B hτ
  unfold cRate
  positivity

theorem large_linear (C : ℝ) {u : ℝ} (hu : 0 < u) :
    ∀ᶠ n : ℕ in atTop, C ≤ u*n := by
  obtain ⟨N,hN⟩ := exists_nat_gt (C/u)
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [mul_comm,← div_le_iff₀ hu]
  exact hN.le.trans (Nat.cast_le.mpr hn)

theorem log_large (C : ℝ) : ∃ N : ℕ, 0 < N ∧ C ≤ log (1+(N:ℝ)) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (exp C)
  exact ⟨N,Nat.cast_pos.mp ((exp_pos _).trans hN),
    (le_log_iff_exp_le (by positivity)).mpr (hN.le.trans (by simp))⟩

variable {B : ℕ} {τ δ : ℝ} {s : ℕ → Rows}

theorem LimitCase.weight_bound (h : LimitCase B τ δ s) :
    ∀ᶠ n in atTop, sumR weight (s n) ≤ wRate B τ * n := by
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hl := h.large n
  have hu := (h.good n).energy_le
  rw [target_eq,h.length] at hl
  rw [h.length] at hu
  rw [wRate,div_mul_eq_mul_div,le_div_iff₀ h.tax]
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  change F (s n) ≤ _ at hu
  linarith only [hn',hu,hl,sumR_nonneg shortfall_nonneg (s n),
    mul_nonneg h.gain.le (Nat.cast_nonneg n)]

theorem LimitCase.truncated (h : LimitCase B τ δ s) (m : ℕ) :
    ∀ᶠ n in atTop, sumR (cut m) (s n) ≤ cRate B τ * n := by
  obtain ⟨D,hD,hr⟩ := uniform_noise h.tax.le h.gain zero_lt_one h.pace m
  let η := 1/(24*D)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨K,hK,hc⟩ := h.pace.covers hη
  obtain ⟨R,hR,hpay⟩ := log_large (perPacket m D K)
  let C := perPacket m D K + 12*D*K + 4*(full R + full m)
  have ht := large_linear (24*D*(1+K)+C) (u:=1) one_pos
  filter_upwards [ht,h.weight_bound] with n hn hw
  have hh := hc.total_cut hη.le hK hr hD.le hR hpay (h.good n)
  have hg := mul_le_mul_of_nonneg_left (h.global η K n) (by positivity : 0 ≤ 24*D)
  have hs := mul_le_mul_of_nonneg_left hw (by have := single_pos B; positivity :
    0 ≤ 2*single B)
  have he : 24*D*η*n = (n:ℝ) := by
    unfold η
    field_simp
  unfold C at hn
  unfold cRate
  linarith only [hh,hg,hs,he,hn]

end MathFind.Collision
end
end

section
 
noncomputable section
namespace MathFind.Collision
open Ternary Real Finset

theorem logThree : 0 < log 3 := log_pos (by norm_num)
theorem logTwo : 0 < log 2 := log_pos (by norm_num)

theorem find_time {J L : ℕ} (hj : 0 < J) (s : Rows) (hl : J*L ≤ s.length)
    (U : ℝ) (hu : (rowsT s : ℝ) ≤ J*U) :
    ∃ a p t : Rows, s=a++p++t ∧ p.length=L ∧ (rowsT p:ℝ) ≤ U ∧
      s.length ≤ J*L+t.length := by
  induction J generalizing s with
  | zero => omega
  | succ J ih =>
    rw [Nat.succ_mul] at hl
    let p := s.take L
    let u := s.drop L
    have he : s = p++u := (List.take_append_drop ..).symm
    have hp : p.length = L := by unfold p; rw [List.length_take,min_eq_left (by omega)]
    have hs : s.length = L + u.length := by rw [he,List.length_append,hp]
    rw [he,rowsT_append,Nat.cast_add,Nat.cast_succ] at hu
    by_cases h : (rowsT p:ℝ) ≤ U
    · exact ⟨[],p,u,he,hp,h,by rw [Nat.succ_mul]; omega⟩
    have hv : 0 < J := by
      by_contra! hz
      have he' : J = 0 := Nat.eq_zero_of_le_zero hz
      rw [he',Nat.cast_zero] at hu
      linarith only [h,hu,Nat.cast_nonneg (α:=ℝ) (rowsT u)]
    obtain ⟨a,q,t,hu',hq,ht,hr⟩ := ih hv u (by omega) (by linarith only [hu,h])
    exact ⟨p++a,q,t,by rw [he,hu']; simp,hq,ht,by rw [Nat.succ_mul]; omega⟩

def timeRate (B : ℕ) (A : ℝ) := 8*(A / log 3) + B

theorem time_bound {B : ℕ} {A : ℝ} {s : Rows} (hs : Good B s)
    (hc : full (rowsR s) ≤ A * s.length) :
    (rowsT s:ℝ) ≤ timeRate B A * s.length := by
  have hr : (rowsT s:ℝ) ≤ 8*(rowsR s:ℝ)+B*(s.length:ℝ) := by exact_mod_cast hs.scale.2.1
  have hl : (rowsR s:ℝ) ≤ A / log 3 * s.length := by
    rw [div_mul_eq_mul_div,le_div_iff₀ logThree]
    exact hc
  unfold timeRate
  linarith only [hr,hl]

def bigJ (B J : ℕ) (A δ : ℝ) :=
  (2*timeRate B A + (2*B+1))*log 2 ≤ δ*J-δ

theorem choose_bigJ (B : ℕ) (A : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ J : ℕ, 0 < J ∧ bigJ B J A δ := by
  obtain ⟨J,hj,h⟩ := ((Filter.eventually_gt_atTop 0).and (large_linear
    ((2*timeRate B A + (2*B+1))*log 2 + δ) hδ)).exists
  exact ⟨J,hj,by unfold bigJ; linarith only [h]⟩

theorem small_prefix {B J L : ℕ} {A δ : ℝ} {s : Rows}
    (hj : 0 < J) (hb : bigJ B J A δ)
    (hs : Good B s) (hl : s.length = 2*J*L)
    (hc : full (rowsR s) ≤ A*s.length) :
    ∃ a p t : Rows, s=a++p++t ∧ p.length=L ∧ J*L ≤ t.length ∧
      (tower B p:ℝ)*log 2 ≤ δ*J*L - δ*L := by
  have he : s.length = J*L + J*L := by rw [hl]; ring
  have hm := time_bound hs hc
  rw [hl] at hm
  push_cast at hm
  obtain ⟨a,p,t,hs',hp,ht,hi⟩ := find_time hj s (by omega : J*L ≤ s.length)
    (2*timeRate B A*L) (by linarith only [hm])
  refine ⟨a,p,t,hs',hp,by omega,?_⟩
  unfold tower
  rw [hp]
  push_cast
  unfold bigJ at hb
  change ((rowsT p:ℝ) + _)*log 2 ≤ _
  linarith only [mul_le_mul_of_nonneg_right ht logTwo.le,
    mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg L)]

end MathFind.Collision
end
end

section
 
noncomputable section
namespace MathFind.Collision
open Ternary Real Finset

variable {B J L m : ℕ} {A τ δ α D K η κ d : ℝ} {s : Rows}

def tail (m : ℕ) (s : Rows) := full (rowsR s) - sumR (cut m) s
theorem tail_nonneg (m : ℕ) (s : Rows) : 0 ≤ tail m s := sub_nonneg.mpr (cut_le m s)
@[simp] theorem tail_append (m : ℕ) (s t : Rows) :
    tail m (s++t) = tail m s + tail m t := by
  simp only [tail,rowsR_append,full_add,sumR_append]
  ring

theorem target_gain (hτ : 0 ≤ τ) (δ : ℝ) (s : Rows) :
    sumR shortfall s + δ*s.length ≤ sumR (target τ δ) s := by
  rw [target_eq]
  exact add_le_add (le_add_of_nonneg_right (mul_nonneg hτ (sumR_nonneg weight_nonneg _))) le_rfl

theorem local_lower (hτ : 0 ≤ τ) (hη : 0 ≤ η) (hK : 0 ≤ K) (δ : ℝ) (s : Rows) :
    sumR shortfall s + δ*s.length - slack (target τ δ) η K s ≤ F s := by
  linarith only [target_gain hτ δ s,departure hη hK s (target τ δ)]


 
structure Control (J : ℕ) (A δ α D κ d : ℝ) : Prop where
  jpos : 0 < J
  gain : 0 < δ
  price : 0 < α
  coeff : 0 < D
  tail : 0 < κ
  error : 0 < d
  ratio : 32*κ*J = δ
  pay : 2*α*A = κ
  tiny : 16*d*(D+1) = κ

theorem Control.error_pay (h : Control J A δ α D κ d) : d ≤ κ ∧ 10*D*d ≤ κ := by
  constructor <;> linarith only [h.tiny,h.error,mul_pos h.error h.coeff]

theorem Control.no_clean (h : Control J A δ α D κ d)
    (hL : 0 < L) (hb : bigJ B J A δ)
    (hτ : 0 ≤ τ) (hc : Covers B (target τ δ) η K) (hη : 0 ≤ η) (hK : 0 ≤ K)
    (hr : regime B m (target τ δ) α D)
    (hfix : 1+K+log 2 ≤ d*(2*J*L))
    (hs : Good B s) (hl : s.length = 2*J*L)
    (hu : full (rowsR s) ≤ A*s.length) (hw : sumR weight s ≤ A*s.length)
    (hsl : slack (target τ δ) η K s ≤ d*s.length)
    (hta : Collision.tail m s ≤ κ*s.length) : False := by
  let Z := (s.length:ℝ)
  let a := target τ δ
  have hz : 0 < Z := by unfold Z; rw [hl]; have := h.jpos; positivity
  have hd := mul_pos h.error hz
  have hk := mul_pos h.tail hz
  have hrel : δ*L = 16*(κ*Z) := by
    unfold Z
    rw [hl]
    push_cast
    linarith only [congrArg (fun v : ℝ => v*L) h.ratio]
  have hbudget : 1+K+log 2 ≤ d*Z := by unfold Z; rw [hl]; push_cast; exact hfix
  have hbK : K ≤ d*Z := by linarith only [hbudget,logTwo]
  have hdt : d*Z ≤ κ*Z := mul_le_mul_of_nonneg_right h.error_pay.1 hz.le
  obtain ⟨u,p,t,he,hp,ht,hgrid⟩ := small_prefix h.jpos hb hs hl hu
  have hh : Good B (u++(p++t)) := by simpa only [← List.append_assoc,← he]
  obtain ⟨hu',hpt⟩ := good_append.mp hh
  obtain ⟨hp',ht'⟩ := good_append.mp hpt
  have he' : u++(p++t) = s := by rw [← List.append_assoc,← he]
  have hsp : slack a η K (p++t) ≤ 2*(d*Z) := by
    have hu₀ := hc.back hu' (p++t)
    rw [he'] at hu₀
    unfold a
    linarith only [hu₀,hsl,hbK]
  have hsp₁ : slack a η K p ≤ 3*(d*Z) := by
    linarith only [hc.front ht' p,hsp,hbK]
  have hsp₂ : slack a η K t ≤ 3*(d*Z) := by
    linarith only [hc.back hp' t,hsp,hbK]
  have hlower : δ*J*L - δ*L ≤ full (pack t).r := by
    have ht₀ : (J:ℝ)*L ≤ t.length := by exact_mod_cast ht
    have h₁ := mul_le_mul_of_nonneg_left ht₀ h.gain.le
    have h₂ := local_lower hτ hη hK δ t
    have h₃ : F t ≤ full (pack t).r := energy_le_full _
    unfold a at hsp₂
    linarith only [h₁,h₂,h₃,hsp₂,hdt,hrel,hk,sumR_nonneg shortfall_nonneg t]
  have hprec := strong B p (pack t) (hgrid.trans hlower)
  have hsignal : 10*(κ*Z) ≤ strength B p (pack t) := by
    have hn := local_lower hτ hη hK δ p
    rw [hp] at hn
    change F p - _ - _ ≤ _ at hprec
    unfold a at hsp₁
    linarith only [hn,hprec,hbudget,hdt,hrel,hsp₁,hk,hK]
  have htail : full (pack t).r - sumR (cut m) t ≤ κ*Z := by
    rw [← he',tail_append,tail_append] at hta
    change Collision.tail m t ≤ _
    rw [he'] at hta
    linarith only [hta,tail_nonneg m u,tail_nonneg m p]
  have hsmall : α*(t.length+sumR weight t) ≤ κ*Z := by
    have hw' : sumR weight t ≤ A*Z := by
      rw [← he',sumR_append,sumR_append] at hw
      rw [he'] at hw
      linarith only [hw,sumR_nonneg weight_nonneg u,sumR_nonneg weight_nonneg p]
    have hw₁ := mul_le_mul_of_nonneg_left
      (add_le_add (le_trans (weight_len t) hw') hw') h.price.le
    linarith only [hw₁,congrArg (fun v : ℝ => v*Z) h.pay]
  have hcost : D*(1+3*(slack a η K (p++t)+K)) ≤ κ*Z := by
    have hh₁ : 1+3*(slack a η K (p++t)+K) ≤ 10*d*Z := by
      linarith only [hsp,hbK,hbudget,hK,logTwo]
    linarith only [mul_le_mul_of_nonneg_left hh₁ h.coeff.le,
      mul_le_mul_of_nonneg_right h.error_pay.2 hz.le]
  have hsum := hc.estimate hη hK hr h.coeff.le hp' ht'
  unfold a at hcost
  linarith only [hsum,hcost,hsmall,htail,hsignal,hk]

end MathFind.Collision
end
end

section
 
noncomputable section
namespace MathFind.Collision
open Ternary Real

variable {B m M J L Z : ℕ} {A τ δ α D K η κ d : ℝ} {s : Rows}

def deltaCut (m M : ℕ) (s : Rows) := sumR (cut M) s - sumR (cut m) s
@[simp] theorem deltaCut_append (m M : ℕ) (s t : Rows) :
    deltaCut m M (s++t) = deltaCut m M s + deltaCut m M t := by
  simp only [deltaCut,sumR_append]
  ring

def expense (m M : ℕ) (A κ d : ℝ) (a : Block → ℝ) (η K : ℝ) (s : Rows) :=
  (sumR weight s + sumR (cut M) s)/A + deltaCut m M s/κ + slack a η K s/d

theorem expense_add (m M : ℕ) (A κ : ℝ) (a : Block → ℝ) (η K : ℝ)
    (hd : 0 < d) (s t : Rows) :
    expense m M A κ d a η K s + expense m M A κ d a η K t ≤
      expense m M A κ d a η K (s++t) + K/d := by
  simp only [expense,sumR_append,deltaCut_append,add_div]
  linarith only [div_le_div_of_nonneg_right (slack_le a η K s t) hd.le,
    show (slack a η K s + slack a η K t)/d =
      slack a η K s/d + slack a η K t/d from add_div ..,
    show (slack a η K (s++t)+K)/d = slack a η K (s++t)/d + K/d from add_div ..]

theorem cut_nonneg (m : ℕ) (s : Rows) : 0 ≤ sumR (cut m) s :=
  sumR_nonneg (fun _ => full_nonneg _) s

theorem expense_nonneg {a : Block → ℝ} (h : Covers B a η K)
    (hm : m ≤ M) (hA : 0 < A) (hk : 0 < κ) (hd : 0 < d) (hs : Good B s) :
    0 ≤ expense m M A κ d a η K s := by
  exact add_nonneg (add_nonneg
    (div_nonneg (add_nonneg (sumR_nonneg weight_nonneg _) (cut_nonneg ..)) hA.le)
    (div_nonneg (sub_nonneg.mpr (cut_mono hm _)) hk.le)) (div_nonneg (h _ hs) hd.le)

theorem Control.expensive (h : Control J A δ α D κ d)
    (hA : 0 < A) (hL : 0 < L) (hb : bigJ B J A δ)
    (hτ : 0 ≤ τ) (hc : Covers B (target τ δ) η K) (hη : 0 ≤ η) (hK : 0 ≤ K)
    (hr : regime B m (target τ δ) α D)
    (hfix : 1+K+log 2 ≤ d*(2*J*L))
    (hs : Good B s) (hl : s.length = 2*J*L)
    (hm : m ≤ M) (hM : A*(2*J*L) < full M) :
    (s.length:ℝ) ≤ expense m M A κ d (target τ δ) η K s := by
  by_contra! hh
  unfold expense at hh
  have h₁ := div_nonneg (add_nonneg (sumR_nonneg weight_nonneg s) (cut_nonneg M s)) hA.le
  have h₂ : 0 ≤ deltaCut m M s / κ :=
    div_nonneg (sub_nonneg.mpr (cut_mono hm s)) h.tail.le
  have h₃ := div_nonneg (hc s hs) h.error.le
  have h₄ : sumR weight s + sumR (cut M) s ≤ A*s.length := by
    rw [mul_comm A,← div_le_iff₀ hA]
    linarith only [hh,h₂,h₃]
  have hw : sumR weight s ≤ A*s.length := by linarith only [h₄,cut_nonneg M s]
  have hu : sumR (cut M) s ≤ A*s.length := by linarith only [h₄,sumR_nonneg weight_nonneg s]
  have he : sumR (cut M) s = full (rowsR s) := by
    refine cut_complete (hu.trans_lt ?_)
    rw [hl]
    push_cast
    exact hM
  have hsl : slack (target τ δ) η K s ≤ d*s.length := by
    rw [mul_comm d,← div_le_iff₀ h.error]
    linarith only [hh,h₁,h₂]
  have hta : Collision.tail m s ≤ κ*s.length := by
    rw [mul_comm κ,← div_le_iff₀ h.tail,Collision.tail,← he]
    change deltaCut m M s / κ ≤ _
    linarith only [hh,h₁,h₃]
  rw [he] at hu
  exact h.no_clean hL hb hτ hc hη hK hr hfix hs hl hu hw hsl hta

theorem group_total {f : Rows → ℝ}
    (hZ : 0 < Z)
    (hn : ∀ s, Good B s → 0 ≤ f s)
    (hm : ∀ s t, f s + f t ≤ f (s++t) + (Z:ℝ)/2)
    (he : ∀ s, Good B s → s.length = Z → (Z:ℝ) ≤ f s)
    (s : Rows) (hs : Good B s) : (s.length:ℝ)/2 ≤ f s + (Z:ℝ)/2 := by
  by_cases ht : Z ≤ s.length
  · have hv : s.take Z ++ s.drop Z = s := List.take_append_drop Z s
    obtain ⟨hu,hw⟩ := good_append.mp (show Good B (s.take Z ++ s.drop Z) by rwa [hv])
    have hj := he _ hu (by rw [List.length_take,min_eq_left ht])
    have hi := group_total hZ hn hm he (s.drop Z) hw
    have hq := hm (s.take Z) (s.drop Z)
    rw [hv] at hq
    rw [List.length_drop,Nat.cast_sub ht] at hi
    linarith only [hi,hj,hq]
  · linarith only [hn _ hs,
      show (s.length:ℝ) ≤ Z from Nat.cast_le.mpr (le_of_not_ge ht)]
termination_by s.length
decreasing_by rw [List.length_drop]; omega

end MathFind.Collision
end
end

section
 
noncomputable section
namespace MathFind.Collision
open Ternary Real Filter

def averageCap (B : ℕ) (τ : ℝ) := 8*(wRate B τ+cRate B τ)

variable {B m M J L : ℕ} {τ δ α D K η κ d A : ℝ} {s : ℕ → Rows}

theorem Control.large_length (h : Control J A δ α D κ d) (K : ℝ) :
    ∃ L : ℕ, 0 < L ∧ 1+K+log 2 ≤ d*(2*J*L) ∧ K/d ≤ (2*(J:ℝ)*L)/2 := by
  have hd := h.error
  have hj := h.jpos
  obtain ⟨L,hL,h₁,h₂⟩ := ((eventually_gt_atTop 0).and
    ((large_linear (1+K+log 2) (by positivity : 0 < d*(2*(J:ℝ)))).and
    (large_linear (K/d) (by positivity : 0 < (J:ℝ))))).exists
  exact ⟨L,hL,by rwa [mul_assoc] at h₁,by linarith only [h₂]⟩

theorem choose_truncation (m : ℕ) (C : ℝ) :
    ∃ M ≥ m, C < full M := by
  obtain ⟨M,hm,hM⟩ := ((eventually_ge_atTop m).and (large_linear (C+1) logThree)).exists
  exact ⟨M,hm,by unfold full; linarith only [hM]⟩

theorem Control.total_expense (h : Control J A δ α D κ d)
    (hA : 0 < A) (hL : 0 < L) (hb : bigJ B J A δ)
    (hτ : 0 ≤ τ) (hc : Covers B (target τ δ) η K) (hη : 0 ≤ η) (hK : 0 ≤ K)
    (hr : regime B m (target τ δ) α D)
    (hfix : 1+K+log 2 ≤ d*(2*J*L)) (hK' : K/d ≤ (2*(J:ℝ)*L)/2)
    (hm : m ≤ M) (hM : A*(2*J*L) < full M) (s : Rows) (hs : Good B s) :
    (s.length:ℝ)/2 ≤ expense m M A κ d (target τ δ) η K s + (2*(J:ℝ)*L)/2 := by
  have hj := h.jpos
  have hz : 0 < 2*J*L := by positivity
  have ht := group_total (B:=B) (f:=expense m M A κ d (target τ δ) η K) hz
    (fun _ => expense_nonneg hc hm hA h.tail h.error)
    (fun x y => (expense_add _ _ _ _ _ _ _ h.error x y).trans
      (add_le_add le_rfl (by push_cast; exact hK')))
    (fun x hx he => he ▸ h.expensive hA hL hb hτ hc hη hK hr hfix hx he hm hM) s hs
  push_cast at ht
  exact ht

theorem LimitCase.average (h : LimitCase B τ δ s) (M : ℕ) :
    ∀ᶠ n in atTop, (sumR weight (s n) + sumR (cut M) (s n))/averageCap B τ ≤ (n:ℝ)/8 := by
  have hw := wRate_pos B h.tax
  have hu := cRate_pos B h.tax
  filter_upwards [h.weight_bound,h.truncated M] with n hn ht
  unfold averageCap
  rw [div_le_iff₀ (by positivity)]
  linarith only [hn,ht]

theorem LimitCase.slack_bound (h : LimitCase B τ δ s) (hd : 0 < d) (K : ℝ) :
    ∀ᶠ n in atTop, slack (target τ δ) (d/16) K (s n)/d ≤ (n:ℝ)/8 := by
  filter_upwards [large_linear (1+K) (by positivity : 0 < d/16)] with n hn
  rw [div_le_iff₀ hd]
  linarith only [h.global (d/16) K n,hn]

theorem LimitCase.truncated_gain (h : LimitCase B τ δ s)
    (hc : Control J (averageCap B τ) δ α D κ d)
    (hb : bigJ B J (averageCap B τ) δ)
    (hr : regime B m (target τ δ) α D) :
    ∃ M ≥ m, ∀ᶠ n in atTop, κ/8*n ≤ deltaCut m M (s n) := by
  have hd := hc.error
  have hη : 0 < d/16 := by positivity
  have hA : 0 < averageCap B τ := by
    unfold averageCap
    have := wRate_pos B h.tax
    have := cRate_pos B h.tax
    positivity
  obtain ⟨K,hK,hk⟩ := h.pace.covers hη
  obtain ⟨L,hL,h₁,h₂⟩ := hc.large_length K
  obtain ⟨M,hm,hM⟩ := choose_truncation m (averageCap B τ*(2*J*L))
  refine ⟨M,hm,?_⟩
  filter_upwards [h.average M,h.slack_bound hd K,
    large_linear (2*(J:ℝ)*L/2) (by norm_num : (0:ℝ) < 1/8)] with n hw hs hz
  have he := hc.total_expense hA hL hb h.tax.le hk hη.le hK hr h₁ h₂ hm hM (s n) (h.good n)
  rw [h.length,expense] at he
  have hu : (n:ℝ)/8 ≤ deltaCut m M (s n) / κ := by linarith only [hw,hs,hz,he]
  linarith only [(le_div_iff₀ hc.tail).mp hu]

end MathFind.Collision
end
end

section
 
noncomputable section
namespace MathFind.Collision
open Real Filter

variable {B : ℕ} {τ δ : ℝ} {s : ℕ → Rows}

theorem LimitCase.increments (h : LimitCase B τ δ s) :
    ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, ∃ M ≥ m, ∀ᶠ n in atTop, c*n ≤ deltaCut m M (s n) := by
  let A := averageCap B τ
  have hA : 0 < A := by
    unfold A averageCap
    have := wRate_pos B h.tax
    have := cRate_pos B h.tax
    positivity
  obtain ⟨J,hj,hb⟩ := choose_bigJ B A h.gain
  let κ := δ/(32*J)
  let α := κ/(2*A)
  have hd := h.gain
  have hk : 0 < κ := by unfold κ; positivity
  have ha : 0 < α := by unfold α; positivity
  refine ⟨κ/8,by positivity,?_⟩
  intro m
  obtain ⟨D,hD,hr⟩ := uniform_noise h.tax.le hd ha h.pace m
  let d := κ/(16*(D+1))
  have hc : Control J A δ α D κ d := by
    refine ⟨hj,hd,ha,hD,hk,by unfold d; positivity,?_,?_,?_⟩
    · unfold κ
      field_simp
    · unfold α
      field_simp
    · unfold d
      field_simp
  exact h.truncated_gain hc hb hr

theorem unbounded
    {c : ℝ} (hg : ∀ m : ℕ, ∃ M ≥ m, ∀ᶠ n in atTop, c*n ≤ deltaCut m M (s n))
    (j : ℕ) : ∃ m : ℕ, ∀ᶠ n in atTop, (j:ℝ)*c*n ≤ sumR (cut m) (s n) := by
  induction j with
  | zero => exact ⟨0,Eventually.of_forall (fun n => by simpa using cut_nonneg 0 (s n))⟩
  | succ j ih =>
    obtain ⟨m,hm⟩ := ih
    obtain ⟨M,_,hM⟩ := hg m
    refine ⟨M,?_⟩
    filter_upwards [hm,hM] with n hn ht
    rw [Nat.cast_succ]
    unfold deltaCut at ht
    linarith only [hn,ht]

theorem no_rate (h : LimitCase B τ δ s) : False := by
  obtain ⟨c,hc,hg⟩ := h.increments
  obtain ⟨j,hj⟩ := exists_nat_gt (cRate B τ / c)
  obtain ⟨m,hm⟩ := unbounded hg j
  obtain ⟨n,hn,h₁,h₂⟩ := ((eventually_gt_atTop 0).and (hm.and (h.truncated m))).exists
  have ht := mul_lt_mul_of_pos_right ((div_lt_iff₀ hc).mp hj)
    (Nat.cast_pos.mpr hn : 0 < (n:ℝ))
  exact (not_lt_of_ge (h₁.trans h₂)) ht

end MathFind.Collision
end
end

section
 
noncomputable section
namespace MathFind.Collision
open Real

def Rates (B : ℕ) (τ : ℝ) : Set ℝ :=
  {δ | ∃ C : ℝ, 0 ≤ C ∧ ∀ s, Good B s → F s ≤ sumR (target τ δ) s + C}

variable {B : ℕ} {τ δ ε η : ℝ}

theorem rates_nonempty (B : ℕ) (hτ : 0 ≤ τ) : (Rates B τ).Nonempty := by
  refine ⟨ceiling B,0,le_rfl,?_⟩
  intro s hs
  rw [target_eq,add_zero]
  exact hs.energy_le.trans (le_add_of_nonneg_left (add_nonneg
    (sumR_nonneg shortfall_nonneg _) (mul_nonneg hτ (sumR_nonneg weight_nonneg _))))

theorem pace_inf (hne : (Rates B τ).Nonempty) :
    Pace B (target τ (sInf (Rates B τ))) := by
  intro η hη
  obtain ⟨x,hx,hu⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right
    (sInf (Rates B τ)) hη)
  obtain ⟨C,hC,h⟩ := hx
  refine ⟨C,hC,?_⟩
  intro s hs
  have ht := h _ hs
  rw [target_eq] at ht ⊢
  linarith only [ht,mul_le_mul_of_nonneg_right hu.le (Nat.cast_nonneg s.length)]

theorem rate_shift (τ δ u : ℝ) (s : Rows) :
    sumR (target τ (δ-u)) s = sumR (target τ δ) s - u*s.length := by
  rw [target_eq,target_eq]
  ring

theorem strict_rate {n : ℕ} (hn : 0 < n) (hτ : 0 ≤ τ)
    (hδ : 0 < δ)
    (hh : ∀ s, Good B s → s.length=n → F s + 1 ≤ sumR (target τ δ) s) :
    δ - 1/n ∈ Rates B τ := by
  let C := ceiling B*n + 1
  have hB := ceiling_nonneg B
  have hc : 0 ≤ C := by unfold C; positivity
  suffices hs : ∀ s, Good B s → F s ≤ sumR (target τ (δ-1/n)) s + C from ⟨C,hc,hs⟩
  intro s
  induction s using (measure (List.length (α:=Block))).wf.induction with
  | _ s ih =>
    intro hs
    by_cases h : n ≤ s.length
    · let p := s.take n
      let u := s.drop n
      have he : p++u = s := List.take_append_drop ..
      obtain ⟨hp,hu⟩ := good_append.mp (show Good B (p++u) by rwa [he])
      have hp' : p.length = n := by rw [show p = s.take n from rfl,List.length_take,min_eq_left h]
      have hu' : u.length < s.length := by unfold u; rw [List.length_drop]; omega
      have hm := hh p hp hp'
      have hv := rate_shift τ δ (1/n) p
      rw [hp',div_mul_cancel₀ _ (by positivity)] at hv
      have hi := ih u hu' hu
      have hf := F_append p u
      rw [← he,sumR_append]
      linarith only [hi,hf,hm,hv]
    · have h₁ := (hs.energy_le).trans (mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (le_of_not_ge h)) hB)
      have hm : 1 / (n:ℝ)*s.length ≤ 1 := by
        rw [one_div,inv_mul_le_iff₀ (by positivity),mul_one]
        exact Nat.cast_le.mpr (le_of_not_ge h)
      change F s ≤ _ at h₁
      unfold C
      rw [rate_shift]
      linarith only [h₁,hm,sumR_nonneg (target_nonneg hτ hδ.le) s]

theorem near_inf (hb : BddBelow (Rates B τ)) (hτ : 0 ≤ τ)
    (hδ : 0 < sInf (Rates B τ)) (n : ℕ) :
    ∃ s, s.length = n ∧ Good B s ∧
      sumR (target τ (sInf (Rates B τ))) s ≤ F s + 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨[],rfl,Good.nil B,by simp⟩
  by_contra! hh
  have hr := strict_rate hn hτ hδ (fun s hs hl => (hh s hl hs).le)
  have hle := csInf_le hb hr
  exact (not_lt_of_ge hle) (sub_lt_self _ (by positivity))

theorem rates_small (B : ℕ) (hτ : 0 < τ) (hδ : 0 < δ) :
    ∃ x ∈ Rates B τ, x ≤ δ := by
  by_contra! hf
  have hb : δ ∈ lowerBounds (Rates B τ) := fun _ h => (hf _ h).le
  have hne := rates_nonempty B hτ.le
  have hh := hδ.trans_le (le_csInf hne hb)
  have hb' : BddBelow (Rates B τ) := ⟨δ,hb⟩
  choose s hl hg hm using near_inf hb' hτ.le hh
  exact no_rate ⟨hτ,hh,pace_inf hne,hl,hg,hm⟩

theorem collision_bound (B : ℕ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s, Good B s →
      energy (pack s) ≤ sumR shortfall s + ε*sumR weight s + C := by
  obtain ⟨x,⟨C,hC,h⟩,hx⟩ := rates_small B (half_pos hε) (half_pos hε)
  refine ⟨C,hC,?_⟩
  intro s hs
  have he := h s hs
  unfold F at he
  rw [target_eq] at he
  linarith only [he,mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg s.length),
    mul_le_mul_of_nonneg_left (weight_len s) hε.le]

end MathFind.Collision
end
end
