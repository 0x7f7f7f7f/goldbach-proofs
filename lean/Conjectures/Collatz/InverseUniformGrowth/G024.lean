import Conjectures.Collatz.InverseUniformGrowth.G008
import Conjectures.Collatz.InverseUniformGrowth.G023
section
 
noncomputable section
namespace MathFind.Raw
open MathFind.Bridge MathFind.Signed MathFind.Collision MathFind.Prefix Finset

def code : Word → ℕ
  | [] => 0
  | false::w => code w
  | true::w => 2^w.length + 3*code w

theorem cast_code (w : Word) : (code w:ℤ) = numerator w := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [numerator,code,ih]

theorem code_le (w : Word) : code w ≤ 2^(2*w.length) := by
  induction w with
  | nil => simp [code]
  | cons b w ih =>
    rw [List.length_cons,Nat.mul_add,pow_add]
    have hu : 2^w.length ≤ (2:ℕ)^(2*w.length) := pow_le_pow_right₀ (by decide) (by omega)
    cases b <;> simp only [code] <;> omega

theorem code_add (u v : Word) :
    code (u++v) = 2^v.length*code u + 3^ones u*code v := by
  induction u with
  | nil => simp [code,ones]
  | cons b u ih =>
    cases b <;> simp only [List.cons_append,code,ones,ih,List.length_append,pow_add]
    ring

theorem code_snoc (u : Word) (b : Bool) :
    code (u++[b]) = 2*code u + 3^ones u * bit b := by
  cases b <;> simp [code_add,bit,code]

theorem code_last (u : Word) (b : Bool) : code (u++[b]) ≡ bit b [MOD 2] := by
  have h : 3^ones u ≡ 1 [MOD 2] := by simpa using
    (show 3 ≡ 1 [MOD 2] by decide).pow (ones u)
  have he := (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right 2 (code u))).add
    (h.mul_right (bit b))
  simpa [code_snoc] using he

theorem code_recover {u v : Word} (hl : u.length = v.length) (ho : ones u = ones v)
    (he : code u ≡ code v [MOD 2^u.length]) : u = v := by
  induction u using List.reverseRecOn generalizing v with
  | nil => simpa using hl.symm
  | append_singleton u b ih =>
    cases v using List.reverseRecOn with
    | nil => simp at hl
    | append_singleton v c =>
      simp only [List.length_append,List.length_singleton] at hl he
      have ha := he.of_dvd (dvd_pow_self 2 (show u.length+1 ≠ 0 by omega))
      have hh := ((code_last u b).symm.trans ha).trans (code_last v c)
      have hbc : b = c := by
        cases b <;> cases c <;> simp [bit,Nat.ModEq] at hh ⊢
      subst c
      rw [ones_append,ones_append] at ho
      have hu := Nat.add_right_cancel ho
      rw [code_snoc,code_snoc,hu,pow_succ'] at he
      have hc := Nat.ModEq.mul_left_cancel' (by decide : 2 ≠ 0)
        (Nat.ModEq.add_right_cancel' _ he)
      rw [ih (by omega : u.length=v.length) hu hc]

def letters (d j : ℕ) := (words d).filter (fun w => ones w=j)
theorem letters_mem {d j : ℕ} {w : Word} :
    w ∈ letters d j ↔ w.length=d ∧ ones w=j := by
  rw [letters,mem_filter,words_mem]

theorem letters_card (d j : ℕ) : (letters d j).card = d.choose j := by
  have he : (letters d j).card * unitMass d j = rowMass d j := by
    rw [← row_mass,avg_words,← nsmul_eq_mul,← sum_const,letters,sum_filter]
    apply sum_congr rfl
    intro w _
    by_cases h : ones w=j <;> simp [mark,h]
  unfold rowMass at he
  rw [mul_assoc] at he
  change (letters d j).card * unitMass d j = (d.choose j:ℝ)*unitMass d j at he
  have hp : 0 < unitMass d j := by unfold unitMass; positivity
  exact_mod_cast mul_right_cancel₀ hp.ne' he

theorem letters_ne {d j : ℕ} (hj : j ≤ d) : (letters d j).Nonempty :=
  card_pos.mp (by rw [letters_card]; exact Nat.choose_pos hj)

theorem code_inj (d j : ℕ) : Set.InjOn code ↑(letters d j) := by
  intro u hu v hv he
  obtain ⟨hl,hr⟩ := letters_mem.mp hu
  obtain ⟨hl',hr'⟩ := letters_mem.mp hv
  exact code_recover (hl.trans hl'.symm) (hr.trans hr'.symm) (by rw [he])

def letter (d j : ℕ) : Block where
  t := d
  r := j
  alphabet := if j ≤ d then (letters d j).image code else {0}
  inhabited := by
    split
    next hj => exact (letters_ne hj).image _
    next => exact singleton_nonempty _
  distinguish := by
    split
    next =>
      intro a ha b hb he
      obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
      obtain ⟨hl,hr⟩ := letters_mem.mp hu
      obtain ⟨hl',hr'⟩ := letters_mem.mp hv
      exact congrArg code (code_recover (hl.trans hl'.symm) (hr.trans hr'.symm)
        (by rwa [hl]))
    next => simp

theorem alphabet_eq {d j : ℕ} (hj : j ≤ d) : (letter d j).alphabet = (letters d j).image code :=
  ite_eq_left hj

theorem letter_card {d j : ℕ} (hj : j ≤ d) : (letter d j).alphabet.card = d.choose j := by
  rw [alphabet_eq hj,card_image_of_injOn (code_inj d j),letters_card]

theorem letter_size {d j : ℕ} (hj : j ≤ d) : size (letter d j) = (d.choose j:ℝ) := by
  rw [size,letter_card hj]

end MathFind.Raw
end
end

section
 
noncomputable section
namespace MathFind.Raw
open MathFind.Bridge MathFind.Signed MathFind.Collision Finset

def group (d : ℕ) : Counts → Finset Word
  | [] => {[]}
  | j::c => (letters d j ×ˢ group d c).image (fun p => p.1++p.2)

variable {d j n : ℕ} {u v w : Word} {c e : Counts}

theorem cons_group :
    w ∈ group d (j::c) ↔ ∃ u ∈ letters d j, ∃ v ∈ group d c, u++v=w := by
  simp only [group,mem_image,Prod.exists,mem_product]
  grind

theorem group_join (h : u ∈ group d c) (h' : v ∈ group d e) :
    u++v ∈ group d (c++e) := by
  induction c generalizing u with
  | nil =>
    have he : u=[] := by simpa [group] using h
    simpa [he] using h'
  | cons j c ih =>
    obtain ⟨a,ha,b,hb,rfl⟩ := cons_group.mp h
    exact cons_group.mpr ⟨a,ha,b++v,ih hb,by simp⟩

theorem group_data (h : w ∈ group d c) :
    w.length = width d c ∧ ones w = c.sum ∧ fits d c := by
  induction c generalizing w with
  | nil =>
    have he : w=[] := by simpa [group] using h
    simp [he,ones]
  | cons j c ih =>
    obtain ⟨u,hu,v,hv,rfl⟩ := cons_group.mp h
    obtain ⟨hu₁,hu₂⟩ := letters_mem.mp hu
    obtain ⟨hv₁,hv₂,hc⟩ := ih hv
    have hj : j ≤ d := hu₂ ▸ (ones_bound u).trans_eq hu₁
    simp only [List.length_append,ones_append,width_cons,hu₁,hu₂,hv₁,hv₂,List.sum_cons,
      fits_cons,hj,hc,and_self]

theorem group_nonempty (hc : fits d c) : (group d c).Nonempty := by
  induction c with
  | nil => exact singleton_nonempty _
  | cons j c ih =>
    obtain ⟨hj,hc⟩ := fits_cons.mp hc
    exact ((letters_ne hj).product (ih hc)).image _

theorem group_vector (d n : ℕ) (w : Word) (hw : w.length=n*d) :
    ∃ c ∈ book d n, w ∈ group d c := by
  induction n generalizing w with
  | zero =>
    have h : w=[] := by simpa using hw
    exact ⟨[],by simp [book],by simp [group,h]⟩
  | succ n ih =>
    rw [Nat.succ_mul] at hw
    obtain ⟨c,hc,h⟩ := ih (w.drop d) (by rw [List.length_drop,hw];omega)
    have ht : (w.take d).length = d := by rw [List.length_take,hw,min_eq_left (by omega)]
    have hj := (ones_bound (w.take d)).trans_eq ht
    exact ⟨ones (w.take d)::c,
      book_mem.mpr ⟨by rw [List.length_cons,(book_mem.mp hc).1],
        fits_cons.mpr ⟨hj,book_fits hc⟩⟩,
      cons_group.mpr ⟨_,letters_mem.mpr ⟨ht,rfl⟩,_,h,List.take_append_drop ..⟩⟩

theorem group_unique (h : w ∈ group d c) (g : w ∈ group d e)
    (hl : c.length=e.length) : c=e := by
  induction c generalizing w e with
  | nil => simpa using hl.symm
  | cons j c ih =>
    cases e with
    | nil => simp at hl
    | cons k e =>
      obtain ⟨a,ha,b,hb,rfl⟩ := cons_group.mp h
      obtain ⟨u,hu,v,hv,he⟩ := cons_group.mp g
      obtain ⟨rfl,rfl⟩ := List.append_inj he
        ((letters_mem.mp hu).1.trans (letters_mem.mp ha).1.symm)
      rw [ih hb hv (Nat.succ.inj hl)]
      exact congrArg (fun l => l::e) ((letters_mem.mp ha).2.symm.trans (letters_mem.mp hu).2)

theorem group_take (h : w ∈ group d c) (n : ℕ) :
    w.take (n*d) ∈ group d (c.take n) := by
  induction c generalizing w n with
  | nil =>
    have he : w=[] := by simpa [group] using h
    simp [he,group]
  | cons j c ih =>
    cases n with
    | zero => simp [group]
    | succ n =>
      obtain ⟨u,hu,v,hv,rfl⟩ := cons_group.mp h
      have ht := (letters_mem.mp hu).1
      rw [List.take_succ_cons,Nat.succ_mul,add_comm,List.take_append,
        List.take_of_length_le (show u.length ≤ d+n*d by omega),ht,Nat.add_sub_cancel_left]
      exact cons_group.mpr ⟨_,hu,_,ih hv n,rfl⟩

theorem group_visible (hu : u ∈ group d c) (hv : v ∈ group d c) (N : ℕ) :
    visible d N u v := by
  intro i _ hi
  obtain ⟨n,rfl⟩ := hi
  rw [Nat.mul_comm d n,(group_data (group_take hu n)).2.1,
    (group_data (group_take hv n)).2.1]

theorem group_product_inj (d j : ℕ) (c : Counts) :
    Set.InjOn (fun p : Word × Word => p.1++p.2) ↑(letters d j ×ˢ group d c) := by
  rintro ⟨a,b⟩ ha ⟨u,v⟩ hu he
  obtain ⟨h₁,h₂⟩ := List.append_inj he
    ((letters_mem.mp (mem_product.mp ha).1).1.trans
      (letters_mem.mp (mem_product.mp hu).1).1.symm)
  exact Prod.ext h₁ h₂

theorem group_sum {α : Type*} [AddCommMonoid α] (d j : ℕ) (c : Counts) (f : Word → α) :
    ∑ w ∈ group d (j::c), f w = ∑ u ∈ letters d j, ∑ v ∈ group d c, f (u++v) := by
  rw [group,sum_image (group_product_inj ..),sum_product]

theorem group_card (d j : ℕ) (c : Counts) :
    (group d (j::c)).card = d.choose j * (group d c).card := by
  rw [group,card_image_of_injOn (group_product_inj ..),card_product,letters_card]

theorem pay_eq (d : ℕ) (c : Counts) :
    pay d c = (group d c).card * unitMass (width d c) c.sum := by
  induction c with
  | nil => simp [group,unitMass]
  | cons j c ih =>
    rw [pay_cons,ih,group_card,Nat.cast_mul,width_cons,List.sum_cons,rowMass]
    unfold unitMass
    rw [pow_add,pow_add]
    ring

end MathFind.Raw
end
end

section
 
noncomputable section
namespace MathFind.Raw
open MathFind.Bridge MathFind.Signed Finset

theorem group_cover (d n : ℕ) : words (n*d) = (book d n).biUnion (group d) := by
  ext w
  rw [words_mem,mem_biUnion]
  constructor
  · exact group_vector d n w
  · rintro ⟨c,hc,hw⟩
    exact (group_data hw).1.trans (book_width hc)

theorem group_disjoint (d n : ℕ) : (↑(book d n) : Set Counts).PairwiseDisjoint (group d) := by
  rw [pairwiseDisjoint_iff]
  intro a ha c hc hg
  obtain ⟨w,hw⟩ := hg
  exact group_unique (mem_inter.mp hw).1 (mem_inter.mp hw).2
    ((book_mem.mp ha).1.trans (book_mem.mp hc).1.symm)

theorem group_avg (d n : ℕ) (f : Word → ℝ) :
    avg (n*d) f =
      ∑ c ∈ book d n, unitMass (n*d) c.sum * ∑ w ∈ group d c, f w := by
  rw [avg_words,group_cover,sum_biUnion (group_disjoint ..)]
  apply sum_congr rfl
  intro c _
  rw [mul_sum]
  exact sum_congr rfl (fun w hw => by rw [(group_data hw).2.1])

theorem visible_average (d n : ℕ) (f : Word → ℝ) (g : Counts → ℝ)
    (hf : ∀ c ∈ book d n, ∀ w ∈ group d c, f w = g c) :
    avg (n*d) f = ∑ c ∈ book d n, pay d c * g c := by
  rw [group_avg]
  refine sum_congr rfl ?_
  intro c hc
  rw [sum_congr rfl (fun w hw => hf c hc w hw),sum_const,nsmul_eq_mul,
    pay_eq,book_width hc]
  ring

theorem pay_at (d n r : ℕ) :
    (∑ c ∈ book d n with c.sum=r, pay d c) = rowMass (n*d) r := by
  have he := visible_average d n (fun w => mark (ones w=r)) (fun c => mark (c.sum=r))
    (fun _ _ _ hw => by rw [(group_data hw).2.1])
  rw [sum_filter,← row_mass,he]
  exact sum_congr rfl fun c _ => by by_cases h : c.sum=r <;> simp [mark,h]

theorem pay_at_any {d n r : ℕ} (S : Finset Counts)
    (hs : ∀ c ∈ S, c ∈ book d n ∧ c.sum=r) :
    (∑ c ∈ S, pay d c) ≤ rowMass (n*d) r := by
  rw [← pay_at]
  exact sum_le_sum_of_subset_of_nonneg (fun c hc => mem_filter.mpr (hs c hc))
    (fun _ _ _ => pay_nonneg ..)

theorem book_integral (d n : ℕ) (g : ℕ → ℝ) :
    (∑ c ∈ book d n, pay d c * g c.sum) =
      ∑ j ∈ range (n*d+1), rowMass (n*d) j * g j := by
  have hk (c : Counts) (hc : c ∈ book d n) : c.sum ∈ range (n*d+1) :=
    mem_range.mpr (Nat.lt_succ_of_le ((book_fits hc).bound.trans_eq (book_width hc)))
  rw [← sum_fiberwise_of_maps_to hk]
  refine sum_congr rfl ?_
  intro j _
  rw [← pay_at,sum_mul]
  exact sum_congr rfl fun c hc => by rw [(mem_filter.mp hc).2]

theorem row_transform (d : ℕ) (r : ℝ) :
    (∑ j ∈ range (d+1), rowMass d j * r^j) = ((3+r)/4)^d := by
  rw [show (3+r)/4 = r/4+3/4 by ring,add_pow]
  refine sum_congr rfl ?_
  intro j hj
  have h := (mem_range.mp hj)
  unfold rowMass
  rw [show (3/4:ℝ)^d = (3/4)^j*(3/4)^(d-j) by rw [← pow_add,Nat.add_sub_of_le (by omega)]]
  rw [show r/4 = (3/4)*(1/3)*r by ring,mul_pow,mul_pow]
  ring

theorem pay_transform (d n : ℕ) (r : ℝ) :
    (∑ c ∈ book d n, pay d c * r^c.sum) = ((3+r)/4)^(n*d) :=
  (book_integral d n (fun k => r^k)).trans (row_transform _ r)

end MathFind.Raw
end
end

section
 
noncomputable section
namespace MathFind.Raw
open MathFind.Bridge MathFind.Signed MathFind.Collision MathFind.Prefix Finset

variable {m d j : ℕ} {c : Counts}

theorem invert (t m : ℕ) :
    (2 : Ring3 m)^t * ((2:Ring3 m)^t)⁻¹ = 1 := by
  have h : Nat.Coprime (2^t) (3^m) := Nat.Coprime.pow _ _ (by decide)
  simpa using ZMod.coe_mul_inv_eq_one (2^t) h

theorem undo (t m : ℕ) (x : Ring3 m) :
    (2:Ring3 m)^t * (((2:Ring3 m)^t)⁻¹ * x) = x := by rw [← mul_assoc,invert,one_mul]

theorem scale_cancel (t : ℕ) {x y : Ring3 m}
    (he : (2:Ring3 m)^t*x = 2^t*y) : x=y := by
  have hh := congrArg (fun z => ((2:Ring3 m)^t)⁻¹*z) he
  have hc : ((2:Ring3 m)^t)⁻¹ * 2^t = 1 := by rw [mul_comm,invert]
  simpa only [← mul_assoc,hc,one_mul] using hh

theorem after_eq (t r : ℕ) (x : Ring3 m) :
    (2:Ring3 m)^t * advance t r x = 3^r*x := undo t m _

theorem after_add (t r u s : ℕ) (x : Ring3 m) :
    advance (t+u) (r+s) x = advance u s (advance t r x) := by
  apply scale_cancel (t+u)
  rw [after_eq,pow_add,pow_add,mul_assoc ((2:Ring3 m)^t),after_eq,
    mul_left_comm ((2:Ring3 m)^t),after_eq]
  ring

@[simp] theorem after_nil (x : Ring3 m) : advance 0 0 x = x := by simp [advance]
@[simp] theorem after_zero (t r : ℕ) : advance t r (0:Ring3 m) = 0 := by simp [advance]

def post (d : ℕ) (c : Counts) (v : Ring3 m) := advance (width d c) c.sum v

@[simp] theorem post_nil (d : ℕ) (v : Ring3 m) : post d [] v = v := by simp [post]
@[simp] theorem post_add (d : ℕ) (c e : Counts) (v : Ring3 m) :
    post d (c++e) v = post d e (post d c v) := by
  simp only [post,width_add,List.sum_append,after_add]

theorem post_cons (d j : ℕ) (c : Counts) (v : Ring3 m) :
    post d (j::c) v = post d c (advance d j v) := by
  simp only [post,width_cons,List.sum_cons,after_add]

def rawSum {N : ℕ} (p : Block) (y : ZMod N) :=
  ∑ x ∈ p.alphabet, phase (y*(x:ZMod N))

def signal (p : Block) (v : Ring3 m) :=
  rawSum p (advance p.t 0 v) / (size p : ℂ)

def level (p : Block) (v : Ring3 m) := ‖signal p v‖

theorem level_nonneg (p : Block) (v : Ring3 m) : 0 ≤ level p v := norm_nonneg _

theorem signal_norm (p : Block) (v : Ring3 m) :
    level p v = ‖rawSum p (advance p.t 0 v)‖ / size p := by
  rw [level,signal,norm_div,Complex.norm_real,Real.norm_of_nonneg (size_pos _).le]

theorem level_le (p : Block) (v : Ring3 m) : level p v ≤ 1 := by
  rw [signal_norm,div_le_one (size_pos _)]
  unfold rawSum
  refine (norm_sum_le (s:=p.alphabet) (f:=fun x => phase (advance p.t 0 v * (x:Ring3 m)))).trans ?_
  simp only [phase_norm,sum_const,nsmul_eq_mul,mul_one,size,le_refl]

theorem phase_join (p q : Block) (v : Ring3 m) (a b : ℕ) :
    phase (advance (join p q).t 0 v * (digits p q (a,b):Ring3 m)) =
      phase (advance p.t 0 v * (a:Ring3 m)) * phase (advance q.t 0 (advance p.t p.r v) * (b:Ring3 m)) := by
  rw [← phase_add]
  congr 1
  apply scale_cancel (p.t+q.t)
  rw [join_t,← mul_assoc,after_eq,pow_zero,one_mul]
  simp only [digits,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  have h₁ : (2:Ring3 m)^p.t * advance p.t 0 v = v := by rw [after_eq,pow_zero,one_mul]
  have h₂ : (2:Ring3 m)^q.t * advance q.t 0 (advance p.t p.r v) =
      advance p.t p.r v := by rw [after_eq,pow_zero,one_mul]
  rw [pow_add]
  linear_combination -((2:Ring3 m)^q.t*(a:Ring3 m))*h₁ - ((2:Ring3 m)^p.t*(b:Ring3 m))*h₂ -
    (b:Ring3 m)*(after_eq p.t p.r v)

theorem signal_join (p q : Block) (v : Ring3 m) :
    signal (join p q) v = signal p v * signal q (advance p.t p.r v) := by
  rw [signal,signal,signal,rawSum,join_sum,join_size,Complex.ofReal_mul]
  simp only [phase_join,← mul_sum,← sum_mul,rawSum]
  exact div_mul_div_comm _ _ _ _ |>.symm

theorem level_join (p q : Block) (v : Ring3 m) :
    level (join p q) v = level p v * level q (advance p.t p.r v) := by
  rw [level,signal_join,norm_mul]; rfl

@[simp] theorem level_blank (v : Ring3 m) : level blank v = 1 := by
  simp [level,signal,rawSum,blank,size,phase_zero]

def factor (d : ℕ) : Counts → Ring3 m → ℝ
  | [], _ => 1
  | j::c, v => level (letter d j) v * factor d c (advance d j v)

theorem factor_add (d : ℕ) (c e : Counts) (v : Ring3 m) :
    factor d (c++e) v = factor d c v * factor d e (post d c v) := by
  induction c generalizing v with
  | nil => simp [factor]
  | cons j c ih =>
    rw [List.cons_append,factor,factor,ih,post_cons,mul_assoc]

theorem factor_bounds (d : ℕ) (c : Counts) (v : Ring3 m) :
    0 ≤ factor d c v ∧ factor d c v ≤ 1 := by
  induction c generalizing v with
  | nil => exact ⟨zero_le_one,le_rfl⟩
  | cons j c ih =>
    obtain ⟨hn,he⟩ := ih (advance d j v)
    exact ⟨mul_nonneg (level_nonneg _ _) hn,
      (mul_le_mul_of_nonneg_left he (level_nonneg (letter d j) v)).trans
        (by rw [mul_one]; exact level_le ..)⟩

end MathFind.Raw
end
end

section
 
noncomputable section
namespace MathFind.Raw
open MathFind.Bridge MathFind.Signed MathFind.Collision MathFind.Prefix Finset

variable {m d j : ℕ} {c : Counts}

theorem inverse_output (w : Word) :
    (2:Ring3 m)^w.length * output w = (code w:Ring3 m) := by
  induction w with
  | nil => simp [output,code]
  | cons b w ih =>
    have hi : (2:Ring3 m)*2⁻¹=1 := by simpa using invert 1 m
    rw [List.length_cons,pow_succ (2:Ring3 m),mul_assoc,output,← mul_assoc (2:Ring3 m),
      hi,one_mul]
    cases b <;> simp [bit,code] <;> rw [← ih]
    ring

theorem character_digit (w : Word) (v : Ring3 m) :
    phase (advance w.length 0 v*(code w:Ring3 m)) = phase (v*output w) := by
  congr 1
  apply scale_cancel w.length
  rw [← mul_assoc,after_eq,pow_zero,one_mul,mul_left_comm ((2:Ring3 m)^w.length) v,
    inverse_output]

theorem character_word (u w : Word) (v : Ring3 m) :
    phase (v * output (u++w)) =
      phase (v*output u) * phase (advance u.length (ones u) v * output w) := by
  rw [← phase_add]
  congr 1
  apply scale_cancel (u++w).length
  rw [mul_left_comm,inverse_output,code_add]
  simp only [List.length_append,pow_add,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  linear_combination -((2:Ring3 m)^w.length*v)*(inverse_output (m:=m) u) -
    (v*(3:Ring3 m)^ones u)*(inverse_output (m:=m) w) -
    ((2:Ring3 m)^w.length*output w)*(after_eq u.length (ones u) v)

theorem letter_signal (hj : j ≤ d) (v : Ring3 m) :
    rawSum (letter d j) (advance d 0 v) = ∑ u ∈ letters d j, phase (v*output u) := by
  rw [rawSum,alphabet_eq hj,sum_image (code_inj ..)]
  apply sum_congr rfl
  intro w hw
  exact (letters_mem.mp hw).1 ▸ character_digit w v

theorem letter_factor (hj : j ≤ d) (v : Ring3 m) :
    ‖∑ u ∈ letters d j, phase (v*output u)‖ = (d.choose j:ℝ)*level (letter d j) v := by
  have hp : 0 < (d.choose j:ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hj)
  rw [signal_norm,letter_size hj]
  change _ = _ * (‖rawSum (letter d j) (advance d 0 v)‖ / _)
  rw [letter_signal hj,mul_div_cancel₀ _ hp.ne']

theorem group_factor (h : fits d c) (v : Ring3 m) :
    ‖∑ w ∈ group d c, phase (v * output w)‖ = (group d c).card * factor d c v := by
  induction c generalizing v with
  | nil => simp [group,output,factor,phase_zero]
  | cons j c ih =>
    obtain ⟨hj,hc⟩ := fits_cons.mp h
    let U := ∑ w ∈ group d c, phase (advance d j v * output w)
    have he (u : Word) (hu : u ∈ letters d j) :
        (∑ w ∈ group d c, phase (v*output (u++w))) = phase (v*output u) * U := by
      obtain ⟨hl,hr⟩ := letters_mem.mp hu
      simp only [character_word,hl,hr,U,mul_sum]
    rw [group_sum,sum_congr rfl he, ← sum_mul,norm_mul,letter_factor hj]
    unfold U
    rw [ih hc,group_card,Nat.cast_mul,factor]
    ring

theorem group_osc (h : fits d c) (v x : Ring3 m) :
    ‖∑ w ∈ group d c, phase (v * (output w - x))‖ = (group d c).card * factor d c v := by
  simp only [sub_eq_add_neg,mul_add,phase_add,← sum_mul,norm_mul,phase_norm,mul_one,
    group_factor h]

theorem real_cell (h : fits d c) (v x : Ring3 m) :
    unitMass (width d c) c.sum *
      |∑ w ∈ group d c, (phase (v*(output w - x))).re| ≤ pay d c * factor d c v := by
  rw [← Complex.re_sum]
  have hn : 0 ≤ unitMass (width d c) c.sum := by unfold unitMass; positivity
  refine (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) hn).trans ?_
  rw [group_osc h,pay_eq]
  exact le_of_eq (by ring)

end MathFind.Raw
end
end
