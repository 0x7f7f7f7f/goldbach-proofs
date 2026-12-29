import Conjectures.Collatz.InverseUniformGrowth.G027
import Conjectures.Collatz.InverseUniformGrowth.G079
section
 
noncomputable section
namespace MathFind.Raw
open MathFind.Bridge MathFind.Signed MathFind.Collision MathFind.Prefix Finset Real
open scoped Classical

def pin (p : Block) : Block where
  t := p.t
  r := p.r
  alphabet := {p.alphabet.min' p.inhabited}
  inhabited := singleton_nonempty _
  distinguish := by simp

def keep (P : Prop) (p : Block) := if P then p else pin p

def draw (d : ℕ) : (c : Counts) → (Fin c.length → Prop) → Block
  | [], _ => blank
  | j::c, z => join (keep (z 0) (letter d j)) (draw d c (fun i => z i.succ))

def sizes (d : ℕ) : (c : Counts) → Fin c.length → ℝ
  | [], i => Fin.elim0 i
  | j::c, i => Fin.cases (log (size (letter d j))) (sizes d c) i

def mods {m : ℕ} (d : ℕ) : (c : Counts) → Ring3 m → Fin c.length → ℝ
  | [], _, i => Fin.elim0 i
  | j::c, v, i =>
    Fin.cases (level (letter d j) v) (mods d c (advance d j v)) i

variable {m d j : ℕ} {c : Counts}

theorem keep_data (P : Prop) (p : Block) :
    (keep P p).t = p.t ∧ (keep P p).r = p.r ∧
      (keep P p).alphabet ⊆ p.alphabet := by
  unfold keep
  split
  · exact ⟨rfl,rfl,Subset.rfl⟩
  · exact ⟨rfl,rfl,singleton_subset_iff.mpr (min'_mem ..)⟩

theorem keep_size (P : Prop) (p : Block) :
    log (size (keep P p)) = if P then log (size p) else 0 := by
  by_cases h : P <;> simp [keep,h,pin,size]

theorem keep_level (P : Prop) (p : Block) (v : Ring3 m) :
    level (keep P p) v = if P then level p v else 1 := by
  by_cases h : P
  · simp [keep,h]
  simp [keep,h,signal_norm,rawSum,pin,phase_norm,size]

theorem draw_data (d : ℕ) (c : Counts) (z : Fin c.length → Prop) :
    (draw d c z).t = width d c ∧ (draw d c z).r = c.sum := by
  induction c with
  | nil => simp [draw,blank]
  | cons j c ih =>
    obtain ⟨ht,hr,_⟩ := keep_data (z 0) (letter d j)
    obtain ⟨hv,hu⟩ := ih (fun i => z i.succ)
    rw [draw,join_t,join_r,ht,hr,hv,hu,width_cons,List.sum_cons]
    exact ⟨rfl,rfl⟩

theorem draw_real (hc : fits d c) (z : Fin c.length → Prop)
    (x : ℕ) (hx : x ∈ (draw d c z).alphabet) :
    ∃ w ∈ group d c, x = code w := by
  induction c generalizing x with
  | nil =>
    simp [draw,blank] at hx
    exact ⟨[],by simp [group],hx⟩
  | cons j c ih =>
    obtain ⟨hj,hc⟩ := fits_cons.mp hc
    rw [draw,join_mem] at hx
    obtain ⟨a,ha,b,hb,rfl⟩ := hx
    have ha' := (keep_data (z 0) (letter d j)).2.2 ha
    rw [alphabet_eq hj] at ha'
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ha'
    obtain ⟨v,hv,rfl⟩ := ih hc _ _ hb
    refine ⟨u++v,cons_group.mpr ⟨_,hu,_,hv,rfl⟩,?_⟩
    rw [code_add,(draw_data ..).1,(keep_data ..).2.1,(group_data hv).1,(letters_mem.mp hu).2]
    rfl

theorem draw_good {B : ℕ} (hc : fits d c) (h : 0 < width d c) (hu : width d c ≤ B)
    (z : Fin c.length → Prop) : Row B (draw d c z) := by
  obtain ⟨ht,hr⟩ := draw_data d c z
  refine ⟨ht.symm ▸ h,by rw [ht,hr]; exact hc.bound,Or.inl ⟨ht.trans_le hu,?_⟩⟩
  intro x hx
  obtain ⟨w,hw,rfl⟩ := draw_real hc z x hx
  exact (code_le w).trans (pow_le_pow_right₀ (by decide) (Nat.mul_le_mul_left _
    ((group_data hw).1.trans_le hu)))

theorem count_succ (j : ℕ) (c : Counts) (f : Fin (j::c).length → ℝ) :
    ∑ i, f i = f 0 + ∑ i : Fin c.length, f i.succ :=
  Fin.sum_univ_succ (n:=c.length) f

theorem factor_succ (j : ℕ) (c : Counts) (f : Fin (j::c).length → ℝ) :
    ∏ i, f i = f 0 * ∏ i : Fin c.length, f i.succ :=
  Fin.prod_univ_succ (n:=c.length) f

theorem draw_size (d : ℕ) (c : Counts) (z : Fin c.length → Prop) :
    log (size (draw d c z)) = ∑ i, if z i then sizes d c i else 0 := by
  induction c with
  | nil => simp [draw,blank,size]
  | cons j c ih =>
    rw [draw,join_size,log_mul (size_pos _).ne' (size_pos _).ne',keep_size,ih,
      count_succ j c]
    simp [sizes]

theorem draw_level (d : ℕ) (c : Counts) (z : Fin c.length → Prop) (v : Ring3 m) :
    level (draw d c z) v = ∏ i, if z i then mods d c v i else 1 := by
  induction c generalizing v with
  | nil => simp [draw]
  | cons j c ih =>
    rw [draw,level_join,(keep_data ..).1,(keep_data ..).2.1,keep_level,ih,
      factor_succ j c]
    simp [mods]
    rfl

theorem mods_all (d : ℕ) (c : Counts) (v : Ring3 m) :
    factor d c v = ∏ i, mods d c v i := by
  induction c generalizing v with
  | nil => simp [factor]
  | cons j c ih =>
    rw [factor,ih,factor_succ j c]
    simp [mods]

theorem sizes_all (hc : fits d c) :
    (∑ i, sizes d c i) = log ((group d c).card : ℝ) := by
  induction c with
  | nil => simp [group]
  | cons j c ih =>
    obtain ⟨hj,hc⟩ := fits_cons.mp hc
    have hp : (0:ℝ) < d.choose j := Nat.cast_pos.mpr (Nat.choose_pos hj)
    have hq : (0:ℝ) < (group d c).card := Nat.cast_pos.mpr (card_pos.mpr (group_nonempty hc))
    rw [count_succ j c,group_card,Nat.cast_mul,log_mul hp.ne' hq.ne']
    simp [sizes,ih hc,letter_size hj]

end MathFind.Raw
end
end

section
 
noncomputable section
namespace MathFind.Raw
open MathFind.Collision MathFind.Prefix Finset Real

def rate (ε : ℝ) (s : Rows) := sumR shortfall s + ε*sumR weight s

@[simp] theorem rate_nil (ε : ℝ) : rate ε [] = 0 := by simp [rate]

@[simp] theorem rate_add (ε : ℝ) (s t : Rows) : rate ε (s++t) = rate ε s + rate ε t := by
  simp only [rate,sumR_append]
  ring

@[simp] theorem rate_one (ε : ℝ) (p : Block) :
    rate ε [p] = shortfall p + ε*weight p := by simp [rate]

structure Dom (B : ℕ) (ε : ℝ) {m : ℕ} (t r : ℕ) (f : Ring3 m → ℝ) (M : ℝ) : Prop where
  nonneg : ∀ v, 0 ≤ f v
  charge : 0 ≤ M
  test : ∀ (S : Finset (Ring3 m)) (y : Ring3 m → Ring3 m) (g : Ring3 m → ℝ)
      (K : ℝ), (∀ v, 0 ≤ g v) → 0 ≤ K →
    (∀ s : Rows, Good B s → (pack s).t = t → (pack s).r = r →
      ∑ v ∈ S, g v * level (pack s) (y v)^2 ≤ K * exp (rate ε s)) →
    ∑ v ∈ S, g v * f (y v) ≤ K * M

variable {m t u r s B : ℕ} {ε M N : ℝ} {f h : Ring3 m → ℝ}

theorem Dom.append (hf : Dom B ε t r f M) (hh : Dom B ε u s h N) :
    Dom B ε (t+u) (r+s) (fun v => f v * h (advance t r v)) (M*N) := by
  refine ⟨fun v => mul_nonneg (hf.nonneg _) (hh.nonneg _),
    mul_nonneg hf.charge hh.charge,?_⟩
  intro S y g K hg hK H
  have Hf : ∀ a : Rows, Good B a → (pack a).t = t → (pack a).r = r →
      ∑ v ∈ S, (g v * h (advance t r (y v))) * level (pack a) (y v)^2 ≤
        (K*N) * exp (rate ε a) := by
    intro a ha ht hr
    let G := fun v => g v * level (pack a) (y v)^2
    let Y := fun v => advance t r (y v)
    have hn (v) : 0 ≤ G v := mul_nonneg (hg v) (sq_nonneg _)
    have Hh : ∀ b : Rows, Good B b → (pack b).t = u → (pack b).r = s →
        ∑ v ∈ S, G v * level (pack b) (Y v)^2 ≤ K*exp (rate ε a)*exp (rate ε b) := by
      intro b hb hu hs
      have he := H (a++b) (good_append.mpr ⟨ha,hb⟩)
        (by rw [pack_append,join_t,ht,hu]) (by rw [pack_append,join_r,hr,hs])
      simp only [pack_append,level_join,ht,hr,mul_pow,rate_add,exp_add] at he
      unfold G Y
      simpa only [mul_assoc] using he
    have ht' := hh.test S Y G (K*exp (rate ε a)) hn (by positivity) Hh
    unfold G Y at ht'
    exact le_trans (le_of_eq (sum_congr rfl (fun _ _ => by ring)))
      (ht'.trans_eq (by ring))
  have he := hf.test S y (fun v => g v * h (advance t r (y v))) (K*N)
    (fun _ => mul_nonneg (hg _) (hh.nonneg _)) (mul_nonneg hK hh.charge) Hf
  exact le_trans (le_of_eq (sum_congr rfl (fun _ _ => by ring))) (he.trans_eq (by ring))

theorem Dom.unit (B m : ℕ) (ε : ℝ) : Dom B ε 0 0 (fun _ : Ring3 m => 1) 1 := by
  refine ⟨fun _ => zero_le_one,zero_le_one,?_⟩
  intro S y g K _ _ H
  have he := H [] (Good.nil _) rfl rfl
  simpa only [pack,rate_nil,level_blank,one_pow,exp_zero] using he

theorem Dom.single {p : Block} (hp : Row B p) {C : ℝ} (hc : 0 ≤ C)
    (hn : ∀ v, 0 ≤ f v) (hf : ∀ v, f v ≤ C * level p v ^ 2) :
    Dom B ε p.t p.r f (C * exp (shortfall p + ε*weight p)) := by
  refine ⟨hn,mul_nonneg hc (exp_pos _).le,?_⟩
  intro S y g K hg _ H
  have he := H [p] (by simp [Good,hp]) (by simp) (by simp)
  rw [pack_singleton,rate_one] at he
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left he hc).trans_eq (by ring))
  rw [mul_sum]
  exact sum_le_sum fun v _ => (mul_le_mul_of_nonneg_left (hf _) (hg v)).trans_eq
    (mul_left_comm ..)

theorem Dom.bound (h : Dom B ε t r f M) (hr : r ≤ m)
    {C : ℝ} (hc : ∀ a, Good B a → energy (pack a) ≤ rate ε a + C)
    {w : Ring3 m} (S : Finset (Ring3 m)) (hs : ∀ v ∈ S, advance t r v = w) :
    ∑ v ∈ S, f v ≤ exp C * M := by
  have hp (a : Rows) (ha : Good B a) (ht : (pack a).t = t) (hu : (pack a).r = r) :
      ∑ v ∈ S, (1:ℝ) * level (pack a) (id v)^2 ≤ exp C * exp (rate ε a) := by
    rw [← exp_add,add_comm]
    simp only [one_mul,id_eq]
    exact (fibre_energy _ (hu.trans_le hr) w S
      (by rw [ht,hu]; exact hs)).trans (exp_le_exp.mpr (hc a ha))
  simpa using h.test S id (fun _ => 1) (exp C) (fun _ => zero_le_one) (exp_pos _).le hp

end MathFind.Raw
end
end

section
 
noncomputable section
namespace MathFind.Raw
open MathFind.Collision MathFind.Prefix Finset Real
open scoped Classical

variable {m B d t r : ℕ} {c : Counts} {ε a M : ℝ}

theorem Dom.mix {ι : Type*} [Fintype ι] (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hu : (∑ i, p i) = 1) (g : ι → Ring3 m → ℝ)
    (h : ∀ i, 0 < p i → Dom B ε t r (g i) M)
    (hM : 0 ≤ M) {f : Ring3 m → ℝ} (hn : ∀ v, 0 ≤ f v)
    (hf : ∀ v, f v ≤ ∑ i, p i * g i v) : Dom B ε t r f M := by
  refine ⟨hn,hM,?_⟩
  intro V y b K hb hK H
  refine le_trans (sum_le_sum (fun v _ => mul_le_mul_of_nonneg_left (hf (y v)) (hb v))) ?_
  simp only [mul_sum]
  rw [sum_comm]
  have ht (i : ι) : (∑ v ∈ V, b v * (p i * g i (y v))) ≤ p i * (K*M) := by
    simp_rw [mul_left_comm (b _) (p i),← mul_sum]
    rcases (hp i).eq_or_lt with h0 | h0
    · rw [← h0,zero_mul,zero_mul]
    exact mul_le_mul_of_nonneg_left ((h i h0).test V y b K hb hK H) h0.le
  simpa only [← sum_mul,hu,one_mul] using sum_le_sum (s:=univ) (fun i _ => ht i)

theorem mods_nonneg (d : ℕ) (c : Counts) (v : Ring3 m) :
    ∀ i, 0 ≤ mods d c v i := by
  induction c generalizing v with
  | nil => exact fun i => Fin.elim0 i
  | cons j c ih =>
    intro i
    apply Fin.cases (n:=c.length) (motive:=fun i => 0 ≤ mods d (j::c) v i) _ _ i
    · simpa only [mods,Fin.cases_zero] using level_nonneg (letter d j) v
    · intro k
      simpa only [mods,Fin.cases_succ] using ih (advance d j v) k

theorem sizes_bound (hc : fits d c) :
    ∀ i, 0 ≤ sizes d c i ∧ sizes d c i ≤ d * log 2 := by
  induction c with
  | nil => exact fun i => Fin.elim0 i
  | cons j c ih =>
    obtain ⟨hj,hc⟩ := fits_cons.mp hc
    intro i
    apply Fin.cases (n:=c.length) (motive:=fun i =>
      0 ≤ sizes d (j::c) i ∧ sizes d (j::c) i ≤ d*log 2) _ _ i
    · simp only [sizes,Fin.cases_zero,letter_size hj]
      have hp := Nat.choose_pos hj
      have hu := log_le_log (Nat.cast_pos.mpr hp : (0:ℝ)< d.choose j)
        (by exact_mod_cast Nat.choose_le_two_pow d j : (d.choose j:ℝ) ≤ 2^d)
      rw [log_pow] at hu
      exact ⟨log_nonneg (by exact_mod_cast hp),hu⟩
    · intro k
      simpa only [sizes,Fin.cases_succ] using ih hc k

theorem product_real_pow {ι : Type*} (S : Finset ι) (f : ι → ℝ) (a : ℝ)
    (h : ∀ i, 0 ≤ f i) : (∏ i ∈ S, f i)^a = ∏ i ∈ S, (f i)^a := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [prod_insert hi,prod_insert hi,Real.mul_rpow (h i)
      (prod_nonneg (fun i _ => h i)),ih]

def surcharge (d : ℕ) (a : ℝ) (c : Counts) :=
  max (full c.sum - a/2 * log ((group d c).card:ℝ) + d*log 2) 0

def rowPrice (ε : ℝ) (t : ℕ) := ε * (1 + log (1+(t:ℝ)))

theorem extracted (hc : fits d c) (hp : 0 < width d c) (hu : width d c ≤ B)
    (ha : 0 < a) (ha' : a ≤ 2) (ε : ℝ) (m : ℕ) :
    Dom B ε (width d c) c.sum (fun v : Ring3 m => factor d c v ^ a)
      (exp (surcharge d a c + rowPrice ε (width d c))) := by
  have hn : 0 < c.length := Nat.pos_of_mul_pos_right (show 0 < c.length * d from hp)
  let _ : Nonempty (Fin c.length) := ⟨⟨0,hn⟩⟩
  obtain ⟨p,hp₀,hp₁,_,hs,hf⟩ := Ternary.Pressure.balanced_product
    (sizes d c) (fun i => (sizes_bound hc i).1) ha ha'
  let P (S : Finset (Fin c.length)) := draw d c (fun i => i ∈ S)
  refine Dom.mix p hp₀ hp₁ (fun S v => level (P S) v ^ 2) ?_ (exp_pos _).le
    (fun v => rpow_nonneg (factor_bounds d c v).1 _) ?_
  · intro S hS
    have hP := draw_good hc hp hu (fun i => i ∈ S)
    have ht : (P S).t = width d c := (draw_data ..).1
    have hr : (P S).r = c.sum := (draw_data ..).2
    have he : shortfall (P S) ≤ surcharge d a c := by
      have hl : univ.sup' univ_nonempty (sizes d c) ≤ d*log 2 :=
        sup'_le _ _ (fun i _ => (sizes_bound hc i).2)
      have hx := hs S hS
      rw [sizes_all hc] at hx
      unfold shortfall surcharge
      rw [hr]
      apply max_le_max _ le_rfl
      have ho : log (size (P S)) = ∑ i ∈ S, sizes d c i := by
        unfold P
        rw [draw_size]
        conv_rhs => rw [← univ_inter S,← sum_ite_mem]
        exact sum_congr rfl (fun i _ => by by_cases hi : i ∈ S <;> simp [hi])
      linarith only [hl,hx,ho]
    refine ⟨fun _ => sq_nonneg _,(exp_pos _).le,?_⟩
    intro V y g K _ hK H
    have hb := H [P S] (by simpa only [Good,List.forall_mem_singleton] using hP)
       (by rw [pack_singleton,ht]) (by rw [pack_singleton,hr])
    rw [pack_singleton,rate_one,weight,ht] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (add_le_add he le_rfl)) hK)
  · intro v
    rw [mods_all,product_real_pow _ _ _ (mods_nonneg d c v)]
    refine (hf _ (mods_nonneg d c v)).trans_eq ?_
    refine sum_congr rfl ?_
    intro S _
    unfold P
    rw [draw_level,prod_pow]
    have hh : (∏ i ∈ S, mods d c v i) = ∏ i, if i ∈ S then mods d c v i else 1 := by
      rw [prod_ite_mem,univ_inter]
    rw [hh]
    congr 2
    exact prod_congr rfl (fun i _ => by by_cases hi : i ∈ S <;> simp [hi])

end MathFind.Raw
end
end

section
 
noncomputable section
namespace MathFind.Raw
open MathFind.Collision MathFind.Signed Finset Real

def power : ℝ := 999/1000
def slope : ℝ := log (4/3) / 2000
def pays (H t r : ℕ) : Prop := H ≤ t ∧ 13*t ≤ 50*r
instance (H t r : ℕ) : Decidable (pays H t r) := by unfold pays; infer_instance
def penalty (H t r : ℕ) : ℝ := if pays H t r then (t:ℝ) else 0

theorem power_pos : 0 < power := by norm_num [power]
theorem power_lt : power < 1 := by norm_num [power]
theorem slope_pos : 0 < slope :=
  div_pos (log_pos (by norm_num)) (by norm_num)

theorem ratio_three : 6*log 3 ≤ 23*log (4/3) := by
  have hh := log_le_log (by norm_num : (0:ℝ) < 3^29)
    (by norm_num : (3:ℝ)^29 ≤ 4^23)
  rw [log_pow,log_pow] at hh
  push_cast at hh
  rw [log_div (by norm_num) (by norm_num)]
  linarith only [hh]

theorem penalty_nonneg (H t r : ℕ) : 0 ≤ penalty H t r := by unfold penalty; split <;> simp

variable {d n H t r : ℕ} {c : Counts}

theorem prob_log (hc : fits d c) : log (pay d c) =
    log ((group d c).card:ℝ) - width d c*log (4/3) - full c.sum := by
  have hp : 0 < ((group d c).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr (group_nonempty hc))
  rw [pay_eq,unitMass,log_mul hp.ne' (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_pow,full]
  rw [show (3/4:ℝ) = (4/3:ℝ)⁻¹ by norm_num,show (1/3:ℝ)=(3:ℝ)⁻¹ by norm_num,
    log_inv,log_inv]
  ring

theorem edge_margin (h : 50*r ≤ 13*t) :
    (1-power/2)*(t*log (4/3) + full r) - t*log (4/3) ≤ -slope*t := by
  have ht := mul_le_mul_of_nonneg_left ratio_three (Nat.cast_nonneg r)
  have he := mul_le_mul_of_nonneg_right
    (show (50:ℝ)*r ≤ 13*t by exact_mod_cast h) (log_pos (by norm_num : (1:ℝ)<4/3)).le
  unfold power slope full
  linarith only [ht,he,mul_nonneg (Nat.cast_nonneg t) (log_pos (by norm_num : (1:ℝ)<4/3)).le]

theorem far_margin (h : r ≤ t) :
    (1-power/2)*(t*log (4/3) + full r) - t*log (4/3) ≤ t-slope*t := by
  have ht := mul_le_mul_of_nonneg_left ratio_three (Nat.cast_nonneg r)
  have hr := mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr h) (log_pos (by norm_num : (1:ℝ)<4/3)).le
  have he := mul_le_mul_of_nonneg_left
    (log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4/3)) (Nat.cast_nonneg t)
  unfold power slope full
  linarith only [ht,hr,he,Nat.cast_nonneg (α:=ℝ) t]

theorem area_margin (H : ℕ) (h : r ≤ t) :
    (1-power/2)*(t*log (4/3) + full r) - t*log (4/3) - penalty H t r ≤
      H-slope*t := by
  unfold penalty pays
  split
  · linarith only [far_margin h,Nat.cast_nonneg (α:=ℝ) H]
  next hn =>
    by_cases ht : t < H
    · linarith only [far_margin h,show (t:ℝ) ≤ H by exact_mod_cast ht.le]
    linarith only [edge_margin (show 50*r ≤ 13*t by omega),Nat.cast_nonneg (α:=ℝ) H]

def rawPrice (d H : ℕ) (c : Counts) :=
  pay d c * exp (surcharge d power c - penalty H (width d c) c.sum)

theorem rawPrice_nonneg (d H : ℕ) (c : Counts) : 0 ≤ rawPrice d H c :=
  mul_nonneg (pay_nonneg ..) (exp_pos _).le

theorem rawPrice_bound (H : ℕ) (hc : fits d c) :
    rawPrice d H c ≤ pay d c + exp (d*log 2 + H - slope*width d c) := by
  have h₁ := prob_log hc
  have h₂ := log_nonpos (pay_pos hc).le (pay_le hc)
  have hz := area_margin H hc.bound
  have h₃ : 0 ≤ 1-power/2 := by linarith only [power_lt]
  have ho : log ((group d c).card:ℝ) ≤ width d c*log (4/3)+full c.sum := by
    linarith only [h₁,h₂]
  unfold rawPrice surcharge
  rcases le_total (full c.sum - power/2 * log ((group d c).card:ℝ) + d * log 2) 0 with h | h
  · rw [max_eq_right h,zero_sub]
    refine le_trans ?_ (le_add_of_nonneg_right (exp_pos _).le)
    exact mul_le_of_le_one_right (pay_nonneg ..)
      (exp_le_one_iff.mpr (neg_nonpos.mpr (penalty_nonneg ..)))
  · rw [max_eq_left h]
    refine le_trans ?_ (le_add_of_nonneg_left (pay_nonneg ..))
    rw [← log_le_iff_le_exp (mul_pos (pay_pos hc) (exp_pos _)),
      log_mul (pay_pos hc).ne' (exp_pos _).ne',log_exp]
    linarith only [h₁,hz,mul_le_mul_of_nonneg_left ho h₃]

theorem raw_total (hd : log (d+1:ℝ) ≤ slope*d) (H n : ℕ) :
    (∑ c ∈ book d n, rawPrice d H c) ≤ 1 + exp (d*log 2+H) := by
  have he (c : Counts) (hc : c ∈ book d n) :
      rawPrice d H c ≤ pay d c + exp (d*log 2 + H - slope*((n:ℝ)*d)) := by
    simpa only [book_width hc,Nat.cast_mul] using rawPrice_bound H (book_fits hc)
  refine (sum_le_sum he).trans ?_
  rw [sum_add_distrib,pay_total,sum_const,nsmul_eq_mul,book_card]
  push_cast
  apply add_le_add le_rfl
  rw [← log_le_iff_le_exp (by positivity),log_mul (by positivity) (by positivity),log_pow,log_exp]
  linarith only [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg n)]

end MathFind.Raw
end
end
