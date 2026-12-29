import Conjectures.LanglandsBridges.ThreeSummandAdditiveStabilizer.Tangent
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/- Jihao Liu, Global Langlands functoriality over function fields,
   liuxiv:2612.0205v1, Theorem 35.11(1), pp. 1917–1921. -/

namespace ThreeB
noncomputable section
open Matrix
open scoped Classical
def len (β : D) := ∑ i, β i * β i
def sec : Fin 24 → H := ![
  ![2,0,0,0,0,0,0,2],
  ![-2,0,0,0,0,0,0,2],
  ![0,2,0,0,0,0,0,2],
  ![0,-2,0,0,0,0,0,2],
  ![0,0,2,0,0,0,0,2],
  ![0,0,-2,0,0,0,0,2],
  ![0,0,0,2,0,0,0,2],
  ![0,0,0,-2,0,0,0,2],
  ![1,1,1,1,1,1,1,1],
  ![1,1,1,-1,-1,1,1,1],
  ![1,1,-1,1,-1,1,1,1],
  ![1,1,-1,-1,1,1,1,1],
  ![1,-1,1,1,-1,1,1,1],
  ![1,-1,1,-1,1,1,1,1],
  ![1,-1,-1,1,1,1,1,1],
  ![1,-1,-1,-1,-1,1,1,1],
  ![-1,1,1,1,-1,1,1,1],
  ![-1,1,1,-1,1,1,1,1],
  ![-1,1,-1,1,1,1,1,1],
  ![-1,1,-1,-1,-1,1,1,1],
  ![-1,-1,1,1,1,1,1,1],
  ![-1,-1,1,-1,-1,1,1,1],
  ![-1,-1,-1,1,-1,1,1,1],
  ![-1,-1,-1,-1,1,1,1,1]]
def long : Fin 24 → H := ![
  ![-2,-2,0,0,0,0,0,0],
  ![-2,0,-2,0,0,0,0,0],
  ![-2,0,0,-2,0,0,0,0],
  ![-2,0,0,2,0,0,0,0],
  ![-2,0,2,0,0,0,0,0],
  ![-2,2,0,0,0,0,0,0],
  ![0,-2,-2,0,0,0,0,0],
  ![0,-2,0,-2,0,0,0,0],
  ![0,-2,0,2,0,0,0,0],
  ![0,-2,2,0,0,0,0,0],
  ![0,0,-2,-2,0,0,0,0],
  ![0,0,-2,2,0,0,0,0],
  ![0,0,2,-2,0,0,0,0],
  ![0,0,2,2,0,0,0,0],
  ![0,2,-2,0,0,0,0,0],
  ![0,2,0,-2,0,0,0,0],
  ![0,2,0,2,0,0,0,0],
  ![0,2,2,0,0,0,0,0],
  ![2,-2,0,0,0,0,0,0],
  ![2,0,-2,0,0,0,0,0],
  ![2,0,0,-2,0,0,0,0],
  ![2,0,0,2,0,0,0,0],
  ![2,0,2,0,0,0,0,0],
  ![2,2,0,0,0,0,0,0]]
theorem sec_valid (i : Fin 24) : secondary (sec i) ∧ len (cut (sec i)) = 4 := by
  unfold secondary wt rt dot
  have h (i : Fin 24) : ∀ j, d j ≠ sec i := by fin_cases i <;> decide
  have hn : sec i ∉ Set.range d := by rintro ⟨j,hj⟩;exact h i j hj
  simp only [hn,not_false_eq_true,and_true]
  fin_cases i <;> decide
theorem sec_complete {x : H} (hx : secondary x) : ∃ i, x = sec i := by
  obtain ⟨i,rfl⟩ := q_gr hx.1 hx.2.1
  fin_cases i
  · exact (hx.2.2 ⟨1,by decide⟩).elim
  · exact ⟨0,by decide⟩
  · exact ⟨1,by decide⟩
  · exact ⟨2,by decide⟩
  · exact ⟨3,by decide⟩
  · exact ⟨4,by decide⟩
  · exact ⟨5,by decide⟩
  · exact ⟨6,by decide⟩
  · exact ⟨7,by decide⟩
  · exact (hx.2.2 ⟨2,by decide⟩).elim
  · exact (hx.2.2 ⟨0,by decide⟩).elim
  · exact ⟨8,by decide⟩
  · exact ⟨9,by decide⟩
  · exact ⟨10,by decide⟩
  · exact ⟨11,by decide⟩
  · exact ⟨12,by decide⟩
  · exact ⟨13,by decide⟩
  · exact ⟨14,by decide⟩
  · exact ⟨15,by decide⟩
  · exact ⟨16,by decide⟩
  · exact ⟨17,by decide⟩
  · exact ⟨18,by decide⟩
  · exact ⟨19,by decide⟩
  · exact ⟨20,by decide⟩
  · exact ⟨21,by decide⟩
  · exact ⟨22,by decide⟩
  · exact ⟨23,by decide⟩
theorem long_valid (i : Fin 24) : levi (long i) ∧ dot (long i) b = 0 ∧
    len (cut (long i)) = 8 ∧ ∀ j, dot (long i) (d j) = 0 := by
  unfold levi rt dot
  fin_cases i <;> decide
def c4 (β : D) := β 0 + 5*β 1 + 25*β 2 + 125*β 3
def secCode : Fin 24 → ℤ := ![2,-2,10,-10,50,-50,250,-250,156,-94,106,-144,146,-104,96,-154,154,-96,104,-146,144,-106,94,-156]
theorem sec_inj : Function.Injective (cut ∘ sec) := by
  have h : ∀ i j : Fin 24, secCode i = secCode j → i = j := by decide +kernel
  have e (i : Fin 24) : c4 ((cut ∘ sec) i) = secCode i := by fin_cases i <;> decide
  intro i j hij
  exact h i j (by rw [← e,← e,hij])
def longCode : Fin 24 → ℤ := ![-12,-52,-252,248,48,8,-60,-260,240,40,-300,200,-200,300,-40,-240,260,60,-8,-48,-248,252,52,12]
theorem long_inj : Function.Injective (cut ∘ long) := by
  have h : ∀ i j : Fin 24, longCode i = longCode j → i = j := by decide +kernel
  have e (i : Fin 24) : c4 ((cut ∘ long) i) = longCode i := by fin_cases i <;> decide
  intro i j hij
  exact h i j (by rw [← e,← e,hij])
def box4 (i j l m : Fin 5) : D := ![(i.val:ℤ)-2,(j.val:ℤ)-2,(l.val:ℤ)-2,(m.val:ℤ)-2]
def test4 (i j l m : Fin 5) :=
  let β := box4 i j l m
  (len β = 4 → ∃ n, β = cut (sec n)) ∧ (len β = 8 → ∃ n, β = cut (long n))
set_option maxHeartbeats 2000000 in
theorem enum4 (i j l m : Fin 5) : test4 i j l m := by
  unfold test4
  revert i j l m
  decide +kernel
theorem box4_exists (β : D) (h : root β) : ∃ i j l m, β = box4 i j l m := by
  have hex (n : Fin 4) : ∃ i : Fin 5, β n = (i.val:ℤ)-2 := by
    have hh : β n*β n ≤ len β := Finset.single_le_sum (f := fun i => β i * β i)
      (fun _ _ => mul_self_nonneg _) (Finset.mem_univ n)
    change len β = 4 ∨ len β = 8 at h
    have ht := tiny _ (show β n * β n ≤ 8 by omega)
    exact ⟨⟨(β n + 2).toNat,by omega⟩,by simp;omega⟩
  obtain ⟨i,hi⟩ := hex 0
  obtain ⟨j,hj⟩ := hex 1
  obtain ⟨l,hl⟩ := hex 2
  obtain ⟨m,hm⟩ := hex 3
  refine ⟨i,j,l,m,?_⟩
  funext n
  fin_cases n <;> first | exact hi | exact hj | exact hl | exact hm
theorem short_cover {β : D} (h : len β = 4) : ∃ n, β = cut (sec n) := by
  obtain ⟨i,j,l,m,rfl⟩ := box4_exists β (Or.inl h)
  exact (enum4 i j l m).1 h
theorem long_cover {β : D} (h : len β = 8) : ∃ n, β = cut (long n) := by
  obtain ⟨i,j,l,m,rfl⟩ := box4_exists β (Or.inr h)
  exact (enum4 i j l m).2 h
end
end ThreeB

namespace ThreeB
noncomputable section
open Matrix
open scoped Classical
variable {x y : H} {β : D}
def lift (β : D) (x : H) := levi x ∧ dot x b = 0 ∧ cut x = β
theorem cut_sub (x y : H) : cut (x-y) = cut x - cut y := rfl
theorem cut_neg (x : H) : cut (-x) = -cut x := rfl
theorem cut_d (i : Fin 3) : cut (d i) = 0 := by fin_cases i <;> decide
theorem cut_comp (x : H) : cut (top-x) = -cut x := by
  rw [cut_sub,show cut top = 0 by decide,zero_sub]
theorem lift_sec (hx : secondary x) {i : Fin 3} (hi : dot x (d i) = 4) :
    lift (cut x) (x-d i) := by
  refine ⟨(wt_levi_sub hx.1 (wt_d i)).mpr hi,?_,?_⟩
  · rw [dot_sub,dot_d_b,dot_gr,hx.2.1];decide
  · rw [cut_sub,cut_d,sub_zero]
theorem sec_unique (hx : secondary x) (hy : secondary y) (he : cut x = cut y) : x = y := by
  obtain ⟨i,rfl⟩ := sec_complete hx
  obtain ⟨j,rfl⟩ := sec_complete hy
  exact congrArg sec (sec_inj he)
theorem sec_len (hx : secondary x) : len (cut x) = 4 := by
  obtain ⟨i,rfl⟩ := sec_complete hx
  exact (sec_valid i).2
theorem zero_tail (hx : levi x) (hb : dot x b = 0) (h : ∀ i, dot x (d i) = 0) :
    x 4 = 0 ∧ x 5 = 0 ∧ x 6 = 0 ∧ x 7 = 0 := by
  have h1 := h 0;have h2 := h 1;have h3 := h 2
  simp [dot,d,b,Fin.sum_univ_succ] at h1 h2 h3 hb
  have ht := hx.2
  omega
theorem long_case (hx : levi x) (hb : dot x b = 0) (h : ∀ i, dot x (d i) = 0) :
    ∃ n, x = long n := by
  obtain ⟨e4,e5,e6,e7⟩ := zero_tail hx hb h
  have he : len (cut x) = 8 := by
    have he := hx.1.1
    simp [len,cut,dot,Fin.sum_univ_succ,e4,e5,e6,e7] at he ⊢
    exact he
  obtain ⟨n,hn⟩ := long_cover he
  obtain ⟨hl,hb',_,hh⟩ := long_valid n
  obtain ⟨f4,f5,f6,f7⟩ := zero_tail hl hb' hh
  refine ⟨n,?_⟩
  funext i
  fin_cases i
  · exact congrFun hn 0
  · exact congrFun hn 1
  · exact congrFun hn 2
  · exact congrFun hn 3
  · exact e4.trans f4.symm
  · exact e5.trans f5.symm
  · exact e6.trans f6.symm
  · exact e7.trans f7.symm
theorem lift_cases (hx : lift β x) :
    (∃ n, x = long n) ∨ ∃ y i, secondary y ∧ dot y (d i) = 4 ∧ x = y - d i := by
  obtain ⟨hr,hb,_⟩ := hx
  by_cases h : ∃ i, dot (d i) x = -4
  · obtain ⟨i,hi⟩ := h
    have hy := (wt_add (wt_d i) hr).mpr hi
    have hg : gr (d i + x) = 2 := by rw [gr_add,gr_d];rw [dot_gr] at hb;omega
    have he : dot (d i+x) (d i) = 4 := by rw [dot_add,dot_symm x,hi,(wt_d i).1.1];decide
    have hn : d i+x ∉ Set.range d := by
      rintro ⟨j,hj⟩
      rw [← hj] at he
      by_cases e : j = i
      · subst j;rw [(wt_d i).1.1] at he;contradiction
      · exact (d_ne e).2 he
    exact Or.inr ⟨d i+x,i,⟨hy,hg,hn⟩,he,by abel⟩
  · left
    apply long_case hr hb
    have hp (i : Fin 3) : 0 ≤ dot (d i) x := by
      have ht := wt_string (wt_d i) hr
      have hn : dot (d i) x ≠ -4 := fun e => h ⟨i,e⟩
      omega
    have hs : dot (d 0) x + dot (d 1) x + dot (d 2) x = 0 := by
      rw [← dot_add,← dot_add,d_sum,dot_add,dot_symm b,dot_symm top,dot_top,hb,hr.2];decide
    have h0 := hp 0;have h1 := hp 1;have h2 := hp 2
    intro i
    rw [dot_symm]
    fin_cases i <;> simp only [Fin.reduceFinMk,Fin.zero_eta] <;> omega
theorem long_lift (n : Fin 24) : lift (cut (long n)) x ↔ x = long n := by
  constructor
  · intro h
    rcases lift_cases h with ⟨m,rfl⟩|⟨y,i,hy,hi,rfl⟩
    · exact congrArg long (long_inj h.2.2)
    · have he := h.2.2
      rw [cut_sub,cut_d,sub_zero] at he
      have hl := sec_len hy
      rw [he,(long_valid n).2.2.1] at hl
      contradiction
  · rintro rfl
    exact ⟨(long_valid n).1,(long_valid n).2.1,rfl⟩
theorem short_lift (hy : secondary y) :
    lift (cut y) x ↔ ∃ i, dot y (d i) = 4 ∧ x = y - d i := by
  constructor
  · intro h
    rcases lift_cases h with ⟨m,rfl⟩|⟨z,i,hz,hi,rfl⟩
    · have hl := (long_valid m).2.2.1
      rw [h.2.2,sec_len hy] at hl
      contradiction
    · have he := h.2.2
      rw [cut_sub,cut_d,sub_zero] at he
      obtain rfl := sec_unique hz hy he
      exact ⟨i,hi,rfl⟩
  · rintro ⟨i,hi,rfl⟩;exact lift_sec hy hi
end
end ThreeB

namespace ThreeB
noncomputable section
open Matrix
open scoped Classical
variable {k : Type} [Field k] [CharP k 2] {a : I → H} {x y z : H} {β : D}
def pair (β : D) (x y : H) := x ≠ y ∧ ∀ z, lift β z ↔ z = x ∨ z = y
theorem fin3 {i j m : Fin 3} (hij : i ≠ j) (him : i ≠ m) (hjm : j ≠ m) (l : Fin 3) :
    l = i ∨ l = j ∨ l = m := by omega
theorem is_pair (hz : secondary z) {i j : Fin 3} (hij : i ≠ j) (hi : dot z (d i) = 4)
    (hj : dot z (d j) = 4) : pair (cut z) (z-d i) (z-d j) := by
  refine ⟨fun h => (d_ne hij).1 (sub_right_inj.mp h),?_⟩
  intro t
  rw [short_lift hz]
  constructor
  · rintro ⟨m,hm,rfl⟩
    by_cases him : i = m
    · exact Or.inl (by rw [him])
    by_cases hjm : j = m
    · exact Or.inr (by rw [hjm])
    obtain ⟨n,hn⟩ := d_missing hz.1 hz.2.2 (by rw [dot_gr,hz.2.1];decide)
    rcases fin3 hij him hjm n with rfl|rfl|rfl <;> omega
  · rintro (rfl|rfl)
    · exact ⟨i,hi,rfl⟩
    · exact ⟨j,hj,rfl⟩
theorem neg_lift : lift (-β) (-x) ↔ lift β x := by
  constructor
  · rintro ⟨h,hb,he⟩
    rw [dot_neg,neg_eq_zero] at hb
    rw [cut_neg,neg_inj] at he
    have h' := levi_neg h
    rw [neg_neg] at h'
    exact ⟨h',hb,he⟩
  · rintro ⟨h,hb,he⟩
    exact ⟨levi_neg h,by rw [dot_neg,hb,neg_zero],by rw [cut_neg,he]⟩
theorem neg_pair (hp : pair β x y) : pair (-β) (-x) (-y) := by
  refine ⟨fun h => hp.1 (neg_inj.mp h),fun t => ?_⟩
  have ht := neg_lift (β := β) (x := -t)
  rw [neg_neg] at ht
  rw [ht,hp.2,neg_eq_iff_eq_neg,neg_eq_iff_eq_neg]
theorem row_one (h : ∀ z, lift β z ↔ z = x) : row k a β = e k a x := by
  ext i j
  have hh : (levi (a i-a j) ∧ dot (a i-a j) b = 0 ∧ cut (a i-a j) = β) ↔ a i = a j+x := by
    exact (h _).trans (by rw [sub_eq_iff_eq_add,add_comm])
  simp only [row,e,E,Matrix.of_apply,hh]
theorem row_pair (hp : pair β x y) : row k a β = e k a x + e k a y := by
  ext i j
  have hh : (levi (a i-a j) ∧ dot (a i-a j) b = 0 ∧ cut (a i-a j) = β) ↔ a i = a j+x ∨ a i = a j+y := by
    exact (hp.2 _).trans (by rw [sub_eq_iff_eq_add,sub_eq_iff_eq_add,add_comm x,add_comm y])
  simp only [row,e,E,Matrix.of_apply,Matrix.add_apply,hh]
  by_cases he : a i = a j + x
  · have hn : a i ≠ a j+y := fun h => hp.1 (add_left_cancel (he.symm.trans h))
    simp [he,hn,hp.1]
  · simp [he]
theorem sec_act (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    (hx : secondary x) {i : Fin 3} (hi : dot x (d i) = 4) :
    (e k a (x-d i)).mulVec (v k a) = w k a x := by
  have hr := (lift_sec hx hi).1
  have he (j : Fin 3) : w k a (d j+(x-d i)) = if j=i then w k a x else 0 := by
    split
    next h => rw [h,add_sub_cancel]
    next hn =>
      apply e_miss ha (wt_d j) hr
      rw [dot_sub',d_orth hn,dot_symm (d j)]
      have h : 0 ≤ dot x (d j) := by
        obtain ⟨l,m,n,hlm,hln,hmn,hl,hm,hh⟩ := sec_pair hx
        rcases fin3 hlm hln hmn j with rfl|rfl|rfl <;> omega
      omega
  rw [w_sum,mulVec_add,mulVec_add,e_w hinj ha _ (wt_d 0),e_w hinj ha _ (wt_d 1),
    e_w hinj ha _ (wt_d 2),he,he,he]
  fin_cases i <;> simp
theorem row_mem [Infinite k] (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    (l : Bool) (h : root β) : row k a β ∈ tang (L k a l) := by
  rcases h with h|h
  · obtain ⟨n,rfl⟩ := short_cover h
    have hx := (sec_valid n).1
    obtain ⟨i,j,m,hij,_,_,hi,hj,_⟩ := sec_pair hx
    obtain ⟨hr,hb,_⟩ := lift_sec hx hi
    obtain ⟨hs,hc,_⟩ := lift_sec hx hj
    rw [row_pair (is_pair hx hij hi hj)]
    apply to_L
    · exact Submodule.add_mem _ (root_tang hr) (root_tang hs)
    · rw [add_mulVec,e_B hinj ha hr hb,e_B hinj ha hs hc,add_zero]
    · rw [add_mulVec,sec_act hinj ha hx hi,sec_act hinj ha hx hj,vec2]
    · intro p q he
      rw [Matrix.add_apply,e_block k a hb p q he,e_block k a hc p q he,add_zero]
  · obtain ⟨n,rfl⟩ := long_cover h
    obtain ⟨hr,hb,_,he⟩ := long_valid n
    rw [row_one (fun _ => long_lift n)]
    refine to_L (root_tang hr) (e_B hinj ha hr hb) ?_ (e_block k a hb)
    have ht (i : Fin 3) : w k a (d i+long n) = 0 :=
      e_miss ha (wt_d i) hr (by rw [dot_symm,he];decide)
    rw [w_sum,mulVec_add,mulVec_add,e_w hinj ha _ (wt_d 0),e_w hinj ha _ (wt_d 1),
      e_w hinj ha _ (wt_d 2),ht,ht,ht,add_zero,add_zero]
end
end ThreeB

namespace ThreeB
noncomputable section
open Matrix
open scoped Classical
variable {k : Type} [Field k] [CharP k 2] {a : I → H} {x y z : H} {β : D}
theorem long_source (n : Fin 24) : ∃ m, dot (sec m) (long n) = -4 := by
  fin_cases n <;> decide
theorem has_edge (hx : levi x) : ∃ y z, wt y ∧ wt z ∧ x = y-z := by
  rcases wt_string wt_b hx with hp|hz|hn
  · exact ⟨b,b-x,wt_b,(wt_sub wt_b hx).mpr hp,by abel⟩
  · rw [dot_symm] at hz
    rcases lift_cases (β := cut x) (x := x) ⟨hx,hz,rfl⟩ with ⟨n,rfl⟩|⟨y,i,hy,_,he⟩
    · obtain ⟨m,hm⟩ := long_source n
      have hs := (sec_valid m).1.1
      exact ⟨sec m+long n,sec m,(wt_add hs hx).mpr hm,hs,by abel⟩
    · exact ⟨y,d i,hy.1,wt_d i,he⟩
  · exact ⟨b+x,b,(wt_add wt_b hx).mpr hn,wt_b,by abel⟩
theorem edge (ha : ∀ x, x ∈ Set.range a ↔ wt x) (hx : levi x) :
    ∃ i j, a i - a j = x := by
  obtain ⟨y,z,hy,hz,rfl⟩ := has_edge hx
  exact ⟨idx a y,idx a z,by rw [idx_eq ha hy,idx_eq ha hz]⟩
theorem e_ne (ha : ∀ x, x ∈ Set.range a ↔ wt x) (hx : levi x) :
    e k a x ≠ 0 := by
  obtain ⟨i,j,he⟩ := edge ha hx
  rw [sub_eq_iff_eq_add,add_comm] at he
  intro h
  have h' := congrArg (fun Y : M k => Y i j) h
  simp [e,E,he] at h'
theorem D_ne (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    (hx : levi x) : coroot k a x ≠ 0 := by
  have hn : x ≠ 0 := by intro h;have hh := hx.1.1;rw [h] at hh;simp [dot] at hh
  obtain ⟨z,hz,he⟩ := detect (k := k) hx.2 (by rw [hx.1.1];decide) hn (rt_lat hx.1)
  intro h
  have ht := torus_pair (k := k) hinj ha hz hx
  rw [h,mul_zero,zero_mul,add_zero,dot_symm] at ht
  exact (smul_ne_zero he (e_ne ha hz)) ht.symm
theorem D_pair_ne (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    (hx : levi x) (hy : levi y) (hd : dot x y = 0) : coroot k a x + coroot k a y ≠ 0 := by
  have hn : dot (x-y) (x-y) = 16 := by rw [norm_sub,hx.1.1,hy.1.1,hd];decide
  have he : x-y ≠ 0 := by intro h;rw [h] at hn;simp [dot] at hn
  have hv : (x-y) 6 + (x-y) 7 = 0 := by
    simp only [Pi.sub_apply];have h1 := hx.2;have h2 := hy.2;omega
  obtain ⟨z,hz,he'⟩ := detect (k := k) hv hn.le he (lat_sub (rt_lat hx.1) (rt_lat hy.1))
  have hs : coeffr k (x-y) z = coeffr k z x + coeffr k z y := by
    have hf : dot (x-y) z / 4 = dot z x / 4 - dot z y / 4 := by
      rw [dot_sub,dot_symm z x,dot_symm z y]
      have ht := lat_dot (rt_lat hy.1) (rt_lat hz.1)
      omega
    unfold coeffr
    rw [hf,Int.cast_sub,sub_eq_add_neg,neg_eq_of_add_eq_zero_right (CharTwo.add_self_eq_zero _)]
  intro h
  have ht := congrArg (fun m => e k a z * m + m * e k a z) h
  change e k a z * _ + _ * e k a z = e k a z * 0 + 0 * e k a z at ht
  rw [mul_add,add_mul,add_add_add_comm,torus_pair hinj ha hz hx,torus_pair hinj ha hz hy,
    mul_zero,zero_mul,add_zero,← add_smul] at ht
  rw [hs] at he'
  exact (smul_ne_zero he' (e_ne ha hz)) ht
end
end ThreeB

namespace ThreeB
noncomputable section
open Matrix
open scoped Classical
variable {k : Type} [Field k] [CharP k 2] {a : I → H} {x y z : H} {β : D}
theorem negM (m : M k) : -m = m := neg_eq_of_add_eq_zero_right (mat2 m)
theorem commuting (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    (hx : levi x) (hy : levi y) (hd : dot x y = 0) :
    e k a x * e k a (-y) + e k a (-y) * e k a x = 0 := by
  have hn : x ≠ - - y := by
    rw [neg_neg]; intro h;rw [h,hy.1.1] at hd;contradiction
  rw [root_pair hinj ha hx (levi_neg hy) hn,dot_neg',hd]
  simp
theorem bracket_pair (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    (hp : pair β x y) (hd : dot x y = 0) :
    bracket (row k a β) (row k a (-β)) = coroot k a x + coroot k a y := by
  have hx := ((hp.2 x).mpr (Or.inl rfl)).1
  have hy := ((hp.2 y).mpr (Or.inr rfl)).1
  rw [bracket,row_pair hp,row_pair (neg_pair hp),sub_eq_add_neg,negM]
  have h1 := commuting (k := k) hinj ha hx hy hd
  have h2 := commuting (k := k) hinj ha hy hx ((dot_symm y x).trans hd)
  rw [← root_opposite hinj ha hx,← root_opposite hinj ha hy]
  calc
    _ = (e k a x * e k a (-x) + e k a (-x) * e k a x) +
      (e k a y * e k a (-y) + e k a (-y) * e k a y) +
      (e k a x * e k a (-y) + e k a (-y) * e k a x) +
      (e k a y * e k a (-x) + e k a (-x) * e k a y) := by simp only [add_mul,mul_add];abel
    _ = _ := by rw [h1,h2,add_zero,add_zero]
theorem bracket_info (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    (hβ : root β) : bracket (row k a β) (row k a (-β)) ≠ 0 ∧
      ∃ t, bracket (row k a β) (row k a (-β)) = diagonal t := by
  rcases hβ with h|h
  · obtain ⟨n,rfl⟩ := short_cover h
    have hx := (sec_valid n).1
    obtain ⟨i,j,_,hij,_,_,hi,hj,_⟩ := sec_pair hx
    have hd : dot (sec n - d i) (sec n - d j) = 0 := by
      rw [dot_sub,dot_sub',dot_sub',hx.1.1.1,hj,d_orth hij,dot_symm (d i),hi];decide
    rw [bracket_pair hinj ha (is_pair hx hij hi hj) hd]
    refine ⟨D_pair_ne hinj ha (lift_sec hx hi).1 (lift_sec hx hj).1 hd,?_⟩
    rw [coroot,coroot,diagonal_add]
    exact ⟨_,rfl⟩
  · obtain ⟨n,rfl⟩ := long_cover h
    have hn (z : H) : lift (-cut (long n)) z ↔ z = -long n := by
      have he := neg_lift (β := cut (long n)) (x := -z)
      rw [neg_neg,long_lift,neg_eq_iff_eq_neg] at he
      exact he
    rw [bracket,row_one (fun _ => long_lift n),row_one hn,sub_eq_add_neg,
      negM,root_opposite hinj ha (long_valid n).1]
    exact ⟨D_ne hinj ha (long_valid n).1,_,rfl⟩
end
end ThreeB

namespace ThreeB
noncomputable section
open Matrix
open scoped Classical
variable {k : Type} [Field k] [CharP k 2] {a : I → H} {x y z : H} {β : D} {l : Bool} {Y : M k}
theorem L_v [Infinite k] (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    (hY : Y ∈ tang (L k a l)) : ∃ c : k, (l = false → c = 0) ∧ Y.mulVec (v k a) = c • v k a := by
  obtain ⟨c,_,hc,hv,_⟩ := plane_result hinj ha (tang_sup.mp (tang_L.mp hY).1).1
  exact ⟨c,hc,hv⟩
theorem L_J (hY : Y ∈ tang (L k a l)) : Y ∈ tang (J k a) :=
  (tang_sup.mp (tang_sup.mp (tang_L.mp hY).1).1).1
theorem pair_equal [Infinite k] (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    (hY : Y ∈ tang (L k a l)) (hx : secondary x) {i j : Fin 3}
    (hi : dot x (d i) = 4) (hj : dot x (d j) = 4) :
    val a Y x (d i) = val a Y x (d j) := by
  obtain ⟨_,_,hc⟩ := L_v hinj ha hY
  have h := vrow hinj ha hc hx.1
  rw [ite_eq_right hx.2.2] at h
  have hz (m : Fin 3) (he : dot x (d m) ≠ 4) : val a Y x (d m) = 0 :=
    val_zero hinj ha (L_J hY) hx.1 (wt_d m) (fun h => hx.2.2 ⟨m,h.symm⟩) he
  have h0 : ∃ m, dot x (d m) = 0 := d_missing hx.1 hx.2.2 (by rw [dot_gr,hx.2.1];decide)
  obtain ⟨m,hm⟩ := h0
  have hf := hz m (by omega)
  have hm1 : m ≠ i := by intro he;subst m;omega
  have hm2 : m ≠ j := by intro he;subst m;omega
  have hh : val a Y x (d i) + val a Y x (d j) = 0 := by
    by_cases hij : i = j
    · rw [hij,CharTwo.add_self_eq_zero]
    have hr : val a Y x (d i) + val a Y x (d j) + val a Y x (d m) =
        val a Y x (d 0) + val a Y x (d 1) + val a Y x (d 2) := by
      fin_cases i <;> fin_cases j <;> fin_cases m <;>
        first | exact (hij rfl).elim | exact (hm1 rfl).elim | exact (hm2 rfl).elim | simp only [Fin.reduceFinMk,Fin.zero_eta,add_assoc,add_comm,add_left_comm]
    rw [hf,add_zero,h] at hr
    exact hr
  exact add_right_cancel (hh.trans (CharTwo.add_self_eq_zero _).symm)
theorem lift_root (h : lift β x) : root β := by
  rcases lift_cases h with ⟨n,rfl⟩|⟨y,i,hy,hi,rfl⟩
  · rw [← h.2.2];exact Or.inr (long_valid n).2.2.1
  · rw [← h.2.2,cut_sub,cut_d,sub_zero];exact Or.inl (sec_len hy)
theorem lift_same [Infinite k] (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    (hY : Y ∈ tang (L k a l)) {i j p q : I}
    (hi : lift β (a i - a j)) (hp : lift β (a p - a q)) : Y i j = Y p q := by
  rcases lift_cases hi with ⟨n,hn⟩|⟨x,u,hx,hu,he⟩
  · have hβ : β = cut (long n) := by rw [← hi.2.2,hn]
    rw [hβ,long_lift] at hp
    exact tangent_eq hinj ha (L_J hY) hi.1 (hn.trans hp.symm)
  · have hβ : β = cut x := by rw [← hi.2.2,he,cut_sub,cut_d,sub_zero]
    have hpr := hp.1
    rw [hβ,short_lift hx] at hp
    obtain ⟨v,hv,hf⟩ := hp
    have hw (s : I) : wt (a s) := (ha _).mp ⟨s,rfl⟩
    have h1 := val_eq hinj ha (L_J hY) hx.1 (wt_d u) (hw i) (hw j) hu he.symm
    have h2 := val_eq hinj ha (L_J hY) hx.1 (wt_d v) (hw p) (hw q) hv hf.symm
    simp only [val,idx_a hinj] at h1 h2
    exact h1.symm.trans ((pair_equal hinj ha hY hx hu hv).trans h2)
theorem L_support (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    (hY : Y ∈ tang (L k a l)) {i j : I} (hne : i ≠ j) (hy : Y i j ≠ 0) :
    lift (cut (a i-a j)) (a i-a j) := by
  have h : gr (a i) = gr (a j) := Classical.byContradiction fun he => hy ((tang_L.mp hY).2 _ _ he)
  exact ⟨Classical.byContradiction fun he => hy (tangent_zero hinj ha (L_J hY) hne he),
    by rw [dot_gr,gr_sub,h,sub_self,mul_zero],rfl⟩
end
end ThreeB

namespace ThreeB
noncomputable section
open Matrix
open scoped Classical
variable {k : Type} [Field k] [CharP k 2] {a : I → H} {β : D} {l : Bool} {Y : M k}
theorem root_ne (h : root β) : β ≠ 0 := by
  intro he;subst β;simp [root] at h
theorem lift_exists (h : root β) : ∃ x, lift β x := by
  rcases h with h|h
  · obtain ⟨n,rfl⟩ := short_cover h
    obtain ⟨i,_,_,_,_,_,hi,_,_⟩ := sec_pair (sec_valid n).1
    exact ⟨_,lift_sec (sec_valid n).1 hi⟩
  · obtain ⟨n,rfl⟩ := long_cover h
    exact ⟨long n,(long_lift n).mpr rfl⟩
theorem pick_edge (ha : ∀ x, x ∈ Set.range a ↔ wt x) (h : root β) :
    ∃ p : I × I, lift β (a p.1 - a p.2) := by
  obtain ⟨x,hx⟩ := lift_exists h
  obtain ⟨i,j,he⟩ := edge ha hx.1
  exact ⟨(i,j),by simpa only [he] using hx⟩
theorem line_part [Infinite k] (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    (hY : Y ∈ tang (L k a l)) (h : root β) : ∃ c : k, part a Y β = c • row k a β := by
  obtain ⟨⟨p,q⟩,hp⟩ := pick_edge ha h
  refine ⟨Y p q,?_⟩
  ext i j
  simp only [part,Matrix.of_apply,Matrix.smul_apply,row,smul_eq_mul]
  by_cases he : cut (a i - a j) = β
  · rw [ite_eq_left he]
    by_cases hh : lift β (a i-a j)
    · unfold lift at hh
      rw [ite_eq_left hh,mul_one]
      exact lift_same hinj ha hY hh hp
    · unfold lift at hh
      rw [ite_eq_right hh,mul_zero]
      by_contra hz
      have hij : i ≠ j := by
        intro hij
        subst j
        rw [sub_self,show cut 0 = 0 from rfl] at he
        exact root_ne h he.symm
      exact hh (he ▸ L_support hinj ha hY hij hz)
  · simp [he]
theorem nil_ideal [Infinite k] (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    (l : Bool) (U : Submodule k (M k)) (hu : U ≤ tang (L k a l))
    (hn : ∀ Y ∈ U, Y^56 = 0)
    (hb : ∀ Y ∈ U, ∀ Z ∈ tang (L k a l), bracket Z Y ∈ U)
    (hp : ∀ Y ∈ U, ∀ β : D, part a Y β ∈ U) : U = ⊥ := by
  refine exclude_nil _ ?_ (fun _ h => ⟨row_mem hinj ha l h,(bracket_info hinj ha h).1⟩)
    (fun _ h => (bracket_info hinj ha h).2) U hu hn hb hp
  intro Y hY β
  by_cases h : root β
  · exact Or.inr ⟨h,line_part hinj ha hY h⟩
  left
  refine ⟨fun i => part a Y β i i,?_⟩
  ext i j
  by_cases hij : i = j
  · subst j;rw [diagonal_apply_eq]
  rw [diagonal_apply_ne _ hij,part,Matrix.of_apply]
  split
  next he =>
    by_contra hz
    exact h (he ▸ lift_root (L_support hinj ha hY hij hz))
  next => rfl
end
end ThreeB

namespace ThreeB
noncomputable section
open Matrix Module
open scoped Classical
variable {k : Type} [Field k] {a : I → H} {l : Bool}
theorem grow {ι : Type} [Fintype ι] (S T : Submodule k (M k)) (p : ι → I × I)
    (h : ∀ Y, Y ∈ S ↔ Y ∈ T ∧ ∀ i, Y (p i).1 (p i).2 = 0)
    (ht : ∀ i, ∃ Y ∈ T, ∀ j, Y (p j).1 (p j).2 = if i=j then 1 else 0) :
    finrank k T = finrank k S + Fintype.card ι := by
  let f : T →ₗ[k] (ι → k) :=
    { toFun := fun Y i => Y.val (p i).1 (p i).2
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hf : f.range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro v
    choose b hb he using ht
    refine ⟨∑ i, v i • (⟨b i,hb i⟩ : T),?_⟩
    rw [map_sum]
    funext j
    have he' (i : ι) : f (⟨b i,hb i⟩ : T) j = if i=j then 1 else 0 := he i j
    simp only [Finset.sum_apply,map_smul,Pi.smul_apply,he',smul_eq_mul]
    simp
  let g := T.subtype.comp f.ker.subtype
  have hg : g.range = S := by
    ext Y
    rw [h]
    constructor
    · rintro ⟨u,rfl⟩
      exact ⟨u.val.property,fun i => congrFun (LinearMap.mem_ker.mp u.property) i⟩
    · rintro ⟨hy,hz⟩
      exact ⟨⟨⟨Y,hy⟩,LinearMap.mem_ker.mpr (funext hz)⟩,rfl⟩
  have hi : Function.Injective g := T.subtype_injective.comp f.ker.subtype_injective
  have he := LinearMap.finrank_range_of_inj hi
  rw [hg] at he
  rw [he,← f.finrank_range_add_finrank_ker,hf,finrank_top,finrank_pi,add_comm]
abbrev Dir := Fin 24 ⊕ Fin 24
def dir : Dir → D := Sum.elim (cut ∘ sec) (cut ∘ long)
theorem dir_root (i : Dir) : root (dir i) := by
  cases i with
  | inl i => exact Or.inl (sec_valid i).2
  | inr i => exact Or.inr (long_valid i).2.2.1
theorem dir_inj : Function.Injective dir := by
  rintro (i|i) (j|j) he
  · exact congrArg Sum.inl (sec_inj he)
  · have h : len (dir (.inl i)) = 4 := (sec_valid i).2
    rw [he] at h
    have h' : len (dir (.inr j)) = 8 := (long_valid j).2.2.1
    omega
  · have h : len (dir (.inl j)) = 4 := (sec_valid j).2
    rw [← he] at h
    have h' : len (dir (.inr i)) = 8 := (long_valid i).2.2.1
    omega
  · exact congrArg Sum.inr (long_inj he)
theorem dir_cover {β : D} (h : root β) : ∃ i, β = dir i := by
  rcases h with h|h
  · obtain ⟨i,hi⟩ := short_cover h
    exact ⟨.inl i,hi⟩
  · obtain ⟨i,hi⟩ := long_cover h
    exact ⟨.inr i,hi⟩
def diagSpace (k : Type) [Field k] (a : I → H) (l : Bool) : Submodule k (M k) := {
  zero_mem' := ⟨Submodule.zero_mem _,fun _ _ _ => rfl⟩
  carrier := {Y | Y ∈ tang (L k a l) ∧ ∀ i j, i ≠ j → Y i j = 0}, add_mem' := fun ⟨hx,h⟩ ⟨hy,h'⟩ => ⟨Submodule.add_mem _ hx hy,fun i j hn =>
    by rw [Matrix.add_apply,h i j hn,h' i j hn,add_zero]⟩
  smul_mem' := fun c _ ⟨hx,h⟩ => ⟨Submodule.smul_mem _ c hx,fun i j hn =>
    by rw [Matrix.smul_apply,h i j hn,smul_zero]⟩ }
theorem rank_L [Infinite k] [CharP k 2] (hinj : Function.Injective a)
    (ha : ∀ x, x ∈ Set.range a ↔ wt x) :
    finrank k (tang (L k a l)) = finrank k (diagSpace k a l) + 48 := by
  choose p hp using fun i => pick_edge ha (dir_root i)
  rw [show 48 = Fintype.card Dir by simp [Dir]]
  apply grow _ _ p
  · intro Y
    constructor
    · rintro ⟨hY,he⟩
      refine ⟨hY,fun i => he _ _ ?_⟩
      intro h
      have hh := (hp i).1.1.1
      rw [h,sub_self] at hh
      simp [dot] at hh
    · rintro ⟨hY,he⟩
      refine ⟨hY,fun i j hn => ?_⟩
      by_contra hy
      have hl := L_support hinj ha hY hn hy
      obtain ⟨m,hm⟩ := dir_cover (lift_root hl)
      have hp' := hp m
      rw [← hm] at hp'
      exact hy ((lift_same hinj ha hY hl hp').trans (he m))
  · intro i
    refine ⟨_,row_mem hinj ha l (dir_root i),fun j => ?_⟩
    obtain ⟨hr,hb,he⟩ := hp j
    simp [row,hr,hb,he,dir_inj.eq_iff,eq_comm]
end
end ThreeB

namespace ThreeB
noncomputable section
open Matrix Module
open scoped Classical
variable {k : Type} [Field k] [CharP k 2] [Infinite k] {a : I → H} {l : Bool}
def offzero (Y : M k) := ∀ i j, i ≠ j → Y i j = 0
theorem diag_action (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    {Y : M k} (hY : offzero Y) {x : H} (hx : wt x) :
    Y.mulVec (w k a x) = dv a Y x • w k a x := by
  have h : w k a x = Pi.single (idx a x) 1 := by
    conv => lhs;rw [← idx_eq ha hx,w_basis hinj]
  funext i
  rw [h]
  by_cases hi : i = idx a x
  · simp [hi,mulVec,dotProduct,dv,Pi.single_apply]
  · simp [hi,mulVec,dotProduct,hY _ _ hi,Pi.single_apply]
theorem make_diag (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    {Y : M k} (hY : offzero Y) (hJ : Y ∈ tang (J k a)) {c : k}
    (hd : ∀ i, dv a Y (d i) = c) (hc : l = false → c = 0) : Y ∈ diagSpace k a l := by
  have hB : Y.mulVec (B k a) = dv a Y b • B k a := diag_action hinj ha hY wt_b
  have hv : Y.mulVec (v k a) = c • v k a := by
    rw [w_sum,mulVec_add,mulVec_add,diag_action hinj ha hY (wt_d 0),diag_action hinj ha hY (wt_d 1),
      diag_action hinj ha hY (wt_d 2),hd,hd,hd,smul_add,smul_add]
  obtain ⟨i,hb,_⟩ := B_coord (S := k) ha
  obtain ⟨j,_,hvj⟩ := v_coord (S := k) ha
  refine ⟨?_,hY⟩
  rw [tang_L,C,tang_sup,A,tang_sup,tang_line _ hb]
  refine ⟨⟨⟨hJ,?_⟩,_,hB⟩,fun m n he => hY _ _ (fun h => he (by rw [h]))⟩
  cases l
  · rw [tang_held_false,hv,hc rfl,zero_smul]
  · rw [tang_line _ hvj];exact ⟨_,hv⟩
theorem tor_off (k : Type) [Field k] (a : I → H) (n : Fin 7) : offzero (tor k a n) := by
  intro i j h
  rw [tor,Matrix.add_apply,coroot,coroot,diagonal_apply_ne _ h,diagonal_apply_ne _ h,add_zero]
def freeT (k : Type) [Field k] (a : I → H) (i : Fin 4) := tor k a ⟨i.val+3,by omega⟩
def center (k : Type) [Field k] (a : I → H) := tor k a 0 + tor k a 1 + tor k a 2
theorem free_mem (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x) (i : Fin 4) :
    freeT k a i ∈ diagSpace k a l ∧ ∀ m, dv a (freeT k a i) (d m) = 0 := by
  have h (m : Fin 3) : dv a (freeT k a i) (d m) = 0 := by
    have ht := tor_sample (k := k) ha ⟨i.val+3,by omega⟩ ⟨m.val,by omega⟩
    simpa [sample,freeT,Fin.ext_iff,m.isLt,show i.val+3 ≠ m.val by omega] using ht
  exact ⟨make_diag hinj ha (tor_off _ _ _) (tor_mem hinj ha _) h (fun _ => rfl),h⟩
theorem free_sample (ha : ∀ x, x ∈ Set.range a ↔ wt x) (i j : Fin 4) :
    dv a (freeT k a i) (freePt j) = if i=j then 1 else 0 := by
  have h := tor_sample (k := k) ha ⟨i.val+3,by omega⟩ ⟨j.val+3,by omega⟩
  simpa [sample,freeT,Fin.ext_iff] using h
theorem dv_add (x : H) (Y Z : M k) : dv a (Y+Z) x = dv a Y x + dv a Z x := rfl
theorem center_d (ha : ∀ x, x ∈ Set.range a ↔ wt x) (m : Fin 3) : dv a (center k a) (d m) = 1 := by
  have he : d m = sample ⟨m.val,by omega⟩ := by simp [sample,m.isLt]
  rw [he,center,dv_add,dv_add,tor_sample ha,tor_sample ha,tor_sample ha]
  fin_cases m <;> simp
theorem center_mem (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x) :
    center k a ∈ diagSpace k a true := by
  apply make_diag hinj ha _ _ (center_d ha) (by simp)
  · intro i j h
    rw [center,Matrix.add_apply,Matrix.add_apply,tor_off k a 0 i j h,tor_off k a 1 i j h,
      tor_off k a 2 i j h,add_zero,add_zero]
  · exact Submodule.add_mem _ (Submodule.add_mem _ (tor_mem hinj ha _) (tor_mem hinj ha _)) (tor_mem hinj ha _)
end
end ThreeB

namespace ThreeB
noncomputable section
open Matrix Module
open scoped Classical
variable {k : Type} [Field k] [CharP k 2] [Infinite k] {a : I → H}
theorem rank_false (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x) :
    finrank k (diagSpace k a false) = 4 := by
  rw [show 4 = finrank k ↥(⊥ : Submodule k (M k)) + Fintype.card (Fin 4) by simp]
  apply grow _ _ (fun i : Fin 4 => (idx a (freePt i),idx a (freePt i)))
  · intro Y
    constructor
    · intro h
      simp at h;subst Y
      exact ⟨Submodule.zero_mem _,fun _ => rfl⟩
    · rintro ⟨⟨hY,ho⟩,hf⟩
      obtain ⟨c,hc,hv⟩ := L_v hinj ha hY
      have hj := L_J hY
      have hd (i : Fin 3) : dv a Y (d i) = 0 := (dv_d hinj ha hj hv i).trans (hc rfl)
      simp
      ext i j
      by_cases h : i = j
      · subst j; exact diag_zero hinj ha hj hd hf i
      · exact ho i j h
  · exact fun i => ⟨_,(free_mem hinj ha i).1,fun j => by by_cases he : i=j <;> simpa [dv,he] using free_sample (k := k) ha i j⟩
theorem rank_true (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x) :
    finrank k (diagSpace k a true) = 5 := by
  rw [show 5 = finrank k (diagSpace k a false) + Fintype.card (Fin 1) by rw [rank_false hinj ha];simp]
  apply grow _ _ (fun _ : Fin 1 => (idx a (d 0),idx a (d 0)))
  · intro Y
    constructor
    · rintro ⟨hY,ho⟩
      obtain ⟨c,hc,hv⟩ := L_v hinj ha hY
      have hj := L_J hY
      have hd := dv_d hinj ha hj hv
      exact ⟨make_diag hinj ha ho hj hd (by simp),fun _ => (hd 0).trans (hc rfl)⟩
    · rintro ⟨⟨hY,ho⟩,hz⟩
      obtain ⟨c,_,hv⟩ := L_v hinj ha hY
      have hj := L_J hY
      have hd := dv_d hinj ha hj hv
      exact make_diag hinj ha ho hj hd (fun _ => (hd 0).symm.trans (hz 0))
  · intro i
    refine ⟨_,center_mem hinj ha,fun j => ?_⟩
    rw [ite_eq_left (Subsingleton.elim i j)]
    exact center_d ha 0
theorem size_L (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x) (l : Bool) :
    finrank k (tang (L k a l)) = 52 + if l then 1 else 0 := by
  rw [rank_L hinj ha]
  cases l
  · rw [rank_false hinj ha];decide
  · rw [rank_true hinj ha];decide
end
end ThreeB

namespace ThreeB
noncomputable section
open Matrix Module
open scoped Classical
variable {k : Type} [Field k] [CharP k 2] [Infinite k] {a : I → H} {l : Bool} {Y : M k}
def qt (a : I → H) (Y : M k) (i : Fin 27) := val a Y b (b-q i)
theorem qB (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    (i : Fin 27) : (e k a (q i)).mulVec (B k a) = 0 := by
  change (e k a (q i)).mulVec (w k a b) = _
  have h : dot b (q i) ≠ -4 := by rw [dot_symm,(q_valid i).2];decide
  rw [e_w hinj ha _ wt_b,e_miss ha wt_b (q_valid i).1 h]
theorem qv (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    (i : Fin 27) : (e k a (q i)).mulVec (v k a) =
        if b - q i ∈ Set.range d then B k a else 0 := by
  funext j
  rw [e,E_action hinj ha]
  split <;> simp
theorem qt_e (ha : ∀ x, x ∈ Set.range a ↔ wt x) (i j : Fin 27) :
    qt a (e k a (q i)) j = if i=j then 1 else 0 := by
  have he : b = b - q j + q i ↔ i=j := by
    constructor
    · intro h
      apply q_inj
      exact add_left_cancel (show b - q j + q i = b - q j + q j by rw [← h,sub_add_cancel])
    · rintro rfl;rw [sub_add_cancel]
  simp [qt,val,e,E,idx_eq ha wt_b,idx_eq ha (wt_bq j),he]
theorem C_gen (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    (i : Fin 26) : ∃ Y ∈ tang (C k a l), ∀ j : Fin 26, qt a Y j.succ = if i=j then 1 else 0 := by
  have ht (m : Fin 27) : e k a (q m) ∈ tang (J k a) := root_tang (q_valid m).1
  have hm : b - q 0 ∈ Set.range d := ⟨1,by decide⟩
  by_cases h : b - q i.succ ∈ Set.range d
  · refine ⟨e k a (q i.succ) + e k a (q 0),?_,?_⟩
    · rw [C,tang_sup,A,tang_sup,tang_held_true,add_mulVec,qB hinj ha,qB hinj ha,add_zero]
      refine ⟨⟨Submodule.add_mem _ (ht _) (ht _),?_⟩,by simp⟩
      have hv : (e k a (q i.succ) + e k a (q 0)).mulVec (v k a) = 0 := by
        rw [add_mulVec,qv hinj ha,qv hinj ha,ite_eq_left h,ite_eq_left hm,vec2]
      cases l
      · exact (tang_held_false _).mpr hv
      · rw [tang_held_true,hv];simp
    · intro j
      change qt a (e k a (q i.succ)) j.succ + qt a (e k a (q 0)) j.succ = _
      simp [qt_e ha,Ne.symm (Fin.succ_ne_zero j)]
  · refine ⟨e k a (q i.succ),?_,?_⟩
    · rw [C,tang_sup,A,tang_sup,tang_held_true,qB hinj ha]
      refine ⟨⟨ht _,?_⟩,by simp⟩
      cases l
      · rw [tang_held_false,qv hinj ha,ite_eq_right h]
      · rw [tang_held_true,qv hinj ha,ite_eq_right h];simp
    · intro j
      simp [qt_e ha]
theorem C_zeros (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    (hY : Y ∈ tang (C k a l)) (hz : ∀ j : Fin 26, qt a Y j.succ = 0) (i : Fin 27) :
    qt a Y i = 0 := by
  cases i using Fin.cases with
  | succ m => exact hz m
  | zero =>
    have hA := (tang_sup.mp hY).1
    obtain ⟨c,_,_,hv,_⟩ := plane_result hinj ha hA
    have he := vrow hinj ha hv wt_b
    have h0 := hz 9
    have h2 := hz 8
    rw [qt,show b-q (Fin.succ (9:Fin 26)) = d 0 by decide] at h0
    rw [qt,show b-q (Fin.succ (8:Fin 26)) = d 2 by decide] at h2
    rw [h0,h2,zero_add,add_zero,ite_eq_right b_not_d] at he
    rw [qt,show b-q 0 = d 1 by decide]
    exact he
end
end ThreeB

namespace ThreeB
noncomputable section
open Matrix Module
open scoped Classical
variable {k : Type} [Field k] [CharP k 2] [Infinite k] {a : I → H} {l : Bool} {Y : M k}
theorem C_block (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    (hY : Y ∈ tang (C k a l)) (hz : ∀ j : Fin 26, qt a Y j.succ = 0) : block a Y := by
  intro i j hne
  have hA := (tang_sup.mp hY).1
  have hJ := (tang_sup.mp hA).1
  have hij : i ≠ j := fun e => hne (by rw [e])
  by_cases hr : levi (a i-a j)
  · rcases wt_string wt_b hr with hp|h0|hn
    · rw [dot_symm] at hp
      obtain ⟨m,hm⟩ := (q_iff _).mpr ⟨hr,hp⟩
      have he : a i-a j = a (idx a b) - a (idx a (b-q m)) := by
        rw [idx_eq ha wt_b,idx_eq ha (wt_bq m),sub_sub_cancel,hm]
      exact (tangent_eq hinj ha hJ hr he).trans (C_zeros hinj ha hY hz m)
    · rw [dot_symm,dot_gr,gr_sub] at h0
      omega
    · have hw := (wt_add wt_b hr).mpr hn
      have he : a i-a j = a (idx a (b + (a i-a j))) - a (idx a b) := by
        rw [idx_eq ha hw,idx_eq ha wt_b,add_sub_cancel_left]
      have hm : b + (a i-a j) ≠ b := by
        intro e
        have h0 : a i-a j = 0 := add_left_cancel (e.trans (add_zero b).symm)
        exact hij (hinj (sub_eq_zero.mp h0))
      obtain ⟨s,hs,_⟩ := B_coord (S := k) ha
      obtain ⟨c,hc⟩ := (tang_line _ hs).mp (tang_sup.mp hY).2
      rw [tangent_eq hinj ha hJ hr he]
      have hu := val_w hinj ha Y (b+(a i-a j)) wt_b
      change Y.mulVec (B k a) _ = _ at hu
      rw [hc,Pi.smul_apply,B,idx_eq ha hw,ite_eq_right hm,smul_zero] at hu
      exact hu.symm
  · exact tangent_zero hinj ha hJ hij hr
theorem size_C (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x) (l : Bool) :
    finrank k (tang (C k a l)) = 78 + if l then 1 else 0 := by
  have he : finrank k (tang (C k a l)) = finrank k (tang (L k a l)) + Fintype.card (Fin 26) := by
    apply grow _ _ (fun i : Fin 26 => (idx a b,idx a (b-q i.succ)))
    · intro Y
      rw [tang_L]
      constructor
      · rintro ⟨hc,hb⟩
        refine ⟨hc,fun i => hb _ _ ?_⟩
        simp only [idx_eq ha wt_b,idx_eq ha (wt_bq i.succ),gr_sub,gr_b,gr_q]
        decide
      · exact fun h => ⟨h.1,C_block hinj ha h.1 h.2⟩
    · intro i
      obtain ⟨Y,hY,ht⟩ := C_gen (k := k) (l := l) hinj ha i
      exact ⟨Y,hY,fun j => by by_cases h : i=j <;> simpa [qt,val,h] using ht j⟩
  rw [he,size_L hinj ha,Fintype.card_fin]
  omega
theorem defect_val (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    {u c : k} (h : Y.mulVec (B k a) = u • v k a + c • B k a) : val a Y (d 0) b = u := by
  have ht := val_w hinj ha Y (d 0) wt_b
  change Y.mulVec (B k a) _ = _ at ht
  rw [h,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,v,B,idx_eq ha (wt_d 0),
    ite_eq_left (Set.mem_range_self _),ite_eq_right (show d 0 ≠ b by decide)] at ht
  simpa using ht.symm
theorem size_A (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x) (l : Bool) :
    finrank k (tang (A k a l)) = 79 + if l then 1 else 0 := by
  have he : finrank k (tang (A k a l)) = finrank k (tang (C k a l)) + Fintype.card (Fin 1) := by
    apply grow _ _ (fun _ : Fin 1 => (idx a (d 0),idx a b))
    · intro Y
      by_cases hA : Y ∈ tang (A k a l)
      · obtain ⟨c,u,_,_,hb,hu,_⟩ := plane_result hinj ha hA
        rw [← hu,and_iff_right hA]
        change u = 0 ↔ ∀ _ : Fin 1, val a Y (d 0) b = 0
        simp [defect_val hinj ha hb]
      · exact ⟨fun h => (hA (tang_sup.mp h).1).elim,fun h => (hA h.1).elim⟩
    · intro i
      refine ⟨N k a,N_A hinj ha _,fun j => ?_⟩
      rw [ite_eq_left (Subsingleton.elim i j)]
      exact defect_val (Y := N k a) (u := 1) (c := 0) hinj ha (by rw [N_B hinj ha,one_smul,zero_smul,add_zero])
  rw [he,size_C hinj ha,Fintype.card_fin]
  omega
end
end ThreeB
