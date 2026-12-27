import Conjectures.TriangleLogSaving.Ow05.Core
import Conjectures.TriangleLogSaving.Ow05.Rank

/- PH5Mass -/
section
/-!
Four disjoint decompositions force the total mass of a difference to
vanish.  The argument uses only four available exceptional rows.
-/
namespace F.PH5Support
open Finset
open scoped Classical

def root (k : Fin 4) : ℕ := ![21,11,22,1] k
def leaves (k : Fin 4) : Finset ℕ :=
  ![{165,166,167,168,169,170},{140,141,142,143,144,171},
    {39,43,52,54,76,80,92,96,172},{117,118,119,174}] k
def block (k : Fin 4) := insert (root k) (leaves k)
def mult (k : Fin 4) : ℕ := ![5,5,8,3] k

theorem data : ∀ k : Fin 4, 0 < mult k ∧ root k ∈ range 26 ∧
    (∀ i ∈ leaves k, 26 ≤ i) ∧ (∀ i ∈ block k, i ∈ range 175) ∧
    (∀ j : Fin 4, ∀ i ∈ block k, i ∈ block j → k = j) := by
  decide +kernel

noncomputable def affected (z : ℕ → ℝ) := (range 175).filter fun i => z i ≠ 0

theorem total_zero {z : ℕ → ℝ} {T : ℝ}
    (size : (affected z).card ≤ 4)
    (large : ∑ i ∈ range 26, z i = 20 * T)
    (part : ∀ k, ∑ i ∈ leaves k, z i = z (root k) + mult k * T) :
    T = 0 := by
  by_contra nt
  have sq : 0 < T * T := mul_self_pos.mpr nt
  obtain ⟨a,ha,pa⟩ : ∃ a ∈ range 26, 0 < z a * T := by
    by_contra! hn
    have e := sum_nonpos hn
    rw [← sum_mul,large,mul_assoc] at e
    exact (not_lt.mpr e) (mul_pos (by norm_num) sq)
  have witnesses : ∀ k : Fin 4, ∃ b ∈ block k, z b ≠ 0 ∧ a ≠ b := by
    intro k
    by_cases h : z (root k) * T < 0
    · refine ⟨root k,mem_insert_self _ _,?_,?_⟩
      · intro e
        rw [e,zero_mul] at h
        exact lt_irrefl _ h
      · intro e
        rw [e] at pa
        exact (not_lt.mpr pa.le) h
    have nz : ∑ i ∈ leaves k, z i ≠ 0 := by
      intro e
      have p : 0 < (mult k : ℝ) * (T * T) :=
        mul_pos (by exact_mod_cast (data k).1) sq
      have f := congrArg (fun x : ℝ => x * T) ((part k).symm.trans e)
      change (z (root k) + mult k * T) * T = 0 * T at f
      rw [add_mul,mul_assoc,zero_mul] at f
      exact (not_lt.mpr (le_of_eq f)) (add_pos_of_nonneg_of_pos (le_of_not_gt h) p)
    obtain ⟨b,hb,q⟩ := exists_ne_zero_of_sum_ne_zero nz
    refine ⟨b,mem_insert_of_mem hb,q,?_⟩
    exact ne_of_lt (lt_of_lt_of_le (mem_range.mp ha) ((data k).2.2.1 b hb))
  choose f hf hn he using witnesses
  have inj : Function.Injective f := by
    intro j k h
    exact (data j).2.2.2.2 k _ (hf j) (h.symm ▸ hf k)
  have sub : insert a (univ.image f) ⊆ affected z := by
    intro i hi
    rcases mem_insert.mp hi with rfl | h
    · exact mem_filter.mpr ⟨mem_range.mpr (lt_trans (mem_range.mp ha) (by decide)),
        fun e => (ne_of_gt pa) (by rw [e,zero_mul])⟩
    obtain ⟨k,_,rfl⟩ := mem_image.mp h
    exact mem_filter.mpr ⟨(data k).2.2.2.1 _ (hf k),hn k⟩
  have na : a ∉ univ.image f := by
    intro h
    obtain ⟨k,_,e⟩ := mem_image.mp h
    exact he k e.symm
  have bad := (card_le_card sub).trans size
  rw [card_insert_of_notMem na,card_image_of_injective _ inj,card_univ,Fintype.card_fin] at bad
  exact (by decide : ¬4 + 1 ≤ 4) bad

theorem balanced {w v : ℕ → ℝ} {U : Finset ℕ}
    (eq : lin U w ^ 2 = lin U v ^ 2) (nz : lin U w - lin U v ≠ 0) :
    lin U (fun i => w i + v i) = 0 := by
  have b : lin U w + lin U v = 0 :=
    (mul_eq_zero.mp (show (lin U w + lin U v) * (lin U w - lin U v) = 0 by
      rw [← sq_sub_sq,eq,sub_self])).resolve_right nz
  rw [← b]
  unfold lin
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => by by_cases h : i ∈ U <;> simp [h,add_comm]

theorem thin {M : Finset (Finset ℕ)} {w v : ℕ → ℝ} {C : Finset ℕ}
    (hf : free M) (hw : pos w) (hv : pos v) (he : same (M.erase C) w v) :
    (M.filter fun U => lin U w ≠ lin U v).card ≤ 4 := by
  let s := M.filter fun U => lin U w ≠ lin U v
  by_contra! h
  have four : 4 ≤ (s.erase C).card := by
    change 4 < s.card at h
    have x := card_le_card (show s ⊆ insert C (s.erase C) from
      fun i hi => by by_cases g : i = C <;> simp [hi,g])
    have y := card_insert_le C (s.erase C)
    omega
  obtain ⟨u,hu,e⟩ := exists_subset_card_eq four
  have q : u ∈ quads M := by
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_,e⟩,fun i => w i + v i,
      fun i hi => add_pos (hw i hi) (hv i hi),?_⟩
    · exact fun i hi => (mem_filter.mp (mem_erase.mp (hu hi)).2).1
    intro U hU
    obtain ⟨ne,m⟩ := mem_erase.mp (hu hU)
    obtain ⟨um,un⟩ := mem_filter.mp m
    have a := he U (mem_erase.mpr ⟨ne,um⟩)
    exact balanced a (sub_ne_zero.mpr un)
  rw [show quads M = ∅ from hf] at q
  exact notMem_empty _ q

theorem thin_indexed {A : ℕ → Finset ℕ} {M : Finset (Finset ℕ)}
    {w v : ℕ → ℝ} {C : Finset ℕ} (hf : free M) (hw : pos w) (hv : pos v)
    (he : same (M.erase C) w v)
    (sub : ∀ i ∈ range 175, A i ∈ M)
    (hi : Set.InjOn A (↑(range 175) : Set ℕ)) :
    (affected (fun i => lin (A i) w - lin (A i) v)).card ≤ 4 := by
  let z := fun i => lin (A i) w - lin (A i) v
  have incl : (affected z).image A ⊆ M.filter fun U => lin U w ≠ lin U v := by
    intro U hU
    obtain ⟨i,h,rfl⟩ := mem_image.mp hU
    obtain ⟨hh,hn⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨sub i hh,sub_ne_zero.mp hn⟩
  have bound := (card_le_card incl).trans (thin hf hw hv he)
  rw [card_image_of_injOn (hi.mono (show (↑(affected z) : Set ℕ) ⊆ ↑(range 175)
    from fun _ h => (mem_filter.mp h).1))] at bound
  exact bound

theorem paired {z : ℕ → ℝ} {k : Fin 4} {i : ℕ}
    (part : ∑ j ∈ leaves k, z j = z (root k)) (hi : i ∈ block k) (nz : z i ≠ 0) :
    ∃ j ∈ block k, i ≠ j ∧ z j ≠ 0 := by
  by_contra! h
  rcases mem_insert.mp hi with rfl | hi
  · apply nz
    rw [← part]
    refine sum_eq_zero fun j hj => h j (mem_insert_of_mem hj) ?_
    exact ne_of_lt (lt_of_lt_of_le (mem_range.mp (data k).2.1) ((data k).2.2.1 j hj))
  have nr : i ≠ root k :=
    (ne_of_lt (lt_of_lt_of_le (mem_range.mp (data k).2.1) ((data k).2.2.1 i hi))).symm
  rw [sum_eq_single_of_mem i hi (fun j hj ne => h j (mem_insert_of_mem hj) ne.symm),
    h _ (mem_insert_self _ _) nr] at part
  exact nz part

end F.PH5Support


/-!
The four sparse relations for the 169 old rows, a disjoint pair
covering row 667, and rows 4117, 849, 408 and 4690.
-/
namespace F.PH5Support
open Finset
open scoped Classical

def left (p : Fin 5) : ℕ :=
  ![1324982698297633575477972992,
    5575186299632655796264261944693752948850688,
    5445182484734234064974562870643084230656,
    5580631482117388702928686570701562205704192,
    5445182484732917544757002539471829204992] p
def right (p : Fin 5) : ℕ :=
  ![5580631482117388694466205833399157982756864,
    5445182484734223184642186338980511879168,
    5575186299632655785383929568162090376499200,
    1316520217560331171255025664,
    5575186299632657101904147128493261631524864] p
def mask (p : Fin 5) (i : ℕ) : ℕ :=
  if i < 169 then code (idx i)
  else if i = 169 then left p
  else if i = 170 then right p
  else if i = 171 then 748288838313528632359949427620569210628659889569792
  else if i = 172 then 356833701247972910326233148373278214280183808
  else if i = 173 then 2722258935367507707706996929822889869312
  else 2831149292782208016015285957204349447962625
def row (p : Fin 5) (i : ℕ) := paint (mask p i)
def sign (p : Fin 5) (i x : ℕ) : ℤ := if (mask p i).testBit x then -1 else 1

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
theorem distinct : ∀ p : Fin 5, ∀ i ∈ range 175, ∀ j ∈ range 175,
    mask p i % 2^171 = mask p j % 2^171 → i = j := by
  decide +kernel

theorem injective (p : Fin 5) : Set.InjOn (row p) (↑(range 175) : Set ℕ) :=
  fun i hi j hj e => distinct p i hi j hj (Twin.same e)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
theorem signs : ∀ p : Fin 5, ∀ x ∈ D, (∑ i ∈ range 26, sign p i x) = 20 ∧
    ∀ k, (∑ i ∈ leaves k, sign p i x) = sign p (root k) x + mult k := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
theorem separated : ∀ p : Fin 5, ∀ k, ∀ i ∈ block k, ∀ j ∈ block k,
    TQuad.adj (mask p i) (mask p j) = false := by
  decide +kernel

theorem expand (p : Fin 5) (i : ℕ) (w : ℕ → ℝ) :
    lin (row p i) w = ∑ x ∈ D, (sign p i x : ℝ) * w x := by
  apply sum_congr rfl
  intro x hx
  simp only [row,paint,mem_filter,hx,true_and,sign]
  split <;> simp

noncomputable def z (p : Fin 5) (w v : ℕ → ℝ) (i : ℕ) :=
  lin (row p i) w - lin (row p i) v
noncomputable def total (w v : ℕ → ℝ) := ∑ x ∈ D, (w x - v x)

theorem sum_over (s : Finset ℕ) (p : Fin 5) (w v : ℕ → ℝ) :
    ∑ i ∈ s, z p w v i =
      ∑ x ∈ D, ((∑ i ∈ s, sign p i x : ℤ) : ℝ) * (w x - v x) := by
  simp only [z,expand,← sum_sub_distrib,← mul_sub,Int.cast_sum,sum_mul]
  rw [sum_comm]

theorem first26 (p : Fin 5) (w v : ℕ → ℝ) :
    ∑ i ∈ range 26, z p w v i = 20 * total w v := by
  rw [sum_over,total,mul_sum]
  apply sum_congr rfl
  intro x hx
  rw [(signs p x hx).1]
  norm_num

theorem parts (p : Fin 5) (w v : ℕ → ℝ) (k : Fin 4) :
    ∑ i ∈ leaves k, z p w v i = z p w v (root k) + mult k * total w v := by
  rw [sum_over,z,expand,expand,total,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro x hx
  rw [(signs p x hx).2 k,Int.cast_add,Int.cast_natCast,add_mul,mul_sub]

variable {p : Fin 5} {M : Finset (Finset ℕ)} {w v : ℕ → ℝ} {C : Finset ℕ}

theorem equal_mass (hf : free M) (hw : pos w) (hv : pos v)
    (he : same (M.erase C) w v) (sub : ∀ i ∈ range 175, row p i ∈ M) :
    total w v = 0 :=
  total_zero (thin_indexed hf hw hv he sub (injective p)) (first26 p w v) (parts p w v)

theorem one_erasure (hw : pos w) (hv : pos v)
    (he : same (M.erase C) w v) (sub : ∀ i ∈ range 175, row p i ∈ M)
    {k : Fin 4} {i j : ℕ} (hi : i ∈ block k) (hj : j ∈ block k)
    (ne : i ≠ j) (zi : z p w v i ≠ 0) (zj : z p w v j ≠ 0) :
    row p i = C ∨ row p j = C := by
  by_contra! h
  have ri := (data k).2.2.2.1 i hi
  have rj := (data k).2.2.2.1 j hj
  have a := balanced (he _ (mem_erase.mpr ⟨h.1,sub _ ri⟩)) zi
  have b := balanced (he _ (mem_erase.mpr ⟨h.2,sub _ rj⟩)) zj
  have u : row p i ≠ row p j := fun e => ne (injective p ri rj e)
  have bad := TQuad.adj_ok (fun x hx => add_pos (hw x hx) (hv x hx)) a b u
  rw [separated p k i hi j hj] at bad
  exact (by decide : false ≠ true) bad

theorem block_hit (hf : free M) (hw : pos w) (hv : pos v)
    (he : same (M.erase C) w v) (sub : ∀ i ∈ range 175, row p i ∈ M)
    {k : Fin 4} {i : ℕ} (hi : i ∈ block k) (zi : z p w v i ≠ 0) :
    ∃ j ∈ block k, row p j = C := by
  have h := parts p w v k
  rw [equal_mass hf hw hv he sub,mul_zero,add_zero] at h
  obtain ⟨j,hj,ne,zj⟩ := paired h hi zi
  rcases one_erasure hw hv he sub hi hj ne zi zj with e | e
  · exact ⟨i,hi,e⟩
  · exact ⟨j,hj,e⟩

theorem one_block (hf : free M) (hw : pos w) (hv : pos v)
    (he : same (M.erase C) w v) (sub : ∀ i ∈ range 175, row p i ∈ M)
    {k l : Fin 4} {i j : ℕ} (hi : i ∈ block k) (hj : j ∈ block l)
    (zi : z p w v i ≠ 0) (zj : z p w v j ≠ 0) : k = l := by
  obtain ⟨a,ha,ea⟩ := block_hit hf hw hv he sub hi zi
  obtain ⟨b,hb,eb⟩ := block_hit hf hw hv he sub hj zj
  have ab := injective p ((data k).2.2.2.1 _ ha) ((data l).2.2.2.1 _ hb)
    (ea.trans eb.symm)
  exact (data k).2.2.2.2 l a ha (ab.symm ▸ hb)

theorem block_size (hf : free M) (hw : pos w) (hv : pos v)
    (he : same (M.erase C) w v) (sub : ∀ i ∈ range 175, row p i ∈ M)
    (k : Fin 4) :
    (block k ∩ affected (z p w v)).card = 0 ∨
    (block k ∩ affected (z p w v)).card = 2 := by
  by_cases h : (block k ∩ affected (z p w v)).Nonempty
  · right
    obtain ⟨i,he_i⟩ := h
    obtain ⟨hi,hm⟩ := mem_inter.mp he_i
    have zi := (mem_filter.mp hm).2
    have e := parts p w v k
    rw [equal_mass hf hw hv he sub,mul_zero,add_zero] at e
    obtain ⟨j,hj,ne,zj⟩ := paired e hi zi
    have he_j : j ∈ block k ∩ affected (z p w v) :=
      mem_inter.mpr ⟨hj,mem_filter.mpr ⟨(data k).2.2.2.1 _ hj,zj⟩⟩
    have eq : block k ∩ affected (z p w v) = {i,j} := by
      ext a
      rw [mem_insert,mem_singleton]
      constructor
      · intro ma
        obtain ⟨ha,hm'⟩ := mem_inter.mp ma
        have za := (mem_filter.mp hm').2
        by_contra! no
        have ab := one_erasure hw hv he sub ha hi no.1 za zi
        have ac := one_erasure hw hv he sub ha hj no.2 za zj
        have bc := one_erasure hw hv he sub hi hj ne zi zj
        have u : row p a ≠ row p i := fun t => no.1 (injective p
          ((data k).2.2.2.1 _ ha) ((data k).2.2.2.1 _ hi) t)
        have v' : row p a ≠ row p j := fun t => no.2 (injective p
          ((data k).2.2.2.1 _ ha) ((data k).2.2.2.1 _ hj) t)
        have w' : row p i ≠ row p j := fun t => ne (injective p
          ((data k).2.2.2.1 _ hi) ((data k).2.2.2.1 _ hj) t)
        rcases ab with aa | bb
        · exact bc.elim (fun t => u (aa.trans t.symm)) (fun t => v' (aa.trans t.symm))
        · exact ac.elim (fun t => u (t.trans bb.symm)) (fun t => w' (bb.trans t.symm))
      · rintro (rfl|rfl)
        · exact he_i
        · exact he_j
    rw [eq,card_pair ne]
  · exact Or.inl (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp h))

end F.PH5Support
end

/- PH5Interface -/
section
namespace F.PH5Support
open Finset
open scoped Classical

def em (x : ℕ) : ℕ :=
  if x = 2 then 2685403136 else
  if x = 4 then 8933531975680 else
  if x = 8 then 1125900443713536 else
  if x = 9 then 9007336693694464 else
  if x = 11 then 9223372037928517632 else
  if x = 12 then 9223372037928648704 else
  if x = 13 then 18446745173221179400 else
  if x = 14 then 23058570829625294848 else
  if x = 15 then 36893488147419627520 else
  if x = 17 then 147573987774048501760 else
  if x = 18 then 295147905179889696768 else
  if x = 19 then 295149031079259668480 else
  if x = 20 then 590300313992692760576 else
  if x = 23 then 37778936366556789080064 else
  if x = 25 then 151115727522197391020032 else
  if x = 27 then 302231490932454312640512 else
  if x = 32 then 19342813113869319886864384 else
  if x = 43 then 1316520217560331171255025664 else
  if x = 54 then 9908356017561500720186785794 else
  if x = 55 then 19807040628566084467105464320 else
  if x = 62 then 79228181403731394972031647744 else
  if x = 63 then 158458742880167904445571530752 else
  if x = 67 then 316912650057061853973803171904 else
  if x = 86 then 10141204801825835211973625659456 else
  if x = 87 then 10141823771848360205872592322560 else
  if x = 96 then 81129638414606681695789005209600 else
  if x = 101 then 324518553658426729052548020314112 else
  if x = 109 then 324518708400931637455690919837696 else
  if x = 110 then 324518708400931638581590289809408 else
  if x = 111 then 324518708401226785360869735792640 else
  if x = 126 then 5192296858534901415506791234535424 else
  if x = 156 then 20769187434144032880604854962094080 else
  if x = 157 then 20769187434148755247087724741525504 else
  if x = 192 then 166153499473114484112975882535305216 else
  if x = 193 then 166153499473114484112975882551820288 else
  if x = 255 then 10633823966279326983230460880289267712 else
  if x = 292 then 85070591730234618227026897690811170816 else
  if x = 293 then 85071889804449249572750784482024357888 else
  if x = 312 then 340282366920938463463374607431768211968 else
  if x = 313 then 340282366920938463463374625023954255872 else
  if x = 441 then 5445182484732917544757002539471829204992 else
  if x = 482 then 10889036390507138185460372867085789822976 else
  if x = 630 then 5575186299632655785383929568162090376499200 else
  if x = 632 then 5575186299632657101904147128493261631524864 else
  if x = 4692 then 2831149292782208016015276733832311519444993 else
  if x = 4693 then 2831149292782208016015276733832311519313921 else
  0

def atMask (p : Fin 5) (n : ℕ) : ℕ :=
  if n < 175 then mask p n else em (n - 175)
def positions (s t : Finset ℕ) := s ∪ t.image (fun x => 175+x)
def pool (q : Finset ℕ) := positions (range 175) q

structure Pattern (p : Fin 5) (q s t : Finset ℕ) : Prop where
  fixed : s ⊆ range 175
  extras : t ⊆ q
  size : s.card + t.card ≤ 4
  clique : ∃ e : ℕ, ∀ i ∈ positions s t, ∀ j ∈ positions s t,
    i ≠ e → j ≠ e → i ≠ j → TQuad.adj (atMask p i) (atMask p j) = true
  counts : ∀ k, (block k ∩ s).card = 0 ∨ (block k ∩ s).card = 2
  unique : ∀ k l, ∀ i ∈ block k ∩ s, ∀ j ∈ block l ∩ s, k = l

structure Residual (s : Finset ℕ) (y : ℕ → ℝ) : Prop where
  support : ∀ i ∈ range 175, i ∈ s ↔ y i ≠ 0
  large : ∑ i ∈ range 26, y i = 0
  parts : ∀ k, ∑ i ∈ leaves k, y i = y (root k)

def Coordinates (p : Fin 5) (q : Finset ℕ) (c : ℕ → ℕ → ℤ) : Prop :=
  ∀ x ∈ q, ∃ d : ℤ, d ≠ 0 ∧ ∀ w : ℕ → ℝ,
    ∑ i ∈ range 175, (c x i : ℝ) * lin (row p i) w = (d : ℝ) * lin (paint (em x)) w

def Reject (p : Fin 5) (q : Finset ℕ) (c : ℕ → ℕ → ℤ) : Prop :=
  ∀ s t : Finset ℕ, Pattern p q s t → ∀ y : ℕ → ℝ, Residual s y →
    (∀ x ∈ q, x ∉ t → ∑ i ∈ range 175, (c x i : ℝ) * y i = 0) → s = ∅

abbrev Contrast := ℕ × ℕ × ℕ
def value (f : ℕ → ℤ) (j : ℕ) := if j < 175 then f j else 0
def eval (f : ℕ → ℤ) (r : Contrast) :=
  value f r.1 + value f r.2.1 - value f r.2.2

def Reduction (y : ℕ → ℝ) (u : Finset Contrast) : Prop :=
  ∃ a : Contrast → ℝ, (∀ r ∈ u, a r ≠ 0) ∧ ∀ f : ℕ → ℤ,
    ∑ i ∈ range 175, (f i : ℝ) * y i = ∑ r ∈ u, (eval f r : ℝ) * a r

end F.PH5Support
end

/- PH5Rank -/
section
/- One sparse elimination certificate suffices for the five fixed systems.
   The 169 old rows and row 408 have a common null direction. Any one of
   the five left anchors detects it. Subtracting the appropriate multiple
   of this direction reduces every case to anchor zero. -/
namespace F.PH5Support
open Finset

def rankMask (i : ℕ) : ℕ :=
  if i < 170 ∨ i = 173 then mask 0 i else 0
def rankPlan : List ℕ := [43951, 37923, 40547, 42028, 43294, 4424, 16235, 31078, 31297, 31835, 32591, 33109, 34361, 34635, 34911, 35165, 35405, 35639, 35891, 36169, 36697, 36925, 37203, 37457, 37681, 38197, 38696, 39016, 39201, 39462, 39749, 39999, 40251, 40771, 41057, 41220, 41559, 41764, 42282, 42527, 43055, 30728, 12585, 43565, 604, 2134, 6480, 6759, 7226, 8014, 8248, 8559, 9317, 9818, 10072, 10292, 10605, 11604, 11949, 12342, 13106, 13644, 13906, 14410, 15200, 15454, 15650, 15938, 16683, 16960, 17262, 17470, 29712, 17703, 17968, 18246, 18725, 19052, 19260, 19744, 21038, 22884, 23650, 24391, 24605, 26395, 28010, 25606, 31516, 34074, 25357, 20585, 20741, 22084, 22296, 25103, 26135, 26649, 27655, 29966, 14102, 23313, 11420, 142, 7837, 391, 921, 1168, 1411, 1921, 2447, 2954, 3720, 6293, 7037, 12144, 4735, 1682, 2676, 4992, 9112, 9585, 12940, 13434, 3954, 22692, 32422, 33427, 4229, 5497, 19606, 11132, 5786, 16510, 19971, 28835, 18564, 3443, 5120, 10875, 8849, 3213, 36512, 23928, 21506, 14743, 14860, 26004, 27038, 30345, 7589, 27402, 24971, 29062, 29557, 21266, 29204, 27291, 33545, 33922, 38518, 5889, 23051, 20385, 21779, 24085, 28279, 28575, 30626, 32167, 32936, 42921]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 120000000 in
theorem rank_checked : Elim.rankCode rankMask rankPlan = 2^172 - 1 := by
  decide +kernel

def vectorZ (x : ℕ) : ℤ := Int.ofNat ((0x8ce877b6f3731798277c8490d867b37984d8469194ee17d8847041859fff8fbe8666f4811b3a60017b96f87f986cd5080000932b0800007806867593676e0989209990c6b11f8f4708c40298a6d902407b96f9628169d7f97fd8a2e987d884852587ec078000080000a600184691812459990c836c88277c7ee4d867b3800008fbe8731798ce87800007b6f37984d6fdc070418932b07b96f6cd50846917ee4d780685d16859fff7d884666f469d7f87f98867b398a6d6b11f8277c8000094ee173bfe8fbe8601d867593813f996281811b3a6001846917b96f68028731798490d932b098920676e07b6f3800009990c70b907b96f7984d59fff8ce8784691666f47ada87ee4d7984d7c9386cd50811b37806869d7f962819a600a8b0f73bfe6510098920680289672498a6daa86c80000800006f01f813f9676e0745678855c5fb6470b90675936b11f94ee1b3b90813f9957f993e777ada86fdc08469191d6e6985c5d168544e87984d7b96fb83d1a316b65e467b57b767dda20e942bcb800009b48e8eeb09d80ba21bb534e45c5a174d0d9095b80000b93da683bd6b11f4aa6c81bcd7c938c71e95d168 >>> (20*x)) % (2^20)) - 2^19
noncomputable def vector (x : ℕ) : ℝ := (vectorZ x : ℝ)
def dotZ (m : ℕ) : ℤ :=
  ((List.range 171).map fun x => if m.testBit x then -vectorZ x else vectorZ x).sum

set_option maxRecDepth 16384 in
set_option maxHeartbeats 30000000 in
theorem null_checked :
    (∀ i ∈ List.range 181, i ≠ 169 → dotZ (rankMask i) = 0) ∧
    (∀ p : Fin 5, dotZ (mask p 169) ≠ 0) ∧
    (∀ p : Fin 5, ∀ i ∈ List.range 181, i ≠ 169 →
      rankMask i = 0 ∨ i < 175 ∧ rankMask i = mask p i) := by
  decide +kernel

theorem vector_dot (m : ℕ) : lin (paint m) vector = (dotZ m : ℝ) := by
  have e : ∑ x ∈ D, (if m.testBit x then -vectorZ x else vectorZ x) = dotZ m := by
    rw [D,← List.toFinset_range,List.sum_toFinset _ List.nodup_range]
    rfl
  rw [← e,Int.cast_sum]
  apply sum_congr rfl
  intro x hx
  simp only [paint,mem_filter,hx,true_and,vector]
  split <;> simp

theorem anchor_detects (p : Fin 5) : lin (row p 169) vector ≠ 0 := by
  rw [row,vector_dot]
  exact_mod_cast null_checked.2.1 p

theorem subtract_vector (U : Finset ℕ) (w : ℕ → ℝ) (t : ℝ) :
    lin U (fun x => w x - t * vector x) = lin U w - t * lin U vector := by
  unfold lin
  rw [mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by split <;> ring

theorem fixed_rank (p : Fin 5) (w : ℕ → ℝ) (h : ∀ i ∈ range 175, lin (row p i) w = 0) :
    ∀ x ∈ D, w x = 0 := by
  have e : ∑ i ∈ range 26, z p w (fun _ => 0) i = 0 := by
    apply sum_eq_zero
    intro i hi
    have hi' := mem_range.mp hi
    rw [z,h i (mem_range.mpr (by omega))]
    simp [lin]
  rw [first26,total] at e
  have hsum : ∑ x ∈ D, w x = 0 := by
    simp only [sub_zero] at e
    exact (mul_eq_zero.mp e).resolve_left (by norm_num)
  let t := lin (row 0 169) w / lin (row 0 169) vector
  have hz : ∀ x ∈ D, w x - t * vector x = 0 := by
    refine Elim.rank_by_plan rankMask (fun x => w x - t * vector x) ?_ rankPlan rank_checked
    intro i hi
    rw [subtract_vector]
    by_cases h169 : i = 169
    · subst i
      change lin (row 0 169) w - t * lin (row 0 169) vector = 0
      exact sub_eq_zero.mpr (div_mul_cancel₀ _ (anchor_detects 0)).symm
    have hi' := List.mem_range.mpr (mem_range.mp hi)
    rw [vector_dot,null_checked.1 i hi' h169,Int.cast_zero,mul_zero,sub_zero]
    rcases null_checked.2.2 p i hi' h169 with empty|⟨small,eq⟩
    · rw [empty]
      simpa [lin,paint] using hsum
    rw [eq]
    exact h i (mem_range.mpr small)
  have vanish : lin (row p 169) (fun x => w x - t * vector x) = 0 := by
    apply sum_eq_zero
    intro x hx
    simp [hz x hx]
  rw [subtract_vector,h 169 (mem_range.mpr (by decide))] at vanish
  have ht : t = 0 := (mul_eq_zero.mp (sub_eq_zero.mp vanish).symm).resolve_right
    (anchor_detects p)
  intro x hx
  simpa [ht] using hz x hx

end F.PH5Support
end

/- PH5Clique -/
section
/- The last two Pattern fields follow already from the residual equations
   and the single-exception clique. This also applies after a change of
   measurement coordinates, when membership in the original deck is lost. -/
namespace F.PH5Support
open Finset

theorem pattern_of_clique {p : Fin 5} {q s t : Finset ℕ} {y : ℕ → ℝ}
    (hs : s ⊆ range 175) (ht : t ⊆ q) (hsize : s.card + t.card ≤ 4)
    (res : Residual s y)
    (cl : ∃ e : ℕ, ∀ i ∈ positions s t, ∀ j ∈ positions s t,
      i ≠ e → j ≠ e → i ≠ j → TQuad.adj (atMask p i) (atMask p j) = true) :
    Pattern p q s t := by
  obtain ⟨e,cover⟩ := cl
  have touches {k : Fin 4} {i j : ℕ} (hi : i ∈ block k ∩ s) (hj : j ∈ block k ∩ s)
      (ne : i ≠ j) : i = e ∨ j = e := by
    by_contra! hn
    obtain ⟨bi,si⟩ := mem_inter.mp hi
    obtain ⟨bj,sj⟩ := mem_inter.mp hj
    have bad := cover i (mem_union_left _ si) j (mem_union_left _ sj) hn.1 hn.2 ne
    rw [atMask,atMask,ite_eq_left (mem_range.mp (hs si)),ite_eq_left (mem_range.mp (hs sj)),
      separated p k i bi j bj] at bad
    exact (by decide : false ≠ true) bad
  have other {k : Fin 4} {i : ℕ} (hi : i ∈ block k ∩ s) :
      ∃ j ∈ block k ∩ s, i ≠ j := by
    obtain ⟨bi,si⟩ := mem_inter.mp hi
    obtain ⟨j,bj,ne,nz⟩ := paired (res.parts k) bi ((res.support i (hs si)).mp si)
    have sj := (res.support j ((data k).2.2.2.1 j bj)).mpr nz
    exact ⟨j,mem_inter.mpr ⟨bj,sj⟩,ne⟩
  have key {k : Fin 4} {i : ℕ} (hi : i ∈ block k ∩ s) : e ∈ block k ∩ s := by
    obtain ⟨j,hj,ne⟩ := other hi
    rcases touches hi hj ne with h|h
    · exact h ▸ hi
    · exact h ▸ hj
  refine ⟨hs,ht,hsize,⟨e,cover⟩,?_,?_⟩
  · intro k
    by_cases h : (block k ∩ s).Nonempty
    · right
      obtain ⟨i,hi⟩ := h
      have he := key hi
      obtain ⟨j,hj,ne⟩ := other he
      have eq : block k ∩ s = {e,j} := by
        ext a
        rw [mem_insert,mem_singleton]
        constructor
        · intro ha
          by_cases h' : a = j
          · exact Or.inr h'
          exact Or.inl ((touches ha hj h').resolve_right ne.symm)
        rintro (rfl|rfl)
        · exact he
        · exact hj
      rw [eq,card_pair ne]
    exact Or.inl (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp h))
  intro k l i hi j hj
  exact (data k).2.2.2.2 l e (mem_inter.mp (key hi)).1 (mem_inter.mp (key hj)).1

end F.PH5Support
end

/- PH5Safe -/
section
/-!
Single-erasure recovery via a sparse residual on the 175 fixed measurements.
The surrounding family may be larger. The erased measurement need not be in
the indexed subfamily, so the exceptional position may be a dummy index.
-/
namespace F.PH5Support
open Finset
open scoped Classical

noncomputable def changedExtras (q : Finset ℕ) (w v : ℕ → ℝ) :=
  q.filter fun x => lin (paint (em x)) w ≠ lin (paint (em x)) v

variable {p : Fin 5} {q : Finset ℕ} {M : Finset (Finset ℕ)}
    {w v : ℕ → ℝ} {C : Finset ℕ}

theorem fixed_in
    (sub : ∀ i ∈ pool q, paint (atMask p i) ∈ M) :
    ∀ i ∈ range 175, row p i ∈ M := by
  intro i hi
  have a := sub i (mem_union_left _ hi)
  rw [atMask,ite_eq_left (mem_range.mp hi)] at a
  exact a

theorem changed_at {i : ℕ}
    (h : i ∈ positions (affected (z p w v)) (changedExtras q w v)) :
    i ∈ pool q ∧ lin (paint (atMask p i)) w ≠ lin (paint (atMask p i)) v := by
  rcases mem_union.mp h with f|t
  · obtain ⟨hi,ne⟩ := mem_filter.mp f
    refine ⟨mem_union_left _ hi,?_⟩
    rw [atMask,ite_eq_left (mem_range.mp hi)]
    exact sub_ne_zero.mp ne
  obtain ⟨x,hx,rfl⟩ := mem_image.mp t
  obtain ⟨hx,ne⟩ := mem_filter.mp hx
  refine ⟨mem_union_right _ (mem_image_of_mem _ hx),?_⟩
  rw [atMask,ite_eq_right (show ¬175+x < 175 by omega),Nat.add_sub_cancel_left]
  exact ne

theorem positions_size {s t : Finset ℕ} (hs : s ⊆ range 175) :
    (positions s t).card = s.card + t.card := by
  have dis : Disjoint s (t.image (fun x => 175+x)) := by
    refine disjoint_left.mpr ?_
    intro i hi hit
    obtain ⟨x,_,rfl⟩ := mem_image.mp hit
    have h := mem_range.mp (hs hi)
    omega
  rw [positions,card_union_of_disjoint dis,
    card_image_of_injective t (show Function.Injective (fun x : ℕ => 175+x)
      from fun _ _ e => Nat.add_left_cancel e)]

theorem make_pattern (hf : free M)
    (hi : Set.InjOn (fun i => paint (atMask p i)) (↑(pool q) : Set ℕ))
    (sub : ∀ i ∈ pool q, paint (atMask p i) ∈ M)
    (hw : pos w) (hv : pos v) (he : same (M.erase C) w v) :
    Pattern p q (affected (z p w v)) (changedExtras q w v) := by
  let s := affected (z p w v)
  let t := changedExtras q w v
  let A := fun i => paint (atMask p i)
  have fixed := fixed_in sub
  have hs : s ⊆ range 175 := filter_subset _ _
  have st : positions s t ⊆ pool q := fun _ h => (changed_at h).1
  refine ⟨hs,filter_subset _ _,?_,?_,block_size hf hw hv he fixed,?_⟩
  · have incl : (positions s t).image A ⊆ M.filter (fun U => lin U w ≠ lin U v) := by
      intro U hU
      obtain ⟨i,h,rfl⟩ := mem_image.mp hU
      exact mem_filter.mpr ⟨sub _ (st h),(changed_at h).2⟩
    have n := (card_le_card incl).trans (thin hf hw hv he)
    have inj : Set.InjOn A (↑(positions s t) : Set ℕ) := hi.mono st
    rw [card_image_of_injOn inj,positions_size hs] at n
    exact n
  · have except : ∃ e : ℕ, ∀ i ∈ pool q, i ≠ e → A i ≠ C := by
      by_cases found : ∃ i ∈ pool q, A i = C
      · obtain ⟨e,emem,rfl⟩ := found
        exact ⟨e,fun _ imem ne eq => ne (hi imem emem eq)⟩
      exact ⟨0,fun i imem _ eq => found ⟨i,imem,eq⟩⟩
    obtain ⟨e,ex⟩ := except
    have bal (i : ℕ) (h : i ∈ positions s t) (ne : i ≠ e) :
        lin (A i) (fun x => w x + v x) = 0 := by
      have mem := st h
      exact balanced (he _ (mem_erase.mpr ⟨ex i mem ne,sub _ mem⟩))
        (sub_ne_zero.mpr (changed_at h).2)
    refine ⟨e,?_⟩
    intro i i' j j' ni nj ij
    exact TQuad.adj_ok (fun x hx => add_pos (hw x hx) (hv x hx)) (bal i i' ni) (bal j j' nj)
      (fun h => ij (hi (st i') (st j') h))
  · intro k l i hi' j hj'
    obtain ⟨ik,iz⟩ := mem_inter.mp hi'
    obtain ⟨jl,jz⟩ := mem_inter.mp hj'
    exact one_block hf hw hv he fixed ik jl (mem_filter.mp iz).2 (mem_filter.mp jz).2

theorem residual_of_total (p : Fin 5) (e : total w v = 0) :
    Residual (affected (z p w v)) (z p w v) := by
  refine ⟨fun _ h => ⟨fun hi => (mem_filter.mp hi).2,fun hz => mem_filter.mpr ⟨h,hz⟩⟩,?_,?_⟩
  · rw [first26,e,mul_zero]
  intro k
  rw [parts,e,mul_zero,add_zero]

theorem make_residual (hf : free M) (sub : ∀ i ∈ range 175, row p i ∈ M)
    (hw : pos w) (hv : pos v) (he : same (M.erase C) w v) :
    Residual (affected (z p w v)) (z p w v) := by
  exact residual_of_total p (equal_mass hf hw hv he sub)

theorem unchanged_extra {c : ℕ → ℕ → ℤ} (coord : Coordinates p q c) (w v : ℕ → ℝ)
    (x : ℕ) (hx : x ∈ q) (hn : x ∉ changedExtras q w v) :
    ∑ i ∈ range 175, (c x i : ℝ) * z p w v i = 0 := by
  have eq : lin (paint (em x)) w = lin (paint (em x)) v := by
    by_contra h
    exact hn (mem_filter.mpr ⟨hx,h⟩)
  obtain ⟨d,_,hd⟩ := coord x hx
  simp only [z,mul_sub,sum_sub_distrib,hd w,hd v,eq,sub_self]

theorem equal_of_pattern {c : ℕ → ℕ → ℤ}
    (coord : Coordinates p q c) (reject : Reject p q c)
    (pattern : Pattern p q (affected (z p w v)) (changedExtras q w v))
    (res : Residual (affected (z p w v)) (z p w v)) : eqD w v := by
  have emp := reject _ _ pattern _ res (unchanged_extra coord w v)
  have hz (i : ℕ) (hi' : i ∈ range 175) : z p w v i = 0 := by
    by_contra nz
    have mem := (res.support i hi').mpr nz
    rw [emp] at mem
    exact notMem_empty _ mem
  have hlin (i : ℕ) (hi' : i ∈ range 175) :
      lin (row p i) (fun x => w x - v x) = 0 := by
    have h := hz i hi'
    unfold z lin at h
    rw [lin,← h,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by split <;> ring
  exact fun x hx => sub_eq_zero.mp (fixed_rank p _ hlin x hx)

theorem safe_of_reject {c : ℕ → ℕ → ℤ} (hf : free M)
    (hi : Set.InjOn (fun i => paint (atMask p i)) (↑(pool q) : Set ℕ))
    (sub : ∀ i ∈ pool q, paint (atMask p i) ∈ M)
    (coord : Coordinates p q c) (reject : Reject p q c) : safe pos M := by
  intro C _ w v hw hv he
  exact equal_of_pattern coord reject (make_pattern hf hi sub hw hv he)
    (make_residual hf (fixed_in sub) hw hv he)

end F.PH5Support
end
