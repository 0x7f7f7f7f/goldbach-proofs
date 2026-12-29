import Conjectures.LanglandsBridges.WhittakerJetSphericalStratum.Flag
import Mathlib.Data.List.FinRange
import Mathlib.Algebra.BigOperators.Group.List.Lemmas

/-!
The negative columns detect an extremal nonzero parameter, independently of
the enumeration of the positive roots. At minimum height choose a root of
maximum squared length. Its double is the sum of two active roots only in
the trivial way.
-/

noncomputable section
open scoped Classical
namespace WJS.Data
variable (D : Data) {k : Type} [Field k]

def word (z : D.I → k) (l : List D.I) := (l.map fun i => D.x (true,i) (z i)).prod

@[simp] lemma word_nil (z : D.I → k) : D.word z [] = 1 := rfl
lemma word_cons (z : D.I → k) (i : D.I) (l : List D.I) :
    D.word z (i::l) = D.x (true,i) (z i) * D.word z l := rfl

lemma word_path (z : D.I → k) (l : List D.I) (s j : D.J) (h : D.word z l s j ≠ 0) :
    ∃ p : List D.I, (∀ i ∈ p, i ∈ l ∧ z i ≠ 0) ∧
      D.root s = D.root j + (p.map D.a).sum ∧ (p = [] → s = j) := by
  induction l generalizing s with
  | nil =>
    have he : s = j := by
      by_contra he
      exact h (by simp [he])
    exact ⟨[],by simp [he]⟩
  | cons i l ih =>
    rw [word_cons,Matrix.mul_apply] at h
    obtain ⟨b,_,hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨p,hp,he,hp'⟩ := ih b (right_ne_zero_of_mul hb)
    by_cases hsb : s = b
    · subst s
      exact ⟨p,fun r hr => ⟨List.mem_cons_of_mem _ (hp r hr).1,(hp r hr).2⟩,he,hp'⟩
    have hx := left_ne_zero_of_mul hb
    have hn : D.x (true,i) (z i) s b ≠ (1 : D.Mat k) s b := by
      rw [Matrix.one_apply,ite_eq_right hsb]; exact hx
    have hz : z i ≠ 0 := fun h => hn (by rw [h,x_zero])
    obtain ⟨n,hpos,hw⟩ := D.x_support hn
    refine ⟨List.replicate n i ++ p,?_,?_,?_⟩
    · intro r hr
      rcases List.mem_append.mp hr with h|h
      · rw [List.eq_of_mem_replicate h]
        exact ⟨List.mem_cons_self,hz⟩
      · exact ⟨List.mem_cons_of_mem _ (hp r h).1,(hp r h).2⟩
    · rw [hw,he,root_pos,List.map_append,List.map_replicate,List.sum_append,List.sum_replicate]
      abel
    · intro hnil
      have := congrArg List.length hnil
      simp at this
      omega

lemma ht_list_nonneg (p : List D.I) : 0 ≤ D.ht (p.map D.a).sum := by
  induction p with
  | nil => simp
  | cons i p ih =>
    simp only [List.map_cons,List.sum_cons,ht_add]
    exact add_nonneg (D.ht_a i).le ih

lemma word_diag (z : D.I → k) (l : List D.I) (s : D.J) : D.word z l s s = 1 := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [word_cons,Matrix.mul_apply,Finset.sum_eq_single s]
    · rw [D.x_diag,ih,mul_one]
    · intro b _ hb
      by_contra h
      have hx := left_ne_zero_of_mul h
      obtain ⟨n,hn,he⟩ := D.x_support (s := s) (j := b) (i := (true,i)) (t := z i)
        (by rw [Matrix.one_apply,ite_eq_right (Ne.symm hb)]; exact hx)
      obtain ⟨p,_,hp,_⟩ := D.word_path z l b s (right_ne_zero_of_mul h)
      have hh := congrArg D.ht (he.trans (by rw [hp]))
      rw [root_pos,ht_add,ht_add,ht_nmul] at hh
      have hp' := D.ht_list_nonneg p
      have hi := mul_pos (show (0:ℤ) < n by omega) (D.ht_a i)
      omega
    · simp

def Extremal (z : D.I → k) (i : D.I) :=
  z i ≠ 0 ∧ ∀ b, z b ≠ 0 → D.ht (D.a i) ≤ D.ht (D.a b) ∧
    (D.ht (D.a b) = D.ht (D.a i) → D.B (D.a b) (D.a b) ≤ D.B (D.a i) (D.a i))

lemma find_extremal (z : D.I → k) (hz : z ≠ 0) : ∃ i, D.Extremal z i := by
  let S := Finset.univ.filter fun i => z i ≠ 0
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hz
  have hs : S.Nonempty := ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
  obtain ⟨a,ha,hmin⟩ := Finset.exists_min_image S (fun i => D.ht (D.a i)) hs
  let F := S.filter fun i => D.ht (D.a i) = D.ht (D.a a)
  have hf : F.Nonempty := ⟨a,Finset.mem_filter.mpr ⟨ha,rfl⟩⟩
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image F (fun i => D.B (D.a i) (D.a i)) hf
  obtain ⟨hi',he⟩ := Finset.mem_filter.mp hi
  refine ⟨i,(Finset.mem_filter.mp hi').2,fun b hb => ?_⟩
  have hb' : b ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩
  exact ⟨he.trans_le (hmin b hb'),fun h => hmax b (Finset.mem_filter.mpr ⟨hb',h.trans he⟩)⟩

lemma double_ne (i j : D.I) : D.a j ≠ D.a i + D.a i := by
  intro he
  have h := D.pair_bound (D.rt_a j) (D.rt_a i)
  have h' := D.pair_eq (D.rt_a j) (D.rt_a i)
  have hp := D.rt_pos (D.rt_a i)
  have hc : D.pair (D.a j) (D.a i) = 4 := by
    apply mul_right_cancel₀ hp.ne'
    rw [h',he,B_add]
    ring
  omega

lemma double_unique (i b c : D.I) (hb : D.B (D.a b) (D.a b) ≤ D.B (D.a i) (D.a i))
    (hc : D.B (D.a c) (D.a c) ≤ D.B (D.a i) (D.a i))
    (h : D.a b + D.a c = D.a i + D.a i) : b = i ∧ c = i := by
  have ht := congrArg (fun u => D.B u u) h
  rw [B_add,D.B_comm (D.a b) (_+_),B_add,D.B_comm (D.a c) (_+_),B_add,
    D.B_comm (D.a c) (D.a b),B_add,D.B_comm (D.a i) (_+_),B_add] at ht
  have he : D.a b = D.a c := by
    by_contra hn
    have hp := D.rt_pos (D.rt_a b)
    have hq := D.pos _ (sub_ne_zero.mpr hn)
    change 0 < D.B (D.a b - D.a c) (D.a b - D.a c) at hq
    rw [B_sub_self] at hq
    linarith
  rw [he] at h
  have hi : D.a c = D.a i := by
    funext q
    have hh := congrFun h q
    simp only [Pi.add_apply] at hh
    omega
  exact ⟨D.inj (he.trans hi),D.inj hi⟩

lemma extremal_path {z : D.I → k} {i : D.I} (hi : D.Extremal z i) (p : List D.I)
    (hp : ∀ b ∈ p, z b ≠ 0) (hs : (p.map D.a).sum = D.a i + D.a i) :
    ∀ b ∈ p, b = i := by
  rcases p with _|⟨b,_|⟨c,p⟩⟩
  · simp
  · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at hs
    exact False.elim (D.double_ne i b hs)
  have hb := hi.2 b (hp b (by simp))
  have hc := hi.2 c (hp c (by simp))
  have ht := congrArg D.ht hs
  simp only [List.map_cons,List.sum_cons,ht_add] at ht
  rcases p with _|⟨d,p⟩
  · simp only [List.map_nil,List.sum_nil,ht_zero] at ht
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at hs
    obtain ⟨rfl,rfl⟩ := D.double_unique i b c (hb.2 (by omega)) (hc.2 (by omega)) hs
    simp
  · simp only [List.map_cons,List.sum_cons,ht_add] at ht
    have := D.ht_list_nonneg p
    have := D.ht_a d
    omega

end WJS.Data
