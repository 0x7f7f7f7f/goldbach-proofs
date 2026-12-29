import Conjectures.LanglandsBridges.CubicProfileEndpointRanks.Hub
import Conjectures.LanglandsBridges.CubicProfileEndpointRanks.Words

section
/- Right-nested commutators expand into signed sums of words.  The argument
   of the functional below lists the leaves in chronological (reverse) order. -/
noncomputable section
namespace EPR.Dyn
variable {α K : Type} [Field K]

def expansion : List α → (List α → K) → K
  | [], _ => 0
  | [a], f => f [a]
  | a :: b :: l, f =>
    expansion (b::l) (fun w => f (w ++ [a])) -
      (-1:K) ^ (b::l).length * expansion (b::l) (fun w => f (a::w))

theorem expansion_cons (a : α) {l : List α} (hl : l ≠ []) (f : List α → K) :
    expansion (a::l) f = expansion l (fun w => f (w ++ [a])) -
      (-1:K)^l.length * expansion l (fun w => f (a::w)) := by
  cases l with
  | nil => contradiction
  | cons i l => rfl

theorem expansion_last {l : List α} (hl : l ≠ []) (a : α) (f : List α → K) :
    expansion (l ++ [a]).reverse f = expansion l.reverse (fun w => f (w ++ [a])) -
      (-1:K)^l.length * expansion l.reverse (fun w => f (a::w)) := by
  rw [List.reverse_append, List.reverse_singleton, List.singleton_append,
    expansion_cons a (by simpa using hl), List.length_reverse]

theorem expansion_congr {l : List α} {f h : List α → K}
    (hf : ∀ t, t.Perm l → f t = h t) : expansion l f = expansion l h := by
  induction l generalizing f h with
  | nil => rfl
  | cons i l ih =>
    by_cases hl : l = []
    · subst l
      exact hf _ (List.Perm.refl _)
    rw [expansion_cons i hl, expansion_cons i hl]
    have he : expansion l (fun w => f (w ++ [i])) = expansion l (fun w => h (w ++ [i])) :=
      ih (fun t ht => hf _ (List.perm_append_comm.trans (ht.cons _)))
    have he' : expansion l (fun w => f (i::w)) = expansion l (fun w => h (i::w)) :=
      ih (fun t ht => hf _ (ht.cons _))
    rw [he, he']

variable {D : Type} [Ring D] [Algebra K D]

theorem comb_read (X : U → D) (c : α → U) (F : D →ₗ[K] K) (l : List α) :
    F (comb X (l.map c)) = expansion l (fun t => F (word X (t.reverse.map c))) := by
  induction l generalizing F with
  | nil => simp [comb, expansion]
  | cons i l ih =>
    cases l with
    | nil => simp [comb, expansion, word]
    | cons j l =>
      let v := j :: l
      let FL := F.comp (LinearMap.mulLeft K (X (c i)))
      let FR := F.comp (LinearMap.mulRight K (X (c i)))
      have hl : FL (comb X (v.map c)) =
          expansion v (fun t => F (word X ((t ++ [i]).reverse.map c))) := by
        rw [ih]
        congr 1
        funext t
        simp only [FL, LinearMap.comp_apply, LinearMap.mulLeft_apply, List.reverse_append,
          List.reverse_singleton, List.singleton_append, List.map_cons, word_cons]
      have hr : FR (comb X (v.map c)) =
          expansion v (fun t => F (word X ((i::t).reverse.map c))) := by
        rw [ih]
        congr 1
        funext t
        simp only [FR, LinearMap.comp_apply, LinearMap.mulRight_apply, List.reverse_cons,
          List.map_append, word_append]
        simp [word]
      have hn (n : ℕ) (x : D) : F ((-1:D)^n * x) = (-1:K)^n * F x := by
        simpa [Algebra.smul_def] using F.map_smul ((-1:K)^n) x
      rw [expansion_cons i (by simp), List.map_cons, List.map_cons, comb, map_sub, hn]
      rw [← List.map_cons, List.length_map]
      exact congrArg₂ (· - ·) hl (congrArg ((-1:K)^v.length * ·) hr)

end EPR.Dyn
end
end

section
/- The Jacobi (fork) identity moves a distinguished vertex from the
   beginning of a chronological comb to its end, with a controlled sign. -/
noncomputable section
namespace EPR.Dyn
open OS
variable {K : Type} [Field K] {r j : ℕ} {f : List (G r) → K}

theorem after (hf : f ∈ edge j) (p : G r) :
    (fun H => f (p::H)) ∈ edge (j-1) := by
  rw [← edgeOn_univ] at hf
  exact edgeOn_le_edge _ _ (edgeOn_cons hf p)

theorem after_list (hf : f ∈ edge j) (L : List (G r)) :
    (fun H => f (L ++ H)) ∈ edge (j-L.length) := by
  induction L generalizing j f with
  | nil => simpa
  | cons p L ih =>
    rw [List.length_cons, Nat.add_comm, ← Nat.sub_sub]
    exact ih (after hf p)

theorem switch (hf : f ∈ edge j) {x a : I r} {L : List (I r)} (hx : x ∉ L) (ha : a ∉ L) :
    f ((x,a)::hub x L) = f ((a,x)::hub a L) := by
  have hs : L.map (Equiv.swap a x) = L := by
    refine Eq.trans ?_ (List.map_id L)
    apply List.map_congr_left
    intro i hi
    exact Equiv.swap_apply_of_ne_of_ne (by rintro rfl; contradiction) (by rintro rfl; contradiction)
  have he := edge_swap_first hf a x (hub a L)
  rwa [← hub_map, hs, Equiv.swap_apply_left] at he

theorem sep_hub (hf : f ∈ edge j) {a u v : I r} (hau : a ≠ u) (hav : a ≠ v)
    {L : List (I r)} (hu : u ∉ L) (hv : v ∉ L) (T : List (G r)) :
    f ((u,v)::(hub a L ++ T)) = (-1 : K)^L.length * f (hub a L ++ (u,v)::T) := by
  induction L generalizing f j with
  | nil => simp [hub_nil]
  | cons b L ih =>
    simp only [List.mem_cons, not_or] at hu hv
    obtain ⟨hub',hu⟩ := hu
    obtain ⟨hvb,hv⟩ := hv
    rw [hub_cons, List.cons_append, List.cons_append, edge_sep hf hau.symm hub' hav.symm hvb]
    have he := ih (after hf (a,b)) hu hv
    rw [he, List.length_cons, pow_succ]
    ring

theorem hub_fork (hf : f ∈ edge j) {a x c : I r}
    (hax : a ≠ x) (hac : a ≠ c) (hxc : x ≠ c)
    {L : List (I r)} (hx : x ∉ L) (hc : c ∉ L) (T : List (G r)) :
    f (hub a L ++ (a,x)::(a,c)::T) + (-1 : K)^L.length *
      f ((x,c)::(hub a L ++ (a,x)::T)) = -f (hub a L ++ (a,c)::(a,x)::T) := by
  have h := edge_fork (after_list hf (hub a L)) hax hac hxc T
  rw [sep_hub hf hax hac hx hc, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  exact eq_neg_iff_add_eq_zero.mpr (by linear_combination h)

theorem side (hf : f ∈ edge j) (a x : I r) (L S : List (I r))
    (hn : (a::(L ++ x::S)).Nodup) :
    expansion (a::L).reverse (fun t => f (hub x (t++S))) =
      (-1:K)^L.length * f (hub a (L ++ x::S)) := by
  induction L using List.reverseRecOn generalizing j f S with
  | nil =>
    simp only [List.nil_append,List.nodup_cons,List.mem_cons,not_or] at hn
    simpa only [List.reverse_singleton, expansion, List.singleton_append, hub_cons,
      List.length_nil, pow_zero, one_mul, List.nil_append] using switch hf hn.2.1 hn.1.2
  | append_singleton L c ih =>
    simp only [List.append_assoc,List.singleton_append] at hn
    have hn' : (a::(L ++ x::c::S)).Nodup :=
      ((List.Perm.swap x c S).append_left L).cons a |>.nodup_iff.mp hn
    have hn'' : (a::(L ++ x::S)).Nodup := by
      have hb : (x::S).Sublist (c::x::S) := List.Sublist.cons _ (List.Sublist.refl _)
      exact hn.sublist ((hb.append_left L).cons_cons _)
    have ha := List.nodup_cons.mp hn
    have hb := List.nodup_append.mp ha.2
    have hax : a ≠ x := by intro h; exact ha.1 (by simp [h])
    have hac : a ≠ c := by intro h; exact ha.1 (by simp [h])
    have hxc : x ≠ c := by
      intro h
      exact hb.2.1.notMem (by simp [h])
    have hx : x ∉ L := fun h => hb.2.2 _ h _ (by simp) rfl
    have hc : c ∉ L := fun h => hb.2.2 _ h _ (by simp) rfl
    rw [← List.cons_append, expansion_last (by simp)]
    simp only [List.append_assoc, List.cons_append, List.length_cons, List.length_append, List.nil_append, List.length_nil]
    have h₁ := ih hf (c::S) hn'
    have h₂ := ih (after hf (x,c)) S hn''
    rw [h₁]
    have hh : expansion (a::L).reverse (fun w => f (hub x (c::(w++S)))) =
        (-1 : K)^L.length * f ((x,c)::hub a (L++x::S)) := h₂
    rw [hh]
    simp only [hub_append,hub_cons,pow_succ]
    have h₃ := hub_fork hf hax hac hxc hx hc (hub a S)
    linear_combination (-1:K)^L.length * h₃

end EPR.Dyn
end
end

section
/- The Dynkin operator on chronological readings has eigenvalue the number
   of vertices, also when two of their assigned colours coincide. -/
noncomputable section
namespace EPR.Dyn
open OS
variable {K : Type} [Field K] {r j : ℕ} {f : List (G r) → K}

theorem view_aux (hf : f ∈ edge j) (a : I r) (L S : List (I r))
    (hn : (a::(L ++ S)).Nodup) :
    expansion (a::L).reverse (fun t => view f (t++S)) =
      ((L.length:K)+1) * f (hub a (L++S)) := by
  induction L using List.reverseRecOn generalizing S with
  | nil => simp [expansion,view]
  | append_singleton L c ih =>
    simp only [List.append_assoc, List.singleton_append] at hn
    rw [← List.cons_append, expansion_last (by simp)]
    simp only [List.append_assoc, List.cons_append, List.length_cons, List.length_append,
      List.nil_append, List.length_nil, Nat.cast_add, Nat.cast_one]
    rw [ih (c::S) hn]
    have hs : expansion (a::L).reverse (fun w => view f (c::(w++S))) =
        (-1:K)^L.length * f (hub a (L ++ c::S)) := side hf a c L S hn
    rw [hs, ← mul_assoc, pow_succ, mul_right_comm _ (-1:K) ((-1:K)^L.length), ← mul_pow, neg_one_mul, neg_neg, one_pow]
    ring

theorem view_expansion (hf : f ∈ edge j) (t : List (I r)) (ht : t.Nodup) :
    expansion t.reverse (view f) = (t.length:K) * view f t := by
  cases t with
  | nil => simp [expansion]
  | cons a L =>
    rw [view]
    simpa only [List.append_nil, List.length_cons, Nat.cast_add, Nat.cast_one]
      using view_aux hf a L [] (by simpa using ht)

variable {D : Type} [Ring D] [Algebra K D]

theorem scale (X : U → D) {Z : Y K r} (hZ : mixed (ones r) Z)
    (F : D →ₗ[K] K) (hF : ∀ l, F (word X l) = alpha Z l)
    (l : List U) (hl : l.length = r) :
    F (comb X l) = (r:K) * alpha Z l := by
  let c := slot l hl
  let t := List.finRange r
  have ht : t.Nodup := List.nodup_finRange _
  have ht' : t.length = r := List.length_finRange
  have e : t.map c = l := slot_range l hl
  rw [← e, comb_read, alpha_read_rev hZ c t ht ht']
  have h : expansion t (fun v => F (word X (v.reverse.map c))) =
      expansion t (fun v => view (Z (w₁ ∘ c)) v) := by
    apply expansion_congr
    intro v hv
    rw [hF, alpha_read hZ c v (hv.nodup_iff.mpr ht) (hv.length_eq.trans ht')]
  rw [h]
  simpa only [List.reverse_reverse, List.length_reverse, ht'] using
    view_expansion (hZ.2.1.1 (w₁ ∘ c)) t.reverse (by simpa using ht)

end EPR.Dyn
end
end

section
/- A word functional satisfying the quadratic relations in every context
   descends to the universal algebra. This uses the action by translation
   on these functionals, so no extra presentation assumptions are needed. -/
noncomputable section
namespace EPR.Dyn
open OS
variable (K : Type) [Field K]

def good : Submodule K (List U → K) := by
  refine ⟨⟨⟨{f | ∀ l m, ∃ p : U → K, ∀ i j, f (l ++ i::j::m) + f (l ++ j::i::m) =
    ∑ t : U, (C i j t : K) * p t}, ?_⟩, fun _ _ => ⟨0, fun _ _ => by simp⟩⟩, ?_⟩
  · intro f g hf hg l m
    obtain ⟨p,hp⟩ := hf l m
    obtain ⟨q,hq⟩ := hg l m
    refine ⟨p+q, fun i j => ?_⟩
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, ← hp, ← hq]
    ring
  · intro c f hf l m
    obtain ⟨p,hp⟩ := hf l m
    refine ⟨c • p, fun i j => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_add, hp, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => mul_left_comm _ _ _

def shift (i : U) : Module.End K (good K) where
  toFun f := ⟨fun l => f.val (l++[i]), by
    intro l m
    simpa only [List.append_assoc, List.cons_append] using f.property l (m++[i])⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def point (f : good K) (l : List U) : Module.End K (good K) →ₗ[K] K where
  toFun F := (F f).val l
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem shift_letters : Letters K (shift K) := by
  apply letters_iff.mpr
  intro i j
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  funext l
  change point K f l (shift K i * shift K j + shift K j * shift K i) =
    point K f l (∑ t : U, (C i j t : K) • quadratic (shift K) t)
  have heval (x y : U) : point K f l (shift K x * shift K y + shift K y * shift K x) =
      f.val (l ++ [x,y]) + f.val (l ++ [y,x]) := by
    change f.val ((l++[x])++[y]) + f.val ((l++[y])++[x]) = _
    simp only [List.append_assoc, List.singleton_append]
  rw [heval, map_sum]
  obtain ⟨p,hp⟩ := f.property l []
  refine Eq.trans (hp i j) (Finset.sum_congr rfl ?_)
  intro t _
  rw [map_smul, quadratic, heval]
  have he := hp (recL t) (recR t)
  simp only [C_dual, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] at he
  exact congrArg ((C i j t : K) * ·) he.symm

variable {K} {D : Type} [Ring D] [Algebra K D] {r : ℕ}

def functor (Z : mixedSpace K (ones r)) : good K :=
  ⟨alpha Z.val, alpha_relation ((mem_mixedSpace _).mp Z.property)⟩

def desc (φ : D →ₐ[K] Module.End K (good K)) (Z : mixedSpace K (ones r)) : D →ₗ[K] K :=
  (point K (functor Z) []).comp φ.toLinearMap

theorem desc_word {X : U → D} (φ : D →ₐ[K] Module.End K (good K))
    (hφ : ∀ i, φ (X i) = shift K i) (Z : mixedSpace K (ones r)) (l : List U) :
    desc φ Z (word X l) = alpha Z.val l := by
  suffices he : ∀ m, (φ (word X l) (functor Z)).val m = alpha Z.val (m++l) from
    he []
  induction l with
  | nil => intro m; simp [word, functor]
  | cons i l ih =>
    intro m
    rw [word_cons, map_mul, hφ, mul_apply_eq_comp]
    change (φ (word X l) (functor Z)).val (m++[i]) = _
    rw [ih, List.append_assoc, List.singleton_append]

end EPR.Dyn
end
end

section
noncomputable section
namespace EPR.Dyn
open OS
variable {K D : Type} [Field K] [Ring D] [Algebra K D] {r : ℕ}

def restrict (X : U → D) (φ : D →ₐ[K] Module.End K (good K)) :
    mixedSpace K (ones r) →ₗ[K] Module.Dual K ↥(lies K X r) where
  toFun Z := (desc φ Z).comp (lies K X r).subtype
  map_add' Z W := by
    apply LinearMap.ext
    intro x
    have he : functor (Z + W) = functor Z + functor W :=
      Subtype.ext (funext (alpha_add _ _))
    change (φ x.val (functor (Z+W))).val [] =
      (φ x.val (functor Z)).val [] + (φ x.val (functor W)).val []
    rw [he,map_add]
    rfl
  map_smul' c Z := by
    apply LinearMap.ext
    intro x
    have he : functor (c • Z) = c • functor Z := Subtype.ext (funext (alpha_smul _ _))
    change (φ x.val (functor (c • Z))).val [] = c • (φ x.val (functor Z)).val []
    rw [he,map_smul]
    rfl

theorem dims_upper [CharZero K] (X : U → D) (hX : Universal K X) {r : ℕ} (hr : 2 ≤ r) :
    dims K r ≤ Module.finrank K ↥(lies K X r) := by
  obtain ⟨φ,hφ⟩ := hX.2 _ (shift K) (shift_letters K)
  have hi : Function.Injective (restrict (r := r) X φ) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro Z hZ
    apply Subtype.ext
    have hm := (mem_mixedSpace _).mp Z.property
    apply alpha_zero hr hm
    intro l
    by_cases hl : l.length = r
    · have hc : comb X l ∈ lies K X r := Submodule.subset_span ⟨l,hl,rfl⟩
      have he : desc φ Z (comb X l) = 0 := DFunLike.congr_fun hZ ⟨_,hc⟩
      rw [scale X hm _ (desc_word φ hφ Z) l hl] at he
      exact (mul_eq_zero.mp he).resolve_left (Nat.cast_ne_zero.mpr (by omega))
    · exact alpha_vanish _ hl
  let := lies_module_finite K X r
  simpa only [dims,Subspace.dual_finrank_eq] using LinearMap.finrank_le_finrank_of_injective hi

end EPR.Dyn
end
end
