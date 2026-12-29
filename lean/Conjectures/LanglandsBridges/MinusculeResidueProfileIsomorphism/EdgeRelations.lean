import Conjectures.LanglandsBridges.MinusculeResidueProfileIsomorphism.Coordinates

/- Contraction words, their local relations and reconstruction at a vertex. -/

noncomputable section
open scoped Classical
namespace MinRes.EdgeOps

variable {K : Type} [Field K] {r : ℕ}

abbrev Words (r : ℕ) := List (G r)

def del (a : G r → K) (f : Words r → K) (w : Words r) : K :=
  ∑ j : Fin w.length, (-1 : K) ^ j.val * a (w.get j) * f (w.eraseIdx j.val)

theorem del_nil (a : G r → K) (f : Words r → K) : del a f [] = 0 := by
  simp [del]

theorem del_cons (a : G r → K) (f : Words r → K) (e : G r) (w : Words r) :
    del a f (e :: w) = a e * f w - del a (fun t => f (e :: t)) w := by
  simp [del, Fin.sum_univ_succ, pow_succ, sub_eq_add_neg, Finset.sum_neg_distrib]

theorem del_subF (a : G r → K) (f g : Words r → K) (w : Words r) :
    del a (fun t => f t - g t) w = del a f w - del a g w := by
  simp only [del, mul_sub, Finset.sum_sub_distrib]

theorem del_mulF (a : G r → K) (k : K) (f : Words r → K) (w : Words r) :
    del a (fun t => k * f t) w = k * del a f w := by
  simp only [del, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem del_addA (a b : G r → K) (f : Words r → K) :
    del (a + b) f = del a f + del b f := by
  funext w
  simp only [del, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

theorem del_zeroA (f : Words r → K) : del 0 f = 0 := by
  funext w
  simp [del]

theorem del_anti (a b : G r → K) (f : Words r → K) :
    del a (del b f) = -del b (del a f) := by
  funext w
  simp only [Pi.neg_apply]
  induction w generalizing f with
  | nil => simp [del_nil]
  | cons e w ih =>
    simp only [del_cons, del_subF, del_mulF]
    rw [ih (fun t => f (e :: t))]
    ring

theorem del_map (a : G r → K) (f : Words r → K) (φ : G r → G r) :
    del a f ∘ List.map φ = del (a ∘ φ) (f ∘ List.map φ) := by
  funext w
  induction w generalizing f with
  | nil => simp [del_nil]
  | cons e w ih =>
    simp only [Function.comp_apply, List.map_cons, del_cons]
    simpa only [Function.comp_def, List.map_cons] using congrArg
      (fun t => a (φ e) * f (List.map φ w) - t) (ih (fun t => f (φ e :: t)))


def rho (p : G r) (u : I r) : I r := if u = p.2 then p.1 else u

abbrev lab (p : G r) : G r → G r := Prod.map (rho p) (rho p)

def wt (p e : G r) : K := if p.1 ≠ p.2 ∧ (e = p ∨ e = p.swap) then 1 else 0

def evw (H : Words r) (w : Words r) : K := eval w H

theorem evw_cons (p : G r) (H : Words r) :
    evw (K := K) (p :: H) = drop p (evw H) := rfl

theorem drop_del (p : G r) (f : Words r → K) :
    drop p f = del (wt p) (f ∘ List.map (lab p)) := by
  funext w
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : p.1 ≠ p.2 ∧ (w.get j = p ∨ w.get j = p.swap)
  · simp only [ite_eq_left h, wt, mul_one, Function.comp_apply]
    rfl
  · simp only [ite_eq_right h, wt, mul_zero, zero_mul]

theorem drop_comp (p q : G r) (f : Words r → K) :
    drop p (drop q f) = del (wt p) (del (wt q ∘ lab p) (f ∘ List.map (lab q ∘ lab p))) := by
  rw [drop_del p, drop_del q, del_map]
  simp only [Function.comp_def, List.map_map]

theorem del_addF (a : G r → K) (f g : Words r → K) :
    del a (f + g) = del a f + del a g := by
  funext w
  simp only [del, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem del_zeroF (a : G r → K) : del a 0 = 0 := by
  funext w
  simp [del]

theorem drop_loop (i : I r) (f : Words r → K) : drop (i,i) f = 0 := by
  funext w
  simp [drop]

theorem eval_cons (w H : Words r) (p : G r) :
    eval (K := K) w (p :: H) = drop p (evw H) w := rfl

theorem wt_perm (σ : Equiv.Perm (I r)) (p : G r) :
    wt (K := K) (Prod.map σ σ p) ∘ Prod.map σ σ = wt p := by
  funext e
  rcases p with ⟨a,b⟩
  rcases e with ⟨u,v⟩
  simp [wt]

theorem rho_perm (σ : Equiv.Perm (I r)) (p : G r) :
    rho (Prod.map σ σ p) ∘ σ = σ ∘ rho p := by
  funext u
  by_cases h : u = p.2 <;> simp [rho, h]

theorem eval_perm (σ : Equiv.Perm (I r)) (H : Words r) :
    evw (K := K) (H.map (Prod.map σ σ)) ∘ List.map (Prod.map σ σ) = evw H := by
  induction H with
  | nil =>
    funext w
    simp [evw, eval]
  | cons p H ih =>
    rw [List.map_cons, evw_cons, evw_cons, drop_del, drop_del, del_map, wt_perm]
    congr 1
    rw [← ih]
    funext w
    simp only [Function.comp_apply, List.map_map, Prod.map_comp_map, rho_perm]

theorem eval_swap_first (i v : I r) (w H : Words r) :
    eval (K := K) w ((v,i)::H.map (Prod.map (Equiv.swap i v) (Equiv.swap i v))) =
      eval w ((i,v)::H) := by
  have hmap : lab (v,i) = Prod.map (Equiv.swap i v) (Equiv.swap i v) ∘ lab (i,v) := by
    rw [show lab (i,v) = Prod.map (rho (i,v)) (rho (i,v)) from rfl, Prod.map_comp_map]
    have hrho : rho (v,i) = Equiv.swap i v ∘ rho (i,v) := by
      funext u
      by_cases hu : u = i
      · subst u
        simp [rho]
      · by_cases hv : u = v
        · subst u
          simp [rho, hu]
        · simp [rho, Equiv.swap_apply_def,hu,hv]
    exact congrArg (fun m => Prod.map m m) hrho
  have hwt : wt (K := K) (v,i) = wt (i,v) := by
    funext e
    simp [wt, ne_comm, or_comm]
  rw [eval_cons,eval_cons,drop_del,drop_del,hwt]
  have hm : evw (K := K) (H.map (Prod.map (Equiv.swap i v) (Equiv.swap i v))) ∘ List.map (lab (v,i)) =
      evw H ∘ List.map (lab (i,v)) := by
    have eq := congrArg (fun k : Words r → K => k ∘ List.map (lab (i,v)))
      (eval_perm (K := K) (Equiv.swap i v) H)
    simpa only [Function.comp_def, List.map_map, hmap] using eq
  rw [hm]

end MinRes.EdgeOps
end

noncomputable section
open scoped Classical
namespace MinRes
open EdgeOps

variable {K : Type} [Field K] {r : ℕ} {j : ℕ} {S : Finset (I r)} {f : Words r → K}

/-- The edge span with all endpoints restricted to the surviving vertices. -/
def edgeOn (S : Finset (I r)) (j : ℕ) : Submodule K (Words r → K) :=
  Submodule.span K {f : Words r → K | ∃ w : Words r, w.length = j ∧
    (∀ p ∈ w, p.1 ∈ S ∧ p.2 ∈ S) ∧ f = eval w}

theorem edgeOn_univ (j : ℕ) : edgeOn (K := K) (Finset.univ : Finset (I r)) j = edge j := by
  simp [edgeOn,edge]

theorem edgeOn_le_edge (S : Finset (I r)) (j : ℕ) :
    edgeOn (K := K) S j ≤ edge j := by
  apply Submodule.span_mono
  rintro g ⟨w,hw,_,rfl⟩
  exact ⟨w,hw,rfl⟩

theorem edge_swap_first (hf : f ∈ edge j) (i v : I r) (H : Words r) :
    f ((v,i)::H.map (Prod.map (Equiv.swap i v) (Equiv.swap i v))) = f ((i,v)::H) := by
  unfold edge at hf
  induction hf using Submodule.span_induction with
  | mem g hg => obtain ⟨w,_,rfl⟩ := hg; exact eval_swap_first i v w H
  | zero => rfl
  | add f g _ _ ihf ihg => simp only [Pi.add_apply,ihf,ihg]
  | smul a f _ ih => simp only [Pi.smul_apply,ih]

theorem edge_nil_zero (hf : f ∈ edge j) (hj : j ≠ 0) : f [] = 0 := by
  unfold edge at hf
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨w,hw,rfl⟩ := hg
    have hne : w ≠ [] := by rintro rfl; exact hj hw.symm
    simp [eval,hne]
  | zero => rfl
  | add f g _ _ ihf ihg => simp [ihf,ihg]
  | smul a f _ ih => simp [ih]

theorem edgeOn_first_vanish (hf : f ∈ edgeOn S j) (p : G r)
    (h : ¬(p.1 ≠ p.2 ∧ p.1 ∈ S ∧ p.2 ∈ S)) (H : Words r) : f (p::H) = 0 := by
  unfold edgeOn at hf
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨w,_,hs,rfl⟩ := hg
    rw [eval_cons]
    apply Finset.sum_eq_zero
    intro k _
    apply ite_eq_right
    rintro ⟨hne,hk⟩
    have hm := hs _ (List.get_mem w k)
    rcases hk with he | he <;> rw [he] at hm
    · exact h ⟨hne,hm⟩
    · exact h ⟨hne,hm.2,hm.1⟩
  | zero => rfl
  | add f g _ _ ihf ihg => simp [ihf,ihg]
  | smul a f _ ih => simp [ih]

theorem edgeOn_cons (hf : f ∈ edgeOn S j) (p : G r) :
    (fun H => f (p::H)) ∈ edgeOn (S.erase p.2) (j-1) := by
  unfold edgeOn at hf
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨w,hw,hs,rfl⟩ := hg
    have eq : (fun H => eval (K := K) w (p::H)) =
        ∑ k : Fin w.length, if p.1 ≠ p.2 ∧ (w.get k = p ∨ w.get k = p.swap)
          then (-1 : K) ^ k.val • (eval (K := K) ((w.eraseIdx k.val).map (lab p))) else 0 := by
      funext H
      rw [Finset.sum_apply, eval_cons]
      apply Finset.sum_congr rfl
      intro k _
      split <;> rfl
    rw [eq]
    apply Submodule.sum_mem
    intro k _
    split
    · rename_i ha
      have hp := hs _ (List.get_mem w k)
      have hp1 : p.1 ∈ S := by
        rcases ha.2 with he | he <;> rw [he] at hp
        · exact hp.1
        · exact hp.2
      have hm (u : I r) (hu : u ∈ S) : rho p u ∈ S.erase p.2 := by
        by_cases he : u = p.2
        · simp [rho,he,ha.1,hp1]
        · simp [rho,he,hu]
      apply Submodule.smul_mem
      apply Submodule.subset_span
      refine ⟨_,?_,?_,rfl⟩
      · rw [List.length_map, List.length_eraseIdx_of_lt k.isLt, hw]
      · intro e he
        obtain ⟨q,hq,rfl⟩ := List.mem_map.mp he
        have hq' := hs q (List.mem_of_mem_eraseIdx hq)
        exact ⟨hm q.1 hq'.1,hm q.2 hq'.2⟩
    · exact Submodule.zero_mem _
  | zero => exact Submodule.zero_mem _
  | add f g _ _ ihf ihg => exact Submodule.add_mem _ ihf ihg
  | smul a f _ ih => exact Submodule.smul_mem _ a ih

end MinRes
end

noncomputable section
open scoped Classical
namespace MinRes.EdgeOps
variable {K : Type} [Field K] {r : ℕ} {a b i v : I r}

theorem wt_flip (a b : I r) : wt (K := K) (b,a) = wt (a,b) := by
  funext e
  simp [wt,ne_comm,or_comm]

theorem wt_gone (hab : a ≠ b) (i : I r) :
    wt (K := K) (b,i) ∘ lab (a,b) = 0 := by
  funext ⟨u,t⟩
  simp only [Function.comp_apply, wt, lab, Prod.map, rho, Prod.swap, Prod.mk.injEq, Pi.zero_apply]
  grind

theorem wt_sep (hav : a ≠ v) (hai : a ≠ i) (hbv : b ≠ v) (hbi : b ≠ i) :
    wt (K := K) (v,i) ∘ lab (a,b) = wt (v,i) := by
  funext ⟨u,t⟩
  simp only [Function.comp_apply, wt, lab, Prod.map, rho, Prod.swap, Prod.mk.injEq]
  grind

theorem wt_fork (hab : a ≠ b) (hai : a ≠ i) (hbi : b ≠ i) :
    wt (K := K) (a,i) ∘ lab (a,b) = wt (a,i) + wt (b,i) := by
  funext ⟨u,t⟩
  simp only [Function.comp_apply, wt, lab, Prod.map, rho, Prod.swap, Prod.mk.injEq, Pi.add_apply]
  grind

theorem lab_sep (hbv : b ≠ v) (hai : a ≠ i) (hbi : b ≠ i) :
    lab (v,i) ∘ lab (a,b) = lab (a,b) ∘ lab (v,i) := by
  unfold lab
  rw [Prod.map_comp_map, Prod.map_comp_map]
  apply congrArg (fun m => Prod.map m m)
  funext u
  simp only [rho,Function.comp_apply]
  grind

theorem lab_fork (hba : b ≠ a) (hai : a ≠ i) :
    lab (a,i) ∘ lab (a,b) = lab (a,b) ∘ lab (a,i) := by
  unfold lab
  rw [Prod.map_comp_map, Prod.map_comp_map]
  apply congrArg (fun m => Prod.map m m)
  funext u
  simp only [rho,Function.comp_apply]
  grind

theorem lab_chain (hai : a ≠ i) (hbi : b ≠ i) :
    lab (a,i) ∘ lab (a,b) = lab (a,b) ∘ lab (b,i) := by
  unfold lab
  rw [Prod.map_comp_map, Prod.map_comp_map]
  apply congrArg (fun m => Prod.map m m)
  funext u
  simp only [rho,Function.comp_apply]
  grind

theorem drop_gone (hab : a ≠ b) (i : I r) (f : Words r → K) :
    drop (a,b) (drop (b,i) f) = 0 := by
  rw [drop_comp, wt_gone hab i, del_zeroA, del_zeroF]

theorem drop_sep (hav : a ≠ v) (hai : a ≠ i) (hbv : b ≠ v) (hbi : b ≠ i) (f : Words r → K) :
    drop (a,b) (drop (v,i) f) = -drop (v,i) (drop (a,b) f) := by
  rw [drop_comp,drop_comp,wt_sep hav hai hbv hbi,wt_sep hav.symm hbv.symm hai.symm hbi.symm,
    lab_sep hbv hai hbi,del_anti]

theorem drop_fork (hab : a ≠ b) (hai : a ≠ i) (hbi : b ≠ i) (f : Words r → K) :
    drop (a,b) (drop (a,i) f) = -drop (a,i) (drop (a,b) f) - drop (b,i) (drop (a,b) f) := by
  have hw : wt (K := K) (a,b) ∘ lab (b,i) = wt (a,b) + wt (a,i) := by
    rw [← wt_flip a b, wt_fork hbi hab.symm hai.symm,wt_flip a i]
  simp only [drop_comp, wt_fork hab hai hbi, wt_fork hai hab hbi.symm, hw, wt_flip b i,
    ← lab_fork hab.symm hai, ← lab_chain hai hbi, del_addA,del_addF]
  rw [del_anti (wt (a,b)) (wt (a,i)), del_anti (wt (a,b)) (wt (b,i)),
    del_anti (wt (a,i)) (wt (b,i))]
  abel

end MinRes.EdgeOps
end

noncomputable section
open scoped Classical
namespace MinRes
open EdgeOps

variable {K : Type} [Field K] {r : ℕ} {j : ℕ} {S : Finset (I r)} {f : Words r → K}
variable {a b v i : I r}

theorem edge_perm (hf : f ∈ edge j) (σ : Equiv.Perm (I r)) :
    (fun H => f (H.map (Prod.map σ σ))) ∈ edge j := by
  unfold edge at hf
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨w,hw,rfl⟩ := hg
    apply Submodule.subset_span
    refine ⟨w.map (Prod.map σ.symm σ.symm), by rw [List.length_map,hw], ?_⟩
    funext H
    have he := congrFun (eval_perm (K := K) σ H) (w.map (Prod.map σ.symm σ.symm))
    simpa [Function.comp_apply,List.map_map,Prod.map_comp_map, evw] using he
  | zero => exact Submodule.zero_mem _
  | add f g _ _ ihf ihg => exact Submodule.add_mem _ ihf ihg
  | smul c f _ ih => exact Submodule.smul_mem _ c ih

theorem edge_sep (hf : f ∈ edge j) (hav : a ≠ v) (hai : a ≠ i) (hbv : b ≠ v)
    (hbi : b ≠ i) (H : Words r) :
    f ((a,b)::(v,i)::H) = -f ((v,i)::(a,b)::H) := by
  unfold edge at hf
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨w,_,rfl⟩ := hg
    exact congrFun (drop_sep hav hai hbv hbi (evw H)) w
  | zero => simp
  | add f g _ _ ihf ihg => simp only [Pi.add_apply,ihf,ihg]; ring
  | smul c f _ ih => simp [ih]

theorem edge_fork (hf : f ∈ edge j) (hab : a ≠ b) (hai : a ≠ i) (hbi : b ≠ i)
    (H : Words r) :
    f ((a,b)::(a,i)::H) = -f ((a,i)::(a,b)::H) - f ((b,i)::(a,b)::H) := by
  unfold edge at hf
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨w,_,rfl⟩ := hg
    exact congrFun (drop_fork hab hai hbi (evw H)) w
  | zero => simp
  | add f g _ _ ihf ihg => simp only [Pi.add_apply,ihf,ihg]; ring
  | smul c f _ ih => simp [ih,mul_sub]

theorem edge_gone (hf : f ∈ edge j) (hab : a ≠ b) (i : I r) (H : Words r) :
    f ((a,b)::(b,i)::H) = 0 := by
  unfold edge at hf
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨w,_,rfl⟩ := hg
    exact congrFun (drop_gone hab i (evw H)) w
  | zero => rfl
  | add f g _ _ ihf ihg => simp [ihf,ihg]
  | smul c f _ ih => simp [ih]

theorem edgeOn_first_zero (hs : 2 ≤ S.card) (hf : f ∈ edgeOn S (S.card-1))
    (i : I r) (hi : i ∈ S) (h : ∀ v : I r, v ≠ i → ∀ H, f ((v,i)::H) = 0) :
    f = 0 := by
  funext H
  induction H generalizing S f with
  | nil => exact edge_nil_zero (edgeOn_le_edge _ _ hf) (by omega)
  | cons p H ih =>
    rcases p with ⟨a,b⟩
    by_cases hp : a ≠ b ∧ a ∈ S ∧ b ∈ S
    · obtain ⟨hab,ha,hb⟩ := hp
      have he := edgeOn_le_edge _ _ hf
      by_cases hbi : b = i
      · subst b; exact h a hab H
      by_cases hai : a = i
      · subst a; rw [← edge_swap_first he i b H]; exact h b hbi _
      have hf' := edgeOn_cons hf (a,b)
      change (fun t => f ((a,b)::t)) ∈ edgeOn (S.erase b) (S.card-1-1) at hf'
      rw [← Finset.card_erase_of_mem hb] at hf'
      have hi' : i ∈ S.erase b := Finset.mem_erase.mpr ⟨Ne.symm hbi,hi⟩
      have hs' : 2 ≤ (S.erase b).card := Finset.one_lt_card.mpr
        ⟨a,Finset.mem_erase.mpr ⟨hab,ha⟩,i,hi',hai⟩
      apply ih hs' hf' hi'
      intro v hvi t
      by_cases hvb : b = v
      · subst v; exact edge_gone he hab i t
      by_cases hva : a = v
      · subst v
        simp only [edge_fork he hab hai hbi t, h a hai, h b hbi,neg_zero,sub_zero]
      · simp only [edge_sep he hva hai hvb hbi t, h v hvi, neg_zero]
    · exact edgeOn_first_vanish hf (a,b) hp H

theorem edge_first_zero (hr : 2 ≤ r) (hf : f ∈ edge (r-1)) (i : I r)
    (h : ∀ v : I r, v ≠ i → ∀ H, f ((i,v)::H) = 0) : f = 0 := by
  have hc : (Finset.univ : Finset (I r)).card = r := Finset.card_fin _
  refine edgeOn_first_zero (S := Finset.univ) (by rw [hc]; exact hr)
    (by rw [edgeOn_univ,hc]; exact hf) i (Finset.mem_univ _) ?_
  intro v hvi H
  rw [← edge_swap_first hf v i H]
  exact h v hvi _

theorem edge_after_first_zero (hf : f ∈ edge (r-1)) (p : G r) (i : I r)
    (hp : p.1 ≠ p.2) (ha : p.1 ≠ i) (hb : p.2 ≠ i)
    (h : ∀ v, v ≠ i → ∀ H, f (p::(v,i)::H) = 0) : ∀ H, f (p::H) = 0 := by
  have hi : i ∈ (Finset.univ.erase p.2 : Finset (I r)) :=
    Finset.mem_erase.mpr ⟨hb.symm,Finset.mem_univ _⟩
  have hs : 2 ≤ (Finset.univ.erase p.2 : Finset (I r)).card := Finset.one_lt_card.mpr
    ⟨p.1,Finset.mem_erase.mpr ⟨hp,Finset.mem_univ _⟩,i,hi,ha⟩
  have h' : (fun H => f (p::H)) ∈ edgeOn (Finset.univ.erase p.2)
      ((Finset.univ.erase p.2 : Finset (I r)).card - 1) := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
    exact edgeOn_cons (by rw [edgeOn_univ]; exact hf) _
  exact fun H => congrFun (edgeOn_first_zero hs h' i hi h) H

end MinRes
end

noncomputable section
open scoped Classical
namespace MinRes
open EdgeOps

variable {K : Type} [Field K] {r : ℕ} {j : ℕ} {f : Words r → K}
variable {u v i : I r}

theorem eval_star_lift (w : Words r)
    (hs : ∀ p ∈ w, p.1 ∈ (Finset.univ.erase i : Finset (I r)) ∧ p.2 ∈ Finset.univ.erase i)
    (hu : u ≠ i) (hv : v ≠ i) (H : Words r) :
    eval (K := K) ((v,i)::w) ((u,i)::H) = if u=v then eval w H else 0 := by
  have hw (a : I r) (ha : a ∈ (Finset.univ.erase i : Finset (I r))) :
      rho (u,i) a = a := by simp [rho,(Finset.mem_erase.mp ha).1]
  have hm : w.map (lab (u,i)) = w := by
    conv => rhs; rw [← List.map_id w]
    apply List.map_congr_left
    intro p hp
    have hh := hs _ hp
    exact Prod.ext (hw _ hh.1) (hw _ hh.2)
  have hz (F : Words r → K) : del (wt (u,i)) F w = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    have hp := hs _ (List.get_mem w k)
    have ha := (Finset.mem_erase.mp hp.1).1
    have hb := (Finset.mem_erase.mp hp.2).1
    have ht : wt (K := K) (u,i) (w.get k) = 0 := by
      unfold wt
      apply ite_eq_right
      rintro ⟨_,he | he⟩
      · exact hb (congrArg Prod.snd he)
      · exact ha (congrArg Prod.fst he)
    rw [ht, mul_zero,zero_mul]
  rw [eval_cons,drop_del,del_cons,hz,sub_zero,Function.comp_apply,hm]
  by_cases he : u = v
  · subst u; simp [wt,hv,evw]
  · simp [wt,he,Ne.symm he,hv]

theorem edge_lift_one (hv : v ≠ i) (hf : f ∈ edgeOn (Finset.univ.erase i) j) :
    ∃ g ∈ edge (j+1), ∀ u, u ≠ i → ∀ H, g ((u,i)::H) = if u=v then f H else 0 := by
  unfold edgeOn at hf
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨w,hw,hs,rfl⟩ := hg
    refine ⟨eval ((v,i)::w),Submodule.subset_span ⟨_,?_,rfl⟩,?_⟩
    · rw [List.length_cons,hw]
    · exact fun _ hu H => eval_star_lift w hs hu hv H
  | zero => exact ⟨0,Submodule.zero_mem _,by simp⟩
  | add f g _ _ ihf ihg =>
    obtain ⟨F,hF,hF'⟩ := ihf
    obtain ⟨G',hG,hG'⟩ := ihg
    refine ⟨F + G',Submodule.add_mem _ hF hG,?_⟩
    intro u hu H
    simp only [Pi.add_apply,hF' u hu H,hG' u hu H]
    split <;> simp
  | smul c f _ ih =>
    obtain ⟨F,hF,hF'⟩ := ih
    refine ⟨c • F,Submodule.smul_mem _ _ hF,?_⟩
    intro u hu H
    simp only [Pi.smul_apply,hF' u hu H]
    split <;> simp

theorem edge_lift (i : I r) (F : I r → Words r → K)
    (h : ∀ v, v ≠ i → F v ∈ edgeOn (Finset.univ.erase i) j) :
    ∃ f ∈ edge (j+1), ∀ v : I r, v ≠ i → ∀ H, f ((v,i)::H) = F v H := by
  have one (v : I r) : ∃ g ∈ edge (j+1), ∀ u, u ≠ i → ∀ H,
      g ((u,i)::H) = if u=v then F v H else 0 := by
    by_cases hv : v = i
    · subst v
      refine ⟨0,Submodule.zero_mem _,?_⟩
      intro u hu H
      simp [hu]
    exact edge_lift_one hv (h v hv)
  choose g hg he using one
  refine ⟨∑ v, g v,Submodule.sum_mem _ (fun v _ => hg v),?_⟩
  intro v hv H
  simp [Finset.sum_apply, fun u => he u v hv H]

end MinRes
end
