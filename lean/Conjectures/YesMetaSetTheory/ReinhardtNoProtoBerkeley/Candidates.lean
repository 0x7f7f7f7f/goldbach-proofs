import Conjectures.YesMetaSetTheory.ReinhardtNoProtoBerkeley.Thin

namespace Bk
noncomputable section
variable {V : Type} [ZF V]

def Pass (h s t : V) : Prop :=
  ∀ n, n ∈ omega V → movedSet t h ∉ app s n

def Respects (θ G k t : V) : Prop :=
  ∀ s, s ∈ arena θ → app t s = s → app (app G k) s ∈ k →
    app t (app (app G k) s) = app (app G k) s

def Good (θ G h t : V) : Prop :=
  (∀ x, x ∈ h → app t x ∈ h ∧ (x = app t x ∨ x ∈ app t x)) ∧
  (∀ k, k ∈ h → app t k = k → Tests θ k t ∧ Respects θ G k t)

def witnesses (θ G h s : V) : V :=
  sep h (fun x => ∃ t, t ∈ funcs (arena θ) (arena θ) ∧
    Good θ G h t ∧ Pass h s t ∧ app t x ≠ x)

def first (a : V) : V := desc (fun x => x ∈ a ∧ ∀ y, y ∈ a → x ⊆ y)

def makeRow (θ h G : V) : V :=
  graph (arena θ) (fun s => first (witnesses θ G h s))

def record (θ : V) : V := recGraph θ (fun x y => x ∈ y) (makeRow θ)

section Formulas
variable {Γ : Ctx V} {a h s t G : Γ.I → V}
theorem Pass_df (dh : DT Γ h) (ds : DT Γ s) (dt : DT Γ t) :
    DP Γ (fun i => Pass (h i) (s i) (t i)) := by
  unfold Pass
  exact (DP.all (DP.imp (DP.mem DT.last (DT.par (omega V))) (DP.neg (DP.mem (movedSet_df (DT.old dt) (DT.old dh)) (app_df (DT.old ds) DT.last)))))

theorem base_df (da : DT Γ a) : DT Γ (fun i => base (a i)) := by
  unfold base
  exact (bin_df da (DT.par (omega V)))
theorem shelf_df (da : DT Γ a) : DT Γ (fun i => shelf (a i)) := by
  unfold shelf
  exact (pow_df (pow_df (base_df da)))
theorem arena_df (da : DT Γ a) : DT Γ (fun i => arena (a i)) := by
  unfold arena
  exact (pow_df (pow_df (pow_df (shelf_df da))))

theorem Respects_df (da : DT Γ a) (dG : DT Γ G) (dh : DT Γ h) (dt : DT Γ t) :
    DP Γ (fun i => Respects (a i) (G i) (h i) (t i)) := by
  unfold Respects
  exact (DP.all (DP.imp (DP.mem DT.last (arena_df (DT.old da))) (DP.imp (DP.eq (app_df (DT.old dt) DT.last) DT.last) (DP.imp (DP.mem (app_df (app_df (DT.old dG) (DT.old dh)) DT.last) (DT.old dh)) (DP.eq (app_df (DT.old dt) (app_df (app_df (DT.old dG) (DT.old dh)) DT.last)) (app_df (app_df (DT.old dG) (DT.old dh)) DT.last))))))

theorem Good_df (da : DT Γ a) (dG : DT Γ G) (dh : DT Γ h) (dt : DT Γ t) :
    DP Γ (fun i => Good (a i) (G i) (h i) (t i)) := by
  unfold Good
  exact (DP.and (DP.all (DP.imp (DP.mem DT.last (DT.old dh)) (DP.and (DP.mem (app_df (DT.old dt) DT.last) (DT.old dh)) (DP.or (DP.eq DT.last (app_df (DT.old dt) DT.last)) (DP.mem DT.last (app_df (DT.old dt) DT.last)))))) (DP.all (DP.imp (DP.mem DT.last (DT.old dh)) (DP.imp (DP.eq (app_df (DT.old dt) DT.last) DT.last) (DP.and (Tests_df (DT.old da) DT.last (DT.old dt)) (Respects_df (DT.old da) (DT.old dG) DT.last (DT.old dt)))))))

theorem witnesses_df (da : DT Γ a) (dG : DT Γ G) (dh : DT Γ h) (ds : DT Γ s) :
    DT Γ (fun i => witnesses (a i) (G i) (h i) (s i)) := by
  unfold witnesses
  exact (sep_df dh (DP.ex (DP.and (DP.mem DT.last (funcs_df (arena_df (DT.old (DT.old da))) (arena_df (DT.old (DT.old da))))) (DP.and (Good_df (DT.old (DT.old da)) (DT.old (DT.old dG)) (DT.old (DT.old dh)) DT.last) (DP.and (Pass_df (DT.old (DT.old dh)) (DT.old (DT.old ds)) DT.last) (DT.ne (app_df DT.last (DT.old DT.last)) (DT.old DT.last)))))))

theorem first_df (da : DT Γ a) : DT Γ (fun i => first (a i)) := by
  unfold first
  exact (desc_df (DP.and (DP.mem DT.last (DT.old da)) (DP.all (DP.imp (DP.mem DT.last (DT.old (DT.old da))) (DT.sub (DT.old DT.last) DT.last)))))

theorem makeRow_df (da : DT Γ a) (dh : DT Γ h) (dG : DT Γ G) :
    DT Γ (fun i => makeRow (a i) (h i) (G i)) := by
  unfold makeRow
  exact (graph_df (arena_df da) (first_df (witnesses_df (DT.old da) (DT.old dG) (DT.old dh) DT.last)))
end Formulas

variable {θ G H h k s t x y a : V}

theorem mem_witnesses : x ∈ witnesses θ G h s ↔ x ∈ h ∧
    ∃ t, t ∈ funcs (arena θ) (arena θ) ∧ Good θ G h t ∧ Pass h s t ∧ app t x ≠ x :=
  mem_sep (by exact (fun {Γ} {x} a => DP.ex (DP.and (DP.mem DT.last (DT.par (funcs (arena θ) (arena θ)))) (DP.and (Good_df (DT.par θ) (DT.par G) (DT.par h) DT.last) (DP.and (Pass_df (DT.par h) (DT.par s) DT.last) (DT.ne (app_df DT.last (DT.old a)) (DT.old a)))))))

theorem first_mem (oh : Ord h) (sub : a ⊆ h) (hn : a ≠ ∅) : first a ∈ a := by
  obtain ⟨z,hz,hmin⟩ := oh.minimal sub hn
  have eq : first a = z := by
    apply desc_eq (p := fun x => x ∈ a ∧ ∀ y, y ∈ a → x ⊆ y) ⟨hz,hmin⟩
    intro w hw
    exact ext fun u => ⟨hw.2 z hz u,hmin w hw.1 u⟩
  rw [eq]
  exact hz

theorem app_eq_on {u v y : V} (he : ∀ z, op y z ∈ u ↔ op y z ∈ v) :
    app u y = app v y := by
  unfold app
  exact congrArg desc (funext fun z => propext (he z))

theorem Good.agree (he : ∀ k, k ∈ h → app G k = app H k)
    (hg : Good θ G h t) : Good θ H h t := by
  refine ⟨hg.1,?_⟩
  intro k hk e
  have r := hg.2 k hk e
  refine ⟨r.1,?_⟩
  unfold Respects
  rw [←he _ hk]
  exact r.2

theorem makeRow_local (ot : Ord θ) : PredLocal θ (fun x y => x ∈ y) (makeRow θ) := by
  intro h hh u v he
  have r : ∀ k, k ∈ h → app u k = app v k :=
    fun k hk => app_eq_on (he k (ot.mem_trans hh hk) hk)
  have eq : ∀ s, witnesses θ u h s = witnesses θ v h s := by
    intro s
    apply ext
    intro x
    rw [mem_witnesses,mem_witnesses]
    constructor
    · rintro ⟨hx,t,ht,g,p,m⟩
      exact ⟨hx,t,ht,Good.agree r g,p,m⟩
    · rintro ⟨hx,t,ht,g,p,m⟩
      exact ⟨hx,t,ht,Good.agree (fun k hk => (r k hk).symm) g,p,m⟩
  exact congrArg (graph (arena θ)) (funext fun s => congrArg first (eq s))

theorem record_spec (ot : Ord θ) (hh : h ∈ θ) (hs : s ∈ arena θ) :
    app (app (record θ) h) s = first (witnesses θ (record θ) h s) := by
  have he : app (record θ) h = makeRow θ h (record θ) :=
    (mem_wfOn θ).rec_eq (by exact (fun {Γ} {x y} a a_1 => DP.mem a a_1)) (by exact (fun {Γ} {x y} a a_1 => makeRow_df (DT.par θ) a a_1)) (makeRow_local ot) hh
  rw [he,makeRow,app_graph (by exact (fun {Γ} {x} a => first_df (witnesses_df (DT.par θ) (DT.par (record θ)) (DT.par h) a))) hs]

theorem record_witness (ot : Ord θ) (hh : h ∈ θ) (hs : s ∈ arena θ)
    (hn : witnesses θ (record θ) h s ≠ ∅) :
    app (app (record θ) h) s ∈ witnesses θ (record θ) h s := by
  rw [record_spec ot hh hs]
  exact first_mem (ot.mem hh) (fun _ hx => (mem_witnesses.mp hx).1) hn

end
end Bk
