import Conjectures.YesMetaSetTheory.ReinhardtNoProtoBerkeley.Action

namespace Bk
noncomputable section
variable {V : Type} [ZF V]

def Onto (g s h : V) : Prop :=
  IsFun g s h ∧ ∀ y, y ∈ h → ∃ x, x ∈ s ∧ app g x = y

def Thin (h : V) : Prop :=
  ∀ a, a ∈ h → ∀ s, s ⊆ pow (pow a) → ∀ g, ¬ Onto g s h

theorem Onto_df {Γ : Ctx V} {g s h : Γ.I → V} (dg : DT Γ g)
    (ds : DT Γ s) (dh : DT Γ h) : DP Γ (fun i => Onto (g i) (s i) (h i)) := by
  unfold Onto
  exact (DP.and (IsFun_df dg ds dh) (DP.all (DP.imp (DP.mem DT.last (DT.old dh)) (DP.ex (DP.and (DP.mem DT.last (DT.old (DT.old ds))) (DP.eq (app_df (DT.old (DT.old dg)) DT.last) (DT.old DT.last)))))))
theorem Thin_df {Γ : Ctx V} {h : Γ.I → V} (dh : DT Γ h) :
    DP Γ (fun i => Thin (h i)) := by unfold Thin; exact (DP.all (DP.imp (DP.mem DT.last (DT.old dh)) (DP.all (DP.imp (DT.sub DT.last (pow_df (pow_df (DT.old DT.last)))) (DP.all (DP.neg (Onto_df DT.last (DT.old DT.last) (DT.old (DT.old (DT.old dh))))))))))

variable {θ e h L a b D : V}

theorem Thin.no_surj (th : Thin h) (ha : a ∈ h) {s : V} (hs : s ⊆ pow (pow a))
    (g : V) (hg : IsFun g s h) :
    ¬ ∀ y, y ∈ h → ∃ x, x ∈ s ∧ app g x = y :=
  fun hc => th a ha s hs g ⟨hg,hc⟩

theorem Thin.kwf (th : Thin h) (oh : Ord h) : WFOn (KW h h) (KRel h h) :=
  kWF oh (KSmall.of_no_surj oh (fun _ ha _ hs => th.no_surj ha hs))

theorem Thin.bound (th : Thin h) (oh : Ord h) (tl : Thin L) (ol : Ord L)
    (hl : h ∈ L) : IsFun (kRank h h) (KW h h) L :=
  kRank_isFun (th.kwf oh) ol (fun _ hs => tl.no_surj hl hs)

structure ThinAction (θ e : V) : Prop extends Action θ e where
  pow1 : ∀ x, x ∈ θ → app e (pow x) = pow (app e x)
  pow2 : ∀ x, x ∈ θ → app e (pow (pow x)) = pow (pow (app e x))
  surj : ∀ g, g ∈ arena θ → ∀ s, s ∈ arena θ → ∀ k, k ∈ θ →
    (Onto g s k ↔ Onto (app e g) (app e s) (app e k))
  thin : ∀ k, k ∈ θ → (Thin k ↔ Thin (app e k))

theorem control_thinAction (θ : V) : Control (ThinAction θ) := by
  have c := ((control_action θ).and (control_op1 θ pow (by exact (fun {Γ} {x} a => pow_df a)))).and (control_op1 θ (fun x => pow (pow x)) (by exact (fun {Γ} {x} a => pow_df (pow_df a))))
  have d := (control_pred3 (arena θ) (arena θ) θ Onto (by exact (fun {Γ} {x y z} a a_1 a_2 => Onto_df a a_1 a_2))).and
    (control_pred1 θ Thin (by exact (fun {Γ} {x} a => Thin_df a)))
  exact (c.and d).imply fun _ h => ⟨h.1.1.1,h.1.1.2,h.1.2,h.2.1,h.2.2⟩

theorem Action.fixes_subset (act : Action θ e)
    (ha : a ∈ arena θ) (hb : b ∈ arena θ) (ha' : a ⊆ arena θ)
    (hba : b ⊆ a) (ea : app e a = a) (each : ∀ x, x ∈ a → app e x = x) :
    app e b = b := by
  have ib := (act.sub _ hb _ ha).mp hba
  rw [ea] at ib
  apply ext
  intro x
  by_cases hx : x ∈ a
  · have u := act.mem x (ha' _ hx) b hb
    rw [each _ hx] at u
    exact u.symm
  · exact ⟨fun z => (hx (ib _ z)).elim,fun z => (hx (hba _ z)).elim⟩

theorem ThinAction.fixes_pow2 (act : ThinAction θ e) (ot : Ord θ) (hc : h ∈ θ)
    (cp : CriticalAt e h) (ha : a ∈ h) (hD : D ∈ pow (pow a)) :
    app e D = D := by
  have ma := ot.mem_trans hc ha
  have ma' := ot.mem_subset ma
  have aD := arena_shelf ot _ (pow2_shelf ma' _ hD)
  have ap : pow a ∈ arena θ :=
    arena_shelf ot _ (pow2_shelf ma' _ (mem_pow.mpr (fun _ h => h)))
  have ia : a ∈ arena θ := arena_ord ot ma
  have fix : ∀ x, x ∈ a → app e x = x := fun x hx => cp.2.2 x (cp.1.mem_trans ha hx)
  have q : ∀ A, A ∈ pow a → app e A = A := fun _ hA =>
    act.fixes_subset ia (arena_sub_ord ot ma (mem_pow.mp hA)) ((trans_arena ot) _ ia)
      (mem_pow.mp hA) (cp.2.2 a ha) fix
  have pa := act.pow1 _ ma
  rw [cp.2.2 a ha] at pa
  exact act.fixes_subset ap aD ((trans_arena ot) _ ap) (mem_pow.mp hD) pa q

theorem ThinAction.bounds (act : ThinAction θ e) (ot : Ord θ)
    (hc : h ∈ θ) (cp : CriticalAt e h) : h ∈ app e h ∧ Thin h ∧ Thin (app e h) := by
  have step := (act.increasing ot hc).resolve_left (Ne.symm cp.2.1)
  suffices z : Thin h from ⟨step,z,(act.thin _ hc).mp z⟩
  intro a ha s hs g hg
  have ma := ot.mem_trans hc ha
  have sub := pow2_shelf (ot.mem_subset ma)
  have ssub : s ⊆ shelf θ := fun _ h => sub _ (hs _ h)
  have sa := sub_shelf_arena ot ssub
  have da := sub_shelf_arena ot sub
  have ga := small_graph ssub (shelf_ord ot (ot.mem_subset hc)) hg.1
  have s' := (act.sub s sa _ da).mp hs
  rw [act.pow2 _ ma,cp.2.2 _ ha] at s'
  have hi := (act.surj g ga s sa h hc).mp hg
  obtain ⟨D,hD,eq⟩ := hi.2 h step
  have uh := s' _ hD
  have mt := arena_shelf ot _ (sub _ uh)
  have ed := act.fixes_pow2 ot hc cp ha uh
  have ds : D ∈ s := (act.mem D mt s sa).mpr (by rw [ed]; exact hD)
  have val := hg.1.app ds
  have eq' := act.eval g ga D mt
  rw [ed,cp.2.2 _ val,eq] at eq'
  exact mem_not_self h (eq' ▸ val)

end
end Bk
