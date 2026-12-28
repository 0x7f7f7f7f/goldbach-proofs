import Conjectures.YesMetaSetTheory.ReinhardtNoProtoBerkeley.Responses
import Conjectures.YesMetaSetTheory.ReinhardtNoProtoBerkeley.Omega
import Conjectures.YesMetaSetTheory.ReinhardtNoProtoBerkeley.Ketonen

namespace Bk
noncomputable section
variable {V : Type} [ZF V] {θ a b c x y f s : V}

def base (θ : V) := bin θ (omega V)
def shelf (θ : V) := pow (pow (base θ))
def arena (θ : V) := pow (pow (pow (shelf θ)))

theorem pow_mono (h : a ⊆ b) : pow a ⊆ pow b :=
  fun _ z => mem_pow.mpr fun _ k => h _ (mem_pow.mp z _ k)

theorem TransSet.pow_trans (ha : TransSet a) : TransSet (pow a) := by
  intro x hx y hy
  exact mem_pow.mpr (ha _ (mem_pow.mp hx _ hy))

theorem TransSet.raise (ha : TransSet a) : a ⊆ pow a :=
  fun _ hx => mem_pow.mpr (ha _ hx)

theorem trans_base (ho : Ord θ) : TransSet (base θ) := by
  intro x hx y hy
  apply mem_bin.mpr
  rcases mem_bin.mp hx with m|m
  · exact .inl (ho.mem_trans m hy)
  · exact .inr (ord_omega.mem_trans m hy)

theorem trans_shelf (ho : Ord θ) : TransSet (shelf θ) :=
  (trans_base ho).pow_trans.pow_trans

theorem trans_arena (ho : Ord θ) : TransSet (arena θ) :=
  (trans_shelf ho).pow_trans.pow_trans.pow_trans

theorem arena_shelf (ho : Ord θ) : shelf θ ⊆ arena θ :=
  fun x hx => (trans_shelf ho).pow_trans.pow_trans.raise x
    ((trans_shelf ho).pow_trans.raise x ((trans_shelf ho).raise x hx))

theorem shelf_base (ho : Ord θ) : base θ ⊆ shelf θ :=
  fun x hx => (trans_base ho).pow_trans.raise x ((trans_base ho).raise x hx)

theorem arena_ord (ho : Ord θ) (hx : x ∈ θ) : x ∈ arena θ :=
  arena_shelf ho _ (shelf_base ho _ (mem_bin.mpr (.inl hx)))

theorem shelf_ord (ho : Ord θ) (ha : a ⊆ θ) : a ⊆ shelf θ :=
  fun _ hx => shelf_base ho _ (mem_bin.mpr (.inl (ha _ hx)))

theorem arena_sub (ho : Ord θ) (ha : a ⊆ θ) : a ∈ arena θ := by
  have h : a ∈ pow (base θ) := mem_pow.mpr fun x hx => mem_bin.mpr (.inl (ha _ hx))
  exact arena_shelf ho _ ((trans_base ho).pow_trans.raise _ h)

theorem pow2_shelf (ha : a ⊆ θ) : pow (pow a) ⊆ shelf θ :=
  pow_mono (pow_mono (fun _ hx => mem_bin.mpr (.inl (ha _ hx))))

theorem sub_shelf_arena (ho : Ord θ) (ha : a ⊆ shelf θ) : a ∈ arena θ :=
  (trans_shelf ho).pow_trans.pow_trans.raise _ ((trans_shelf ho).pow_trans.raise _
    (mem_pow.mpr ha))

theorem small_graph (ha : a ⊆ shelf θ) (hb : b ⊆ shelf θ) (hf : IsFun f a b) :
    f ∈ arena θ := by
  apply mem_pow.mpr
  intro z hz
  obtain ⟨x,hx,rfl⟩ := hf.mem.mp hz
  exact op_mem_pow (ha _ hx) (hb _ (hf.app hx))

theorem arena_graph (ho : Ord θ) (ha : a ⊆ θ) (hb : b ⊆ θ) (hf : IsFun f a b) :
    f ∈ arena θ :=
  small_graph (shelf_ord ho ha) (shelf_ord ho hb) hf

theorem arena_countable (ho : Ord θ) (ha : a ⊆ θ)
    (hs : IsFun s (omega V) (pow (pow a))) : s ∈ arena θ :=
  small_graph (fun _ hx => shelf_base ho _ (mem_bin.mpr (.inr hx))) (pow2_shelf ha) hs

theorem arena_ultra (ho : Ord θ) (ha : a ⊆ θ) (hx : x ∈ KW a a) :
    x ∈ arena θ :=
  arena_shelf ho _ (pow2_shelf ha _ (KW_sub a a _ hx))

theorem arena_num (ho : Ord θ) (hx : x ∈ omega V) : x ∈ arena θ :=
  arena_shelf ho _ (shelf_base ho _ (mem_bin.mpr (.inr hx)))

theorem arena_sub_ord (ho : Ord θ) (ha : a ∈ θ) (hx : x ⊆ a) : x ∈ arena θ :=
  arena_sub ho (fun _ h => ho.mem_trans ha (hx _ h))

end
end Bk
