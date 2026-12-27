import Conjectures.SampleCompression.QuadraticBound.RateMachine
import Conjectures.SampleCompression.QuadraticBound.PublicReset

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.RateLetter

open Finset Potential UniformDriving RateMachine Coupling
open SurvivorSet (Header commonCode)
open scoped Classical

variable {d N m k : ℕ} {σ : ℝ} {cuts : Finset ℕ}

abbrev Letter (d N k : ℕ) := RecordCount.Letter (Finish.Common d N) (Finish.Skeleton d N k)
abbrev Record (d N : ℕ) (σ : ℝ) (cuts : Finset ℕ) := ↥cuts → Rates d N σ
abbrev Clock (d N : ℕ) := Fin (2*N*d^40+1)

def slot (size : cuts.card ≤ k) : ↥cuts ↪ Fin k :=
  (Fintype.equivFin ↥cuts).toEmbedding.trans (Fin.castLEEmb (by simpa using size))

def padded (hd : 2 ≤ d) (size : cuts.card ≤ k) :
    Record d N σ cuts ↪ Finish.Skeleton d N k where
  toFun u := Function.extend (slot size) (fun j => rateCode hd (u j))
    (fun _ _ => ⟨0,Nat.pow_pos (show 0 < d by omega)⟩)
  inj' u v h := by
    funext j
    have e := congrFun h (slot size j)
    dsimp only at e
    rw [(slot size).injective.extend_apply,(slot size).injective.extend_apply] at e
    exact (rateCode hd).injective e

structure Packet (d N : ℕ) (σ : ℝ) (cuts : Finset ℕ) where
  time : Clock d N
  flag : Fin 16
  result : Rates d N σ
  extra : Option (Record d N σ cuts)

def encode (hd : 2 ≤ d) (small : N ≤ d^2) (size : cuts.card ≤ k) :
    Packet d N σ cuts ↪ Letter d N k where
  toFun p := some (commonCode hd small ((p.time,p.flag),(p.result,fun _ => 0)),
    p.extra.map (padded hd size))
  inj' := by
    rintro ⟨i,a,x,u⟩ ⟨j,b,y,v⟩ h
    obtain ⟨e,f⟩ := Prod.mk.inj (Option.some.inj h)
    obtain ⟨h1,h2⟩ := Prod.mk.inj ((commonCode hd small).injective e)
    have h3 := Option.map_injective (padded hd size).injective f
    exact Packet.mk.injEq .. |>.mpr
      ⟨(Prod.mk.inj h1).1,(Prod.mk.inj h1).2,(Prod.mk.inj h2).1,h3⟩

variable {I : Type}

structure Layout (d N m k : ℕ) (σ : ℝ) (cuts : Finset ℕ) (I : Type) where
  hd : 2 ≤ d
  hn : 0 < N
  small : N ≤ d^2
  size : cuts.card ≤ k
  cap : m ≤ 2*N*d^40
  x : Rates d N σ
  right : I ↪ ↥cuts
  within : ∀ i ∈ cuts, i ≤ m
  time : Word N m → ℕ
  bound : ∀ w, time w ≤ m
  mark : Word N m → Option I
  hits : ∀ w j, mark w = some j → time w = (right j).val
  flag : Word N m → Fin 16

namespace Layout

variable (e : Layout d N m k σ cuts I)

def states (w : Word N m) := trace e.hd e.hn e.x cuts w

def packet (w : Word N m) : Packet d N σ cuts where
  time := ⟨e.time w,Nat.lt_succ_of_le ((e.bound w).trans e.cap)⟩
  flag := if (e.mark w).isSome then 0 else e.flag w
  result := read e.hd e.hn e.x w (e.time w)
  extra := (e.mark w).map (fun _ => e.states w)

def send (w : Word N m) : Letter d N k := encode e.hd e.small e.size (e.packet w)

def decode (a : Letter d N k) : Packet d N σ cuts :=
  Function.extend (encode e.hd e.small e.size) id
    (fun _ => ⟨⟨0,Nat.zero_lt_succ _⟩,0,e.x,none⟩) a

theorem decode_send (w : Word N m) : e.decode (e.send w) = e.packet w :=
  (encode e.hd e.small e.size).injective.extend_apply _ _ _

theorem used (w : Word N m) : RecordCount.used (e.send w) = 1 := rfl

theorem early (w : Word N m) :
    RecordCount.early (e.send w) = if (e.mark w).isSome then 1 else 0 := by
  simp only [send, encode, packet, Function.Embedding.coeFn_mk]
  cases e.mark w <;> rfl

def stopPacket (u : Record d N σ cuts) (j : I) : Packet d N σ cuts where
  time := ⟨(e.right j).val,Nat.lt_succ_of_le
    ((e.within _ (e.right j).property).trans e.cap)⟩
  flag := 0
  result := u (e.right j)
  extra := some u

def stopLetter (u : Record d N σ cuts) (j : I) : Letter d N k :=
  encode e.hd e.small e.size (e.stopPacket u j)

theorem hit_iff (w : Word N m) (u : Record d N σ cuts) (j : I) :
    e.send w = e.stopLetter u j ↔ e.states w = u ∧ e.mark w = some j := by
  rw [send,stopLetter,(encode e.hd e.small e.size).injective.eq_iff]
  constructor
  · intro he
    have clock := congrArg (fun p => p.time.val) he
    have extra := congrArg Packet.extra he
    change e.time w = (e.right j).val at clock
    change (e.mark w).map (fun _ => e.states w) = some u at extra
    cases h : e.mark w with
    | none => simp [h] at extra
    | some i =>
      have hi : i = j := e.right.injective
        (Subtype.ext ((e.hits w i h).symm.trans clock))
      exact ⟨by simpa [h] using extra,congrArg some hi⟩
  · rintro ⟨rfl,mark⟩
    have clock := e.hits w j mark
    rw [packet,stopPacket,Packet.mk.injEq]
    refine ⟨Fin.ext clock, ?_, ?_, ?_⟩
    · simp [mark]
    · rw [clock]; rfl
    · simp [mark]

theorem stop_injective : Function.Injective
    (fun z : Record d N σ cuts × I => e.stopLetter z.1 z.2) := by
  rintro ⟨u,i⟩ ⟨v,j⟩ he
  have eq := (encode e.hd e.small e.size).injective he
  exact Prod.ext (Option.some.inj (congrArg Packet.extra eq))
    (e.right.injective (Subtype.ext (congrArg (fun p => p.time.val) eq)))

def lift {Y : Type} (f : Record d N σ cuts → I → Y) (fallback : Y) : Letter d N k → Y :=
  Function.extend (fun z : Record d N σ cuts × I => e.stopLetter z.1 z.2)
    (fun z => f z.1 z.2) (fun _ => fallback)

theorem lift_stop {Y : Type} (f : Record d N σ cuts → I → Y)
    (fallback : Y) (u : Record d N σ cuts) (j : I) :
    e.lift f fallback (e.stopLetter u j) = f u j :=
  e.stop_injective.extend_apply _ _ (u,j)

theorem lift_send {Y : Type} (f : Record d N σ cuts → I → Y)
    (fallback : Y) (w : Word N m) :
    e.lift f fallback (e.send w) = (e.mark w).elim fallback (f (e.states w)) := by
  cases h : e.mark w with
  | some i =>
    rw [(e.hit_iff w (e.states w) i).mpr ⟨rfl,h⟩,e.lift_stop]
    rfl
  | none =>
    have no : ¬ ∃ z : Record d N σ cuts × I, e.stopLetter z.1 z.2 = e.send w := by
      rintro ⟨⟨u,i⟩,he⟩
      have := ((e.hit_iff w u i).mp he.symm).2
      simp [h] at this
    rw [lift,Function.extend,dite_eq_right no]
    rfl

theorem fiber (w : Word N m) (u : Record d N σ cuts) (j : I) :
    e.send w = e.stopLetter u j ↔ BinaryTrace.report e.states e.mark w = (u,some j) := by
  rw [e.hit_iff,BinaryTrace.report,Prod.mk.injEq]

variable (p : Law (Word N m))

theorem weight (u : Record d N σ cuts) (j : I) :
    (observed p e.send).prob (e.stopLetter u j) =
      BinaryTrace.weight p e.states e.mark u j := by
  unfold observed BinaryTrace.weight
  refine sum_congr rfl fun w _ => ?_
  simp only [cut,e.fiber]
  split_ifs <;> rfl

theorem condition (u : Record d N σ cuts) (j : I) :
    given p e.send (e.stopLetter u j) =
      given p (BinaryTrace.report e.states e.mark) (u,some j) := by
  letI : DecidableEq (Letter d N k) := fun a b => Classical.propDecidable (a = b)
  letI : DecidableEq (Record d N σ cuts × Option I) := fun a b => Classical.propDecidable (a = b)
  have eq := e.weight p u j
  change push p.prob e.send (e.stopLetter u j) =
      push p.prob (BinaryTrace.report e.states e.mark) (u,some j) at eq
  by_cases pos : 0 < push p.prob e.send (e.stopLetter u j)
  · have pos' := pos.trans_eq eq
    have pr : (given p e.send (e.stopLetter u j)).prob =
        (given p (BinaryTrace.report e.states e.mark) (u,some j)).prob := by
      funext w
      rw [given_positive _ _ _ pos,given_positive _ _ _ pos',eq]
      simp only [cut,e.fiber]
    exact Law.mk.injEq .. |>.mpr pr
  · have neg : ¬0 < push p.prob (BinaryTrace.report e.states e.mark) (u,some j) :=
      fun h => pos (h.trans_eq eq.symm)
    rw [given,given,dite_eq_right pos,dite_eq_right neg]

theorem posterior {A T E : Type} [Fintype A]
    (X : Word N m → Permanent.Run I A T E) (u : Record d N σ cuts) (j : I) :
    PublicReset.posterior p e.send (fun w => (X w).path.final) (e.stopLetter u j) =
      BinaryTrace.mean p e.states e.mark X u j := by
  rw [PublicReset.posterior,e.condition]
  rfl

theorem rejected (bad : Record d N σ cuts → I → Bool) :
    (∑ w, if e.lift bad false (e.send w) then p.prob w else 0) =
      BinaryTrace.rejected p e.states e.mark bad := by
  refine sum_congr rfl fun w _ => ?_
  rw [e.lift_send]
  cases h : e.mark w <;> simp [h] <;> exact if_congr Iff.rfl rfl rfl

end Layout

end SampleCompression.RateLetter
end
