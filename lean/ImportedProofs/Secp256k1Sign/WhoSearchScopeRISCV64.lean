import ImportedProofs.Secp256k1Sign.WhoJourneyRouteRISCV64

namespace Discv5.OnWhoareyou.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory NativeEffects)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.RecordChange.RISCV64 (projection)
open Discv5.RecordBuild.RISCV64 (wrapperObservations)
open EthLibIdentity.Networking.Discv5 (SessionKeys)

set_option maxRecDepth 54000
set_option maxHeartbeats 4400000
attribute [local irreducible] PacketEncode.reference IDSign.reference publicKey

variable {layout : TranslatedMemory} {ordinary : Addr → Prop} {r : Runtime layout ordinary}
    {p : Placement} {m n z y : RegisterMachine} {s t : CPU} {i : Input} {j : Nat} {idx : Fin 32}
    {xs : List RequestFind.RISCV64.Access} {pt : Vector UInt8 33} {keys : SessionKeys}
    {sig : ByteArray} {code : Addr → Prop}

def InScope (layout : TranslatedMemory) (events : List (List Access)) :=
  ∀ e ∈ events.flatten, e.Within layout.observed

theorem InScope.append {a b} (x : InScope layout a) (y : InScope layout b) :
    InScope layout (a ++ b) := by
  intro e hit
  rw [List.flatten_append] at hit
  exact (List.mem_append.mp hit).elim (x e) (y e)

theorem InScope.single {a : List Access} (ok : ∀ e ∈ a, e.Within layout.observed) :
    InScope layout [a] := by simpa only [InScope,List.flatten_singleton] using ok

theorem InScope.two {a b : List Access} (one : ∀ e ∈ a, e.Within layout.observed)
    (two : ∀ e ∈ b, e.Within layout.observed) : InScope layout [a,b] :=
  (single one).append (single two)

theorem Invoked.inside {tick b e} (h : Invoked r tick b e s m n) :
    InScope layout (invokeEvents r e s) := by
  obtain ⟨_,args,call⟩ := h.path
  have bound := ScheduledLocal.within args
  rw [h.args] at bound
  exact .two bound call.2

theorem Routed.inside (h : Routed r p i m n z xs) :
    InScope layout (prefixEvents r.link i r.initial (returned r n)) := by
  obtain ⟨_,args,call⟩ := h.entered.2
  obtain ⟨_,step,test⟩ := h.tested
  rw [prefixEvents]
  apply InScope.append
  · exact (InScope.two (ScheduledLocal.within args) call.2).append
      (InScope.single (ScheduledLocal.within step))
  · split at test
    next hit => rw [if_pos hit]; exact .single (ScheduledLocal.within test)
    next miss => rw [if_neg miss]; simp [InScope]

theorem Ignored.inside (h : Ignored r p i m n z y xs) :
    InScope layout (idleEvents r i n) :=
  h.before.inside.append (.single (ScheduledLocal.within h.steps))

theorem AtRandom.inside (h : AtRandom r p i j m n z y xs) :
    InScope layout (drawEvents r i n) := by
  obtain ⟨_,args,call⟩ := h.path
  exact h.before.inside.append (.two (ScheduledLocal.within args) call.2)

theorem KeyRun.inside {a link tr out last} (h : KeyRun r p a link i j tr out last) :
    InScope layout tr.localEvents := by
  cases h with
  | done ready port ran checked =>
    obtain ⟨_,args,call⟩ := ready.path
    exact (ready.before.inside.append (.two (ScheduledLocal.within args) call.2)).append
      (.single (ScheduledLocal.within checked.tested))

end Discv5.OnWhoareyou.RISCV64
