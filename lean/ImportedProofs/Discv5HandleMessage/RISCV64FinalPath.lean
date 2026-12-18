import ImportedProofs.Discv5HandleMessage.RISCV64RouteStep

namespace Discv5.HandleMessage.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option maxHeartbeats 1500000

open SendMessage (Layout Word)
open PacketEncode.RISCV64 (ramView view_word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {p : Placement} {base stop : Address} {s : Machine}


variable {initial : Machine}
open SendMessage (Every Within offset_within)
variable {d : SendMessage.Input}

open PacketEncode.RISCV64 (fixedRegs)
open Discv5.Bucket.RISCV64 (pushState)
variable {code : Word → Prop} {t : Machine}

open EthLib.Serialization.Rlp (Item)
open RequestDispatch (Chain)
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.SailPort hiding Machine
open Discv5.Reseed.RISCV64
variable {b : Directory} {h : Handler} {id : ByteArray} {xs : List Item} {u : Machine}
open Rlp.Reference (Record itemAt)
variable {c : Driver p base l code d b initial} {outcome : Decision} {fields : List Item} {rs : Array Record}


/-- Universal over native executions, including all permitted handler runs. -/
def Complete (c : Driver p base l code d b initial) (ops : List (Part Access)) (s : Machine)
    (post : Machine → Prop) :=
  (∃ es v, Chain (Step c) ops s es v) ∧
  ∀ es v, Chain (Step c) ops s es v → Chain (Audit c) ops s es v ∧ post v

variable {ops more : List (Part Access)} {es : List Event} {post : Machine → Prop}

theorem Block.complete (path : Block c ops s es t) (done : post t) : Complete c ops s post := by
  refine ⟨⟨_,_,path.fixed.run⟩,?_⟩
  intro trace v execution
  obtain ⟨rfl,rfl⟩ := path.fixed.unique _ _ execution
  exact ⟨path.audited,done⟩

theorem Block.prepend (path : Block c ops s es t) (rest : Complete c more t post) :
    Complete c (ops ++ more) s post := by
  obtain ⟨⟨_,_,last⟩,checked⟩ := rest
  refine ⟨⟨_,_,path.fixed.run.append last⟩,?_⟩
  intro trace v execution
  obtain ⟨middle,xs,ys,first,second,rfl⟩ := split_chain execution
  obtain ⟨rfl,rfl⟩ := path.fixed.unique _ _ first
  obtain ⟨safe,done⟩ := checked _ _ second
  exact ⟨path.audited.append safe,done⟩

def Result (c : Driver p base l code d b initial) (body : ByteArray) (outcome : Decision) (v : Machine) :=
  OnPing.RISCV64.Returned initial v ∧
  ((outcome.dispatch = none ∧ Retained l (ramView p initial) (ramView p v) ∧
      (∀ id xs, outcome = .identified id xs none → Stored l (ramView p v) body id xs)) ∨
   (∃ id xs h t e u, outcome = .identified id xs (some h) ∧
      Offered p base l code initial t h (c.child h) d b body id xs ∧
      (selectedService c id xs h t).entry ∧ (selectedService c id xs h t).run e u ∧
      (selectedService c id xs h t).result e u ∧ (selectedService c id xs h t).effects e u ∧
      v.mem = u.mem))

def beforeExit (base : Address) (initial : Machine) (l : Layout) (offset : Nat)
    (body : ByteArray) (outcome : Decision) :=
  headParts base initial l offset body outcome ++ fieldParts base l body outcome

theorem long_parts (notShort : outcome ≠ .short) :
    parts base initial l offset body outcome =
      beforeExit base initial l offset body outcome ++ [.native (exitTrace initial base)] := by
  cases outcome <;> first | rfl | contradiction

theorem handle_parts (hit : outcome = .identified id xs (some h)) :
    beforeExit base initial l offset body outcome = handoffParts base initial l offset body outcome h ++
      [.handle id xs h,.native (joinTrace base h)] := by
  rw [hit]
  rfl

structure ReturnHost (c : Driver p base l code d b initial) (offset : Nat) (body : ByteArray)
    (outcome : Decision) : Prop where
  restore : ∀ s, Reaches c (beforeExit base initial l offset body outcome) s →
    ExitPlatform p initial s base
  resume : ∀ id xs h t e u, outcome = .identified id xs (some h) →
    Reaches c (handoffParts base initial l offset body outcome h) t →
    (selectedService c id xs h t).run e u →
    RegionReady p u base (link initial)

theorem finish_drop (o : Origin p base l code d initial plaintext offset)
    (checked : certified c (beforeExit base initial l offset body outcome) s)
    (restore : Restorable p base code initial s)
    (kept : Retained l (ramView p initial) (ramView p s))
    (rejected : outcome.dispatch = none)
    (stored : ∀ id xs, outcome = .identified id xs none → Stored l (ramView p s) body id xs)
    (host : ReturnHost c offset body outcome) :
    Complete c (beforeExit base initial l offset body outcome ++ [.native (exitTrace initial base)])
      initial (Result c body outcome) := by
  obtain ⟨v,finish,same,abi⟩ := restore.finish o (host.restore s checked.reaches)
  obtain ⟨_,path⟩ := checked
  apply (path.append (Block.native finish)).complete
  refine ⟨abi,.inl ⟨rejected,?_,?_⟩⟩
  · simp only [ramView,view,same]
    exact kept
  · simp only [ramView,view,same]
    exact stored

end Discv5.HandleMessage.RISCV64
