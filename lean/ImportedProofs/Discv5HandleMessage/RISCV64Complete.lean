import ImportedProofs.Discv5HandleMessage.RISCV64HandleStep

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


structure Boundary (c : Driver p base l code d b initial) (plaintext : ByteArray) (offset : Nat) : Prop where
  origin : Origin p base l code d initial plaintext offset
  shortRegion : plaintext.size < 2 → RegionReady p (pushState p initial base 13) base (link initial)
  shortRead : plaintext.size < 2 → ∀ t, Kept (pushState p initial base 13) t →
    t.mem = (pushState p initial base 13).mem → WordRead p t (l.plaintext.base + 16#64)
  shortExit : plaintext.size < 2 →
    ExitPlatform p initial (headState base l plaintext.size (pushState p initial base 13)) base
  dispatch : 2 ≤ plaintext.size →
    DispatchHost c offset (messageTag plaintext) (messageBody plaintext) (reference plaintext.data.toList)
  returnHost : 2 ≤ plaintext.size → ReturnHost c offset (messageBody plaintext) (reference plaintext.data.toList)

theorem complete (env : Boundary c plaintext offset) :
    Complete c (parts base initial l offset (messageBody plaintext) (reference plaintext.data.toList)) initial (Result c (messageBody plaintext) (reference plaintext.data.toList)) := by
  have o := env.origin
  by_cases small : plaintext.size < 2
  · obtain ⟨decision,v,path,_,kept,abi⟩ :=
      short_run o.entry o.arg o.valid o.input o.separate small
        (env.shortRegion small) (env.shortRead small) o.distinct (env.shortExit small)
    rw [decision]
    apply (Block.native (c := c) path).complete
    exact ⟨abi,.inl ⟨rfl,kept,fun _ _ eq => by contradiction⟩⟩
  · have long := Nat.le_of_not_gt small
    obtain ⟨split,len,decision⟩ := message_parts plaintext long
    have size : RLPDecode.Site.admits .message (messageBody plaintext) := by
      have limit := o.input.bounds.2.2
      change 0 < (messageBody plaintext).size ∧ (messageBody plaintext).size ≤ 1279
      omega
    exact complete_long o size split decision.symm (env.dispatch long) (env.returnHost long)

theorem terminates (env : Boundary c plaintext offset) :
    ∃ es v, Execution c plaintext offset es v := (complete env).1

theorem postcondition {es v} (env : Boundary c plaintext offset)
    (path : Execution c plaintext offset es v) :
    Result c (messageBody plaintext) (reference plaintext.data.toList) v ∧
    Chain (Audit c) (parts base initial l offset (messageBody plaintext) (reference plaintext.data.toList)) initial es v ∧
    es.flatMap Event.localOps = wrapper base initial l offset (reference plaintext.data.toList) ∧
    (es.flatMap Event.localOps).length ≤ 110 ∧
    LocalSafety p base l initial (es.flatMap Event.localOps) := by
  obtain ⟨audit,result⟩ := (complete env).2 _ _ path
  have trace := audited_wrapper audit
  refine ⟨result,audit,trace,?_⟩
  rw [trace]
  exact ⟨wrapper_limit base initial l offset _,env.origin.local⟩

end Discv5.HandleMessage.RISCV64
