import ImportedProofs.Discv5HandleMessage.X86_64HandleStep

namespace Discv5.HandleMessage.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 1500000

open SendMessage (Layout Word)
open Crypto.X86_64 (byteView byteView_read64)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : Cpu}



open SendMessage (Every Within offset_within)
variable {d : SendMessage.Input}

open PacketEncode.X86_64 (fixedRegs)
variable {auth : MsgFinish.X86_64.Authority}
variable {code : Word → Prop} {t : Cpu}

open EthLib.Serialization.Rlp (Item)
open RequestDispatch (Chain)
variable {b : Directory} {h : Handler} {id : ByteArray} {xs : List Item} {u : Cpu}
open Rlp.Reference (Record itemAt)
variable {c : Driver auth l code d b initial} {outcome : Decision} {fields : List Item} {rs : Array Record}


structure Boundary (c : Driver auth l code d b initial) (plaintext : ByteArray) (offset : Nat) : Prop where
  origin : Origin auth l code d initial plaintext offset
  dispatch : 2 ≤ plaintext.size →
    DispatchHost c offset (messageTag plaintext) (messageBody plaintext) (reference plaintext.data.toList)

theorem complete (env : Boundary c plaintext offset) :
    Complete c (parts initial l offset (messageBody plaintext) (reference plaintext.data.toList)) initial (Result c (messageBody plaintext) (reference plaintext.data.toList)) := by
  have o := env.origin
  by_cases small : plaintext.size < 2
  · obtain ⟨decision,v,path,_,kept,abi⟩ :=
      short_run o.entry o.arg o.valid o.input o.separate small
        o.exitPC o.top o.back
    rw [decision]
    apply (Block.native (c := c) path).complete
    exact ⟨abi,.inl ⟨rfl,kept,fun _ _ eq => by contradiction⟩⟩
  · have long := Nat.le_of_not_gt small
    obtain ⟨split,len,decision⟩ := message_parts plaintext long
    have size : RLPDecode.Site.admits .message (messageBody plaintext) := by
      have limit := o.input.bounds.2.2
      change 0 < (messageBody plaintext).size ∧ (messageBody plaintext).size ≤ 1279
      omega
    exact complete_long o size split decision.symm (env.dispatch long)

theorem terminates (env : Boundary c plaintext offset) :
    ∃ es v, Execution c plaintext offset es v := (complete env).1

theorem postcondition {es v} (env : Boundary c plaintext offset)
    (path : Execution c plaintext offset es v) :
    Result c (messageBody plaintext) (reference plaintext.data.toList) v ∧
    Chain (Audit c) (parts initial l offset (messageBody plaintext) (reference plaintext.data.toList)) initial es v ∧
    es.flatMap Event.localOps = wrapper initial l offset (reference plaintext.data.toList) ∧
    (es.flatMap Event.localOps).length ≤ 79 ∧
    LocalSafety auth l initial (es.flatMap Event.localOps) := by
  obtain ⟨audit,result⟩ := (complete env).2 _ _ path
  have trace := audited_wrapper audit
  refine ⟨result,audit,trace,?_⟩
  rw [trace]
  exact ⟨wrapper_limit initial l offset _,env.origin.local⟩

end Discv5.HandleMessage.X86_64
