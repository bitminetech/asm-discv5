import ImportedProofs.Discv5HandleMessage.ARM64HandleStep

namespace Discv5.HandleMessage.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 1500000

open SendMessage (Layout Word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : State}


open Discv5.Bucket.ARM64 (stack)
open SendMessage (Every Within offset_within)
variable {d : SendMessage.Input}

open PacketEncode.ARM64 (fixedRegs)
open Discv5.Bucket.ARM64 (pushed)
variable {code : Word → Prop} {t : State}

open EthLib.Serialization.Rlp (Item)
open RequestDispatch (Chain)
variable {b : Directory} {h : Handler} {id : ByteArray} {xs : List Item} {u : State}
open Rlp.Reference (Record itemAt)
variable {c : Driver l code d b initial} {outcome : Decision} {fields : List Item} {rs : Array Record}


structure Boundary (c : Driver l code d b initial) (plaintext : ByteArray) (offset : Nat) : Prop where
  origin : Origin l code d initial plaintext offset
  shortRead : plaintext.size < 2 → (pushed initial 6).mem.canRead (l.plaintext.base + 16#64) 8 = true
  shortExit : plaintext.size < 2 → ∀ q, (stack initial).Contains q → (pushed initial 6).mem.canRead q 1 = true
  dispatch : 2 ≤ plaintext.size →
    DispatchHost c offset (messageTag plaintext) (messageBody plaintext) (reference plaintext.data.toList)
  returnHost : 2 ≤ plaintext.size → ReturnHost c offset (messageBody plaintext) (reference plaintext.data.toList)

theorem complete (env : Boundary c plaintext offset) :
    Complete c (parts initial l offset (messageBody plaintext) (reference plaintext.data.toList)) initial (Result c (messageBody plaintext) (reference plaintext.data.toList)) := by
  have o := env.origin
  by_cases small : plaintext.size < 2
  · obtain ⟨decision,v,path,_,kept,abi⟩ :=
      short_run o.entry o.arg o.valid o.input o.separate small
        (env.shortRead small) (env.shortExit small)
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
    Chain (Audit c) (parts initial l offset (messageBody plaintext) (reference plaintext.data.toList)) initial es v ∧
    es.flatMap Event.localOps = wrapper initial l offset (reference plaintext.data.toList) ∧
    (es.flatMap Event.localOps).length ≤ 89 ∧
    LocalSafety l initial (es.flatMap Event.localOps) := by
  obtain ⟨audit,result⟩ := (complete env).2 _ _ path
  have trace := audited_wrapper audit
  refine ⟨result,audit,trace,?_⟩
  rw [trace]
  exact ⟨wrapper_limit initial l offset _,env.origin.local⟩

end Discv5.HandleMessage.ARM64
