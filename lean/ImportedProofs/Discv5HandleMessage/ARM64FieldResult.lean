import ImportedProofs.Discv5HandleMessage.ARM64Lookup

namespace Discv5.HandleMessage.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 6500
set_option maxHeartbeats 230000

open SendMessage (Layout Word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : State}

variable {xs : List EthLib.Serialization.Rlp.Item} {d : SendMessage.Input}
  {code : Address → Prop} {t : State}
  {trace : List Discv5.Model.MsgField.ARM64.Observation}

theorem FieldArgs.progress (args : FieldArgs l (Discv5.HandleMessage.table xs) 0 s)
    (v : l.Valid d) (mapping : OnPong.ARM64.FieldMapping s (Discv5.HandleMessage.table xs) code) :
    ∃ t trace, Discv5.Requirements.MsgField.ARM64.Completed s t trace ∧
      trace.length ≤ Discv5.Requirements.MsgField.ARM64.bound ∧ t.readReg64 (.gpr 0) = firstField l xs := by
  have entry := args.enter v mapping
  obtain ⟨t,trace,run,_,limit⟩ := (links.field.termination s _ entry).1
  exact ⟨t,trace,run,limit,args.returned links.field entry run⟩

theorem FieldArgs.outcome (args : FieldArgs l (Discv5.HandleMessage.table xs) 0 s)
    (v : l.Valid d) (mapping : OnPong.ARM64.FieldMapping s (Discv5.HandleMessage.table xs) code)
    (run : Discv5.Requirements.MsgField.ARM64.Completed s t trace) :
    t.readReg64 (.gpr 0) = firstField l xs ∧
    t.mem = s.mem ∧ Discv5.Model.MsgField.ARM64.Preserves s t ∧
    t.pc = Discv5.Requirements.MsgField.ARM64.link s ∧ t.sp = s.sp := by
  have entry := args.enter v mapping
  have result := args.returned links.field entry run
  obtain ⟨ret,kept,stackEq⟩ := links.field.abi s _ _ _ entry run
  have memory := congrArg State.mem kept.ambientEq
  exact ⟨result,memory,kept,ret,stackEq⟩

end Discv5.HandleMessage.ARM64
