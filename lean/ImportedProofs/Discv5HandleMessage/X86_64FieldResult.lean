import ImportedProofs.Discv5HandleMessage.X86_64Lookup

namespace Discv5.HandleMessage.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 6500
set_option maxHeartbeats 230000

open SendMessage (Layout Word)
open Crypto.X86_64 (byteView byteView_read64)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : Cpu}

variable {xs : List EthLib.Serialization.Rlp.Item} {d : SendMessage.Input}
  {code : Address → Prop} {auth : MsgFinish.X86_64.Authority} {t : Cpu}
  {trace : List Discv5.Model.MsgField.X86_64.Observation}

theorem FieldArgs.progress (args : FieldArgs l (Discv5.HandleMessage.table xs) 0 s)
    (v : l.Valid d) (mapping : OnPong.X86_64.FieldMapping auth s (Discv5.HandleMessage.table xs) code) :
    ∃ t trace, Discv5.Requirements.MsgField.X86_64.Completed s t trace ∧
      trace.length ≤ Discv5.Requirements.MsgField.X86_64.bound ∧ t.regs.rax = firstField l xs := by
  have entry := args.enter v mapping
  obtain ⟨t,trace,run,limit⟩ := (links.field.termination (OnPong.X86_64.fieldAuthority auth) s _ entry).1
  exact ⟨t,trace,run,limit,args.returned links.field entry run⟩

theorem FieldArgs.outcome (args : FieldArgs l (Discv5.HandleMessage.table xs) 0 s)
    (v : l.Valid d) (mapping : OnPong.X86_64.FieldMapping auth s (Discv5.HandleMessage.table xs) code)
    (run : Discv5.Requirements.MsgField.X86_64.Completed s t trace) :
    t.regs.rax = firstField l xs ∧
    t.mem = s.mem ∧ Discv5.Model.MsgField.X86_64.Preserves s t ∧
    t.rip = Discv5.Requirements.MsgField.X86_64.link s ∧ t.regs.rsp = s.regs.rsp + 8#64 := by
  have entry := args.enter v mapping
  have result := args.returned links.field entry run
  obtain ⟨ret,kept,stackEq⟩ := links.field.abi (OnPong.X86_64.fieldAuthority auth) s _ _ _ entry run
  have memory := congrArg Cpu.mem kept
  exact ⟨result,memory,kept,ret,stackEq⟩

end Discv5.HandleMessage.X86_64
