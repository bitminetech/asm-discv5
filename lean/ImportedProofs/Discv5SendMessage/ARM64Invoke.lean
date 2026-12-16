import ImportedProofs.Discv5SendMessage.ARM64Access

namespace Discv5.SendMessage.ARM64
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {s : State} {j : Nat} {code : Address → Prop}


variable {base : Address} {next : Site} {child : State} {r m n : Arm64.Memory}

theorem execute_copy (v : l.Valid i) (sep : CodeSeparate l code)
    (a : l.isa = .arm64)
    (input : Inputs r l i) (opening : Opening l i code r m n)
    (iv : DrawEffect l i code n s.mem .iv i.start)
    (call : FieldCall s child l .copy base next code)
    (args : FieldArgs child l.outgoingId.base l.sourceId.base 32)
    (host : CopyHost l code child) :
    Copy.ARM64.Entry child ∧
    ∃ t trace, PacketEncode.ARM64.CopyEffect child t trace ∧ Resumed l s t base next ∧
      Front l i r t.mem ∧ Preserved l code m t.mem := by
  have grant := copy_entry v sep a call args host
  obtain ⟨dst,src,num⟩ := args
  have width : Copy.ARM64.size child = 32 := by
    change (child.readReg64 .x2).toNat = 32
    rw [num]
    rfl
  have data := copy_read v input opening iv (call_stack v sep call.memory).1
  obtain ⟨t,trace,eff,bytes⟩ := copy_identifier grant dst src width data
  have frame := copy_frame v code dst width eff
  exact ⟨grant,t,trace,eff,copy_resume call eff,copy_front v sep opening iv call.memory frame bytes⟩

theorem execute_prefix (v : l.Valid i) (sep : CodeSeparate l code)
    (a : l.isa = .arm64)
    (call : FieldCall s child l .storeBE base next code)
    (args : FieldArgs child l.nonce.base ((i.sessions j).counter+1) 4)
    (host : PrefixHost l code (childPC base .storeBE) child) :
    StoreBE.ARM64.Entry (childPC base .storeBE) child ∧
    ∃ t trace, PrefixEffect (childPC base .storeBE) child t trace ∧ Resumed l s t base next ∧
      CountBytes l i j t.mem ∧ ScratchOnly l s.mem t.mem 1216 4 ∧
      Preserved l code s.mem t.mem := by
  have grant := prefix_entry v sep a call args host
  obtain ⟨dst,src,num⟩ := args
  have width : (StoreBE.ARM64.output child).size = 4 := by
    change (child.readReg64 .x2).toNat = 4
    rw [num]
    rfl
  obtain ⟨t,trace,eff,bytes⟩ := write_prefix (i := i) (j := j) grant width dst src
  have frame := prefix_frame code dst width eff
  exact ⟨grant,t,trace,eff,prefix_resume call eff,bytes,count_written v sep call.memory frame⟩

end Discv5.SendMessage.ARM64
