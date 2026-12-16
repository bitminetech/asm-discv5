import ImportedProofs.Discv5SendMessage.RISCV64Access

namespace Discv5.SendMessage.RISCV64
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (advanceData stackPointer)
open Discv5.LogDistance.RISCV64 (link)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {p : Placement} {s : Machine} {j : Nat} {code : Address → Prop}

open Discv5.NodeAdd.RISCV64 (copyPlacement)
open Discv5.PacketEncode.RISCV64 (seqPlacement)
variable {base : Address} {next : SiteIndex} {child : Machine} {r m n : Arm64.Memory}

theorem execute_copy (v : l.Valid i) (sep : CodeSeparate l code)
    (a : l.isa = .riscv64)
    (input : Inputs r l i) (opening : Opening l i code r m n)
    (iv : DrawEffect l i code n (ramView p s) .iv i.start)
    (call : FieldCall p s child l .copy base next code)
    (args : FieldArgs child l.outgoingId.base l.sourceId.base 32)
    (unique : UniqueData p l code) (host : CopyHost p code (childPC base .copy) child) :
    Copy.RISCV64.Entry (copyPlacement p) (childPC base .copy) child ∧
    ∃ t trace, PacketEncode.RISCV64.CopyEffect (copyPlacement p) (childPC base .copy) child t trace ∧ Resumed l s t base next ∧
      Front l i r (ramView p t) ∧ Preserved l code m (ramView p t) := by
  have grant := copy_entry v sep a call args host
  obtain ⟨dst,src,num⟩ := copy_regs args
  have width : (Copy.RISCV64.output child).size = 32 := by
    change (Copy.RISCV64.count child).toNat = 32
    rw [num]
    rfl
  have data := copy_read v input opening iv (call_stack v sep call.memory).1
  obtain ⟨t,trace,eff,bytes⟩ := copy_identifier (p := p) grant dst src width data
  have frame := copy_frame v unique dst width eff
  exact ⟨grant,t,trace,eff,copy_resume call eff,copy_front v sep opening iv call.memory frame bytes⟩

theorem execute_prefix (v : l.Valid i) (sep : CodeSeparate l code)
    (a : l.isa = .riscv64)
    (call : FieldCall p s child l .storeBE base next code)
    (args : FieldArgs child l.nonce.base ((i.sessions j).counter+1) 4)
    (unique : UniqueData p l code) (host : PrefixHost p code (childPC base .storeBE) child) :
    StoreBE.RISCV64.Entry (seqPlacement p) (childPC base .storeBE) child ∧
    ∃ t trace, PrefixEffect (seqPlacement p) (childPC base .storeBE) child t trace ∧ Resumed l s t base next ∧
      CountBytes l i j (ramView p t) ∧ ScratchOnly l (ramView p s) (ramView p t) 1216 4 ∧
      Preserved l code (ramView p s) (ramView p t) := by
  have grant := prefix_entry v sep a call args host
  obtain ⟨dst,src,num⟩ := prefix_regs args
  have width : (StoreBE.RISCV64.output child).size = 4 := by
    change (StoreBE.RISCV64.count child).toNat = 4
    rw [num]
    rfl
  obtain ⟨t,trace,eff,bytes⟩ := write_prefix (i := i) (j := j) (p := p) grant width dst src
  have frame := prefix_frame v unique dst width eff
  exact ⟨grant,t,trace,eff,prefix_resume call eff,bytes,count_written v sep call.memory frame⟩

end Discv5.SendMessage.RISCV64
