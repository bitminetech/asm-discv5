import ImportedProofs.Discv5SendMessage.X86_64Access

namespace Discv5.SendMessage.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {s : Cpu} {j : Nat} {code : Address → Prop}


variable {base : Address} {next : Site} {child : Cpu} {r m n : Arm64.Memory}

theorem execute_copy {g} (v : l.Valid i) (sep : CodeSeparate l code)
    (a : l.isa = .x86_64)
    (input : Inputs r l i) (opening : Opening l i code r m n)
    (iv : DrawEffect l i code n (byteView s.mem) .iv i.start)
    (call : FieldCall s child l .copy base next code)
    (args : FieldArgs child l.outgoingId.base l.sourceId.base 32)
    (forward : s.flags.df = false) (host : CopyHost l code g child) :
    Copy.X86_64.Entry g child ∧
    ∃ t trace, PacketEncode.X86_64.CopyEffect g child t trace ∧ Resumed l s t base next ∧
      Front l i r (byteView t.mem) ∧ Preserved l code m (byteView t.mem) := by
  have grant := copy_entry v sep a call forward args host
  obtain ⟨dst,src,num⟩ := args
  have width : child.regs.rdx.toNat = 32 := by
    change child.regs.rdx.toNat = 32
    rw [num]
    rfl
  have data := copy_read v input opening iv (call_stack v sep call.memory).1
  obtain ⟨t,trace,eff,bytes⟩ := copy_identifier grant dst src width data
  have frame := copy_frame code dst width eff
  exact ⟨grant,t,trace,eff,copy_resume call a eff,copy_front v sep opening iv call.memory frame bytes⟩

theorem execute_prefix (v : l.Valid i) (sep : CodeSeparate l code)
    (a : l.isa = .x86_64)
    (call : FieldCall s child l .storeBE base next code)
    (args : FieldArgs child l.nonce.base ((i.sessions j).counter+1) 4)
    (host : PrefixHost code (childPC base .storeBE) child) :
    StoreBE.X86_64.Entry (childPC base .storeBE) child ∧
    ∃ t trace, PrefixEffect (childPC base .storeBE) child t trace ∧ Resumed l s t base next ∧
      CountBytes l i j (byteView t.mem) ∧ ScratchOnly l (byteView s.mem) (byteView t.mem) 1216 4 ∧
      Preserved l code (byteView s.mem) (byteView t.mem) := by
  have grant := prefix_entry v sep a call args host
  obtain ⟨dst,src,num⟩ := args
  have width : (StoreBE.X86_64.output child).size = 4 := by
    change child.regs.rdx.toNat = 4
    rw [num]
    rfl
  obtain ⟨t,trace,eff,bytes⟩ := write_prefix (i := i) (j := j) grant width dst src
  have frame := prefix_frame code dst width eff
  exact ⟨grant,t,trace,eff,prefix_resume call a eff,bytes,count_written v sep call.memory frame⟩

end Discv5.SendMessage.X86_64
