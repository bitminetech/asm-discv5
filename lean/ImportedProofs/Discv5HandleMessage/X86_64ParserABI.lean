import ImportedProofs.Discv5HandleMessage.X86_64MoveResult

namespace Discv5.HandleMessage.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 1650000

open SendMessage (Layout Word)
open Crypto.X86_64 (byteView byteView_read64)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : Cpu}

open Rlp.Baseline (Placement)
open Crypto.Baseline (Authority)

theorem parser_abi {pl : Placement} {auth : Authority} {t : Cpu}
    {size : RLPDecode.Site.admits .message body}
    (entry : Rlp.Baseline.Entry RLPDecode.X86.target .decode (decoder l body size).call pl auth s)
    (ret : RLPDecode.X86.target.returned pl s t) : OnPong.X86_64.Returned s t := by
  obtain ⟨⟨pc,sp,saved,df,live⟩,env⟩ :=
    (show Rlp.X86_64.returned pl s t ∧ RLPDecode.X86.ambient t = RLPDecode.X86.ambient s from ret)
  have native : Rlp.X86_64.EntryState (decoder l body size).call pl s := entry.2.2.2.2
  refine ⟨pc.trans native.link.symm,sp,live,
    ⟨saved .rbx (by decide),saved .rbp (by decide),saved .r12 (by decide),
     saved .r13 (by decide),saved .r14 (by decide),saved .r15 (by decide)⟩,?_⟩
  simp only [RLPDecode.X86.ambient,Prod.mk.injEq] at env
  simp only [PacketEncode.X86_64.fixedRegs,Crypto.X86_64.platformState,Prod.mk.injEq]
  exact ⟨env.1,env.2.1,env.2.2.1,env.2.2.2.2,env.2.2.2.1,df.trans native.df.symm⟩

end Discv5.HandleMessage.X86_64
