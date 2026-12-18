import ImportedProofs.Discv5OnHandshake.X86_64ChallengeFrame
import ImportedProofs.Discv5PacketEncode.X86_64Platform

namespace Discv5.OnHandshake.X86_64
open SendMessage (Layout)
open X86
open Crypto.X86_64 (byteView)

set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

variable {base : Word} {l : Layout} {d : SendMessage.Input} {q : Pointers}
  {i : Input} {s t : Cpu}

open OnMessagePacket (challengeSlot choice ScanFrame Retained callSP saveDepth)
open PacketEncode (SameBytes)
open PacketEncode.X86_64 (fixedRegs)

theorem scan_back (live : s.ms = none) (abi : ChallengeFind.X86_64.ABI s t) :
    Back s t ∧ t.flags.df = s.flags.df := by
  obtain ⟨pc,sp,bx,bp,r12,r13,r14,r15,ms,df,_⟩ := abi
  exact ⟨⟨pc,sp,ms.trans live,r15,r12,bx,bp,r14,r13⟩,df⟩

theorem AtChild.scan_run {g : ChallengeFind.X86_64.Authority}
    (start : AtChild base l q .probe s)
    (v : l.Valid d) (arch : l.isa = .x86_64)
    (work : q.work = l.scratch.base)
    (data : ChallengeView l i (byteView s.mem))
    (host : ChallengeFind.X86_64.PacketHost l g s) :
    ChallengeFind.X86_64.Entry g s ∧
    ∃ t es, ChallengeFind.X86_64.Completed s t es ∧ es.length ≤ 19998 ∧
      t.regs.rax = choice l (probe i) ∧ Resume base l q .probe t ∧
      (∀ e ∈ es, ChallengeFind.X86_64.Granted g s e) ∧
      ScanFrame l (byteView s.mem) (byteView t.mem) ∧
      SameBytes (byteView s.mem) (byteView t.mem) (OnMessagePacket.saves l) ∧
      (∀ k < 32, (byteView t.mem).read64 ((challengeSlot l k).base + 64) = timestamp i k) ∧
      fixedRegs t = fixedRegs s := by
  have aligned : s.regs.rsp.toNat % 16 = 8 := by
    rw [start.sp]
    exact start.aligned
  obtain ⟨entry,t,es,path,steps,result,abi,safe,frame,sent⟩ :=
    ChallengeFind.X86_64.handshake_completed v arch (challenge_args start work) data
      start.live start.forward (start.ptr arch) aligned host
  refine ⟨entry,t,es,path,steps,result,((scan_back start.live abi).1).resume arch start,safe,
    ChallengeFind.X86_64.handshake_frame (t := t) v arch (challenge_args start work) data (start.ptr arch)
      frame,
    ChallengeFind.X86_64.handshake_saved (t := t) v arch (challenge_args start work) data (start.ptr arch)
      frame,sent,?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,df,xmm,mmx,csr,fs,gs,_⟩ := abi
  exact Prod.ext fs (Prod.ext gs (Prod.ext xmm (Prod.ext csr (Prod.ext mmx df))))

end Discv5.OnHandshake.X86_64
