import ImportedProofs.Discv5OnMessagePacket.X86_64Back
import ImportedProofs.Discv5OnMessagePacket.X86_64Held
import ImportedProofs.Discv5OnMessagePacket.X86_64Preserve
import ImportedProofs.Discv5OnMessagePacket.Ingress
import ImportedProofs.Discv5PacketEncode.X86_64Platform

namespace Discv5.OnMessagePacket.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

open SendMessage (Layout)
open PacketEncode (SameBytes)
open Crypto.X86_64 (byteView)


open PacketEncode.X86_64 (fixedRegs)
open SendMessage.X86_64 (FindHost)

variable {l : Layout} {i : Input} {d : SendMessage.Input} {base slot : Address} {s : Cpu}

theorem AtChild.ptr {port : Port} (start : AtChild base l slot port s)
    (arch : l.isa = .x86_64) : s.regs.rsp = l.sp - 64#64 := by
  rw [start.sp]
  simp [callSP,saveDepth,Layout.linkBytes,PacketEncode.Frame.linkSize,arch]

theorem AtChild.session_run {code : Address → Prop} {g : SessionFind.X86_64.Authority}
    (start : AtChild base l slot .session s)
    (v : l.Valid d) (sep : SendMessage.CodeSeparate l code)
    (arch : l.isa = .x86_64) (reply : l.origin = .reply)
    (table : PeerTable i d) (data : Reply.Before (byteView s.mem) l d)
    (host : FindHost l code g s) :
    SessionFind.X86_64.Entry g s ∧
    ∃ t es, SessionFind.X86_64.Completed s t es ∧ es.length ≤ 155414 ∧
      t.regs.rax = located l i ∧ Resume base l slot .session t ∧
      (∀ e ∈ es, SessionFind.X86_64.Granted g s e) ∧
      Intact l (byteView s.mem) (byteView t.mem) ∧
      SameBytes (byteView s.mem) (byteView t.mem) (OnMessagePacket.saves l) ∧
      fixedRegs t = fixedRegs s := by
  obtain ⟨entry,t,es,path,steps,result,abi,safe,frame⟩ :=
    search_completed v sep arch start.live (start.ptr arch)
      table reply start.args.2.1 (session_data data) start.forward host
  obtain ⟨before,saved⟩ := search_held (s := s) (t := t) v start.sp frame
  refine ⟨entry,t,es,path,steps,result,((scan_back start.live abi).1).resume arch start,
    safe,before,saved,?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,df,xmm,mmx,csr,fs,gs,_⟩ := abi
  exact Prod.ext fs (Prod.ext gs (Prod.ext xmm (Prod.ext csr (Prod.ext mmx df))))

theorem AtChild.scan_run {pass : Pass} {g : ChallengeFind.X86_64.Authority}
    (start : AtChild base l slot pass.port s)
    (v : l.Valid d) (arch : l.isa = .x86_64)
    (data : ChallengeView l i (pass.slots i) (byteView s.mem))
    (host : ChallengeFind.X86_64.PacketHost l g s) :
    ChallengeFind.X86_64.Entry g s ∧
    ∃ t es, ChallengeFind.X86_64.Completed s t es ∧ es.length ≤ 19998 ∧
      t.regs.rax = choice l (pass.result i) ∧ Resume base l slot pass.port t ∧
      (∀ e ∈ es, ChallengeFind.X86_64.Granted g s e) ∧
      ScanFrame l (byteView s.mem) (byteView t.mem) ∧
      SameBytes (byteView s.mem) (byteView t.mem) (OnMessagePacket.saves l) ∧
      (∀ k < 32, (byteView t.mem).read64 ((challengeSlot l k).base + 64) = pass.sent i k) ∧
      fixedRegs t = fixedRegs s := by
  have aligned : s.regs.rsp.toNat % 16 = 8 := by
    rw [start.sp]
    exact start.aligned
  obtain ⟨entry,t,es,path,steps,result,abi,safe,frame,sent⟩ :=
    ChallengeFind.X86_64.packet_completed v arch start.args.2.1 data
      start.live start.forward (start.ptr arch) aligned host
  refine ⟨entry,t,es,path,steps,result,((scan_back start.live abi).1).resume arch start,safe,
    ChallengeFind.X86_64.packet_frame (t := t) v arch start.args.2.1 data (start.ptr arch)
      frame,
    ChallengeFind.X86_64.scan_saved (t := t) v arch start.args.2.1 data (start.ptr arch)
      frame,sent,?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,df,xmm,mmx,csr,fs,gs,_⟩ := abi
  exact Prod.ext fs (Prod.ext gs (Prod.ext xmm (Prod.ext csr (Prod.ext mmx df))))

end Discv5.OnMessagePacket.X86_64
