import ImportedProofs.Discv5OnHandshake.ARM64ChallengeFrame
import ImportedProofs.Discv5PacketEncode.ARM64Platform

namespace Discv5.OnHandshake.ARM64
open SendMessage (Layout)
open Arm64

set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

variable {base : Word} {l : Layout} {d : SendMessage.Input} {q : Pointers}
  {i : Input} {s t : State}

open OnMessagePacket (challengeSlot choice ScanFrame Retained callSP saveDepth)
open PacketEncode (SameBytes)
open PacketEncode.ARM64 (fixedRegs platform_of_kept)

theorem scan_back (live : s.status = .Running)
    (abi : t.pc = ChallengeFind.ARM64.returnPC s ∧ t.sp = s.sp ∧
      ChallengeFind.ARM64.keptMachine t = ChallengeFind.ARM64.keptMachine s ∧
      ∀ r, ChallengeFind.ARM64.preservedRegister r = true →
        t.readReg64 (.gpr r) = s.readReg64 (.gpr r)) : Back s t := by
  obtain ⟨pc,sp,sys,regs⟩ := abi
  exact ⟨pc,sp,(congrArg State.status sys).trans live,regs 28 rfl,regs 21 rfl,
    regs 19 rfl,regs 20 rfl,regs 23 rfl,regs 22 rfl⟩

theorem AtChild.scan_run
    (start : AtChild base l q .probe s)
    (v : l.Valid d) (arch : l.isa = .arm64)
    (work : q.work = l.scratch.base)
    (data : ChallengeView l i s.mem)
    (host : ChallengeFind.ARM64.PacketHost l s) :
    ChallengeFind.ARM64.Entry s ∧
    ∃ t es, ChallengeFind.ARM64.Completed s t es ∧ es.length ≤ 15519 ∧
      t.readReg64 (.gpr 0) = choice l (probe i) ∧ Resume base l q .probe t ∧
      (∀ e ∈ es, ChallengeFind.ARM64.Granted s e) ∧
      ScanFrame l s.mem t.mem ∧
      SameBytes s.mem t.mem (OnMessagePacket.saves l) ∧
      (∀ k < 32, t.mem.read64 ((challengeSlot l k).base + 64) = timestamp i k) ∧
      fixedRegs t = fixedRegs s := by
  have aligned : s.sp.toNat % 16 = 0 := by
    rw [start.sp]
    exact start.aligned
  obtain ⟨entry,t,es,path,steps,result,abi,safe,frame,_,sent⟩ :=
    ChallengeFind.ARM64.handshake_completed v arch (challenge_args start work) data
      start.live (start.ptr arch) aligned host
  refine ⟨entry,t,es,path,steps,result,(scan_back start.live abi).resume arch start,safe,
    ChallengeFind.ARM64.handshake_frame (t := t) v arch (challenge_args start work) data (start.ptr arch)
      frame,
    ChallengeFind.ARM64.handshake_saved (t := t) v arch (challenge_args start work) data (start.ptr arch)
      frame,sent,?_⟩
  exact platform_of_kept abi.2.2.1 (abi.2.2.2 18 rfl)

end Discv5.OnHandshake.ARM64
