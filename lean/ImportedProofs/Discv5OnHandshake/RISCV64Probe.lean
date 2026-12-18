import ImportedProofs.Discv5OnHandshake.RISCV64ChallengeFrame
import ImportedProofs.Discv5PacketEncode.RISCV64Platform

namespace Discv5.OnHandshake.RISCV64
open SendMessage (Layout)
open LogDistance.RISCV64 (Machine)
open Bucket.RISCV64 (Placement)
open PacketEncode.RISCV64 (ramView)

set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

variable {base : Word} {l : Layout} {d : SendMessage.Input} {q : Pointers}
  {i : Input} {s t : Machine} {p : Placement}

open OnMessagePacket (challengeSlot choice ScanFrame Retained callSP saveDepth)
open PacketEncode (SameBytes)
open PacketEncode.RISCV64 (fixedRegs)

theorem AtChild.ptr {port : Port} (start : AtChild base l q port s)
    (arch : l.isa = .riscv64) : s.regs.get? .x2 = some (l.sp - 112#64) := by
  rw [start.sp]
  simp [callSP,saveDepth,Layout.linkBytes,PacketEncode.Frame.linkSize,arch]

theorem AtChild.scan_run
    (start : AtChild base l q .probe s)
    (v : l.Valid d) (arch : l.isa = .riscv64)
    (work : q.work = l.scratch.base)
    (data : ChallengeView l i (ramView p s))
    (mapping : ∀ q, Retained l q → ∀ b, l.stack.Contains b ∨ l.stateArea.Contains b →
      p.physical q = p.physical b → q = b)
    (host : ChallengeFind.RISCV64.PacketHost l p s (childPC base (targetChild .probe))) :
    ChallengeFind.RISCV64.Entry p s (childPC base (targetChild .probe)) ∧
    ∃ t es, ChallengeFind.RISCV64.Completed (childPC base (targetChild .probe)) s t es ∧ es.length ≤ 20000 ∧
      t.regs.get? .x10 = some (choice l (probe i)) ∧ Resume base l q .probe t ∧
      (∀ e ∈ es, ChallengeFind.RISCV64.Granted p s (childPC base (targetChild .probe)) e) ∧
      ScanFrame l (ramView p s) (ramView p t) ∧
      SameBytes (ramView p s) (ramView p t) (OnMessagePacket.saves l) ∧
      (∀ k < 32, (ramView p t).read64 ((challengeSlot l k).base + 64) = timestamp i k) ∧
      fixedRegs t = fixedRegs s := by
  have aligned : (ChallengeFind.RISCV64.stackPointer s).toNat % 16 = 0 := by
    rw [ChallengeFind.RISCV64.stackPointer,start.sp]
    exact start.aligned
  obtain ⟨entry,t,es,path,steps,result,abi,safe,frame,sent⟩ :=
    ChallengeFind.RISCV64.handshake_completed v arch (challenge_args start work) data
      start.pc (start.ptr arch) start.link aligned host
  have back : Back s t := by
    obtain ⟨pc,sp,regs,_⟩ := abi
    refine ⟨?_,sp,regs 11 (by decide),regs 4 (by decide),regs 2 (by decide),
      regs 3 (by decide),regs 6 (by decide),regs 5 (by decide)⟩
    rw [pc,LogDistance.RISCV64.link,start.link]
    rfl
  refine ⟨entry,t,es,path,steps,result,back.resume arch start,safe,
    ChallengeFind.RISCV64.handshake_frame (t := t) v arch (challenge_args start work) data (start.ptr arch)
      (fun q h => mapping q (.inl h)) frame,
    ChallengeFind.RISCV64.handshake_saved (t := t) v arch (challenge_args start work) data (start.ptr arch)
      (fun q h => mapping q (.inr h)) frame,sent,?_⟩
  exact Prod.ext (abi.2.2.2.registers .x3 rfl) (abi.2.2.2.registers .x4 rfl)

end Discv5.OnHandshake.RISCV64
