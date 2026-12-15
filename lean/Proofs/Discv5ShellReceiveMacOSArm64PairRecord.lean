import Proofs.Discv5ShellReceiveMacOSArm64RegistrationFailure
import Proofs.Discv5ShellReceiveMacOSArm64Poll

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (Within observe Observation)
open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

open Discv5.ShellReceive.MacOSQueue (CancelState)

namespace Timer

variable {c : Context} {s t u : State}

open Discv5.ShellReceive.MacOSQueue (Queue)
open Discv5.Bucket.ARM64 (read64_write64 read64_write64_disjoint write64_outside)

def pollArgs (s : State) (i : Nat) :=
  let y := recordState s 4
  let z := (y.setMem (y.mem.write32 (s.sp+212) 1)).advancePC
  let address := (z.writeReg64 .x0 (s.sp+200)).advancePC
  let count := (address.writeReg32 .x1 2).advancePC
  match i with
  | 0 => s
  | 1 => recordState s 1
  | 2 => recordState s 2
  | 3 => recordState s 3
  | 4 => y
  | 5 => z
  | 6 => address
  | 7 => count
  | _ => (count.writeReg64 .x2 0xffffffff).advancePC

def pollIns (i : Fin 8) : Instr :=
  match i.val with
  | 0 => .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 0)
  | 1 => .str .W32 (.gpr 9) (.Offset .sp 200)
  | 2 => .moveWide .W32 .MOVZ (.gpr 9) 1 0
  | 3 => .str .W32 (.gpr 9) (.Offset .sp 204)
  | 4 => .str .W32 (.gpr 9) (.Offset .sp 212)
  | 5 => .addSubImm .W64 .ADD .x0 .sp 200 false
  | 6 => .moveWide .W32 .MOVZ .x1 2 0
  | _ => .moveWide .W32 .MOVN .x2 0 0

def pollMemory (sp socket : Address) (m : Memory) :=
  ((m.write32 (sp+200) (socket.truncate 32)).write32 (sp+204) 1).write32 (sp+212) 1

theorem poll_block (a : Area c) (x : WritePoint c s 82)
    (read : s.mem.canRead (s.readReg64 (.gpr 19)) 8 = true) :
    Block c.base 82 8 (pollArgs s) pollIns ∧ Access c (pollArgs s 5).mem := by
  have h := x.active
  have space (off : Nat) (fit : off+4 ≤ 272) : WritableSpan c.base (atOffset s.sp off) 4 := by
    rw [h.stack]; exact a.frame.subspan off 4 fit
  have start : Access c s.mem := ⟨h.loans,x.write⟩
  have first : Access c (pollArgs s 2).mem :=
    start.word ((pollSocket s).truncate 32) (space 200 (by decide))
  have both : Access c (pollArgs s 4).mem := first.word 1 (space 204 (by decide))
  have last : Access c (pollArgs s 5).mem := both.word 1 (space 212 (by decide))
  have mid : (pollArgs s 3).mem.canWrite (s.sp+204) 4 = true := by
    rw [h.stack]; exact first.part 204 4 (by decide)
  have final : (pollArgs s 4).mem.canWrite (s.sp+212) 4 = true := by
    rw [h.stack]; exact both.part 212 4 (by decide)
  have block : Block c.base 82 8 (pollArgs s) pollIns := by
    refine ⟨by decide,x.pc,h.live,?_,by decide +kernel,?_,?_⟩
    · rintro ⟨n,hn⟩
      rcases datagramCases ⟨n,hn⟩ with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact h.loans.idle.image
      · exact h.loans.idle.image
      · exact first.loans.idle.image
      · exact first.loans.idle.image
      · exact both.loans.idle.image
      · exact last.loans.idle.image
      · exact last.loans.idle.image
      · exact last.loans.idle.image
    · rintro ⟨n,hn⟩
      rcases datagramCases ⟨n,hn⟩ with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · change (if !(s.mem.canRead (s.readReg64 (.gpr 19) + 0#64) 8) then _ else _) = _
        rw [BitVec.add_zero,read]
        change (s.writeReg64 (.gpr 9) (s.mem.read64 (s.readReg64 (.gpr 19) + 0#64))).advancePC = _
        rw [BitVec.add_zero]; rfl
      · exact localStore c.base (pollArgs s 1) .W32 (.gpr 9) 200 h.aligned (x.grant 200 4 (by decide))
      · rfl
      · exact localStore c.base (pollArgs s 3) .W32 (.gpr 9) 204 h.aligned mid
      · exact localStore c.base (pollArgs s 4) .W32 (.gpr 9) 212 h.aligned final
      · exact addImmediate c.base (pollArgs s 5) .x0 .sp 200
      · rfl
      · let p := pollArgs s 7
        change (linkedProgram c.base).evalInst (.moveWide .W32 .MOVN .x2 0 0) p =
          (p.writeReg64 .x2 0xffffffff).advancePC
        simp [Program.evalInst,execInstWithSvc,State.writeReg,BitVec.shiftLeft_zero]
    · rintro ⟨n,hn⟩
      rcases datagramCases ⟨n,hn⟩ with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨rfl,rfl⟩
  exact ⟨block,last⟩

theorem pair_setup (a : Area c) (x : WritePoint c s 82)
    (read : s.mem.canRead (s.readReg64 (.gpr 19)) 8 = true) :
    let t := pollArgs s 8
    ∃ tr, tr.length = 8 ∧ Segment c.base c.stop s tr t ∧ WritePoint c t 90 ∧
      Kept s t ∧ t.mem = pollMemory c.sp (pollSocket s) s.mem ∧
      t.readReg64 (.gpr 22) = s.readReg64 (.gpr 22) ∧
      t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) ∧
      request (.common .poll) t = .common (.poll (c.sp+200) 2 0xffffffff) := by
  have h := x.active
  obtain ⟨block,last⟩ := poll_block a x read
  obtain ⟨tr,len,path,site,live⟩ := block.run h.loans.idle.outside 8 (by decide)
  have kept : Kept s (pollArgs s 8) := ⟨rfl,rfl,rfl⟩
  refine ⟨tr,len,path,⟨h.replace rfl kept live last.loans,site,last.frame⟩,kept,?_,rfl,rfl,?_⟩
  · rw [← h.stack]; rfl
  · rw [← h.stack]; rfl

end Timer

end Discv5.ShellReceive.MacOS.ARM64
