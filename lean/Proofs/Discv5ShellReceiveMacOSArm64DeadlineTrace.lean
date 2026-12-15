import Proofs.Discv5ShellReceiveMacOSArm64AccessCut

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellReceive.MacOS.Imports
open Discv5.ShellSockaddr.ARM64 (observe Observation)

set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)
open Discv5.ShellReceive (ReceiveRequest)
open Discv5.ShellReceive.MacOSQueue (Queue CancelState)

open Discv5.ShellReceive.MacOS.X86_64 (PairPollResult)
open Now (savedBase)

open Discv5.ShellNow.ARM64.System (Loaded sitePC)

def deadlineTrace (s : State) : List Observation :=
  [⟨s.pc,none,none⟩,⟨s.pc+4,some (s.readReg64 (.gpr 20),8),none⟩,⟨s.pc+4+4,none,none⟩]

theorem deadline_trace {s t : State} {base stop : Address} {xs : List Observation}
    (image : Loaded Linked.words base s.mem) (pc : s.pc = sitePC base 9)
    (read : s.mem.canRead (s.readReg64 (.gpr 20)) 8 = true)
    (run : Segment base stop s xs t) (size : xs.length = 3) : xs = deadlineTrace s := by
  have pos : (saveSample s).pc = sitePC base 10 := by
    change s.pc + 4 = _
    rw [pc]
    simp [sitePC,BitVec.add_assoc]
  have next : (loadDeadline s).pc = sitePC base 11 := by
    change s.pc + 4 + 4 = _
    rw [pc]
    simp [sitePC,BitVec.add_assoc]
  have d : ∀ j : Fin 3, decode (Linked.words.get ⟨9 + j.val,by rw [Linked.length]; exact Nat.lt_trans (Nat.add_lt_add_left j.isLt 9) (by decide)⟩) =
      some (timebaseArgIns j) := by decide +kernel
  obtain ⟨_,rfl,k,body⟩ := run.uncons ⟨9, by decide⟩ pc image (d 0) (n := 2) size
  have first : (linkedProgram base).evalInst (timebaseArgIns 0) s = saveSample s :=
    Discv5.Action.ARM64.move_gpr base s (.gpr 22) .x0
  rw [first] at body
  obtain ⟨_,rfl,m,tail⟩ := body.uncons ⟨10, by decide⟩ pos image (d 1) (n := 1) k
  have load : (linkedProgram base).evalInst (timebaseArgIns 1) (saveSample s) =
      loadDeadline s := by
    change (if !(s.mem.canRead (s.readReg64 (.gpr 20) + 0#64) 8) then _ else _) = _
    rw [BitVec.add_zero, read]
    change ((saveSample s).writeReg64 (.gpr 23)
      (s.mem.read64 (s.readReg64 (.gpr 20) + 0#64))).advancePC = _
    rw [BitVec.add_zero]
    rfl
  rw [load] at tail
  obtain ⟨_,rfl,n,_⟩ := tail.uncons ⟨11, by decide⟩ next image (d 2) (n := 0) m
  rw [List.eq_nil_of_length_eq_zero n]
  change [Observation.mk s.pc none none,⟨s.pc+4,some (s.readReg64 (.gpr 20)+0#64,8),none⟩,
    ⟨s.pc+4+4,none,none⟩] = _
  rw [BitVec.add_zero]
  rfl

end Discv5.ShellReceive.MacOS.ARM64
