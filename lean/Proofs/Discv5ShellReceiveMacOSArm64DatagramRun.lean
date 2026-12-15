import Proofs.Discv5ShellReceiveMacOSArm64ReceiveArgs
import Proofs.Discv5ShellReceiveMacOSArm64BlockRun
import Proofs.Discv5ShellReceiveMacOSArm64Copyout

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (Within observe Observation)
open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

def datagramState (s : State) (n : Nat) : State :=
  let t4 := ((readSocket s).writeReg64 .x1 (s.readReg64 (.gpr 21) + 56)).advancePC
  let t5 := (t4.writeReg64 .x2 1280).advancePC
  let t6 := (t5.writeReg32 (.gpr 3) 128).advancePC
  let t7 := (t6.writeReg64 (.gpr 4) (s.sp + 64)).advancePC
  match n with
  | 0 => s
  | 1 => senderLength s
  | 2 => senderLengthStore s
  | 3 => readSocket s
  | 4 => t4
  | 5 => t5
  | 6 => t6
  | 7 => t7
  | _ => (t7.writeReg64 (.gpr 5) (s.sp + 192)).advancePC

def datagramInstruction (i : Fin 8) := prepareDatagram[i.val]'i.isLt

theorem datagramCases (i : Fin 8) : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨
    i.val = 4 ∨ i.val = 5 ∨ i.val = 6 ∨ i.val = 7 := by have := i.isLt; omega

theorem datagram_block {base : Address} {s : State}
    (live : s.status = .Running) (pc : s.pc = sitePC base 180)
    (aligned : s.spAligned = true) (writeLen : s.mem.canWrite (s.sp + 192) 4 = true)
    (readFd : (senderLengthStore s).mem.canRead (s.readReg64 (.gpr 19)) 8 = true)
    (image : Loaded Linked.words base s.mem)
    (saved : Loaded Linked.words base (senderLengthStore s).mem) :
    Block base 180 8 (datagramState s) datagramInstruction := by
  have socket : (linkedProgram base).evalInst (.ldr .W64 .X64 false .x0 (.Offset (.gpr 19) 0))
      (senderLengthStore s) = readSocket s := by
    change (if !((senderLengthStore s).mem.canRead
        ((senderLengthStore s).readReg64 (.gpr 19) + 0#64) 8) then _ else _) = _
    rw [BitVec.add_zero]
    rw [show (senderLengthStore s).readReg64 (.gpr 19) = s.readReg64 (.gpr 19) by rfl, readFd]
    change (((senderLengthStore s).writeReg64 .x0
      ((senderLengthStore s).mem.read64 ((senderLengthStore s).readReg64 (.gpr 19) + 0#64))).advancePC) = _
    rw [BitVec.add_zero]
    rfl
  refine ⟨by rw [Linked.length]; decide, pc, live, ?_, ?_, ?_, ?_⟩
  · rintro ⟨n, h⟩
    rcases datagramCases ⟨n, h⟩ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact image
    · exact image
    all_goals exact saved
  · decide +kernel
  · rintro ⟨n, h⟩
    rcases datagramCases ⟨n, h⟩ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · exact localStore base (senderLength s) _ _ _ aligned writeLen
    · exact socket
    · exact addImmediate base (readSocket s) .x1 (.gpr 21) 56
    · rfl
    · rfl
    · exact addImmediate base (datagramState s 6) (.gpr 4) .sp 64
    · exact addImmediate base (datagramState s 7) (.gpr 5) .sp 192
  · rintro ⟨n, h⟩
    rcases datagramCases ⟨n, h⟩ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨rfl, rfl⟩

end Discv5.ShellReceive.MacOS.ARM64
