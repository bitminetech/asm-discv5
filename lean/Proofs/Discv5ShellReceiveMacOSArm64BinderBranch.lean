import Proofs.Discv5ShellReceiveMacOSArm64BinderStack

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellReceive.MacOS.Imports
open Discv5.ShellSockaddr.ARM64 (observe Observation)
open Discv5.Bucket.ARM64 (savePair)

set_option maxRecDepth 8000
set_option maxHeartbeats 2400000

namespace Binding

variable {base slide binder : Address} {i : Image (BitVec 32)} {s t u : State} {m : Memory}

theorem common_branch (base : Address) (a : Mapping slide i s.mem)
    (live : s.status = .Running) (pc : s.pc = armCommon + 12#64 + slide)
    (readable : s.mem.canRead (page s.pc + 0x5000 + 0x38) 8 = true)
    (pointer : s.mem.read64 (page s.pc + 0x5000 + 0x38) = binder) :
    ImportedExec base slide i s
      [⟨s.pc,none,none⟩, ⟨s.pc+4,some (page s.pc + 0x5000 + 0x38,8),none⟩, ⟨s.pc+4+4,none,none⟩]
      ((s.writeReg64 (.gpr 16) binder).setPC binder) := by
  let p := linkedProgram base
  let prep := (s.writeReg64 (.gpr 16) (page s.pc + 0x5000)).advancePC
  let ready := (prep.writeReg64 (.gpr 16) binder).advancePC
  have first : p.evalInst (.adr true (.gpr 16) 0x5000) s = prep := rfl
  have second : p.evalInst (.ldr .W64 .X64 false (.gpr 16)
      (.Offset (.gpr 16) 0x38)) prep = ready := by
    have grant : prep.mem.canRead (prep.readReg64 (.gpr 16) + 0x38) 8 = true := readable
    have reg : prep.mem.read64 (prep.readReg64 (.gpr 16) + 0x38) = binder := pointer
    change (if !(prep.mem.canRead (prep.readReg64 (.gpr 16) + 0x38) 8) then _ else _) = _
    rw [grant]
    simp only [Bool.not_true,Bool.false_eq_true,if_false,Memory.readSized,State.writeReg]
    rw [reg]
  have branch : p.evalInst (.br (.gpr 16)) ready = (s.writeReg64 (.gpr 16) binder).setPC binder := by
    have run := stub_execution p s 0x5000 0x38 binder readable pointer
    simp only [stubPath,List.foldl_cons,List.foldl_nil,first,second] at run
    exact run
  have swap (x y z : Address) : x+y+z = x+z+y := by ac_rfl
  obtain ⟨f,d⟩ := a.common 3
  obtain ⟨g,e⟩ := a.common 4
  obtain ⟨h,k⟩ := a.common 5
  refine retire_cons a f d live pc first rfl ?_
  refine retire_cons (s := prep) a g e live ?_ second rfl ?_
  · change s.pc + 4#64 = armCommon + 16#64 + slide
    rw [pc,swap]
    rfl
  refine retire_cons (s := ready) a h k live ?_ branch rfl (.done _)
  change s.pc + 4#64 + 4#64 = armCommon + 20#64 + slide
  rw [pc,swap (armCommon + 12#64),swap]
  rfl

end Binding

end Discv5.ShellReceive.MacOS.ARM64
