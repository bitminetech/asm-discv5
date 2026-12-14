import ImportedProofs.Discv5PacketDecode.RISCV64.Version

namespace Discv5.PacketDecode.RISCV64

open Crypto.RISCV64
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 23000
set_option maxHeartbeats 5000000

def noncePrelude : List Site := (sites3.drop 10).take 5
def nonceInstructions : List Instruction :=
  [⟨.load .byte 23 22 8, 4⟩, ⟨.store .double 23 19 32, 4⟩, ⟨.addi 10 19 16, 4⟩,
    ⟨.addi 11 22 9, 4⟩, ⟨.addi 12 0 12, 2⟩]

def nonceArgs (s : CPU) : CPU := run nonceInstructions s

theorem nonce_args_shape (s : CPU) :
    (nonceArgs s).reg 10 = s.reg 19 + 16#64 ∧ (nonceArgs s).reg 11 = s.reg 22 + 9#64 ∧
    (nonceArgs s).reg 12 = 12#64 ∧
    (nonceArgs s).reg 23 = (s.mem.read8 (s.reg 22 + 8#64)).zeroExtend 64 ∧
    (nonceArgs s).mem = s.mem.write64 (s.reg 19 + 32#64) ((s.mem.read8 (s.reg 22 + 8#64)).zeroExtend 64) := by
  simp only [nonceArgs, nonceInstructions, run, List.foldl_cons, List.foldl_nil,
    Instruction.step, Width.load, Width.store, reg_put, reg_advance, memory_put, memory_advance]
  simp (config := {decide := true})

theorem nonce_args_executed {linked : LinkedImage} {s : CPU}
    (pc : s.pc = linkedAddress linked + 214#64)
    (loaded : WrapperLoaded linked (linkedAddress linked) s.mem)
    (exec : s.mem.canExec (linkedAddress linked) fetchExtent = true)
    (read : (Access.read (s.reg 22 + 8#64) .byte).permitted s.mem = true)
    (write : (Access.write (s.reg 19 + 32#64) .double).permitted s.mem = true) :
    LogicalLocalPath linked (linkedAddress linked) s noncePrelude (nonceArgs s) ∧
    (nonceArgs s).pc = linkedAddress linked + 232#64 := by
  have order : linearSpans 214 noncePrelude 232 := by decide +kernel
  have exactCode : noncePrelude.filterMap projectedInstruction = nonceInstructions := by decide +kernel
  have members : ∀ site ∈ noncePrelude, site ∈ sites linked := by
    intro site member
    have here : site ∈ sites3 := List.mem_of_mem_drop (List.mem_of_mem_take member)
    unfold sites
    simp only [List.mem_append]
    tauto
  have grants : ∀ action ∈ Discv5.Reseed.RISCV64.dataTrace
      (noncePrelude.filterMap projectedInstruction) s, action.permitted s.mem = true := by
    rw [exactCode]
    intro action h
    simp (config := {decide := true}) [nonceInstructions, Discv5.Reseed.RISCV64.dataTrace,
      Instruction.step, Op.accesses, reg_put, reg_advance] at h
    rcases h with rfl | rfl
    · exact read
    · exact write
  have path := (LinearMemory.of_trace order loaded exec grants).replay order members
    (image_fits linked) (image_aligned linked) pc
  rw [exactCode] at path
  exact path

def authSizeSites : List Site := sites3.drop 16
def loadAuthSize (s : CPU) : CPU := run (staticBE16Instructions 21 24) s

theorem load_auth_size_shape (s : CPU) :
    (loadAuthSize s).reg 24 = staticBE16 s (s.reg 22 + 21#64) ∧
    (loadAuthSize s).mem = s.mem := by
  simp only [loadAuthSize, staticBE16Instructions, run, List.foldl_cons, List.foldl_nil,
    Instruction.step, Width.load, reg_put, reg_advance, memory_put, memory_advance, staticBE16]
  simp (config := {decide := true}) [BitVec.add_assoc]

theorem load_auth_size_executed {linked : LinkedImage} {s : CPU}
    (pc : s.pc = linkedAddress linked + 236#64)
    (loaded : WrapperLoaded linked (linkedAddress linked) s.mem)
    (exec : s.mem.canExec (linkedAddress linked) fetchExtent = true)
    (hi : (Access.read (s.reg 22 + 21#64) .byte).permitted s.mem = true)
    (lo : (Access.read (s.reg 22 + 22#64) .byte).permitted s.mem = true) :
    LogicalLocalPath linked (linkedAddress linked) s authSizeSites (loadAuthSize s) ∧
    (loadAuthSize s).pc = linkedAddress linked + 250#64 := by
  have order : linearSpans 236 authSizeSites 250 := by decide +kernel
  have exactCode : authSizeSites.filterMap projectedInstruction = staticBE16Instructions 21 24 := by decide +kernel
  have members : ∀ site ∈ authSizeSites, site ∈ sites linked := by
    intro site member
    have here : site ∈ sites3 := List.mem_of_mem_drop member
    unfold sites
    simp only [List.mem_append]
    tauto
  have grants : ∀ action ∈ Discv5.Reseed.RISCV64.dataTrace
      (authSizeSites.filterMap projectedInstruction) s, action.permitted s.mem = true := by
    rw [exactCode]
    intro action h
    simp (config := {decide := true}) [staticBE16Instructions, Discv5.Reseed.RISCV64.dataTrace,
      Instruction.step, Op.accesses, reg_put, reg_advance] at h
    rcases h with rfl | rfl
    · exact hi
    · exact lo
  have path := (LinearMemory.of_trace order loaded exec grants).replay order members
    (image_fits linked) (image_aligned linked) pc
  rw [exactCode] at path
  exact path

end Discv5.PacketDecode.RISCV64
