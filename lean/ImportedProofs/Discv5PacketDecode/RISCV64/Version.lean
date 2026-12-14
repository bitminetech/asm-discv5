import ImportedProofs.Discv5PacketDecode.RISCV64.ProtocolLoop

namespace Discv5.PacketDecode.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.LogDistance.RISCV64 (Site)

set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

def staticBE16 (s : CPU) (position : Addr) : BitVec 64 :=
  ((s.mem.read8 position).zeroExtend 64 <<< 8) ||| (s.mem.read8 (position + 1#64)).zeroExtend 64

theorem staticBE16_zero (s : CPU) (position : Addr) :
    staticBE16 s position = 0#64 ↔ s.mem.read8 position = 0#8 ∧ s.mem.read8 (position + 1#64) = 0#8 := by
  unfold staticBE16
  generalize s.mem.read8 position = hi
  generalize s.mem.read8 (position + 1#64) = lo
  rw [BitVec.or_eq_zero_iff]
  simp only [← BitVec.toNat_inj, BitVec.toNat_shiftLeft, BitVec.zeroExtend,
    BitVec.toNat_setWidth_of_le (show 8 ≤ 64 by decide),
    Nat.shiftLeft_eq, BitVec.toNat_ofNat]
  omega

def staticBE16Instructions (offset : Addr) (dest : Reg) : List Instruction :=
  [⟨.load .byte 5 22 offset, 4⟩, ⟨.load .byte 6 22 (offset + 1#64), 4⟩,
   ⟨.slli 5 5 8, 2⟩, ⟨.or dest 5 6, 4⟩]

def versionSites : List Site := (sites3.drop 5).take 4
def versionBranchSite : Site := sites3[9]'(by decide)
def loadVersion (s : CPU) : CPU := run (staticBE16Instructions 6 5) s
def rejectZeroVersion (s : CPU) : CPU := (⟨.branch .eq 5 0 330, 4⟩ : Instruction).step s

theorem load_version_shape (s : CPU) :
    (loadVersion s).reg 5 = staticBE16 s (s.reg 22 + 6#64) ∧ (loadVersion s).mem = s.mem := by
  simp only [loadVersion, staticBE16Instructions, run, List.foldl_cons, List.foldl_nil,
    Instruction.step, Width.load, reg_put, reg_advance, memory_put, memory_advance, staticBE16]
  simp (config := {decide := true}) [BitVec.add_assoc]

theorem load_version_executed {linked : LinkedImage} {s : CPU}
    (pc : s.pc = linkedAddress linked + 196#64)
    (loaded : WrapperLoaded linked (linkedAddress linked) s.mem)
    (exec : s.mem.canExec (linkedAddress linked) fetchExtent = true)
    (hi : (Access.read (s.reg 22 + 6#64) .byte).permitted s.mem = true)
    (lo : (Access.read (s.reg 22 + 7#64) .byte).permitted s.mem = true) :
    LogicalLocalPath linked (linkedAddress linked) s (versionSites ++ [versionBranchSite])
      (rejectZeroVersion (loadVersion s)) ∧
    (rejectZeroVersion (loadVersion s)).pc =
      (if staticBE16 s (s.reg 22 + 6#64) = 0#64 then linkedAddress linked + 540#64
       else linkedAddress linked + 214#64) ∧
    (rejectZeroVersion (loadVersion s)).mem = s.mem := by
  have order : linearSpans 196 versionSites 210 := by decide +kernel
  have exactCode : versionSites.filterMap projectedInstruction = staticBE16Instructions 6 5 := by decide +kernel
  have members : ∀ site ∈ versionSites, site ∈ sites linked := by
    intro site member
    have here : site ∈ sites3 := List.mem_of_mem_drop (List.mem_of_mem_take member)
    unfold sites
    simp only [List.mem_append]
    tauto
  have grants : ∀ action ∈ Discv5.Reseed.RISCV64.dataTrace
      (versionSites.filterMap projectedInstruction) s, action.permitted s.mem = true := by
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
  change LogicalLocalPath linked (linkedAddress linked) s versionSites (loadVersion s) ∧
    (loadVersion s).pc = linkedAddress linked + 210#64 at path
  have shape := load_version_shape s
  have test : siteAt linked 210 = some versionBranchSite := by cases linked <;> rfl
  have branch : LogicalLocalPath linked (linkedAddress linked) (loadVersion s) [versionBranchSite]
      (rejectZeroVersion (loadVersion s)) :=
    local_step (op := .branch .eq 5 0 330) test rfl (by decide +kernel) path.2
      (shape.2.symm ▸ loaded) (shape.2.symm ▸ exec) (fun _ h => False.elim (List.not_mem_nil h))
  refine ⟨path.1.append branch, ?_⟩
  have zero : (loadVersion s).reg 0 = 0#64 := rfl
  unfold rejectZeroVersion
  simp only [Instruction.step, Branch.taken, shape.1, zero]
  by_cases empty : staticBE16 s (s.reg 22#5 + 6#64) = 0#64 <;>
    simp [empty, path.2, CPU.advance, BitVec.add_assoc, shape.2]

end Discv5.PacketDecode.RISCV64
