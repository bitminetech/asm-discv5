import ImportedProofs.Discv5ReseedRISCV64.PostCopy

namespace Discv5.Reseed.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxRecDepth 17000
set_option maxHeartbeats 7000000

def resumeState (s : CPU) : CPU := run shaArgs s

theorem resumed_registers (s : CPU) :
    (resumeState s).reg 2 = s.reg 2 ∧ (resumeState s).reg 9 = s.reg 9 ∧
    (resumeState s).reg 10 = s.reg 2 + 112 ∧ (resumeState s).reg 11 = s.reg 9 + 112 := by
  have equation (r : Reg) : (resumeState s).reg r =
      ((s.put 10 (s.reg 2 + 112)).put 11 (s.reg 9 + 112)).reg r := by
    have same := congrArg (fun t : CPU => t.reg r) (sha_args s)
    exact same
  simp (config := {decide := true}) only [equation, reg_put, if_true, if_false, and_self]

theorem resumed_memory (s : CPU) : (resumeState s).mem = s.mem := by
  have same := congrArg CPU.mem (sha_args s)
  exact same

theorem resume_is_shaArgs :
    resumeSites.filterMap projectedInstruction = shaArgs := by decide +kernel

theorem nativeResume {which : LinkedImage} {base : Addr} {s initial : CPU}
    {layout : TranslatedMemory} {m entered : RegisterMachine}
    (view : VirtualState layout m s) (platform : VirtualSHAPlatform layout entered initial)
    (stable : SystemRegistersAgree entered m) (permissions : SamePermission initial s)
    (frame : RAMFrame layout.owned entered m)
    (loaded : WrapperLoaded which base s.mem)
    (executable : s.mem.canExec base (image which).length = true)
    (fit : base.toNat + (image which).length ≤ 2^64) (aligned : base.toNat % 4 = 0)
    (pc : s.pc = base + 80#64) :
    ∃ out, NativeLocalPath m (resumeSites.map (·.instr)) out ∧
      VirtualState layout out (resumeState s) ∧ (resumeState s).pc = base + 86#64 ∧
      SystemRegistersAgree m out ∧ RAMFrame layout.owned m out := by
  have order := fragment_offsets.2.1
  have empty : ∀ a ∈ dataTrace (resumeSites.filterMap projectedInstruction) s,
      a.permitted s.mem = true := by
    rw [resume_is_shaArgs, (arguments_trace s).2]
    intro a h
    exact False.elim (List.not_mem_nil h)
  have access := LocalAccesses.of_trace order loaded executable empty
  obtain ⟨path,endPC⟩ := access.linear order (fragment_members which).2.1 fit aligned pc
  rw [resume_is_shaArgs] at path endPC
  obtain ⟨out,run,after,system,ram⟩ := path.native platform view stable permissions frame
  exact ⟨out,run,after,endPC,system,ram⟩

end Discv5.Reseed.RISCV64
