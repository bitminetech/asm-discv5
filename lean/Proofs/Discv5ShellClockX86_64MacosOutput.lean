import Proofs.Discv5ShellClockX86_64MacosBranch

namespace Discv5.ShellClock.X86_64.Macos
open X86 Discv5.Baseline
open Discv5.ShellNow.X86_64.MacOS (Grants)
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

def stored (s t : Cpu) : Cpu :=
  let u := branched s t false
  {u with mem := u.mem.writeSize .q (output s) u.regs.rax, rip := pcAt s.rip 13}

theorem output_step {g : Grants} {clockAPI rngAPI : Val} {s t : Cpu} (entry : Entry g clockAPI rngAPI s) (random : RandomCompletion)
    (live : t.ms = none) (saved : t.regs.rbx = output s) (stable : CodeStable s t) :
    Replay random rngAPI s.rip (continuation s) (output s) (branched s t false)
      [observe (branched s t false) (instruction 12)] (stored s t) := by
  have run : step ⟨.mov .q (.mem {base := some .rbx}) (.reg .rax), 3⟩ (branched s t false) = stored s t := by
    simp [stored, branched, tested, output, step, wellFormed2, Operand.isMem, Cpu.stopped, live,
      Cpu.setRip, Cpu.setReg, Cpu.setFlags, Cpu.getReg, Cpu.readOperand, Cpu.writeOperand,
      Regs.set, Regs.get, Ea.addr, Ea.offset, Cpu.writeMem, BitVec.and_allOnes, Value.writeView, Value.trunc, Size.mask, saved,
      pcAt, offsets, BitVec.add_assoc]
    constructor
    · decide +kernel
    · congr 1
      bv_decide
  have code : CodeStable s (branched s t false) := stable
  have active : (branched s t false).ms = none := live
  have guards := slot_guards entry 12 (s := branched s t false) rfl (entry.returnOutside _ (by simp))
  exact userStep entry random 12 active guards.1 guards.2 code rfl run

theorem stored_stable {g : Grants} {clockAPI rngAPI : Val} {s t : Cpu} (entry : Entry g clockAPI rngAPI s) (stable : CodeStable s t) :
    CodeStable s (stored s t) := by
  intro a code
  change (t.mem.writeSize .q (output s) t.regs.rax).read a = s.mem.read a
  unfold Mem.writeSize
  rw [Discv5.Bucket.X86_64.writeN_outside, stable a code]
  intro j hj eq
  change j < 8 at hj
  have inTick : (tick s).Contains (output s + BitVec.ofNat 64 j) := by
    apply Discv5.ENREndpoint.X86_64.region_offset _ (entry.valid (tick s) (by simp))
    change j < 40
    omega
  exact (entry.stable (tick s) (by simp) (text s.rip) (by simp)) a code (eq ▸ inTick)

end Discv5.ShellClock.X86_64.Macos
