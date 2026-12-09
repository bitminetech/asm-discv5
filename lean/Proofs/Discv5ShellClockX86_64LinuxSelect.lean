import Proofs.Discv5ShellClockX86_64LinuxZero

namespace Discv5.ShellClock.X86_64.Linux
open X86 Discv5.Baseline
open Discv5.ShellNow.X86_64.Linux (Grants)
open Discv5.ShellClock.RISCV64.Linux (RandomReply)
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

theorem random_status_eq_full (reply : RandomReply) : reply.status = 32#64 ↔ reply.full := by
  cases reply with
  | copied bytes bound =>
    change BitVec.ofNat 64 bytes.length = 32#64 ↔ bytes.length = 32
    constructor
    · intro h
      have h' := congrArg BitVec.toNat h
      have lt : bytes.length < 2^64 := by omega
      simpa [Nat.mod_eq_of_lt lt] using h'
    · intro h
      rw [h]
  | error errno positive bounded partialCopy within =>
    change -(BitVec.ofNat 64 errno) = 32#64 ↔ False
    constructor
    · intro h
      have same : BitVec.ofNat 64 errno = -32#64 := by
        have d := congrArg (fun x : BitVec 64 => -x) h
        simpa [BitVec.neg_neg] using d
      have nat := congrArg BitVec.toNat same
      have lt : errno < 2^64 := by omega
      change (BitVec.ofNat 64 errno).toNat = 18446744073709551584 at nat
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt] at nat
      omega
    · exact False.elim

def cleared (s u : Cpu) : Cpu :=
  let v := statusBranch s u false
  let w := v.setReg .d .rbp 0
  {w with
    flags := Flags.logic .d 0 (v.oracle.bits v.oracle.cursor) v.flags
    oracle := {v.oracle with cursor := v.oracle.cursor + 1}
    rip := pcAt s.rip 21}

theorem clear_replay {g : Grants} {s u : Cpu} (entry : Entry g s) (r : RandomCompletion)
    (live : u.ms = none) (stable : CodeStable s u) :
    Replay r s.rip (continuation s) (output s) (statusBranch s u false)
      [observe (statusBranch s u false) 20] (cleared s u) := by
  have run : step ⟨.bin .xor .d (.reg .rbp) (.reg .rbp), 2⟩ (statusBranch s u false) = cleared s u := by
    rw [step_xor_reg_reg (s := statusBranch s u false) (len := 2) .d .rbp .rbp live]
    simp [cleared, statusBranch, compared, Cpu.setReg, Cpu.setRip, Regs.set, Value.writeView,
      Cpu.getReg, Regs.get, BitVec.xor_self, Value.trunc, pcAt, offset, offsets, BitVec.add_assoc]
    decide +kernel
  have bLive : (statusBranch s u false).ms = none := live
  have bStable : CodeStable s (statusBranch s u false) := stable
  exact userStep entry r 20 _ rfl bLive bStable rfl run

end Discv5.ShellClock.X86_64.Linux
