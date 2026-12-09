import Proofs.Discv5ShellClockARM64LinuxRandomSetup

namespace Discv5.ShellClock.ARM64.Linux

open Arm64 Discv5.Baseline
open Discv5.ShellClock.RISCV64.Linux (RandomReply)
open Discv5.Model.Closer.ARM64 (compareFlags compare_zero)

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

def compared (s : State) : State := (s.setPState (compareFlags (s.readReg64 .x0) 32#64)).advancePC

theorem compare_effect (base : Address) (reply : RandomReply) (s : State) :
    (program base reply).evalInst instructions[15]! s = compared s := by
  change (s.setPState (compareFlags (s.readReg64 .x0) 32#64)).advancePC = _
  rfl

theorem branch_effect (base : Address) (reply : RandomReply) (s : State) :
    (program base reply).evalInst instructions[16]! (compared s) =
      (compared s).setPC (if s.readReg64 .x0 = 32#64 then (compared s).pc + 4#64 else (compared s).pc + 8#64) := by
  change (if !(compareFlags (s.readReg64 .x0) 32#64).z then _ else _) = _
  rw [compare_zero]
  by_cases equal : s.readReg64 .x0 = 32#64 <;> simp [equal, State.advancePC, State.setPC]

theorem compare_branch {initial current : State} (entry : Entry initial) (reply : RandomReply)
    (image : ImageLoaded initial.pc current.mem) (running : current.status = .Running)
    (pc : current.pc = sitePC initial.pc 15) :
    Replay initial.pc (continuation initial) reply current
      [⟨sitePC initial.pc 15, none, none, none⟩, ⟨sitePC initial.pc 16, none, none, none⟩]
      ((compared current).setPC (if current.readReg64 .x0 = 32#64 then sitePC initial.pc 17 else sitePC initial.pc 18)) := by
  have pc16 : (compared current).pc = sitePC initial.pc 16 := by
    change current.pc + 4#64 = _
    rw [pc, site_advance]
  have image16 : ImageLoaded initial.pc (compared current).mem := image
  have h15 := retire reply entry ⟨15, by decide⟩ image running pc (compare_effect initial.pc reply current)
  have effect : (program initial.pc reply).evalInst instructions[16]! (compared current) =
      (compared current).setPC (if current.readReg64 .x0 = 32#64 then sitePC initial.pc 17 else sitePC initial.pc 18) := by
    rw [branch_effect, pc16, site_advance]
    congr 1
    split <;> simp_all [sitePC, BitVec.add_assoc]
  have h16 := retire reply entry ⟨16, by decide⟩ image16 running pc16 effect
  change Replay initial.pc (continuation initial) reply current [⟨current.pc, none, none, none⟩] _ at h15
  change Replay initial.pc (continuation initial) reply (compared current) [⟨(compared current).pc, none, none, none⟩] _ at h16
  rw [pc] at h15
  rw [pc16] at h16
  exact h15.append h16

def setSuccess (s : State) : State :=
  Discv5.Model.NodeCount.ARM64.writeAt s 20 0 (s.pc + 4#64)

theorem success_step {initial current : State} (entry : Entry initial) (reply : RandomReply)
    (image : ImageLoaded initial.pc current.mem) (running : current.status = .Running)
    (pc : current.pc = sitePC initial.pc 17) :
    Replay initial.pc (continuation initial) reply current [⟨sitePC initial.pc 17, none, none, none⟩]
      (setSuccess current) := by
  have effect : (program initial.pc reply).evalInst instructions[17]! current = setSuccess current := by
    change execInstWithSvc noSyscalls (Discv5.Model.NodeCount.ARM64.constant 20 0) current = _
    rw [Discv5.Model.NodeCount.ARM64.eval_constant _ 20 0 (by decide)]
    rfl
  have retired := retire reply entry ⟨17, by decide⟩ image running pc effect
  change Replay initial.pc (continuation initial) reply current [⟨current.pc, none, none, none⟩] _ at retired
  rwa [pc] at retired

end Discv5.ShellClock.ARM64.Linux
