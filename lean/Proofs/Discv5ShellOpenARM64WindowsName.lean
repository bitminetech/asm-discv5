import Proofs.Discv5ShellOpenARM64WindowsBind

namespace Discv5.ShellOpen.ARM64.Windows

open Arm64 Discv5.Baseline
open Discv5.ShellOpen.Windows
open Discv5.ShellSockaddr (UDPEndpoint)

variable {ep : UDPEndpoint} {s t u z : State} {v : Surface} {c : Environment}
  {i : Slot} {n : Nat} {effects : List Receipt} {old : Option UInt32}

open Discv5.ShellClose.Windows (ResourceState)
open Discv5.ShellClose.Linux (Socket)
open Discv5.ShellEndpoint (Sockaddr)

open Discv5.ShellOpen.Linux (allocated)

variable {owner : Nat} {r : ResourceState}


def NameMemory (s z : State) (c : Environment) : Prop :=
  ∃ m, z.mem = applyWrites m (c.name.patch ⟨(scratch s).address, (scratch s).length, 0⟩)

theorem readName (e : Entry ep s) (p : Path s c t u (started ep) 78 n effects)
    (fd : u.readReg64 (.gpr 22) = (allocated c.replies).fd) :
    ∃ z, Path s c t z (started ep) 84 (n + 10) (effects ++ [entryReceipt s ep c .name])
        (errorOf c.replies.name) ∧ z.readReg64 (.gpr 22) = (allocated c.replies).fd ∧
      z.readReg32 .x0 = (status c.replies.name).truncate 32 ∧ NameMemory s z c := by
  have a78 := p.next (z := (p.state.writeReg64 (.gpr 9) 128).advancePC)
    e 79 (.moveWide .W32 .MOVZ (.gpr 9) 128 0) (by decide +kernel) (by decide)
    rfl rfl rfl rfl rfl rfl rfl rfl (by decide)
  have len := a78.store32 e 80 128 (.gpr 9) 128 (by decide) (by decide +kernel)
    rfl (by decide)
  have a80 := len.next (z := (len.state.writeReg64 .x0 (len.state.readReg64 (.gpr 22))).advancePC)
    e 81 (.logicalShift .W64 .ORR .x0 .xzr (.gpr 22) .LSL 0) (by decide +kernel) (by decide)
    (moved s.pc len.state .x0 (.gpr 22)) rfl rfl rfl rfl rfl rfl rfl (by decide)
  have a81 := a80.next (z := (a80.state.writeReg64 .x1 ((a80.state.readReg64 .sp) + 0#64)).advancePC)
    e 82 (.addSubImm .W64 .ADD .x1 .sp 0 false) (by decide +kernel) (by decide)
    (Discv5.Bucket.ARM64.add_imm s.pc a80.state .x1 .sp 0) rfl rfl rfl rfl rfl rfl rfl (by decide)
  have a82 := a81.next (z := (a81.state.writeReg64 .x2 ((a81.state.readReg64 .sp) + 128#64)).advancePC)
    e 83 (.addSubImm .W64 .ADD .x2 .sp 128 false) (by decide +kernel) (by decide)
    (Discv5.Bucket.ARM64.add_imm s.pc a81.state .x2 .sp 128) rfl rfl rfl rfl rfl rfl rfl (by decide)
  have args : arguments a82.state .name = request (scratch s) ep (allocated c.replies) .name := by
    change Call.name (u.readReg64 (.gpr 22)) (u.sp + 0#64) (u.sp + 128#64)
      ((u.mem.write32 (localBase s + 128#64) 128).read32 (u.sp + 128#64)) = _
    rw [fd, p.work.stack, local_read32, BitVec.add_zero]
    rfl
  have loan : NativeLoan s a82.state .name := by
    change WriteLoan s a82.state (u.sp + 0#64) 128 ∧ ReadLoan s a82.state (u.sp + 128#64) 4 ∧
      WriteLoan s a82.state (u.sp + 128#64) 4
    rw [p.work.stack]
    exact ⟨local_write_loan e a82.work.frame (off := 0) (by decide),
      local_read_loan e a82.work.frame (off := 128) (by decide),
      local_write_loan e a82.work.frame (off := 128) (by decide)⟩
  refine ⟨_, Path.call .name a82 e _ args loan (by decide), fd, Site.lowResult .name, a82.state.mem, ?_⟩
  rw [Site.memory]
  change applyWrites _ (writes _ (arguments a82.state .name)) = _
  rw [args]
  rfl

end Discv5.ShellOpen.ARM64.Windows
