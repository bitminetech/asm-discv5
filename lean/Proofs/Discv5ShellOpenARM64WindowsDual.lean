import Proofs.Discv5ShellOpenARM64WindowsRollback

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

open Discv5.ShellOpen.Linux (allocated)

theorem optionCall (e : Entry ep s) (p : Path s c t u v 53 n effects)
    (fd : u.readReg64 (.gpr 22) = (allocated c.replies).fd) :
    ∃ z, Path s c t z v 60 (n + 11) (effects ++ [entryReceipt s ep c .setOption])
        (errorOf c.replies.dual) ∧ z.readReg64 (.gpr 22) = (allocated c.replies).fd ∧
      z.readReg32 .x0 = (status c.replies.dual).truncate 32 := by
  have zero := p.store32 e 54 132 .xzr 0 (by decide) (by decide +kernel) rfl (by decide)
  have handle := zero.moveHandle e 55 (by decide +kernel) (by decide)
  have level := handle.next (z := (handle.state.writeReg64 .x1 41).advancePC)
    e 56 (.moveWide .W32 .MOVZ .x1 41 0) (by decide +kernel) (by decide)
    rfl rfl rfl rfl rfl rfl rfl rfl (by decide)
  have option := level.next (z := (level.state.writeReg64 .x2 27).advancePC)
    e 57 (.moveWide .W32 .MOVZ .x2 27 0) (by decide +kernel) (by decide)
    rfl rfl rfl rfl rfl rfl rfl rfl (by decide)
  have ptr := option.next (z := (option.state.writeReg64 (.gpr 3) (option.state.sp + 132#64)).advancePC)
    e 58 (.addSubImm .W64 .ADD (.gpr 3) .sp 132 false) (by decide +kernel) (by decide)
    (Discv5.Bucket.ARM64.add_imm s.pc option.state (.gpr 3) .sp 132) rfl rfl rfl rfl rfl rfl rfl (by decide)
  have size := ptr.next (z := (ptr.state.writeReg64 (.gpr 4) 4).advancePC)
    e 59 (.moveWide .W32 .MOVZ (.gpr 4) 4 0) (by decide +kernel) (by decide)
    rfl rfl rfl rfl rfl rfl rfl rfl (by decide)
  have args : arguments size.state .setOption = request (scratch s) ep (allocated c.replies) .setOption := by
    change Call.setOption (u.readReg64 (.gpr 22)) 41 27 (u.sp + 132#64) 4
      ((u.mem.write32 (localBase s + 132#64) 0).read32 (u.sp + 132#64)) = _
    rw [fd, p.work.stack, local_read32]
    rfl
  have loan : NativeLoan s size.state .setOption := by
    change ReadLoan s size.state (u.sp + 132#64) 4
    rw [p.work.stack]
    exact local_read_loan e size.work.frame (off := 132) (by decide)
  exact ⟨_, Path.call .setOption size e _ args loan (by decide), fd, Site.lowResult .setOption⟩

private theorem fionbio (base : Address) (u : State) (low : u.readReg .W32 .x1 = 0x667e) :
    (userProgram base).evalInst (.moveWide .W32 .MOVK .x1 0x8004 16) u =
    (u.writeReg64 .x1 0x8004667e).advancePC := by
  change (u.writeReg .W32 .x1 ((u.readReg .W32 .x1 &&& ~~~(65535#64 <<< (16 : Nat))) |||
    ((0x8004#16).zeroExtend 64 <<< (16 : Nat)))).advancePC = _
  rw [low]
  rfl

theorem nonblockingCall (e : Entry ep s) (p : Path s c t u v 61 n effects)
    (fd : u.readReg64 (.gpr 22) = (allocated c.replies).fd) :
    ∃ z, Path s c t z v 68 (n + 11) (effects ++ [entryReceipt s ep c .ioctl])
        (errorOf c.replies.nonblocking) ∧ z.readReg64 (.gpr 22) = (allocated c.replies).fd ∧
      z.readReg32 .x0 = (status c.replies.nonblocking).truncate 32 := by
  have one := p.next (z := (u.writeReg64 (.gpr 9) 1).advancePC)
    e 62 (.moveWide .W32 .MOVZ (.gpr 9) 1 0) (by decide +kernel) (by decide)
    rfl rfl rfl rfl rfl rfl rfl rfl (by decide)
  have write := one.store32 e 63 132 (.gpr 9) 1 (by decide) (by decide +kernel) rfl (by decide)
  have handle := write.moveHandle e 64 (by decide +kernel) (by decide)
  have low := handle.next (z := (handle.state.writeReg64 .x1 0x667e).advancePC)
    e 65 (.moveWide .W32 .MOVZ .x1 0x667e 0) (by decide +kernel) (by decide)
    rfl rfl rfl rfl rfl rfl rfl rfl (by decide)
  have cmd := low.next (z := (low.state.writeReg64 .x1 0x8004667e).advancePC)
    e 66 (.moveWide .W32 .MOVK .x1 0x8004 16) (by decide +kernel) (by decide)
    (fionbio s.pc low.state rfl) rfl rfl rfl rfl rfl rfl rfl (by decide)
  have ptr := cmd.next (z := (cmd.state.writeReg64 .x2 (cmd.state.sp + 132#64)).advancePC)
    e 67 (.addSubImm .W64 .ADD .x2 .sp 132 false) (by decide +kernel) (by decide)
    (Discv5.Bucket.ARM64.add_imm s.pc cmd.state .x2 .sp 132) rfl rfl rfl rfl rfl rfl rfl (by decide)
  have args : arguments ptr.state .ioctl = request (scratch s) ep (allocated c.replies) .ioctl := by
    change Call.ioctl (u.readReg64 (.gpr 22)) 0x8004667e (u.sp + 132#64)
      ((u.mem.write32 (localBase s + 132#64) 1).read32 (u.sp + 132#64)) = _
    rw [fd, p.work.stack, local_read32]
    rfl
  have loan : NativeLoan s ptr.state .ioctl := by
    change ReadLoan s ptr.state (u.sp + 132#64) 4 ∧ WriteLoan s ptr.state (u.sp + 132#64) 4
    rw [p.work.stack]
    exact ⟨local_read_loan e ptr.work.frame (off := 132) (by decide),
      local_write_loan e ptr.work.frame (off := 132) (by decide)⟩
  exact ⟨_, Path.call .ioctl ptr e _ args loan (by decide), fd, Site.lowResult .ioctl⟩

end Discv5.ShellOpen.ARM64.Windows
