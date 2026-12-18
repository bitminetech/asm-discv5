import Proofs.Discv5ShellOpenARM64WindowsSockaddr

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


theorem prepareAddress (e : Entry ep s) (p : Path s c t u (started ep) 69 n effects) :
    ∃ z, Path s c t z (started ep) 73 (n + 28) effects ∧ Destination s z ep ∧
      z.readReg64 (.gpr 22) = u.readReg64 (.gpr 22) := by
  have a47 := p.next (z := (p.state.writeReg64 .x0 (p.state.readReg64 (.gpr 19))).advancePC)
    e 70 (.logicalShift .W64 .ORR .x0 .xzr (.gpr 19) .LSL 0) (by decide +kernel) (by decide)
    (moved s.pc p.state .x0 (.gpr 19)) rfl rfl rfl rfl rfl rfl rfl (by decide)
  have tag := a47.contextTag e 1 71 (by decide +kernel) (by decide) (.inr rfl)
  have a49 := tag.next (z := (tag.state.writeReg64 .x2 ((tag.state.readReg64 .sp) + 0#64)).advancePC)
    e 72 (.addSubImm .W64 .ADD .x2 .sp 0 false) (by decide +kernel) (by decide)
    (Discv5.Bucket.ARM64.add_imm s.pc tag.state .x2 .sp 0) rfl rfl rfl rfl rfl rfl rfl (by decide)
  let start := (a49.state.writeReg64 .lr (pcAt s.pc 73)).setPC (sockaddrBase s.pc)
  have step : (userProgram s.pc).evalInst (.bl (-768)) a49.state = start := by
    change (a49.state.writeReg64 .lr (a49.state.pc + 4#64)).setPC (a49.state.pc + (-768#64)) = _
    have pos : a49.state.pc = pcAt s.pc 72 := a49.pc
    rw [pos]
    simp only [start, pcAt, sockaddrBase, BitVec.add_assoc, BitVec.sub_eq_add_neg]
    rfl
  have args : SockaddrInput s start ep :=
    ⟨rfl, rfl, p.work.inputAddr, rfl, by change u.sp + 0#64 = _; rw [p.work.stack, BitVec.add_zero]; rfl⟩
  have w : Working s start (started ep) := a49.work.same rfl a49.work.running rfl rfl rfl rfl
  obtain ⟨last, adapter, value, keep⟩ := socketAdapter e w args c
  have one := retire (c := c) e a49.work.frame a49.pc a49.work.running (by decide +kernel) (by decide) step
    (progress := by
      have next := congrArg State.pc step
      exact next.symm)
  obtain ⟨_, initialRun, len⟩ := a49.run
  obtain ⟨_, childRun, childLen⟩ := adapter.run
  have replay := (initialRun.append one).append childRun
  rw [List.append_nil, List.append_nil] at replay
  exact ⟨last, ⟨adapter.work, adapter.pc, _, replay, by
    simp only [List.length_append, List.length_cons, List.length_nil]; omega⟩, value, keep⟩

theorem bindCall (e : Entry ep s) (p : Path s c t u (started ep) 73 n effects)
    (fd : u.readReg64 (.gpr 22) = (allocated c.replies).fd) (dest : Destination s u ep) :
    ∃ z, Path s c t z (started ep) 77 (n + 8) (effects ++ [entryReceipt s ep c .bind])
        (errorOf c.replies.bind) ∧ z.readReg64 (.gpr 22) = (allocated c.replies).fd ∧
      z.readReg32 .x0 = (status c.replies.bind).truncate 32 := by
  have length := bindExtent .windows ep
  have size : (bindBytes .windows ep).length ≤ 28 := by rw [length]; split <;> decide
  let count := BitVec.ofNat 64 (bindBytes .windows ep).length
  have move : (userProgram s.pc).evalInst (.logicalShift .W32 .ORR .x2 .xzr .x0 .LSL 0) u =
      (u.writeReg64 .x2 count).advancePC := by
    have mov : (userProgram s.pc).evalInst (.logicalShift .W32 .ORR .x2 .xzr .x0 .LSL 0) u =
        (u.writeReg64 .x2 ((u.readReg64 .x0).truncate 32 |>.zeroExtend 64)).advancePC := by
      simp [Program.evalInst, execInstWithSvc, execLogicalShift, evalLogical, shiftVal, shift32,
        State.readReg, State.readReg32, State.readReg64, State.writeReg, State.writeReg64, RegFile.read,
        RegFile.write, State.advancePC]
    rw [mov, dest.1]
    unfold count
    rw [length]
    split <;> rfl
  have len := p.next (z := (u.writeReg64 .x2 count).advancePC)
    e 74 _ (by decide +kernel) (by decide) move rfl rfl rfl rfl rfl rfl rfl (by decide)
  have handle := len.moveHandle e 75 (by decide +kernel) (by decide)
  have ptr := handle.next (z := (handle.state.writeReg64 .x1 (handle.state.sp + 0#64)).advancePC)
    e 76 (.addSubImm .W64 .ADD .x1 .sp 0 false) (by decide +kernel) (by decide)
    (Discv5.Bucket.ARM64.add_imm s.pc handle.state .x1 .sp 0) rfl rfl rfl rfl rfl rfl rfl (by decide)
  have small : count.truncate 32 = BitVec.ofNat 32 (bindBytes .windows ep).length := by
    unfold count
    rw [length]
    split <;> rfl
  have ext : (count.truncate 32).toNat = (bindBytes .windows ep).length := by
    rw [small, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have args : arguments ptr.state .bind = request (scratch s) ep (allocated c.replies) .bind := by
    change Call.bind (u.readReg64 (.gpr 22)) (u.sp + 0#64) (count.truncate 32)
      ((List.range (count.truncate 32).toNat).map fun i =>
        UInt8.ofBitVec (u.mem.read8 (u.sp + 0#64 + BitVec.ofNat 64 i))) = _
    rw [fd, ext, p.work.stack, BitVec.add_zero, small]
    exact congrArg (Call.bind (allocated c.replies).fd (scratch s).address
      (BitVec.ofNat 32 (bindBytes .windows ep).length)) dest.2
  have loan : NativeLoan s ptr.state .bind := by
    change ReadLoan s ptr.state (u.sp + 0#64) (count.truncate 32).toNat
    rw [p.work.stack, ext]
    exact local_read_loan e ptr.work.frame (off := 0) (by omega)
  exact ⟨_, Path.call .bind ptr e _ args loan (by decide), fd, Site.lowResult .bind⟩

end Discv5.ShellOpen.ARM64.Windows
