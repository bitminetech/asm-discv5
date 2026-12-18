import Proofs.Discv5ShellOpenARM64MacOSSocket

namespace Discv5.ShellOpen.ARM64.MacOS

open Arm64 Discv5.Baseline

variable [host : Host]
open Discv5.ShellOpen.MacOS
open Discv5.ShellSockaddr (UDPEndpoint)

variable {ep : UDPEndpoint} {s t u z : State} {v : Surface} {c : Environment}
  {i : Slot} {n : Nat} {effects : List Receipt}

open Discv5.ShellClose.Linux (Socket)
open Discv5.ShellClose.Windows (ResourceState)

open Discv5.ShellOpen.Linux (allocated)

theorem Path.sign (p : Path s c t u v i n effects) (e : Entry ep s)
    (jump : Address) (j : Slot) (take : Bool)
    (encoding : decoded i = some (.tbz .W32 true .x0 31 jump))
    (holds : (u.readReg32 .x0).getLsbD 31 = take)
    (offset : BitVec.ofNat 64 (i.val * 4) + (if take then jump else 4#64) =
      BitVec.ofNat 64 (j.val * 4)) (publicChoice : branchTaken (layout s) c.replies i = take) :
    Path s c t (u.setPC (pcAt s.pc j)) v j (n+1) effects := by
  have step : (userProgram s.pc).evalInst (.tbz .W32 true .x0 31 jump) u = u.setPC (pcAt s.pc j) := by
    have target : u.pc + (if take then jump else 4#64) = pcAt s.pc j := by
      rw [p.pc, pcAt, BitVec.add_assoc, offset]; rfl
    have sign : (u.readReg64 .x0).getLsbD 31 = take := by
      change ((u.readReg64 .x0).truncate 32).getLsbD 31 = take at holds
      simpa [BitVec.truncate] using holds
    simp only [Program.evalInst, execInstWithSvc, sign]
    rw [← target]
    cases take <;> rfl
  exact p.extend e encoding (by intro bad; cases bad) step
    (p.work.same rfl p.work.running rfl rfl rfl rfl) rfl (progress := by
      change pcAt s.pc j = u.pc + (if branchTaken (layout s) c.replies i then jump else 4#64)
      rw [publicChoice, p.pc, pcAt, pcAt, BitVec.add_assoc, offset])

def resultView (ep : UDPEndpoint) (out : Output) : Surface
  | .fd => out.context.slot
  | .tag => (family ep).toBitVec
  | .size => out.size
  | .kind => out.kind
  | .error => out.error
  | .port => out.endpoint.port
  | .family => out.endpoint.family
  | .low => out.endpoint.low
  | .high => out.endpoint.high

def Complete (ep : UDPEndpoint) (s : State) (c : Environment) (out : Output)
    (effects : List Receipt) (bound : Nat) : Prop :=
  ∃ t trace, (Guided s c s trace effects t ∧ t.pc = continuation s) ∧ trace.length ≤ bound ∧ ReturnedABI s t ∧
    Frame s t ∧ inspect s t = resultView ep out ∧
    (∀ j : Nat, 16 ≤ j → j < 64 → t.mem.cells ((context s).base + BitVec.ofNat 64 j) =
      s.mem.cells ((context s).base + BitVec.ofNat 64 j))

theorem completeRun (e : Entry ep s) {out : Output} (p : Path s c s u (resultView ep out) 72 n effects)
    {bound : Nat} (fit : n + 6 ≤ bound) : Complete ep s c out effects bound := by
  obtain ⟨trace, steps, len⟩ := p.run
  obtain ⟨last, done, size⟩ := epilogue (native := c) e p.work.frame p.work.running p.work.stack p.pc
    (abi_at_return p.work.saved p.work.stack p.work.running).resumed
  have abi := abi_at_return p.work.saved p.work.stack p.work.running
  have replay := steps.append done
  rw [List.append_nil] at replay
  exact ⟨_, _, ⟨replay, abi.resumed⟩, by rw [List.length_append]; omega, abi,
    frame_same_memory rfl p.work.frame, p.work.surface, p.work.tail⟩

theorem report (e : Entry ep s) (p : Path s c s u (initial ep) 71 n effects) (err : Address)
    (code : u.readReg64 (.gpr 23) = err) {bound : Nat} (fit : n + 7 ≤ bound) :
    Complete ep s c (failure err).output effects bound := by
  have a := p.store e 72 .error err (.gpr 23) 21 16 (by decide +kernel) code
    (by rw [p.work.eventAddr]; rfl) (by decide)
  have view : put (initial ep) .error err = resultView ep (failure err).output := by
    funext cell; cases cell <;> rfl
  rw [view] at a
  exact completeRun e a fit

theorem Path.readError (p : Path s c t u v i n effects) (e : Entry ep s) (j : Slot)
    (err : UInt32) (tls : TLS u) (code : u.mem.read32 host.tls = err.toBitVec)
    (encoding : decoded i = some (.ldr .W32 .W32 false (.gpr 23) (.Offset (.gpr 24) 0)))
    (adjacent : i.val * 4 + 4 = j.val * 4) :
    Path s c t (u.writeReg64 (.gpr 23) (errorWord err)).advancePC v j (n+1) effects := by
  have address : u.readReg64 (.gpr 24) + 0#64 = host.tls := by rw [BitVec.add_zero]; exact tls
  have loan : ReadLoan s u (u.readReg64 (.gpr 24) + 0#64) 4 := by
    rw [address]
    exact readRegion e p.work.frame (r := errnoRegion) (by simp [readableRegions])
  have step := Discv5.ShellSockaddr.ARM64.eval_load32 .macos s.pc u 23 24 0#64 loan.2
  rw [address,code] at step
  exact p.next e j _ encoding (by decide) step rfl rfl rfl rfl rfl rfl rfl adjacent loan
    (congrArg (· + 0#64) tls)

omit host in
theorem moved32 (base : Address) (s : State) (dst src : Reg) :
    (userProgram base).evalInst (.logicalShift .W32 .ORR dst .xzr src .LSL 0) s =
      (s.writeReg64 dst ((s.readReg32 src).zeroExtend 64)).advancePC := by
  have zero : s.readReg64 .xzr = 0#64 := rfl
  simp [Program.evalInst, execInstWithSvc, execLogicalShift, State.writeReg, State.readReg,
    State.readReg32, evalLogical, shiftVal, shift32, zero, BitVec.setWidth_setWidth_of_le]

theorem cleanup (e : Entry ep s) (p : Path s c s u (initial ep) 66 n effects)
    (fd : u.readReg64 (.gpr 22) = (allocated c.replies).fd)
    (err : UInt32) (tls : TLS u) (code : u.mem.read32 host.tls = err.toBitVec)
    (unused : .close ∉ visited effects) {bound : Nat} (fit : n + 24 ≤ bound) :
    Complete ep s c (failure (errorWord err)).output (effects ++ [record s ep c .close]) bound := by
  have d := p.readError e 67 err tls code (by decide +kernel) (by decide)
  have a := d.next (z := (d.state.writeReg64 .x0 ((d.state.readReg32 (.gpr 22)).zeroExtend 64)).advancePC)
    e 68 (.logicalShift .W32 .ORR .x0 .xzr (.gpr 22) .LSL 0) (by decide +kernel) (by decide)
    (moved32 s.pc d.state .x0 (.gpr 22)) rfl rfl rfl rfl rfl rfl rfl (by decide)
  have call := Path.call .close a e (allocated c.replies) unused (by
    unfold gate atApi
    split <;> change Call.close ((((u.readReg64 (.gpr 22)).truncate 32).zeroExtend 64).truncate 32) = _
    all_goals rw [fd]; simp [request, BitVec.truncate, BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le])
  have next := call.jump e 71 8 (by decide +kernel) (by decide)
  exact report e next (errorWord err) (finish_kept s a.state c .close 23 (by decide)) fit

end Discv5.ShellOpen.ARM64.MacOS
