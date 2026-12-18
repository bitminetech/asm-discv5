import Proofs.Discv5ShellOpenARM64WindowsStartup

namespace Discv5.ShellOpen.ARM64.Windows

open Arm64 Discv5.Baseline
open Discv5.ShellOpen.Windows
open Discv5.ShellSockaddr (UDPEndpoint)

variable {ep : UDPEndpoint} {s t u z : State} {v : Surface} {c : Environment}
  {i : Slot} {n : Nat} {effects : List Receipt} {old : Option UInt32}

open Discv5.ShellClose.Windows (ResourceState)
open Discv5.ShellClose.Linux (Socket)
open Discv5.ShellEndpoint (Sockaddr)

abbrev entryReceipt (s : State) (ep : UDPEndpoint) (c : Environment) (op : Operation)
    (old : Option UInt32 := none) : Receipt :=
  receipt (scratch s) ep (Linux.allocated c.replies) c.toExchange old op

def resultView (ep : UDPEndpoint) (out : Output) : Surface
  | .life => out.context.life.encoding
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
    (∀ j : Nat, 24 ≤ j → j < 64 → t.mem.cells ((context s).base + BitVec.ofNat 64 j) =
      s.mem.cells ((context s).base + BitVec.ofNat 64 j))

theorem finish (e : Entry ep s) {out : Output} (p : Path s c s u (resultView ep out) 107 n effects)
    {bound : Nat} (fit : n + 7 ≤ bound) : Complete ep s c out effects bound := by
  obtain ⟨trace, steps, len⟩ := p.run
  obtain ⟨last, done, size⟩ := epilogue (native := c) e p.work.frame p.work.running p.work.stack p.pc
    (abi_at_return p.work.saved p.work.stack p.work.running).resumed
  have abi := abi_at_return p.work.saved p.work.stack p.work.running
  have replay := steps.append done
  rw [List.append_nil] at replay
  exact ⟨_, _, ⟨replay, abi.resumed⟩, by rw [List.length_append]; omega, abi,
    frame_same_memory rfl p.work.frame, p.work.surface, p.work.tail⟩

theorem report (e : Entry ep s) (p : Path s c s u v 106 n effects) (err : Address)
    (code : u.readReg64 (.gpr 23) = err) {bound : Nat} (fit : n + 8 ≤ bound)
    {out : Output} (same : put v .error err = resultView ep out) :
    Complete ep s c out effects bound := by
  have a := p.store e 107 .error err (.gpr 23) 21 16 (by decide +kernel) code
    (by rw [p.work.eventAddr]; rfl) (by decide)
  rw [same] at a
  exact finish e a (by omega)

theorem Path.keepError (p : Path s c t u v i n effects) (e : Entry ep s) (j : Slot) (err : UInt32)
    (encoding : decoded i = some (.logicalShift .W32 .ORR (.gpr 23) .xzr .x0 .LSL 0))
    (code : u.readReg32 .x0 = err.toBitVec)
    (adjacent : i.val * 4 + 4 = j.val * 4) :
    Path s c t (u.writeReg64 (.gpr 23) (errorWord err)).advancePC v j (n + 1) effects := by
  have mov : (userProgram s.pc).evalInst (.logicalShift .W32 .ORR (.gpr 23) .xzr .x0 .LSL 0) u =
      (u.writeReg64 (.gpr 23) ((u.readReg64 .x0).truncate 32 |>.zeroExtend 64)).advancePC := by
    simp [Program.evalInst, execInstWithSvc, execLogicalShift, evalLogical, shiftVal, shift32,
      State.readReg, State.readReg32, State.readReg64, State.writeReg, State.writeReg64, RegFile.read,
      RegFile.write, State.advancePC]
  change (u.readReg64 .x0).truncate 32 = _ at code
  rw [code] at mov
  exact p.next e j _ encoding (by decide) mov rfl rfl rfl rfl rfl rfl rfl adjacent

theorem error_low (err : UInt32) : (errorWord err).truncate 32 = err.toBitVec := by
  unfold errorWord
  generalize err.toBitVec = bits
  bv_decide

theorem startupFailure {r owner err} (e : Entry ep s)
    (env : Ready .windows ep owner r c.replies) (denied : c.replies.startup = .error err) :
    Complete ep s c (failure (errorWord err)).output [entryReceipt s ep c .startup] 220 := by
  obtain ⟨u, run, value, _⟩ := startupCall e c (Linux.allocated c.replies)
  have valid := env.startup rfl
  rw [denied] at valid
  have nz : err.toBitVec ≠ 0 := by
    intro zero
    have pos : 0 < err.toBitVec.toNat := valid.1
    rw [zero] at pos
    contradiction
  rw [returned, denied] at value
  change u.readReg32 .x0 = (errorWord err).truncate 32 at value
  rw [error_low] at value
  have branch := run.cbz e false 12 31 false (by decide +kernel)
    (by rw [value, beq_eq_false_iff_ne.mpr nz]; rfl) (by decide)
    (by change (!failed c.replies.startup) = false; rw [denied]; rfl)
  have saved := branch.keepError e 32 err (by decide +kernel) value (by decide)
  have exit := saved.jump e 106 296 (by decide +kernel) (by decide)
  exact report e exit (errorWord err) rfl (by decide) (by funext cell; cases cell <;> rfl)

end Discv5.ShellOpen.ARM64.Windows
