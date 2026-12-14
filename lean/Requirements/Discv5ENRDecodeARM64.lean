import ImportedProofs.Discv5ENRDecode.ARM64ProjectedRun

namespace Discv5.ENRDecode.ARM64

open Arm64 Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.Baseline (CallAccess DataRace)
open Crypto.P256.ModPow.ARM64 (SystemFrame)
open Discv5.Hash.ARM64 (ScheduledPath)

/-- The loader supplies the linked images, literals and branch destinations.
    The external caller lends the declared buffers and stack until first return.
    The validated ByteList header supplies the offset and record byte count,
    independently of the contents of those untrusted record bytes. -/
structure Invocation (d : DecoderLayout) where
  cpu : State
  off : Nat
  wire : ByteArray
  mapped : d.Mapped off wire cpu
  permissions : d.plan.Grants cpu.mem
  parser : ParserCalls d.base d.target
  auth : AuthenticationCalls d.base d.target
  returnAligned : (cpu.readReg64 .lr).toNat % 4 = 0
  returnExecutable : cpu.mem.canExec (cpu.readReg64 .lr) 4 = true
  buffersApart : ∀ a, d.scratch.Contains a ∨ d.out.Contains a ∨ d.stack.Contains a → ¬ d.immutable a

abbrev Environment (d : DecoderLayout) := BorrowEnvironment d.scope (fun _ => True)

variable {d : DecoderLayout}

def Invocation.Scheduled (c : Invocation d) (env : Environment d) (tick : Nat)
    (trace : List InstructionObservation) (last : State) : Prop :=
  ScheduledPath (Image.program d.base d.target) env tick c.cpu trace last ∧
    last.pc = c.cpu.readReg64 .lr ∧ ∀ e ∈ trace, e.pc ≠ c.cpu.readReg64 .lr

/-- The complete input allocation is a public ENR transport buffer. The
    caller prepares its unused room as public data and supplies a fixed
    public CPU context. No previous stack, output, or scratch payload byte,
    ambient memory, or peer history contributes to this relation. -/
structure PublicInput (a b : Invocation d) : Prop where
  cpu : CPUProjection a.cpu = CPUProjection b.cpu
  visible : ∀ p, d.plan.visible p → a.cpu.mem.read8 p = b.cpu.mem.read8 p

def Invocation.result (c : Invocation d) := reference d.scratch.bytes c.wire

/-- The caller publishes only the status and, on success, the complete
    3,208-byte record. Retain invalid partial results, stack, scratch and
    volatile registers inside the trusted boundary. -/
def Invocation.Publication (c : Invocation d) (last : State) : Prop :=
  last.readReg64 .x0 = outcomeStatus c.result ∧ checkedPublication d.out last c.result ∧
  (∀ record, c.result = .checked record → ∀ p, d.out.Contains p → last.mem.canRead p 1 = true) ∧
  (d.scratch.bytes < 10240 → ∀ p, d.scratch.Contains p ∨ d.out.Contains p →
    last.mem.cells p = c.cpu.mem.cells p)

/-- The archive has BL placeholders. The checked linked image resolves the
    thirteen sites and supplies the key table at the code boundary. -/
def requirements : Discv5.Baseline.Requirements where
  image := Discv5.Baseline.arm64Image Image.fixedWords
  reference := ∀ d (c : Invocation d) env tick, ∃ last trace,
    c.Scheduled env tick trace last ∧ c.Publication last ∧
    (last.readReg64 .x0 = 1 ↔ d.scratch.bytes < 10240)
  abi := ∀ d (c : Invocation d) env tick, ∃ last trace,
    c.Scheduled env tick trace last ∧ AuthenticationReturn c.cpu last (outcomeStatus c.result) ∧
    SystemFrame c.cpu last
  memorySafety := ∀ d (c : Invocation d) env tick, ∃ last trace,
    c.Scheduled env tick trace last ∧
    (∀ e ∈ trace, CallAccess d.scope (observedAccessEvent e)) ∧
    (∀ p, d.scope.protected p → ¬d.scope.exclusive p → last.mem.cells p = c.cpu.mem.cells p) ∧
    d.stack.bytes = 1968
  termination := ∀ d (c : Invocation d) env tick, ∃ last trace,
    c.Scheduled env tick trace last ∧ last.status = .Running ∧ trace.length ≤ instructionCeiling ∧
    ∀ events other, ScheduledPath (Image.program d.base d.target) env tick c.cpu events other →
      (∀ e ∈ events, e.pc ≠ c.cpu.readReg64 .lr) → events.length ≤ trace.length ∧
      (other.pc = c.cpu.readReg64 .lr → events = trace ∧ other = last)
  concurrency := ∀ d (c : Invocation d) (env : Environment d) tick, ∃ last trace,
    c.Scheduled env tick trace last ∧
    ∀ e ∈ trace, ∀ moment cpu, ¬DataRace (observedAccessEvent e) (env.event moment cpu)
  publicTrace := ∀ d (a b : Invocation d) envA envB tickA tickB, PublicInput a b →
    ∃ outA outB trace, a.Scheduled envA tickA trace outA ∧ b.Scheduled envB tickB trace outB
  disclosure := ∀ d (c : Invocation d) env tick, ∃ last trace,
    c.Scheduled env tick trace last ∧ c.Publication last
  timing := ∀ d (a b : Invocation d) envA envB tickA tickB (cost : InstructionObservation → Nat),
    PublicInput a b → ∃ outA outB seenA seenB,
      a.Scheduled envA tickA seenA outA ∧ b.Scheduled envB tickB seenB outB ∧
      (seenA.map cost).sum = (seenB.map cost).sum
  effects := ∀ d (c : Invocation d) env tick, ∃ last trace,
    c.Scheduled env tick trace last ∧ ∀ e ∈ trace,
      (∀ p, ¬(observedAccessEvent e).releases p) ∧ (∀ p, ¬(observedAccessEvent e).changesProtection p)

end Discv5.ENRDecode.ARM64
