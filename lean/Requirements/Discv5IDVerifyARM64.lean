import Proofs.Baseline
import Proofs.Discv5IDVerifyARM64Public

namespace Discv5.IDVerify.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Baseline (CallAccess DataRace)
open Crypto.HMACSHA256.ARM64 (savedRegister)
open Crypto.P256.ModPow.ARM64 (SystemFrame)
open Discv5.Hash.ARM64 (ScheduledPath)
open Discv5.Imported

/-- The linker and loader establish the linked images and their constant tables.
The external caller establishes extent, alignment, ordinary RAM ownership,
continuation placement and the documented separation of writable arguments. -/
structure Invocation (layout : LinkLayout) where
  cpu : State
  entry : CallerEntry layout cpu
  digest : DigestLinked layout cpu
  verifier : VerifyLinked layout cpu
  alignedInputs : ∀ reg ∈ ([Reg.x0, .x1, .x2, .x3, .x4] : List Reg),
    (cpu.readReg64 reg).toNat % 8 = 0
  outputApart : ∀ p, (output cpu).Contains p → ¬(callScope layout cpu).shared p
  continuationApart : ¬(callScope layout cpu).protected (cpu.readReg64 .lr)

abbrev Invocation.Environment {layout : LinkLayout} (c : Invocation layout) :=
  BorrowEnvironment (callScope layout c.cpu) (fun _ => True)

def Invocation.Scheduled {layout : LinkLayout} (c : Invocation layout) (env : c.Environment)
    (tick : Nat) (events : List InstructionObservation) (out : State) : Prop :=
  ScheduledPath (program c.cpu.pc layout) env tick c.cpu events out ∧ out.pc = c.cpu.readReg64 .lr ∧
    ∀ e ∈ events, e.pc ≠ c.cpu.readReg64 .lr

def instructionBudget : Nat :=
  818 + 5 + hashInstructionBound + (5 + Secp256k1Verify.ARM64.instructionBound) + 10

/-- Timing is stated for costs determined by architectural retirement and
address observations under fixed public machine context. The platform boundary
excludes operand-value-dependent latency for the instructions used here. -/
def layoutRequirements (layout : LinkLayout) : Discv5.Baseline.Requirements where
  image := Discv5.Baseline.arm64Image (words layout)
  reference := ∀ (c : Invocation layout) (env : c.Environment) tick,
    ∃ out trace, c.Scheduled env tick trace out ∧
      out.readReg64 .x0 = BitVec.ofNat 64 (Discv5.IDVerify.status (reference (inputs c.cpu))) ∧
      out.mem.read64 (output c.cpu).base = published c.cpu
  abi := ∀ (c : Invocation layout) (env : c.Environment) tick,
    ∃ out trace, c.Scheduled env tick trace out ∧ out.sp = c.cpu.sp ∧
      (∀ i : Fin 12, out.readReg64 (savedRegister i.val) = c.cpu.readReg64 (savedRegister i.val)) ∧
      SystemFrame c.cpu out
  memorySafety := ∀ (c : Invocation layout) (env : c.Environment) tick,
    ∃ out trace, c.Scheduled env tick trace out ∧
      (∀ e ∈ trace, CallAccess (callScope layout c.cpu) (observedAccessEvent e)) ∧
      ∀ p, (callScope layout c.cpu).shared p → out.mem.cells p = c.cpu.mem.cells p
  termination := ∀ (c : Invocation layout) (env : c.Environment) tick,
    ∃ out trace, c.Scheduled env tick trace out ∧ trace.length ≤ instructionBudget ∧
      out.status = .Running
  concurrency := ∀ (c : Invocation layout) (env : c.Environment) tick,
    ∃ out trace, c.Scheduled env tick trace out ∧
      ∀ e ∈ trace, ∀ step cpu, ¬DataRace (observedAccessEvent e) (env.event step cpu)
  publicTrace := ∀ (a b : Invocation layout) (envA : a.Environment) (envB : b.Environment) tickA tickB,
    PublicInput a.cpu b.cpu →
      ∃ outA outB trace, a.Scheduled envA tickA trace outA ∧ b.Scheduled envB tickB trace outB
  disclosure := ∀ (c : Invocation layout) (env : c.Environment) tick,
    ∃ out trace, c.Scheduled env tick trace out ∧
      (reference (inputs c.cpu) = .invalidKey →
        ∀ p, (output c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p) ∧
      (∀ verified, reference (inputs c.cpu) = .checked verified →
        out.mem.read64 (output c.cpu).base = if verified then 1 else 0)
  timing := ∀ (a b : Invocation layout) (envA : a.Environment) (envB : b.Environment) tickA tickB
    (cost : InstructionObservation → Nat), PublicInput a.cpu b.cpu →
      ∃ outA outB seenA seenB, a.Scheduled envA tickA seenA outA ∧ b.Scheduled envB tickB seenB outB ∧
        (seenA.map cost).sum = (seenB.map cost).sum
  effects := ∀ (c : Invocation layout) (env : c.Environment) tick,
    ∃ out trace, c.Scheduled env tick trace out ∧
      ∀ e ∈ trace, (∀ p, ¬(observedAccessEvent e).releases p) ∧
        (∀ p, ¬(observedAccessEvent e).changesProtection p)

/-- The relocatable call slots carry the zero-displacement BL template.
The linked semantics in each field still use the exact words of that layout. -/
def archiveWords : List (BitVec 32) :=
  ([17, 20, 23, 26, 31, 36] : List Nat).foldl
    (fun code i => code.set i 0x94000000) (words .linuxNode)

theorem archive_from_layout (layout : LinkLayout) :
    ([17, 20, 23, 26, 31, 36] : List Nat).foldl
      (fun code i => code.set i 0x94000000) (words layout) = archiveWords := by
  cases layout <;> decide +kernel

def requirements : Discv5.Baseline.Requirements where
  image := Discv5.Baseline.arm64Image archiveWords
  reference := ∀ layout, (layoutRequirements layout).reference
  abi := ∀ layout, (layoutRequirements layout).abi
  memorySafety := ∀ layout, (layoutRequirements layout).memorySafety
  termination := ∀ layout, (layoutRequirements layout).termination
  concurrency := ∀ layout, (layoutRequirements layout).concurrency
  publicTrace := ∀ layout, (layoutRequirements layout).publicTrace
  disclosure := ∀ layout, (layoutRequirements layout).disclosure
  timing := ∀ layout, (layoutRequirements layout).timing
  effects := ∀ layout, (layoutRequirements layout).effects

end Discv5.IDVerify.ARM64

namespace ARM64.discv5_id_verify

abbrev requirements := Discv5.IDVerify.ARM64.requirements

end ARM64.discv5_id_verify
