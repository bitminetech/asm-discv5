import Models.Discv5IDSignArchive
import Proofs.Baseline
import ImportedProofs.Secp256k1Sign.PreservedARM64

namespace Discv5.IDSign.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Baseline (Authority CallAccess DataRace)
open Crypto.HMACSHA256.ARM64 (FinishPlatform savedRegister)
open Crypto.Secp256k1.Sign.ARM64 (instructionBudget)
open Discv5.Imported.Secp256k1Sign.Supplier (status)

/-- The loader supplies executable images, constant pools and the platform
context. The caller supplies live, aligned borrows and a separate return PC. -/
structure Invocation (layout : LinkLayout) where
  cpu : State
  authority : Authority
  fpcr : BitVec 32
  resources : Resources layout cpu authority
  aligned : ∀ reg ∈ ([Reg.x0,.x1,.x2,.x3,.x4] : List Reg), (cpu.readReg64 reg).toNat % 8 = 0
  separation : Separation layout cpu
  disjoint : ∀ p, (callScope layout cpu).shared p → ¬ (callScope layout cpu).exclusive p

abbrev Invocation.Environment {layout : LinkLayout} (c : Invocation layout) := Peers layout c.cpu

def Invocation.Scheduled {layout : LinkLayout} (c : Invocation layout) (env : c.Environment)
    (tick : Nat) (trace : List InstructionObservation) (out : State) : Prop :=
  (∃ before middle after actual child,
    Execution layout c.cpu c.authority env tick before middle after actual child out ∧
      trace = before ++ middle ++ after) ∧ out.pc = c.cpu.readReg64 .lr ∧
    ∀ e ∈ trace, e.pc ≠ c.cpu.readReg64 .lr

def Invocation.Published {layout : LinkLayout} (c : Invocation layout) (out : State) : Prop :=
  let answer := reference (inputs c.cpu)
  (answer.toOption = none → ∀ i : Fin 64,
    out.mem.cells (c.cpu.readReg64 .x4 + BitVec.ofNat 64 i.val) =
      c.cpu.mem.cells (c.cpu.readReg64 .x4 + BitVec.ofNat 64 i.val)) ∧
  (∀ b, answer = .ok b → b.size = 64 ∧ ∀ i : Fin b.size,
    out.mem.read8 (c.cpu.readReg64 .x4 + BitVec.ofNat 64 i.val) = b[i.val].toBitVec)

def Invocation.Public {layout : LinkLayout} (a b : Invocation layout) : Prop :=
  PublicGeometry a.cpu b.cpu ∧ status (reference (inputs a.cpu)) = status (reference (inputs b.cpu))

noncomputable def budget (layout : LinkLayout) (s : State) :=
  beforeBound + instructionBudget false .linux (signAddress s.pc layout) + afterBound

def layoutRequirements (layout : LinkLayout) : Discv5.Baseline.Requirements where
  image := bytes layout
  reference := ∀ (c : Invocation layout) (env : c.Environment) tick,
    ∃ out trace, c.Scheduled env tick trace out ∧
      out.readReg64 .x0 = BitVec.ofNat 64 (status (reference (inputs c.cpu))) ∧ c.Published out
  abi := ∀ (c : Invocation layout) (env : c.Environment) tick,
    ∃ out trace, c.Scheduled env tick trace out ∧ out.sp = c.cpu.sp ∧
      (∀ i : Fin 12, out.readReg64 (savedRegister i.val) = c.cpu.readReg64 (savedRegister i.val)) ∧
      FinishPlatform c.cpu out
  memorySafety := ∀ (c : Invocation layout) (env : c.Environment) tick,
    ∃ out trace, c.Scheduled env tick trace out ∧
      (∀ e ∈ trace, CallAccess (callScope layout c.cpu) (observedAccessEvent e)) ∧
      ∀ p, (callScope layout c.cpu).shared p → out.mem.cells p = c.cpu.mem.cells p
  termination := ∀ (c : Invocation layout) (env : c.Environment) tick,
    ∃ out trace, c.Scheduled env tick trace out ∧ trace.length ≤ budget layout c.cpu ∧ out.status = .Running
  concurrency := ∀ (c : Invocation layout) (env : c.Environment) tick,
    ∃ out trace, c.Scheduled env tick trace out ∧
      ∀ e ∈ trace, ∀ step cpu, ¬DataRace (observedAccessEvent e) (env.event step cpu)
  publicTrace := ∀ (a b : Invocation layout) (ea : a.Environment) (eb : b.Environment) ta tb, a.Public b →
    ∃ outA outB trace, a.Scheduled ea ta trace outA ∧ b.Scheduled eb tb trace outB
  disclosure := ∀ (c : Invocation layout) (env : c.Environment) tick,
    ∃ out trace, c.Scheduled env tick trace out ∧ c.Published out ∧
      (out.readReg64 .x0 ≠ 0 → ∀ i : Fin 64,
        out.mem.cells (c.cpu.readReg64 .x4 + BitVec.ofNat 64 i.val) =
          c.cpu.mem.cells (c.cpu.readReg64 .x4 + BitVec.ofNat 64 i.val))
  timing := ∀ (a b : Invocation layout) (ea : a.Environment) (eb : b.Environment) ta tb
    (cost : InstructionObservation → Nat), a.Public b →
      ∃ outA outB seenA seenB, a.Scheduled ea ta seenA outA ∧ b.Scheduled eb tb seenB outB ∧
        (seenA.map cost).sum = (seenB.map cost).sum
  effects := ∀ (c : Invocation layout) (env : c.Environment) tick,
    ∃ out trace, c.Scheduled env tick trace out ∧
      ∀ e ∈ trace, (∀ p, ¬(observedAccessEvent e).releases p) ∧
        (∀ p, ¬(observedAccessEvent e).changesProtection p)

def requirements : Discv5.Baseline.Requirements where
  image := archiveBytes true
  reference := ∀ linked, (layoutRequirements linked).reference
  abi := ∀ linked, (layoutRequirements linked).abi
  memorySafety := ∀ linked, (layoutRequirements linked).memorySafety
  termination := ∀ linked, (layoutRequirements linked).termination
  concurrency := ∀ linked, (layoutRequirements linked).concurrency
  publicTrace := ∀ linked, (layoutRequirements linked).publicTrace
  disclosure := ∀ linked, (layoutRequirements linked).disclosure
  timing := ∀ linked, (layoutRequirements linked).timing
  effects := ∀ linked, (layoutRequirements linked).effects

end Discv5.IDSign.ARM64

namespace ARM64.discv5_id_sign

abbrev requirements := Discv5.IDSign.ARM64.requirements

end ARM64.discv5_id_sign
