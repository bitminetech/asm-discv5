import Models.Discv5IDSignArchive
import Proofs.Baseline
import ImportedProofs.Secp256k1Sign.SafetyRISCV64

namespace Discv5.IDSign.RISCV64

open LeanRV64D
open Crypto.Baseline (BorrowScope)
open Discv5.Imported.Secp256k1Sign.Supplier (status)
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Copy.RISCV64 (Placement)
open Discv5.Reseed.RISCV64 (TranslatedMemory PeerWrite NativeEffects SamePermission)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

/-- The Linux loader supplies the actual translated backing, executable image
and ordinary RAM loans. The caller continuation lies outside those loans. -/
structure Invocation (linked : LinkLayout) where
  layout : TranslatedMemory
  ordinary : Addr → Prop
  placement : Placement
  entered : RegisterMachine
  cpu : CPU
  scope : BorrowScope
  resources : Resources layout ordinary placement entered linked cpu scope
  covered : ∀ a, scope.protected a → layout.observed a
  continuationApart : ¬ layout.observed (cpu.reg 1)

structure Invocation.Environment {linked : LinkLayout} (c : Invocation linked) where
  peers : Nat → Option (PeerWrite c.layout c.ordinary)
  memory : MemorySchedule c.scope.protected
  rights : ∀ n u, SamePermission u (u.write (memory.advance n u))

def Invocation.quiet {linked : LinkLayout} (c : Invocation linked) : c.Environment :=
  ⟨fun _ => none,⟨fun _ u => u.mem,fun _ _ _ _ => rfl⟩,fun _ _ _ => rfl⟩

def Invocation.Scheduled {linked : LinkLayout} (c : Invocation linked) (env : c.Environment)
    (tick : Nat) (trace : List Access) (cost : Nat) (out : RegisterMachine) (logical : CPU) : Prop :=
  Execution c.layout c.ordinary linked env.peers tick c.entered c.cpu env.memory trace cost out logical ∧
  out.regs.get? .PC = some (c.cpu.reg 1) ∧
  ∀ width, 0 < width → Access.fetch (c.cpu.reg 1) width ∉ trace

def Invocation.Published {linked : LinkLayout} (c : Invocation linked) (logical : CPU) : Prop :=
  let answer := reference (inputs c.cpu)
  (answer.toOption = none → ∀ i : Fin 64,
    logical.mem.read8 (c.cpu.reg 14 + BitVec.ofNat 64 i.val) =
      c.cpu.mem.read8 (c.cpu.reg 14 + BitVec.ofNat 64 i.val)) ∧
  (∀ b, answer = .ok b → b.size = 64 ∧ ∀ i : Fin b.size,
    logical.mem.read8 (c.cpu.reg 14 + BitVec.ofNat 64 i.val) = b[i.val].toBitVec)

/-- Addresses and the status released by the ID-signing contract are public.
No secret key equality or equality of previous buffer contents is required. -/
def Invocation.Public {linked : LinkLayout} (a b : Invocation linked) : Prop :=
  PublicInput a.cpu b.cpu ∧ status (reference (inputs a.cpu)) = status (reference (inputs b.cpu))

def layoutRequirements (linked : LinkLayout) : Discv5.Baseline.Requirements where
  image := bytes linked
  reference := ∀ (c : Invocation linked) (env : c.Environment) tick,
    ∃ out logical trace steps, c.Scheduled env tick trace steps out logical ∧
      logical.reg 10 = BitVec.ofNat 64 (status (reference (inputs c.cpu))) ∧ c.Published logical
  abi := ∀ (c : Invocation linked) (env : c.Environment) tick,
    ∃ out logical trace steps, c.Scheduled env tick trace steps out logical ∧
      WrapperReturnABI c.cpu logical ∧ logical.reg 24 = c.cpu.reg 24 ∧ logical.reg 25 = c.cpu.reg 25 ∧
      SystemRegistersAgree c.entered out
  memorySafety := ∀ (c : Invocation linked) (env : c.Environment) tick,
    ∃ out logical trace steps, c.Scheduled env tick trace steps out logical ∧
      (∀ a ∈ trace, a.Within c.layout.observed) ∧ RAMFrame c.ordinary c.entered out ∧
      SamePermission c.cpu logical ∧ ∀ p, c.layout.observed p → ¬ (stack c.cpu).Contains p →
        ¬ (output c.cpu).Contains p → logical.mem.read8 p = c.cpu.mem.read8 p
  termination := ∀ (c : Invocation linked) (env : c.Environment) tick,
    ∃ out logical trace steps, c.Scheduled env tick trace steps out logical ∧ steps ≤ invocationBound linked
  concurrency := ∀ (c : Invocation linked) (env : c.Environment) tick,
    ∃ out logical trace steps, c.Scheduled env tick trace steps out logical ∧
      ∀ peer : PeerWrite c.layout c.ordinary, ∀ a ∈ trace,
        a.Within (fun address => c.layout.backing address ≠ peer.physical)
  publicTrace := ∀ (a b : Invocation linked) (envA : a.Environment) (envB : b.Environment) tickA tickB,
    a.Public b →
      ∃ outA outB logicalA logicalB trace steps, a.Scheduled envA tickA trace steps outA logicalA ∧
        b.Scheduled envB tickB trace steps outB logicalB
  disclosure := ∀ (c : Invocation linked) (env : c.Environment) tick,
    ∃ out logical trace steps, c.Scheduled env tick trace steps out logical ∧
      c.Published logical ∧ (logical.reg 10 ≠ 0 → ∀ i : Fin 64,
        logical.mem.read8 (c.cpu.reg 14 + BitVec.ofNat 64 i.val) =
          c.cpu.mem.read8 (c.cpu.reg 14 + BitVec.ofNat 64 i.val))
  timing := ∀ (a b : Invocation linked) (envA : a.Environment) (envB : b.Environment) tickA tickB
    (cost : Nat → List Access → Nat), a.Public b →
      ∃ outA outB logicalA logicalB traceA traceB stepsA stepsB,
        a.Scheduled envA tickA traceA stepsA outA logicalA ∧
        b.Scheduled envB tickB traceB stepsB outB logicalB ∧ cost stepsA traceA = cost stepsB traceB
  effects := ∀ (c : Invocation linked) (env : c.Environment) tick,
    ∃ out logical trace steps, c.Scheduled env tick trace steps out logical ∧ NativeEffects c.entered out

def requirements : Discv5.Baseline.Requirements where
  image := archiveBytes
  reference := ∀ linked, (layoutRequirements linked).reference
  abi := ∀ linked, (layoutRequirements linked).abi
  memorySafety := ∀ linked, (layoutRequirements linked).memorySafety
  termination := ∀ linked, (layoutRequirements linked).termination
  concurrency := ∀ linked, (layoutRequirements linked).concurrency
  publicTrace := ∀ linked, (layoutRequirements linked).publicTrace
  disclosure := ∀ linked, (layoutRequirements linked).disclosure
  timing := ∀ linked, (layoutRequirements linked).timing
  effects := ∀ linked, (layoutRequirements linked).effects

end Discv5.IDSign.RISCV64

namespace RISCV64.discv5_id_sign

abbrev requirements := Discv5.IDSign.RISCV64.requirements

end RISCV64.discv5_id_sign
