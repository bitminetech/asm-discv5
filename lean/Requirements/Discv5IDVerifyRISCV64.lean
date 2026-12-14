import Proofs.Baseline
import Proofs.Discv5IDVerifyRISCV64Effects

namespace Discv5.IDVerify.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Copy.RISCV64 (Placement)
open Discv5.Reseed.RISCV64 (TranslatedMemory PeerWrite NativeEffects)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

/-- The Linux loader supplies the actual translated backing, executable image
and ordinary RAM loans. The caller continuation lies outside those loans. -/
structure Invocation (linked : LinkLayout) where
  layout : TranslatedMemory
  ordinary : Addr → Prop
  placement : Placement
  entered : RegisterMachine
  cpu : CPU
  copies : CopiesLoader layout ordinary placement entered linked cpu
  hash : HashCaller layout ordinary placement entered linked cpu
  sha : HashSHAImage layout linked cpu
  verifier : VerifyCaller layout linked cpu
  continuationApart : ¬layout.observed (cpu.reg 1)

abbrev Invocation.Environment {linked : LinkLayout} (c : Invocation linked) :=
  Nat → Option (PeerWrite c.layout c.ordinary)

def Invocation.Scheduled {linked : LinkLayout} (c : Invocation linked) (env : c.Environment)
    (tick : Nat) (trace : List Access) (steps : Nat) (out : RegisterMachine) (logical : CPU) : Prop :=
  (∃ run : ObservedInvocation c.layout c.ordinary linked env tick c.entered out c.cpu logical,
    ReportedInvocation run trace steps) ∧
  out.regs.get? .PC = some (c.cpu.reg 1) ∧
  ∀ width, 0 < width → Access.fetch (c.cpu.reg 1) width ∉ trace

def Invocation.Published {linked : LinkLayout} (c : Invocation linked) (logical : CPU) : Prop :=
  match reference (inputs c.cpu) with
  | .invalidKey => ∀ p, (output c.cpu).Contains p → logical.mem.read8 p = c.cpu.mem.read8 p
  | .checked valid => logical.mem.read64 (c.cpu.reg 14) = if valid then 1#64 else 0#64

def layoutRequirements (linked : LinkLayout) : Discv5.Baseline.Requirements where
  image := bytes linked
  reference := ∀ (c : Invocation linked) (env : c.Environment) tick,
    ∃ out logical trace steps, c.Scheduled env tick trace steps out logical ∧
      logical.reg 10 = BitVec.ofNat 64 (status (reference (inputs c.cpu))) ∧ c.Published logical
  abi := ∀ (c : Invocation linked) (env : c.Environment) tick,
    ∃ out logical trace steps, c.Scheduled env tick trace steps out logical ∧
      WrapperReturnABI c.cpu logical ∧ SystemRegistersAgree c.entered out
  memorySafety := ∀ (c : Invocation linked) (env : c.Environment) tick,
    ∃ out logical trace steps, c.Scheduled env tick trace steps out logical ∧
      (∀ a ∈ trace, a.Within c.layout.observed) ∧ RAMFrame c.ordinary c.entered out ∧
      ∀ p, c.layout.observed p → ReadOnlyByte c.cpu p → logical.mem.read8 p = c.cpu.mem.read8 p
  termination := ∀ (c : Invocation linked) (env : c.Environment) tick,
    ∃ out logical trace steps, c.Scheduled env tick trace steps out logical ∧ steps ≤ invocationBound
  concurrency := ∀ (c : Invocation linked) (env : c.Environment) tick,
    ∃ out logical trace steps, c.Scheduled env tick trace steps out logical ∧
      ∀ peer : PeerWrite c.layout c.ordinary, ∀ a ∈ trace,
        a.Within (fun address => c.layout.backing address ≠ peer.physical)
  publicTrace := ∀ (a b : Invocation linked) (envA : a.Environment) (envB : b.Environment) tickA tickB,
    PublicInput a.cpu b.cpu →
      ∃ outA outB logicalA logicalB trace steps, a.Scheduled envA tickA trace steps outA logicalA ∧
        b.Scheduled envB tickB trace steps outB logicalB
  disclosure := ∀ (c : Invocation linked) (env : c.Environment) tick,
    ∃ out logical trace steps, c.Scheduled env tick trace steps out logical ∧
      (reference (inputs c.cpu) = .invalidKey →
        ∀ p, (output c.cpu).Contains p → logical.mem.read8 p = c.cpu.mem.read8 p) ∧
      ∀ valid, reference (inputs c.cpu) = .checked valid →
        logical.mem.read64 (c.cpu.reg 14) = if valid then 1#64 else 0#64
  timing := ∀ (a b : Invocation linked) (envA : a.Environment) (envB : b.Environment) tickA tickB
    (cost : Nat → List Access → Nat), PublicInput a.cpu b.cpu →
      ∃ outA outB logicalA logicalB traceA traceB stepsA stepsB,
        a.Scheduled envA tickA traceA stepsA outA logicalA ∧
        b.Scheduled envB tickB traceB stepsB outB logicalB ∧ cost stepsA traceA = cost stepsB traceB
  effects := ∀ (c : Invocation linked) (env : c.Environment) tick,
    ∃ out logical trace steps, c.Scheduled env tick trace steps out logical ∧ NativeEffects c.entered out

/-- Undo the identity wrapper's local and external relocations to recover the
original object image. Each call pair relaxes to one linked JAL. -/
def archiveFrom (linked : LinkLayout) : List UInt8 :=
  let code := (bytes linked).set 0x30 0x93 |>.set 0x31 0x85 |>.set 0x32 0x05 |>.set 0x33 0x00
  let image := code.set 0x74 0x01 |>.set 0x96 0x01
  ([0x70, 0x62, 0x54, 0x4a, 0x40, 0x36] : List Nat).foldl
    (fun code off => code.take off ++ [0x97, 0, 0, 0, 0xe7, 0x80, 0, 0] ++ code.drop (off + 4)) image

def archiveBytes : List UInt8 := archiveFrom .linuxNode

theorem archive_from_layout (linked : LinkLayout) : archiveFrom linked = archiveBytes := by
  cases linked <;> decide +kernel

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

end Discv5.IDVerify.RISCV64

namespace RISCV64.discv5_id_verify

abbrev requirements := Discv5.IDVerify.RISCV64.requirements

end RISCV64.discv5_id_verify
