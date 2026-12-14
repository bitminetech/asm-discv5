import Proofs.Baseline
import Proofs.Discv5IDVerifyX86FirstReturn
import Proofs.Discv5IDVerifyX86Public

namespace Discv5.IDVerify.X86_64

open X86
open Crypto.Baseline (BorrowScope CallAccess DataRace Region)
open Crypto.X86_64 (Environment platformState savedReg)

/-- Distances from the linked Hash wrapper to each external digest entry. -/
def shaDistance : LinkLayout → Int
  | .linuxNode => 0x4bd0
  | .unixRunner => 0x4690
  | .macosNode => 0x4e00
  | .windows => -0x57b0

def keccakDistance (layout : LinkLayout) : Int := shaDistance layout + 0x4b0

def linkedSHA (layout : LinkLayout) (base : Val) : Val :=
  hashAddress layout base + BitVec.ofInt 64 (shaDistance layout)

def linkedKeccak (layout : LinkLayout) (base : Val) : Val :=
  hashAddress layout base + BitVec.ofInt 64 (keccakDistance layout)

def shaRelocation (layout : LinkLayout) : UInt32 :=
  UInt32.ofNat (BitVec.ofInt 32 (shaDistance layout - 74)).toNat

def keccakRelocation (layout : LinkLayout) : UInt32 :=
  UInt32.ofNat (BitVec.ofInt 32 (keccakDistance layout - 81)).toNat

/-- The wrapper and all linked callees share one load slide. A caller
supplies the return address outside every instruction image on the SHA route. -/
structure Invocation (layout : LinkLayout) (base : Val) where
  outer : BorrowScope
  cpu : Cpu
  loader : LoadedInvocation base (linkedSHA layout base) (linkedKeccak layout base) layout
    (shaRelocation layout) (keccakRelocation layout) outer cpu
  continuationApart : ContinuationApart base (linkedSHA layout base) layout (Verify.returnPC cpu)

abbrev Invocation.Environment {layout : LinkLayout} {base : Val} (c : Invocation layout base) :=
  Crypto.X86_64.Environment c.outer

def Invocation.Scheduled {layout : LinkLayout} {base : Val} (c : Invocation layout base)
    (env : c.Environment) (tick : Nat) (trace : List InstructionObservation) (out : Cpu) : Prop :=
  ObservedInvocation env base layout c.loader.caller c.loader.verifyAuthority
    (linkedSHA layout base) (linkedKeccak layout base) (shaRelocation layout) (keccakRelocation layout)
    tick c.cpu out trace ∧ out.rip = Verify.returnPC c.cpu ∧ ∀ e ∈ trace, e.pc ≠ Verify.returnPC c.cpu

def layoutRequirements (layout : LinkLayout) : Discv5.Baseline.Requirements where
  image := bytes layout
  reference := ∀ base (c : Invocation layout base) (env : c.Environment) tick,
    ∃ out trace, c.Scheduled env tick trace out ∧
      out.regs.rax = BitVec.ofNat 64 (status (reference (inputs c.cpu))) ∧
      out.mem.readSize .q (c.cpu.regs.get .r8) = published c.cpu
  abi := ∀ base (c : Invocation layout base) (env : c.Environment) tick,
    ∃ out trace, c.Scheduled env tick trace out ∧ out.regs.rsp = c.cpu.regs.rsp + 8#64 ∧
      (∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)) ∧
      platformState out = platformState c.cpu
  memorySafety := ∀ base (c : Invocation layout base) (env : c.Environment) tick,
    ∃ out trace, c.Scheduled env tick trace out ∧
      (∀ e ∈ trace, CallAccess c.outer (InstructionObservation.access e)) ∧
      ∀ p, c.outer.protected p → ¬c.outer.exclusive p → out.mem.read p = c.cpu.mem.read p
  termination := ∀ base (c : Invocation layout base) (env : c.Environment) tick,
    ∃ out trace, c.Scheduled env tick trace out ∧ trace.length ≤ instructionBudget ∧ out.ms = none
  concurrency := ∀ base (c : Invocation layout base) (env : c.Environment) tick,
    ∃ out trace, c.Scheduled env tick trace out ∧
      ∀ e ∈ trace, ∀ step cpu, ¬DataRace (InstructionObservation.access e) (env.event step cpu)
  publicTrace := ∀ base (a b : Invocation layout base) (envA : a.Environment) (envB : b.Environment) tickA tickB,
    PublicInput a.cpu b.cpu →
      ∃ outA outB trace, a.Scheduled envA tickA trace outA ∧ b.Scheduled envB tickB trace outB
  disclosure := ∀ base (c : Invocation layout base) (env : c.Environment) tick,
    ∃ out trace, c.Scheduled env tick trace out ∧
      (reference (inputs c.cpu) = .invalidKey →
        ∀ p, (Region.mk (c.cpu.regs.get .r8) 8).Contains p → out.mem.read p = c.cpu.mem.read p) ∧
      ∀ valid, reference (inputs c.cpu) = .checked valid →
        out.mem.readSize .q (c.cpu.regs.get .r8) = if valid then 1#64 else 0#64
  timing := ∀ base (a b : Invocation layout base) (envA : a.Environment) (envB : b.Environment) tickA tickB
    (cost : InstructionObservation → Nat), PublicInput a.cpu b.cpu →
      ∃ outA outB traceA traceB, a.Scheduled envA tickA traceA outA ∧ b.Scheduled envB tickB traceB outB ∧
        (traceA.map cost).sum = (traceB.map cost).sum
  effects := ∀ base (c : Invocation layout base) (env : c.Environment) tick,
    ∃ out trace, c.Scheduled env tick trace out ∧
      ∀ e ∈ trace, (∀ p, ¬(InstructionObservation.access e).releases p) ∧
        (∀ p, ¬(InstructionObservation.access e).changesProtection p)

inductive ArchiveFormat where
  | elf | macho | coff

private def zeroDisplacement (code : List UInt8) (off : Nat) : List UInt8 :=
  code.set off 0 |>.set (off + 1) 0 |>.set (off + 2) 0 |>.set (off + 3) 0

/-- The ELF object has resolved local branches. Mach-O and COFF retain the
local branch relocations, and Mach-O also retains the domain constant relocation. -/
def archiveFor (format : ArchiveFormat) (layout : LinkLayout) : List UInt8 :=
  let common := zeroDisplacement (bytes layout) 0x95
  match format with
  | .elf => common
  | .macho =>
    let branches := ([0x37, 0x47, 0x57, 0x67, 0x7e] : List Nat).foldl zeroDisplacement common
    branches.set 0x2d 0x18 |>.set 0x2e 0x03 |>.set 0x2f 0x00 |>.set 0x30 0x00
  | .coff => ([0x37, 0x47, 0x57, 0x67, 0x7e] : List Nat).foldl zeroDisplacement common

def archiveBytes : List UInt8 := archiveFor .elf .linuxNode

theorem archive_from_layout (format : ArchiveFormat) (layout : LinkLayout) :
    archiveFor format layout = archiveFor format .linuxNode := by
  cases format <;> cases layout <;> decide +kernel

def requirements : Discv5.Baseline.Requirements where
  image := archiveBytes
  reference := ∀ layout, (layoutRequirements layout).reference
  abi := ∀ layout, (layoutRequirements layout).abi
  memorySafety := ∀ layout, (layoutRequirements layout).memorySafety
  termination := ∀ layout, (layoutRequirements layout).termination
  concurrency := ∀ layout, (layoutRequirements layout).concurrency
  publicTrace := ∀ layout, (layoutRequirements layout).publicTrace
  disclosure := ∀ layout, (layoutRequirements layout).disclosure
  timing := ∀ layout, (layoutRequirements layout).timing
  effects := ∀ layout, (layoutRequirements layout).effects

end Discv5.IDVerify.X86_64

namespace X86_64.discv5_id_verify

abbrev requirements := Discv5.IDVerify.X86_64.requirements

end X86_64.discv5_id_verify
