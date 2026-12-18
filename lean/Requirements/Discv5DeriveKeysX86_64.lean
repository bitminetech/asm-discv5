import Proofs.Baseline
import Proofs.Discv5DeriveKeysX86_64Scope

namespace Discv5.DeriveKeys.X86_64

open X86
open Crypto.X86_64 (byteView platformState savedReg)
open Crypto.Baseline (CallAccess DataRace)
open AES128GHASH.RV64 (octets)

/-- The public machine context fixes the layout, pointers, stack, return
address and trace cost model. The caller makes the compressed peer key and
the returned validity status public. It protects the private key, key output
and used stack, and controls invocation timing and subsequent disclosures.
No equality of challenge or ID bytes is required. The timing model excludes
operand-dependent instruction latency beyond the recorded observations. -/
def layoutRequirements (layout : LinkLayout) : Discv5.Baseline.Requirements where
  image := bytes layout
  reference := ∀ (c : Invocation layout) (env : c.Environment) tick trace out,
    c.Scheduled env tick trace out →
      out.regs.get .rax = BitVec.ofNat 64 (status (reference (inputs c.cpu))) ∧
      ∀ data, (reference (inputs c.cpu)).map encode = some data →
        octets (byteView out.mem) (buffers c.cpu).keys 32 = data.data.toList
  abi := ∀ (c : Invocation layout) (env : c.Environment) tick trace out,
    c.Scheduled env tick trace out → out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64 ∧
      (∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)) ∧
      platformState out = platformState c.cpu
  memorySafety := ∀ (c : Invocation layout) (env : c.Environment) tick trace out,
    c.Scheduled env tick trace out →
      (∀ e ∈ trace, CallAccess (scope layout c.cpu) (InstructionObservation.access e)) ∧
      ∀ p, (scope layout c.cpu).shared p → out.mem.read p = c.cpu.mem.read p
  termination := ∀ (c : Invocation layout) (env : c.Environment) tick,
    (∃ out trace, c.Scheduled env tick trace out) ∧
    ∀ trace out, c.Scheduled env tick trace out → trace.length ≤ limit ∧ out.ms = none
  concurrency := ∀ (c : Invocation layout) (env : c.Environment) tick trace out,
    c.Scheduled env tick trace out →
      ∀ e ∈ trace, ∀ step cpu, ¬DataRace (InstructionObservation.access e) (env.event step cpu)
  publicTrace := ∀ (a b : Invocation layout) (l : a.Environment) (k : b.Environment) i j xs ys x y,
    a.Scheduled l i xs x → b.Scheduled k j ys y → Public a.cpu b.cpu → xs = ys
  disclosure := ∀ (c : Invocation layout) (env : c.Environment) tick trace out,
    c.Scheduled env tick trace out →
      (reference (inputs c.cpu) = none →
        ∀ p, (buffers c.cpu).output.Contains p → out.mem.read p = c.cpu.mem.read p) ∧
      (∀ data, (reference (inputs c.cpu)).map encode = some data →
        octets (byteView out.mem) (buffers c.cpu).keys 32 = data.data.toList)
  timing := ∀ (a b : Invocation layout) (l : a.Environment) (k : b.Environment) i j xs ys x y
    (cost : InstructionObservation → Nat), a.Scheduled l i xs x → b.Scheduled k j ys y →
      Public a.cpu b.cpu → (xs.map cost).sum = (ys.map cost).sum
  effects := ∀ (c : Invocation layout) (env : c.Environment) tick trace out,
    c.Scheduled env tick trace out →
      ∀ e ∈ trace, (∀ p, ¬(InstructionObservation.access e).releases p) ∧
        (∀ p, ¬(InstructionObservation.access e).changesProtection p)

inductive ArchiveFormat where
  | elf | macho | coff

private def zeroDisplacement (code : List UInt8) (off : Nat) : List UInt8 :=
  code.set off 0 |>.set (off + 1) 0 |>.set (off + 2) 0 |>.set (off + 3) 0

/-- ELF resolves the three local copy calls. COFF retains their relocations.
Mach-O also retains the protocol literal relocation against the preceding
packet encoder symbol with addend 0x2f8. Each linked layout above checks
the final call and literal displacements. -/
def archiveFor (format : ArchiveFormat) (layout : LinkLayout) : List UInt8 :=
  let common := ([0x46, 0xca, 0x17b] : List Nat).foldl zeroDisplacement (bytes layout)
  let allCalls := ([0x7c, 0x107, 0x117] : List Nat).foldl zeroDisplacement common
  match format with
  | .elf => common
  | .macho => allCalls.set 0xfd 0xf8 |>.set 0xfe 0x02 |>.set 0xff 0 |>.set 0x100 0
  | .coff => allCalls

def archiveBytes := archiveFor .elf .linuxNode

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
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

end Discv5.DeriveKeys.X86_64

namespace X86_64.discv5_derive_keys

abbrev requirements := Discv5.DeriveKeys.X86_64.requirements

end X86_64.discv5_derive_keys
