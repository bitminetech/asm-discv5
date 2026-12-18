import Proofs.Baseline
import Proofs.Discv5DeriveKeysARM64Scope

namespace Discv5.DeriveKeys.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation observedAccessEvent)
open Crypto.HMACSHA256.ARM64 (savedRegister)
open Crypto.Baseline (CallAccess DataRace)
open Crypto.P256.ModPow.ARM64 (SystemFrame)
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
      out.readReg64 .x0 = BitVec.ofNat 64 (status (reference (inputs c.cpu))) ∧
      ∀ data, (reference (inputs c.cpu)).map encode = some data →
        octets out.mem (buffers c.cpu).keys 32 = data.data.toList
  abi := ∀ (c : Invocation layout) (env : c.Environment) tick trace out,
    c.Scheduled env tick trace out → out.sp = c.cpu.sp ∧
      (∀ i : Fin 12, out.readReg64 (savedRegister i.val) = c.cpu.readReg64 (savedRegister i.val)) ∧
      SystemFrame c.cpu out
  memorySafety := ∀ (c : Invocation layout) (env : c.Environment) tick trace out,
    c.Scheduled env tick trace out →
      (∀ e ∈ trace, CallAccess (scope layout c.cpu) (observedAccessEvent e)) ∧
      ∀ p, (scope layout c.cpu).shared p → out.mem.cells p = c.cpu.mem.cells p
  termination := ∀ (c : Invocation layout) (env : c.Environment) tick,
    (∃ out trace, c.Scheduled env tick trace out) ∧
    ∀ trace out, c.Scheduled env tick trace out → trace.length ≤ limit ∧ out.status = .Running
  concurrency := ∀ (c : Invocation layout) (env : c.Environment) tick trace out,
    c.Scheduled env tick trace out →
      ∀ e ∈ trace, ∀ step cpu, ¬DataRace (observedAccessEvent e) (env.event step cpu)
  publicTrace := ∀ (a b : Invocation layout) (l : a.Environment) (k : b.Environment) i j xs ys x y,
    a.Scheduled l i xs x → b.Scheduled k j ys y → Public a.cpu b.cpu → xs = ys
  disclosure := ∀ (c : Invocation layout) (env : c.Environment) tick trace out,
    c.Scheduled env tick trace out →
      (reference (inputs c.cpu) = none →
        ∀ p, (buffers c.cpu).output.Contains p → out.mem.cells p = c.cpu.mem.cells p) ∧
      (∀ data, (reference (inputs c.cpu)).map encode = some data →
        octets out.mem (buffers c.cpu).keys 32 = data.data.toList)
  timing := ∀ (a b : Invocation layout) (l : a.Environment) (k : b.Environment) i j xs ys x y
    (cost : InstructionObservation → Nat), a.Scheduled l i xs x → b.Scheduled k j ys y →
      Public a.cpu b.cpu → (xs.map cost).sum = (ys.map cost).sum
  effects := ∀ (c : Invocation layout) (env : c.Environment) tick trace out,
    c.Scheduled env tick trace out →
      ∀ e ∈ trace, (∀ p, ¬(observedAccessEvent e).releases p) ∧
        (∀ p, ¬(observedAccessEvent e).changesProtection p)

/-- Normalize exactly the six registered BL displacements. The loaded
layouts above retain each resolved displacement. -/
def archive (layout : LinkLayout) : List UInt8 :=
  ((bytes layout).drop 0).take 88 ++ [0, 0, 0, 0x94] ++
  ((bytes layout).drop 92).take 48 ++ [0, 0, 0, 0x94] ++
  ((bytes layout).drop 144).take 48 ++ [0, 0, 0, 0x94] ++
  ((bytes layout).drop 196).take 36 ++ [0, 0, 0, 0x94] ++
  ((bytes layout).drop 236).take 8 ++ [0, 0, 0, 0x94] ++
  ((bytes layout).drop 248).take 60 ++ [0, 0, 0, 0x94] ++
  ((bytes layout).drop 312).take 56

set_option maxRecDepth 18000 in
theorem archive_from_layout (layout : LinkLayout) :
    archive layout = archive .linuxNode := by
  cases layout <;> rfl

/-- ELF and Mach-O resolve the three local Copy branches in the object.
Only the three crypto calls retain their relocation placeholders. -/
def unixArchive (layout : LinkLayout) : List UInt8 :=
  (bytes layout).take 88 ++ [0, 0, 0, 0x94] ++
  ((bytes layout).drop 92).take 100 ++ [0, 0, 0, 0x94] ++
  ((bytes layout).drop 196).take 112 ++ [0, 0, 0, 0x94] ++
  ((bytes layout).drop 312).take 56

set_option maxRecDepth 18000 in
theorem unix_archive_from_layout (layout : LinkLayout) :
    unixArchive layout = unixArchive .linuxNode := by
  cases layout <;> rfl

def requirements : Discv5.Baseline.Requirements where
  image := archive .linuxNode
  reference := ∀ layout, (layoutRequirements layout).reference
  abi := ∀ layout, (layoutRequirements layout).abi
  memorySafety := ∀ layout, (layoutRequirements layout).memorySafety
  termination := ∀ layout, (layoutRequirements layout).termination
  concurrency := ∀ layout, (layoutRequirements layout).concurrency
  publicTrace := ∀ layout, (layoutRequirements layout).publicTrace
  disclosure := ∀ layout, (layoutRequirements layout).disclosure
  timing := ∀ layout, (layoutRequirements layout).timing
  effects := ∀ layout, (layoutRequirements layout).effects

end Discv5.DeriveKeys.ARM64

namespace ARM64.discv5_derive_keys

abbrev requirements := Discv5.DeriveKeys.ARM64.requirements

end ARM64.discv5_derive_keys
