import Proofs.Baseline
import Proofs.Discv5DeriveKeysRISCV64AllRuns

namespace Discv5.DeriveKeys.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (PeerWrite NativeEffects)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

/-- The public machine context fixes the layout, pointers, stack, return
address and trace cost model. The caller makes the compressed peer key and
the returned validity status public. It protects the private key, key output
and used stack, and controls invocation timing and subsequent disclosures.
No equality of challenge or ID bytes is required. The timing model excludes
operand-dependent instruction latency beyond the recorded observations. -/
def layoutRequirements (layout : LinkLayout) : Discv5.Baseline.Requirements where
  image := bytes layout
  reference := ∀ (c : Invocation layout) (env : c.Environment) tick steps out,
    c.Scheduled env tick steps out →
      readGpr out 10 = some (BitVec.ofNat 64 (status (reference (inputs c.cpu)))) ∧
      ∀ data, (reference (inputs c.cpu)).map encode = some data → c.keys out = data.data.toList
  abi := ∀ (c : Invocation layout) (env : c.Environment) tick steps out,
    c.Scheduled env tick steps out → SystemRegistersAgree c.world.entered out ∧
      ∀ r, r ∈ savedRegs ∨ r = 2 ∨ r = 3 ∨ r = 4 → readGpr out r = readGpr c.world.entered r
  memorySafety := ∀ (c : Invocation layout) (env : c.Environment) tick steps out,
    c.Scheduled env tick steps out → RAMFrame c.world.ordinary c.world.entered out ∧
      (∀ p, c.world.memory.observed p → ¬ (stack c.cpu).Contains p →
        ¬ (buffers c.cpu).output.Contains p → c.world.byte out p = c.world.byte c.world.entered p) ∧
      ∃ log, c.Recorded env tick steps out log ∧ ∀ a ∈ log.events, a.Within c.world.memory.observed
  termination := ∀ (c : Invocation layout) (env : c.Environment) tick,
    (∃ steps out, c.Scheduled env tick steps out) ∧
    ∀ steps out, c.Scheduled env tick steps out → steps ≤ limit
  concurrency := ∀ (c : Invocation layout) (env : c.Environment) tick steps out,
    c.Scheduled env tick steps out →
      ∃ log, c.Recorded env tick steps out log ∧
        ∀ peer : PeerWrite c.world.memory c.world.ordinary, ∀ a ∈ log.events,
          a.Within (fun p => c.world.memory.backing p ≠ peer.physical)
  publicTrace := ∀ (c d : Invocation layout) (e : c.Environment) (f : d.Environment) i j x y m n,
    c.Scheduled e i x m → d.Scheduled f j y n → Public c.cpu d.cpu →
      (∃ log, c.Recorded e i x m log ∧ d.Recorded f j y n log) ∧
      ∀ first second, c.Recorded e i x m first → d.Recorded f j y n second → first = second
  disclosure := ∀ (c : Invocation layout) (env : c.Environment) tick steps out,
    c.Scheduled env tick steps out →
      (reference (inputs c.cpu) = none → ∀ p, (buffers c.cpu).output.Contains p →
        c.world.byte out p = c.world.byte c.world.entered p) ∧
      ∀ data, (reference (inputs c.cpu)).map encode = some data → c.keys out = data.data.toList
  timing := ∀ (c d : Invocation layout) (e : c.Environment) (f : d.Environment) i j x y m n
    (cost : Nat → List Access → Nat), c.Scheduled e i x m → d.Scheduled f j y n →
      Public c.cpu d.cpu → x = y ∧
      ∀ first second, c.Recorded e i x m first → d.Recorded f j y n second →
        cost x first.events = cost y second.events
  effects := ∀ (c : Invocation layout) (env : c.Environment) tick steps out,
    c.Scheduled env tick steps out → NativeEffects c.world.entered out

/-- Restore the six AUIPC/JALR pairs from high to low address, the two
compressed branch relocations and the low part of the PC-relative label. -/
def archiveFrom (layout : LinkLayout) : List UInt8 :=
  let code := (bytes layout).set 76 0x01 |>.set 77 0xe1 |>.set 298 0x01 |>.set 299 0xa0
    |>.set 194 0x05 |>.set 195 0
  ([260, 208, 198, 156, 112, 72] : List Nat).foldl
    (fun body i => body.take i ++ [0x97, 0, 0, 0, 0xe7, 0x80, 0, 0] ++ body.drop (i + 4)) code

def archiveBytes := archiveFrom .linuxNode

set_option maxRecDepth 18000 in
theorem archive_from_layout (layout : LinkLayout) : archiveFrom layout = archiveBytes := by
  cases layout <;> decide +kernel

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

end Discv5.DeriveKeys.RISCV64

namespace RISCV64.discv5_derive_keys

abbrev requirements := Discv5.DeriveKeys.RISCV64.requirements

end RISCV64.discv5_derive_keys
