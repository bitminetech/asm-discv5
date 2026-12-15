import Proofs.Baseline
import ImportedProofs.Discv5ENRDecode.RISCV64.AdmissionPair
import ImportedProofs.Discv5ENRDecode.RISCV64.Protection
import ImportedProofs.Discv5ENRDecode.RISCV64.Archive

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Reference (ByteList)
open Discv5.Reseed.RISCV64 (VirtualState NativeEffects PeerWrite)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open AES128GHASH.RV64 (octets)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000

variable {linked : LinkedImage} {input : ByteList} {size : Nat}

/-- The external Linux caller supplies independent extents and the translated
loans. The permissions here are those of the invocation's logical memory view.
Every lane includes an arbitrary environment with a possible peer write at
each instruction. The loader assumptions do not constrain that schedule. -/
structure Entry (x : Lane linked input size) extends Loader x where
  continuation : ¬x.layout.observed (x.s.reg 1)
  writes : ∀ a, x.s.mem.canWrite a 1 = true →
    (stackBuffer x.s).Contains a ∨ (outputBuffer x.s).Contains a ∨ (scratchBuffer x.s size).Contains a
  output : ∀ a, (outputBuffer x.s).Contains a → x.layout.observed a
  scratch : ∀ a, (scratchBuffer x.s size).Contains a → x.layout.observed a
  stack : ∀ a, (stackBuffer x.s).Contains a → x.layout.observed a
  record : ∀ a, (inputBuffer x.s input).Contains a → x.layout.observed a

def Lane.Scheduled (x : Lane linked input size) (tick : Nat) (tr : Trace)
    (out : RegisterMachine) (v : CPU) : Prop :=
  x.Path tick x.start tr out ∧ VirtualState x.layout out v ∧
  out.regs.get? .PC = some (x.s.reg 1) ∧ tr.inside linked (· ≠ x.s.reg 1)

def Lane.Published (x : Lane linked input size) (v : CPU) : Prop :=
  v.reg 10 = outcomeStatus (reference size input.bytes) ∧
  (reference size input.bytes = .bufferTooSmall →
    ∀ p, ¬(stackBuffer x.s).Contains p → v.mem.cells p = x.s.mem.cells p) ∧
  ∀ checked, reference size input.bytes = .checked checked →
    checked.publish = .ok (octets v.mem (x.s.reg 12) 3208)

def Lane.NoOtherWrites (x : Lane linked input size) (v : CPU) : Prop :=
  ∀ p, ¬(stackBuffer x.s).Contains p → ¬(outputBuffer x.s).Contains p →
    ¬(scratchBuffer x.s size).Contains p → v.mem.cells p = x.s.mem.cells p

def Lane.ABI (x : Lane linked input size) (out : RegisterMachine) (v : CPU) : Prop :=
  v.pc = x.s.reg 1 ∧ v.reg 2 = x.s.reg 2 ∧ v.reg 3 = x.s.reg 3 ∧ v.reg 4 = x.s.reg 4 ∧
  (∀ r ∈ saveRegisters, v.reg r = x.s.reg r) ∧ SystemRegistersAgree x.start out

/-- Public inputs are the linked layout, input allocation, capacity and register
context. The two runs may have different peers, stack and output contents,
scratch payload, unrelated memory, and physical translations. -/
def requirements : Discv5.Baseline.Requirements where
  image := archiveBytes
  reference := ∀ linked input size (x : Lane linked input size), Entry x → ∀ tick,
    ∃ tr out v, x.Scheduled tick tr out v ∧ x.Published v ∧
      (10240 ≤ size → reference size input.bytes ≠ .bufferTooSmall)
  abi := ∀ linked input size (x : Lane linked input size), Entry x → ∀ tick,
    ∃ tr out v, x.Scheduled tick tr out v ∧ x.ABI out v
  memorySafety := ∀ linked input size (x : Lane linked input size), Entry x → ∀ tick,
    ∃ tr out v, x.Scheduled tick tr out v ∧ tr.inside linked x.layout.observed ∧
      x.NoOtherWrites v ∧ RAMFrame x.ram x.start out ∧ (stackBuffer x.s).bytes = 2064 ∧
      ∀ p, (inputBuffer x.s input).Contains p → v.mem.cells p = x.s.mem.cells p
  termination := ∀ linked input size (x : Lane linked input size), Entry x → ∀ tick,
    ∃ tr out v, x.Scheduled tick tr out v ∧ tr.steps ≤ decoderBound linked
  concurrency := ∀ linked input size (x : Lane linked input size), Entry x → ∀ tick,
    ∃ tr out v, x.Scheduled tick tr out v ∧ ∀ peer : PeerWrite x.layout x.ram,
      tr.inside linked (fun a => x.layout.backing a ≠ peer.physical)
  publicTrace := ∀ linked input size (x y : Lane linked input size), Entry x → Entry y →
    x.s.regs = y.s.regs → ∀ i j, ∃ tr left right u v,
      x.Scheduled i tr left u ∧ y.Scheduled j tr right v
  disclosure := ∀ linked input size (x : Lane linked input size), Entry x → ∀ tick,
    ∃ tr out v, x.Scheduled tick tr out v ∧ x.Published v ∧ x.NoOtherWrites v
  timing := ∀ linked input size (x y : Lane linked input size), Entry x → Entry y →
    x.s.regs = y.s.regs → ∀ i j (cost : Nat → Trace → Nat),
      ∃ tx ty left right u v, x.Scheduled i tx left u ∧ y.Scheduled j ty right v ∧
        cost tx.steps tx = cost ty.steps ty
  effects := ∀ linked input size (x : Lane linked input size), Entry x → ∀ tick,
    ∃ tr out v, x.Scheduled tick tr out v ∧ NativeEffects x.start out

end Discv5.ENRDecode.RISCV64

namespace RISCV64.discv5_enr_decode

abbrev requirements := Discv5.ENRDecode.RISCV64.requirements

end RISCV64.discv5_enr_decode
