import ImportedProofs.Secp256k1Sign.CallRISCV64
import Equal.Discv5HashRISCV64
import Proofs.Discv5IDVerifySHA256

namespace Discv5.IDSign.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState NativeEffects physicalDigest)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.Copy.RISCV64 (Placement)
open Discv5.Hash.RISCV64 (LinkedImage NativeEntry HashSchedule HashNativeRun NativeABI NativeDigest
  wrappedAddress hashReference hashMessage)

def hashImage : LinkLayout → LinkedImage
  | .linuxNode => .node
  | .linuxRunner => .runner

def linkedAddress : LinkLayout → Addr
  | .linuxNode => 0x42160
  | .linuxRunner => 0x463a0

theorem hash_target (linked : LinkLayout) :
    linkedAddress linked + Edge.digest.targetOffset linked = wrappedAddress (hashImage linked) := by
  cases linked <;> rfl

def hashEntry (linked : LinkLayout) (s : CPU) : CPU :=
  Edge.digest.entryState linked (linkedAddress linked) s

theorem hash_link (linked : LinkLayout) (s : CPU) (pc : s.pc = linkedAddress linked + 0x5a#64) :
    (hashEntry linked s).pc = wrappedAddress (hashImage linked) ∧
      (hashEntry linked s).reg 1 = linkedAddress linked + 0x5e#64 := by
  constructor
  · exact hash_target linked
  · simp [hashEntry, Edge.entryState, CPU.advance, CPU.put, CPU.reg, pc, BitVec.add_assoc]

theorem hash_completed {linked : Discv5.Hash.RISCV64.LinkedImage} {s : CPU}
    {layout : TranslatedMemory} {ordinary : Addr → Prop} {p : Placement} {m : RegisterMachine}
    (entry : NativeEntry layout ordinary p linked s m)
    (sha : s.reg 13 = 0)
    (schedule : HashSchedule layout ordinary linked s) :
    let child := s
    ∃ final events,
      HashNativeRun layout ordinary linked child schedule m events final ∧
      NativeABI m final (Crypto.Reference.sha256 (hashMessage child)).1 ∧
      NativeDigest layout child final ∧ RAMFrame ordinary m final ∧ NativeEffects m final := by
  let checked := _root_.RISCV64.discv5_hash.equal
  obtain ⟨out, events, ran, abi, digest, frame⟩ := checked.concurrency layout ordinary p
    linked s m schedule entry
  have effects := checked.effects.2 layout ordinary linked s m out
    schedule events ran
  rw [hashReference, if_pos sha] at abi
  exact ⟨out, events, ran, abi, digest, frame, effects⟩

theorem hash_matches_preimage {input : Input} {layout : TranslatedMemory} {s : CPU} {out : RegisterMachine}
    (digest : NativeDigest layout s out) (selected : s.reg 13 = 0)
    (payload : (hashMessage s).bytes = input.preimage) :
    physicalDigest layout (s.reg 12) out = input.digest.map UInt8.toBitVec := by
  unfold NativeDigest at digest
  rw [hashReference, if_pos selected] at digest
  change physicalDigest layout (s.reg 12) out =
    (Crypto.Reference.digest (hashMessage s).bytes).map UInt8.toBitVec at digest
  rw [payload, linked_digest] at digest
  exact digest

end Discv5.IDSign.RISCV64
