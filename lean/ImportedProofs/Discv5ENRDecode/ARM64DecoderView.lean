import ImportedProofs.Discv5ENRDecode.ARM64MemoryView
import ImportedProofs.Discv5ENRDecode.ARM64DecoderPC

namespace Discv5.ENRDecode.ARM64

open Arm64 Image
open Crypto.ARM64.Imported (allPerm_true_iff callerImage)
open Crypto.Baseline (BorrowScope Region)
open Discv5.Hash.ARM64 (CallWords keccakImage)

set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

/-- Addresses and lengths in the linked image and at the public entry. -/
structure DecoderLayout where
  base : BitVec 64
  target : Callee → BitVec 64
  sha : BitVec 64
  keccak : BitVec 64
  calls : CallWords
  encoded : Region
  scratch : Region
  out : Region
  stack : Region

namespace DecoderLayout

variable (d : DecoderLayout)

def instruction (a : BitVec 64) : Prop :=
  decoderPC d.base d.target d.keccak d.calls (a - BitVec.ofNat 64 (a.toNat % 4))

def immutable (a : BitVec 64) : Prop :=
  d.instruction a ∨
  (⟨keyTableAddress d.base, keyTable.length⟩ : Region).Contains a ∨
  (callerImage d.sha).Contains a ∨ (keccakImage d.keccak).Contains a ∨
  (decompressImageRegion (d.target .decompress)).Contains a ∨
  (verifyImageRegion (d.target .verify)).Contains a ∨ d.encoded.Contains a

/-- On the short path the entire scratch buffer and output are framed.
    Only the size word must then be initialized in those two buffers. -/
def scope : BorrowScope where
  shared a := d.immutable a ∨ (d.scratch.bytes < 10240 ∧ (d.scratch.Contains a ∨ d.out.Contains a))
  exclusive a := d.stack.Contains a ∨ (10240 ≤ d.scratch.bytes ∧ (d.scratch.Contains a ∨ d.out.Contains a))

theorem buffers (a : BitVec 64) (inside : d.scratch.Contains a ∨ d.out.Contains a) :
    d.scope.protected a := by
  rcases lt_or_ge d.scratch.bytes 10240 with h | h
  · exact .inl (.inr ⟨h, inside⟩)
  · exact .inr (.inr ⟨h, inside⟩)

def plan : ViewPlan where
  scope := d.scope
  visible a := d.immutable a ∨ (d.scratch.Contains a ∧ a.toNat < d.scratch.base.toNat + 8)
  fetch := d.instruction
  covered a h := h.elim (fun x => .inl (.inl x)) (fun x => d.buffers a (.inl x.1))

theorem extent (m : Memory) (pc : BitVec 64) (align : pc.toNat % 4 = 0)
    (x : (d.plan.project m).canExec pc 4 = true) : decoderPC d.base d.target d.keccak d.calls pc := by
  have first := (allPerm_true_iff _ _ _ _).mp x 0 (by decide)
  rw [BitVec.add_zero] at first
  have fetch : d.instruction pc := ((d.plan.execute m pc).mp first).2
  rw [instruction, align, BitVec.sub_zero] at fetch
  exact fetch

theorem shortFrame (small : d.scratch.bytes < 10240)
    (layout : CallerLayout d.encoded d.scratch d.out d.stack)
    (a : BitVec 64) (inside : d.scratch.Contains a ∨ d.out.Contains a) :
    ¬ d.scope.exclusive a := by
  rintro (st | ⟨large, _⟩)
  · exact inside.elim (fun h => layout.scratchStack a ⟨h, st⟩) (fun h => layout.outputStack a ⟨h, st⟩)
  · exact (Nat.not_le.mpr small) large

end DecoderLayout

end Discv5.ENRDecode.ARM64
