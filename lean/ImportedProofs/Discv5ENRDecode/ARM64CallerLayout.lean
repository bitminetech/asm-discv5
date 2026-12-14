import ImportedProofs.Discv5ENRDecode.ARM64AuthenticationFrames

namespace Discv5.ENRDecode.ARM64

open Arm64 Image
open Crypto.Baseline (Region)
open Discv5.Zero.ARM64 (Within)

structure CallerLayout (encoded scratch out stack : Region) : Prop where
  scratchValid : scratch.Valid
  stackValid : stack.Valid
  stackWidth : stack.bytes = 1968
  encodedScratch : encoded.Disjoint scratch
  encodedOutput : encoded.Disjoint out
  encodedStack : encoded.Disjoint stack
  scratchOutput : scratch.Disjoint out
  scratchStack : scratch.Disjoint stack
  outputStack : out.Disjoint stack

theorem CallerLayout.authenticationIsolation {encoded scratch table out stack : Region} {s : State}
    (layout : CallerLayout encoded scratch out stack)
    (scratchReg : s.readReg64 .x20 = scratch.base)
    (stackPointer : s.sp = stack.base + 1856#64)
    (tableAt : table.base = scratch.base + 480#64)
    (tableFits : 480 + table.bytes ≤ scratch.bytes) :
    AuthenticationIsolation encoded table out s := by
  have scratchWindow (a : BitVec 64) (inside : Within (s.readReg64 .x20) 480 a) : scratch.Contains a := by
    rw [scratchReg, ← BitVec.add_zero scratch.base] at inside
    exact sliceInRegion layout.scratchValid (off := 0) (by omega) inside
  have nestedWindow (a : BitVec 64) (inside : Within (s.sp - 1856#64) 1856 a) : stack.Contains a := by
    rw [stackPointer, BitVec.add_sub_cancel, ← BitVec.add_zero stack.base] at inside
    exact sliceInRegion layout.stackValid (off := 0) (by rw [layout.stackWidth]; decide) inside
  have savedWindow (a : BitVec 64) (inside : Within s.sp 112 a) : stack.Contains a := by
    rw [stackPointer] at inside
    exact sliceInRegion layout.stackValid (off := 1856) (by rw [layout.stackWidth]) inside
  have tableWindow (a : BitVec 64) (inside : table.Contains a) : scratch.Contains a := by
    have extent := regionWithin inside
    rw [tableAt] at extent
    exact sliceInRegion layout.scratchValid (off := 480) tableFits extent
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro a (input | rows) below
    · exact layout.encodedStack a ⟨input, nestedWindow a below⟩
    · exact layout.scratchStack a ⟨tableWindow a rows, nestedWindow a below⟩
  · rintro a (input | rows) space
    · exact layout.encodedScratch a ⟨input, scratchWindow a space⟩
    · rw [scratchReg, ← BitVec.add_zero scratch.base] at space
      have extent := regionWithin rows
      rw [tableAt] at extent
      have valid := layout.scratchValid
      change scratch.base.toNat + scratch.bytes ≤ 2 ^ 64 at valid
      exact differentSlices (a := 0) (b := 480) (by decide)
        (by omega) space extent
  · rintro a (input | rows) output
    · exact layout.encodedOutput a ⟨input, output⟩
    · exact layout.scratchOutput a ⟨tableWindow a rows, output⟩
  · exact fun a output below => layout.outputStack a ⟨output, nestedWindow a below⟩
  · exact fun a output space => layout.scratchOutput a ⟨scratchWindow a space, output⟩
  · exact fun a space below => layout.scratchStack a ⟨scratchWindow a space, nestedWindow a below⟩
  · exact fun a saved space => layout.scratchStack a ⟨scratchWindow a space, savedWindow a saved⟩
  · exact fun a saved output => layout.outputStack a ⟨output, savedWindow a saved⟩


theorem CallerLayout.authenticationWrites_inRegions {encoded scratch out stack : Region} {s : State}
    (layout : CallerLayout encoded scratch out stack)
    (scratchReg : s.readReg64 .x20 = scratch.base) (outReg : s.readReg64 .x21 = out.base)
    (stackPointer : s.sp = stack.base + 1856#64)
    (scratchFit : 480 ≤ scratch.bytes) (outValid : out.Valid) (outFit : 136 ≤ out.bytes)
    {a : BitVec 64} (hit : AuthenticationWrites s a) :
    stack.Contains a ∨ scratch.Contains a ∨ out.Contains a := by
  rcases hit with below | space | node | count
  · rw [stackPointer, BitVec.add_sub_cancel, ← BitVec.add_zero stack.base] at below
    exact .inl (sliceInRegion layout.stackValid (off := 0) (by rw [layout.stackWidth]; decide) below)
  · rw [scratchReg, ← BitVec.add_zero scratch.base] at space
    exact .inr (.inl (sliceInRegion layout.scratchValid (off := 0) scratchFit space))
  · rw [outReg, ← BitVec.add_zero out.base] at node
    exact .inr (.inr (sliceInRegion outValid (off := 0) (Nat.le_trans (by decide) outFit) node))
  · rw [outReg] at count
    exact .inr (.inr (sliceInRegion outValid (off := 128) outFit count))

end Discv5.ENRDecode.ARM64
