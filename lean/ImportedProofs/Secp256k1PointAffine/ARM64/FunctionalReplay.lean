import ImportedProofs.Secp256k1PointAffine.ARM64.WrapperValues

namespace Discv5.Imported.Secp256k1PointAffine.ARM64

open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

def inputAffine (s : Arm64.State) : Nat × Nat :=
  affine (readLimbs s.mem (s.readReg64 .x1)).value
    (readLimbs s.mem (s.readReg64 .x1 + 32#64)).value
    (readLimbs s.mem (s.readReg64 .x1 + 64#64)).value

def outputAffine (s t : Arm64.State) : Nat × Nat :=
  ((readLimbs t.mem (s.readReg64 .x0)).value,
    (readLimbs t.mem (s.readReg64 .x0 + 32#64)).value)

attribute [local irreducible] runDecoded exitEntry

structure FunctionalStages {s : Arm64.State} (h : WrapperEntry s) where
  first : PrefixReplay h.prefix
  grants : SuffixGrants first.out
  exitGrants : ExitGrants (exitEntry first.out)
  output : outputAffine s (runDecoded exit (exitEntry first.out)) = inputAffine s

theorem WrapperEntry.functionalStages {s : Arm64.State} (h : WrapperEntry s) :
    Nonempty (FunctionalStages h) := by
  obtain ⟨first⟩ := prefix_replay h.prefix
  have geom := h.outputGeometry first.registers
  have access := h.productAccess first
  have entryReturn := h.afterExitGrants first
  have grants := access.suffixGrants geom entryReturn first.outcome.live
  have exitGrants := access.suffixExitGrants geom entryReturn
  have values := h.suffixValues first
  have outcome := suffix_equals_affine first.out geom grants exitGrants _ _ _
    values.x values.y h.xReduced h.yReduced values.inverse values.modulus values.one
  have outX : CoordinateSlot.outputX.address first.out = s.readReg64 .x0 := first.registers.xy
  have outY : CoordinateSlot.outputY.address first.out = s.readReg64 .x0 + 32#64 := by
    unfold CoordinateSlot.address
    rw [first.registers.xy]
  dsimp only at outcome
  rw [outX, outY] at outcome
  exact ⟨⟨first, grants, exitGrants, outcome⟩⟩

theorem WrapperEntry.functionalReplay {s : Arm64.State} (h : WrapperEntry s) :
    ∃ (events : List InstructionObservation) (done : Arm64.State),
      LinkedExecution (images s.pc) s events done ∧ outputAffine s done = inputAffine s := by
  obtain ⟨stages⟩ := h.functionalStages
  exact ⟨_, _, whole_replay stages.first stages.grants, stages.output⟩

end Discv5.Imported.Secp256k1PointAffine.ARM64
