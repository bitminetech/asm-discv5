import ImportedProofs.Secp256k1PointAdd.ARM64.TraceFrame

namespace Discv5.Imported.Secp256k1PointAdd.ARM64

open Secp256k1PointDouble (Point FieldElement prime montgomeryPoint montgomeryDecode
  prime_positive prime_le_radix residue_reduced b3_reduced b3_decodes montgomery_residue Valid)

open Crypto.ARM64.Imported
open Crypto.AES128CTR.ARM64 (PublicRegisters)

structure SamePublic {base : Word} (a b : Invocation base) : Prop where
  stack : a.cpu.sp = b.cpu.sp
  destination : (destination a.cpu).base = (destination b.cpu).base
  source : ∀ input, (source a.cpu input).base = (source b.cpu input).base
  continuation : a.cpu.readReg64 .lr = b.cpu.readReg64 .lr

theorem SerialEffect.public_trace {base : Word} {a b : Invocation base} (publicInput : SamePublic a b)
    {left right : List InstructionObservation} {outA outB : Arm64.State}
    (runA : SerialEffect a left outA) (runB : SerialEffect b right outB) :
    left = right := by
  obtain ⟨bodyA, mathA, entryA, walkA, computedA, storedA, returnA, timelineA⟩ := runA.phases.decompose
  obtain ⟨bodyB, mathB, entryB, walkB, computedB, storedB, returnB, timelineB⟩ := runB.phases.decompose
  have before : PublicRegisters entryKnown a.cpu b.cpu := by
    refine ⟨a.pc.trans b.pc.symm, publicInput.stack, ?_⟩
    intro r member
    change r ∈ ([0, 1, 2, 30] : List (BitVec 5)) at member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · exact publicInput.destination
    · exact publicInput.source .first
    · exact publicInput.source .second
    · exact publicInput.continuation
  have start : a.cpu.pc = base + BitVec.ofNat 64 0 := by simpa only [BitVec.add_zero] using a.pc
  have entryTrace := (paired_wrapper entry_checked entry_public before start
    (a.loaded .wrapper) (b.loaded .wrapper) entryA.body.live entryB.body.live
    (entryA.body.pcAt.trans entryB.body.pcAt.symm)).1
  have bodyTrace := paired_body publicInput.stack publicInput.destination walkA walkB
  have sameLocalStack : (stack a.cpu).base = (stack b.cpu).base :=
    congrArg (fun sp : Word => sp - 544#64) publicInput.stack
  have publishAgreement : PublicRegisters [19] bodyA bodyB := by
    refine ⟨computedA.pcAt.trans computedB.pcAt.symm,
      computedA.stackAt.trans (sameLocalStack.trans computedB.stackAt.symm), ?_⟩
    intro r member
    rw [List.mem_singleton.mp member]
    exact computedA.destinationAt.trans (publicInput.destination.trans computedB.destinationAt.symm)
  have publishedTrace := (paired_wrapper publications_checked publications_public publishAgreement
    computedA.pcAt (computedA.loaded .wrapper) (computedB.loaded .wrapper)
    storedA.live storedB.live (storedA.pcAt.trans storedB.pcAt.symm)).1
  have endAgreement : PublicRegisters [] (runDecoded publications bodyA) (runDecoded publications bodyB) :=
    ⟨storedA.pcAt.trans storedB.pcAt.symm,
      storedA.sp.trans (sameLocalStack.trans storedB.sp.symm), by simp⟩
  have endPc := runA.returned.pc.trans (publicInput.continuation.trans runB.returned.pc.symm)
  have liveA := (congrArg Arm64.State.status returnA).symm.trans runA.returned.live
  have liveB := (congrArg Arm64.State.status returnB).symm.trans runB.returned.live
  have sameExit := (congrArg Arm64.State.pc returnA).symm.trans
    (endPc.trans (congrArg Arm64.State.pc returnB))
  have finalTrace := (paired_wrapper unwind_checked unwind_public endAgreement storedA.pcAt
    (storedA.loaded .wrapper) (storedB.loaded .wrapper) liveA liveB sameExit).1
  exact timelineA.trans ((congrArg₂ List.append
    (congrArg₂ List.append (congrArg₂ List.append entryTrace bodyTrace) publishedTrace) finalTrace).trans timelineB.symm)

end Discv5.Imported.Secp256k1PointAdd.ARM64
