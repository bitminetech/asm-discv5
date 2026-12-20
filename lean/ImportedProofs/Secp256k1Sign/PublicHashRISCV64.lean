import ImportedProofs.Secp256k1Sign.PublicCopiesRISCV64
import ImportedProofs.Discv5HashRISCV64.Public

namespace Discv5.IDSign.RISCV64

open LeanRV64D
open Discv5.IDVerify.RISCV64 (hashLayout hashCallView scopedHashSchedule peerWindow)
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory PeerWrite)
open Discv5.Hash.RISCV64 (SameHashPublic HashNativeRun HashSchedule hash_observations_public sha_public)

theorem hash_native_public_sha {layoutA layoutB : TranslatedMemory} {ordinaryA ordinaryB : Addr → Prop}
    {linked : Discv5.Hash.RISCV64.LinkedImage} {s t : CPU}
    {scheduleA : HashSchedule layoutA ordinaryA linked s} {scheduleB : HashSchedule layoutB ordinaryB linked t}
    {entryA entryB finalA finalB : RegisterMachine} {a b : List Access}
    (same : SameHashPublic s t) (sha : s.reg 13 = 0)
    (left : HashNativeRun layoutA ordinaryA linked s scheduleA entryA a finalA)
    (right : HashNativeRun layoutB ordinaryB linked t scheduleB entryB b finalB) : a = b := by
  cases left with
  | performed _ digest ready _ =>
    cases right with
    | performed _ other readyB _ =>
      apply hash_observations_public same
      cases digest with
      | keccak _ selected => exact (selected sha).elim
      | sha _ entry _ _ =>
        cases other with
        | keccak _ selected => exact (selected (same.select.mp sha)).elim
        | sha _ otherEntry _ _ => exact sha_public same ready readyB entry otherEntry

theorem PublicInput.hash {linked : LinkLayout} {s t a b c d e f before after : CPU}
    (same : PublicInput s t) (left : CopySequence s a b c before) (right : CopySequence t d e f after)
    (pcA : before.pc = linkedAddress linked + 0x50#64)
    (pcB : after.pc = linkedAddress linked + 0x50#64)
    (layoutA layoutB : TranslatedMemory) :
    let childA := hashEntry linked (Edge.digest.prepare before)
    let childB := hashEntry linked (Edge.digest.prepare after)
    SameHashPublic (hashCallView layoutA childA childA) (hashCallView layoutB childB childB) := by
  have frame : frameSP s = frameSP t := by simp only [frameSP, same.stack]
  have argsA := hash_arguments_from_copies left linked
  have argsB := hash_arguments_from_copies right linked
  have preparedA : (Edge.digest.prepare before).pc = linkedAddress linked + 0x5a#64 :=
    (Edge.digest.prepared_pc linked (linkedAddress linked) before pcA).trans (by cases linked <;> rfl)
  have preparedB : (Edge.digest.prepare after).pc = linkedAddress linked + 0x5a#64 :=
    (Edge.digest.prepared_pc linked (linkedAddress linked) after pcB).trans (by cases linked <;> rfl)
  refine ⟨argsA.1.trans ((congrArg (· + 112#64) frame).trans argsB.1.symm),
    argsA.2.1.trans argsB.2.1.symm,
    argsA.2.2.1.trans ((congrArg (· + 272#64) frame).trans argsB.2.2.1.symm),
    ⟨fun _ => argsB.2.2.2.1, fun _ => argsA.2.2.2.1⟩,
    (hash_child_stack (linked := linked) left).trans (frame.trans (hash_child_stack (linked := linked) right).symm),
    (hash_link linked _ preparedA).2.trans (hash_link linked _ preparedB).2.symm⟩

theorem HashReports.public {layoutA layoutB : TranslatedMemory} {ordinaryA ordinaryB : Addr → Prop}
    {linked : LinkLayout} {enteredA beforeNativeA hashedNativeA enteredB beforeNativeB hashedNativeB : RegisterMachine}
    {initialA a hashedA initialB b hashedB : CPU}
    {envA : Nat → Option (PeerWrite layoutA ordinaryA)} {envB : Nat → Option (PeerWrite layoutB ordinaryB)}
    {tickA tickB : Nat}
    {runA : let child := hashEntry linked (Edge.digest.prepare a)
      HashStage layoutA ordinaryA linked enteredA beforeNativeA hashedNativeA initialA a hashedA
        (peerWindow envA (digestArgumentsTick linked tickA) (Edge.digest.arguments linked).length)
        (envA (digestArgumentsTick linked tickA + (Edge.digest.arguments linked).length))
        (scopedHashSchedule (hashImage linked) child envA (hashBodyTick linked tickA))}
    {runB : let child := hashEntry linked (Edge.digest.prepare b)
      HashStage layoutB ordinaryB linked enteredB beforeNativeB hashedNativeB initialB b hashedB
        (peerWindow envB (digestArgumentsTick linked tickB) (Edge.digest.arguments linked).length)
        (envB (digestArgumentsTick linked tickB + (Edge.digest.arguments linked).length))
        (scopedHashSchedule (hashImage linked) child envB (hashBodyTick linked tickB))}
    {traceA traceB : List Access}
    (left : HashReports runA traceA) (right : HashReports runB traceB) (pc : a.pc = b.pc)
    (same : let childA := hashEntry linked (Edge.digest.prepare a)
      let childB := hashEntry linked (Edge.digest.prepare b)
      SameHashPublic (hashCallView layoutA childA childA) (hashCallView layoutB childB childB))
    (sha : (hashEntry linked (Edge.digest.prepare a)).reg 13 = 0) : traceA = traceB := by
  obtain ⟨_, _, _, _, _, childA, seenA, _⟩ := left
  obtain ⟨_, _, _, _, _, childB, seenB, _⟩ := right
  rw [seenA, seenB, argument_observations .digest linked a b pc, hash_native_public_sha same sha childA childB]

end Discv5.IDSign.RISCV64
