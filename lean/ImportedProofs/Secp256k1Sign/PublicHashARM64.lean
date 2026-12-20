import ImportedProofs.Secp256k1Sign.PublicPayloadARM64

namespace Discv5.IDSign.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.IDVerify.ARM64 (FetchedTrace)

/-- Translate the checked hash trace to observations of the caller's physical
fetch relation. Hash's copy child has a fixed stack and return address. -/
def hashObservations (s : State) (seen : Discv5.Hash.ARM64.CallTrace) : List InstructionObservation :=
  seen.entered ++ CopyObservation.physical (Discv5.Hash.ARM64.stackInputAddress s)
    (s.pc + 76#64) seen.copied ++ seen.dispatched ++ seen.digest ++ seen.returned

set_option maxHeartbeats 2200000 in
theorem hashPhysical {layout : LinkLayout} {base : BitVec 64} {s t : State}
    {seen : Discv5.Hash.ARM64.CallTrace}
    (entry : Discv5.Hash.ARM64.Entry (hashAddress base) (copyAddress base)
      (hashShaAddress layout base) (hashKeccakAddress layout base) (hashCalls layout) s)
    (done : Discv5.Hash.ARM64.Completed (hashAddress base) (copyAddress base)
      (hashShaAddress layout base) (hashKeccakAddress layout base) (hashCalls layout) s t seen) :
    FetchedTrace (program base layout) s (hashObservations s seen) t := by
  obtain ⟨copied, digest, entered, copyRun, dispatched, hashed, returned⟩ := done.observed
  have serial := done.result entry
  have admitted := Discv5.Hash.ARM64.copy_entry entry.raw
  have started := entered.fetchedPath admitted.cursor.live.running
  have returnPath := returned.fetchedPath serial.result.running
  have hashPath := hashed.fetchedPath returnPath.live
  have dispatch := dispatched.fetchedPath hashPath.live
  have allowed := (_root_.ARM64.discv5_copy.equal.effects _ _ _ admitted copyRun).2
  have native := CopyObservation.replay (base := base) (layout := layout) copyRun.1 allowed
  have back := (_root_.ARM64.discv5_copy.equal.abi _ _ _ admitted copyRun).1
  have stack : (Discv5.Hash.ARM64.copyState s (copyAddress base)).sp =
      Discv5.Hash.ARM64.stackInputAddress s := rfl
  have ret : copied.pc = s.pc + 76#64 := by
    rw [back]
    change s.pc + 72#64 + 4#64 = s.pc + 76#64
    rw [BitVec.add_assoc]
    rfl
  rw [stack, ret] at native
  simpa only [hashObservations, List.append_assoc] using
    ((((hash_fetched_trace started).append native).append (hash_fetched_trace dispatch)).append
    (hash_fetched_trace hashPath)).append (hash_fetched_trace returnPath)

theorem hashPublic {layout : LinkLayout} {base : BitVec 64} {a b outA outB : State}
    {traceA traceB : Discv5.Hash.ARM64.CallTrace}
    (atA : a.pc = hashAddress base) (atB : b.pc = hashAddress base)
    (entryA : Discv5.Hash.ARM64.Entry (hashAddress base) (copyAddress base)
      (hashShaAddress layout base) (hashKeccakAddress layout base) (hashCalls layout) a)
    (entryB : Discv5.Hash.ARM64.Entry (hashAddress base) (copyAddress base)
      (hashShaAddress layout base) (hashKeccakAddress layout base) (hashCalls layout) b)
    (runA : Discv5.Hash.ARM64.Completed (hashAddress base) (copyAddress base)
      (hashShaAddress layout base) (hashKeccakAddress layout base) (hashCalls layout) a outA traceA)
    (runB : Discv5.Hash.ARM64.Completed (hashAddress base) (copyAddress base)
      (hashShaAddress layout base) (hashKeccakAddress layout base) (hashCalls layout) b outB traceB)
    (same : Discv5.Hash.ARM64.PublicEq a b) :
    hashObservations a traceA = hashObservations b traceB := by
  have equal := Discv5.Hash.ARM64.trace_public entryA entryB same (runA.result entryA) (runB.result entryB)
  simp only [hashObservations, equal, atA, atB, Discv5.Hash.ARM64.stackInputAddress, same.stack]

end Discv5.IDSign.ARM64
