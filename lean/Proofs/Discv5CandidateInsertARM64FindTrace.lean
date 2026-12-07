import Proofs.Discv5CandidateInsertARM64Duplicate
import Proofs.Discv5CandidateFindARM64Public

namespace Discv5.CandidateInsert.ARM64

open Arm64 Discv5.Baseline
open Discv5.Model.NodeCount.ARM64 (write_other write_same)
open Discv5.Bucket.ARM64 (offset_in savedBytes saved_length)

def findPublicState (s : State) : State :=
  ((((s.writeReg64 .x0 (lookup s)).writeReg64 .x1 (node s)).writeReg64 .sp (frame s).base).writeReg64
    .lr (sitePC s.pc 19)).setPC (findAddress s.pc)

def canonicalFindTrace (initial : State) : List Access :=
  event initial.pc 18 :: Discv5.CandidateFind.ARM64.wholeTrace (findPublicState initial)

private theorem find_count_at_entry {initial s : State} (entry : Entry initial) (ready : FindReady initial s) :
    Discv5.CandidateFind.ARM64.count (findEnter initial s) = count initial := by
  have address : Discv5.CandidateFind.ARM64.lookup (findEnter initial s) = lookup initial :=
    (write_other s 30 0 _ _ (by decide)).trans ready.left
  unfold Discv5.CandidateFind.ARM64.count Discv5.CandidateFind.ARM64.countAddress
  rw [address]
  have memory : (findEnter initial s).mem = spilled initial := ready.memory
  rw [memory]
  change ((spilled initial).read64 (countAddress initial)).toNat = _
  rw [after_spills_count entry]
  rfl

theorem find_trace_fixed {initial s : State} (entry : Entry initial) (ready : FindReady initial s) :
    findTrace initial s = canonicalFindTrace initial := by
  let entered := findEnter initial s
  have lookupArg : Discv5.CandidateFind.ARM64.lookup entered = lookup initial :=
    (write_other s 30 0 _ _ (by decide)).trans ready.left
  have needleArg : Discv5.CandidateFind.ARM64.needle entered = node initial :=
    (write_other s 30 1 _ _ (by decide)).trans ready.right
  have link : Discv5.CandidateFind.ARM64.returnPC entered = sitePC initial.pc 19 := write_same s 30 _ _ (by decide)
  have memory : entered.mem = spilled initial := ready.memory
  have countArg := find_count_at_entry entry ready
  have byte (a : Address) (outside : ¬(stack initial).Contains a) : entered.mem.read8 a = initial.mem.read8 a := by
    unfold Memory.read8
    have cells : (spilled initial).cells a = initial.mem.cells a :=
      frame_write_outside entry (saved := savedBytes initial 6) (by rw [saved_length]; decide) outside
    rw [memory, cells]
  have inputs : Discv5.CandidateFind.ARM64.PublicEq entered (findPublicState initial) := by
    refine ⟨rfl, ready.stack, link, lookupArg, needleArg, countArg, ?_, ?_⟩
    · intro i width
      unfold Discv5.CandidateFind.ARM64.request
      change entered.mem.read8 (Discv5.CandidateFind.ARM64.needle entered + BitVec.ofNat 64 i) =
        initial.mem.read8 (node initial + BitVec.ofNat 64 i)
      rw [needleArg]
      apply byte
      apply (entry.writableSeparate (nodeLoan initial) (by simp)).1
      exact offset_in entry.nodeValid (by change i < 104; omega)
    · intro i iActive j width
      unfold Discv5.CandidateFind.ARM64.slotData
      change entered.mem.read8 (Discv5.Reference.CandidateFind.slotAddress
        (Discv5.CandidateFind.ARM64.lookup entered) i + BitVec.ofNat 64 j) =
        initial.mem.read8 (slot initial i + BitVec.ofNat 64 j)
      rw [lookupArg]
      apply byte
      apply entry.stackLookup
      change Discv5.CandidateFind.ARM64.count (findEnter initial s) = count initial at countArg
      rw [countArg] at iActive
      exact slot_in_lookup entry (Nat.lt_of_lt_of_le iActive entry.countLimit) (by omega)
  exact congrArg (List.cons (event initial.pc 18)) (Discv5.CandidateFind.ARM64.trace_public inputs)

theorem find_trace_public {a b : State} (pub : SamePublic a b) : canonicalFindTrace a = canonicalFindTrace b := by
  have frame : (frame a).base = (frame b).base := by unfold frame; rw [pub.sp]
  have link : sitePC a.pc 19 = sitePC b.pc 19 := by rw [pub.pc]
  have pc : (findPublicState a).pc = (findPublicState b).pc := by change findAddress a.pc = findAddress b.pc; rw [pub.pc]
  have inputs : Discv5.CandidateFind.ARM64.PublicEq (findPublicState a) (findPublicState b) := by
    refine ⟨pc, frame, link, pub.lookupAddress, pub.nodeAddress, pub.candidateCount, ?_, ?_⟩
    · intro i hi
      exact byte_equal_of_identifiers pub.inputId i hi
    · intro i inside j hj
      change i < count a at inside
      exact byte_equal_of_identifiers (pub.candidateIds i inside) j hj
  unfold canonicalFindTrace
  rw [Discv5.CandidateFind.ARM64.trace_public inputs, pub.pc]

end Discv5.CandidateInsert.ARM64
