import Proofs.Discv5NodeAddX86_64BucketEntry
import Equal.Discv5BucketX86_64

namespace Discv5.NodeAdd.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 4096

theorem bucket_completed {g : Grants} {initial child final found : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events) :
    ∃ result trace,
      Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace ∧
      trace.length ≤ 60 ∧
      result.regs.rax = BitVec.ofNat 64 (Discv5.Bucket.reference
        (Discv5.Bucket.X86_64.localValue (bucketCallState initial found))
        (Discv5.Bucket.X86_64.candidateValue (bucketCallState initial found))) ∧
      result.rip = Discv5.Bucket.X86_64.continuation (bucketCallState initial found) ∧
      result.ms = none ∧ result.regs.rsp = (bucketCallState initial found).regs.rsp + 8#64 ∧
      (∀ event ∈ trace, Discv5.Bucket.X86_64.Granted (bucketAuthority g) (bucketCallState initial found) event) ∧
      (∀ p, ¬(Discv5.Bucket.X86_64.stack (bucketCallState initial found)).Contains p →
        result.mem.read p = (bucketCallState initial found).mem.read p) := by
  have childEntry := bucket_entry entry run equalDone done
  obtain ⟨result,trace,complete,bound,_,_⟩ := X86_64.discv5_bucket.equal.termination (bucketAuthority g) _ childEntry
  have value := X86_64.discv5_bucket.equal.reference (bucketAuthority g) _ _ _ childEntry complete
  have abi := X86_64.discv5_bucket.equal.abi (bucketAuthority g) _ _ _ childEntry complete
  have safety := X86_64.discv5_bucket.equal.memorySafety (bucketAuthority g) _ _ _ childEntry complete
  exact ⟨result,trace,complete,bound,value,abi.1,abi.2.1,abi.2.2.1,safety⟩


private theorem read_node_id_same (m n : Mem) (p : Address)
    (bytes : ∀ j < 32, m.read (p + BitVec.ofNat 64 j) = n.read (p + BitVec.ofNat 64 j)) :
    Discv5.LogDistance.X86_64.readNodeId m p = Discv5.LogDistance.X86_64.readNodeId n p := by
  have words (i : Nat) (fit : i < 4) :
      Discv5.LogDistance.X86_64.idWord m p i = Discv5.LogDistance.X86_64.idWord n p i := by
    unfold Discv5.LogDistance.X86_64.idWord
    apply congrArg (Value.bswap .q)
    apply Discv5.Bucket.X86_64.read_word_unchanged
    intro j small
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact bytes (8*i+j) (by omega)
  unfold Discv5.LogDistance.X86_64.readNodeId
  rw [words 0 (by decide), words 1 (by decide), words 2 (by decide), words 3 (by decide)]

theorem bucket_reference_original {g : Grants} {initial child final found : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events) :
    Discv5.Bucket.reference (Discv5.Bucket.X86_64.localValue (bucketCallState initial found))
      (Discv5.Bucket.X86_64.candidateValue (bucketCallState initial found)) =
      Discv5.Bucket.reference (view initial).localId (decodedRecord initial enr).id := by
  have region := bucket_regions entry run equalDone done
  unfold Discv5.Bucket.X86_64.localValue Discv5.Bucket.X86_64.candidateValue
  rw [region.2.2.1, region.2.2.2.1]
  change Discv5.Bucket.reference
      (Discv5.LogDistance.X86_64.readNodeId (bucketCallState initial found).mem (stateBase initial + 72#64))
      (Discv5.LogDistance.X86_64.readNodeId (bucketCallState initial found).mem (enrBase initial)) = _
  have localSame : Discv5.LogDistance.X86_64.readNodeId (bucketCallState initial found).mem (stateBase initial + 72#64) =
      Discv5.LogDistance.X86_64.readNodeId initial.mem (stateBase initial + 72#64) := by
    apply read_node_id_same
    intro j bound
    apply bucket_mem_outside entry run equalDone done
    intro hit
    have member : stateHeader initial ∈ readRegions initial := by simp [readRegions]
    have ne : stateHeader initial ≠ stack initial := by
      intro eq; have h := congrArg Region.size eq; change 2096 = 192 at h; omega
    apply entry.stackSeparate _ (List.mem_append_left _ member) ne _ hit
    rw [BitVec.add_assoc, show 72#64 = BitVec.ofNat 64 72 from rfl, ← BitVec.ofNat_add]
    exact Discv5.Bucket.X86_64.offset_in (entry.readValid _ member) (show 72+j < 2096 by omega)
  have candidateSame : Discv5.LogDistance.X86_64.readNodeId (bucketCallState initial found).mem (enrBase initial) =
      Discv5.LogDistance.X86_64.readNodeId initial.mem (enrBase initial) := by
    apply read_node_id_same
    intro j bound
    apply bucket_mem_outside entry run equalDone done
    intro hit
    have member : enrInput initial ∈ readRegions initial := by simp [readRegions]
    have ne : enrInput initial ≠ stack initial := by
      intro eq; have h := congrArg Region.size eq; change 128 = 192 at h; omega
    exact entry.stackSeparate _ (List.mem_append_left _ member) ne _ hit
      (Discv5.Bucket.X86_64.offset_in (entry.readValid _ member) (show j < 128 by omega))
  rw [localSame, candidateSame]
  rfl

end Discv5.NodeAdd.X86_64
