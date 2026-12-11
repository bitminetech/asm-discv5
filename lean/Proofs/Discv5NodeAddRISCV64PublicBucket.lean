import Proofs.Discv5NodeAddRISCV64BucketChecked
import Proofs.Discv5NodeAddRISCV64PublicReference
import Proofs.Discv5NodeAddRISCV64Slot

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine readNodeId idByte)
open Discv5.Bucket.RISCV64 (Placement view node_agrees)
open Discv5.RISCV64.LinkedFetch (offset_in_region)

theorem bucket_entered_ids {p : Placement} {s t : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr)
    (stackOnly : StackFrame p s t)
    (localArg : t.regs.get? .x10 = some (stateBase p s))
    (remoteArg : t.regs.get? .x11 = some (enrBase s)) :
    Discv5.Bucket.RISCV64.recordedLocal p t = (tableView p s).localId ∧
      Discv5.Bucket.RISCV64.recordedCandidate p t = (decodedRecord p s enr).id := by
  constructor
  · unfold Discv5.Bucket.RISCV64.recordedLocal Discv5.Bucket.RISCV64.localId
      Discv5.LogDistance.RISCV64.pointer
    rw [localArg]
    apply node_agrees
    intro i fit
    unfold idByte
    have address : stateBase p s + 72#64 + BitVec.ofNat 64 i =
        (stateHeader p s).base + BitVec.ofNat 64 (72 + i) := by
      rw [BitVec.add_assoc, BitVec.ofNat_add]
      rfl
    change (view p t).byteAt (stateBase p s + 72#64 + BitVec.ofNat 64 i) =
      (view p s).byteAt (stateBase p s + 72#64 + BitVec.ofNat 64 i)
    rw [address]
    have inside := offset_in_region (entry.readValid (stateHeader p s) (by simp [readRegions]))
      (show 72 + i < 2096 by omega)
    exact stackOnly.byte entry ⟨stateHeader p s,by simp [readRegions],inside⟩
      (fun own => entry.stackApart (stateHeader p s) (by simp) _ own inside)
  · unfold Discv5.Bucket.RISCV64.recordedCandidate Discv5.Bucket.RISCV64.candidateId
      Discv5.LogDistance.RISCV64.rightPointer
    rw [remoteArg]
    exact node_agrees (fun _ fit => stackOnly.enrByte entry (by omega))

theorem bucket_public {p q : Placement} {a b u v ta tb : Machine} {base : Address}
    {left right : EthLib.Networking.Enr.Enr}
    (entryA : Entry p a base left) (entryB : Entry q b base right)
    (same : PublicEq p q a b left right)
    (loanA : StackFrame p a u) (loanB : StackFrame q b v)
    (stateA : u.regs.get? .x10 = some (stateBase p a)) (stateB : v.regs.get? .x10 = some (stateBase q b))
    (enrA : u.regs.get? .x11 = some (enrBase a)) (enrB : v.regs.get? .x11 = some (enrBase b))
    (spA : u.regs.get? .x2 = some (localStack a).base)
    (spB : v.regs.get? .x2 = some (localStack b).base)
    (link : u.regs.get? .x1 = v.regs.get? .x1)
    (childA : Discv5.Bucket.RISCV64.Entry p u (childPC base .bucket))
    (childB : Discv5.Bucket.RISCV64.Entry q v (childPC base .bucket))
    {ea eb : Discv5.Bucket.RISCV64.Transcript}
    (runA : Discv5.Bucket.RISCV64.Completed (childPC base .bucket) u ta ea)
    (runB : Discv5.Bucket.RISCV64.Completed (childPC base .bucket) v tb eb) : ea = eb := by
  obtain ⟨localA,candidateA⟩ := bucket_entered_ids entryA loanA stateA enrA
  obtain ⟨localB,candidateB⟩ := bucket_entered_ids entryB loanB stateB enrB
  have leftID := localA.trans (same.localId.trans localB.symm)
  have rightID := candidateA.trans (same.nodeId.trans candidateB.symm)
  have pub : Discv5.Bucket.RISCV64.SamePublic p q u v := by
    refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
    · simp [Discv5.Bucket.RISCV64.localId,Discv5.LogDistance.RISCV64.pointer,stateA,stateB,same.stateAddress]
    · simp [Discv5.Bucket.RISCV64.candidateId,Discv5.LogDistance.RISCV64.rightPointer,enrA,enrB,same.enrAddress]
    · simp [Discv5.Bucket.RISCV64.stackPointer,spA,spB,localStack, same.sp]
    · simp [Discv5.LogDistance.RISCV64.link,link]
    · intro i fit
      refine ⟨?_,?_⟩
      · unfold Discv5.Bucket.RISCV64.recordedLocal at leftID
        exact (node_id_byte _ _ fit).symm.trans
          ((congrArg (fun id => idBytes id i) leftID).trans (node_id_byte _ _ fit))
      · unfold Discv5.Bucket.RISCV64.recordedCandidate at rightID
        exact (node_id_byte _ _ fit).symm.trans
          ((congrArg (fun id => idBytes id i) rightID).trans (node_id_byte _ _ fit))
  exact RISCV64.discv5_bucket.equal.publicTrace p q u v (childPC base .bucket) ta tb ea eb childA childB pub runA runB

end Discv5.NodeAdd.RISCV64
