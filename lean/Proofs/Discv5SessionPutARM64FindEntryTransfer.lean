import Requirements.Discv5SessionFindARM64
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline

set_option maxRecDepth 4096 in
theorem find_entry_transfer (original reached : State)
    (entry : Discv5.SessionFind.ARM64.Entry (reached.setMem original.mem))
    (caller : Discv5.SessionFind.ARM64.ImageLoaded reached.pc reached.mem)
    (callee : Discv5.Model.ByteEqual.ARM64.ImageLoaded (Discv5.SessionFind.ARM64.target reached.pc) reached.mem)
    (reads : ∀ a n, original.mem.canRead a n = true → reached.mem.canRead a n = true)
    (writes : ∀ a n, reached.mem.canWrite a n = original.mem.canWrite a n)
    (execs : ∀ a n, reached.mem.canExec a n = original.mem.canExec a n)
    (contextWord : reached.mem.read64 (Discv5.SessionFind.ARM64.context reached) = original.mem.read64 (Discv5.SessionFind.ARM64.context reached))
    (markerWords : ∀ i < Discv5.SessionFind.slotCount,
      reached.mem.read64 (Discv5.SessionFind.ARM64.slotAddress (Discv5.SessionFind.ARM64.table reached) i + 64#64) =
      original.mem.read64 (Discv5.SessionFind.ARM64.slotAddress (Discv5.SessionFind.ARM64.table reached) i + 64#64)) :
    Discv5.SessionFind.ARM64.Entry reached := by
  let proxy := reached.setMem original.mem
  have ctx : Discv5.SessionFind.ARM64.context proxy = Discv5.SessionFind.ARM64.context reached := rfl
  have table : Discv5.SessionFind.ARM64.table proxy = Discv5.SessionFind.ARM64.table reached := by
    change original.mem.read64 (Discv5.SessionFind.ARM64.context reached) + BitVec.ofNat 64 Discv5.SessionFind.sessionsOffset = reached.mem.read64 (Discv5.SessionFind.ARM64.context reached) + BitVec.ofNat 64 Discv5.SessionFind.sessionsOffset
    rw [contextWord]
  have occ (i : Nat) (hi : i < Discv5.SessionFind.slotCount) : Discv5.SessionFind.ARM64.occupied reached.mem (Discv5.SessionFind.ARM64.slotAddress (Discv5.SessionFind.ARM64.table reached) i) =
      Discv5.SessionFind.ARM64.occupied proxy.mem (Discv5.SessionFind.ARM64.slotAddress (Discv5.SessionFind.ARM64.table proxy) i) := by
    change (reached.mem.read64 (Discv5.SessionFind.ARM64.slotAddress (Discv5.SessionFind.ARM64.table reached) i + 64#64) != 0#64) = (original.mem.read64 (Discv5.SessionFind.ARM64.slotAddress (Discv5.SessionFind.ARM64.table proxy) i + 64#64) != 0#64)
    rw [table,markerWords i hi]
  refine ⟨?_,caller,callee,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact entry.running
  · exact entry.callerValid
  · exact entry.calleeValid
  · exact entry.calleeBelow
  · exact entry.separateCode
  · exact entry.stackLower
  · exact entry.stackAligned
  · intro i hi; apply reads; exact entry.stackRead i hi
  · simpa only [State.setMem,writes] using entry.stackWrite
  · exact entry.contextValid
  · exact entry.endpointValid
  · exact entry.needleValid
  · simpa only [State.setMem,ctx,contextWord] using entry.tableValid
  · rw [←table]; exact entry.tableNonzero
  · apply reads; exact entry.contextRead
  · intro i hi; apply reads; exact entry.needleRead i hi
  · intro i hi; apply reads; exact entry.endpointRead i hi
  · intro i hi; apply reads; rw [←table]; exact entry.markerRead i hi
  · intro i hi occupied j hj
    have old : Discv5.SessionFind.ARM64.occupied proxy.mem (Discv5.SessionFind.ARM64.slotAddress (Discv5.SessionFind.ARM64.table proxy) i) = true := (occ i hi).symm.trans occupied
    apply reads; rw [←table]; exact entry.identifierRead i hi old j hj
  · intro i hi occupied j hj
    have old : Discv5.SessionFind.ARM64.occupied proxy.mem (Discv5.SessionFind.ARM64.slotAddress (Discv5.SessionFind.ARM64.table proxy) i) = true := (occ i hi).symm.trans occupied
    apply reads; rw [←table]; exact entry.recordEndpointRead i hi old j hj
  · exact entry.stackCaller
  · exact entry.stackCallee
  · exact entry.stackContext
  · exact entry.stackNeedle
  · exact entry.stackEndpoint
  · change (⟨Discv5.SessionFind.ARM64.table reached, Discv5.SessionFind.slotCount * Discv5.SessionFind.slotSize⟩ : Region).Disjoint (Discv5.SessionFind.ARM64.stack reached)
    rw [←table]; exact entry.stackTable
  · exact entry.returnOutside
  · exact entry.returnAligned
  · simpa only [State.setMem,execs] using entry.returnExecutable
end Discv5.SessionPut.ARM64
