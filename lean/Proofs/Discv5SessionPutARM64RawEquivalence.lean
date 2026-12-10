import Proofs.Discv5SessionPutARM64RawPublic
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline Discv5.SessionFind Discv5.SessionFind.ARM64

theorem RawFindPublicEq.symm {s t : State} (h : RawFindPublicEq s t) : RawFindPublicEq t s := by
  refine ⟨h.pc.symm,h.stack.symm,h.link.symm,h.contextAddress.symm,h.identifierAddress.symm,h.endpointAddress.symm,
    h.tableAddress.symm,?_,?_,?_,?_,?_⟩
  · intro i hi; exact (h.request i hi).symm
  · intro i hi; exact (h.endpoint i hi).symm
  · intro i hi; exact (h.markers i hi).symm
  · intro j hj active i hi
    have live : (slotData s j).marker ≠ 0#64 := by rw [h.markers j hj]; exact active
    exact (h.identifier j hj live i hi).symm
  · intro j hj active i hi
    have live : (slotData s j).marker ≠ 0#64 := by rw [h.markers j hj]; exact active
    exact (h.recordEndpoint j hj live i hi).symm

theorem RawFindPublicEq.trans {s t u : State} (h : RawFindPublicEq s t) (k : RawFindPublicEq t u) :
    RawFindPublicEq s u := by
  refine ⟨h.pc.trans k.pc,h.stack.trans k.stack,h.link.trans k.link,h.contextAddress.trans k.contextAddress,
    h.identifierAddress.trans k.identifierAddress,h.endpointAddress.trans k.endpointAddress,h.tableAddress.trans k.tableAddress,?_,?_,?_,?_,?_⟩
  · intro i hi; exact (h.request i hi).trans (k.request i hi)
  · intro i hi; exact (h.endpoint i hi).trans (k.endpoint i hi)
  · intro i hi; exact (h.markers i hi).trans (k.markers i hi)
  · intro j hj active i hi
    have live : (slotData t j).marker ≠ 0#64 := by rw [← h.markers j hj]; exact active
    exact (h.identifier j hj active i hi).trans (k.identifier j hj live i hi)
  · intro j hj active i hi
    have live : (slotData t j).marker ≠ 0#64 := by rw [← h.markers j hj]; exact active
    exact (h.recordEndpoint j hj active i hi).trans (k.recordEndpoint j hj live i hi)
end Discv5.SessionPut.ARM64
