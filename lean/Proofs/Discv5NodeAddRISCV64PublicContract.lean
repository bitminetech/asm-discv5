import Proofs.Discv5NodeAddRISCV64PublicInstall
import Proofs.Discv5NodeAddRISCV64TraceContract

namespace Discv5.NodeAdd.RISCV64

theorem completed_public_trace
    (fits : ∀ p s base enr, Entry p s base enr → FitsPlatform p s base)
    (count : ∀ p s base enr, Entry p s base enr → CountPlatform p s base) :
    CompletedTraceAgreement := by
  intro p q a b base left right ta tb ea eb entryA entryB same doneA doneB
  by_cases rejected : (EndpointResult p a).1 = 0
  · exact rejected_endpoint_public entryA entryB same rejected doneA doneB
  by_cases self : (tableView p a).localId = (decodedRecord p a left).id
  · exact rejected_self_public entryA entryB same rejected self doneA doneB
  obtain ⟨u,v,trace,runA,runB⟩ := search_route_public entryA entryB same rejected self
  have fitA := fits p a base left entryA
  have fitB := fits q b base right entryB
  cases selected : selectedSlot p a left with
  | none =>
    exact completed_absent_public entryA entryB same rejected fitA fitB
      (count p a base left entryA) (count q b base right entryB) runA runB selected doneA doneB
  | some i =>
    exact completed_known_slot_public entryA entryB same rejected fitA fitB runA runB selected doneA doneB

end Discv5.NodeAdd.RISCV64
