import ImportedProofs.Secp256k1Sign.StepArguments
import Proofs.Discv5OnAddNodePayload
import Proofs.Discv5OnAddNodeGuard

namespace Discv5.Step

set_option maxRecDepth 34000
set_option maxHeartbeats 3000000

open RecordBuild.Change (ReadByte window)

variable {m : ReadByte} {load : Word → Word} {buf : OnDatagram.Buffers}
  {arg : Word} {size : Nat} {l : OnAddNode.Layout}

/-- Bind the handler's byte array to the current event, excluding alignment padding. -/
theorem Arguments.peer_data (h : Arguments m load buf arg size (.addNode l.wire))
    (event : buf.event = l.event.base) :
    arg = l.event.base ∧ 24 + l.wire.size ≤ size ∧
    load (l.event.base+16) = l.lengthWord ∧ OnAddNode.EventBytes l m := by
  cases h with
  | change _ _ _ impossible => cases impossible
  | peer ptr len fit data =>
    have addr := ptr.trans event
    rw [addr] at len data
    refine ⟨addr, fit, ?_, ?_⟩
    · rw [OnAddNode.Layout.lengthWord,← len,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    · unfold OnAddNode.EventBytes OnAddNode.observeBytes
      apply List.ext_getElem
      · simp only [List.length_map,List.length_range,Array.length_toList]
        rfl
      · intro j hj _
        have lt : j < l.wire.size := by simpa only [List.length_map,List.length_range] using hj
        rw [List.getElem_map,List.getElem_range,List.getElem_map,Array.getElem_toList]
        exact data j lt

end Discv5.Step
