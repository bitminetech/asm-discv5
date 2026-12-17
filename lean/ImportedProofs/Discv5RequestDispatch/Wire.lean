import Proofs.Discv5RequestMessageEthLib
import ImportedProofs.Discv5Reply.Data

namespace Discv5.RequestDispatch
open SendMessage
open Arm64 (Memory)
open Discv5.Copy.ARM64 (readBytes)

set_option maxRecDepth 22000
set_option maxHeartbeats 1500000

/-- PING ignores the distance bytes. The other branch carries at most
    three 16-bit distances from a request slot, including zero. -/
structure Wire where
  id : Word
  kind : BitVec 8
  sequence : Word
  distances : List (BitVec 16)

namespace Wire
open RequestMessage (messageType payload distanceBody)
variable (w : Wire)

def Valid := w.kind ≠ 1 → w.distances.length ≤ 3

def request : Reply.Request :=
  ⟨messageType w.kind,payload w.id w.kind w.sequence w.distances⟩

def packet (i : Input) : Input :=
  let body := MsgFinish.body w.request.kind w.request.payload
  {i with plaintext := ⟨(body.map UInt8.ofBitVec).toArray⟩}

theorem size (h : w.Valid) : w.request.payload.length ≤ 37 := by
  change (payload _ _ _ _).length ≤ 37
  unfold RequestMessage.payload
  split
  · simp only [List.length_append,List.length_cons,Vector.length_toList,List.length_map]
    rw [RLPUInt.ethlibReference_eq]
    have := RLPUInt.reference_bound w.sequence
    omega
  · rename_i other
    simp only [List.length_append,List.length_cons,Vector.length_toList,List.length_map]
    have := RequestMessage.distance_payload_bound w.distances
    have := h other
    omega

theorem encoded (h : w.Valid) :
    RequestMessage.reference w.id w.kind w.sequence w.distances =
      .ok (MsgFinish.reference w.request.kind w.request.payload) := by
  by_cases ping : w.kind = 1
  · have short := RequestMessage.typed_reference w.id w.kind w.sequence [] (by decide)
    simpa only [request,RequestMessage.reference,RequestMessage.message,RequestMessage.payload,if_pos ping] using short
  · exact RequestMessage.typed_reference _ _ _ _ (h ping)

theorem assembled (h : w.Valid) (i : Input) : Reply.Assembled w.request (w.packet i) := by
  have bound := w.size h
  constructor
  · refine ⟨by omega,?_⟩
    rw [MsgFinish.header,RLPHeader.ethlibReference_eq _ 192 (.inr rfl),MsgFinish.capacity]
    have := RLPHeader.reference_bound (BitVec.ofNat 64 w.request.payload.length) 192
    omega
  · simp [MsgFinish.nativeBytes,packet,Function.comp_def]

variable {l : Layout} {i : Input} {m n : Memory}

theorem valid_packet (h : w.Valid) (v : l.Valid i) (off : l.messageOffset = 24) :
    l.Valid (w.packet i) :=
  {v with message := by rw [off]; exact (w.assembled h i).wellFormed}

theorem ready (h : w.Valid) (v : l.Valid i) (off : l.messageOffset = 24)
    (before : Reply.Before m l i) (frame : Reply.Stable l m n)
    {bytes} (encoding : RequestMessage.reference w.id w.kind w.sequence w.distances = .ok bytes)
    (output : readBytes n l.plaintext.base bytes.length = bytes) :
    Inputs n l (w.packet i) ∧ n.read64 l.scratch.base = BitVec.ofNat 64 l.scratch.bytes ∧
    n.read64 (l.actions.base+8) = 24 := by
  have d : Reply.Before m l (w.packet i) :=
    ⟨before.udp,⟨before.queue.ptr,before.queue.capacity,before.queue.used,before.queue.endpoint⟩,
      before.state,before.now,before.peer,before.source,⟨before.random.seed,before.random.cursor⟩,
      before.slots,before.counter,before.key,before.size,before.offset⟩
  apply frame.ready (w.valid_packet h v off) d
  rw [off]
  have eq := Except.ok.inj (encoding.symm.trans (w.encoded h))
  exact Reply.descriptor (w.assembled h i) (output.trans eq)

end Wire
end Discv5.RequestDispatch
