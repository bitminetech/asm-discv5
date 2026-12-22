import ImportedProofs.Secp256k1Sign.StepDispatchData

namespace Discv5.Step

open EthLibPacket.Networking.Discv5 (NodeId)
open RecordBuild.Change (ReadByte window EventData Request)

set_option maxRecDepth 35000
set_option maxHeartbeats 4000000

/-- Bytes visible to each callee at the actual second argument. -/
inductive Arguments (m : ReadByte) (load : Word → Word) (buf : OnDatagram.Buffers)
    (arg : Word) (size : Nat) : Command → Prop where
  | packet {input} (ptr : arg = buf.event) (valid : OnDatagram.Input.Valid input)
      (data : OnDatagram.Encoded buf input m) : Arguments m load buf arg size (.datagram input)
  | peer {wire : ByteArray} (ptr : arg = buf.event) (length : (load (arg+16)).toNat = wire.size)
      (fit : 24 + wire.size ≤ size)
      (bytes : ∀ j (h : j < wire.size), window m (arg+24) j = wire[j].toBitVec) :
      Arguments m load buf arg size (.addNode wire)
  | query {target : Vector UInt8 32} (ptr : arg = buf.event+16) (fit : 48 ≤ size)
      (bytes : ∀ j : Fin 32, window m arg j.val = target[j].toBitVec) :
      Arguments m load buf arg size (.lookup target)
  | change {c : Command} {request : Request} (ptr : arg = buf.event)
      (data : EventData m load arg request) (fit : request.extent ≤ size)
      (writes : c.writes = some request.writes) : Arguments m load buf arg size c

variable {m : ReadByte} {load : Word → Word} {buf : OnDatagram.Buffers}
  {arg stop next pc base : Word} {b : Stream} {p n : Nat} {node : NodeId}
  {site : Edge → Nat} {loop : Nat} {e : Event} {es : List Event} {c : Command}

theorem Arguments.change_edge {r : Request} (h : c.writes = some r.writes) :
    commandEdge c = .change := by
  cases c <;> first | rfl | contradiction

theorem DispatchData.call (h : DispatchData m node b p n e es buf.event stop next pc arg base site loop)
    (selected : dispatch node b e = some c) (view : WordView m load buf.event n)
    (id : e.kind = 1 → ∀ k : Fin 32, window m (buf.state+72) k.val = node[k].toBitVec) :
    pc = base + BitVec.ofNat 64 (site (commandEdge c)) ∧ Arguments m load buf arg e.size c := by
  refine ⟨by rw [h.target,selected];rfl,?_⟩
  have a := h.argument
  by_cases packet : e.kind = 1
  · rw [dispatch,packet] at selected
    cases selected
    obtain ⟨ok,data⟩ := h.current.incoming packet (id packet)
    exact .packet (by simpa [packet] using a) ok data
  by_cases peer : e.kind = 2
  · rw [dispatch,peer] at selected
    cases selected
    obtain ⟨len,fit,data⟩ := h.current.add_node peer view
    rw [a,if_neg (by omega)]
    exact .peer rfl len fit data
  by_cases query : e.kind = 3
  · rw [dispatch,query] at selected
    cases selected
    obtain ⟨fit,data⟩ := h.current.lookup query
    rw [a,if_pos query]
    exact .query rfl fit data
  have record : e.kind = 4 ∨ e.kind = 5 := by
    unfold dispatch at selected
    split at selected <;> first | contradiction | omega
  have writes := dispatched_writes node b e record
  rw [selected] at writes
  obtain ⟨data,fit⟩ := h.current.record view record
  rw [a,if_neg query]
  exact .change rfl data fit writes

end Discv5.Step
