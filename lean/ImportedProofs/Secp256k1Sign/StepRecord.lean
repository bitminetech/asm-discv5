import ImportedProofs.Secp256k1Sign.StepBuffer
import ImportedProofs.Secp256k1Sign.RecordChangeEventFrame

namespace Discv5.Step

open RecordBuild.Change (window ReadByte)

set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {m : ReadByte} {a : Word} {b : Stream} {p n : Nat}

open RecordBuild.Change (Request EventData EntryFields EndpointFields field ipField)
open EthLibPacket.Networking.Discv5 (NodeId)
variable {load : Word → Word}

theorem EventBytes.field_bytes (h : EventBytes m a b p n) (i len : Nat) (fit : i+len ≤ n) :
    field m (a + BitVec.ofNat 64 i) len = fieldBytes b (p + i) len := by
  unfold field fieldBytes
  apply List.map_congr_left
  intro j member
  have bound := List.mem_range.mp member
  exact congrArg UInt8.ofBitVec (h.slice i j (by omega))

theorem EventBytes.ip (h : EventBytes m a b p n) (len : Nat) (fit : 32 + len ≤ n) :
    ipField m (a+16) len = bytes b (p+32) len := by
  apply Vector.ext
  intro j hj
  simp only [ipField,bytes,Vector.getElem_ofFn]
  rw [BitVec.add_assoc a 16]
  exact congrArg UInt8.ofBitVec (h.slice 32 j (by omega))

def request (b : Stream) (p kind : Nat) : Request :=
  if kind = 5 then .entry (entry b p)
  else
    let port := UInt16.ofNat (word b (p+16)).toNat
    if word b (p+24) = 4 then .ipv4 (bytes b (p+32) 4) port
    else .ipv6 (bytes b (p+32) 16) port

theorem entry_data (h : EventBytes m a b p n) (view : WordView m load a n)
    (tag : word b (p+8) = 5) (ok : body b p n 5 = true) :
    EventData m load a (request b p 5) ∧ (request b p 5).extent ≤ n := by
  obtain ⟨valid,unowned,extent⟩ := entry_valid ok
  have size : 48 ≤ n := by omega
  have kl : (entry b p).key.length = (word b (p+16)).toNat := by simp [entry,fieldBytes]
  have vl : (entry b p).value.length = (word b (p+40)).toNat := by simp [entry,fieldBytes]
  have small : (entry b p).key.length ≤ 16 := valid.2.1
  refine ⟨EventData.entry ((h.load view 8 (by omega) (by decide)).trans tag)
    ⟨valid,unowned⟩ ?_,extent⟩
  refine ⟨?_,?_,?_,?_⟩
  · exact (congrArg BitVec.toNat (h.load view 16 (by omega) (by decide))).trans kl.symm
  · exact (congrArg BitVec.toNat (h.load view 40 (by omega) (by decide))).trans vl.symm
  · rw [kl]
    exact h.field_bytes 24 _ (by omega)
  · rw [vl]
    exact h.field_bytes 48 _ (by omega)

theorem endpoint_data (h : EventBytes m a b p n) (view : WordView m load a n)
    (tag : word b (p+8) = 4) (ok : body b p n 4 = true) :
    EventData m load a (request b p 4) ∧ (request b p 4).extent ≤ n := by
  simp only [body,family,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  have port : load (a+16) = word b (p+16) := h.load view 16 (by omega) (by decide)
  have fam : load (a+16+8#64) = word b (p+24) := by
    rw [BitVec.add_assoc]
    exact h.load view 24 (by omega) (by decide)
  refine ⟨EventData.endpoint ((h.load view 8 (by omega) (by decide)).trans tag) ?_,?_⟩
  · rw [port,fam]
    simp only [request,show (4 : Nat) ≠ 5 by decide,if_false]
    split
    · rw [← h.ip 4 (by omega)]
      exact .ipv4 (by assumption) ok.2
    · rw [← h.ip 16 (by omega)]
      exact .ipv6 (ok.1.2.resolve_left (by assumption)) ok.2
  · simp only [request,show (4 : Nat) ≠ 5 by decide,if_false]
    split <;> exact ok.1.1

theorem dispatched_writes (node : NodeId) (b : Stream) (e : Event)
    (kind : e.kind = 4 ∨ e.kind = 5) :
    (dispatch node b e).bind Command.writes = some (request b e.start e.kind).writes := by
  rcases kind with four|five
  · simp only [dispatch,four,request,show (4 : Nat) ≠ 5 by decide,if_false]
    split <;> rfl
  · simp only [dispatch,five,request,if_true]
    rfl

end Discv5.Step
