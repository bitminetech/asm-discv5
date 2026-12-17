import ImportedProofs.Discv5NodesPack.Retain
import Proofs.Discv5RLPHeaderEthLib

namespace Discv5.NodesPack
open SendMessage
open Arm64 (Memory)
open Crypto.Baseline (Address Region)
open PacketEncode (SameBytes Bytes)
open Layout (atOffset)

set_option maxRecDepth 22000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {m n : Memory}

open NodesSend (Request response buffer)

def prepare (i : Input) (r : Request) : Input :=
  {i with plaintext := buffer (MsgFinish.body 4 (response r).payload)}

theorem prepared (i : Input) {r : Request} (v : NodesSend.Valid r) :
    Reply.Assembled (response r) (prepare i r) := by
  have idSize : r.idBytes.length ≤ 9 + r.id.length := (RLPBytes.reference_size r.id).2
  have totalSize : r.totalBytes.length ≤ 9 := RLPUInt.reference_bound _
  have headerSize : r.header.length ≤ 9 := RLPHeader.reference_bound _ _
  have small : (response r).payload.length ≤ 1035 := by
    rw [NodesSend.payload_size]
    have := v.idSize
    have := v.capacity
    omega
  constructor
  · refine ⟨by omega,?_⟩
    rw [MsgFinish.header,RLPHeader.ethlibReference_eq _ 192 (.inr rfl),MsgFinish.capacity]
    have := RLPHeader.reference_bound (BitVec.ofNat 64 (response r).payload.length) 192
    omega
  · change MsgFinish.nativeBytes (buffer _) = MsgFinish.body 4 _
    simp [MsgFinish.nativeBytes,buffer,Function.comp_def]

theorem ethlib (i : Input) {r : Request} (v : NodesSend.Valid r) :
    (NodesSend.message r).encode.map MsgFinish.nativeBytes =
      .ok (MsgFinish.nativeBytes (prepare i r).plaintext) :=
  NodesSend.exact_message v (prepared i v)

theorem valid_prepare (v : l.Valid i) (off : l.messageOffset = 24)
    {r : Request} (ok : NodesSend.Valid r) : l.Valid (prepare i r) := by
  exact {v with message := by rw [off]; exact (prepared i ok).wellFormed}

theorem before_prepare (d : Reply.Before m l i) (r : Request) : Reply.Before m l (prepare i r) :=
  ⟨d.udp,⟨d.queue.ptr,d.queue.capacity,d.queue.used,d.queue.endpoint⟩,d.state,d.now,d.peer,d.source,
    ⟨d.random.seed,d.random.cursor⟩,d.slots,d.counter,d.key,d.size,d.offset⟩

/-- Inputs in wire order. Each packet is constructed from the updated
    generator, queue and session table left by its predecessor. -/
def batch (i : Input) : List Request → List Input
  | [] => []
  | r::rs => prepare i r :: batch (after (prepare i r)) rs

theorem batch_size (i : Input) (gs : List Request) : (batch i gs).length = gs.length := by
  induction gs generalizing i with
  | nil => rfl
  | cons _ _ ih => simp [batch,ih]

theorem batch_ethlib {r : Request} (h : Ready r) (i : Input) :
    List.Forall₂ (fun (g : Request) (x : Input) =>
      (NodesSend.message g).encode.map MsgFinish.nativeBytes =
        .ok (MsgFinish.nativeBytes x.plaintext)) (reference r) (batch i (reference r)) := by
  have valid : ∀ g ∈ reference r, NodesSend.Valid g := fun g hg => ((plan h).valid g hg).1
  generalize reference r = gs at *
  induction gs generalizing i with
  | nil => exact .nil
  | cons g gs ih =>
    exact .cons (ethlib i (valid g (by simp))) (ih _ (fun t ht => valid t (List.mem_cons_of_mem _ ht)))

end Discv5.NodesPack
