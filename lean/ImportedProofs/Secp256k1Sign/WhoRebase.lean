import ImportedProofs.Secp256k1Sign.WhoPosted

namespace Discv5.OnWhoareyou

open Arm64 (Memory)
open Crypto.Baseline (Address Region)
open PacketEncode (Bytes SameBytes)
open SendMessage (Within Changes Generator offset_within offsets_apart)
open SendMessage.Layout (atOffset seed_regions cursor_inside slot_inside session_inside cursor_sessions)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open EthLibIdentity.Networking.Discv5 (SessionKeys)

set_option maxHeartbeats 2000000
set_option maxRecDepth 34000

variable {i : Input} {j : Fin 32} {m n t : Memory} {pt : Vector UInt8 33}
    {k : SessionKeys} {sig : ByteArray} {x y : Address}

open RequestDispatch (Core Node Protected record record_inside marker_same Space Patch)
open RequestsResend (Counts Round)
variable {out : PacketEncode.Output} {code : Address → Prop} {r : Memory}


/-- The encoder and the resend wrapper share an entry stack pointer.
The resend wrapper reserves its own frame before it calls send_message. -/
def resendSP (l : SendMessage.Layout) : Address :=
  l.childSP - BitVec.ofNat 64 (match l.isa with
    | .arm64 => 96 | .x86_64 => 64 | .riscv64 => 112)

def forResend (i : Input) : Input :=
  {i with layout := {i.layout with sp := resendSP i.layout}}

theorem rebase_core {send : SendMessage.Input} (h : Core m i.layout send) :
    Core m (forResend i).layout send :=
  ⟨h.udp,h.ptr,h.capacity,h.used,h.state,h.now,h.source,⟨h.random.seed,h.random.cursor⟩,
    h.slots,h.size,h.offset⟩

theorem Input.Valid.for_resend (h : i.Valid) : (forResend i).Valid :=
  ⟨rebase_core h.core, h.peer,h.record,h.message⟩

theorem Posted.rebase (h : Posted i j k out m n) (v : (forResend i).layout.Valid i.send) :
    Posted (forResend i) j k out m n := by
  have a := h.answer
  have d := h.valid
  refine ⟨⟨h.wire.limit,h.wire.output⟩,?_,h.unchanged,
    ⟨⟨a.id,a.endpoint,a.answered,a.other,a.seq⟩,a.challenge,a.deadline,a.fixed⟩,
    ⟨v.state,v.scratch,v.actions,v.room,v.scratchFits,d.queue,d.aligned,d.capacity,d.capacityFits,
      v.stateScratch,v.stateActions,v.scratchActions,v.stackState,v.stackScratch,v.stackActions,
      v.stackRoom,v.stackTop,v.stackAlign,d.message⟩,rebase_core h.core,h.node,h.counts⟩
  have queue := h.queue
  change QueueResult i.mem m (forResend i).layout i.send out.wire
  unfold QueueResult at queue ⊢
  cases e : enqueue i.send out.wire <;> rw [e] at queue <;> exact queue

theorem Posted.space (h : Posted i j k out m n) (g : Space i.layout i.send code) :
    Space i.layout (forwarded i k out) code :=
  ⟨g.offset,h.valid,g.top,g.frame,g.text⟩

end Discv5.OnWhoareyou
