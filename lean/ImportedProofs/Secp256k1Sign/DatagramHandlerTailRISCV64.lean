import ImportedProofs.Secp256k1Sign.DatagramReturnHostRISCV64
import ImportedProofs.Secp256k1Sign.DatagramMessageFrameRISCV64
import ImportedProofs.Secp256k1Sign.DatagramHandshakeFrameRISCV64

namespace Discv5

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open SendMessage (Layout)
open OnDatagram (through_calls)
open OnDatagram.RISCV64 (Entered ParentByte ParentFrame ReturnHost Tail frameSP SafeOperands rejoin)
open RecordChange.RISCV64 (projection)
open PacketEncode.RISCV64 (ramView)

set_option maxRecDepth 48000
set_option maxHeartbeats 4200000

variable {l : Layout} {code : Addr → Prop} {d : SendMessage.Input}
  {b : HandleMessage.Directory} {initial t : RegisterMachine} {s : CPU}
  {p : Bucket.RISCV64.Placement} {linked : Hash.RISCV64.LinkedImage}
  {layout : Reseed.RISCV64.TranslatedMemory} {ordinary : Addr → Prop}
  {r : OnDatagram.RISCV64.Runtime layout ordinary} {buf : OnDatagram.Buffers}
  {packet : OnDatagram.Input} {msg : OnDatagram.Delivery}

namespace OnMessagePacket.RISCV64

variable {c : Driver p linked l code d b initial} {i : Input} {es : List Event}

theorem DatagramCall.keep (h : DatagramCall c i es t) {q : Addr}
    (away : ∀ a more x, Reached c i (a :: more) x → CallerFree c i a x q) :
    (ramView p t).read8 q = (ramView p initial).read8 q := by
  refine through_calls h.audited ⟨[],[],rfl,.nil initial⟩ (raw_step (c := c) (i := i))
    (localOps := Event.localOps) h.safe.mapped.owned (fun z => (ramView p z).read8 q) ?_
  intro op more x event y here one _
  exact caller_byte one (away op more x here)

theorem DatagramCall.tail (h : DatagramCall c i es t)
    (site : Entered r.link r.initial.pc (frameSP r.initial) buf packet msg p initial)
    (f : ParentFrame r initial s) (host : ReturnHost r t)
    (mapping : ∀ q, ParentByte r q → layout.observed q → layout.backing q = p.physical q)
    (free : ∀ q, ParentByte r q → layout.observed q →
      ∀ a more x, Reached c i (a :: more) x → CallerFree c i a x q)
    (access : SafeOperands (rejoin msg.destination (projection layout t s)) .exit) :
    Tail host.runtime msg.destination t (projection layout t s) :=
  f.resume_handler site h.returned host mapping (fun q hit seen => h.keep (free q hit seen)) access

end OnMessagePacket.RISCV64

namespace OnHandshake.RISCV64

variable {c : Driver p linked l code d b initial} {i : Input} {es : List Event}

theorem DatagramCall.keep (h : DatagramCall c i es t) {q : Addr}
    (away : ∀ a more x, Prefix c i (a :: more) x → CallerFree c a x q) :
    (ramView p t).read8 q = (ramView p initial).read8 q := by
  refine through_calls h.audited ⟨[],[],rfl,.nil initial⟩ (raw_step (c := c) (i := i))
    (localOps := Event.localOps) h.safe.mapped.owned (fun z => (ramView p z).read8 q) ?_
  intro op more x event y here one _
  exact caller_byte one (away op more x here)

theorem DatagramCall.tail (h : DatagramCall c i es t)
    (site : Entered r.link r.initial.pc (frameSP r.initial) buf packet msg p initial)
    (f : ParentFrame r initial s) (host : ReturnHost r t)
    (mapping : ∀ q, ParentByte r q → layout.observed q → layout.backing q = p.physical q)
    (free : ∀ q, ParentByte r q → layout.observed q →
      ∀ a more x, Prefix c i (a :: more) x → CallerFree c a x q)
    (access : SafeOperands (rejoin msg.destination (projection layout t s)) .exit) :
    Tail host.runtime msg.destination t (projection layout t s) :=
  f.resume_handler site h.returned host mapping (fun q hit seen => h.keep (free q hit seen)) access

end OnHandshake.RISCV64

end Discv5
