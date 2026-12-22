import ImportedProofs.Secp256k1Sign.WhoPlain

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

variable {i : Input} {j : Nat} {m n t : Memory} {pt : Vector UInt8 33}
    {k : SessionKeys} {sig : ByteArray} {x y : Address}

theorem selected_key (i : Input) (j : Nat) :
    (chosenSlot i).base + 72 = (encoder i j).key := by
  change i.layout.state + BitVec.ofNat 64 (200112 + 112*selected i) + 72 =
    i.layout.state + BitVec.ofNat 64 (200112 + 112*selected i + 72)
  simp only [BitVec.ofNat_add,BitVec.ofNat_eq_ofNat,BitVec.add_assoc]

theorem output_stores (i : Input) (m : Memory) :
    ((m.write64 (i.layout.scratch.base + 6792) 0).write64 (i.layout.scratch.base + 6776) 1304).write64
      (i.layout.scratch.base + 6784) 24 = initialise m i.layout.output.base 1304 := by
  change _ = ((m.write64 (i.layout.scratch.base + 6776 + 16) 0).write64
      (i.layout.scratch.base + 6776) 1304).write64 (i.layout.scratch.base + 6776 + 8) 24
  rw [BitVec.add_assoc,BitVec.add_assoc]
  rfl

structure PreparedPacket (i : Input) (j : Nat) (pt : Vector UInt8 33) (k : SessionKeys)
    (sig : ByteArray) (t : Memory) : Prop where
  state : SessionState i k t (afterNonce i)
  args : PacketEncode.Arguments t (encoder i j) (packet i j pt k sig)
  valid : (encoder i j).Valid (packet i j pt k sig)

theorem ForMessage.prepare (h : ForMessage i pt k sig m) (v : i.layout.Valid i.send)
    (input : i.Valid) (w : waiting i = some j) (msg : Plaintext i j n)
    (frame : Changes (held i) m n (messageWrites i))
    (same : ∀ p, held i p → t.read8 p = (initialise n i.layout.output.base 1304).read8 p) :
    PreparedPacket i j pt k sig t := by
  obtain ⟨state,args⟩ := h.arguments v input w msg frame same
  exact ⟨state,args,encoder_valid input v w⟩

end Discv5.OnWhoareyou
