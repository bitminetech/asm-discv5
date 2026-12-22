import ImportedProofs.Secp256k1Sign.WhoPayload
import ImportedProofs.Secp256k1Sign.WhoOutbound
import ImportedProofs.Discv5SendMessage.Retain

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

open SendMessage (encoderLoan)
open SendMessage.Layout (frame_stack header_region output_region)
variable {code : Address → Prop} {status : Address} {out : PacketEncode.Output}

structure Sealed (i : Input) (k : SessionKeys) (out : PacketEncode.Output) (m : Memory) : Prop where
  state : SessionState i k m (afterNonce i)
  nonceBytes : Bytes m i.layout.nonce.base (nonce i).toList
  packet : Outbound m i.layout out.wire

theorem PreparedPacket.finish (h : PreparedPacket i j pt k sig m)
    (v : i.layout.Valid i.send) (input : i.Valid) (w : waiting i = some j)
    (run : PacketEncode.Result (encoder i j) i.layout.frame (packet i j pt k sig)
      (encoderLoan i.layout code) m n status) :
    status = 0 ∧ SameBytes m n i.layout.actions ∧
      ∃ out, PacketEncode.reference (packet i j pt k sig) = .ok out ∧ Sealed i k out n := by
  obtain ⟨zero,out,ok,limit,wire⟩ := encoded input w run
  obtain ⟨_,_,_,_,_,_,sent⟩ := run.success zero
  have nonceData : Bytes n i.layout.nonce.base (nonce i).toList := by
    have value : Bytes n (i.layout.scratch.base + 1200 + 16#64) (nonce i).toList := sent.input.nonce
    rw [BitVec.add_assoc] at value
    exact value
  have room := v.room
  have keep : Changes (held i) m n (atOffset i.layout.scratch 1200 6880).Contains := by
    intro q seen off
    apply run.shared q
    refine .inl (.inr ⟨?_,?_⟩)
    · exact seen.elim (fun st => .inr (.inl st)) (fun sc => .inr (.inr (.inl sc)))
    rintro (st|head|body)
    · exact off_stack v (frame_stack v) seen st
    · exact off ⟨head.1,lt_of_lt_of_le head.2
        (Nat.add_le_add_left (by change 1064 ≤ 6880; decide) _)⟩
    · apply off
      have a := SendMessage.offset_nat (off := 1200) (n := 6880) v.scratch.1 (by omega) (by decide)
      have b := SendMessage.offset_nat (off := 6776) (n := 1304) v.scratch.1 (by omega) (by decide)
      change (atOffset i.layout.scratch 6776 1304).Contains q at body
      unfold Region.Contains at body ⊢
      have bytes : (atOffset i.layout.scratch 6776 1304).bytes = 1304 := rfl
      have total : (atOffset i.layout.scratch 1200 6880).bytes = 6880 := rfl
      omega
  have state := (h.state.scratch (off := 1200) (len := 6880) v (by decide) (by omega) (by decide) keep).1
  refine ⟨zero,⟨v.actions.1,?_⟩,out,ok,state,nonceData,limit,wire⟩
  intro q queue
  apply run.shared q
  refine .inl (.inr ⟨.inr (.inr (.inr queue)),?_⟩)
  rintro (stack|header|output)
  · exact v.stackActions q ⟨(frame_stack v).2 q stack,queue⟩
  · exact v.scratchActions q ⟨(header_region v).2.2 q header,queue⟩
  · exact v.scratchActions q ⟨(output_region v).2.1.2 q output,queue⟩

end Discv5.OnWhoareyou
