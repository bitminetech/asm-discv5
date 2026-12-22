import ImportedProofs.Secp256k1Sign.WhoEncoder
import ImportedProofs.Discv5PacketEncode.Result

namespace Discv5.OnWhoareyou

open Arm64 (Memory)
open Crypto.Baseline (Address)
open Crypto.HMACSHA256 (EncodedByteList)
open RequestDispatch (wireAt)
open EthLibIdentity.Networking.Discv5 (SessionKeys)
open EthLibPacket.Networking.Discv5 (Authdata)
open PacketEncode (totalLength)

set_option maxRecDepth 38000
set_option maxHeartbeats 2800000
attribute [local irreducible] PacketEncode.reference PacketEncode.resultBytes PacketEncode.clear

variable {i : Input} {j : Nat} {pub : Vector UInt8 33} {k : SessionKeys}
  {sig : ByteArray} {m n : Memory} {status : Address} {f : PacketEncode.Frame}
  {text : Address → Prop}

def authentication (i : Input) (pub : Vector UInt8 33) (sig : ByteArray) : Authdata :=
  .handshake i.send.localId ⟨(Vector.ofFn (n := 64) fun b => sig[b.val]!).toArray⟩
    ⟨pub.toArray⟩ (attached i)

theorem payload_size (h : i.Valid) (active : waiting i = some j) :
    ((wireAt i.mem i.layout j).packet i.send).plaintext.size ≤ 47 := by
  let w := wireAt i.mem i.layout j
  have ok := h.message j (waiting_bound active)
  have small := w.size ok
  have bytes := (w.assembled ok i.send).bytes
  rw [← Reply.native_size,bytes,MsgFinish.body,List.length_append,List.length_cons,
    MsgFinish.header,RLPHeader.ethlibReference_eq _ 192 (.inr rfl)]
  have := RLPHeader.reference_bound (BitVec.ofNat 64 w.request.payload.length) 192
  omega

theorem packet_fits (h : i.Valid) (active : waiting i = some j) :
    totalLength (packet i j pub k sig) (authentication i pub sig) ≤ 533 := by
  change 39 + (131 + (attached i).size) +
    (((wireAt i.mem i.layout j).packet i.send).plaintext.size + 16) ≤ 533
  have := payload_size h active
  have := record_size h
  omega

theorem packet_ready (h : i.Valid) (active : waiting i = some j) :
    PacketEncode.prepare (packet i j pub k sig) = .ok (authentication i pub sig) := by
  have auth : PacketEncode.authdata (packet i j pub k sig) = .ok (authentication i pub sig) := header h
  have fit := packet_fits (pub := pub) (k := k) (sig := sig) h active
  have cap : (packet i j pub k sig).capacity = 1304 := rfl
  have limit : ¬1280 < totalLength (packet i j pub k sig) (authentication i pub sig) := by omega
  have room : ¬1304 < 24 + totalLength (packet i j pub k sig) (authentication i pub sig) := by omega
  simp [PacketEncode.prepare,auth,cap,limit,room,bind,Except.bind,pure,Except.pure]

theorem encoded (h : i.Valid) (active : waiting i = some j)
    (run : PacketEncode.Result (encoder i j) f (packet i j pub k sig) text m n status) :
    status = 0 ∧ ∃ out, PacketEncode.reference (packet i j pub k sig) = .ok out ∧
      out.wire.size ≤ 533 ∧ EncodedByteList n i.layout.output.base ⟨1304,24,out.wire⟩ := by
  have ready := packet_ready (pub := pub) (k := k) (sig := sig) h active
  obtain ⟨ok,len,_⟩ := PacketEncode.native_reference ready
  have zero := run.reference
  rw [PacketEncode.Layout.expected,if_neg (fun high =>
    (Nat.not_lt.mpr ((encoder_count (j := j) h).trans_le (record_size h))) high.2),ok] at zero
  obtain ⟨a,eq,_,_,_,_,output⟩ := run.success zero
  cases Except.ok.inj (eq.symm.trans ready)
  exact ⟨zero,_,ok,len.trans_le (packet_fits h active),output.wire⟩

end Discv5.OnWhoareyou
