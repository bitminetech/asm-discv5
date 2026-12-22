import ImportedProofs.Secp256k1Sign.WhoMessagePublic
import ImportedProofs.Secp256k1Sign.WhoPayload
import ImportedProofs.Secp256k1Sign.WhoLocalFrame

namespace Discv5.OnWhoareyou

open Arm64 (Memory)
open Crypto.Baseline (Address)
open SendMessage (Within offset_within)
open RequestDispatch (Wire wireAt)
open EthLibIdentity.Networking.Discv5 (SessionKeys)

set_option maxRecDepth 44000
set_option maxHeartbeats 2500000

variable {i k : Input} {j : Nat} {m : Memory} {q : Address}

theorem output_frame (v : i.layout.Valid i.send) (off : ¬held i q) :
    (initialise m i.layout.output.base 1304).cells q = m.cells q := by
  have room := v.room
  have area : Within i.layout.output i.layout.scratch :=
    offset_within (off := 6776) (n := 1304) v.scratch.1 (by omega) (by decide)
  have inside := SendMessage.header_inside area.1 (by change 24 ≤ 1304; decide)
  exact descriptor_frame (fun x hit => .inr (area.2 x (inside x hit))) off 1304

theorem MessagePublic.payload (pub : MessagePublic i k j) :
    (wireAt i.mem i.layout j).request.payload.length =
    (wireAt k.mem k.layout j).request.payload.length := by
  by_cases ping : (wireAt i.mem i.layout j).kind = 1
  · simp only [Wire.request,RequestMessage.payload,← pub.kind,ping,if_true,List.length_append,
      List.length_cons,List.length_map,Vector.length_toList,pub.sequence]
  · simp only [Wire.request,RequestMessage.payload,← pub.kind,if_neg ping,List.length_append,
      List.length_cons,List.length_map,Vector.length_toList,pub.distances ping]

theorem MessagePublic.size (pub : MessagePublic i k j)
    (pt qt : Vector UInt8 33) (keys keys' : SessionKeys) (sig sig' : ByteArray) :
    (packet i j pt keys sig).message.size = (packet k j qt keys' sig').message.size := by
  simp only [packet,Wire.packet,ByteArray.size,List.size_toArray,List.length_map,MsgFinish.body,
    List.length_append,List.length_cons,pub.payload]

structure EncoderPublic (i k : Input) (j : Nat) : Prop where
  message : MessagePublic i k j
  cache : CachePublic i k
  layout : i.layout = k.layout
  age : older i = older k
  length : older i = true → recordSize i = recordSize k

theorem EncoderPublic.record (pub : EncoderPublic i k j) : (attached i).size = (attached k).size := by
  have size (x : Input) : (attached x).size = if older x then recordSize x else 0 := by
    simp only [attached,older,decide_eq_true_eq]
    split
    · exact Vector.size_toArray _
    · rfl
  rw [size,size,← pub.age]
  split
  · exact pub.length ‹_›
  · rfl

theorem EncoderPublic.encoder_eq (pub : EncoderPublic i k j) : encoder i j = encoder k j := by
  unfold encoder
  rw [pub.record,pub.layout,pub.cache.selection,pub.message.address]

end Discv5.OnWhoareyou
