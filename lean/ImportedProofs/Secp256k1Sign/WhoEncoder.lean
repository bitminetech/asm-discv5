import ImportedProofs.Secp256k1Sign.WhoWire
import ImportedProofs.Secp256k1Sign.WhoNonce
import ImportedProofs.Discv5SendMessage.Regions

namespace Discv5.OnWhoareyou

open Arm64 (Memory)
open PacketEncode (Bytes Descriptor)
open RequestDispatch (wireAt)
open SendMessage.Layout (header_region output_region state_read scratch_read ReadLoan)
open EthLibIdentity.Networking.Discv5 (SessionKeys)

set_option maxRecDepth 42000
set_option maxHeartbeats 3000000

def encoder (i : Input) (j : Nat) : PacketEncode.Layout where
  head := i.layout.header.base
  dest := request i j
  key := (i.layout.writeKey (selected i)).base
  message := i.layout.plaintext
  packet := i.layout.output
  messageOffset := 24
  recordOffset := 24
  recordCount := BitVec.ofNat 64 (attached i).size

variable {i : Input} {j : Nat} {pub : Vector UInt8 33} {k : SessionKeys}
  {sig : ByteArray} {m : Memory}

theorem encoder_count (h : i.Valid) :
    (encoder i j).recordCount.toNat = (attached i).size := by
  have bound := record_size h
  change (BitVec.ofNat 64 (attached i).size).toNat = _
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

theorem encoder_valid (h : i.Valid) (v : i.layout.Valid i.send) (active : waiting i = some j) :
    (encoder i j).Valid (packet i j pub k sig) := by
  have fit := waiting_bound active
  have count := encoder_count (j := j) h
  have size := record_size h
  have used : (encoder i j).recordUsed (packet i j pub k sig) :=
    ⟨rfl,count.trans_le size⟩
  have hdr := header_region v
  have out := output_region v
  have dst : ReadLoan i.layout (encoder i j).destination :=
    state_read (off := 233136 + 152*j) (size := 32) v (by omega) (by decide) (by omega)
  have idx : selected i < 256 := SessionPut.selected_bound _ _ _
  have key : ReadLoan i.layout (encoder i j).secret :=
    state_read (off := 200112 + 112*selected i + 72) (size := 16) v (by omega) (by decide) (by omega)
  have msg : ReadLoan i.layout (encoder i j).message :=
    scratch_read (off := 5472) (size := 1304) v (by decide) (by decide) (by decide) (by decide) (by decide)
  have body := ((wireAt i.mem i.layout j).assembled (h.message j fit) i.send).wellFormed
  refine ⟨hdr.1,dst.well,key.well,msg.well,out.1,by change 1304 < 2^64; decide,body,
    by change 8 ≤ 1304; decide,by change 1304 < 2^64; decide,rfl,
    fun _ => ⟨Nat.le_refl 24,by change 24 % 8 = 0; decide,by change 24 ≤ 324; decide,size⟩,
    fun _ => count.symm,fun bad => False.elim (bad used),?_,?_⟩
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl
    · exact msg.header
    · exact dst.header
    · exact key.header
    · exact out.2.2
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl
    · exact msg.output
    · exact dst.output
    · exact key.output

structure HandshakeHeader (i : Input) (pub : Vector UInt8 33) (sig : ByteArray) (m : Memory) : Prop where
  flag : m.read64 (i.layout.header.base + 32) = 2
  iv : Bytes m i.layout.iv.base (SendMessage.draw i.send (afterKey i) 16).toList
  suffix : Bytes m i.layout.nonce.base (nonce i).toList
  source : Bytes m i.layout.outgoingId.base i.send.localId.toList
  signature : Bytes m (i.layout.header.base + 96) (Vector.ofFn (n := 64) fun b => sig[b.val]!).toList
  point : Bytes m (i.layout.header.base + 160) pub.toList
  descriptor : Descriptor m (i.layout.header.base + 200) 324 (attached i).size
  record : Bytes m (i.layout.header.base + 224) (attached i).data.toList

theorem HandshakeHeader.arguments (data : HandshakeHeader i pub sig m) (slot : Installed i k m)
    (dest : Bytes m (request i j) i.send.peer.toList) (msg : Plaintext i j m)
    (cap : m.read64 i.layout.output.base = 1304) :
    PacketEncode.Arguments m (encoder i j) (packet i j pub k sig) := by
  refine ⟨⟨data.flag,data.iv,?_,fun _ => ?_,?_,?_,fun _ => data.signature,fun _ => data.point,
    fun _ => ?_,fun _ => ?_,dest,slot.key,msg⟩,cap⟩
  · change Bytes m (i.layout.scratch.base + 1200 + 16) (nonce i).toList
    rw [BitVec.add_assoc]
    exact data.suffix
  · change Bytes m (i.layout.scratch.base + 1200 + 40) i.send.localId.toList
    rw [BitVec.add_assoc]
    exact data.source
  · intro bad
    exact False.elim ((by decide : (2 : UInt64) ≠ 1) bad)
  · intro bad
    exact False.elim ((by decide : (2 : UInt64) ≠ 1) bad)
  · have len := data.descriptor.length
    rw [BitVec.add_assoc] at len
    exact len
  · apply data.descriptor.encode
    rw [BitVec.add_assoc]
    exact data.record

end Discv5.OnWhoareyou
