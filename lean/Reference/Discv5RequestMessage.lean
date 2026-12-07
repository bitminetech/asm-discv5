import EthLib.Networking.Discv5.Message
import Reference.Discv5MsgFinish
import Reference.Discv5RLPUIntEthLib

namespace Discv5.RequestMessage

open EthLib.Networking.Discv5
open EthLib.Serialization.Rlp

def requestId (id : BitVec 64) : ByteArray :=
  ⟨(EthLib.Base.ByteOrder.toBE 8 id.toNat).toArray⟩

def message (id : BitVec 64) (kind : BitVec 8) (sequence : BitVec 64)
    (distances : List (BitVec 16)) : Message :=
  if kind = 1 then .ping (requestId id) (UInt64.ofNat sequence.toNat)
  else .findnode (requestId id) (distances.map BitVec.toNat)

def reference (id : BitVec 64) (kind : BitVec 8) (sequence : BitVec 64)
    (distances : List (BitVec 16)) : Except RlpError (List (BitVec 8)) :=
  (message id kind sequence distances).encode.map (fun bytes =>
    let body := bytes.data.toList.map UInt8.toBitVec
    MsgFinish.littleEndianWord (MsgFinish.fixedSize + MsgFinish.capacity) ++
      MsgFinish.littleEndianWord MsgFinish.fixedSize ++ MsgFinish.littleEndianWord body.length ++ body)

def messageType (kind : BitVec 8) : BitVec 64 := if kind = 1 then 1 else 3

def distanceBody (distances : List (BitVec 16)) : List (BitVec 8) :=
  distances.flatMap (fun n => RLPUInt.ethlibReference (n.zeroExtend 64))

def payload (id : BitVec 64) (kind : BitVec 8) (sequence : BitVec 64)
    (distances : List (BitVec 16)) : List (BitVec 8) :=
  let first := 0x88#8 :: (EthLib.Base.ByteOrder.toBE 8 id.toNat).toList.map UInt8.toBitVec
  if kind = 1 then first ++ RLPUInt.ethlibReference sequence
  else first ++ BitVec.ofNat 8 (192 + (distanceBody distances).length) :: distanceBody distances

end Discv5.RequestMessage
