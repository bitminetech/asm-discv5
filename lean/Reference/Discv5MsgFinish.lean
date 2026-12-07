import Reference.Discv5RLPHeaderEthLib

namespace Discv5.MsgFinish

/-- The size and starting offset of the message ByteList in StepScratch. -/
def messageOffset : Nat := 5472
def payloadOffset : Nat := 11016
def fixedSize : Nat := 24
def capacity : Nat := 1280

def header (payloadLength : BitVec 64) : List (BitVec 8) :=
  Discv5.RLPHeader.ethlibReference payloadLength 0xc0

/-- The message body is the low byte of the type, then the RLP list header,
then the already encoded payload. -/
def body (kind : BitVec 64) (payload : List (BitVec 8)) : List (BitVec 8) :=
  kind.truncate 8 :: header (BitVec.ofNat 64 payload.length) ++ payload

def littleEndianWord (value : Nat) : List (BitVec 8) :=
  (List.range 8).map (fun index => BitVec.ofNat 8 (value / 256 ^ index))

def reference (kind : BitVec 64) (payload : List (BitVec 8)) : List (BitVec 8) :=
  let message := body kind payload
  littleEndianWord (fixedSize + capacity) ++ littleEndianWord fixedSize ++
    littleEndianWord message.length ++ message

def fits (payloadLength : Nat) : Prop :=
  payloadLength < 2^64 ∧
    1 + (header (BitVec.ofNat 64 payloadLength)).length + payloadLength ≤ capacity

end Discv5.MsgFinish
