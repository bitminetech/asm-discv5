import ImportedProofs.Discv5OnPong.Persist

namespace Discv5.OnPong
open RequestDispatch
open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords)
open SendMessage (Word Layout)

set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

def sequenceOf (i : Input) := (number i.query 1).getD 0
def indexOf (i : Input) := (matched i).getD 0
def peerOf (i : Input) := (found i (indexOf i)).getD 0
def portOf (i : Input) := (number i.query 3).getD 0

def ipLength (a : Query) : Option Nat := do
  let .bytes b ← a.children[2]? | none
  some (MsgFinish.nativeBytes b).length

def octets (i : Input) := (ipLength i.query).getD 0
def seen (i : Input) : Observation := ⟨(ip i.query).getD [],portOf i⟩

inductive Local where
  | enter
  | idSize
  | seqTest
  | saveSeq
  | matchTest
  | saveRequest
  | ipTest
  | ipKind
  | four
  | sixteen
  | portTest
  | portBound
  | room
  | writePort
  | version
  | payload
  | findTest
  | compare
  | leave

inductive Op where
  | body (part : Local)
  | seqField
  | seqItem
  | loadId
  | identify
  | ipField
  | portField
  | portItem
  | reserve
  | copyIP
  | copyId
  | retire
  | find
  | request

inductive Phase where
  | entry
  | idSize
  | seqField
  | seqItem
  | seqTest
  | saveSeq
  | loadId
  | identify
  | matchTest
  | saveRequest
  | ipField
  | ipTest
  | ipKind
  | four
  | sixteen
  | portField
  | portItem
  | portTest
  | portBound
  | reserve
  | room
  | writePort
  | version
  | payload
  | copyIP
  | copyId
  | retire
  | find
  | findTest
  | compare
  | request
  | leave
  | returned

inductive Edge (i : Input) (d : SendMessage.Input) : Phase → Op → Phase → Prop where
  | enter : Edge i d .entry (.body .enter) .idSize
  | idSize (ok : i.id.length = 8) : Edge i d .idSize (.body .idSize) .seqField
  | badId (bad : ¬ (i.id.length = 8)) : Edge i d .idSize (.body .idSize) .leave
  | seqField : Edge i d .seqField .seqField .seqItem
  | seqItem : Edge i d .seqItem .seqItem .seqTest
  | seqTest (ok : number i.query 1 ≠ none) : Edge i d .seqTest (.body .seqTest) .saveSeq
  | invalidSeq (bad : ¬ (number i.query 1 ≠ none)) : Edge i d .seqTest (.body .seqTest) .leave
  | saveSeq : Edge i d .saveSeq (.body .saveSeq) .loadId
  | loadId : Edge i d .loadId .loadId .identify
  | identify : Edge i d .identify .identify .matchTest
  | matchTest (ok : matched i ≠ none) : Edge i d .matchTest (.body .matchTest) .saveRequest
  | noRequest (bad : ¬ (matched i ≠ none)) : Edge i d .matchTest (.body .matchTest) .leave
  | saveRequest : Edge i d .saveRequest (.body .saveRequest) .ipField
  | ipField : Edge i d .ipField .ipField .ipTest
  | ipTest (ok : i.query.children[2]? ≠ none) : Edge i d .ipTest (.body .ipTest) .ipKind
  | noAddress (bad : ¬ (i.query.children[2]? ≠ none)) : Edge i d .ipTest (.body .ipTest) .retire
  | ipKind (ok : ipLength i.query ≠ none) : Edge i d .ipKind (.body .ipKind) .four
  | notBytes (bad : ¬ (ipLength i.query ≠ none)) : Edge i d .ipKind (.body .ipKind) .retire
  | four (ok : octets i = 4) : Edge i d .four (.body .four) .portField
  | notFour (bad : ¬ (octets i = 4)) : Edge i d .four (.body .four) .sixteen
  | sixteen (ok : octets i = 16) : Edge i d .sixteen (.body .sixteen) .portField
  | wrongWidth (bad : ¬ (octets i = 16)) : Edge i d .sixteen (.body .sixteen) .retire
  | portField : Edge i d .portField .portField .portItem
  | portItem : Edge i d .portItem .portItem .portTest
  | portTest (ok : number i.query 3 ≠ none) : Edge i d .portTest (.body .portTest) .portBound
  | invalidPort (bad : ¬ (number i.query 3 ≠ none)) : Edge i d .portTest (.body .portTest) .retire
  | portBound (ok : (portOf i).toNat < 65536) : Edge i d .portBound (.body .portBound) .reserve
  | outOfRange (bad : ¬ ((portOf i).toNat < 65536)) : Edge i d .portBound (.body .portBound) .retire
  | reserve : Edge i d .reserve .reserve .room
  | room (ok : 80 ≤ d.capacity - 24 - d.used) : Edge i d .room (.body .room) .writePort
  | full (bad : ¬ (80 ≤ d.capacity - 24 - d.used)) : Edge i d .room (.body .room) .retire
  | writePort : Edge i d .writePort (.body .writePort) .version
  | version : Edge i d .version (.body .version) .payload
  | payload : Edge i d .payload (.body .payload) .copyIP
  | copyIP : Edge i d .copyIP .copyIP .copyId
  | copyId : Edge i d .copyId .copyId .retire
  | retire : Edge i d .retire .retire .find
  | find : Edge i d .find .find .findTest
  | findTest (ok : found i (indexOf i) ≠ none) : Edge i d .findTest (.body .findTest) .compare
  | noPeer (bad : ¬ (found i (indexOf i) ≠ none)) : Edge i d .findTest (.body .findTest) .leave
  | compare (ok : (i.stored (peerOf i)).toNat < (sequenceOf i).toNat) : Edge i d .compare (.body .compare) .request
  | stale (bad : ¬ ((i.stored (peerOf i)).toNat < (sequenceOf i).toNat)) : Edge i d .compare (.body .compare) .leave
  | request : Edge i d .request .request .leave
  | leave : Edge i d .leave (.body .leave) .returned

end Discv5.OnPong
