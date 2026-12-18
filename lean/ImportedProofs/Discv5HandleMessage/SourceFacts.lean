import ImportedProofs.Discv5HandleMessage.Identifier

namespace Discv5.HandleMessage
open Rlp.Reference Rlp.Layout
open EthLib.Serialization.Rlp (Item decode)
open Reference.MsgField (subtreeRecords childrenRecords EncodedTail recordAddress)
open SendMessage (Layout Word)
open Arm64 (Memory)
open Copy.ARM64 (readBytes readBytes_length)
open MsgFinish (nativeBytes)

set_option maxHeartbeats 1300000
set_option maxRecDepth 24000

variable {l : Layout} {m : Memory} {rs : Array Record} {body : ByteArray} {j : Nat}
  {x : Item} {xs : List Item}


variable {d : SendMessage.Input} {id : ByteArray}

def idSource (l : Layout) (body : ByteArray) : Word :=
  match RLPDecode.reference .message body with
  | .ok rows => l.scratch.base + 9408#64 + BitVec.ofNat 64 (recordAt rows 1).offset
  | _ => 0

def rootFields (body : ByteArray) : List Item :=
  match RLPDecode.reference .message body with
  | .ok rows =>
    match itemAt rows body 0 with
    | .list fields => fields
    | _ => []
  | _ => []

theorem rootFields_eq (parsed : RLPDecode.reference .message body = .ok rs)
    (root : itemAt rs body 0 = .list xs) : rootFields body = xs := by
  simp only [rootFields,parsed,root]

theorem idSource_eq (v : l.Valid d) (parsed : RLPDecode.reference .message body = .ok rs)
    (h : Table l m rs body) (root : itemAt rs body 0 = .list (.bytes id :: xs)) :
    idSource l body = OnPong.addr l m (firstField l (.bytes id :: xs)) := by
  obtain ⟨_,addr,fit,_⟩ := h.first v root
  have off := Table.read (l := l) (m := m) (j := 1) (offset := 8) (h.data fit).2.1
  simp only [idSource,parsed,OnPong.addr,OnPong.start,addr,off]

end Discv5.HandleMessage
