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

variable {tag : UInt8} {d : SendMessage.Input}

/-- These alternatives identify which words the machine may inspect. In
    particular, no properties of the offset and length fields of list rows
    are needed when the first child is nested. -/
inductive FieldPath (l : Layout) (m : Memory) (body : ByteArray) (tag : UInt8) :
    List Item → Decision → Prop where
  | missing (empty : firstField l [] = 0#64) : FieldPath l m body tag [] .missing
  | nested (ys rest : List Item)
      (present : firstField l (.list ys :: rest) ≠ 0#64)
      (kind : m.read64 (firstField l (.list ys :: rest)) = 2#64) :
      FieldPath l m body tag (.list ys :: rest) .nested
  | oversized (id : ByteArray) (rest : List Item)
      (present : firstField l (.bytes id :: rest) ≠ 0#64)
      (bytes : Identifier l m (firstField l (.bytes id :: rest)) body id)
      (long : 8 < (OnPong.width m (firstField l (.bytes id :: rest))).toNat) :
      FieldPath l m body tag (.bytes id :: rest) .oversized
  | copy (id : ByteArray) (rest : List Item)
      (present : firstField l (.bytes id :: rest) ≠ 0#64)
      (bytes : Identifier l m (firstField l (.bytes id :: rest)) body id)
      (short : (OnPong.width m (firstField l (.bytes id :: rest))).toNat ≤ 8) :
      FieldPath l m body tag (.bytes id :: rest) (.identified id rest (handler tag))

theorem Table.field_path (h : Table l m rs body) (v : l.Valid d)
    (root : itemAt rs body 0 = .list xs) :
    FieldPath l m body tag xs (classify tag (.list xs)) := by
  cases xs with
  | nil => exact .missing rfl
  | cons x rest =>
    obtain ⟨present,addr,inside,eq⟩ := h.first v root
    cases x with
    | list ys =>
      have k := (nested h.well inside eq).1
      exact .nested ys rest present (by rw [addr,h.kind inside,k]; rfl)
    | bytes id =>
      have bytes := h.scalar inside eq
      rw [← addr] at bytes
      change FieldPath _ _ _ _ _ (if id.size ≤ 8 then _ else _)
      split
      · exact .copy id rest present bytes (by rw [bytes.length]; assumption)
      · exact .oversized id rest present bytes (by rw [bytes.length]; omega)

/-- The decoder may refuse arbitrary incoming data. Only the successful
    case permits the dispatcher to inspect the root and invoke msg_field. -/
inductive Envelope (l : Layout) (m : Memory) (body : ByteArray) (tag : UInt8)
    (status : Nat) : Decision → Prop where
  | malformed (failed : status ≠ 0) : Envelope l m body tag status .malformed
  | scalar (rs : Array Record) (success : status = 0)
      (parsed : RLPDecode.reference .message body = .ok rs)
      (data : Table l m rs body) (kind : m.read64 (row l 0) = 1#64) :
      Envelope l m body tag status .nonList
  | list (rs : Array Record) (xs : List Item) (outcome : Decision) (success : status = 0)
      (parsed : RLPDecode.reference .message body = .ok rs)
      (data : Table l m rs body) (kind : m.read64 (row l 0) = 2#64)
      (root : itemAt rs body 0 = .list xs)
      (path : FieldPath l m body tag xs outcome) :
      Envelope l m body tag status outcome

def decoder (l : Layout) (body : ByteArray) (size : RLPDecode.Site.admits .message body) :
    RLPDecode.Invocation where
  site := .message
  encoded := Layout.atOffset l.scratch 9384 1304
  items := OnPong.itemsArea l
  offset := 24
  bytes := body
  admitted := size
  capacity := rfl
  messageDescriptor := fun _ => ⟨rfl,rfl⟩

theorem envelope {status : Nat} (v : l.Valid d)
    (size : RLPDecode.Site.admits .message body)
    (encoded : BytesAt m.read8 l.scratch.base 9408 body)
    (result : (decoder l body size).resultAt m.read8 status) :
    Envelope l m body tag status (inspect tag body) := by
  simp only [RLPDecode.Invocation.resultAt,decoder] at result
  unfold inspect
  cases parsed : RLPDecode.reference .message body with
  | error e =>
    rw [parsed] at result
    cases dec : decode body with
    | error => exact .malformed result.2.1
    | ok x => exact False.elim (result.2.2 x dec)
  | ok records =>
    rw [parsed] at result
    obtain ⟨ok,output,wf,eq⟩ := result
    have data : Table l m records body := ⟨size.2,wf,output,encoded⟩
    have kind := data.root_words.2
    rw [eq]
    cases root : itemAt records body 0 with
    | bytes id => exact .scalar records ok parsed data (by rw [root] at kind; exact kind)
    | list xs =>
      exact .list records xs _ ok parsed data (by rw [root] at kind; exact kind) root
        (data.field_path v root)

end Discv5.HandleMessage
