import ImportedProofs.Discv5HandleMessage.ARM64Limits

namespace Discv5.Copy.ARM64
open Arm64 Discv5.Baseline

def DispatchGuard (s t : State) (trace : List Observation) : Prop :=
  ((∀ event ∈ trace, Granted s event) ∧
    (∀ a, ¬Within (destination s) (size s) a → t.mem.cells a = s.mem.cells a) ∧
    (∀ a, t.mem.perm a = s.mem.perm a)) ∧
  (∀ p b, PeerAddress s p →
    ∀ mid head tail, Replay s.pc (continuation s) s head mid →
      Replay s.pc (continuation s) mid tail t → trace = head ++ tail →
      Replay s.pc (continuation s) (patch mid p b) tail (patch t p b)) ∧
  (kept t = kept s ∧ ∀ event ∈ trace, event.instruction ∈ instructions)

end Discv5.Copy.ARM64

namespace Discv5.Requirements.MsgField.ARM64
open Arm64 Discv5.Baseline Discv5.Model.MsgField.ARM64 Discv5.Reference.MsgField

def DispatchGuard (s : State) (layout : Layout) (trace : List Observation) : Prop :=
  (∀ read ∈ trace.filterMap Prod.snd, ReadAllowed s layout read) ∧
      (∀ event ∈ trace, s.mem.canExec event.1 4 = true ∧
        ∀ i < 4, (codeExtent s).Contains (event.1 + BitVec.ofNat 64 i))

end Discv5.Requirements.MsgField.ARM64


namespace Discv5.HandleMessage.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 1500000

open SendMessage (Layout Word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : State}


open Discv5.Bucket.ARM64 (stack)
open SendMessage (Every Within offset_within)
variable {d : SendMessage.Input}

open PacketEncode.ARM64 (fixedRegs)
open Discv5.Bucket.ARM64 (pushed)
variable {code : Word → Prop} {t : State}

open EthLib.Serialization.Rlp (Item)
open RequestDispatch (Chain)
variable {b : Directory} {h : Handler} {id : ByteArray} {xs : List Item} {u : State}
open Rlp.Reference (Record itemAt)
variable {c : Driver l code d b initial} {outcome : Decision} {fields : List Item} {rs : Array Record}

inductive Guard (c : Driver l code d b initial) :
    Part Access → State → Event → State → Prop where
  | native {ops s t} : Guard c (.native ops) s (.native ops) t
  | copy {s t ys payload dst src n}
      (access : Discv5.Copy.ARM64.DispatchGuard s t ys) :
      Guard c (.copy payload dst src n) s (.copy ys) t
  | field {s t ys fields}
      (access : Discv5.Requirements.MsgField.ARM64.DispatchGuard s (OnPong.shape (table fields)) ys)
      (kept : t.mem = s.mem) :
      Guard c (.field fields) s (.field ys) t
  | decoder {body s t ys} (progress : ParseAudit c body s ys t) :
      Guard c (.decode body) s (.decoder ys) t
  | handler {id xs h s t ys}
      (safe : (selectedService c id xs h s).safe ys t)
      (race : (selectedService c id xs h s).isolated ys t)
      (effects : (selectedService c id xs h s).effects ys t) :
      Guard c (.handle id xs h) s (.handler h ys) t

theorem guarded (op : Part Access) (s : State) (e : Event) (t : State)
    (checked : Audit c op s e t) : Guard c op s e t := by
  cases checked with
  | native => exact .native
  | copy _ _ _ progress =>
    exact .copy ⟨links.copy.memorySafety _ _ _ progress.1 progress.2.1,
      links.copy.concurrency _ _ _ progress.1 progress.2.1,
      links.copy.effects _ _ _ progress.1 progress.2.1⟩
  | field _ _ entry child _ _ =>
    have reads := (links.field.memorySafety _ _ entry).2 _ _ child
    have kept := (links.field.concurrency _ _ _ _ _ _ _ _ entry entry
      ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ child child).1
    exact .field reads kept
  | decoder progress => exact .decoder progress
  | handler _ _ _ _ safe race effects _ => exact .handler safe race effects

end Discv5.HandleMessage.ARM64
