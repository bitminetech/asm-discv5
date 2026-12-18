import ImportedProofs.Discv5HandleMessage.X86_64Limits

namespace Discv5.Copy.X86_64
open X86 Discv5.Baseline

def DispatchGuard (g : Grants) (s t : Cpu) (trace : List Observation) : Prop :=
  ((∀ e ∈ trace, Granted g s e) ∧
    ∀ a, ¬(destination s).Contains a → t.mem.read a = s.mem.read a) ∧
  (∀ mid before after, Retires s.rip (continuation s) s before mid →
    Retires s.rip (continuation s) mid after t → trace = before ++ after →
    ∀ a b, Outside s a →
    ∃ t', Retires s.rip (continuation s) {mid with mem := mid.mem.write a b} after t' ∧ RelatedPatch t t' a b) ∧
  (t.ms = none ∧ t.fsBase = s.fsBase ∧ t.gsBase = s.gsBase)

end Discv5.Copy.X86_64

namespace Discv5.Requirements.MsgField.X86_64
open X86 Discv5.Baseline Discv5.Model.MsgField.X86_64 Discv5.Reference.MsgField

def DispatchGuard (authority : Authority) (s : Cpu) (layout : Layout) (trace : List Observation) : Prop :=
  (∀ read ∈ trace.filterMap Prod.snd, ReadAllowed authority s layout read) ∧
      (∀ event ∈ trace, ∃ site : Fin 16, event.1 = sitePC s.rip site ∧
        ∀ i < (instructionAt site).len, (codeExtent s).Contains (event.1 + BitVec.ofNat 64 i) ∧
          authority.exec (event.1 + BitVec.ofNat 64 i) ∧ canonical (event.1 + BitVec.ofNat 64 i) = true)

end Discv5.Requirements.MsgField.X86_64


namespace Discv5.HandleMessage.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 1500000

open SendMessage (Layout Word)
open Crypto.X86_64 (byteView byteView_read64)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : Cpu}



open SendMessage (Every Within offset_within)
variable {d : SendMessage.Input}

open PacketEncode.X86_64 (fixedRegs)
variable {auth : MsgFinish.X86_64.Authority}
variable {code : Word → Prop} {t : Cpu}

open EthLib.Serialization.Rlp (Item)
open RequestDispatch (Chain)
variable {b : Directory} {h : Handler} {id : ByteArray} {xs : List Item} {u : Cpu}
open Rlp.Reference (Record itemAt)
variable {c : Driver auth l code d b initial} {outcome : Decision} {fields : List Item} {rs : Array Record}

inductive Guard (c : Driver auth l code d b initial) :
    Part Access → Cpu → Event → Cpu → Prop where
  | native {ops s t} : Guard c (.native ops) s (.native ops) t
  | copy {s t ys payload dst src n}
      (access : Discv5.Copy.X86_64.DispatchGuard (copyGrants auth) s t ys) :
      Guard c (.copy payload dst src n) s (.copy ys) t
  | field {s t ys fields}
      (access : Discv5.Requirements.MsgField.X86_64.DispatchGuard (OnPong.X86_64.fieldAuthority auth) s (OnPong.shape (table fields)) ys)
      (kept : t.mem = s.mem) :
      Guard c (.field fields) s (.field ys) t
  | decoder {body s t ys} (progress : ParseAudit c body s ys t) :
      Guard c (.decode body) s (.decoder ys) t
  | handler {id xs h s t ys}
      (safe : (selectedService c id xs h s).safe ys t)
      (race : (selectedService c id xs h s).isolated ys t)
      (effects : (selectedService c id xs h s).effects ys t) :
      Guard c (.handle id xs h) s (.handler h ys) t

theorem guarded (op : Part Access) (s : Cpu) (e : Event) (t : Cpu)
    (checked : Audit c op s e t) : Guard c op s e t := by
  cases checked with
  | native => exact .native
  | copy _ _ _ progress =>
    exact .copy ⟨links.copy.memorySafety _ _ _ _ progress.1 progress.2.1,
      links.copy.concurrency _ _ _ _ progress.1 progress.2.1,
      links.copy.effects.2 _ _ _ _ progress.1 progress.2.1⟩
  | field _ _ entry child _ _ =>
    have reads := (links.field.memorySafety _ _ _ entry).2 _ _ child
    have kept := (links.field.concurrency _ _ _ _ _ _ _ _ _ _ entry entry
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ child child).1
    exact .field reads kept
  | decoder progress => exact .decoder progress
  | handler _ _ _ _ safe race effects _ => exact .handler safe race effects

end Discv5.HandleMessage.X86_64
