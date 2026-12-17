import ImportedProofs.Discv5OnNodes.X86_64Permit

noncomputable section
namespace Discv5.OnNodes.X86_64
open OnPong (Bounds top own borrow reserve outer Setup SaveFrame Below in_word offset_record
  Query shape Decoded hdr records header_in field number width readId counts scratch_size)
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu}
variable {n j : Nat} {q : Address}

open Bucket.X86_64 (read_write_word)

open OnAddNode.X86_64 (reader)
open EthLib.Serialization.Rlp (Item)
variable {image : ENRDecode.X86_64.LinkLayout} {x : Item}

variable {c : Driver l i d code initial}

inductive ChildSafety (auth : MsgFinish.X86_64.Authority) (c : Driver l i d code initial) :
    OnNodes.Op → Cpu → Event → Cpu → Prop where
  | body {s t part} (restore : part = .leave → (byteView t.mem) = (byteView s.mem)) :
      ChildSafety auth c (.body part) s (.body (localTrace initial l i part)) t
  | totalField {s u t ys}
      (called : Handoff l code initial s u (childPC initial.rip .msg_field) (sitePC initial.rip 12))
      (args : FieldArgs l i.query 1 u)
      (entry : Discv5.Requirements.MsgField.X86_64.Entry (fieldAuthority auth) u (shape i.query))
      (run : Discv5.Requirements.MsgField.X86_64.Completed u t ys)
      (grants : (∀ read ∈ ys.filterMap Prod.snd, Discv5.Requirements.MsgField.X86_64.ReadAllowed (fieldAuthority auth) u (shape i.query) read) ∧
      (∀ event ∈ ys, ∃ site : Fin 16, event.1 = Discv5.Model.MsgField.X86_64.sitePC u.rip site ∧
        ∀ i < (Discv5.Model.MsgField.X86_64.instructionAt site).len, (Discv5.Requirements.MsgField.X86_64.codeExtent u).Contains (event.1 + BitVec.ofNat 64 i) ∧
          (fieldAuthority auth).exec (event.1 + BitVec.ofNat 64 i) ∧ canonical (event.1 + BitVec.ofNat 64 i) = true)) :
      ChildSafety auth c .totalField s (.totalField (msg_fieldEvents initial.rip (top l)) ys) t
  | totalItem {s u t ys}
      (called : Handoff l code initial s u (childPC initial.rip .item_uint) (sitePC initial.rip 15))
      (args : ItemArgs l i.query 1 u)
      (data : Unchanged l (byteView initial.mem) (byteView u.mem))
      (entry : ItemUInt.X86_64.Entry (itemAuthority auth) u)
      (run : ItemUInt.X86_64.Completed u t ys)
      (grants : ∀ e ∈ ys, ItemUInt.X86_64.Granted (itemAuthority auth) u e) :
      ChildSafety auth c .totalItem s (.totalItem (item_uintEvents initial.rip (top l)) ys) t
  | loadId {s u t ys}
      (called : Handoff l code initial s u (childPC initial.rip .load_be) (sitePC initial.rip 29))
      (args : LoadArgs l u)
      (entry : LoadBE.X86_64.Entry (loadGrant auth) u 8)
      (run : LoadBE.X86_64.Completed u t ys)
      (grants : ∀ e ∈ ys, LoadBE.X86_64.Granted (loadGrant auth) u 8 e) :
      ChildSafety auth c .loadId s (.loadId (load_beEvents initial.rip (top l)) ys) t
  | identify {s u t ys}
      (called : Handoff l code initial s u (childPC initial.rip .request_match) (sitePC initial.rip 34))
      (args : MatchArgs l i u)
      (data : Supplied l i d (byteView u.mem))
      (entry : RequestMatch.X86_64.Entry (matchGrant auth) u)
      (run : RequestMatch.X86_64.Completed u t ys)
      (grants : ∀ e ∈ ys, RequestMatch.X86_64.Granted (matchGrant auth) u e) :
      ChildSafety auth c .identify s (.identify (request_matchEvents initial.rip (top l)) ys) t
  | recordsField {s u t ys}
      (called : Handoff l code initial s u (childPC initial.rip .msg_field) (sitePC initial.rip 21))
      (args : FieldArgs l i.query 2 u)
      (entry : Discv5.Requirements.MsgField.X86_64.Entry (fieldAuthority auth) u (shape i.query))
      (run : Discv5.Requirements.MsgField.X86_64.Completed u t ys)
      (grants : (∀ read ∈ ys.filterMap Prod.snd, Discv5.Requirements.MsgField.X86_64.ReadAllowed (fieldAuthority auth) u (shape i.query) read) ∧
      (∀ event ∈ ys, ∃ site : Fin 16, event.1 = Discv5.Model.MsgField.X86_64.sitePC u.rip site ∧
        ∀ i < (Discv5.Model.MsgField.X86_64.instructionAt site).len, (Discv5.Requirements.MsgField.X86_64.codeExtent u).Contains (event.1 + BitVec.ofNat 64 i) ∧
          (fieldAuthority auth).exec (event.1 + BitVec.ofNat 64 i) ∧ canonical (event.1 + BitVec.ofNat 64 i) = true)) :
      ChildSafety auth c .recordsField s (.recordsField (msg_field_2Events initial.rip (top l)) ys) t
  | visit {s u t j x ys}
      (called : Handoff l code initial s u (childPC initial.rip .nodes_record) (sitePC initial.rip 65))
      (args : RecordArgs l i j u)
      (entry : NodesRecord.X86_64.Entry (visitLayout l i j x) u c.image)
      (env : NodesRecord.X86_64.Interface entry)
      (run : NodesRecord.X86_64.Run entry ys t)
      (result : NodesRecord.X86_64.Matches entry ys t)
      (protectedOps : NodesRecord.X86_64.Protected env ys)
      (races : NodesRecord.X86_64.RaceFree entry ys)
      (frame : NodesRecord.X86_64.PeerFrame (visitLayout l i j x) u t)
      (actions : NodesRecord.X86_64.Accounted entry t) :
      ChildSafety auth c (.visit j x) s (.visit (nodes_recordEvents initial.rip (top l)) (visitLayout l i j x) ys
        (ys.wrapper u entry.request).length) t
  | retire {s u t ys}
      (called : Handoff l code initial s u (childPC initial.rip .request_end) (sitePC initial.rip 86))
      (args : EndArgs l (indexOf i) u)
      (entry : RequestEnd.X86_64.Boundary auth (c.retire s u))
      (run : RequestEnd.X86_64.Execution (c.retire s u) ys t)
      (race : RequestEnd.X86_64.RaceFree auth (c.retire s u) ys t)
      (effects : RequestEnd.X86_64.Settlement auth (c.retire s u) ys t) :
      ChildSafety auth c .retire s (.retire (request_endEvents initial.rip (top l)) ys) t

theorem children {op e} (h : Audit auth c op s e t) : ChildSafety auth c op s e t := by
  cases h with
  | body re => exact .body re
  | @totalField _ u _ ys call arg en run =>
    have safe := (links.field.memorySafety _ _ _ en).2 _ _ run
    exact .totalField call arg en run safe
  | @totalItem _ u _ ys call arg data en run =>
    have safe := (links.item.memorySafety _ _ _ _ en run).1
    exact .totalItem call arg data en run safe
  | @loadId _ u _ ys call arg en run =>
    have safe := (links.load.memorySafety _ _ _ _ _ en run).1
    exact .loadId call arg en run safe
  | @identify _ u _ ys call arg data en run =>
    have safe := (links.lookup.memorySafety _ _ _ _ en run).1
    exact .identify call arg data en run safe
  | @recordsField _ u _ ys call arg en run =>
    have safe := (links.field.memorySafety _ _ _ en).2 _ _ run
    exact .recordsField call arg en run safe
  | @visit _ u _ j x ys call arg en env run _ =>
    have race := links.recordCall.concurrency _ u c.image en env ys t run
    exact .visit call arg en env run (links.recordCall.reference _ u c.image en env ys t run)
      (links.recordCall.memorySafety.2 _ u c.image en env ys t run) race.1 race.2
      (links.recordCall.abi _ u c.image en env ys t run).effects
  | @retire _ u _ ys call arg en run _ =>
    have race := links.finish.concurrency _ _ _ _ _ _ _ _ en ys t run
    have effects := links.finish.effects _ _ _ _ _ _ _ _ en ys t run
    exact .retire call arg en run race effects

end Discv5.OnNodes.X86_64
