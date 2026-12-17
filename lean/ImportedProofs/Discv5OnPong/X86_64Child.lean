import ImportedProofs.Discv5OnPong.X86_64Permit
namespace Discv5.OnPong.X86_64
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

variable {c : Driver l i d code initial}

inductive ChildSafety (auth : MsgFinish.X86_64.Authority) (c : Driver l i d code initial) :
    OnPong.Op → Cpu → Event → Cpu → Prop where
  | body {s t part} (restore : part = .leave → (byteView t.mem) = (byteView s.mem)) :
      ChildSafety auth c (.body part) s (.body (localTrace initial l i d part)) t
  | seqField {s u t ys}
      (called : Handoff l code initial s u (childPC initial.rip .msg_field) (sitePC initial.rip 12))
      (args : FieldArgs l i.query 1 u)
      (entry : Discv5.Requirements.MsgField.X86_64.Entry (fieldAuthority auth) u (shape i.query))
      (run : Discv5.Requirements.MsgField.X86_64.Completed u t ys)
      (grants : (∀ read ∈ ys.filterMap Prod.snd, Discv5.Requirements.MsgField.X86_64.ReadAllowed (fieldAuthority auth) u (shape i.query) read) ∧
      (∀ event ∈ ys, ∃ site : Fin 16, event.1 = Discv5.Model.MsgField.X86_64.sitePC u.rip site ∧
        ∀ i < (Discv5.Model.MsgField.X86_64.instructionAt site).len, (Discv5.Requirements.MsgField.X86_64.codeExtent u).Contains (event.1 + BitVec.ofNat 64 i) ∧
          (fieldAuthority auth).exec (event.1 + BitVec.ofNat 64 i) ∧ canonical (event.1 + BitVec.ofNat 64 i) = true)) :
      ChildSafety auth c .seqField s (.seqField (msg_fieldEvents initial.rip (top l)) ys) t
  | seqItem {s u t ys}
      (called : Handoff l code initial s u (childPC initial.rip .item_uint) (sitePC initial.rip 15))
      (args : ItemArgs l i.query 1 u)
      (data : Unchanged l (byteView initial.mem) (byteView u.mem))
      (entry : ItemUInt.X86_64.Entry (itemAuthority auth) u)
      (run : ItemUInt.X86_64.Completed u t ys)
      (grants : ∀ e ∈ ys, ItemUInt.X86_64.Granted (itemAuthority auth) u e) :
      ChildSafety auth c .seqItem s (.seqItem (item_uintEvents initial.rip (top l)) ys) t
  | loadId {s u t ys}
      (called : Handoff l code initial s u (childPC initial.rip .load_be) (sitePC initial.rip 21))
      (args : LoadArgs l u)
      (entry : LoadBE.X86_64.Entry (loadGrant auth) u 8)
      (run : LoadBE.X86_64.Completed u t ys)
      (grants : ∀ e ∈ ys, LoadBE.X86_64.Granted (loadGrant auth) u 8 e) :
      ChildSafety auth c .loadId s (.loadId (load_beEvents initial.rip (top l)) ys) t
  | identify {s u t ys}
      (called : Handoff l code initial s u (childPC initial.rip .request_match) (sitePC initial.rip 26))
      (args : MatchArgs l i u)
      (data : Supplied l i d (byteView u.mem))
      (entry : RequestMatch.X86_64.Entry (matchGrant auth) u)
      (run : RequestMatch.X86_64.Completed u t ys)
      (grants : ∀ e ∈ ys, RequestMatch.X86_64.Granted (matchGrant auth) u e) :
      ChildSafety auth c .identify s (.identify (request_matchEvents initial.rip (top l)) ys) t
  | ipField {s u t ys}
      (called : Handoff l code initial s u (childPC initial.rip .msg_field) (sitePC initial.rip 32))
      (args : FieldArgs l i.query 2 u)
      (entry : Discv5.Requirements.MsgField.X86_64.Entry (fieldAuthority auth) u (shape i.query))
      (run : Discv5.Requirements.MsgField.X86_64.Completed u t ys)
      (grants : (∀ read ∈ ys.filterMap Prod.snd, Discv5.Requirements.MsgField.X86_64.ReadAllowed (fieldAuthority auth) u (shape i.query) read) ∧
      (∀ event ∈ ys, ∃ site : Fin 16, event.1 = Discv5.Model.MsgField.X86_64.sitePC u.rip site ∧
        ∀ i < (Discv5.Model.MsgField.X86_64.instructionAt site).len, (Discv5.Requirements.MsgField.X86_64.codeExtent u).Contains (event.1 + BitVec.ofNat 64 i) ∧
          (fieldAuthority auth).exec (event.1 + BitVec.ofNat 64 i) ∧ canonical (event.1 + BitVec.ofNat 64 i) = true)) :
      ChildSafety auth c .ipField s (.ipField (msg_field_4Events initial.rip (top l)) ys) t
  | portField {s u t ys}
      (called : Handoff l code initial s u (childPC initial.rip .msg_field) (sitePC initial.rip 45))
      (args : FieldArgs l i.query 3 u)
      (entry : Discv5.Requirements.MsgField.X86_64.Entry (fieldAuthority auth) u (shape i.query))
      (run : Discv5.Requirements.MsgField.X86_64.Completed u t ys)
      (grants : (∀ read ∈ ys.filterMap Prod.snd, Discv5.Requirements.MsgField.X86_64.ReadAllowed (fieldAuthority auth) u (shape i.query) read) ∧
      (∀ event ∈ ys, ∃ site : Fin 16, event.1 = Discv5.Model.MsgField.X86_64.sitePC u.rip site ∧
        ∀ i < (Discv5.Model.MsgField.X86_64.instructionAt site).len, (Discv5.Requirements.MsgField.X86_64.codeExtent u).Contains (event.1 + BitVec.ofNat 64 i) ∧
          (fieldAuthority auth).exec (event.1 + BitVec.ofNat 64 i) ∧ canonical (event.1 + BitVec.ofNat 64 i) = true)) :
      ChildSafety auth c .portField s (.portField (msg_field_5Events initial.rip (top l)) ys) t
  | portItem {s u t ys}
      (called : Handoff l code initial s u (childPC initial.rip .item_uint) (sitePC initial.rip 48))
      (args : ItemArgs l i.query 3 u)
      (data : Unchanged l (byteView initial.mem) (byteView u.mem))
      (entry : ItemUInt.X86_64.Entry (itemAuthority auth) u)
      (run : ItemUInt.X86_64.Completed u t ys)
      (grants : ∀ e ∈ ys, ItemUInt.X86_64.Granted (itemAuthority auth) u e) :
      ChildSafety auth c .portItem s (.portItem (item_uint_6Events initial.rip (top l)) ys) t
  | reserve {s u t ys mid}
      (called : Handoff l code initial mid u (childPC initial.rip .action) (sitePC initial.rip 57))
      (args : ActionArgs l u)
      (data : Supplied l i d (byteView u.mem))
      (entry : Action.X86_64.Entry (actionGrant auth) d.capacity u)
      (run : Action.X86_64.Completed u t ys)
      (body : ∀ e ∈ ys.body, Action.X86_64.BodyGranted (actionGrant auth) u e)
      (child : ∀ e ∈ ys.child, Action.X86_64.ChildGranted (actionGrant auth) u e) :
      ChildSafety auth c .reserve s (.reserve (takePortTrace initial.rip (top l) ++ actionEvents initial.rip (top l)) ys) t
  | copyIP {s u t ys}
      (called : Handoff l code initial s u (childPC initial.rip .copy) (sitePC initial.rip 72))
      (args : CopyArgs (baseAt l d 32) (addr l (byteView s.mem) (ipRoot l i.query)) (seen i).bytes.length u)
      (data : OnPong.start (byteView s.mem) (ipRoot l i.query) = OnPong.start (byteView initial.mem) (ipRoot l i.query))
      (entry : Copy.X86_64.Entry (copyGrant auth) u)
      (run : Copy.X86_64.Completed u t ys)
      (grants : ∀ e ∈ ys, Copy.X86_64.Granted (copyGrant auth) u e) :
      ChildSafety auth c .copyIP s (.copyIP (copyEvents initial.rip (top l)) ys) t
  | copyId {s u t ys}
      (called : Handoff l code initial s u (childPC initial.rip .copy) (sitePC initial.rip 76))
      (args : CopyArgs (baseAt l d 48) (l.scratch.base+176) 32 u)
      (entry : Copy.X86_64.Entry (copyGrant auth) u)
      (run : Copy.X86_64.Completed u t ys)
      (grants : ∀ e ∈ ys, Copy.X86_64.Granted (copyGrant auth) u e) :
      ChildSafety auth c .copyId s (.copyId (copy_9Events initial.rip (top l)) ys) t
  | retire {s u t ys}
      (called : Handoff l code initial s u (childPC initial.rip .request_end) (sitePC initial.rip 80))
      (args : EndArgs l (indexOf i) u)
      (entry : RequestEnd.X86_64.Boundary auth (c.retire u))
      (run : RequestEnd.X86_64.Execution (c.retire u) ys t)
      (race : RequestEnd.X86_64.RaceFree auth (c.retire u) ys t)
      (effects : RequestEnd.X86_64.Settlement auth (c.retire u) ys t) :
      ChildSafety auth c .retire s (.retire (request_endEvents initial.rip (top l)) ys) t
  | find {s u t ys}
      (called : Handoff l code initial s u (childPC initial.rip .node_find) (sitePC initial.rip 83))
      (args : FindArgs l (indexOf i) u)
      (data : Searchable l i (indexOf i) (byteView u.mem))
      (entry : NodeFind.X86_64.Entry (RequestEnd.X86_64.findGrant auth) u)
      (run : NodeFind.X86_64.Completed u t ys)
      (grants : ∀ e ∈ ys, NodeFind.X86_64.Granted (RequestEnd.X86_64.findGrant auth) u e) :
      ChildSafety auth c .find s (.find (node_findEvents initial.rip (top l)) ys) t
  | request {s u t ys}
      (called : Handoff l code initial s u (childPC initial.rip .request_start) (sitePC initial.rip 94))
      (args : RefreshArgs l (peerOf i) u)
      (entry : RequestStart.X86_64.Boundary auth (c.request u))
      (run : RequestStart.X86_64.Execution (c.request u) ys t)
      (race : RequestStart.X86_64.RaceFree auth (c.request u) ys t)
      (effects : RequestStart.X86_64.Settlement auth (c.request u) ys t) :
      ChildSafety auth c .request s (.request (request_startEvents initial.rip (top l)) ys) t

theorem children {op e} (h : Audit auth c op s e t) : ChildSafety auth c op s e t := by
  cases h with
  | body re => exact .body re
  | @seqField _ u _ ys call arg en run =>
    have safe := (links.field.memorySafety _ _ _ en).2 _ _ run
    exact .seqField call arg en run safe
  | @seqItem _ u _ ys call arg data en run =>
    have safe := (links.item.memorySafety _ _ _ _ en run).1
    exact .seqItem call arg data en run safe
  | @loadId _ u _ ys call arg en run =>
    have safe := (links.load.memorySafety _ _ _ _ _ en run).1
    exact .loadId call arg en run safe
  | @identify _ u _ ys call arg data en run =>
    have safe := (links.lookup.memorySafety _ _ _ _ en run).1
    exact .identify call arg data en run safe
  | @ipField _ u _ ys call arg en run =>
    have safe := (links.field.memorySafety _ _ _ en).2 _ _ run
    exact .ipField call arg en run safe
  | @portField _ u _ ys call arg en run =>
    have safe := (links.field.memorySafety _ _ _ en).2 _ _ run
    exact .portField call arg en run safe
  | @portItem _ u _ ys call arg data en run =>
    have safe := (links.item.memorySafety _ _ _ _ en run).1
    exact .portItem call arg data en run safe
  | @reserve _ u _ ys _ call arg data en run =>
    have safe := links.action.memorySafety _ _ _ _ _ en run
    exact .reserve call arg data en run safe.1 safe.2
  | @copyIP _ u _ ys call arg data en run =>
    have safe := (links.copy.memorySafety _ _ _ _ en run).1
    exact .copyIP call arg data en run safe
  | @copyId _ u _ ys call arg en run =>
    have safe := (links.copy.memorySafety _ _ _ _ en run).1
    exact .copyId call arg en run safe
  | @retire _ u _ ys call arg en run =>
    have race := links.finish.concurrency _ _ _ _ _ _ _ _ en ys t run
    have effects := links.finish.effects _ _ _ _ _ _ _ _ en ys t run
    exact .retire call arg en run race effects
  | @find _ u _ ys call arg data en run =>
    have safe := (links.find.memorySafety _ _ _ _ en run).1
    exact .find call arg data en run safe
  | @request _ u _ ys call arg en run =>
    have race := links.start.concurrency _ _ _ _ _ _ _ en ys t run
    have effects := links.start.effects _ _ _ _ _ _ _ en ys t run
    exact .request call arg en run race effects

end Discv5.OnPong.X86_64
