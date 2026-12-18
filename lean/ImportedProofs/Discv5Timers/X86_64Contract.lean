import ImportedProofs.Discv5Timers.X86_64Cost

noncomputable section
namespace Discv5.Timers.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

open SendMessage (Layout)
open RequestDispatch
open LookupAdvance (Unchanged)
open Crypto.X86_64 (byteView byteView_read64)

set_option maxRecDepth 38000
set_option maxHeartbeats 3800000

open PacketEncode.X86_64 (fixedRegs)

variable {l : Layout} {i : Input} {b : Calls} {allocated : Bool} {code : Word → Prop} {initial s t u : Cpu}
variable {op : Op} {j : Nat} {c : Driver l i b allocated code initial}

variable {auth : MsgFinish.X86_64.Authority}



open SendMessage (Every Covers)

structure Links : Prop where
  retire : Equal RequestEnd.X86_64.requirements
  ping : Equal RequestStart.X86_64.requirements
  start : Equal LookupStart.X86_64.requirements
  advance : Equal LookupAdvance.X86_64.requirements
  targets : ∀ k : Site, callSiteMatches k = true

theorem links : Links :=
  ⟨X86_64.discv5_request_end.equal,
    X86_64.discv5_request_start.equal,
    X86_64.discv5_lookup_start.equal,
    X86_64.discv5_lookup_advance.equal,every_call_site_exact⟩

inductive ChildSafety (auth : MsgFinish.X86_64.Authority) (c : Driver l i b allocated code initial) :
    Op → Cpu → Event → Cpu → Prop where
  | body {s t op} (inside : internal op) :
      ChildSafety auth c op s (.body (localTrace initial l.scratch.base l.state i op)) t
  | retire (r : Fin 32) {s u t ys}
      (boundary : RequestEnd.X86_64.Boundary auth (c.retire r u))
      (child : RequestEnd.X86_64.Execution (c.retire r u) ys t)
      (safe : RequestEnd.X86_64.Protected auth (c.retire r u) ys t)
      (races : RequestEnd.X86_64.RaceFree auth (c.retire r u) ys t)
      (settled : RequestEnd.X86_64.Settlement auth (c.retire r u) ys t) :
      ChildSafety auth c (.retire r.val) s (.retire (localTrace initial l.scratch.base l.state i (.retire r.val)) ys) t
  | ping (j : Nat) {s u t ys}
      (boundary : RequestStart.X86_64.Boundary auth (c.ping j u))
      (child : RequestStart.X86_64.Execution (c.ping j u) ys t)
      (safe : RequestStart.X86_64.Protected auth (c.ping j u) ys t)
      (races : RequestStart.X86_64.RaceFree auth (c.ping j u) ys t)
      (settled : RequestStart.X86_64.Settlement auth (c.ping j u) ys t) :
      ChildSafety auth c (.ping j) s (.ping (localTrace initial l.scratch.base l.state i (.ping j)) ys) t
  | start {s u t ys}
      (boundary : LookupStart.X86_64.Boundary auth (c.start u))
      (child : LookupStart.X86_64.Execution (c.start u) ys t)
      (safe : LookupStart.X86_64.Protected auth (c.start u) ys t)
      (races : LookupStart.X86_64.RaceFree auth (c.start u) ys t)
      (settled : LookupStart.X86_64.Settlement auth (c.start u) ys t) :
      ChildSafety auth c .start s (.start (localTrace initial l.scratch.base l.state i .start) ys) t
  | advance (k : Fin 4) {s u t ys}
      (boundary : LookupAdvance.X86_64.Boundary auth (c.advance k u))
      (child : LookupAdvance.X86_64.Execution (c.advance k u) ys t)
      (safe : LookupAdvance.X86_64.Protected auth (c.advance k u) ys t)
      (races : LookupAdvance.X86_64.RaceFree auth (c.advance k u) ys t)
      (settled : LookupAdvance.X86_64.Settlement auth (c.advance k u) ys t) :
      ChildSafety auth c (.advance k.val) s (.advance (localTrace initial l.scratch.base l.state i (.advance k.val)) ys) t

theorem children {e} (h : Audit auth c op s e t) : ChildSafety auth c op s e t := by
  cases h with
  | body inside _ => exact .body inside
  | @retire r _ u _ _ _ _ _ _ en child =>
    have checked := X86_64.discv5_request_end.equal
    exact .retire r en child (checked.memorySafety.2 _ _ _ _ _ _ auth (c.retire r u) en _ _ child)
      (checked.concurrency _ _ _ _ _ _ auth (c.retire r u) en _ _ child) (checked.effects _ _ _ _ _ _ auth (c.retire r u) en _ _ child)
  | @ping j _ u _ _ _ _ _ _ en child =>
    have checked := X86_64.discv5_request_start.equal
    exact .ping j en child (checked.memorySafety.2 _ _ _ _ _ auth (c.ping j u) en _ _ child)
      (checked.concurrency _ _ _ _ _ auth (c.ping j u) en _ _ child) (checked.effects _ _ _ _ _ auth (c.ping j u) en _ _ child)
  | @start _ u _ _ _ _ _ _ en child =>
    have checked := X86_64.discv5_lookup_start.equal
    exact .start en child (checked.memorySafety.2 _ _ _ _ _ _ auth (c.start u) en _ _ child)
      (checked.concurrency _ _ _ _ _ _ auth (c.start u) en _ _ child) (checked.effects _ _ _ _ _ _ auth (c.start u) en _ _ child)
  | @advance k _ u _ _ _ _ _ _ en child =>
    have checked := X86_64.discv5_lookup_advance.equal
    exact .advance k en child (checked.memorySafety.2 _ _ _ _ _ _ auth (c.advance k u) en _ _ child)
      (checked.concurrency _ _ _ _ _ _ auth (c.advance k u) en _ _ child) (checked.effects _ _ _ _ _ _ auth (c.advance k u) en _ _ child)

structure Protected (auth : MsgFinish.X86_64.Authority) (c : Driver l i b allocated code initial) (es : List Event) (v : Cpu) : Prop where
  audited : Chain (Audit auth c) (route i allocated) initial es v
  localOps : Every (Authorized l (callerCode initial).Contains) (locals es)
  mapped : ∀ op ∈ locals es, SendMessage.X86_64.Fetches op auth.executable ∧
      Covers auth.readable op.read ∧ Covers auth.writable op.write
  calls : Chain (ChildSafety auth c) (route i allocated) initial es v
  extent : depth l = 4328

theorem protection (g : Boundary auth c) {es} (run : Execution c es t) :
    Protected auth c es t := by
  have chain := (g.env.complete.2 _ _ run).1
  refine ⟨chain,local_safe g.env run,local_mapped g run,
    chain.map (fun _ _ _ _ h => children h),?_⟩
  rw [depth_eq,g.env.origin.arch]

structure RaceFree (auth : MsgFinish.X86_64.Authority) (c : Driver l i b allocated code initial) (es : List Event) (v : Cpu) : Prop where
  text : ∀ q, code q → (byteView v.mem).read8 q = (byteView initial.mem).read8 q
  protectedOps : Protected auth c es v
  isolated : ∀ read write, Compatible l code read write →
    (∀ q, code q → ¬ write q) ∧
    (∀ q, privateByte l q → ¬ read q ∧ ¬ write q) ∧
    LookupStart.Compatible l (borrow l code) read write ∧
    Reply.Compatible (pingLayout l) (borrow l code) read write ∧
    LookupAdvance.Compatible (advanceLayout l) (borrow l code) read write
  localOps : ∀ read write, Compatible l code read write →
    ∀ op ∈ locals es, SendMessage.X86_64.Fetches op (fun q => ¬ write q) ∧
      Covers (fun q => ¬ write q) op.read ∧ Covers (fun q => ¬read q ∧ ¬write q) op.write

theorem race_free (g : Boundary auth c) {es} (run : Execution c es t) :
    RaceFree auth c es t := by
  refine ⟨(g.env.complete.2 _ _ run).2.1.2,protection g run,
    fun _ _ peer => ⟨peer.shared,peer.separate,peer.children⟩,fun _ _ => local_private g run⟩

structure Settlement (auth : MsgFinish.X86_64.Authority) (c : Driver l i b allocated code initial) (es : List Event) (v : Cpu) : Prop where
  calls : Chain (ChildSafety auth c) (route i allocated) initial es v
  order : (route i allocated).filterMap (Op.action i) = reference i allocated
  selected : ∀ j, oldest i NodeFind.slotCount = some j → First i NodeFind.slotCount j
  finalState : Result l code b i allocated (byteView initial.mem) (byteView v.mem)

theorem settled (g : Boundary auth c) {es} (run : Execution c es t) :
    Settlement auth c es t :=
  ⟨(protection g run).calls,route_order i allocated,fun _ h => selected_first h,
    (g.env.complete.2 _ _ run).2.2⟩

end Discv5.Timers.X86_64
