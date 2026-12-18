import ImportedProofs.Discv5Timers.ARM64Cost

noncomputable section
namespace Discv5.Timers.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation)

open SendMessage (Layout)
open RequestDispatch
open LookupAdvance (Unchanged)


set_option maxRecDepth 38000
set_option maxHeartbeats 3800000

open PacketEncode.ARM64 (fixedRegs)
open Discv5.Bucket.ARM64 (pushed)

variable {l : Layout} {i : Input} {b : Calls} {allocated : Bool} {code : Word → Prop} {initial s t u : State}
variable {op : Op} {j : Nat} {c : Driver l i b allocated code initial}

open Discv5.Bucket.ARM64 (stack savedBytes saved_length setupTrace)

open SendMessage (Every Covers)

structure Links : Prop where
  retire : Equal RequestEnd.ARM64.requirements
  ping : Equal RequestStart.ARM64.requirements
  start : Equal LookupStart.ARM64.requirements
  advance : Equal LookupAdvance.ARM64.requirements
  targets : ∀ k : Site, linkedCall k = true

theorem links : Links :=
  ⟨ARM64.discv5_request_end.equal,
    ARM64.discv5_request_start.equal,
    ARM64.discv5_lookup_start.equal,
    ARM64.discv5_lookup_advance.equal,every_call_linked⟩

inductive ChildSafety (c : Driver l i b allocated code initial) :
    Op → State → Event → State → Prop where
  | body {s t op} (inside : internal op) :
      ChildSafety c op s (.body (localTrace initial l.scratch.base l.state i op)) t
  | retire (r : Fin 32) {s u t ys}
      (boundary : RequestEnd.ARM64.Boundary (c.retire r u))
      (child : RequestEnd.ARM64.Execution (c.retire r u) ys t)
      (safe : RequestEnd.ARM64.Protected (c.retire r u) ys t)
      (races : RequestEnd.ARM64.RaceFree (c.retire r u) ys t)
      (settled : RequestEnd.ARM64.Settlement (c.retire r u) ys t) :
      ChildSafety c (.retire r.val) s (.retire (localTrace initial l.scratch.base l.state i (.retire r.val)) ys) t
  | ping (j : Nat) {s u t ys}
      (boundary : RequestStart.ARM64.Boundary (c.ping j u))
      (child : RequestStart.ARM64.Execution (c.ping j u) ys t)
      (safe : RequestStart.ARM64.Protected (c.ping j u) ys t)
      (races : RequestStart.ARM64.RaceFree (c.ping j u) ys t)
      (settled : RequestStart.ARM64.Settlement (c.ping j u) ys t) :
      ChildSafety c (.ping j) s (.ping (localTrace initial l.scratch.base l.state i (.ping j)) ys) t
  | start {s u t ys}
      (boundary : LookupStart.ARM64.Boundary (c.start u))
      (child : LookupStart.ARM64.Execution (c.start u) ys t)
      (safe : LookupStart.ARM64.Protected (c.start u) ys t)
      (races : LookupStart.ARM64.RaceFree (c.start u) ys t)
      (settled : LookupStart.ARM64.Settlement (c.start u) ys t) :
      ChildSafety c .start s (.start (localTrace initial l.scratch.base l.state i .start) ys) t
  | advance (k : Fin 4) {s u t ys}
      (boundary : LookupAdvance.ARM64.Boundary (c.advance k u))
      (child : LookupAdvance.ARM64.Execution (c.advance k u) ys t)
      (safe : LookupAdvance.ARM64.Protected (c.advance k u) ys t)
      (races : LookupAdvance.ARM64.RaceFree (c.advance k u) ys t)
      (settled : LookupAdvance.ARM64.Settlement (c.advance k u) ys t) :
      ChildSafety c (.advance k.val) s (.advance (localTrace initial l.scratch.base l.state i (.advance k.val)) ys) t

theorem children {e} (h : Audit c op s e t) : ChildSafety c op s e t := by
  cases h with
  | body inside _ => exact .body inside
  | @retire r _ u _ _ _ _ _ _ en child =>
    have checked := ARM64.discv5_request_end.equal
    exact .retire r en child (checked.memorySafety.2 _ _ _ _ _ _ (c.retire r u) en _ _ child)
      (checked.concurrency _ _ _ _ _ _ (c.retire r u) en _ _ child) (checked.effects _ _ _ _ _ _ (c.retire r u) en _ _ child)
  | @ping j _ u _ _ _ _ _ _ en child =>
    have checked := ARM64.discv5_request_start.equal
    exact .ping j en child (checked.memorySafety.2 _ _ _ _ _ (c.ping j u) en _ _ child)
      (checked.concurrency _ _ _ _ _ (c.ping j u) en _ _ child) (checked.effects _ _ _ _ _ (c.ping j u) en _ _ child)
  | @start _ u _ _ _ _ _ _ en child =>
    have checked := ARM64.discv5_lookup_start.equal
    exact .start en child (checked.memorySafety.2 _ _ _ _ _ _ (c.start u) en _ _ child)
      (checked.concurrency _ _ _ _ _ _ (c.start u) en _ _ child) (checked.effects _ _ _ _ _ _ (c.start u) en _ _ child)
  | @advance k _ u _ _ _ _ _ _ en child =>
    have checked := ARM64.discv5_lookup_advance.equal
    exact .advance k en child (checked.memorySafety.2 _ _ _ _ _ _ (c.advance k u) en _ _ child)
      (checked.concurrency _ _ _ _ _ _ (c.advance k u) en _ _ child) (checked.effects _ _ _ _ _ _ (c.advance k u) en _ _ child)

structure Protected (c : Driver l i b allocated code initial) (es : List Event) (v : State) : Prop where
  audited : Chain (Audit c) (route i allocated) initial es v
  localOps : Every (Authorized l (callerCode initial).Contains) (locals es)
  mapped : ∀ op ∈ locals es, SendMessage.ARM64.Fetches op (fun q => initial.mem.canExec q 1 = true) ∧
      Covers (fun q => initial.mem.canRead q 1 = true) op.read ∧ Covers (fun q => initial.mem.canWrite q 1 = true) op.write
  calls : Chain (ChildSafety c) (route i allocated) initial es v
  extent : depth l = 4464

theorem protection (g : Boundary c) {es} (run : Execution c es t) :
    Protected c es t := by
  have chain := (g.env.complete.2 _ _ run).1
  refine ⟨chain,local_safe g.env run,local_mapped g run,
    chain.map (fun _ _ _ _ h => children h),?_⟩
  rw [depth_eq,g.env.origin.arch]

structure RaceFree (c : Driver l i b allocated code initial) (es : List Event) (v : State) : Prop where
  text : ∀ q, code q → v.mem.read8 q = initial.mem.read8 q
  protectedOps : Protected c es v
  isolated : ∀ read write, Compatible l code read write →
    (∀ q, code q → ¬ write q) ∧
    (∀ q, privateByte l q → ¬ read q ∧ ¬ write q) ∧
    LookupStart.Compatible l (borrow l code) read write ∧
    Reply.Compatible (pingLayout l) (borrow l code) read write ∧
    LookupAdvance.Compatible (advanceLayout l) (borrow l code) read write
  localOps : ∀ read write, Compatible l code read write →
    ∀ op ∈ locals es, SendMessage.ARM64.Fetches op (fun q => ¬ write q) ∧
      Covers (fun q => ¬ write q) op.read ∧ Covers (fun q => ¬read q ∧ ¬write q) op.write

theorem race_free (g : Boundary c) {es} (run : Execution c es t) :
    RaceFree c es t := by
  refine ⟨(g.env.complete.2 _ _ run).2.1.2,protection g run,
    fun _ _ peer => ⟨peer.shared,peer.separate,peer.children⟩,fun _ _ => local_private g run⟩

structure Settlement (c : Driver l i b allocated code initial) (es : List Event) (v : State) : Prop where
  calls : Chain (ChildSafety c) (route i allocated) initial es v
  order : (route i allocated).filterMap (Op.action i) = reference i allocated
  selected : ∀ j, oldest i NodeFind.slotCount = some j → First i NodeFind.slotCount j
  finalState : Result l code b i allocated initial.mem v.mem

theorem settled (g : Boundary c) {es} (run : Execution c es t) :
    Settlement c es t :=
  ⟨(protection g run).calls,route_order i allocated,fun _ h => selected_first h,
    (g.env.complete.2 _ _ run).2.2⟩

end Discv5.Timers.ARM64
