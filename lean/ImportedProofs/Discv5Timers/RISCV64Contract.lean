import ImportedProofs.Discv5Timers.RISCV64Cost

noncomputable section
namespace Discv5.Timers.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view Access advanceData)
open Discv5.NodeAdd.RISCV64 (Kept branchState)

open SendMessage (Layout)
open RequestDispatch
open LookupAdvance (Unchanged)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.LogDistance.RISCV64 (link)

set_option maxRecDepth 38000
set_option maxHeartbeats 3800000

open PacketEncode.RISCV64 (fixedRegs)
open RequestDispatch.RISCV64 (Known)
open Discv5.Bucket.RISCV64 (pushState savedGpr)

variable {p : Placement} {base : Word} {l : Layout} {i : Input} {b : Calls} {allocated : Bool} {code : Word → Prop} {initial s t u : Machine}
variable {op : Op} {j : Nat} {c : Driver p base l i b allocated code initial}

open Discv5.Bucket.RISCV64 (stack Frame)
open RequestDispatch.RISCV64 (Linear)

open SendMessage (Every Covers)
open Discv5.LogDistance.RISCV64 (Site)

structure Links : Prop where
  retire : Equal RequestEnd.RISCV64.requirements
  ping : Equal RequestStart.RISCV64.requirements
  start : Equal LookupStart.RISCV64.requirements
  advance : Equal LookupAdvance.RISCV64.requirements
  targets : ∀ k ∈ sites, callSiteMatches k = true

theorem links : Links :=
  ⟨RISCV64.discv5_request_end.equal,
    RISCV64.discv5_request_start.equal,
    RISCV64.discv5_lookup_start.equal,
    RISCV64.discv5_lookup_advance.equal,fun _ h => every_call_site_exact h⟩

inductive ChildSafety (c : Driver p base l i b allocated code initial) :
    Op → Machine → Event → Machine → Prop where
  | body {s t op} (inside : internal op) :
      ChildSafety c op s (.body (localTrace initial base l.scratch.base l.state i op)) t
  | retire (r : Fin 32) {s u t ys}
      (boundary : RequestEnd.RISCV64.Boundary (c.retire r u))
      (child : RequestEnd.RISCV64.Execution (c.retire r u) ys t)
      (safe : RequestEnd.RISCV64.Protected (c.retire r u) ys t)
      (races : RequestEnd.RISCV64.RaceFree (c.retire r u) ys t)
      (settled : RequestEnd.RISCV64.Settlement (c.retire r u) ys t) :
      ChildSafety c (.retire r.val) s (.retire (localTrace initial base l.scratch.base l.state i (.retire r.val)) ys) t
  | ping (j : Nat) {s u t ys}
      (boundary : RequestStart.RISCV64.Boundary (c.ping j u))
      (child : RequestStart.RISCV64.Execution (c.ping j u) ys t)
      (safe : RequestStart.RISCV64.Protected (c.ping j u) ys t)
      (races : RequestStart.RISCV64.RaceFree (c.ping j u) ys t)
      (settled : RequestStart.RISCV64.Settlement (c.ping j u) ys t) :
      ChildSafety c (.ping j) s (.ping (localTrace initial base l.scratch.base l.state i (.ping j)) ys) t
  | start {s u t ys}
      (boundary : LookupStart.RISCV64.Boundary (c.start u))
      (child : LookupStart.RISCV64.Execution (c.start u) ys t)
      (safe : LookupStart.RISCV64.Protected (c.start u) ys t)
      (races : LookupStart.RISCV64.RaceFree (c.start u) ys t)
      (settled : LookupStart.RISCV64.Settlement (c.start u) ys t) :
      ChildSafety c .start s (.start (localTrace initial base l.scratch.base l.state i .start) ys) t
  | advance (k : Fin 4) {s u t ys}
      (boundary : LookupAdvance.RISCV64.Boundary (c.advance k u))
      (child : LookupAdvance.RISCV64.Execution (c.advance k u) ys t)
      (safe : LookupAdvance.RISCV64.Protected (c.advance k u) ys t)
      (races : LookupAdvance.RISCV64.RaceFree (c.advance k u) ys t)
      (settled : LookupAdvance.RISCV64.Settlement (c.advance k u) ys t) :
      ChildSafety c (.advance k.val) s (.advance (localTrace initial base l.scratch.base l.state i (.advance k.val)) ys) t

theorem children {e} (h : Audit c op s e t) : ChildSafety c op s e t := by
  cases h with
  | body inside _ => exact .body inside
  | @retire r _ u _ _ _ _ _ _ en child =>
    have checked := RISCV64.discv5_request_end.equal
    exact .retire r en child (checked.memorySafety.2 _ _ _ _ _ _ _ _ (c.retire r u) en _ _ child)
      (checked.concurrency _ _ _ _ _ _ _ _ (c.retire r u) en _ _ child) (checked.effects _ _ _ _ _ _ _ _ (c.retire r u) en _ _ child)
  | @ping j _ u _ _ _ _ _ _ en child =>
    have checked := RISCV64.discv5_request_start.equal
    exact .ping j en child (checked.memorySafety.2 _ _ _ _ _ _ _ (c.ping j u) en _ _ child)
      (checked.concurrency _ _ _ _ _ _ _ (c.ping j u) en _ _ child) (checked.effects _ _ _ _ _ _ _ (c.ping j u) en _ _ child)
  | @start _ u _ _ _ _ _ _ en child =>
    have checked := RISCV64.discv5_lookup_start.equal
    exact .start en child (checked.memorySafety.2 _ _ _ _ _ _ _ _ (c.start u) en _ _ child)
      (checked.concurrency _ _ _ _ _ _ _ _ (c.start u) en _ _ child) (checked.effects _ _ _ _ _ _ _ _ (c.start u) en _ _ child)
  | @advance k _ u _ _ _ _ _ _ en child =>
    have checked := RISCV64.discv5_lookup_advance.equal
    exact .advance k en child (checked.memorySafety.2 _ _ _ _ _ _ _ _ (c.advance k u) en _ _ child)
      (checked.concurrency _ _ _ _ _ _ _ _ (c.advance k u) en _ _ child) (checked.effects _ _ _ _ _ _ _ _ (c.advance k u) en _ _ child)

structure Protected (c : Driver p base l i b allocated code initial) (es : List Event) (v : Machine) : Prop where
  audited : Chain (Audit c) (route i allocated) initial es v
  localOps : Every (Authorized l (callerCode base).Contains) (locals es)
  mapped : ∀ op ∈ locals es, SendMessage.RISCV64.Fetches op p.executable ∧
      Covers p.readable op.read ∧ Covers p.writable op.write
  calls : Chain (ChildSafety c) (route i allocated) initial es v
  extent : depth l = 4624

theorem protection (g : Boundary c) {es} (run : Execution c es t) :
    Protected c es t := by
  have chain := (g.env.complete.2 _ _ run).1
  refine ⟨chain,local_safe g.env run,local_mapped g run,
    chain.map (fun _ _ _ _ h => children h),?_⟩
  rw [depth_eq,g.env.origin.arch]

structure RaceFree (c : Driver p base l i b allocated code initial) (es : List Event) (v : Machine) : Prop where
  text : ∀ q, code q → (ramView p v).read8 q = (ramView p initial).read8 q
  protectedOps : Protected c es v
  isolated : ∀ read write, Compatible l code read write →
    (∀ q, code q → ¬ write q) ∧
    (∀ q, privateByte l q → ¬ read q ∧ ¬ write q) ∧
    LookupStart.Compatible l (borrow l code) read write ∧
    Reply.Compatible (pingLayout l) (borrow l code) read write ∧
    LookupAdvance.Compatible (advanceLayout l) (borrow l code) read write
  localOps : ∀ read write, Compatible l code read write →
    ∀ op ∈ locals es, SendMessage.RISCV64.Fetches op (fun q => ¬ write q) ∧
      Covers (fun q => ¬ write q) op.read ∧ Covers (fun q => ¬read q ∧ ¬write q) op.write

theorem race_free (g : Boundary c) {es} (run : Execution c es t) :
    RaceFree c es t := by
  refine ⟨(g.env.complete.2 _ _ run).2.1.2,protection g run,
    fun _ _ peer => ⟨peer.shared,peer.separate,peer.children⟩,fun _ _ => local_private g run⟩

structure Settlement (c : Driver p base l i b allocated code initial) (es : List Event) (v : Machine) : Prop where
  calls : Chain (ChildSafety c) (route i allocated) initial es v
  order : (route i allocated).filterMap (Op.action i) = reference i allocated
  selected : ∀ j, oldest i NodeFind.slotCount = some j → First i NodeFind.slotCount j
  finalState : Result l code b i allocated (ramView p initial) (ramView p v)

theorem settled (g : Boundary c) {es} (run : Execution c es t) :
    Settlement c es t :=
  ⟨(protection g run).calls,route_order i allocated,fun _ h => selected_first h,
    (g.env.complete.2 _ _ run).2.2⟩

end Discv5.Timers.RISCV64
