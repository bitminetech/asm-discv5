import ImportedProofs.Discv5OnPong.ARM64Child
namespace Discv5.OnPong.ARM64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {n j : Nat} {q : Address}

variable {c : Driver l i d code initial}

open Reply (upper)
open SendMessage (Every Covers)

structure Protected (c : Driver l i d code initial) (es : List Event) (v : State) : Prop where
  audited : Chain (Audit c) (route i d) initial es v
  localOps : Every (Authorized l (callerCode initial).Contains) (locals es)
  mapped : ∀ op ∈ locals es, SendMessage.ARM64.Fetches op (fun q => initial.mem.canExec q 1 = true) ∧
      Covers (fun q => initial.mem.canRead q 1 = true) op.read ∧ Covers (fun q => initial.mem.canWrite q 1 = true) op.write
  calls : Chain (ChildSafety c) (route i d) initial es v
  depth : l.depth + (upper l).bytes + (LookupAdvance.outer l).bytes + (LookupStart.own l).bytes + (own l).bytes = 4464
  extent : l.stack.bytes + (upper l).bytes + (LookupAdvance.outer l).bytes + (LookupStart.own l).bytes + (own l).bytes = 4464

theorem protection (g : Boundary c) {es} (run : Execution c es t) :
    Protected c es t := by
  have chain := (g.env.complete.2 _ _ run).1
  refine ⟨chain,local_safe g.env run,local_mapped g run,
    chain.map (fun _ _ _ _ h => children h),?_,?_⟩
  · rw [Layout.depth_exact,Reply.upper,LookupAdvance.outer,LookupStart.own,own,g.env.origin.arch]
    rfl
  · rw [Layout.stack,Layout.depth_exact,Reply.upper,LookupAdvance.outer,LookupStart.own,own,Layout.linkBytes,g.env.origin.arch]
    rfl

structure RaceFree (c : Driver l i d code initial) (es : List Event) (v : State) : Prop where
  text : ∀ q, code q → v.mem.read8 q = initial.mem.read8 q
  protectedOps : Protected c es v
  isolated : ∀ read write, Compatible l code read write →
    (∀ q, code q → ¬ write q) ∧
    (∀ q, privateByte l q → ¬ read q ∧ ¬ write q) ∧
    LookupStart.Compatible l (borrow l code) read write ∧
    Reply.Compatible (sendLayout l) (borrow l code) read write
  localOps : ∀ read write, Compatible l code read write →
    ∀ op ∈ locals es, SendMessage.ARM64.Fetches op (fun q => ¬ write q) ∧
      Covers (fun q => ¬ write q) op.read ∧ Covers (fun q => ¬read q ∧ ¬write q) op.write

theorem race_free (g : Boundary c) {es} (run : Execution c es t) :
    RaceFree c es t := by
  refine ⟨(g.env.ranges run).2,protection g run,
    fun _ _ peer => ⟨peer.shared,peer.separate,peer.retire,peer.request⟩,fun _ _ => local_private g run⟩


end Discv5.OnPong.ARM64
