import ImportedProofs.Discv5Reply.Permissions
import ImportedProofs.Discv5RequestStart.ARM64Child
namespace Discv5.RequestStart.ARM64
open RequestDispatch
open Reply (upper)
open RequestDispatch.ARM64
open SendMessage (Layout Input Word)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {a : Args} {code : Address → Prop}
variable {initial s t : State}
variable {j : Fin 32}

variable {c : Driver l i a code initial}

open Reply (Compatible privateByte)
open SendMessage (Covers Every)

theorem ResultState.text (h : ResultState l i a code initial t)
    (o : Start l i a code initial) :
    ∀ q, code q → t.mem.read8 q = initial.mem.read8 q := by
  rcases h.effect with ⟨_,save⟩|⟨_,allocation⟩
  · exact save_text o.space save
  · exact allocation.text

structure Protected (c : Driver l i a code initial) (es : List Event) (v : State) : Prop where
  audited : Chain (Audit c) (script l initial.mem) initial es v
  localOps : Every (Authorized l (callerCode initial).Contains) (locals es)
  mapped : ∀ op ∈ locals es, SendMessage.ARM64.Fetches op (fun q => initial.mem.canExec q 1 = true) ∧
      Covers (fun q => initial.mem.canRead q 1 = true) op.read ∧ Covers (fun q => initial.mem.canWrite q 1 = true) op.write
  calls : Chain (ChildSafety c) (script l initial.mem) initial es v
  depth : l.depth + (upper l).bytes = 4176
  extent : l.stack.bytes + (upper l).bytes = 4176

theorem protection (g : Boundary c) {es} (run : Execution c es t) :
    Protected c es t := by
  have chain := (g.env.complete.2 _ _ run).1
  refine ⟨chain,local_safe g.env run,local_mapped g run,
    chain.map (fun _ _ _ _ h => children h),?_,?_⟩
  · rw [Layout.depth_exact,Reply.upper,g.env.origin.arch]
    rfl
  · rw [Layout.stack,Layout.depth_exact,Reply.upper,Layout.linkBytes,g.env.origin.arch]
    rfl

structure RaceFree (c : Driver l i a code initial) (es : List Event) (v : State) : Prop where
  text : ∀ q, code q → v.mem.read8 q = initial.mem.read8 q
  protectedOps : Protected c es v
  isolated : ∀ read write, Compatible l code read write →
    (∀ q, code q → ¬ write q) ∧
    (∀ q, privateByte l q → ¬ read q ∧ ¬ write q) ∧
    ∀ j, SendMessage.Compatible (selectSlot l j) (Reply.loan l code) read write
  localOps : ∀ read write, Compatible l code read write →
    ∀ op ∈ locals es, SendMessage.ARM64.Fetches op (fun q => ¬ write q) ∧
      Covers (fun q => ¬ write q) op.read ∧ Covers (fun q => ¬read q ∧ ¬write q) op.write

theorem race_free (g : Boundary c) {es} (run : Execution c es t) :
    RaceFree c es t := by
  refine ⟨(g.env.complete.2 _ _ run).2.text g.env.origin,protection g run,
    fun _ _ peer => ⟨peer.shared,peer.separate,?_⟩,fun _ _ => local_private g run⟩
  exact fun _ => ⟨peer.child.shared,peer.child.exclusive⟩


end Discv5.RequestStart.ARM64
