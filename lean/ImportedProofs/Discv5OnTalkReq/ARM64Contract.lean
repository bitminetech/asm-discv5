import ImportedProofs.Discv5OnTalkReq.ARM64Permit

namespace Discv5.OnTalkReq.ARM64
open SendMessage (Layout Input Word)
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {id : Id} {code : Address → Prop}
variable {initial s t : State}

open SendMessage (Every Covers)
variable {c : SendMessage.ARM64.Context l i (Reply.loan l (loan l code))} {xs : List ReqidOut.ARM64.Access} {ys : Reply.ARM64.Trace} {v : State} {e : Trace}

structure Protected (id : Id) (c : SendMessage.ARM64.Context l i (Reply.loan l (loan l code))) (initial v : State) (e : Trace) : Prop where
  localOps : Every (Authorized l id (callerCode initial).Contains) (wrapper e)
  mapped :
    ∀ op ∈ wrapper e, SendMessage.ARM64.Fetches op (fun q => initial.mem.canExec q 1 = true) ∧
      Covers (fun q => initial.mem.canRead q 1 = true) op.read ∧ Covers (fun q => initial.mem.canWrite q 1 = true) op.write
  finish : ∀ ev ∈ e.finish, ReqidOut.ARM64.Granted (first initial) ev ∧ ChildSafe l code ev
  send : ∃ t z, Path id c initial e t z v ∧ Reply.ARM64.Protected c (second initial.pc t) z e.send
  depth : l.depth + (Reply.upper l).bytes + (outer l).bytes = 4272

theorem protection (h : Entry id c initial) (run : Execution c initial e v) :
    Protected id c initial v e := by
  obtain ⟨u,z,path⟩ := (decompose h.env run).1
  refine ⟨local_safe h.env run,local_mapped h run,child_safe h.env run,
    ⟨u,z,path,(links.send.memorySafety.2 l i (response id) (loan l code) c _ path.entry _ _ path.send)⟩,?_⟩
  rw [Layout.depth_exact,outer,Reply.upper,h.env.origin.arch]
  rfl

structure RaceFree (id : Id) (c : SendMessage.ARM64.Context l i (Reply.loan l (loan l code))) (initial v : State) (e : Trace) : Prop where
  text : ∀ q, code q → v.mem.read8 q = initial.mem.read8 q
  localOps : ∀ read write, Compatible l code read write →
    ∀ op ∈ wrapper e, SendMessage.ARM64.Fetches op (fun q => ¬ write q) ∧
      Covers (fun q => ¬ write q) op.read ∧ Covers (fun q => ¬read q ∧ ¬write q) op.write
  finish : ∀ read write, Compatible l code read write →
    ∀ op ∈ e.finish, (∀ n < 4, ¬write (op.pc + BitVec.ofNat 64 n)) ∧
      Covers (fun q => ¬ write q) op.read ∧ Covers (fun q => ¬read q ∧ ¬write q) op.write
  send : ∃ t z, Path id c initial e t z v ∧ Reply.ARM64.RaceFree c (second initial.pc t) z e.send ∧
    ∀ read write, Compatible l code read write → Reply.Compatible l (loan l code) read write

theorem race_free (h : Entry id c initial) (run : Execution c initial e v) :
    RaceFree id c initial v e := by
  obtain ⟨⟨u,z,path⟩,_,_,text⟩ := decompose h.env run
  refine ⟨text,fun _ _ p => local_private h.env run p,?_,
    ⟨u,z,path,links.send.concurrency l i (response id) (loan l code) c _ path.entry _ _ path.send,fun _ _ peer => peer.child⟩⟩
  intro read write peer op used
  obtain ⟨_,fetch,reads,writes⟩ := child_safe h.env run op used
  exact ⟨fun j hj => peer.shared _ (fetch j hj),
    reads.map (fun q h => (peer.separate q h).2),writes.map peer.separate⟩

theorem terminates (h : Entry id c initial) :
    (∃ e v, Execution c initial e v) ∧
    (∃ t xs w ws, ReqidOut.ARM64.Completed (first initial) t xs ∧ MsgFinish.ARM64.Completed (Reply.ARM64.first (second initial.pc t)) w ws ∧
      ∀ e v, Execution c initial e v → e.steps ≤ 22 + 111 + (20 + 6500 + SendMessage.ARM64.instructionBound c (Reply.ARM64.sendCall (second initial.pc t).pc w))) :=
  ⟨run_whole h.env,bounded h.env⟩

end Discv5.OnTalkReq.ARM64
