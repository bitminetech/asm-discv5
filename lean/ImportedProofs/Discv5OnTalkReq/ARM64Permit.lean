import ImportedProofs.Discv5OnTalkReq.Permissions
import ImportedProofs.Discv5OnTalkReq.ARM64Guard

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

open SendMessage (Covers Every)
variable {c : SendMessage.ARM64.Context l i (Reply.loan l (loan l code))} {xs : List ReqidOut.ARM64.Access} {ys : Reply.ARM64.Trace} {v : State} {e : Trace}

structure Entry (id : Id) (c : SendMessage.ARM64.Context l i (Reply.loan l (loan l code))) (initial : State) : Prop where
  env : Interface id c initial
  fetch : ∀ q, (callerCode initial).Contains q → (fun q => initial.mem.canExec q 1 = true) q
  data : ∀ q, localByte l id q → (fun q => initial.mem.canRead q 1 = true) q ∧ (fun q => initial.mem.canWrite q 1 = true) q

def wrapper (e : Trace) := e.save ++ e.setup ++ e.restore

theorem local_safe (g : Interface id c initial) (run : Execution c initial e v) :
    Every (Authorized l id (callerCode initial).Contains) (wrapper e) := by
  obtain ⟨_,_,path⟩ := (decompose g run).1
  rw [wrapper,path.pre,path.setup,path.post]
  exact checked g.origin

theorem local_private {read write} (g : Interface id c initial) (run : Execution c initial e v)
    (peer : Compatible l code read write) :
    ∀ op ∈ wrapper e, SendMessage.ARM64.Fetches op (fun q => ¬ write q) ∧
      Covers (fun q => ¬ write q) op.read ∧ Covers (fun q => ¬read q ∧ ¬write q) op.write := by
  intro op used
  have safe := (local_safe g run).member used
  have avoid (q) (h : localByte l id q) := peer.separate q
    (h.elim Or.inl (fun x => x.elim private_stack (fun eq => eq.symm ▸
      private_scratch (g.origin.space.inner.source.2 _ g.origin.space.last))))
  exact ⟨fun n hn => peer.shared _ (g.origin.image _ (safe.fetch n hn)),
    safe.read.inside.map (fun q h => (avoid q h).2),safe.write.inside.map avoid⟩

theorem local_mapped (g : Entry id c initial) (run : Execution c initial e v) :
    ∀ op ∈ wrapper e, SendMessage.ARM64.Fetches op (fun q => initial.mem.canExec q 1 = true) ∧
      Covers (fun q => initial.mem.canRead q 1 = true) op.read ∧ Covers (fun q => initial.mem.canWrite q 1 = true) op.write := by
  intro op used
  have safe := (local_safe g.env run).member used
  exact ⟨fun n hn => g.fetch _ (safe.fetch n hn),
    safe.read.inside.map (fun q h => (g.data q h).1),
    safe.write.inside.map (fun q h => (g.data q h).2)⟩

def ChildSafe (l : Layout) (code : Address → Prop) (ev : ReqidOut.ARM64.Access) :=
  (∀ n < 4, code (ev.pc + BitVec.ofNat 64 n)) ∧
    Covers (privateByte l) ev.read ∧ Covers (privateByte l) ev.write

theorem child_safe (g : Interface id c initial) (run : Execution c initial e v) :
    ∀ ev ∈ e.finish, ReqidOut.ARM64.Granted (first initial) ev ∧ ChildSafe l code ev := by
  obtain ⟨_,_,path⟩ := (decompose g run).1
  have o := g.origin
  have entry := o.enter g.finish
  intro ev listed
  have ok := (links.finish.memorySafety (first initial) _ _ entry path.finish).1 ev listed
  refine ⟨ok,?_,?_,?_⟩
  · intro n hn
    rcases ok.2.1 n hn with hit|hit
    · exact g.finish.text _ (by simp) _ hit
    · exact g.finish.text _ (by simp) _ hit
  · intro q n eq j hj
    rcases (ok.2.2.1 q n eq).2 j hj with h|h|h
    · exact private_scratch (o.args.scratch_in o.space h)
    · exact private_scratch (o.args.metadata o.space h)
    · exact private_stack (o.args.stack_in o.space h)
  · intro q n eq j hj
    rcases (ok.2.2.2 q n eq).2 j hj with h|h
    · exact private_scratch (o.args.scratch_out o.space h)
    · exact private_stack (o.args.stack_in o.space h)

end Discv5.OnTalkReq.ARM64
