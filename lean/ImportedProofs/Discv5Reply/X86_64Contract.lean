import ImportedProofs.Discv5Reply.X86_64Permit

namespace Discv5.Reply.X86_64
open SendMessage (Layout Input Word)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}

open SendMessage (Every Covers)
variable {c : SendMessage.X86_64.Context l i (loan l code)} {xs : List MsgFinish.X86_64.Access} {ys : List SendMessage.X86_64.Event} {v : Cpu} {e : Trace}

structure Protected (auth : MsgFinish.X86_64.Authority) (c : SendMessage.X86_64.Context l i (loan l code)) (initial v : Cpu) (e : Trace) : Prop where
  localOps : Every (Authorized l (callerCode initial).Contains) (wrapper e)
  mapped :
    ∀ op ∈ wrapper e, SendMessage.X86_64.Fetches op auth.executable ∧
      Covers auth.readable op.read ∧ Covers auth.writable op.write
  finish : ∀ ev ∈ e.finish, MsgFinish.X86_64.Granted auth (first initial) ev ∧ ChildSafe l code ev
  send : ∃ t z, Path c initial e t z v ∧ SendMessage.X86_64.Protected c (sendCall initial.rip t) e.send
  depth : l.depth + (upper l).bytes = 4112

theorem protection (h : Entry auth r c initial) (run : Execution c initial e v) :
    Protected auth c initial v e := by
  obtain ⟨u,z,path⟩ := (decompose h.env run).1
  refine ⟨local_safe h.env run,local_mapped h run,child_safe h.env run,
    ⟨u,z,path,(links.send.memorySafety.2 l i (loan l code) c _ path.entry _ _ path.send)⟩,?_⟩
  rw [Layout.depth_exact,upper,h.env.origin.arch]
  rfl

structure RaceFree (c : SendMessage.X86_64.Context l i (loan l code)) (initial v : Cpu) (e : Trace) : Prop where
  text : ∀ q, code q → (byteView v.mem).read8 q = (byteView initial.mem).read8 q
  localOps : ∀ read write, Compatible l code read write →
    ∀ op ∈ wrapper e, SendMessage.X86_64.Fetches op (fun q => ¬ write q) ∧
      Covers (fun q => ¬ write q) op.read ∧ Covers (fun q => ¬read q ∧ ¬write q) op.write
  finish : ∀ read write, Compatible l code read write →
    ∀ op ∈ e.finish, (∀ n < op.length, ¬write (op.pc + BitVec.ofNat 64 n)) ∧
      Covers (fun q => ¬ write q) op.read ∧ Covers (fun q => ¬read q ∧ ¬write q) op.write
  send : ∃ t z, Path c initial e t z v ∧ SendMessage.X86_64.RaceFree c (sendCall initial.rip t) z e.send ∧
    ∀ read write, Compatible l code read write → SendMessage.Compatible l (loan l code) read write

theorem race_free (h : Entry auth r c initial) (run : Execution c initial e v) :
    RaceFree c initial v e := by
  obtain ⟨⟨u,z,path⟩,_,_,text⟩ := decompose h.env run
  refine ⟨text,fun _ _ p => local_private h.env run p,?_,
    ⟨u,z,path,links.send.concurrency l i (loan l code) c _ path.entry _ _ path.send,fun _ _ peer => peer.child⟩⟩
  intro read write peer op used
  obtain ⟨_,fetch,reads,writes⟩ := child_safe h.env run op used
  exact ⟨fun j hj => peer.shared _ (fetch j hj),
    reads.map (fun q h => (peer.separate q h).2),writes.map peer.separate⟩

theorem terminates (h : Entry auth r c initial) :
    (∃ e v, Execution c initial e v) ∧
    (∃ t xs, MsgFinish.X86_64.Completed (first initial) t xs ∧
      ∀ e v, Execution c initial e v → e.steps ≤ 21 + 1400 + SendMessage.X86_64.instructionBound c (sendCall initial.rip t)) := by
  obtain ⟨u,obs,call,_⟩ := links.finish.termination auth (first initial) (h.env.origin.enter h.env.finish)
  exact ⟨run_whole h.env,u,obs,call,fun _ _ path => bounded h.env path call⟩

end Discv5.Reply.X86_64
