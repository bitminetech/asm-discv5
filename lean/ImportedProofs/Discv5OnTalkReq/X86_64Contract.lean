import ImportedProofs.Discv5OnTalkReq.X86_64Permit

namespace Discv5.OnTalkReq.X86_64
open SendMessage (Layout Input Word)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {id : Id} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}

open SendMessage (Every Covers)
variable {c : SendMessage.X86_64.Context l i (Reply.loan l (loan l code))} {xs : List ReqidOut.X86_64.Access} {ys : Reply.X86_64.Trace} {v : Cpu} {e : Trace}

structure Protected (auth : MsgFinish.X86_64.Authority) (id : Id) (c : SendMessage.X86_64.Context l i (Reply.loan l (loan l code))) (initial v : Cpu) (e : Trace) : Prop where
  localOps : Every (Authorized l id (callerCode initial).Contains) (wrapper e)
  mapped :
    ∀ op ∈ wrapper e, SendMessage.X86_64.Fetches op auth.executable ∧
      Covers auth.readable op.read ∧ Covers auth.writable op.write
  finish : ∀ ev ∈ e.finish, ReqidOut.X86_64.Granted (access auth) (first initial) ev ∧ ChildSafe l code ev
  send : ∃ t z, Path auth id c initial e t z v ∧ Reply.X86_64.Protected auth c (second initial.rip t) z e.send
  depth : l.depth + (Reply.upper l).bytes + (outer l).bytes = 4176

theorem protection (h : Entry auth id c initial) (run : Execution c initial e v) :
    Protected auth id c initial v e := by
  obtain ⟨u,z,path⟩ := (decompose h.env run).1
  refine ⟨local_safe h.env run,local_mapped h run,child_safe h.env run,
    ⟨u,z,path,(links.send.memorySafety.2 auth l i (response id) (loan l code) c _ path.entry _ _ path.send)⟩,?_⟩
  rw [Layout.depth_exact,outer,Reply.upper,h.env.origin.arch]
  rfl

structure RaceFree (auth : MsgFinish.X86_64.Authority) (id : Id) (c : SendMessage.X86_64.Context l i (Reply.loan l (loan l code))) (initial v : Cpu) (e : Trace) : Prop where
  text : ∀ q, code q → (byteView v.mem).read8 q = (byteView initial.mem).read8 q
  localOps : ∀ read write, Compatible l code read write →
    ∀ op ∈ wrapper e, SendMessage.X86_64.Fetches op (fun q => ¬ write q) ∧
      Covers (fun q => ¬ write q) op.read ∧ Covers (fun q => ¬read q ∧ ¬write q) op.write
  finish : ∀ read write, Compatible l code read write →
    ∀ op ∈ e.finish, (∀ n < op.length, ¬write (op.pc + BitVec.ofNat 64 n)) ∧
      Covers (fun q => ¬ write q) op.read ∧ Covers (fun q => ¬read q ∧ ¬write q) op.write
  send : ∃ t z, Path auth id c initial e t z v ∧ Reply.X86_64.RaceFree c (second initial.rip t) z e.send ∧
    ∀ read write, Compatible l code read write → Reply.Compatible l (loan l code) read write

theorem race_free (h : Entry auth id c initial) (run : Execution c initial e v) :
    RaceFree auth id c initial v e := by
  obtain ⟨⟨u,z,path⟩,_,_,text⟩ := decompose h.env run
  refine ⟨text,fun _ _ p => local_private h.env run p,?_,
    ⟨u,z,path,links.send.concurrency auth l i (response id) (loan l code) c _ path.entry _ _ path.send,fun _ _ peer => peer.child⟩⟩
  intro read write peer op used
  obtain ⟨_,fetch,reads,writes⟩ := child_safe h.env run op used
  exact ⟨fun j hj => peer.shared _ (fetch j hj),
    reads.map (fun q h => (peer.separate q h).2),writes.map peer.separate⟩

theorem terminates (h : Entry auth id c initial) :
    (∃ e v, Execution c initial e v) ∧
    (∃ t xs w ws, ReqidOut.X86_64.Completed (first initial) t xs ∧ MsgFinish.X86_64.Completed (Reply.X86_64.first (second initial.rip t)) w ws ∧
      ∀ e v, Execution c initial e v → e.steps ≤ 22 + 104 + (21 + 1400 + SendMessage.X86_64.instructionBound c (Reply.X86_64.sendCall (second initial.rip t).rip w))) :=
  ⟨run_whole h.env,bounded h.env⟩

end Discv5.OnTalkReq.X86_64
