import ImportedProofs.Discv5OnTalkReq.RISCV64Permit

noncomputable section

namespace Discv5.OnTalkReq.RISCV64
open SendMessage (Layout Input Word)
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (advanceData stackPointer)
open Discv5.LogDistance.RISCV64 (link)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {id : Id} {code : Address → Prop}
variable {p : Placement} {initial s t : Machine} {base : Address}

open SendMessage (Every Covers)
variable {c : SendMessage.RISCV64.Context p l i (Reply.loan l (loan l code))} {xs : List ReqidOut.RISCV64.Access} {ys : Reply.RISCV64.Trace} {v : Machine} {e : Trace}

structure Protected (base : Address) (id : Id) (c : SendMessage.RISCV64.Context p l i (Reply.loan l (loan l code))) (initial v : Machine) (e : Trace) : Prop where
  localOps : Every (Authorized l id (callerCode base).Contains) (wrapper e)
  mapped :
    ∀ op ∈ wrapper e, SendMessage.RISCV64.Fetches op p.executable ∧
      Covers p.readable op.read ∧ Covers p.writable op.write
  finish : ∀ ev ∈ e.finish, ReqidOut.RISCV64.Granted p (first p base initial l) (childPC base .identifier) ev ∧ ChildSafe l code ev
  send : ∃ t z, Path base id c initial e t z v ∧ Reply.RISCV64.Protected (childPC base .reply) c (second p base l id t) z e.send
  depth : l.depth + (Reply.upper l).bytes + (outer l).bytes = 4400

theorem protection (h : Entry base id c initial) (run : Execution base c initial e v) :
    Protected base id c initial v e := by
  obtain ⟨u,z,path⟩ := (decompose h.env run).1
  refine ⟨local_safe h.env run,local_mapped h run,child_safe h.env run,
    ⟨u,z,path,(links.send.memorySafety.2 p (childPC base .reply) l i (response id) (loan l code) c _ path.entry _ _ path.send)⟩,?_⟩
  rw [Layout.depth_exact,outer,Reply.upper,h.env.origin.arch]
  rfl

structure RaceFree (base : Address) (id : Id) (c : SendMessage.RISCV64.Context p l i (Reply.loan l (loan l code))) (initial v : Machine) (e : Trace) : Prop where
  text : ∀ q, code q → (ramView p v).read8 q = (ramView p initial).read8 q
  localOps : ∀ read write, Compatible l code read write →
    ∀ op ∈ wrapper e, SendMessage.RISCV64.Fetches op (fun q => ¬ write q) ∧
      Covers (fun q => ¬ write q) op.read ∧ Covers (fun q => ¬read q ∧ ¬write q) op.write
  finish : ∀ read write, Compatible l code read write →
    ∀ op ∈ e.finish, (∀ f ∈ op.granules, ∀ n < f.2, ¬write (f.1 + BitVec.ofNat 64 n)) ∧
      Covers (fun q => ¬ write q) op.read ∧ Covers (fun q => ¬read q ∧ ¬write q) op.write
  send : ∃ t z, Path base id c initial e t z v ∧ Reply.RISCV64.RaceFree (childPC base .reply) c (second p base l id t) z e.send ∧
    ∀ read write, Compatible l code read write → Reply.Compatible l (loan l code) read write

theorem race_free (h : Entry base id c initial) (run : Execution base c initial e v) :
    RaceFree base id c initial v e := by
  obtain ⟨⟨u,z,path⟩,_,_,text⟩ := decompose h.env run
  refine ⟨text,fun _ _ p => local_private h.env run p,?_,
    ⟨u,z,path,links.send.concurrency p (childPC base .reply) l i (response id) (loan l code) c _ path.entry _ _ path.send,fun _ _ peer => peer.child⟩⟩
  intro read write peer op used
  obtain ⟨_,fetch,reads,writes⟩ := child_safe h.env run op used
  exact ⟨fun f hf j hj => peer.shared _ (fetch f hf j hj),
    reads.map (fun q h => (peer.separate q h).2),writes.map peer.separate⟩

theorem terminates (h : Entry base id c initial) :
    (∃ e v, Execution base c initial e v) ∧
    (∃ t xs w ws, ReqidOut.RISCV64.Completed (childPC base .identifier) (first p base initial l) t xs ∧ MsgFinish.RISCV64.Completed (Reply.RISCV64.childPC (childPC base .reply) .finishMessage) (Reply.RISCV64.first p (childPC base .reply) (second p base l id t) l) w ws ∧
      ∀ e v, Execution base c initial e v → e.steps ≤ 37 + 171 + (35 + 9200 + SendMessage.RISCV64.instructionBound c (Reply.RISCV64.sendCall w (childPC base .reply) l.scratch.base))) :=
  ⟨run_whole h.env,bounded h.env⟩

end Discv5.OnTalkReq.RISCV64
