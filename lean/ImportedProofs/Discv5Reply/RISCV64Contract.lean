import ImportedProofs.Discv5Reply.RISCV64Permit

noncomputable section

namespace Discv5.Reply.RISCV64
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

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {p : Placement} {initial s t : Machine} {base : Address}

open SendMessage (Every Covers)
variable {c : SendMessage.RISCV64.Context p l i (loan l code)} {xs : List MsgFinish.RISCV64.Access} {ys : List SendMessage.RISCV64.Event} {v : Machine} {e : Trace}

structure Protected (base : Address) (c : SendMessage.RISCV64.Context p l i (loan l code)) (initial v : Machine) (e : Trace) : Prop where
  localOps : Every (Authorized l (callerCode base).Contains) (wrapper e)
  mapped :
    ∀ op ∈ wrapper e, SendMessage.RISCV64.Fetches op p.executable ∧
      Covers p.readable op.read ∧ Covers p.writable op.write
  finish : ∀ ev ∈ e.finish, MsgFinish.RISCV64.Granted p (first p base initial l) (childPC base .finishMessage) ev ∧ ChildSafe l code ev
  send : ∃ t z, Path base c initial e t z v ∧ SendMessage.RISCV64.Protected c (sendCall t base l.scratch.base) e.send
  depth : l.depth + (upper l).bytes = 4288

theorem protection (h : Entry base r c initial) (run : Execution base c initial e v) :
    Protected base c initial v e := by
  obtain ⟨u,z,path⟩ := (decompose h.env run).1
  refine ⟨local_safe h.env run,local_mapped h run,child_safe h.env run,
    ⟨u,z,path,(links.send.memorySafety.2 p l i (loan l code) c _ path.entry _ _ path.send)⟩,?_⟩
  rw [Layout.depth_exact,upper,h.env.origin.arch]
  rfl

structure RaceFree (base : Address) (c : SendMessage.RISCV64.Context p l i (loan l code)) (initial v : Machine) (e : Trace) : Prop where
  text : ∀ q, code q → (ramView p v).read8 q = (ramView p initial).read8 q
  localOps : ∀ read write, Compatible l code read write →
    ∀ op ∈ wrapper e, SendMessage.RISCV64.Fetches op (fun q => ¬ write q) ∧
      Covers (fun q => ¬ write q) op.read ∧ Covers (fun q => ¬read q ∧ ¬write q) op.write
  finish : ∀ read write, Compatible l code read write →
    ∀ op ∈ e.finish, (∀ f ∈ op.granules, ∀ n < f.2, ¬write (f.1 + BitVec.ofNat 64 n)) ∧
      Covers (fun q => ¬ write q) op.read ∧ Covers (fun q => ¬read q ∧ ¬write q) op.write
  send : ∃ t z, Path base c initial e t z v ∧ SendMessage.RISCV64.RaceFree c (sendCall t base l.scratch.base) z e.send ∧
    ∀ read write, Compatible l code read write → SendMessage.Compatible l (loan l code) read write

theorem race_free (h : Entry base r c initial) (run : Execution base c initial e v) :
    RaceFree base c initial v e := by
  obtain ⟨⟨u,z,path⟩,_,_,text⟩ := decompose h.env run
  refine ⟨text,fun _ _ p => local_private h.env run p,?_,
    ⟨u,z,path,links.send.concurrency p l i (loan l code) c _ path.entry _ _ path.send,fun _ _ peer => peer.child⟩⟩
  intro read write peer op used
  obtain ⟨_,fetch,reads,writes⟩ := child_safe h.env run op used
  exact ⟨fun f hf j hj => peer.shared _ (fetch f hf j hj),
    reads.map (fun q h => (peer.separate q h).2),writes.map peer.separate⟩

theorem terminates (h : Entry base r c initial) :
    (∃ e v, Execution base c initial e v) ∧
    (∃ t xs, MsgFinish.RISCV64.Completed (childPC base .finishMessage) (first p base initial l) t xs ∧
      ∀ e v, Execution base c initial e v → e.steps ≤ 35 + 9200 + SendMessage.RISCV64.instructionBound c (sendCall t base l.scratch.base)) := by
  obtain ⟨u,obs,call,_⟩ := links.finish.termination p (first p base initial l) (childPC base .finishMessage) (h.env.origin.enter h.env.finish)
  exact ⟨run_whole h.env,u,obs,call,fun _ _ path => bounded h.env path call⟩

end Discv5.Reply.RISCV64
