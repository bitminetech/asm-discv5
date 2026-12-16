import ImportedProofs.Discv5OnTalkReq.Permissions
import ImportedProofs.Discv5OnTalkReq.RISCV64Guard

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

open SendMessage (Covers Every)
variable {c : SendMessage.RISCV64.Context p l i (Reply.loan l (loan l code))} {xs : List ReqidOut.RISCV64.Access} {ys : Reply.RISCV64.Trace} {v : Machine} {e : Trace}

structure Entry (base : Address) (id : Id) (c : SendMessage.RISCV64.Context p l i (Reply.loan l (loan l code))) (initial : Machine) : Prop where
  env : Interface base id c initial
  fetch : ∀ q, (callerCode base).Contains q → p.executable q
  data : ∀ q, localByte l id q → p.readable q ∧ p.writable q

def wrapper (e : Trace) := e.save ++ e.setup ++ e.restore

theorem local_safe (g : Interface base id c initial) (run : Execution base c initial e v) :
    Every (Authorized l id (callerCode base).Contains) (wrapper e) := by
  obtain ⟨_,_,path⟩ := (decompose g run).1
  rw [wrapper,path.pre,path.setup,path.post]
  exact checked g.origin

theorem local_private {read write} (g : Interface base id c initial) (run : Execution base c initial e v)
    (peer : Compatible l code read write) :
    ∀ op ∈ wrapper e, SendMessage.RISCV64.Fetches op (fun q => ¬ write q) ∧
      Covers (fun q => ¬ write q) op.read ∧ Covers (fun q => ¬read q ∧ ¬write q) op.write := by
  intro op used
  have safe := (local_safe g run).member used
  have avoid (q) (h : localByte l id q) := peer.separate q
    (h.elim Or.inl (fun x => x.elim private_stack (fun eq => eq.symm ▸
      private_scratch (g.origin.space.inner.source.2 _ g.origin.space.last))))
  exact ⟨fun f hf n hn => peer.shared _ (g.origin.image _ (safe.fetch f hf n hn)),
    safe.read.inside.map (fun q h => (avoid q h).2),safe.write.inside.map avoid⟩

theorem local_mapped (g : Entry base id c initial) (run : Execution base c initial e v) :
    ∀ op ∈ wrapper e, SendMessage.RISCV64.Fetches op p.executable ∧
      Covers p.readable op.read ∧ Covers p.writable op.write := by
  intro op used
  have safe := (local_safe g.env run).member used
  exact ⟨fun f hf n hn => g.fetch _ (safe.fetch f hf n hn),
    safe.read.inside.map (fun q h => (g.data q h).1),
    safe.write.inside.map (fun q h => (g.data q h).2)⟩

def ChildSafe (l : Layout) (code : Address → Prop) (ev : ReqidOut.RISCV64.Access) :=
  (∀ g ∈ ev.granules, ∀ n < g.2, code (g.1 + BitVec.ofNat 64 n)) ∧
    Covers (privateByte l) ev.read ∧ Covers (privateByte l) ev.write

theorem child_safe (g : Interface base id c initial) (run : Execution base c initial e v) :
    ∀ ev ∈ e.finish, ReqidOut.RISCV64.Granted p (first p base initial l) (childPC base .identifier) ev ∧ ChildSafe l code ev := by
  obtain ⟨_,_,path⟩ := (decompose g run).1
  have o := g.origin
  have entry := o.enter g.finish
  intro ev listed
  have ok := (links.finish.memorySafety p (first p base initial l) (childPC base .identifier) _ _ entry path.finish).1 ev listed
  refine ⟨ok,?_,?_,?_⟩
  · exact fun f hf n hn => g.finish.text _ (((ok.1 f hf).2 n hn).1)
  · intro q n eq j hj
    rcases (ok.2.1 q n eq j hj).1 with (h|h)|h
    · exact private_scratch (o.args.metadata o.space h)
    · exact private_scratch (o.args.scratch_in o.space h)
    · exact private_stack (o.args.stack_in o.space h)
  · intro q n eq j hj
    rcases (ok.2.2 q n eq j hj).1 with h|h
    · exact private_scratch (o.args.scratch_out o.space h)
    · exact private_stack (o.args.stack_in o.space h)

end Discv5.OnTalkReq.RISCV64
