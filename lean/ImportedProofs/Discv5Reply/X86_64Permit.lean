import ImportedProofs.Discv5Reply.Permissions
import ImportedProofs.Discv5Reply.X86_64Guard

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

open SendMessage (Covers Every)
variable {c : SendMessage.X86_64.Context l i (loan l code)} {xs : List MsgFinish.X86_64.Access} {ys : List SendMessage.X86_64.Event} {v : Cpu} {e : Trace}

structure Entry (auth : MsgFinish.X86_64.Authority) (r : Request) (c : SendMessage.X86_64.Context l i (loan l code)) (initial : Cpu) : Prop where
  env : Interface auth r c initial

def wrapper (e : Trace) := e.save ++ e.setup ++ e.restore

theorem local_safe (g : Interface auth r c initial) (run : Execution c initial e v) :
    Every (Authorized l (callerCode initial).Contains) (wrapper e) := by
  obtain ⟨_,_,path⟩ := (decompose g run).1
  rw [wrapper,path.pre,path.setup,path.post]
  exact checked g.origin

theorem local_private {read write} (g : Interface auth r c initial) (run : Execution c initial e v)
    (peer : Compatible l code read write) :
    ∀ op ∈ wrapper e, SendMessage.X86_64.Fetches op (fun q => ¬ write q) ∧
      Covers (fun q => ¬ write q) op.read ∧ Covers (fun q => ¬read q ∧ ¬write q) op.write := by
  intro op used
  have safe := (local_safe g run).member used
  have avoid (q) (h : localByte l q) := peer.separate q
    (h.elim Or.inl (fun x => .inr (.inl x)))
  exact ⟨fun n hn => peer.shared _ (g.origin.image _ (safe.fetch n hn)),
    safe.read.inside.map (fun q h => (avoid q h).2),safe.write.inside.map avoid⟩

theorem local_mapped (g : Entry auth r c initial) (run : Execution c initial e v) :
    ∀ op ∈ wrapper e, SendMessage.X86_64.Fetches op auth.executable ∧
      Covers auth.readable op.read ∧ Covers auth.writable op.write := by
  intro op used
  have safe := (local_safe g.env run).member used
  exact ⟨fun n hn => (g.env.text _ (safe.fetch n hn)).1,
    safe.read.inside.map (fun q h => (g.env.stack q h).1),
    safe.write.inside.map (fun q h => (g.env.stack q h).2.1)⟩

def ChildSafe (l : Layout) (code : Address → Prop) (ev : MsgFinish.X86_64.Access) :=
  (∀ n < ev.length, code (ev.pc + BitVec.ofNat 64 n)) ∧
    Covers (privateByte l) ev.read ∧ Covers (privateByte l) ev.write

theorem child_safe (g : Interface auth r c initial) (run : Execution c initial e v) :
    ∀ ev ∈ e.finish, MsgFinish.X86_64.Granted auth (first initial) ev ∧ ChildSafe l code ev := by
  obtain ⟨_,_,path⟩ := (decompose g run).1
  have o := g.origin
  have entry := o.enter g.finish
  intro ev listed
  have ok := (links.finish.memorySafety auth (first initial) _ _ entry path.finish).1 ev listed
  refine ⟨ok,?_,?_,?_⟩
  · intro n hn
    obtain ⟨region,member,hit⟩ := (ok.2.1 n hn).1
    exact g.finish.text region member _ hit
  · intro q n eq j hj
    rcases (ok.2.2.1 q n eq j hj).1 with h|h|h
    · exact .inr (.inr (.inr (.inl (o.args.scratch_in o.space h))))
    · exact .inr (.inl (o.args.stack_in o.space h))
    · exact .inr (.inl (o.args.slot_in o.space h))
  · intro q n eq j hj
    rcases (ok.2.2.2 q n eq j hj).1 with h|h
    · exact .inr (.inr (.inr (.inl (o.args.scratch_out o.space h))))
    · exact .inr (.inl (o.args.stack_in o.space h))

end Discv5.Reply.X86_64
