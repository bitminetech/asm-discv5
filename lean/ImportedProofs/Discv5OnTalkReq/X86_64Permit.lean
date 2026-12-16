import ImportedProofs.Discv5OnTalkReq.Permissions
import ImportedProofs.Discv5OnTalkReq.X86_64Guard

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

open SendMessage (Covers Every)
variable {c : SendMessage.X86_64.Context l i (Reply.loan l (loan l code))} {xs : List ReqidOut.X86_64.Access} {ys : Reply.X86_64.Trace} {v : Cpu} {e : Trace}

structure Entry (auth : MsgFinish.X86_64.Authority) (id : Id) (c : SendMessage.X86_64.Context l i (Reply.loan l (loan l code))) (initial : Cpu) : Prop where
  env : Interface auth id c initial
  readable : auth.readable (OnTalkReq.destination l id)

def wrapper (e : Trace) := e.save ++ e.setup ++ e.restore

theorem local_safe (g : Interface auth id c initial) (run : Execution c initial e v) :
    Every (Authorized l id (callerCode initial).Contains) (wrapper e) := by
  obtain ⟨_,_,path⟩ := (decompose g run).1
  rw [wrapper,path.pre,path.setup,path.post]
  exact checked g.origin

theorem local_private {read write} (g : Interface auth id c initial) (run : Execution c initial e v)
    (peer : Compatible l code read write) :
    ∀ op ∈ wrapper e, SendMessage.X86_64.Fetches op (fun q => ¬ write q) ∧
      Covers (fun q => ¬ write q) op.read ∧ Covers (fun q => ¬read q ∧ ¬write q) op.write := by
  intro op used
  have safe := (local_safe g run).member used
  have avoid (q) (h : localByte l id q) := peer.separate q
    (h.elim Or.inl (fun x => x.elim private_stack (fun eq => eq.symm ▸
      private_scratch (g.origin.space.inner.source.2 _ g.origin.space.last))))
  exact ⟨fun n hn => peer.shared _ (g.origin.image _ (safe.fetch n hn)),
    safe.read.inside.map (fun q h => (avoid q h).2),safe.write.inside.map avoid⟩

theorem local_mapped (g : Entry auth id c initial) (run : Execution c initial e v) :
    ∀ op ∈ wrapper e, SendMessage.X86_64.Fetches op auth.executable ∧
      Covers auth.readable op.read ∧ Covers auth.writable op.write := by
  intro op used
  have safe := (local_safe g.env run).member used
  have mapped (q) (h : localByte l id q) : auth.readable q ∧ auth.writable q := by
    rcases h with a|b|rfl
    · exact ⟨(g.env.stack q (.inl a)).1,(g.env.stack q (.inl a)).2.1⟩
    · exact ⟨(g.env.stack q (.inr b)).1,(g.env.stack q (.inr b)).2.1⟩
    · exact ⟨g.readable,g.env.byte.1⟩
  exact ⟨fun n hn => (g.env.text _ (safe.fetch n hn)).1,
    safe.read.inside.map (fun q h => (mapped q h).1),
    safe.write.inside.map (fun q h => (mapped q h).2)⟩

def ChildSafe (l : Layout) (code : Address → Prop) (ev : ReqidOut.X86_64.Access) :=
  (∀ n < ev.length, code (ev.pc + BitVec.ofNat 64 n)) ∧
    Covers (privateByte l) ev.read ∧ Covers (privateByte l) ev.write

theorem child_safe (g : Interface auth id c initial) (run : Execution c initial e v) :
    ∀ ev ∈ e.finish, ReqidOut.X86_64.Granted (access auth) (first initial) ev ∧ ChildSafe l code ev := by
  obtain ⟨_,_,path⟩ := (decompose g run).1
  have o := g.origin
  have entry := o.enter g.finish
  intro ev listed
  have ok := (links.finish.memorySafety (access auth) (first initial) _ _ entry path.finish).1 ev listed
  refine ⟨ok,?_,?_,?_⟩
  · intro n hn
    rcases (ok.2.1 n hn).1 with hit|hit
    · exact g.finish.text _ (by simp) _ hit
    · exact g.finish.text _ (by simp) _ hit
  · intro q n eq j hj
    rcases (ok.2.2.1 q n eq j hj).1 with h|h|h|h
    · exact private_scratch (o.args.scratch_in o.space h)
    · exact private_scratch (o.args.metadata o.space h)
    · exact private_stack (o.args.stack_in o.space h)
    · rw [ReqidOut.X86_64.returnSlot,o.args.sp] at h
      exact private_stack (.inl (return_in o.space o.arch h))
  · intro q n eq j hj
    rcases (ok.2.2.2 q n eq j hj).1 with h|h
    · exact private_scratch (o.args.scratch_out o.space h)
    · exact private_stack (o.args.stack_in o.space h)

end Discv5.OnTalkReq.X86_64
