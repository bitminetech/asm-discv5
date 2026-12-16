import ImportedProofs.Discv5OnPing.X86_64Permit

namespace Discv5.OnPing.X86_64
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

open SendMessage (Covers)
variable {d : Table} {c : SendMessage.X86_64.Context l i (Reply.loan l (loan l code))} {y u w k m z v : Cpu}
variable {e : Trace} {a : Answer}

def IdSafe (l : Layout) (code : Address → Prop) (ev : ReqidOut.X86_64.Access) :=
  (∀ n < ev.length, code (ev.pc + BitVec.ofNat 64 n)) ∧
    Covers (privateByte l) ev.read ∧ Covers (privateByte l) ev.write

theorem safe_id (h : Interface auth r d c initial) (path : Route auth r c initial y a u w k m z) :
    ∀ ev ∈ a.idBytes, ReqidOut.X86_64.Granted (access auth) (identifierCall initial.rip y) ev ∧ IdSafe l code ev := by
  have o := h.front.origin
  have args := (h.idStep path.idAt).2.2.2.1
  have mapping := h.idMap _ path.idAt
  intro ev listed
  have ok := (links.finish.memorySafety (access auth) (identifierCall initial.rip y) u a.idBytes
    path.idEntry path.idCall).1 ev listed
  refine ⟨ok,?_,?_,?_⟩
  · intro n hn
    rcases (ok.2.1 n hn).1 with hit|hit
    · exact mapping.text _ (by simp) _ hit
    · exact mapping.text _ (by simp) _ hit
  · intro q n eq j hj
    rcases (ok.2.2.1 q n eq j hj).1 with h|h|h|h
    · exact private_scratch (args.scratch_in o.space h)
    · exact private_scratch (args.metadata o.space h)
    · exact private_stack (args.stack_in o.space h)
    · rw [ReqidOut.X86_64.returnSlot,args.sp] at h
      exact private_stack (.inl (return_in o.space o.arch h))
  · intro q n eq j hj
    rcases (ok.2.2.2 q n eq j hj).1 with h|h
    · exact private_scratch (args.scratch_out o.space h)
    · exact private_stack (args.stack_in o.space h)

end Discv5.OnPing.X86_64
