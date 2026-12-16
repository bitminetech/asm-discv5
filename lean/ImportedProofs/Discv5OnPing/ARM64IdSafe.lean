import ImportedProofs.Discv5OnPing.ARM64Permit

namespace Discv5.OnPing.ARM64
open SendMessage (Layout Input Word)
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : State}

open SendMessage (Covers)
variable {d : Table} {c : SendMessage.ARM64.Context l i (Reply.loan l (loan l code))} {y u w k m z v : State}
variable {e : Trace} {a : Answer}

def IdSafe (l : Layout) (code : Address → Prop) (ev : ReqidOut.ARM64.Access) :=
  (∀ n < 4, code (ev.pc + BitVec.ofNat 64 n)) ∧
    Covers (privateByte l) ev.read ∧ Covers (privateByte l) ev.write

theorem safe_id (h : Interface r d c initial) (path : Route r c initial y a u w k m z) :
    ∀ ev ∈ a.idBytes, ReqidOut.ARM64.Granted (identifierCall initial.pc y) ev ∧ IdSafe l code ev := by
  have o := h.front.origin
  have args := (h.idStep path.idAt).2.2.2.1
  have mapping := h.idMap _ path.idAt
  intro ev listed
  have ok := (links.finish.memorySafety (identifierCall initial.pc y) u a.idBytes
    path.idEntry path.idCall).1 ev listed
  refine ⟨ok,?_,?_,?_⟩
  · intro n hn
    rcases ok.2.1 n hn with hit|hit
    · exact mapping.text _ (by simp) _ hit
    · exact mapping.text _ (by simp) _ hit
  · intro q n eq j hj
    rcases (ok.2.2.1 q n eq).2 j hj with h|h|h
    · exact private_scratch (args.scratch_in o.space h)
    · exact private_scratch (args.metadata o.space h)
    · exact private_stack (args.stack_in o.space h)
  · intro q n eq j hj
    rcases (ok.2.2.2 q n eq).2 j hj with h|h
    · exact private_scratch (args.scratch_out o.space h)
    · exact private_stack (args.stack_in o.space h)

end Discv5.OnPing.ARM64
