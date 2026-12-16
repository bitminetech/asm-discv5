import ImportedProofs.Discv5OnPing.RISCV64Permit

noncomputable section

namespace Discv5.OnPing.RISCV64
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

open SendMessage (Covers)
variable {d : Table} {c : SendMessage.RISCV64.Context p l i (Reply.loan l (loan l code))} {y u w k m z v : Machine}
variable {e : Trace} {a : Answer}

def IdSafe (l : Layout) (code : Address → Prop) (ev : ReqidOut.RISCV64.Access) :=
  (∀ g ∈ ev.granules, ∀ n < g.2, code (g.1 + BitVec.ofNat 64 n)) ∧
    Covers (privateByte l) ev.read ∧ Covers (privateByte l) ev.write

theorem safe_id (h : Interface base r d c initial) (path : Route base r c initial y a u w k m z) :
    ∀ ev ∈ a.idBytes, ReqidOut.RISCV64.Granted p (identifierCall y base l.scratch.base) (childPC base .identifier) ev ∧ IdSafe l code ev := by
  have o := h.front.origin
  have args := (h.idStep path.idAt).2.2.2.1
  have mapping := h.idMap _ path.idAt
  intro ev listed
  have ok := (links.finish.memorySafety p (identifierCall y base l.scratch.base) (childPC base .identifier) u a.idBytes
    path.idEntry path.idCall).1 ev listed
  refine ⟨ok,?_,?_,?_⟩
  · exact fun f hf n hn => mapping.text _ (((ok.1 f hf).2 n hn).1)
  · intro q n eq j hj
    rcases (ok.2.1 q n eq j hj).1 with (h|h)|h
    · exact private_scratch (args.metadata o.space h)
    · exact private_scratch (args.scratch_in o.space h)
    · exact private_stack (args.stack_in o.space h)
  · intro q n eq j hj
    rcases (ok.2.2 q n eq j hj).1 with h|h
    · exact private_scratch (args.scratch_out o.space h)
    · exact private_stack (args.stack_in o.space h)

end Discv5.OnPing.RISCV64
