import ImportedProofs.Discv5NodesSend.RISCV64Permit

noncomputable section

namespace Discv5.NodesSend.RISCV64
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
variable {c : SendMessage.RISCV64.Context p l i (Reply.loan l (loan l code))} {u w b v : Machine} {e : Opening}

def IdSafe (l : Layout) (code : Address → Prop) (ev : ReqidOut.RISCV64.Access) :=
  (∀ g ∈ ev.granules, ∀ n < g.2, code (g.1 + BitVec.ofNat 64 n)) ∧
    Covers (privateByte l) ev.read ∧ Covers (privateByte l) ev.write

theorem safe_id (h : Interface base r c initial) (path : OpenedAt p base l r initial e u w b) :
    ∀ ev ∈ e.idBytes, ReqidOut.RISCV64.Granted p (first p base initial l r) (childPC base .identifier) ev ∧ IdSafe l code ev := by
  have o := h.origin
  have args := o.id_args
  have mapping := h.idMap
  intro ev listed
  have ok := (links.finish.memorySafety p (first p base initial l r) (childPC base .identifier) u e.idBytes
    path.idEntry path.idRun).1 ev listed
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

def WordSafe (l : Layout) (code : Address → Prop) (ev : RLPUInt.RISCV64.Access) :=
  (∀ g ∈ ev.granules, ∀ n < g.2, code (g.1 + BitVec.ofNat 64 n)) ∧
  ∀ q byte, ev.write = some (q,byte) → privateByte l q

theorem safe_total (h : Interface base r c initial) (path : OpenedAt p base l r initial e u w b) :
    ∀ ev ∈ e.total, RLPUInt.RISCV64.Granted (scalarLayout p) (childPC base .scalar) (scalarCall u base r.total) ev ∧ WordSafe l code ev := by
  have o := h.origin
  have args := path.totalArgs
  have atId : Identified p base l r initial u := ⟨_,path.idRun⟩
  have mapping := h.totalMap _ atId
  intro ev listed
  have ok := (links.scalar.memorySafety (scalarLayout p) (scalarCall u base r.total) (childPC base .scalar) w e.total
    path.totalEntry path.totalRun).1 ev listed
  refine ⟨ok,?_,?_⟩
  · exact fun f hf n hn => mapping.text _ ((ok.2.1 f hf).1 n hn)

  · intro q byte eq
    have hit := (ok.2.2 q byte eq).1
    rw [args.output] at hit
    exact private_scratch ((slice o.space (space_total r)).inside.2 _ hit)

def HeaderSafe (l : Layout) (code : Address → Prop) (ev : RLPHeader.RISCV64.Access) :=
  (∀ g ∈ ev.granules, ∀ n < g.2, code (g.1 + BitVec.ofNat 64 n)) ∧
  ∀ q byte, ev.write = some (q,byte) → privateByte l q

theorem safe_list (h : Interface base r c initial) (path : OpenedAt p base l r initial e u w b) :
    ∀ ev ∈ e.header, RLPHeader.RISCV64.Granted (scalarLayout p) (childPC base .header) (headerCall w base r.size) ev ∧ HeaderSafe l code ev := by
  have o := h.origin
  have args := path.listArgs
  have atId : Identified p base l r initial u := ⟨_,path.idRun⟩
  have atTotal : Counted p base l r initial w := ⟨_,_,atId,path.totalRun⟩
  have mapping := h.listMap _ atTotal
  intro ev listed
  have ok := (links.header.memorySafety (scalarLayout p) (headerCall w base r.size) (childPC base .header) b e.header
    path.listEntry path.listRun).1 ev listed
  refine ⟨ok,?_,?_⟩
  · exact fun f hf n hn => mapping.text _ ((ok.2.1 f hf).1 n hn)

  · intro q byte eq
    have hit := (ok.2.2 q byte eq).1
    rw [args.output] at hit
    exact private_scratch ((slice o.space (space_header r)).inside.2 _ hit)

end Discv5.NodesSend.RISCV64
