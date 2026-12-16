import ImportedProofs.Discv5OnPing.RISCV64ItemSafe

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
variable {d : Table} {c : SendMessage.RISCV64.Context p l i (Reply.loan l (loan l code))} {y : Machine} {g : Probe}

def FieldSafe (p : Placement) (l : Layout) (code : Address → Prop) (g : Probe) : Prop :=
  (∀ ev ∈ g.field, ∀ fetch ∈ ev.fetches, ∀ j < fetch.2,
    code (fetch.1 + BitVec.ofNat 64 j) ∧ p.executable (fetch.1 + BitVec.ofNat 64 j)) ∧
  (∀ rd ∈ g.field.filterMap Discv5.Model.MsgField.RISCV64.Observation.data,
    rd.2 = 8 ∧ ∀ j < rd.2, privateByte l (rd.1 + BitVec.ofNat 64 j) ∧
      p.readable (rd.1 + BitVec.ofNat 64 j))

theorem safe_field (h : Interface base r d c initial) (path : ProbedPath p base l d initial g s t y) :
    FieldSafe p l code g := by
  have o := h.front.origin
  have v := o.space.inner.valid
  have args := o.field_args h.front.incoming
  obtain ⟨read,fetch⟩ := (links.field.memorySafety (view p (first p base initial l)) (first p base initial l) d.shape h.front.field_entry).2 _ _ path.field
  constructor
  · intro ev used f used' j hj
    obtain ⟨inside,mapped⟩ := fetch ev used f used'
    exact ⟨h.front.field.text _ (inside j hj),mapped j hj⟩
  intro rd used
  have ok := read rd used
  refine ⟨ok.1,?_⟩
  intro j hj
  refine ⟨?_,ok.2.2 j hj⟩
  rcases ok.2.1 with span|span
  · have hit := span j hj
    rw [Discv5.Requirements.MsgField.RISCV64.headerExtent,args.header] at hit
    exact private_scratch ((Table.header_in v).2 _ hit)
  · have hit := span j hj
    rw [Discv5.Requirements.MsgField.RISCV64.recordExtent,args.table] at hit
    exact private_scratch ((args.decoded.records_in v).2 _ hit)

end Discv5.OnPing.RISCV64
