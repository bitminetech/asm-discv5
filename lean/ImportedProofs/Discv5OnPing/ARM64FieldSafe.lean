import ImportedProofs.Discv5OnPing.ARM64ItemSafe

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
variable {d : Table} {c : SendMessage.ARM64.Context l i (Reply.loan l (loan l code))} {y : State} {g : Probe}

def FieldSafe (l : Layout) (d : Table) (code : Address → Prop) (s : State) (g : Probe) : Prop :=
  (∀ ev ∈ g.field, s.mem.canExec ev.1 4 = true ∧
    ∀ j < 4, code (ev.1 + BitVec.ofNat 64 j)) ∧
  (∀ rd ∈ g.field.filterMap Prod.snd,
    Discv5.Requirements.MsgField.ARM64.ReadAllowed s d.shape rd ∧
    ∀ j < rd.2, privateByte l (rd.1 + BitVec.ofNat 64 j))

theorem safe_field (h : Interface r d c initial) (path : ProbedPath l d initial g s t y) :
    FieldSafe l d code (first initial) g := by
  have o := h.front.origin
  have v := o.space.inner.valid
  have args := o.field_args h.front.incoming
  obtain ⟨read,fetch⟩ := (links.field.memorySafety (first initial) d.shape h.front.field_entry).2 _ _ path.field
  constructor
  · intro ev used
    obtain ⟨mapped,inside⟩ := fetch ev used
    exact ⟨mapped,fun j hj => h.front.field.text _ (inside j hj)⟩
  intro rd used
  have ok := read rd used
  refine ⟨ok,?_⟩
  intro j hj
  rcases ok.2.2 with span|span
  · have hit := span j hj
    rw [Discv5.Requirements.MsgField.ARM64.headerExtent,args.header] at hit
    exact private_scratch ((Table.header_in v).2 _ hit)
  · have hit := span j hj
    rw [Discv5.Requirements.MsgField.ARM64.recordExtent,args.table] at hit
    exact private_scratch ((args.decoded.records_in v).2 _ hit)

end Discv5.OnPing.ARM64
