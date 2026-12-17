import ImportedProofs.Discv5NodesSend.ARM64Permit

namespace Discv5.NodesSend.ARM64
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
variable {c : SendMessage.ARM64.Context l i (Reply.loan l (loan l code))} {u w b v : State} {e : Opening}

def IdSafe (l : Layout) (code : Address → Prop) (ev : ReqidOut.ARM64.Access) :=
  (∀ n < 4, code (ev.pc + BitVec.ofNat 64 n)) ∧
    Covers (privateByte l) ev.read ∧ Covers (privateByte l) ev.write

theorem safe_id (h : Interface r c initial) (path : OpenedAt l r initial e u w b) :
    ∀ ev ∈ e.idBytes, ReqidOut.ARM64.Granted (first initial) ev ∧ IdSafe l code ev := by
  have o := h.origin
  have args := o.id_args
  have mapping := h.idMap
  intro ev listed
  have ok := (links.finish.memorySafety (first initial) u e.idBytes
    path.idEntry path.idRun).1 ev listed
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

def WordSafe (l : Layout) (code : Address → Prop) (ev : RLPUInt.ARM64.Access) :=
  (∀ n < 4, code (ev.pc + BitVec.ofNat 64 n)) ∧
  ∀ q byte, ev.write = some (q,byte) → privateByte l q

theorem safe_total (h : Interface r c initial) (path : OpenedAt l r initial e u w b) :
    ∀ ev ∈ e.total, RLPUInt.ARM64.Granted (scalarCall initial.pc u) ev ∧ WordSafe l code ev := by
  have o := h.origin
  have args := path.totalArgs
  have atId : Identified l r initial u := ⟨_,path.idRun⟩
  have mapping := h.totalMap _ atId
  intro ev listed
  have ok := (links.scalar.memorySafety (scalarCall initial.pc u) w e.total
    path.totalEntry path.totalRun).1 ev listed
  refine ⟨ok,?_,?_⟩
  · exact fun n hn => mapping.text _ (ok.1 n hn)

  · intro q byte eq
    have hit := (ok.2.2 q byte eq).1
    rw [args.output] at hit
    exact private_scratch ((slice o.space (space_total r)).inside.2 _ hit)

def HeaderSafe (l : Layout) (code : Address → Prop) (ev : RLPHeader.ARM64.Access) :=
  (∀ n < 4, code (ev.pc + BitVec.ofNat 64 n)) ∧
  ∀ q byte, ev.write = some (q,byte) → privateByte l q

theorem safe_list (h : Interface r c initial) (path : OpenedAt l r initial e u w b) :
    ∀ ev ∈ e.header, RLPHeader.ARM64.Granted (headerCall initial.pc w) ev ∧ HeaderSafe l code ev := by
  have o := h.origin
  have args := path.listArgs
  have atId : Identified l r initial u := ⟨_,path.idRun⟩
  have atTotal : Counted l r initial w := ⟨_,_,atId,path.totalRun⟩
  have mapping := h.listMap _ atTotal
  intro ev listed
  have ok := (links.header.memorySafety (headerCall initial.pc w) b e.header
    path.listEntry path.listRun).1 ev listed
  refine ⟨ok,?_,?_⟩
  · exact fun n hn => mapping.text _ (ok.1 n hn)

  · intro q byte eq
    have hit := (ok.2.2 q byte eq).1
    rw [args.output] at hit
    exact private_scratch ((slice o.space (space_header r)).inside.2 _ hit)

end Discv5.NodesSend.ARM64
