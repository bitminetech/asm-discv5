import ImportedProofs.Discv5NodesSend.ARM64RecSafe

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
variable {c : SendMessage.ARM64.Context l i (Reply.loan l (loan l code))} {u w v : State} {k : Nat} {rec : Record} {d : Round}

def CopySafe (l : Layout) (code : Address → Prop) (s : State)
    (xs : List Copy.ARM64.Observation) : Prop :=
  ∀ ev ∈ xs, Copy.ARM64.Granted s ev ∧
    (∀ j < 4, code (ev.pc + BitVec.ofNat 64 j)) ∧
    Covers (privateByte l) ev.read ∧ Covers (privateByte l) ev.write

theorem safe_copy (h : Entry r c initial) (path : CopiedAt l r initial k rec d s u w)
    (fit : k < r.records.length) (item : rec = r.records[k]) :
    CopySafe l code (copyCall initial.pc u) d.copy := by
  have atCopy : Borrowed l r initial k rec u := ⟨_,_,path.selected,path.recordRun⟩
  have mapping := h.env.copyMap _ _ _ atCopy fit item
  have args := path.copyArgs
  have o := h.env.origin
  have src := args.lease.source o.space.inner.valid
  have room : (assembled r k).length + rec.bytes.length ≤ (response r).payload.length := by
    rw [item]
    exact assembled_space fit
  have out := slice o.space room
  have safe := links.copy.memorySafety (copyCall initial.pc u) w d.copy path.copyEntry path.copyRun
  intro ev hit
  have ok := safe.1 ev hit
  refine ⟨ok,?_,?_,?_⟩
  · intro j hj
    exact mapping.text _ (MsgFinish.ARM64.within_implies_contains mapping.valid (ok.2.1 j hj).1)
  · intro q n eq j hj
    have loc := (ok.2.2.1 q n eq j hj).1
    rw [args.src,args.length] at loc
    exact private_state (src.2 _ (MsgFinish.ARM64.within_implies_contains src.1 loc))
  · intro q n eq j hj
    have loc := (ok.2.2.2 q n eq j hj).1
    rw [args.ptr,args.length] at loc
    exact private_scratch (out.inside.2 _ (MsgFinish.ARM64.within_implies_contains
      (region := ⟨atField l (assembled r k).length,rec.bytes.length⟩) out.inside.1 loc))

end Discv5.NodesSend.ARM64
