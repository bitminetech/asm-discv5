import ImportedProofs.Discv5OnHandshake.PutAreas
import ImportedProofs.Discv5OnHandshake.Record
import ImportedProofs.Discv5OnAddNode.DecoderLayout

namespace Discv5.OnHandshake
open Crypto.Baseline (Region)
open SendMessage (Layout Within offset_within offset_aligned offsets_apart disjoint_flip)
open SendMessage.Layout (atOffset)
open OnMessagePacket (callSP childArea local_slice)

/-- The embedded ByteList in the decoded header occupies exactly 24 + 300
    bytes. It does not include the alignment padding of a standalone ENR. -/
def embedded (l : Layout) := atOffset l.scratch 336 324
def arena (l : Layout) := atOffset l.scratch 13536 10240
def publication (l : Layout) := atOffset l.scratch 2264 3208

structure RecordAreas (l : Layout) (n : Nat) : Prop where
  record : Within (embedded l) l.scratch
  scratch : Within (arena l) l.scratch
  output : Within (publication l) l.scratch
  stack : Within (childArea (callSP l) n) l.stack
  room : n ≤ (callSP l).toNat
  align : (embedded l).base.toNat % 8 = 0 ∧ (arena l).base.toNat % 8 = 0 ∧
    (publication l).base.toNat % 8 = 0
  recordScratch : (embedded l).Disjoint (arena l)
  recordOutput : (embedded l).Disjoint (publication l)
  scratchOutput : (arena l).Disjoint (publication l)
  recordStack : (embedded l).Disjoint (childArea (callSP l) n)
  scratchStack : (arena l).Disjoint (childArea (callSP l) n)
  outputStack : (publication l).Disjoint (childArea (callSP l) n)

theorem record_areas {l : Layout} {d : SendMessage.Input} (v : l.Valid d)
    (n : Nat) (depth : n ≤ 3968) : RecordAreas l n := by
  have room := v.room
  obtain ⟨size,stack⟩ := local_slice v depth rfl
  have one : Within (embedded l) l.scratch :=
    offset_within (off := 336) (n := 324) v.scratch.1 (by omega) (by decide)
  have two : Within (arena l) l.scratch :=
    offset_within (off := 13536) (n := 10240) v.scratch.1 (by omega) (by decide)
  have three : Within (publication l) l.scratch :=
    offset_within (off := 2264) (n := 3208) v.scratch.1 (by omega) (by decide)
  refine ⟨one,two,three,stack,size,⟨?_,?_,?_⟩,?_,?_,?_,disjoint_flip (stack.left (one.right v.stackScratch)),
    disjoint_flip (stack.left (two.right v.stackScratch)),
    disjoint_flip (stack.left (three.right v.stackScratch))⟩
  · exact (offset_aligned (off := 336) (n := 324) v.scratch (by omega) (by decide) (by decide)).2
  · exact (offset_aligned (off := 13536) (n := 10240) v.scratch (by omega) (by decide) (by decide)).2
  · exact (offset_aligned (off := 2264) (n := 3208) v.scratch (by omega) (by decide) (by decide)).2
  · exact offsets_apart (off := 336) (n := 324) (other := 13536) (size := 10240)
      v.scratch.1 (by decide) (by omega) (by decide) (by decide)
  · exact offsets_apart (off := 336) (n := 324) (other := 2264) (size := 3208)
      v.scratch.1 (by decide) (by omega) (by decide) (by decide)
  · exact disjoint_flip (offsets_apart (off := 2264) (n := 3208) (other := 13536) (size := 10240)
      v.scratch.1 (by decide) (by omega) (by decide) (by decide))

end Discv5.OnHandshake
