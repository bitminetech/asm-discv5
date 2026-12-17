import Proofs.Discv5NodesRecordARM64CountFrame
import Proofs.Discv5NodesRecordARM64Table

namespace Discv5.NodesRecord.ARM64
open Discv5.Baseline
open Discv5.OnAddNode.ARM64 (reader)
open Arm64

set_option maxRecDepth 12000
set_option maxHeartbeats 2400000

variable {l : Layout} {s u t : State}

theorem insert_spill (v : l.Valid) (target : l.target = .arm64)
    (sp : u.sp = l.childSP) (row : CandidateInsert.ARM64.lookup u = l.lookup)
    (a : Address) (hit : CandidateInsert.ARM64.writableLoan u a) :
    l.childStack.Contains a ∨ l.candidates.Contains a := by
  rcases hit with h | h
  · rw [CandidateInsert.ARM64.stack,sp] at h
    exact .inl ((Layout.child_loan v (n := 192) (by rw [target]; decide)).2 a h)
  · rw [CandidateInsert.ARM64.tableLoan,CandidateInsert.ARM64.countAddress,row] at h
    exact .inr h

theorem insert_frame {idx : Nat} (v : l.Valid) (target : l.target = .arm64)
    (slot : l.lookupIndex = some idx) (keep : Retained l s u)
    (sp : u.sp = l.childSP) (row : CandidateInsert.ARM64.lookup u = l.lookup)
    (frame : CandidateInsert.ARM64.OutsideWrites u t) (perm : t.mem.perm = u.mem.perm) :
    Retained l s t ∧ RowFrame l (reader t) (reader u) ∧
      lookupAt (reader t) l.lookup =
        {lookupAt (reader u) l.lookup with active := peers (reader t) l.lookup} := by
  have inside := insert_spill v target sp row
  have outside (a : Address) (child : ¬l.childStack.Contains a) (away : ¬l.candidates.Contains a) :
      t.mem.cells a = u.mem.cells a :=
    frame a (fun h => (inside a h).elim child away)
  have equal (a : Address) (hit : DataByte l a) (away : ¬l.candidates.Contains a) :
      (reader t).byte a = (reader u).byte a := by
    change t.mem.read8 a = u.mem.read8 a
    rw [Memory.read8,Memory.read8,outside a (hit.child v) away]
  refine ⟨⟨fun a out => (outside a out.decoder (fun h => out.state ⟨candidates_state v slot a h,.inr (.inr ⟨_,slot,.inr h⟩)⟩)).trans
    (keep.cells a out),fun a => (congrFun perm a).trans (keep.perm a)⟩,?_,?_⟩
  · exact fun a hit away => equal a hit (fun h => away ⟨idx,slot,.inr h⟩)
  · exact inserted_lookup v slot (fun a hit => equal a (.inr (.inl ((Layout.lookup_bounds v slot).1.2 a hit))))

end Discv5.NodesRecord.ARM64
