import Proofs.Discv5NodesRecordX86_64CountFrame
import Proofs.Discv5NodesRecordX86_64Table

namespace Discv5.NodesRecord.X86_64
open Discv5.Baseline
open Discv5.OnAddNode.X86_64 (reader)
open X86

set_option maxRecDepth 12000
set_option maxHeartbeats 2400000

variable {l : Layout} {d : Descriptor l} {s u t : Cpu}

theorem insert_spill (v : l.Valid) (target : l.target = .x86_64)
    (sp : u.regs.rsp = l.childSP) (row : CandidateInsert.X86_64.lookup u = l.lookup)
    (a : Address) (hit : (CandidateInsert.X86_64.stack u).Contains a ∨ (CandidateInsert.X86_64.tableLoan u).Contains a) :
    l.childStack.Contains a ∨ l.candidates.Contains a := by
  rcases hit with h | h
  · rw [CandidateInsert.X86_64.stack,sp] at h
    exact .inl ((Layout.child_loan v (n := 128) (by rw [target]; decide)).2 a h)
  · rw [CandidateInsert.X86_64.tableLoan,CandidateInsert.X86_64.countAddress,row] at h
    exact .inr h

theorem insert_frame {idx : Nat} (v : l.Valid) (target : l.target = .x86_64)
    (slot : l.lookupIndex = some idx) (keep : Retained d s u)
    (sp : u.regs.rsp = l.childSP) (row : CandidateInsert.X86_64.lookup u = l.lookup)
    (frame : CandidateInsert.X86_64.OutsideWrites u t) :
    Retained d s t ∧ RowFrame l (reader t) (reader u) ∧
      lookupAt (reader t) l.lookup =
        {lookupAt (reader u) l.lookup with active := peers (reader t) l.lookup} := by
  have inside := insert_spill v target sp row
  have outside (a : Address) (child : ¬l.childStack.Contains a) (away : ¬l.candidates.Contains a) :
      t.mem.read a = u.mem.read a :=
    frame a (fun h => (inside a (.inl h)).elim child away)
      (fun h => (inside a (.inr h)).elim child away)
  have equal (a : Address) (hit : DataByte l a) (away : ¬l.candidates.Contains a) :
      (reader t).byte a = (reader u).byte a := by
    exact outside a (hit.child v) away
  refine ⟨⟨fun a out => (outside a out.decoder (fun h => out.state ⟨candidates_state v slot a h,.inr (.inr ⟨_,slot,.inr h⟩)⟩)).trans
    (keep.cells a out)⟩,?_,?_⟩
  · exact fun a hit away => equal a hit (fun h => away ⟨idx,slot,.inr h⟩)
  · exact inserted_lookup v slot (fun a hit => equal a (.inr (.inl ((Layout.lookup_bounds v slot).1.2 a hit))))

end Discv5.NodesRecord.X86_64
