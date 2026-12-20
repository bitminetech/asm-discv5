import ImportedProofs.Secp256k1Sign.RecordChangeHandoff

namespace Discv5.RecordBuild.Change

open Discv5.Baseline (Address)
open Arm64 (Memory)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

/-- Everything needed for the data part of RecordBuild, with the rollback
    journal retained separately across the call. -/
structure BuildStart (x : Input) (req : Request) (sk : Vector UInt8 32) (before saved : StateBytes)
    (m : Memory) (base : Address) : Prop where
  seq : Sequence before x.seq
  backup : Snapshot before saved
  room : full x req.writes = false
  staged : Same (stateAt m base) (prepared before x req.writes)
  input : StateInput m base (next x req.writes) sk

structure Accepted (x : Input) (req : Request) (sk : Vector UInt8 32) (before saved : StateBytes)
    (source current : ReadByte) (base : Address) : Prop where
  ordered : Ordered x
  valid : req.Valid
  seq : Sequence before x.seq
  backup : Snapshot before saved
  secret : field source base 32 = sk.toList
  frame : Same (window source base) before
  update : Update x req.writes source current base (some 0)

variable {x : Input} {req : Request} {sk : Vector UInt8 32} {before saved : StateBytes}
    {source current : ReadByte} {base : Address} {m n : Memory}

theorem Accepted.sequence (h : Accepted x req sk before saved source current base)
    (stable : Same (stateAt m base) (window current base)) :
    Sequence (stateAt m base) x.seq :=
  stable.sequence (x := x) (h.update.sequence (h.frame.sequence (x := x) h.seq))

theorem Accepted.start (h : Accepted x req sk before saved source current base)
    (stable : Same (stateAt m base) (window current base))
    (inc : Same (stateAt n base) (writeSeq (x.seq+1) (stateAt m base))) :
    BuildStart x req sk before saved n base := by
  have written : Same (stateAt n base) (writeSeq (x.seq+1) (window current base)) := by
    intro i hi
    rw [inc i hi]
    simp only [writeSeq,stable i hi]
  obtain ⟨room,staged,input⟩ := h.update.ready rfl h.ordered h.valid h.frame h.secret written
  exact ⟨h.seq,h.backup,room,staged,input⟩

end Discv5.RecordBuild.Change
