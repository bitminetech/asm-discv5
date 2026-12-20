import ImportedProofs.Secp256k1Sign.RecordChangeRecover

namespace Discv5.RecordBuild.Change

open Discv5.Baseline (Address)

set_option maxHeartbeats 2500000
set_option maxRecDepth 32000

/-- Data available when the setter returns. The snapshot and the original
    sequence refer to the state on entry to the wrapper. -/
structure Decision (x : Input) (req : Request) (sk : Vector UInt8 32)
    (before saved : StateBytes) (source current : ReadByte) (base rc : Address) : Prop where
  ordered : Ordered x
  valid : req.Valid
  seq : Sequence before x.seq
  backup : Snapshot before saved
  secret : field source base 32 = sk.toList
  frame : Same (window source base) before
  update : Update x req.writes source current base (some rc)

variable {x : Input} {req : Request} {sk : Vector UInt8 32} {before saved : StateBytes}
    {source current : ReadByte} {base rc : Address}

theorem Decision.status (d : Decision x req sk before saved source current base rc) :
    rc = if full x req.writes then 1 else 0 := by
  obtain ⟨_,setter,_⟩ := d.update.effect
  exact Option.some.inj setter.code

theorem Decision.ready (d : Decision x req sk before saved source current base rc)
    (room : full x req.writes = false) :
    Accepted x req sk before saved source current base := by
  have zero : rc = 0 := by rw [d.status,room];rfl
  exact ⟨d.ordered,d.valid,d.seq,d.backup,d.secret,d.frame,zero ▸ d.update⟩

theorem Decision.reject (d : Decision x req sk before saved source current base rc)
    (fullTable : full x req.writes = true) :
    Rejection x req sk before saved (window current base) := by
  apply d.update.reject _ d.frame d.backup
  rw [d.status,fullTable]
  decide

theorem Decision.agree {other : Vector UInt8 32} {prior backup : StateBytes}
    {src post : ReadByte} {root code : Address}
    (left : Decision x req sk before saved source current base rc)
    (right : Decision x req other prior backup src post root code) :
    rc = code ∧
      ((rc = 0 ∧ Accepted x req sk before saved source current base ∧
        Accepted x req other prior backup src post root) ∨
       (rc = 1 ∧ Rejection x req sk before saved (window current base) ∧
        Rejection x req other prior backup (window post root))) := by
  refine ⟨left.status.trans right.status.symm,?_⟩
  cases h : full x req.writes with
  | false => exact .inl ⟨by rw [left.status,h];rfl,left.ready h,right.ready h⟩
  | true => exact .inr ⟨by rw [left.status,h];rfl,left.reject h,right.reject h⟩

end Discv5.RecordBuild.Change
