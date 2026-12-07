import Proofs.Discv5EmitRecordARM64Contract
import Equal.Discv5ActionARM64
import Equal.Discv5CopyARM64

theorem ARM64.discv5_emit_record.equal : Discv5.Baseline.Equal Discv5.EmitRecord.ARM64.requirements :=
  Discv5.EmitRecord.ARM64.prove ARM64.discv5_action.equal ARM64.discv5_copy.equal
