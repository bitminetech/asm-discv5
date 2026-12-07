import Proofs.Discv5EmitRecordX86_64Contract
import Equal.Discv5ActionX86_64
import Equal.Discv5CopyX86_64

theorem X86_64.discv5_emit_record.equal : Discv5.Baseline.Equal Discv5.EmitRecord.X86_64.requirements :=
  Discv5.EmitRecord.X86_64.prove X86_64.discv5_action.equal X86_64.discv5_copy.equal
