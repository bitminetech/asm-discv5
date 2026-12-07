import Proofs.Discv5EmitDoneX86_64Contract
import Equal.Discv5ActionX86_64
import Equal.Discv5CopyX86_64

theorem X86_64.discv5_emit_done.equal : Discv5.Baseline.Equal Discv5.EmitDone.X86_64.requirements :=
  Discv5.EmitDone.X86_64.prove X86_64.discv5_action.equal X86_64.discv5_copy.equal
