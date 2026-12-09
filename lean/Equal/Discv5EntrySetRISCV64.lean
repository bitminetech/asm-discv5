import Proofs.Discv5EntrySetRISCV64CompletePublic
import Equal.Discv5CopyRISCV64

theorem RISCV64.discv5_entry_set.equal : Discv5.Baseline.Equal Discv5.EntrySet.RISCV64.requirements :=
  Discv5.EntrySet.RISCV64.equal RISCV64.discv5_copy.equal
