import Proofs.Discv5LocalRecordRISCV64Contract
import Equal.Discv5CopyRISCV64

theorem RISCV64.discv5_local_record.equal : Discv5.Baseline.Equal Discv5.LocalRecord.RISCV64.requirements :=
  Discv5.LocalRecord.RISCV64.equal_core RISCV64.discv5_copy.equal
