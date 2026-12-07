import Proofs.Discv5CandidateInsertARM64
import Equal.Discv5ByteEqualARM64
import Equal.Discv5CandidateFindARM64
import Equal.Discv5CloserARM64
import Equal.Discv5CopyARM64

theorem ARM64.discv5_candidate_insert.equal :
    Discv5.Baseline.Equal Discv5.CandidateInsert.ARM64.requirements :=
  Discv5.CandidateInsert.ARM64.baseline ARM64.discv5_equal.equal ARM64.discv5_candidate_find.equal
    ARM64.discv5_closer.equal ARM64.discv5_copy.equal
