import Proofs.Discv5PacketEncodeARM64Tags

namespace Discv5.PacketEncode.ARM64
open Arm64

set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

variable {base : Addr} {p : Children} {calls : CallWords} {s : State}

theorem identity_path (rel : Relocations base p calls) (start : Cursor base calls 63 s) :
    let next : Site := if s.readReg64 (.gpr 24) = 1#64 then 86 else 65
    let t := selected s (s.readReg64 (.gpr 24)) 1 (sitePC base next)
    Path base calls s (compareTrace s 24 1 .EQ 88) t ∧ Cursor base calls next t := by
  dsimp only
  by_cases take : s.readReg64 (.gpr 24) = 1#64
  · rw [if_pos take]
    exact compare_branch rel start 64 86 24 1 .EQ 88 true rfl rfl
      (by rw [is_equal]; exact decide_eq_true take) rfl rfl
  · rw [if_neg take]
    exact compare_branch rel start 64 65 24 1 .EQ 88 false rfl rfl
      (by rw [is_equal]; exact decide_eq_false take) rfl rfl

theorem afterSender_path (rel : Relocations base p calls) (start : Cursor base calls 68 s) :
    let next : Site := if s.readReg64 (.gpr 24) ≠ 2#64 then 92 else 70
    let t := selected s (s.readReg64 (.gpr 24)) 2 (sitePC base next)
    Path base calls s (compareTrace s 24 2 .NE 92) t ∧ Cursor base calls next t := by
  dsimp only
  by_cases take : s.readReg64 (.gpr 24) ≠ 2#64
  · rw [if_pos take]
    exact compare_branch rel start 69 92 24 2 .NE 92 true rfl rfl
      (by rw [is_different]; exact decide_eq_true take) rfl rfl
  · rw [if_neg take]
    exact compare_branch rel start 69 70 24 2 .NE 92 false rfl rfl
      (by rw [is_different]; exact decide_eq_false take) rfl rfl

theorem sealChoice_path (rel : Relocations base p calls) (start : Cursor base calls 128 s) :
    let next : Site := if s.readReg64 (.gpr 24) = 1#64 then 147 else 130
    let t := selected s (s.readReg64 (.gpr 24)) 1 (sitePC base next)
    Path base calls s (compareTrace s 24 1 .EQ 72) t ∧ Cursor base calls next t := by
  dsimp only
  by_cases take : s.readReg64 (.gpr 24) = 1#64
  · rw [if_pos take]
    exact compare_branch rel start 129 147 24 1 .EQ 72 true rfl rfl
      (by rw [is_equal]; exact decide_eq_true take) rfl rfl
  · rw [if_neg take]
    exact compare_branch rel start 129 130 24 1 .EQ 72 false rfl rfl
      (by rw [is_equal]; exact decide_eq_false take) rfl rfl

end Discv5.PacketEncode.ARM64
