import Proofs.Discv5PacketEncodeX86_64Tags

namespace Discv5.PacketEncode.X86_64
open X86

set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

variable {base : Val} {p : Children} {calls : CallWords} {s : Cpu}

theorem identity_path (rel : Relocations base p calls) (start : Cursor base calls 64 s)
    (canon : ∀ k, canonical (sitePC base k) = true) :
    let next : Site := if s.regs.r15 = 1#64 then 87 else 66
    let t := selected s (s.regs.r15) 1 (sitePC base next)
    Path base s (compareTrace s .r15 1 .e 97 4 2) t ∧ Cursor base calls next t := by
  dsimp only
  by_cases take : s.regs.r15 = 1#64
  · rw [if_pos take]
    exact compare_branch rel start 65 87 .r15 1 .e 97 4 2 true rfl rfl
      (by rw [is_equal]; exact decide_eq_true take) rfl rfl (canon _)
  · rw [if_neg take]
    exact compare_branch rel start 65 66 .r15 1 .e 97 4 2 false rfl rfl
      (by rw [is_equal]; exact decide_eq_false take) rfl rfl (canon _)

theorem afterSender_path (rel : Relocations base p calls) (start : Cursor base calls 69 s)
    (canon : ∀ k, canonical (sitePC base k) = true) :
    let next : Site := if s.regs.r15 ≠ 2#64 then 94 else 71
    let t := selected s (s.regs.r15) 2 (sitePC base next)
    Path base s (compareTrace s .r15 2 .ne 108 4 2) t ∧ Cursor base calls next t := by
  dsimp only
  by_cases take : s.regs.r15 ≠ 2#64
  · rw [if_pos take]
    exact compare_branch rel start 70 94 .r15 2 .ne 108 4 2 true rfl rfl
      (by rw [is_different]; exact decide_eq_true take) rfl rfl (canon _)
  · rw [if_neg take]
    exact compare_branch rel start 70 71 .r15 2 .ne 108 4 2 false rfl rfl
      (by rw [is_different]; exact decide_eq_false take) rfl rfl (canon _)

theorem sealChoice_path (rel : Relocations base p calls) (start : Cursor base calls 128 s)
    (canon : ∀ k, canonical (sitePC base k) = true) :
    let next : Site := if s.regs.r15 = 1#64 then 144 else 130
    let t := selected s (s.regs.r15) 1 (sitePC base next)
    Path base s (compareTrace s .r15 1 .e 90 4 2) t ∧ Cursor base calls next t := by
  dsimp only
  by_cases take : s.regs.r15 = 1#64
  · rw [if_pos take]
    exact compare_branch rel start 129 144 .r15 1 .e 90 4 2 true rfl rfl
      (by rw [is_equal]; exact decide_eq_true take) rfl rfl (canon _)
  · rw [if_neg take]
    exact compare_branch rel start 129 130 .r15 1 .e 90 4 2 false rfl rfl
      (by rw [is_equal]; exact decide_eq_false take) rfl rfl (canon _)

end Discv5.PacketEncode.X86_64
