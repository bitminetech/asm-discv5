import Proofs.Discv5RequestMessageX86_64Restore

namespace Discv5.RequestMessage.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillAddress)

theorem prepare_grants {g : Authority} {s : Cpu} (entry : Entry g s) : TraceGranted g s (prepareTrace s) := by
  have a : TraceGranted g s (prologueTrace s 6) :=
    grants_cons (grant_stack_write entry 0 1 (by decide) (by decide))
      (grants_cons (grant_stack_write entry 1 2 (by decide) (by decide))
        (grants_cons (grant_stack_write entry 2 3 (by decide) (by decide))
          (grants_cons (grant_stack_write entry 3 4 (by decide) (by decide))
            (grants_cons (grant_stack_write entry 4 5 (by decide) (by decide))
              (grants_cons (grant_stack_write entry 5 6 (by decide) (by decide)) (grants_nil _ _))))))
  have tag : Granted g s (writeEvent s.rip 10 (source s) 1) := by
    simpa only [BitVec.add_zero] using grant_temporary entry 10 0 1 (by decide)
  have id : Granted g s (readEvent s.rip 12 (request s + 104#64) 8) :=
    grant_read_loan entry 12 (requestLoan s) (by simp [readRegions]) 104 8 (show 104 + 8 ≤ 146 by decide)
  exact grants_append a (grants_cons (grant_plain entry 6) (grants_cons (grant_plain entry 7)
    (grants_cons (grant_plain entry 8) (grants_cons (grant_plain entry 9)
      (grants_cons tag (grants_cons (grant_plain entry 11)
        (grants_cons id (grants_cons (grant_plain entry 13) (grants_nil _ _)))))))))

theorem dispatch_grants {g : Authority} {s : Cpu} (entry : Entry g s) : TraceGranted g s (dispatchTrace s) :=
  grants_cons (grant_plain entry 15)
    (grants_cons (grant_read_loan entry 16 (requestLoan s) (by simp [readRegions]) 125 1
      (show 125 + 1 ≤ 146 by decide))
      (grants_cons (grant_plain entry 17) (grants_nil _ _)))

theorem restore_grants {g : Authority} {s : Cpu} (entry : Entry g s) : TraceGranted g s (restoreTrace s) := by
  have ret : Granted g s (readEvent s.rip 52 s.regs.rsp 8) := by
    simpa only [returnSlot, BitVec.add_zero] using
      grant_read_loan entry 52 (returnSlot s) (by simp [readRegions]) 0 8 (show 0 + 8 ≤ 8 by decide)
  exact grants_cons (grant_plain entry 45)
    (grants_cons (grant_stack_read entry 46 6 (by decide) (by decide))
      (grants_cons (grant_stack_read entry 47 5 (by decide) (by decide))
        (grants_cons (grant_stack_read entry 48 4 (by decide) (by decide))
          (grants_cons (grant_stack_read entry 49 3 (by decide) (by decide))
            (grants_cons (grant_stack_read entry 50 2 (by decide) (by decide))
              (grants_cons (grant_stack_read entry 51 1 (by decide) (by decide))
                (grants_cons ret (grants_nil _ _))))))))

end Discv5.RequestMessage.X86_64
