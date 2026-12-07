import Proofs.Discv5RequestMessageARM64Finish

namespace Discv5.RequestMessage.ARM64

open Arm64 Discv5.Baseline

theorem prepare_grants {s : State} (entry : Entry s) : TraceGranted s (prepareTrace s) := by
  have saveFirst : Granted s (writeEvent s.pc 0 (stack s).base 16) := by
    simpa only [BitVec.add_zero] using grant_stack_write entry 0 0 16 (by decide)
  have tempFirst : Granted s (writeEvent s.pc 12 (source s) 1) := by
    simpa only [BitVec.add_zero] using grant_temp entry 12 0 1 (by decide)
  have idRead : Granted s (readEvent s.pc 14 (request s + 104#64) 8) :=
    grant_input entry 14 (requestLoan s) 104 8 (by simp [readRegions]) (show 104 + 8 ≤ 146 by decide)
  have save : TraceGranted s [writeEvent s.pc 0 (stack s).base 16, plain s.pc 1,
      writeEvent s.pc 2 ((stack s).base + 16#64) 16, writeEvent s.pc 3 ((stack s).base + 32#64) 16,
      writeEvent s.pc 4 ((stack s).base + 48#64) 16, writeEvent s.pc 5 ((stack s).base + 64#64) 16,
      writeEvent s.pc 6 ((stack s).base + 80#64) 16] :=
    grants_cons saveFirst (grants_cons (grant_plain entry 1)
      (grants_cons (grant_stack_write entry 2 16 16 (by decide))
        (grants_cons (grant_stack_write entry 3 32 16 (by decide))
          (grants_cons (grant_stack_write entry 4 48 16 (by decide))
            (grants_cons (grant_stack_write entry 5 64 16 (by decide))
              (grants_cons (grant_stack_write entry 6 80 16 (by decide)) (grants_nil _)))))))
  have siteZero : sitePC s.pc 0 = s.pc := BitVec.add_zero _
  have setup : TraceGranted s (Discv5.Bucket.ARM64.setupTrace s) := by
    simpa only [Discv5.Bucket.ARM64.setupTrace, Discv5.Bucket.ARM64.saveTrace,
      writeEvent, plain, siteZero, List.nil_append, List.cons_append, List.append_assoc]
      using save
  exact grants_append setup (grants_cons (grant_plain entry 7) (grants_cons (grant_plain entry 8)
    (grants_cons (grant_plain entry 9) (grants_cons (grant_plain entry 10) (grants_cons (grant_plain entry 11)
      (grants_cons tempFirst (grants_cons (grant_plain entry 13)
        (grants_cons idRead (grants_cons (grant_plain entry 15) (grants_nil _))))))))))

theorem dispatch_grants {s : State} (entry : Entry s) : TraceGranted s (dispatchTrace s) :=
  grants_cons (grant_plain entry 17)
    (grants_cons (grant_input entry 18 (requestLoan s) 125 1 (by simp [readRegions]) (show 125 + 1 ≤ 146 by decide))
      (grants_cons (grant_plain entry 19) (grants_cons (grant_plain entry 20) (grants_nil _))))

theorem restore_grants {s : State} (entry : Entry s) : TraceGranted s (finishTrace s) := by
  have top : Granted s (readEvent s.pc 54 (stack s).base 16) := by
    simpa only [BitVec.add_zero] using grant_stack_read entry 54 0 16 (by decide)
  have restored : TraceGranted s [readEvent s.pc 49 ((stack s).base + 80#64) 16,
      readEvent s.pc 50 ((stack s).base + 64#64) 16, readEvent s.pc 51 ((stack s).base + 48#64) 16,
      readEvent s.pc 52 ((stack s).base + 32#64) 16, readEvent s.pc 53 ((stack s).base + 16#64) 16] :=
    grants_cons (grant_stack_read entry 49 80 16 (by decide))
      (grants_cons (grant_stack_read entry 50 64 16 (by decide))
        (grants_cons (grant_stack_read entry 51 48 16 (by decide))
          (grants_cons (grant_stack_read entry 52 32 16 (by decide))
            (grants_cons (grant_stack_read entry 53 16 16 (by decide)) (grants_nil _)))))
  exact grants_append restored (grants_cons top (grants_cons (grant_plain entry 55) (grants_nil _)))

end Discv5.RequestMessage.ARM64
