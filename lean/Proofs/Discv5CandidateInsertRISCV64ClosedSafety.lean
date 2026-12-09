import Proofs.Discv5CandidateInsertRISCV64Closed
import Proofs.Discv5CandidateInsertRISCV64RejectSafety
import Proofs.Discv5CandidateInsertRISCV64Public
import Proofs.Discv5CandidateInsertRISCV64TraceCode

namespace Discv5.CandidateInsert.RISCV64

open LeanRV64D Discv5.Baseline
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view)

theorem checked_reference_universal {p : Placement} {s t : Machine} {base : Address}
    {trace : List Access} (entry : Entry p s base) (run : Replay base (link s) s trace t)
    (returned : t.regs.get? .PC = some (link s)) :
    Frame p s t ∧ t.regs.get? .x2 = s.regs.get? .x2 ∧
      (∀ i < 13, Discv5.Bucket.RISCV64.savedGpr t i = Discv5.Bucket.RISCV64.savedGpr s i) ∧
      t.regs.get? .x10 = some (if (result p s).1 then 1 else 0) ∧ active p s t = (result p s).2 :=
  native_reference_universal entry checked_callees run returned

theorem checked_zero_preserves_lookup {p : Placement} {s t : Machine} {base : Address} {trace : List Access}
    (entry : Entry p s base) (run : Replay base (link s) s trace t)
    (returned : t.regs.get? .PC = some (link s)) (zero : t.regs.get? .x10 = some 0) :
    KnownTable p s t :=
  zero_preserves_lookup entry checked_callees run returned zero

theorem checked_returned_bit_public {p q : Placement} {s t a b : Machine} {base : Address}
    {left right : List Access} (first : Entry p s base) (second : Entry q t base)
    (pub : SamePublic p q s t)
    (runA : Replay base (link s) s left a) (runB : Replay base (link t) t right b)
    (outA : a.regs.get? .PC = some (link s)) (outB : b.regs.get? .PC = some (link t)) :
    a.regs.get? .x10 = b.regs.get? .x10 ∧ Frame p s a ∧ Frame q t b :=
  returned_bit_public first second checked_callees pub runA runB outA outB

end Discv5.CandidateInsert.RISCV64
