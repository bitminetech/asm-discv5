import ImportedProofs.Secp256k1Sign.WhoFindRISCV64
import ImportedProofs.Secp256k1Sign.WhoOpenRISCV64

namespace Discv5.OnWhoareyou.RISCV64.Lookup

open LeanRV64D
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.Baseline (Address)
open Discv5.RequestFind (requestsOffset)
open RequestFind.RISCV64

set_option maxRecDepth 42000
set_option maxHeartbeats 2500000

variable {p q : Placement} {i j : Input} {base sp back : Address}
  {s t u v : Machine} {xs ys : List RequestFind.RISCV64.Access}

variable {k : Nat}

theorem Ran.slot (h : Ran p base sp back i s t xs) :
    slotAddress (table p s) k = OnWhoareyou.request i k := by
  rw [h.loan.table]
  exact slot_offset i k

theorem Ran.marker (h : Ran p base sp back i s t xs) (matchSlot : find i = some k) :
    (view p t).byteAt (pointer i + 124#64) = (slots i k).marker := by
  have hk : k < RequestFind.slotCount := (hits matchSlot).2.1
  rw [pointer_slot matchSlot,← h.slot,← h.loan.reads.marker k hk]
  have frame := (verified_completed _root_.RISCV64.discv5_equal.equal h.loan.entry h.completed).1.frame
  exact RequestFind.RISCV64.Frame.marker h.loan.entry frame hk

theorem Ran.returned (start : Address) (h : Ran p base sp (start + 38) i s t xs) :
    t.regs.get? .PC = some (start + 38) ∧ t.regs.get? .x10 = some (pointer i) := by
  exact ⟨h.completed.2.trans (congrArg some h.loan.back),h.result⟩

end Discv5.OnWhoareyou.RISCV64.Lookup
