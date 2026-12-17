import ImportedProofs.Discv5NodesSend.RISCV64Word

noncomputable section

namespace Discv5.NodesSend.RISCV64
open SendMessage (Layout Input Word)
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (advanceData stackPointer)
open Discv5.LogDistance.RISCV64 (link)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {p : Placement} {initial s t : Machine} {base : Address}

theorem scalar_effect {a : Id} {value : Word} {xs} (checked : Equal RLPUInt.RISCV64.requirements)
    (h : ScalarArgs l a value s) (grant : Slice l code a (RLPUInt.reference value))
    (g : Space l i r code) (distinct : Reply.RISCV64.Unique p l (loan l code))
    (entry : RLPUInt.RISCV64.Entry (scalarLayout p) s (childPC base .scalar))
    (run : RLPUInt.RISCV64.Completed (scalarLayout p) (childPC base .scalar) s t xs) :
    t.regs.get? .x10 = some (atField l (a ++ (RLPUInt.reference value)).length) ∧
    Appended l code a (RLPUInt.reference value) (ramView p s) (ramView p t) := by
  have safe := checked.memorySafety (scalarLayout p) s (childPC base .scalar) t xs entry run
  have outcome := checked.reference (scalarLayout p) s (childPC base .scalar) t xs entry run
  dsimp only at outcome
  rw [h.valueEq,RLPUInt.ethlibReference_eq] at outcome
  obtain ⟨written,result⟩ := outcome
  rw [h.ptr] at result written
  refine ⟨?_,?_,?_⟩
  · rw [← advance]
    exact result
  · exact read_scalar_write g grant distinct (s := s) written
  · intro q area _ miss
    have unchanged := safe.2.1 (p.physical q).toNat (by
      rintro ⟨j,hj,eq⟩
      rw [h.output] at hj
      rw [h.ptr] at eq
      have hit := grant.byte j hj
      have same := distinct q _ area (grant.area g hit) (BitVec.eq_of_toNat_eq eq)
      exact miss (same.symm ▸ hit))
    exact congrArg (fun z : Option (BitVec 8) => z.getD 0) unchanged

end Discv5.NodesSend.RISCV64
