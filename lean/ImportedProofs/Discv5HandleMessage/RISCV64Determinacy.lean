import ImportedProofs.Discv5HandleMessage.RISCV64Recovery

namespace Discv5.HandleMessage.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option maxHeartbeats 530000

open SendMessage (Layout Word)
open PacketEncode.RISCV64 (ramView view_word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {p : Placement} {base stop : Address} {s : Machine}


variable {t u : Machine}

theorem copy_unique
    (left : Copy.RISCV64.Call base s t xs) (right : Copy.RISCV64.Call base s u ys) :
    t = u ∧ xs = ys := by
  exact Copy.RISCV64.retires_first_unique left.retires right.retires left.returns right.returns
    left.first right.first

end Discv5.HandleMessage.RISCV64

namespace Discv5.Requirements.MsgField.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.LoadBE.RISCV64 (Machine Site)
open Discv5.Baseline Discv5.Model.MsgField.RISCV64

set_option maxRecDepth 38000
set_option maxHeartbeats 650000

private theorem same_slot {a b : Site} (ma : a ∈ sites) (mb : b ∈ sites)
    (eq : BitVec.ofNat 64 a.offset = BitVec.ofNat 64 b.offset) : a = b := by
  have offsets : ∀ i j : Fin 19, BitVec.ofNat 64 (siteAt i).offset =
      BitVec.ofNat 64 (siteAt j).offset → i = j := by decide
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp ma
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp mb
  exact congrArg siteAt (offsets ⟨i,hi⟩ ⟨j,hj⟩ eq)

private theorem field_return {base dest : Address} {s t u : Machine}
    {xs ys : List Observation}
    (outside : ∀ site ∈ sites, dest ≠ base + BitVec.ofNat 64 site.offset)
    (left : Replay base s xs t) (endLeft : t.regs.get? .PC = some dest)
    (right : Replay base s ys u) (endRight : u.regs.get? .PC = some dest) :
    t = u ∧ xs = ys := by
  induction left generalizing ys u with
  | done =>
    cases right with
    | done => exact ⟨rfl,rfl⟩
    | next slot member pc => exact False.elim (outside slot member (Option.some.inj (endLeft.symm.trans pc)))
  | next slot member pc _ _ retired _ ih =>
    cases right with
    | done => exact False.elim (outside slot member (Option.some.inj (endRight.symm.trans pc)))
    | next other member' pc' _ _ retired' tail =>
      have eq := same_slot member member' ((BitVec.add_right_inj base).mp
        (Option.some.inj (pc.symm.trans pc')))
      subst other
      have stepEq := retired.symm.trans retired'
      cases stepEq
      obtain ⟨rfl,rfl⟩ := ih endLeft tail endRight
      exact ⟨rfl,rfl⟩

theorem field_unique {map : Discv5.RISCV64.LinuxRAM.LinuxMapping} {s t u : Machine}
    {xs ys : List Observation} {d : Discv5.Reference.MsgField.Layout}
    (entry : Entry map s d)
    (left : Completed s t xs) (right : Completed s u ys) : t = u ∧ xs = ys :=
  field_return entry.returnOutside left.1 left.2 right.1 right.2

end Discv5.Requirements.MsgField.RISCV64
