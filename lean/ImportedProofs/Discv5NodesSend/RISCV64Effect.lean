import ImportedProofs.Discv5NodesSend.RISCV64Map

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

theorem finish_effect {xs} (h : Args p l r s) (g : Space l i r code)
    (distinct : Reply.RISCV64.Unique p l (loan l code))
    (entry : ReqidOut.RISCV64.Entry p s (childPC base .identifier))
    (run : ReqidOut.RISCV64.Completed (childPC base .identifier) s t xs) :
    PartialFrame l code r (ramView p s) (ramView p t) := by
  have safe := links.finish.memorySafety p s (childPC base .identifier) t xs entry run
  intro q area st free
  have before := safe.2.2 (p.physical q) (by
    rintro ⟨b,hit,eq⟩
    rcases hit with write|stack
    · have mem := h.write write
      have equal := distinct b q (g.data (.inr (.inl (h.scratch_out g write)))).1 area eq
      exact free (equal ▸ mem)
    · have mem := h.stack_in g stack
      have loc : footprint l code b := mem.elim (fun a => .inr (.inl a))
        (fun a => .inr (.inr (.inl a)))
      have equal := distinct b q loc area eq
      exact st (equal ▸ mem))
  exact congrArg (fun v => Option.getD v 0) before

theorem finish_bytes {xs} (h : Args p l r s)
    (entry : ReqidOut.RISCV64.Entry p s (childPC base .identifier))
    (run : ReqidOut.RISCV64.Completed (childPC base .identifier) s t xs) :
    t.regs.get? .x10 = some (NodesSend.destination l r) ∧
    ∀ j (hj : j < (ReqidOut.reference r.id).length),
      (ramView p t).read8 ((Reply.payload l).base + BitVec.ofNat 64 j) = (ReqidOut.reference r.id)[j] := by
  obtain ⟨last,data⟩ := links.finish.reference p s (childPC base .identifier) t xs entry run
  rw [h.dst,h.bytes] at last
  rw [h.dst,h.encoded] at data
  refine ⟨last,?_⟩
  intro j hj
  have atByte := data j hj
  simp only [List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem hj,Option.getD_some] at atByte
  exact atByte

end Discv5.NodesSend.RISCV64
