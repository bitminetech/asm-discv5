import ImportedProofs.Discv5NodesPack.RISCV64Count

noncomputable section

namespace Discv5.NodesPack.RISCV64
open SendMessage (Layout Input Word)
open NodesSend (Request Record)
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
set_option maxHeartbeats 5500000

variable {flag : Word} {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {p : Placement} {initial s t : Machine} {base : Address}


open PacketEncode.RISCV64 (fixedRegs)

variable {n k : Nat} {j : SiteIndex} {R : Request} {I : Input}

theorem Here.begin_step (w : Here p base l code initial flag r i r.lo (num n) 20 s)
    (g : ∀ t, Kept s t → t.mem = s.mem → Ready p t base (link initial)) :
    BodyReplay base (link initial) s (beginGroupTrace base) (beginGroup base r.lo s) ∧
    Group p base l code initial flag r i 0 n 22 (beginGroup base r.lo s) ∧
    Unchanged l (ramView p s) (ramView p (beginGroup base r.lo s)) := by
  have h := w.regs
  have path := beginGroup_run g w.pc h.idx
  have idx : ix r 0 = r.lo := rfl
  have len : bytes r 0 = 0 := by rfl
  let t := (beginGroup base r.lo s)
  have same (u : Register) (a : u ≠ .PC) (b : u ≠ .nextPC) (c : u ≠ .x22) (d : u ≠ .x23) :
      t.regs.get? u = s.regs.get? u := by
    unfold t beginGroup
    rw [advance_other _ _ _ _ _ a d b,advance_other _ _ _ _ _ a c b]
  refine ⟨path.1,⟨⟨path.2.2,?_,w.mem.copy rfl⟩,?_,?_⟩,fun _ _ => rfl⟩
  · rw [idx]
    exact ⟨(same .x26 (by decide) (by decide) (by decide) (by decide)).trans h.work,
    (same .x20 (by decide) (by decide) (by decide) (by decide)).trans h.idx,
    (same .x9 (by decide) (by decide) (by decide) (by decide)).trans h.limit,
    (same .x18 (by decide) (by decide) (by decide) (by decide)).trans h.mode,
    (same .x19 (by decide) (by decide) (by decide) (by decide)).trans h.total,
    (same .x21 (by decide) (by decide) (by decide) (by decide)).trans h.packets,
    (Prod.ext (same .x3 (by decide) (by decide) (by decide) (by decide)) (same .x4 (by decide) (by decide) (by decide) (by decide))).trans h.fixed,
    (same .x2 (by decide) (by decide) (by decide) (by decide)).trans h.sp,
    ⟨by rw [(same .x8 (by decide) (by decide) (by decide) (by decide))]; exact h.carried.x8,
    by rw [(same .x24 (by decide) (by decide) (by decide) (by decide))]; exact h.carried.x24,
    by rw [(same .x25 (by decide) (by decide) (by decide) (by decide))]; exact h.carried.x25,
    by rw [(same .x27 (by decide) (by decide) (by decide) (by decide))]; exact h.carried.x27⟩⟩
  · unfold beginGroup
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide),advanceData,
      read_put_other _ _ _ _ (by decide),read_put]
  · rw [len]
    exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

end Discv5.NodesPack.RISCV64
