import ImportedProofs.Discv5NodesPack.RISCV64Inspect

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
set_option maxHeartbeats 2000000

variable {flag : Word} {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {p : Placement} {initial s t : Machine} {base : Address}


open PacketEncode.RISCV64 (fixedRegs)

variable {n k : Nat} {j : SiteIndex} {R : Request} {I : Input}

theorem Group.measure {rec : Record} (w : Group p base l code initial flag r i k n 31 s)
    (len : s.regs.get? .x11 = some (rec.size))
    (g : ∀ t, Kept s t → t.mem = s.mem → Ready p t base (link initial)) :
    BodyReplay base (link initial) s (limitTrace base) (checked base (bytes r k + rec.size) s) ∧
    Group p base l code initial flag r i k n (limitTarget (bytes r k + rec.size)) (checked base (bytes r k + rec.size) s) ∧
    (checked base (bytes r k + rec.size) s).regs.get? .x5 = some ((bytes r k + rec.size)) ∧ Kept s (checked base (bytes r k + rec.size) s) := by
  have h := w.here.regs
  have path := limit_run g w.here.pc w.used len
  let t := (checked base (bytes r k + rec.size) s)
  have same (u : Register) (a : u ≠ .PC) (b : u ≠ .nextPC) (c : u ≠ .x5) (d : u ≠ .x17) :
      t.regs.get? u = s.regs.get? u := by
    unfold t checked branchState
    rw [read_put_other _ _ _ _ a,read_put_other _ _ _ _ b,advance_other _ _ _ _ _ a d b,
      advance_other _ _ _ _ _ a c b]
  have total : t.regs.get? .x5 = some (bytes r k + rec.size) := by
    unfold t checked branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),
      advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  exact ⟨path.1,⟨⟨path.2.2,⟨(same .x26 (by decide) (by decide) (by decide) (by decide)).trans h.work,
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
    by rw [(same .x27 (by decide) (by decide) (by decide) (by decide))]; exact h.carried.x27⟩⟩,
    w.here.mem.copy rfl⟩,(same .x22 (by decide) (by decide) (by decide) (by decide)).trans w.start,(same .x23 (by decide) (by decide) (by decide) (by decide)).trans w.used⟩,total,path.2.1⟩

end Discv5.NodesPack.RISCV64
