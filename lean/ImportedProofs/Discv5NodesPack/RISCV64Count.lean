import ImportedProofs.Discv5NodesPack.RISCV64Test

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

def countTrace (base : Address) := countGroupTrace base ++ dispatchTrace base

theorem Group.count (w : Group p base l code initial flag r i (width r) n 37 s)
    (g : ∀ t, Kept s t → t.mem = s.mem → Ready p t base (link initial)) :
    BodyReplay base (link initial) s (countTrace base) (dispatch base flag (countGroup base (num n) s)) ∧
    Group p base l code initial flag r i (width r) (n+1) (dispatchTarget flag) (dispatch base flag (countGroup base (num n) s)) := by
  have h := w.here.regs
  have a := countGroup_run g w.here.pc h.packets
  have b := dispatch_run (s := (countGroup base (num n) s)) (fun t kt eq => g t (a.2.1.trans kt) eq) a.2.2
    (show (countGroup base (num n) s).regs.get? .x18 = some flag from
      (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans h.mode)
  let t := (dispatch base flag (countGroup base (num n) s))
  have same (u : Register) (a : u ≠ .PC) (b : u ≠ .nextPC) (c : u ≠ .x21) :
      t.regs.get? u = s.regs.get? u := by
    unfold t dispatch branchState countGroup
    rw [read_put_other _ _ _ _ a,read_put_other _ _ _ _ b,advance_other _ _ _ _ _ a c b]
  have np : t.regs.get? .x21 = some (num (n+1)) := by
    unfold t dispatch branchState countGroup
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    exact (read_put_other _ _ _ _ (by decide)).trans ((read_put _ _ _).trans (congrArg some (number_succ n)))
  exact ⟨a.1.append b.1,⟨b.2.2,⟨(same .x26 (by decide) (by decide) (by decide)).trans h.work,
    (same .x20 (by decide) (by decide) (by decide)).trans h.idx,
    (same .x9 (by decide) (by decide) (by decide)).trans h.limit,
    (same .x18 (by decide) (by decide) (by decide)).trans h.mode,
    (same .x19 (by decide) (by decide) (by decide)).trans h.total,
    np,
    (Prod.ext (same .x3 (by decide) (by decide) (by decide)) (same .x4 (by decide) (by decide) (by decide))).trans h.fixed,
    (same .x2 (by decide) (by decide) (by decide)).trans h.sp,
    ⟨by rw [(same .x8 (by decide) (by decide) (by decide))]; exact h.carried.x8,
    by rw [(same .x24 (by decide) (by decide) (by decide))]; exact h.carried.x24,
    by rw [(same .x25 (by decide) (by decide) (by decide))]; exact h.carried.x25,
    by rw [(same .x27 (by decide) (by decide) (by decide))]; exact h.carried.x27⟩⟩,
    w.here.mem.copy rfl⟩,(same .x22 (by decide) (by decide) (by decide)).trans w.start,(same .x23 (by decide) (by decide) (by decide)).trans w.used⟩

end Discv5.NodesPack.RISCV64
