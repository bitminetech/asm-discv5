import ImportedProofs.Discv5NodesPack.RISCV64Enter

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

theorem Storage.copy (w : Storage p base l code initial r i s)
    (eq : t.mem = s.mem) : Storage p base l code initial r i t := by
  have e : (ramView p t) = (ramView p s) := by unfold ramView view; simp only [eq]
  exact ⟨by rw [e]; exact w.inputs,by rw [e]; exact w.text,by rw [e]; exact w.saved⟩

theorem Here.rest (w : Here p base l code initial flag r i (ix r (width r)) (num (n+1)) 20 s) :
    Here p base l code initial flag (NodesPack.rest r) i (NodesPack.rest r).lo (num (n+1)) 20 s := by
  have h := w.regs
  have lim := h.limit
  rw [← rest_hi r] at lim
  exact ⟨w.pc,⟨h.work,h.idx,lim,h.mode,h.total,h.packets,h.fixed,h.sp,h.carried⟩,
    w.mem.inputs.rest,w.mem.text,w.mem.saved⟩

theorem Group.select (w : Group p base l code initial flag r i k n 22 s)
    (g : ∀ t, Kept s t → t.mem = s.mem → Ready p t base (link initial)) :
    BodyReplay base (link initial) s (selectTrace base) (tested base (ix r k) r.hi s) ∧
    Group p base l code initial flag r i k n (loopTarget (ix r k) r.hi) (tested base (ix r k) r.hi s) := by
  have h := w.here.regs
  have path := select_run g w.here.pc h.idx h.limit
  let t := (tested base (ix r k) r.hi s)
  have same (u : Register) (a : u ≠ .PC) (b : u ≠ .nextPC) :
      t.regs.get? u = s.regs.get? u := by
    unfold t tested branchState
    rw [read_put_other _ _ _ _ a,read_put_other _ _ _ _ b]
  exact ⟨path.1,⟨path.2.2,⟨(same .x26 (by decide) (by decide)).trans h.work,
    (same .x20 (by decide) (by decide)).trans h.idx,
    (same .x9 (by decide) (by decide)).trans h.limit,
    (same .x18 (by decide) (by decide)).trans h.mode,
    (same .x19 (by decide) (by decide)).trans h.total,
    (same .x21 (by decide) (by decide)).trans h.packets,
    (Prod.ext (same .x3 (by decide) (by decide)) (same .x4 (by decide) (by decide))).trans h.fixed,
    (same .x2 (by decide) (by decide)).trans h.sp,
    ⟨by rw [(same .x8 (by decide) (by decide))]; exact h.carried.x8,
    by rw [(same .x24 (by decide) (by decide))]; exact h.carried.x24,
    by rw [(same .x25 (by decide) (by decide))]; exact h.carried.x25,
    by rw [(same .x27 (by decide) (by decide))]; exact h.carried.x27⟩⟩,
    w.here.mem.copy rfl⟩,(same .x22 (by decide) (by decide)).trans w.start,(same .x23 (by decide) (by decide)).trans w.used⟩

theorem Here.repeat (w : Here p base l code initial flag r i (ix r (width r)) (num n) 45 s)
    (g : ∀ t, Kept s t → t.mem = s.mem → Ready p t base (link initial)) :
    BodyReplay base (link initial) s (repeatTrace base) (retested base (ix r (width r)) r.hi s) ∧
    Here p base l code initial flag r i (ix r (width r)) (num n) (repeatTarget (ix r (width r)) r.hi) (retested base (ix r (width r)) r.hi s) := by
  have h := w.regs
  have path := repeat_run g w.pc h.idx h.limit
  let t := (retested base (ix r (width r)) r.hi s)
  have same (u : Register) (a : u ≠ .PC) (b : u ≠ .nextPC) :
      t.regs.get? u = s.regs.get? u := by
    unfold t retested branchState
    rw [read_put_other _ _ _ _ a,read_put_other _ _ _ _ b]
  exact ⟨path.1,path.2.2,⟨(same .x26 (by decide) (by decide)).trans h.work,
    (same .x20 (by decide) (by decide)).trans h.idx,
    (same .x9 (by decide) (by decide)).trans h.limit,
    (same .x18 (by decide) (by decide)).trans h.mode,
    (same .x19 (by decide) (by decide)).trans h.total,
    (same .x21 (by decide) (by decide)).trans h.packets,
    (Prod.ext (same .x3 (by decide) (by decide)) (same .x4 (by decide) (by decide))).trans h.fixed,
    (same .x2 (by decide) (by decide)).trans h.sp,
    ⟨by rw [(same .x8 (by decide) (by decide))]; exact h.carried.x8,
    by rw [(same .x24 (by decide) (by decide))]; exact h.carried.x24,
    by rw [(same .x25 (by decide) (by decide))]; exact h.carried.x25,
    by rw [(same .x27 (by decide) (by decide))]; exact h.carried.x27⟩⟩,
    w.mem.copy rfl⟩

end Discv5.NodesPack.RISCV64
