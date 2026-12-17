import ImportedProofs.Discv5NodesPack.RISCV64Leave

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

structure Visit (p : Placement) (base : Address) (l : Layout) (code : Address → Prop) (initial : Machine) (flag : Word)
    (r : Request) (i : Input) (k n : Nat) (rec : Record) (s u : Machine) : Prop where
  args : RecordArgs p l rec u
  target : u.regs.get? .PC = some (childPC base .record)
  back : Discv5.Model.ResultRecord.RISCV64.link u = sitePC base 31
  regs : Registers l initial flag r (ix r k) (num n) u
  mem : Storage p base l code initial r i u
  start : u.regs.get? .x22 = some (r.lo)
  used : u.regs.get? .x23 = some (bytes r k)
  same : Unchanged l (ramView p s) (ramView p u)

variable {rec : Record} {u : Machine}

theorem Visit.returned (w : Visit p base l code initial flag r i k n rec s u)
    (en : Discv5.Requirements.ResultRecord.RISCV64.Entry (view p u) u) {xs} (body : Discv5.Requirements.ResultRecord.RISCV64.Completed u t xs) :
    Group p base l code initial flag r i k n 31 t ∧ t.regs.get? .x11 = some (rec.size) ∧
    Unchanged l (ramView p s) (ramView p t) := by
  have h := w.regs
  have len := (w.args.returned en body).2
  have abi := links.record.abi (view p u) u t xs en body
  have same := abi.2.registers
  have mm := abi.2.memory
  refine ⟨⟨⟨abi.1.trans (congrArg some w.back),
    ⟨(same .x26 (by decide)).trans h.work,
    (same .x20 (by decide)).trans h.idx,
    (same .x9 (by decide)).trans h.limit,
    (same .x18 (by decide)).trans h.mode,
    (same .x19 (by decide)).trans h.total,
    (same .x21 (by decide)).trans h.packets,
    (Prod.ext (same .x3 (by decide)) (same .x4 (by decide))).trans h.fixed,
    (same .x2 (by decide)).trans h.sp,
    ⟨by rw [(same .x8 (by decide))]; exact h.carried.x8,
    by rw [(same .x24 (by decide))]; exact h.carried.x24,
    by rw [(same .x25 (by decide))]; exact h.carried.x25,
    by rw [(same .x27 (by decide))]; exact h.carried.x27⟩⟩,w.mem.copy mm⟩,
    (same .x22 (by decide)).trans w.start,(same .x23 (by decide)).trans w.used⟩,len,?_⟩
  have eq : ramView p t = ramView p u := by unfold ramView view; simp only [mm]
  rw [eq]
  exact w.same

end Discv5.NodesPack.RISCV64
