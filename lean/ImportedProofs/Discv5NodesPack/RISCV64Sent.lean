import ImportedProofs.Discv5NodesPack.RISCV64PackHost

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

def emitCall (base : Address) (l : Layout) (r : Request) (s : Machine) :=
  sendCall s base l.scratch.base r.lo (ix r (width r)) r.total (bytes r (width r))

structure Sent (p : Placement) (base : Address) (l : Layout) (code : Address → Prop) (initial : Machine) (flag : Word)
    (r : Request) (i : Input) (n : Nat) (s u : Machine) : Prop where
  args : AtChild l u
  target : u.regs.get? .PC = some (childPC base .send)
  back : u.regs.get? .x1 = some (sitePC base 45)
  work : u.regs.get? .x10 = some l.scratch.base
  lo : u.regs.get? .x11 = some (packet r).lo
  hi : u.regs.get? .x12 = some (packet r).hi
  total : u.regs.get? .x13 = some (packet r).total
  size : u.regs.get? .x14 = some (packet r).size
  regs : Registers l initial flag r (ix r (width r)) (num (n+1)) u
  mem : Storage p base l code initial r i u
  start : u.regs.get? .x22 = some r.lo
  used : u.regs.get? .x23 = some (bytes r (width r))
  same : Unchanged l (ramView p s) (ramView p u)

theorem Group.emit (o : Start p base l I R flag code initial) (w : Group p base l code initial flag r i (width r) (n+1) 39 s)
    (g : ∀ t, Kept s t → t.mem = s.mem → Ready p t base (link initial)) :
    BodyReplay base (link initial) s (emitTrace base) (emitCall base l r s) ∧
    Sent p base l code initial flag r i n s (emitCall base l r s) := by
  have h := w.here.regs
  have path := send_call g w.here.pc h.work w.start h.idx h.total w.used (o.aligned .send)
  let u := emitCall base l r s
  have same (z : Register) (pc : z ≠ .PC) (ra : z ≠ .x1) (np : z ≠ .nextPC)
      (a0 : z ≠ .x10) (a1 : z ≠ .x11) (a2 : z ≠ .x12) (a3 : z ≠ .x13) (a4 : z ≠ .x14) :
      u.regs.get? z = s.regs.get? z := by
    unfold u emitCall sendCall called
    rw [read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ np,
      advance_other _ _ _ _ _ pc a4 np,
      advance_other _ _ _ _ _ pc a3 np,
      advance_other _ _ _ _ _ pc a2 np,
      advance_other _ _ _ _ _ pc a1 np,
      advance_other _ _ _ _ _ pc a0 np]
  have stackEq := (same .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.sp
  have args : AtChild l u := by
    refine ⟨o.arch,?_,?_⟩ <;> unfold stackPointer <;> rw [stackEq] <;> rfl
  refine ⟨path.1,args,read_put _ _ _,?_,?_,?_,?_,?_,?_,
    ⟨(same .x26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.work,
    (same .x20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.idx,
    (same .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.limit,
    (same .x18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.mode,
    (same .x19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.total,
    (same .x21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.packets,
    (Prod.ext (same .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (same .x4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))).trans h.fixed,
    (same .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.sp,
    ⟨by rw [(same .x8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))]; exact h.carried.x8,
    by rw [(same .x24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))]; exact h.carried.x24,
    by rw [(same .x25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))]; exact h.carried.x25,
    by rw [(same .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))]; exact h.carried.x27⟩⟩,w.here.mem.copy rfl,
    (same .x22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans w.start,(same .x23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans w.used,fun _ _ => rfl⟩
  all_goals
    unfold emitCall sendCall called advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
    rw [read_put]
    all_goals first | rfl | rw [bytes_final]

end Discv5.NodesPack.RISCV64
