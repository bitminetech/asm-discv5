import ImportedProofs.Discv5OnFindNode.RISCV64Leaf
noncomputable section

namespace Discv5.OnFindNode.RISCV64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open NodesPack (Unchanged)
open LeanRV64D LeanRV64D.Functions
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (savedGpr advanceData)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Baseline
open PacketEncode.RISCV64 (fixedRegs)

open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (stackPointer)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {n j : Nat} {q : Address}

theorem initial_known (o : Start p base l i d code initial) : Known (pushState p initial base 13) := by
  intro k hk
  have cases' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 := by omega
  rcases cases' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · obtain ⟨w,reg⟩ := o.entry.saved 0 (by decide)
    exact ⟨w,(push_preserves p initial base .x1 (by decide) (by decide) (by decide) 13).trans reg⟩
  · obtain ⟨w,reg⟩ := o.entry.saved 1 (by decide)
    exact ⟨w,(push_preserves p initial base .x8 (by decide) (by decide) (by decide) 13).trans reg⟩
  · obtain ⟨w,reg⟩ := o.entry.saved 2 (by decide)
    exact ⟨w,(push_preserves p initial base .x9 (by decide) (by decide) (by decide) 13).trans reg⟩
  · obtain ⟨w,reg⟩ := o.entry.saved 3 (by decide)
    exact ⟨w,(push_preserves p initial base .x18 (by decide) (by decide) (by decide) 13).trans reg⟩
  · obtain ⟨w,reg⟩ := o.entry.saved 4 (by decide)
    exact ⟨w,(push_preserves p initial base .x19 (by decide) (by decide) (by decide) 13).trans reg⟩
  · obtain ⟨w,reg⟩ := o.entry.saved 5 (by decide)
    exact ⟨w,(push_preserves p initial base .x20 (by decide) (by decide) (by decide) 13).trans reg⟩
  · obtain ⟨w,reg⟩ := o.entry.saved 6 (by decide)
    exact ⟨w,(push_preserves p initial base .x21 (by decide) (by decide) (by decide) 13).trans reg⟩
  · obtain ⟨w,reg⟩ := o.entry.saved 7 (by decide)
    exact ⟨w,(push_preserves p initial base .x22 (by decide) (by decide) (by decide) 13).trans reg⟩
  · obtain ⟨w,reg⟩ := o.entry.saved 8 (by decide)
    exact ⟨w,(push_preserves p initial base .x23 (by decide) (by decide) (by decide) 13).trans reg⟩
  · obtain ⟨w,reg⟩ := o.entry.saved 9 (by decide)
    exact ⟨w,(push_preserves p initial base .x24 (by decide) (by decide) (by decide) 13).trans reg⟩
  · obtain ⟨w,reg⟩ := o.entry.saved 10 (by decide)
    exact ⟨w,(push_preserves p initial base .x25 (by decide) (by decide) (by decide) 13).trans reg⟩
  · obtain ⟨w,reg⟩ := o.entry.saved 11 (by decide)
    exact ⟨w,(push_preserves p initial base .x26 (by decide) (by decide) (by decide) 13).trans reg⟩
  · obtain ⟨w,reg⟩ := o.entry.saved 12 (by decide)
    exact ⟨w,(push_preserves p initial base .x27 (by decide) (by decide) (by decide) 13).trans reg⟩

theorem Handoff.leaf {u : Machine} {target back : Address}
    (h : Handoff p base l code initial s u target back)
    (res : Returned u t ∧ t.mem = u.mem) :
    Pinned p base l code initial back t ∧ Setup l code (ramView p s) (ramView p t) := by
  have setup : Setup l code (ramView p u) (ramView p t) := by
    intro q _
    change (t.mem.get? (p.physical q).toNat).getD 0 = (u.mem.get? (p.physical q).toNat).getD 0
    rw [res.2]
  exact ⟨h.resume res.1 (fun q hit => setup q (.inl hit)),h.setup.trans setup⟩

theorem field_handoff (o : Start p base l i d code initial) :
    Handoff p base l code initial (pushState p initial base 13) (msg_fieldCall (pushState p initial base 13) base l.scratch.base)
      (childPC base .msg_field) (sitePC base 17) := by
  have sp := (setup_cursor p initial base).2.1.trans (congrArg some o.sp)
  refine ⟨⟨?_,?_⟩,read_put _ _ _,?_,fun _ _ => rfl,?_,?_,fun _ _ => rfl⟩
  · unfold msg_fieldCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact sp
  · unfold msg_fieldCall called
    iterate 3 refine Known.putReg ?_ _ _
    iterate 2 refine Known.advance ?_ _ _ _
    exact initial_known o
  · unfold msg_fieldCall called link
    rw [read_put_other _ _ _ _ (by decide),read_put]
    rfl
  · unfold msg_fieldCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [advanceData,read_put_other _ _ _ _ (by decide),read_put]
  · unfold msg_fieldCall called fixedRegs
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [push_preserves _ _ _ _ (by decide) (by decide) (by decide)]
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [push_preserves _ _ _ _ (by decide) (by decide) (by decide)]

theorem field_args (o : Start p base l i d code initial) :
    FieldArgs p l i.query (msg_fieldCall (pushState p initial base 13) base l.scratch.base) := by
  have call := field_handoff o
  have data := o.before.keep (unchanged_preserved ((o.save.same o.envelope).trans call.setup.same))
  let u := (msg_fieldCall (pushState p initial base 13) base l.scratch.base)
  have work : u.regs.get? .x10 = some l.scratch.base := by
    unfold u msg_fieldCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact ((setup_cursor p initial base).2.2.2.1).trans o.work
  have index : u.regs.get? .x11 = some 1 := by
    unfold u msg_fieldCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    rw [advanceData,read_put_other _ _ _ _ (by decide),read_put]
  have back : u.regs.get? .x1 = some (sitePC base 17) := by
    unfold u msg_fieldCall called
    rw [read_put_other _ _ _ _ (by decide),read_put]
  change FieldArgs p l i.query u
  refine ⟨call.toAtChild,?_,?_,data.decoded,?_,?_,?_,?_⟩
  · rw [Discv5.Model.MsgField.RISCV64.scratch,work]; rfl
  · rw [Discv5.Model.MsgField.RISCV64.argument,index]; rfl
  · have pc : u.regs.get? .PC = some (childPC base .msg_field) := call.pc
    rw [Discv5.Model.MsgField.RISCV64.pc,pc]; rfl
  · rw [Discv5.Model.MsgField.RISCV64.scratch,work]; rfl
  · rw [Discv5.Model.MsgField.RISCV64.argument,index]; rfl
  · rw [Discv5.Model.MsgField.RISCV64.link,back]; rfl

end Discv5.OnFindNode.RISCV64
