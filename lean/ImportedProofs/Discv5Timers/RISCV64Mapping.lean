import ImportedProofs.Discv5Timers.RISCV64Bounds

noncomputable section
namespace Discv5.Timers.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view Access advanceData)
open Discv5.NodeAdd.RISCV64 (Kept branchState)

open SendMessage (Layout)
open RequestDispatch
open LookupAdvance (Unchanged)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.LogDistance.RISCV64 (link)

set_option maxRecDepth 38000
set_option maxHeartbeats 3800000

open PacketEncode.RISCV64 (fixedRegs)
open RequestDispatch.RISCV64 (Known)
open Discv5.Bucket.RISCV64 (pushState savedGpr)

variable {p : Placement} {base : Word} {l : Layout} {i : Input} {b : Calls} {allocated : Bool} {code : Word → Prop} {initial s t u : Machine}
variable {op : Op} {j : Nat} {c : Driver p base l i b allocated code initial}

open Discv5.Bucket.RISCV64 (stack Frame)
open RequestDispatch.RISCV64 (Linear)

variable {q : Word}

def Strip (l : Layout) (a : Word) :=
  l.sp.toNat-l.depth ≤ a.toNat ∧ a.toNat < l.sp.toNat+336

theorem strip_bounds (o : Start p base l i b allocated code initial) :
    l.depth ≤ l.sp.toNat ∧ l.sp.toNat+336 < 2^64 := by
  obtain ⟨_,data⟩ := o.context
  have hi := o.envelope.top_nat
  have lower := o.envelope.child.top_nat
  have room := o.envelope.room
  change (top l).toNat = (LookupStart.top l).toNat + (LookupStart.own l).bytes at hi
  change (LookupStart.top l).toNat + (LookupStart.own l).bytes + (LookupStart.own l).bytes ≤ 2^64 at room
  simp [LookupStart.own,LookupAdvance.outer,Reply.upper,Layout.linkBytes,PacketEncode.Frame.linkSize,o.arch] at hi lower room
  exact ⟨data.space.valid.stackRoom,by omega⟩

theorem strip_inside (o : Start p base l i b allocated code initial) (hit : Strip l q) : footprint l code q := by
  obtain ⟨low,high⟩ := strip_bounds o
  have edge := o.envelope.child.top_nat
  change l.sp.toNat-l.depth ≤ q.toNat ∧ q.toNat < l.sp.toNat+336 at hit
  simp [LookupAdvance.outer,Reply.upper,Layout.linkBytes,PacketEncode.Frame.linkSize,o.arch] at edge
  by_cases h : q.toNat < l.sp.toNat
  · refine .inr (.inr (.inl ?_))
    change (l.sp-BitVec.ofNat 64 l.depth).toNat ≤ q.toNat ∧
      q.toNat < (l.sp-BitVec.ofNat 64 l.depth).toNat + (l.depth+l.linkBytes)
    have width : (BitVec.ofNat 64 l.depth).toNat = l.depth := by
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def,width]; exact low),width]
    omega
  by_cases h' : q.toNat < l.sp.toNat+112
  · apply Or.inr; apply Or.inl
    simp [Reply.upper,Layout.linkBytes,PacketEncode.Frame.linkSize,o.arch,Crypto.Baseline.Region.Contains]
    omega
  by_cases h'' : q.toNat < l.sp.toNat+224
  · apply Or.inl; apply Or.inr
    simp [LookupAdvance.outer,NodesSend.level,Reply.upper,Layout.linkBytes,PacketEncode.Frame.linkSize,
      o.arch,Crypto.Baseline.Region.Contains,BitVec.toNat_add]
    omega
  · apply Or.inl; apply Or.inl; apply Or.inr
    simp [LookupStart.own,o.arch,Crypto.Baseline.Region.Contains,edge]
    omega

theorem shifted (o : Start p base l i b allocated code initial)
    {v : Layout} (depth : v.depth = l.depth) (linkSize : v.linkBytes = 0)
    (pos : l.sp.toNat ≤ v.sp.toNat) (limit : v.sp.toNat ≤ l.sp.toNat+224)
    (hit : v.stack.Contains q) : footprint l code q := by
  obtain ⟨low,high⟩ := strip_bounds o
  change (v.sp-BitVec.ofNat 64 v.depth).toNat ≤ q.toNat ∧
    q.toNat < (v.sp-BitVec.ofNat 64 v.depth).toNat + (v.depth+v.linkBytes) at hit
  have width : (BitVec.ofNat 64 l.depth).toNat = l.depth := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  rw [depth,linkSize,BitVec.toNat_sub_of_le (by rw [BitVec.le_def,width]; exact Nat.le_trans low pos),width] at hit
  apply strip_inside o
  unfold Strip
  omega

theorem ping_inside (o : Start p base l i b allocated code initial)
    (hit : Reply.footprint (pingLayout l) (borrow l code) q) : footprint l code q := by
  rcases hit with lent|top|stack|data
  · exact .inl (.inl (.inl lent))
  · rw [ping_upper] at top
    exact .inl (.inl (.inr top))
  · have edge := o.envelope.child.top_nat
    simp [LookupAdvance.outer,Reply.upper,Layout.linkBytes,PacketEncode.Frame.linkSize,o.arch] at edge
    have pos : (pingLayout l).sp.toNat = l.sp.toNat + 224 := by
      simp [pingLayout,Layout.linkBytes,PacketEncode.Frame.linkSize,o.arch,edge]
    exact shifted (v := pingLayout l) o rfl (by simp [Layout.linkBytes,pingLayout,PacketEncode.Frame.linkSize,o.arch])
      (by omega) (by omega) stack
  · exact .inr (.inr (.inr data))

theorem advance_inside (o : Start p base l i b allocated code initial)
    (hit : LookupAdvance.footprint (advanceLayout l) (borrow l code) q) : footprint l code q := by
  obtain ⟨low,high⟩ := strip_bounds o
  have pos : (advanceLayout l).sp.toNat = l.sp.toNat + 112 := by
    simp [advanceLayout,LookupStart.own,o.arch,BitVec.toNat_add]
    omega
  rcases hit with (lent|layer)|top|stack|data
  · exact .inl (.inl (.inl lent))
  · apply strip_inside o
    simp [LookupAdvance.outer,NodesSend.level,Reply.upper,Layout.linkBytes,PacketEncode.Frame.linkSize,
      advanceLayout,LookupStart.own,o.arch,Crypto.Baseline.Region.Contains,BitVec.toNat_add] at layer
    unfold Strip
    omega
  · apply strip_inside o
    simp [Reply.upper,Layout.linkBytes,PacketEncode.Frame.linkSize,advanceLayout,
      LookupStart.own,o.arch,Crypto.Baseline.Region.Contains,BitVec.toNat_add] at top
    unfold Strip
    omega
  · exact shifted (v := advanceLayout l) o rfl (by simp [Layout.linkBytes,advanceLayout,PacketEncode.Frame.linkSize,o.arch])
      (by omega) (by omega) stack
  · exact .inr (.inr (.inr data))

theorem Start.ping_linear (o : Start p base l i b allocated code initial) :
    Linear p (pingLayout l) (borrow l code) :=
  ⟨fun a b u v => o.linear.unique a b (ping_inside o u) (ping_inside o v),
    o.linear.contiguous,o.linear.aligned⟩

theorem Start.advance_linear (o : Start p base l i b allocated code initial) :
    Linear p (advanceLayout l) (LookupAdvance.loan (advanceLayout l) (borrow l code)) :=
  ⟨fun a b u v => o.linear.unique a b (advance_inside o u) (advance_inside o v),
    o.linear.contiguous,o.linear.aligned⟩

end Discv5.Timers.RISCV64
