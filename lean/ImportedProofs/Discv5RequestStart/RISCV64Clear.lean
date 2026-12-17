import Equal.Discv5ZeroRISCV64
import ImportedProofs.Discv5RequestStart.Prepare
import ImportedProofs.Discv5RequestStart.RISCV64Node
noncomputable section

namespace Discv5.RequestStart.RISCV64
open RequestDispatch
open RequestDispatch.RISCV64
open SendMessage (Layout Input Word)
open LeanRV64D LeanRV64D.Functions
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (savedGpr advanceData)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Baseline
open PacketEncode.RISCV64 (fixedRegs)

set_option maxRecDepth 28000
set_option maxHeartbeats 2200000

variable {s t : Machine} {l : Layout} {i : Input} {q : Word}
variable {p : Placement} {base : Address}
variable {code : Address → Prop} {j : Fin 32} {w : Wire}


open StoreBE.RISCV64 (pointer)

structure ClearMapping (p : Placement) (base : Address) (s : Machine) (image : Address → Prop) : Prop where
  env : Zero.RISCV64.LinuxBoundary (MsgFinish.RISCV64.headerLayout p) p.ordinary s base
  loaded : Zero.RISCV64.CodeLoaded (MsgFinish.RISCV64.headerLayout p) s base
  valid : (Zero.RISCV64.code base).Valid
  text : ∀ q, (Zero.RISCV64.code base).Contains q → image q
  aligned : base.toNat % 4 = 0
  linkAligned : Sail.BitVec.access (StoreBE.RISCV64.link s) 0 = 0#1
  resume : p.executable (StoreBE.RISCV64.link s)
  outside : ¬ (Zero.RISCV64.code base).Contains (StoreBE.RISCV64.link s)

theorem clear_frame (base : Address) (p : Placement) (_g : Space l i code) (_h : Holding l j s) :
    Reply.CallFrame l code (ramView p s) (ramView p (clearCall s base (record l j.val).base)) :=
  fun _ _ _ => rfl

theorem clear_dest (base : Address) (_h : Holding l j s) :
    pointer (clearCall s base (record l j.val).base) = (record l j.val).base ∧
    (Zero.RISCV64.count (clearCall s base (record l j.val).base)).toNat = 152 := by
  constructor
  all_goals
    first | unfold pointer | unfold Zero.RISCV64.count
    unfold clearCall called advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
    rw [read_put]
    rfl

theorem clear_entry (g : Space l i code) (h : Holding l j s)
    (b : ClearMapping p (childPC base .zero) (clearCall s base (record l j.val).base) code) :
    Zero.RISCV64.Entry (MsgFinish.RISCV64.headerLayout p) p.ordinary (childPC base .zero) (clearCall s base (record l j.val).base) := by
  have region := record_inside g.valid j.isLt
  have align : l.sp.toNat % 16 = 0 := by rw [g.valid.stackAlign,Layout.linkBytes,h.arch]; rfl
  obtain ⟨ptr,size⟩ := clear_dest base h
  have dst : Zero.RISCV64.output (clearCall s base (record l j.val).base) = native (record l j.val) := by
    rw [Zero.RISCV64.output,ptr,size]; rfl
  refine ⟨b.env,b.loaded,b.valid,?_,?_,b.aligned,read_put _ _ _,?_,?_,⟨_,?_,align⟩,?_,
    b.linkAligned,b.resume,b.outside⟩
  · rw [dst]; exact region.1
  · rw [dst]
    exact fun q a put => (g.text q (b.text q a)).2 (.inr (.inl (region.2 q put)))
  all_goals
    try unfold pointer
    try unfold Zero.RISCV64.count
    try unfold StoreBE.RISCV64.link
    unfold clearCall called advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
    first | exact h.sp | rw [read_put]; rfl

end Discv5.RequestStart.RISCV64
