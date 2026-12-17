import Equal.Discv5ZeroARM64
import ImportedProofs.Discv5RequestStart.Prepare
import ImportedProofs.Discv5RequestStart.ARM64Node
namespace Discv5.RequestStart.ARM64
open RequestDispatch
open RequestDispatch.ARM64
open SendMessage (Layout Input Word)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

set_option maxRecDepth 28000
set_option maxHeartbeats 2200000

variable {s t : State} {l : Layout} {i : Input} {q : Word}
variable {base : Address}
variable {code : Address → Prop} {j : Fin 32} {w : Wire}


structure ClearMapping (s : State) (image : Address → Prop) : Prop where
  loaded : Zero.ARM64.ImageLoaded s.pc s.mem
  valid : Region.Valid ⟨s.pc,40⟩
  text : ∀ q, (⟨s.pc,40⟩ : Region).Contains q → image q
  external : ¬ Zero.ARM64.Within s.pc 40 (Zero.ARM64.continuation s)
  aligned : (Zero.ARM64.continuation s).toNat % 4 = 0
  resume : s.mem.canExec (Zero.ARM64.continuation s) 4 = true
  write : s.mem.canWrite (s.readReg64 .x0) (Zero.ARM64.size s) = true

theorem clear_frame (base : Address) (_g : Space l i code) (_h : Holding l j s) :
    Reply.CallFrame l code s.mem (clearCall base s).mem :=
  fun _ _ _ => rfl

theorem clear_dest (base : Address) (h : Holding l j s) :
    Zero.ARM64.destination (clearCall base s) = (record l j.val).base := h.slot

theorem clear_entry (g : Space l i code) (h : Holding l j s)
    (b : ClearMapping (clearCall base s) code) :
    Zero.ARM64.Entry (clearCall base s) := by
  have region := record_inside g.valid j.isLt
  have align : l.sp.toNat % 16 = 0 := by rw [g.valid.stackAlign,Layout.linkBytes,h.arch]; rfl
  have ptr := clear_dest base h
  have size : Zero.ARM64.size (clearCall base s) = 152 := rfl
  have ok : Region.Valid ⟨Zero.ARM64.destination (clearCall base s),Zero.ARM64.size (clearCall base s)⟩ := by
    rw [ptr,size]; exact region.1
  refine ⟨⟨⟨b.loaded,h.live,b.external⟩,rfl,b.write,?_⟩,b.valid,ok,by change s.sp.toNat % 16 = 0; rw [h.sp]; exact align,b.aligned,b.resume⟩
  intro q a put
  have hit := MsgFinish.ARM64.within_implies_contains ok put
  rw [ptr,size] at hit
  exact (g.text q (b.text q (MsgFinish.ARM64.within_implies_contains b.valid a))).2
    (.inr (.inl (region.2 q hit)))

end Discv5.RequestStart.ARM64
