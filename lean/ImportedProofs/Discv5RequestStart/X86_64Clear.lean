import Equal.Discv5ZeroX86_64
import ImportedProofs.Discv5RequestStart.Prepare
import ImportedProofs.Discv5RequestStart.X86_64Node
namespace Discv5.RequestStart.X86_64
open RequestDispatch
open RequestDispatch.X86_64
open SendMessage (Layout Input Word)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

set_option maxRecDepth 28000
set_option maxHeartbeats 2200000

variable {s t : Cpu} {l : Layout} {i : Input} {q : Word}
variable {auth : MsgFinish.X86_64.Authority}
variable {base : Address}
variable {code : Address → Prop} {j : Fin 32} {w : Wire}


def zeroAuthority (a : MsgFinish.X86_64.Authority) : Zero.X86_64.Grants :=
  ⟨a.executable,a.readable,a.writable⟩

structure ClearMapping (auth : MsgFinish.X86_64.Authority) (s : Cpu) (image : Address → Prop) : Prop where
  loaded : Zero.X86_64.ImageLoaded s.rip s.mem
  valid : (Zero.X86_64.codeExtent s).Valid
  text : ∀ q, (Zero.X86_64.codeExtent s).Contains q → image q
  canonicalBack : canonical (Zero.X86_64.continuation s) = true
  resume : auth.executable (Zero.X86_64.continuation s)
  external : ¬ (Zero.X86_64.codeExtent s).Contains (Zero.X86_64.continuation s)
  fetch : ∀ q, (Zero.X86_64.codeExtent s).Contains q → auth.executable q ∧ canonical q = true
  write : ∀ q, (Zero.X86_64.outputExtent s).Contains q → auth.writable q ∧ canonical q = true
  stack : ∀ q, (Zero.X86_64.returnSlot s).Contains q → auth.readable q ∧ canonical q = true

theorem clear_frame (base : Address) (g : Space l i code) (h : Holding l j s) :
    Reply.CallFrame l code (byteView s.mem) (byteView (clearCall base s).mem) :=
  call_frame g h.arch s.mem _ (sitePC base 25) h.sp

theorem clear_dest (base : Address) (h : Holding l j s) :
    (clearCall base s).regs.rdi = (record l j.val).base := h.slot

theorem clear_entry (g : Space l i code) (h : Holding l j s)
    (b : ClearMapping auth (clearCall base s) code) :
    Zero.X86_64.Entry (zeroAuthority auth) (clearCall base s) := by
  have region := record_inside g.valid j.isLt
  have align : l.sp.toNat % 16 = 8 := by rw [g.valid.stackAlign,Layout.linkBytes,h.arch]; rfl
  have dst : Zero.X86_64.outputExtent (clearCall base s) = native (record l j.val) := by
    rw [Zero.X86_64.outputExtent,clear_dest base h]; rfl
  have sp : (clearCall base s).regs.rsp = l.sp := h.sp
  have slot : SendMessage.Within (⟨l.sp,8⟩ : Crypto.Baseline.Region) l.stack := by
    have link : l.linkBytes = 8 := by rw [Layout.linkBytes,h.arch]; rfl
    have a := g.stackAt_in (off := 0) (n := 8) (Nat.zero_le _) (by omega)
    simpa only [stackAt,BitVec.sub_zero,BitVec.ofNat_eq_ofNat] using a
  refine ⟨b.loaded,h.live,h.df,b.valid,?_,?_,?_,?_,by rw [sp]; exact align,
    b.canonicalBack,b.resume,b.external,b.fetch,b.write,b.stack⟩
  · rw [dst]; exact region.1
  · rw [Zero.X86_64.returnSlot,sp]; exact slot.1
  · rw [dst]
    exact fun q a put => (g.text q (b.text q a)).2 (.inr (.inl (region.2 q put)))
  · rw [dst,Zero.X86_64.returnSlot,sp]
    exact fun q a put => g.valid.stackState q ⟨slot.2 q a,region.2 q put⟩

end Discv5.RequestStart.X86_64
