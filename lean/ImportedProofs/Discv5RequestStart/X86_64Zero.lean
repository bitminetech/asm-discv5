import ImportedProofs.Discv5RequestStart.X86_64Clear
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


theorem clear_return {xs} (en : Zero.X86_64.Entry (zeroAuthority auth) (clearCall base s))
    (run : Zero.X86_64.Completed (clearCall base s) t xs) :
    Resumed s t (sitePC base 25) := by
  have abi := X86_64.discv5_zero.equal.abi (zeroAuthority auth) (clearCall base s) t xs en run
  have fx := congrArg fixedRegs abi.1
  refine ⟨abi.2.2.trans (Bucket.X86_64.read_write_word _ _ _),?_,?_,
    fx,(congrArg Cpu.ms abi.1).trans en.live⟩
  · rw [abi.2.1]; exact BitVec.sub_add_cancel s.regs.rsp 8#64
  · have rbx := congrArg (fun u : Cpu => u.regs.rbx) abi.1
    have rbp := congrArg (fun u : Cpu => u.regs.rbp) abi.1
    have r12 := congrArg (fun u : Cpu => u.regs.r12) abi.1
    have r13 := congrArg (fun u : Cpu => u.regs.r13) abi.1
    have r14 := congrArg (fun u : Cpu => u.regs.r14) abi.1
    have r15 := congrArg (fun u : Cpu => u.regs.r15) abi.1
    exact ⟨rbx,rbp,r12,r13,r14,r15⟩

private theorem view_read (m : Mem) (x : Address) : (byteView m).read8 x = m.read x := rfl

theorem cleared {xs} (g : Space l i code) (h : Holding l j s)
    (en : Zero.X86_64.Entry (zeroAuthority auth) (clearCall base s)) (run : Zero.X86_64.Completed (clearCall base s) t xs) :
    Resumed s t (sitePC base 25) ∧ Holding l j t ∧ Cleared l code j (byteView s.mem) (byteView t.mem) := by
  have back := clear_return en run
  have push := clear_frame base g h
  have written := (X86_64.discv5_zero.equal.reference (zeroAuthority auth) (clearCall base s) t xs en run).2
  refine ⟨back,back.holds h,?_,?_⟩
  · intro x hit stack miss
    have length : (clearCall base s).regs.rsi.toNat = 152 := rfl
    have a := written x
    rw [clear_dest base h,length,Zero.reference,if_neg (show ¬ ((record l j.val).base.toNat ≤ x.toNat ∧ x.toNat < (record l j.val).base.toNat + 152) from miss)] at a
    refine Eq.trans ?_ (push x hit stack)
    rw [view_read,view_read]
    exact a
  · intro x hit
    have length : (clearCall base s).regs.rsi.toNat = 152 := rfl
    have a := written x
    rw [clear_dest base h,length,Zero.reference,if_pos (show (record l j.val).base.toNat ≤ x.toNat ∧ x.toNat < (record l j.val).base.toNat + 152 from hit)] at a
    rw [view_read]
    exact a

theorem node_written {xs} {before : Arm64.Memory} (g : Space l i code) (h : Holding l j s)
    (src : Source l code q) (out : Cleared l code j before (byteView s.mem))
    (args : CopyArgs l (record l j.val).base q 104 (nodeCall base s))
    (en : Copy.X86_64.Entry (copyAuthority auth) (nodeCall base s)) (run : Copy.X86_64.Completed (nodeCall base s) t xs) :
    Resumed s t (sitePC base 29) ∧ Holding l j t ∧
    Prepared l code j q before (byteView t.mem) := by
  have push := node_frame base g h
  have copy := args.effect (code := code) en run
  have back := node_return en run
  exact ⟨back,back.holds h,prepare g src out push copy⟩

end Discv5.RequestStart.X86_64
