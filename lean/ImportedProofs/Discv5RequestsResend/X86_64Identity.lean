import ImportedProofs.Discv5RequestsResend.X86_64Compare
namespace Discv5.RequestsResend.X86_64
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


variable {k : Fin 32}

theorem node_args (base : Address) (h : Holding l j s) (peer : s.regs.rbx = (record l k.val).base) :
    Comparing l j k 0 (nodeCall base s) := by
  have z (i : Fin 32) : (field l i 0).base = (record l i.val).base := by
    simp [field,SendMessage.Layout.atOffset]
  exact ⟨h.arch,h.sp,by decide,h.slot.trans (z j).symm,peer.trans (z k).symm,rfl,h.live,h.df⟩

theorem node_entry (g : Space l i code) (h : Holding l j s)
    (peer : s.regs.rbx = (record l k.val).base) (b : CompareMapping auth (nodeCall base s) code) :
    Requirements.ByteEqual.X86_64.Entry (compareAuthority auth) (nodeCall base s) ∧
    Comparing l j k 0 (nodeCall base s) :=
  let a := node_args base h peer
  ⟨a.enter g b,a⟩

theorem node_frame (base : Address) (g : Space l i code) (h : Holding l j s) :
    Reply.CallFrame l code (byteView s.mem) (byteView (nodeCall base s).mem) :=
  call_frame g h.arch s.mem _ (sitePC base 20) h.sp

theorem node_return {xs} (en : Requirements.ByteEqual.X86_64.Entry (compareAuthority auth) (nodeCall base s))
    (run : Requirements.ByteEqual.X86_64.Completed (nodeCall base s) t xs) :
    Resumed s t (sitePC base 20) ∧ t.mem = (nodeCall base s).mem := by
  have abi := X86_64.discv5_equal.equal.abi (compareAuthority auth) (nodeCall base s) t xs en run
  have live := (X86_64.discv5_equal.equal.memorySafety (compareAuthority auth) (nodeCall base s) en).1 t xs run.1
  obtain ⟨mem,df,xmm,mmx,csr,fs,gs,_⟩ := abi.2.2.2
  have fx : fixedRegs t = fixedRegs (nodeCall base s) := by
    simp only [fixedRegs,Crypto.X86_64.platformState,fs,gs,df,xmm,mmx,csr]
  refine ⟨⟨abi.1.trans (Bucket.X86_64.read_write_word _ _ _),?_,abi.2.2.1,fx,live.2⟩,mem⟩
  rw [abi.2.1]
  exact BitVec.sub_add_cancel s.regs.rsp 8#64

theorem node_test {xs} (g : Space l i code) (h : Holding l j s)
    (d : Comparing l j k 0 (nodeCall base s))
    (en : Requirements.ByteEqual.X86_64.Entry (compareAuthority auth) (nodeCall base s))
    (run : Requirements.ByteEqual.X86_64.Completed (nodeCall base s) t xs) :
    Resumed s t (sitePC base 20) ∧ Holding l j t ∧ Reply.CallFrame l code (byteView s.mem) (byteView t.mem) ∧
    t.regs.rax = pair (byteView s.mem) l j k 0 := by
  obtain ⟨back,mem⟩ := node_return en run
  have push := node_frame base g h
  have value := d.value en run
  rw [pair_fixed g push j k d.fit] at value
  refine ⟨back,back.holds h,?_,value⟩
  rw [mem]; exact push

end Discv5.RequestsResend.X86_64
