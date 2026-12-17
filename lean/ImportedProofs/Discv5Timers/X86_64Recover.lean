import Proofs.Discv5TimersX86_64Saved
import ImportedProofs.Discv5Timers.X86_64Start

noncomputable section
namespace Discv5.Timers.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

open SendMessage (Layout)
open RequestDispatch
open LookupAdvance (Unchanged)
open Crypto.X86_64 (byteView byteView_read64)

set_option maxRecDepth 38000
set_option maxHeartbeats 3800000

open PacketEncode.X86_64 (fixedRegs)

variable {l : Layout} {i : Input} {b : Calls} {allocated : Bool} {code : Word → Prop} {initial s t u : Cpu}
variable {op : Op} {j : Nat} {c : Driver l i b allocated code initial}

variable {auth : MsgFinish.X86_64.Authority}



open PacketEncode (SameBytes)
open Crypto.X86_64 (byteView_read64)
open Discv5.NodeAdd.X86_64 (continuation spillAddress spillRegister Nonvolatile platformState)

theorem restore_frame (o : Start l i b allocated code initial)
    (same : Retained l code (byteView (frameState initial).mem) (byteView s.mem)) :
    (∀ j < 6, s.mem.readSize .q (spillAddress initial (j+1)) = initial.regs.get (spillRegister j)) ∧
    s.mem.readSize .q initial.regs.rsp = continuation initial := by
  have valid := o.envelope.valid
  have length : (own l).bytes = 64 := by rw [o.parent]
  have baseNat : (own l).base.toNat = initial.regs.rsp.toNat - 56 := by
    rw [o.parent]
    exact BitVec.toNat_sub_of_le o.entry.stackLower
  have low : 56 ≤ initial.regs.rsp.toNat := o.entry.stackLower
  have top : initial.regs.rsp.toNat + 8 ≤ 2^64 := by
    unfold Crypto.Baseline.Region.Valid at valid
    omega
  apply saved_after o.entry _ _ top
  · exact fun q b => same q (.inr (o.covers b))
  · intro j hj
    apply same _ (.inr ?_)
    unfold Crypto.Baseline.Region.Contains
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
    omega

theorem leave (o : Start l i b allocated code initial) (e : Pinned l i code initial .leave t) :
    ∃ v, Replay initial.rip (continuation initial) t (finishTrace initial) v ∧ v.mem = t.mem ∧
      Returned initial v ∧ v.regs.rax = t.regs.rax := by
  obtain ⟨words,link⟩ := restore_frame o e.frame
  have top : t.regs.rsp = (stack initial).base := by
    exact e.sp.trans o.sp.symm
  have cur := e.pc
  obtain ⟨v,path,pc,sp',live,mem,res,regs,machine⟩ := finish o.entry cur top words o.back link
  have platform' := PacketEncode.X86_64.platform_of_kept machine
  exact ⟨v,path,mem,⟨pc,sp',live,regs,platform'.trans e.fixed⟩,res⟩

theorem leave_step (o : Start l i b allocated code initial) (h : Pinned l i code initial .leave s) :
    Pass auth c .leave s none := by
  obtain ⟨t,path,m,ret,_⟩ := leave o h
  refine read_step (op := .leave) trivial rfl path m ⟨ret,?_⟩
  rw [memory_eq m]
  exact h.text o

end Discv5.Timers.X86_64
