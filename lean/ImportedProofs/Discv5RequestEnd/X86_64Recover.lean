import ImportedProofs.Discv5RequestEnd.X86_64Approach
namespace Discv5.RequestEnd.X86_64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.X86_64
open SendMessage (Layout)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {book : LookupAdvance.Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupStart (borrow reserve own top Bounds SaveFrame)
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

open PacketEncode (SameBytes)
open Crypto.X86_64 (byteView_read64)
open Discv5.NodeAdd.X86_64 (continuation spillAddress spillRegister Nonvolatile platformState)

theorem restore_frame (o : Start l i book d code initial)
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

theorem leave (o : Start l i book d code initial) (e : Pinned l code initial (sitePC initial.rip 60) t)
    (guard : Guard initial t) :
    ∃ v, Replay initial.rip (continuation initial) t (finishTrace initial) v ∧ v.mem = t.mem ∧
      Returned initial v ∧ v.regs.rax = t.regs.rax := by
  have loaded := o.loaded (e.text o)
  obtain ⟨words,link⟩ := restore_frame o e.frame
  have top : t.regs.rsp = (stack initial).base := by
    exact e.sp.trans o.sp.symm
  have cur := e.cursor o guard
  obtain ⟨v,path,pc,sp',live,mem,res,regs,machine⟩ := finish o.entry cur top words o.back link
  have platform' := PacketEncode.X86_64.platform_of_kept machine
  exact ⟨v,path,mem,⟨pc,sp',live,regs,platform'.trans e.fixed⟩,res⟩

end Discv5.RequestEnd.X86_64
