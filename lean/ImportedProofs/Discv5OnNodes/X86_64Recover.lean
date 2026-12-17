import ImportedProofs.Discv5OnNodes.X86_64Guard
namespace Discv5.OnNodes.X86_64
open OnPong (Bounds top own borrow reserve outer Setup SaveFrame Below in_word offset_record
  Query shape Decoded hdr records header_in field number width readId counts scratch_size)
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu}
variable {n j : Nat} {q : Address}

abbrev Returned := RequestEnd.X86_64.Returned

open PacketEncode (SameBytes)
open Crypto.X86_64 (byteView_read64)
open Discv5.NodeAdd.X86_64 (continuation spillAddress spillRegister Nonvolatile platformState)

theorem restore_frame (o : Start l i d code initial)
    (same : Retained l code (byteView (frameState initial).mem) (byteView s.mem)) :
    (∀ j < 6, s.mem.readSize .q (spillAddress initial (j+1)) = initial.regs.get (spillRegister j)) ∧
    s.mem.readSize .q initial.regs.rsp = continuation initial := by
  have valid := o.envelope.valid
  have length : (own l).bytes = 80 := by rw [o.parent]
  have baseNat : (own l).base.toNat = initial.regs.rsp.toNat - 72 := by
    rw [o.parent]
    exact BitVec.toNat_sub_of_le o.entry.stackLower
  have low : 72 ≤ initial.regs.rsp.toNat := o.entry.stackLower
  have top : initial.regs.rsp.toNat + 8 ≤ 2^64 := by
    unfold Crypto.Baseline.Region.Valid at valid
    omega
  apply saved_after o.entry _ _ top
  · intro i hi j hj
    apply same _ (.inr ⟨o.covers (slot_inside o.entry (by omega) (by omega) hj),?_⟩)
    intro bad
    have slot := slot_nat o.entry (n := i+1) (by omega)
    have endAt : (spillAddress initial (i+1) + BitVec.ofNat 64 j).toNat <
        (own l).base.toNat + 16 := bad.2
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by have := initial.regs.rsp.isLt; omega)] at endAt
    omega
  · intro j hj
    apply same _ (.inr ?_)
    have address : (initial.regs.rsp + BitVec.ofNat 64 j).toNat =
        initial.regs.rsp.toNat + j := by
      rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
    refine ⟨?_,?_⟩
    · unfold Crypto.Baseline.Region.Contains
      omega
    · intro bad
      have endAt : (initial.regs.rsp + BitVec.ofNat 64 j).toNat < (own l).base.toNat + 16 := bad.2
      omega

theorem leave (o : Start l i d code initial) (e : Pinned l code initial (sitePC initial.rip 95) t)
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

end Discv5.OnNodes.X86_64
