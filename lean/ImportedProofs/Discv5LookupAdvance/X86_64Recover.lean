import ImportedProofs.Discv5LookupAdvance.X86_64Pack
namespace Discv5.LookupAdvance.X86_64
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

variable {l : Layout} {i : Input} {peers : Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {j : Fin 16} {cand : Candidate} {progress : Progress}

open PacketEncode (SameBytes)
open Crypto.X86_64 (byteView_read64)
open Discv5.NodeAdd.X86_64 (continuation spillAddress spillRegister Nonvolatile platformState)

theorem restore_frame (o : Start l i peers d code initial)
    (same : Retained l code (byteView (frameState initial).mem) (byteView s.mem)) :
    (∀ j < 6, s.mem.readSize .q (spillAddress initial (j+1)) = initial.regs.get (spillRegister j)) ∧
    s.mem.readSize .q initial.regs.rsp = continuation initial := by
  have valid := o.envelope.outer_valid
  have length : (outer l).bytes = 80 := by rw [o.parent]
  have baseNat : (outer l).base.toNat = initial.regs.rsp.toNat - 72 := by
    rw [o.parent]
    exact BitVec.toNat_sub_of_le o.entry.stackLower
  have low : 72 ≤ initial.regs.rsp.toNat := o.entry.stackLower
  have top : initial.regs.rsp.toNat + 8 ≤ 2^64 := by
    unfold Crypto.Baseline.Region.Valid at valid
    omega
  have protectedByte : ∀ n ≤ 6, ∀ j < 8,
      s.mem.read (spillAddress initial n + BitVec.ofNat 64 j) =
        (frameState initial).mem.read (spillAddress initial n + BitVec.ofNat 64 j) := by
    intro n hn j hj
    have loc : (spillAddress initial n + BitVec.ofNat 64 j).toNat = initial.regs.rsp.toNat - 8*n + j := by
      rw [BitVec.toNat_add,slot_nat o.entry (by omega),BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show j < 2^64 by omega),Nat.mod_eq_of_lt (by omega)]
    apply same _ (.inr ?_)
    · intro k hk eq
      have h := congrArg BitVec.toNat eq
      rw [loc,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show k < 2^64 by omega),
        Nat.mod_eq_of_lt (by omega)] at h
      omega
    · unfold Crypto.Baseline.Region.Contains
      omega
  apply saved_after o.entry _ _ top
  · intro i hi
    exact protectedByte (i+1) hi
  · have h := protectedByte 0 (by decide)
    rw [show spillAddress initial 0 = initial.regs.rsp from BitVec.sub_zero _] at h
    exact h

end Discv5.LookupAdvance.X86_64
