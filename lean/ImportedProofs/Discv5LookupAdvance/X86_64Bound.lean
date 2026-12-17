import ImportedProofs.Discv5LookupAdvance.X86_64Move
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

variable {pos : Nat}

theorem small_word {n : Nat} (fit : n ≤ 16) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

theorem count_choice (size : i.candidates.length ≤ 16) (early : pos < i.candidates.length) :
    countNext (BitVec.ofNat 64 pos) (BitVec.ofNat 64 i.candidates.length) = 23 := by
  simp [countNext,small_word size,small_word (show pos ≤ 16 by omega),Nat.not_le_of_gt early]

theorem count_last (n : Nat) : countNext (BitVec.ofNat 64 n) (BitVec.ofNat 64 n) = 30 := by
  simp [countNext]

theorem count_bound (o : Start l i peers d code initial) (h : Indexed l i code initial (sitePC initial.rip 21) s)
    (idx : s.regs.r12 = (BitVec.ofNat 64 pos)) (header : Header l i (byteView s.mem))
    (guard : Guard initial s) :
    let t := countState initial.rip (BitVec.ofNat 64 pos) (BitVec.ofNat 64 i.candidates.length) s
    Replay initial.rip (continuation initial) s (countTrace initial.rip (lookupArea l i.lookup).base) t ∧
      Indexed l i code initial (sitePC initial.rip (countNext (BitVec.ofNat 64 pos) (BitVec.ofNat 64 i.candidates.length))) t := by
  have word : s.mem.readSize .q ((lookupArea l i.lookup).base+48#64) =
      BitVec.ofNat 64 i.candidates.length := by
    rw [byteView_read64]
    exact header.size
  obtain ⟨path,ct⟩ := count_run o.entry (h.toPinned.cursor o guard) h.lookup idx word (o.valid 30)
  have held := travel_countState s initial.rip (BitVec.ofNat 64 pos) (BitVec.ofNat 64 i.candidates.length)
  exact ⟨path,held.pins h ct.pc⟩

theorem ask_choice (size : i.candidates.length ≤ 16) (early : pos < i.candidates.length) :
    askNext (BitVec.ofNat 64 pos) (BitVec.ofNat 64 i.candidates.length) = 34 := by
  simp [askNext,small_word size,small_word (show pos ≤ 16 by omega),Nat.not_le_of_gt early]

theorem ask_last (n : Nat) : askNext (BitVec.ofNat 64 n) (BitVec.ofNat 64 n) = 59 := by
  simp [askNext]

theorem ask_bound (o : Start l i peers d code initial) (h : Indexed l i code initial (sitePC initial.rip 32) s)
    (idx : s.regs.r12 = (BitVec.ofNat 64 pos)) (header : Header l i (byteView s.mem))
    (guard : Guard initial s) :
    let t := askState initial.rip (BitVec.ofNat 64 pos) (BitVec.ofNat 64 i.candidates.length) s
    Replay initial.rip (continuation initial) s (askTrace initial.rip (lookupArea l i.lookup).base) t ∧
      Indexed l i code initial (sitePC initial.rip (askNext (BitVec.ofNat 64 pos) (BitVec.ofNat 64 i.candidates.length))) t := by
  have word : s.mem.readSize .q ((lookupArea l i.lookup).base+48#64) =
      BitVec.ofNat 64 i.candidates.length := by
    rw [byteView_read64]
    exact header.size
  obtain ⟨path,ct⟩ := ask_run o.entry (h.toPinned.cursor o guard) h.lookup idx word (o.valid 59)
  have held := travel_askState s initial.rip (BitVec.ofNat 64 pos) (BitVec.ofNat 64 i.candidates.length)
  exact ⟨path,held.pins h ct.pc⟩

end Discv5.LookupAdvance.X86_64
