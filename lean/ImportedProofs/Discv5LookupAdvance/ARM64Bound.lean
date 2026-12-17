import ImportedProofs.Discv5LookupAdvance.ARM64Move
namespace Discv5.LookupAdvance.ARM64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.ARM64
open SendMessage (Layout)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {peers : Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {j : Fin 16} {cand : Candidate} {progress : Progress}

variable {pos : Nat}

theorem small_word {n : Nat} (fit : n ≤ 16) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

theorem count_choice (size : i.candidates.length ≤ 16) (early : pos < i.candidates.length) :
    countNext (BitVec.ofNat 64 pos) (BitVec.ofNat 64 i.candidates.length) = 25 := by
  simp [countNext,small_word size,small_word (show pos ≤ 16 by omega),Nat.not_le_of_gt early]

theorem count_last (n : Nat) : countNext (BitVec.ofNat 64 n) (BitVec.ofNat 64 n) = 33 := by
  simp [countNext]

theorem count_bound (o : Start l i peers d code initial) (h : Indexed l i code initial (sitePC initial.pc 22) s)
    (idx : s.readReg64 (.gpr 21) = (BitVec.ofNat 64 pos)) (header : Header l i s.mem)
    (guard : Guard initial s)
    (grant : s.mem.canRead ((lookupArea l i.lookup).base+48) 8 = true) :
    let t := countState initial.pc (BitVec.ofNat 64 pos) (BitVec.ofNat 64 i.candidates.length) s
    Replay initial.pc (continuation initial) s (countTrace initial.pc (lookupArea l i.lookup).base) t ∧
      Indexed l i code initial (sitePC initial.pc (countNext (BitVec.ofNat 64 pos) (BitVec.ofNat 64 i.candidates.length))) t := by
  obtain ⟨path,ct⟩ := count_run o.entry (h.toPinned.cursor o guard) h.lookup idx grant header.size
  have held := travel_countState s initial.pc (BitVec.ofNat 64 pos) (BitVec.ofNat 64 i.candidates.length)
  exact ⟨path,held.pins h ct.pc⟩

theorem ask_choice (size : i.candidates.length ≤ 16) (early : pos < i.candidates.length) :
    askNext (BitVec.ofNat 64 pos) (BitVec.ofNat 64 i.candidates.length) = 38 := by
  simp [askNext,small_word size,small_word (show pos ≤ 16 by omega),Nat.not_le_of_gt early]

theorem ask_last (n : Nat) : askNext (BitVec.ofNat 64 n) (BitVec.ofNat 64 n) = 64 := by
  simp [askNext]

theorem ask_bound (o : Start l i peers d code initial) (h : Indexed l i code initial (sitePC initial.pc 35) s)
    (idx : s.readReg64 (.gpr 21) = (BitVec.ofNat 64 pos)) (header : Header l i s.mem)
    (guard : Guard initial s)
    (grant : s.mem.canRead ((lookupArea l i.lookup).base+48) 8 = true) :
    let t := askState initial.pc (BitVec.ofNat 64 pos) (BitVec.ofNat 64 i.candidates.length) s
    Replay initial.pc (continuation initial) s (askTrace initial.pc (lookupArea l i.lookup).base) t ∧
      Indexed l i code initial (sitePC initial.pc (askNext (BitVec.ofNat 64 pos) (BitVec.ofNat 64 i.candidates.length))) t := by
  obtain ⟨path,ct⟩ := ask_run o.entry (h.toPinned.cursor o guard) h.lookup idx grant header.size
  have held := travel_askState s initial.pc (BitVec.ofNat 64 pos) (BitVec.ofNat 64 i.candidates.length)
  exact ⟨path,held.pins h ct.pc⟩

end Discv5.LookupAdvance.ARM64
