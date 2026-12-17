import ImportedProofs.Discv5LookupAdvance.RISCV64Move
noncomputable section

namespace Discv5.LookupAdvance.RISCV64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.RISCV64
open SendMessage (Layout)
open LeanRV64D LeanRV64D.Functions
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (savedGpr advanceData)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Baseline
open PacketEncode.RISCV64 (fixedRegs)

open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (stackPointer)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {peers : Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {j : Fin 16} {cand : Candidate} {progress : Progress}

variable {pos : Nat}

theorem small_word {n : Nat} (fit : n ≤ 16) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

theorem count_choice (size : i.candidates.length ≤ 16) (early : pos < i.candidates.length) :
    countNext (BitVec.ofNat 64 pos) (BitVec.ofNat 64 i.candidates.length) = 29 := by
  simp [countNext,small_word size,small_word (show pos ≤ 16 by omega),Nat.not_le_of_gt early]

theorem count_last (n : Nat) : countNext (BitVec.ofNat 64 n) (BitVec.ofNat 64 n) = 39 := by
  simp [countNext]

theorem count_bound (_o : Start p base l i peers d code initial) (h : Indexed p base l i code initial (sitePC base 27) s)
    (idx : s.regs.get? .x19 = some (BitVec.ofNat 64 pos)) (header : Header l i (ramView p s))
    (guard : Guard p base initial s)
    (grant : WordRead p (put s .nextPC (fallPC base 27)) ((lookupArea l i.lookup).base+48)) :
    let t := countState base (BitVec.ofNat 64 pos) (BitVec.ofNat 64 i.candidates.length) s
    BodyReplay base (link initial) s (countTrace base (lookupArea l i.lookup).base) t ∧
      Indexed p base l i code initial (sitePC base (countNext (BitVec.ofNat 64 pos) (BitVec.ofNat 64 i.candidates.length))) t ∧ Guard p base initial t := by
  have word : mappedBytes (view p s) ((lookupArea l i.lookup).base+48#64) 8 =
      BitVec.ofNat 64 i.candidates.length := by
    rw [← view_word]
    exact header.size
  obtain ⟨path,kept⟩ := count_run guard h.pc h.lookup idx grant word
  have held := travel_countState s base (BitVec.ofNat 64 pos) (BitVec.ofNat 64 i.candidates.length)
  exact ⟨path,held.pins h (read_put _ _ _),fun t k m => guard t (kept.trans k) m⟩

theorem ask_choice (size : i.candidates.length ≤ 16) (early : pos < i.candidates.length) :
    askNext (BitVec.ofNat 64 pos) (BitVec.ofNat 64 i.candidates.length) = 43 := by
  simp [askNext,small_word size,small_word (show pos ≤ 16 by omega),Nat.not_le_of_gt early]

theorem ask_last (n : Nat) : askNext (BitVec.ofNat 64 n) (BitVec.ofNat 64 n) = 69 := by
  simp [askNext]

theorem ask_bound (_o : Start p base l i peers d code initial) (h : Indexed p base l i code initial (sitePC base 41) s)
    (idx : s.regs.get? .x19 = some (BitVec.ofNat 64 pos)) (header : Header l i (ramView p s))
    (guard : Guard p base initial s)
    (grant : WordRead p (put s .nextPC (fallPC base 41)) ((lookupArea l i.lookup).base+48)) :
    let t := askState base (BitVec.ofNat 64 pos) (BitVec.ofNat 64 i.candidates.length) s
    BodyReplay base (link initial) s (askTrace base (lookupArea l i.lookup).base) t ∧
      Indexed p base l i code initial (sitePC base (askNext (BitVec.ofNat 64 pos) (BitVec.ofNat 64 i.candidates.length))) t ∧ Guard p base initial t := by
  have word : mappedBytes (view p s) ((lookupArea l i.lookup).base+48#64) 8 =
      BitVec.ofNat 64 i.candidates.length := by
    rw [← view_word]
    exact header.size
  obtain ⟨path,kept⟩ := ask_run guard h.pc h.lookup idx grant word
  have held := travel_askState s base (BitVec.ofNat 64 pos) (BitVec.ofNat 64 i.candidates.length)
  exact ⟨path,held.pins h (read_put _ _ _),fun t k m => guard t (kept.trans k) m⟩

end Discv5.LookupAdvance.RISCV64
