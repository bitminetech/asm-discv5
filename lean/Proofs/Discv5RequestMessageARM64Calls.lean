import Proofs.Discv5RequestMessageARM64Prepare
import Requirements.Discv5StoreBEARM64
import Requirements.Discv5RLPUIntARM64
import Requirements.Discv5MsgFinishARM64

namespace Discv5.RequestMessage.ARM64

open Arm64 Discv5.Baseline
open Discv5.Model.NodeCount.ARM64 (writeAt)
open Discv5.Bucket.ARM64 (offset_in read32_agrees)

abbrev CheckedStore := Equal StoreBE.ARM64.requirements
abbrev CheckedUInt := Equal RLPUInt.ARM64.requirements
abbrev CheckedFinish := Equal MsgFinish.ARM64.requirements

def enter (s : State) (resume target : Address) : State := writeAt s 30 resume target

theorem direct_call {initial s : State} {i j : Site} (entry : Entry initial) (cursor : Cursor initial i s)
    (offset target : Address) (code : instructions[i.val]! = .bl offset)
    (link : BitVec.ofNat 64 (4 * i.val) + 4#64 = BitVec.ofNat 64 (4 * j.val))
    (callTarget : sitePC initial.pc i + offset = target) :
    Replay initial.pc (returnPC initial) s [plain initial.pc i] (enter s (sitePC initial.pc j) target) := by
  apply cursor.instruction entry
  · rw [code]
    change enter s (s.pc + 4#64) (s.pc + offset) = _
    rw [cursor.pc, site_add _ i j _ link, callTarget]
  · rw [code]
    exact congrArg (fun p => (⟨p, none, none⟩ : Access)) cursor.pc

theorem site_nat {s : State} (entry : Entry s) (i : Site) :
    (sitePC s.pc i).toNat = s.pc.toNat + 4 * i.val := by
  have bound := entry.callerValid
  change s.pc.toNat + 224 ≤ 2^64 at bound
  have small := i.isLt
  unfold sitePC
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

theorem caller_point {s : State} (entry : Entry s) (i : Site) : (callerCode s).Contains (sitePC s.pc i) :=
  offset_in entry.callerValid (by change 4 * i.val < 224; have := i.isLt; omega)

theorem caller_exec {s : State} (entry : Entry s) (i : Site) :
    s.mem.canExec (sitePC s.pc i) 4 = true := (entry.callerImage i).2.1

theorem store_code_nat {s : State} (entry : Entry s) : (storeTarget s.pc).toNat = s.pc.toNat - 0x2910 :=
  BitVec.toNat_sub_of_le (by have := entry.calleesBelow; change 0x2910 ≤ s.pc.toNat; omega)

theorem uint_code_nat {s : State} (entry : Entry s) : (uintTarget s.pc).toNat = s.pc.toNat - 0x2820 :=
  BitVec.toNat_sub_of_le (by have := entry.calleesBelow; change 0x2820 ≤ s.pc.toNat; omega)

theorem finish_code_nat {s : State} (entry : Entry s) : (finishTarget s.pc).toNat = s.pc.toNat - 0x580 :=
  BitVec.toNat_sub_of_le (by have := entry.calleesBelow; change 0x580 ≤ s.pc.toNat; omega)

theorem store_code_valid {s : State} (entry : Entry s) : (storeCode s).Valid := by
  change (storeTarget s.pc).toNat + 28 ≤ 2^64
  rw [store_code_nat entry]
  have := s.pc.isLt
  have := entry.calleesBelow
  omega

theorem uint_code_valid {s : State} (entry : Entry s) : (uintCode s).Valid := by
  change (uintTarget s.pc).toNat + RLPUInt.ARM64.words.length * 4 ≤ 2^64
  rw [uint_code_nat entry]
  have := s.pc.isLt
  have := entry.calleesBelow
  have length : RLPUInt.ARM64.words.length * 4 ≤ 0x2820 := by decide
  omega

theorem finish_code_valid {s : State} (entry : Entry s) : (finishCode s).Valid := by
  change (finishTarget s.pc).toNat + 152 ≤ 2^64
  rw [finish_code_nat entry]
  have := s.pc.isLt
  have := entry.calleesBelow
  omega

theorem read32_loan {s : State} {m : Memory} (entry : Entry s) (frame : MemFrame s m)
    (r : Region) (listed : r ∈ code s) (valid : r.Valid) (off : Nat) (fit : off + 4 ≤ r.size) :
    m.read32 (r.base + BitVec.ofNat 64 off) = s.mem.read32 (r.base + BitVec.ofNat 64 off) := by
  apply read32_agrees
  intro i hi
  apply frame.outside
  apply code_outside entry listed
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact offset_in valid (by omega)

theorem store_live {s : State} {m : Memory} (entry : Entry s) (frame : MemFrame s m) :
    StoreBE.ARM64.HasImage (storeTarget s.pc) m := by
  intro i
  obtain ⟨aligned, executable, word⟩ := entry.storeImage i
  refine ⟨aligned, (frame.execute _ _).trans executable, ?_⟩
  have same := read32_loan entry frame (storeCode s) (by simp [code]) (store_code_valid entry)
    (4 * i.val) (by have := i.isLt; change 4 * i.val + 4 ≤ 28; change i.val < 7 at this; omega)
  exact same.trans word

theorem uint_live {s : State} {m : Memory} (entry : Entry s) (frame : MemFrame s m) :
    RLPUInt.ARM64.ImageLoaded (uintTarget s.pc) m := by
  intro i
  obtain ⟨aligned, executable, word⟩ := entry.uintImage i
  refine ⟨aligned, (frame.execute _ _).trans executable, ?_⟩
  have same := read32_loan entry frame (uintCode s) (by simp [code]) (uint_code_valid entry)
    (4 * i.val) (by have := i.isLt; change 4 * i.val + 4 ≤ 84; omega)
  exact same.trans word

end Discv5.RequestMessage.ARM64
