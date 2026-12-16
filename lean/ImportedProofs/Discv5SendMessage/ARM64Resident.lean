import ImportedProofs.Discv5SendMessage.ARM64Across

namespace Discv5.SendMessage.ARM64
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {s : State} {j : Nat} {code : Address → Prop}

open PacketEncode.ARM64 (fixedRegs)
open Discv5.Bucket.ARM64 (pushed offset_in savedBytes saved_length stack)

variable {initial t : State}

structure Resident (l : Layout) (code : Address → Prop)
    (initial s : State) : Prop where
  fields : fixedRegs s = fixedRegs initial
  kept : Preserved l code (pushed initial 6).mem s.mem

theorem Resident.advance (h : Resident l code initial s)
    (fields : fixedRegs t = fixedRegs s)
    (keep : Preserved l code s.mem t.mem) : Resident l code initial t :=
  ⟨fields.trans h.fields,h.kept.trans keep⟩

theorem Resident.unchanged (h : Resident l code initial s)
    (fields : fixedRegs t = fixedRegs s)
    (same : t.mem = s.mem) : Resident l code initial t :=
  ⟨fields.trans h.fields,by rw [same]; exact h.kept⟩

theorem Resident.loaded (h : Resident l code initial s)
    (entry : SaveEntry initial)
    (image : ∀ q, (callerCode initial).Contains q → code q)
    (exec : ∀ k : Site, s.mem.canExec (sitePC initial.pc k) 4 = true) :
    ImageLoaded initial.pc s.mem := by
  have pushedImage : ImageLoaded initial.pc (pushed initial 6).mem := by
    rw [(setup_cursor initial).2.2.1]
    exact caller_image_after_pushes entry (by rw [saved_length])
  intro k
  obtain ⟨align,_,encoded⟩ := pushedImage k
  have same (j : Nat) (hj : j < 4) :
      s.mem.read8 (sitePC initial.pc k + BitVec.ofNat 64 j) =
      (pushed initial 6).mem.read8 (sitePC initial.pc k + BitVec.ofNat 64 j) := by
    apply h.kept.image _ (image _ ?_)
    have fit : 4 * k.val + j < (callerCode initial).size := by
      change 4 * k.val + j < 372
      have := k.isLt
      omega
    have within := offset_in entry.callerCodeValid fit
    change (callerCode initial).Contains (initial.pc + BitVec.ofNat 64 (4*k.val+j)) at within
    rwa [BitVec.ofNat_add,← BitVec.add_assoc] at within
  refine ⟨align,exec k,Eq.trans ?_ encoded⟩
  unfold Memory.read32
  rw [same 0 (by decide),same 1 (by decide),same 2 (by decide),same 3 (by decide)]

end Discv5.SendMessage.ARM64
