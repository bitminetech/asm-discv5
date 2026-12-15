import Proofs.Discv5ShellReceiveMacOSArm64TimerRecord

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (Within observe Observation)
open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

open Discv5.ShellReceive.MacOSQueue (CancelState)

namespace Timer

variable {c : Context} {s t u : State}

open Discv5.ShellReceive.MacOSQueue (Queue)
open Discv5.Bucket.ARM64 (read64_write64 read64_write64_disjoint write64_outside)

open Changes (Allows)
open Discv5.Bucket.ARM64 (write64_bytes)

theorem quad {allowed : Address → Prop} {m t : Memory} {p : Address}
    (h : Changes allowed m t) (v : Address) (ok : Allows allowed p 8) :
    Changes allowed m (t.write64 p v) := by
  rw [write64_bytes]; exact h.bytes _ ok

def recordBytes (sp : Address) := Within (atOffset sp 64) 48

theorem record_slot (sp : Address) (off size : Nat) (low : 64 ≤ off) (high : off+size ≤ 112) :
    Allows (recordBytes sp) (atOffset sp off) size := by
  intro i hi
  refine ⟨off-64+i,by omega,?_⟩
  unfold atOffset
  rw [BitVec.add_assoc,BitVec.add_assoc,← BitVec.ofNat_add,← BitVec.ofNat_add]
  rw [show off+i = 64+(off-64+i) by omega]

theorem record_changes (m : Memory) (sp due : Address) :
    Changes (recordBytes sp) m (timerRecord m sp due) := by
  have first := quad (Changes.refl (recordBytes sp) m) 1 (record_slot sp 64 8 (by decide) (by decide))
  have filter := first.half (-7) (record_slot sp 72 2 (by decide) (by decide))
  have flags := filter.half 81 (record_slot sp 74 2 (by decide) (by decide))
  have timer := flags.word 392 (record_slot sp 76 4 (by decide) (by decide))
  have data := quad timer due (record_slot sp 80 8 (by decide) (by decide))
  have user := quad data 0 (record_slot sp 88 8 (by decide) (by decide))
  have ext := quad user 0 (record_slot sp 96 8 (by decide) (by decide))
  exact quad ext 0 (record_slot sp 104 8 (by decide) (by decide))

theorem record_away {sp : Address} {off len : Nat} (fit : off+len ≤ 272)
    (away : off+len ≤ 64 ∨ 112 ≤ off) (i : Nat) (hi : i < len) :
    ¬recordBytes sp (atOffset sp off + BitVec.ofNat 64 i) := by
  rintro ⟨j,hj,eq⟩
  exact same_offsets (dst := 64) (count := 48) sp fit (by decide) away i hi j hj eq.symm

theorem record_fd (m : Memory) (sp due : Address) :
    (timerRecord m sp due).read32 (sp+208) = m.read32 (sp+208) := by
  apply Discv5.ENREndpoint.ARM64.read32_same
  intro i hi
  exact (record_changes m sp due).cells _ (record_away (off := 208) (len := 4)
    (by decide) (by decide) i hi)

theorem record_saved (h : Active c s) (k : Active c t) (due : Address)
    (mem : t.mem = timerRecord s.mem c.sp due) : SavedFrame s t := by
  refine ⟨k.stack.trans h.stack.symm,?_⟩
  intro n hn
  rw [mem,h.stack]
  apply same_word
  intro i hi
  exact (record_changes s.mem c.sp due).cells _
    (record_away (off := n) (len := 8) (by omega) (.inl hn) i hi)

end Timer

end Discv5.ShellReceive.MacOS.ARM64
