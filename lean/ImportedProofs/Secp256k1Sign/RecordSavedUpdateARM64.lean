import ImportedProofs.Secp256k1Sign.RecordFinalUpdateARM64
import ImportedProofs.Secp256k1Sign.RecordRestoreARM64

namespace Discv5.RecordBuild.ARM64
open Discv5.Baseline (Address)
open Discv5.Copy.ARM64 (Within)
open Arm64
set_option maxRecDepth 42000
set_option maxHeartbeats 3000000
variable {s t u : State} {l : LinkLayout} {x : Input} {sk : Vector UInt8 32}

def savedAt (s : State) (q : Address) : Prop := Within (s.sp - 96) 96 q

theorem saved_off (s : State) (q : Address) (h : savedAt s q) :
    ¬workspace (workPtr s) false q := by
  obtain ⟨i,hi,rfl⟩ := h
  rintro (⟨j,hj,eq⟩ | ⟨yes,j,hj,eq⟩)
  · unfold workPtr at eq
    bv_omega
  · contradiction

theorem Started.saved (start : Started l x sk s) : Saved s (sequenceCall l s) := by
  intro i hi
  rw [start.reached.memory]


theorem Saved.keep (h : Saved s t)
    (frame : ∀ q, savedAt s q → u.mem.cells q = t.mem.cells q) : Saved s u := by
  intro i hi
  exact (frame _ ⟨i,hi,rfl⟩).trans (h i hi)

theorem Saved.local_write (h : Saved s t)
    (touched : LocalWrite (workPtr s) false t.mem u.mem) : Saved s u :=
  h.keep (fun q hit => touched.outside q (saved_off s q hit))

theorem Saved.record_write (h : Saved s t)
    (off : ∀ q, savedAt s q → ¬Within (statePtr s + 184) 308 q)
    (touched : RecordWrite (statePtr s) (workPtr s) false t.mem u.mem) : Saved s u :=
  h.keep (fun q hit => touched.outside q (fun bad => bad.elim (saved_off s q hit) (off q hit)))

end Discv5.RecordBuild.ARM64
