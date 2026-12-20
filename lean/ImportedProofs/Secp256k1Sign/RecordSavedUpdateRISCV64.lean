import ImportedProofs.Secp256k1Sign.RecordFinalUpdateRISCV64
import ImportedProofs.Secp256k1Sign.RecordRestoreRISCV64
import ImportedProofs.Secp256k1Sign.RecordPassiveRISCV64

namespace Discv5.RecordBuild.RISCV64
open Discv5.Baseline (Address)
open Discv5.Copy.ARM64 (Within)
open Crypto.RISCV64
set_option maxRecDepth 42000
set_option maxHeartbeats 3000000
variable {s t u : CPU} {l : LinkLayout} {x : Input} {sk : Vector UInt8 32}

def savedAt (s : CPU) (q : Address) : Prop := Within (frameSP s) 104 q

theorem saved_off (s : CPU) (q : Address) (h : savedAt s q) :
    ¬workspace (workPtr s) false q := by
  obtain ⟨i,hi,rfl⟩ := h
  rintro (⟨j,hj,eq⟩ | ⟨yes,j,hj,eq⟩)
  · unfold workPtr at eq
    bv_omega
  · contradiction

theorem saved_start (s : CPU) (l : LinkLayout) : Saved s (sequenceCPU l s) := by
  have live := InPlace.opened l s
  exact ⟨fun _ _ => rfl,live.gp,live.tp,live.s8,live.s9⟩

theorem Saved.keep (h : Saved s t) (live : InPlace t u)
    (frame : ∀ q, savedAt s q → u.mem.cells q = t.mem.cells q) : Saved s u := by
  refine ⟨?_,live.gp.trans h.gp,live.tp.trans h.tp,live.s8.trans h.s8,live.s9.trans h.s9⟩
  intro i hi
  exact (frame _ ⟨i,hi,rfl⟩).trans (h.frame i hi)

theorem Saved.local_write (h : Saved s t) (live : InPlace t u)
    (touched : LocalWrite (workPtr s) false t.mem u.mem) : Saved s u :=
  h.keep live (fun q hit => touched.outside q (saved_off s q hit))

theorem Saved.record_write (h : Saved s t) (live : InPlace t u)
    (off : ∀ q, savedAt s q → ¬Within (statePtr s + 184) 308 q)
    (touched : RecordWrite (statePtr s) (workPtr s) false t.mem u.mem) : Saved s u :=
  h.keep live (fun q hit => touched.outside q (fun bad => bad.elim (saved_off s q hit) (off q hit)))

end Discv5.RecordBuild.RISCV64
