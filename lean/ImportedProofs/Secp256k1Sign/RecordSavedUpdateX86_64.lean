import ImportedProofs.Secp256k1Sign.RecordFinalUpdateX86_64
import ImportedProofs.Secp256k1Sign.RecordRestoreX86_64

namespace Discv5.RecordBuild.X86_64
open Discv5.Baseline (Address)
open Discv5.Copy.ARM64 (Within)
open X86
open Crypto.X86_64 (byteView)
open Crypto.HMACSHA256.X86_64 (savedBase pushedMemory)
set_option maxRecDepth 42000
set_option maxHeartbeats 3000000
variable {s t u : Cpu} {l : LinkLayout} {x : Input} {sk : Vector UInt8 32}

def savedAt (s : Cpu) (q : Address) : Prop := Within (savedBase s) 56 q

theorem saved_off (s : Cpu) (q : Address) (h : savedAt s q) :
    ¬workspace (workPtr s) true q := by
  obtain ⟨i,hi,rfl⟩ := h
  rintro (⟨j,hj,eq⟩ | ⟨yes,j,hj,eq⟩)
  · change s.regs.rsp - 48#64 + BitVec.ofNat 64 i = _ at eq
    unfold workPtr at eq
    bv_omega
  · change s.regs.rsp - 48#64 + BitVec.ofNat 64 i = _ at eq
    unfold workPtr at eq
    bv_omega

theorem Started.saved (start : Started l x sk s) : Saved s (sequenceCall l s) := by
  intro i hi
  rw [start.reached.memory]
  have link : s.regs.rsp - 2176#64 = workPtr s - 8#64 := by unfold workPtr;bv_omega
  rw [link]
  exact push_preserves fun j hj eq => saved_off s _ ⟨i,hi,rfl⟩ (.inr ⟨rfl,j,hj,eq⟩)

theorem Saved.keep (h : Saved s t)
    (frame : ∀ q, savedAt s q → (byteView u.mem).cells q = (byteView t.mem).cells q) : Saved s u := by
  intro i hi
  exact (Crypto.ARM64.Imported.read8_of_cell _ (frame _ ⟨i,hi,rfl⟩)).trans (h i hi)

theorem Saved.local_write (h : Saved s t)
    (touched : LocalWrite (workPtr s) true (byteView t.mem) (byteView u.mem)) : Saved s u :=
  h.keep (fun q hit => touched.outside q (saved_off s q hit))

theorem Saved.record_write (h : Saved s t)
    (off : ∀ q, savedAt s q → ¬Within (statePtr s + 184) 308 q)
    (touched : RecordWrite (statePtr s) (workPtr s) true (byteView t.mem) (byteView u.mem)) : Saved s u :=
  h.keep (fun q hit => touched.outside q (fun bad => bad.elim (saved_off s q hit) (off q hit)))

end Discv5.RecordBuild.X86_64
