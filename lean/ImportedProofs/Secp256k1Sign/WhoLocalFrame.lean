import ImportedProofs.Secp256k1Sign.WhoFlagFrame
import ImportedProofs.Secp256k1Sign.WhoDescriptor

namespace Discv5.OnWhoareyou

open Arm64 (Memory)
open Crypto.Baseline (Address)
open Crypto.ARM64.Imported (write64_cells_outside)
open SendMessage (HeaderAt)

set_option maxRecDepth 32000
set_option maxHeartbeats 1800000

variable {i : Input} {m : Memory} {a q : Address}

theorem descriptor_frame (owned : ∀ x, HeaderAt a x → held i x)
    (off : ¬held i q) (cap : Nat) : (initialise m a cap).cells q = m.cells q := by
  have delta (j : Nat) (hj : j < 3) : 8 ≤ (q - (a + BitVec.ofNat 64 (8*j))).toNat :=
    held_delta off (fun _ b => owned _ ⟨j,hj,_,b,rfl⟩)
  have zero : 8 ≤ (q - a).toNat := by simpa using delta 0 (by decide)
  unfold initialise
  exact (write64_cells_outside _ _ _ _ (delta 1 (by decide))).trans
    ((write64_cells_outside _ _ _ _ zero).trans (write64_cells_outside _ _ _ _ (delta 2 (by decide))))

theorem record_frame (valid : i.layout.Valid i.send) (off : ¬held i q) :
    (((m.write64 (i.layout.header.base + 216) 0).write64 (i.layout.header.base + 200) 324).write64
      (i.layout.header.base + 208) 24).cells q = m.cells q := by
  have updates (base : Address) :
      ((m.write64 (base + 216) 0).write64 (base + 200) 324).write64 (base + 208) 24 =
        initialise m (base + 200) 324 := by
    unfold initialise
    rw [BitVec.add_assoc,BitVec.add_assoc]
    rfl
  have addr : i.layout.header.base + 200 = (recordHeader i).base := rfl
  rw [updates,addr]
  exact descriptor_frame (record_grant valid) off 324

end Discv5.OnWhoareyou
