import ImportedProofs.Secp256k1Sign.RecordUpdate
import ImportedProofs.Secp256k1Sign.RecordPublication
import Proofs.ARM64.ImportedZeroPad

namespace Discv5.RecordBuild
open Discv5.Baseline (Address)
open Arm64 (Memory)
open Discv5.Copy.ARM64 (Within)
open Crypto.ARM64.Imported (write64_cells_outside canRead_write64)
set_option maxHeartbeats 2000000

def changes (state work : Address) (link : Bool) (q : Address) : Prop :=
  workspace work link q ∨ Within (state + 184) 308 q

abbrev RecordWrite (state work : Address) (link : Bool) := Update (changes state work link)

variable {state work : Address} {link : Bool} {m n : Memory} {bs : Bytes}

theorem Update.record (h : LocalWrite work link m n) (state : Address) :
    RecordWrite state work link m n :=
  h.extend (fun _ hit => .inl hit)

theorem length_write (state work : Address) (link : Bool) (m : Memory) (len : Address) :
    RecordWrite state work link m (m.write64 (state+184) len) := by
  refine ⟨?_,fun q => by simp [Memory.write64],canRead_write64 _ _ _⟩
  intro q off
  apply write64_cells_outside
  by_contra h
  apply off
  right
  exact ⟨(q-(state+184)).toNat,by omega,by rw [BitVec.ofNat_toNat];bv_omega⟩

theorem data_write (state work : Address) (link : Bool) (m : Memory) (fit : bs.length ≤ 300) :
    RecordWrite state work link m (m.writeBytes (state+192) bs) := by
  apply (Update.bytes _ _ _).extend
  rintro q ⟨k,hk,rfl⟩
  exact .inr ⟨8+k,by omega,by rw [BitVec.ofNat_add];bv_omega⟩

theorem record_write (state work : Address) (link : Bool) (m : Memory) (fit : bs.length ≤ 300) :
    RecordWrite state work link m (published m state bs) :=
  (length_write state work link m _).trans (data_write state work link _ fit)

end Discv5.RecordBuild
