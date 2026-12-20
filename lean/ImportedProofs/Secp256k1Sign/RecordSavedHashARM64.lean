import ImportedProofs.Secp256k1Sign.RecordOffset
import ImportedProofs.Secp256k1Sign.RecordSavedUpdateARM64

namespace Discv5.RecordBuild.ARM64
open Discv5.Baseline (Address)
open Discv5.IDSign.ARM64 (Nested PublicAddresses)
set_option maxRecDepth 44000
set_option maxHeartbeats 3500000

variable {state work base : Address} {l : LinkLayout} {x : Input} {sk sk' : Vector UInt8 32}
    {m m' : Arm64.Memory}

open Arm64 Crypto.ARM64.Imported
open Discv5.Hash.ARM64 (CallWords CallTrace)
variable {s t : State} {copy sha keccak : Address} {calls : CallWords} {seen : CallTrace}
    {fast os} {c d : Nested fast os (target l base .sign)}

open Discv5.Copy.ARM64 (Observation)
variable {i u v : State} {xs : List RLPHeader.ARM64.Access} {ys : List Observation}

open Discv5.Hash.ARM64 (stackOwned digestAddress digestRegion)

theorem skip_stack (s t : State) (top : t.sp = workPtr s)
    (q : Discv5.Baseline.Address) (hit : savedAt s q) :
    ¬(stackOwned t).Contains q := by
  obtain ⟨i,hi,rfl⟩ := hit
  rw [stackOwned,top,workPtr]
  intro h
  obtain ⟨j,hj,eq⟩ := contains_offset h
  bv_omega

theorem Enclosed.saved_hash (h : Enclosed l base state (workPtr i) x sk i s t u xs ys)
    (prior : Saved i s)
    (hashed : HashRun l base state (workPtr i) copy sha keccak calls x u v seen) :
    Saved i v := by
  have kept := prior.local_write h.local_write
  apply kept.keep
  intro q hit
  have off := saved_off _ _ hit
  have stack := skip_stack _ _ hashed.top _ hit
  have away := skip_digest off
  obtain ⟨_,_,_,_,_,_,_,_,_,mem,_⟩ := h.body.digest h.small
  have frame := (_root_.ARM64.discv5_hash.equal.memorySafety _ _ _ _ _ _ _ _ hashed.entry hashed.run).2
  have result := frame q stack (by rw [digestRegion,hashed.dst];exact away)
  rw [mem] at result
  exact result

end Discv5.RecordBuild.ARM64
