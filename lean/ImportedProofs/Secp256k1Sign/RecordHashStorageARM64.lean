import ImportedProofs.Secp256k1Sign.RecordSignConnectARM64
import ImportedProofs.Secp256k1Sign.RecordMountedARM64
import Proofs.Discv5IDVerifyARM64DigestRun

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

theorem Enclosed.sign_storage (h : Enclosed l base state (workPtr i) x sk i s t u xs ys)
    (hashed : HashRun l base state (workPtr i) copy sha keccak calls x u v seen)
    (room : SignSpace state (workPtr i) 2032) :
    RecordBuild.Stable (workPtr i) 2032 96 s.mem (signCall l v).mem := by
  have first : RecordBuild.Stable (workPtr i) 2032 96 s.mem u.mem :=
    widen_local h.local_write room (by intro no;contradiction)
  apply first.trans
  obtain ⟨_,_,_,_,_,_,_,_,_,mem,_⟩ := h.body.digest h.small
  rw [hashed.sign_position.2.2.2.2,← mem]
  obtain ⟨perm,read⟩ := IDVerify.ARM64.hashMemoryAccess hashed.entry hashed.run
  refine ⟨?_,perm,read⟩
  intro q outside
  have away : ¬workspace (workPtr i) false q := by
    rintro (⟨j,hj,eq⟩ | ⟨no,_⟩)
    · exact outside (.inr ⟨j,by omega,eq⟩)
    · contradiction
  have frame := (_root_.ARM64.discv5_hash.equal.memorySafety _ _ _ _ _ _ _ _ hashed.entry hashed.run).2
  apply frame q _ (by rw [digestRegion,hashed.dst];exact skip_digest away)
  rw [stackOwned,hashed.top]
  intro hit
  obtain ⟨j,hj,rfl⟩ := contains_offset hit
  apply outside
  apply storage_slice room 848 (by decide)
  bv_omega

end Discv5.RecordBuild.ARM64
