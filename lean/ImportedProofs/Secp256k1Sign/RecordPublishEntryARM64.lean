import ImportedProofs.Secp256k1Sign.RecordContentEntryARM64

namespace Discv5.RecordBuild.ARM64
open Discv5.Baseline (Address Region)
set_option maxRecDepth 46000
set_option maxHeartbeats 4000000
attribute [local irreducible] signature wire

variable {state work base : Address} {l : LinkLayout} {x : Input} {sk : Vector UInt8 32}
  {m : Arm64.Memory} {sig : ByteArray}

open Arm64 Crypto.ARM64.Imported
open Discv5.Copy.ARM64 (Observation)
variable {s t u : State} {xs : List RLPHeader.ARM64.Access}
    {ys : List RLPBytes.ARM64.Access} {events : List Observation}

variable {v : State}

variable {initial : State} {signer : State}


structure PublicationAssets (l : LinkLayout) (base state work : Address) (mem : Memory) : Prop where
  helper : CopyAsset work (target l base .publish) (base + 0x11c) mem
  distinct : (⟨target l base .publish,48⟩ : Region).Disjoint ⟨state,2096⟩
  length : mem.canWrite (state + 184) 8 = true
  writable : ∀ q, (⟨state,2096⟩ : Region).Contains q → mem.canWrite q 1 = true

theorem PublicationAssets.updated {n : Memory} (h : PublicationAssets l base state work m)
    (step : RecordBuild.Stable work 2032 96 m n) : PublicationAssets l base state work n :=
  ⟨h.helper.updated step,h.distinct,(step.writes _ _).trans h.length,
    fun q hit => (step.writes q 1).trans (h.writable q hit)⟩

theorem PublicationAssets.loan (h : PublicationAssets l base state work s.mem)
    (buffer : BufferAccess work s.mem) (room : SignSpace state work 2032)
    (run : Produced l base state work x sk m sig s t u v xs ys events)
    (small : (wire x sig).length ≤ 300) :
    CopyLoan ⟨work,2112⟩ ⟨state,2096⟩ (publishEntry l v) := by
  have prior := run.local_write
  have before := h.updated (widen_local prior room (by intro no;contradiction))
  obtain ⟨mem,_,alive,st,guard⟩ := final_guard run.candidate run.pc run.stack run.cursor
  rcases guard with ⟨big,_⟩ | ⟨_,ip,len⟩
  · omega
  have permission : (runDecoded recordGuard v).mem.canWrite
      ((runDecoded recordGuard v).readReg64 .x19 + 184#64) 8 = true := by
    rw [mem,st,run.ptr];exact before.length
  obtain ⟨_,_,live,store,_⟩ := publish_call l ip permission
  rw [mem,st,run.ptr,len] at store
  have update : RecordWrite state work false v.mem (publishEntry l v).mem := by
    rw [publishEntry,store];exact length_write _ _ _ _ _
  have retained : CopyAsset work (target l base .publish) (base + 0x11c) (publishEntry l v).mem := by
    apply before.helper.transport _ (fun q _ => update.exec q 4) (update.exec _ _)
    intro q hit
    apply update.outside
    rintro ((⟨j,hj,eq⟩ | ⟨no,_⟩) | ⟨j,hj,eq⟩)
    · apply h.helper.separate _ hit
      rw [eq];exact offset_in room.workValid hj
    · contradiction
    · apply h.distinct _ hit
      rw [eq,BitVec.add_assoc]
      have inside := offset_in (i := 184+j) room.stateValid (by omega)
      rw [BitVec.ofNat_add] at inside
      exact inside
  obtain ⟨pc,ra,stack,_⟩ := run.publish_args before.length small
  exact copy_admission retained pc ra (by rw [stack];exact room.aligned)
    (live.trans (alive.trans run.copy.transfer.live)) h.distinct
    ((buffer.updated prior).updated update).read (fun q hit => (update.writes _ _).trans (before.writable q hit))

end Discv5.RecordBuild.ARM64
