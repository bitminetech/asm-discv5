import ImportedProofs.Secp256k1Sign.RecordSignPositionARM64
import ImportedProofs.Secp256k1Sign.RecordSavedSignARM64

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

theorem HashRun.sign_position (h : HashRun l base state work copy sha keccak calls x s t seen) :
    let child := signCall l t
    SignPosition state work child ∧
    child.pc = target l base .sign ∧ child.status = .Running ∧
    child.readReg64 .lr = base + 0xbc ∧ child.mem = t.mem := by
  obtain ⟨pc,back,live,mem,sp,_,_,key,hash,dst⟩ := sign_args l h.pc
  rw [h.stack] at sp hash dst
  exact ⟨⟨key.trans h.stateReg,hash,dst,sp⟩,pc,live.trans h.live,back,mem⟩

open Crypto.HMACSHA256 (stackRegion regionSlice_inside)
open Crypto.Secp256k1.Sign.ARM64 (borrowScope privateStack resultBuffer)

theorem SignPosition.protect {child : State} (pos : SignPosition state work child)
    (room : SignSpace state work 2032) (q : Address) (hit : liveAt state work q) :
    ¬(borrowScope false .linux base child).exclusive q := by
  rintro (stack | result)
  · rw [pos.private_window] at stack
    have lower := regionSlice_inside _ 0 2032 room.valid (by change 0 + 2032 ≤ 2032;decide) q stack
    rcases hit with h | h
    · exact room.distinct _ ⟨lower,h⟩
    · apply room.lower_workspace _ ⟨lower,?_⟩
      simp only [Discv5.Baseline.Region.Contains,Crypto.Baseline.Region.Contains,workspaceRegion] at h ⊢
      omega
  · rw [pos.output_eq] at result
    rcases hit with h | h
    · exact room.disjoint q h (room.result_inside _ result)
    · have room' := room.workValid
      have offset : (work + 1712).toNat = work.toNat + 1712 := offset_nat (i := 1712) (by omega)
      simp only [Discv5.Baseline.Region.Contains,Crypto.Baseline.Region.Contains,resultRegion,offset] at h result
      omega

theorem SignPosition.saved {child initial : State}
    (pos : SignPosition state (workPtr initial) child) (q : Address) (hit : savedAt initial q) :
    ¬(borrowScope false .linux base child).exclusive q := by
  rintro (stack | result)
  · obtain ⟨j,hj,rfl⟩ := hit
    rw [privateStack,stackRegion,pos.top,workPtr] at stack
    obtain ⟨k,hk,eq⟩ := contains_offset stack
    bv_omega
  · rw [pos.output_eq] at result
    obtain ⟨j,hj,rfl⟩ := contains_offset result
    apply saved_off initial _ hit
    exact .inl ⟨1712+j,by omega,by rw [BitVec.ofNat_add,← BitVec.add_assoc];rfl⟩

end Discv5.RecordBuild.ARM64
