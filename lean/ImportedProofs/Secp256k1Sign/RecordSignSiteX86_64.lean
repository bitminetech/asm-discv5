import ImportedProofs.Secp256k1Sign.RecordSignPositionX86_64
import ImportedProofs.Secp256k1Sign.RecordSavedSignX86_64

namespace Discv5.RecordBuild.X86_64
open Discv5.Baseline (Address)
open Discv5.IDSign.X86_64 (Nested PublicAddresses)
set_option maxRecDepth 44000
set_option maxHeartbeats 3500000

variable {state work base : Address} {l : LinkLayout} {x : Input} {sk sk' : Vector UInt8 32}
    {m m' : Arm64.Memory}

open X86
open Crypto.X86_64 (byteView Event)
open Crypto.ChaCha20.X86_64 (execute)
variable {s t : Cpu} {a : Crypto.Baseline.Authority} {sha keccak : Address} {sh kw : UInt32} {seen : List Event}
    {fast os} {c d : Nested fast os (base + BitVec.ofInt 64 (targetOffset l .sign))}

theorem HashRun.sign_position (h : HashRun a l base state work sha keccak sh kw x s t seen) :
    let child := signCall l base t
    SignPosition state work child ∧
    child.rip = base + BitVec.ofInt 64 (targetOffset l .sign) ∧ child.ms = none ∧ child.flags.df = false ∧
    child.mem.readSize .q (child.regs.get .rsp) = base + 211 := by
  obtain ⟨_,live,_,sp,_,_,_,direction,key,hash,dst⟩ := sign_args h.live
  have abi := _root_.X86_64.discv5_hash.equal.abi _ _ _ _ _ _ _ _ _ _ h.entry h.run
  have df : t.flags.df = false := (congrArg (fun z => z.2.2.2.2.2) abi.2.2.2).trans h.entry.forward
  rw [h.stack] at sp hash dst
  exact ⟨⟨key.trans h.stateReg,hash,dst,congrArg (fun p => p - 8#64) sp⟩,rfl,live,
    direction.trans df,Crypto.X86_64.read64_write64 _ _ _⟩

open Crypto.HMACSHA256 (stackRegion regionSlice_inside)
open Crypto.Secp256k1.Sign.X86_64 (borrowScope privateStack resultBuffer)

theorem SignPosition.protect {child : Cpu} (pos : SignPosition state work child)
    (room : SignSpace state work 1992) (q : Address) (hit : liveAt state work q) :
    ¬(borrowScope false .linux base child).exclusive q := by
  rintro (stack | result)
  · rw [pos.private_window] at stack
    have lower := regionSlice_inside _ 0 1984 room.valid (by change 0 + 1984 ≤ 1992;decide) q stack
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

theorem SignPosition.saved {child initial : Cpu}
    (pos : SignPosition state (workPtr initial) child) (q : Address) (hit : savedAt initial q) :
    ¬(borrowScope false .linux base child).exclusive q := by
  rintro (stack | result)
  · obtain ⟨j,hj,rfl⟩ := hit
    rw [privateStack,stackRegion,pos.top,workPtr] at stack
    obtain ⟨k,hk,eq⟩ := contains_offset stack
    change initial.regs.rsp - 48#64 + BitVec.ofNat 64 j = _ at eq
    bv_omega
  · rw [pos.output_eq] at result
    obtain ⟨j,hj,rfl⟩ := contains_offset result
    apply saved_off initial _ hit
    exact .inl ⟨1712+j,by omega,by rw [BitVec.ofNat_add,← BitVec.add_assoc];rfl⟩

end Discv5.RecordBuild.X86_64
