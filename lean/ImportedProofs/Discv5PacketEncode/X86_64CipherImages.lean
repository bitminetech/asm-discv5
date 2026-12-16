import ImportedProofs.Discv5PacketEncode.X86_64CipherRights

namespace Discv5.PacketEncode.X86_64

open Crypto.Baseline (BorrowScope Address Region)
open Crypto.ARM64.Imported (caller_region_contains_offset)

set_option maxRecDepth 35000
set_option maxHeartbeats 3800000

open X86 Crypto.Baseline
open Crypto.AES128CTR.X86_64

variable {base : Val} {s : Cpu} {auth : Authority}

private theorem literals_narrow {scope : BorrowScope}
    (grant : CtrLiteralsAuthority base auth)
    (held : ∀ p, (literalRegion base).Contains p → scope.protected p) :
    CtrLiteralsAuthority base (narrow scope auth) :=
  ⟨grant.valid,fun p hit => narrow_read (held p hit) (grant.read p hit),
    fun p hit write => grant.immutable p hit write.1⟩

theorem mask_images (s : Cpu) (code : CtrCodeAuthority base auth)
    (data : CtrLiteralsAuthority base auth) :
    let rights := narrow (wrapperScope base s 520 520) auth
    CtrCodeAuthority base rights ∧ CtrLiteralsAuthority base rights := by
  refine ⟨?_,literals_narrow data (fun _ h => .inl (.inr (.inr (.inr (.inr h)))))⟩
  intro r
  refine ⟨?_,fun p exec write => (code r).separate p exec.1 write.1⟩
  intro j fit
  obtain ⟨valid,exec⟩ := (code r).code j fit
  exact ⟨valid,exec,.inl (.inr (.inr (.inr (.inl ⟨r,j,fit,rfl⟩))))⟩

section
open Crypto.AES128GCMAE.X86_64

theorem seal_images (s : Cpu) (l : Layout) (code : ImagesAllowed base auth)
    (valid : ∀ r, (imageRegion base r).Valid)
    (data : CtrLiteralsAuthority (aesBase base) auth) :
    let rights := narrow (callScope base s l.message.bytes 536 1304) auth
    ImagesAllowed base rights ∧ CtrLiteralsAuthority (aesBase base) rights := by
  refine ⟨?_,literals_narrow data (fun _ h => .inl (.inr (.inr (.inr (.inr (.inr (.inl h)))))))⟩
  intro r
  refine ⟨?_,fun p exec write => (code r).separate p exec.1 write.1⟩
  intro j fit
  obtain ⟨canonical,exec⟩ := (code r).code j fit
  have hit := caller_region_contains_offset (imageRegion base r) (valid r) j fit
  exact ⟨canonical,exec,.inl (.inr (.inr (.inr (.inr (.inr (.inr ⟨r,hit⟩))))))⟩

end

end Discv5.PacketEncode.X86_64
