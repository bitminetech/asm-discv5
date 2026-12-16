import ImportedProofs.Discv5PacketEncode.ARM64CipherRights

namespace Discv5.PacketEncode.ARM64

open Crypto.Baseline (BorrowScope Address Region)
open Crypto.ARM64.Imported (caller_region_contains_offset)

set_option maxRecDepth 35000
set_option maxHeartbeats 3800000

open Arm64 Crypto.ARM64.Imported
open Crypto.AES128CTR.ARM64

variable {base : BitVec 64} {s : State} {l : Layout}

private theorem view_code {scope : BorrowScope} {memory : Memory} {code : Program}
    (loaded : code.CodeLoaded memory)
    (held : ∀ p, (⟨code.base, code.code.length⟩ : Region).Contains p → scope.protected p) :
    code.CodeLoaded (viewMemory scope memory) := by
  obtain ⟨aligned, valid, bytes⟩ := codeLoaded_iff.mp loaded
  refine codeLoaded_iff.mpr ⟨aligned, valid, ?_⟩
  intro i fit
  let address := code.base + BitVec.ofNat 64 i
  have inside := caller_region_contains_offset ⟨code.base, code.code.length⟩ valid i fit
  obtain ⟨byte, permission, _⟩ := bytes i fit
  change memory.perm address = some Perm.rx at permission
  refine ⟨byte, ?_, ?_⟩
  · change (viewMemory scope memory).perm address = some Perm.rx
    classical
    rw [viewMemory_perm]
    simp [viewPermission, held address inside, permission, Perm.rx]
  · change (viewMemory scope memory).isLazyFree address = false
    classical
    simp [viewMemory, viewPermission, Memory.isLazyFree, Memory.ofFn, held address inside]

private theorem program_bytes (base : BitVec 64) (r : CtrRoutine) :
    (⟨(r.program base).base, (r.program base).code.length⟩ : Region) =
      ⟨r.address base,4 * r.bytes.length⟩ := by
  cases r <;> rfl

theorem mask_images {s : State} (code : CtrCodeLoaded base s.mem) (data : CtrLiteralsLoaded base s.mem) :
    let m := viewMemory (wrapperScope base s 520 520) s.mem
    CtrCodeLoaded base m ∧ CtrLiteralsLoaded base m := by
  constructor
  · intro r
    apply view_code (code r)
    intro p hit
    rw [program_bytes] at hit
    exact .inl (.inr (.inr (.inr (.inl ⟨r,hit⟩))))
  · apply view_code (code := literalProgram base) data
    intro p hit
    exact .inl (.inr (.inr (.inr (.inr hit))))

section
open Crypto.AES128GCMAE.ARM64

theorem seal_images (code : CodeLoaded base s.mem) :
    CodeLoaded base (viewMemory (scope base s l.message.bytes 536 1304) s.mem) := by
  have held (p) (h : executable base p) : (scope base s l.message.bytes 536 1304).protected p :=
    .inl (.inr (.inr (.inr (.inr h))))
  refine ⟨view_code code.wrapper ?_,?_,view_code (code := literalProgram (aesBase base)) code.literals ?_,
    view_code code.hash ?_⟩
  · exact fun p hit => held p (.inl hit)
  · intro r
    apply view_code (code.aes r)
    intro p hit
    rw [program_bytes] at hit
    exact held p (.inr (.inl ⟨r,hit⟩))
  · exact fun p hit => held p (.inr (.inr (.inl hit)))
  · exact fun p hit => held p (.inr (.inr (.inr hit)))

end

end Discv5.PacketEncode.ARM64
