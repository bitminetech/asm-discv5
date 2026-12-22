import ImportedProofs.Discv5ReseedRISCV64.UserSHACall

namespace Discv5.Reseed.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.LoadBE.RISCV64 (Encoding Site)

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Sail reads one aligned word or an unaligned low halfword and,
only for a base encoding, the following halfword. -/
structure WrapperFetchPermission (s : CPU) : Prop where
  word : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → s.mem.canExec s.pc 4 = true
  low : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → s.mem.canExec s.pc 2 = true
  high : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → isRVC (s.mem.read16 s.pc) = false →
    s.mem.canExec (s.pc + 2) 2 = true

theorem fetchWrapper {layout : TranslatedMemory} {m : RegisterMachine} {s : CPU}
    (view : VirtualState layout m s) (profile : UserDecodeProfile m)
    (authority : FetchAuthority layout m s) (even : s.pc.toNat % 2 = 0)
    (executable : WrapperFetchPermission s) :
    (fetch ()).run m = .ok (instructionBits s.mem s.pc) m := by
  apply fetch_of_granules m s.mem s.pc view.regs.pc (halfwordAddress s.pc even)
    (run_currentlyEnabled_zca m profile.misa)
  · intro aligned
    have grants := authority s.pc 4 (.inr rfl) (wordEven _ aligned) (executable.word aligned)
    rw [Discv5.RISCV64.LinuxRAM.fetch_bytes_from_RAM s.pc grants.ordinary, readView_bytes, readValue_four, BitVec.setWidth_eq]
  · intro unaligned
    have grants := authority s.pc 2 (.inl rfl) even (executable.low unaligned)
    rw [Discv5.RISCV64.LinuxRAM.fetch_bytes_from_RAM s.pc grants.ordinary, readView_bytes, readValue_two, BitVec.setWidth_eq]
  · intro unaligned long
    have grants := authority (s.pc + 2#64) 2 (.inl rfl) (nextHalfEven _ even) (executable.high unaligned long)
    rw [Discv5.RISCV64.LinuxRAM.fetch_bytes_from_RAM s.pc grants.ordinary, readView_bytes, readValue_two, BitVec.setWidth_eq]

/-- Both wrapper and callee retirement use the same translated Sail fetch.
The certificate permits only the instruction actually loaded at the PC. -/
theorem localFetched {layout : TranslatedMemory} {m : RegisterMachine}
    {s : CPU} {site : Site} {which : LinkedImage}
    (member : site ∈ sites which)
    (view : VirtualState layout m s) (profile : UserDecodeProfile m)
    (authority : FetchAuthority layout m s) (even : s.pc.toNat % 2 = 0)
    (executable : WrapperFetchPermission s)
    (word : instructionBits s.mem s.pc =
      match site.encoding with
      | .compressed low => .F_RVC low
      | .base full => .F_Base full) :
    (fetch ()).run m = .ok (instructionBits s.mem s.pc) m ∧
    decodeFetched m (instructionBits s.mem s.pc) = some (site.encoding.width, .ok site.instr m) := by
  have compressed := run_currentlyEnabled_zca m profile.misa
  refine ⟨fetchWrapper view profile authority even executable, ?_⟩
  have parsed := decoded_with_extensions m compressed profile.landing member
  rw [word]
  cases h : site.encoding <;> simpa [h, Encoding.width, Encoding.decode, decodeFetched] using parsed

theorem retireLocal {layout : TranslatedMemory} {m : RegisterMachine}
    {s : CPU} {site : Site} {which : LinkedImage} {op : Op}
    (member : site ∈ sites which) (projection : scalarOp site.instr = some op)
    (view : VirtualState layout m s) (profile : UserDecodeProfile m)
    (authority : FetchAuthority layout m s) (even : s.pc.toNat % 2 = 0)
    (executable : WrapperFetchPermission s)
    (word : instructionBits s.mem s.pc =
      match site.encoding with
      | .compressed low => .F_RVC low
      | .base full => .F_Base full)
    (valid : validOperands op = true)
    (nextProfile : UserDecodeProfile (setNextPC m (s.advance site.encoding.width).pc))
    (data : VirtualData layout (setNextPC m (s.advance site.encoding.width).pc) s)
    (perms : ∀ a ∈ op.accesses s, a.permitted s.mem = true) :
    ∃ out, stepScalar.run m = .ok (some site.instr) out ∧
      VirtualState layout out ((⟨op, site.encoding.width⟩ : Instruction).step s) ∧
      SystemRegistersAgree m out ∧ RAMFrame layout.owned m out ∧ NativeEffects m out := by
  obtain ⟨fetched, parsed⟩ := localFetched member view profile authority even executable word
  obtain ⟨out, retired, state, stable, framed, effects⟩ :=
    projectedVirtual view projection valid even nextProfile data perms
  exact ⟨out, stepScalar_of_fetch fetched parsed (run_currentlyEnabled_zca m profile.misa) retired,
    state, stable, framed, effects⟩

end Discv5.Reseed.RISCV64
