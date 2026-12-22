import ImportedProofs.Discv5ReseedRISCV64.UserDecodeSHA
import ImportedProofs.Discv5ReseedRISCV64.UserStep
import Proofs.RISCV64LinuxRAM

namespace Discv5.Reseed.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Crypto.ARM64.Imported (address_reconstruct allPerm_true_iff)
open Discv5.RISCV64.LinuxRAM (OrdinaryRead fetch_bytes_from_RAM)

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def FetchAuthority (layout : TranslatedMemory) (m : RegisterMachine) (s : CPU) : Prop :=
  ∀ a n, (n = 2 ∨ n = 4) → a.toNat % n = 0 → s.mem.canExec a n = true →
    VirtualRead layout m s.mem a n (.InstructionFetch ())

theorem nextHalfEven (pc : Addr) (h : pc.toNat % 2 = 0) :
    (pc + 2#64).toNat % 2 = 0 := by
  rw [BitVec.toNat_add]
  change (pc.toNat + 2) % 2^64 % 2 = 0
  omega

theorem wordEven (pc : Addr) (h : is_aligned_vaddr (.Virtaddr pc) 4 = true) :
    pc.toNat % 4 = 0 := by
  rw [Discv5.RISCV64.LinuxRAM.word_aligned_of_toNat] at h
  exact of_decide_eq_true h

theorem subExec (mem : Memory) (pc : Addr) (exec : mem.canExec pc 4 = true)
    (offset : Nat) (bound : offset + 2 ≤ 4) :
    mem.canExec (pc + BitVec.ofNat 64 offset) 2 = true := by
  apply (allPerm_true_iff mem (·.x) _ _).mpr
  intro i hit
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact (allPerm_true_iff mem (·.x) pc 4).mp exec _ (by omega)

theorem fetchVirtual (layout : TranslatedMemory) (m : RegisterMachine) (s : CPU)
    (view : VirtualState layout m s) (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (authority : FetchAuthority layout m s) (half : Sail.BitVec.access s.pc 0 = 0#1)
    (executable : s.mem.canExec s.pc 4 = true) :
    (fetch ()).run m = .ok (instructionBits s.mem s.pc) m := by
  have even : s.pc.toNat % 2 = 0 := by
    change BitVec.ofBool (s.pc.getLsbD 0) = 0#1 at half
    apply Nat.mod_two_eq_zero_iff_testBit_zero.mpr
    change s.pc.getLsbD 0 = false
    cases h : s.pc.getLsbD 0
    · rfl
    · rw [h] at half
      contradiction
  apply fetch_of_granules m s.mem s.pc view.regs.pc half compressed
  · intro aligned
    have grants := authority s.pc 4 (.inr rfl) (wordEven _ aligned) executable
    rw [fetch_bytes_from_RAM s.pc grants.ordinary, readView_bytes, readValue_four, BitVec.setWidth_eq]
  · intro _
    have grants := authority s.pc 2 (.inl rfl) even (by simpa using subExec s.mem s.pc executable 0 (by decide))
    rw [fetch_bytes_from_RAM s.pc grants.ordinary, readView_bytes, readValue_two, BitVec.setWidth_eq]
  · intro _ _
    have grants := authority (s.pc + 2#64) 2 (.inl rfl) (nextHalfEven _ even) (subExec s.mem s.pc executable 2 (by decide))
    rw [fetch_bytes_from_RAM s.pc grants.ordinary, readView_bytes, readValue_two, BitVec.setWidth_eq]

theorem pathFetchPermission {base pc : Addr} {m : Memory} {i : Instruction}
    (decoded : decodeAt (pc - base).toNat = some i)
    (fits : base.toNat + Crypto.RISCV64.image.size ≤ 2^64) (baseAligned : base.toNat % 8 = 0)
    (executable : m.canExec base (codeEnd + 2) = true) :
    pc.toNat % 2 = 0 ∧ m.canExec pc 4 = true := by
  let off := (pc - base).toNat
  have even := (decodeAt_range decoded).1
  have bytesFit : off + 2 ≤ codeEnd := by
    change decodeAt off = some i at decoded
    by_contra outside
    simp [decodeAt, decodeBytes, guard, Bind.bind, Option.bind, outside] at decoded
  have endFits : off + 4 ≤ codeEnd + 2 := by omega
  have imageFits : codeEnd + 2 ≤ Crypto.RISCV64.image.size := by decide +kernel
  have atPC : pc = base + BitVec.ofNat 64 off := (address_reconstruct base pc).symm
  rw [atPC]
  constructor
  · have small : off < 2 ^ 64 := (pc - base).isLt
    have sum : base.toNat + off < 2 ^ 64 := by omega
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt sum]
    omega
  · apply (allPerm_true_iff m (·.x) (base + BitVec.ofNat 64 off) 4).mpr
    intro j hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (allPerm_true_iff m (·.x) base (codeEnd + 2)).mp executable _ (by omega)

theorem virtualSHAstep {layout : TranslatedMemory} {base : Addr} {s : CPU} {i : Instruction}
    {m : RegisterMachine}
    (view : VirtualState layout m s) (profile : UserDecodeProfile m)
    (nextProfile : UserDecodeProfile (setNextPC m (s.advance i.bytes).pc))
    (fetchAuthority : FetchAuthority layout m s)
    (data : VirtualData layout (setNextPC m (s.advance i.bytes).pc) s)
    (loaded : ImageLoaded base s.mem)
    (decoded : decodeAt (s.pc-base).toNat = some i)
    (boundary : (s.pc-base).toNat ∈ shaStarts)
    (fits : base.toNat + Crypto.RISCV64.image.size ≤ 2^64) (baseAligned : base.toNat % 8 = 0)
    (executable : s.mem.canExec base (codeEnd + 2) = true)
    (allowed : (i.observations s).all (Access.permitted s.mem) = true) :
    ∃ ast out, stepScalar.run m = .ok (some ast) out ∧ scalarOp ast = some i.op ∧
      VirtualState layout out (i.step s) ∧ SystemRegistersAgree m out ∧ RAMFrame layout.owned m out ∧ NativeEffects m out := by
  obtain ⟨width, ast, legacy, parsed, projected, localDecoded⟩ := shaUserCertificate m profile _ boundary
  rw [decoded] at localDecoded
  obtain rfl := Option.some.inj localDecoded
  have form : scalarOp ast = some i.op ∧ width = i.bytes := by
    unfold shaInstruction at projected
    cases h : scalarOp ast with
    | none => simp [h] at projected
    | some op => simp [h] at projected; cases projected; exact ⟨rfl,rfl⟩
  obtain ⟨meaning, rfl⟩ := form
  obtain ⟨even, exec⟩ := pathFetchPermission decoded fits baseAligned executable
  have compressed := run_currentlyEnabled_zca m profile.misa
  have fetched := fetchVirtual layout m s view compressed fetchAuthority (halfwordAddress s.pc even) exec
  let off := (s.pc-base).toNat
  have bound : off + 4 ≤ Crypto.RISCV64.image.size := by
    have limit := (decodeAt_range decoded).2
    have space : codeEnd + 4 ≤ Crypto.RISCV64.image.size := by decide +kernel
    change off + i.bytes ≤ codeEnd at limit
    omega
  have atPC := address_reconstruct base s.pc
  have low := loaded_half base s.mem loaded off (by omega)
  have word := loaded_word base s.mem loaded off bound
  change base + BitVec.ofNat 64 off = s.pc at atPC
  rw [atPC] at low word
  have dec := decodeFetched_of_image (off := off) (read := fun n => Crypto.RISCV64.image[n]!.toBitVec) low word parsed
  have valid := (sha_site boundary decoded).1
  obtain ⟨out, retired, state, stable, framed, effects⟩ := projectedVirtual view meaning valid even nextProfile data
    (fun a ha => List.all_eq_true.mp allowed a (List.mem_cons_of_mem _ ha))
  exact ⟨ast,out,stepScalar_of_fetch fetched dec compressed retired,meaning,state,stable,framed,effects⟩

end Discv5.Reseed.RISCV64
