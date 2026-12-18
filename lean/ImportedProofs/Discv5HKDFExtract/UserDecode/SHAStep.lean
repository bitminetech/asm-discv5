import ImportedProofs.Discv5HKDFExtract.UserDecode.SHAExtra
import ImportedProofs.Discv5ReseedRISCV64.UserSHAPath
import Proofs.RISCV64.LoadedExecution
import Proofs.RISCV64.SailAcceptedOffsets

namespace Discv5.Imported.HKDFExtract.RISCV64.User

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.ARM64.Imported (address_reconstruct)
open Discv5.Reseed.RISCV64
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxRecDepth 500000
set_option maxHeartbeats 30000000

private def shaMetadata (off : Nat) : Bool :=
  match decodeAt off with
  | some i => (Discv5.Reseed.RISCV64.checkedSHA256Starts ++ shaExtraOffsets).contains off && validOperands i.op
  | none => true

private theorem shaChunk0 : (List.range' 0 64).all shaMetadata = true := by
  decide +kernel

private theorem shaChunk1 : (List.range' 64 64).all shaMetadata = true := by
  decide +kernel

private theorem shaChunk2 : (List.range' 128 64).all shaMetadata = true := by
  decide +kernel

private theorem shaChunk3 : (List.range' 192 64).all shaMetadata = true := by
  decide +kernel

private theorem shaChunk4 : (List.range' 256 64).all shaMetadata = true := by
  decide +kernel

private theorem shaChunk5 : (List.range' 320 64).all shaMetadata = true := by
  decide +kernel

private theorem shaChunk6 : (List.range' 384 64).all shaMetadata = true := by
  decide +kernel

private theorem shaChunk7 : (List.range' 448 64).all shaMetadata = true := by
  decide +kernel

private theorem shaChunk8 : (List.range' 512 64).all shaMetadata = true := by
  decide +kernel

private theorem shaChunk9 : (List.range' 576 64).all shaMetadata = true := by
  decide +kernel

private theorem shaChunk10 : (List.range' 640 64).all shaMetadata = true := by
  decide +kernel

private theorem shaChunk11 : (List.range' 704 64).all shaMetadata = true := by
  decide +kernel

private theorem shaChunk12 : (List.range' 768 64).all shaMetadata = true := by
  decide +kernel

private theorem shaChunk13 : (List.range' 832 64).all shaMetadata = true := by
  decide +kernel

private theorem shaChunk14 : (List.range' 896 64).all shaMetadata = true := by
  decide +kernel

private theorem shaChunk15 : (List.range' 960 64).all shaMetadata = true := by
  decide +kernel

private theorem shaChunk16 : (List.range' 1024 64).all shaMetadata = true := by
  decide +kernel

private theorem shaChunk (k : Nat) (small : k < 17) :
    (List.range' (k * 64) 64).all shaMetadata = true := by
  interval_cases k
  · exact shaChunk0
  · exact shaChunk1
  · exact shaChunk2
  · exact shaChunk3
  · exact shaChunk4
  · exact shaChunk5
  · exact shaChunk6
  · exact shaChunk7
  · exact shaChunk8
  · exact shaChunk9
  · exact shaChunk10
  · exact shaChunk11
  · exact shaChunk12
  · exact shaChunk13
  · exact shaChunk14
  · exact shaChunk15
  · exact shaChunk16

private theorem decodedSHA {m : RegisterMachine} (profile : UserDecodeProfile m)
    {off : Nat} {i : Instruction} (decoded : decodeAt off = some i) :
    SHAImageDecodeAt m off ∧ validOperands i.op = true := by
  have min : off + 2 ≤ codeEnd := by
    by_contra outside
    simp [decodeAt, decodeBytes, guard, Bind.bind, Option.bind, outside] at decoded
  have upper : codeEnd = 0x416 := rfl
  have bound : off / 64 < 17 := by omega
  have listed : off ∈ List.range' (off / 64 * 64) 64 := by
    simpa only [List.mem_range'_1] using
      (show off / 64 * 64 ≤ off ∧ off < off / 64 * 64 + 64 by omega)
  have facts := List.all_eq_true.mp (shaChunk _ bound) off listed
  simp only [shaMetadata, decoded, Bool.and_eq_true] at facts
  rcases List.mem_append.mp (List.contains_iff_mem.mp facts.1) with start | extra
  · exact ⟨Discv5.Reseed.RISCV64.sha256DecodeAtStarts m profile off start, facts.2⟩
  · exact ⟨shaExtraDecode m profile off extra, facts.2⟩

theorem sha_step {layout : TranslatedMemory} {base : Addr} {s out : CPU}
    {events : List Access} {returned : Bool} {m : RegisterMachine}
    (view : VirtualState layout m s) (profile : UserDecodeProfile m)
    (nextProfile : ∀ width, UserDecodeProfile (setNextPC m (s.advance width).pc))
    (fetchAuthority : FetchAuthority layout m s)
    (data : ∀ width, VirtualData layout (setNextPC m (s.advance width).pc) s)
    (loaded : ImageLoaded base s.mem)
    (fits : base.toNat + Crypto.RISCV64.image.size ≤ 2^64)
    (baseAligned : base.toNat % 8 = 0)
    (executable : s.mem.canExec base (codeEnd + 2) = true)
    (checked : checkedStep base s = some (out, events, returned)) :
    ∃ ast final, stepScalar.run m = .ok (some ast) final ∧
      VirtualState layout final out ∧ SystemRegistersAgree m final ∧
      RAMFrame layout.owned m final ∧ NativeEffects m final := by
  unfold checkedStep at checked
  rw [fetch_loaded base s loaded] at checked
  split at checked
  · contradiction
  rename_i i decoded
  dsimp only at checked
  split at checked
  swap
  · contradiction
  rename_i allowed
  have same : (i.step s, i.observations s, i.op == .ret) = (out, events, returned) :=
    Option.some.inj checked
  cases same
  obtain ⟨⟨width, ast, legacy, parsed, projected, localDecoded⟩, valid⟩ :=
    decodedSHA profile decoded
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
  obtain ⟨final, retired, state, stable, framed, effects⟩ := projectedVirtual view meaning valid even
    (nextProfile _) (data _) (fun a ha => List.all_eq_true.mp allowed a (List.mem_cons_of_mem _ ha))
  exact ⟨ast, final, stepScalar_of_fetch fetched dec compressed retired, state, stable, framed, effects⟩

end Discv5.Imported.HKDFExtract.RISCV64.User
