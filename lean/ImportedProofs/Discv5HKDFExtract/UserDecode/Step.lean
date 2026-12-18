import ImportedProofs.Discv5HKDFExtract.UserDecode.Extra
import ImportedProofs.Discv5HKDFExtract.UserDecode.HKDFSHA256Extract
import ImportedProofs.Discv5HKDFExtract.UserDecode.HMACSHA256Entry
import ImportedProofs.Discv5HKDFExtract.UserDecode.HMACSHA256Key
import ImportedProofs.Discv5HKDFExtract.UserDecode.HMACSHA256Finish
import ImportedProofs.Discv5SendWhoareyouRISCV64.UserProjected
import ImportedProofs.Discv5ReseedRISCV64.UserSHAPath
import Proofs.HMACSHA256.RISCV64SailProjection
import Proofs.HMACSHA256.RISCV64SailAcceptedOffsets

namespace Discv5.Imported.HKDFExtract.RISCV64.User

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.HMACSHA256 (Routine)
open Crypto.HMACSHA256.RISCV64 (Op entry key finish decodeAt decodeAtBound
  acceptedOffsets accepted_mem packedWidth routineAddress hmac_decode_from_linked_memory linked_fetch_bytes runtime_width)
local notation "BodyOp" => Crypto.HMACSHA256.RISCV64.Op
local notation "decodeBody" => Crypto.HMACSHA256.RISCV64.decodeAt
open Crypto.HKDFSHA256.RISCV64 (extract)
open Crypto.AES128CTR.RISCV64 (validAES)
open Discv5.Reseed.RISCV64
open Discv5.RISCV64.LinuxRAM (RAMFrame fetch_bytes_from_RAM)

set_option maxRecDepth 500000
set_option maxHeartbeats 30000000

inductive Body : Routine → Prop where
  | extract : Body extract
  | entry : Body entry
  | key : Body key
  | finish : Body finish

private def offsets (r : Routine) : List Nat :=
  if r.offset = extract.offset then checkedHKDFSHA256ExtractStarts
  else if r.offset = entry.offset then checkedHMACSHA256EntryStarts ++ entryExtraOffsets
  else if r.offset = key.offset then checkedHMACSHA256KeyStarts ++ keyExtraOffsets
  else checkedHMACSHA256FinishStarts ++ finishExtraOffsets

private def checks (r : Routine) (off : Nat) : Bool :=
  match decodeBody r off with
  | some op => decide (decodeAtBound r off r.image.size = some op ∧ op.width = packedWidth r off) &&
    validAES (wrap op)
  | none => false

private theorem accepted {r : Routine} (body : Body r) :
    (acceptedOffsets r).all (fun off => (offsets r).contains off && checks r off) = true := by
  cases body <;> decide +kernel

private theorem decodeAtOffset {r : Routine} (body : Body r) {m : RegisterMachine}
    (profile : UserDecodeProfile m) (off : Nat) (member : off ∈ offsets r) :
    ImageDecodeAt r m off := by
  cases body
  case extract =>
    exact hkdfsha256extractDecodeAtStarts m profile off (by simpa [offsets] using member)
  case entry =>
    have casesOf : off ∈ checkedHMACSHA256EntryStarts ∨ off ∈ entryExtraOffsets := by
      simpa [offsets, show entry.offset ≠ extract.offset by decide] using member
    exact casesOf.elim (hmacsha256entryDecodeAtStarts m profile off) (entryExtraDecode m profile off)
  case key =>
    have casesOf : off ∈ checkedHMACSHA256KeyStarts ∨ off ∈ keyExtraOffsets := by
      simpa [offsets, show key.offset ≠ extract.offset by decide, show key.offset ≠ entry.offset by decide] using member
    exact casesOf.elim (hmacsha256keyDecodeAtStarts m profile off) (keyExtraDecode m profile off)
  case finish =>
    have casesOf : off ∈ checkedHMACSHA256FinishStarts ∨ off ∈ finishExtraOffsets := by
      simpa [offsets, show finish.offset ≠ extract.offset by decide, show finish.offset ≠ entry.offset by decide,
        show finish.offset ≠ key.offset by decide] using member
    exact casesOf.elim (hmacsha256finishDecodeAtStarts m profile off) (finishExtraDecode m profile off)

theorem decode_local {r : Routine} {off : Nat} {op : BodyOp} (body : Body r)
    (inside : off < r.image.size) (symbolic : decodeBody r off = some op)
    {m : RegisterMachine} (profile : UserDecodeProfile m) :
    ∃ ast, decodeResult m (fun idx => r.image[idx]!.toBitVec) off r.image.size =
      some (op.width, .ok ast m) ∧ aesInstruction (op.width, ast) = some (wrap op) ∧
      2 ≤ op.width ∧ validAES (wrap op) = true := by
  have listed := accepted_mem inside symbolic
  obtain ⟨member, checked⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp (accepted body) _ listed)
  obtain ⟨width, ast, legacy, parsed, projected, same⟩ :=
    decodeAtOffset body profile off (List.contains_iff_mem.mp member)
  simp only [checks, symbolic, Bool.and_eq_true, decide_eq_true_eq] at checked
  rw [checked.1.1, Option.map_some] at same
  obtain rfl := Option.some.inj same
  have widthEq := (runtime_width parsed).trans checked.1.2.symm
  subst width
  refine ⟨ast, parsed, projected, ?_, checked.2⟩
  rw [checked.1.2]
  unfold packedWidth
  dsimp only
  split <;> decide

-- Local code can end with an aligned compressed return. The actual User
-- fetch reads the aligned word, including any native section padding outside
-- the symbolic function image.
structure LocalFetch (layout : TranslatedMemory) (m : RegisterMachine) (s : CPU) : Prop where
  word : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → VirtualRead layout m s.mem s.pc 4 (.InstructionFetch ())
  low : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → VirtualRead layout m s.mem s.pc 2 (.InstructionFetch ())
  high : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → isRVC (s.mem.read16 s.pc) = false →
    VirtualRead layout m s.mem (s.pc + 2#64) 2 (.InstructionFetch ())

theorem fetch_local {layout : TranslatedMemory} {m : RegisterMachine} {s : CPU}
    (view : VirtualState layout m s) (profile : UserDecodeProfile m)
    (grants : LocalFetch layout m s) (aligned : s.pc.toNat % 2 = 0) :
    (fetch ()).run m = .ok (instructionBits s.mem s.pc) m := by
  apply fetch_of_granules m s.mem s.pc view.regs.pc (halfwordAddress s.pc aligned)
    (run_currentlyEnabled_zca m profile.misa)
  · intro alignedWord
    rw [fetch_bytes_from_RAM s.pc (grants.word alignedWord).ordinary, readView_bytes, readValue_four, BitVec.setWidth_eq]
  · intro alignedHalf
    rw [fetch_bytes_from_RAM s.pc (grants.low alignedHalf).ordinary, readView_bytes, readValue_two, BitVec.setWidth_eq]
  · intro alignedHalf long
    rw [fetch_bytes_from_RAM s.pc (grants.high alignedHalf long).ordinary, readView_bytes, readValue_two, BitVec.setWidth_eq]

theorem local_step {base : Addr} {r : Routine} {s : CPU} {op : BodyOp}
    {layout : TranslatedMemory} {m : RegisterMachine}
    (body : Body r)
    (fetched : r.fetch (decodeBody r) Crypto.HMACSHA256.RISCV64.Op.width (routineAddress base r) s.pc s.mem.read8 = some op)
    (allowed : (op.accesses s).all (Access.permitted s.mem) = true)
    (view : VirtualState layout m s) (profile : UserDecodeProfile m)
    (nextProfile : UserDecodeProfile (setNextPC m (s.advance op.width).pc))
    (fetchAuthority : LocalFetch layout m s)
    (data : VirtualData layout (setNextPC m (s.advance op.width).pc) s) :
    ∃ ast out, stepScalar.run m = .ok (some ast) out ∧
      VirtualState layout out (op.step s) ∧ SystemRegistersAgree m out ∧
      RAMFrame layout.owned m out ∧ NativeEffects m out := by
  obtain ⟨legacy, within, _⟩ := linked_fetch_bytes r base s op fetched
  have inside : (s.pc - routineAddress base r).toNat < r.image.size := by
    by_contra outside
    unfold Routine.fetch at fetched
    simp only [guard, if_neg outside, Bind.bind, Option.bind] at fetched
    contradiction
  obtain ⟨ast, parsed, projected, widthMin, valid⟩ := decode_local body inside legacy profile
  have decode := hmac_decode_from_linked_memory r base m s op ast op.width fetched rfl widthMin parsed
  have aligned : s.pc.toNat % 2 = 0 := by
    have fetchOk := List.all_eq_true.mp allowed _ (List.mem_cons_self ..)
    exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp fetchOk).1
  have compressed := run_currentlyEnabled_zca m profile.misa
  have fetch := fetch_local view profile fetchAuthority aligned
  obtain ⟨out, retired, state, stable, framed, effects⟩ :=
    Discv5.SendWhoareyou.RISCV64.aesProjected view aligned valid nextProfile data
      (List.all_eq_true.mp allowed) projected
  exact ⟨ast, out, stepScalar_of_fetch fetch decode compressed retired, state, stable, framed, effects⟩

end Discv5.Imported.HKDFExtract.RISCV64.User
