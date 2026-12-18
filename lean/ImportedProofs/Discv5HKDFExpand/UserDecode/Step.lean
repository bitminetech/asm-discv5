import ImportedProofs.Discv5HKDFExpand.UserDecode.Extra
import ImportedProofs.Discv5HKDFExpand.UserDecode.HKDFSHA256Expand
import ImportedProofs.Discv5HKDFExtract.UserDecode.Step

namespace Discv5.Imported.HKDFExpand.RISCV64.User

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.HMACSHA256 (Routine)
open Crypto.HMACSHA256.RISCV64 (decodeAt decodeAtBound acceptedOffsets accepted_mem packedWidth
  routineAddress hmac_decode_from_linked_memory linked_fetch_bytes runtime_width)
open Crypto.HKDFSHA256.RISCV64 (expand)
open Crypto.AES128CTR.RISCV64 (validAES)
open Discv5.Reseed.RISCV64
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.Imported.HKDFExtract.RISCV64.User (wrap LocalFetch fetch_local)

set_option maxRecDepth 500000
set_option maxHeartbeats 30000000

private def offsets : List Nat := checkedHKDFSHA256ExpandStarts ++ expandExtraOffsets

private def checks (off : Nat) : Bool :=
  match decodeAt expand off with
  | some op => decide (decodeAtBound expand off expand.image.size = some op ∧ op.width = packedWidth expand off) &&
    validAES (wrap op)
  | none => false

private theorem accepted :
    (acceptedOffsets expand).all (fun off => offsets.contains off && checks off) = true := by
  decide +kernel

theorem decode_local {off : Nat} {op : Crypto.HMACSHA256.RISCV64.Op}
    (inside : off < expand.image.size) (symbolic : decodeAt expand off = some op)
    {m : RegisterMachine} (profile : UserDecodeProfile m) :
    ∃ ast, decodeResult m (fun idx => expand.image[idx]!.toBitVec) off expand.image.size =
      some (op.width, .ok ast m) ∧ aesInstruction (op.width, ast) = some (wrap op) ∧
      2 ≤ op.width ∧ validAES (wrap op) = true := by
  have listed := accepted_mem inside symbolic
  obtain ⟨member, checked⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp accepted _ listed)
  have atOffset := List.mem_append.mp (List.contains_iff_mem.mp member : off ∈ offsets)
  obtain ⟨width, ast, _, parsed, projected, same⟩ := atOffset.elim
    (hkdfsha256expandDecodeAtStarts m profile off) (expandExtraDecode m profile off)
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

theorem local_step {base : Addr} {s : CPU} {op : Crypto.HMACSHA256.RISCV64.Op}
    {layout : TranslatedMemory} {m : RegisterMachine}
    (fetched : expand.fetch (decodeAt expand) Crypto.HMACSHA256.RISCV64.Op.width
      (routineAddress base expand) s.pc s.mem.read8 = some op)
    (allowed : (op.accesses s).all (Access.permitted s.mem) = true)
    (view : VirtualState layout m s) (profile : UserDecodeProfile m)
    (nextProfile : UserDecodeProfile (setNextPC m (s.advance op.width).pc))
    (fetchAuthority : LocalFetch layout m s)
    (data : VirtualData layout (setNextPC m (s.advance op.width).pc) s) :
    ∃ ast out, stepScalar.run m = .ok (some ast) out ∧
      VirtualState layout out (op.step s) ∧ SystemRegistersAgree m out ∧
      RAMFrame layout.owned m out ∧ NativeEffects m out := by
  obtain ⟨legacy, _, _⟩ := linked_fetch_bytes expand base s op fetched
  have inside : (s.pc - routineAddress base expand).toNat < expand.image.size := by
    by_contra outside
    unfold Routine.fetch at fetched
    simp only [guard, if_neg outside, Bind.bind, Option.bind] at fetched
    contradiction
  obtain ⟨ast, parsed, projected, widthMin, valid⟩ := decode_local inside legacy profile
  have decode := hmac_decode_from_linked_memory expand base m s op ast op.width fetched rfl widthMin parsed
  have aligned : s.pc.toNat % 2 = 0 := by
    have fetchOk := List.all_eq_true.mp allowed _ (List.mem_cons_self ..)
    exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp fetchOk).1
  have compressed := run_currentlyEnabled_zca m profile.misa
  have fetch := fetch_local view profile fetchAuthority aligned
  obtain ⟨out, retired, state, stable, framed, effects⟩ :=
    Discv5.SendWhoareyou.RISCV64.aesProjected view aligned valid nextProfile data
      (List.all_eq_true.mp allowed) projected
  exact ⟨ast, out, stepScalar_of_fetch fetch decode compressed retired, state, stable, framed, effects⟩

end Discv5.Imported.HKDFExpand.RISCV64.User
