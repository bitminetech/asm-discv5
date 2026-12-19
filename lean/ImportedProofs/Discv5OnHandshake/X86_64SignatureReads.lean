import ImportedProofs.Discv5OnHandshake.X86_64SignaturePrefix

namespace Discv5.IDVerify.X86_64
open X86
open Crypto.Baseline (Authority BorrowScope)
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (Family LinkedSchedule)
open Discv5.Copy.X86_64 (Observation)
open MessageDecrypt.X86_64 (noPeer)
set_option maxHeartbeats 2400000
set_option maxRecDepth 24000

variable {a b : Authority} {o p : BorrowScope} {base stop : Val} {s t u : Cpu}
  {m n i j : Nat} {layout : LinkLayout} {part : Piece} {xs ys : List InstructionObservation}
open Crypto.X86_64.FieldReplay (fetch)
open Crypto.Keccak256 (byteLength)
open Discv5.Imported.Secp256k1Verify.X86_64 (FullRoutine fullFamily routineOffset image_address
  image_fits RegisterFlags)

open private representative checked_fetch spans_separate span from Proofs.Discv5IDVerifyX86VerifierDecode

private def normalized (r : FullRoutine) : FullRoutine :=
  if routineOffset r = 0 then .basic .verify else representative (routineOffset r)

open private Discv5.Imported.Secp256k1ECDH.X86_64.observed_field from Proofs.Discv5DeriveKeysX86_64Unique

private theorem reads (r : FullRoutine) (h : r ≠ .flags) {inst : Instr}
    (form : (fullFamily base).form r inst) :
    (fullFamily base).observes r s inst = (fullFamily base).observes (normalized r) s inst := by
  cases r with
  | flags => exact (h rfl).elim
  | basic r =>
    cases r with
    | verify => rfl
    | lift p => cases p <;> rfl
    | affine p => cases p <;> rfl
    | add p => cases p with
      | wrapper => rfl
      | child op => cases op with
        | mul => rfl
        | add | sub => exact Discv5.Imported.Secp256k1ECDH.X86_64.observed_field s form
    | scalar p => cases p with
      | wrapper => rfl
      | add i => cases i with
        | wrapper => rfl
        | child op => cases op with
          | mul => rfl
          | add | sub => exact Discv5.Imported.Secp256k1ECDH.X86_64.observed_field s form
      | double i => cases i with
        | wrapper => rfl
        | child op => cases op with
          | mul => rfl
          | add | sub => exact Discv5.Imported.Secp256k1ECDH.X86_64.observed_field s form

private theorem flag_reads {inst : Instr} (h : RegisterFlags inst) {data}
    (seen : (fullFamily base).observes (.basic .verify) s inst = some data) :
    data = [] := by
  cases h with
  | move => exact (Option.some.inj seen).symm
  | bit => contradiction

private theorem zero_reads {r : FullRoutine} {inst : Instr} {data}
    (flag : RegisterFlags inst) (off : routineOffset r = 0)
    (form : (fullFamily base).form r inst)
    (seen : (fullFamily base).observes r s inst = some data) : data = [] := by
  by_cases eq : r = .flags
  · subst r
    exact (Option.some.inj seen).symm
  rw [reads _ eq form,normalized,if_pos off] at seen
  exact flag_reads flag seen

theorem verifier_observation {r q : FullRoutine} {inst : Instr} {da db}
    (images : VerifyCode base s)
    (left : fetch ((fullFamily base).decoder r) ((fullFamily base).bytes r) ((fullFamily base).address r) s = some inst)
    (right : fetch ((fullFamily base).decoder q) ((fullFamily base).bytes q) ((fullFamily base).address q) s = some inst)
    (fa : (fullFamily base).form r inst) (fb : (fullFamily base).form q inst)
    (seen : (fullFamily base).observes r s inst = some da)
    (other : (fullFamily base).observes q s inst = some db) : da = db := by
  obtain ⟨off, loc, fits, _⟩ := checked_fetch (images r) left
  obtain ⟨v, position, within, _⟩ := checked_fetch (images q) right
  rcases spans_separate r q with same | before | after
  · have eq : normalized r = normalized q := by unfold normalized; rw [same]
    by_cases flag : r = .flags
    · subst r
      exact (zero_reads fa rfl fa seen).trans (zero_reads fa same.symm fb other).symm
    by_cases flag' : q = .flags
    · subst q
      exact (zero_reads fb same fa seen).trans (zero_reads fb rfl fb other).symm
    rw [reads _ flag fa,eq] at seen
    rw [reads _ flag' fb] at other
    exact Option.some.inj (seen.symm.trans other)
  · unfold span at before
    dsimp only at before
    omega
  · unfold span at after
    dsimp only at after
    omega

end Discv5.IDVerify.X86_64
