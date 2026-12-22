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
open Discv5.IDVerify.Supplier.X86_64 (Routine fullFamily routineOffset representative spans_separate span)
open private Discv5.IDVerify.Supplier.X86_64.checked_fetch from Proofs.Discv5IDVerifyX86SupplierUnique

private theorem reads (r : Routine) {inst : Instr} :
    (fullFamily base).observes r s inst =
    (fullFamily base).observes (representative (routineOffset r)) s inst := by
  cases r <;> rename_i i <;> cases i
  all_goals try (rename_i j; cases j)
  all_goals try (rename_i op; cases op)
  all_goals rfl

theorem verifier_observation {r q : Routine} {inst : Instr} {da db}
    (images : VerifyCode base s)
    (left : fetch ((fullFamily base).decoder r) ((fullFamily base).bytes r) ((fullFamily base).address r) s = some inst)
    (right : fetch ((fullFamily base).decoder q) ((fullFamily base).bytes q) ((fullFamily base).address q) s = some inst)
    (_fa : (fullFamily base).form r inst) (_fb : (fullFamily base).form q inst)
    (seen : (fullFamily base).observes r s inst = some da)
    (other : (fullFamily base).observes q s inst = some db) : da = db := by
  obtain ⟨off, loc, fits, _⟩ := Discv5.IDVerify.Supplier.X86_64.checked_fetch (images r) left
  obtain ⟨v, position, within, _⟩ := Discv5.IDVerify.Supplier.X86_64.checked_fetch (images q) right
  rcases spans_separate r q with same | before | after
  · rw [reads r,same,← reads q] at seen
    exact Option.some.inj (seen.symm.trans other)
  · unfold span at before
    dsimp only at before
    omega
  · unfold span at after
    dsimp only at after
    omega

end Discv5.IDVerify.X86_64
