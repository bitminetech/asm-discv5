import ImportedProofs.Secp256k1LiftX.ARM64.Children

namespace Discv5.Imported.Secp256k1LiftX.ARM64

open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine checkStraightLine_permitted fragment_replay)

private theorem leaf_replay {base : Word} (child : Child)
    {bytes : List (Array UInt8)} {code : List Arm64.Instr} {s : Arm64.State}
    (program : images base (.arithmetic child) = Crypto.Poly1305.ARM64.routineImage bytes (childAddress base child))
    (checked : checkStraightLine (Crypto.Poly1305.ARM64.routineImage bytes) 0 code = true)
    (pc : s.pc = childAddress base child)
    (loaded : (images base (.arithmetic child)).CodeLoaded s.mem)
    (live : (runDecoded code s).status = .Running) :
    LinkedExecution (images base) s (decodedEvents code s) (runDecoded code s) := by
  rw [program] at loaded
  obtain ⟨events, run⟩ := fragment_replay checked (by simpa using pc) loaded live
  rw [← run.decoded_events]
  exact replay_linked (routine := .arithmetic child) (program.symm ▸ run)
    (checkStraightLine_permitted checked)

theorem multiply_replay {base : Word} {s : Arm64.State}
    (pc : s.pc = childAddress base .mul) (loaded : (images base (.arithmetic .mul)).CodeLoaded s.mem)
    (live : (runDecoded Crypto.P256.ModMul.ARM64.code s).status = .Running) :
    LinkedExecution (images base) s (decodedEvents Crypto.P256.ModMul.ARM64.code s)
      (runDecoded Crypto.P256.ModMul.ARM64.code s) := by
  apply leaf_replay .mul _ Crypto.P256.ModMul.ARM64.verified_code.2 pc loaded live
  change Crypto.P256.ModMul.ARM64.program (Crypto.P256.ModPow.ARM64.multiplyBase (powAddress base)) = _
  rw [mul_address]
  rfl

theorem addition_replay {base : Word} {s : Arm64.State}
    (pc : s.pc = childAddress base .add) (loaded : (images base (.arithmetic .add)).CodeLoaded s.mem)
    (live : (runDecoded Crypto.P256.ModAdd.ARM64.code s).status = .Running) :
    LinkedExecution (images base) s (decodedEvents Crypto.P256.ModAdd.ARM64.code s)
      (runDecoded Crypto.P256.ModAdd.ARM64.code s) :=
  leaf_replay .add rfl Crypto.P256.ModAdd.ARM64.verified_code.2.1 pc loaded live

theorem subtraction_replay {base : Word} {s : Arm64.State}
    (pc : s.pc = childAddress base .sub) (loaded : (images base (.arithmetic .sub)).CodeLoaded s.mem)
    (live : (runDecoded Crypto.P256.ModSub.ARM64.code s).status = .Running) :
    LinkedExecution (images base) s (decodedEvents Crypto.P256.ModSub.ARM64.code s)
      (runDecoded Crypto.P256.ModSub.ARM64.code s) :=
  leaf_replay .sub rfl Crypto.P256.ModSub.ARM64.verified_code.2.1 pc loaded live

end Discv5.Imported.Secp256k1LiftX.ARM64
