import ImportedProofs.Secp256k1LiftX.RISCV64.LocalWrites
import ImportedProofs.Secp256k1LiftX.RISCV64.FieldAdmission

namespace Discv5.Imported.Secp256k1LiftX.RISCV64

open Crypto.RISCV64 (CPU Reg)
open Crypto.RISCV64.Linked (Replay)
open Crypto.AES128CTR.RISCV64 (Op DataGrants)
open Crypto.X25519.Invert.RISCV64 (observations)
open Crypto.P256.ModPow.RISCV64 (run)
open Crypto.P256.ModAdd.RISCV64 (SizedWindows sizedPhaseChecked sized_phase_grants)

private def scalar (i : Crypto.RISCV64.Op) (len : Nat) : Op :=
  .core (Crypto.Poly1305.RISCV64.scalar i len)

private def storeWord (src base : Reg) (off : Crypto.RISCV64.Addr) (len : Nat) : Op :=
  scalar (.store .double src base off) len

private def loadWord (dst base : Reg) (off : Crypto.RISCV64.Addr) (len : Nat) : Op :=
  scalar (.load .double dst base off) len

private def WriteSite.scalarCode : WriteSite → List Op
  | .input => [storeWord 14 2 0 2, storeWord 15 2 8 2, storeWord 16 2 16 2, storeWord 17 2 24 2]
  | .one => [scalar (.addi 5 0 1) 2, storeWord 5 2 128 2,
      storeWord 0 2 136 2, storeWord 0 2 144 2, storeWord 0 2 152 2]
  | .zero => [storeWord 0 2 160 2, storeWord 0 2 168 2, storeWord 0 2 176 2, storeWord 0 2 184 2]
  | .result => [
      loadWord 5 2 64 2, storeWord 5 9 32 4, loadWord 5 2 72 2, storeWord 5 9 40 4,
      loadWord 5 2 80 2, storeWord 5 9 48 4, loadWord 5 2 88 2, storeWord 5 9 56 4,
      loadWord 5 27 40 4, storeWord 5 9 64 4, loadWord 5 27 48 4, storeWord 5 9 72 4,
      loadWord 5 27 56 4, storeWord 5 9 80 4, loadWord 5 27 64 4, storeWord 5 9 88 4,
      scalar (.addi 10 0 0) 2]

private def lowerOp (i : Op) : Crypto.X25519.Invert.RISCV64.Op := .core i

private theorem WriteSite.lowered (site : WriteSite) : site.code = site.scalarCode.map lowerOp := by
  cases site <;> rfl

def WriteSite.readBases : WriteSite → List Reg
  | .result => [2, 27]
  | _ => []

def WriteSite.writeBases : WriteSite → List Reg
  | .result => [9]
  | _ => [2]

def WriteSite.extent : WriteSite → Nat
  | .input => 32
  | .one => 160
  | .zero => 192
  | .result => 96

private theorem transport_grants (code : List Op) (s : CPU) (rights : DataGrants code s) :
    Crypto.X25519.Invert.RISCV64.DataGrants (code.map lowerOp) s := by
  induction code generalizing s with
  | nil => trivial
  | cons i tail ih => exact ⟨rights.1, ih (i.step s) rights.2⟩

theorem WriteSite.grants (site : WriteSite) {s : CPU}
    (windows : SizedWindows site.extent site.readBases site.writeBases s) :
    Crypto.X25519.Invert.RISCV64.DataGrants site.code s := by
  have checked : sizedPhaseChecked site.extent site.readBases site.writeBases site.scalarCode = true := by
    cases site <;> decide +kernel
  rw [site.lowered]
  exact transport_grants _ _ (sized_phase_grants windows checked)

theorem WriteSite.replay (site : WriteSite) {base : Crypto.RISCV64.Addr} {s : CPU}
    (atSite : s.pc = base + BitVec.ofNat 64 site.offset) (ready : Grants base s)
    (windows : SizedWindows site.extent site.readBases site.writeBases s) :
    Replay (images base) s (observations site.code s) (run site.code s) :=
  ready.replay (site.code_checked base) atSite (site.grants windows)

end Discv5.Imported.Secp256k1LiftX.RISCV64
