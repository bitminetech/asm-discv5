import ImportedProofs.Secp256k1LiftX.RISCV64.LocalGrants

namespace Discv5.Imported.Secp256k1LiftX.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (DataGrants dataEvents data_grants_of_events Op)
open Crypto.P256.PointLoad.RISCV64 (scanWord xorCoordinate errorStatus)

private def squareReads (s : CPU) : List Access :=
  [96, 104, 112, 120, 32, 40, 48, 56].map (fun off : Addr => Access.read (s.reg 2 + off) .double)

set_option maxRecDepth 14000 in
set_option linter.unusedSimpArgs false in
private theorem square_events (s : CPU) :
    dataEvents (compareSquare ++ [rejectSquare]) s = squareReads s := by
  simp (config := {decide := true}) [compareSquare, rejectSquare, squareReads,
    scanWord, xorCoordinate, errorStatus, dataEvents, Op.accesses, Op.step,
    Crypto.Poly1305.RISCV64.scalar, Crypto.X25519.Add.RISCV64.scalar,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses]

theorem square_grants (s : CPU)
    (rd : ∀ off : Nat, off % 8 = 0 → off + 8 ≤ 128 →
      (Access.read (s.reg 2 + BitVec.ofNat 64 off) .double).permitted s.mem = true) :
    Crypto.X25519.Invert.RISCV64.DataGrants squareCode s := by
  have safe : DataGrants (compareSquare ++ [rejectSquare]) s := by
    apply data_grants_of_events
    rw [square_events]
    intro a h
    obtain ⟨off, member, rfl⟩ := List.mem_map.mp h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact rd 96 (by decide) (by decide)
    · exact rd 104 (by decide) (by decide)
    · exact rd 112 (by decide) (by decide)
    · exact rd 120 (by decide) (by decide)
    · exact rd 32 (by decide) (by decide)
    · exact rd 40 (by decide) (by decide)
    · exact rd 48 (by decide) (by decide)
    · exact rd 56 (by decide) (by decide)
  let lift := fun i : Op => Crypto.X25519.Invert.RISCV64.Op.core (.core i)
  have lower (code : List Op) (now : CPU) (h : DataGrants code now) :
      Crypto.X25519.Invert.RISCV64.DataGrants (code.map lift) now := by
    induction code generalizing now with
    | nil => trivial
    | cons i tail ih => exact ⟨h.1, ih (i.step now) h.2⟩
  exact lower _ _ safe

end Discv5.Imported.Secp256k1LiftX.RISCV64
