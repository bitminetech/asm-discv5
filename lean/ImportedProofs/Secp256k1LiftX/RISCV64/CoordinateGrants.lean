import ImportedProofs.Secp256k1LiftX.RISCV64.RejectionReplay
import Proofs.P256PointLoad.RISCVCoordinatePath

namespace Discv5.Imported.Secp256k1LiftX.RISCV64

open Crypto.RISCV64 (CPU Access)
open Crypto.Poly1305.RISCV64 (Op DataGrants dataEvents dataEvents_append data_grants_of_events)
open Crypto.P256.PointLoad.RISCV64 (readCoordinates aes_coordinates coordinateReads coordinate_observations
  compareModulus compareFirst compareNext loadCoordinate coordinate_keeps errorStatus reject)
open Crypto.RISCV64.Linked (Replay)

private def nativeCoordinate : List Op :=
  readCoordinates 1 ++ (compareModulus ++ [errorStatus, reject 0x102#64])

private def liftOp (i : Op) : Crypto.X25519.Invert.RISCV64.Op := .core (.core i)

private theorem code_eq : coordinateCode = nativeCoordinate.map liftOp := by
  rw [nativeCoordinate, List.map_append, coordinateCode, ← aes_coordinates]
  simp only [List.map_map]
  rfl

private theorem access_lift (code : List Op) (s : CPU) (safe : DataGrants code s) :
    Crypto.X25519.Invert.RISCV64.DataGrants (code.map liftOp) s := by
  induction code generalizing s with
  | nil => trivial
  | cons i rest ih => exact ⟨safe.1, ih (i.step s) safe.2⟩

private theorem comparison_events (s : CPU) :
    dataEvents compareModulus s =
      [0, 8, 16, 24].map (fun off => Access.read (s.reg 27 + off) .double) := by
  simp (config := {decide := true}) [compareModulus, compareFirst, compareNext, dataEvents,
    Crypto.X25519.Add.RISCV64.scalar, Op.accesses, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses]

theorem coordinate_grants (s : CPU)
    (input : ∀ a ∈ coordinateReads (s.reg 18) 1, a.permitted s.mem = true)
    (modulus : ∀ off ∈ ([0, 8, 16, 24] : List Crypto.RISCV64.Addr),
      (Access.read (s.reg 27 + off) .double).permitted s.mem = true) :
    Crypto.X25519.Invert.RISCV64.DataGrants coordinateCode s := by
  rw [code_eq]
  apply access_lift
  apply data_grants_of_events
  let parsed := Crypto.Poly1305.RISCV64.execute (readCoordinates 1) s
  have lowering := Crypto.AES128CTR.RISCV64.run_core (readCoordinates 1) s
  rw [aes_coordinates] at lowering
  have pool : parsed.reg 27 = s.reg 27 := by
    change (Crypto.Poly1305.RISCV64.execute (readCoordinates 1) s).reg 27 = _
    rw [← lowering]
    exact coordinate_keeps _ s 27 (by decide) (by decide) (by decide) (by decide) (by decide)
  have noOther (now : CPU) : dataEvents [errorStatus, reject 0x102#64] now = [] := rfl
  rw [nativeCoordinate, dataEvents_append, coordinate_observations, dataEvents_append,
    comparison_events parsed, pool, noOther, List.append_nil]
  intro a member
  rcases List.mem_append.mp member with bytes | words
  · exact input a bytes
  · obtain ⟨off, hit, rfl⟩ := List.mem_map.mp words
    exact modulus off hit

private theorem lifted_run (code : List Op) (s : CPU) :
    Crypto.P256.ModPow.RISCV64.run (code.map liftOp) s = Crypto.Poly1305.RISCV64.execute code s := by
  induction code generalizing s with
  | nil => rfl
  | cons i tail ih => exact ih (i.step s)

theorem coordinate_keeps_tag (s : CPU) :
    (Crypto.P256.ModPow.RISCV64.run coordinateCode s).reg 19 = s.reg 19 := by
  rw [code_eq, lifted_run]
  have allowed : nativeCoordinate.all (fun i => !(i.target == some 19)) = true := by decide +kernel
  have keeps (code : List Op) (initial : CPU) (safe : code.all (fun i => !(i.target == some 19)) = true) :
      (Crypto.Poly1305.RISCV64.execute code initial).reg 19 = initial.reg 19 := by
    induction code generalizing initial with
    | nil => rfl
    | cons i tail ih =>
      simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at safe
      exact (ih (i.step initial) safe.2).trans (i.keeps_register initial 19 safe.1)
  exact keeps _ _ allowed

end Discv5.Imported.Secp256k1LiftX.RISCV64
