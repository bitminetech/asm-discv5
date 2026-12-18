import ImportedProofs.Secp256k1ECDH.RISCV64.Path
import Proofs.X25519Invert.RISCV64Platform

namespace Discv5.Imported.Secp256k1ECDH.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.RISCV64.Linked (Images Loaded Replay)
open Crypto.X25519.Invert.RISCV64 (Op)
open Crypto.ARM64.Imported (address_reconstruct)

set_option maxRecDepth 26000
set_option maxHeartbeats 9000000

private theorem decoded_of_fetch {I : Type} {family : Images I} {s : CPU} {r : I} {op : Op}
    (code : Loaded family s.mem) (fetched : family.fetch r s = some op) :
    family.decode r (s.pc - family.address r).toNat = some op := by
  let off := (s.pc - family.address r).toNat
  cases decoded : family.decode r off with
  | none =>
    change (family.decode r off).bind _ = some op at fetched
    simp [decoded] at fetched
  | some expected =>
    have pc : s.pc = family.address r + BitVec.ofNat 64 off := (address_reconstruct _ _).symm
    exact (Images.fetch_loaded code pc (BitVec.isLt _) decoded).symm.trans fetched

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem preserves_platform (base : Addr) (r : Image) (reg : Reg)
    (reserved : reg = 3#5 ∨ reg = 4#5) :
    ((images base).bytes r).all (fun data => match (images base).decoder r data with
      | none => true
      | some op => decide (op.registerTarget ≠ some reg)) = true := by
  change ((images 0).bytes r).all (fun data => match (images 0).decoder r data with
      | none => true
      | some op => decide (op.registerTarget ≠ some reg)) = true
  rcases reserved with rfl | rfl <;> cases r <;> (try rename_i part; cases part) <;>
    (try rename_i child; cases child) <;> (try rename_i op; cases op) <;> decide +kernel

private theorem preserves_slice {off bytes} (site : Slice off bytes) (reg : Reg)
    (reserved : reg = 3#5 ∨ reg = 4#5) :
    bytes.all (fun data => match Secp256k1PointMul.RISCV64.decodeChunk data with
      | none => true
      | some op => decide (op.registerTarget ≠ some reg)) = true := by
  rcases reserved with rfl | rfl <;> cases site <;> decide +kernel

private theorem replay_registers {I : Type} {family : Images I} {s t : CPU} {events : List (List Access)}
    (replay : Replay family s events t) (code : Loaded family s.mem)
    (reg : Reg) (cert : ∀ i, (family.bytes i).all (fun data => match family.decoder i data with
      | none => true
      | some op => decide (op.registerTarget ≠ some reg)) = true) : t.reg reg = s.reg reg := by
  induction replay with
  | nil => rfl
  | @step s t r op tail fetched safe _ ih =>
    obtain ⟨site⟩ := family.decoded_bytes (decoded_of_fetch code fetched)
    have member : site.bytes ∈ family.bytes r := (congrArg (site.bytes ∈ ·) site.partition).mpr
      (List.mem_append_right _ List.mem_cons_self)
    have tested := List.all_eq_true.mp (cert r) site.bytes member
    change (match family.decoder r site.bytes with
      | none => true
      | some value => decide (value.registerTarget ≠ some reg)) = true at tested
    rw [site.decoded] at tested
    exact (ih (code.after_step safe)).trans (op.keeps_register s reg (of_decide_eq_true tested))

theorem Path.progress {s u t : CPU} {events} (path : Path s.pc u events t) (h : Progress s u) :
    Progress s t := by
  generalize eq : s.pc = base at path
  induction path with
  | main trace | chunk trace _ => exact h.advance trace
  | tag grant => exact h.same rfl
  | append _ _ ih jh => exact jh (ih h)

theorem Path.platform {s u t : CPU} {events} (path : Path s.pc u events t) (h : Progress s u)
    (reg : Reg) (reserved : reg = 3#5 ∨ reg = 4#5) : t.reg reg = u.reg reg := by
  generalize eq : s.pc = base at path
  induction path with
  | main trace =>
    subst base
    exact replay_registers trace h.loaded reg (fun i => preserves_platform _ i reg reserved)
  | chunk trace site =>
    subst base
    exact replay_registers trace (site.loaded h.wrapper) reg (fun _ => preserves_slice site reg reserved)
  | tag grant =>
    rcases reserved with rfl | rfl <;>
      simp (config := {decide := true}) [orTag, Secp256k1PublicKey.RISCV64.Op.step,
        CPU.advance, CPU.put, CPU.reg]
  | append left _ ih jh =>
    have progress : Progress s _ := (eq ▸ left : Path s.pc _ _ _).progress h
    exact (jh progress).trans (ih h)

end Discv5.Imported.Secp256k1ECDH.RISCV64
