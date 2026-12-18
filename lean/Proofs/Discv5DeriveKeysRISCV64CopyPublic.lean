import Proofs.Discv5DeriveKeysRISCV64ExpandPublic

namespace Discv5.DeriveKeys.RISCV64

open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.SailPort (RegisterMachine)
open Discv5.Copy.RISCV64 (Placement LinuxBoundary codeRegion)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState)

set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

variable {s u v : CPU} {layout : LinkLayout} {base : Address} {secret : ByteArray}

open Discv5.Copy.RISCV64
open Discv5.RISCV64.LinuxRAM

private theorem location {r : Discv5.Baseline.Region} (valid : r.Valid) {i : Nat} (hit : i < r.size) :
    r.Contains (r.base + BitVec.ofNat 64 i) := by
  have fit : r.base.toNat + r.size ≤ 2 ^ 64 := valid
  unfold Discv5.Baseline.Region.Contains
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2^64 by omega),
    Nat.mod_eq_of_lt (by omega)]
  exact ⟨by omega, by omega⟩

private theorem copy_trace {p : Placement} {b : Address} {m n : RegisterMachine}
    {xs : List Access} (h : Entry p b m) (run : Call b m n xs) :
    xs = publicTrace b (count m).toNat (pointer m) (sourcePointer m) := by
  have reg : m.regs.get? .x12 = some (BitVec.ofNat 64 (output m).size) := by
    simpa [output] using h.lengthRegister
  obtain ⟨path, _, last, _⟩ := loop_fetched h.ram (Kept.refl m) (RAMFrame.refl _ _)
    h.loaded h.codeAligned h.imageFit h.atEntry h.outputRegister h.sourceRegister
    h.linkRegister h.linkAligned (output m).size (count m).isLt reg
    (fun _ => location h.outputFit) (fun _ => location h.inputFit)
  refine (retires_first_unique run.retires path.forget run.returns last run.first ?_).2
  intro event hit eq
  obtain ⟨index, bound, located⟩ := trace_pcs hit
  apply h.returnOutside
  rw [← eq, located]
  exact location h.imageFit bound

variable {piece : Piece} {t y z : CPU} {xs ys : List Discv5.Copy.RISCV64.Access}

theorem Transfer.public (first : Transfer layout piece s u y xs)
    (second : Transfer layout piece t v z ys)
    (p : Public s t) (h : Layout s) (g : Layout t) : xs = ys := by
  have i := first.moved.ready.site h layout
  have j := second.moved.ready.site g layout
  have pc : copyBase s = copyBase t := by unfold copyBase; rw [p.pc]
  have src : piece.input (buffers s) (protocol s) = piece.input (buffers t) (protocol t) := by
    unfold protocol
    rw [p.pc, p.pointers]
  obtain ⟨_, _, _, _, _, left, one⟩ := first.native
  obtain ⟨_, _, _, _, _, right, two⟩ := second.native
  obtain ⟨d1, s1, n1, _⟩ := i.registers left
  obtain ⟨d2, s2, n2, _⟩ := j.registers right
  rw [copy_trace one.entry one.run, copy_trace two.entry two.run, d1, s1, n1, d2, s2, n2, pc, p.workspace, src]

theorem Success.copies_public {l : Resources layout s} {k : Resources layout t}
    (one : Success l u) (two : Success k v) (p : Public s t) :
    one.saltEvents = two.saltEvents ∧ one.labelEvents = two.labelEvents ∧ one.idEvents = two.idEvents :=
  ⟨one.saltMove.public two.saltMove p l.geometry k.geometry,
   one.labelMove.public two.labelMove p l.geometry k.geometry,
   one.idMove.public two.idMove p l.geometry k.geometry⟩

end Discv5.DeriveKeys.RISCV64
