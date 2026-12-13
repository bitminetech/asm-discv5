import ImportedProofs.Secp256k1PointMul.RISCV64.Selection

namespace Discv5.Imported.Secp256k1PointMul.RISCV64

open Crypto.Baseline (Region)
open Crypto.RISCV64 (CPU Addr Reg Access Memory)
open Crypto.RISCV64.Linked (Replay)
open Crypto.X25519.Invert.RISCV64 (execute observations)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside read64_eq_of_cells)
open Crypto.ARM64.Imported (address_delta caller_outside_delta caller_region_contains_offset)
open Secp256k1PointDouble.RISCV64 (copied_value)

def pickedAt (s : CPU) : Nat → CPU
  | 0 => s
  | n + 1 => execute selectionCode (pickedAt s n)

def pickedEvents (s : CPU) : Nat → List (List Access)
  | 0 => []
  | n + 1 => pickedEvents s n ++ observations selectionCode (pickedAt s n)

def selectedWord (s : CPU) (bit : Bool) (i : Nat) : Addr :=
  s.mem.read64 (s.reg 2 + BitVec.ofNat 64 (8 * i) + if bit then 96#64 else 0#64)

structure SelectInput (base : Addr) (s : CPU) (bit : Bool) : Prop where
  pc : s.pc = base + 0xc8#64
  index : s.reg 6 = 0#64
  mask : s.reg 5 = if bit then -1#64 else 0#64

structure SelectLoopView (base : Addr) (s t : CPU) (n : Nat) (bit : Bool) : Prop where
  pc : t.pc = base + (if n < 12 then 0xc8#64 else 0xee#64)
  index : t.reg 6 = BitVec.ofNat 64 (8 * n)
  retained : ∀ r : Reg, r ≠ 6#5 → r ≠ 7#5 → r ≠ 28#5 → r ≠ 29#5 → r ≠ 30#5 → t.reg r = s.reg r
  memory : t.mem = writeWords s.mem (s.reg 2) (selectedWord s bit) n

private theorem freshWord (s : CPU) (bit : Bool) {n : Nat} (bound : n < 12)
    (addend : Nat) (tail : addend ≤ 96) :
    (writeWords s.mem (s.reg 2) (selectedWord s bit) n).read64
        (s.reg 2 + BitVec.ofNat 64 (8 * n) + BitVec.ofNat 64 addend) =
      s.mem.read64 (s.reg 2 + BitVec.ofNat 64 (8 * n) + BitVec.ofNat 64 addend) := by
  apply read64_eq_of_cells
  intro j
  apply writeWords_outside
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
    address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := j.isLt; omega)]
  omega

theorem selection_prefix {base : Addr} {s : CPU} {bit : Bool} (entry : SelectInput base s bit)
    (n : Nat) (bound : n ≤ 12) : SelectLoopView base s (pickedAt s n) n bit := by
  induction n with
  | zero => exact ⟨entry.pc, entry.index, fun _ _ _ _ _ _ => rfl, rfl⟩
  | succ n ih =>
    let t := pickedAt s n
    let i : Fin 12 := ⟨n, by omega⟩
    have before := ih (by omega)
    have currentPC : t.pc = base + 0xc8#64 := by
      rw [show t.pc = _ from before.pc, if_pos (by omega : n < 12)]
    have mask : t.reg 5 = if bit then -1#64 else 0#64 :=
      (before.retained 5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans entry.mask
    have active := before.retained 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    have result := select_effect i currentPC before.index bit mask
    have dest : selectionAddress t = s.reg 2 + BitVec.ofNat 64 (8 * n) := by
      unfold selectionAddress
      rw [show t.reg 2 = _ from active, show t.reg 6 = _ from before.index]
    have chosen : (if bit then t.mem.read64 (selectionAddress t + 96#64)
        else t.mem.read64 (selectionAddress t)) = selectedWord s bit n := by
      rw [dest, show t.mem = _ from before.memory]
      cases bit
      · simpa only [selectedWord, Bool.false_eq_true, if_false, BitVec.add_zero] using
          freshWord s false (by omega) 0 (by decide)
      · exact freshWord s true (by omega) 96 (by decide)
    change SelectLoopView base s (execute selectionCode t) (n+1) bit
    refine ⟨result.pc, result.index, ?_, ?_⟩
    · intro r d6 d7 d28 d29 d30
      exact (result.retained r d6 d7 d28 d29 d30).trans (before.retained r d6 d7 d28 d29 d30)
    · rw [result.memory, chosen, dest, before.memory, writeWords]

theorem selection_frame {base : Addr} {s : CPU} {bit : Bool} (entry : SelectInput base s bit)
    {r : Region} (valid : r.Valid) (width : r.bytes = 96)
    (address : r.base = s.reg 2) (p : Addr) (outside : ¬r.Contains p) :
    (pickedAt s 12).mem.cells p = s.mem.cells p := by
  have effect := selection_prefix entry 12 (by decide)
  rw [effect.memory, ← address]
  apply writeWords_outside
  have bound := caller_outside_delta r valid p outside
  rw [width] at bound
  exact bound

theorem selection_value {base : Addr} {s : CPU} {bit : Bool} (entry : SelectInput base s bit)
    (coord : Fin 3) :
    ValueAt (pickedAt s 12).mem (s.reg 2 + BitVec.ofNat 64 (32 * coord.val)) =
      ValueAt s.mem (s.reg 2 + BitVec.ofNat 64 (32 * coord.val) + if bit then 96#64 else 0#64) := by
  let offset : Nat := if bit then 96 else 0
  have effect := selection_prefix entry 12 (by decide)
  have m : (pickedAt s 12).mem = writeWords s.mem (s.reg 2)
      (fun i => s.mem.read64 (s.reg 2 + BitVec.ofNat 64 (offset + 8 * i))) 12 := by
    have words : selectedWord s bit =
        (fun i => s.mem.read64 (s.reg 2 + BitVec.ofNat 64 (offset + 8 * i))) := by
      funext i
      unfold selectedWord offset
      cases bit <;> simp [BitVec.ofNat_add, BitVec.add_assoc, Nat.add_comm]
    rw [effect.memory, words]
  have eq := copied_value m (4 * coord.val) (by have := coord.isLt; omega)
  have bytes : 8 * (4 * coord.val) = 32 * coord.val := by omega
  rw [bytes, BitVec.ofNat_add, BitVec.add_comm (BitVec.ofNat 64 offset), ← BitVec.add_assoc] at eq
  cases bit <;> simpa only [Nat.zero_add, offset, Bool.false_eq_true, if_false, if_true, BitVec.add_zero] using eq

theorem selection_replay {base : Addr} {inv : Invocation base} {s : CPU} {bit : Bool}
    (entry : SelectInput base s bit) (memory : LiveMemory inv s) (sp : s.reg 2 = coreSP inv.cpu)
    (n : Nat) (bound : n ≤ 12) :
    Replay (familyAt base) s (pickedEvents s n) (pickedAt s n) := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    let t := pickedAt s n
    have prefixRun : Replay (familyAt base) s (pickedEvents s n) t := ih (by omega)
    have prefixState := selection_prefix entry n (by omega)
    have memoryT : LiveMemory inv t := by
      apply memory.keep prefixRun
      intro p away
      rw [show t.mem = _ from prefixState.memory, sp, ← show (localRegion inv.cpu .accumulator).base = coreSP inv.cpu by
        rw [local_base]; exact BitVec.add_zero _]
      apply writeWords_outside
      have existsAway : ¬(localRegion inv.cpu .accumulator).Contains p :=
        fun h => away (local_inside (stack_valid inv) _ p h)
      have dist := caller_outside_delta _ (local_valid (stack_valid inv) .accumulator) _ existsAway
      change 96 ≤ _ at dist
      omega
    have pc : t.pc = base + 0xc8#64 := by
      rw [show t.pc = _ from prefixState.pc, if_pos (by omega : n < 12)]
    have addr : selectionAddress t = (stack inv.cpu).base + BitVec.ofNat 64 (592 + 8*n) := by
      unfold selectionAddress
      rw [show t.reg 2 = _ from prefixState.retained 2 (by decide) (by decide) (by decide) (by decide) (by decide),
        show t.reg 6 = _ from prefixState.index, sp, frame_base, BitVec.add_assoc, ← BitVec.ofNat_add]
    have read : Crypto.P256.ModPow.RISCV64.Readable t.mem (stack inv.cpu) :=
      ⟨inv.stackRead.extent, inv.stackRead.aligned, memoryT.stackRead⟩
    have write : Crypto.P256.ModPow.RISCV64.Writable t.mem (stack inv.cpu) :=
      ⟨inv.stackWrite.extent, inv.stackWrite.aligned, memoryT.stackWrite⟩
    have r0 : (Access.read (selectionAddress t) .double).permitted t.mem = true := by
      rw [addr]
      exact read.window (592 + 8*n) (by omega) (by change 592 + 8*n + 8 ≤ 992; omega)
    have r1 : (Access.read (selectionAddress t + 96#64) .double).permitted t.mem = true := by
      rw [addr, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact read.window (592 + 8*n + 96) (by omega) (by change (592 + 8*n) + 96 + 8 ≤ 992; omega)
    have w : (Access.write (selectionAddress t) .double).permitted t.mem = true := by
      rw [addr]
      exact write.window (592 + 8*n) (by omega) (by change 592 + 8*n + 8 ≤ 992; omega)
    exact prefixRun.append (select_replay pc memoryT r0 r1 w)

theorem selection_public {base : Addr} {a b : CPU} {bitA bitB : Bool}
    (left : SelectInput base a bitA) (right : SelectInput base b bitB)
    (stack : a.reg 2 = b.reg 2) (n : Nat) (bound : n ≤ 12) :
    pickedEvents a n = pickedEvents b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have x := selection_prefix left n (by omega)
    have y := selection_prefix right n (by omega)
    exact congrArg₂ List.append (ih (by omega)) (select_public (x.pc.trans y.pc.symm)
      ((x.retained 2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        (stack.trans (y.retained 2 (by decide) (by decide) (by decide) (by decide) (by decide)).symm))
      (x.index.trans y.index.symm))

end Discv5.Imported.Secp256k1PointMul.RISCV64
