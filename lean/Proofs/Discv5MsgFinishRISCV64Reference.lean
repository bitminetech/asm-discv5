import Proofs.Discv5MsgFinishRISCV64Count
import Proofs.Discv5StoreBERISCV64Contract

namespace Discv5.MsgFinish.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement patchWord)
open Discv5.Model.ByteEqual.RISCV64 (region_contains_offset)
open Discv5.StoreBE.RISCV64 (patchRAM patchRAM_commute outputMemory_commute outputMemory_get)

set_option maxRecDepth 14000
set_option maxHeartbeats 2000000

abbrev writeBytes (p : Placement) := StoreBE.RISCV64.outputMemory (headerLayout p)

theorem copy_write_bytes (p : Placement) (s : Machine) (addr : Address) (bytes : List (BitVec 8)) :
    Copy.RISCV64.outputMemory (layout p) s addr bytes = writeBytes p s addr bytes := by
  induction bytes generalizing s addr with
  | nil => rfl
  | cons b tail ih => exact ih _ _

private theorem append_write (p : Placement) (s : Machine) (addr : Address) (a b : List (BitVec 8)) :
    writeBytes p s addr (a ++ b) = writeBytes p (writeBytes p s addr a) (addr + BitVec.ofNat 64 a.length) b := by
  induction a generalizing s addr with
  | nil => simp [StoreBE.RISCV64.outputMemory]
  | cons byte tail ih =>
    simp only [List.cons_append, StoreBE.RISCV64.outputMemory, List.length_cons, ih,
      BitVec.add_assoc, Nat.add_comm tail.length 1, BitVec.ofNat_add]

private theorem write_range (p : Placement) (n : Nat) (s : Machine) (addr : Address) (byte : Nat → BitVec 8) :
    writeBytes p s addr ((List.range n).map byte) =
      (List.range n).foldl (fun m i => patchRAM m (p.physical (addr + BitVec.ofNat 64 i)) (byte i)) s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, append_write, ih, List.foldl_append]
    simp only [List.map_cons, List.map_nil, List.length_map, List.length_range, List.foldl_cons,
      List.foldl_nil, StoreBE.RISCV64.outputMemory, headerLayout]

private theorem word_write {p : Placement} {s : Machine} {base : Address} (e : Entry p s base)
    (before : Machine) (addr word : Address) (span : Span (output s) addr 8) (aligned : addr.toNat % 8 = 0) :
    patchWord before (p.physical addr) word = writeBytes p before addr (littleEndianWord word.toNat) := by
  unfold littleEndianWord
  rw [write_range]
  unfold patchWord
  have bytes (i : Nat) : (word >>> (8 * i)).setWidth 8 = BitVec.ofNat 8 (word.toNat / 256 ^ i) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
    have factor : 2 ^ (8 * i) = 256 ^ i := by rw [Nat.pow_mul]
    rw [factor]
  have fold (indices : List Nat) (valid : ∀ i ∈ indices, i < 8) (s0 : Machine) :
      indices.foldl (fun m i => patchRAM m (p.physical addr + BitVec.ofNat 64 i) ((word >>> (8 * i)).setWidth 8)) s0 =
        indices.foldl (fun m i => patchRAM m (p.physical (addr + BitVec.ofNat 64 i))
          (BitVec.ofNat 8 (word.toNat / 256 ^ i))) s0 := by
    induction indices generalizing s0 with
    | nil => rfl
    | cons i tail ih =>
      simp only [List.foldl_cons, bytes]
      rw [← e.platform.outputContiguous addr span aligned i (valid i List.mem_cons_self)]
      simpa only [bytes] using ih (fun j hj => valid j (List.mem_cons_of_mem _ hj)) _
  exact fold _ (fun i hi => List.mem_range.mp hi) _

private theorem move_bytes (p : Placement) (s : Machine) (a b : Address) (x y : List (BitVec 8))
    (split : ∀ i < x.length, ∀ j < y.length, p.physical (a + BitVec.ofNat 64 i) ≠
      p.physical (b + BitVec.ofNat 64 j)) :
    writeBytes p (writeBytes p s a x) b y = writeBytes p (writeBytes p s b y) a x := by
  induction x generalizing s a with
  | nil => rfl
  | cons byte tail ih =>
    have head : ∀ j < y.length, p.physical a ≠ p.physical (b + BitVec.ofNat 64 j) := by
      intro j hj
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using split 0 (by simp) j hj
    have apart : ∀ i < tail.length, ∀ j < y.length, p.physical (a + 1#64 + BitVec.ofNat 64 i) ≠
        p.physical (b + BitVec.ofNat 64 j) := by
      intro i hi j hj
      rw [BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
      exact split _ (by simp; omega) j hj
    simp only [StoreBE.RISCV64.outputMemory]
    rw [ih _ _ apart]
    exact congrArg (fun m => writeBytes p m (a + 1#64) tail)
      (outputMemory_commute (headerLayout p) s b ((headerLayout p).physical a) y byte head)

private theorem overwrite (p : Placement) (s : Machine) (addr : Address) (x y : List (BitVec 8))
    (same : x.length = y.length)
    (distinct : ∀ i < x.length, ∀ j < x.length, i ≠ j →
      p.physical (addr + BitVec.ofNat 64 i) ≠ p.physical (addr + BitVec.ofNat 64 j)) :
    writeBytes p (writeBytes p s addr x) addr y = writeBytes p s addr y := by
  induction x generalizing s addr y with
  | nil => rfl
  | cons byte tail ih =>
    cases y with
    | nil => contradiction
    | cons new rest =>
      have apart (j : Nat) (hj : j < tail.length) :
          p.physical addr ≠ p.physical (addr + 1#64 + BitVec.ofNat 64 j) := by
        rw [BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
        simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
          distinct 0 (by simp) (1 + j) (by simp; omega) (by omega)
      simp only [StoreBE.RISCV64.outputMemory]
      rw [← outputMemory_commute _ _ _ _ _ _ apart]
      have replace : patchRAM (patchRAM s ((headerLayout p).physical addr) byte) ((headerLayout p).physical addr) new =
          patchRAM s ((headerLayout p).physical addr) new := by
        unfold patchRAM
        congr 1
        apply Std.ExtHashMap.ext_getElem?
        intro a
        simp only [Std.ExtHashMap.getElem?_insert]
        split <;> simp_all
      rw [replace]
      apply ih
      · simpa only [List.length_cons, Nat.succ.injEq] using same
      · intro i hi j hj ne
        rw [BitVec.add_assoc, BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl,
          ← BitVec.ofNat_add, ← BitVec.ofNat_add]
        exact distinct _ (by simp; omega) _ (by simp; omega) (by omega)

private theorem physically_distinct {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    (off width off' width' : Nat) (left : off + width ≤ (output s).size) (right : off' + width' ≤ (output s).size)
    (i : Nat) (hi : i < width) (j : Nat) (hj : j < width') (apart : off + i ≠ off' + j) :
    p.physical (destination s + BitVec.ofNat 64 off + BitVec.ofNat 64 i) ≠
      p.physical (destination s + BitVec.ofNat 64 off' + BitVec.ofNat 64 j) := by
  intro same
  have virtual := entry.platform.outputDistinct _ _ (output_span entry off width left i hi)
    (output_span entry off' width' right j hj) same
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add] at virtual
  have offsets := congrArg BitVec.toNat ((BitVec.add_right_inj (destination s)).mp virtual)
  have bound := entry.outputValid
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show off + i < 2^64 by omega),
    Nat.mod_eq_of_lt (show off' + j < 2^64 by omega)] at offsets
  exact apart offsets

theorem encoded_size (p : Placement) (s : Machine) : (encoded p s).length = (output s).size := by
  have pay : (payload p s).length = (length s).toNat := Copy.RISCV64.inputBytes_length _ _ _ _
  unfold encoded reference body output fixedSize littleEndianWord
  simp only [List.length_append, List.length_map, List.length_range, List.length_cons, pay, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  omega

theorem serialize {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    outputMemory p s = writeBytes p (spillMemory p s 13) (destination s) (encoded p s) := by
  let d := destination s
  let front := littleEndianWord 1304 ++ littleEndianWord 24
  let zero := littleEndianWord 0
  let count := littleEndianWord (messageLength s)
  let tail := body (kind s) (payload p s)
  have fLen : front.length = 16 := rfl
  have zLen : zero.length = 8 := rfl
  have cLen : count.length = 8 := rfl
  have n : (payload p s).length = (length s).toNat := Copy.RISCV64.inputBytes_length _ _ _ _
  have tLen : tail.length = messageLength s := by
    unfold tail body messageLength
    simp only [List.length_append, List.length_cons, n, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    omega
  have size : 24 + tail.length = (output s).size := by
    rw [tLen]
    unfold messageLength output fixedSize
    simp only [Nat.add_assoc]
  have room : 25 ≤ (output s).size := by change 25 ≤ 24 + 1 + _ + _; omega
  have roomCount : messageLength s < 2^64 := by have := entry.outputValid; omega
  have spanFront : Span (output s) d 8 := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
      output_span entry 0 8 (by omega)
  have spanClear := output_span entry 16 8 (by omega)
  have alignClear := output_aligned entry 16 (by omega) (by decide)
  have spanFixed := output_span entry 8 8 (by omega)
  have alignFixed := output_aligned entry 8 (by omega) (by decide)
  have frontWrite (m : Machine) : patchWord (patchWord m (p.physical d) 1304) (p.physical (d + 8#64)) 24 =
      writeBytes p m d front := by
    rw [word_write entry _ _ _ spanFront entry.outputAligned, word_write entry _ _ _ spanFixed alignFixed]
    unfold front
    rw [append_write]
    rfl
  have tailWrite (m : Machine) :
      writeBytes p (writeBytes p (patchRAM m (p.physical (typeAddress s)) ((kind s).truncate 8))
        (headerAddress s) (header (length s))) (payloadAddress s) (payload p s) =
        writeBytes p m (typeAddress s) tail := by
    have next : typeAddress s + 1#64 = headerAddress s := by
      unfold typeAddress headerAddress
      rw [BitVec.add_assoc]
      rfl
    unfold tail body
    rw [n, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    change _ = writeBytes p m (typeAddress s) ((kind s).truncate 8 :: (header (length s) ++ payload p s))
    change _ = writeBytes p (patchRAM m (p.physical (typeAddress s)) ((kind s).truncate 8))
      (typeAddress s + 1#64) (header (length s) ++ payload p s)
    rw [next, append_write]
    rfl
  have clearFront : ∀ i < zero.length, ∀ j < front.length,
      p.physical (d + 16#64 + BitVec.ofNat 64 i) ≠ p.physical (d + BitVec.ofNat 64 j) := by
    intro i hi j hj
    have apart := physically_distinct entry 16 8 0 16 (by omega) (by omega) i (zLen ▸ hi) j (fLen ▸ hj) (by omega)
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using apart
  have countTail : ∀ i < 8, ∀ j < tail.length,
      p.physical (d + 16#64 + BitVec.ofNat 64 i) ≠ p.physical (d + 24#64 + BitVec.ofNat 64 j) := by
    intro i hi j hj
    exact physically_distinct entry 16 8 24 tail.length (by omega) (Nat.le_of_eq size) i hi j hj (by omega)
  have clearDistinct : ∀ i < zero.length, ∀ j < zero.length, i ≠ j →
      p.physical (d + 16#64 + BitVec.ofNat 64 i) ≠ p.physical (d + 16#64 + BitVec.ofNat 64 j) := by
    intro i hi j hj apart
    exact physically_distinct entry 16 8 16 8 (by omega) (by omega) i (zLen ▸ hi) j (zLen ▸ hj) (by omega)
  let m := spillMemory p s 13
  have normalized : outputMemory p s =
      writeBytes p (writeBytes p (writeBytes p (writeBytes p m (d + 16#64) zero) d front)
        (d + 24#64) tail) (d + 16#64) count := by
    unfold outputMemory afterCopyMemory afterHeaderMemory initialized
    rw [word_write entry _ _ _ spanClear alignClear, BitVec.toNat_ofNat, Nat.mod_eq_of_lt roomCount,
      copy_write_bytes, tailWrite, frontWrite, word_write entry _ _ _ spanClear alignClear]
    rfl
  rw [normalized, move_bytes p m _ _ zero front clearFront]
  rw [move_bytes p (writeBytes p m d front) _ _ zero tail (fun i hi j hj => countTail i (zLen ▸ hi) j hj)]
  rw [overwrite p _ _ zero count (zLen.trans cLen.symm) clearDistinct]
  rw [move_bytes p (writeBytes p m d front) _ _ tail count (fun j hj i hi => (countTail i (cLen ▸ hi) j hj).symm)]
  have first : d + BitVec.ofNat 64 front.length = d + 16#64 := by rw [fLen]
  have second : d + BitVec.ofNat 64 (front ++ count).length = d + 24#64 := by rw [List.length_append, fLen, cLen]
  rw [← first, ← append_write, ← second, ← append_write]
  unfold encoded reference
  dsimp only
  have blocks : front ++ count ++ tail = littleEndianWord (fixedSize + capacity) ++ littleEndianWord fixedSize ++
      littleEndianWord tail.length ++ tail := by rw [tLen]; rfl
  rw [blocks]

private theorem read_at (p : Placement) (s : Machine) (n : Nat) (addr : Address)
    (i : Nat) (fit : i < (Copy.RISCV64.inputBytes (layout p) s n addr).length) :
    (Copy.RISCV64.inputBytes (layout p) s n addr)[i] =
      Copy.RISCV64.virtualMemory (layout p) s (addr + BitVec.ofNat 64 i) := by
  induction n generalizing addr i with
  | zero => simp [Copy.RISCV64.inputBytes] at fit
  | succ n ih =>
    cases i with
    | zero => simp [Copy.RISCV64.inputBytes]
    | succ i =>
      change (Copy.RISCV64.inputBytes (layout p) s n (addr + 1#64))[i]'(by
        simpa only [Copy.RISCV64.inputBytes, List.length_cons, Nat.add_lt_add_iff_right] using fit) = _
      rw [ih, BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add, Nat.add_comm]

theorem reference_result {p : Placement} {s t : Machine} {base : Address} (entry : Entry p s base)
    (mem : t.mem = (outputMemory p s).mem) :
    Copy.RISCV64.inputBytes (layout p) t (output s).size (destination s) = encoded p s := by
  apply List.ext_getElem
  · rw [Copy.RISCV64.inputBytes_length, encoded_size]
  · intro i hi written
    rw [read_at]
    unfold Copy.RISCV64.virtualMemory
    rw [mem, serialize entry]
    have result := outputMemory_get (headerLayout p) (spillMemory p s 13) (destination s) (encoded p s) i written
      (fun j k hj hk diff => by
        have span := physically_distinct entry 0 (output s).size 0 (output s).size (by omega) (by omega)
          j ((encoded_size p s) ▸ hj) k ((encoded_size p s) ▸ hk) (by omega)
        simpa only [headerLayout, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using span)
    exact congrArg (fun b : Option (BitVec 8) => b.getD 0) result

end Discv5.MsgFinish.RISCV64
