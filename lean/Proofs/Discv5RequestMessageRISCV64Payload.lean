import Proofs.Discv5RequestMessageRISCV64Identifier
import Proofs.Discv5CopyRISCV64Contract

namespace Discv5.RequestMessage.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.StoreBE.RISCV64 (outputMemory outputMemory_get outputMemory_frame patchRAM patchRAM_at patchRAM_outside)

def idBytes (p : Placement) (s : Machine) : List (BitVec 8) :=
  136#8 :: StoreBE.ethlibEncode (requestIdValue p s) 8

theorem idBytes_length (p : Placement) (s : Machine) : (idBytes p s).length = 9 := by
  simp [idBytes]

def TempAgrees (p : Placement) (initial t : Machine) (offset : Nat) (bytes : List (BitVec 8)) : Prop :=
  ∀ i : Fin bytes.length, (view p t).byteAt (source initial + BitVec.ofNat 64 (offset + i.val)) = bytes[i.val]

theorem identifier_agrees {p : Placement} {initial t : Machine}
    (tag : (view p t).byteAt (source initial) = 136#8)
    (bytes : ∀ i : Fin 8, (view p t).byteAt (source initial + 1#64 + BitVec.ofNat 64 i.val) =
      (StoreBE.ethlibEncode (requestIdValue p initial) 8)[i.val]'(by simp [i.isLt])) :
    TempAgrees p initial t 0 (idBytes p initial) := by
  rintro ⟨i, fits⟩
  have fit : i < 9 := Nat.lt_of_lt_of_eq fits (idBytes_length p initial)
  cases i with
  | zero =>
    change (view p t).byteAt (source initial + 0#64) = 136#8
    rw [BitVec.add_zero]
    exact tag
  | succ n =>
    have nFit : n < 8 := by omega
    have h := bytes ⟨n, nFit⟩
    change (view p t).byteAt (source initial + 1#64 + BitVec.ofNat 64 n) =
      (StoreBE.ethlibEncode (requestIdValue p initial) 8)[n]'(by simpa using nFit) at h
    rw [BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add, Nat.add_comm 1 n] at h
    simpa only [Nat.zero_add, idBytes, List.getElem_cons_succ] using h

private theorem index_eq {base : Address} {a b : Nat} (ha : a < 2^64) (hb : b < 2^64)
    (eq : base + BitVec.ofNat 64 a = base + BitVec.ofNat 64 b) : a = b := by
  have h := congrArg BitVec.toNat ((BitVec.add_right_inj base).mp eq)
  simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using h

theorem temp_unaliased {p : Placement} {initial : Machine} {base : Address}
    (entry : Entry p initial base) {i j : Nat} (left : i < 37) (right : j < 37)
    (apart : i ≠ j) :
    p.physical (source initial + BitVec.ofNat 64 i) ≠ p.physical (source initial + BitVec.ofNat 64 j) := by
  have span := regionSpan (temporary_valid entry) (offset := 0) (width := 37) (Nat.le_refl 37)
  have byteAt (n : Nat) (fit : n < 37) : (temporary initial).Contains (source initial + BitVec.ofNat 64 n) := by
    simpa only [temporary, show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero] using span n fit
  intro aliases
  have virt := entry.platform.ownedDistinct _ _ ⟨temporary initial, by simp [owned], byteAt _ left⟩
    ⟨temporary initial, by simp [owned], byteAt _ right⟩ aliases
  exact apart (index_eq (by omega) (by omega) virt)

theorem temp_append {p : Placement} {initial s t : Machine} {base : Address} {offset : Nat}
    (entry : Entry p initial base) (prefixBytes suffix : List (BitVec 8))
    (agrees : TempAgrees p initial s offset prefixBytes) (room : offset + prefixBytes.length + suffix.length ≤ 37)
    (memory : t.mem = (outputMemory (storeLayout p) s
      (source initial + BitVec.ofNat 64 (offset + prefixBytes.length)) suffix).mem) :
    TempAgrees p initial t offset (prefixBytes ++ suffix) := by
  intro i
  let ix := i.val
  have bounds : ix < prefixBytes.length + suffix.length := by simpa only [List.length_append] using i.isLt
  let addr := source initial + BitVec.ofNat 64 (offset + prefixBytes.length)
  have selected (idx : Nat) : addr + BitVec.ofNat 64 idx =
      source initial + BitVec.ofNat 64 (offset + prefixBytes.length + idx) := by
    unfold addr
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  by_cases old : ix < prefixBytes.length
  · have already := agrees ⟨ix, old⟩
    have own : offset + ix < 37 := by omega
    have outside (j : Nat) (fits : j < suffix.length) :
        (p.physical (source initial + BitVec.ofNat 64 (offset + ix))).toNat ≠
          ((storeLayout p).physical (addr + BitVec.ofNat 64 j)).toNat := by
      rw [selected]
      intro eq
      exact temp_unaliased entry own (by omega) (by omega) (BitVec.eq_of_toNat_eq eq)
    have stable := outputMemory_frame (storeLayout p) s addr suffix _ outside
    change ((t.mem[(p.physical (source initial + BitVec.ofNat 64 (offset + ix))).toNat]?).getD 0) = _
    rw [memory, stable, List.getElem_append_left old]
    exact already
  · have ni : ix - prefixBytes.length < suffix.length := by omega
    have indexAt : addr + BitVec.ofNat 64 (ix - prefixBytes.length) =
        source initial + BitVec.ofNat 64 (offset + ix) := by
      rw [selected, show offset + prefixBytes.length + (ix - prefixBytes.length) = offset + ix by omega]
    have distinct (j k : Nat) (hj : j < suffix.length) (hk : k < suffix.length) (ne : j ≠ k) :
        (storeLayout p).physical (addr + BitVec.ofNat 64 j) ≠
          (storeLayout p).physical (addr + BitVec.ofNat 64 k) := by
      rw [selected, selected]
      exact temp_unaliased entry (by omega) (by omega) (by omega)
    have byte := outputMemory_get (storeLayout p) s addr suffix (ix - prefixBytes.length) ni distinct
    rw [indexAt] at byte
    change (outputMemory (storeLayout p) s (source initial + BitVec.ofNat 64 (offset + prefixBytes.length)) suffix).mem[(p.physical (source initial + BitVec.ofNat 64 (offset + ix))).toNat]? = some suffix[ix - prefixBytes.length] at byte
    change ((t.mem[(p.physical (source initial + BitVec.ofNat 64 (offset + ix))).toNat]?).getD 0) = _
    rw [memory, byte, Option.getD_some, List.getElem_append_right (by omega)]

private theorem input_at (p : Placement) (s : Machine) (n : Nat) (a : Address) (i : Nat) (fit : i < n) :
    (Copy.RISCV64.inputBytes (MsgFinish.RISCV64.layout p) s n a)[i]'(
      by simpa only [Copy.RISCV64.inputBytes_length] using fit) =
    (view p s).byteAt (a + BitVec.ofNat 64 i) := by
  induction n generalizing a i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      change (view p s).byteAt a = (view p s).byteAt (a + 0#64)
      rw [BitVec.add_zero]
    | succ i =>
      have exactBit := ih (a + 1#64) i (by omega)
      simp only [Copy.RISCV64.inputBytes, List.getElem_cons_succ]
      rw [exactBit, BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl,
        ← BitVec.ofNat_add, Nat.add_comm 1 i]

theorem temp_input {p : Placement} {initial t : Machine} {bytes : List (BitVec 8)}
    (agrees : TempAgrees p initial t 0 bytes) :
    Copy.RISCV64.inputBytes (MsgFinish.RISCV64.layout p) t bytes.length (source initial) = bytes := by
  apply List.ext_getElem
  · exact Copy.RISCV64.inputBytes_length _ _ _ _
  · intro n _ fit
    rw [input_at _ _ _ _ _ fit]
    simpa only [Nat.zero_add] using agrees ⟨n, fit⟩

theorem TempAgrees.concat {p : Placement} {s t : Machine} {offset : Nat}
    {head tail : List (BitVec 8)} (before : TempAgrees p s t offset head)
    (after : TempAgrees p s t (offset + head.length) tail) :
    TempAgrees p s t offset (head ++ tail) := by
  intro i
  by_cases earlier : i.val < head.length
  · rw [List.getElem_append_left earlier]
    exact before ⟨i.val, earlier⟩
  · have split : offset + head.length + (i.val - head.length) = offset + i.val := by omega
    have fit : i.val - head.length < tail.length := by
      have len : i.val < head.length + tail.length := by simpa only [List.length_append] using i.isLt
      omega
    have next := after ⟨i.val - head.length, fit⟩
    change (view p t).byteAt (source s + BitVec.ofNat 64 (offset + head.length + (i.val - head.length))) =
      tail[i.val - head.length] at next
    rw [split] at next
    rw [List.getElem_append_right (by omega)]
    exact next

theorem TempAgrees.memory {p : Placement} {s a b : Machine} {offset : Nat} {bytes : List (BitVec 8)}
    (agrees : TempAgrees p s a offset bytes) (same : b.mem = a.mem) : TempAgrees p s b offset bytes := by
  intro i
  change (b.mem[(p.physical _).toNat]?).getD 0 = _
  rw [same]
  exact agrees i

end Discv5.RequestMessage.RISCV64
