import ImportedProofs.Discv5HashX86_64.Memory

namespace Discv5.Hash.X86_64

open X86
open Discv5.Copy.X86_64 (readBytes writeBytes readBytes_length writeBytes_frame)

private theorem next_address (base : Val) (i : Nat) :
    base + 1#64 + BitVec.ofNat 64 i = base + BitVec.ofNat 64 (i + 1) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add, BitVec.add_comm 1#64]

private theorem offset_unique (base : Val) (i j : Nat) (hi : i < 2^64) (hj : j < 2^64)
    (same : base + BitVec.ofNat 64 i = base + BitVec.ofNat 64 j) : i = j := by
  have := congrArg (fun p : Val => (p - base).toNat) same
  simpa only [Crypto.ARM64.Imported.address_delta, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using this

theorem readBytes_at (m : Mem) (src : Val) (n i : Nat) (inside : i < n) :
    (readBytes m src n)[i]'(by rwa [readBytes_length]) = m.read (src + BitVec.ofNat 64 i) := by
  induction n generalizing src i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [readBytes]
    | succ i =>
      rw [← next_address]
      exact ih (src + 1#64) i (by omega)

theorem writeBytes_at (m : Mem) (dst : Val) (bytes : List (BitVec 8))
    (size : bytes.length < 2^64) (i : Nat) (inside : i < bytes.length) :
    (writeBytes m dst bytes).read (dst + BitVec.ofNat 64 i) = bytes[i] := by
  induction bytes generalizing m dst i with
  | nil => simp at inside
  | cons byte rest ih =>
    have restSize : rest.length < 2^64 := by simp only [List.length_cons] at size; omega
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, BitVec.add_zero]
      change (writeBytes (m.write dst byte) (dst + 1#64) rest).read dst = byte
      rw [writeBytes_frame]
      · exact Mem.read_write_same _ _ _
      · intro j within collision
        rw [next_address] at collision
        have equal := offset_unique dst 0 (j+1) (by decide)
          (by simp only [List.length_cons] at size; omega) (by simpa using collision)
        omega
    | succ i =>
      rw [← next_address, List.getElem_cons_succ]
      exact ih (m.write dst byte) (dst + 1#64) restSize i (by simpa using inside)

def copiedMemory (s : Cpu) (n : Nat) : Mem :=
  let m := (setup s).mem
  writeBytes m (localBase s + 24#64) (readBytes m (s.regs.get .rdi) n)

theorem copied_payload (s : Cpu) (live : s.ms = none) (n : Nat) (bound : n ≤ 304)
    (outside : ∀ i < n, 392 ≤ (s.regs.get .rdi + BitVec.ofNat 64 i - localBase s).toNat)
    (i : Nat) (hi : i < n) :
    (copiedMemory s n).read (localBase s + BitVec.ofNat 64 (24+i)) =
      s.mem.read (s.regs.get .rdi + BitVec.ofNat 64 i) := by
  unfold copiedMemory
  rw [BitVec.ofNat_add, ← BitVec.add_assoc]
  rw [writeBytes_at _ _ _ (by rw [readBytes_length]; omega) i (by rwa [readBytes_length]),
      readBytes_at _ _ n i hi, setup_outside s live _ (outside i hi)]

theorem payload_preserves_stack (s : Cpu) (n : Nat) (bound : n ≤ 304) (off : Nat)
    (bounded : off < 392) (nonpayload : off < 24 ∨ 328 ≤ off) :
    (copiedMemory s n).read (localBase s + BitVec.ofNat 64 off) =
      (setup s).mem.read (localBase s + BitVec.ofNat 64 off) := by
  unfold copiedMemory
  apply writeBytes_frame
  intro i valid collision
  rw [readBytes_length] at valid
  rw [BitVec.add_assoc, show 24#64 = BitVec.ofNat 64 24 from rfl, ← BitVec.ofNat_add] at collision
  have clash := offset_unique (localBase s) off (24+i) (by omega) (by omega) collision
  omega

end Discv5.Hash.X86_64
