import Proofs.Discv5EntrySetRISCV64CopyGranted
import Proofs.Discv5CopyRISCV64Contract

namespace Discv5.EntrySet.RISCV64
open LeanRV64D Sail.ConcurrencyInterfaceV1 Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view)
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000

private theorem entry_copy_canonical_trace {layout : Discv5.Copy.RISCV64.Placement} {base : Address} {s t : Machine}
    {events : List Discv5.Copy.RISCV64.Access} (entry : Discv5.Copy.RISCV64.Entry layout base s)
    (called : Discv5.Copy.RISCV64.Call base s t events) :
    events = Discv5.Copy.RISCV64.publicTrace base (Discv5.Copy.RISCV64.output s).size
      (Discv5.Copy.RISCV64.pointer s) (Discv5.Copy.RISCV64.sourcePointer s) := by
  have index {r : Region} (valid : r.Valid) {i : Nat} (fit : i < r.size) :
      r.Contains (r.base + BitVec.ofNat 64 i) := by
    have bounds : r.base.toNat + r.size ≤ 2^64 := valid
    unfold Region.Contains
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2^64 by omega),
      Nat.mod_eq_of_lt (show r.base.toNat + i < 2^64 by omega)]
    omega
  have countKnown : s.regs.get? .x12 = some (BitVec.ofNat 64 (Discv5.Copy.RISCV64.output s).size) := by
    rw [Discv5.Copy.RISCV64.output, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact entry.lengthRegister
  obtain ⟨replay, _, returned, _⟩ := Discv5.Copy.RISCV64.loop_fetched entry.ram
    (Discv5.Copy.RISCV64.Kept.refl s) (RAMFrame.refl _ _) entry.loaded entry.codeAligned entry.imageFit
    entry.atEntry entry.outputRegister entry.sourceRegister entry.linkRegister entry.linkAligned
    (Discv5.Copy.RISCV64.output s).size (Discv5.Copy.RISCV64.count s).isLt countKnown
    (fun _ => index entry.outputFit) (fun _ => index entry.inputFit)
  have first : ∀ event ∈ Discv5.Copy.RISCV64.publicTrace base (Discv5.Copy.RISCV64.output s).size
      (Discv5.Copy.RISCV64.pointer s) (Discv5.Copy.RISCV64.sourcePointer s), event.pc ≠ Discv5.Copy.RISCV64.link s := by
    intro event seen equal
    obtain ⟨i, fits, atPC⟩ := Discv5.Copy.RISCV64.trace_pcs seen
    apply entry.returnOutside
    rw [← equal, atPC]
    exact index entry.imageFit fits
  exact (Discv5.Copy.RISCV64.retires_first_unique called.retires replay.forget called.returns
    returned called.first first).2



private theorem public_inputBytes_byte {p : Placement} {s : Machine} {a : Address} {n j : Nat} (h : j < n) :
    (Discv5.Copy.RISCV64.inputBytes (copyPlacement p) s n a)[j]? = some ((view p s).byteAt (a + BitVec.ofNat 64 j)) := by
  induction n generalizing a j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero => simp [Discv5.Copy.RISCV64.inputBytes]; rfl
    | succ j =>
      rw [Discv5.Copy.RISCV64.inputBytes, List.getElem?_cons_succ, ih (by omega)]
      rw [show a + 1#64 + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (1+j) from address_offset a 1 j,
        Nat.add_comm 1 j]


theorem run_copy_public {p : Placement} {s before : Machine} {base src dst : Address} {offset n : Nat}
    (entry : Entry p s base) (checked : Equal Discv5.Copy.RISCV64.requirements) (frame : Frame p s before)
    (linked : offset ∈ callOffsets)
    (away : copyPC base ≠ link s)
    (returnExec : p.executable (resumePC base offset))
    (returnOutside : ¬(copyCode base).Contains (resumePC base offset))
    (alignedCopy : (copyPC base).toNat % 4 = 0)
    (alignedReturn : (resumePC base offset).toNat % 2 = 0)
    (atPC : before.regs.get? .PC = some (copyPC base))
    (toReg : before.regs.get? .x10 = some dst) (fromReg : before.regs.get? .x11 = some src)
    (lengthReg : before.regs.get? .x12 = some (BitVec.ofNat 64 n))
    (returnReg : before.regs.get? .x1 = some (resumePC base offset))
    (stackReg : before.regs.get? .x2 = some (stack s).base)
    (width : n < 2^64) (srcFit : (⟨src, n⟩ : Region).Valid) (dstFit : (⟨dst, n⟩ : Region).Valid)
    (disjoint : (⟨src, n⟩ : Region).Disjoint ⟨dst, n⟩)
    (reads : ∀ a, (⟨src, n⟩ : Region).Contains a → Readable s a)
    (writes : ∀ a, (⟨dst, n⟩ : Region).Contains a → Writable s a) :
    ∃ trace after, Replay base (link s) before trace after ∧
      after.regs.get? .PC = some (resumePC base offset) ∧ CopyEffect p s before after src dst n ∧ trace.length = 7 * n + 2 ∧ trace = (Discv5.Copy.RISCV64.publicTrace (copyPC base) n dst src).map copyAccess := by
  have alignment : (stack s).base.toNat % 16 = 0 := by
    rw [stack_nat entry]
    have low := entry.stackBelow
    have aligned := entry.stackAligned
    omega
  have child := copy_entry entry frame atPC toReg fromReg lengthReg returnReg returnExec returnOutside
    alignedCopy alignedReturn ⟨_, stackReg, alignment⟩ width srcFit dstFit disjoint reads writes
  obtain ⟨after, trace, run, call, done, childLength⟩ :=
    checked_copy_call checked child linked away returnReg
  have result := checked.reference (copyPlacement p) (copyPC base) before after trace child call
  have abi := checked.abi (copyPlacement p) (copyPC base) before after trace child call
  have safety := checked.memorySafety (copyPlacement p) (copyPC base) before after trace child call
  have copied := result.1
  have kept := abi.1
  have sp := abi.2.1
  have outside := safety.2.2.2.1
  have metadata := safety.2.2.2.2
  have pointer : Discv5.Copy.RISCV64.pointer before = dst := by simp [Discv5.Copy.RISCV64.pointer, toReg]
  have source : Discv5.Copy.RISCV64.sourcePointer before = src := by simp [Discv5.Copy.RISCV64.sourcePointer, fromReg]
  have size : (Discv5.Copy.RISCV64.count before).toNat = n := by
    simp [Discv5.Copy.RISCV64.count, lengthReg, BitVec.toNat_ofNat, Nat.mod_eq_of_lt width]
  have outputSize : (Discv5.Copy.RISCV64.output before).size = n := size
  have inputSize : (Discv5.Copy.RISCV64.input before).size = n := size
  have exactBytes : Discv5.Copy.RISCV64.inputBytes (copyPlacement p) after n dst =
      Discv5.Copy.RISCV64.inputBytes (copyPlacement p) before n src := by
    unfold Discv5.Copy.RISCV64.disclosed at copied
    rwa [pointer, source, outputSize, inputSize] at copied
  have inTable : ∀ j < (Discv5.Copy.RISCV64.output before).size,
      Writable s (Discv5.Copy.RISCV64.pointer before + BitVec.ofNat 64 j) := by
    rw [pointer, outputSize]
    exact fun j fit => writes _ (offset_in_region dstFit fit)
  refine ⟨trace.map copyAccess, after, run, done, ⟨frame.copy (.copy child call) kept metadata inTable outside, sp, kept.protectedRegisters, ?_, ?_⟩, by simpa [outputSize] using childLength,?_⟩
  · intro j fit
    have same := congrArg (fun bytes : List (BitVec 8) => bytes[j]?) exactBytes
    dsimp only at same
    rw [public_inputBytes_byte fit, public_inputBytes_byte fit] at same
    exact Option.some.inj same
  · intro a external legal
    apply outside
    rintro ⟨j, fits, alias⟩
    rw [outputSize] at fits
    rw [pointer] at alias
    have covered : (⟨dst, n⟩ : Region).Contains (dst + BitVec.ofNat 64 j) := offset_in_region dstFit fits
    have apart : dst + BitVec.ofNat 64 j ≠ a := by
      intro same
      exact external (same ▸ covered)
    exact entry.platform.backingSeparate _ _ apart (writes _ covered) legal
      (BitVec.eq_of_toNat_eq alias.symm)

  · have shape := entry_copy_canonical_trace child call
    rw [shape,outputSize,pointer,source]

end Discv5.EntrySet.RISCV64
