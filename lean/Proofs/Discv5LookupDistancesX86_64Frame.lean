import Proofs.Discv5LookupDistancesX86_64
import Proofs.Discv5BucketX86_64Invoke

namespace Discv5.LookupDistances.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillRegister spillAddress spills afterPush spill_one_less prologueEvent prologueTrace
  push_effect immediate_sub offset_in writeN_outside)

theorem slot_contains {a : Authority} {s : Cpu} (entry : Entry a s) {n j : Nat}
    (positive : 0 < n) (fit : n ≤ 8) (byte : j < 8) :
    (stack s).Contains (spillAddress s n + BitVec.ofNat 64 j) := by
  have bound := s.regs.rsp.isLt
  have enough := entry.stackLower
  have ptrNat : (spillAddress s n).toNat = s.regs.rsp.toNat - 8 * n := by
    have v : (BitVec.ofNat 64 (8 * n)).toNat = 8 * n := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [spillAddress, BitVec.toNat_sub_of_le (by change (BitVec.ofNat 64 (8 * n)).toNat ≤ s.regs.rsp.toNat; rw [v]; omega), v]
  have baseNat : (stack s).base.toNat = s.regs.rsp.toNat - 64 := BitVec.toNat_sub_of_le enough
  change (stack s).base.toNat ≤ (spillAddress s n + BitVec.ofNat 64 j).toNat ∧
    (spillAddress s n + BitVec.ofNat 64 j).toNat < (stack s).base.toNat + 64
  rw [baseNat, BitVec.toNat_add, ptrNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)]
  omega

theorem spill_untouched {a : Authority} {s : Cpu} (entry : Entry a s) (n : Nat) (fit : n ≤ 6)
    {p : Address} (outside : ¬(stack s).Contains p) : (spills s n).read p = s.mem.read p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold spills Mem.writeSize
    rw [writeN_outside, ih (by omega)]
    intro j hj equal
    exact outside (equal ▸ slot_contains entry (by omega : 0 < n + 1) (by omega : n + 1 ≤ 8) hj)

theorem caller_image_after {a : Authority} {s : Cpu} {m : Mem} (entry : Entry a s)
    (outside : ∀ p, ¬(stack s).Contains p → m.read p = s.mem.read p) : ImageLoaded s.rip m := by
  change memoryImage s.rip m = image
  have loaded := entry.callerImage
  change memoryImage s.rip s.mem = image at loaded
  rw [← loaded]
  unfold memoryImage
  apply List.map_congr_left
  intro i inRange
  rw [outside]
  intro inStack
  exact (entry.stackSeparate _ inStack).1 (offset_in entry.callerCodeValid (List.mem_range.mp inRange))

set_option maxRecDepth 5000 in
theorem retire_at {a : Authority} {s u v : Cpu} (entry : Entry a s) (i : Fin 44)
    (loaded : ImageLoaded s.rip u.mem) (running : u.ms = none)
    (here : u.rip = s.rip + BitVec.ofNat 64 offsets[i.val]!)
    (stepEq : step instructions[i.val]! u = v) :
    Replay s.rip (continuation s) u [observe u instructions[i.val]!] v := by
  have fit : ∀ i : Fin 44, offsets[i.val]! < image.length := by decide +kernel
  have inside : u.rip ≠ continuation s := by
    intro equal
    have member := offset_in entry.callerCodeValid (fit i)
    exact entry.returnSeparate.1 (equal ▸ here ▸ member)
  rw [← stepEq]
  exact .next running inside (fetch_at loaded i here) (.done _)

theorem push_instruction (n : Nat) (fit : n < 6) :
    instructions[n]! = ⟨.push .q (.reg (spillRegister n)), if n < 2 then 1 else 2⟩ ∧
    Discv5.Bucket.X86_64.offsets[n]! + (if n < 2 then 1 else 2) = Discv5.Bucket.X86_64.offsets[n + 1]! ∧
    Discv5.Bucket.X86_64.offsets[n]! = offsets[n]! := by
  have index : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
  rcases index with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 5000 in
theorem push_step {a : Authority} {s : Cpu} (entry : Entry a s) (n : Nat) (fit : n < 6) :
    Replay s.rip (continuation s) (afterPush s n) [prologueEvent s n] (afterPush s (n + 1)) := by
  let i : Fin 44 := ⟨n, by omega⟩
  have running : (afterPush s n).ms = none := entry.running
  obtain ⟨instruction, offset, codeOffset⟩ := push_instruction n fit
  have readReg : (afterPush s n).regs.get (spillRegister n) = s.regs.get (spillRegister n) := by
    have index : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
    rcases index with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have executed : step instructions[i.val]! (afterPush s n) = afterPush s (n + 1) := by
    change step instructions[n]! _ = _
    rw [instruction, push_effect _ _ _ running, readReg]
    have nextPc : (afterPush s n).rip + BitVec.ofNat 64 (if n < 2 then 1 else 2) = (afterPush s (n + 1)).rip := by
      change s.rip + BitVec.ofNat 64 Discv5.Bucket.X86_64.offsets[n]! + BitVec.ofNat 64 (if n < 2 then 1 else 2) =
        s.rip + BitVec.ofNat 64 Discv5.Bucket.X86_64.offsets[n + 1]!
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, offset]
    rw [nextPc]
    change { (afterPush s n) with
      regs := { (afterPush s n).regs with rsp := spillAddress s n - 8#64 },
      mem := (spills s n).writeSize .q (spillAddress s n - 8#64) (s.regs.get (spillRegister n)),
      rip := (afterPush s (n + 1)).rip } = _
    rw [spill_one_less]
    rfl
  have loaded : ImageLoaded s.rip (afterPush s n).mem := caller_image_after entry
    (m := spills s n) (fun _ => spill_untouched entry n (by omega))
  have here : (afterPush s n).rip = s.rip + BitVec.ofNat 64 offsets[i.val]! := by
    change s.rip + BitVec.ofNat 64 Discv5.Bucket.X86_64.offsets[n]! = s.rip + BitVec.ofNat 64 offsets[n]!
    rw [codeOffset]
  have one := retire_at entry i loaded running here executed
  change Replay s.rip (continuation s) (afterPush s n) [observe (afterPush s n) instructions[n]!]
    (afterPush s (n + 1)) at one
  rw [instruction] at one
  change Replay s.rip (continuation s) (afterPush s n) [⟨(afterPush s n).rip, none, some (spillAddress s n - 8#64, 8)⟩]
    (afterPush s (n + 1)) at one
  rwa [spill_one_less] at one

theorem pushes {a : Authority} {s : Cpu} (entry : Entry a s) (n : Nat) (fit : n ≤ 6) :
    Replay s.rip (continuation s) s (prologueTrace s n) (afterPush s n) := by
  induction n with
  | zero =>
    have same : afterPush s 0 = s := by
      simp only [afterPush, spillAddress, Nat.mul_zero, BitVec.sub_zero, spills]
      change {s with regs := s.regs, rip := s.rip + 0#64} = s
      simp only [BitVec.add_zero]
    rw [same]
    exact .done _
  | succ n prev => exact (prev (by omega)).append (push_step entry n (by omega))

end Discv5.LookupDistances.X86_64
