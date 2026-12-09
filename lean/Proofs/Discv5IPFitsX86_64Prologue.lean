import Proofs.Discv5IPFitsX86_64
import Proofs.Discv5BucketX86_64Prologue

namespace Discv5.IPFits.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillRegister spillAddress spills spill_one_less push_effect
  writeN_outside offset_in immediate_sub)

set_option maxRecDepth 5000
set_option maxHeartbeats 800000

def afterPush (s : Cpu) (n : Nat) : Cpu :=
  { s with
    regs := {s.regs with rsp := spillAddress s n}
    mem := spills s n
    rip := s.rip + BitVec.ofNat 64 offsets[n]! }

theorem frame_valid {g : Grants} {s : Cpu} (entry : Entry g s) : (stack s).Valid := by
  change (s.regs.rsp - 96#64).toNat + 96 ≤ 2^64
  rw [BitVec.toNat_sub_of_le entry.stackLower]
  change s.regs.rsp.toNat - 96 + 96 ≤ 2^64
  have := s.regs.rsp.isLt
  omega

theorem spill_slot {g : Grants} {s : Cpu} (entry : Entry g s) {n j : Nat}
    (positive : 0 < n) (fits : n ≤ 12) (byte : j < 8) :
    (stack s).Contains (spillAddress s n + BitVec.ofNat 64 j) := by
  have bound := s.regs.rsp.isLt
  have lower := entry.stackLower
  have width : (BitVec.ofNat 64 (8 * n)).toNat = 8 * n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have ptrNat : (spillAddress s n).toNat = s.regs.rsp.toNat - 8 * n := by
    rw [spillAddress, BitVec.toNat_sub_of_le (by
      change (BitVec.ofNat 64 (8 * n)).toNat ≤ s.regs.rsp.toNat
      rw [width]
      omega), width]
  have baseNat : (stack s).base.toNat = s.regs.rsp.toNat - 96 :=
    BitVec.toNat_sub_of_le entry.stackLower
  change (stack s).base.toNat ≤ (spillAddress s n + BitVec.ofNat 64 j).toNat ∧
    (spillAddress s n + BitVec.ofNat 64 j).toNat < (stack s).base.toNat + 96
  rw [baseNat, BitVec.toNat_add, ptrNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show j < 2^64 by omega), Nat.mod_eq_of_lt (by omega)]
  omega

theorem spills_frame {g : Grants} {s : Cpu} (entry : Entry g s) (n : Nat) (fits : n ≤ 6)
    {a : Val} (outside : ¬(stack s).Contains a) : (spills s n).read a = s.mem.read a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold spills Mem.writeSize
    rw [writeN_outside, ih (by omega)]
    intro j hj eq
    exact outside (eq ▸ spill_slot entry (n := n + 1) (by omega) (by omega) hj)

theorem caller_image_spilled {g : Grants} {s : Cpu} (entry : Entry g s) (n : Nat) (fits : n ≤ 6) :
    ImageLoaded s.rip (spills s n) := by
  have loaded := entry.callerImage
  unfold ImageLoaded at loaded ⊢
  rw [← loaded]
  unfold codeBytes
  apply List.map_congr_left
  intro i scanned
  rw [spills_frame entry n fits]
  exact entry.distinctStack _ (by simp [codeLoans]) _
    (offset_in entry.codeValid (List.mem_range.mp scanned))

theorem caller_site_inside {g : Grants} {s : Cpu} (entry : Entry g s) (i : Site) :
    (callerCode s).Contains (sitePC s.rip i) := by
  have inside : ∀ j : Site, offsets[j.val]! < Image.x86_64.length := by decide +kernel
  exact offset_in entry.codeValid (inside i)

theorem retire_caller {g : Grants} {s current next : Cpu} (entry : Entry g s) (i : Site)
    (loaded : ImageLoaded s.rip current.mem) (live : current.ms = none)
    (here : current.rip = sitePC s.rip i) (effect : step (instructionAt i) current = next) :
    Replay s.rip (returnPC s) current [observe current (instructionAt i)] next := by
  have before : current.rip ≠ returnPC s := by
    intro reached
    exact entry.returnOutside _ (by simp [codeLoans]) (reached ▸ here.symm ▸ caller_site_inside entry i)
  rw [← effect]
  exact .next live before (fetch_caller i loaded here) (.done _)

def pushEvent (s : Cpu) (n : Nat) : Access :=
  ⟨s.rip + BitVec.ofNat 64 offsets[n]!, if n < 2 then 1 else 2, none, some (spillAddress s (n + 1), 8)⟩

def pushTrace (s : Cpu) : Nat → List Access
  | 0 => []
  | n + 1 => pushTrace s n ++ [pushEvent s n]

private theorem push_encoding (n : Nat) (fits : n < 6) :
    instructions[n]! = ⟨.push .q (.reg (spillRegister n)), if n < 2 then 1 else 2⟩ ∧
    offsets[n]! + (if n < 2 then 1 else 2) = offsets[n + 1]! := by
  have positions : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
  rcases positions with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem push_retirement {g : Grants} {s : Cpu} (entry : Entry g s) (n : Nat) (fits : n < 6) :
    Replay s.rip (returnPC s) (afterPush s n) [pushEvent s n] (afterPush s (n + 1)) := by
  let i : Site := ⟨n, by omega⟩
  have live : (afterPush s n).ms = none := entry.running
  obtain ⟨instruction, offset⟩ := push_encoding n fits
  have readReg : (afterPush s n).regs.get (spillRegister n) = s.regs.get (spillRegister n) := by
    have positions : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
    rcases positions with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have effect : step (instructionAt i) (afterPush s n) = afterPush s (n + 1) := by
    change step instructions[n]! _ = _
    rw [instruction, push_effect _ _ _ live, readReg]
    have nextPC : (afterPush s n).rip + BitVec.ofNat 64 (if n < 2 then 1 else 2) =
        (afterPush s (n + 1)).rip := by
      change s.rip + BitVec.ofNat 64 offsets[n]! + BitVec.ofNat 64 (if n < 2 then 1 else 2) =
        s.rip + BitVec.ofNat 64 offsets[n + 1]!
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, offset]
    rw [nextPC]
    change { (afterPush s n) with
      regs := { (afterPush s n).regs with rsp := spillAddress s n - 8#64 },
      mem := (spills s n).writeSize .q (spillAddress s n - 8#64) (s.regs.get (spillRegister n)),
      rip := (afterPush s (n + 1)).rip } = _
    rw [spill_one_less]
    rfl
  have native := retire_caller entry i (caller_image_spilled entry n (by omega)) live rfl effect
  change Replay s.rip (returnPC s) (afterPush s n) [observe (afterPush s n) instructions[n]!]
    (afterPush s (n + 1)) at native
  rw [instruction] at native
  change Replay s.rip (returnPC s) (afterPush s n)
    [⟨(afterPush s n).rip, if n < 2 then 1 else 2, none, some (spillAddress s n - 8#64, 8)⟩]
    (afterPush s (n + 1)) at native
  rwa [spill_one_less] at native

theorem pushes {g : Grants} {s : Cpu} (entry : Entry g s) (n : Nat) (fit : n ≤ 6) :
    Replay s.rip (returnPC s) s (pushTrace s n) (afterPush s n) := by
  induction n with
  | zero =>
    have same : afterPush s 0 = s := by
      simp only [afterPush, spillAddress, Nat.mul_zero, BitVec.sub_zero, spills]
      change {s with regs := s.regs, rip := s.rip + 0#64} = s
      simp only [BitVec.add_zero]
    rw [same]
    exact .done _
  | succ n ih => exact (ih (by omega)).append (push_retirement entry n (by omega))

def afterStack (s : Cpu) : Cpu :=
  let pushed := afterPush s 6
  (((pushed.setFlags (Flags.sub .q pushed.regs.rsp 40 pushed.flags)).setReg .q .rsp
    (pushed.regs.rsp - 40#64)).setRip (sitePC s.rip 7))

theorem allocate {g : Grants} {s : Cpu} (entry : Entry g s) :
    Replay s.rip (returnPC s) s (pushTrace s 6 ++ [⟨sitePC s.rip 6, 4, none, none⟩]) (afterStack s) := by
  have live : (afterPush s 6).ms = none := entry.running
  have effect : step (instructionAt 6) (afterPush s 6) = afterStack s := by
    rw [show instructionAt 6 = ⟨.bin .sub .q (.reg .rsp) (.imm 40), 4⟩ from rfl,
      immediate_sub _ _ _ _ live]
    unfold afterStack
    congr 1
    change s.rip + 10#64 + 4#64 = s.rip + 14#64
    rw [BitVec.add_assoc]
    rfl
  exact (pushes entry 6 (by decide)).append
    (retire_caller entry 6 (caller_image_spilled entry 6 (by decide)) live rfl effect)

theorem allocated_frame (s : Cpu) : (afterStack s).regs.rsp = s.regs.rsp - 88#64 := by
  change s.regs.rsp - 48#64 - 40#64 = _
  rw [BitVec.sub_sub]
  rfl

end Discv5.IPFits.X86_64
