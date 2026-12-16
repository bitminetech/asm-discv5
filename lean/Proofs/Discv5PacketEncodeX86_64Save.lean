import Proofs.Discv5PacketEncodeX86_64Record
import Proofs.Discv5NodeAddX86_64Prologue

set_option maxRecDepth 14000
set_option maxHeartbeats 2000000

namespace Discv5.PacketEncode.X86_64

open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (spillRegister spillAddress spills spill_one_less)
open Discv5.Bucket.X86_64 (push_effect writeN_outside offset_in)

def stack (s : Cpu) : Region := ⟨s.regs.rsp - 2424#64,2424⟩

structure SaveEntry (targets : Children) (calls : CallWords) (s : Cpu) : Prop where
  running : s.ms = none
  relocations : Relocations s.rip targets calls
  ownImage : ImageLoaded s.rip calls s.mem
  codeValid : (⟨s.rip,extent⟩ : Region).Valid
  stackLower : 2424 ≤ s.regs.rsp.toNat
  stackSeparate : (stack s).Disjoint ⟨s.rip,extent⟩

variable {targets : Children} {calls : CallWords}

theorem Path.append {base : Val} {s u t : Cpu} {head tail : List (Cpu × Instr)}
    (first : Path base s head u) (second : Path base u tail t) :
    Path base s (head ++ tail) t := by
  induction first with
  | done => exact second
  | more i live fetched _ ih => exact .more i live fetched (ih second)

def afterPush (s : Cpu) (n : Nat) : Cpu :=
  { s with
    regs := {s.regs with rsp := spillAddress s n}
    mem := spills s n
    rip := s.rip + BitVec.ofNat 64 offsets[n]! }

theorem slot_inside {s : Cpu} (entry : SaveEntry targets calls s) {n j : Nat}
    (positive : 0 < n) (fit : n ≤ 7) (byte : j < 8) :
    (stack s).Contains (spillAddress s n + BitVec.ofNat 64 j) := by
  have bound := s.regs.rsp.isLt
  have enough := entry.stackLower
  have ptrNat : (spillAddress s n).toNat = s.regs.rsp.toNat - 8 * n := by
    have v : (BitVec.ofNat 64 (8 * n)).toNat = 8 * n := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [spillAddress, BitVec.toNat_sub_of_le (by change (BitVec.ofNat 64 (8 * n)).toNat ≤ s.regs.rsp.toNat; rw [v]; omega), v]
  have baseNat : (stack s).base.toNat = s.regs.rsp.toNat - 2424 := by
    exact BitVec.toNat_sub_of_le enough
  change (stack s).base.toNat ≤ (spillAddress s n + BitVec.ofNat 64 j).toNat ∧
    (spillAddress s n + BitVec.ofNat 64 j).toNat < (stack s).base.toNat + 2424
  rw [baseNat, BitVec.toNat_add, ptrNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)]
  omega

theorem spills_outside {s : Cpu} (entry : SaveEntry targets calls s) (n : Nat) (fit : n ≤ 6)
    {p : Address} (outside : ¬(stack s).Contains p) : (spills s n).read p = s.mem.read p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold spills Mem.writeSize
    rw [writeN_outside, ih (by omega)]
    intro j hj equal
    exact outside (equal ▸ slot_inside entry (by omega : 0 < n + 1) (by omega : n + 1 ≤ 7) hj)

theorem afterPush_image {s : Cpu} (entry : SaveEntry targets calls s) (n : Nat) (fit : n ≤ 6) :
    ImageLoaded s.rip calls (afterPush s n).mem := by
  change memoryImage s.rip (spills s n) = image calls
  have loaded := entry.ownImage
  change memoryImage s.rip s.mem = image calls at loaded
  rw [← loaded]
  unfold memoryImage
  apply List.map_congr_left
  intro i inRange
  rw [spills_outside entry n fit]
  intro inStack
  exact entry.stackSeparate _ inStack (offset_in entry.codeValid (List.mem_range.mp inRange))

def prologueEvent (s : Cpu) (n : Nat) : Cpu × Instr :=
  (afterPush s n, ⟨.push .q (.reg (spillRegister n)), if n < 2 then 1 else 2⟩)

def prologueTrace (s : Cpu) : Nat → List (Cpu × Instr)
  | 0 => []
  | n + 1 => prologueTrace s n ++ [prologueEvent s n]

private theorem prologue_inst (base : Val) (targets : Children) (n : Nat) (fit : n < 6) :
    (instructions base targets)[n]! = ⟨.push .q (.reg (spillRegister n)), if n < 2 then 1 else 2⟩ ∧
    offsets[n]! + (if n < 2 then 1 else 2) = offsets[n + 1]! := by
  have isOne : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
  rcases isOne with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl,rfl⟩

theorem push_step {s : Cpu} (entry : SaveEntry targets calls s) (n : Nat) (fit : n < 6) :
    Path s.rip (afterPush s n) [prologueEvent s n] (afterPush s (n + 1)) := by
  let i : Site := ⟨n, by omega⟩
  have live : (afterPush s n).ms = none := entry.running
  obtain ⟨instruction, offset⟩ := prologue_inst s.rip targets n fit
  have readReg : (afterPush s n).regs.get (spillRegister n) = s.regs.get (spillRegister n) := by
    have isOne : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
    rcases isOne with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have executed : step (instructions s.rip targets)[i.val]! (afterPush s n) = afterPush s (n + 1) := by
    change step (instructions s.rip targets)[n]! _ = _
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
  have currentPC : (afterPush s n).rip = sitePC s.rip i := rfl
  have cursor : Cursor s.rip calls i (afterPush s n) :=
    ⟨live,currentPC,afterPush_image entry n (by omega)⟩
  change step (instructions s.rip targets)[n]! (afterPush s n) = _ at executed
  rw [instruction] at executed
  exact cursor.more entry.relocations instruction executed (.done _)

theorem pushes {s : Cpu} (entry : SaveEntry targets calls s) (n : Nat) (fit : n ≤ 6) :
    Path s.rip s (prologueTrace s n) (afterPush s n) := by
  induction n with
  | zero =>
    have same : afterPush s 0 = s := by
      simp only [afterPush, spillAddress, Nat.mul_zero, BitVec.sub_zero, spills]
      change {s with regs := s.regs, rip := s.rip + 0#64} = s
      simp only [BitVec.add_zero]
    rw [same]
    exact .done _
  | succ n ih => exact (ih (by omega)).append (push_step entry n (by omega))

def frameState (s : Cpu) : Cpu :=
  let p := afterPush s 6
  (((p.setFlags (Flags.sub .q (p.regs.get .rsp) 2376 p.flags)).setReg .q .rsp
    (p.regs.get .rsp - 2376)).setRip (p.rip + 7#64))

theorem frame_step {s : Cpu} (entry : SaveEntry targets calls s) :
    Path s.rip (afterPush s 6)
      [(afterPush s 6, ⟨.bin .sub .q (.reg .rsp) (.imm 2376), 7⟩)] (frameState s) := by
  let i : Site := ⟨6, by decide⟩
  have live : (afterPush s 6).ms = none := entry.running
  have currentPC : (afterPush s 6).rip = sitePC s.rip i := rfl
  have cursor : Cursor s.rip calls i (afterPush s 6) :=
    ⟨live,currentPC,afterPush_image entry 6 (by omega)⟩
  have stepAt : step ⟨.bin .sub .q (.reg .rsp) (.imm 2376), 7⟩ (afterPush s 6) = frameState s := by
    rw [Discv5.Bucket.X86_64.immediate_sub _ _ _ _ live]
    rfl
  exact cursor.more entry.relocations rfl stepAt (.done _)

theorem setup {s : Cpu} (entry : SaveEntry targets calls s) :
    Path s.rip s
      (prologueTrace s 6 ++ [(afterPush s 6, ⟨.bin .sub .q (.reg .rsp) (.imm 2376), 7⟩)])
      (frameState s) := (pushes entry 6 (by omega)).append (frame_step entry)


theorem setup_cursor (s : Cpu) :
    (frameState s).rip = sitePC s.rip 7 ∧ (frameState s).regs.rsp = (stack s).base ∧
    (frameState s).mem = spills s 6 ∧ (frameState s).ms = s.ms ∧
    (frameState s).regs.rdi = s.regs.rdi ∧ (frameState s).regs.rsi = s.regs.rsi := by
  refine ⟨?_, ?_, rfl, rfl, rfl, rfl⟩
  · change s.rip + 10#64 + 7#64 = s.rip + 17#64
    rw [BitVec.add_assoc]
    rfl
  · change s.regs.rsp - 48#64 - 2376#64 = s.regs.rsp - 2424#64
    rw [BitVec.sub_sub]
    rfl

end Discv5.PacketEncode.X86_64
