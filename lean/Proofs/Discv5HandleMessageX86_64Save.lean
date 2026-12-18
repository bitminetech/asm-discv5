import Models.Discv5HandleMessageX86_64Replay
import Proofs.Discv5HandleMessageX86_64Decode
import Proofs.Discv5NodeAddX86_64Prologue

set_option maxRecDepth 4000

namespace Discv5.HandleMessage.X86_64

open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation spillRegister spillAddress spills spill_one_less)
open Discv5.Bucket.X86_64 (push_effect writeN_outside offset_in)

theorem Replay.append {base stop : Val} {s u t : Cpu} {head tail : List Access}
    (first : Replay base stop s head u) (second : Replay base stop u tail t) :
    Replay base stop s (head ++ tail) t := by
  induction first with
  | done => exact second
  | next live inside fetched _ ih => exact .next live inside fetched (ih second)

def afterPush (s : Cpu) (n : Nat) : Cpu :=
  { s with
    regs := {s.regs with rsp := spillAddress s n}
    mem := spills s n
    rip := s.rip + BitVec.ofNat 64 offsets[n]! }

theorem slot_inside {s : Cpu} (entry : SaveEntry s) {n j : Nat}
    (positive : 0 < n) (fit : n ≤ 7) (byte : j < 8) :
    (stack s).Contains (spillAddress s n + BitVec.ofNat 64 j) := by
  have bound := s.regs.rsp.isLt
  have enough := entry.stackLower
  have ptrNat : (spillAddress s n).toNat = s.regs.rsp.toNat - 8 * n := by
    have v : (BitVec.ofNat 64 (8 * n)).toNat = 8 * n := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [spillAddress, BitVec.toNat_sub_of_le (by change (BitVec.ofNat 64 (8 * n)).toNat ≤ s.regs.rsp.toNat; rw [v]; omega), v]
  have baseNat : (stack s).base.toNat = s.regs.rsp.toNat - 56 := by
    exact BitVec.toNat_sub_of_le enough
  change (stack s).base.toNat ≤ (spillAddress s n + BitVec.ofNat 64 j).toNat ∧
    (spillAddress s n + BitVec.ofNat 64 j).toNat < (stack s).base.toNat + 56
  rw [baseNat, BitVec.toNat_add, ptrNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)]
  omega

theorem spills_outside {s : Cpu} (entry : SaveEntry s) (n : Nat) (fit : n ≤ 6)
    {p : Address} (outside : ¬(stack s).Contains p) : (spills s n).read p = s.mem.read p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold spills Mem.writeSize
    rw [writeN_outside, ih (by omega)]
    intro j hj equal
    exact outside (equal ▸ slot_inside entry (by omega : 0 < n + 1) (by omega : n + 1 ≤ 7) hj)

theorem afterPush_image {s : Cpu} (entry : SaveEntry s) (n : Nat) (fit : n ≤ 6) :
    ImageLoaded s.rip (afterPush s n).mem := by
  change memoryImage s.rip (spills s n) = Image.x86_64
  have loaded := entry.ownImage
  change memoryImage s.rip s.mem = Image.x86_64 at loaded
  rw [← loaded]
  unfold memoryImage
  apply List.map_congr_left
  intro i inRange
  rw [spills_outside entry n fit]
  intro inStack
  exact entry.stackSeparate _ inStack (offset_in entry.codeValid (List.mem_range.mp inRange))

def prologueEvent (s : Cpu) (n : Nat) : Access :=
  ⟨s.rip + BitVec.ofNat 64 offsets[n]!, if n < 2 then 1 else 2, none, some (spillAddress s (n + 1), 8)⟩

def prologueTrace (s : Cpu) : Nat → List Access
  | 0 => []
  | n + 1 => prologueTrace s n ++ [prologueEvent s n]

private theorem prologue_inst (n : Nat) (fit : n < 6) :
    instructions[n]! = ⟨.push .q (.reg (spillRegister n)), if n < 2 then 1 else 2⟩ ∧
    offsets[n]! + (if n < 2 then 1 else 2) = offsets[n + 1]! := by
  have isOne : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
  rcases isOne with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem push_step {s : Cpu} (entry : SaveEntry s) (n : Nat) (fit : n < 6) :
    Replay s.rip (continuation s) (afterPush s n) [prologueEvent s n] (afterPush s (n + 1)) := by
  let i : Site := ⟨n, by omega⟩
  have live : (afterPush s n).ms = none := entry.running
  obtain ⟨instruction, offset⟩ := prologue_inst n fit
  have readReg : (afterPush s n).regs.get (spillRegister n) = s.regs.get (spillRegister n) := by
    have isOne : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
    rcases isOne with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have executed : step instructions[i.val]! (afterPush s n) = afterPush s (n + 1) := by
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
  have currentPC : (afterPush s n).rip = sitePC s.rip i := rfl
  have fetched : Replay s.rip (continuation s) (afterPush s n)
      [observe (afterPush s n) (instructionAt i)] (afterPush s (n+1)) := by
    have inside : (afterPush s n).rip ≠ continuation s := by
      intro eq
      have pos : (callerCode s).Contains (sitePC s.rip i) := by
        have within : ∀ off ∈ offsets, off < Image.x86_64.length := by decide +kernel
        unfold sitePC
        rw [getElem!_pos offsets i.val (show i.val < offsets.length from i.isLt)]
        exact offset_in entry.codeValid (within _ (List.getElem_mem i.isLt))
      exact entry.returnOutside ((currentPC.symm.trans eq) ▸ pos)
    have h := fetch_site s.rip (afterPush s n) i (afterPush_image entry n (by omega)) currentPC (by dsimp [i]; omega)
    apply Replay.next live inside h
    rw [show instructionAt i = instructions[i.val]! from rfl, executed]
    exact .done _
  change Replay s.rip (continuation s) (afterPush s n)
    [observe (afterPush s n) instructions[n]!] (afterPush s (n + 1)) at fetched
  rw [instruction] at fetched
  change Replay s.rip (continuation s) (afterPush s n)
    [⟨(afterPush s n).rip, if n < 2 then 1 else 2, none, some (spillAddress s n - 8#64, 8)⟩] (afterPush s (n + 1)) at fetched
  rwa [spill_one_less] at fetched

theorem pushes {s : Cpu} (entry : SaveEntry s) (n : Nat) (fit : n ≤ 6) :
    Replay s.rip (continuation s) s (prologueTrace s n) (afterPush s n) := by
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
  (((p.setFlags (Flags.sub .q (p.regs.get .rsp) 8 p.flags)).setReg .q .rsp
    (p.regs.get .rsp - 8)).setRip (p.rip + 4#64))

theorem frame_step {s : Cpu} (entry : SaveEntry s) :
    Replay s.rip (continuation s) (afterPush s 6)
      [observe (afterPush s 6) (instructionAt ⟨6, by decide⟩)] (frameState s) := by
  let i : Site := ⟨6, by decide⟩
  have live : (afterPush s 6).ms = none := entry.running
  have currentPC : (afterPush s 6).rip = sitePC s.rip i := rfl
  have inside : (afterPush s 6).rip ≠ continuation s := by
    intro eq
    have pos : (callerCode s).Contains (sitePC s.rip i) := by
      have within : ∀ off ∈ offsets, off < Image.x86_64.length := by decide +kernel
      unfold sitePC
      rw [getElem!_pos offsets i.val (show i.val < offsets.length from i.isLt)]
      exact Discv5.Bucket.X86_64.offset_in entry.codeValid (within _ (List.getElem_mem i.isLt))
    exact entry.returnOutside ((currentPC.symm.trans eq) ▸ pos)
  have fetched := fetch_site s.rip (afterPush s 6) i (afterPush_image entry 6 (by omega)) currentPC (by decide)
  apply Replay.next live inside fetched
  change Replay s.rip (continuation s)
    (step ⟨.bin .sub .q (.reg .rsp) (.imm 8), 4⟩ (afterPush s 6)) [] (frameState s)
  rw [Discv5.Bucket.X86_64.immediate_sub _ _ _ _ live]
  exact .done _

theorem setup {s : Cpu} (entry : SaveEntry s) :
    Replay s.rip (continuation s) s
      (prologueTrace s 6 ++ [observe (afterPush s 6) (instructionAt ⟨6, by decide⟩)])
      (frameState s) := (pushes entry 6 (by omega)).append (frame_step entry)


theorem setup_cursor (s : Cpu) :
    (frameState s).rip = sitePC s.rip 7 ∧ (frameState s).regs.rsp = (stack s).base ∧
    (frameState s).mem = spills s 6 ∧ (frameState s).ms = s.ms ∧
    (frameState s).regs.rdi = s.regs.rdi ∧ (frameState s).regs.rsi = s.regs.rsi := by
  refine ⟨?_, ?_, rfl, rfl, rfl, rfl⟩
  · change s.rip + 10#64 + 4#64 = s.rip + 14#64
    rw [BitVec.add_assoc]
    rfl
  · change s.regs.rsp - 48#64 - 8#64 = s.regs.rsp - 56#64
    rw [BitVec.sub_sub]
    rfl

end Discv5.HandleMessage.X86_64
