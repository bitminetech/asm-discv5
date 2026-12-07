import Proofs.Discv5WakeupX86_64Step
import Proofs.Discv5BucketX86_64Invoke

namespace Discv5.Wakeup.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillRegister spillAddress spills afterPush spill_one_less offset_in writeN_outside
  read_word_unchanged push_effect immediate_sub)

def stack (s : Cpu) : Region := ⟨s.regs.rsp - 64#64, 64⟩
def callerCode (s : Cpu) : Region := ⟨s.rip, 133⟩
def returnSlot (s : Cpu) : Region := ⟨s.regs.rsp, 8⟩
def continuation (s : Cpu) : Address := s.mem.readSize .q s.regs.rsp

structure FrameEntry (s : Cpu) : Prop where
  running : s.ms = none
  image : ImageLoaded s.rip s.mem
  codeValid : (callerCode s).Valid
  codeStackApart : (callerCode s).Disjoint (stack s)
  returnValid : (returnSlot s).Valid
  returnCanonical : canonical (continuation s) = true
  returnOutside : ¬ (callerCode s).Contains (continuation s)
  stackLower : 64 ≤ s.regs.rsp.toNat

def Span (r : Region) (a : Address) (width : Nat) : Prop := ∀ i < width, r.Contains (a + BitVec.ofNat 64 i)

theorem group_span {r : Region} {off n : Nat} (valid : r.Valid) (fits : off + n ≤ r.size) :
    Span r (r.base + BitVec.ofNat 64 off) n := by
  intro i hi
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact offset_in valid (by omega)

theorem stack_valid {s : Cpu} (entry : FrameEntry s) : (stack s).Valid := by
  change (s.regs.rsp - 64#64).toNat + 64 ≤ 2^64
  rw [BitVec.toNat_sub_of_le (show 64 ≤ s.regs.rsp.toNat from entry.stackLower)]
  have bound := s.regs.rsp.isLt
  have lower := entry.stackLower
  change s.regs.rsp.toNat - 64 + 64 ≤ 2^64
  omega

theorem spill_span {s : Cpu} (entry : FrameEntry s) {n : Nat}
    (positive : 0 < n) (fit : n ≤ 8) : Span (stack s) (spillAddress s n) 8 := by
  intro j byte
  have bound := s.regs.rsp.isLt
  have enough : 64 ≤ s.regs.rsp.toNat := entry.stackLower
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

theorem spill_outside {s : Cpu} (entry : FrameEntry s)
    (n : Nat) (fit : n ≤ 6) {addr : Address} (away : ¬ (stack s).Contains addr) : (spills s n).read addr = s.mem.read addr := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold spills Mem.writeSize
    rw [writeN_outside, ih (by omega)]
    intro j within equal
    exact away (equal ▸ spill_span entry (by omega : 0 < n + 1) (by omega : n + 1 ≤ 8) j within)

theorem current_image {s : Cpu} {m : Mem} (entry : FrameEntry s)
    (frame : ∀ a, (callerCode s).Contains a → m.read a = s.mem.read a) : ImageLoaded s.rip m := by
  have loaded := entry.image
  change memoryImage s.rip s.mem = image at loaded
  change memoryImage s.rip m = image
  rw [← loaded]
  unfold memoryImage
  apply List.map_congr_left
  intro i member
  have code : (callerCode s).Contains (s.rip + BitVec.ofNat 64 i) :=
    offset_in entry.codeValid (List.mem_range.mp member)
  rw [frame _ code]

theorem private_image {s : Cpu} (entry : FrameEntry s) (n : Nat) (fit : n ≤ 6) :
    ImageLoaded s.rip (spills s n) :=
  current_image entry (fun a inside => spill_outside entry n fit (entry.codeStackApart a inside))

theorem retire {s u v : Cpu} (entry : FrameEntry s) (i : Site)
    (loaded : ImageLoaded s.rip u.mem) (running : u.ms = none) (here : u.rip = s.rip + BitVec.ofNat 64 offsets[i.val]!)
    (exec : step instructions[i]! u = v) : Replay s.rip (continuation s) u [observe u instructions[i]!] v := by
  have fits := (by decide +kernel : ∀ j : Site, offsets[j.val]! < 133) i
  have code := offset_in entry.codeValid fits
  have before : u.rip ≠ continuation s := by
    intro eq
    exact entry.returnOutside (eq ▸ here ▸ code)
  rw [← exec]
  exact .next running before (fetched loaded i here) (.done _)

def spillEvent (s : Cpu) (n : Nat) : Access :=
  ⟨s.rip + BitVec.ofNat 64 offsets[n]!, if n < 2 then 1 else 2, none, some (spillAddress s (n + 1), 8)⟩

def spillTrace (s : Cpu) : Nat → List Access
  | 0 => []
  | n + 1 => spillTrace s n ++ [spillEvent s n]

set_option maxRecDepth 6500 in
theorem push_one {s : Cpu} (entry : FrameEntry s) (n : Nat) (fit : n < 6) :
    Replay s.rip (continuation s) (afterPush s n) [spillEvent s n] (afterPush s (n + 1)) := by
  let i : Site := ⟨n, by omega⟩
  have shape : instructions[n]! = ⟨.push .q (.reg (spillRegister n)), if n < 2 then 1 else 2⟩ ∧
      offsets[n]! + (if n < 2 then 1 else 2) = offsets[n + 1]! ∧
      offsets[n]! = Discv5.Bucket.X86_64.offsets[n]! ∧ offsets[n + 1]! = Discv5.Bucket.X86_64.offsets[n + 1]! ∧
      (afterPush s n).regs.get (spillRegister n) = s.regs.get (spillRegister n) := by
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    | _ + 6 => omega
  obtain ⟨op, fall, before, after, reg⟩ := shape
  have here : (afterPush s n).rip = s.rip + BitVec.ofNat 64 offsets[n]! := by rw [before]; rfl
  have executed : step instructions[i]! (afterPush s n) = afterPush s (n + 1) := by
    change step instructions[n]! _ = _
    have live : (afterPush s n).ms = none := entry.running
    rw [op, push_effect (afterPush s n) _ _ live, reg]
    have nextPC : (afterPush s n).rip + BitVec.ofNat 64 (if n < 2 then 1 else 2) = (afterPush s (n + 1)).rip := by
      rw [here, BitVec.add_assoc, ← BitVec.ofNat_add, fall, after]
      rfl
    rw [nextPC]
    change { (afterPush s n) with
      regs := { (afterPush s n).regs with rsp := spillAddress s n - 8#64 },
      mem := (spills s n).writeSize .q (spillAddress s n - 8#64) (s.regs.get (spillRegister n)),
      rip := (afterPush s (n + 1)).rip } = _
    rw [spill_one_less]
    rfl
  have observed := retire (u := afterPush s n) entry i (private_image entry n (by omega)) entry.running here executed
  change Replay s.rip (continuation s) (afterPush s n)
    [observe (afterPush s n) instructions[n]!] (afterPush s (n + 1)) at observed
  rw [op] at observed
  change Replay s.rip (continuation s) (afterPush s n)
    [⟨(afterPush s n).rip, if n < 2 then 1 else 2, none, some (spillAddress s n - 8#64, 8)⟩]
    (afterPush s (n + 1)) at observed
  rwa [spill_one_less, here] at observed

theorem push_all {s : Cpu} (entry : FrameEntry s) (n : Nat) (fit : n ≤ 6) :
    Replay s.rip (continuation s) s (spillTrace s n) (afterPush s n) := by
  induction n with
  | zero =>
    have initial : afterPush s 0 = s := by
      simp only [afterPush, spillAddress, Nat.mul_zero, BitVec.sub_zero, spills]
      change {s with regs := s.regs, rip := s.rip + 0#64} = s
      simp only [BitVec.add_zero]
    rw [initial]
    exact .done _
  | succ n ih => exact (ih (by omega)).append (push_one entry n (by omega))

theorem align_frame {s : Cpu} (entry : FrameEntry s) :
    Replay s.rip (continuation s) (afterPush s 6) [⟨s.rip + 10, 4, none, none⟩]
      (Discv5.Bucket.X86_64.withGap s) := by
  have gap : step instructions[6]! (afterPush s 6) = Discv5.Bucket.X86_64.withGap s := by
    change step ⟨.bin .sub .q (.reg .rsp) (.imm 8), 4⟩ (afterPush s 6) = _
    rw [immediate_sub (afterPush s 6) .rsp 8 4 entry.running]
    change {afterPush s 6 with
      regs := {(afterPush s 6).regs with rsp := spillAddress s 6 - 8#64},
      flags := Flags.sub .q (afterPush s 6).regs.rsp 8 (afterPush s 6).flags,
      rip := s.rip + 10#64 + 4#64} = _
    rw [spill_one_less, BitVec.add_assoc]
    rfl
  exact retire (u := afterPush s 6) entry 6 (private_image entry 6 (by decide)) entry.running rfl gap

theorem prologue {s : Cpu} (entry : FrameEntry s) :
    Replay s.rip (continuation s) s (spillTrace s 6 ++ [⟨s.rip + 10, 4, none, none⟩])
      (Discv5.Bucket.X86_64.withGap s) :=
  (push_all entry 6 (by decide)).append (align_frame entry)

end Discv5.Wakeup.X86_64
