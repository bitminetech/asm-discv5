import Proofs.Discv5SendPacketX86_64
import Proofs.Discv5BucketX86_64Invoke

namespace Discv5.SendPacket.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillRegister spillAddress spills afterPush spill_one_less offset_in writeN_outside
  read_word_unchanged push_effect immediate_sub)

def Span (r : Region) (a : Address) (width : Nat) : Prop := ∀ i < width, r.Contains (a + BitVec.ofNat 64 i)

theorem group_span {r : Region} {off n : Nat} (valid : r.Valid) (fits : off + n ≤ r.size) :
    Span r (r.base + BitVec.ofNat 64 off) n := by
  intro i hi
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact offset_in valid (by omega)

theorem stack_valid {g : Grants} {actual : Nat} {s : Cpu} (entry : Entry g actual s) : (stack s).Valid := by
  change (s.regs.rsp - 64#64).toNat + 64 ≤ 2^64
  rw [BitVec.toNat_sub_of_le (show 64 ≤ s.regs.rsp.toNat from Nat.le_trans (by decide : 64 ≤ 128) entry.stackLower)]
  have bound := s.regs.rsp.isLt
  have lower := entry.stackLower
  change s.regs.rsp.toNat - 64 + 64 ≤ 2^64
  omega

theorem spill_span {g : Grants} {actual : Nat} {s : Cpu} (entry : Entry g actual s) {n : Nat}
    (positive : 0 < n) (fit : n ≤ 8) : Span (stack s) (spillAddress s n) 8 := by
  intro j byte
  have bound := s.regs.rsp.isLt
  have enough : 64 ≤ s.regs.rsp.toNat := Nat.le_trans (by decide : 64 ≤ 128) entry.stackLower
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

theorem spill_outside {g : Grants} {actual : Nat} {s : Cpu} (entry : Entry g actual s)
    (n : Nat) (fit : n ≤ 6) {addr : Address} (away : ¬ (stack s).Contains addr) : (spills s n).read addr = s.mem.read addr := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold spills Mem.writeSize
    rw [writeN_outside, ih (by omega)]
    intro j within equal
    exact away (equal ▸ spill_span entry (by omega : 0 < n + 1) (by omega : n + 1 ≤ 8) j within)

def AuthorityFrame (s : Cpu) (mem : Mem) : Prop :=
  ∀ a, ¬ (stack s).Contains a → ¬ (actionStack s).Contains a → ¬ (Discv5.Action.X86_64.loan s).Contains a → mem.read a = s.mem.read a

theorem private_frame {g : Grants} {actual : Nat} {s : Cpu} (entry : Entry g actual s)
    (n : Nat) (fit : n ≤ 6) : AuthorityFrame s (spills s n)  := fun _ away _ _ => spill_outside entry n fit away

theorem current_image {g : Grants} {actual : Nat} {s : Cpu} {m : Mem} (entry : Entry g actual s)
    (frame : AuthorityFrame s m) : ImageLoaded s.rip m := by
  have loaded := entry.image
  change memoryImage s.rip s.mem = x86Image at loaded
  change memoryImage s.rip m = x86Image
  rw [← loaded]
  unfold memoryImage
  apply List.map_congr_left
  intro i member
  have code : (callerCode s).Contains (s.rip + BitVec.ofNat 64 i) := offset_in (entry.codeValid (callerCode s) (by simp [imageRegions])) (List.mem_range.mp member)
  rw [frame _ ((entry.stacksApart (callerCode s) (by simp [readRegions, imageRegions])).1 _ code)
    ((entry.stacksApart (callerCode s) (by simp [readRegions, imageRegions])).2 _ code)
    (entry.bufferApart (callerCode s) (by simp [readRegions, imageRegions]) _ code)]

theorem Replay.append {base stop : Address} {s u t : Cpu} {a b : List Access}
    (prior : Replay base stop s a u) (later : Replay base stop u b t) : Replay base stop s (a ++ b) t := by
  induction prior with
  | done => exact later
  | next live inside fetched _ ih => exact .next live inside fetched (ih later)

theorem retire {g : Grants} {actual : Nat} {s u v : Cpu} (entry : Entry g actual s) (i : Site)
    (state : AuthorityFrame s u.mem) (running : u.ms = none) (here : u.rip = s.rip + BitVec.ofNat 64 offsets[i]!)
    (exec : step instructions[i]! u = v) : Replay s.rip (continuation s) u [observe u instructions[i]!] v := by
  have fits := (by decide +kernel : ∀ j : Site, offsets[j]! < 110) i
  have code := offset_in (entry.codeValid (callerCode s) (by simp [imageRegions])) fits
  have before : u.rip ≠ continuation s := by
    intro eq
    exact entry.returnApart (callerCode s) (by simp [imageRegions]) (eq ▸ here ▸ code)
  rw [← exec]
  exact .next running before (fetched (current_image entry state) i here) (.done _)

def spillEvent (s : Cpu) (n : Nat) : Access :=
  ⟨s.rip + BitVec.ofNat 64 offsets[n]!, if n < 2 then 1 else 2, none, some (spillAddress s (n + 1), 8)⟩

def spillTrace (s : Cpu) : Nat → List Access
  | 0 => []
  | n + 1 => spillTrace s n ++ [spillEvent s n]

set_option maxRecDepth 6500 in
theorem push_one {g : Grants} {actual : Nat} {s : Cpu} (entry : Entry g actual s) (n : Nat) (fit : n < 6) :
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
  have observed := retire (u := afterPush s n) entry i (private_frame entry n (by omega)) entry.running here executed
  change Replay s.rip (continuation s) (afterPush s n)
    [observe (afterPush s n) instructions[n]!] (afterPush s (n + 1)) at observed
  rw [op] at observed
  change Replay s.rip (continuation s) (afterPush s n)
    [⟨(afterPush s n).rip, if n < 2 then 1 else 2, none, some (spillAddress s n - 8#64, 8)⟩]
    (afterPush s (n + 1)) at observed
  rwa [spill_one_less, here] at observed

theorem push_all {g : Grants} {actual : Nat} {s : Cpu} (entry : Entry g actual s) (n : Nat) (fit : n ≤ 6) :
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

theorem align_frame {g : Grants} {actual : Nat} {s : Cpu} (entry : Entry g actual s) :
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
  exact retire (u := afterPush s 6) entry 6 (private_frame entry 6 (by decide)) entry.running rfl gap

theorem prologue {g : Grants} {actual : Nat} {s : Cpu} (entry : Entry g actual s) :
    Replay s.rip (continuation s) s (spillTrace s 6 ++ [⟨s.rip + 10, 4, none, none⟩])
      (Discv5.Bucket.X86_64.withGap s) :=
  (push_all entry 6 (by decide)).append (align_frame entry)

end Discv5.SendPacket.X86_64
