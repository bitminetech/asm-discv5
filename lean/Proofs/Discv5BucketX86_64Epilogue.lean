import Proofs.Discv5BucketX86_64Saved
import Proofs.Discv5LogDistance

set_option maxRecDepth 4000

namespace Discv5.Bucket.X86_64

open X86 Discv5.Baseline

structure AfterCall (initial current : Cpu) : Prop where
  returned : current.rip = resume initial.rip
  running : current.ms = none
  stackPointer : current.regs.rsp = spillAddress initial 7
  memory : current.mem = callMemory initial
  saved : ∀ i < 6, current.regs.get (spillRegister i) = initial.regs.get (spillRegister i)

def restoreFlags (s : Cpu) : Flags := Flags.add .q (selected s).regs.rsp 8 (selected s).flags

def afterPop (s c : Cpu) (n : Nat) : Cpu :=
  let p := selected c
  { p with
    regs := {p.regs with rsp := spillAddress s (6 - n)}
    flags := restoreFlags c
    rip := s.rip + BitVec.ofNat 64 offsets[13 + n]! }

def adjustTrace (s : Cpu) : List Access :=
  [⟨s.rip + 23, none, none⟩, ⟨s.rip + 25, none, none⟩, ⟨s.rip + 31, none, none⟩,
   ⟨s.rip + 35, none, none⟩]

theorem adjust {a : Authority} {s c : Cpu} (entry : Entry a s) (post : AfterCall s c) :
    Replay s.rip (continuation s) c (adjustTrace s) (afterPop s c 0) := by
  have loaded : ImageLoaded s.rip c.mem := post.memory.symm ▸ caller_image_after_call entry
  have cleared : step instructions[9]! c = zeroed c := xor_zero _ post.running
  have sub : step instructions[10]! (zeroed c) = lowered c := by
    change step ⟨.bin .sub .q (.reg .rax) (.imm 240), 6⟩ _ = _
    rw [immediate_sub (zeroed c) .rax 240 6 post.running]
    have ip : (zeroed c).rip + 6#64 = c.rip + 8#64 := by
      change c.rip + 2#64 + 6#64 = c.rip + 8#64
      rw [BitVec.add_assoc]
      rfl
    change (((zeroed c).setFlags (Flags.sub .q (zeroed c).regs.rax 240 (zeroed c).flags)).setReg
      .q .rax ((zeroed c).regs.rax - 240#64)).setRip ((zeroed c).rip + 6#64) = _
    rw [ip]
    rfl
  have select : step instructions[11]! (lowered c) = selected c := conditional_select _ post.running
  have selectedPC : (selected c).rip = s.rip + 35#64 := by
    change c.rip + 12#64 = _
    rw [post.returned, resume, BitVec.add_assoc]
    rfl
  have gapBack : step instructions[12]! (selected c) = afterPop s c 0 := by
    change step ⟨.bin .add .q (.reg .rsp) (.imm 8), 4⟩ _ = _
    rw [immediate_add (selected c) .rsp 8 4 post.running]
    have sp : (selected c).regs.rsp + 8#64 = spillAddress s 6 := by
      change c.regs.rsp + 8#64 = _
      rw [post.stackPointer, ← spill_one_less s 6, BitVec.sub_add_cancel]
    change {selected c with
      regs := {(selected c).regs with rsp := (selected c).regs.rsp + 8#64}
      flags := restoreFlags c
      rip := (selected c).rip + 4#64 } = _
    rw [sp, selectedPC, BitVec.add_assoc]
    rfl
  have secondPC : (zeroed c).rip = pcAt s.rip 10 := by
    change c.rip + 2#64 = s.rip + 25#64
    rw [post.returned, resume, BitVec.add_assoc]
    rfl
  have thirdPC : (lowered c).rip = pcAt s.rip 11 := by
    change c.rip + 8#64 = s.rip + 31#64
    rw [post.returned, resume, BitVec.add_assoc]
    rfl
  have first := retireAt entry 9 loaded post.running post.returned cleared
  have second := retireAt (u := zeroed c) entry 10 loaded post.running secondPC sub
  have third := retireAt (u := lowered c) entry 11 loaded post.running thirdPC select
  have fourth := retireAt (u := selected c) entry 12 loaded post.running selectedPC gapBack
  change Replay s.rip (continuation s) c [⟨c.rip, none, none⟩] (zeroed c) at first
  change Replay s.rip (continuation s) (zeroed c) [⟨(zeroed c).rip, none, none⟩] (lowered c) at second
  change Replay s.rip (continuation s) (lowered c) [⟨(lowered c).rip, none, none⟩] (selected c) at third
  change Replay s.rip (continuation s) (selected c) [⟨(selected c).rip, none, none⟩] (afterPop s c 0) at fourth
  rw [post.returned] at first
  rw [secondPC] at second
  rw [thirdPC] at third
  rw [selectedPC] at fourth
  exact first.append (second.append (third.append fourth))

private theorem pop_inst (n : Nat) (fit : n < 6) :
    instructions[13 + n]! = ⟨.pop .q (.reg (spillRegister (5 - n))), if n < 4 then 2 else 1⟩ ∧
    offsets[13 + n]! + (if n < 4 then 2 else 1) = offsets[13 + (n + 1)]! := by
  have isOne : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
  rcases isOne with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem kept_register {s c : Cpu} (post : AfterCall s c) (n k : Nat) (fit : k < 6) :
    (afterPop s c n).regs.get (spillRegister k) = s.regs.get (spillRegister k) := by
  have isOne : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  have keeps : (afterPop s c n).regs.get (spillRegister k) = c.regs.get (spillRegister k) := by
    rcases isOne with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  exact keeps.trans (post.saved k fit)

def popEvent (s : Cpu) (n : Nat) : Access :=
  ⟨s.rip + BitVec.ofNat 64 offsets[13 + n]!, some (spillAddress s (6 - n), 8), none⟩

def popTrace (s : Cpu) : Nat → List Access
  | 0 => []
  | n + 1 => popTrace s n ++ [popEvent s n]

private theorem same_saved (s : Cpu) (k : Nat) (fit : k < 6) :
    (s.setReg .q (spillRegister k) (s.regs.get (spillRegister k))) = s := by
  have isOne : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases isOne with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [spillRegister, Cpu.setReg, Regs.get, Regs.set, Value.writeView]

theorem pop_step {a : Authority} {s c : Cpu} (entry : Entry a s) (post : AfterCall s c) (n : Nat)
    (fit : n < 6) : Replay s.rip (continuation s) (afterPop s c n) [popEvent s n] (afterPop s c (n + 1)) := by
  let i : Fin 20 := ⟨13 + n, by omega⟩
  let u := afterPop s c n
  have loaded : ImageLoaded s.rip u.mem := post.memory.symm ▸ caller_image_after_call entry
  obtain ⟨instruction, offset⟩ := pop_inst n fit
  have nextSP : u.regs.rsp + 8#64 = spillAddress s (6 - (n + 1)) := by
    change spillAddress s (6 - n) + 8#64 = spillAddress s (6 - (n + 1))
    rw [← show 6 - (n + 1) + 1 = 6 - n by omega, ← spill_one_less, BitVec.sub_add_cancel]
  have readValue : u.mem.readSize .q u.regs.rsp = s.regs.get (spillRegister (5 - n)) := by
    change (selected c).mem.readSize .q (spillAddress s (6 - n)) = _
    have memory : (selected c).mem = callMemory s := post.memory
    rw [memory, ← show 5 - n + 1 = 6 - n by omega]
    exact returned_saved_word entry (by omega)
  have readSame : (u.setReg .q .rsp (u.regs.rsp + 8#64)).regs.get (spillRegister (5 - n)) =
      s.regs.get (spillRegister (5 - n)) := by
    rw [← kept_register post n (5 - n) (by omega)]
    have k : 5 - n < 6 := by omega
    let j := 5 - n
    change (u.setReg .q .rsp (u.regs.rsp + 8#64)).regs.get (spillRegister j) = u.regs.get (spillRegister j)
    have isOne : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
    rcases isOne with eq | eq | eq | eq | eq | eq <;> rw [eq] <;> rfl
  have exec : step instructions[i.val]! u = afterPop s c (n + 1) := by
    change step instructions[13 + n]! _ = _
    rw [instruction, pop_effect u _ _ post.running, readValue, ← readSame, same_saved _ _ (by omega)]
    have pc : u.rip + BitVec.ofNat 64 (if n < 4 then 2 else 1) = (afterPop s c (n + 1)).rip := by
      change s.rip + BitVec.ofNat 64 offsets[13 + n]! + BitVec.ofNat 64 (if n < 4 then 2 else 1) =
        s.rip + BitVec.ofNat 64 offsets[13 + (n + 1)]!
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, offset]
    rw [nextSP, pc]
    rfl
  have fetched := retireAt (u := u) entry i loaded post.running rfl exec
  change Replay s.rip (continuation s) u [observe u instructions[13 + n]!] (afterPop s c (n + 1)) at fetched
  rw [instruction] at fetched
  exact fetched

theorem pops {a : Authority} {s c : Cpu} (entry : Entry a s) (post : AfterCall s c) (n : Nat)
    (fit : n ≤ 6) : Replay s.rip (continuation s) (afterPop s c 0) (popTrace s n) (afterPop s c n) := by
  induction n with
  | zero => exact .done _
  | succ n ih => exact (ih (by omega)).append (pop_step entry post n (by omega))

def finished (s c : Cpu) : Cpu :=
  ((afterPop s c 6).setReg .q .rsp (s.regs.rsp + 8#64)).setRip (continuation s)

theorem cleaned_return {a : Authority} {s c : Cpu} (entry : Entry a s) (post : AfterCall s c) :
    Replay s.rip (continuation s) (afterPop s c 6) [⟨s.rip + 49, some (s.regs.rsp, 8), none⟩] (finished s c) := by
  let u := afterPop s c 6
  have stack : u.regs.rsp = s.regs.rsp := BitVec.sub_zero _
  have memory : u.mem = callMemory s := post.memory
  have ret : continuation u = continuation s := by
    change u.mem.readSize .q u.regs.rsp = _
    rw [stack, memory, caller_return_slot entry]
  have exec : step instructions[19]! u = finished s c := by
    change step ⟨.ret, 1⟩ u = _
    have checked : canonical (continuation u) = true := (congrArg canonical ret).trans entry.returnCanonical
    rw [return_effect u post.running checked, stack, ret]
    rfl
  have loaded : ImageLoaded s.rip u.mem := memory.symm ▸ caller_image_after_call entry
  have fetched := retireAt (u := u) entry 19 loaded post.running rfl exec
  change Replay s.rip (continuation s) u [⟨s.rip + 49, some (u.regs.rsp, 8), none⟩] (finished s c) at fetched
  rwa [stack] at fetched

end Discv5.Bucket.X86_64
