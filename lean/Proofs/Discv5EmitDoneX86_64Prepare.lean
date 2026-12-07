import Proofs.Discv5EmitDoneX86_64Stack
import X86.Theorems

namespace Discv5.EmitDone.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (withGap spillAddress offset_in spill_one_less)

set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

def plain (s : Cpu) (i : Site) : Access := ⟨sitePC s.rip i, instructions[i]!.len, none, none⟩

def readAccess (s : Cpu) (i : Site) (a : Address) : Access := {plain s i with read := some (a, 8)}

def writeAccess (s : Cpu) (i : Site) (a : Address) : Access := {plain s i with write := some (a, 8)}

def registerAt (s : Cpu) (r : GPR) (v pc : Address) : Cpu :=
  {s with regs := s.regs.set r v, rip := pc}

def arithmeticAt (s : Cpu) (r : GPR) (v pc : Address) (flags : Flags) : Cpu :=
  {registerAt s r v pc with flags}

theorem adjacent (base : Address) (i j : Site) (n : Nat)
    (next : offsets[i]! + n = offsets[j]!) : sitePC base i + BitVec.ofNat 64 n = sitePC base j := by
  unfold sitePC
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, next]

theorem run_site {g : Grants} {extent : Nat} {initial u t : Cpu} (entry : Entry g extent initial)
    (frame : AuthorityFrame initial u.mem) (i : Site) (live : u.ms = none)
    (here : u.rip = sitePC initial.rip i) (event : Access)
    (effect : step instructions[i]! u = t) (observed : observe u instructions[i]! = event) :
    Replay initial.rip (continuation initial) u [event] t := by
  have run := retire (u := u) entry i frame live here effect
  rwa [observed] at run

theorem register_move {g : Grants} {extent : Nat} {initial u : Cpu} (entry : Entry g extent initial)
    (frame : AuthorityFrame initial u.mem) (i j : Site) (live : u.ms = none)
    (here : u.rip = sitePC initial.rip i) (dst src : GPR) (n : Nat)
    (op : instructions[i]! = ⟨.mov .q (.reg dst) (.reg src), n⟩)
    (next : offsets[i]! + n = offsets[j]!) :
    Replay initial.rip (continuation initial) u [plain initial i]
      (registerAt u dst (u.regs.get src) (sitePC initial.rip j)) := by
  apply run_site entry frame i live here
  · rw [op, step_mov_reg_reg .q dst src live, here, adjacent _ i j n next]
    simp [registerAt, Cpu.getReg]
  · simp [plain, observe, op, here, Discv5.Action.X86_64.observe]

def copiedArgs (s : Cpu) : Cpu :=
  let u := withGap s
  let u := registerAt u .r15 s.regs.rdi (sitePC s.rip 8)
  let u := registerAt u .rbx s.regs.rsi (sitePC s.rip 9)
  registerAt u .rbp s.regs.rdx (sitePC s.rip 10)

theorem immediate_move {g : Grants} {extent : Nat} {initial u : Cpu} (entry : Entry g extent initial)
    (frame : AuthorityFrame initial u.mem) (i j : Site) (live : u.ms = none)
    (here : u.rip = sitePC initial.rip i) (dst : GPR) (value : Address) (n : Nat)
    (op : instructions[i]! = ⟨.mov .d (.reg dst) (.imm value), n⟩)
    (next : offsets[i]! + n = offsets[j]!)
    (exactValue : Value.trunc .d value = value) :
    Replay initial.rip (continuation initial) u [plain initial i]
      (registerAt u dst value (sitePC initial.rip j)) := by
  apply run_site entry frame i live here
  · rw [op, step_mov_reg_imm .d dst value live, here, adjacent _ i j n next]
    simp only [registerAt, Value.writeView, exactValue]
  · simp [plain, observe, op, here, Discv5.Action.X86_64.observe]

def beforeAction (s : Cpu) : Cpu :=
  let a := registerAt (copiedArgs s) .rsi kind (sitePC s.rip 11)
  registerAt a .rdx (BitVec.ofNat 64 length) (sitePC s.rip 12)

def actionEntryState (s : Cpu) : Cpu :=
  let u := beforeAction s
  {u with
    regs := u.regs.set .rsp (spillAddress s 8)
    mem := u.mem.writeSize .q (spillAddress s 8) (actionResume s.rip)
    rip := actionPC s.rip}

def enterTrace (s : Cpu) : List Access :=
  spillTrace s 6 ++ [plain s 6, plain s 7, plain s 8, plain s 9, plain s 10, plain s 11,
    writeAccess s 12 (spillAddress s 8)]

theorem prepare {g : Grants} {actual : Nat} {s : Cpu} (entry : Entry g actual s) :
    Replay s.rip (continuation s) s (enterTrace s) (actionEntryState s) := by
  let frame := private_frame entry 6 (by decide)
  let a := registerAt (withGap s) .r15 s.regs.rdi (sitePC s.rip 8)
  let b := registerAt a .rbx s.regs.rsi (sitePC s.rip 9)
  let c := copiedArgs s
  let d := registerAt c .rsi kind (sitePC s.rip 11)
  have h7 := register_move (u := withGap s) entry frame 7 8 entry.running rfl .r15 .rdi 3 rfl rfl
  have h8 := register_move (u := a) entry frame 8 9 entry.running rfl .rbx .rsi 3 rfl rfl
  have h9 := register_move (u := b) entry frame 9 10 entry.running rfl .rbp .rdx 3 rfl rfl
  have h10 := immediate_move (u := c) entry frame 10 11 entry.running rfl .rsi 3 5 rfl rfl rfl
  have h11 := immediate_move (u := d) entry frame 11 12 entry.running rfl .rdx 56 5 rfl rfl rfl
  have exec : canonical (actionPC s.rip) = true := by
    have inside := offset_in (entry.codeValid (actionCode s) (by simp [imageRegions])) (show 0 < (actionCode s).size by change 0 < 100; decide)
    rw [show (actionCode s).base + BitVec.ofNat 64 0 = actionPC s.rip from BitVec.add_zero _] at inside
    exact (entry.codeGrant (actionCode s) (by simp [imageRegions]) _ inside).2
  have target : (beforeAction s).rip + BitVec.ofNat 64 5 + (-3878#64) = actionPC s.rip :=
    action_target s.rip
  have branch : step instructions[12]! (beforeAction s) = actionEntryState s := by
    change step ⟨.call (.rel (-3878#64)), 5⟩ (beforeAction s) = _
    refine (step_call_rel (s := beforeAction s) (len := 5) (-3878#64) entry.running (target.symm ▸ exec)).trans ?_
    change { beforeAction s with
      mem := (beforeAction s).mem.writeSize .q (spillAddress s 7 - 8#64) ((beforeAction s).rip + 5#64)
      regs := (beforeAction s).regs.set .rsp (spillAddress s 7 - 8#64)
      rip := (beforeAction s).rip + 5#64 + (-3878#64) } = _
    have advance : (beforeAction s).rip + 5#64 = actionResume s.rip := adjacent _ 12 13 5 rfl
    rw [target, advance, spill_one_less]
    rfl
  have h12 := run_site (u := beforeAction s) entry frame 12 entry.running rfl
    (writeAccess s 12 (spillAddress s 8)) branch (by
      change (⟨sitePC s.rip 12, 5, none, some (spillAddress s 7 - 8#64, 8)⟩ : Access) = _
      rw [spill_one_less]
      rfl)
  exact (prologue entry).append (h7.append (h8.append (h9.append (h10.append (h11.append h12)))))

end Discv5.EmitDone.X86_64
