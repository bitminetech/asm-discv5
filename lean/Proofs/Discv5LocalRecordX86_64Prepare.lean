import Proofs.Discv5LocalRecordX86_64Stack
import X86.Theorems

namespace Discv5.LocalRecord.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (withGap spills offset_in read_word_unchanged)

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

theorem run_site {g : Grants} {initial u t : Cpu} (entry : Entry g initial)
    (frame : AuthorityFrame initial u.mem) (i : Site) (live : u.ms = none)
    (here : u.rip = sitePC initial.rip i) (event : Access)
    (effect : step instructions[i]! u = t) (observed : observe u instructions[i]! = event) :
    Replay initial.rip (continuation initial) u [event] t := by
  have run := retire (u := u) entry i frame live here effect
  rwa [observed] at run

theorem register_move {g : Grants} {initial u : Cpu} (entry : Entry g initial)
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

theorem load_word {g : Grants} {initial u : Cpu} (entry : Entry g initial)
    (frame : AuthorityFrame initial u.mem) (i j : Site) (live : u.ms = none)
    (here : u.rip = sitePC initial.rip i) (dst : GPR) (source : Ea) (n : Nat)
    (op : instructions[i]! = ⟨.mov .q (.reg dst) (.mem source), n⟩)
    (next : offsets[i]! + n = offsets[j]!) (unlocked : source.lock = false)
    (a value : Address) (address : source.addr u (sitePC initial.rip j) = a)
    (loaded : u.mem.readSize .q a = value) :
    Replay initial.rip (continuation initial) u [readAccess initial i a]
      (registerAt u dst value (sitePC initial.rip j)) := by
  apply run_site entry frame i live here
  · rw [op, step_mov_reg_mem .q dst source live unlocked, here, adjacent _ i j n next, address, loaded]
    simp [registerAt]
  · simp [readAccess, plain, observe, Discv5.Action.X86_64.observe, op, here, adjacent _ i j n next, address]

theorem immediate_move {g : Grants} {initial u : Cpu} (entry : Entry g initial)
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

def withState (s : Cpu) : Cpu := registerAt (withGap s) .rbx (stateRoot s) (sitePC s.rip 8)
def withBuffer (s : Cpu) : Cpu := registerAt (withState s) .rbp (bufferRoot s) (sitePC s.rip 9)
def failureCode (s : Cpu) : Cpu := registerAt (withBuffer s) .rax 1 (sitePC s.rip 10)
def readLength (s : Cpu) : Cpu := registerAt (failureCode s) .r12 (s.mem.readSize .q (lengthField s)) (sitePC s.rip 11)
def readBuffer (s : Cpu) : Cpu := registerAt (readLength s) .rcx (s.mem.readSize .q (bufferRoot s)) (sitePC s.rip 12)

def prepareTrace (s : Cpu) : List Access :=
  spillTrace s 6 ++ [plain s 6] ++
    [plain s 7, plain s 8, plain s 9, readAccess s 10 (lengthField s), readAccess s 11 (bufferRoot s)]

theorem spill_read {g : Grants} {s : Cpu} (entry : Entry g s) {r : Region}
    (owned : r ∈ sources s) (width : r.size = 8) :
    (spills s 6).readSize .q r.base = s.mem.readSize .q r.base := by
  apply read_word_unchanged
  intro i hi
  have inside := offset_in (entry.inputValid r owned) (by omega : i < r.size)
  apply spill_outside entry 6 (by decide)
  apply entry.stackApart r _ _ inside
  simp [owned]

theorem prepare {g : Grants} {s : Cpu} (entry : Entry g s) :
    Replay s.rip (continuation s) s (prepareTrace s) (readBuffer s) := by
  have frame := private_frame entry 6 (by decide)
  have p7 := register_move (u := withGap s) entry frame 7 8 entry.running rfl .rbx .rdi 3 rfl rfl
  have p8 := register_move (u := withState s) entry frame 8 9 entry.running rfl .rbp .rsi 3 rfl rfl
  have p9 := immediate_move (u := withBuffer s) entry frame 9 10 entry.running rfl .rax 1 5 rfl rfl rfl
  have l := spill_read entry (r := lengthLoan s) (by simp [sources]) rfl
  have z := spill_read entry (r := sizeLoan s) (by simp [sources]) rfl
  have p10 := load_word (u := failureCode s) entry frame 10 11 entry.running rfl .r12
    {base := some .rbx, disp := 184} 7 rfl rfl rfl (lengthField s) _ (by
      change stateRoot s + 0#64 + 184#64 = lengthField s
      rw [BitVec.add_zero]
      rfl) l
  have p11 := load_word (u := readLength s) entry frame 11 12 entry.running rfl .rcx
    {base := some .rbp, disp := 0} 4 rfl rfl rfl (bufferRoot s) _ (by
      change bufferRoot s + 0#64 + 0#64 = bufferRoot s
      simp only [BitVec.add_zero]) z
  exact (prologue entry).append (p7.append (p8.append (p9.append (p10.append p11))))

end Discv5.LocalRecord.X86_64
