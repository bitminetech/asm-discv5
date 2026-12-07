import Proofs.Discv5ActionX86_64Stack
import X86.Theorems

namespace Discv5.Action.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (withGap read_word_unchanged immediate_sub offset_in)

set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

abbrev Site := Fin 35

def sitePC (base : Address) (i : Site) : Address := base + BitVec.ofNat 64 offsets[i]!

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
  · simp [plain, observe, op, here]

theorem load_word {g : Grants} {extent : Nat} {initial u : Cpu} (entry : Entry g extent initial)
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
  · simp [readAccess, plain, observe, op, here, adjacent _ i j n next, address]

def available (s : Cpu) : Nat := capacity s - bufferHeader - used s

theorem buffer_valid {g : Grants} {extent : Nat} {s : Cpu} (entry : Entry g extent s) : (loan s).Valid := by
  unfold loan
  rw [entry.capacityHeader]
  exact entry.bufferValid

theorem header_fit {g : Grants} {extent : Nat} {s : Cpu} (entry : Entry g extent s) :
    bufferHeader + used s ≤ capacity s := by rw [entry.capacityHeader]; exact entry.usedFits

theorem scratch_span {g : Grants} {extent : Nat} {s : Cpu} (entry : Entry g extent s) :
    Span (scratchLoan s) (scratchField s) 8 := by
  have scratchValid : (scratchLoan s).Valid := by
    have possible := entry.contextValid
    have noOverflow : s.regs.rdi.toNat + 16 < 2 ^ 64 := by omega
    change (s.regs.rdi + 16#64).toNat + 8 ≤ 2 ^ 64
    rw [BitVec.toNat_add]
    change (s.regs.rdi.toNat + 16) % 2 ^ 64 + 8 ≤ 2 ^ 64
    rw [Nat.mod_eq_of_lt noOverflow]
    omega
  simpa [scratchLoan] using group_span scratchValid (off := 0) (n := 8) (by change 0 + 8 ≤ 8; decide)

theorem count_span {g : Grants} {extent : Nat} {s : Cpu} (entry : Entry g extent s) :
    Span (loan s) (countField s) 8 := by
  have h := header_fit entry
  exact group_span (buffer_valid entry) (off := 16) (n := 8) (by change 24 ≤ capacity s; unfold bufferHeader at h; omega)

theorem capacity_span {g : Grants} {extent : Nat} {s : Cpu} (entry : Entry g extent s) :
    Span (loan s) (buffer s) 8 := by
  have h := header_fit entry
  have fits : 0 + 8 ≤ (loan s).size := by change 8 ≤ capacity s; unfold bufferHeader at h; omega
  simpa [loan] using group_span (buffer_valid entry) fits

def copiedArgs (s : Cpu) : Cpu :=
  let u := withGap s
  let u := registerAt u .r15 s.regs.rdi (sitePC s.rip 8)
  let u := registerAt u .rbx s.regs.rsi (sitePC s.rip 9)
  registerAt u .rbp s.regs.rdx (sitePC s.rip 10)

def readHeader (s : Cpu) : Cpu :=
  let u := copiedArgs s
  let u := registerAt u .r12 (buffer s) (sitePC s.rip 11)
  let u := registerAt u .rcx (s.mem.readSize .q (countField s)) (sitePC s.rip 12)
  registerAt u .rdx (s.mem.readSize .q (buffer s)) (sitePC s.rip 13)

def headerTrace (s : Cpu) : List Access :=
  [plain s 7, plain s 8, plain s 9,
   readAccess s 10 (scratchField s), readAccess s 11 (countField s), readAccess s 12 (buffer s)]

theorem read_header {g : Grants} {extent : Nat} {s : Cpu} (entry : Entry g extent s) :
    Replay s.rip (continuation s) (withGap s) (headerTrace s) (readHeader s) := by
  let u7 := withGap s
  let u8 := registerAt u7 .r15 s.regs.rdi (sitePC s.rip 8)
  let u9 := registerAt u8 .rbx s.regs.rsi (sitePC s.rip 9)
  let u10 := copiedArgs s
  let u11 := registerAt u10 .r12 (buffer s) (sitePC s.rip 11)
  let u12 := registerAt u11 .rcx (s.mem.readSize .q (countField s)) (sitePC s.rip 12)
  have frame := private_frame entry 6 (by decide)
  have unchanged (a : Address) (span : ∀ i < 8, ¬ (stack s).Contains (a + BitVec.ofNat 64 i)) :
      u10.mem.readSize .q a = s.mem.readSize .q a :=
    read_word_unchanged a fun i hi => spill_outside entry 6 (by decide) (span i hi)
  have field := unchanged (scratchField s) fun i hi hit => (entry.stackApart _ hit).2.2.1 (scratch_span entry i hi)
  have count := unchanged (countField s) fun i hi hit => (entry.stackApart _ hit).2.2.2.1 (count_span entry i hi)
  have cap := unchanged (buffer s) fun i hi hit => (entry.stackApart _ hit).2.2.2.1 (capacity_span entry i hi)
  have e7 := register_move (u := u7) entry frame 7 8 entry.running rfl .r15 .rdi 3 rfl rfl
  have e8 := register_move (u := u8) entry frame 8 9 entry.running rfl .rbx .rsi 3 rfl rfl
  have e9 := register_move (u := u9) entry frame 9 10 entry.running rfl .rbp .rdx 3 rfl rfl
  have e10 := load_word (u := u10) entry frame 10 11 entry.running rfl .r12 {base := some .r15, disp := 16}
    4 rfl rfl rfl (scratchField s) (buffer s) (by simp [Ea.addr, Ea.offset, u10, copiedArgs, registerAt, scratchField, Regs.get, Regs.set]) field
  have e11 := load_word (u := u11) entry frame 11 12 entry.running rfl .rcx {base := some .r12, disp := 16}
    5 rfl rfl rfl (countField s) _ (by simp [Ea.addr, Ea.offset, u11, registerAt, countField, Regs.get, Regs.set]) count
  have e12 := load_word (u := u12) entry frame 12 13 entry.running rfl .rdx {base := some .r12}
    4 rfl rfl rfl (buffer s) _ (by simp [Ea.addr, Ea.offset, u12, u11, registerAt, Regs.get, Regs.set]) cap
  exact e7.append (e8.append (e9.append (e10.append (e11.append e12))))

end Discv5.Action.X86_64
