import Proofs.Discv5EmitFoundX86_64Stack
import X86.Theorems

namespace Discv5.EmitFound.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (withGap spillAddress offset_in spill_one_less)

attribute [local irreducible] byteList

set_option maxRecDepth 8000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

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
  · simp [readAccess, plain, observe, Discv5.Action.X86_64.observe, op, here, adjacent _ i j n next, address]

def scratchSaved (s : Cpu) : Cpu := registerAt (withGap s) .r15 s.regs.rdi (sitePC s.rip 8)
def stateLoaded (s : Cpu) : Cpu := registerAt (scratchSaved s) .rbx (byteList s) (sitePC s.rip 9)
def lengthLoaded (s : Cpu) : Cpu := registerAt (stateLoaded s) .rbp (s.mem.readSize .q (lengthField s)) (sitePC s.rip 10)
def adjusted (s : Cpu) : Cpu := registerAt (lengthLoaded s) .rdx
  (s.mem.readSize .q (lengthField s) + 63#64) (sitePC s.rip 11)
def alignedLength (s : Cpu) : Cpu :=
  let a := adjusted s
  let v := BitVec.ofNat 64 (length (cachedLength s))
  {registerAt a .rdx v (sitePC s.rip 12) with
    flags := Flags.logic .q v (a.oracle.bits a.oracle.cursor) a.flags
    oracle := {a.oracle with cursor := a.oracle.cursor + 1}}
def beforeAction (s : Cpu) : Cpu := registerAt (alignedLength s) .rsi kind (sitePC s.rip 13)

def actionEntryState (s : Cpu) : Cpu :=
  let u := beforeAction s
  {u with
    regs := u.regs.set .rsp (spillAddress s 8)
    mem := u.mem.writeSize .q (spillAddress s 8) (actionResume s.rip)
    rip := actionPC s.rip}

def enterTrace (s : Cpu) : List Access :=
  spillTrace s 6 ++ [plain s 6, plain s 7, plain s 8, readAccess s 9 (lengthField s),
    plain s 10, plain s 11, plain s 12, writeAccess s 13 (spillAddress s 8)]

theorem record_length_mask (n : Nat) (fit : n ≤ EthLib.Networking.Enr.MAX_RECORD_SIZE) :
    ((BitVec.ofNat 64 n + 63#64) &&& (-8#64)) = BitVec.ofNat 64 (length n) := by
  have finite : ∀ x : Fin 301,
      ((BitVec.ofNat 64 x.val + 63#64) &&& (-8#64)) = BitVec.ofNat 64 (length x.val) := by decide +kernel
  exact finite ⟨n, Nat.lt_succ_of_le fit⟩

theorem record_length_bounds (n : Nat) : 56 + n ≤ length n ∧ length n ≤ 63 + n ∧ length n % 8 = 0 := by
  unfold length dataOffset
  omega

theorem request_size {g : Grants} {actual : Nat} {s : Cpu} (entry : Entry g actual s) :
    Discv5.Action.X86_64.size (actionEntryState s) = length (cachedLength s) := by
  change (BitVec.ofNat 64 (length (cachedLength s))).toNat = _
  have limit : cachedLength s ≤ 300 := entry.lengthLimit
  have bound := (record_length_bounds (cachedLength s)).2.1
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem prepare {g : Grants} {actual : Nat} {s : Cpu} (entry : Entry g actual s) :
    Replay s.rip (continuation s) s (enterTrace s) (actionEntryState s) := by
  let frame := private_frame entry 6 (by decide)
  have h7 := register_move (u := withGap s) entry frame 7 8 entry.running rfl .r15 .rdi 3 rfl rfl
  have h8 : Replay s.rip (continuation s) (scratchSaved s) [plain s 8] (stateLoaded s) := by
    apply run_site (u := scratchSaved s) entry frame 8 entry.running rfl
    · change step ⟨.lea .q .rbx {base := some .r15, disp := 0x29c0}, 7⟩ (scratchSaved s) = _
      rw [step_lea (s := scratchSaved s) (len := 7) .q .rbx ({base := some .r15, disp := 0x29c0} : Ea) entry.running rfl]
      rw [show (scratchSaved s).rip = sitePC s.rip 8 from rfl, adjacent _ 8 9 7 rfl]
      simp [stateLoaded, byteList, registerAt, Ea.offset, scratchSaved, Regs.get, Regs.set]
    · rfl
  have h9Value : (stateLoaded s).mem.readSize .q (lengthField s) = s.mem.readSize .q (lengthField s) := by
    apply Discv5.Bucket.X86_64.read_word_unchanged _
    intro j fits
    apply spill_outside entry 6 (by decide)
    intro hit
    have valid : (headerLoan s).Valid := entry.readValid (headerLoan s) (by simp)
    have owned := offset_in valid (i := 8 + j) (show 8 + j < (headerLoan s).size by change 8 + j < 16; omega)
    have equal : (headerLoan s).base + BitVec.ofNat 64 (8 + j) = lengthField s + BitVec.ofNat 64 j := by
      simp only [headerLoan, lengthField, offsetField, ← BitVec.ofNat_add, BitVec.add_assoc]
      have eqn : 8 + (8 + j) = 16 + j := by omega
      rw [eqn]
    exact (entry.stacksApart (headerLoan s) (by simp [readRegions])).1 _ (equal ▸ owned) hit
  have frame9 : AuthorityFrame s (stateLoaded s).mem := frame
  have h9 : Replay s.rip (continuation s) (stateLoaded s) [readAccess s 9 (lengthField s)] (lengthLoaded s) := by
    apply load_word (u := stateLoaded s) entry frame9 9 10 entry.running rfl .rbp
      {base := some .rbx, disp := 16} 4 rfl rfl rfl (lengthField s) (s.mem.readSize .q (lengthField s))
    · have addr (u : Cpu) (pc : Address) :
          ({base := some .rbx, disp := 16} : Ea).addr u pc = u.regs.rbx + 16#64 := by
        simp [Ea.addr, Ea.offset, Regs.get]
      rw [addr, show (stateLoaded s).regs.rbx = byteList s from rfl]
      rfl
    · exact h9Value
  have h10 : Replay s.rip (continuation s) (lengthLoaded s) [plain s 10] (adjusted s) := by
    apply run_site (u := lengthLoaded s) entry frame 10 entry.running rfl
    · change step ⟨.lea .q .rdx {base := some .rbp, disp := 63}, 4⟩ (lengthLoaded s) = _
      rw [step_lea (s := lengthLoaded s) (len := 4) .q .rdx ({base := some .rbp, disp := 63} : Ea) entry.running rfl]
      rw [show (lengthLoaded s).rip = sitePC s.rip 10 from rfl, adjacent _ 10 11 4 rfl]
      simp [adjusted, registerAt, Ea.offset, lengthLoaded, Regs.get, Regs.set]
    · rfl
  have masked : (adjusted s).regs.rdx &&& (-8#64) = BitVec.ofNat 64 (length (cachedLength s)) := by
    have mt := record_length_mask (cachedLength s) entry.lengthLimit
    rw [show BitVec.ofNat 64 (cachedLength s) = s.mem.readSize .q (lengthField s) by
      unfold cachedLength
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]] at mt
    exact mt
  have nativeMask : step instructions[11]! (adjusted s) = alignedLength s := by
    change step ⟨.bin .and .q (.reg .rdx) (.imm (-8#64)), 4⟩ (adjusted s) = _
    let a := adjusted s
    have running : a.ms = none := entry.running
    have edge : a.rip + 4#64 = sitePC s.rip 12 := adjacent _ 11 12 4 rfl
    change step ⟨.bin .and .q (.reg .rdx) (.imm (-8#64)), 4⟩ a = _
    have value : a.regs.rdx &&& 18446744073709551608#64 = BitVec.ofNat 64 (length (cachedLength s)) := masked
    simp [step, Cpu.stopped, running, Cpu.getReg, Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
      Cpu.undefBit, Oracle.draw, Value.trunc, Value.writeView, Size.mask, wellFormed2, Operand.isMem,
      Regs.get, edge, value, alignedLength, registerAt, a]
    have erased (x : BitVec 64) : x &&& 18446744073709551615#64 = x := by
      change x &&& BitVec.allOnes 64 = x
      exact BitVec.and_allOnes (x := x)
    simp only [erased, value, a, and_self]
  have h11 := run_site (u := adjusted s) entry frame 11 entry.running rfl (plain s 11) nativeMask rfl
  have h12 := immediate_move (u := alignedLength s) entry frame 12 13 entry.running rfl .rsi 2 5 rfl rfl rfl
  have exec : canonical (actionPC s.rip) = true := by
    have inside := offset_in (entry.codeValid (actionCode s) (by simp [imageRegions])) (show 0 < (actionCode s).size by change 0 < 100; decide)
    rw [show (actionCode s).base + BitVec.ofNat 64 0 = actionPC s.rip from BitVec.add_zero _] at inside
    exact (entry.codeGrant (actionCode s) (by simp [imageRegions]) _ inside).2
  have target : (beforeAction s).rip + BitVec.ofNat 64 5 + (-3758#64) = actionPC s.rip :=
    action_target s.rip
  have branch : step instructions[13]! (beforeAction s) = actionEntryState s := by
    change step ⟨.call (.rel (-3758#64)), 5⟩ (beforeAction s) = _
    refine (step_call_rel (s := beforeAction s) (len := 5) (-3758#64) entry.running (target.symm ▸ exec)).trans ?_
    change { beforeAction s with
      mem := (beforeAction s).mem.writeSize .q (spillAddress s 7 - 8#64) ((beforeAction s).rip + 5#64)
      regs := (beforeAction s).regs.set .rsp (spillAddress s 7 - 8#64)
      rip := (beforeAction s).rip + 5#64 + (-3758#64) } = _
    have advance : (beforeAction s).rip + 5#64 = actionResume s.rip := adjacent _ 13 14 5 rfl
    rw [target, advance, spill_one_less]
    rfl
  have h13 := run_site (u := beforeAction s) entry frame 13 entry.running rfl
    (writeAccess s 13 (spillAddress s 8)) branch (by
      change (⟨sitePC s.rip 13, 5, none, some (spillAddress s 7 - 8#64, 8)⟩ : Access) = _
      rw [spill_one_less]
      rfl)
  exact (prologue entry).append (h7.append (h8.append (h9.append (h10.append (h11.append (h12.append h13))))))

end Discv5.EmitFound.X86_64
