import Proofs.Discv5WakeupX86_64
import X86.Theorems

namespace Discv5.Wakeup.X86_64

open X86 Discv5.Baseline

structure SystemPreserved (s t : Cpu) : Prop where
  direction : t.flags.df = s.flags.df
  fs : t.fsBase = s.fsBase
  gs : t.gsBase = s.gsBase
  oracle : t.oracle.bits = s.oracle.bits

theorem SystemPreserved.trans {s t u : Cpu}
    (first : SystemPreserved s t) (second : SystemPreserved t u) : SystemPreserved s u :=
  ⟨second.direction.trans first.direction, second.fs.trans first.fs, second.gs.trans first.gs,
    second.oracle.trans first.oracle⟩

structure Cursor (base stop : Address) (i : Site) (s : Cpu) : Prop where
  image : ImageLoaded base s.mem
  live : s.ms = none
  pc : s.rip = sitePC base i
  internal : ∀ i : Site, sitePC base i ≠ stop

theorem Replay.append {base stop : Address} {s mid t : Cpu} {head tail : List Access}
    (headRun : Replay base stop s head mid) (suffix : Replay base stop mid tail t) :
    Replay base stop s (head ++ tail) t := by
  induction headRun with
  | done => exact suffix
  | next live pc fetch _ ih => exact .next live pc fetch (ih suffix)

theorem Cursor.one {base stop : Address} {s t : Cpu} {i : Site}
    (cursor : Cursor base stop i s) {event : Access}
    (effect : step instructions[i.val]! s = t) (observed : observe s instructions[i.val]! = event) :
    Replay base stop s [event] t := by
  rw [← effect, ← observed]
  exact .next cursor.live (cursor.pc ▸ cursor.internal i) (fetched cursor.image i cursor.pc) (.done _)

theorem Cursor.advance {base stop : Address} {s t : Cpu} {i j : Site}
    (cursor : Cursor base stop i s) (mem : t.mem = s.mem) (live : t.ms = s.ms)
    (next : t.rip = sitePC base j) : Cursor base stop j t :=
  ⟨mem ▸ cursor.image, live.trans cursor.live, next, cursor.internal⟩

def plain (base : Address) (i : Site) : Access := ⟨sitePC base i, instructions[i.val]!.len, none, none⟩
def reading (base : Address) (i : Site) (addr : Address) (width : Nat) : Access :=
  {plain base i with read := some (addr, width)}
def writing (base : Address) (i : Site) (addr : Address) (width : Nat) : Access :=
  {plain base i with write := some (addr, width)}

def update (s : Cpu) (reg : GPR) (value pc : Address) : Cpu :=
  {s with regs := s.regs.set reg value, rip := pc}

theorem adjacent (base : Address) (i j : Site) (len : Nat)
    (offset : offsets[i.val]! + len = offsets[j.val]!) :
    sitePC base i + BitVec.ofNat 64 len = sitePC base j := by
  unfold sitePC
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, offset]

theorem displaced (base : Address) (i j : Site) (len : Nat) (delta : Address)
    (offset : BitVec.ofNat 64 (offsets[i.val]! + len) + delta = BitVec.ofNat 64 offsets[j.val]!) :
    sitePC base i + BitVec.ofNat 64 len + delta = sitePC base j := by
  unfold sitePC
  rw [BitVec.add_assoc base (BitVec.ofNat 64 offsets[i.val]!) (BitVec.ofNat 64 len), ← BitVec.ofNat_add, BitVec.add_assoc, offset]

theorem Cursor.move {base stop : Address} {s : Cpu} {i j : Site}
    (cursor : Cursor base stop i s) (dst src : GPR) (len : Nat)
    (code : instructions[i.val]! = ⟨.mov .q (.reg dst) (.reg src), len⟩)
    (next : offsets[i.val]! + len = offsets[j.val]!) :
    let t := update s dst (s.regs.get src) (sitePC base j)
    Replay base stop s [plain base i] t ∧ Cursor base stop j t := by
  have effect : step instructions[i.val]! s = update s dst (s.regs.get src) (sitePC base j) := by
    rw [code, step_mov_reg_reg .q dst src cursor.live, cursor.pc, adjacent _ i j len next]
    simp [update, Cpu.getReg]
  refine ⟨cursor.one effect ?_, cursor.advance rfl rfl rfl⟩
  simp [plain, observe, code, cursor.pc, Discv5.Action.X86_64.observe]

theorem Cursor.immediate {base stop : Address} {s : Cpu} {i j : Site}
    (cursor : Cursor base stop i s) (dst : GPR) (v : Address) (len : Nat)
    (code : instructions[i.val]! = ⟨.mov .d (.reg dst) (.imm v), len⟩)
    (next : offsets[i.val]! + len = offsets[j.val]!) (exactValue : Value.trunc .d v = v) :
    let t := update s dst v (sitePC base j)
    Replay base stop s [plain base i] t ∧ Cursor base stop j t := by
  have effect : step instructions[i.val]! s = update s dst v (sitePC base j) := by
    rw [code, step_mov_reg_imm .d dst v cursor.live, cursor.pc, adjacent _ i j len next]
    simp only [update, Value.writeView, exactValue]
  refine ⟨cursor.one effect ?_, cursor.advance rfl rfl rfl⟩
  simp [plain, observe, code, cursor.pc, Discv5.Action.X86_64.observe]

theorem Cursor.load {base stop : Address} {s : Cpu} {i j : Site}
    (cursor : Cursor base stop i s) (dst : GPR) (ea : Ea) (len : Nat) (address : Address)
    (code : instructions[i.val]! = ⟨.mov .q (.reg dst) (.mem ea), len⟩)
    (next : offsets[i.val]! + len = offsets[j.val]!) (unlocked : ea.lock = false)
    (whereRead : ea.addr s (s.rip + BitVec.ofNat 64 len) = address) :
    let t := update s dst (s.mem.readSize .q address) (sitePC base j)
    Replay base stop s [reading base i address 8] t ∧ Cursor base stop j t := by
  have effect : step instructions[i.val]! s =
      update s dst (s.mem.readSize .q address) (sitePC base j) := by
    rw [code, step_mov_reg_mem .q dst ea cursor.live unlocked, whereRead, cursor.pc, adjacent _ i j len next]
    simp [update, Value.writeView]
  refine ⟨cursor.one effect ?_, cursor.advance rfl rfl rfl⟩
  simp only [reading, plain, code, observe, Discv5.Action.X86_64.observe]
  rw [whereRead, cursor.pc]

theorem Cursor.branch {base stop : Address} {s : Cpu} {i j k : Site}
    (cursor : Cursor base stop i s) (cond : Cc) (delta : Address) (len : Nat)
    (code : instructions[i.val]! = ⟨.jcc cond delta, len⟩)
    (fall : offsets[i.val]! + len = offsets[k.val]!)
    (target : BitVec.ofNat 64 (offsets[i.val]! + len) + delta = BitVec.ofNat 64 offsets[j.val]!)
    (valid : canonical (sitePC base j) = true) :
    let next := if cond.eval s.flags then j else k
    let t := s.setRip (sitePC base next)
    Replay base stop s [plain base i] t ∧ Cursor base stop next t := by
  have nextSite := adjacent base i k len fall
  have branchSite := displaced base i j len delta target
  have can : cond.eval s.flags = true → canonical (s.rip + BitVec.ofNat 64 len + delta) = true := by
    intro _
    rw [cursor.pc, branchSite]
    exact valid
  have effect : step instructions[i.val]! s = s.setRip (sitePC base (if cond.eval s.flags then j else k)) := by
    rw [code, step_jcc cond delta cursor.live can, cursor.pc, branchSite, nextSite]
    split <;> rfl
  refine ⟨cursor.one effect ?_, cursor.advance rfl rfl rfl⟩
  simp [plain, observe, code, cursor.pc, Discv5.Action.X86_64.observe]

end Discv5.Wakeup.X86_64
