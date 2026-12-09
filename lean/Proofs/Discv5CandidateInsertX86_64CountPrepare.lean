import Proofs.Discv5CandidateInsertX86_64CountOps

namespace Discv5.CandidateInsert.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillAddress)
set_option maxRecDepth 5000
set_option linter.unusedSimpArgs false

def countTrace (initial : Cpu) : List Access :=
  [⟨sitePC initial.rip 56, 4, some (countAddress initial, 8), none⟩,
   event initial.rip 57, event initial.rip 58, event initial.rip 59, event initial.rip 60]

def clampedWord (v : Val) : Val :=
  let next := v + 1#64
  if (!next.ult 16#64 && !(next == 16#64)) then 16#64 else next

structure CountReady (initial s : Cpu) (n : Val) : Prop where
  cursor : MutableCursor initial 61 s
  stackPtr : s.regs.rsp = spillAddress initial 7
  scratchReg : s.regs.r15 = scratch initial
  lookupReg : s.regs.rbx = lookup initial
  value : s.regs.rax = clampedWord n

theorem prepareCount {a : Authority} {initial s : Cpu} (entry : Entry a initial)
    (cursor : MutableCursor initial 56 s) (stack : s.regs.rsp = spillAddress initial 7)
    (scratch : s.regs.r15 = scratch initial) (lookupReg : s.regs.rbx = lookup initial) :
    ∃ t, Replay initial.rip (continuation initial) s (countTrace initial) t ∧
      CountReady initial t (s.mem.readSize .q (countAddress initial)) ∧ t.mem = s.mem := by
  let u := retire 56 s
  have e56 := loadCount s cursor.live
  have obs56 : observe s (instructionAt 56) = ⟨sitePC initial.rip 56, 4, some (countAddress initial, 8), none⟩ := by
    have op : instructionAt 56 = ⟨.mov .q (.reg .rax) (.mem (relative .rbx 48)), 4⟩ := by decide +kernel
    rw [op]
    simp [observe, relative, Ea.addr, Ea.offset, Regs.get, cursor.pc, lookupReg, countAddress]
  have p56 := e56.atMutableSite entry cursor rfl (cursor.pc ▸ site_add _ 56 57 4 (by decide)) obs56
  let v := retire 57 u
  have e57 := incrementCount u p56.2.live
  have p57 := e57.atMutableSite entry p56.2 rfl (p56.2.pc ▸ site_add _ 57 58 3 (by decide))
    (congrArg (fun p => (⟨p, 3, none, none⟩ : Access)) p56.2.pc)
  have p58 := p57.2.immAt (j := 59) entry .rcx 16 5 rfl (by decide)
  let w := movePC v .rcx (Value.trunc .d 16) (sitePC initial.rip 59)
  let x := retire 59 w
  have e59 := compareCount w p58.2.live
  have p59 := e59.1.atMutableSite entry p58.2 rfl (p58.2.pc ▸ site_add _ 59 60 3 (by decide))
    (congrArg (fun p => (⟨p, 3, none, none⟩ : Access)) p58.2.pc)
  let y := retire 60 x
  have e60 := selectCount x p59.2.live
  have p60 := e60.atMutableSite entry p59.2 rfl (p59.2.pc ▸ site_add _ 60 61 4 (by decide))
    (congrArg (fun p => (⟨p, 4, none, none⟩ : Access)) p59.2.pc)
  have rax : w.regs.rax = s.mem.readSize .q (countAddress initial) + 1#64 := by
    change v.regs.rax = _
    rw [e57.regs, e56.regs, lookupReg]
    rfl
  have rcx : w.regs.rcx = 16#64 := by simp [w, movePC, Cpu.setReg, Cpu.setRip, Regs.set, Value.trunc, Size.mask]
  have chosen : y.regs.rax = clampedWord (s.mem.readSize .q (countAddress initial)) := by
    rw [e60.regs]
    change (if Cc.a.eval x.flags then x.regs.rcx else x.regs.rax) = _
    rw [e59.1.regs, rax, rcx]
    have cf : x.flags.cf = w.regs.rax.ult w.regs.rcx := e59.2.1
    have zf : x.flags.zf = (w.regs.rax == w.regs.rcx) := e59.2.2
    simp only [Cc.eval, cf, zf, rax, rcx, clampedWord]
  refine ⟨y, p56.1.append (p57.1.append (p58.1.append (p59.1.append p60.1))), ⟨p60.2, ?_, ?_, ?_, chosen⟩, ?_⟩
  · rw [e60.regs, e59.1.regs]; change v.regs.rsp = _; rw [e57.regs, e56.regs]; exact stack
  · rw [e60.regs, e59.1.regs]; change v.regs.r15 = _; rw [e57.regs, e56.regs]; exact scratch
  · rw [e60.regs, e59.1.regs]; change v.regs.rbx = _; rw [e57.regs, e56.regs]; exact lookupReg
  · rw [e60.mem, e59.1.mem]; change v.mem = _; rw [e57.mem, e56.mem]

end Discv5.CandidateInsert.X86_64
