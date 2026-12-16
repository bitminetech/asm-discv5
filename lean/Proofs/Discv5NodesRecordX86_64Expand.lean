import Proofs.Discv5NodesRecordX86_64Length

namespace Discv5.NodesRecord.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation platformState)
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

structure Effect (s t : Cpu) (regs : Regs) (n : Nat) : Prop where
  registers : t.regs = regs
  pc : t.rip = s.rip + BitVec.ofNat 64 n
  memory : t.mem = s.mem
  live : t.ms = none
  platform : platformState t = platformState s

private theorem and_full (v : Address) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes

local macro "simp_machine" h:ident : tactic => `(tactic|
  simp [step, Cpu.stopped, $h:term, Op.lockIllegal, wellFormed2, Operand.isMem,
    Operand.locked, Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.getReg, Cpu.setReg,
    Cpu.setFlags, Cpu.setRip, Cpu.undefBit, Regs.get, Regs.set, Value.trunc, Value.writeView,
    Size.mask, Flags.logic, Flags.fromResult, Flags.addResult, Flags.subResult, and_full,
    platformState])

set_option linter.unusedSimpArgs false in
theorem scan (s : Cpu) (live : s.ms = none) (hit : s.regs.rcx ≠ 0#64) :
    Effect s (step (instructionAt 17) s)
      {s.regs with r14 := BitVec.ofNat 64 (Value.bitScanReverse .q s.regs.rcx)} 4 := by
  change Effect s (step ⟨.bitcnt .bsr .q .r14 (.reg .rcx),4⟩ s) _ _
  constructor <;> simp_machine live <;>
    simp [bitScanStep,bitcntEncodable,show (Size.q != Size.b) = true from rfl,Cpu.undefBit,Cpu.setFlags,
      Cpu.setReg,Cpu.setRip,Regs.set,Flags.bitScan,Value.isZero,Value.trunc,Size.mask,and_full,hit,
      Value.writeView,platformState,live]

set_option linter.unusedSimpArgs false in
theorem round_up (s : Cpu) (live : s.ms = none) :
    Effect s (step (instructionAt 18) s) {s.regs with r14 := s.regs.r14 + 8#64} 4 := by
  change Effect s (step ⟨.bin .add .q (.reg .r14) (.imm 8),4⟩ s) _ _
  constructor <;> simp_machine live <;> simp [Flags.add,Flags.fromResult]

set_option linter.unusedSimpArgs false in
theorem shift (s : Cpu) (live : s.ms = none) :
    Effect s (step (instructionAt 19) s) {s.regs with r14 := s.regs.r14 >>> 3} 4 := by
  change Effect s (step ⟨.shift .shr .q (.reg .r14) (.imm8 3),4⟩ s) _ _
  have df (a b : Val) (f g h : Bool) :
      (Flags.shiftFlags .shr .q a b 3 f g h s.flags).df = s.flags.df := rfl
  constructor <;> simp_machine live <;> simp [Flags.shiftCount,df]

set_option linter.unusedSimpArgs false in
theorem increment (s : Cpu) (live : s.ms = none) :
    Effect s (step (instructionAt 20) s) {s.regs with r14 := s.regs.r14 + 1#64} 3 := by
  change Effect s (step ⟨.un .inc .q (.reg .r14),3⟩ s) _ _
  have df (v : Val) (f : Flags) : (Flags.inc .q v f).df = f.df := rfl
  constructor <;> simp_machine live <;> simp [df]

theorem Cursor.effect {initial s : Cpu} {i j : Site} {regs : Regs} {n : Nat}
    (entry : SaveEntry initial) (cursor : Cursor initial i s)
    (eff : Effect s (step (instructionAt i) s) regs n)
    (obs : observe s (instructionAt i) = ⟨s.rip,(instructionAt i).len,none,none⟩)
    (next : BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 n = BitVec.ofNat 64 offsets[j.val]!) :
    Replay initial.rip (continuation initial) s [event initial.rip i] (step (instructionAt i) s) ∧
    Cursor initial j (step (instructionAt i) s) := by
  refine ⟨cursor.instruction entry rfl (by rw [obs,cursor.pc]; rfl),?_,eff.live,?_⟩
  · rw [eff.pc,cursor.pc,site_add _ i j _ next]
  · rw [eff.memory]
    exact cursor.image

def longTrace (base : Address) := [event base 17,event base 18,event base 19,event base 20]

theorem expand_run {initial s : Cpu} {n : Address} (entry : SaveEntry initial)
    (cursor : Cursor initial 17 s) (data : s.regs.rcx = n) (long : 55 < n.toNat) :
    ∃ t, Replay initial.rip (continuation initial) s (longTrace initial.rip) t ∧
      Cursor initial 21 t ∧ t.mem = s.mem ∧ platformState t = platformState s ∧
      t.regs = {s.regs with r14 := BitVec.ofNat 64 (prefixWidth n)} := by
  have nz : s.regs.rcx ≠ 0#64 := by rw [data]; intro e; rw [e] at long; contradiction
  have a := scan s cursor.live nz
  obtain ⟨r17,ca⟩ := cursor.effect (j := 18) entry a rfl (by decide)
  have b := round_up _ ca.live
  obtain ⟨r18,cb⟩ := ca.effect (j := 19) entry b rfl (by decide)
  have c := shift _ cb.live
  obtain ⟨r19,cc⟩ := cb.effect (j := 20) entry c rfl (by decide)
  have d := increment _ cc.live
  obtain ⟨r20,cd⟩ := cc.effect (j := 21) entry d rfl (by decide)
  refine ⟨_,r17.append (r18.append (r19.append r20)),cd,?_,?_,?_⟩
  · rw [d.memory,c.memory,b.memory,a.memory]
  · rw [d.platform,c.platform,b.platform,a.platform]
  · rw [d.registers,c.registers,b.registers,a.registers,data]
    simp only [width n long]

end Discv5.NodesRecord.X86_64
