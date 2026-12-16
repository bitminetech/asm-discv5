import Proofs.Discv5NodesRecordX86_64ScanGuard

namespace Discv5.NodesRecord.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)
open Discv5.ChallengeFind.X86_64 (decRegister)

set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

def matchSite (word needle : Address) : Site := if word = needle then 62 else 60

def matchTrace (base ptr : Address) : List Access :=
  [⟨sitePC base 56,4,some (ptr,2),none⟩,event base 57,event base 58,event base 59]

def bumped (s : Cpu) (base ptr : Address) :=
  {s with regs := {s.regs with rdx := ptr+2#64},flags := Flags.add .q ptr 2 s.flags,rip := sitePC base 58}

def compared (s : Cpu) (base ptr word needle : Address) :=
  let a := movePC s .r8 word (sitePC base 57)
  let b := bumped a base ptr
  {b with flags := Flags.sub .q word needle b.flags, rip := sitePC base (matchSite word needle)}

theorem bump (s : Cpu) (base : Address) (live : s.ms = none) (pc : s.rip = sitePC base 57) :
    step (instructionAt 57) s = bumped s base s.regs.rdx := by
  change step ⟨.bin .add .q (.reg .rdx) (.imm 2),4⟩ s = _
  have edge := site_add base 57 58 4#64 rfl
  simp [step,Cpu.stopped,live,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.locked,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.setRip,
    Regs.get,Regs.set,Value.trunc_q,Value.writeView_q,Flags.addResult,bumped,pc,edge]

theorem compare_run {initial s : Cpu} {ptr word needle : Address} (entry : SaveEntry initial)
    (cursor : Cursor initial 56 s) (pointer : s.regs.rdx = ptr) (arg : s.regs.rax = needle)
    (data : half s.mem.read ptr = word) (target : canonical (sitePC initial.rip 62) = true) :
    Replay initial.rip (continuation initial) s (matchTrace initial.rip ptr) (compared s initial.rip ptr word needle) ∧
    Cursor initial (matchSite word needle) (compared s initial.rip ptr word needle) := by
  let a := movePC s .r8 word (sitePC initial.rip 57)
  let b := bumped a initial.rip ptr
  let c := {b with flags := Flags.sub .q word needle b.flags, rip := sitePC initial.rip 59}
  have load := cursor.movxAt (j := 57) entry .w .r8 (relative .rdx 0) 4 ptr (.inr rfl) rfl rfl
    (by simp [relative,Ea.addr,Ea.offset,Regs.get,pointer]) rfl
  dsimp only at load
  rw [show s.regs.get .r8 = s.regs.r8 from rfl,load_half,data] at load
  obtain ⟨r56,c57⟩ := load
  change Cursor initial 57 a at c57
  have inc : step (instructionAt 57) a = b := by
    rw [bump a _ c57.live c57.pc,show a.regs.rdx = ptr from pointer]
  have r57 := c57.instruction entry inc (show observe a (instructionAt 57) = event initial.rip 57 from rfl)
  have c58 : Cursor initial 58 b := ⟨rfl,cursor.live,cursor.image⟩
  have cmp : step (instructionAt 58) b = c := by
    change step ⟨.bin .cmp .q (.reg .r8) (.reg .rax),3⟩ b = _
    rw [step_cmp_reg_reg .q .r8 .rax c58.live,c58.pc,site_add _ 58 59 _ rfl]
    simp [Cpu.getReg,Regs.get,Value.trunc_q,show b.regs.rax = needle from arg,
      show b.regs.r8 = word from rfl,c]
  have r58 := c58.instruction entry cmp (show observe b (instructionAt 58) = event initial.rip 58 from rfl)
  have c59 : Cursor initial 59 c := ⟨rfl,cursor.live,cursor.image⟩
  have jump : step (instructionAt 59) c = compared s initial.rip ptr word needle := by
    have ok (_ : Cc.e.eval c.flags = true) : canonical (c.rip + BitVec.ofNat 64 2 + 5) = true := by
      rw [c59.pc,BitVec.add_assoc,site_add _ 59 62 _ rfl]
      exact target
    change step ⟨.jcc .e 5,2⟩ c = c.setRip (sitePC initial.rip (matchSite word needle))
    have eq : Cc.e.eval c.flags = (word == needle) := IPLAN.X86_64.sub_zf_q _ _ _
    rw [step_jcc .e 5 c59.live ok,eq,matchSite]
    by_cases h : word = needle
    · rw [if_pos (beq_iff_eq.mpr h),if_pos h,c59.pc,BitVec.add_assoc,site_add _ 59 62 _ rfl]
      rfl
    · rw [if_neg (fun e => h (beq_iff_eq.mp e)),if_neg h,c59.pc,site_add _ 59 60 _ rfl]
      rfl
  have r59 := c59.instruction entry jump (show observe c (instructionAt 59) = event initial.rip 59 from rfl)
  exact ⟨r56.append (r57.append (r58.append r59)),rfl,cursor.live,cursor.image⟩

def retryTrace (base : Address) := [event base 60,event base 61]

def retryState (s : Cpu) (base : Address) := decRegister s .rcx (sitePC base 54)

theorem retry_run {initial s : Cpu} (entry : SaveEntry initial)
    (cursor : Cursor initial 60 s) (target : canonical (sitePC initial.rip 54) = true) :
    Replay initial.rip (continuation initial) s (retryTrace initial.rip) (retryState s initial.rip) ∧
    Cursor initial 54 (retryState s initial.rip) := by
  let t := decRegister s .rcx (sitePC initial.rip 61)
  have dec : step (instructionAt 60) s = t := by
    change step ⟨.un .dec .q (.reg .rcx),3⟩ s = _
    rw [step_dec_reg .q .rcx cursor.live,cursor.pc,site_add _ 60 61 _ rfl]
    simp [t,decRegister,Cpu.getReg,Flags.subResult,Value.writeView_q]
  have r60 := cursor.instruction entry dec (show observe s (instructionAt 60) = event initial.rip 60 from
    congrArg (fun p => (⟨p,3,none,none⟩ : Access)) cursor.pc)
  have c61 : Cursor initial 61 t := ⟨rfl,cursor.live,cursor.image⟩
  have jump : step (instructionAt 61) t = retryState s initial.rip := by
    have edge : t.rip+BitVec.ofNat 64 2+(-27#64) = sitePC initial.rip 54 := by
      rw [c61.pc,BitVec.add_assoc,site_add _ 61 54 _ rfl]
    change step ⟨.jmp (.rel (-27#64)),2⟩ t = _
    rw [step_jmp_rel (-27#64) c61.live (by rw [edge]; exact target),edge]
    rfl
  have r61 := c61.instruction entry jump (show observe t (instructionAt 61) = event initial.rip 61 from rfl)
  exact ⟨r60.append r61,rfl,cursor.live,cursor.image⟩

end Discv5.NodesRecord.X86_64
