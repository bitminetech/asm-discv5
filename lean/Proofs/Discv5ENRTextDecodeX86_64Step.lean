import Proofs.Discv5ENRTextDecodeX86_64

set_option linter.unusedSimpArgs false
set_option linter.constructorNameAsVariable false

namespace Discv5.ENRTextDecode.X86_64

open X86 Discv5.Baseline

def advance (s : Cpu) (ip : Address) : Cpu := {s with rip := ip }

def update (s : Cpu) (r : GPR) (v pc : Address) : Cpu :=
  {s with regs := s.regs.set r v, rip := pc}

def updateFlags (s : Cpu) (r : GPR) (v : Address) (flags : Flags) (pc : Address) : Cpu :=
  { (update s r v pc) with flags := flags }

def allowed : GPR → Bool
  | .rax | .rbx | .rcx | .rdx | .rbp | .rsp | .r8 | .r12 | .r13 | .r14 | .r15 => true
  | _ => false

theorem update_frame (s : Cpu) (r : GPR) (v pc : Address) (permit : allowed r = true) :
    protectedEnvironment (update s r v pc) = protectedEnvironment s := by
  cases r <;> first | rfl | contradiction

theorem updateFlags_frame (s : Cpu) (r : GPR) (v pc : Address) (flags : Flags)
    (permit : allowed r = true) (df : flags.df = s.flags.df) :
    protectedEnvironment (updateFlags s r v flags pc) = protectedEnvironment s := by
  unfold updateFlags
  simp only [protectedEnvironment, df]
  exact update_frame s r v pc permit

theorem write_environment (s : Cpu) (m : Mem) : protectedEnvironment {s with mem := m} =
    protectedEnvironment s := rfl

theorem rip_advance {base : Address} {i next : Fin 119} {s : Cpu} (start : Cursor base i s)
    (delta : offsets[i.val]! + (instructionAt i).len = offsets[next.val]!) :
    s.rip + BitVec.ofNat 64 (instructionAt i).len = sitePC base next := by
  rw [start.rip,sitePC,offset_add,delta]
  rfl

theorem relative_target {base : Address} {i next : Fin 119} {s : Cpu}
    (start : Cursor base i s) (len : Nat) (disp : Address)
    (link : BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 len + disp =
      BitVec.ofNat 64 offsets[next.val]!) :
    s.rip + BitVec.ofNat 64 len + disp = sitePC base next := by
  rw [start.rip,sitePC,BitVec.add_assoc,BitVec.add_assoc,← BitVec.add_assoc _ _ disp,link]
  rfl

theorem branch {base : Address} {i yes no : Fin 119} {s : Cpu} (start : Cursor base i s)
    (c : Cc) (disp : Address) (len : Nat) (decoded : instructionAt i = ⟨.jcc c disp,len⟩)
    (target : s.rip + BitVec.ofNat 64 len + disp = sitePC base yes)
    (fall : s.rip + BitVec.ofNat 64 len = sitePC base no)
    (canonicalTarget : canonical (sitePC base yes) = true)
    (take : Bool) (value : c.eval s.flags = take) :
    let next := if take then yes else no
    let t := advance s (sitePC base next)
    Retires base s [plain base offsets[i.val]! len] t ∧ Cursor base next t := by
  have stepEq : retire i s = advance s (sitePC base (if take then yes else no)) := by
    unfold retire
    rw [decoded,step_jcc c disp start.live (by intro _; rw [target]; exact canonicalTarget)]
    rw [value,target,fall]
    cases take <;> rfl
  have obs : observe (instructionAt i) s = plain base offsets[i.val]! len := by
    rw [decoded]
    change Access.mk s.rip len none none = _
    rw [start.rip]
    rfl
  have effect : Effect s (retire i s) (sitePC base (if take then yes else no)) s.regs
      (plain base offsets[i.val]! len) := by
    rw [stepEq]
    exact ⟨rfl,rfl,rfl,rfl⟩
  obtain ⟨run,cur⟩ := goto start s.regs _ effect obs start.loaded
  rw [stepEq] at run cur
  exact ⟨run,cur⟩

theorem jmp {base : Address} {i next : Fin 119} {s : Cpu} (start : Cursor base i s)
    (disp : Address) (len : Nat) (decoded : instructionAt i = ⟨.jmp (.rel disp),len⟩)
    (target : s.rip + BitVec.ofNat 64 len + disp = sitePC base next)
    (canonicalTarget : canonical (sitePC base next) = true) :
    let t := advance s (sitePC base next)
    Retires base s [plain base offsets[i.val]! len] t ∧ Cursor base next t := by
  have stepEq : retire i s = advance s (sitePC base next) := by
    unfold retire
    rw [decoded,step_jmp_rel disp start.live (by rw [target]; exact canonicalTarget),target]
    rfl
  have obs : observe (instructionAt i) s = plain base offsets[i.val]! len := by
    rw [decoded]
    change Access.mk s.rip len none none = _
    rw [start.rip]
    rfl
  have effect : Effect s (retire i s) (sitePC base next) s.regs (plain base offsets[i.val]! len) := by
    rw [stepEq]
    exact ⟨rfl,rfl,rfl,rfl⟩
  obtain ⟨run,cur⟩ := goto start s.regs _ effect obs start.loaded
  rw [stepEq] at run cur
  exact ⟨run,cur⟩

theorem push_step {base : Address} {i next : Fin 119} {s : Cpu} (start : Cursor base i s)
    (r : GPR) (len : Nat) (decoded : instructionAt i = ⟨.push .q (.reg r),len⟩)
    (fall : s.rip + BitVec.ofNat 64 len = sitePC base next)
    (image : ImageLoaded base (s.mem.writeN (s.regs.rsp - 8#64) (s.regs.get r) 8)) :
    let t := { (update s .rsp (s.regs.rsp - 8#64) (sitePC base next)) with
      mem := s.mem.writeN (s.regs.rsp - 8#64) (s.regs.get r) 8 }
    Retires base s [writing base offsets[i.val]! len (s.regs.rsp - 8#64) 8 (s.regs.get r)] t ∧
      Cursor base next t := by
  let a := s.regs.rsp - 8#64
  let t := { (update s .rsp a (sitePC base next)) with mem := s.mem.writeN a (s.regs.get r) 8 }
  have stepEq : retire i s = t := by
    unfold retire
    rw [decoded,step_push_reg .q r start.live,fall]
    have view : s.getReg .q r = s.regs.get r := by
      change s.regs.get r &&& 18446744073709551615#64 = _
      exact BitVec.and_allOnes
    rw [view]
    rfl
  have obs : observe (instructionAt i) s = writing base offsets[i.val]! len a 8 (s.regs.get r) := by
    rw [decoded]
    change Access.mk s.rip len none (some (a,8,s.regs.get r)) = _
    rw [start.rip]
    rfl
  have effect : Effect s (retire i s) (sitePC base next) t.regs
      (writing base offsets[i.val]! len a 8 (s.regs.get r)) := by
    rw [stepEq]
    exact ⟨rfl,rfl,rfl,rfl⟩
  obtain ⟨run,cur⟩ := goto start t.regs _ effect obs image
  rw [stepEq] at run cur
  exact ⟨run,cur⟩

theorem pop_step {base : Address} {i next : Fin 119} {s : Cpu} (start : Cursor base i s)
    (r : GPR) (permit : allowed r = true) (notSP : .rsp ≠ r)
    (len : Nat) (decoded : instructionAt i = ⟨.pop .q (.reg r),len⟩)
    (fall : s.rip + BitVec.ofNat 64 len = sitePC base next) :
    let t := update (update s .rsp (s.regs.rsp + 8#64) (sitePC base next)) r
      (s.mem.readN s.regs.rsp 8) (sitePC base next)
    Retires base s [reading base offsets[i.val]! len s.regs.rsp 8] t ∧ Cursor base next t := by
  let a := update s .rsp (s.regs.rsp + 8#64) (sitePC base next)
  let t := update a r (s.mem.readN s.regs.rsp 8) (sitePC base next)
  have stepEq : retire i s = t := by
    unfold retire
    rw [decoded,step_pop_reg .q r start.live notSP,fall]
    rfl
  have obs : observe (instructionAt i) s = reading base offsets[i.val]! len s.regs.rsp 8 := by
    rw [decoded]
    change Access.mk s.rip len (some (s.regs.rsp,8)) none = _
    rw [start.rip]
    rfl
  have env : protectedEnvironment t = protectedEnvironment s :=
    (update_frame a r _ _ permit).trans (update_frame s .rsp _ _ rfl)
  have effect : Effect s (retire i s) (sitePC base next) t.regs
      (reading base offsets[i.val]! len s.regs.rsp 8) := by
    rw [stepEq]
    exact ⟨rfl,rfl,env,rfl⟩
  obtain ⟨run,cur⟩ := goto start t.regs _ effect obs start.loaded
  rw [stepEq] at run cur
  exact ⟨run,cur⟩

theorem ret_step {base : Address} {s : Cpu} (start : Cursor base 96 s)
    (target : canonical (continuation s) = true) :
    let t := update s .rsp (s.regs.rsp + 8#64) (continuation s)
    Retires base s [reading base 328 1 s.regs.rsp 8] t := by
  let t := update s .rsp (s.regs.rsp + 8#64) (continuation s)
  have stepEq : retire 96 s = t := by
    change step ⟨.ret,1⟩ s = _
    rw [step_ret_taken start.live target]
    rfl
  have obs : observe (instructionAt 96) s = reading base 328 1 s.regs.rsp 8 := by
    change Access.mk s.rip 1 (some (s.regs.rsp,8)) none = _
    rw [start.rip]
    rfl
  have effect : Effect s (retire 96 s) (continuation s) t.regs
      (reading base 328 1 s.regs.rsp 8) := by
    rw [stepEq]
    exact ⟨rfl,rfl,rfl,rfl⟩
  have run := retire_at start effect obs
  rw [stepEq] at run
  exact run

end Discv5.ENRTextDecode.X86_64
