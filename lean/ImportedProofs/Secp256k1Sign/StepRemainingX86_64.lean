import ImportedProofs.Secp256k1Sign.StepFieldsX86_64

namespace Discv5.Step.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)

set_option maxRecDepth 44000
set_option maxHeartbeats 6000000

def position (s : Cpu) := s.regs.r15
def remaining (s : Cpu) := limit s - position s
def sizeWord (s : Cpu) := s.mem.readSize .q (position s)
def kindWord (s : Cpu) := s.mem.readSize .q (position s+8)

structure Preserved (s t : Cpu) : Prop where
  live : t.ms = none
  memory : t.mem = s.mem
  direction : t.flags.df = s.flags.df
  regs : t.regs = (s.regs.set .rcx t.regs.rcx).set .rdx t.regs.rdx

theorem Preserved.trans {s t u : Cpu} (st : Preserved s t) (tu : Preserved t u) :
    Preserved s u := by
  refine ⟨tu.live,tu.memory.trans st.memory,tu.direction.trans st.direction,?_⟩
  rw [tu.regs,st.regs]
  rfl

theorem Preserved.position {s t : Cpu} (h : Preserved s t) :
    X86_64.position t = X86_64.position s := by
  unfold X86_64.position
  rw [h.regs]
  rfl

theorem Preserved.size {s t : Cpu} (h : Preserved s t) : sizeWord t = sizeWord s := by
  rw [sizeWord,sizeWord,h.memory,h.position]

theorem Preserved.kind {s t : Cpu} (h : Preserved s t) : kindWord t = kindWord s := by
  rw [kindWord,kindWord,h.memory,h.position]

def roomState (s : Cpu) := execute (remainingCode.take 3) s

theorem room_state (s : Cpu) (live : s.ms = none) :
    let t := roomState s
    t.rip = s.rip+11 ∧ t.regs.rcx = remaining s ∧
    Cc.b.eval t.flags = decide (remaining s < 16) ∧ Preserved s t := by
  simp only [roomState,remainingCode,List.take_succ_cons,List.take_zero,
    execute,List.foldl_cons,List.foldl_nil]
  rw [step_mov_reg_mem _ _ _ live rfl,step_sub_reg_reg _ _ _ (by exact live),
    step_cmp_reg_imm _ _ _ (by exact live)]
  refine ⟨?_,?_,?_,live,rfl,rfl,rfl⟩
  · simp [BitVec.add_assoc]
  all_goals
    simp (config := {decide := true}) [Cpu.getReg,Regs.get,Regs.set,Value.writeView_q,
      Value.trunc_q,Ea.addr,Ea.offset,fromReg,Flags.subResult,remaining,position,limit,Value.uval,BitVec.lt_def]

theorem remaining_effect (s : Cpu) (base : Val) (pc : s.rip = base+92)
    (live : s.ms = none) (target : canonical (base+710) = true) :
    let t := execute remainingCode s
    t.rip = base + (if remaining s < 16 then 710 else 109) ∧
    t.regs.rcx = remaining s ∧ Preserved s t := by
  obtain ⟨ip,size,flags,k⟩ := room_state s live
  change (let t := step ⟨.jcc .b 601,6⟩ (roomState s)
          t.rip = _ ∧ t.regs.rcx = _ ∧ Preserved s t)
  rw [jump (roomState s) base 109 601 _ _ (by rw [ip,pc]; simp [BitVec.add_assoc])
    rfl k.live target flags]
  exact ⟨rfl,size,k.live,k.memory,k.direction,k.regs⟩

def sizeState (s : Cpu) := execute (sizeCode.take 2) s

theorem size_state (s : Cpu) (live : s.ms = none) :
    let t := sizeState s
    t.rip = s.rip+7 ∧ t.regs.rdx = sizeWord s ∧ t.regs.rcx = s.regs.rcx ∧
    Cc.b.eval t.flags = decide (sizeWord s < 16) ∧ Preserved s t := by
  simp only [sizeState,sizeCode,List.take_succ_cons,List.take_zero,
    execute,List.foldl_cons,List.foldl_nil]
  rw [step_mov_reg_mem _ _ _ live rfl,step_cmp_reg_imm _ _ _ (by exact live)]
  refine ⟨?_,?_,rfl,?_,live,rfl,rfl,rfl⟩
  · simp [BitVec.add_assoc]
  all_goals
    simp (config := {decide := true}) [Cpu.getReg,Regs.get,Regs.set,Value.writeView_q,
      Value.trunc_q,Ea.addr,Ea.offset,fromReg,sizeWord,position,Value.uval,BitVec.lt_def]

theorem size_effect (s : Cpu) (base : Val) (pc : s.rip = base+109)
    (live : s.ms = none) (target : canonical (base+710) = true) :
    let t := execute sizeCode s
    t.rip = base + (if sizeWord s < 16 then 710 else 122) ∧
    t.regs.rdx = sizeWord s ∧ t.regs.rcx = s.regs.rcx ∧ Preserved s t := by
  obtain ⟨ip,size,room,flags,k⟩ := size_state s live
  change (let t := step ⟨.jcc .b 588,6⟩ (sizeState s)
          t.rip = _ ∧ t.regs.rdx = _ ∧ t.regs.rcx = _ ∧ Preserved s t)
  rw [jump (sizeState s) base 122 588 _ _ (by rw [ip,pc]; simp [BitVec.add_assoc])
    rfl k.live target flags]
  exact ⟨rfl,size,room,k.live,k.memory,k.direction,k.regs⟩

end Discv5.Step.X86_64
