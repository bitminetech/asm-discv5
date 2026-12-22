import ImportedProofs.Secp256k1Sign.StepClockData
import ImportedProofs.Secp256k1Sign.StepClockX86_64

namespace Discv5.Step.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)

set_option maxRecDepth 44000
set_option maxHeartbeats 6000000

open Crypto.X86_64 (byteView byteView_write64)
open Crypto.Poly1305.X86_64 (move move_effect)

structure BeforeReseed (base : Word) (s t : Cpu) (time : Word) : Prop where
  pc : t.rip = base+581
  state : t.regs.rdi = s.regs.rbx
  entropy : t.regs.rsi = s.regs.rbp + 8
  memory : byteView t.mem = clockMemory (byteView s.mem) s.regs.rbx s.regs.r13 s.regs.r14 time
  live : t.ms = none
  direction : t.flags.df = s.flags.df
  stack : t.regs.rsp = s.regs.rsp
  node : t.regs.rbx = s.regs.rbx
  tick : t.regs.rbp = s.regs.rbp
  events : t.regs.r12 = s.regs.r12
  scratch : t.regs.r13 = s.regs.r13
  actions : t.regs.r14 = s.regs.r14

theorem store_effect (s : Cpu) (base : Word) (pc : s.rip = base+555) (ok : s.ms = none) :
    BeforeReseed base s (execute clockStores s) s.regs.rax := by
  simp only [clockStores,execute,List.foldl_cons,List.foldl_nil]
  have mov : (⟨.mov .q (.reg .rdi) (.reg .rbx),3⟩ : Instr) = move .rdi .rbx := rfl
  rw [mov,step_mov_mem_reg .q _ .rax ok rfl,step_mov_mem_reg .q _ .rax (by exact ok) rfl,
    step_mov_mem_reg .q _ .rbx (by exact ok) rfl,step_mov_mem_reg .q _ .r14 (by exact ok) rfl,
    move_effect _ .rdi .rbx (by exact ok),step_lea .q .rsi _ (by exact ok) rfl]
  constructor
  · simp [pc,BitVec.add_assoc]
  · rfl
  · simp [Ea.offset,fromReg,Regs.get,Regs.set,Value.writeView_q]
  · simp [Ea.offset,Ea.addr,fromReg,Regs.get,Cpu.getReg,byteView_write64,clockMemory]
  · exact ok
  all_goals rfl

theorem clock_effect (s : Cpu) (base : Word) (pc : s.rip = base+537) (live : s.ms = none) :
    BeforeReseed base s (execute (clockTest ++ clockStores) s) (now s) := by
  obtain ⟨ip,time,ready,df,mem,regs⟩ := time_effect s base pc live
  have w := store_effect _ base ip ready
  rw [time] at w
  rw [execute_append]
  refine ⟨w.pc,?_,?_,?_,w.live,w.direction.trans df,?_,?_,?_,?_,?_,?_⟩
  all_goals first
    | (rw [w.memory,regs,mem]; rfl)
    | (rw [w.entropy,regs]; rfl)
    | (rw [w.state,regs]; rfl)
    | (rw [w.stack,regs]; rfl)
    | (rw [w.node,regs]; rfl)
    | (rw [w.tick,regs]; rfl)
    | (rw [w.events,regs]; rfl)
    | (rw [w.scratch,regs]; rfl)
    | (rw [w.actions,regs]; rfl)

end Discv5.Step.X86_64
