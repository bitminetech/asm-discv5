import ImportedProofs.Secp256k1Sign.StepQueryX86_64

namespace Discv5.Step.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)

set_option maxRecDepth 44000
set_option maxHeartbeats 6000000

def decisions (k : Word) := routeTests k choices ++ argCode (route k)

structure Routed (base : Word) (s t : Cpu) : Prop where
  pc : t.rip = base + BitVec.ofNat 64 (handlerPC (route (kindWord s)))
  arg : t.regs.rdi = s.regs.r13
  event : t.regs.rsi = (route (kindWord s)).argument (position s)
  cursor : position t = position s + sizeWord s
  stop : limit t = limit s
  context : t.regs.r13 = s.regs.r13
  stack : t.regs.rsp = s.regs.rsp
  memory : t.mem = savedEvent s
  live : t.ms = none
  direction : t.flags.df = s.flags.df

theorem Issued.select {s t : Cpu} {base : Word} (h : Issued base s t) (l : LinkLayout)
    (safe : ChoiceTargets base) :
    Fragment l base t (decisions (kindWord s)) ∧
      Routed base s (execute (decisions (kindWord s)) t) := by
  let u := execute (routeTests (kindWord s) choices) t
  have kind : t.regs.rax = kindWord s := by rw [h.regs];rfl
  have f := route_fragment l t base h.live safe choices_order h.pc
  have result := route_effect t base h.live safe choices_order h.pc
  rw [kind] at f result
  rw [destination_route] at result
  obtain ⟨ip,regs,on,df,mem⟩ := result
  have a := arg_fragment l _ ip
  obtain ⟨pc,event,arg,stack,cursor,context,memory,live,dir⟩ := arg_effect u base _ ip on
  have same : u.regs = t.regs := regs
  refine ⟨f.append a,?_⟩
  rw [decisions,execute_append]
  refine ⟨pc,?_,?_,?_,?_,?_,?_,memory.trans (mem.trans h.memory),live,dir.trans (df.trans h.direction)⟩
  · rw [same,h.regs] at arg;exact arg
  · rw [same,h.regs] at event;exact event
  · rw [same,h.regs] at cursor;exact cursor
  · rw [limit,memory,stack,same]
    rw [show u.mem = t.mem from mem]
    exact h.stop
  · rw [same,h.regs] at context;exact context
  · rw [same,h.regs] at stack;exact stack

end Discv5.Step.X86_64
