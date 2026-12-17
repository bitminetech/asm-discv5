import ImportedProofs.Discv5RequestStart.X86_64Pins
namespace Discv5.RequestStart.X86_64
open RequestDispatch
open Reply (upper)
open RequestDispatch.X86_64
open SendMessage (Layout Input Word)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {a : Args} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {j : Fin 32}

theorem init_fixed (initial : Cpu) (l : Layout) : fixedRegs (boot initial l) = fixedRegs initial := by
  have move (t : Cpu) (d : GPR) (v pc : Address) : fixedRegs (movePC t d v pc) = fixedRegs t := rfl
  have add (t : Cpu) (d : GPR) (v pc : Address) : fixedRegs (addRegister t d v pc) = fixedRegs t := rfl
  simp only [boot,first,table,setupCall,move,add]
  rfl

private theorem init_pc (s : Cpu) (base root : Address) :
    (table base root (setupCall base s)).rip = sitePC base 15 := rfl

private theorem init_stack (s : Cpu) (base root : Address) :
    (table base root (setupCall base s)).regs.rsp = s.regs.rsp := rfl

private theorem init_ms (s : Cpu) (base root : Address) :
    (table base root (setupCall base s)).ms = s.ms := rfl

private theorem init_mem (s : Cpu) (base root : Address) :
    (table base root (setupCall base s)).mem = s.mem := rfl

private theorem init_r15 (s : Cpu) (base root : Address) :
    (table base root (setupCall base s)).regs.r15 = s.regs.rdi := rfl

private theorem init_r14 (s : Cpu) (base root : Address) :
    (table base root (setupCall base s)).regs.r14 = root+233136 := rfl

private theorem init_rbx (s : Cpu) (base root : Address) :
    (table base root (setupCall base s)).regs.rbx = s.regs.rsi := rfl

private theorem init_rbp (s : Cpu) (base root : Address) :
    (table base root (setupCall base s)).regs.rbp = s.regs.rdx := rfl

private theorem init_r12 (s : Cpu) (base root : Address) :
    (table base root (setupCall base s)).regs.r12 = s.regs.rcx := rfl

private theorem init_r13 (s : Cpu) (base root : Address) :
    (table base root (setupCall base s)).regs.r13 = s.regs.r8 := rfl

private theorem init_rcx (s : Cpu) (base root : Address) :
    (table base root (setupCall base s)).regs.rcx = 32 := rfl

theorem Start.head (o : Start l i a code initial) :
    Searching l a code initial 0 (sitePC initial.rip 15) (boot initial l) := by
  have sp := (setup_cursor initial).2.1
  exact ⟨⟨(init_pc (frameState initial) initial.rip l.state),
    (congrArg (· - 8#64) ((init_stack (frameState initial) initial.rip l.state).trans sp)).trans o.sp,
    (init_r15 (frameState initial) initial.rip l.state).trans o.work,
    (init_r14 (frameState initial) initial.rip l.state),
    init_fixed initial l,
    (init_ms (frameState initial) initial.rip l.state).trans ((setup_cursor initial).2.2.2.1.trans o.entry.running),
    by unfold boot first; rw [(init_mem (frameState initial) initial.rip l.state)]; exact fun _ _ => rfl,
    (init_rbx (frameState initial) initial.rip l.state).trans o.peer,
    (init_rbp (frameState initial) initial.rip l.state).trans o.kind,
    (init_r12 (frameState initial) initial.rip l.state).trans o.count,
    (init_r13 (frameState initial) initial.rip l.state).trans o.dist⟩,
    (init_rcx (frameState initial) initial.rip l.state)⟩

end Discv5.RequestStart.X86_64
