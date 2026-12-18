import ImportedProofs.Discv5HandleMessage.X86_64Begin

namespace Discv5.HandleMessage.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 6000000

open SendMessage (Layout Word)
open Crypto.X86_64 (byteView byteView_read64)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : Cpu}

def fillTrace (base dst : Address) :=
  bodyLengthTrace base (dst + 16#64) ++ bodyCapacityTrace base dst ++
    bodyOffsetTrace base (dst + 8#64) ++ copyBodyArgsTrace base

def fillState (base dst : Address) (s : Cpu) :=
  let t := bodyLengthState base (dst + 16#64) s
  let u := bodyCapacityState base dst t
  let v := bodyOffsetState base (dst + 8#64) u
  copyBodyArgsState base v

def CodeFree (initial : Cpu) (addr : Address) :=
  ∀ z < 8, ¬(callerCode initial).Contains (addr + BitVec.ofNat 64 z)

theorem fill_run {dst : Address} (entry : SaveEntry initial) (cur : Cursor initial 16 s)
    (target : s.regs.r12 = dst)
    (sizeFree : CodeFree initial dst) (offsetFree : CodeFree initial (dst + 8#64))
    (lengthFree : CodeFree initial (dst + 16#64)) :
    Replay initial.rip (continuation initial) s (fillTrace initial.rip dst)
      (fillState initial.rip dst s) ∧ Cursor initial 22 (fillState initial.rip dst s) := by
  obtain ⟨a,ca⟩ := bodyLength_run entry cur (congrArg (· + 16#64) target) lengthFree
  obtain ⟨c,cc⟩ := bodyCapacity_run entry ca ((BitVec.add_zero _).trans target) sizeFree
  obtain ⟨e,ce⟩ := bodyOffset_run entry cc (congrArg (· + 8#64) target) offsetFree
  obtain ⟨f,cf⟩ := copyBodyArgs_run entry ce
  exact ⟨((a.append c).append e).append f,cf⟩

theorem fill_args (base dst : Address) (s : Cpu) :
    let t := fillState base dst s
    t.regs.rdi = s.regs.r12 + 24 ∧ t.regs.rsi = s.regs.rbx + 1 ∧
    t.regs.rdx = s.regs.rbp + (-1) ∧
    t.mem = ((s.mem.writeSize .q (dst + 16#64) s.regs.rax).writeSize .q dst 1304).writeSize .q (dst + 8#64) 24 :=
  ⟨rfl,rfl,rfl,rfl⟩

end Discv5.HandleMessage.X86_64
