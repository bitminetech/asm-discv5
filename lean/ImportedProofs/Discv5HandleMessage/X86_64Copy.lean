import ImportedProofs.Discv5HandleMessage.X86_64Clear

namespace Discv5.HandleMessage.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 6000000

open SendMessage (Layout Word)
open Crypto.X86_64 (byteView byteView_read64)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : Cpu}

def addressTrace (base q : Address) :=
  idDestTrace base ++ idOffsetTrace base (q+8#64) ++ copyIdArgsTrace base

def addressState (base off : Address) (s : Cpu) :=
  let u := idDestState base s
  let v := idOffsetState base off u
  copyIdArgsState base v

theorem address_run {q off : Address}
    (entry : SaveEntry initial) (cur : Cursor initial 46 s)
    (ptr : s.regs.r14 = q)
    (arg : (byteView s.mem).read64 (q+8#64) = off) :
    Replay initial.rip (continuation initial) s (addressTrace initial.rip q)
      (addressState initial.rip off s) ∧
    Cursor initial 50 (addressState initial.rip off s) := by
  rw [← byteView_read64] at arg
  obtain ⟨a,u⟩ := idDest_run entry cur
  obtain ⟨b,v⟩ := idOffset_run entry u (congrArg (· + 8#64) ptr) arg
  obtain ⟨c,t⟩ := copyIdArgs_run entry v
  exact ⟨(a.append b).append c,t⟩

theorem address_args (base off : Address) (s : Cpu) :
    let t := addressState base off s
    t.regs.rdi = s.regs.r15 + 64 ∧ t.regs.rsi = s.regs.r15 + 9408 + off ∧
    t.regs.rdx = s.regs.rbp ∧ t.mem = s.mem := by
  refine ⟨rfl,?_,rfl,rfl⟩
  change s.regs.r15 + off + 9408 = _
  ac_rfl

end Discv5.HandleMessage.X86_64
