import ImportedProofs.Discv5OnHandshake.X86_64PutHost

namespace Discv5.OnHandshake.X86_64
open SendMessage (Layout Within)
open OnMessagePacket (local_slice callSP childArea)
open EthLibIdentity.Networking.Discv5 (SessionKeys)
open SessionPut.ExpectedX86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
open SessionPut.X86_64 (find_input_registers private_stack_spill find_stack_private wholeStack find_input_word)

set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

variable {base : Word} {l : Layout} {d : SendMessage.Input} {q : Pointers}
  {i : Input} {k : SessionKeys} {s t : Cpu}

open SessionPut.X86_64 (copyTarget)
open Copy.X86_64 (continuation)

structure CopySetup (s t : Cpu) (src dst : Word) (i : SessionPut.X86_64.Site) : Prop where
  srcAt : t.regs.rsi = src
  dstAt : t.regs.rdi = dst
  count : t.regs.rdx = 32#64
  pc : t.rip = copyTarget s.rip
  live : t.ms = s.ms
  clear : t.flags.df = s.flags.df
  rsp : t.regs.rsp = (findInput s).regs.rsp
  ret : Copy.X86_64.continuation t = putPC s.rip i
  mem : t.mem = (findInput s).mem.writeSize .q (findInput s).regs.rsp (putPC s.rip i)

def firstInput (s : Cpu) := firstCopyInput s.rip (selectionProxy s.rip s (selectedAddress s))
def secondInput (s : Cpu) := secondCopyInput s.rip (selectionProxy s.rip s (selectedAddress s))

theorem find_saved (s : Cpu) :
    (findInput s).regs.rbx = s.regs.rsi ∧ (findInput s).regs.rbp = s.regs.rdx ∧
    (findInput s).ms = s.ms ∧ (findInput s).flags.df = s.flags.df := by
  simp only [findInput,enteredFind,prepared,Regs.set,Regs.get,Flags.sub,Flags.fromResult]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem first_setup (s : Cpu) :
    CopySetup s (firstInput s) s.regs.rsi (selectedAddress s) 33 := by
  have regs := find_saved s
  unfold firstInput selectionProxy
  generalize hu : findInput s = u at regs ⊢
  generalize selectedAddress s = dst
  obtain ⟨bx,bp,live,clear⟩ := regs
  constructor <;>
    simp only [firstCopyInput,firstCopyReady,Regs.set,Copy.X86_64.continuation,
      BitVec.add_sub_cancel,Bucket.X86_64.read_write_word,bx,live,clear,putPC,hu]

theorem second_setup (s : Cpu) :
    CopySetup s (secondInput s) s.regs.rdx (selectedAddress s+32#64) 37 := by
  have regs := find_saved s
  unfold secondInput selectionProxy
  generalize hu : findInput s = u at regs ⊢
  generalize selectedAddress s = dst
  obtain ⟨bx,bp,live,clear⟩ := regs
  constructor <;>
    simp only [secondCopyInput,secondCopyReady,Regs.set,Copy.X86_64.continuation,
      BitVec.add_sub_cancel,Bucket.X86_64.read_write_word,bp,live,clear,putPC,hu]

end Discv5.OnHandshake.X86_64
