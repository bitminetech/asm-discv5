import ImportedProofs.Secp256k1Sign.DatagramRestoreX86_64
import ImportedProofs.Secp256k1Sign.RecordChangeReturnX86_64

namespace Discv5.OnDatagram.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)


set_option maxRecDepth 60000
set_option maxHeartbeats 5400000

def target (l : LinkLayout) (base : Val) (e : Edge) := base + BitVec.ofInt 64 (targetOffset l e)

def toEndpoint (l : LinkLayout) (s : Cpu) :=
  execute (block l (.call .copyEndpoint)) (execute (block l .entry) s)

private theorem linked_shape (l : LinkLayout) (s : Cpu) (u : Cpu) (o : Opened s u)
    (entry : canonical (target l s.rip .copyEndpoint) = true) :
    let t := execute (block l (.call .copyEndpoint)) u
    t.rip = target l s.rip .copyEndpoint ∧ t.mem.readSize .q t.regs.rsp = s.rip + 38 ∧
      t.regs.rsp = s.regs.rsp - 64 ∧ t.regs.r15 = s.regs.rdi ∧
      t.regs.rbx = s.regs.rsi ∧ t.regs.rdi = s.regs.rdi + 32 ∧
      t.regs.rsi = s.regs.rsi + 16 ∧ t.regs.rdx = 32 ∧
      t.mem = (Crypto.HMACSHA256.X86_64.pushedMemory s 6).writeSize .q (s.regs.rsp - 64) (s.rip + 38) ∧
      t.ms = none := by
  have call : execute (block l (.call .copyEndpoint)) u = enter l .copyEndpoint s.rip u :=
    call_effect l .copyEndpoint s.rip u o.live o.pc entry
  rw [call]
  have stack : u.regs.get .rsp - 8#64 = s.regs.rsp - 64 := by
    rw [show u.regs.get .rsp = _ from o.stack,BitVec.sub_sub]
    rfl
  refine ⟨rfl,?_,stack,o.scratch,o.event,o.destination,o.source,o.length,?_,o.live⟩
  · exact Crypto.X86_64.read64_write64 _ _ _
  · change u.mem.writeSize .q (u.regs.get .rsp - 8#64) (s.rip + 38) = _
    rw [stack,show u.mem = _ from o.memory]

theorem entry_shape (l : LinkLayout) (s : Cpu) (live : s.ms = none)
    (entry : canonical (target l s.rip .copyEndpoint) = true) :
    let t := toEndpoint l s
    t.rip = target l s.rip .copyEndpoint ∧ t.mem.readSize .q t.regs.rsp = s.rip + 38 ∧
      t.regs.rsp = s.regs.rsp - 64 ∧ t.regs.r15 = s.regs.rdi ∧
      t.regs.rbx = s.regs.rsi ∧ t.regs.rdi = s.regs.rdi + 32 ∧
      t.regs.rsi = s.regs.rsi + 16 ∧ t.regs.rdx = 32 ∧
      t.mem = (Crypto.HMACSHA256.X86_64.pushedMemory s 6).writeSize .q (s.regs.rsp - 64) (s.rip + 38) ∧
      t.ms = none := by
  rw [toEndpoint,open_decoded]
  exact linked_shape l s _ (open_frame s live) entry

end Discv5.OnDatagram.X86_64
