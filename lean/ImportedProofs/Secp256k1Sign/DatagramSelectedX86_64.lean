import ImportedProofs.Secp256k1Sign.DatagramDispatchX86_64

namespace Discv5.OnDatagram.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (move move_effect)

set_option maxHeartbeats 8000000
set_option maxRecDepth 56000

open Crypto.X86_64 (byteView)

structure Selected (base sp : Word) (b : Buffers) (i : Input) (t u : Cpu) : Prop where
  pc : u.rip = base + BitVec.ofNat 64 (offset (nextBlock i))
  mem : byteView u.mem = afterStatus i (byteView t.mem) b.scratch
  stack : u.regs.rsp = sp
  ctx : u.regs.r15 = b.scratch
  arg : ∀ d, reference i = some d → u.regs.rdi = b.scratch
  live : u.ms = none
  direction : u.flags.df = t.flags.df

variable {l : LinkLayout} {base sp : Word} {b : Buffers} {i : Input} {s t u : Cpu}

theorem Decoded.selected {g} {a : DecodeEntry g (decodeSite l base b sp) i s}
    {env tick xs} (run : Decoded a env tick xs t)
    (ctx : s.regs.r15 = b.scratch)
    (first : canonical (base+190) = true) (last : canonical (base+203) = true)
    (exit : canonical (base+208) = true) :
    Selected base sp b i t (decideRoute l t) := by
  obtain ⟨ip,top,live,code,reg,flag⟩ := run.returned
  change t.regs.rsp = sp-8+8 at top
  rw [BitVec.sub_add_cancel] at top
  have tag : Flag (decodeSite l base b t.regs.rsp) i (byteView t.mem) := by rw [top]; exact flag
  obtain ⟨ip',mem,ok,df,stack,root,arg⟩ :=
    branch_effect l base t ip live (reg.trans ctx) code tag first last exit
  exact ⟨ip',mem,stack.trans top,root,arg,ok,df⟩

theorem Selected.dropped (pass : Selected base sp b i t u) (bad : reference i = none) :
    u.rip = base+208 ∧ byteView u.mem = (byteView t.mem) := by
  have ip := pass.pc
  have keep := pass.mem
  rw [nextBlock,bad] at ip
  rw [afterStatus,bad] at keep
  exact ⟨ip,keep⟩

theorem Selected.called (pass : Selected base sp b i t u) {d : Delivery} (yes : reference i = some d)
    (hit : canonical (target l base d.destination.edge) = true) :
    let v := dispatchTo l d.destination u
    v.rip = target l base d.destination.edge ∧ v.regs.rdi = b.scratch ∧ v.regs.r15 = b.scratch ∧
    v.regs.rsp = sp-8 ∧ v.mem.readSize .q v.regs.rsp = resume base d.destination ∧
    v.mem = u.mem.writeSize .q (sp-8) (resume base d.destination) ∧ v.ms = none ∧
    v.flags.df = t.flags.df := by
  have ip := pass.pc
  rw [nextBlock,yes] at ip
  obtain ⟨dst,back,mem,stack,ok,df,root,arg⟩ :=
    dispatch_effect l base d.destination u ip pass.live hit
  rw [pass.stack] at mem stack
  exact ⟨dst,arg.trans (pass.arg d yes),root.trans pass.ctx,stack,back,mem,ok,df.trans pass.direction⟩

end Discv5.OnDatagram.X86_64
