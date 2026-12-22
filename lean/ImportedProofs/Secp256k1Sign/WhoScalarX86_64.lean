import ImportedProofs.Secp256k1Sign.WhoKeyX86_64
import ImportedProofs.Secp256k1Sign.WhoKeyBytes
import ImportedProofs.Secp256k1Sign.WhoGateX86_64

namespace Discv5.OnWhoareyou.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Discv5.Random.X86_64 (output ABI)

set_option maxRecDepth 42000
set_option maxHeartbeats 2000000

variable {s u v : Cpu} {i : Input} {j : Nat} {l : LinkLayout}

def invokeSite (l : LinkLayout) (e : Edge) (v : Cpu) :=
  execute (block l (.call e)) (execute (block l (.args e)) v)

structure Active (s : Cpu) (i : Input) (j : Nat) (u : Cpu) : Prop where
  stack : u.regs.rsp = s.regs.rsp - 56
  live : u.ms = none
  slot : u.regs.rbx = request i j
  state : u.regs.rbp = i.layout.state
  challenge : u.regs.r14 = i.layout.scratch.base + 688
  work : u.regs.r15 = i.layout.scratch.base

structure DrawKey (l : LinkLayout) (s : Cpu) (i : Input) (j : Nat) (u : Cpu) : Prop where
  stack : u.regs.rsp = s.regs.rsp - 64
  live : u.ms = none
  slot : u.regs.rbx = request i j
  state : u.regs.rbp = i.layout.state
  challenge : u.regs.r14 = i.layout.scratch.base + 688
  work : u.regs.r15 = i.layout.scratch.base
  pc : u.rip = target l s.rip .drawKey
  back : u.mem.readSize .q u.regs.rsp = s.rip + 82
  source : u.regs.rdi = i.layout.state
  dest : output u = Sample.key.region i

theorem Gate.draw (h : Gate s i v) (w : waiting i = some j)
    (entry : canonical (target l s.rip .drawKey) = true) :
    DrawKey l s i j (invokeSite l .drawKey v) ∧
    (invokeSite l .drawKey v).mem = v.mem.writeSize .q (s.regs.rsp - 64) (s.rip + 82) := by
  obtain ⟨pc,live,_,mem,sp,work,slot,state,ch,a,b,c⟩ := draw_key v h.live
  have pos : (execute (drawArgs .key) v).rip = s.rip + 77 := by
    rw [pc,h.pc,w,BitVec.add_assoc]
    rfl
  have ctx : v.regs.get .r15 = i.layout.scratch.base := h.work
  rw [ctx,h.pointer] at state
  rw [ctx] at ch work b
  have call : execute (block l (.call .drawKey)) (execute (drawArgs .key) v) =
      enter l .drawKey s.rip (execute (drawArgs .key) v) :=
    call_effect l .drawKey s.rip _ live pos entry
  have args : block l (.args .drawKey) = drawArgs .key := draw_decoded l .key
  rw [invokeSite,args,call]
  generalize execute (drawArgs .key) v = z at *
  have stack : z.regs.get .rsp - 8#64 = s.regs.rsp - 64 := by
    rw [sp,show v.regs.get .rsp = _ from h.sp,BitVec.sub_sub]
    rfl
  refine ⟨⟨stack,live,slot.trans (h.slot j w),state,ch,work,rfl,?_,a.trans state,?_⟩,?_⟩
  · exact Crypto.X86_64.read64_write64 _ _ _
  · change Crypto.Baseline.Region.mk (z.regs.get .rsi) (z.regs.get .rdx).toNat = _
    rw [b,c]
    rfl
  · change z.mem.writeSize .q (z.regs.get .rsp - 8#64) (s.rip + 82) = _
    rw [stack,mem]

theorem DrawKey.after (h : DrawKey l s i j u) (abi : ABI u v) :
    Active s i j v ∧ v.rip = s.rip + 82 := by
  obtain ⟨live,pc,stack,keep⟩ := abi
  refine ⟨⟨?_,live,(keep 0).trans h.slot,(keep 1).trans h.state,
    (keep 4).trans h.challenge,(keep 5).trans h.work⟩,pc.trans h.back⟩
  apply stack.trans
  rw [show u.regs.get .rsp = _ from h.stack]
  simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  rfl

end Discv5.OnWhoareyou.X86_64
