import ImportedProofs.Secp256k1Sign.DatagramDecision
import ImportedProofs.Secp256k1Sign.DatagramSelectX86_64

namespace Discv5.OnDatagram.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (move move_effect)

set_option maxHeartbeats 8000000
set_option maxRecDepth 56000

open Crypto.X86_64 (byteView)

attribute [local irreducible] routed execute Arm64.Memory.read64

def decideRoute (l : LinkLayout) (s : Cpu) :=
  let t := execute (block l .status) s
  if s.regs.rax = 0 then routed t else t

theorem branch_effect {b : Buffers} {i : Input} (l : LinkLayout) (base : Word) (s : Cpu)
    (pc : s.rip = base+132) (live : s.ms = none) (ctx : s.regs.get .r15 = b.scratch)
    (code : s.regs.rax = status i)
    (header : Flag (decodeSite l base b s.regs.rsp) i (byteView s.mem))
    (first : canonical (base+190) = true) (last : canonical (base+203) = true)
    (exit : canonical (base+208) = true) :
    let t := decideRoute l s
    t.rip = base + BitVec.ofNat 64 (offset (nextBlock i)) ∧
    byteView t.mem = afterStatus i (byteView s.mem) b.scratch ∧ t.ms = none ∧
    t.flags.df = s.flags.df ∧ t.regs.rsp = s.regs.rsp ∧ t.regs.r15 = b.scratch ∧
    (∀ d, reference i = some d → t.regs.rdi = b.scratch) := by
  obtain ⟨ip,ok,regs,mem,df⟩ := status_check l s base live pc exit
  dsimp only [decideRoute]
  cases result : reference i with
  | none =>
    have bad : s.regs.rax ≠ 0 := code ▸ (drop_status i).mpr result
    rw [if_neg bad] at ip
    rw [if_neg bad,regs,mem,nextBlock,afterStatus,result]
    exact ⟨ip,rfl,ok,df,rfl,ctx,fun _ h => by cases h⟩
  | some d =>
    have good : s.regs.rax = 0 := code.trans (success_status result)
    rw [if_pos good] at ip
    obtain ⟨dest,memory,status,dir,sp,root,arg⟩ := route_effect _ base ip ok first last
    have pick := block_success result (show Flag (b.decoder _ _ _) i (byteView s.mem) from header)
    rw [regs,mem,ctx] at dest memory
    rw [regs] at sp root arg
    rw [if_pos good,pick,afterStatus,result]
    exact ⟨dest,memory,status,dir.trans df,sp,root.trans ctx,fun _ _ => arg.trans ctx⟩

end Discv5.OnDatagram.X86_64
