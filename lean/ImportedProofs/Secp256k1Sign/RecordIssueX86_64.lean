import ImportedProofs.Secp256k1Sign.RecordHashRunX86_64
import ImportedProofs.Secp256k1Sign.RecordSigned
import ImportedProofs.Secp256k1Sign.RecordPairX86_64

namespace Discv5.RecordBuild.X86_64
open Discv5.Baseline (Address)
open Discv5.IDSign.X86_64 (Nested PublicAddresses)
set_option maxRecDepth 44000
set_option maxHeartbeats 3500000

variable {state work base : Address} {l : LinkLayout} {x : Input} {sk sk' : Vector UInt8 32}
    {m m' : Arm64.Memory}

open X86
open Crypto.X86_64 (byteView Event)
open Crypto.ChaCha20.X86_64 (execute)
variable {s t : Cpu} {a : Crypto.Baseline.Authority} {sha keccak : Address} {sh kw : UInt32} {seen : List Event}
    {fast os} {c d : Nested fast os (base + BitVec.ofInt 64 (targetOffset l .sign))}

def signCall (l : LinkLayout) (base : Address) (s : Cpu) := enter .sign l base (execute signArgs s)

structure Issued (l : LinkLayout) (base state work : Address) (x : Input) (sk : Vector UInt8 32)
    (m : Arm64.Memory) (s : Cpu) (c : Nested fast os (base + BitVec.ofInt 64 (targetOffset l .sign))) : Prop where
  call : c.cpu = signCall l base s
  prepared : Prepared c x sk
  hashed : Hashed state work x m (byteView c.cpu.mem)
  key : c.cpu.regs.rdi = state
  hash : c.cpu.regs.rsi = work + 1776
  dst : c.cpu.regs.rdx = work + 1712
  stack : c.cpu.regs.rsp = work - 8
  back : c.cpu.mem.readSize .q c.cpu.regs.rsp = base + 211
  stateReg : c.cpu.regs.rbx = state
  count : c.cpu.regs.rbp = BitVec.ofNat 64 (payload x).length

theorem HashRun.issue (h : HashRun a l base state work sha keccak sh kw x s t seen)
    (data : StateInput m state x sk) (before : StateKept m (byteView s.mem) state)
    (room : ReturnSpace state work t.regs.rsp)
    (call : c.cpu = signCall l base t) : Issued l base state work x sk m t c := by
  obtain ⟨_,_,mem,sp,st,count,_,_,key,hash,dst⟩ := sign_args h.live
  have same (p : Address) (away : ∀ j < 8, p ≠ t.regs.rsp - 8#64 + BitVec.ofNat 64 j) :
      (byteView c.cpu.mem).cells p = (byteView t.mem).cells p := by
    rw [call]
    change (byteView ((execute signArgs t).mem.writeSize .q
      ((execute signArgs t).regs.rsp - 8#64) _)).cells p = _
    rw [mem,sp]
    simp only [byteView,Arm64.Memory.ofFn,push_preserves away]
  have kept := (h.written.before before).keep (t := byteView c.cpu.mem)
    (fun i hi => same _ (room.offState i hi)) (fun i hi => same _ (room.offWork i hi))
  rw [h.stack] at sp hash dst
  rw [h.stateReg] at key st
  rw [h.count] at count
  have k : c.cpu.regs.rdi = state := by rw [call];exact key
  have msg : c.cpu.regs.rsi = work + 1776 := by rw [call];exact hash
  refine ⟨call,?_,kept,k,msg,by rw [call];exact dst,?_,?_,by rw [call];exact st,by rw [call];exact count⟩
  · change Ready x sk (byteView c.cpu.mem) c.cpu.regs.rdi c.cpu.regs.rsi
    rw [k,msg]
    exact kept.ready data (fun _ _ => rfl)
  · rw [call];exact congrArg (fun q => q - 8#64) sp
  · rw [call];exact Crypto.X86_64.read64_write64 _ _ _

theorem Issued.public {s' : Cpu} (one : Issued l base state work x sk m s c)
    (two : Issued l base state work x sk' m' s' d) : PublicAddresses c d :=
  ⟨one.stack.trans two.stack.symm,one.key.trans two.key.symm,one.hash.trans two.hash.symm,
    one.dst.trans two.dst.symm⟩

end Discv5.RecordBuild.X86_64
