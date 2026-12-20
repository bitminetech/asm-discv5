import ImportedProofs.Secp256k1Sign.RecordHashRunARM64
import ImportedProofs.Secp256k1Sign.RecordSigned
import ImportedProofs.Secp256k1Sign.RecordPairARM64

namespace Discv5.RecordBuild.ARM64
open Discv5.Baseline (Address)
open Discv5.IDSign.ARM64 (Nested PublicAddresses)
set_option maxRecDepth 44000
set_option maxHeartbeats 3500000

variable {state work base : Address} {l : LinkLayout} {x : Input} {sk sk' : Vector UInt8 32}
    {m m' : Arm64.Memory}

open Arm64 Crypto.ARM64.Imported
open Discv5.Hash.ARM64 (CallWords CallTrace)
variable {s t : State} {copy sha keccak : Address} {calls : CallWords} {seen : CallTrace}
    {fast os} {c d : Nested fast os (target l base .sign)}

def signCall (l : LinkLayout) (s : State) := runDecoded (signArgs ++ [branch l .sign]) s

structure Issued (l : LinkLayout) (base state work : Address) (x : Input) (sk : Vector UInt8 32)
    (m : Arm64.Memory) (s : State) (c : Nested fast os (target l base .sign)) : Prop where
  call : c.cpu = signCall l s
  prepared : Prepared c x sk
  hashed : Hashed state work x m c.cpu.mem
  key : c.cpu.readReg64 .x0 = state
  hash : c.cpu.readReg64 .x1 = work + 1776
  dst : c.cpu.readReg64 .x2 = work + 1712
  stack : c.cpu.sp = work
  back : c.cpu.readReg64 .lr = base + 0xbc
  stateReg : c.cpu.readReg64 .x19 = state
  count : c.cpu.readReg64 .x20 = BitVec.ofNat 64 (payload x).length

theorem HashRun.issue (h : HashRun l base state work copy sha keccak calls x s t seen)
    (data : StateInput m state x sk) (before : StateKept m s.mem state)
    (call : c.cpu = signCall l t) : Issued l base state work x sk m t c := by
  obtain ⟨_,back,_,mem,sp,st,count,key,hash,dst⟩ := sign_args l h.pc
  unfold signCall at call
  rw [← call] at back mem sp st count key hash dst
  rw [h.stack] at sp hash dst
  rw [h.stateReg] at key st
  rw [h.count] at count
  refine ⟨call,?_,?_,key,hash,dst,sp,back,st,count⟩
  · unfold Prepared
    rw [mem,key,hash]
    exact h.written.ready data before
  · rw [mem];exact h.written.before before

theorem Issued.public {s' : State} (a : Issued l base state work x sk m s c)
    (b : Issued l base state work x sk' m' s' d) : PublicAddresses c d :=
  ⟨a.stack.trans b.stack.symm,a.key.trans b.key.symm,a.hash.trans b.hash.symm,
    a.dst.trans b.dst.symm,a.back.trans b.back.symm⟩

end Discv5.RecordBuild.ARM64
