import ImportedProofs.Secp256k1Sign.RecordScopedHashRISCV64
import ImportedProofs.Secp256k1Sign.RecordSigned
import ImportedProofs.Secp256k1Sign.RecordPairRISCV64

namespace Discv5.RecordBuild.RISCV64
open Discv5.Baseline (Address)
open Discv5.IDSign.RISCV64 (Nested PublicAddresses)
set_option maxRecDepth 44000
set_option maxHeartbeats 3500000

variable {state work base : Address} {l : LinkLayout} {x : Input} {sk sk' : Vector UInt8 32}
    {m m' : Arm64.Memory}

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory)
open Discv5.Copy.RISCV64 (Placement)

variable {s t : CPU} {n v : RegisterMachine} {layout : TranslatedMemory} {p : Placement}
    {env : Policy layout p} {tick : Nat} {seen : List Access}
    {c d : Nested (linkedAddress l + relative l .sign)}

def signCall (l : LinkLayout) (s : CPU) :=
  entryState .sign l (linkedAddress l) (execute signArgs s)

structure Issued (l : LinkLayout) (state work : Address) (x : Input) (sk : Vector UInt8 32)
    (m : Arm64.Memory) (s : CPU) (c : Nested (linkedAddress l + relative l .sign)) : Prop where
  path : LogicalLocalPath l (linkedAddress l) s (slice l 51 3) (execute signArgs s)
  site : (execute signArgs s).pc = linkedAddress l + BitVec.ofNat 64 (callSite l .sign).offset
  call : c.cpu = signCall l s
  prepared : Prepared c x sk
  hashed : Hashed state work x m c.cpu.mem
  key : c.cpu.reg 10 = state
  hash : c.cpu.reg 11 = work + 1776
  dst : c.cpu.reg 12 = work + 1712
  stack : c.cpu.reg 2 + 112 = work
  back : c.cpu.reg 1 = linkedAddress l + 0xaa
  stateReg : c.cpu.reg 9 = state
  count : c.cpu.reg 18 = BitVec.ofNat 64 (payload x).length

private theorem sign_entry (l : LinkLayout) (a : CPU) :
    let z := entryState .sign l (linkedAddress l) a
    z.reg 1 = a.pc + 4 ∧ z.reg 2 = a.reg 2 ∧ z.reg 9 = a.reg 9 ∧ z.reg 18 = a.reg 18 ∧
    z.reg 10 = a.reg 10 ∧ z.reg 11 = a.reg 11 ∧ z.reg 12 = a.reg 12 ∧ z.mem = a.mem := by
  simp (config := {decide := true}) [entryState,CPU.advance,CPU.put,CPU.reg]

theorem HashRun.issue (h : HashRun layout p l state work x s n env tick v t seen)
    (code : CallerCode l t) (data : StateInput m state x sk) (before : StateKept m s.mem state)
    (call : c.cpu = signCall l t) : Issued l state work x sk m t c := by
  obtain ⟨path,ip,mem,sp,st,count,key,hash,dst⟩ := sign_args code h.pc
  obtain ⟨back,r2,r9,r18,r10,r11,r12,ram⟩ := sign_entry l (execute signArgs t)
  unfold signCall at call
  rw [← call] at back r2 r9 r18 r10 r11 r12 ram
  have k := r10.trans (key.trans h.stateReg)
  have msg : c.cpu.reg 11 = work + 1776 := by rw [r11,hash,← h.stack,BitVec.add_assoc];rfl
  refine ⟨path,ip,call,?_,?_,k,msg,?_,?_,?_,r9.trans (st.trans h.stateReg),r18.trans (count.trans h.count)⟩
  · unfold Prepared
    rw [ram,mem,k,msg]
    exact h.written.ready data before
  · rw [ram,mem];exact h.written.before before
  · rw [r12,dst,← h.stack,BitVec.add_assoc];rfl
  · rw [r2,sp];exact h.stack
  · rw [back,ip,BitVec.add_assoc];cases l <;> rfl

theorem Issued.public {s' : CPU} (one : Issued l state work x sk m s c)
    (two : Issued l state work x sk' m' s' d) : PublicAddresses c d := by
  have eq := one.stack.trans two.stack.symm
  exact ⟨by bv_omega,one.key.trans two.key.symm,one.hash.trans two.hash.symm,
    one.dst.trans two.dst.symm⟩

end Discv5.RecordBuild.RISCV64
