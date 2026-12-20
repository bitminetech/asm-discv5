import ImportedProofs.Secp256k1Sign.RecordListRunRISCV64
import ImportedProofs.Secp256k1Sign.RecordHashRISCV64

namespace Discv5.RecordBuild.RISCV64
open Discv5.Baseline (Address)
set_option maxRecDepth 38000
set_option maxHeartbeats 3000000

variable {state work base : Address} {l : LinkLayout} {x : Input}

private theorem content_bound (fit : (payload x).length ≤ 233) :
    (content x).length ≤ 304 := by
  have limit := (hash_ready x fit).1
  rw [pack_size,Hash.capacity] at limit
  exact limit

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Copy.RISCV64 (Placement)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState)

variable {s t u : CPU} {m n v : RegisterMachine} {p : Placement} {layout : TranslatedMemory}
    {plan policy : Policy layout p} {tick now : Nat}
    {trace : List RLPHeader.RISCV64.Access} {events : List Copy.RISCV64.Access}

theorem ListRun.append_content (head : ListRun layout p l state work .content x s m plan tick n t trace)
    (space : Space state work) (len : s.reg 18 = BitVec.ofNat 64 (payload x).length)
    (view : VirtualState layout v (bodyCall l .content t))
    (loan : CopyLoan layout p (bodyPC l .content) (scratchInput work) (scratchOutput work) v)
    (policy : Policy layout p) (now : Nat) :
    ∃ w u events, AppendRun layout p l state work .content x [] t v policy now w u events := by
  obtain ⟨prior,next⟩ := head.written.content head.pos.early
  exact append_run space prior (by rw [head.pc,head.start,BitVec.add_assoc];rfl)
    (by rw [head.stack];exact head.top) (head.next.trans next) (head.count.trans len) view loan policy now

def digestCall (l : LinkLayout) (s : CPU) :=
  entryState .digest l (linkedAddress l) (execute digestArgs s)

private theorem entry_regs (l : LinkLayout) (a : CPU) :
    let z := entryState .digest l (linkedAddress l) a
    z.pc = linkedAddress l + relative l .digest ∧ z.reg 1 = a.pc + 4 ∧
    z.reg 2 = a.reg 2 ∧ z.reg 9 = a.reg 9 ∧ z.reg 18 = a.reg 18 ∧
    z.reg 10 = a.reg 10 ∧ z.reg 11 = a.reg 11 ∧ z.reg 12 = a.reg 12 ∧
    z.reg 13 = a.reg 13 ∧ z.mem = a.mem := by
  simp (config := {decide := true}) [entryState,CPU.advance,CPU.put,CPU.reg]

theorem AppendRun.digest (body : AppendRun layout p l state work .content x [] t v policy now n u events)
    (code : CallerCode l u) (fit : (payload x).length ≤ 233) :
    let z := digestCall l u
    LogicalLocalPath l (linkedAddress l) u (slice l 45 5) (execute digestArgs u) ∧
    (execute digestArgs u).pc = linkedAddress l + BitVec.ofNat 64 (callSite l .digest).offset ∧
    z.pc = linkedAddress l + relative l .digest ∧ z.reg 1 = linkedAddress l + 0x9c ∧
    z.reg 2 = t.reg 2 ∧ z.reg 9 = t.reg 9 ∧ z.reg 18 = t.reg 18 ∧
    z.reg 10 = work + 1408 ∧ (z.reg 11).toNat = (content x).length ∧
    z.reg 12 = work + 1776 ∧ z.reg 13 = 1 ∧ z.mem = u.mem ∧
    Buffer z.mem (z.reg 10) (content x) := by
  have pc : u.pc = linkedAddress l + 0x86 := by rw [body.pc,body.start,BitVec.add_assoc];rfl
  have top : u.reg 2 + 112 = work := by rw [body.stack];exact body.top
  have cursor : u.reg 10 = u.reg 2 + 1520 + BitVec.ofNat 64 (content x).length := by
    have h : u.reg 10 = work + 1408 + BitVec.ofNat 64 (content x).length := body.result.next
    rw [h,← top,BitVec.add_assoc (u.reg 2) 112 1408];rfl
  obtain ⟨path,ip,mem,sp,st,count,src,size,dst,select⟩ := digest_args code pc cursor
  obtain ⟨pc',ra,r2,r9,r18,r10,r11,r12,r13,ram⟩ := entry_regs l (execute digestArgs u)
  simp only [digestCall]
  have ptr : (execute digestArgs u).reg 10 = work + 1408 := by
    rw [← top,BitVec.add_assoc];exact src
  refine ⟨path,ip,pc',?_,r2.trans (sp.trans body.stack),r9.trans (st.trans body.stateReg),
    r18.trans (count.trans body.count),r10.trans ptr,?_,?_,r13.trans select,ram.trans mem,?_⟩
  · rw [ra,ip,BitVec.add_assoc];rfl
  · rw [r11,size,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := content_bound fit;omega)]
  · rw [r12,← top,BitVec.add_assoc];exact dst
  · rw [ram,mem,r10,ptr];exact body.result.full

end Discv5.RecordBuild.RISCV64
