import ImportedProofs.Secp256k1Sign.RecordListRunARM64
import ImportedProofs.Secp256k1Sign.RecordHashARM64

namespace Discv5.RecordBuild.ARM64
open Discv5.Baseline (Address)
set_option maxRecDepth 38000
set_option maxHeartbeats 3000000

variable {state work base : Address} {l : LinkLayout} {x : Input}

private theorem content_bound (fit : (payload x).length ≤ 233) :
    (content x).length ≤ 304 := by
  have limit := (hash_ready x fit).1
  rw [pack_size,Hash.capacity] at limit
  exact limit

open Arm64 Crypto.ARM64.Imported
open Discv5.RLPHeader.ARM64 (Access)
open Discv5.Copy.ARM64 (Observation)

variable {s t u : State} {trace : List Access} {events : List Observation}

theorem ListRun.append_content (head : ListRun l base state work .content x s t trace)
    (space : Space state work) (len : s.readReg64 .x20 = BitVec.ofNat 64 (payload x).length)
    (loan : CopyLoan (scratchInput work) (scratchOutput work) (bodyCall l base .content t)) :
    ∃ u events, AppendRun l base state work .content x [] t u events := by
  obtain ⟨prior,next⟩ := head.written.content head.pos.early
  exact append_run space prior (by rw [head.pc,head.start,BitVec.add_assoc];rfl)
    head.stack (head.next.trans next) (head.count.trans len) loan

def digestCall (l : LinkLayout) (s : State) :=
  runDecoded (digestArgs ++ [branch l .digest]) s

theorem AppendRun.digest (body : AppendRun l base state work .content x [] t u events)
    (fit : (payload x).length ≤ 233) :
    let v := digestCall l u
    v.pc = target l base .digest ∧ v.readReg64 .lr = base + 0xac ∧
    v.sp = work ∧ v.readReg64 .x19 = t.readReg64 .x19 ∧ v.readReg64 .x20 = t.readReg64 .x20 ∧
    v.readReg64 .x0 = work + 1408 ∧ (v.readReg64 .x1).toNat = (content x).length ∧
    v.readReg64 .x2 = work + 1776 ∧ v.readReg64 .x3 = 1 ∧ v.mem = u.mem ∧
    Buffer v.mem (v.readReg64 .x0) (content x) := by
  have pc : u.pc = base + 0x90 := by rw [body.pc,body.start,BitVec.add_assoc];rfl
  have cursor : u.readReg64 .x0 = u.sp + 1408 + BitVec.ofNat 64 (content x).length := by
    rw [body.stack];exact body.result.next
  obtain ⟨ip,back,_,mem,sp,st,n,src,size,dst,select⟩ := digest_args l pc cursor
  rw [body.stack] at src dst
  simp only [digestCall]
  refine ⟨ip,back,sp.trans body.stack,st.trans body.stateReg,n.trans body.count,src,?_,dst,select,mem,?_⟩
  · rw [size,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := content_bound fit;omega)]
  · rw [mem,src];exact body.result.full

end Discv5.RecordBuild.ARM64
