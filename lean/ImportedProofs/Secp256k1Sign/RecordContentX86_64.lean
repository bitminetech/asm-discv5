import ImportedProofs.Secp256k1Sign.RecordListRunX86_64
import ImportedProofs.Secp256k1Sign.RecordHashX86_64

namespace Discv5.RecordBuild.X86_64
open Discv5.Baseline (Address)
set_option maxRecDepth 38000
set_option maxHeartbeats 3000000

variable {state work base : Address} {l : LinkLayout} {x : Input}

private theorem content_bound (fit : (payload x).length ≤ 233) :
    (content x).length ≤ 304 := by
  have limit := (hash_ready x fit).1
  rw [pack_size,Hash.capacity] at limit
  exact limit

open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)
open Discv5.RLPHeader.X86_64 (Authority Access)
open Discv5.Copy.X86_64 (Grants Observation)

variable {s t u : Cpu} {trace : List Access} {events : List Observation} {a : Authority} {g : Grants}

theorem ListRun.append_content (head : ListRun a l base state work .content x s t trace)
    (space : Space state work) (len : s.regs.rbp = BitVec.ofNat 64 (payload x).length)
    (room : ReturnSpace state work t.regs.rsp)
    (loan : CopyLoan g (scratchInput work) (scratchOutput work) (bodyCall l base .content t)) :
    ∃ u events, AppendRun g l base state work .content x [] t u events := by
  obtain ⟨prior,next⟩ := head.written.content head.pos.early
  exact append_run space prior head.pc head.stack head.done.restored.2.2.1
    (head.next.trans next) (head.count.trans len) room loan

def digestCall (l : LinkLayout) (base : Val) (s : Cpu) :=
  enter .digest l base (execute digestArgs s)

theorem AppendRun.digest (body : AppendRun g l base state work .content x [] t u events)
    (fit : (payload x).length ≤ 233) (room : ReturnSpace state work u.regs.rsp) :
    let v := digestCall l base u
    u.rip = base + 155 ∧ v.rip = base + BitVec.ofInt 64 (targetOffset l .digest) ∧
    v.regs.rsp = work - 8 ∧ v.regs.rbx = t.regs.rbx ∧ v.regs.rbp = t.regs.rbp ∧
    v.regs.rdi = work + 1408 ∧ v.regs.rsi.toNat = (content x).length ∧
    v.regs.rdx = work + 1776 ∧ v.regs.rcx = 1 ∧ StateKept (byteView u.mem) (byteView v.mem) state ∧
    Buffer (byteView v.mem) work (payload x) ∧ Buffer (byteView v.mem) v.regs.rdi (content x) := by
  have cursor : u.regs.rax = u.regs.rsp + 1408 + BitVec.ofNat 64 (content x).length := by
    rw [body.stack];exact body.result.next
  obtain ⟨_,_,mem,sp,st,n,_,_,src,size,dst,select⟩ := digest_args body.transfer.live cursor
  let v := digestCall l base u
  have same (p : Address) (away : ∀ j < 8, p ≠ u.regs.rsp - 8#64 + BitVec.ofNat 64 j) :
      (byteView v.mem).cells p = (byteView u.mem).cells p := by
    change (byteView ((execute digestArgs u).mem.writeSize .q
      ((execute digestArgs u).regs.rsp - 8#64) _)).cells p = _
    rw [mem,sp]
    simp only [byteView,Arm64.Memory.ofFn,push_preserves away]
  have keep := fun i hi => same _ (room.offWork i hi)
  have limit := content_bound fit
  rw [body.stack] at src dst
  have ptr : v.regs.rdi = work + 1408 := src
  refine ⟨body.pc,rfl,congrArg (fun q => q - 8#64) (sp.trans body.stack),st.trans body.stateReg,
    n.trans body.count,ptr,?_,dst,select,fun i hi => same _ (room.offState i hi),
    body.result.prior.in_work 0 (by simp) (by omega) keep,?_⟩
  · change (execute digestArgs u).regs.rsi.toNat = _
    rw [size,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  · change Buffer (byteView v.mem) v.regs.rdi (content x)
    rw [ptr]
    have full : Buffer (byteView u.mem) (work + 1408) (content x) := body.result.full
    exact full.in_work 1408 rfl (by omega) keep

end Discv5.RecordBuild.X86_64
