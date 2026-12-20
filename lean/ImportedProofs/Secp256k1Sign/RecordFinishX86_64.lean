import ImportedProofs.Secp256k1Sign.RecordEnclosedX86_64
import ImportedProofs.Secp256k1Sign.RecordProducedX86_64

namespace Discv5.RecordBuild.X86_64
open Discv5.Baseline (Address)
set_option maxRecDepth 46000
set_option maxHeartbeats 4000000
attribute [local irreducible] signature wire

variable {state work base : Address} {l : LinkLayout} {x : Input} {sk : Vector UInt8 32}
  {m : Arm64.Memory} {sig : ByteArray}

open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)
open Discv5.Copy.X86_64 (Grants Observation)
variable {s t u : Cpu} {xs : List RLPHeader.X86_64.Access}
    {ys : List RLPBytes.X86_64.Access} {a : RLPHeader.X86_64.Authority}
    {b : RLPBytes.X86_64.Authority} {g : Grants}

variable {v : Cpu} {events : List Observation}

attribute [local irreducible] reference

inductive Publication (g : Grants) (l : LinkLayout) (base : Address) (x : Input) (sig : ByteArray) (v : Cpu) :
    Cpu → List Observation → Prop where
  | reject (big : 300 < (wire x sig).length) : Publication g l base x sig v (execute recordGuard v) []
  | release {t events} (small : (wire x sig).length ≤ 300)
      (copy : Transfer g (publishEntry l base (execute recordGuard v)) t (wire x sig) events) :
      Publication g l base x sig v (step successOp t) events

structure ExitPoint (base state work : Address) (x : Input) (sk : Vector UInt8 32)
    (m : Arm64.Memory) (out : Cpu) : Prop where
  pc : out.rip = base + 327
  stack : out.regs.rsp = work
  live : out.ms = none
  result : EndResult m (byteView out.mem) state (out.regs.rax) x sk

theorem Produced.finish (h : Produced a b g l base state work x sk m sig s t u v xs ys events)
    (target : canonical (base + 327) = true) (slot : ReturnSpace state work work)
    (loan : (wire x sig).length ≤ 300 → CopyLoan g ⟨work,2112⟩ ⟨state,2096⟩ (publishEntry l base (execute recordGuard v))) :
    ∃ out trace, Publication g l base x sig v out trace ∧ ExitPoint base state work x sk m out := by
  have cursor : v.regs.rax = v.regs.r12 + BitVec.ofNat 64 (wire x sig).length := by rw [h.dest,h.cursor]
  obtain ⟨_,top,live,_,_,guard⟩ := final_guard h.candidate h.pc h.copy.transfer.live target cursor
  rcases guard with ⟨big,pc,done⟩ | ⟨small,_⟩
  · exact ⟨_,_,.reject big,pc,top.trans h.stack,live,done⟩
  obtain ⟨last,trace,ran,pc,stack,running,done⟩ := final_commit h.candidate h.pc h.copy.transfer.live
    target cursor small h.ptr h.dest (by rw [h.stack];exact slot) (loan small)
  exact ⟨_,_,.release small ran,pc,stack.trans h.stack,running,done⟩

theorem ExitPoint.sign_error (result : SignResult state work x sk m (byteView s.mem) (s.regs.rax))
    (rc : s.regs.rax ≠ 0) (pc : s.rip = base + (if s.regs.rax = 0 then 222 else 327))
    (top : s.regs.rsp = work) (live : s.ms = none) : ExitPoint base state work x sk m s := by
  rw [if_neg rc] at pc
  exact ⟨pc,top,live,(result.failure rc).1⟩

theorem ExitPoint.too_long {i : Cpu} (h : Measured base state work x sk i s)
    (big : 233 < (payload x).length) :
    ExitPoint base state work x sk (byteView i.mem) s :=
  ⟨(h.decline big).1,h.stack,h.live,(h.decline big).2⟩

theorem Produced.publish_args (h : Produced a b g l base state work x sk m sig s t u v xs ys events)
    (target : canonical (base + 327) = true) (fit : (wire x sig).length ≤ 300) :
    let z := publishEntry l base (execute recordGuard v)
    z.regs.rdi = state + 192 ∧ z.regs.rsi = work + 1808 ∧
      z.regs.rdx = BitVec.ofNat 64 (wire x sig).length ∧ z.regs.rsp = work - 8 ∧
      Copy.X86_64.continuation z = base + 325 := by
  have cursor : v.regs.rax = v.regs.r12 + BitVec.ofNat 64 (wire x sig).length := by rw [h.dest,h.cursor]
  obtain ⟨_,sp,live,st,r12,guard⟩ := final_guard h.candidate h.pc h.copy.transfer.live target cursor
  rcases guard with ⟨big,_⟩ | ⟨_,_,len⟩
  · omega
  obtain ⟨_,_,top,_,_,dst,src,count⟩ := Discv5.RecordBuild.X86_64.publish_args live
  rw [st,h.ptr] at dst
  rw [r12,h.dest] at src
  rw [sp,h.stack] at top
  refine ⟨dst,src,count.trans len,congrArg (fun r => r - 8#64) top,?_⟩
  let z := execute publishArgs (execute recordGuard v)
  change (z.mem.writeSize .q (z.regs.rsp - 8#64) _).readSize .q (z.regs.rsp - 8#64) = _
  rw [Crypto.X86_64.read64_write64];rfl
end Discv5.RecordBuild.X86_64
