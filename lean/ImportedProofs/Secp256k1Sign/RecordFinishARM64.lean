import ImportedProofs.Secp256k1Sign.RecordEnclosedARM64
import ImportedProofs.Secp256k1Sign.RecordProducedARM64

namespace Discv5.RecordBuild.ARM64
open Discv5.Baseline (Address)
set_option maxRecDepth 46000
set_option maxHeartbeats 4000000
attribute [local irreducible] signature wire

variable {state work base : Address} {l : LinkLayout} {x : Input} {sk : Vector UInt8 32}
  {m : Arm64.Memory} {sig : ByteArray}

open Arm64 Crypto.ARM64.Imported
open Discv5.Copy.ARM64 (Observation)
variable {s t u : State} {xs : List RLPHeader.ARM64.Access}
    {ys : List RLPBytes.ARM64.Access} {events : List Observation}

variable {v : State}

attribute [local irreducible] reference

inductive Publication (l : LinkLayout) (x : Input) (sig : ByteArray) (v : State) :
    State → List Observation → Prop where
  | reject (big : 300 < (wire x sig).length) : Publication l x sig v (runDecoded recordGuard v) []
  | release {t events} (small : (wire x sig).length ≤ 300)
      (copy : Transfer (publishEntry l v) t (wire x sig) events) :
      Publication l x sig v (succeeded t) events

structure ExitPoint (base state work : Address) (x : Input) (sk : Vector UInt8 32)
    (m : Arm64.Memory) (out : State) : Prop where
  pc : out.pc = base + 0x120
  stack : out.sp = work
  live : out.status = .Running
  result : EndResult m out.mem state (out.readReg64 .x0) x sk

theorem Produced.finish (h : Produced l base state work x sk m sig s t u v xs ys events)
    (write : v.mem.canWrite (state + 184) 8 = true)
    (loan : (wire x sig).length ≤ 300 → CopyLoan ⟨work,2112⟩ ⟨state,2096⟩ (publishEntry l v)) :
    ∃ out trace, Publication l x sig v out trace ∧ ExitPoint base state work x sk m out := by
  obtain ⟨_,top,live,_,guard⟩ := final_guard h.candidate h.pc h.stack h.cursor
  rcases guard with ⟨big,pc,done⟩ | ⟨small,_⟩
  · exact ⟨_,_,.reject big,pc,top,live.trans h.copy.transfer.live,done⟩
  obtain ⟨last,trace,ran,pc,stack,running,done⟩ := final_commit h.candidate h.pc h.stack h.ptr h.cursor
    small write (loan small)
  exact ⟨_,_,.release small ran,pc,stack,running,done⟩

theorem ExitPoint.sign_error (result : SignResult state work x sk m s.mem (s.readReg64 .x0))
    (rc : s.readReg64 .x0 ≠ 0) (pc : s.pc = base + (if s.readReg64 .x0 = 0 then 0xcc else 0x120))
    (top : s.sp = work) (live : s.status = .Running) : ExitPoint base state work x sk m s := by
  rw [if_neg rc] at pc
  exact ⟨pc,top,live,(result.failure rc).1⟩

theorem ExitPoint.too_long {i : State} (h : Measured base state work x sk i s)
    (big : 233 < (payload x).length) :
    ExitPoint base state work x sk i.mem s :=
  ⟨(h.decline big).1,h.stack,h.live,(h.decline big).2⟩

theorem Produced.publish_args (h : Produced l base state work x sk m sig s t u v xs ys events)
    (write : v.mem.canWrite (state + 184) 8 = true) (fit : (wire x sig).length ≤ 300) :
    let z := publishEntry l v
    z.pc = target l base .publish ∧ z.readReg64 .lr = base + 0x11c ∧ z.sp = work ∧
      z.readReg64 .x0 = state + 192 ∧ z.readReg64 .x1 = work + 1808 ∧
      z.readReg64 .x2 = BitVec.ofNat 64 (wire x sig).length := by
  obtain ⟨mem,sp,_,st,guard⟩ := final_guard h.candidate h.pc h.stack h.cursor
  rcases guard with ⟨big,_⟩ | ⟨_,ip,len⟩
  · omega
  obtain ⟨pc,ra,_,_,top,_,dst,src,count⟩ := publish_call l ip (by rw [mem,st,h.ptr];exact write)
  rw [st,h.ptr] at dst
  rw [sp] at src top
  exact ⟨pc,ra,top,dst,src,count.trans len⟩
end Discv5.RecordBuild.ARM64
