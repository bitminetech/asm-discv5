import ImportedProofs.Secp256k1Sign.RecordSealedX86_64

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

structure Produced (a : RLPHeader.X86_64.Authority) (b : RLPBytes.X86_64.Authority) (g : Grants)
    (l : LinkLayout) (base state work : Address) (x : Input)
    (sk : Vector UInt8 32) (m : Arm64.Memory) (sig : ByteArray) (s t u v : Cpu)
    (xs : List RLPHeader.X86_64.Access) (ys : List RLPBytes.X86_64.Access)
    (events : List Observation) : Prop where
  header : ListRun a l base state work .record x s t xs
  sealedRun : Sealed b l base state work x sk m sig t u ys
  copy : AppendRun g l base state work .record x (unpack sig) u v events
  candidate : Candidate m (byteView v.mem) state work x sk sig
  cursor : v.regs.rax = work + 1808 + BitVec.ofNat 64 (wire x sig).length
  pc : v.rip = base + 283
  stack : v.regs.rsp = work
  ptr : v.regs.rbx = state
  dest : v.regs.r12 = work + 1808

theorem produce (signed : SignResult state work x sk m (byteView s.mem) 0)
    (pc : s.rip = base + listStart .record) (top : s.regs.rsp = work) (live : s.ms = none)
    (st : s.regs.rbx = state) (len : s.regs.rbp = BitVec.ofNat 64 (payload x).length)
    (space : Space state work) (slot : ReturnSpace state work work)
    (header : HeaderWindow a state work (listCall l base .record s))
    (raw : ∀ t xs, ListRun a l base state work .record x s t xs →
      SignatureWindow b state work (signatureCall l base t))
    (loan : ∀ sig t u xs ys, ListRun a l base state work .record x s t xs →
      Sealed b l base state work x sk m sig t u ys →
      CopyLoan g (scratchInput work) (scratchOutput work) (bodyCall l base .record u)) :
    ∃ sig t u v xs ys events, Produced a b g l base state work x sk m sig s t u v xs ys events := by
  obtain ⟨t,xs,first⟩ := list_run pc top live signed.fits len signed.prior (by rw [top];exact slot) header
  obtain ⟨sig,u,ys,second⟩ := first.seal signed st len (by rw [first.stack];exact slot) (raw t xs first)
  obtain ⟨v,events,copy,rest⟩ := second.assemble space (by rw [second.stack];exact slot) (loan sig t u xs ys first second)
  obtain ⟨candidate,cursor,ip,sp,ptr,dest⟩ := rest
  exact ⟨sig,t,u,v,xs,ys,events,first,second,copy,candidate,cursor,ip,sp,ptr,dest⟩

theorem Produced.public {m' sk' sig' s' t' u' v' xs' ys' events' a' b' g'}
    (one : Produced a b g l base state work x sk m sig s t u v xs ys events)
    (two : Produced a' b' g' l base state work x sk' m' sig' s' t' u' v' xs' ys' events')
    (release : reference x sk = reference x sk') :
    xs = xs' ∧ ys.map byteAccess = ys'.map byteAccess ∧ events = events' ∧
      (wire x sig).length = (wire x sig').length ∧
      ((wire x sig).length ≤ 300 → wire x sig = wire x sig') := by
  refine ⟨one.header.public two.header,?_,one.copy.public two.copy,one.candidate.disclosure two.candidate release⟩
  apply one.sealedRun.called.public two.sealedRun.called rfl
  change (execute signatureArgs t).regs.rsp - 8 = (execute signatureArgs t').regs.rsp - 8
  rw [(signature_args one.header.done.restored.2.2.1).2.2.2.1,
    (signature_args two.header.done.restored.2.2.1).2.2.2.1,one.header.stack,two.header.stack]

end Discv5.RecordBuild.X86_64
