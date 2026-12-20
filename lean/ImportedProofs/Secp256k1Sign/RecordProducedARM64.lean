import ImportedProofs.Secp256k1Sign.RecordSealedARM64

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

structure Produced (l : LinkLayout) (base state work : Address) (x : Input)
    (sk : Vector UInt8 32) (m : Arm64.Memory) (sig : ByteArray) (s t u v : State)
    (xs : List RLPHeader.ARM64.Access) (ys : List RLPBytes.ARM64.Access)
    (events : List Observation) : Prop where
  header : ListRun l base state work .record x s t xs
  sealedRun : Sealed l base state work x sk m sig t u ys
  copy : AppendRun l base state work .record x (unpack sig) u v events
  candidate : Candidate m v.mem state work x sk sig
  cursor : v.readReg64 .x0 = work + 1808 + BitVec.ofNat 64 (wire x sig).length
  pc : v.pc = base + 0xf4
  stack : v.sp = work
  ptr : v.readReg64 .x19 = state

theorem produce (signed : SignResult state work x sk m s.mem 0)
    (pc : s.pc = base + listStart .record) (top : s.sp = work)
    (st : s.readReg64 .x19 = state) (len : s.readReg64 .x20 = BitVec.ofNat 64 (payload x).length)
    (space : Space state work)
    (header : HeaderWindow state work (listCall l base .record s))
    (raw : ∀ t xs, ListRun l base state work .record x s t xs →
      SignatureWindow state work (signatureCall l t))
    (loan : ∀ sig t u xs ys, ListRun l base state work .record x s t xs →
      Sealed l base state work x sk m sig t u ys →
      CopyLoan (scratchInput work) (scratchOutput work) (bodyCall l base .record u)) :
    ∃ sig t u v xs ys events, Produced l base state work x sk m sig s t u v xs ys events := by
  obtain ⟨t,xs,first⟩ := list_run pc top signed.fits len signed.prior header
  obtain ⟨sig,u,ys,second⟩ := first.seal signed st len (raw t xs first)
  obtain ⟨v,events,copy,rest⟩ := second.assemble space (loan sig t u xs ys first second)
  obtain ⟨candidate,cursor,ip,sp,ptr⟩ := rest
  exact ⟨sig,t,u,v,xs,ys,events,first,second,copy,candidate,cursor,ip,sp,ptr⟩

theorem Produced.public {m' sk' sig' s' t' u' v' xs' ys' events'}
    (one : Produced l base state work x sk m sig s t u v xs ys events)
    (two : Produced l base state work x sk' m' sig' s' t' u' v' xs' ys' events')
    (release : reference x sk = reference x sk') :
    xs = xs' ∧ ys.map byteAccess = ys'.map byteAccess ∧ events = events' ∧
      (wire x sig).length = (wire x sig').length ∧
      ((wire x sig).length ≤ 300 → wire x sig = wire x sig') := by
  refine ⟨one.header.public two.header,?_,one.copy.public two.copy,one.candidate.disclosure two.candidate release⟩
  have pc : t.pc = base + 0xdc := by rw [one.header.pc,one.header.start,BitVec.add_assoc];rfl
  have pc' : t'.pc = base + 0xdc := by rw [two.header.pc,two.header.start,BitVec.add_assoc];rfl
  exact one.sealedRun.called.public two.sealedRun.called ((signature_args l pc).1.trans (signature_args l pc').1.symm)

end Discv5.RecordBuild.ARM64
