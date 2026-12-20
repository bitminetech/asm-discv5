import ImportedProofs.Secp256k1Sign.RecordCandidate

namespace Discv5.RecordBuild
open Discv5.Baseline (Address)
open Arm64 (Memory)

structure ToAppend (kind : Envelope) (work : Address) (x : Input) (sig : Bytes) (m : Memory) : Prop where
  fits : (payload x).length ≤ 233
  size : kind = .record → sig.length = 64
  prior : Buffer m work (payload x)
  front : Buffer m (kind.dest work) (kind.front (payload x).length sig)

variable {kind : Envelope} {state work : Address} {x : Input} {sig : Bytes} {m n t : Memory}

theorem Envelope.Written.content (head : Envelope.Written .content state work x m t)
    (fit : (payload x).length ≤ 233) :
    ToAppend .content work x [] t ∧
      Envelope.content.dest work + BitVec.ofNat 64 (Envelope.content.bytes (payload x).length).length =
        Envelope.content.cursor work (payload x).length := by
  refine ⟨⟨fit,by simp,head.prior,head.encoded⟩,?_⟩
  simp [Envelope.cursor,Envelope.start,Envelope.amount,Envelope.dest,BitVec.ofNat_add,BitVec.add_assoc]

theorem SigWritten.record {bytes : ByteArray} (written : SigWritten state work x bytes m t)
    (fit : (payload x).length ≤ 233) (len : bytes.size = 64) :
    ToAppend .record work x (unpack bytes) t :=
  ⟨fit,fun _ => by simpa [unpack] using len,written.prior,written.front⟩

theorem ToAppend.keep (pos : ToAppend kind work x sig m)
    (same : ∀ i < 2112, t.cells (work + BitVec.ofNat 64 i) = m.cells (work + BitVec.ofNat 64 i)) :
    ToAppend kind work x sig t := by
  have fit := pos.fits
  have room := (kind.body_bounds fit).2
  have len := (kind.split (x := x) pos.size).2
  exact ⟨fit,pos.size,pos.prior.in_work 0 (by simp) (by omega) same,
    pos.front.in_work kind.offset rfl (by omega) same⟩

structure Assembled (kind : Envelope) (state work : Address) (x : Input) (sig : Bytes)
    (m t : Memory) (endPtr : Address) : Prop where
  kept : StateKept m t state
  prior : Buffer t work (payload x)
  full : Buffer t (kind.dest work) (kind.encoded x sig)
  next : endPtr = kind.dest work + BitVec.ofNat 64 (kind.encoded x sig).length

theorem Envelope.BodyWritten.assemble {endPtr : Address}
    (built : Envelope.BodyWritten kind state work x sig n t) (same : StateKept m n state)
    (next : endPtr = kind.dest work + BitVec.ofNat 64 (kind.encoded x sig).length) :
    Assembled kind state work x sig m t endPtr :=
  ⟨same.trans built.kept,built.prior,built.full,next⟩

theorem Assembled.candidate {endPtr : Address} {bytes : ByteArray} {sk : Vector UInt8 32}
    (built : Assembled .record state work x (unpack bytes) m t endPtr)
    (space : Space state work) (fits : (payload x).length ≤ 233)
    (ok : signature x sk = .ok bytes) (size : bytes.size = 64) (before : StateKept n m state) :
    Candidate n t state work x sk bytes ∧ endPtr = work + 1808 + BitVec.ofNat 64 (wire x bytes).length :=
  ⟨⟨space,fits,ok,size,before.trans built.kept,built.full⟩,built.next⟩

end Discv5.RecordBuild
