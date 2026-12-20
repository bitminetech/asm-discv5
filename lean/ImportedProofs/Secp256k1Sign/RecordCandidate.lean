import ImportedProofs.Secp256k1Sign.RecordSeal

namespace Discv5.RecordBuild
open Discv5.Baseline (Address)
open Arm64 (Memory)

set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
attribute [local irreducible] signature reference digest Crypto.Secp256k1.Sign.reference

def wire (x : Input) (sig : ByteArray) := signed x (unpack sig)

structure Candidate (initial current : Memory) (state work : Address) (x : Input) (sk : Vector UInt8 32)
    (sig : ByteArray) : Prop where
  space : Space state work
  fits : (payload x).length ≤ 233
  ok : signature x sk = .ok sig
  size : sig.size = 64
  before : StateKept initial current state
  ready : Buffer current (work + 1808) (wire x sig)

variable {initial m n t : Memory} {state work : Address} {x : Input}
  {sk : Vector UInt8 32} {sig : ByteArray}

theorem Envelope.BodyWritten.candidate
    (done : Envelope.BodyWritten .record state work x (unpack sig) m t)
    (space : Space state work) (fits : (payload x).length ≤ 233)
    (ok : signature x sk = .ok sig) (size : sig.size = 64) (before : StateKept initial m state) :
    Candidate initial t state work x sk sig :=
  ⟨space,fits,ok,size,before.trans done.kept,done.full⟩

theorem Candidate.extent (c : Candidate initial m state work x sk sig) : (wire x sig).length ≤ 302 :=
  (signed_extent c.fits c.size).2

theorem Candidate.decline (c : Candidate initial m state work x sk sig)
    (large : 300 < (wire x sig).length) (same : n = m) :
    EndResult initial n state 4 x sk :=
  too_long c.fits c.ok large (same.symm ▸ c.before)

theorem Candidate.commit (c : Candidate initial m state work x sk sig)
    (small : (wire x sig).length ≤ 300) (post : StateKept (published m state (wire x sig)) t state) :
    EndResult initial t state 0 x sk :=
  commit_result c.fits c.ok small c.before post

theorem Candidate.disclosure {m' n' : Memory} {sk' : Vector UInt8 32} {sig' : ByteArray}
    (left : Candidate initial m state work x sk sig) (right : Candidate m' n' state work x sk' sig')
    (release : reference x sk = reference x sk') :
    (wire x sig).length = (wire x sig').length ∧
      ((wire x sig).length ≤ 300 → wire x sig = wire x sig') := by
  have size : (wire x sig).length = (wire x sig').length :=
    (signed_extent left.fits left.size).1.trans (signed_extent right.fits right.size).1.symm
  refine ⟨size,?_⟩
  intro ok
  have other : (wire x sig').length ≤ 300 := size ▸ ok
  unfold wire at *
  rw [signed_result left.fits left.ok,signed_result right.fits right.ok,if_pos ok,if_pos other] at release
  have eq := Option.some.inj (congrArg Prod.snd release)
  have bytes := congrArg (fun b : ByteArray => b.data.toList.map UInt8.toBitVec) eq
  simpa [pack,List.map_map,Function.comp_def] using bytes

end Discv5.RecordBuild
