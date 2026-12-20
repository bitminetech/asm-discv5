import ImportedProofs.Secp256k1Sign.RecordChangeIssueX86_64


namespace Discv5.RecordChange.X86_64

open X86
open Crypto.X86_64 (byteView)
open Discv5.Baseline (Address)
open Discv5.EmitRecord.X86_64
open Discv5.RecordBuild (Input stateAt)
open Discv5.RecordBuild.Change
open EthLibIdentity.Cryptography.Secp256k1 (Fn ofBytesBE)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {g : Grants} {actual : Nat} {s u : Cpu}

variable {initial second : Cpu} {x : Input} {req : Request}
    {sk other : Vector UInt8 32} {key alt : Fn} {buffer : Address} {used : Nat}
    {a : Publication g actual s} {b : Publication g actual u}

theorem Issued.finish {t tr}
    (h : Issued g actual initial s x req sk key buffer used a) (done : a.Done t tr) :
    ∃ bs, wire x req.writes sk = some bs ∧ Appended t.mem.read buffer used bs ∧
      Outcome x req sk key (stateAt (byteView initial.mem) (rootPtr initial))
        (stateAt (byteView t.mem) (rootPtr initial)) used (some (action used bs)) := by
  obtain ⟨bs,append,post⟩ := done.appended
  have encoded := post.emitted a.val
  rw [h.data,h.request,h.secret] at encoded
  rw [h.bufferAddr,h.usedCount] at append
  rw [h.data,h.request,h.secret,h.identity,h.before,h.state,h.usedCount] at post
  exact ⟨bs,encoded,append,post⟩

theorem Issued.pair
    (left : Issued g actual initial s x req sk key buffer used a)
    (right : Issued g actual second u x req other alt buffer used b)
    (eq : SameCall initial second) (release : Release x req sk other) :
    ∃ t v tr bs, a.Done t tr ∧ b.Done v tr ∧
      Appended t.mem.read buffer used bs ∧ Appended v.mem.read buffer used bs ∧
      Outcome x req sk key (stateAt (byteView initial.mem) (rootPtr initial))
        (stateAt (byteView t.mem) (rootPtr initial)) used (some (action used bs)) ∧
      Outcome x req other alt (stateAt (byteView second.mem) (rootPtr second))
        (stateAt (byteView v.mem) (rootPtr second)) used (some (action used bs)) := by
  have agreement : wire a.x a.req.writes a.sk = wire b.x b.req.writes b.sk := by
    rw [left.data,left.request,left.secret,right.data,right.request,right.secret]
    exact release.wire_eq
  have same := a.public b agreement
    (by rw [left.ip,right.ip,eq.pc])
    (by rw [left.stack,right.stack,eq.stack])
    (by rw [left.back,right.back,eq.pc])
    (left.state.trans (eq.root.trans right.state.symm))
    (left.scratch.trans (eq.scratch.trans right.scratch.symm))
    (left.bufferAddr.trans right.bufferAddr.symm) (left.usedCount.trans right.usedCount.symm)
  obtain ⟨t,v,tr,one,two⟩ := publish_pair a b same
  obtain ⟨bs,encoded,append,post⟩ := left.finish one
  obtain ⟨cs,otherEncoded,otherAppend,otherPost⟩ := right.finish two
  have bytes := Option.some.inj (encoded.symm.trans (release.wire_eq.trans otherEncoded))
  subst cs
  exact ⟨t,v,tr,bs,one,two,append,otherAppend,post,otherPost⟩

end Discv5.RecordChange.X86_64
