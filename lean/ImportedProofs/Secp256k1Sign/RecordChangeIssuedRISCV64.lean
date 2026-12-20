import ImportedProofs.Secp256k1Sign.RecordChangeIssueRISCV64


namespace Discv5.RecordChange.RISCV64

open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.Baseline (Address)
open Discv5.EmitRecord.RISCV64
open Discv5.RecordBuild (Input stateAt)
open Discv5.RecordBuild.Change
open EthLibIdentity.Cryptography.Secp256k1 (Fn ofBytesBE)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

open Discv5.LogDistance.RISCV64 (link)
open Discv5.Bucket.RISCV64 (stackPointer)

variable {p : Placement} {base : Address} {actual : Nat} {s u : Machine}

variable {initial second : Crypto.RISCV64.CPU} {x : Input} {req : Request}
    {sk other : Vector UInt8 32} {key alt : Fn} {buffer : Address} {used : Nat}
    {a : Publication p base actual s} {b : Publication p base actual u}

theorem Issued.finish {t tr}
    (h : Issued p base actual initial s x req sk key buffer used a) (done : a.Done t tr) :
    ∃ bs, wire x req.writes sk = some bs ∧ Appended (view p t).byteAt buffer used bs ∧
      Outcome x req sk key (stateAt initial.mem (rootPtr initial))
        (window (view p t).byteAt (rootPtr initial)) used (some (action used bs)) := by
  obtain ⟨bs,append,post⟩ := done.appended
  have encoded := post.emitted a.val
  rw [h.data,h.request,h.secret] at encoded
  rw [h.bufferAddr,h.usedCount] at append
  rw [h.data,h.request,h.secret,h.identity,h.before,h.state,h.usedCount] at post
  exact ⟨bs,encoded,append,post⟩

theorem Issued.pair
    (left : Issued p base actual initial s x req sk key buffer used a)
    (right : Issued p base actual second u x req other alt buffer used b)
    (eq : SameCall initial second) (release : Release x req sk other) :
    ∃ t v tr bs, a.Done t tr ∧ b.Done v tr ∧
      Appended (view p t).byteAt buffer used bs ∧ Appended (view p v).byteAt buffer used bs ∧
      Outcome x req sk key (stateAt initial.mem (rootPtr initial))
        (window (view p t).byteAt (rootPtr initial)) used (some (action used bs)) ∧
      Outcome x req other alt (stateAt second.mem (rootPtr second))
        (window (view p v).byteAt (rootPtr second)) used (some (action used bs)) := by
  have agreement : wire a.x a.req.writes a.sk = wire b.x b.req.writes b.sk := by
    rw [left.data,left.request,left.secret,right.data,right.request,right.secret]
    exact release.wire_eq
  have same := a.public b agreement
    (by rw [left.stack,right.stack,frameSP,frameSP,eq.stack])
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

end Discv5.RecordChange.RISCV64
