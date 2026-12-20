import ImportedProofs.Secp256k1Sign.RecordChangeEmitAccessX86_64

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

def publish (x : Input) (req : Request) (key : Fn) (sk : Vector UInt8 32)
    (before saved : StateBytes) (access : EmitAccess g actual s)
    (ordered : Ordered x)
    (valid : req.Valid)
    (val : key.val = ofBytesBE sk.toList)
    (room : 328 ≤ Action.X86_64.capacity s - 24 - Action.X86_64.used s)
    (resumed : Resume before saved x req.writes sk (Action.X86_64.capacity s) (Action.X86_64.used s)
      (stateAt (byteView s.mem) (stateAddress s)) 0)
    (separate : ∀ i < 2096, let a := stateAddress s + BitVec.ofNat 64 i
      ¬LocalWrite s a ∧ ¬(actionBytes s).Contains a ∧ ¬(usedWord s).Contains a) :
    Publication g actual s :=
  ⟨x,req,key,sk,before,saved,access.establish resumed room,
    ordered,valid,val,room,resumed,separate⟩

theorem Publication.record_length (a : Publication g actual s) :
    ∃ bs, wire a.x a.req.writes a.sk = some bs ∧ cachedLength s = bs.size ∧ bs.size ≤ 300 :=
  emit_length a.resumed

theorem Publication.public (a : Publication g actual s) (b : Publication g actual u)
    (release : wire a.x a.req.writes a.sk = wire b.x b.req.writes b.sk)
    (pc : s.rip = u.rip) (stack : s.regs.rsp = u.regs.rsp) (back : continuation s = continuation u)
    (root : stateAddress s = stateAddress u) (arg : s.regs.rdi = u.regs.rdi)
    (buffer : Action.X86_64.buffer s = Action.X86_64.buffer u)
    (used : Action.X86_64.used s = Action.X86_64.used u) : SamePublic s u := by
  obtain ⟨bs,one,left,_⟩ := a.record_length
  obtain ⟨cs,two,right,_⟩ := b.record_length
  rw [one,two] at release
  have len := left.trans ((congrArg ByteArray.size (Option.some.inj release)).trans right.symm)
  have capacity := a.entry.capacityHeader.trans b.entry.capacityHeader.symm
  exact ⟨pc,stack,back,root,len,congrArg (· + 8#64) arg,congrArg (· + 16#64) arg,buffer,capacity,used⟩

end Discv5.RecordChange.X86_64
