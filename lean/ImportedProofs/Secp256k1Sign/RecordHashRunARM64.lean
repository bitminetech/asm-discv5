import ImportedProofs.Secp256k1Sign.RecordContentARM64
import ImportedProofs.Secp256k1Sign.RecordHashed

namespace Discv5.RecordBuild.ARM64
open Discv5.Baseline (Address)
set_option maxRecDepth 42000
set_option maxHeartbeats 3500000

variable {state work base : Address} {l : LinkLayout} {x : Input}

open Arm64 Crypto.ARM64.Imported
open Discv5.Hash.ARM64 hiding Address
open Discv5.Copy.ARM64 (Observation)

variable {s t s' t' u : State} {copy sha keccak : Address} {calls : CallWords}
    {seen seen' : CallTrace} {events : List Observation}

structure HashRun (l : LinkLayout) (base state work copy sha keccak : Address) (calls : CallWords)
    (x : Input) (s t : State) (seen : CallTrace) : Prop where
  entry : Entry (target l base .digest) copy sha keccak calls (digestCall l s)
  run : Completed (target l base .digest) copy sha keccak calls (digestCall l s) t seen
  scheduled : WholeInterleaving (target l base .digest) copy sha keccak calls (digestCall l s) t seen
  bound : seen.length ≤ instructionBound (digestCall l s)
  source : (digestCall l s).readReg64 .x0 = work + 1408
  size : ((digestCall l s).readReg64 .x1).toNat = (content x).length
  dst : digestAddress (digestCall l s) = work + 1776
  selected : selector (digestCall l s) = 1
  top : (digestCall l s).sp = work
  link : (digestCall l s).readReg64 .lr = base + 0xac
  written : Hashed state work x s.mem t.mem
  pc : t.pc = base + 0xac
  live : t.status = .Running
  stack : t.sp = work
  stateReg : t.readReg64 .x19 = state
  count : t.readReg64 .x20 = BitVec.ofNat 64 (payload x).length
  rc : t.readReg64 .x0 = 0

theorem hash_run (body : AppendRun l base state work .content x [] u s events)
    (fit : (payload x).length ≤ 233) (st : u.readReg64 .x19 = state)
    (len : u.readReg64 .x20 = BitVec.ofNat 64 (payload x).length)
    (room : HashSpace state work (stackOwned (digestCall l s)).Contains)
    (grant : Entry (target l base .digest) copy sha keccak calls (digestCall l s)) :
    ∃ t seen, HashRun l base state work copy sha keccak calls x s t seen := by
  obtain ⟨_,back,sp,stateReg,count,src,size,dst,select,mem,buffer⟩ := body.digest fit
  obtain ⟨t,seen,run,live,pc,bound⟩ := _root_.ARM64.discv5_hash.equal.termination _ _ _ _ _ _ grant
  have abi := (_root_.ARM64.discv5_hash.equal.abi _ _ _ _ _ _ _ _ grant run).2
  have frame := (_root_.ARM64.discv5_hash.equal.memorySafety _ _ _ _ _ _ _ _ grant run).2
  have scheduled := (_root_.ARM64.discv5_hash.equal.concurrency _ _ _ _ _ _ _ _ grant run).2.1
  obtain ⟨rc,value⟩ := digest_run grant run select size fit buffer
  refine ⟨t,seen,grant,run,scheduled,bound,src,size,dst,select,sp,back,?_,pc.trans back,live,
    abi.stack.trans sp,(congrFun abi.nonvolatile ⟨1,by decide⟩).trans (stateReg.trans st),
    (congrFun abi.nonvolatile ⟨2,by decide⟩).trans (count.trans len),rc⟩
  apply room.hashed fit body.result.prior
  · intro q outside away
    have h := frame q outside (by rw [digestRegion,digestAddress,dst];exact away)
    rw [mem] at h
    exact h
  · rw [digestAddress,dst] at value
    exact value

theorem HashRun.public (a : HashRun l base state work copy sha keccak calls x s t seen)
    (b : HashRun l base state work copy sha keccak calls x s' t' seen') : seen = seen' := by
  apply _root_.ARM64.discv5_hash.equal.publicTrace _ _ _ _ _ _ _ _ _ _ _ a.entry b.entry _ a.run b.run
  exact ⟨a.source.trans b.source.symm,BitVec.eq_of_toNat_eq (a.size.trans b.size.symm),
    a.dst.trans b.dst.symm,a.top.trans b.top.symm,a.selected.trans b.selected.symm,a.link.trans b.link.symm⟩

end Discv5.RecordBuild.ARM64
