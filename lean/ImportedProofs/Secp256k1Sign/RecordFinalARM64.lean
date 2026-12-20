import ImportedProofs.Secp256k1Sign.RecordCandidate
import ImportedProofs.Secp256k1Sign.RecordSealARM64

namespace Discv5.RecordBuild.ARM64
open Discv5.Baseline (Address)
set_option maxRecDepth 35000
set_option maxHeartbeats 6000000
attribute [local irreducible] wire reference signature

open Arm64 Crypto.ARM64.Imported
open Discv5.Copy.ARM64 (size source destination continuation Observation)

def publishEntry (l : LinkLayout) (s : State) :=
  runDecoded (publishArgs ++ [branch l .publish]) (runDecoded recordGuard s)

def succeeded (s : State) := runDecoded [.moveWide .W64 .MOVZ .x0 0 0] s

variable {base state work : Address} {s : State} {x : Input} {sk : Vector UInt8 32}
  {sig : ByteArray} {initial : Memory} {l : LinkLayout}

theorem final_guard (c : Candidate initial s.mem state work x sk sig)
    (pc : s.pc = base + 0xf4) (stack : s.sp = work)
    (cursor : s.readReg64 .x0 = work + 1808 + BitVec.ofNat 64 (wire x sig).length) :
    let t := runDecoded recordGuard s
    t.mem = s.mem ∧ t.sp = work ∧ t.status = s.status ∧ t.readReg64 .x19 = s.readReg64 .x19 ∧
    ((300 < (wire x sig).length ∧ t.pc = base + 0x120 ∧
        EndResult initial t.mem state (t.readReg64 .x0) x sk) ∨
     ((wire x sig).length ≤ 300 ∧ t.pc = base + 0x10c ∧
        t.readReg64 .x2 = BitVec.ofNat 64 (wire x sig).length)) := by
  have bound := c.extent
  obtain ⟨ip,mem,live,sp,ptr,rc,len⟩ := record_guard (n := (wire x sig).length) pc
    (by omega) (by rw [stack,cursor])
  refine ⟨mem,sp.trans stack,live,ptr,?_⟩
  split at ip
  · rename_i big
    exact .inl ⟨big,ip,rc.symm ▸ c.decline big mem⟩
  · rename_i fit
    exact .inr ⟨Nat.le_of_not_gt fit,ip,len⟩

theorem final_commit (c : Candidate initial s.mem state work x sk sig)
    (pc : s.pc = base + 0xf4) (stack : s.sp = work) (ptr : s.readReg64 .x19 = state)
    (cursor : s.readReg64 .x0 = work + 1808 + BitVec.ofNat 64 (wire x sig).length)
    (small : (wire x sig).length ≤ 300) (write : s.mem.canWrite (state + 184) 8 = true)
    (loan : CopyLoan ⟨work,2112⟩ ⟨state,2096⟩ (publishEntry l s)) :
    ∃ t events, Transfer (publishEntry l s) t (wire x sig) events ∧
      (succeeded t).pc = base + 0x120 ∧ (succeeded t).sp = work ∧ (succeeded t).status = .Running ∧
      EndResult initial (succeeded t).mem state ((succeeded t).readReg64 .x0) x sk := by
  obtain ⟨mem,sp,_,st,guard⟩ := final_guard c pc stack cursor
  rcases guard with ⟨big,_⟩ | ⟨_,ip,len⟩
  · omega
  have permission : (runDecoded recordGuard s).mem.canWrite
      ((runDecoded recordGuard s).readReg64 .x19 + 184#64) 8 = true := by rw [mem,st,ptr];exact write
  obtain ⟨_,back,_,store,top,_,dst,src,count⟩ := publish_call l ip permission
  rw [st,ptr] at dst
  rw [sp] at src top
  rw [mem,st,ptr,len] at store
  have sizeEq : size (publishEntry l s) = (wire x sig).length := by
    unfold size publishEntry
    rw [count,len,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  obtain ⟨t,events,done,written⟩ := loan.publish c.space small src dst sizeEq c.ready store
  refine ⟨t,events,done,?_,done.stack.trans top,done.live,?_⟩
  · change t.pc + 4 = _
    rw [done.pc,continuation,publishEntry,back,BitVec.add_assoc];rfl
  · apply c.commit small
    change StateKept _ t.mem state
    rw [written];intro i _;rfl

end Discv5.RecordBuild.ARM64
