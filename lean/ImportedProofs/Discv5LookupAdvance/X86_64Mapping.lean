import ImportedProofs.Discv5LookupAdvance.X86_64Geometry
namespace Discv5.LookupAdvance.X86_64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.X86_64
open SendMessage (Layout)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {peers : Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {j : Fin 16} {cand : Candidate} {progress : Progress}

structure DistanceMapping (a : LookupDistances.X86_64.Authority) (s : Cpu) (code : Address → Prop) : Prop where
  callerImage : LookupDistances.X86_64.ImageLoaded s.rip s.mem
  calleeImage : Discv5.LogDistance.X86_64.ImageLoaded (LookupDistances.X86_64.calleeAddress s.rip) s.mem
  callerCodeValid : (LookupDistances.X86_64.callerCode s).Valid
  calleeCodeValid : (LookupDistances.X86_64.calleeCode s).Valid
  calleeBelow : 11440 ≤ s.rip.toNat
  separateCode : (LookupDistances.X86_64.calleeCode s).Disjoint (LookupDistances.X86_64.callerCode s)
  returnStackCanonical : canonical (s.regs.rsp + 8#64) = true
  callerExecutable : ∀ addr, (LookupDistances.X86_64.callerCode s).Contains addr → a.executable addr
  calleeExecutable : ∀ addr, (LookupDistances.X86_64.calleeCode s).Contains addr → a.executable addr
  targetReadable : ∀ addr, (LookupDistances.X86_64.targetId s).Contains addr → a.readable addr
  remoteReadable : ∀ addr, (LookupDistances.X86_64.remoteId s).Contains addr → a.readable addr
  stackReadable : ∀ addr, (LookupDistances.X86_64.stack s).Contains addr → a.readable addr
  stackWritable : ∀ addr, (LookupDistances.X86_64.stack s).Contains addr → a.writable addr
  returnReadable : ∀ addr, (LookupDistances.X86_64.returnSlot s).Contains addr → a.readable addr
  stackCanonical : canonical (s.regs.rsp - 56#64) = true
  calleeCanonical : canonical (LookupDistances.X86_64.calleeAddress s.rip) = true
  calleeLoopCanonical : canonical (LookupDistances.X86_64.calleeAddress s.rip + 7#64) = true
  calleeHitCanonical : canonical (LookupDistances.X86_64.calleeAddress s.rip + 40#64) = true
  resumeCanonical : canonical (LookupDistances.X86_64.resume s.rip) = true
  branchCanonical : ∀ off : Address, off ∈ [37, 71, 101, 106] → canonical (s.rip + off) = true
  returnCanonical : canonical (continuation s) = true
  returnExecutable : a.executable (continuation s)
  returnSeparate : ¬(LookupDistances.X86_64.callerCode s).Contains (continuation s) ∧
    ¬(LookupDistances.X86_64.calleeCode s).Contains (continuation s)
  bodyText : ∀ q, (LookupDistances.X86_64.callerCode s).Contains q → code q
  logText : ∀ q, (LookupDistances.X86_64.calleeCode s).Contains q → code q
  backText : code (continuation s)

end Discv5.LookupAdvance.X86_64
