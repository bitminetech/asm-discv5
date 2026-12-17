import ImportedProofs.Discv5LookupAdvance.ARM64Geometry
namespace Discv5.LookupAdvance.ARM64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.ARM64
open SendMessage (Layout)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {peers : Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {j : Fin 16} {cand : Candidate} {progress : Progress}

structure DistanceMapping (s : State) (code : Address → Prop) : Prop where
  callerImage : LookupDistances.ARM64.ImageLoaded s.pc s.mem
  calleeImage : Discv5.LogDistance.ARM64.ImageLoaded (LookupDistances.ARM64.calleeAddress s.pc) s.mem
  callerCodeValid : (LookupDistances.ARM64.callerCode s).Valid
  calleeCodeValid : (LookupDistances.ARM64.calleeCode s).Valid
  calleeBelow : 11936 ≤ s.pc.toNat
  separateCode : (LookupDistances.ARM64.calleeCode s).Disjoint (LookupDistances.ARM64.callerCode s)
  stackRead : ∀ i < 96, s.mem.canRead ((LookupDistances.ARM64.stack s).base + BitVec.ofNat 64 i) 1 = true
  stackWrite : s.mem.canWrite (LookupDistances.ARM64.stack s).base 96 = true
  targetIdRead : ∀ i < 4, s.mem.canRead ((LookupDistances.ARM64.targetId s).base + BitVec.ofNat 64 (8 * i)) 8 = true
  remoteIdRead : ∀ i < 4, s.mem.canRead ((LookupDistances.ARM64.remoteId s).base + BitVec.ofNat 64 (8 * i)) 8 = true
  continuationAligned : (continuation s).toNat % 4 = 0
  continuationExec : s.mem.canExec (continuation s) 4 = true
  continuationSeparate : ¬(LookupDistances.ARM64.callerCode s).Contains (continuation s) ∧
    ¬(LookupDistances.ARM64.calleeCode s).Contains (continuation s)
  bodyText : ∀ q, (LookupDistances.ARM64.callerCode s).Contains q → code q
  logText : ∀ q, (LookupDistances.ARM64.calleeCode s).Contains q → code q
  backText : ∀ k < 4, code (continuation s+BitVec.ofNat 64 k)

end Discv5.LookupAdvance.ARM64
