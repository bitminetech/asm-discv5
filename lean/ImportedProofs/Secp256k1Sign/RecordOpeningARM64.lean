import ImportedProofs.Secp256k1Sign.RecordLoopEventsARM64

namespace Discv5.RecordBuild.ARM64
open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)
open Discv5.Hash.ARM64 (CallWords CallTrace)
open Discv5.Copy.ARM64 (Observation)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions decodedEvents)
open Discv5.IDSign.ARM64 (Nested Scheduled)
set_option maxRecDepth 44000
set_option maxHeartbeats 4200000
attribute [local irreducible] reference signature wire


structure OpeningEvents where
  entry : List InstructionObservation
  tableCheck : List InstructionObservation
  guard : List InstructionObservation

inductive Opening (l : LinkLayout) (x : Input) (sk : Vector UInt8 32)
    (s : State) (trace : List RLPUInt.ARM64.Access) (fields : List RoundEvents) :
    State → OpeningEvents → Prop where
  | seen {t u} (start : Started l x sk s)
      (run : EncodedSequence x (sequenceCall l s) t trace)
      (path : Rounds l s.pc (statePtr s) (workPtr s) x sk (beginLoop t) x.entries.length fields u)
      (last : LoopHead s.pc (statePtr s) (workPtr s) x sk x.entries.length (payload x) u)
      (result : Measured s.pc (statePtr s) (workPtr s) x sk s (runDecoded payloadGuard u)) :
      Opening l x sk s trace fields (runDecoded payloadGuard u)
        ⟨incoming l s,loopEvents t,decodedEvents payloadGuard u⟩

theorem PayloadRun.opening {l x sk s trace fields v}
    (h : PayloadRun l x sk s v trace fields) :
    ∃ e, Opening l x sk s trace fields v e := by
  cases h with
  | build start _ run path last _ result _ => exact ⟨_,.seen start run path last result⟩

theorem Opening.public {l x sk sk' s s' trace fields v v' e e'}
    (one : Opening l x sk s trace fields v e)
    (two : Opening l x sk' s' trace fields v' e')
    (left : BeforeAssets l s) (right : BeforeAssets l s')
    (room : Space (statePtr s) (workPtr s)) (room' : Space (statePtr s') (workPtr s'))
    (same : Public s s' x sk sk') : e = e' := by
  cases one with
  | @seen t u start run path last result =>
    cases two with
    | @seen t' u' start' run' path' last' result' =>
      have ip : u.pc = s.pc + 0x60 := by rw [last.pc,atLoop,Nat.sub_self,if_pos rfl]
      have ip' : u'.pc = s'.pc + 0x60 := by rw [last'.pc,atLoop,Nat.sub_self,if_pos rfl]
      have work : workPtr s = workPtr s' := by rw [workPtr,workPtr,same.sp]
      have dest : (runDecoded payloadGuard u).pc = (runDecoded payloadGuard u').pc := by
        by_cases fit : (payload x).length ≤ 233
        · rw [result.proceed fit,result'.proceed fit,same.base]
        · have long := Nat.lt_of_not_ge fit
          rw [(result.decline long).1,(result'.decline long).1,same.base]
      rw [incoming_view left start,incoming_view right start',loop_view left room start run path ip,
        loop_view right room' start' run' path' ip',payload_events,payload_events,dest,
        last.stack,last'.stack,result.stack,result'.stack,ip,ip',same.base,same.sp,same.ptr,work]

end Discv5.RecordBuild.ARM64
