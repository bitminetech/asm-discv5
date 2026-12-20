import ImportedProofs.Secp256k1Sign.RecordLoopEventsX86_64

namespace Discv5.RecordBuild.X86_64
open X86
open Crypto.Baseline (Authority BorrowScope)
open Discv5.Baseline (Address Region)
open Crypto.X86_64 (byteView read64_write64)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid)
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
open Crypto.HMACSHA256 (regionSlice_inside)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64 (Environment Event)
open Discv5.IDSign.X86_64 (Nested Preserved Scheduled)
open Discv5.IDVerify.X86_64.CallerABI (returnPC)
open Discv5.Copy.X86_64 (Observation)
open Discv5.Hash.X86_64 (allEvents)
open Discv5.IDSign.X86_64 (TextBounds)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
attribute [local irreducible] reference signature wire


structure OpeningEvents where
  entry : List Event
  tableCheck : List Event
  guard : List Event

inductive Opening (a : Authority) (l : LinkLayout) (x : Input) (sk : Vector UInt8 32)
    (s : Cpu) (trace : List RLPUInt.X86_64.Access) (fields : List RoundEvents) :
    Cpu → OpeningEvents → Prop where
  | seen {t u} (start : Started l x sk s)
      (run : EncodedSequence (uintAuth a) x (sequenceCall l s) t trace)
      (path : Rounds (bytesAuth a) l s.rip (statePtr s) (workPtr s) x sk (step initIndex t) x.entries.length fields u)
      (last : Head s.rip (statePtr s) (workPtr s) x sk x.entries.length (s.rip + 95) (payload x) (execute gate u))
      (result : Measured s.rip (statePtr s) (workPtr s) x sk s (execute payloadGuard (execute gate u))) :
      Opening a l x sk s trace fields (execute payloadGuard (execute gate u))
        ⟨incoming l s,parentTrace [initIndex] t ++ parentTrace gate u,parentTrace payloadGuard (execute gate u)⟩

theorem PayloadRun.opening {a l x sk s trace fields v}
    (h : PayloadRun (uintAuth a) (bytesAuth a) l x sk s v trace fields) :
    ∃ e, Opening a l x sk s trace fields v e := by
  cases h with
  | build start _ run path last _ result _ => exact ⟨_,.seen start run path last result⟩

theorem Opening.public {a b l x sk sk' s s' trace fields v v' e e'}
    (one : Opening a l x sk s trace fields v e)
    (two : Opening b l x sk' s' trace fields v' e')
    (left : BeforeAssets a l s) (right : BeforeAssets b l s')
    (same : Public s s' x sk sk') : e = e' := by
  cases one with
  | @seen t u start run path last result =>
    cases two with
    | @seen t' u' start' run' path' last' result' =>
      rw [incoming_public left right same.base same.sp same.ptr,loop_view left start run path,
        loop_view right start' run' path',payload_events _ last.live,payload_events _ last'.live,
        last.atPC,last'.atPC,same.base,same.ptr]

end Discv5.RecordBuild.X86_64
