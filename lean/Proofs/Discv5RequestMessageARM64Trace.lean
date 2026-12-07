import Proofs.Discv5RequestMessageARM64Distance
import Proofs.Discv5MsgFinishARM64Public

namespace Discv5.RequestMessage.ARM64

open Arm64 Discv5.Baseline

def distanceGuardTrace (s : State) : List Access :=
  [readEvent s.pc 31 (request s + 136#64) 1, plain s.pc 32, plain s.pc 33]

def distanceIterationTrace (s : State) (n : Nat) : List Access :=
  let offset := 10 + (encodedDistances s n).length
  [plain s.pc 34, readEvent s.pc 35 (distanceAddress s n) 2, plain s.pc 36, plain s.pc 37] ++
    (scalarTrace (uintTarget s.pc) (source s + BitVec.ofNat 64 offset)
      ((distanceWord s n).zeroExtend 64)).map adaptUInt ++
    [plain s.pc 38, plain s.pc 39, plain s.pc 40]

def distanceTrace (s : State) (start : Nat) : Nat → List Access
  | 0 => distanceGuardTrace s
  | steps + 1 => distanceGuardTrace s ++ distanceIterationTrace s start ++ distanceTrace s (start + 1) steps

def findnodeTrace (s : State) : List Access :=
  [plain s.pc 28, plain s.pc 29, plain s.pc 30] ++ distanceTrace s 0 (distanceCount s) ++
    [plain s.pc 41, plain s.pc 42, plain s.pc 43, writeEvent s.pc 44 (requestPrefixEnd s) 1,
      plain s.pc 45, plain s.pc 46]

def encodeTrace (s : State) : List Access :=
  if requestType s = 1#8 then pingTrace s (pingCanonical s) else findnodeTrace s

def payloadLength (s : State) : Nat :=
  if requestType s = 1#8 then 9 + (uintBytes (sequence s)).length
  else 10 + (distanceBody (distances s)).length

theorem payload_length (s : State) :
    (payload (requestIdValue s) (requestType s) (sequence s) (distances s)).length = payloadLength s := by
  unfold payload payloadLength
  have idLength : ((EthLib.Base.ByteOrder.toBE 8 (requestIdValue s).toNat).toList.map UInt8.toBitVec).length = 8 := by
    simp
  by_cases h : requestType s = 1#8
  · rw [if_pos (show requestType s = (1 : BitVec 8) from h), if_pos h]
    simp only [List.length_append, List.length_cons, idLength, uintBytes]
  · rw [if_neg (show requestType s ≠ (1 : BitVec 8) from h), if_neg h]
    simp only [List.length_append, List.length_cons, idLength]
    omega

def finalizationState (s : State) : State :=
  let synthetic : State := { pc := finishTarget s.pc, sp := (stack s).base }
  ((synthetic.writeReg64 .x0 (scratch s)).writeReg64 .x2
    (source s + BitVec.ofNat 64 (payloadLength s))).writeReg64 .lr (sitePC s.pc 49)

end Discv5.RequestMessage.ARM64
