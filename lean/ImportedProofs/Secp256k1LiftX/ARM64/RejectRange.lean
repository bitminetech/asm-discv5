import ImportedProofs.Secp256k1LiftX.ARM64.Coordinate
import ImportedProofs.Secp256k1LiftX.ARM64.RejectTag

namespace Discv5.Imported.Secp256k1LiftX.ARM64

open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Kzg.FrFromDigest (digestWords)
open Crypto.P256.PointLoad.ARM64 (CoordinateGrants modulusGrants modulusWordsAt)

def afterCoordinate (s : Arm64.State) := runDecoded Block.coordinate.ops (afterTag s)
def afterRangeReject (s : Arm64.State) := runDecoded Block.leave.ops (afterCoordinate s)

structure RejectedRange (s : Arm64.State) : Prop where
  tag : s.mem.read8 (s.readReg64 .x1) = 2#8 ∨ s.mem.read8 (s.readReg64 .x1) = 3#8
  coordinate : CoordinateGrants (coordinatePointer (afterTag s))
  modulus : modulusGrants (coordinateRead (afterTag s))
  outside : ¬ (digestWords (afterTag s).mem ((afterTag s).readReg64 .x20 + 1#64)).value <
    (modulusWordsAt (coordinateRead (afterTag s))).value

structure InvalidRangeResult (s : Arm64.State) : Prop where
  native : LinkedExecution (images s.pc) s
    (decodedEvents Block.tag.ops s ++ decodedEvents Block.coordinate.ops (afterTag s) ++
      decodedEvents Block.leave.ops (afterCoordinate s)) (afterRangeReject s)
  returned : FrameOnlyReturned s (afterRangeReject s)

set_option maxHeartbeats 3000000 in
theorem invalid_range_replay (s : Arm64.State) (admission : PrefixEntry s)
    (rejected : RejectedRange s) : InvalidRangeResult s := by
  have tag := tag_outcome s admission
  have coordinate : CoordinateDecision (afterTag s) (afterCoordinate s) :=
    coordinate_decision _ rejected.coordinate rejected.modulus
  have tagPC : (afterTag s).pc = s.pc + 0x40#64 := by
    rw [tag.pc, if_pos rejected.tag]
  have exitPC : (afterCoordinate s).pc = s.pc + 0x1bc#64 := by
    rw [coordinate.pc, tagPC, if_neg rejected.outside, BitVec.add_assoc]
    rfl
  have live := coordinate.status.trans tag.live
  have returned : FrameOnlyReturned s (afterRangeReject s) := frame_only_exit s (afterCoordinate s)
    admission (coordinate.stack.trans tag.stack) (coordinate.memory.trans tag.memory) live
      (coordinate.statusCode.trans tag.status)
  have entered := Block.tag.replay (images s.pc) .lift rfl (by simp [Block.extent]) admission.loaded tag.live
  have tested := Block.coordinate.replay (images s.pc) .lift rfl tagPC
    (entered.keeps_code admission.loaded) live
  have checked := entered.append tested
  have leave := Block.leave.replay (images s.pc) .lift rfl exitPC
    (checked.keeps_code admission.loaded) returned.live
  refine ⟨?_, returned⟩
  simpa only [List.append_assoc] using checked.append leave

end Discv5.Imported.Secp256k1LiftX.ARM64
