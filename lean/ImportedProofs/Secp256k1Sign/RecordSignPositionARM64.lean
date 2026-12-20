import ImportedProofs.Secp256k1Sign.RecordSignSpace
import ImportedProofs.Secp256k1Sign.RecordIssueARM64

namespace Discv5.RecordBuild.ARM64
open Arm64
open Crypto.Baseline (Region Address)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.HMACSHA256 (stackRegion regionSlice regionSlice_inside regionSlice_valid)
open Crypto.Secp256k1.Sign (Within OutputArea)
open Crypto.Secp256k1.Sign.ARM64 (frame privateStack localBase input messageBuffer resultBuffer CallerLayout)
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

structure SignPosition (state work : Address) (s : State) : Prop where
  key : s.readReg64 .x0 = state
  digest : s.readReg64 .x1 = work + 1776
  output : s.readReg64 .x2 = work + 1712
  top : s.sp = work

namespace SignPosition
variable {state work : Address} {s : State} (h : SignPosition state work s)
include h

theorem key_eq : input s = keyRegion state := by rw [input,h.key];rfl
theorem message_eq : messageBuffer s = messageRegion work := by rw [messageBuffer,h.digest];rfl
theorem output_eq : resultBuffer s = resultRegion work := by rw [resultBuffer,h.output];rfl

theorem private_window : privateStack s = regionSlice (stackRegion work 2032) 0 2032 := by
  simp only [privateStack,stackRegion,regionSlice,h.top]
  congr 1
  bv_omega

theorem frame_window : frame s = regionSlice (stackRegion work 2032) 928 1104 := by
  simp only [frame,stackRegion,regionSlice,h.top]
  congr 1
  bv_omega

theorem work_window : Crypto.Secp256k1.Sign.work (localBase s) 928 =
    regionSlice (stackRegion work 2032) 0 1928 := by
  simp only [Crypto.Secp256k1.Sign.work,localBase,stackRegion,regionSlice,h.top]
  congr 1
  bv_omega

variable (room : SignSpace state work 2032)
include room

theorem frame_inside : Within (frame s) (stackRegion work 2032) := by
  rw [h.frame_window]
  exact regionSlice_inside _ _ _ room.valid (by change _ ≤ 2032;decide)

theorem work_inside : Within (Crypto.Secp256k1.Sign.work (localBase s) 928) (stackRegion work 2032) := by
  rw [h.work_window]
  exact regionSlice_inside _ _ _ room.valid (by change _ ≤ 2032;decide)

theorem area : OutputArea (localBase s) (s.readReg64 .x2) 928 := by
  have low := room.available
  have align := room.aligned
  rw [h.output]
  refine ⟨?_,?_,room.result_valid⟩
  · constructor <;> unfold localBase <;> rw [h.top] <;> bv_omega
  · intro j hj hit
    exact room.lower_byte j hj (h.work_inside room _ hit)

theorem caller : CallerLayout s := by
  have low := room.available
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [h.digest];exact room.message_valid
  · rw [h.digest];exact (h.frame_inside room).away room.lower_message
  · intro j hj
    rw [h.top,h.output]
    apply caller_outside_delta _ room.result_valid
    intro hit
    refine room.lower_result _ ⟨?_,hit⟩
    simp only [Region.Contains,stackRegion]
    bv_omega
  · intro j hj hit
    rw [h.output] at hit
    exact room.lower_byte j hj (h.frame_inside room _ hit)
  · rw [h.top];bv_omega

end SignPosition
end Discv5.RecordBuild.ARM64
