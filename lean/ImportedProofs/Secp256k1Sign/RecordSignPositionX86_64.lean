import ImportedProofs.Secp256k1Sign.RecordSignSpace
import ImportedProofs.Secp256k1Sign.RecordIssueX86_64

namespace Discv5.RecordBuild.X86_64
open X86
open Crypto.Baseline (Region Address)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.HMACSHA256 (stackRegion regionSlice regionSlice_inside regionSlice_valid)
open Crypto.Secp256k1.Sign (Within OutputArea)
open Crypto.Secp256k1.Sign.X86_64 (frame privateStack localBase input messageBuffer resultBuffer CallerLayout spills_base)
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

structure SignPosition (state work : Address) (s : Cpu) : Prop where
  key : s.regs.get .rdi = state
  digest : s.regs.get .rsi = work + 1776
  output : s.regs.get .rdx = work + 1712
  top : s.regs.get .rsp = work - 8#64

namespace SignPosition
variable {state work : Address} {s : Cpu} (h : SignPosition state work s)
include h

theorem key_eq : input s = keyRegion state := by rw [input,h.key];rfl
theorem message_eq : messageBuffer s = messageRegion work := by rw [messageBuffer,h.digest];rfl
theorem output_eq : resultBuffer s = resultRegion work := by rw [resultBuffer,h.output];rfl

theorem private_window : privateStack s = regionSlice (stackRegion work 1992) 0 1984 := by
  simp only [privateStack,stackRegion,regionSlice,h.top]
  congr 1
  bv_omega

theorem frame_window : frame s = regionSlice (stackRegion work 1992) 920 1064 := by
  simp only [frame,stackRegion,regionSlice,h.top]
  congr 1
  bv_omega

theorem work_window : Crypto.Secp256k1.Sign.work (localBase s) 920 =
    regionSlice (stackRegion work 1992) 0 1920 := by
  simp only [Crypto.Secp256k1.Sign.work,localBase,stackRegion,regionSlice,h.top]
  congr 1
  bv_omega

variable (room : SignSpace state work 1992)
include room

theorem frame_inside : Within (frame s) (stackRegion work 1992) := by
  rw [h.frame_window]
  exact regionSlice_inside _ _ _ room.valid (by change _ ≤ 1992;decide)

theorem work_inside : Within (Crypto.Secp256k1.Sign.work (localBase s) 920) (stackRegion work 1992) := by
  rw [h.work_window]
  exact regionSlice_inside _ _ _ room.valid (by change _ ≤ 1992;decide)

theorem area : OutputArea (localBase s) (s.regs.get .rdx) 920 := by
  have low := room.available
  have align := room.aligned
  rw [h.output]
  refine ⟨?_,?_,room.result_valid⟩
  · constructor <;> unfold localBase <;> rw [h.top] <;> bv_omega
  · intro j hj hit
    exact room.lower_byte j hj (h.work_inside room _ hit)

theorem caller : CallerLayout s := by
  have low := room.available
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [h.digest];exact room.message_valid
  · rw [h.digest];exact (h.frame_inside room).away room.lower_message
  · intro j hj
    rw [spills_base,h.top,h.output]
    apply caller_outside_delta _ room.result_valid
    intro hit
    refine room.lower_result _ ⟨?_,hit⟩
    simp only [Region.Contains,stackRegion]
    bv_omega
  · intro j hj hit
    rw [h.output] at hit
    exact room.lower_byte j hj (h.frame_inside room _ hit)
  · rw [h.top];bv_omega
  · rw [h.top];bv_omega

end SignPosition
end Discv5.RecordBuild.X86_64
