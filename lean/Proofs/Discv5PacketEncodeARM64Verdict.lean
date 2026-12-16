import Proofs.Discv5PacketEncodeARM64Preflight

namespace Discv5.PacketEncode.ARM64
open Arm64

set_option maxRecDepth 34000
set_option maxHeartbeats 3500000

def WriteReady (t : State) (header total : Addr) : Prop :=
  t.readReg64 (.gpr 25) = header ∧ t.readReg64 (.gpr 26) = total

def Verdict (t : State) (flag n message cap : Addr) : Prop :=
  landing (t.readReg64 .x0 = 6#64) (t.readReg64 .x0 = 1#64) (WriteReady t) flag n message cap

theorem sizing_values (base : Addr) (s : State) (message cap : Addr) :
    let t := sizingState base s message cap
    WriteReady t (headerSize s) (bytesNeeded s message) ∧
    t.readReg64 .x0 = (if 1280#64 < bytesNeeded s message then 6#64 else 1#64) := by
  let a := headerState base s
  let b := totalState a message
  let c := limitState base b
  have total : b.readReg64 (.gpr 26) = bytesNeeded s message := (total_result a message).1
  have header : b.readReg64 (.gpr 25) = headerSize s := (total_result a message).2.1
  have ready : WriteReady c (headerSize s) (bytesNeeded s message) := ⟨header,total⟩
  dsimp only [sizingState]
  split
  · exact ⟨ready,rfl⟩
  · obtain ⟨status,keepTotal,keepHead,_⟩ := capacity_result base c cap
    exact ⟨⟨keepHead.trans ready.1,keepTotal.trans ready.2⟩,status⟩

theorem preflight_verdict (base : Addr) (s : State) (n message cap : Addr)
    (data : Preflight s n message cap) :
    Verdict (preflightState base s n message cap) (s.readReg64 (.gpr 24)) n message cap := by
  let t := authState base s n
  unfold Verdict preflightState landing
  cases accepted : authWord (s.readReg64 (.gpr 24)) n with
  | none => exact (auth_preserves base s n).2.2.1.trans data.invalid
  | some len =>
    have size : t.readReg64 (.gpr 9) = len := auth_value base s n data.initial accepted
    have hdr : headerSize t = len+39#64 := by unfold headerSize; rw [size]
    have code : t.readReg64 (.gpr 24) = s.readReg64 (.gpr 24) :=
      (auth_preserves base s n).2.2.2.2.2.2.2.2
    have need : bytesNeeded t message = wireTotal (s.readReg64 (.gpr 24)) (len+39#64) message := by
      unfold bytesNeeded
      rw [code,hdr]
    obtain ⟨ready,status⟩ := sizing_values base t message cap
    rw [hdr,need] at ready
    rw [need] at status
    dsimp only
    split
    · rename_i tooLong
      rw [if_pos tooLong] at status
      exact status
    · rename_i fits
      rw [if_neg fits] at status
      split
      · exact status
      · split
        · exact status
        · exact ready

end Discv5.PacketEncode.ARM64
