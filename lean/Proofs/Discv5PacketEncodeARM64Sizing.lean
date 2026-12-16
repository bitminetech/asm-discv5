import Proofs.Discv5PacketEncodeARM64Capacity
import Models.Discv5PacketEncodeLanding

namespace Discv5.PacketEncode.ARM64
open Arm64

set_option maxRecDepth 44000
set_option maxHeartbeats 3500000

variable {base : Addr} {p : Children} {calls : CallWords} {s : State}

def bytesNeeded (s : State) (message : Addr) := wireTotal (s.readReg64 (.gpr 24)) (headerSize s) message

def sizingState (base : Addr) (s : State) (message cap : Addr) :=
  let u := limitState base (totalState (headerState base s) message)
  if 1280#64 < bytesNeeded s message then u else capacityState base u cap

def sizingTrace (base : Addr) (s : State) (message cap : Addr) :=
  let a := headerState base s
  let b := totalState a message
  let c := limitState base b
  let first := headerTrace s ++ (totalTrace a message ++ limitTrace b)
  if 1280#64 < bytesNeeded s message then first else first ++ capacityTrace base c cap

def sizingSite (total cap : Addr) : Site :=
  if 1280#64 < total then 148 else capacitySite cap total

theorem sizing_path (rel : Relocations base p calls) (start : Cursor base calls 27 s)
    {message cap : Addr}
    (readMsg : s.readReg64 (.gpr 24) ≠ 1#64 → s.mem.canRead (s.readReg64 (.gpr 22)+16#64) 8 = true)
    (loadMsg : s.readReg64 (.gpr 24) ≠ 1#64 → s.mem.read64 (s.readReg64 (.gpr 22)+16#64) = message)
    (readCap : s.mem.canRead (s.readReg64 (.gpr 23)) 8 = true)
    (loadCap : s.mem.read64 (s.readReg64 (.gpr 23)) = cap) :
    Path base calls s (sizingTrace base s message cap) (sizingState base s message cap) ∧
    Cursor base calls (sizingSite (bytesNeeded s message) cap) (sizingState base s message cap) := by
  let a := headerState base s
  let b := totalState a message
  let c := limitState base b
  obtain ⟨ha,ca⟩ := header_path rel start
  obtain ⟨hb,cb⟩ := total_path (s := a) rel ca readMsg loadMsg
  obtain ⟨hc,cc⟩ := limit_path rel cb
  have same : c.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) := (total_result a message).2.2.1
  have memory : c.mem = s.mem := (total_result a message).2.2.2.2
  have read : c.mem.canRead (c.readReg64 (.gpr 23)) 8 = true := by rw [same,memory,readCap]
  have load : c.mem.read64 (c.readReg64 (.gpr 23)) = cap := by rw [same,memory,loadCap]
  have total : b.readReg64 (.gpr 26) = bytesNeeded s message := (total_result a message).1
  change Cursor base calls (if 1280#64 < b.readReg64 (.gpr 26) then 148 else 37) c at cc
  rw [total] at cc
  by_cases tooLong : 1280#64 < bytesNeeded s message
  · simp only [sizingTrace,sizingState,sizingSite,if_pos tooLong] at cc ⊢
    exact ⟨ha.append (hb.append hc),cc⟩
  simp only [sizingTrace,sizingState,sizingSite,if_neg tooLong] at cc ⊢
  obtain ⟨hd,cd⟩ := capacity_path rel cc read load
  rw [show c.readReg64 (.gpr 26) = bytesNeeded s message from total] at cd
  exact ⟨(ha.append (hb.append hc)).append hd,cd⟩

end Discv5.PacketEncode.ARM64
