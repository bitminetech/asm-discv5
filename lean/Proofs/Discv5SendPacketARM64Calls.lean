import Proofs.Discv5SendPacketARM64Copy

namespace Discv5.SendPacket.ARM64

open Arm64 Discv5.Baseline

set_option maxRecDepth 5000

theorem endpoint_spec {actual : Nat} {s v : State} (entry : Entry actual s)
    (output : v.readReg64 .x0 = (actionBytes s).base)
    (sourceReg : v.readReg64 (.gpr 19) = (endpoint s).base)
    (live : v.status = .Running) (sp : v.sp = (stack s).base) :
    CopySpec s (endpointEntry s v) (endpoint s) 16 22 := by
  refine ⟨rfl, ?_, ?_, rfl, rfl, live, sp, ?_, by decide, entry.endpointValid, entry.endpointRead, by simp [readRegions]⟩
  · change v.readReg64 .x0 + 16#64 = _
    rw [output]
  · exact sourceReg
  · change 16 + 32 ≤ length (packetLength s)
    have h := (packet_length_bounds (packetLength s)).1
    omega

theorem packet_spec {actual : Nat} {s v : State} (entry : Entry actual s)
    (output : v.readReg64 (.gpr 22) = (actionBytes s).base)
    (listReg : v.readReg64 (.gpr 20) = byteList s)
    (lengthReg : v.readReg64 (.gpr 21) = s.mem.read64 (lengthField s))
    (live : v.status = .Running) (sp : v.sp = (stack s).base) :
    CopySpec s (copyEntryState s v) (input s) 56 27 := by
  refine ⟨rfl, ?_, ?_, congrArg BitVec.toNat lengthReg, rfl, live, sp,
    (packet_length_bounds _).1, by decide, input_valid entry, entry.inputRead, by simp [readRegions]⟩
  · change v.readReg64 (.gpr 22) + 56#64 = _
    rw [output]
  · change v.readReg64 (.gpr 20) + 24#64 = byteList s + 24#64
    rw [listReg]

theorem copy_keep_gpr {a b : State} (kept : Discv5.Copy.ARM64.kept a = Discv5.Copy.ARM64.kept b)
    (r : BitVec 5) (safe : ¬(r = 0#5 ∨ r = 1#5 ∨ r = 2#5 ∨ r = 3#5)) :
    a.readReg64 (.gpr r) = b.readReg64 (.gpr r) := by
  have read := congrArg (fun s : State => s.regs.read r) kept
  change (if r = 0#5 ∨ r = 1#5 ∨ r = 2#5 ∨ r = 3#5 then 0 else a.regs.read r) =
    (if r = 0#5 ∨ r = 1#5 ∨ r = 2#5 ∨ r = 3#5 then 0 else b.regs.read r) at read
  rw [if_neg safe, if_neg safe] at read
  change (if r == 31#5 then 0#64 else a.regs.read r) = (if r == 31#5 then 0#64 else b.regs.read r)
  rw [read]

theorem endpoint_keeps {s v w : State} (kept : Discv5.Copy.ARM64.kept w = Discv5.Copy.ARM64.kept (endpointEntry s v))
    (output : v.readReg64 .x0 = (actionBytes s).base) (listReg : v.readReg64 (.gpr 20) = byteList s)
    (lengthReg : v.readReg64 (.gpr 21) = s.mem.read64 (lengthField s)) :
    w.readReg64 (.gpr 22) = (actionBytes s).base ∧ w.readReg64 (.gpr 20) = byteList s ∧
      w.readReg64 (.gpr 21) = s.mem.read64 (lengthField s) := by
  exact ⟨(copy_keep_gpr kept 22 (by decide)).trans output,
    (copy_keep_gpr kept 20 (by decide)).trans listReg,
    (copy_keep_gpr kept 21 (by decide)).trans lengthReg⟩

end Discv5.SendPacket.ARM64
