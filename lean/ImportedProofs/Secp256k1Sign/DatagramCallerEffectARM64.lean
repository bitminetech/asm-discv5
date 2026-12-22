import ImportedProofs.Secp256k1Sign.DatagramCallerStoreARM64
import ImportedProofs.Discv5SendMessage.Rights

namespace Discv5.OnDatagram.ARM64

open Arm64 Discv5.Baseline
open Discv5.Zero.ARM64 (Within)
open Discv5.Bucket.ARM64 (write64_outside)

set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

open SendMessage (Covers)

def handlerOp : Instr → Bool
  | .str .X64 .. | .stp .W64 .. | .ldr .W64 .X64 false .. | .ldp .W64 false ..
  | .addSubImm .. | .addSubShift .. | .moveWide .. | .logicalShift ..
  | .b .. | .bl .. | .ret .. | .bCond .. | .cbz .. => true
  | _ => false

theorem message_ops (i : OnMessagePacket.ARM64.Site) :
    handlerOp OnMessagePacket.ARM64.instructions[i.val]! = true :=
  (show ∀ i : OnMessagePacket.ARM64.Site,
    handlerOp OnMessagePacket.ARM64.instructions[i.val]! = true by decide +kernel) i

theorem handshake_ops (i : OnHandshake.ARM64.Site) :
    handlerOp OnHandshake.ARM64.instructions[i.val]! = true :=
  (show ∀ i : OnHandshake.ARM64.Site,
    handlerOp OnHandshake.ARM64.instructions[i.val]! = true by decide +kernel) i

theorem handler_effect (prog : Program) (s : State) (i : Instr) (form : handlerOp i = true)
    {W : Address → Prop}
    (writes : Covers W (OnMessagePacket.ARM64.observe s i).write)
    (q : Address) (outside : ¬W q) :
    (prog.evalInst i s).mem.cells q = s.mem.cells q := by
  unfold handlerOp at form
  split at form
  · apply scalar_store
    rintro ⟨k,h,rfl⟩
    exact outside (writes _ _ rfl k h)
  · apply paired_store
    rintro ⟨k,h,rfl⟩
    exact outside (writes _ _ rfl k h)
  · simp only [Program.evalInst,execInstWithSvc,execLdr]
    repeat' first | rfl | split
  · simp only [Program.evalInst,execInstWithSvc,execLdp]
    repeat' first | rfl | split
  · simp only [Program.evalInst,execInstWithSvc,execAddSubImm]
    repeat' first | rfl | split
  · simp only [Program.evalInst,execInstWithSvc,execAddSubShift]
    repeat' first | rfl | split
  · simp only [Program.evalInst,execInstWithSvc,execMoveWide]
    rfl
  · simp only [Program.evalInst,execInstWithSvc,execLogicalShift]
    repeat' first | rfl | split
  · rfl
  · rfl
  · rfl
  · simp only [Program.evalInst,execInstWithSvc]
    repeat' first | rfl | split
  · simp only [Program.evalInst,execInstWithSvc]
    repeat' first | rfl | split
  · contradiction

end Discv5.OnDatagram.ARM64
