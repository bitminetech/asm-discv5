import ImportedProofs.Secp256k1Sign.DatagramRestoreARM64
import ImportedProofs.Secp256k1Sign.RecordChangeReturnARM64

namespace Discv5.OnDatagram.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)

open Discv5.Imported.Secp256k1LiftX.ARM64 (SaveAccess)

set_option maxHeartbeats 5500000
set_option maxRecDepth 54000

def toEndpoint (l : LinkLayout) (s : State) :=
  runDecoded (block l (.call .copyEndpoint)) (runDecoded (block l .entry) s)

def target (l : LinkLayout) (base : Address) (e : Edge) :=
  base + BitVec.ofInt 64 (targetOffset l e)

private theorem linked_shape (l : LinkLayout) (s : State) (u : State) (opened : Opened s u) :
    let t := runDecoded (block l (.call .copyEndpoint)) u
    t.pc = target l s.pc .copyEndpoint ∧ t.readReg64 .lr = s.pc + 52 ∧
      t.sp = s.sp - 96 ∧ t.readReg64 (.gpr 28) = s.readReg64 .x0 ∧
      t.readReg64 .x19 = s.readReg64 .x1 ∧ t.readReg64 .x0 = s.readReg64 .x0 + 32 ∧
      t.readReg64 .x1 = s.readReg64 .x1 + 16 ∧ t.readReg64 .x2 = 32 ∧
      t.mem = Crypto.HMACSHA256.ARM64.frameMem s 96 ∧ t.status = s.status := by
  have call : runDecoded (block l (.call .copyEndpoint)) u =
      (u.writeReg64 .lr (u.pc + 4)).setPC (target l s.pc .copyEndpoint) :=
    call_effect l .copyEndpoint s.pc u opened.pc
  rw [call]
  refine ⟨rfl,?_,opened.stack,opened.scratch,opened.event,opened.destination,opened.source,opened.length,opened.memory,opened.live⟩
  change u.pc + 4 = s.pc + 52
  rw [opened.pc,BitVec.add_assoc]
  rfl

theorem entry_shape (l : LinkLayout) (s : State) (access : SaveAccess s) :
    let t := toEndpoint l s
    t.pc = target l s.pc .copyEndpoint ∧ t.readReg64 .lr = s.pc + 52 ∧
      t.sp = s.sp - 96 ∧ t.readReg64 (.gpr 28) = s.readReg64 .x0 ∧
      t.readReg64 .x19 = s.readReg64 .x1 ∧ t.readReg64 .x0 = s.readReg64 .x0 + 32 ∧
      t.readReg64 .x1 = s.readReg64 .x1 + 16 ∧ t.readReg64 .x2 = 32 ∧
      t.mem = Crypto.HMACSHA256.ARM64.frameMem s 96 ∧ t.status = s.status := by
  rw [toEndpoint,open_decoded]
  exact linked_shape l s _ (open_frame s access)

end Discv5.OnDatagram.ARM64
