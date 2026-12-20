import ImportedProofs.Secp256k1Sign.RecordChangePreserveARM64
import ImportedProofs.Secp256k1Sign.RecordChangeRunsARM64

namespace Discv5.RecordChange.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address Region)
open Discv5.RecordBuild.Change
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_outside read64_eq_of_cells)
open Discv5.Copy.ARM64

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000
attribute [local irreducible] runDecoded


variable {s t : State} {tr : List Observation} {req : Request}
open Discv5.RecordBuild (StateInput Input stateAt)

variable {x : Input} {sk : Vector UInt8 32}

structure AfterSave (s t : State) (x : Input) (req : Request) (sk : Vector UInt8 32) : Prop where
  pc : t.pc = s.pc + 64
  regs : t.status = .Running ∧ t.sp = s.sp - 96 ∧ t.readReg64 .x28 = s.readReg64 .x0 ∧
    t.readReg64 .x19 = s.readReg64 .x1 ∧ t.readReg64 .x20 = rootPtr s ∧
    t.readReg64 .x21 = tmpPtr s
  event : EventData t.mem.read8 t.mem.read64 (t.readReg64 .x19) req
  data : StateInput s.mem (t.readReg64 .x20) x sk
  order : x.entries.Pairwise SetEndpoint.KeyBefore
  stable : Same (window t.mem.read8 (t.readReg64 .x20)) (stateAt s.mem (t.readReg64 .x20))
  backup : Snapshot (stateAt s.mem (t.readReg64 .x20)) (window t.mem.read8 (t.readReg64 .x21))

theorem Saved.begin (g : SaveGrant s) (h : Saved s t tr)
    (input : EventData s.mem.read8 s.mem.read64 (s.readReg64 .x1) req)
    (off : ∀ i < req.extent, 96 ≤ (s.readReg64 .x1 + BitVec.ofNat 64 i - (s.sp - 96)).toNat)
    (apart : ∀ i < req.extent, ∀ j < 1544,
      s.readReg64 .x1 + BitVec.ofNat 64 i ≠ tmpPtr s + BitVec.ofNat 64 j)
    (data : StateInput s.mem (rootPtr s) x sk) (order : x.entries.Pairwise SetEndpoint.KeyBefore) :
    AfterSave s t x req sk := by
  have regs := h.registers g
  have payload := h.event g input off apart
  have root := regs.2.2.2.2.1
  have tmp := regs.2.2.2.2.2
  refine ⟨h.2.1,regs,payload,?_,order,?_,?_⟩
  · rw [root];exact data
  · rw [root]
    exact h.2.2.2.2
  · rw [root,tmp]
    exact h.2.2.2.1

end Discv5.RecordChange.ARM64
