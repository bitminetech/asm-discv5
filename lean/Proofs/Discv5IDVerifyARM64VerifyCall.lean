import Proofs.Discv5IDVerifyARM64DigestRun

namespace Discv5.IDVerify.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice)

set_option maxRecDepth 12000

def callerSignature (s : State) : Region := regionSlice (callerHeader s) 96 64

def verifyChild (layout : LinkLayout) (initial s : State) : State :=
  Call.child layout initial.pc .verify (verifySetup s)

structure VerifyRegisters (initial child : State) (layout : LinkLayout) : Prop where
  pc : child.pc = verifyAddress initial.pc layout
  sp : child.sp = initial.sp - 288#64
  link : child.readReg64 .lr = initial.pc + 0x94#64
  key : child.readReg64 .x0 = (callerKey initial).base
  digest : child.readReg64 .x1 = (digestBuffer initial).base
  signature : child.readReg64 .x2 = (callerSignature initial).base
  output : child.readReg64 .x3 = (output initial).base
  live : child.status = .Running

theorem prepareVerify {layout : LinkLayout} {initial s : State} (entry : CallerEntry layout initial)
    (h : Hashed initial s) :
    BoundedTrace (program initial.pc layout) s (verifyChild layout initial s) 5
      (callScope layout initial) ∧
      VerifyRegisters initial (verifyChild layout initial s) layout ∧
      (verifyChild layout initial s).mem = s.mem ∧
      FetchedTrace (program initial.pc layout) s (Crypto.HMACSHA256.ARM64.decodedEvents verifyCode s ++
        [instructionObservation (Call.verify.instruction layout) (verifySetup s)]) (verifyChild layout initial s) := by
  have atCall : (verifySetup s).pc = initial.pc + 0x90#64 := by
    change s.pc + 16#64 = _
    rw [h.pc, BitVec.add_assoc]
    rfl
  have loaded := entry.wrapperPreserved h.outside
  have ready : (runDecoded verifyCode s).status = .Running := by
    rw [verify_setup_effect]
    exact h.live
  have before := fragment_bound (body_decoded layout).2.2.2.2.1 h.pc loaded ready
    (scope := callScope layout initial) (fun _ point => .inl (.inl point))
    (fun e member item present j hj => .inl (free_decoded verifyCode s
      (by decide +kernel) e member item present j hj))
  rw [verify_setup_effect] at before
  have branchFetch : ∀ j < 4,
      (callScope layout initial).protected ((verifySetup s).pc + BitVec.ofNat 64 j) := by
    rw [atCall]
    exact entry.wrapperFetch 0x90 (by decide)
  have jump := call_bound (layout := layout) .verify atCall loaded h.live branchFetch
  have physical := fragment_trace (body_decoded layout).2.2.2.2.1 h.pc loaded ready
  rw [verify_setup_effect] at physical
  refine ⟨before.append jump, ⟨rfl, h.sp, ?_, h.key, ?_, ?_, h.output, h.live⟩, rfl,
    physical.append (call_trace .verify atCall loaded h.live)⟩
  · change (verifySetup s).pc + 4#64 = _
    rw [atCall, BitVec.add_assoc]
    rfl
  · change s.sp + 160#64 = _
    rw [h.sp]
    rfl
  · change s.readReg64 .x20 + 96#64 = _
    rw [h.header]
    rfl

end Discv5.IDVerify.ARM64
