import ImportedProofs.Secp256k1ECDH.ARM64.Tables

namespace Discv5.Imported.Secp256k1ECDH.ARM64

open Arm64 (State)
open Crypto.ARM64.Linked (Word)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Secp256k1PublicKey (validScalar)
open Discv5.DeriveKeys (Input ECDH ecdhStatus sharedPoint)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.HMACSHA256.ARM64 (savedRegister)

set_option maxRecDepth 18000
set_option maxHeartbeats 5000000
attribute [local irreducible] successBound outputBytes

structure Resources (s : State) : Prop where
  entry : Entry s
  exponent : (readLimbs s.mem (s.pc + 0x1a88#64)).value = Secp256k1PointAffine.inverseExponent
  order : readLimbs s.mem (s.pc + BitVec.ofNat 64 orderOffset) = orderLimbs
  triple : (readLimbs s.mem (s.pc + 0x1a48#64)).value = 0x1500005025

def instructionLimit := max (120042) (successBound + 23)

structure SerialResult (s out : State) (i : Input) : Prop where
  pc : out.pc = s.readReg64 .lr
  stack : out.sp = s.sp
  registers : ∀ j : Fin 12, out.readReg64 (savedRegister j.val) = s.readReg64 (savedRegister j.val)
  live : out.status = .Running
  status : out.readReg64 .x0 = BitVec.ofNat 64 (ecdhStatus i)
  shared : sharedPoint i = if ecdhStatus i = 0 then some (outputBytes s out) else none
  frame : ∀ q, ¬ (Secp256k1ECDH.ARM64.stack s).Contains q →
    (ecdhStatus i = 0 → ¬ (output s).Contains q) → out.mem.cells q = s.mem.cells q

def Execution (s out : State) (events : List InstructionObservation) (i : Input) : Prop :=
  if ecdhStatus i = 0 then CompletedTrace s out events else RejectedTrace s out events

theorem Resources.serial {s : State} {i : Input} (r : Resources s)
    (peer : peerPoint s = i.lift) (key : (scalarWords s).value = i.scalar) :
    ∃ out events, LinkedExecution (images s.pc) s events out ∧
      Execution s out events i ∧ SerialResult s out i ∧ events.length ≤ instructionLimit := by
  have h := r.entry
  by_cases accepted : i.lift.isSome = true ∧ validScalar i.scalar
  · obtain ⟨p, lift⟩ := Option.isSome_iff_exists.mp accepted.1
    have pool := multiply_tables h r.triple
    obtain ⟨u, t, before, path, ready, trace, ticks⟩ :=
      h.success pool r.exponent r.order peer lift key accepted.2
    obtain ⟨out, events, run, complete, done, bound⟩ := ready.finish h path trace ticks
    have zero := done.result.status_eq.symm
    refine ⟨out, events, run, ?_, ⟨done.pc, done.stack, done.registers, done.live, ?_, ?_, ?_⟩,
      bound.trans (le_max_right _ _)⟩
    · rw [Execution, if_pos zero]; exact complete
    · rw [zero]; exact done.status
    · rw [if_pos zero]; exact done.result.agrees.1
    · exact fun q st apart => done.frame q st (apart zero)
  · have bad : peerPoint s = none ∨ ¬ validScalar (scalarWords s).value := by
      rw [peer, key]
      cases lift : i.lift with
      | none => exact .inl rfl
      | some p => exact .inr fun yes => accepted ⟨by rw [lift]; rfl, yes⟩
    have failure : ECDH i (if (peerPoint s).isSome then 4 else 5) none := by
      rw [peer]
      cases lift : i.lift with
      | none => exact .invalidPeer lift
      | some p => exact .invalidScalar lift fun yes => accepted ⟨by rw [lift]; rfl, yes⟩
    have status := failure.status_eq.symm
    have nonzero : ecdhStatus i ≠ 0 := by rw [status]; split <;> decide
    obtain ⟨events, out, run, trace, bound, pc, live, sp, result, regs, memory⟩ := h.reject r.order bad
    refine ⟨out, events, run, ?_, ⟨pc, sp, regs, live, ?_, ?_, fun q st _ => memory q st⟩,
      bound.trans (le_max_left _ _)⟩
    · rw [Execution, if_neg nonzero]; exact trace
    · rw [result, status]
      split <;> rfl
    · rw [if_neg nonzero]; exact failure.agrees.1

end Discv5.Imported.Secp256k1ECDH.ARM64
