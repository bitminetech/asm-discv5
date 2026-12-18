import ImportedProofs.Secp256k1ECDH.RISCV64.Tables

namespace Discv5.Imported.Secp256k1ECDH.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Secp256k1PublicKey (validScalar)
open Discv5.DeriveKeys (Input ECDH ecdhStatus sharedPoint)
open Crypto.RISCV64 (Access)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Secp256k1LiftX.RISCV64 (stepBound)
open Secp256k1PointMul.RISCV64 (fetchRegion)
open Secp256k1PointAffine.RISCV64 (codeRegion)

set_option maxRecDepth 18000
set_option maxHeartbeats 5000000
attribute [local irreducible] successBound outputBytes stepBound

structure Resources (s : CPU) : Prop where
  entry : Entry s
  table : LiftTable s
  text : Text s.pc instructions s
  liftFetch : ∀ r, s.mem.canExec (Secp256k1LiftX.RISCV64.fetchRegion (s.pc + 0x16f0#64) r).base
    (Secp256k1LiftX.RISCV64.fetchRegion (s.pc + 0x16f0#64) r).bytes = true
  mulFetch : ∀ r, s.mem.canExec (fetchRegion (mulBase s.pc) r).base
    (fetchRegion (mulBase s.pc) r).bytes = true
  affineFetch : ∀ r, s.mem.canExec (codeRegion (affineBase s.pc) r).base
    (codeRegion (affineBase s.pc) r).bytes = true
  exponent : (readLimbs s.mem (s.pc + 0x28a8#64)).value = Secp256k1PointAffine.inverseExponent
  order : (readLimbs s.mem (s.pc + BitVec.ofNat 64 orderOffset)).value = Secp256k1PublicKey.order
  triple : (readLimbs s.mem (s.pc + 0x2868#64)).value = 0x1500005025

def instructionLimit := max (stepBound + 149) (successBound + 88)

structure SerialResult (s out : CPU) (i : Input) : Prop where
  pc : out.pc = s.reg 1
  stack : out.reg 2 = s.reg 2
  registers : ∀ j : Fin 13, out.reg (frameSlot j.val).register = s.reg (frameSlot j.val).register
  status : out.reg 10 = BitVec.ofNat 64 (ecdhStatus i)
  shared : sharedPoint i = if ecdhStatus i = 0 then some (outputBytes s out) else none
  frame : ∀ q, ¬ (Secp256k1ECDH.RISCV64.stack s).Contains q →
    (ecdhStatus i = 0 → ¬ (destination s).Contains q) → out.mem.cells q = s.mem.cells q

def Execution (s out : CPU) (events : List (List Access)) (i : Input) : Prop :=
  if ecdhStatus i = 0 then CompletedTrace s out events else RejectedTrace s out events

theorem Resources.serial {s : CPU} {i : Input} (r : Resources s)
    (peer : peerPoint s = i.lift) (key : (scalarWords s).value = i.scalar) :
    ∃ out events, Execution s out events i ∧ SerialResult s out i ∧ events.length ≤ instructionLimit := by
  have h := r.entry
  by_cases accepted : i.lift.isSome = true ∧ validScalar i.scalar
  · obtain ⟨p, lift⟩ := Option.isSome_iff_exists.mp accepted.1
    have pool := multiply_tables h r.table r.triple
    obtain ⟨u, t, before, path, ready, trace, ticks⟩ :=
      h.success pool r.table r.text r.liftFetch r.mulFetch r.affineFetch r.exponent r.order peer lift key accepted.2
    obtain ⟨out, events, complete, done, bound⟩ := ready.finish h path trace ticks
    have zero := done.result.status_eq.symm
    refine ⟨out, events, ?_, ⟨done.pc, done.stack, done.registers, ?_, ?_, ?_⟩,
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
    obtain ⟨out, events, trace, done, bound⟩ := h.reject r.table r.liftFetch r.text r.order bad
    refine ⟨out, events, ?_, ⟨done.pc, done.sp, done.registers, ?_, ?_, fun q st _ => done.frame q st⟩,
      bound.trans (le_max_left _ _)⟩
    · rw [Execution, if_neg nonzero]; exact trace
    · rw [done.status, status]
      split <;> rfl
    · rw [if_neg nonzero]; exact failure.agrees.1

end Discv5.Imported.Secp256k1ECDH.RISCV64
