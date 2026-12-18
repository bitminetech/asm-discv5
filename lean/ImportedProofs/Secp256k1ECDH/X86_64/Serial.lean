import ImportedProofs.Secp256k1ECDH.X86_64.Tables

namespace Discv5.Imported.Secp256k1ECDH.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Secp256k1PublicKey (validScalar)
open Discv5.DeriveKeys (Input ECDH ecdhStatus sharedPoint)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64 (Event savedReg)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Secp256k1LiftX.X86_64 (returnPC maxSteps)

set_option maxRecDepth 18000
set_option maxHeartbeats 5000000
attribute [local irreducible] successBound outputBytes maxSteps

structure Resources (s : Cpu) (a : Authority) : Prop where
  entry : Entry s a
  alignment : s.rip.toNat % 8 = 0
  rights : ScopedAuthority (scope s) a
  order : (readLimbs s.mem (s.rip + BitVec.ofNat 64 orderOffset)).value = Secp256k1PublicKey.order
  triple : (readLimbs s.mem (s.rip + 0x2338#64)).value = 0x1500005025

def instructionLimit := max (maxSteps + 48) (successBound + 29)

structure SerialResult (s out : Cpu) (i : Input) : Prop where
  pc : out.rip = returnPC s
  stack : out.regs.get .rsp = s.regs.get .rsp + 8#64
  registers : ∀ j : Fin 6, out.regs.get (savedReg j) = s.regs.get (savedReg j)
  live : out.ms = none
  status : out.regs.get .rax = BitVec.ofNat 64 (ecdhStatus i)
  shared : sharedPoint i = if ecdhStatus i = 0 then some (outputBytes s out) else none
  frame : ∀ q, ¬ (Secp256k1ECDH.X86_64.stack s).Contains q →
    (ecdhStatus i = 0 → ¬ (output s).Contains q) → out.mem.read q = s.mem.read q

def Execution (s out : Cpu) (a : Authority) (events : List Event) (i : Input) : Prop :=
  if ecdhStatus i = 0 then CompletedTrace s out a events else RejectedTrace s out a events

theorem Resources.serial {s : Cpu} {a : Authority} {i : Input} (r : Resources s a)
    (peer : peerPoint s = i.lift) (key : (scalarWords s).value = i.scalar) :
    ∃ out events, LinkedReplay (familyAt s.rip) a s events out ∧
      Execution s out a events i ∧ SerialResult s out i ∧ events.length ≤ instructionLimit := by
  have h := r.entry
  by_cases accepted : i.lift.isSome = true ∧ validScalar i.scalar
  · obtain ⟨p, lift⟩ := Option.isSome_iff_exists.mp accepted.1
    have pool := multiply_tables h r.alignment r.triple
    obtain ⟨u, t, before, path, ready, trace, ticks⟩ :=
      h.success pool r.rights r.order peer lift key accepted.2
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
    obtain ⟨out, events, run, done, bound, trace⟩ := h.reject r.rights r.order bad
    refine ⟨out, events, run, ?_, ⟨done.pc, done.restoredStack, done.registers, done.live,
      ?_, ?_, fun q st _ => done.memory q st⟩,
      bound.trans (le_max_left _ _)⟩
    · rw [Execution, if_neg nonzero]; exact trace
    · rw [done.status, status]
      split <;> rfl
    · rw [if_neg nonzero]; exact failure.agrees.1

end Discv5.Imported.Secp256k1ECDH.X86_64
