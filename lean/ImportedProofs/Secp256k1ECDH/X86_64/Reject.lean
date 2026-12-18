import ImportedProofs.Secp256k1ECDH.X86_64.SavedFrame

namespace Discv5.Imported.Secp256k1ECDH.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority returnCode returnSlots)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants)
open Crypto.X25519.Mul.X86_64 (publicEvents)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Secp256k1PublicKey (validScalar)
open Crypto.X86_64 (savedReg)
open Crypto.X86_64.Linked (LinkedReplay)
open Secp256k1LiftX (liftX)
open Secp256k1LiftX.X86_64 (returnPC maxSteps)

structure Rejected (s out : Cpu) : Prop where
  pc : out.rip = returnPC s
  restoredStack : out.regs.get .rsp = s.regs.get .rsp + 8#64
  registers : ∀ i : Fin 6, out.regs.get (savedReg i) = s.regs.get (savedReg i)
  status : out.regs.get .rax = if (peerPoint s).isSome then 4#64 else 5#64
  memory : ∀ p, ¬ (stack s).Contains p → out.mem.read p = s.mem.read p
  live : out.ms = none

def RejectedTrace (s out : Cpu) (a : Authority) (events : List Crypto.X86_64.Event) : Prop :=
  ∃ u before, ValidationTrace s a u before ∧ u.rip = s.rip + 0x135#64 ∧
    events = before ++ publicEvents leave u ∧ out = execute leave u

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem Entry.reject {s : Cpu} {a : Authority} (h : Entry s a) (rights : ScopedAuthority (scope s) a)
    (order : (readLimbs s.mem (s.rip + BitVec.ofNat 64 orderOffset)).value = Secp256k1PublicKey.order)
    (bad : peerPoint s = none ∨ ¬ validScalar (scalarWords s).value) :
    ∃ out events, LinkedReplay (familyAt s.rip) a s events out ∧ Rejected s out ∧
      events.length ≤ maxSteps + 48 ∧ RejectedTrace s out a events := by
  obtain ⟨body, before, path, trace, budget⟩ := h.validated rights order
  obtain ⟨pc, live, sp, status⟩ := trace.rejected bad
  obtain ⟨u, ret, memory⟩ := trace.peerFrame
  have saved := h.lift_return_saved ret
  have result := leave_effect s body live h.canonicalLink sp
    (by rw [memory]; exact h.lift_return_link ret)
    (fun i => by rw [memory]; exact saved i)
  have code := h.executable .wrapper
  have tail := leave_replay pc (path.keeps_code code (h.code .wrapper))
    code (h.leave_data sp live) result.live
  refine ⟨_, _, path.append tail, ⟨result.pc, result.stack, result.registers, result.status.trans status,
    ?_, result.live⟩, ?_, body, before, trace, pc, rfl, rfl⟩
  · intro p outside
    rw [result.memory, memory]
    exact h.lift_return_outside ret p outside
  · rw [List.length_append, show (publicEvents leave body).length = 8 from rfl]
    omega

end Discv5.Imported.Secp256k1ECDH.X86_64
