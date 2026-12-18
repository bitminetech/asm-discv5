import ImportedProofs.Secp256k1ECDH.ARM64.Restore

namespace Discv5.Imported.Secp256k1ECDH.ARM64

open Arm64 (State)
open Crypto.ARM64.Linked (Word)
open Discv5.DeriveKeys (Input ECDH)
open Secp256k1PublicKey.ARM64 (compressedAt publish)
open Crypto.ARM64.Imported (runDecoded InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (savedRegister decodedEvents)

set_option maxRecDepth 18000
set_option maxHeartbeats 5000000
attribute [local irreducible] successBound publicationBytes

def outputBytes (s out : State) : ByteArray :=
  ⟨(compressedAt out.mem (s.readReg64 .x2)).toArray⟩

structure Succeeded (s out : State) (i : Input) : Prop where
  pc : out.pc = s.readReg64 .lr
  stack : out.sp = s.sp
  registers : ∀ j : Fin 12, out.readReg64 (savedRegister j.val) = s.readReg64 (savedRegister j.val)
  live : out.status = .Running
  status : out.readReg64 .x0 = 0#64
  frame : ∀ q, ¬ (Secp256k1ECDH.ARM64.stack s).Contains q → ¬ (output s).Contains q →
    out.mem.cells q = s.mem.cells q
  result : ECDH i 0 (some (outputBytes s out))

def CompletedTrace (s out : State) (events : List InstructionObservation) : Prop :=
  ∃ u t before, AcceptedTrace s u t before ∧ t.pc = s.pc + 0xb0#64 ∧
    events = (before ++ decodedEvents publish t) ++ decodedEvents leave (runDecoded publish t) ∧
    (runDecoded publish t).status = .Running ∧ ExitAccess (runDecoded publish t) ∧ out = runDecoded leave (runDecoded publish t)

theorem ReadyToPublish.finish {s u t : State} {i before} (ready : ReadyToPublish s u t i)
    (h : Entry s) (path : LinkedExecution (images s.pc) s before t)
    (trace : AcceptedTrace s u t before) (ticks : before.length ≤ successBound) :
    ∃ out events, LinkedExecution (images s.pc) s events out ∧
      CompletedTrace s out events ∧ Succeeded s out i ∧ events.length ≤ successBound + 23 := by
  obtain ⟨written, count, done, bytes⟩ := ready.write h path
  let w := runDecoded publish t
  have pc : w.pc = s.pc + 0xec#64 := by
    rw [show w.pc = _ from done.pc, ready.pc, BitVec.add_assoc]; rfl
  have sp := done.sp.trans ready.sp
  obtain ⟨access, saved⟩ := ready.restore h trace done
  have exit := exit_effect w access
  have live := done.live.trans ready.live
  have body := path.append written
  have tail := exit_step pc (body.keeps_code (h.code .wrapper)) live access
  refine ⟨_, _, body.append tail, ⟨u, t, before, trace, ready.pc, rfl, live, access, rfl⟩,
    ⟨exit.pc.trans ?_, exit.stack.trans ?_, fun j => (exit.saved j).trans (saved j),
      exit.live.trans live, exit.status.trans done.status, ?_, ?_⟩, ?_⟩
  · simpa only [BitVec.add_assoc] using saved 1
  · rw [sp, BitVec.sub_add_cancel]
  · intro q apart away
    rw [exit.memory, show w.mem = _ from done.memory]
    exact (published_frame h ready.dest q away).trans (ready.frame q apart)
  · unfold outputBytes
    rw [exit.memory, bytes]
    exact ready.secret
  · rw [List.length_append, List.length_append, count]
    change before.length + 15 + 8 ≤ successBound + 23
    omega

end Discv5.Imported.Secp256k1ECDH.ARM64
