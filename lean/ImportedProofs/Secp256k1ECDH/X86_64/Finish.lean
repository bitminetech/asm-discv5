import ImportedProofs.Secp256k1ECDH.X86_64.Restore

namespace Discv5.Imported.Secp256k1ECDH.X86_64

open X86
open Crypto.Baseline (Authority)
open Discv5.DeriveKeys (Input ECDH)
open Secp256k1PublicKey.ARM64 (compressedAt)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64 (Event savedReg byteView)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X25519.Mul.X86_64 (publicEvents)
open Secp256k1LiftX.X86_64 (returnPC)

set_option maxRecDepth 18000
set_option maxHeartbeats 5000000
attribute [local irreducible] successBound publicationBytes

def outputBytes (s out : Cpu) : ByteArray :=
  ⟨(compressedAt (byteView out.mem) (s.regs.get .rdx)).toArray⟩

structure Succeeded (s out : Cpu) (i : Input) : Prop where
  pc : out.rip = returnPC s
  stack : out.regs.get .rsp = s.regs.get .rsp + 8#64
  registers : ∀ j : Fin 6, out.regs.get (savedReg j) = s.regs.get (savedReg j)
  live : out.ms = none
  status : out.regs.get .rax = 0#64
  frame : ∀ q, ¬ (Secp256k1ECDH.X86_64.stack s).Contains q → ¬ (output s).Contains q →
    out.mem.read q = s.mem.read q
  result : ECDH i 0 (some (outputBytes s out))

def CompletedTrace (s out : Cpu) (a : Authority) (events : List Event) : Prop :=
  ∃ u t before, AcceptedTrace s u t a before ∧ t.rip = s.rip + 0xd2#64 ∧
    events = (before ++ publicEvents publish t) ++ publicEvents leave (execute publish t) ∧
    out = execute leave (execute publish t)

theorem ReadyToPublish.finish {s u t : Cpu} {a : Authority} {i before} (ready : ReadyToPublish s u t i)
    (h : Entry s a) (path : LinkedReplay (familyAt s.rip) a s before t)
    (trace : AcceptedTrace s u t a before) (ticks : before.length ≤ successBound) :
    ∃ out events, LinkedReplay (familyAt s.rip) a s events out ∧
      CompletedTrace s out a events ∧ Succeeded s out i ∧ events.length ≤ successBound + 29 := by
  obtain ⟨written, count, done, bytes⟩ := ready.write h path
  let w := execute publish t
  have pc : w.rip = s.rip + 0x135#64 := by
    rw [show w.rip = _ from done.pc, ready.pc, BitVec.add_assoc]; rfl
  have sp := done.stack.trans ready.sp
  obtain ⟨link, saved⟩ := ready.restore h trace done
  have exit := leave_effect s w done.live h.canonicalLink sp link saved
  have code := h.executable .wrapper
  have body := path.append written
  have tail := leave_replay pc (body.keeps_code code (h.code .wrapper))
    code (h.leave_data sp done.live) exit.live
  refine ⟨_, _, body.append tail, ⟨u, t, before, trace, ready.pc, rfl, rfl⟩,
    ⟨exit.pc, exit.stack, exit.registers, exit.live, exit.status.trans done.status, ?_, ?_⟩, ?_⟩
  · intro q apart away
    rw [exit.memory, show w.mem = _ from done.memory]
    exact (published_outside h.outputWrite.extent ready.dest away).trans (ready.frame q apart)
  · unfold outputBytes
    rw [exit.memory, bytes]
    exact ready.secret
  · rw [List.length_append, List.length_append, count]
    change before.length + 21 + 8 ≤ successBound + 29
    omega

end Discv5.Imported.Secp256k1ECDH.X86_64
