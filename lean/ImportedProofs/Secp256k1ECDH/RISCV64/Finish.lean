import ImportedProofs.Secp256k1ECDH.RISCV64.WriteReplay

namespace Discv5.Imported.Secp256k1ECDH.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Discv5.DeriveKeys (Input ECDH)
open Secp256k1PublicKey.ARM64 (compressedAt)
open Crypto.RISCV64 (Access)
open Crypto.RISCV64.Linked (Replay)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.P256.ModPow.RISCV64 (run)
open Crypto.X25519.Invert.RISCV64 (observations)

set_option maxRecDepth 18000
set_option maxHeartbeats 5000000
attribute [local irreducible] successBound publicationBytes

def outputBytes (s out : CPU) : ByteArray :=
  ⟨(compressedAt out.mem (s.reg 12)).toArray⟩

structure Succeeded (s out : CPU) (i : Input) : Prop where
  pc : out.pc = s.reg 1
  stack : out.reg 2 = s.reg 2
  registers : ∀ j : Fin 13, out.reg (frameSlot j.val).register = s.reg (frameSlot j.val).register
  status : out.reg 10 = 0#64
  frame : ∀ q, ¬ (Secp256k1ECDH.RISCV64.stack s).Contains q → ¬ (destination s).Contains q →
    out.mem.cells q = s.mem.cells q
  result : ECDH i 0 (some (outputBytes s out))

def CompletedTrace (s out : CPU) (events : List (List Access)) : Prop :=
  ∃ u t before, AcceptedTrace s u t before ∧ t.pc = s.pc + 0x1d4#64 ∧
    events = (before ++ publishEvents t) ++ observations leaveFrame (published t) ∧
    WriteReplay s.pc t ∧ Replay (part (s.pc + 0x2ec#64) leaveBytes)
      (published t) (observations leaveFrame (published t)) out

theorem ReadyToPublish.finish {s u t : CPU} {i before} (ready : ReadyToPublish s u t i)
    (h : Entry s) (path : Progress s t)
    (trace : AcceptedTrace s u t before) (ticks : before.length ≤ successBound) :
    ∃ out events,
      CompletedTrace s out events ∧ Succeeded s out i ∧ events.length ≤ successBound + 88 := by
  obtain ⟨done, bytes⟩ := ready.write h
  let w := published t
  have pc : w.pc = s.pc + 0x2ec#64 := by
    rw [show w.pc = _ from done.pc, ready.pc, BitVec.add_assoc]; rfl
  have sp := done.stack.trans ready.sp
  have written := ready.replay h path
  have again := written.progress path
  have exit := leave_effect s w sp h.linkEven (ready.restore h trace)
  have tail := leave_replay again.wrapper pc (return_grants (again.readable h.stackRead) sp)
  refine ⟨run leaveFrame w, (before ++ publishEvents t) ++ observations leaveFrame w,
    ⟨u, t, before, trace, ready.pc, rfl, written, tail⟩,
    ⟨exit.pc, exit.stack, exit.restored, exit.result.trans done.status, ?_, ?_⟩, ?_⟩
  · intro q apart away
    rw [exit.memory]
    exact (published_frame h ready.dest q away).trans (ready.frame q apart)
  · unfold outputBytes
    rw [exit.memory, bytes]
    exact ready.secret
  · rw [List.length_append, List.length_append, write_count]
    change before.length + 73 + 15 ≤ successBound + 88
    omega

end Discv5.Imported.Secp256k1ECDH.RISCV64
