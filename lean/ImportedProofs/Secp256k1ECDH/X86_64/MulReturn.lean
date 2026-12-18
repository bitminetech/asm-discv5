import ImportedProofs.Secp256k1ECDH.X86_64.MulAdmission

namespace Discv5.Imported.Secp256k1ECDH.X86_64

open X86
open Crypto.Baseline (Authority)
open Secp256k1PointMul (Accumulates)
open Secp256k1PointMul.X86_64 (pointAt scalarAt Reduced instructionCount)
open Crypto.X86_64.Linked (LinkedReplay)
open Secp256k1PointAffine.X86_64 (AuthorityWithin)
open Secp256k1PointMul.X86_64 (Invocation CallableTrace)
open Secp256k1LiftX.X86_64 (weaken_replay)

set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

structure MulReturned (s t : Cpu) : Prop where
  pc : t.rip = s.mem.readSize .q (s.regs.get .rsp)
  sp : t.regs.get .rsp = s.regs.get .rsp + 8#64
  dest : t.regs.get .r12 = s.regs.get .r12
  live : t.ms = none
  frame : ∀ p, ¬ (Secp256k1PointMul.X86_64.stack s).Contains p →
    ¬ (Secp256k1PointMul.X86_64.destination s).Contains p → t.mem.read p = s.mem.read p
  reduced : Reduced t.mem (Secp256k1PointMul.X86_64.destination s).base
  computed : Accumulates (pointAt s.mem (Secp256k1PointMul.X86_64.source s).base)
    (scalarAt s) (pointAt t.mem (Secp256k1PointMul.X86_64.destination s).base)

theorem multiply {base : Val} {s : Cpu} {a : Authority}
    (admission : { inv : Invocation (mulBase base) // inv.cpu = s ∧ AuthorityWithin inv.authority a }) :
    ∃ events t, LinkedReplay (familyAt base) a s events t ∧
      events.length = instructionCount ∧ MulReturned s t ∧
      CallableTrace admission.val events := by
  obtain ⟨inv, cpu, within⟩ := admission
  obtain ⟨events, out, run, ticks, done, trace⟩ := Secp256k1PointMul.X86_64.callable inv
  subst s
  have dest : out.regs.get .r12 = inv.cpu.regs.get .r12 := done.returned.saved ⟨2, by decide⟩
  exact ⟨events, out, embed_mul (weaken_replay within run), ticks,
    ⟨done.returned.pc, done.returned.stack, dest, done.returned.live, done.frame, done.reduced,
      done.output, done.scalarMul⟩, trace⟩

end Discv5.Imported.Secp256k1ECDH.X86_64
