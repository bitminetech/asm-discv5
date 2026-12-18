import ImportedProofs.Secp256k1ECDH.X86_64.AffineAdmission
import ImportedProofs.Secp256k1PointAffine.X86_64.Bounds

namespace Discv5.Imported.Secp256k1ECDH.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Secp256k1PointAffine.X86_64 (WrapperEntry callStack callInput callOutput)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64 (Event)
open Secp256k1PointAffine.X86_64 (nativeTrace restricted_scoped replay_widen restrict_authority_within)
open Secp256k1PointAffine.X86_64.Bounds (trace_bound maxSteps)

set_option maxRecDepth 18000
set_option maxHeartbeats 5000000
attribute [local irreducible] Secp256k1PointAffine.affine

structure AffineReturned (s t : Cpu) : Prop where
  pc : t.rip = s.mem.readSize .q (s.regs.get .rsp)
  sp : t.regs.get .rsp = s.regs.get .rsp + 8#64
  dest : t.regs.get .r12 = s.regs.get .r12
  live : t.ms = none
  frame : ∀ p, ¬ (callStack s).Contains p → ¬ (callOutput s).Contains p →
    t.mem.read p = s.mem.read p
  coordinates : ((readLimbs t.mem (callOutput s).base).value,
      (readLimbs t.mem ((callOutput s).base + 32#64)).value) =
    Secp256k1PointAffine.affine (readLimbs s.mem (callInput s).base).value
      (readLimbs s.mem ((callInput s).base + 32#64)).value
      (readLimbs s.mem ((callInput s).base + 64#64)).value

def affineBound := maxSteps

def AffineTrace {s : Cpu} {a : Authority} (h : WrapperEntry s a)
    (events : List Event) : Prop :=
  events = nativeTrace h

theorem convert {base : Val} {s : Cpu} {a : Authority} (pc : s.rip = affineBase base)
    (h : WrapperEntry s a) :
    ∃ events t, LinkedReplay (familyAt base) a s events t ∧
      events.length ≤ affineBound ∧ AffineReturned s t ∧ AffineTrace h events := by
  let scope := Secp256k1PointAffine.X86_64.scope s
  let stages := h.restrict.products (restricted_scoped scope a)
  have path := replay_widen stages.exit_replay (restrict_authority_within scope a)
  have abi := stages.exit
  rw [pc] at path
  refine ⟨nativeTrace h, _, embed_affine path, trace_bound h, ⟨abi.1.pc, abi.1.stack,
    abi.1.saved ⟨2, by decide⟩, abi.1.live, ?_, ?_⟩, rfl⟩
  · intro p stack output
    exact stages.exit_replay.keeps_unwritable p (fun hit => hit.2.elim stack output)
  · rw [abi.2]
    exact stages.coordinates

end Discv5.Imported.Secp256k1ECDH.X86_64
