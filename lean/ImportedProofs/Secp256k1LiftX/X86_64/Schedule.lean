import ImportedProofs.Secp256k1LiftX.X86_64.Functional
import ImportedProofs.Secp256k1PointAffine.X86_64.WrapperView

namespace Discv5.Imported.Secp256k1LiftX.X86_64

open X86
open Crypto.Baseline (Authority BorrowScope CallAccess KeepsBorrowed)
open Crypto.X86_64 (Event Environment ReportedAccess platformState)
open Crypto.X86_64.Linked (LinkedSchedule)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Discv5.Imported.Secp256k1PointAffine.X86_64
  (ParentBorrow restrictAuthority restrict_authority_within)

structure BorrowedReturn (s out : Cpu) (parent : BorrowScope) : Prop where
  pc : out.rip = returnPC s
  stack : out.regs.get .rsp = s.regs.get .rsp + 8#64
  saved : ∀ i : Fin 6, out.regs.get (Crypto.X86_64.savedReg i) = s.regs.get (Crypto.X86_64.savedReg i)
  live : out.ms = none
  value : (if out.regs.get .rax = 0 then some (outputPoint s out) else none) = resultPoint s
  status : out.regs.get .rax = 0 ∨ out.regs.get .rax = 5#64
  rejection : out.regs.get .rax = 5#64 →
    (wellEncoded s → (outputPoint s out).x = Crypto.P256.ModPow.encodeMont prime (coordinate s).value) ∧
    ∀ p, parent.protected p → ¬(stackReserve s).Contains p →
      (wellEncoded s → ¬(xOutput s).Contains p) → out.mem.read p = s.mem.read p
  platform : platformState out = platformState s
  frame : ∀ p, parent.protected p → ¬(stackReserve s).Contains p → ¬(outputRegion s).Contains p →
    out.mem.read p = s.mem.read p

private theorem output_agrees {s serial : Cpu} {a : Authority} {parent : BorrowScope} {m : Mem}
    (h : Invocation s a) (loan : ParentBorrow (scope s) parent)
    (kept : KeepsBorrowed parent serial.mem.read m.read) :
    outputPoint s {serial with mem := m} = outputPoint s serial := by
  have word (off : Nat) (fit : off + 32 ≤ 96) :
      Crypto.P256.ModMul.X86_64.readLimbs m (s.regs.get .rdi + BitVec.ofNat 64 off) =
      Crypto.P256.ModMul.X86_64.readLimbs serial.mem (s.regs.get .rdi + BitVec.ofNat 64 off) := by
    let r := Crypto.HMACSHA256.regionSlice (outputRegion s) off 32
    have extent := Crypto.HMACSHA256.regionSlice_valid (outputRegion s) off 32 h.outputRead.extent fit
    exact limbs_preserved r extent (by change 32 ≤ 32; decide) (fun p hit =>
      (kept p (loan.holds p (.inr (.inr
        (Crypto.HMACSHA256.regionSlice_inside (outputRegion s) off 32 h.outputRead.extent fit p hit))))))
  have x := word 0 (by decide)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at x
  unfold outputPoint
  rw [x, word 32 (by decide), word 64 (by decide)]

theorem Invocation.scheduled_return {s : Cpu} {a : Authority} {parent : BorrowScope}
    (h : Invocation s a) (rights : ScopedAuthority parent a) (loan : ParentBorrow (scope s) parent)
    (env : Environment parent) (tick : Nat) :
    ∃ out events, LinkedSchedule (family s.rip) a env tick s events out ∧
      (∀ event ∈ events, event.1 ≠ returnPC s) ∧ BorrowedReturn s out parent ∧
      (∀ event ∈ events, CallAccess parent (ReportedAccess event.1 event.2.1 event.2.2)) := by
  obtain ⟨serial, events, replay, first, result⟩ := h.functional
  have wider := weaken_replay (restrict_authority_within (scope s) a) replay
  obtain ⟨m, run, kept⟩ := wider.scheduled env rights
    (fun r i hit => loan.holds _ (h.image_held r i hit)) tick s.mem (KeepsBorrowed.refl _ _)
  have value : (if ({serial with mem := m} : Cpu).regs.get .rax = 0 then
      some (outputPoint s {serial with mem := m}) else none) = resultPoint s := by
    rw [output_agrees h loan kept]
    exact result.value
  refine ⟨{serial with mem := m}, events, run, first,
    ⟨result.pc, result.stack, result.saved, result.live, value, result.status, ?_,
      replay.keeps_platform, ?_⟩, wider.borrowed_accesses rights⟩
  · intro rejected
    have original := result.rejection rejected
    refine ⟨?_, fun p held stack output => (kept p held).trans (original.2 p stack output)⟩
    rw [output_agrees h loan kept]
    exact original.1
  · intro p parentHeld stack output
    exact (kept p parentHeld).trans (replay.keeps_unwritable p (fun write => write.2.elim stack output))

end Discv5.Imported.Secp256k1LiftX.X86_64
