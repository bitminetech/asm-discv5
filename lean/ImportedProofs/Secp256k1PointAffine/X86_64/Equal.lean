import ImportedProofs.Secp256k1PointAffine.X86_64.WrapperView

namespace Discv5.Imported.Secp256k1PointAffine.X86_64

open X86
open Crypto.Baseline (Authority BorrowScope KeepsBorrowed)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.P256.ModPow.X86_64 (read_limbs_of_agreement)
open Crypto.X86_64 (Environment Event ReportedAccess platformState savedReg)
open Crypto.X86_64.Linked (LinkedSchedule LinkedReplay)

def nativeTrace {s : Cpu} {a : Authority} (h : WrapperEntry s a) : List Event :=
  trace h.restrict (restricted_scoped (scope s) a)

structure Result (s out : Cpu) (parent : BorrowScope) : Prop where
  coordinates : outputPair s out.mem = affine (xValue s) (yValue s) (zValue s)
  stack : out.regs.get .rsp = s.regs.get .rsp + 8#64
  pc : out.rip = s.mem.readSize .q (s.regs.get .rsp)
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = s.regs.get (savedReg i)
  live : out.ms = none
  platform : platformState out = platformState s
  frame : ∀ p, parent.protected p → ¬(callStack s).Contains p → ¬(callOutput s).Contains p →
    out.mem.read p = s.mem.read p

private theorem output_agreement {s : Cpu} {a : Authority} (h : WrapperEntry s a) {before after : Mem}
    (same : ∀ p, (callOutput s).Contains p → after.read p = before.read p) :
    outputPair s after = outputPair s before := by
  have firstFit : 0 + 32 ≤ (callOutput s).bytes := by change 32 ≤ 64; decide
  have secondFit : 32 + 32 ≤ (callOutput s).bytes := by change 64 ≤ 64; decide
  have first := read_limbs_of_agreement before after (regionSlice (callOutput s) 0 32)
    (regionSlice_valid _ _ _ h.outputRead.extent firstFit) (by change 32 ≤ 32; decide)
    (fun p hit => same p (regionSlice_inside _ _ _ h.outputRead.extent firstFit p hit))
  have second := read_limbs_of_agreement before after (regionSlice (callOutput s) 32 32)
    (regionSlice_valid _ _ _ h.outputRead.extent secondFit) (by change 32 ≤ 32; decide)
    (fun p hit => same p (regionSlice_inside _ _ _ h.outputRead.extent secondFit p hit))
  have firstWords : readLimbs after (callOutput s).base = readLimbs before (callOutput s).base := by
    simpa [regionSlice] using first
  change readLimbs after ((callOutput s).base + 32#64) =
    readLimbs before ((callOutput s).base + 32#64) at second
  unfold outputPair
  rw [firstWords, second]

private theorem result_of_memory {s finish : Cpu} {a : Authority} {parent : BorrowScope} {m : Mem}
    (h : WrapperEntry s a) (loan : ParentBorrow (scope s) parent) (abi : ExitResult s finish)
    (values : outputPair s finish.mem = affine (xValue s) (yValue s) (zValue s))
    (platform : platformState finish = platformState s)
    (frame : ∀ p, ¬(callStack s).Contains p → ¬(callOutput s).Contains p → finish.mem.read p = s.mem.read p)
    (kept : KeepsBorrowed parent finish.mem.read m.read) : Result s {finish with mem := m} parent := by
  have outSame := output_agreement h (before := finish.mem) (after := m)
    (fun p hit => kept p (loan.holds p (.inr (.inr hit))))
  exact ⟨outSame.trans values, abi.stack, abi.pc, abi.saved, abi.live, platform,
    fun p held awayStack awayOutput => (kept p held).trans (frame p awayStack awayOutput)⟩

private theorem transport {s serial : Cpu} {a : Authority} {parent : BorrowScope} {events : List Event}
    (h : WrapperEntry s a) (parentRights : ScopedAuthority parent a) (loan : ParentBorrow (scope s) parent)
    (env : Environment parent) (tick : Nat)
    (replay : LinkedReplay (familyAt s.rip) (restrictAuthority (scope s) a) s events serial)
    (abi : ExitResult s serial)
    (values : outputPair s serial.mem = affine (xValue s) (yValue s) (zValue s)) :
    ∃ out, LinkedSchedule (familyAt s.rip) a env tick s events out ∧ Result s out parent ∧
      ∀ e ∈ events, Crypto.Baseline.CallAccess parent (ReportedAccess e.1 e.2.1 e.2.2) := by
  have widened := replay_widen replay (restrict_authority_within (scope s) a)
  obtain ⟨m, run, kept⟩ := widened.scheduled env parentRights
    (fun img j inside => loan.holds _ (h.image_held img j inside)) tick s.mem (KeepsBorrowed.refl _ _)
  have frame (p : Val) (awayStack : ¬(callStack s).Contains p) (awayOutput : ¬(callOutput s).Contains p) :
      serial.mem.read p = s.mem.read p :=
    replay.keeps_unwritable p (fun write => write.2.elim awayStack awayOutput)
  have result := result_of_memory h loan abi values replay.keeps_platform frame kept
  exact ⟨{serial with mem := m}, run, result, widened.borrowed_accesses parentRights⟩

attribute [local irreducible] returned afterPower ProductSite.out

set_option maxRecDepth 8192 in
theorem scheduled {s : Cpu} {a : Authority} {parent : BorrowScope} (h : WrapperEntry s a)
    (parentRights : ScopedAuthority parent a) (loan : ParentBorrow (scope s) parent)
    (env : Environment parent) (tick : Nat) :
    ∃ out, LinkedSchedule (familyAt s.rip) a env tick s (nativeTrace h) out ∧ Result s out parent ∧
      ∀ e ∈ nativeTrace h, Crypto.Baseline.CallAccess parent (ReportedAccess e.1 e.2.1 e.2.2) := by
  let view := h.restrict
  let rights := restricted_scoped (scope s) a
  let stages := view.products rights
  let finish := returned (afterYDecode (afterPower view rights))
  have abi := stages.exit
  have replay : LinkedReplay (familyAt s.rip) (restrictAuthority (scope s) a) s (nativeTrace h) finish :=
    stages.exit_replay
  have values : outputPair s finish.mem = affine (xValue s) (yValue s) (zValue s) := by
    change outputPair s (returned (afterYDecode (afterPower view rights))).mem = _
    rw [abi.2]
    exact stages.coordinates
  exact transport h parentRights loan env tick replay abi.1 values

theorem native_trace_public {s t : Cpu} {a b : Authority} (hs : WrapperEntry s a) (ht : WrapperEntry t b)
    (same : PublicInputs s t) : nativeTrace hs = nativeTrace ht :=
  trace_public hs.restrict ht.restrict _ _ same

/-- Both executions refine the affine reference and expose the same ordered instruction and data events
under independently scheduled peers with compatible loans. -/
theorem equal {s t : Cpu} {a b : Authority} {p q : BorrowScope}
    (hs : WrapperEntry s a) (ht : WrapperEntry t b) (same : PublicInputs s t)
    (rightsS : ScopedAuthority p a) (rightsT : ScopedAuthority q b)
    (borrowS : ParentBorrow (scope s) p) (borrowT : ParentBorrow (scope t) q)
    (envS : Environment p) (envT : Environment q) (tickS tickT : Nat) :
    ∃ events outS outT,
      LinkedSchedule (familyAt s.rip) a envS tickS s events outS ∧ Result s outS p ∧
      LinkedSchedule (familyAt t.rip) b envT tickT t events outT ∧ Result t outT q ∧
      (∀ e ∈ events, Crypto.Baseline.CallAccess p (ReportedAccess e.1 e.2.1 e.2.2)) ∧
      (∀ e ∈ events, Crypto.Baseline.CallAccess q (ReportedAccess e.1 e.2.1 e.2.2)) := by
  obtain ⟨outS, runS, resultS, accessS⟩ := scheduled hs rightsS borrowS envS tickS
  obtain ⟨outT, runT, resultT, accessT⟩ := scheduled ht rightsT borrowT envT tickT
  rw [← native_trace_public hs ht same] at runT accessT
  exact ⟨nativeTrace hs, outS, outT, runS, resultS, runT, resultT, accessS, accessT⟩

end Discv5.Imported.Secp256k1PointAffine.X86_64
