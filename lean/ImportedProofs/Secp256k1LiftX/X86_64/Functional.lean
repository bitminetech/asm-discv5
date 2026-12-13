import ImportedProofs.Secp256k1LiftX.X86_64.Publish
import ImportedProofs.Secp256k1LiftX.X86_64.EarlyReturn
import ImportedProofs.Secp256k1LiftX.X86_64.FirstReturn

namespace Discv5.Imported.Secp256k1LiftX.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event savedReg)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.P256.ModPow (encodeMont)
open Discv5.Imported.Secp256k1PointAffine.X86_64 (restrictAuthority)

noncomputable def resultPoint (s : Cpu) : Option ProjectivePoint :=
  (liftX (tagByte s).toNat (coordinate s).value).map montgomeryPoint

def outputPoint (s out : Cpu) : ProjectivePoint :=
  ⟨(readLimbs out.mem (s.regs.get .rdi)).value,
    (readLimbs out.mem (s.regs.get .rdi + 32#64)).value,
    (readLimbs out.mem (s.regs.get .rdi + 64#64)).value⟩

def wellEncoded (s : Cpu) : Prop := recognizedTag (tagByte s) ∧ (coordinate s).value < prime

def rejectionMemory (s out : Cpu) : Prop :=
  (wellEncoded s → (outputPoint s out).x = encodeMont prime (coordinate s).value) ∧
  ∀ p, ¬(stackReserve s).Contains p → (wellEncoded s → ¬(xOutput s).Contains p) →
    out.mem.read p = s.mem.read p

structure FunctionalResult (s out : Cpu) : Prop where
  pc : out.rip = returnPC s
  stack : out.regs.get .rsp = s.regs.get .rsp + 8#64
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = s.regs.get (savedReg i)
  live : out.ms = none
  value : (if out.regs.get .rax = 0 then some (outputPoint s out) else none) = resultPoint s
  status : out.regs.get .rax = 0 ∨ out.regs.get .rax = 5#64
  rejection : out.regs.get .rax = 5#64 → rejectionMemory s out

private theorem tag_nat (tag : BitVec 8) : recognizedTag tag ↔ tag.toNat = 2 ∨ tag.toNat = 3 := by
  decide +kernel +revert

set_option maxRecDepth 18000 in
private theorem point_value {s : Cpu} (tag : recognizedTag (tagByte s))
    (reduced : (coordinate s).value < prime) (square : squareMatches (coordinate s).value) :
    resultPoint s = some ⟨encodeMont prime (coordinate s).value, selectedY s, encodeMont prime 1⟩ := by
  have enc : ((tagByte s).toNat = 2 ∨ (tagByte s).toNat = 3) ∧ (coordinate s).value < prime :=
    ⟨(tag_nat _).mp tag, reduced⟩
  have sq : rootCandidate (coordinate s).value ^ 2 % prime = rhs (coordinate s).value := square
  unfold resultPoint liftX
  rw [if_pos enc, if_pos sq]
  by_cases same : correctParity s
  · have parityEq : rootCandidate (coordinate s).value % 2 = (tagByte s).toNat % 2 := same
    simp only [if_pos parityEq, Option.map_some, montgomeryPoint, selectedY, if_pos same]
  · have parityNe : rootCandidate (coordinate s).value % 2 ≠ (tagByte s).toNat % 2 := same
    simp only [if_neg parityNe, Option.map_some, montgomeryPoint, selectedY, if_neg same]
    rw [subtract_zero (rootCandidate (coordinate s).value) (Nat.mod_lt _ prime_pos)]

private theorem early_unchanged {s out : Cpu} {a : Authority} (h : Invocation s a)
    (rejected : Rejected s out) (invalid : ¬wellEncoded s) : rejectionMemory s out := by
  refine ⟨fun encoded => (invalid encoded).elim, ?_⟩
  intro p away _
  rw [rejected.memory]
  apply pushed_outside
  let save := Crypto.HMACSHA256.regionSlice (stackReserve s) 384 48
  have valid : save.Valid := Crypto.HMACSHA256.regionSlice_valid (stackReserve s) 384 48 h.stackRead.extent
    (by change 432 ≤ 432; decide)
  have outside : ¬save.Contains p := fun hit => away
    (Crypto.HMACSHA256.regionSlice_inside (stackReserve s) 384 48 h.stackRead.extent
      (by change 432 ≤ 432; decide) p hit)
  have base : save.base = Crypto.HMACSHA256.X86_64.savedBase s := by
    change (Crypto.HMACSHA256.regionSlice (stackReserve s) 384 48).base = _
    rw [stackReserve, Crypto.HMACSHA256.stackRegion_slice _ _ _ _ (by decide)]
    rfl
  have distance := Crypto.ARM64.Imported.caller_outside_delta save valid p outside
  rwa [base] at distance

set_option maxRecDepth 18000 in
set_option maxHeartbeats 9000000 in
theorem Invocation.functional {s : Cpu} {a : Authority} (h : Invocation s a) :
    ∃ out events, LinkedReplay (family s.rip) (restrictAuthority (scope s) a) s events out ∧
      (∀ event ∈ events, event.1 ≠ returnPC s) ∧ FunctionalResult s out := by
  have reject_early (out : Cpu) (events : List Event)
      (path : LinkedReplay (family s.rip) (restrictAuthority (scope s) a) s events out)
      (rejected : Rejected s out) (none : resultPoint s = Option.none) (invalid : ¬wellEncoded s) :
      (∀ event ∈ events, event.1 ≠ returnPC s) ∧ FunctionalResult s out := by
    refine ⟨h.first_return_events path, ⟨rejected.pc, rejected.stack, rejected.registers,
      rejected.live, ?_, .inr rejected.result, fun _ => early_unchanged h rejected invalid⟩⟩
    rw [rejected.result, if_neg (by decide), none]
  by_cases tag : recognizedTag (tagByte s)
  · by_cases reduced : (coordinate s).value < prime
    · by_cases square : squareMatches (coordinate s).value
      · obtain ⟨_, computed⟩ := h.compute_square (h.compute_radicand tag reduced)
        obtain ⟨_, decoded⟩ := h.decode_y computed square
        obtain ⟨t, selected⟩ := h.select_y decoded
        have published := h.publish_point selected
        obtain ⟨_, path, _⟩ := published.trace
        obtain ⟨returned, run⟩ := h.return_from_body published.context published.pc path published.frame
        have status := returned.status.trans published.status
        refine ⟨_, _, run, h.first_return_events run, ⟨returned.pc, returned.stack, returned.registers,
          returned.live, ?_, .inl status, fun five => (by rw [status] at five; contradiction)⟩⟩
        rw [status, if_pos rfl, point_value tag reduced square]
        unfold outputPoint
        rw [returned.memory, published.x, published.y, published.z]
      · obtain ⟨_, events, run, returned, status, x, unchanged⟩ := h.nonsquare_return tag reduced square
        have failed : resultPoint s = none := by
          unfold resultPoint
          rw [rejected_candidate _ _ ⟨(tag_nat _).mp tag, reduced⟩ square]
          rfl
        have outStatus := returned.status.trans status
        refine ⟨_, events, run, h.first_return_events run, ⟨returned.pc, returned.stack,
          returned.registers, returned.live, ?_, .inr outStatus, ?_⟩⟩
        · rw [outStatus, if_neg (by decide), failed]
        · intro _
          exact ⟨fun _ => x, fun p away noX => unchanged p away (noX ⟨tag, reduced⟩)⟩
    · obtain ⟨run, rejected⟩ := h.bad_coordinate tag (Nat.le_of_not_gt reduced)
      have invalid : resultPoint s = none := by
        unfold resultPoint
        rw [invalid_encoding _ _ (fun h => reduced h.2)]
        rfl
      exact ⟨_, _, run, reject_early _ _ run rejected invalid (fun good => reduced good.2)⟩
  · obtain ⟨run, rejected⟩ := h.bad_tag tag
    have invalid : resultPoint s = none := by
      unfold resultPoint
      rw [invalid_encoding _ _ (fun h => tag ((tag_nat _).mpr h.1))]
      rfl
    exact ⟨_, _, run, reject_early _ _ run rejected invalid (fun good => tag good.1)⟩

end Discv5.Imported.Secp256k1LiftX.X86_64
