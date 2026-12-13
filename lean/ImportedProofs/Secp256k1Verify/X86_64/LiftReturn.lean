import ImportedProofs.Secp256k1Verify.X86_64.LiftEntry
import ImportedProofs.Secp256k1Verify.Spec
import ImportedProofs.Secp256k1LiftX.X86_64.PublicReturn

namespace Discv5.Imported.Secp256k1Verify.X86_64

open X86
open Crypto.Baseline (Authority BorrowScope)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64 (Event byteView byteView_read savedReg Environment)
open Crypto.X86_64.Linked (Family LinkedReplay LinkedSchedule)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Kzg.FrFromDigest (decodeWord digestWords)
open AES128GHASH.RV64 (octets)
open Secp256k1LiftX (liftX montgomeryPoint)
open Secp256k1LiftX.X86_64 (tagByte coordinate outputPoint resultPoint FunctionalResult
  weaken_replay stackReserve outputRegion PublicInputs maxSteps schedule_prefix)
open Discv5.Imported.Secp256k1PointAffine.X86_64 (restrictAuthority restrict_authority_within)

def inputTag (s : Cpu) : Nat := (s.mem.read (s.regs.get .rdi)).toNat

def inputX (s : Cpu) : Nat := (digestWords (byteView s.mem) (s.regs.get .rdi + 1#64)).value

private theorem Entry.lift_input_octet {s : Cpu} {a : Authority} (h : Entry s a)
    (authorityScope : ScopedAuthority (scope s) a) (p : Val) (hit : (input s).Contains p) :
    (liftState s).mem.read p = s.mem.read p := by
  apply h.lift_run.keeps_unwritable
  intro grant
  cases authorityScope.write p grant with
  | inl scratch => exact h.stackInput p ⟨scratch, hit⟩
  | inr destination => exact h.outputInput p ⟨destination, hit⟩

theorem Entry.lift_tag {s : Cpu} {a : Authority} (h : Entry s a)
    (authorityScope : ScopedAuthority (scope s) a) :
    (tagByte (liftState s)).toNat = inputTag s := by
  unfold tagByte inputTag
  rw [h.lift_args.input]
  apply congrArg BitVec.toNat
  apply h.lift_input_octet authorityScope
  have hit := caller_region_contains_offset (input s) h.inputRead.extent 0 (by change 0 < 33; decide)
  simpa only [input, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using hit

set_option maxRecDepth 18000 in
theorem Entry.lift_coordinate {s : Cpu} {a : Authority} (h : Entry s a)
    (authorityScope : ScopedAuthority (scope s) a) : (coordinate (liftState s)).value = inputX s := by
  unfold coordinate inputX
  rw [h.lift_args.input]
  have word (off : Nat) (fits : 1 + off + 8 ≤ 33) :
      decodeWord (byteView (liftState s).mem) (s.regs.get .rdi + 1#64 + BitVec.ofNat 64 off) =
      decodeWord (byteView s.mem) (s.regs.get .rdi + 1#64 + BitVec.ofNat 64 off) := by
    unfold decodeWord
    congr 2
    unfold octets
    apply List.map_congr_left
    intro j hit
    have within : j < 8 := by simpa using hit
    simp only [byteView_read]
    apply congrArg UInt8.ofBitVec
    apply h.lift_input_octet authorityScope
    have byte := caller_region_contains_offset (input s) h.inputRead.extent (1 + off + j) (by
      change 1 + off + j < 33
      omega)
    simpa only [input, BitVec.ofNat_add, ← BitVec.add_assoc] using byte
  unfold digestWords
  have low := word 0 (by decide)
  simp only [BitVec.add_zero] at low
  rw [word 24 (by decide), word 16 (by decide), word 8 (by decide), low]

def idle (scope : BorrowScope) : Environment scope where
  memory := fun _ s => s.mem
  event := fun _ _ => ⟨fun _ => False, fun _ => False, fun _ => False, fun _ => False⟩
  keeps := fun _ _ _ _ => rfl
  permitted := fun _ _ => ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩

theorem idle_replay {R : Type} {image : Family R} {a : Authority} {scope : BorrowScope} {s out : Cpu}
    {events : List Event} (run : LinkedReplay image a s events out) (tick : Nat) :
    LinkedSchedule image a (idle scope) tick s events out := by
  induction run generalizing tick with
  | nil => exact .nil _ _
  | step living fetched form data grants _ ih => exact .step living fetched form data grants (ih _)

structure LiftReturned (s out : Cpu) : Prop where
  pc : out.rip = s.rip + 0x30#64
  stack : out.regs.get .rsp = s.regs.get .rsp - 888#64
  savedOutput : out.regs.get .rbx = s.regs.get .rcx
  savedHash : out.regs.get .r13 = s.regs.get .rsi
  savedSignature : out.regs.get .r14 = s.regs.get .rdx
  orderPointer : out.regs.get .r15 = s.rip + 0x1830#64
  live : out.ms = none
  value : (if out.regs.get .rax = 0 then some (outputPoint (liftState s) out) else none) =
    (liftX (inputTag s) (inputX s)).map montgomeryPoint
  status : out.regs.get .rax = 0 ∨ out.regs.get .rax = 5#64
  childFrame : ∀ p, ¬ (stackReserve (liftState s)).Contains p → ¬ (outputRegion (liftState s)).Contains p →
    out.mem.read p = (liftState s).mem.read p

def LiftTrace (s out : Cpu) (a : Authority) (events : List Event) : Prop :=
  ∃ child, events = liftCallEvents s ++ child ∧
    LinkedReplay (Secp256k1LiftX.X86_64.family (liftState s).rip)
      (restrictAuthority (Secp256k1LiftX.X86_64.scope (liftState s)) a) (liftState s) child out

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem Entry.lift_return {s : Cpu} {a : Authority} (h : Entry s a)
    (authorityScope : ScopedAuthority (scope s) a) :
    ∃ out events, LinkedReplay (family s.rip) a s events out ∧
      LiftReturned s out ∧ events.length ≤ maxSteps + 15 ∧ LiftTrace s out a events := by
  let t := liftState s
  have child := h.admit_lift authorityScope
  obtain ⟨out, events, run, _, result⟩ := child.functional
  obtain ⟨trace, serial, _, checked, _, returns, _, budget⟩ := (PublicInputs.refl t).serial child child
  have finished := schedule_prefix (env := idle (scope s)) child.image child.returnOutside
    (idle_replay checked 0) returns (idle_replay run 0)
  have bound : events.length ≤ maxSteps := (finished.2 result.pc).1.symm ▸ budget
  have localCount : (liftCallEvents s).length = 15 := by
    unfold liftCallEvents
    rw [List.length_append, Crypto.P256.PointLoad.X86_64.parent_trace_length]
    change entry.length + 1 = 15
    decide +kernel

  have widened := weaken_replay (restrict_authority_within (Secp256k1LiftX.X86_64.scope t) a) run
  have linked : LinkedReplay (Secp256k1LiftX.X86_64.family (s.rip + 0x470#64))
      a (liftState s) events out := by
    rw [← h.lift_args.target]
    exact widened
  have stack : out.regs.get .rsp = s.regs.get .rsp - 888#64 := by
    rw [result.stack, show t.regs.get .rsp = _ from h.lift_args.stack]
    bv_omega
  have saved : out.regs.get .rbx = s.regs.get .rcx :=
    (result.saved ⟨0, by decide⟩).trans h.lift_args.savedOutput
  have savedHash : out.regs.get .r13 = s.regs.get .rsi :=
    (result.saved ⟨3, by decide⟩).trans h.lift_args.hashPointer
  have savedSignature : out.regs.get .r14 = s.regs.get .rdx :=
    (result.saved ⟨4, by decide⟩).trans h.lift_args.signaturePointer
  have order : out.regs.get .r15 = s.rip + 0x1830#64 :=
    (result.saved ⟨5, by decide⟩).trans h.lift_args.orderPointer
  have value := result.value
  rw [resultPoint, h.lift_tag authorityScope, h.lift_coordinate authorityScope] at value
  exact ⟨out, liftCallEvents s ++ events, h.lift_run.append (lift_replay linked),
    ⟨result.pc.trans h.lift_link, stack, saved, savedHash, savedSignature, order, result.live, value, result.status,
      fun p outsideFrame outsidePoint =>
        run.keeps_unwritable p (fun grant => grant.2.elim outsideFrame outsidePoint)⟩,
    by rw [List.length_append, localCount]; omega, ⟨events, rfl, run⟩⟩

end Discv5.Imported.Secp256k1Verify.X86_64
