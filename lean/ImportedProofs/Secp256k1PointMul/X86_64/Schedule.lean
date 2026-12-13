import ImportedProofs.Secp256k1PointMul.X86_64.Callable
import Proofs.HMACSHA256.BorrowedNative

namespace Discv5.Imported.Secp256k1PointMul.X86_64

set_option maxRecDepth 16000

open X86 Crypto.Baseline
open Secp256k1PointAdd (affine)
open Secp256k1PointAdd.X86_64 (read_value_agree)
open Crypto.X86_64 (Environment Event ReportedAccess platformState)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule)
open Crypto.X86_64.FieldReplay (fetch)
open Crypto.Keccak256 (byteLength instructionAt decodeSequence decodedBytes)
open Crypto.ARM64.Imported (caller_region_contains_offset address_reconstruct)

private theorem nonempty_images (im : Image) :
    (imageBytes im).all (fun chunk => decide (0 < chunk.size)) = true := by
  cases im with
  | wrapper => decide +kernel
  | add i => cases i with
    | wrapper => decide +kernel
    | child op => cases op <;> decide +kernel
  | double i => cases i with
    | wrapper => decide +kernel
    | child op => cases op <;> decide +kernel

private theorem fetch_inside {base : Val} {s : Cpu} {op : Instr} {im : Image}
    (valid : (imageRegion base im).Valid)
    (found : fetch (familyAt base |>.decoder im) (imageBytes im) (imageAddress base im) s = some op) :
    (imageRegion base im).Contains s.rip := by
  let off := (s.rip - imageAddress base im).toNat
  change (Crypto.X86_64.FieldReplay.decodeAt _ (imageBytes im) off).bind _ = some op at found
  obtain ⟨expected, loc, _⟩ := Option.bind_eq_some_iff.mp found
  unfold Crypto.X86_64.FieldReplay.decodeAt instructionAt at loc
  obtain ⟨sites, scanned, lookup⟩ := Option.bind_eq_some_iff.mp loc
  obtain ⟨entry, picked, exactOp⟩ := Option.bind_eq_some_iff.mp lookup
  have site : entry = (off, expected) := Prod.ext (by simpa using List.find?_some picked) (Option.some.inj exactOp)
  have present := List.mem_of_find?_eq_some picked
  rw [site] at present
  obtain ⟨range⟩ := decodedBytes scanned present
  have chunk : range.bytes ∈ imageBytes im :=
    (congrArg (range.bytes ∈ ·) range.partition).mpr
      (List.mem_append_right _ List.mem_cons_self)
  have positive := of_decide_eq_true (List.all_eq_true.mp (nonempty_images im) range.bytes chunk)
  have length := congrArg byteLength range.partition
  have bound : off < byteLength (imageBytes im) := by
    rw [range.address]
    simp only [byteLength, List.flatMap_append, List.flatMap_cons, List.length_append, Array.length_toList] at length ⊢
    omega
  rw [← address_reconstruct (imageAddress base im) s.rip]
  exact caller_region_contains_offset _ valid off bound

theorem trace_before_return {base : Val} (inv : Invocation base) {s t : Cpu} {events : List Event}
    (run : LinkedReplay (familyAt base) inv.authority s events t) :
    ∀ e ∈ events, e.1 ≠ inv.cpu.mem.readSize .q (link inv.cpu).base := by
  induction run with
  | nil => simp
  | @step before out im i events data live fetched form observed grants later ih =>
    intro event member
    rcases List.mem_cons.mp member with rfl | laterEvent
    · intro eq
      have inImage := fetch_inside (inv.codeValid im) fetched
      exact inv.continuationOutside im (eq ▸ inImage)
    · exact ih event laterEvent

abbrev Peer {base : Val} (inv : Invocation base) := Environment (scopeAt base inv.cpu)

structure ScheduledResult {base : Val} (inv : Invocation base) (out : Cpu) : Prop where
  returned : ReturnedToCaller inv.cpu out
  platform : platformState out = platformState inv.cpu
  reduced : Reduced out.mem (destination inv.cpu).base
  value : Accumulates (pointAt inv.cpu.mem (source inv.cpu).base) (scalarAt inv.cpu)
    (pointAt out.mem (destination inv.cpu).base)
  frame : ∀ p, (scopeAt base inv.cpu).protected p → ¬ (scopeAt base inv.cpu).exclusive p →
    out.mem.read p = inv.cpu.mem.read p

set_option maxHeartbeats 3000000 in
theorem scheduled {base : Val} {inv : Invocation base} {events : List Event} {serial : Cpu}
    (run : LinkedReplay (familyAt base) inv.authority inv.cpu events serial)
    (proof : CallableResult inv serial) (env : Peer inv) (tick : Nat) :
    ∃ out, LinkedSchedule (familyAt base) inv.authority env tick inv.cpu events out ∧
      ScheduledResult inv out ∧ (∀ e ∈ events, e.1 ≠ inv.cpu.mem.readSize .q (link inv.cpu).base) ∧
      (∀ e ∈ events, CallAccess (scopeAt base inv.cpu) (ReportedAccess e.1 e.2.1 e.2.2)) := by
  have image (im : Image) (j : Nat) (hj : j < byteLength (imageBytes im)) :
      (scopeAt base inv.cpu).protected (imageAddress base im + BitVec.ofNat 64 j) :=
    Or.inl (Or.inl ⟨im, caller_region_contains_offset _ (inv.codeValid im) j hj⟩)
  obtain ⟨m, schedule, kept⟩ :=
    run.scheduled env inv.permissions image tick inv.cpu.mem (KeepsBorrowed.refl _ _)
  have same : ∀ p, (destination inv.cpu).Contains p → m.read p = serial.mem.read p :=
    fun p hit => kept p (Or.inr (Or.inr hit))
  have reduced := reduced_equal inv.destinationValid rfl same proof.reduced
  have point := point_equal inv.destinationValid rfl same
  refine ⟨_, schedule, ⟨⟨proof.returned.stack, proof.returned.pc, proof.returned.saved, proof.returned.live⟩,
    run.keeps_platform, reduced, ?_, ?_⟩,
    trace_before_return inv run, run.borrowed_accesses inv.permissions⟩
  · change Accumulates (pointAt inv.cpu.mem (source inv.cpu).base) (scalarAt inv.cpu)
      (pointAt m (destination inv.cpu).base)
    rw [point]
    exact ⟨proof.output, proof.scalarMul⟩
  · intro p held other
    exact (kept p held).trans (proof.frame p (fun h => other (.inl h)) (fun h => other (.inr h)))

end Discv5.Imported.Secp256k1PointMul.X86_64
