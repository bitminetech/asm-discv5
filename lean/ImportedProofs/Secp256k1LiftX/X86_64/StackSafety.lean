import ImportedProofs.Secp256k1LiftX.X86_64.StackProfile
import ImportedProofs.Secp256k1LiftX.X86_64.Determinism

namespace Discv5.Imported.Secp256k1LiftX.X86_64

open X86
open Crypto.Baseline (Authority BorrowScope KeepsBorrowed)
open Crypto.HMACSHA256 (regionSlice_inside)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Crypto.X86_64 (Event Environment)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule)
open Discv5.Imported.Secp256k1PointAffine.X86_64 (ParentBorrow restrictAuthority restrict_authority_within)

private theorem serial_profile {s : Cpu} {a : Authority} (h : Invocation s a) :
    ∃ events out, LinkedReplay (family s.rip) (restrictAuthority (scope s) a) s events out ∧
      out.rip = returnPC s ∧ out.ms = none ∧ stackProfile 8 events 0 := by
  by_cases tag : recognizedTag (tagByte s)
  · by_cases reduced : (coordinate s).value < prime
    · obtain ⟨before, root⟩ := h.compute_square (h.compute_radicand tag reduced)
      by_cases square : squareMatches (coordinate s).value
      · obtain ⟨decoded, dr⟩ := h.decode_y root square
        obtain ⟨selected, sr⟩ := h.select_y dr
        have ready := h.publish_point sr
        obtain ⟨c, path, _⟩ := ready.trace
        obtain ⟨returned, finish⟩ := h.return_from_body ready.context ready.pc path ready.frame
        exact ⟨_, _, finish, returned.pc, returned.live,
          (((selected_profile c before decoded).append (parent_profile (by decide +kernel) selected)).append
            (leave_profile _))⟩
      · obtain ⟨gate, eq, _⟩ := h.test_square root
        obtain ⟨c, path⟩ := gate.trace
        have frame (p : Val) (w : ¬(workingStack s).Contains p) (o : ¬(outputRegion s).Contains p) :=
          (congrArg (fun m : Mem => m.read p) eq).trans (root.frame p w
            (fun hit => o (regionSlice_inside (outputRegion s) 0 32 h.outputRead.extent
              (by change 32 ≤ 96; decide) p hit)))
        obtain ⟨returned, finish⟩ := h.return_from_body gate.context (gate.rejected square) path frame
        exact ⟨_, _, finish, returned.pc, returned.live,
          ((root_profile c).append (comparison_profile before)).append (leave_profile _)⟩
    · obtain ⟨run, rejected⟩ := h.bad_coordinate tag (Nat.le_of_not_gt reduced)
      exact ⟨_, _, run, rejected.pc, rejected.live, (coordinate_profile s).append (leave_profile _)⟩
  · obtain ⟨run, rejected⟩ := h.bad_tag tag
    exact ⟨_, _, run, rejected.pc, rejected.live, (tag_profile s).append (leave_profile _)⟩

private theorem start_live {base : Val} {a : Authority} {parent : BorrowScope} {env : Environment parent}
    {tick : Nat} {s t : Cpu} {events : List Event}
    (run : LinkedSchedule (family base) a env tick s events t) (live : t.ms = none) : s.ms = none := by
  cases run with
  | nil => exact live
  | step here _ _ _ _ _ => exact here

private theorem profile_endpoint {base origin : Val} {a : Authority} {parent : BorrowScope}
    {env : Environment parent} {tick : Nat} {s t : Cpu} {events : List Event}
    (run : LinkedSchedule (family base) a env tick s events t) (live : t.ms = none)
    {depth finish : Nat} (fit : depth ≤ stackLimit)
    (start : s.regs.get .rsp = origin - BitVec.ofNat 64 depth)
    (profile : stackProfile depth events finish) :
    finish ≤ stackLimit ∧ t.regs.get .rsp = origin - BitVec.ofNat 64 finish := by
  induction run generalizing depth with
  | nil =>
    have eq : depth = finish := Option.some.inj profile
    exact ⟨eq ▸ fit, eq ▸ start⟩
  | @step tick s out r i events data here fetched form observed grants later ih =>
    change (stackStep depth i).bind (fun d => stackRun d (events.map fun e => e.2.1)) =
      some finish at profile
    obtain ⟨next, move, remainder⟩ := Option.bind_eq_some_iff.mp profile
    obtain ⟨bound, delta, hasEffect, count⟩ := stack_step_limit move
    have after := start_live later live
    have endpoint := instruction_stack form hasEffect {s with mem := env.memory tick s} here after
    change s.regs.get .rsp - BitVec.ofInt 64 delta =
      (step i {s with mem := env.memory tick s}).regs.get .rsp at endpoint
    have nextSP : (step i {s with mem := env.memory tick s}).regs.get .rsp =
        origin - BitVec.ofNat 64 next := by
      rw [← endpoint, start, BitVec.sub_sub]
      congr 1
      have eq := congrArg (BitVec.ofInt 64) count
      simpa only [BitVec.ofInt_add, BitVec.ofInt_natCast] using eq.symm
    exact ih live bound nextSP remainder

/-- At every linked x86 instruction boundary, RSP lies within 432 bytes below
entry RSP, with the caller's eight-byte return slot immediately above entry. -/
def stackRequirements : Prop :=
  ∀ {s : Cpu} {a : Authority} {parent : BorrowScope},
    Invocation s a → ScopedAuthority parent a → ParentBorrow (scope s) parent →
    ∀ (env : Environment parent) (tick : Nat) (observed : List Event) (out : Cpu),
      LinkedSchedule (family s.rip) a env tick s observed out →
      (∃ depth ≤ 440, out.regs.get .rsp = s.regs.get .rsp + 8#64 - BitVec.ofNat 64 depth) ∧
      (out.rip ≠ returnPC s → ∃ reserved ≤ 432, out.regs.get .rsp = s.regs.get .rsp - BitVec.ofNat 64 reserved)

theorem native_stack : stackRequirements := by
  intro s a parent h rights loan env tick observed out interrupted
  obtain ⟨events, serial, replay, returned, live, profile⟩ := serial_profile h
  have widened := weaken_replay (restrict_authority_within (scope s) a) replay
  obtain ⟨m, complete, _⟩ := widened.scheduled env rights
    (fun r i hit => loan.holds _ (h.image_held r i hit)) tick s.mem (KeepsBorrowed.refl _ _)
  obtain ⟨tail, eq, suffix⟩ := schedule_suffix h.image h.returnOutside complete returned interrupted
  have outLive : out.ms = none := start_live suffix live
  unfold stackProfile at profile
  rw [eq, List.map_append, stack_run_append] at profile
  obtain ⟨depth, headProfile, tailProfile⟩ := Option.bind_eq_some_iff.mp profile
  have start : s.regs.get .rsp = s.regs.get .rsp + 8#64 - BitVec.ofNat 64 8 := by
    exact (BitVec.add_sub_cancel _ _).symm
  obtain ⟨fit, rsp⟩ := profile_endpoint interrupted outLive (by decide) start headProfile
  refine ⟨⟨depth, fit, rsp⟩, fun beforeReturn => ?_⟩
  have nonempty : tail ≠ [] := by
    intro empty
    subst tail
    cases suffix
    exact beforeReturn returned
  -- Every live internal call boundary has at least its incoming return slot.
  have reserved : 8 ≤ depth := by
    cases tail with
    | nil => exact (nonempty rfl).elim
    | cons e rest =>
      change (stackStep depth e.2.1).bind (fun d => stackRun d (rest.map fun event => event.2.1)) =
        some 0 at tailProfile
      obtain ⟨_, first, _⟩ := Option.bind_eq_some_iff.mp tailProfile
      exact stack_step_active first
  refine ⟨depth - 8, by change depth ≤ 440 at fit; omega, ?_⟩
  have split : depth = 8 + (depth - 8) := by omega
  calc
    out.regs.get .rsp = s.regs.get .rsp + 8#64 - BitVec.ofNat 64 depth := rsp
    _ = s.regs.get .rsp + 8#64 - BitVec.ofNat 64 (8 + (depth - 8)) :=
      congrArg (fun n => s.regs.get .rsp + 8#64 - BitVec.ofNat 64 n) split
    _ = s.regs.get .rsp - BitVec.ofNat 64 (depth - 8) := by
      rw [BitVec.ofNat_add, ← BitVec.sub_sub, BitVec.add_sub_cancel]

end Discv5.Imported.Secp256k1LiftX.X86_64
