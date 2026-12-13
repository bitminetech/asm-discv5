import ImportedProofs.Secp256k1PublicKey.X86_64.SuccessReturn
import ImportedProofs.Secp256k1PublicKey.ARM64.Scheduled

namespace Discv5.Imported.Secp256k1PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Environment Event ReportedAccess platformState byteView)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule)
open Crypto.X86_64.FieldReplay (fetch)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Keccak256 (byteLength instructionAt decodedBytes)
open Crypto.ARM64.Imported (caller_region_contains_offset address_reconstruct)
open Discv5.Imported.Secp256k1PublicKey.ARM64 (compressedAt compressed_agreement)

def text (base : Val) (i : Image) : Region :=
  ⟨(familyAt base).address i, byteLength ((familyAt base).bytes i)⟩

set_option maxRecDepth 35000 in
private theorem nonempty_images (base : Val) (im : Image) :
    ((familyAt base).bytes im).all (fun chunk => decide (0 < chunk.size)) = true := by
  have zero : ((familyAt (0#64 : Val)).bytes im).all (fun chunk => decide (0 < chunk.size)) = true := by
    cases im with
    | wrapper => decide +kernel
    | mul i =>
      cases i with
      | wrapper => decide +kernel
      | add i => cases i with
        | wrapper => decide +kernel
        | child op => cases op <;> decide +kernel
      | double i => cases i with
        | wrapper => decide +kernel
        | child op => cases op <;> decide +kernel
    | affine i => cases i <;> decide +kernel
  cases im <;> exact zero

private theorem fetch_inside {base : Val} {s : Cpu} {op : Instr} {im : Image}
    (valid : (text base im).Valid)
    (found : fetch (familyAt base |>.decoder im) ((familyAt base).bytes im) ((familyAt base).address im) s = some op) :
    (text base im).Contains s.rip := by
  let off := (s.rip - (familyAt base).address im).toNat
  change (Crypto.X86_64.FieldReplay.decodeAt _ ((familyAt base).bytes im) off).bind _ = some op at found
  obtain ⟨expected, loc, _⟩ := Option.bind_eq_some_iff.mp found
  unfold Crypto.X86_64.FieldReplay.decodeAt instructionAt at loc
  obtain ⟨sites, scanned, lookup⟩ := Option.bind_eq_some_iff.mp loc
  obtain ⟨entry, picked, exactOp⟩ := Option.bind_eq_some_iff.mp lookup
  have site : entry = (off, expected) := Prod.ext (by simpa using List.find?_some picked) (Option.some.inj exactOp)
  have present := List.mem_of_find?_eq_some picked
  rw [site] at present
  obtain ⟨range⟩ := decodedBytes scanned present
  have chunk : range.bytes ∈ (familyAt base).bytes im := (congrArg (range.bytes ∈ ·) range.partition).mpr
    (List.mem_append_right _ List.mem_cons_self)
  have positive := of_decide_eq_true (List.all_eq_true.mp (nonempty_images base im) range.bytes chunk)
  have length := congrArg byteLength range.partition
  have bound : off < byteLength ((familyAt base).bytes im) := by
    rw [range.address]
    simp only [byteLength, List.flatMap_append, List.flatMap_cons, List.length_append, Array.length_toList] at length ⊢
    omega
  rw [← address_reconstruct ((familyAt base).address im) s.rip]
  exact caller_region_contains_offset _ valid off bound

theorem trace_before_return {base : Val} {a : Authority} {s t : Cpu} {events : List Event} {link : Val}
    (run : LinkedReplay (familyAt base) a s events t) (valid : ∀ im, (text base im).Valid)
    (outside : ∀ im, ¬ (text base im).Contains link) : ∀ e ∈ events, e.1 ≠ link := by
  induction run with
  | nil => simp
  | @step before out im i events data live fetched form observed grants later ih =>
    intro event member
    rcases List.mem_cons.mp member with rfl | rest
    · intro eq
      exact outside im (eq ▸ fetch_inside (valid im) fetched)
    · exact ih event rest

structure ScheduleAuthority (base : Val) (a : Authority) (scope : BorrowScope) (s : Cpu) : Prop where
  rights : ScopedAuthority scope a
  textValid : ∀ im, (text base im).Valid
  textOutside : ∀ im, ¬ (text base im).Contains (s.mem.readSize .q (s.regs.get .rsp))
  textProtected : ∀ im p, (text base im).Contains p → scope.protected p

theorem scheduled_return {base : Val} {a : Authority} {s t : Cpu} {events : List Event}
    {scope : BorrowScope} (env : Environment scope) (auth : ScheduleAuthority base a scope s)
    (run : LinkedReplay (familyAt base) a s events t) (tick : Nat) :
    ∃ m, LinkedSchedule (familyAt base) a env tick s events {t with mem := m} ∧
      (∀ p, scope.protected p → m.read p = t.mem.read p) ∧
      platformState {t with mem := m} = platformState s ∧
      (∀ p, scope.protected p → ¬ a.writable p → m.read p = s.mem.read p) ∧
      (∀ e ∈ events, e.1 ≠ s.mem.readSize .q (s.regs.get .rsp)) ∧
      (∀ e ∈ events, CallAccess scope (ReportedAccess e.1 e.2.1 e.2.2)) := by
  have codeProtected (i : Image) (j : Nat) (hj : j < byteLength ((familyAt base).bytes i)) :
      scope.protected ((familyAt base).address i + BitVec.ofNat 64 j) :=
    auth.textProtected i _ (caller_region_contains_offset _ (auth.textValid i) j hj)
  obtain ⟨m, schedule, kept⟩ := run.scheduled env auth.rights codeProtected tick s.mem (KeepsBorrowed.refl _ _)
  refine ⟨m, ?_, kept, run.keeps_platform,
    fun p hold readOnly => (kept p hold).trans (run.keeps_unwritable p readOnly),
    trace_before_return run auth.textValid auth.textOutside, run.borrowed_accesses auth.rights⟩
  cases s
  exact schedule

theorem compressed_view_agree {m n : Mem} {p : Val}
    (same : ∀ i : Fin 33, m.read (p + BitVec.ofNat 64 i.val) = n.read (p + BitVec.ofNat 64 i.val)) :
    compressedAt (byteView m) p = compressedAt (byteView n) p := by
  apply compressed_agreement
  intro i
  simp only [byteView, Arm64.Memory.ofFn, same i]

end Discv5.Imported.Secp256k1PublicKey.X86_64
