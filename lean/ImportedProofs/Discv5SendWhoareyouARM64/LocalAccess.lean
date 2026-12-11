import ImportedProofs.Discv5SendWhoareyouARM64.Scheduling

namespace Discv5.SendWhoareyou.ARM64

open Arm64 Crypto.ARM64.Imported Crypto.Baseline
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (Replay LinkedOperation localInstruction)
open Discv5.Copy.ARM64 (Within)

private theorem fetch_width {image : Program} {pc : Address} {op : Instr}
    (found : image.fetch pc = some op) : (pc - image.base).toNat + 4 ≤ image.code.length := by
  unfold Program.fetch at found
  split at found
  · contradiction
  obtain ⟨word, read, _⟩ := Option.bind_eq_some_iff.mp found
  unfold Program.readWordOff at read
  split at read
  · contradiction
  split at read
  · rename_i b₀ b₁ b₂ b₃ tail row
    have h := congrArg List.length row
    simp only [List.length_drop, List.length_cons] at h
    omega
  · contradiction

theorem fetch_granted {image : Program} {pc : Address} {op : Instr}
    (found : image.fetch pc = some op) (j : Nat) (within : j < 4) :
    Within image.base image.code.length (pc + BitVec.ofNat 64 j) := by
  have start := address_reconstruct image.base pc
  let offset := (pc - image.base).toNat
  have bound : offset + j < image.code.length := by have := fetch_width found; omega
  exact ⟨offset + j, bound, by rw [BitVec.ofNat_add, ← BitVec.add_assoc, start]⟩

theorem replay_observations {image : Program} {s out : State} {ops : List Instr}
    {events : List InstructionObservation} (run : Replay image s ops events out) :
    events = Crypto.HMACSHA256.ARM64.decodedEvents ops s := by
  induction run with
  | nil => rfl
  | step _ _ _ _ ih => exact congrArg (_ :: ·) ih

def OwnsData (scope : BorrowScope) (a : DataAccess) : Prop :=
  ∀ j < a.bytes,
    if a.write then scope.exclusive (a.address + BitVec.ofNat 64 j)
    else scope.protected (a.address + BitVec.ofNat 64 j)

theorem access_from_data {image : Program} {s out : State} {code : List Instr}
    {events : List InstructionObservation} {scope : BorrowScope} (run : Replay image s code events out)
    (owned : ∀ a ∈ events.flatMap (·.accesses), OwnsData scope a)
    (codeOwned : ∀ p, Within image.base image.code.length p → scope.shared p) :
    ∀ e ∈ events, CallAccess scope (observedAccessEvent e) := by
  induction run with
  | nil => simp
  | @step s out head tail tailEvents _ found _ _ ih =>
    let first := instructionObservation head s
    have ownedFirst (a) (h : a ∈ first.accesses) : OwnsData scope a :=
      owned a (List.mem_flatMap.mpr ⟨first, List.mem_cons_self, h⟩)
    have ownedLater (a) (h : a ∈ tailEvents.flatMap (·.accesses)) : OwnsData scope a :=
      owned a (by simp only [List.flatMap_cons, List.mem_append]; exact .inr h)
    intro e present
    rcases List.mem_cons.mp present with rfl | hit
    · refine ⟨?_, ?_, fun _ h => h.elim, fun _ h => h.elim⟩
      · rintro p (⟨i, within, rfl⟩ | ⟨a, h, read, i, within, rfl⟩)
        · exact .inl (codeOwned _ (fetch_granted found i within))
        · have g := ownedFirst a h i within
          simpa only [read, Bool.false_eq_true, ↓reduceIte] using g
      · rintro p ⟨a, h, write, i, within, rfl⟩
        have g := ownedFirst a h i within
        simpa only [write, ↓reduceIte] using g
    · exact ih ownedLater e hit

def hasDataAccess : Instr → Bool
  | .ldr .. | .str .. | .ldp .. | .stp .. => true
  | _ => false

private theorem noData {op : Instr} (h : hasDataAccess op = false) (s : State) : dataAccesses op s = [] := by
  cases op <;> simp_all [hasDataAccess, dataAccesses]

theorem access_without_data {image : Program} {s out : State} {code : List Instr}
    {events : List InstructionObservation} {scope : BorrowScope} (ran : Replay image s code events out)
    (noDataOps : code.all (fun op => !hasDataAccess op) = true)
    (owns : ∀ p, Within image.base image.code.length p → scope.shared p) :
    ∀ e ∈ events, CallAccess scope (observedAccessEvent e) := by
  induction ran with
  | nil => simp
  | @step s out head tail _ _ found _ _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at noDataOps
    have headEmpty : hasDataAccess head = false := by
      cases h : hasDataAccess head
      · rfl
      · have impossible := noDataOps.1
        simp [h] at impossible
    intro e present
    rcases List.mem_cons.mp present with rfl | hit
    · refine ⟨?_, ?_, fun _ h => h.elim, fun _ h => h.elim⟩
      · rintro p (⟨i, within, rfl⟩ | ⟨a, h, _⟩)
        · exact .inl (owns _ (fetch_granted found i within))
        · change a ∈ dataAccesses head s at h
          simp [noData headEmpty] at h
      · rintro p ⟨a, h, _⟩
        change a ∈ dataAccesses head s at h
        simp [noData headEmpty] at h
    · exact ih noDataOps.2 e hit

theorem schedule_without_data {image : Program} {s out : State} {code : List Instr}
    {obs : List InstructionObservation} (run : Replay image s code obs out) {scope : BorrowScope}
    (env : BorrowEnvironment scope (fun _ => True))
    (allowed : ∀ op ∈ code, LinkedOperation op)
    (noDataOps : code.all (fun op => !hasDataAccess op) = true)
    (owns : ∀ p, Within image.base image.code.length p → scope.shared p) (tick : Nat) (actual : State)
    (cpu : CPUProjection s = CPUProjection actual)
    (cells : SameCellsOn scope.protected s.mem actual.mem) :
    ∃ actualOut, Scheduled image env tick actual obs actualOut ∧
      CPUProjection out = CPUProjection actualOut ∧ SameCellsOn scope.protected out.mem actualOut.mem :=
  schedule_fragment run env allowed (access_without_data run noDataOps owns) tick actual cpu cells

theorem call_has_no_data (off : Address) : [Instr.bl off].all (fun op => !hasDataAccess op) = true := rfl

theorem registers_only : ∀ fragment ∈ [Fragment.prepareMask, .prepareMasked, .prepareSend],
    fragment.operations.all (fun op => !hasDataAccess op) = true := by
  decide +kernel

end Discv5.SendWhoareyou.ARM64
