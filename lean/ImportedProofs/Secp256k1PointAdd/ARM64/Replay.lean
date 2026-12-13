import ImportedProofs.Secp256k1PointAdd.ARM64.Child
import ImportedProofs.Secp256k1PointAdd.ARM64.Arguments

namespace Discv5.Imported.Secp256k1PointAdd.ARM64

open Secp256k1PointDouble (Point FieldElement prime montgomeryPoint montgomeryDecode
  prime_positive prime_le_radix residue_reduced b3_reduced b3_decodes montgomery_residue Valid)

open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (decodeAt checkStraightLine fragment_replay checkStraightLine_permitted call_state)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

inductive Image where
  | wrapper
  | child (op : Operation)

def images (base : BitVec 64) : Image → Arm64.Program
  | .wrapper => program base
  | .child op => childProgram base op

def ImagesLoaded (base : BitVec 64) (m : Arm64.Memory) :=
  ∀ i, (images base i).CodeLoaded m

theorem linked_fragment {base : BitVec 64} {s : Arm64.State} {offset : Nat}
    {code : List Arm64.Instr} (exactCode : checkStraightLine program offset code = true)
    (pc : s.pc = base + BitVec.ofNat 64 offset)
    (loaded : (images base .wrapper).CodeLoaded s.mem)
    (live : (runDecoded code s).status = .Running) :
    LinkedExecution (images base) s (decodedEvents code s) (runDecoded code s) := by
  obtain ⟨events, trace⟩ := fragment_replay exactCode pc loaded live
  rw [← trace.decoded_events]
  exact replay_linked (imageAt := images base) (routine := .wrapper) trace
    (checkStraightLine_permitted exactCode)

theorem child_replay (op : Operation) {base : BitVec 64} {s : Arm64.State}
    (pc : s.pc = base + BitVec.ofNat 64 (childOffset op))
    (loaded : (images base (.child op)).CodeLoaded s.mem)
    (live : (runDecoded (childCode op) s).status = .Running) :
    LinkedExecution (images base) s (decodedEvents (childCode op) s) (runDecoded (childCode op) s) := by
  obtain ⟨events, trace⟩ := fragment_replay (bytes := childInstructions op) (off := 0) (child_decode op) (by simpa using pc) loaded live
  rw [← trace.decoded_events]
  exact replay_linked (imageAt := images base) (routine := .child op) trace
    (checkStraightLine_permitted (child_decode op))

set_option maxHeartbeats 2000000 in
theorem branch_replay {base displacement : BitVec 64} {off : Nat} {s : Arm64.State}
    (pc : s.pc = base + BitVec.ofNat 64 off) (fits : off < 2 ^ 64)
    (decoded : decodeAt program off = some (.bl displacement))
    (loaded : (images base .wrapper).CodeLoaded s.mem) (live : s.status = .Running) :
    LinkedExecution (images base) s [instructionObservation (.bl displacement) s]
      (execute (.bl displacement) s) := by
  have index : (s.pc - base).toNat = off := by
    rw [pc, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
  have fetched : (program base).fetch s.pc = some (.bl displacement) := by
    change ((program base).readWordOff (s.pc - base).toNat).bind Arm64.decode = _
    rwa [index]
  exact .step (imageAt := images base) (routine := .wrapper) (.call displacement) live fetched
    (loaded_fetch_of_fetch loaded fetched) (.nil _ live)

structure Site (stage : Stage) (offset : Nat) : Prop where
  enough : 16 ≤ offset
  beforeChild : offset ≤ childOffset stage.operation
  prep : checkStraightLine program (offset - 16) (arguments stage) = true
  jump : decodeAt program offset = some (call stage offset)

theorem site_checked (stage : Stage) (offset : Nat) (member : (stage, offset) ∈ sites) :
    Site stage offset := by
  have h := List.all_eq_true.mp sites_checked (stage, offset) member
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have bounds : sites.all (fun (stage, offset) =>
      decide (16 ≤ offset ∧ offset ≤ childOffset stage.operation)) = true := by decide +kernel
  have b := of_decide_eq_true (List.all_eq_true.mp bounds (stage, offset) member)
  exact ⟨b.1, b.2, h.1, h.2⟩

def called (stage : Stage) (offset : Nat) (s : Arm64.State) :=
  execute (call stage offset) (runDecoded (arguments stage) s)

def stageRun (stage : Stage) (offset : Nat) (s : Arm64.State) :=
  runDecoded (childCode stage.operation) (called stage offset s)

def stageEvents (stage : Stage) (offset : Nat) (s : Arm64.State) :=
  (decodedEvents (arguments stage) s ++
    [instructionObservation (call stage offset) (runDecoded (arguments stage) s)]) ++
    decodedEvents (childCode stage.operation) (called stage offset s)

theorem scalar_step (stage : Stage) (offset : Nat) {base : BitVec 64} {s : Arm64.State}
    (site : Site stage offset) (pc : s.pc = base + BitVec.ofNat 64 (offset - 16))
    (live : s.status = .Running) (loaded : ImagesLoaded base s.mem)
    (grants : FieldAccess (called stage offset s)) :
    let events := stageEvents stage offset s
    LinkedExecution (images base) s events (stageRun stage offset s) ∧
      events.length = 5 + childSteps stage.operation ∧
      ChildEffect stage.operation (called stage offset s) (stageRun stage offset s) := by
  let prep := runDecoded (arguments stage) s
  have post := arguments_effect stage s
  have prepLive : prep.status = .Running := post.live.trans live
  have prepPC : prep.pc = base + BitVec.ofNat 64 offset := by
    rw [post.pc, pc, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.sub_add_cancel site.enough]
  have prepRun := linked_fragment site.prep pc (loaded .wrapper) prepLive
  have fits : offset < 2 ^ 64 := Nat.lt_of_le_of_lt site.beforeChild (by cases stage.operation <;> decide)
  have branch := branch_replay prepPC fits site.jump (prepRun.keeps_code (loaded .wrapper)) prepLive
  have target : (called stage offset s).pc = base + BitVec.ofNat 64 (childOffset stage.operation) := by
    unfold called call
    rw [call_state]
    change prep.pc + BitVec.ofNat 64 (childOffset stage.operation - offset) = _
    rw [prepPC, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_of_le site.beforeChild]
  have effect := child_effect stage.operation (called stage offset s) grants
  have path := prepRun.append branch
  have child := child_replay stage.operation target (path.keeps_code (loaded (.child _)))
    (effect.live.trans prepLive)
  refine ⟨path.append child, ?_, effect⟩
  unfold stageEvents
  rw [List.length_append, List.length_append, Crypto.HMACSHA256.ARM64.decodedEvents_length,
    Crypto.HMACSHA256.ARM64.decodedEvents_length, child_length]
  rfl

end Discv5.Imported.Secp256k1PointAdd.ARM64
