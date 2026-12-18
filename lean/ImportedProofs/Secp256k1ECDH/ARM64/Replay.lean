import ImportedProofs.Secp256k1ECDH.ARM64.Arguments
import ImportedProofs.Secp256k1LiftX.ARM64.FirstReturn
import ImportedProofs.Secp256k1PointMul.ARM64.Replay
import ImportedProofs.Secp256k1PointAffine.ARM64.Replay

namespace Discv5.Imported.Secp256k1ECDH.ARM64

open Crypto.ARM64.Imported
open Crypto.ARM64.Linked
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine checkStraightLine_permitted fragment_replay)

abbrev MulImage := Secp256k1PointMul.ARM64.Image
abbrev AffineImage := Secp256k1PointAffine.ARM64.Image

inductive Image where
  | wrapper
  | lift (image : Secp256k1LiftX.ARM64.Routine)
  | mul (image : MulImage)
  | affine (image : AffineImage)

def liftBase (base : Word) : Word := base + BitVec.ofNat 64 liftOffset
def mulBase (base : Word) : Word := base + BitVec.ofNat 64 mulOffset
def affineBase (base : Word) : Word := base + BitVec.ofNat 64 affineOffset

def images (base : Word) : Image → Arm64.Program
  | .wrapper => program base
  | .lift i => Secp256k1LiftX.ARM64.images (liftBase base) i
  | .mul i => Secp256k1PointMul.ARM64.images (mulBase base) i
  | .affine i => Secp256k1PointAffine.ARM64.images (affineBase base) i

abbrev ImagesLoaded (base : Word) (memory : Arm64.Memory) :=
  ∀ i, (images base i).CodeLoaded memory

private theorem embed {I : Type} {child : I → Arm64.Program} {base : Word}
    (tag : I → Image) (bound : ∀ i, images base (tag i) = child i)
    {s t : Arm64.State} {events : List InstructionObservation}
    (run : LinkedExecution child s events t) : LinkedExecution (images base) s events t := by
  induction run with
  | nil s running => exact .nil s running
  | @step _ _ _ image _ operation live fixed fetched _ continuing =>
    exact .step (routine := tag image) operation live (by rwa [bound]) (by rwa [bound]) continuing

theorem embed_lift {base : Word} {s t : Arm64.State} {events : List InstructionObservation}
    (run : LinkedExecution (Secp256k1LiftX.ARM64.images (liftBase base)) s events t) :
    LinkedExecution (images base) s events t :=
  embed .lift (fun _ => rfl) run

theorem embed_mul {base : Word} {s t : Arm64.State} {events : List InstructionObservation}
    (run : LinkedExecution (Secp256k1PointMul.ARM64.images (mulBase base)) s events t) :
    LinkedExecution (images base) s events t :=
  embed .mul (fun _ => rfl) run

theorem embed_affine {base : Word} {s t : Arm64.State} {events : List InstructionObservation}
    (run : LinkedExecution (Secp256k1PointAffine.ARM64.images (affineBase base)) s events t) :
    LinkedExecution (images base) s events t :=
  embed .affine (fun _ => rfl) run

theorem wrapper_fragment {base : Word} {s : Arm64.State} {offset : Nat} {ops : List Arm64.Instr}
    (checked : checkStraightLine program offset ops = true)
    (pc : s.pc = base + BitVec.ofNat 64 offset) (loaded : (program base).CodeLoaded s.mem)
    (live : (runDecoded ops s).status = .Running) :
    LinkedExecution (images base) s (decodedEvents ops s) (runDecoded ops s) := by
  obtain ⟨events, run⟩ := fragment_replay checked pc loaded live
  rw [← run.decoded_events]
  exact replay_linked (imageAt := images base) (routine := .wrapper) run (checkStraightLine_permitted checked)

set_option maxHeartbeats 4000000 in
theorem wrapper_one {base : Word} {s : Arm64.State} {offset : Nat} {op : Arm64.Instr}
    (pc : s.pc = base + BitVec.ofNat 64 offset) (fits : offset < 2 ^ 64)
    (decoded : Crypto.Poly1305.ARM64.decodeAt program offset = some op)
    (loaded : (program base).CodeLoaded s.mem) (allowed : Operation op)
    (live : s.status = .Running) (next : (execute op s).status = .Running) :
    LinkedExecution (images base) s [instructionObservation op s] (execute op s) := by
  have index : (s.pc - base).toNat = offset := by
    rw [pc, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
  have site : (program base).fetch s.pc = some op := by
    change ((program base).readWordOff (s.pc - base).toNat).bind Arm64.decode = _
    rwa [index]
  have fixed : (images base .wrapper).fetch s.pc = some op := site
  have actual : (images base .wrapper).fetchMem s.mem s.pc = some op :=
    loaded_fetch_of_fetch loaded site
  exact .step (routine := Image.wrapper) allowed live fixed actual (.nil _ next)

def liftBranch : Arm64.Instr := .bl 0x9dc
def mulBranch : Arm64.Instr := .bl 0xb50
def affineBranch : Arm64.Instr := .bl 0x12c4

theorem call_decoding :
    Crypto.Poly1305.ARM64.decodeAt program liftCall = some liftBranch ∧
    Crypto.Poly1305.ARM64.decodeAt program mulCall = some mulBranch ∧ Crypto.Poly1305.ARM64.decodeAt program affineCall = some affineBranch := by
  decide +kernel

theorem lift_branch (base : Word) (s : Arm64.State) (pc : s.pc = base + BitVec.ofNat 64 liftCall) :
    let t := execute liftBranch s
    t.pc = liftBase base ∧ t.readReg64 .lr = base + 0x38#64 ∧ t.mem = s.mem ∧ t.sp = s.sp := by
  simp [execute, liftBranch, liftBase, liftOffset, liftCall, Arm64.execInstWithSvc, pc,
    Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.State.setPC,
    Arm64.RegFile.read, Arm64.RegFile.write, BitVec.add_assoc]

theorem mul_branch (base : Word) (s : Arm64.State) (pc : s.pc = base + BitVec.ofNat 64 mulCall) :
    let t := execute mulBranch s
    t.pc = mulBase base ∧ t.readReg64 .lr = base + 0xa4#64 ∧ t.mem = s.mem ∧ t.sp = s.sp := by
  simp [execute, mulBranch, mulBase, mulOffset, mulCall, Arm64.execInstWithSvc, pc,
    Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.State.setPC,
    Arm64.RegFile.read, Arm64.RegFile.write, BitVec.add_assoc]

theorem affine_branch (base : Word) (s : Arm64.State) (pc : s.pc = base + BitVec.ofNat 64 affineCall) :
    let t := execute affineBranch s
    t.pc = affineBase base ∧ t.readReg64 .lr = base + 0xb0#64 ∧ t.mem = s.mem ∧ t.sp = s.sp := by
  simp [execute, affineBranch, affineBase, affineOffset, affineCall, Arm64.execInstWithSvc, pc,
    Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.State.setPC,
    Arm64.RegFile.read, Arm64.RegFile.write, BitVec.add_assoc]

private theorem pure_rejection : PureOperation reject where
  noAccess := by intro s; rfl
  keepsMemory := by
    intro s
    change (runDecoded [reject] s).mem = _
    rw [take_gate]
    rfl
  projects := by
    intro s
    change CPUProjection (runDecoded [reject] s) = runDecoded [reject] (CPUProjection s)
    rw [take_gate, take_gate, projection_pc, projection_read64]
    cases s
    rfl
  keepsPlatform := by
    intro s
    change GlobalTail (runDecoded [reject] s) = _
    rw [take_gate]
    rfl

theorem rejection_branch {base : Word} {s : Arm64.State}
    (pc : s.pc = base + BitVec.ofNat 64 validityBranch) (loaded : (program base).CodeLoaded s.mem)
    (live : s.status = .Running) :
    LinkedExecution (images base) s [instructionObservation reject s] (execute reject s) := by
  apply wrapper_one pc (by decide) validation_code.2 loaded (.pure pure_rejection) live
  change (runDecoded [reject] s).status = .Running
  rw [take_gate]
  exact live

open Crypto.P256.PointLoad.ARM64 (compareModulus compare_effect)

def checkScalar (s : Arm64.State) : Arm64.State :=
  runDecoded (compareModulus ++ maskCode) s

def checkedScalar (s : Arm64.State) : Arm64.State :=
  execute reject (checkScalar s)

def validationEvents (s : Arm64.State) : List InstructionObservation :=
  decodedEvents (compareModulus ++ maskCode) s ++ [instructionObservation reject (checkScalar s)]

set_option maxHeartbeats 6000000 in
theorem validation_replay {base : Word} {s : Arm64.State}
    (pc : s.pc = base + 0x64#64) (loaded : (program base).CodeLoaded s.mem)
    (live : s.status = .Running) :
    LinkedExecution (images base) s (validationEvents s) (checkedScalar s) := by
  have facts : (checkScalar s).pc = base + BitVec.ofNat 64 validityBranch ∧
      (checkScalar s).mem = s.mem ∧ (checkScalar s).status = .Running := by
    rw [checkScalar, Crypto.Poly1305.ARM64.run_append]
    let t := runDecoded compareModulus s
    have effect := mask_effect t
    have comparison := compare_effect s
    exact ⟨by rw [effect.2.1, show t.pc = _ from comparison.pc, pc]; simp [validityBranch, BitVec.add_assoc],
      effect.2.2.1.trans comparison.memory, effect.2.2.2.2.trans (comparison.status.trans live)⟩
  have initialRun := wrapper_fragment validation_code.1 pc loaded facts.2.2
  have actualLoaded : (program base).CodeLoaded (checkScalar s).mem := by rwa [facts.2.1]
  have gate := rejection_branch facts.1 actualLoaded facts.2.2
  exact initialRun.append gate

end Discv5.Imported.Secp256k1ECDH.ARM64
