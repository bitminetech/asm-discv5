import ImportedProofs.Secp256k1LiftX.ARM64.Arguments
import ImportedProofs.Secp256k1LiftX.ARM64.LeafReplay
import Proofs.P256PointLoad.ARMField

namespace Discv5.Imported.Secp256k1LiftX.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_length)
open Crypto.Poly1305.ARM64 (call_state checkStraightLine_permitted fragment_replay)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (readLimbs writeLimbs)
open Crypto.P256.PointLoad.ARM64 (FieldOp fieldAccess fieldCode field_effect fieldRead fieldRun fieldValue)

def Call.setupState (site : Call) (s : State) : State := runDecoded site.setup s

def Call.enteredState (site : Call) (s : State) : State := execute site.op (site.setupState s)

def Call.headEvents (site : Call) (s : State) : List InstructionObservation :=
  decodedEvents site.setup s ++ [instructionObservation site.op (site.setupState s)]

structure CallEntered (site : Call) (base : Word) (s t : State) : Prop where
  pc : t.pc = childAddress base site.child
  link : t.readReg64 .lr = base + BitVec.ofNat 64 (site.offset + 4)
  x0 : t.readReg64 .x0 = (site.arguments s).1
  x1 : t.readReg64 .x1 = (site.arguments s).2.1
  x2 : t.readReg64 .x2 = (site.arguments s).2.2
  x3 : t.readReg64 .x3 = s.readReg64 .x28
  x19 : t.readReg64 .x19 = s.readReg64 .x19
  x21 : t.readReg64 .x21 = s.readReg64 .x21
  x28 : t.readReg64 .x28 = s.readReg64 .x28
  stack : t.sp = s.sp
  memory : t.mem = s.mem
  live : t.status = s.status

private theorem call_preserves_reg (s : State) (delta : Word) (r : BitVec 5) (saved : r ≠ 30#5) :
    (execute (.bl delta) s).readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  rw [call_state]
  simp [Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.State.setPC,
    Arm64.RegFile.read, Arm64.RegFile.write, saved]

theorem Call.setup_pc (site : Call) (s : State) (base : Word)
    (pc : s.pc = base + BitVec.ofNat 64 (site.offset - 16)) :
    (site.setupState s).pc = base + BitVec.ofNat 64 site.offset := by
  change (runDecoded site.setup s).pc = _
  rw [(site.prepare s).pc, pc, BitVec.add_assoc]
  cases site <;> rfl

theorem Call.entered (site : Call) (s : State) (base : Word)
    (pc : s.pc = base + BitVec.ofNat 64 (site.offset - 16)) :
    CallEntered site base s (site.enteredState s) := by
  have setup : Prepared site s (site.setupState s) := site.prepare s
  have callPC := site.setup_pc s base pc
  have jump := site.jump base (site.setupState s) callPC
  have ret : (site.enteredState s).readReg64 .lr = base + BitVec.ofNat 64 (site.offset + 4) := by
    rw [show (site.enteredState s).readReg64 .lr = _ from jump.link, callPC, BitVec.ofNat_add, BitVec.add_assoc]
  have preserved (r : BitVec 5) (saved : r ≠ 30#5) :
      (site.enteredState s).readReg64 (.gpr r) = (site.setupState s).readReg64 (.gpr r) :=
    call_preserves_reg (site.setupState s) _ r saved
  exact ⟨jump.pc, ret, (preserved 0 (by decide)).trans setup.destination,
    (preserved 1 (by decide)).trans setup.left, (preserved 2 (by decide)).trans setup.right,
    (preserved 3 (by decide)).trans setup.modulus, (preserved 19 (by decide)).trans setup.outputReg,
    (preserved 21 (by decide)).trans setup.tagReg, (preserved 28 (by decide)).trans setup.modulusReg,
    jump.stack.trans setup.stack, jump.memory.trans setup.memory, jump.live.trans setup.status⟩

theorem Call.head_path (site : Call) {base : Word} {s : State}
    (pc : s.pc = base + BitVec.ofNat 64 (site.offset - 16))
    (loaded : (image base).CodeLoaded s.mem) (live : s.status = .Running) :
    LinkedExecution (images base) s (site.headEvents s) (site.enteredState s) := by
  have prep : Prepared site s (site.setupState s) := site.prepare s
  have now := prep.status.trans live
  obtain ⟨_, replay⟩ := fragment_replay site.setup_code pc loaded now
  have args := replay_linked (imageAt := images base) (routine := .lift) replay
    (checkStraightLine_permitted site.setup_code)
  rw [replay.decoded_events] at args
  have jump := site.linked (site.setup_pc s base pc) (args.keeps_code loaded) now
  exact args.append jump

def fieldChild : FieldOp → Child
  | .mul => .mul
  | .add => .add
  | .sub => .sub

private theorem leaf_path {base : Word} {s : State} (op : FieldOp)
    (pc : s.pc = childAddress base (fieldChild op))
    (loaded : (images base (.arithmetic (fieldChild op))).CodeLoaded s.mem)
    (live : (fieldRun op s).status = .Running) :
    LinkedExecution (images base) s (decodedEvents (fieldCode op) s) (fieldRun op s) := by
  cases op
  · exact multiply_replay pc loaded live
  · exact addition_replay pc loaded live
  · exact subtraction_replay pc loaded live

theorem Call.head_length (site : Call) (s : State) : (site.headEvents s).length = 5 := by
  simp only [Call.headEvents, List.length_append, decodedEvents_length, List.length_cons, List.length_nil]
  cases site <;> decide +kernel

theorem Call.field_length (site : Call) (op : FieldOp) (s : State) :
    (site.headEvents s ++ decodedEvents (fieldCode op) (site.enteredState s)).length ≤ 256 := by
  simp only [List.length_append, Call.head_length, decodedEvents_length]
  cases op <;> decide +kernel

structure FieldResult (site : Call) (op : FieldOp) (base : Word) (s t : State) (newValue : Words) : Prop where
  pc : t.pc = base + BitVec.ofNat 64 (site.offset + 4)
  value : newValue.value = fieldValue op (readLimbs s.mem (s.readReg64 .x28)).value
    (readLimbs s.mem (site.arguments s).2.1).value (readLimbs s.mem (site.arguments s).2.2).value
  memory : t.mem = writeLimbs s.mem (site.arguments s).1 newValue
  output : t.readReg64 .x19 = s.readReg64 .x19
  tag : t.readReg64 .x21 = s.readReg64 .x21
  modulus : t.readReg64 .x28 = s.readReg64 .x28
  stack : t.sp = s.sp
  live : t.status = .Running

theorem Call.field_stage (site : Call) (op : FieldOp) (kind : site.child = fieldChild op)
    {base : Word} {s : State} (pc : s.pc = base + BitVec.ofNat 64 (site.offset - 16))
    (loaded : (image base).CodeLoaded s.mem)
    (childLoaded : (images base (.arithmetic site.child)).CodeLoaded s.mem)
    (live : s.status = .Running) (access : fieldAccess op (site.enteredState s))
    (lhs : (readLimbs s.mem (site.arguments s).2.1).value < (readLimbs s.mem (s.readReg64 .x28)).value)
    (rhs : (readLimbs s.mem (site.arguments s).2.2).value < (readLimbs s.mem (s.readReg64 .x28)).value) :
    ∃ value, let entry := site.enteredState s
      LinkedExecution (images base) s (site.headEvents s ++ decodedEvents (fieldCode op) entry) (fieldRun op entry) ∧
        FieldResult site op base s (fieldRun op entry) value := by
  let entry := site.enteredState s
  have head := site.head_path pc loaded live
  have entered : CallEntered site base s entry := site.entered s base pc
  have left : (fieldRead entry .x1).value < (fieldRead entry .x3).value := by
    simpa only [fieldRead, entered.memory, entered.x1, entered.x3] using lhs
  have right : (fieldRead entry .x2).value < (fieldRead entry .x3).value := by
    simpa only [fieldRead, entered.memory, entered.x2, entered.x3] using rhs
  obtain ⟨value, effect⟩ := field_effect op entry access left right
  have childLive := effect.live.trans (entered.live.trans live)
  have image := head.keeps_code childLoaded
  have childPC : entry.pc = childAddress base (fieldChild op) := entered.pc.trans (congrArg (childAddress base) kind)
  rw [kind] at image
  have path := leaf_path op childPC image childLive
  refine ⟨value, head.append path, ⟨effect.pc.trans entered.link, ?_, ?_, ?_, ?_, ?_,
    effect.stack.trans entered.stack, childLive⟩⟩
  · simpa only [fieldRead, entered.memory, entered.x1, entered.x2, entered.x3] using effect.value
  · simpa only [entered.memory, entered.x0] using effect.memory
  · exact (effect.nonvolatile.regs 19 (by decide)).trans entered.x19
  · exact (effect.nonvolatile.regs 21 (by decide)).trans entered.x21
  · exact (effect.nonvolatile.regs 28 (by decide)).trans entered.x28

end Discv5.Imported.Secp256k1LiftX.ARM64
