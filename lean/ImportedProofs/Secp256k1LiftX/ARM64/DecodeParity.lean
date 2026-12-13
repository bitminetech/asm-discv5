import ImportedProofs.Secp256k1LiftX.ARM64.CheckPath
import ImportedProofs.Secp256k1LiftX.ARM64.LocalAssign
import ImportedProofs.Secp256k1LiftX.ARM64.Parity

namespace Discv5.Imported.Secp256k1LiftX.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256 (regionSlices_disjoint regionSlice_inside stackRegion_aligned)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_length)
open Crypto.P256.ModPow (encodeMont)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.PointLoad (read_limbs_on)

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

theorem FieldResources.transport_memory {initial before after : State}
    (r : FieldResources initial before) (regs : WorkingRegisters initial after)
    (same : after.mem = before.mem) :
    FieldResources initial after := by
  refine ⟨regs, ?_, ?_, ?_, r.frameImage, r.outputImage, ?_, ?_⟩
  · rw [same]
    exact r.frame
  · rw [same]
    exact r.output
  · rw [same]
    exact r.image
  · rw [LimbSlot.contents, same]
    exact r.modulusWord
  · rw [same]
    exact r.inverseWord

theorem LocallyAssigned.keeps_slot {initial before after : State} {store : LocalStore}
    (write : LocallyAssigned initial before after store) (slot : LimbSlot)
    (away : (store.destination.region initial).Disjoint (slot.region initial)) :
    slot.contents initial after = slot.contents initial before := by
  have fit : 0 + 32 ≤ (slot.region initial).bytes := by cases slot <;> change 0 + 32 ≤ 32 <;> decide
  have same := read_limbs_on (slot.valid write.fields)
    (fun p hit => write.frame p (fun changed => away p ⟨changed, hit⟩)) 0 fit
  simpa only [LimbSlot.contents, BitVec.add_zero] using same

structure ParityReady (initial gate after : State) : Prop where
  fields : FieldResources initial after
  pc : after.pc = initial.pc + (if rootCandidate (originalX initial) % 2 = (originalTag initial).toNat % 2
    then 0x188#64 else 0x168#64)
  live : after.status = .Running
  candidate : (LimbSlot.candidate.contents initial after).value = encodeMont prime (rootCandidate (originalX initial))
  readonly : ∀ p, ¬ (LimbSlot.one.region initial).Contains p → ¬ (LimbSlot.scratch.region initial).Contains p →
    after.mem.cells p = gate.mem.cells p

def preparedParity (gate : State) : State := runDecoded LocalStore.one.setup (afterSquareGate gate)

def decodedParity (gate : State) : State := Call.decodeY.fieldReturned .mul (preparedParity gate)

def parityEvents (gate : State) : List InstructionObservation :=
  decodedEvents Block.checkRoot.ops gate ++ decodedEvents LocalStore.one.setup (afterSquareGate gate) ++
    Call.decodeY.fieldEvents .mul (preparedParity gate) ++
    (decodedEvents readParity (decodedParity gate) ++
      [instructionObservation parityTest (runDecoded readParity (decodedParity gate))])

structure ParityStages (initial gate : State) : Prop where
  stored : LocallyAssigned initial (afterSquareGate gate) (preparedParity gate) .one
  storedCode : ∀ routine, (images initial.pc routine).CodeLoaded (preparedParity gate).mem
  decoded : FieldSiteEffect initial (preparedParity gate) (decodedParity gate) .decodeY .mul
  aligned : (decodedParity gate).spAligned = true
  readable : (decodedParity gate).mem.canRead ((decodedParity gate).sp + 96#64) 8 = true

theorem decode_parity_exact {s before : State} (entry : LiftEntry s) (checked : CheckedBody s before)
    (accepted : matchingSquare before) (loaded : ∀ routine, (images s.pc routine).CodeLoaded before.mem) :
    LinkedExecution (images s.pc) before (parityEvents before) (afterParity (decodedParity before)) ∧
      (parityEvents before).length ≤ 512 ∧ ParityReady s before (afterParity (decodedParity before)) ∧
      ParityStages s before := by
  let positive := afterSquareGate before
  have gate := checked.gate
  have branch : positive.pc = s.pc + 0x138#64 := by
    change (afterSquareGate before).pc = _
    rw [gate.pc, if_pos accepted]
  have work : WorkingRegisters s positive :=
    ⟨gate.stack.trans checked.resources.registers.stack, gate.output.trans checked.resources.registers.output,
      gate.modulus.trans checked.resources.registers.table⟩
  have fields := checked.resources.transport_memory work gate.memory
  let stored := preparedParity before
  have assign : LinkedExecution (images s.pc) positive (decodedEvents LocalStore.one.setup positive) stored ∧
      (decodedEvents LocalStore.one.setup positive).length ≤ 8 ∧ LocallyAssigned s positive stored .one :=
    LocalStore.one.assign_exact fields branch (gate.execution.keeps_code (loaded .lift)) gate.status
  obtain ⟨storePath, storeCost, one⟩ := assign
  have path := gate.execution.append storePath
  have frameValid := fields.frame.toReadable.valid
  have againstY : (LimbSlot.one.region s).Disjoint (LimbSlot.candidate.region s) := fun p hp =>
    regionSlices_disjoint _ 224 32 288 32 frameValid (by decide) (by change _ ≤ 448; decide) p ⟨hp.2, hp.1⟩
  have rootValue : (LimbSlot.candidate.contents s stored).value = encodeMont prime (rootCandidate (originalX s)) := by
    rw [one.keeps_slot .candidate againstY, LimbSlot.contents, gate.memory]
    exact checked.candidate
  have rootReduced : (LimbSlot.candidate.contents s stored).value < prime := by
    rw [rootValue]
    exact Nat.mod_lt _ prime_pos
  have oneValue : (LimbSlot.one.contents s stored).value = 1 := by
    change (LocalStore.one.destination.contents s stored).value = _
    rw [one.value]
    change (⟨1#64, 0#64, 0#64, 0#64⟩ : Crypto.P256.ModAdd.Words).value = 1
    decide +kernel
  have oneReduced : (LimbSlot.one.contents s stored).value < prime := by
    rw [oneValue]
    decide +kernel
  let decoded := decodedParity before
  have conversion : LinkedExecution (images s.pc) stored (Call.decodeY.fieldEvents .mul stored) decoded ∧
      (Call.decodeY.fieldEvents .mul stored).length ≤ 256 ∧ FieldSiteEffect s stored decoded .decodeY .mul :=
    one.fields.execute_site_exact .decodeY .mul rfl one.pc
      (path.keeps_code (loaded .lift)) (path.keeps_code (loaded (.arithmetic .mul))) one.live rootReduced oneReduced
  obtain ⟨decodePath, decodeCost, convert⟩ := conversion
  have converted := path.append decodePath
  have decodePC : decoded.pc = s.pc + 0x15c#64 := convert.pc
  have align : decoded.spAligned = true := by
    have stackAligned : (s.sp - 288#64).toNat % 16 = 0 :=
      stackRegion_aligned s.sp 288 entry.entryGeometry.stackAlignment (by decide)
        (by have := entry.entryGeometry.stackSize; omega)
    change (decoded.sp &&& 15#64 == 0#64) = true
    rw [convert.resource.registers.stack, Crypto.P256.ModPow.ARM64.mask_aligned _ stackAligned]
    rfl
  have scratchAddress : (LimbSlot.scratch.region s).base = decoded.sp + 96#64 := by
    rw [convert.resource.registers.stack]
    change s.sp - 448#64 + 256#64 = s.sp - 288#64 + 96#64
    bv_omega
  have scratch := (convert.resource.readSlot .scratch).first
  rw [scratchAddress] at scratch
  obtain ⟨observed, sense⟩ := parity_path decodePC (converted.keeps_code (loaded .lift))
    convert.live align scratch
  let after := afterParity decoded
  have still := parity_state decoded align scratch
  have decodedRoot : (readLimbs decoded.mem (decoded.sp + 96#64)).value = rootCandidate (originalX s) := by
    have value := convert.number
    change (LimbSlot.scratch.contents s decoded).value =
      multiply (LimbSlot.candidate.contents s stored).value (LimbSlot.one.contents s stored).value at value
    rw [rootValue, oneValue, parity_operand] at value
    rwa [← scratchAddress]
  have suffix := convert.parity.trans (one.parity.trans (gate.parity.trans checked.tag))
  have tagNumber : (decoded.readReg64 .x21).toNat = (originalTag s).toNat := by
    rw [suffix]
    exact BitVec.toNat_setWidth_of_le (by decide)
  have choose : (afterParity decoded).pc =
      s.pc + (if rootCandidate (originalX s) % 2 = (originalTag s).toNat % 2
        then 0x188#64 else 0x168#64) := by
    rw [afterParity, sense]
    by_cases matching : rootCandidate (originalX s) % 2 = (originalTag s).toNat % 2
    · have h := (parity_value decoded).mpr (by rwa [decodedRoot, tagNumber])
      rw [if_pos h, if_pos matching]
    · have h : ¬ ((decoded.mem.read64 (decoded.sp + 96#64)).getLsbD 0 =
          (decoded.readReg64 .x21).getLsbD 0) := by
        intro h
        have eq := (parity_value decoded).mp h
        rw [decodedRoot, tagNumber] at eq
        exact matching eq
      rw [if_neg h, if_neg matching]
  have keep : (LimbSlot.scratch.region s).Disjoint (LimbSlot.candidate.region s) := fun p hp =>
    regionSlices_disjoint _ 224 32 256 32 frameValid (by decide) (by change _ ≤ 448; decide) p ⟨hp.2, hp.1⟩
  refine ⟨converted.append observed, ?_, ⟨?_, choose, still.status.trans convert.live, ?_, ?_⟩,
    ⟨one, fun routine => path.keeps_code (loaded routine), convert, align, scratch⟩⟩
  · simp only [parityEvents, List.length_append, decodedEvents_length, List.length_cons, List.length_nil]
    simp only [decodedEvents_length] at storeCost
    change (Call.decodeY.fieldEvents .mul (preparedParity before)).length ≤ 256 at decodeCost
    have gateCost : Block.checkRoot.ops.length ≤ 16 := by decide +kernel
    have parityCost : readParity.length ≤ 4 := by decide +kernel
    omega
  · exact convert.resource.transport_memory
      ⟨still.stack.trans convert.resource.registers.stack, still.output.trans convert.resource.registers.output,
        still.modulus.trans convert.resource.registers.table⟩ still.memory
  · rw [LimbSlot.contents, still.memory]
    change (LimbSlot.candidate.contents s decoded).value = _
    rw [convert.contents_kept .candidate keep, rootValue]
  · intro p awayOne awayScratch
    rw [still.memory, convert.frame p awayScratch, one.frame p awayOne, gate.memory]

theorem decode_parity {s before : State} (entry : LiftEntry s) (checked : CheckedBody s before)
    (accepted : matchingSquare before) (loaded : ∀ routine, (images s.pc routine).CodeLoaded before.mem) :
    ∃ events after, LinkedExecution (images s.pc) before events after ∧ events.length ≤ 512 ∧ ParityReady s before after := by
  obtain ⟨run, cost, result, _⟩ := decode_parity_exact entry checked accepted loaded
  exact ⟨_, _, run, cost, result⟩

end Discv5.Imported.Secp256k1LiftX.ARM64
