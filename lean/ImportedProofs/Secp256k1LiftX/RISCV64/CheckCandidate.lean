import ImportedProofs.Secp256k1LiftX.RISCV64.RootCandidate
import ImportedProofs.Secp256k1LiftX.RISCV64.SquareGrants
import Proofs.P256PointLoad.WordMemory

namespace Discv5.Imported.Secp256k1LiftX.RISCV64

open Crypto.RISCV64 (CPU Access)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint disjoint_subsets)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.P256.ModPow (encodeMont)
open Crypto.P256.ModPow.RISCV64 (run)
open Crypto.P256.PointLoad.RISCV64 (slotWords)
open Crypto.X25519.Invert.RISCV64 (observations)

def writtenSquare (s : CPU) : CPU := FieldSite.squareY.fieldAfter s
def passedGate (s : CPU) : CPU := run squareCode (writtenSquare s)
def validRoot (s : CPU) : Prop := (rootCandidate (coordinateInput s).value) ^ 2 % prime = rhs (coordinateInput s).value

instance (s : CPU) : Decidable (validRoot s) := inferInstanceAs (Decidable (_ = _))

noncomputable def squareTrace {s : CPU} (resources : PowerResources s (computedRadicand s)) (t : CPU) :
    List (List Access) :=
  (candidateTrace s resources ++ FieldSite.squareY.call.fieldEvents FieldSite.squareY.op t) ++
    observations squareCode (writtenSquare t)

structure CandidateChecked (s : CPU) (resources : PowerResources s (computedRadicand s)) (candidate : CPU) : Prop where
  state : WorkingState s (passedGate candidate) (squareTrace resources candidate)
  pc : (passedGate candidate).pc = s.pc + if validRoot s then 0x236#64 else 0x2a8#64
  rejectedStatus : (passedGate candidate).reg 10 = 5#64
  parity : (passedGate candidate).reg 19 = (tagInput s).zeroExtend 64
  x : (FieldSlot.x.contents s (passedGate candidate)).value = encodeMont prime (coordinateInput s).value
  y : ((FieldSlot.work 272).contents s (passedGate candidate)).value =
    encodeMont prime (rootCandidate (coordinateInput s).value)

  gatePC : (writtenSquare candidate).pc = s.pc + BitVec.ofNat 64 0x208
  gateSP : (writtenSquare candidate).reg 2 = s.reg 2 - 304#64

attribute [local irreducible] computedRadicand FieldSite.fieldAfter

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem check_candidate {s t : CPU} {resources : PowerResources s (computedRadicand s)}
    (root : CandidateReady s resources t) (c : EntryResources s) (constants : Constants s) :
    CandidateChecked s resources t := by
  let u := writtenSquare t
  let v := passedGate t
  let x := (coordinateInput s).value
  let y := rootCandidate x
  have bound : ((FieldSlot.work 272).contents s t).value < prime := by rw [root.candidate]; exact Nat.mod_lt _ prime_pos
  have sq := root.state.run_field c .squareY root.pc constants.modulus constants.inverse bound bound
  have w := root.state.after_field c sq
  have location : u.pc = s.pc + BitVec.ofNat 64 0x208 := sq.pc
  have grants := square_grants u (fun off align fits => by
    rw [show u.reg 2 = s.reg 2 - 304#64 from w.stack, ← stackAddress]
    exact w.replay.keeps_access _ (c.stackRead.window _ (by omega) (by change _ ≤ 512; omega)))
  have gate := (c.ready.after w.replay).replay (square_code_checked s.pc) location grants
  obtain ⟨pc, mem, status, sp, out, pool, tag⟩ := square_gate u
  have state : WorkingState s v (squareTrace resources t) := by
    refine ⟨w.replay.append gate, sp.trans w.stack, out.trans w.output, pool.trans w.pool, ?_, ?_, ?_⟩
    · intro p stack output
      rw [show v.mem = u.mem from mem]
      exact w.cells p stack output
    · intro _ p stack output
      rw [show v.mem = u.mem from mem]
      exact w.beforePublication rfl p stack output
    · intro p save
      rw [show v.mem = u.mem from mem]
      exact w.saved p save
  have keepStack (n : Nat) (safe : 208 ≤ n) (apart : n + 32 ≤ 304) :
      (FieldSlot.work n).contents s u = (FieldSlot.work n).contents s t := by
    apply sq.keeps_slot
    · exact regionSlice_valid _ _ _ c.stackRead.extent (by change _ ≤ 512; omega)
    · exact regionSlices_disjoint _ 176 32 n 32 c.stackRead.extent safe (by change _ ≤ 512; omega)
    · intro p hit
      exact regionSlices_disjoint _ n 32 304 32 c.stackRead.extent apart (by change 336 ≤ 512; decide) p
        ⟨hit.2, hit.1⟩
  have sqValue : ((FieldSlot.work 304).contents s u).value = multiply (encodeMont prime y) (encodeMont prime y) := by
    have raw := sq.value
    change ((FieldSlot.work 304).contents s u).value = multiply
      ((FieldSlot.work 272).contents s t).value ((FieldSlot.work 272).contents s t).value at raw
    rw [raw, root.candidate]
  have radicand : ((FieldSlot.work 240).contents s u).value = encodeMont prime (rhs x) := by
    rw [keepStack 240 (by decide) (by decide), root.radicand]
  have squares : slotWords u 96 = (FieldSlot.work 304).contents s u := by
    change readLimbs u.mem (u.reg 2 + 96#64) = readLimbs u.mem ((stackAt s).base + 304#64)
    rw [show u.reg 2 = s.reg 2 - 304#64 from w.stack]
    exact congrArg (readLimbs u.mem) (stackAddress s 96).symm
  have rhsWords : slotWords u 32 = (FieldSlot.work 240).contents s u := by
    change readLimbs u.mem (u.reg 2 + 32#64) = readLimbs u.mem ((stackAt s).base + 240#64)
    rw [show u.reg 2 = s.reg 2 - 304#64 from w.stack]
    exact congrArg (readLimbs u.mem) (stackAddress s 32).symm
  have passing : slotWords u 96 = slotWords u 32 ↔ validRoot s := by
    rw [squares, rhsWords]
    constructor
    · intro same
      have value := congrArg Words.value same
      rw [sqValue, radicand, square_check] at value
      exact value
    · intro valid
      apply Crypto.P256.PointLoad.words_value_injective
      rw [sqValue, radicand, square_check]
      exact valid
  refine ⟨state, ?_, status, tag.trans (sq.parity.trans root.parity), ?_, ?_, location, w.stack⟩
  · change (run squareCode u).pc = _
    rw [pc, show u.pc = _ from location]
    by_cases yes : validRoot s
    · rw [if_pos yes, if_pos (passing.mpr yes), BitVec.add_assoc]
      rfl
    · rw [if_neg yes, if_neg (fun h => yes (passing.mp h)), BitVec.add_assoc]
      rfl
  · have same : FieldSlot.x.contents s u = FieldSlot.x.contents s t := by
      apply sq.keeps_slot
      · have xRegion : FieldSlot.x.region s = regionSlice (outputAt s) 0 32 := by simp [FieldSlot.region, regionSlice, outputAt]
        rw [xRegion]
        exact regionSlice_valid _ _ _ c.outputRead.extent (by change 32 ≤ 96; decide)
      · exact disjoint_subsets c.stackOutput
          (regionSlice_inside _ _ _ c.stackRead.extent (by change 208 ≤ 512; decide)) c.x_inside
      · exact disjoint_subsets c.stackOutput
          (regionSlice_inside _ 304 32 c.stackRead.extent (by change 336 ≤ 512; decide)) c.x_inside
    change (readLimbs v.mem (FieldSlot.x.region s).base).value = _
    rw [show v.mem = u.mem from mem]
    exact (congrArg Words.value same).trans root.x
  · change (readLimbs v.mem (FieldSlot.region s (.work 272)).base).value = _
    rw [show v.mem = u.mem from mem]
    exact (congrArg Words.value (keepStack 272 (by decide) (by decide))).trans root.candidate

end Discv5.Imported.Secp256k1LiftX.RISCV64
