import ImportedProofs.Secp256k1Verify.RISCV64.RZeroReject
import ImportedProofs.Secp256k1Verify.RISCV64.RBoundPath
import ImportedProofs.Secp256k1Verify.RISCV64.Constants
import ImportedProofs.Secp256k1Verify.RISCV64.Borrow

namespace Discv5.Imported.Secp256k1Verify.RISCV64

open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.Linked (Replay)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.P256.ModPow.RISCV64 (run read_limbs_of_agreement)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.X25519.Invert.RISCV64 (Op observations)
open Crypto.Kzg.FrFromDigest (digestWords)
open Secp256k1LiftX (liftX)
open Secp256k1LiftX.RISCV64 (stepBound)

set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

def rValue (s : CPU) := (digestWords s.mem (s.reg 12)).value

theorem observations_length (ops : List Op) (s : CPU) : (observations ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons op tail ih => simp only [observations, List.length_cons, ih]

structure RTest (s t u : CPU) : Prop where
  pc : u.pc = s.pc + (if rValue s < order then 0x1d6#64 else 0x70e#64)
  stack : u.reg 2 = s.reg 2 - 944#64
  verdict : u.reg 21 = 0#64
  output : u.reg 20 = s.reg 13
  signature : u.reg 19 = s.reg 12
  hash : u.reg 18 = s.reg 11
  modulus : u.reg 25 = s.pc + 0x1820#64
  memory : u.mem = t.mem
  scalar : (comparisonWords u).value = rValue s

def RGateTrace (s t : CPU) (events : List (List Access)) : Prop :=
  ∃ lift, LiftReturned s t ∧ LiftTrace s t lift ∧ t.reg 10 = 0#64 ∧ LoadedR s t (loadedR t) ∧
    (run rZeroGate (loadedR t)).pc = s.pc + 0x18e#64 ∧
    (run rZeroGate (loadedR t)).reg 25 = s.pc + 0x1820#64 ∧
    events = ((lift ++ rPrefixTrace t) ++ observations rZeroGate (loadedR t)) ++
      observations rBoundGate (run rZeroGate (loadedR t))

theorem CallableEntry.r_gate_trace {s : CPU} (c : CallableEntry s) (curve : CurveConstants s)
    (validKey : liftX (inputTag s) (inputX s) ≠ none) (nonzero : rValue s ≠ 0) :
    ∃ t u events, LiftReturned s t ∧ Replay (images s.pc) s events u ∧
      RTest s t u ∧ RGateTrace s t events ∧ events.length ≤ stepBound + 200 := by
  let h := c.geometry
  obtain ⟨t, firstEvents, first, ret, budget, traced⟩ := h.lift_return c.constants c.lift_fetch
  have key : t.reg 10 = 0#64 := by
    rw [ret.status]
    rcases lifted : liftX (inputTag s) (inputX s) with _ | p
    · exact False.elim (validKey lifted)
    · rfl
  obtain ⟨lead, read⟩ := h.read_r_stage first ret key
  let v := run rZeroGate (loadedR t)
  obtain ⟨gate, tested⟩ := h.check_zero_r (first.append lead) read
  have computed : (comparisonWords (loadedR t)).value = rValue s := by rw [read.scalar, h.r_preserved ret]; rfl
  have vPC : v.pc = s.pc + 0x18e#64 := by rw [tested.pc, computed, if_neg nonzero]
  have vPtr : v.reg 25 = s.pc + 0x1820#64 := (tested.registers 25 (by decide)).trans read.bound
  have vMem : v.mem = t.mem := tested.memory.trans read.memory
  let via := (first.append lead).append gate
  obtain ⟨bound, checked⟩ := h.check_r_bound via vPC vPtr
  let u := run rBoundGate v
  have vWords : comparisonWords v = comparisonWords (loadedR t) := by
    unfold comparisonWords
    rw [tested.registers 14 (by decide), tested.registers 15 (by decide),
      tested.registers 16 (by decide), tested.registers 17 (by decide)]
  have uWords : comparisonWords u = comparisonWords v := by
    unfold comparisonWords
    rw [checked.registers 14 (by decide) (by decide) (by decide) (by decide),
      checked.registers 15 (by decide) (by decide) (by decide) (by decide),
      checked.registers 16 (by decide) (by decide) (by decide) (by decide),
      checked.registers 17 (by decide) (by decide) (by decide) (by decide)]
  have boundWord : (modulusWordsAt v).value = order := by
    let slot := regionSlice (linked s) 0x1820 32
    have fits : 0x1820 + 32 ≤ (linked s).bytes := by change _ ≤ 0x1988; decide
    have stable : ∀ p, slot.Contains p → t.mem.cells p = s.mem.cells p := by
      intro p hit
      apply h.lift_return_outside ret p
      exact fun stk => h.stackImage p ⟨stk, regionSlice_inside _ _ _ h.imageRead.extent fits p hit⟩
    have agrees := read_limbs_of_agreement s.mem t.mem slot (regionSlice_valid _ _ _ h.imageRead.extent fits)
      (by change 32 ≤ 32; decide) stable
    have form : modulusWordsAt v = readLimbs t.mem slot.base := by
      unfold modulusWordsAt readLimbs
      rw [vPtr, vMem]
      rfl
    rw [form, agrees]
    exact curve.orderValue
  have keep (r : Crypto.RISCV64.Reg) (n5 : r ≠ 5#5) (n6 : r ≠ 6#5)
      (n7 : r ≠ 7#5) (n28 : r ≠ 28#5) : u.reg r = (loadedR t).reg r :=
    (checked.registers r n5 n6 n7 n28).trans (tested.registers r n5)
  refine ⟨t, u, _, ret, via.append bound, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, checked.memory.trans vMem, ?_⟩, ⟨firstEvents,ret,traced,key,read,vPC,vPtr,rfl⟩,?_⟩
  · rw [checked.pc, vWords, computed, boundWord]
  · exact (keep 2 (by decide) (by decide) (by decide) (by decide)).trans read.stack
  · exact (keep 21 (by decide) (by decide) (by decide) (by decide)).trans read.result
  · exact (keep 20 (by decide) (by decide) (by decide) (by decide)).trans read.output
  · exact (keep 19 (by decide) (by decide) (by decide) (by decide)).trans read.signature
  · exact (keep 18 (by decide) (by decide) (by decide) (by decide)).trans read.digest
  · exact (checked.registers 25 (by decide) (by decide) (by decide) (by decide)).trans vPtr
  · rw [uWords, vWords, computed]

  · simp only [rPrefixTrace, List.length_append, observations_length]
    have loads : (loadWords 19 0).length ≤ 148 := by decide +kernel
    have gates : rBoundGate.length ≤ 22 := by decide +kernel
    change firstEvents.length + (1+1+(loadWords 19 0).length) + 4 + rBoundGate.length ≤ stepBound + 200
    omega


theorem CallableEntry.r_gate {s : CPU} (c : CallableEntry s) (curve : CurveConstants s)
    (validKey : liftX (inputTag s) (inputX s) ≠ none) (nonzero : rValue s ≠ 0) :
    ∃ t u events, LiftReturned s t ∧ Replay (images s.pc) s events u ∧
      RTest s t u ∧ events.length ≤ stepBound + 200 := by
  obtain ⟨t,u,events,lifted,replay,test,_,bound⟩ := c.r_gate_trace curve validKey nonzero
  exact ⟨t,u,events,lifted,replay,test,bound⟩

theorem CallableEntry.reject_large_r {s : CPU} (c : CallableEntry s) (curve : CurveConstants s)
    (validKey : liftX (inputTag s) (inputX s) ≠ none) (large : order ≤ rValue s) :
    ∃ u out events, Replay (images s.pc) s events out ∧ Finished s u out ∧
      out.mem.read64 (s.reg 13) = 0#64 ∧
      (∀ p, ¬ (stack s).Contains p → ¬ (destination s).Contains p → out.mem.cells p = s.mem.cells p) ∧
      events.length ≤ stepBound + 217 := by
  have nonzero : rValue s ≠ 0 := by have positive := order_positive; omega
  obtain ⟨t,u,lead,lifted,first,test,budget⟩ := c.r_gate curve validKey nonzero
  have atPub : u.pc = s.pc + 0x70e#64 := by rw [test.pc, if_neg (by omega)]
  obtain ⟨tail, done⟩ := c.geometry.publish_and_leave first atPub test.stack test.output
    (fun i => by rw [test.memory]; exact c.geometry.lift_return_saved lifted i)
  refine ⟨u, finished u, lead ++ publishTrace u, first.append tail, done, done.resultWord.trans test.verdict, ?_, ?_⟩
  · intro p noStack noOut
    rw [done.memory p noOut, test.memory]
    exact c.geometry.lift_return_outside lifted p noStack
  · simp only [publishTrace, List.length_append, observations_length]
    change lead.length + (2+15) ≤ stepBound + 217
    omega

end Discv5.Imported.Secp256k1Verify.RISCV64
