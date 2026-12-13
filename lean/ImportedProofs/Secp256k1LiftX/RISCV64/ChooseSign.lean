import ImportedProofs.Secp256k1LiftX.RISCV64.ChooseParity

namespace Discv5.Imported.Secp256k1LiftX.RISCV64

open Crypto.RISCV64 (CPU Access)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside regionSlices_disjoint disjoint_subsets)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModPow (encodeMont)
open Crypto.X25519.Invert.RISCV64 (observations)

def selectedY (s : CPU) : Nat :=
  let y := encodeMont prime (rootCandidate (coordinateInput s).value)
  if parityMatches s then y else (prime - y) % prime

structure PublishReady (s t : CPU) (events : List (List Access)) : Prop where
  state : WorkingState s t events
  pc : t.pc = s.pc + BitVec.ofNat 64 WriteSite.result.offset
  x : (FieldSlot.x.contents s t).value = encodeMont prime (coordinateInput s).value
  y : ((FieldSlot.work 272).contents s t).value = selectedY s

def negativeTrace (events : List (List Access)) (b : CPU) : List (List Access) :=
  (parityTrace events b ++ observations WriteSite.zero.code (parityDecision b)) ++
    FieldSite.negate.call.fieldEvents FieldSite.negate.op (OperandSetup.zero.after (parityDecision b))

inductive SignTrace (s b : CPU) (events : List (List Access)) : List (List Access) → Prop where
  | matched (branch : parityMatches s) : SignTrace s b events (parityTrace events b)
  | negate (branch : ¬parityMatches s)
      (site : FieldPointers s (OperandSetup.zero.after (parityDecision b)) .negate) :
      SignTrace s b events (negativeTrace events b)

theorem SignTrace.shape {s b : CPU} {events trace : List (List Access)}
    (sign : SignTrace s b events trace) : trace = parityTrace events b ∨ trace = negativeTrace events b := by
  cases sign
  · exact .inl rfl
  · exact .inr rfl

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4200000 in
theorem select_sign {s b : CPU} {events : List (List Access)} (p : ParityReady s b events)
    (c : EntryResources s) (k : Constants s) :
    ∃ t trace, PublishReady s t trace ∧ SignTrace s b events trace := by
  let q := parityDecision b
  by_cases same : parityMatches s
  · refine ⟨q, parityTrace events b, ⟨p.state, ?_, p.x, ?_⟩, .matched same⟩
    · rw [show q.pc = _ from p.pc, if_pos same]; rfl
    · rw [selectedY, if_pos same]; exact p.y
  · have loc : q.pc = s.pc + BitVec.ofNat 64 WriteSite.zero.offset := by
      rw [show q.pc = _ from p.pc, if_neg same]; rfl
    have stored := p.state.set_operand c .zero loc
    let z := OperandSetup.zero.after q
    have loc2 : z.pc = s.pc + BitVec.ofNat 64 CallSite.negate.startOffset := by
      rw [show z.pc = _ from stored.pc, show q.pc = _ from loc, BitVec.add_assoc]; rfl
    have frame := c.stackRead.extent
    have y : ((FieldSlot.work 272).contents s z).value =
        encodeMont prime (rootCandidate (coordinateInput s).value) := by
      have keep := stored.keeps_slot (.work 272) (regionSlice_valid _ _ _ frame (by change 304 ≤ 512; decide))
        (fun addr h => regionSlices_disjoint _ 272 32 368 32 frame (by decide) (by change 400 ≤ 512; decide) addr
          ⟨h.2, h.1⟩)
      exact (congrArg Words.value keep).trans p.y
    have zero : ((FieldSlot.work 368).contents s z).value = 0 :=
      (congrArg Words.value stored.value).trans (by decide +kernel)
    have sub := stored.state.run_field c .negate loc2 k.modulus k.inverse
      (show ((FieldSlot.work 368).contents s z).value < prime from zero ▸ prime_pos)
      (show ((FieldSlot.work 272).contents s z).value < prime from y ▸ Nat.mod_lt _ prime_pos)
    refine ⟨_, _, ⟨stored.state.after_field c sub, sub.pc, ?_, ?_⟩, .negate same ⟨loc2, stored.state.stack, stored.state.output, stored.state.pool⟩⟩
    · have valid : (FieldSlot.x.region s).Valid := by
        have eq : FieldSlot.x.region s = Crypto.HMACSHA256.regionSlice (outputAt s) 0 32 := by
          simp [FieldSlot.region, Crypto.HMACSHA256.regionSlice, outputAt]
        rw [eq]
        exact regionSlice_valid _ _ _ c.outputRead.extent (by change 32 ≤ 96; decide)
      have apart (n : Nat) (fit : n + 32 ≤ (stackAt s).bytes) :
          (Crypto.HMACSHA256.regionSlice (stackAt s) n 32).Disjoint (FieldSlot.x.region s) :=
        disjoint_subsets c.stackOutput (regionSlice_inside _ _ _ frame fit) c.x_inside
      have fromSub := sub.keeps_slot .x valid (apart 176 (by change 208 ≤ 512; decide))
        (apart 272 (by change 304 ≤ 512; decide))
      have fromStore := stored.keeps_slot .x valid (apart 368 (by change 400 ≤ 512; decide))
      exact (congrArg Words.value fromSub).trans ((congrArg Words.value fromStore).trans p.x)
    · have value := sub.value
      change ((FieldSlot.work 272).contents s (FieldSite.negate.fieldAfter z)).value =
        (((FieldSlot.work 368).contents s z).value + prime -
          ((FieldSlot.work 272).contents s z).value) % prime at value
      rw [selectedY, if_neg same, value, zero, y, Nat.zero_add]

end Discv5.Imported.Secp256k1LiftX.RISCV64
