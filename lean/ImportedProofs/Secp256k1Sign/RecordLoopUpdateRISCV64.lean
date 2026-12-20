import ImportedProofs.Secp256k1Sign.RecordUpdate
import ImportedProofs.Secp256k1Sign.RecordRoundRISCV64

namespace Discv5.RecordBuild.RISCV64
open Discv5.Baseline (Address)
set_option maxRecDepth 42000
set_option maxHeartbeats 3000000

variable {state work base : Address} {l : LinkLayout} {x : Input} {sk : Vector UInt8 32}
  {i : Nat} {e : EntrySet.Entry} {part : Part} {history : List RoundEvents}

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory)
open Discv5.Copy.RISCV64 (Placement)
variable {layout : TranslatedMemory} {p : Placement}
    {initial s t : CPU} {entered m u : RegisterMachine} {events : RoundEvents}
    {policy : Policy layout p} {tick : Nat}

theorem FieldRun.local_write {peers peer mid v trace}
    (run : FieldRun layout p l initial entered state work x sk i e part s m
      peers peer policy tick mid u v trace t) : LocalWrite work false s.mem t.mem := by
  have fit := (run.pos.iteration.part part).2.1
  rw [run.memory]
  exact RecordBuild.local_write _ _ _ _ _ (by omega)

theorem Round.local_write (run : Round layout p l initial entered state work x sk i e policy tick s m events t u)
    (os : LoopPlatform layout p l state work initial entered) : LocalWrite work false s.mem t.mem := by
  cases run with
  | pair start test check loc first second step =>
    have inside := (List.getElem?_eq_some_iff.mp first.pos.iteration.present).choose
    have small : x.entries.length ≤ 16 := start.table.valid.1
    obtain ⟨_,stable,idx,_⟩ := gate_effect start.ready.caller start.atPC start.table start.stateReg
      start.index (by omega) (os.word _ start.ready.perms)
    have loader := start.ready.caller
    have next : CallerCode l (execute gate s) := by
      apply loader.retained
      · intro q;rw [stable.memory]
      · intro q _;rw [stable.memory]
    have kept := (locate_effect next test (stable.stateReg.trans start.stateReg)
      (idx.trans start.index) (by omega)).2.1
    have stay := (advance_effect second.next.ready.caller
      (by rw [second.next.atPC,resume,BitVec.add_assoc];rfl) second.next.index).2.1
    have fields := first.local_write.trans second.local_write
    rw [kept.memory,stable.memory] at fields
    rw [stay.memory]
    exact fields

theorem Rounds.local_write (run : Rounds layout p l initial entered state work x sk policy tick s m i history t u)
    (os : LoopPlatform layout p l state work initial entered) : LocalWrite work false s.mem t.mem := by
  induction run with
  | zero => exact Update.refl _ _
  | succ prev it one ih => exact ih.trans (one.local_write os)

end Discv5.RecordBuild.RISCV64
