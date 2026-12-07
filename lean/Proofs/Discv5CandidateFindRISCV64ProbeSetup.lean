import Proofs.Discv5CandidateFindRISCV64Call

namespace Discv5.CandidateFind.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement advanceData)
open Discv5.Reference.CandidateFind hiding slotAddress

local notation "candidateAddress" => Discv5.Reference.CandidateFind.slotAddress

set_option maxHeartbeats 1000000

macro "resolve_reg" m:ident "[" register:term "," h:ident "]" : tactic => `(tactic|
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read $m:term $register:term _ $h:term])

theorem scale_product (i : Nat) (bound : i < capacity) :
    mult_to_bits_half lowProduct.signed_rs1 lowProduct.signed_rs2 (BitVec.ofNat 64 i) 112#64 lowProduct.result_part =
      BitVec.ofNat 64 (i * 112) := by
  have finite : ∀ j : Fin 16,
      mult_to_bits_half lowProduct.signed_rs1 lowProduct.signed_rs2 (BitVec.ofNat 64 j.val)
        112#64 lowProduct.result_part = BitVec.ofNat 64 (j.val * 112) := by decide +kernel
  exact finite ⟨i, bound⟩

structure Arguments (p : Placement) (initial : Machine) (base : Address) (i : Nat) (s : Machine) : Prop where
  state : LoopState p initial base 26 i s
  leftReg : s.regs.get? .x10 = some (candidateAddress (lookup initial) i)
  rightReg : s.regs.get? .x11 = some (needle initial)
  lengthReg : s.regs.get? .x12 = some 32#64
  addressReg : s.regs.get? .x20 = some (candidateAddress (lookup initial) i)

def probeSetupTrace (base : Address) : List Event :=
  [callerEvent base 19, callerEvent base 20, callerEvent base 21, callerEvent base 22,
    callerEvent base 23, callerEvent base 24, callerEvent base 25]

theorem prepare_probe {p : Placement} {initial s : Machine} {base : Address} {i : Nat}
    (entry : Entry p initial base) (start : LoopState p initial base 19 i s) (bounded : i < capacity) :
    ∃ t, Replay base (link initial) s (probeSetupTrace base) t ∧ Arguments p initial base i t := by
  let a := advanceData s (sitePC base 20) .x17 112#64
  have p19 : Replay base (link initial) s [callerEvent base 19] a ∧ Cursor p initial base 20 a :=
    start.cursor.written entry .x17 112#64 rfl (by decide) (by decide) rfl 0 rfl rfl
  have indexA : a.regs.get? .x19 = some (BitVec.ofNat 64 i) := written_read _ _ (by decide) (by decide) (by decide) start.indexReg
  have tableA : a.regs.get? .x9 = some (lookup initial) := written_read _ _ (by decide) (by decide) (by decide) start.tableReg
  have queryA : a.regs.get? .x18 = some (needle initial) := written_read _ _ (by decide) (by decide) (by decide) start.queryReg
  let scaled := BitVec.ofNat 64 (i * 112)
  let b := advanceData a (sitePC base 21) .x20 scaled
  have p20 : Replay base (link initial) a [callerEvent base 20] b ∧ Cursor p initial base 21 b :=
    p19.2.written entry .x20 scaled rfl (by decide) (by decide) rfl 0 rfl (by
      let ready := put a .nextPC (sitePC base 21)
      have source := prepared_read (sitePC base 21) (by decide : Register.x19 ≠ .nextPC) indexA
      have constant : ready.regs.get? .x17 = some 112#64 :=
        prepared_read _ (by decide) (written_value (r := .x17) _ _ (by decide))
      have l : (rX_bits (.Regidx 19#5)).run ready = .ok (BitVec.ofNat 64 i) ready := by
        resolve_reg ready [.x19, source]
      have r : (rX_bits (.Regidx 17#5)).run ready = .ok 112#64 ready := by
        resolve_reg ready [.x17, constant]
      change (execute_MUL (.Regidx 17#5) (.Regidx 19#5) (.Regidx 20#5) lowProduct).run ready = _
      simp only [execute_MUL, run_bind, l, r, run_pure]
      erw [scale_product i bounded]
      rfl)
  have tableB : b.regs.get? .x9 = some (lookup initial) := written_read _ _ (by decide) (by decide) (by decide) tableA
  let c := advanceData b (sitePC base 22) .x20 (scaled + lookup initial)
  have p21 : Replay base (link initial) b [callerEvent base 21] c ∧ Cursor p initial base 22 c :=
    p20.2.written entry .x20 (scaled + lookup initial) rfl (by decide) (by decide) rfl 0 rfl (by
      let ready := put b .nextPC (sitePC base 22)
      have x20 : ready.regs.get? .x20 = some scaled :=
        prepared_read _ (by decide) (written_value (r := .x20) _ _ (by decide))
      have x9 : ready.regs.get? .x9 = some (lookup initial) := prepared_read _ (by decide) tableB
      have l : (rX_bits (.Regidx 20#5)).run ready = .ok scaled ready := by resolve_reg ready [.x20, x20]
      have r : (rX_bits (.Regidx 9#5)).run ready = .ok (lookup initial) ready := by resolve_reg ready [.x9, x9]
      change (execute_RTYPE (.Regidx 9#5) (.Regidx 20#5) (.Regidx 20#5) .ADD).run ready = _
      simp only [execute_RTYPE, run_bind, run_pure, l, r]
      rfl)
  let address := candidateAddress (lookup initial) i
  have addressCalc : scaled + lookup initial + 56#64 = address := by
    change BitVec.ofNat 64 (i * 112) + lookup initial + 56#64 = _
    rw [BitVec.add_comm (BitVec.ofNat 64 (i * 112)), BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 (i * 112)) 56#64]
    unfold address Discv5.Reference.CandidateFind.slotAddress arrayOffset slotSize
    rw [BitVec.ofNat_add]
  let d := advanceData c (sitePC base 23) .x20 address
  have p22 : Replay base (link initial) c [callerEvent base 22] d ∧ Cursor p initial base 23 d :=
    p21.2.written entry .x20 address rfl (by decide) (by decide) rfl 0 rfl (by
      let ready := put c .nextPC (sitePC base 23)
      have x20 : ready.regs.get? .x20 = some (scaled + lookup initial) :=
        prepared_read _ (by decide) (written_value (r := .x20) _ _ (by decide))
      have rd : (rX_bits (.Regidx 20#5)).run ready = .ok (scaled + lookup initial) ready := by
        resolve_reg ready [.x20, x20]
      change (executeScalar (.ITYPE (56, .Regidx 20, .Regidx 20, .ADDI))).run ready = _
      exact add_immediate 56 (.Regidx 20) (.Regidx 20) _ rd (by
        change (wX_bits (.Regidx 20) (scaled + lookup initial + 56#64)).run ready = _
        rw [addressCalc]
        rfl))
  let e := advanceData d (sitePC base 24) .x10 address
  have p23 : Replay base (link initial) d [callerEvent base 23] e ∧ Cursor p initial base 24 e :=
    p22.2.written entry .x10 address rfl (by decide) (by decide) rfl 0 rfl (by
      let ready := put d .nextPC (sitePC base 24)
      have x20 : ready.regs.get? .x20 = some address := prepared_read _ (by decide) (written_value (r := .x20) _ _ (by decide))
      have rd : (rX_bits (.Regidx 20#5)).run ready = .ok address ready := by resolve_reg ready [.x20, x20]
      change (execute_RTYPE (.Regidx 20#5) (.Regidx 0#5) (.Regidx 10#5) .ADD).run ready = _
      simp only [execute_RTYPE, run_bind, run_pure, rd,
        show (rX_bits (.Regidx 0#5)).run ready = .ok 0#64 ready from rfl, BitVec.zero_add]
      rfl)
  have queryE : e.regs.get? .x18 = some (needle initial) := by
    unfold e d c b advanceData
    simp (config := {decide := true}) only [read_put_other, queryA]
  let f := advanceData e (sitePC base 25) .x11 (needle initial)
  have p24 : Replay base (link initial) e [callerEvent base 24] f ∧ Cursor p initial base 25 f :=
    p23.2.written entry .x11 (needle initial) rfl (by decide) (by decide) rfl 0 rfl (by
      let ready := put e .nextPC (sitePC base 25)
      have x18 : ready.regs.get? .x18 = some (needle initial) := prepared_read _ (by decide) queryE
      have rd : (rX_bits (.Regidx 18#5)).run ready = .ok (needle initial) ready := by resolve_reg ready [.x18, x18]
      change (execute_RTYPE (.Regidx 18#5) (.Regidx 0#5) (.Regidx 11#5) .ADD).run ready = _
      simp only [execute_RTYPE, run_bind, run_pure, rd,
        show (rX_bits (.Regidx 0#5)).run ready = .ok 0#64 ready from rfl, BitVec.zero_add]
      rfl)
  let t := advanceData f (sitePC base 26) .x12 32#64
  have p25 : Replay base (link initial) f [callerEvent base 25] t ∧ Cursor p initial base 26 t :=
    p24.2.written entry .x12 32#64 rfl (by decide) (by decide) rfl 0 rfl rfl
  refine ⟨t, p19.1.append (p20.1.append (p21.1.append (p22.1.append (p23.1.append (p24.1.append p25.1))))),
    ⟨p25.2, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · unfold t f e d c b advanceData
    simp (config := {decide := true}) only [read_put_other, tableA]
  · unfold t f advanceData
    simp (config := {decide := true}) only [read_put_other, queryE]
  · unfold t f e d c b advanceData
    simp (config := {decide := true}) only [read_put_other, indexA]
  · unfold t f e advanceData
    simp (config := {decide := true}) only [read_put_other, read_put]
    try rfl
  · unfold t f advanceData
    simp (config := {decide := true}) only [read_put_other, read_put]
    try rfl
  · exact written_value _ _ (by decide)
  · unfold t f e d advanceData
    simp (config := {decide := true}) only [read_put_other, read_put]
    try rfl

end Discv5.CandidateFind.RISCV64
