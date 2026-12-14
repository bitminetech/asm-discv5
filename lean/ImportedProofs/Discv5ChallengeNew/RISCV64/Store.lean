import ImportedProofs.Discv5ChallengeNew.RISCV64.Copy
import Equal.Discv5StoreBERISCV64
import Proofs.Discv5ByteEqualRISCV64Fetch

namespace Discv5.ChallengeNew.RISCV64

open LeanRV64D LeanRV64D.Functions Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.StoreBE.RISCV64
  (Placement Entry Call Access output pointer inputValue count link outputBacking virtualMemory)
open Discv5.StoreBE (ethlibEncode)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState projectedMemory projected_read
  projectedCPU projected_reg Populated present_of_view put_populated)
open Discv5.RISCV64.LinuxRAM (RAMFrame put)

structure StoreGrant (layout : TranslatedMemory) (p : Placement) (base : Addr) (m : RegisterMachine) : Prop where
  entry : Entry p base m
  mapped : ∀ a, p.physical a = layout.backing a
  outputSeen : ∀ i < (output m).size, layout.observed (pointer m + BitVec.ofNat 64 i)
  exclusive : ∀ i < (output m).size, ∀ q, layout.observed q →
    layout.backing q = layout.backing (pointer m + BitVec.ofNat 64 i) → q = pointer m + BitVec.ofNat 64 i

theorem store_arguments {layout : TranslatedMemory} {m : RegisterMachine} {s : CPU}
    (view : VirtualState layout m s) :
    pointer m = s.reg 10 ∧ inputValue m = s.reg 11 ∧
    (output m).size = (s.reg 12).toNat ∧ link m = s.reg 1 := by
  have dst : m.regs.get? .x10 = some (s.reg 10) := by
    simpa only [Option.map_id] using (show (m.regs.get? .x10).map id = _ from view.regs.gprs 10)
  have val : m.regs.get? .x11 = some (s.reg 11) := by
    simpa only [Option.map_id] using (show (m.regs.get? .x11).map id = _ from view.regs.gprs 11)
  have len : m.regs.get? .x12 = some (s.reg 12) := by
    simpa only [Option.map_id] using (show (m.regs.get? .x12).map id = _ from view.regs.gprs 12)
  have ret : m.regs.get? .x1 = some (s.reg 1) := by
    simpa only [Option.map_id] using (show (m.regs.get? .x1).map id = _ from view.regs.gprs 1)
  simp only [pointer, inputValue, output, count, link, dst, val, len, ret, Option.getD_some, and_self]

theorem store_readback {layout : TranslatedMemory} {p : Placement} {base : Addr} {m out : RegisterMachine}
    {s : CPU} {events : List Discv5.StoreBE.RISCV64.Access}
    (grant : StoreGrant layout p base m) (view : VirtualState layout m s) (call : Call base m out events) :
    let mem := projectedMemory layout out s.mem
    (∀ i : Fin (s.reg 12).toNat, mem.read8 (s.reg 10 + BitVec.ofNat 64 i.val) =
      (ethlibEncode (s.reg 11) (s.reg 12).toNat)[i.val]'(by simp)) ∧
    (∀ a, (∀ i < (s.reg 12).toNat, a ≠ s.reg 10 + BitVec.ofNat 64 i) → mem.read8 a = s.mem.read8 a) ∧
    RAMFrame p.ordinary m out := by
  obtain ⟨dst, val, count, _⟩ := store_arguments view
  obtain ⟨_, _, frame, ordinary⟩ :=
    _root_.RISCV64.discv5_store_be.equal.memorySafety p base m out events grant.entry call
  dsimp only
  refine ⟨?_, ?_, ordinary⟩
  · intro i
    let j : Fin (output m).size := ⟨i.val, count.symm ▸ i.isLt⟩
    have reads := _root_.RISCV64.discv5_store_be.equal.reference p base m out events grant.entry call j
    unfold virtualMemory at reads
    rw [grant.mapped] at reads
    have atTarget : layout.observed (s.reg 10 + BitVec.ofNat 64 i.val) := by
      rw [← dst]
      exact grant.outputSeen j.val j.isLt
    rw [projected_read atTarget, ← dst]
    exact reads.trans (List.getElem_of_eq (by rw [val, count]) _)
  · intro a outside
    classical
    by_cases seen : layout.observed a
    · rw [projected_read seen, frame]
      · exact view.ram a seen
      · rintro ⟨i, within, same⟩
        rw [grant.mapped] at same
        exact outside i (count ▸ within) (dst ▸ grant.exclusive i within a seen (BitVec.eq_of_toNat_eq same))
    · simp [projectedMemory, Arm64.Memory.read8, seen]

open Discv5.StoreBE.RISCV64 (iterationPlan loopPlan returnPlan callPlan patchRAM fetchedCall_tagged
  retires_first_unique publicTrace trace_pcs) in
private theorem store_finish_populated {p : Placement} {base : Addr} {m out : RegisterMachine}
    {events : List Discv5.StoreBE.RISCV64.Access}
    (entry : Entry p base m) (call : Call base m out events) (populated : Populated m) :
    Populated out := by
  have stage := fetchedCall_tagged entry.ram entry.loaded entry.codeAligned
    entry.imageFit entry.outputFit entry.atEntry entry.outputRegister entry.valueRegister entry.lengthRegister
    entry.linkRegister entry.linkAligned entry.length
  let n := (output m).size
  let last := callPlan p base (pointer m) (inputValue m) (link m) n m
  obtain ⟨tagged, _, returned, _⟩ := stage
  have first (e) (seen : e ∈ publicTrace base (pointer m) n) : e.pc ≠ link m := by
    intro bad
    obtain ⟨i, bound, there⟩ := trace_pcs seen
    exact entry.returnOutside (bad ▸ there ▸
      Discv5.Model.ByteEqual.RISCV64.region_contains_offset _ entry.imageFit i bound)
  have eq := (retires_first_unique call.retires tagged.forget call.returns returned call.first first).1
  change out = last.2 at eq
  have loop (cnt : Nat) (middle : RegisterMachine) (ptr : Addr) (live : Populated middle) :
      Populated (loopPlan p base (inputValue m) (link m) cnt middle ptr).2 := by
    induction cnt generalizing middle ptr with
    | zero =>
      change Populated (put (put (put (put (put (put middle .nextPC (base + 8#64))
        .nextPC (base + 22#64)) .PC (base + 22#64)) .nextPC (base + 24#64)) .nextPC (link m)) .PC (link m))
      repeat first | apply put_populated | exact live
    | succ cnt ih =>
      change Populated (loopPlan p base (inputValue m) (link m) cnt
        (iterationPlan p middle base ptr (inputValue m) cnt).2 (ptr + 1#64)).2
      apply ih
      simp only [iterationPlan]
      let byte := (inputValue m) >>> ((Discv5.StoreBE.bitCount cnt).toNat % 64)
      let mid := put (put (put (put (put (put (put (put middle .nextPC (base + 8#64))
        .PC (base + 8#64)) .nextPC (base + 10#64)) .x5 (Discv5.StoreBE.bitCount cnt))
        .PC (base + 10#64)) .nextPC (base + 14#64)) .x6 byte) .PC (base + 14#64)
      change Populated (put (put (put (put (put (put (put (patchRAM
        (put mid .nextPC (base + 18#64)) (p.physical ptr) (Discv5.StoreBE.byteAt (inputValue m) cnt))
        .PC (base + 18#64)) .nextPC (base + 20#64)) .x10 (ptr + 1#64)) .PC (base + 20#64))
        .nextPC (base + 22#64)) .nextPC (base + 4#64)) .PC (base + 4#64))
      have midLive : Populated mid := by
        unfold mid
        repeat first | apply put_populated | exact live
      have patched : Populated (patchRAM (put mid .nextPC (base + 18#64))
        (p.physical ptr) (Discv5.StoreBE.byteAt (inputValue m) cnt)) :=
        put_populated _ _ _ midLive
      repeat first | exact patched | apply put_populated
  rw [eq]
  unfold last callPlan
  apply loop
  change Populated (put (put (put m .nextPC (base + 4#64)) .x5
    (Discv5.StoreBE.bitCount n)) .PC (base + 4#64))
  repeat first | apply put_populated | exact populated

theorem store_projected {layout : TranslatedMemory} {p : Placement} {base : Addr} {m out : RegisterMachine}
    {s : CPU} {events : List Discv5.StoreBE.RISCV64.Access}
    (grant : StoreGrant layout p base m) (view : VirtualState layout m s) (call : Call base m out events) :
    VirtualState layout out (projectedCPU out (projectedMemory layout out s.mem)) := by
  refine ⟨⟨?_, ?_⟩, fun _ seen => (projected_read seen).symm⟩
  · change out.regs.get? .PC = some ((out.regs.get? .PC).getD 0)
    rw [call.returns]
    rfl
  · intro r
    rw [projected_reg]
    have present := store_finish_populated grant.entry call (present_of_view view.regs) r
    cases h : readGpr out r with
    | none => simp [h] at present
    | some value => rfl

end Discv5.ChallengeNew.RISCV64
