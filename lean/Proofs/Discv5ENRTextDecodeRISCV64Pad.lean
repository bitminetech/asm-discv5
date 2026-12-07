import Proofs.Discv5ENRTextDecodeRISCV64PadMask

namespace Discv5.ENRTextDecode.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.Copy.RISCV64 (Placement codeView virtualMemory)

def padSkipped (length : Address) : Bool := Guard.equal.test (length &&& 2#64) 0

def padAllows (length : Address) (byte : BitVec 8) : Bool :=
  padSkipped length || (!padReject byte && padFits (padRank byte) length)

def padTrace (base length addr : Address) (byte : BitVec 8) : List PublicAccess :=
  padHeadTrace base ++
    if padSkipped length then [] else
      [pcEvent base 364, dataReadEvent base 368 addr 1] ++ padClassTrace base byte ++
        if padReject byte then [] else padMaskTrace base length (padRank byte)

theorem pad_checked {p : Placement} {s t : Machine} {base input output length text addr : Address}
    (start : PadAt p s t base output 57) (platform : LinuxPlatform p s base input output)
    (len : GPR.x19.get t = some length) (body : GPR.x9.get t = some text)
    (tailGrant : padSkipped length = false →
      text + length = addr + 1#64 ∧ Span (inputRegion p s input) addr 1) :
    let byte := (codeView p t).byteAt addr
    ∃ u, PadPath base t (padTrace base length addr byte) u ∧
      PadAt p s u base output (if padAllows length byte then 141 else 106) := by
  dsimp only
  let byte := (codeView p t).byteAt addr
  obtain ⟨u, first, head⟩ := pad_head start platform len
  change PadAt p s u base output (if padSkipped length then 141 else 123) at head
  cases skip : padSkipped length with
  | true =>
    exact ⟨u, by simpa [padTrace, skip] using first, by simpa [padAllows, skip] using head⟩
  | false =>
    have loadAt : PadAt p s u base output 123 := by simpa [skip] using head
    have read := tailGrant skip
    have same : (codeView p u).byteAt addr = byte := by
      unfold byte codeView virtualMemory
      change _ = _
      rw [first.memory]
    obtain ⟨v, second, loadedAt, loaded⟩ := pad_load loadAt platform
      ((first.fixed .x19 (by decide)).trans len) ((first.fixed .x9 (by decide)).trans body) read.1 read.2
    rw [same] at loaded
    obtain ⟨w, third, classAt, rank⟩ := pad_classify loadedAt platform byte loaded
    have prev := first.trans (second.trans third)
    cases reject : padReject byte with
    | true =>
      exact ⟨w, by simpa [padTrace, skip, reject, byte] using prev,
        by simpa [padAllows, skip, reject, byte] using classAt⟩
    | false =>
      have next : PadAt p s w base output 134 := by simpa [reject] using classAt
      obtain ⟨x, fourth, last⟩ := pad_mask next platform ((prev.fixed .x19 (by decide)).trans len) (rank reject)
      exact ⟨x, by simpa [padTrace, skip, reject, byte, List.append_assoc] using prev.trans fourth,
        by simpa [padAllows, skip, reject, byte] using last⟩

theorem padSkipped_iff (n : Address) : padSkipped n = true ↔ n.toNat % 4 < 2 := by
  have mask : n &&& 2#64 = 0#64 ↔ n.toNat % 4 < 2 := by
    rw [← BitVec.toNat_inj, BitVec.toNat_and]
    change (n.toNat &&& 2) = 0 ↔ n.toNat % 4 < 2
    have low : ((n.toNat % 4) &&& 2) = (n.toNat &&& 2) := by
      rw [← Nat.and_two_pow_sub_one_eq_mod n.toNat 2, Nat.and_assoc]
      rfl
    rw [← low]
    have casesMod : n.toNat % 4 = 0 ∨ n.toNat % 4 = 1 ∨ n.toNat % 4 = 2 ∨ n.toNat % 4 = 3 := by omega
    rcases casesMod with h | h | h | h <;> rw [h] <;> decide +kernel
  simpa [padSkipped, Guard.test] using mask

theorem padOdd_iff (n : Address) : padOdd n = false ↔ n.toNat % 2 = 0 := by
  have mask : n &&& 1#64 = 0#64 ↔ n.toNat % 2 = 0 := by
    rw [← BitVec.toNat_inj, BitVec.toNat_and]
    change (n.toNat &&& 1) = 0 ↔ n.toNat % 2 = 0
    rw [Nat.and_comm, Nat.one_and_eq_mod_two]
  simpa [padOdd, Guard.test] using mask

theorem pad_rank_matches (byte : BitVec 8) (v : BitVec 6) (parsed : alphabet byte = some v)
    (odd : Bool) :
    (padReject byte = false ∧ (padRank byte &&& (if odd then 3#64 else 15#64)) = 0#64) ↔
      v.toNat % (if odd then 4 else 16) = 0 := by
  have checked : ∀ (byte : BitVec 8) (odd : Bool),
      (match alphabet byte with
      | none => true
      | some v =>
        decide (padReject byte = false ∧ (padRank byte &&& (if odd then 3#64 else 15#64)) = 0#64) ==
          decide (v.toNat % (if odd then 4 else 16) = 0)) = true := by decide +kernel
  have valid := checked byte odd
  rw [parsed] at valid
  have result : decide (padReject byte = false ∧ (padRank byte &&& (if odd then 3#64 else 15#64)) = 0#64) =
      decide (v.toNat % (if odd then 4 else 16) = 0) := by simpa only [beq_iff_eq] using valid
  exact ⟨fun h => of_decide_eq_true (result.symm.trans (decide_eq_true h)),
    fun h => of_decide_eq_true (result.trans (decide_eq_true h))⟩

end Discv5.ENRTextDecode.RISCV64
