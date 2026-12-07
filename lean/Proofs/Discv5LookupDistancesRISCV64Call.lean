import Proofs.Discv5LookupDistancesRISCV64Invoke
import Proofs.Discv5LogDistanceRISCV64Fetch

namespace Discv5.LookupDistances.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine pointer rightPointer link byteLoan EnvironmentSame)

open Discv5.Bucket.RISCV64 (Placement view)

theorem Frame.logFrame {p : Placement} {s u v : Machine}
    (frame : Frame p s u) (same : EnvironmentSame u v) : Frame p s v := by
  have inherited : Kept u v := by
    refine ⟨?_, same.tags, same.effects, same.counter, same.choice⟩
    intro r protectedRegister
    apply same.protectedRegisters
    cases r <;> simp_all [Discv5.LogDistance.RISCV64.WritableRegister, volatile]
  exact ⟨⟨frame.stable.1.trans inherited, frame.stable.2.trans (.same same.memory)⟩,
    fun addr outside => by rw [same.memory]; exact frame.outside addr outside⟩

theorem entered_view_left (p : Placement) (s : Machine) (base : Address) :
    byteLoan (pointer (entered p s base)) = targetId s := by
  unfold pointer targetId byteLoan
  rw [entered_arg p s base .x10 (.inl rfl)]

theorem entered_view_right (p : Placement) (s : Machine) (base : Address) :
    byteLoan (rightPointer (entered p s base)) = remoteId s := by
  unfold rightPointer remoteId byteLoan
  rw [entered_arg p s base .x11 (.inr rfl)]

theorem entered_view_link (p : Placement) (s : Machine) (base : Address) :
    link (entered p s base) = resume base := by simp [link, entered_link]

theorem view_ids_stable {p : Placement} {s t : Machine} {base : Address}
    (entry : Entry p s base) (frame : Frame p s t) {addr : Address} (loan : InputData s addr) :
    (view p t).byteAt addr = (view p s).byteAt addr := by
  have same := frame.outside (p.physical addr) (fun ⟨stackAddr, contains, eq⟩ =>
    entry.platform.disjoint addr stackAddr (.inr loan) contains eq)
  exact congrArg (fun b : Option (BitVec 8) => b.getD 0) same

private theorem view_congr {p : Placement} {s t : Machine} (h : t.mem = s.mem) :
    view p t = view p s := by
  unfold view
  rw [h]

private theorem callee_grants {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) {r : Region} (input : ∀ addr, r.Contains addr → InputData s addr) :
    Discv5.LogDistance.RISCV64.LinuxBoundary (view p (entered p s base)) (entered p s base)
      (calleeCode base) r := by
  have frame := entered_frame entry
  refine ⟨(frame.stable.1.registers .cur_privilege (by decide)).trans entry.platform.user, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro current preserved
    exact entry.platform.profile current (frame.logFrame preserved).stable
  · intro current preserved addr width allowed span
    rw [← view_congr (p := p) preserved.memory]
    exact (entry.platform.fetchRam current (frame.logFrame preserved).stable addr width allowed (.inr span)).ordinary
  · intro current preserved addr loan
    rw [← view_congr (p := p) preserved.memory]
    exact (entry.platform.idsRam current (frame.logFrame preserved).stable addr (input addr loan)).ordinary
  · intro current preserved addr allowed
    exact entry.platform.readAddress current (frame.logFrame preserved).stable addr (.inl (input addr allowed))
  · intro current preserved
    exact entry.platform.dataProfile current (frame.logFrame preserved).stable
  · intro addr within
    exact entry.platform.execGrant addr (.inr within)
  · intro addr within
    exact entry.platform.readGrant addr (.inl (input addr within))

theorem callee_entry {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) :
    Discv5.LogDistance.RISCV64.Entry (view p (entered p s base)) (entered p s base) (target base) := by
  have frame := entered_frame entry
  have left := entered_view_left p s base
  have right := entered_view_right p s base
  have whereBack : (callerCode base).Contains (resume base) := by
    have inside := body_span entry.callerValid (off := 32) (width := 1) (by decide) 0 (by decide)
    simpa [resume] using inside
  have startAligned : (target base).toNat % 4 = 0 := by
    rw [target_nat entry]
    have := entry.alignment
    have := entry.calleeBelow
    omega
  have stackAligned : (stack s).base.toNat % 16 = 0 := by
    rw [stack_nat entry]
    have := entry.stackAligned
    have := entry.stackLower
    omega
  have hasLeft : (entered p s base).regs.get? .x10 = some (pointer (entered p s base)) := by
    change (entered p s base).regs.get? .x10 = some (((entered p s base).regs.get? .x10).getD 0)
    rw [(entered_arg p s base .x10 (.inl rfl)).trans entry.leftReg]
    rfl
  have hasRight : (entered p s base).regs.get? .x11 = some (rightPointer (entered p s base)) := by
    change (entered p s base).regs.get? .x11 = some (((entered p s base).regs.get? .x11).getD 0)
    rw [(entered_arg p s base .x11 (.inr rfl)).trans entry.rightReg]
    rfl
  refine ⟨entered_pc p s base, startAligned, entry.calleeValid, left.symm ▸ entry.leftValid,
    right.symm ▸ entry.rightValid, ?_, hasLeft, hasRight, ⟨_, entered_sp p s base, stackAligned⟩,
    (entered_link p s base).trans (congrArg some (entered_view_link p s base).symm), ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have fits : i + 1 ≤ 64 := by change i < 62 at hi; omega
    have code := Discv5.LogDistance.RISCV64.address_span entry.calleeValid (off := i) (n := 1) fits 0 (by decide)
    have owned : (calleeCode base).Contains (target base + BitVec.ofNat 64 i) := by simpa using code
    exact (code_unchanged entry frame (.inr owned)).trans (entry.calleeLoaded i hi)
  · rw [entered_view_link]
    have bounds := entry.callerValid
    have align := entry.alignment
    change base.toNat + 140 ≤ 2^64 at bounds
    simp only [resume, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show 32 < 2^64 by decide), Nat.mod_eq_of_lt (show base.toNat + 32 < 2^64 by omega)]
    omega
  · rw [entered_view_link]
    intro inChild
    exact entry.codeApart _ inChild whereBack
  · rw [entered_view_link]
    exact entry.platform.execGrant _ (.inl whereBack)
  · rw [left]
    exact callee_grants entry (r := targetId s) (fun _ h => .inl h)
  · rw [right]
    exact callee_grants entry (r := remoteId s) (fun _ h => .inr h)

end Discv5.LookupDistances.RISCV64
