import Proofs.Discv5SessionPutRISCV64TailWord

namespace Discv5.SessionPut.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.SessionFind.RISCV64 (executeScalar)

def keyBase (s : Machine) (isRead : Bool) : Address := if isRead then readKey s else writeKey s

def keyWord (p : Placement) (s : Machine) (isRead upper : Bool) : Address :=
  mappedBytes (view p s) (keyBase s isRead + if upper then 8#64 else 0#64) 8

def keyWordOffset (isRead upper : Bool) : Nat :=
  (if isRead then 88 else 72) + (if upper then 8 else 0)

def keyTrace (p : Placement) (s : Machine) (base : Address) (i j : Index) (isRead upper : Bool) :
    List Access :=
  [event base i (keyBase s isRead + if upper then 8#64 else 0#64), event base j (wordOutput p s (keyWordOffset isRead upper))]

theorem write_key_word {p : Placement} {s u : Machine} {base : Address} {i j k : Index}
    (entry : Entry p s base) (cursor : Cursor p s base i u) (ctx : WriteContext p s base u)
    (isRead upper : Bool)
    (load : (siteAt i).scalar =
      .LOAD ((if upper then 8 else 0), .Regidx (if isRead then 20 else 19), .Regidx 5, false, 8))
    (store : (siteAt j).scalar = .STORE (BitVec.ofNat 12 (keyWordOffset isRead upper), .Regidx 5, .Regidx 21, 8))
    (next : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset)
    (after : (siteAt j).offset + (siteAt j).encoding.width = (siteAt k).offset) :
    ∃ v trace, PatchSegment p s base u trace v ∧ trace.length = 2 ∧ GrantedTrace p s base trace ∧
      trace = keyTrace p s base i j isRead upper ∧ Cursor p s base k v ∧
      WriteContext p s base v ∧ WordWritten p s u v (keyWordOffset isRead upper) (keyWord p s isRead upper) := by
  let first := prepared base i u
  let src := keyBase s isRead
  let imm : BitVec 12 := if upper then 8 else 0
  let reg : regidx := .Regidx (if isRead then 20 else 19)
  have known : (rX_bits reg).run first = .ok src first := by
    cases isRead
    · have atReg : first.regs.get? .x19 = some (writeKey s) :=
        (read_put_other _ _ _ _ (by decide)).trans ctx.writeKey
      change (rX_bits (.Regidx 19)).run first = .ok (writeKey s) first
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read first .x19 _ atReg]
    · have atReg : first.regs.get? .x20 = some (readKey s) :=
        (read_put_other _ _ _ _ (by decide)).trans ctx.readKey
      change (rX_bits (.Regidx 20)).run first = .ok (readKey s) first
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read first .x20 _ atReg]
  let loan : Region := ⟨src, 16⟩
  have valid : loan.Valid := by cases isRead; exact entry.writeKeyValid; exact entry.readKeyValid
  have permission (a : Address) (location : loan.Contains a) : ImmutableData p s a := by
    cases isRead
    · exact .inr (.inr (.inr (.inr (.inl location))))
    · exact .inr (.inr (.inr (.inr (.inr (.inl location)))))
  have relative : imm.signExtend 64 = BitVec.ofNat 64 (if upper then 8 else 0) := by cases upper <;> rfl
  have span : SpanOf (ImmutableData p s) (src + imm.signExtend 64) 8 := by
    rw [relative]
    exact fun x hx => permission _ (span_offset valid (offset := if upper then 8 else 0)
      (width := 8) (by change (if upper then 8 else 0) + 8 ≤ 16; cases upper <;> decide) x hx)
  have an : src.toNat % 8 = 0 := by cases isRead; exact entry.writeKeyAligned; exact entry.readKeyAligned
  have aligned : (src + imm.signExtend 64).toNat % 8 = 0 := by
    have fit : src.toNat + 16 ≤ 2^64 := valid
    cases upper
    · change (src + 0#64).toNat % 8 = 0
      rwa [BitVec.add_zero]
    · change (src + 8#64).toNat % 8 = 0
      rw [BitVec.toNat_add_of_lt (by change src.toNat + 8 < 2^64; omega)]
      change (src.toNat + 8) % 8 = 0
      omega
  obtain ⟨read, middle, middleCtx, dst, unchanged⟩ := load_immutable_word entry cursor ctx
    reg src imm known span aligned load next
  let middleState := writeAdvance base i j u .x5 (keyWord p s isRead upper)
  have actualWord : mappedBytes (view p s) (src + imm.signExtend 64) 8 = keyWord p s isRead upper := by
    unfold keyWord
    rw [relative]
    cases upper <;> rfl
  rw [actualWord] at read middle middleCtx dst unchanged
  let second := prepared base j middleState
  have value : second.regs.get? .x5 = some (keyWord p s isRead upper) :=
    (read_put_other _ _ _ _ (by decide)).trans dst
  have readValue : (rX_bits (.Regidx 5)).run second = .ok (keyWord p s isRead upper) second := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read second .x5 _ value]
  have fits : keyWordOffset isRead upper + 8 ≤ 112 := by cases isRead <;> cases upper <;> decide
  have align : keyWordOffset isRead upper % 8 = 0 := by cases isRead <;> cases upper <;> decide
  obtain ⟨written, writeGrant, writtenEvent, endCursor, done, word⟩ := store_slot_word entry middle middleCtx (.Regidx 5)
    (keyWordOffset isRead upper) fits align (keyWord p s isRead upper) readValue store after
  have actualAddr : effectiveAddress u (siteAt i) = src + imm.signExtend 64 := by
    simp only [effectiveAddress, load]
    cases isRead
    · change (u.regs.get? .x19).getD 0 + imm.signExtend 64 = _
      rw [ctx.writeKey]; rfl
    · change (u.regs.get? .x20).getD 0 + imm.signExtend 64 = _
      rw [ctx.readKey]; rfl
  have readEvent := observed_of_address (base := base) actualAddr
  have readGrant : GrantedTrace p s base [observed u (sitePC base i) (siteAt i)] := by
    apply grant_read entry i (src + imm.signExtend 64) 8
    · simp only [observed, observe, Discv5.SessionFind.RISCV64.observe, load, actualAddr] <;> rfl
    · simp only [observed, observe, Discv5.SessionFind.RISCV64.observe, load]
    · exact fun x hx => .inl (span x hx)
  refine ⟨_, _, read.append written, rfl, readGrant.append writeGrant, ?_, endCursor, done, word.bytes, ?_⟩
  · rw [readEvent, writtenEvent, relative]
    cases upper <;> rfl
  intro i hi out
  exact (word.prev i hi out).trans (view_byte_from_memory p u middleState _
    (congrArg (fun m => m[(p.physical (SelectedAddress p s + BitVec.ofNat 64 i)).toNat]?) unchanged))

theorem write_counter {p : Placement} {s u : Machine} {base : Address}
    (entry : Entry p s base) (cursor : Cursor p s base 51 u) (ctx : WriteContext p s base u) :
    ∃ v trace, PatchSegment p s base u trace v ∧ trace.length = 1 ∧ GrantedTrace p s base trace ∧
      trace = [event base 51 (wordOutput p s 104)] ∧ Cursor p s base 52 v ∧
      WriteContext p s base v ∧ WordWritten p s u v 104 0 := by
  obtain ⟨one, grant, traceEq, next, result, word⟩ := store_slot_word (j := 52) entry cursor ctx
    (.Regidx 0) 104 (by decide) (by decide) 0 rfl rfl rfl
  exact ⟨_, _, one, rfl, grant, congrArg (· :: []) traceEq, next, result, word⟩

def markerWriteTrace (p : Placement) (s : Machine) (base : Address) : List Access :=
  [event base 52 (clock s), event base 53, event base 54, event base 55, event base 56 (wordOutput p s 64)]

theorem write_marker {p : Placement} {s u : Machine} {base : Address}
    (entry : Entry p s base) (cursor : Cursor p s base 52 u) (ctx : WriteContext p s base u) :
    ∃ v trace, PatchSegment p s base u trace v ∧ trace.length = 5 ∧ GrantedTrace p s base trace ∧
      trace = markerWriteTrace p s base ∧ Cursor p s base 57 v ∧
      WriteContext p s base v ∧ WordWritten p s u v 64 (saturatedMarker (clockValue p s)) := by
  let a := prepared base 52 u
  have scratchReg : a.regs.get? .x26 = some (scratch s) :=
    (read_put_other _ _ _ _ (by decide)).trans ctx.scratch
  have readScratch : (rX_bits (.Regidx 26)).run a = .ok (scratch s) a := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read a .x26 _ scratchReg]
  have atClock : (clock s).toNat = (scratch s).toNat + 24 := by
    have bound := entry.contextValid
    exact BitVec.toNat_add_of_lt (by change (scratch s).toNat + 24 < 2^64; omega)
  have span : SpanOf (ImmutableData p s) (clock s) 8 := by
    have valid : (clockLoan s).Valid := by
      change (clock s).toNat + 8 ≤ 2^64
      rw [atClock]
      exact entry.contextValid
    intro b hb
    apply Or.inr
    apply Or.inl
    simpa only [BitVec.add_zero] using span_offset valid (offset := 0) (width := 8)
      (show 0 + 8 ≤ 8 by decide) b hb
  have align : (clock s).toNat % 8 = 0 := by
    rw [atClock]
    have a := entry.scratchAligned
    omega
  obtain ⟨load, next, ctx1, data, _⟩ :=
    load_immutable_word (j := 53) entry cursor ctx (.Regidx 26) (scratch s) 24 readScratch span align rfl rfl
  let a1 := writeAdvance base 52 53 u .x5 (clockValue p s)
  let b := prepared base 53 a1
  have value : b.regs.get? .x5 = some (clockValue p s) := (read_put_other _ _ _ _ (by decide)).trans data
  have inc : (executeScalar (siteAt 53).scalar).run b =
      .ok (.Retire_Success ()) (put b .x5 (clockValue p s + 1#64)) := run_marker_increment b _ value
  obtain ⟨one, next2⟩ := next.writeAt (j := 54) entry .x5 (clockValue p s + 1#64) rfl (by decide) inc (commuting_immediate 1 (.Regidx 5) (.Regidx 5) .ADDI) rfl
  let a2 := writeAdvance base 53 54 a1 .x5 (clockValue p s + 1#64)
  let c := prepared base 54 a2
  let carry := if clockValue p s + 1#64 = 0#64 then 1#64 else 0#64
  have plusOne : c.regs.get? .x5 = some (clockValue p s + 1#64) := by
    simp (config := {decide := true}) only [c, a2, writeAdvance, prepared, read_put_other, read_put]
  have sat : (executeScalar (siteAt 54).scalar).run c = .ok (.Retire_Success ()) (put c .x6 carry) :=
    run_marker_zero_test c _ plusOne
  obtain ⟨two, next3⟩ := next2.writeAt (j := 55) entry .x6 carry rfl (by decide) sat (commuting_immediate 1 (.Regidx 5) (.Regidx 6) .SLTIU) rfl
  let a3 := writeAdvance base 54 55 a2 .x6 carry
  let d := prepared base 55 a3
  have left : d.regs.get? .x5 = some (clockValue p s + 1#64) := by
    simp (config := {decide := true}) only [d, a3, a2, writeAdvance, prepared, read_put_other, read_put]
  have right : d.regs.get? .x6 = some carry := by
    simp (config := {decide := true}) only [d, a3, writeAdvance, prepared, read_put_other, read_put]
  have subtract : (executeScalar (siteAt 55).scalar).run d =
      .ok (.Retire_Success ()) (put d .x5 (saturatedMarker (clockValue p s))) := by
    have exactOp := run_marker_subtract d _ _ left right
    rw [show clockValue p s + 1#64 - carry = saturatedMarker (clockValue p s) from marker_arithmetic _] at exactOp
    exact exactOp
  obtain ⟨three, next4⟩ := next3.writeAt (j := 56) entry .x5 (saturatedMarker (clockValue p s))
    rfl (by decide) subtract (commuting_register (.Regidx 6) (.Regidx 5) (.Regidx 5) .SUB) rfl
  let a4 := writeAdvance base 55 56 a3 .x5 (saturatedMarker (clockValue p s))
  let e := prepared base 56 a4
  have markReg : e.regs.get? .x5 = some (saturatedMarker (clockValue p s)) := by
    simp (config := {decide := true}) only [e, a4, writeAdvance, prepared, read_put_other, read_put]
  have markRead : (rX_bits (.Regidx 5)).run e = .ok (saturatedMarker (clockValue p s)) e := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read e .x5 _ markReg]
  have ctx4 := (((ctx1.advance (i := 53) (j := 54) .x5 (clockValue p s + 1#64) rfl).advance
    (i := 54) (j := 55) .x6 carry rfl).advance (i := 55) (j := 56) .x5
    (saturatedMarker (clockValue p s)) rfl)
  obtain ⟨written, writeGrant, writtenEvent, endCursor, done, word⟩ := store_slot_word (j := 57) entry next4 ctx4
    (.Regidx 5) 64 (by decide) (by decide) (saturatedMarker (clockValue p s)) markRead rfl rfl
  have readEvent := observed_of_address (base := base) (i := 52) (u := u) (addr := clock s) (by
    change (u.regs.get? .x26).getD 0 + 24#64 = _
    rw [ctx.scratch]; rfl)
  have readGrant : GrantedTrace p s base [observed u (sitePC base 52) (siteAt 52)] :=
    grant_read entry 52 (clock s) 8 (by
      change some ((u.regs.get? .x26).getD 0 + 24#64, 8) = _
      rw [ctx.scratch]; rfl) rfl (fun j hj => .inl (span j hj))
  refine ⟨_, _, load.append (one.append (two.append (three.append written))), rfl,
    readGrant.append ((grant_pure entry 53 rfl rfl).append ((grant_pure entry 54 rfl rfl).append
      ((grant_pure entry 55 rfl rfl).append writeGrant))), ?_, endCursor, done,
    word.bytes, fun i hi out => word.prev i hi out⟩
  rw [readEvent, writtenEvent]
  rfl

end Discv5.SessionPut.RISCV64
