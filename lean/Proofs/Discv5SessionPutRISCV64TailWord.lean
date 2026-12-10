import Proofs.Discv5SessionPutRISCV64CopyInputs
import Proofs.Discv5StoreBERISCV64Contract
import Proofs.Discv5SessionPutRISCV64Marker

namespace Discv5.SessionPut.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view patchWord word_regs patch_word_outside)
open Discv5.StoreBE.RISCV64 (patchRAM patchRAM_at patchRAM_outside)
open Discv5.SessionFind.RISCV64 (slotData request endpointBytes executeScalar)

theorem patch_word_byte (s : Machine) (physical value : Address) (i : Nat) (within : i < 8) :
    (patchWord s physical value).mem[(physical + BitVec.ofNat 64 i).toNat]? = some (scalarByte value i) := by
  let write := fun (m : Machine) (j : Nat) =>
    patchRAM m (physical + BitVec.ofNat 64 j) ((value >>> (8 * j)).setWidth 8)
  have indexed (n : Nat) (fit : n ≤ 8) (hit : i < n) :
      ((List.range n).foldl write s).mem[(physical + BitVec.ofNat 64 i).toNat]? =
        some (scalarByte value i) := by
    induction n with
    | zero => omega
    | succ n ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      by_cases same : i = n
      · subst i
        exact patchRAM_at _ _ _
      · change (patchRAM _ _ _).mem[_]? = _
        rw [patchRAM_outside]
        · exact ih (by omega) (by omega)
        · intro eq
          apply same
          have addressEq := BitVec.eq_of_toNat_eq eq
          have indexEq := (BitVec.add_right_inj physical).mp addressEq
          have naturals := congrArg BitVec.toNat indexEq
          simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega),
            Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega)] using naturals
  exact indexed 8 (by decide) within

theorem output_word_aligned {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    {off : Nat} (fits : off + 8 ≤ 112) (align : off % 8 = 0) :
    (SelectedAddress p s + BitVec.ofNat 64 off).toNat % 8 = 0 :=
  table_word_aligned entry _ (selected_bound (slotData p s) (request p s) (endpointBytes p s))
    (show off < Discv5.SessionFind.slotSize by change off < 112; omega) align

def wordOutput (p : Placement) (s : Machine) (off : Nat) : Address :=
  SelectedAddress p s + BitVec.ofNat 64 off

structure WordWritten (p : Placement) (s u v : Machine) (off : Nat) (word : Address) : Prop where
  bytes : ∀ i < 8, (view p v).byteAt (wordOutput p s off + BitVec.ofNat 64 i) = scalarByte word i
  prev : ∀ i < 112, (i < off ∨ off + 8 ≤ i) →
    (view p v).byteAt (SelectedAddress p s + BitVec.ofNat 64 i) =
      (view p u).byteAt (SelectedAddress p s + BitVec.ofNat 64 i)

theorem store_slot_word {p : Placement} {s u : Machine} {base : Address} {i j : Index}
    (entry : Entry p s base) (cursor : Cursor p s base i u) (ctx : WriteContext p s base u)
    (reg : regidx) (off : Nat) (fits : off + 8 ≤ 112) (align : off % 8 = 0) (word : Address)
    (source : (rX_bits reg).run (prepared base i u) = .ok word (prepared base i u))
    (opcode : (siteAt i).scalar = .STORE (BitVec.ofNat 12 off, reg, .Regidx 21, 8))
    (successor : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    let v := storeAdvance p base i j u (wordOutput p s off) word
    PatchSegment p s base u [observed u (sitePC base i) (siteAt i)] v ∧
      GrantedTrace p s base [observed u (sitePC base i) (siteAt i)] ∧
      observed u (sitePC base i) (siteAt i) = event base i (wordOutput p s off) ∧
      Cursor p s base j v ∧ WriteContext p s base v ∧ WordWritten p s u v off word := by
  intro v
  let cur := prepared base i u
  have rowReg : cur.regs.get? .x21 = some (SelectedAddress p s) :=
    (read_put_other _ _ _ _ (by decide)).trans ctx.row
  have rowRead : (rX_bits (.Regidx 21)).run cur = .ok (SelectedAddress p s) cur := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read cur .x21 _ rowReg]
  have positive : (BitVec.ofNat 12 off).msb = false := by
    apply BitVec.msb_eq_false_iff_two_mul_lt.mpr
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have addressAt : SelectedAddress p s + (BitVec.ofNat 12 off).signExtend 64 = wordOutput p s off := by
    unfold wordOutput
    rw [BitVec.signExtend_eq_setWidth_of_msb_false positive, BitVec.setWidth_ofNat_of_le_of_lt (by decide) (by omega)]
  have span := output_field entry (offset := off) (width := 8) fits
  have permit : SpanOf (Writable p s) (wordOutput p s off) 8 := fun x hx => .inl (span x hx)
  have aligned := output_word_aligned entry fits align
  have contiguous := entry.platform.contiguous _ permit aligned
  obtain ⟨retire, next⟩ := cursor.storeAt (j := j) entry (.Regidx 21) reg (BitVec.ofNat 12 off)
    rowRead source addressAt permit aligned opcode successor
  have patched : v.mem = (patchWord u (p.physical (wordOutput p s off)) word).mem := by
    unfold v storeAdvance prepared
    rfl
  have outside (a : Address) (away : ∀ k < 8, p.physical a ≠ p.physical (wordOutput p s off) + BitVec.ofNat 64 k) :
      v.mem[(p.physical a).toNat]? = u.mem[(p.physical a).toNat]? := by
    rw [patched]
    exact patch_word_outside away
  have actualAddr : effectiveAddress u (siteAt i) = wordOutput p s off := by
    simp only [effectiveAddress, opcode]
    change (u.regs.get? .x21).getD 0 + (BitVec.ofNat 12 off).signExtend 64 = _
    rw [ctx.row]
    exact addressAt
  refine ⟨retire, ?_, observed_of_address actualAddr, next, ?_, ?_, ?_⟩
  · apply grant_write entry i (wordOutput p s off) 8
    · simp only [observed, observe, Discv5.SessionFind.RISCV64.observe, opcode, actualAddr] <;> rfl
    · simp only [observed, observe, Discv5.SessionFind.RISCV64.observe, opcode]
    · exact permit
  · apply ctx.keep
    · intro r saved
      unfold v storeAdvance prepared
      rw [read_put_other _ _ _ _ (by intro h; subst r; contradiction), word_regs,
        read_put_other _ _ _ _ (by intro h; subst r; contradiction)]
    · intro a inside
      apply outside
      intro k hk
      rw [← contiguous k hk]
      intro same
      have fit := localStack_inside entry inside
      have eq := entry.platform.distinct _ _ (.inr fit) (.inl (span k hk)) same
      exact (entry.stackApart a fit).2.1 (.inr (.inl (eq.symm ▸ output_inside entry (span k hk))))
  · intro k hk
    have raw : v.mem[(p.physical (wordOutput p s off + BitVec.ofNat 64 k)).toNat]? = some (scalarByte word k) := by
      rw [patched, contiguous k hk]
      exact patch_word_byte _ _ _ k hk
    exact congrArg (·.getD 0) raw
  · intro k hk apart
    apply view_byte_from_memory p u v _
    apply outside
    intro m hm
    rw [← contiguous m hm]
    change p.physical (SelectedAddress p s + BitVec.ofNat 64 k) ≠
      p.physical (SelectedAddress p s + BitVec.ofNat 64 off + BitVec.ofNat 64 m)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact slot_bytes_separate entry hk (by omega) (by omega)

theorem load_immutable_word {p : Placement} {s u : Machine} {base : Address} {i j : Index}
    (entry : Entry p s base) (cursor : Cursor p s base i u) (ctx : WriteContext p s base u)
    (reg : regidx) (origin : Address) (imm : BitVec 12)
    (source : (rX_bits reg).run (prepared base i u) = .ok origin (prepared base i u))
    (readable : SpanOf (ImmutableData p s) (origin + imm.signExtend 64) 8)
    (aligned : (origin + imm.signExtend 64).toNat % 8 = 0)
    (opcode : (siteAt i).scalar = .LOAD (imm, reg, .Regidx 5, false, 8))
    (successor : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    let word := mappedBytes (view p s) (origin + imm.signExtend 64) 8
    let v := writeAdvance base i j u .x5 word
    PatchSegment p s base u [observed u (sitePC base i) (siteAt i)] v ∧ Cursor p s base j v ∧
      WriteContext p s base v ∧ v.regs.get? .x5 = some word ∧ v.mem = u.mem := by
  intro word v
  have read := Discv5.SessionFind.RISCV64.mappedBytes_equal (view p (prepared base i u)) (view p s)
    (origin + imm.signExtend 64) 8 (fun k hk => frame_byte entry cursor.preparedFrame (.inr (readable k hk)))
  obtain ⟨run, next⟩ := cursor.loadAt (j := j) entry .x5 word rfl (by decide) reg (.Regidx 5) imm source
    (fun k hk => .inl (readable k hk)) aligned (by rw [read]; rfl) opcode successor
  exact ⟨run, next, ctx.advance .x5 word rfl,
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _), rfl⟩

end Discv5.SessionPut.RISCV64
