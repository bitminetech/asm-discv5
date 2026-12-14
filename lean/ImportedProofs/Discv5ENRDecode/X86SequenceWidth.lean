import ImportedProofs.Discv5ENRDecode.X86SequenceHeader

namespace Discv5.ENRDecode.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset)
open Crypto.Poly1305.X86_64 (CodeAuthority DataPermitted DataGrants)
open Crypto.X86_64 (savedReg)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC Returned)

open Rlp.Reference (Record recordAt)

def sequenceWidth (t : Cpu) :=
  let x := loadWord t .rdi .rcx 8 4
  let y := addReg x .rdi .r13 3
  let z := loadWord y .rsi .rcx 16 4
  jumped (compared z (z.regs.get .rsi) 8 4) .a 921 6

theorem run_width (a : Authority) (t : Cpu) (live : t.ms = none)
    (lo : DataPermitted a ⟨false, t.regs.get .rcx + 8, 8⟩)
    (hi : DataPermitted a ⟨false, t.regs.get .rcx + 16, 8⟩)
    (target : canonical (t.rip + 942#64) = true) : Run a t Block.at216.ops (sequenceWidth t) := by
  let x := loadWord t .rdi .rcx 8 4
  let y := addReg x .rdi .r13 3
  let z := loadWord y .rsi .rcx 16 4
  have load := run_load a t .rdi .rcx 8 4 live lo
  have addition := run_add a x .rdi .r13 3 load.live
  have size := run_load a y .rsi .rcx 16 4 addition.live hi
  have cmp : Run a z [⟨.bin .cmp .q (.reg .rsi) (.imm 8), 4⟩] (compared z (z.regs.get .rsi) 8 4) := by
    refine ⟨⟨⟨[], rfl, by simp⟩, trivial⟩, ?_, size.live⟩
    simp only [execute, List.foldl_cons, List.foldl_nil]
    rw [step_cmp_reg_imm _ _ _ size.live]
    simp [z, compared, Cpu.getReg, Value.trunc_q]
  have branch := run_jcc a (compared z (z.regs.get .rsi) 8 4) .a 921 6 cmp.live (by
    change canonical (t.rip + 4#64 + 3#64 + 4#64 + 4#64 + 6#64 + 921) = true
    simp only [BitVec.add_assoc]; exact target)
  exact (((load.append addition).append size).append cmp).append branch

variable {base : Val} {layout : LinkLayout} {a : Authority} {s t : Cpu} {rows : Array Record}

theorem width_checked (r : AtRoot s t rows) (g : TableRights s a)
    (pc : t.rip = base + 216#64) (target : canonical (base + 1158#64) = true)
    (cursor : t.regs.get .rcx = rowPtr s 2) (inside : 2 < rows.size)
    (bound : (recordAt rows 2).length ≤ 300) :
    Run a t Block.at216.ops (sequenceWidth t) ∧ AtRoot s (sequenceWidth t) rows ∧
      (sequenceWidth t).regs.get .rdi = t.regs.get .r13 + BitVec.ofNat 64 (recordAt rows 2).offset ∧
      (sequenceWidth t).regs.get .rsi = BitVec.ofNat 64 (recordAt rows 2).length ∧
      (sequenceWidth t).rip = if 8 < (recordAt rows 2).length then base + 1158#64 else base + 237#64 := by
  have readLo : DataPermitted a ⟨false, t.regs.get .rcx + 8, 8⟩ := by
    rw [cursor, rowPtr, BitVec.add_assoc]; exact g.read 96 (by decide)
  have readHi : DataPermitted a ⟨false, t.regs.get .rcx + 16, 8⟩ := by
    rw [cursor, rowPtr, BitVec.add_assoc]; exact g.read 104 (by decide)
  have run := run_width a t r.regs.live readLo readHi (by rw [pc, BitVec.add_assoc]; exact target)
  have row := r.table.row 2 inside
  have n : (sequenceWidth t).regs.get .rsi = BitVec.ofNat 64 (recordAt rows 2).length := by
    change t.mem.readSize .q (t.regs.get .rcx + 16) = _
    rw [cursor]; exact row.length
  refine ⟨run, ⟨⟨run.live, r.regs.forward, r.regs.stack, r.regs.input, r.regs.scratch, r.regs.output⟩,
    ⟨run.live, r.frame.stack, r.frame.link, r.frame.saved⟩, r.table, r.root, r.count⟩, ?_, n, ?_⟩
  · change t.mem.readSize .q (t.regs.get .rcx + 8#64) + t.regs.get .r13 = _
    rw [cursor, row.offset, BitVec.add_comm]
  · let z := sequenceWidth t
    have take : Cc.a.eval z.flags = true ↔ 8 < (recordAt rows 2).length := by
      have branch : Cc.a.eval z.flags = true ↔ 8 < (z.regs.get .rsi).toNat := above _ 8#64
      rw [branch, show z.regs.get .rsi = _ from n, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    change (if Cc.a.eval z.flags then t.rip + 4#64 + 3#64 + 4#64 + 4#64 + 6#64 + 921
        else t.rip + 4#64 + 3#64 + 4#64 + 4#64 + 6#64) = _
    simp only [take, pc, BitVec.add_assoc]
    rfl

end Discv5.ENRDecode.X86_64
