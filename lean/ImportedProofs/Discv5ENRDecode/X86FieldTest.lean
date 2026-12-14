import ImportedProofs.Discv5ENRDecode.X86RootCheck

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
variable {base : Val} {a : Authority} {s t : Cpu} {rows : Array Record}

theorem AtRoot.test (r : AtRoot s t rows) (reg : GPR) (disp imm : Val) (n : Nat) (cc : Cc)
    (d : Val) : AtRoot s (tested t reg disp imm n cc d) rows :=
  ⟨⟨r.regs.live, r.regs.forward, r.regs.stack, r.regs.input, r.regs.scratch, r.regs.output⟩,
    ⟨r.frame.live, r.frame.stack, r.frame.link, r.frame.saved⟩, r.table, r.root, r.count⟩

theorem AtRoot.withCursor (r : AtRoot s t rows) (disp : Val) :
    AtRoot s (moveAddress t .rcx .r14 disp 4) rows :=
  ⟨⟨r.regs.live, r.regs.forward, r.regs.stack, r.regs.input, r.regs.scratch, r.regs.output⟩,
    ⟨r.frame.live, r.frame.stack, r.frame.link, r.frame.saved⟩, r.table, r.root, r.count⟩

def checkCount (t : Cpu) (index : Nat) (delta : Val) :=
  tested t .rsp 0 (BitVec.ofNat 64 index) 5 .be delta

theorem AtRoot.checkCount (r : AtRoot s t rows) (g : TableRights s a)
    (index : Nat) (small : index ≤ 2) (delta : Val)
    (target : canonical (t.rip + 5#64 + 6#64 + delta) = true) :
    Run a t [⟨.bin .cmp .q (.mem (baseAddress .rsp 0)) (.imm (BitVec.ofNat 64 index)), 5⟩,
      ⟨.jcc .be delta, 6⟩] (checkCount t index delta) ∧
    AtRoot s (checkCount t index delta) rows ∧
    (checkCount t index delta).rip =
      if rows.size ≤ index then t.rip + 11#64 + delta else t.rip + 11#64 := by
  have sp : t.regs.get .rsp = localBase s := r.regs.stack
  have read : DataPermitted a ⟨false, t.regs.get .rsp + 0, 8⟩ := by
    rw [sp]; exact g.load 0 (by decide)
  refine ⟨run_test _ _ _ _ _ _ _ _ r.regs.live read target, r.test .., ?_⟩
  have count := r.count
  have bound := r.table.bound
  simp only [Discv5.ENRDecode.X86_64.checkCount, tested, compared, jumped, cmp_be, sp,
    show (0 : Val) = 0#64 from rfl, BitVec.add_zero, count, BitVec.toNat_ofNat, BitVec.add_assoc]
  rw [Nat.mod_eq_of_lt (show rows.size < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show index < 2 ^ 64 by omega)]
  rw [← BitVec.add_assoc (5#64) (6#64) delta]
  rfl

def selectRow (t : Cpu) (i : Nat) := moveAddress t .rcx .r14 (BitVec.ofNat 64 (32 * i)) 4

def checkKind (t : Cpu) (i : Nat) (delta : Val) := tested (selectRow t i) .rcx 0 1 4 .ne delta

theorem AtRoot.cursor (r : AtRoot s t rows) (i : Nat) :
    (selectRow t i).regs.get .rcx = rowPtr s i := by
  change t.regs.get .r14 + BitVec.ofNat 64 (32 * i) = _
  rw [r.root, rootAddress, rowPtr, BitVec.ofNat_add, BitVec.add_assoc]

theorem AtRoot.checkKind (r : AtRoot s t rows) (g : TableRights s a)
    (i : Nat) (inside : i < rows.size) (delta : Val)
    (target : canonical (t.rip + 4#64 + 4#64 + 6#64 + delta) = true) :
    Run a t [⟨.lea .q .rcx (baseAddress .r14 (BitVec.ofNat 64 (32 * i))), 4⟩,
      ⟨.bin .cmp .q (.mem (baseAddress .rcx 0)) (.imm 1), 4⟩,
      ⟨.jcc .ne delta, 6⟩] (checkKind t i delta) ∧
    AtRoot s (checkKind t i delta) rows ∧
    (checkKind t i delta).regs.get .rcx = rowPtr s i ∧
    (checkKind t i delta).rip =
      if (recordAt rows i).kind = .bytes then t.rip + 14#64 else t.rip + 14#64 + delta := by
  have bound := r.table.bound
  have read : DataPermitted a ⟨false, (selectRow t i).regs.get .rcx + 0, 8⟩ := by
    simp only [r.cursor, show (0 : Val) = 0#64 from rfl, BitVec.add_zero]
    exact g.read (24 + 32 * i) (by omega)
  have move := run_lea a t .rcx .r14 (BitVec.ofNat 64 (32 * i)) 4 r.regs.live
  have check := run_test a (selectRow t i) .rcx 0 1 4 .ne delta move.live read target
  refine ⟨move.append check, (r.withCursor _).test .., r.cursor _, ?_⟩
  have kind := (r.table.row i inside).kind
  simp only [Discv5.ENRDecode.X86_64.checkKind, tested, compared, jumped, cmp_ne, r.cursor,
    show (0 : Val) = 0#64 from rfl, BitVec.add_zero]
  change (if t.mem.readSize .q (rowPtr s i) ≠ 1 then
    t.rip + 4#64 + 4#64 + 6#64 + delta else t.rip + 4#64 + 4#64 + 6#64) = _
  rw [kind]
  cases (recordAt rows i).kind <;> simp [BitVec.add_assoc]

end Discv5.ENRDecode.X86_64
