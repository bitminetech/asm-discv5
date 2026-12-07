import Models.Discv5RLPBytesARM64
import Proofs.Discv5RLPBytes
import Proofs.Discv5StoreBE
import Proofs.Discv5RLPHeaderARM64
import Proofs.Discv5CopyARM64Memory

set_option linter.unusedSimpArgs false

namespace Discv5.RLPBytes.ARM64

open Arm64 Discv5.Baseline
open Discv5.RLPHeader.ARM64 (add64 sub64 clz_width compare_hi)
open Discv5.RLPHeader (lengthBytes_bound lengthBytes_positive)

theorem decoded_image : words.map decode = instructions.map some := by decide +kernel

theorem fetch_at {base : Address} {memory : Memory} (loaded : ImageLoaded base memory)
    (i : Fin 32) : (program base).fetchMem memory (base + BitVec.ofNat 64 (4 * i.val)) =
      some instructions[i.val]! := by
  obtain ⟨alignment, executable, word⟩ := loaded i
  have unhooked (address : Address) : (program base).externAt? address = none := rfl
  simp only [Program.fetchMem, unhooked, Option.isSome_none, Bool.false_eq_true, ite_false,
    alignment, ne_eq, not_true_eq_false, executable, Bool.not_true, word]
  have atI := congrArg (fun codes : List (Option Instr) => codes[i.val]!) decoded_image
  simpa [getElem!_pos, show i.val < words.length from i.isLt,
    show i.val < instructions.length from i.isLt] using atI

theorem Preserves.refl (s : State) : Preserves s s := ⟨rfl, fun _ _ => rfl⟩

theorem Preserves.trans {a b c : State} (ab : Preserves a b) (bc : Preserves b c) : Preserves a c :=
  ⟨bc.ambient.trans ab.ambient, fun i untouched => (bc.registers i untouched).trans (ab.registers i untouched)⟩

theorem Preserves.running {a b : State} (pres : Preserves a b) (live : a.status = .Running) :
    b.status = .Running := (congrArg State.status pres.ambient).trans live

theorem Preserves.stack {a b : State} (pres : Preserves a b) : b.sp = a.sp :=
  show (preservedEnv b).sp = (preservedEnv a).sp from congrArg State.sp pres.ambient

theorem Preserves.link {a b : State} (pres : Preserves a b) : continuation b = continuation a := by
  simpa [continuation, State.readReg64, Reg.lr] using pres.registers 30#5 (by decide)

theorem Retires.trans {base : Address} {a b c : State} {xs ys : List Access}
    (first : Retires base a xs b) (second : Retires base b ys c) : Retires base a (xs ++ ys) c := by
  induction first with
  | done => exact second
  | next i live fetched member step frame memory rest ih =>
    exact .next i live fetched member step frame memory (ih second)

theorem Retires.preserves {base : Address} {a b : State} {trace : List Access}
    (run : Retires base a trace b) : Preserves a b := by
  induction run with
  | done => exact .refl _
  | next _ _ _ _ _ frame _ _ ih => exact frame.trans ih

theorem retire_at {base : Address} {s t : State} {event : Access}
    (loaded : ImageLoaded base s.mem) (live : s.status = .Running) (i : Fin 32)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * i.val))
    (obs : observe instructions[i.val]! s = event) (frame : Preserves s t)
    (memory : t.mem = applyWrite s.mem event) (step : (program base).evalInst instructions[i.val]! s = t) :
    Retires base s [event] t := by
  have fetched := fetch_at loaded i
  rw [← pc] at fetched
  have member : instructions[i.val]! ∈ instructions := by
    rw [getElem!_pos instructions i.val (show i.val < instructions.length from i.isLt)]
    exact List.getElem_mem i.isLt
  rw [← obs] at memory ⊢
  exact .next _ live fetched member step frame memory (.done _)

private def set (s : State) (r : BitVec 5) (v pc : Address) : State :=
  (s.writeReg64 (.gpr r) v).setPC pc

private def storePost (s : State) (byte : BitVec 8) (pc : Address) : State :=
  set (s.setMem (s.mem.write8 (s.readReg64 .x0) byte)) 0 (s.readReg64 .x0 + 1) pc

private theorem set_frame {s : State} {r : BitVec 5} {v pc : Address}
    (writable : r.toNat < 8) : Preserves s (set s r v pc) := by
  refine ⟨rfl, ?_⟩
  intro i untouched
  have notDest : i ≠ r := by
    rintro rfl
    omega
  have general : r ≠ 31#5 := fun eq => by subst r; exact (by decide : ¬(31#5).toNat < 8) writable
  simp [set, State.setPC, State.writeReg64, RegFile.read, RegFile.write, notDest, general]

private theorem store_frame (s : State) (byte : BitVec 8) (pc : Address) :
    Preserves s (storePost s byte pc) :=
  (show Preserves s (s.setMem (s.mem.write8 (s.readReg64 .x0) byte)) from
    ⟨rfl, fun _ _ => rfl⟩).trans (set_frame (by decide))

private theorem linear {base : Address} {s : State} (loaded : ImageLoaded base s.mem) (live : s.status = .Running)
    (i : Fin 32) (r : BitVec 5) (v next : Address) (ok : r.toNat < 8)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * i.val))
    (plain : observe instructions[i.val]! s = ⟨s.pc, none, none⟩)
    (exec : (program base).evalInst instructions[i.val]! s = set s r v next) :
    Retires base s [⟨base + BitVec.ofNat 64 (4 * i.val), none, none⟩] (set s r v next) := by
  refine retire_at loaded live i pc ?_ (set_frame ok) rfl exec
  rw [plain, pc]

private theorem eval_store (base : Address) (s : State) (source : Reg)
    (writable : s.mem.canWrite (s.readReg64 .x0) 1 = true) :
    (program base).evalInst (.str .B8 source (.PostIndex .x0 1)) s =
      storePost s ((s.readReg64 source).truncate 8) (s.pc + 4#64) := by
  change (if !s.mem.canWrite (s.readReg64 .x0) 1 then _ else _) = _
  rw [writable]
  rfl

private theorem store_at {base : Address} {s : State} (loaded : ImageLoaded base s.mem) (live : s.status = .Running)
    (i : Fin 32) (source : Reg)
    (instruction : instructions[i.val]! = .str .B8 source (.PostIndex .x0 1))
    (pc : s.pc = base + BitVec.ofNat 64 (4 * i.val)) (next : Address) (advance : s.pc + 4#64 = next)
    (writable : s.mem.canWrite (s.readReg64 .x0) 1 = true)
    (dst : Address) (dstEq : s.readReg64 .x0 = dst) (value : BitVec 8)
    (valueEq : (s.readReg64 source).truncate 8 = value) :
    Retires base s [⟨base + BitVec.ofNat 64 (4 * i.val), none, some (dst, value)⟩]
      (storePost s value next) := by
  refine retire_at loaded live i pc ?_ (store_frame _ _ _) ?_ ?_
  · rw [instruction]
    change Access.mk s.pc none (some (s.readReg64 .x0, (s.readReg64 source).truncate 8)) = _
    rw [pc, dstEq, valueEq]
  · change s.mem.write8 (s.readReg64 .x0) value = s.mem.write8 dst value
    rw [dstEq]
  · rw [instruction, eval_store base s source writable, advance, valueEq]

private theorem property_stable {m : Memory} {a w : Address} {byte : BitVec 8}
    (independent : a ≠ w) : (m.write8 w byte).cells a = m.cells a := by
  simp [Memory.write8, independent]

private theorem unchanged_perm (m : Memory) (a : Address) (byte : BitVec 8) (q : Address) :
    (m.write8 a byte).perm q = m.perm q := by
  by_cases eq : q = a
  · subst q
    simp only [Memory.perm, Memory.write8, Memory.rawPerm]
    cases h : m.cells a with
    | none => simp [h]
    | some p => cases p with
      | mk perm val => cases perm <;> simp [h, Perm.rwx]
  · simp [Memory.perm, property_stable eq]

private theorem write_preserves_permissions (m : Memory) (a : Address) (byte : BitVec 8)
    (p : Option Perm → Bool) (atAddr : Address) (n : Nat) :
    (m.write8 a byte).allPerm p atAddr n = m.allPerm p atAddr n := by
  induction n generalizing atAddr with
  | zero => rfl
  | succ n ih => simp only [Memory.allPerm, unchanged_perm, ih]

private theorem store_canWrite (s : State) (byte : BitVec 8) (pc a : Address) :
    (storePost s byte pc).mem.canWrite a 1 = s.mem.canWrite a 1 :=
  write_preserves_permissions s.mem _ byte _ a 1

private theorem code_address {base : Address} (fit : (⟨base,128⟩ : Region).Valid)
    (i : Nat) (small : i < 128) : (⟨base,128⟩ : Region).Contains (base + BitVec.ofNat 64 i) := by
  change base.toNat + 128 ≤ 2^64 at fit
  simp only [Region.Contains, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : i < 2^64),
    Nat.mod_eq_of_lt (by omega : base.toNat + i < 2^64)]
  omega

private theorem image_after_store {base : Address} {s : State} (loaded : ImageLoaded base s.mem)
    (fit : (⟨base,128⟩ : Region).Valid) (disjoint : ¬ (⟨base,128⟩ : Region).Contains (s.readReg64 .x0))
    (byte : BitVec 8) (pc : Address) : ImageLoaded base (storePost s byte pc).mem := by
  intro i
  obtain ⟨align, exec, word⟩ := loaded i
  let x := base + BitVec.ofNat 64 (4 * i.val)
  have neq (j : Nat) (hj : j < 4) : x + BitVec.ofNat 64 j ≠ s.readReg64 .x0 := by
    intro bad
    apply disjoint
    rw [← bad, show x = base + BitVec.ofNat 64 (4 * i.val) from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact code_address fit (4 * i.val + j) (by omega)
  refine ⟨align, (write_preserves_permissions s.mem _ byte _ x 4).trans exec, ?_⟩
  have same (j : Fin 4) : (s.mem.write8 (s.readReg64 .x0) byte).read8 (x + BitVec.ofNat 64 j.val) =
      s.mem.read8 (x + BitVec.ofNat 64 j.val) := by
    simp only [Memory.read8, property_stable (neq j.val j.isLt)]
  change (s.mem.write8 (s.readReg64 .x0) byte).read32 x = words[i.val]!
  unfold Memory.read32
  have a0 : (s.mem.write8 (s.readReg64 .x0) byte).read8 (x + 0#64) = s.mem.read8 (x + 0#64) := same 0
  have a1 : (s.mem.write8 (s.readReg64 .x0) byte).read8 (x + 1#64) = s.mem.read8 (x + 1#64) := same 1
  have a2 : (s.mem.write8 (s.readReg64 .x0) byte).read8 (x + 2#64) = s.mem.read8 (x + 2#64) := same 2
  have a3 : (s.mem.write8 (s.readReg64 .x0) byte).read8 (x + 3#64) = s.mem.read8 (x + 3#64) := same 3
  rw [a0, a1, a2, a3]
  exact word


private theorem branch {base : Address} {s : State} (loaded : ImageLoaded base s.mem)
    (live : s.status = .Running) (i : Fin 32) (pc : s.pc = base + BitVec.ofNat 64 (4 * i.val))
    (next : Address) (plain : observe instructions[i.val]! s = ⟨s.pc, none, none⟩)
    (exec : (program base).evalInst instructions[i.val]! s = s.setPC next) :
    Retires base s [⟨base + BitVec.ofNat 64 (4 * i.val), none, none⟩] (s.setPC next) := by
  exact retire_at (t := s.setPC next) loaded live i pc (by rw [plain, pc]) ⟨rfl, fun _ _ => rfl⟩ rfl exec

private theorem add_offset (base : Address) (a b : Nat) :
    base + BitVec.ofNat 64 a + BitVec.ofNat 64 b = base + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

@[local simp] private theorem set_pc (s : State) (r : BitVec 5) (v pc : Address) :
    (set s r v pc).pc = pc := rfl

@[local simp] private theorem set_memory (s : State) (r : BitVec 5) (v pc : Address) :
    (set s r v pc).mem = s.mem := rfl

@[local simp] private theorem set_status (s : State) (r : BitVec 5) (v pc : Address) :
    (set s r v pc).status = s.status := rfl

private theorem set_read {s : State} {r q : BitVec 5} {value pc : Address}
    (rw : r ≠ 31#5) (qr : q ≠ 31#5) :
    (set s r value pc).readReg64 (.gpr q) = if q = r then value else s.readReg64 (.gpr q) := by
  simp [set, State.setPC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, rw, qr]

private theorem output_address {s : State} (entry : Entry s) {offset : Nat} (inside : offset < (output s).size) :
    (output s).Contains ((output s).base + BitVec.ofNat 64 offset) := by
  have valid := entry.outputExtent
  change (output s).base.toNat + (output s).size ≤ 2 ^ 64 at valid
  simp only [Region.Contains, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : offset < 2^64),
    Nat.mod_eq_of_lt (by omega : (output s).base.toNat + offset < 2^64)]
  omega

private def writeLoan (base p : Address) (m : Memory) (n : Nat) : Prop :=
  ∀ j < n, m.canWrite (p + BitVec.ofNat 64 j) 1 = true ∧
    ¬ (⟨base,128⟩ : Region).Contains (p + BitVec.ofNat 64 j)

private theorem entry_loan {s : State} (entry : Entry s) :
    writeLoan s.pc (output s).base s.mem (output s).size := by
  intro j hj
  exact ⟨entry.writable j hj, fun inside =>
    entry.codeDisjoint _ inside (output_address entry hj)⟩

private theorem loan_tail {base : Address} {s : State} {byte : BitVec 8} {next : Address} {n : Nat}
    (grant : writeLoan base (s.readReg64 .x0) s.mem (n + 1)) :
    writeLoan base (s.readReg64 .x0 + 1#64) (storePost s byte next).mem n := by
  intro j hj
  rw [store_canWrite, BitVec.add_assoc, ← show BitVec.ofNat 64 (j + 1) =
    1#64 + BitVec.ofNat 64 j from by rw [Nat.add_comm, BitVec.ofNat_add]]
  exact grant (j + 1) (by omega)

private theorem set_of_pc (s : State) (r : BitVec 5) (v pc : Address) (atPC : s.pc + 4#64 = pc) :
    (s.writeReg64 (.gpr r) v).advancePC = set s r v pc := by
  unfold State.advancePC set State.setPC
  change _ = _
  have h : (s.writeReg64 (.gpr r) v).pc = s.pc := rfl
  rw [h, atPC]

private theorem plus_imm (base : Address) (s : State) (r source : BitVec 5) (imm : BitVec 12)
    (pc : Address) (atPC : s.pc + 4#64 = pc) :
    (program base).evalInst (.addSubImm .W64 .ADD (.gpr r) (.gpr source) imm false) s =
      set s r (s.readReg64 (.gpr source) + imm.zeroExtend 64) pc := by
  have eq := add64 (s.readReg64 (.gpr source)) (imm.zeroExtend 64)
  change (AddWithCarry64 (s.readReg64 (.gpr source)) (imm.zeroExtend 64) false).1 = _ at eq
  change (s.writeReg64 (.gpr r)
    (AddWithCarry64 (s.readReg64 (.gpr source)) (imm.zeroExtend 64) false).1).advancePC = _
  rw [eq]
  exact set_of_pc _ _ _ _ atPC




private theorem loop {base : Address} {s : State} (loaded : ImageLoaded base s.mem)
    (live : s.status = .Running) (fit : (⟨base,128⟩ : Region).Valid) (n : Nat) (bound : n ≤ 8)
    (pc : s.pc = (if n = 0 then base + 104#64 else base + 88#64))
    (count : s.readReg64 .x5 = Discv5.StoreBE.bitCount n)
    (grant : writeLoan base (s.readReg64 .x0) s.mem n) :
    ∃ t, Retires base s (loopTrace base (s.readReg64 .x0) (s.readReg64 .x1) n) t ∧
      t.pc = base + 104#64 ∧ t.readReg64 .x0 = s.readReg64 .x0 + BitVec.ofNat 64 n ∧
      t.readReg64 .x2 = s.readReg64 .x2 ∧ t.readReg64 (.gpr 7) = s.readReg64 (.gpr 7) ∧ ImageLoaded base t.mem := by
  induction n generalizing s with
  | zero =>
    exact ⟨s, .done s, pc, (BitVec.add_zero _).symm, rfl, rfl, loaded⟩
  | succ n ih =>
    let reduced := Discv5.StoreBE.bitCount n
    let byte := Discv5.StoreBE.byteAt (s.readReg64 .x1) n
    let p := s.readReg64 .x0
    let s1 := set s 5 reduced (base + 92)
    have headPC : s.pc = base + 88#64 := by simpa using pc
    have dec : Discv5.StoreBE.bitCount (n + 1) - 8#64 = reduced := Discv5.StoreBE.decrement_count n
    have e1 : Retires base s [⟨base + 88, none, none⟩] s1 := by
      apply linear loaded live 22 5 reduced (base + 92) (by decide) headPC rfl
      change (program base).evalInst (.addSubImm .W64 .SUB .x5 .x5 8 false) s = s1
      have difference := sub64 (s.readReg64 .x5) 8#64
      change (AddWithCarry64 (s.readReg64 .x5) (18446744073709551607#64) true).1 = _ at difference
      change (s.writeReg64 .x5 ((AddWithCarry64 (s.readReg64 .x5) 18446744073709551607#64 true).1)).advancePC = s1
      rw [difference, count, dec]
      unfold s1 set State.advancePC State.setPC
      have pcWith : (s.writeReg64 .x5 reduced).pc = s.pc := rfl
      rw [pcWith, headPC, add_offset base 88 4]
      rfl
    let shifted := s.readReg64 .x1 >>> (reduced.toNat % 64)
    let s2 := set s1 6 shifted (base + 96)
    have p2 : s2.readReg64 .x0 = p := rfl
    have e2 : Retires base s1 [⟨base + 92, none, none⟩] s2 := by
      apply linear (s := s1) loaded live 23 6 shifted (base + 96) (by decide) rfl rfl
      change (s1.writeReg64 .x6 shifted).advancePC = s2
      unfold s2 set State.advancePC State.setPC
      have atPC : (s1.writeReg64 .x6 shifted).pc = base + 92#64 := rfl
      rw [atPC, add_offset base 92 4]
      rfl
    have value : (s2.readReg64 .x6).truncate 8 = byte := by
      change shifted.truncate 8 = _
      exact Discv5.StoreBE.shifted_byte (s.readReg64 .x1) n (by omega)
    have permit : s2.mem.canWrite (s2.readReg64 .x0) 1 = true := by
      rw [p2]
      simpa [p] using (grant 0 (by omega)).1
    have disjoint : ¬ (⟨base,128⟩ : Region).Contains (s2.readReg64 .x0) := by
      rw [p2]
      simpa [p] using (grant 0 (by omega)).2
    let s3 := storePost s2 byte (base + 100)
    have e3 : Retires base s2 [⟨base + 96, none, some (p,byte)⟩] s3 :=
      store_at (s := s2) loaded live 24 .x6 rfl rfl (base + 100) (add_offset base 96 4) permit p p2 byte value
    have loaded3 := image_after_store (s := s2) loaded fit disjoint byte (base + 100)
    have g3 : s3.readReg64 .x5 = reduced := rfl
    have pc3 : s3.pc = base + 100#64 := rfl
    let next := if n = 0 then base + 104#64 else base + 88#64
    let s4 := s3.setPC next
    have e4 : Retires base s3 [⟨base + 100, none, none⟩] s4 := by
      apply branch (s := s3) loaded3 live 25 rfl next rfl
      change (if (s3.readReg64 .x5 == 0#64) != true
        then s3.setPC (s3.pc + (-12 : BitVec 64)) else s3.advancePC) = s4
      have empty := Discv5.StoreBE.count_zero_iff n (by omega)
      by_cases hz : n = 0
      · have h := empty.mpr hz
        simp [g3, reduced, h, next, hz, s4, pc3, State.advancePC, State.setPC, BitVec.add_assoc]
      · have h : Discv5.StoreBE.bitCount n ≠ 0#64 := fun z => hz (empty.mp z)
        simp [g3, reduced, h, next, hz, s4, pc3, State.advancePC, State.setPC, BitVec.add_assoc]
    have all := e1.trans (e2.trans (e3.trans e4))
    have ptr : s4.readReg64 .x0 = p + 1#64 := by change s2.readReg64 .x0 + 1#64 = _; rw [p2]
    have w4 : writeLoan base (s4.readReg64 .x0) s4.mem n := by
      rw [ptr]
      exact loan_tail (s := s2) (by rw [p2]; exact grant)
    obtain ⟨t, tail, ret, out, size, source, loadedT⟩ := ih (s := s4) loaded3 live (by omega) rfl g3 w4
    have len : s4.readReg64 .x1 = s.readReg64 .x1 := rfl
    rw [ptr, len] at tail
    refine ⟨t, all.trans tail, ret, ?_, size, source, loadedT⟩
    rw [out, ptr, add_offset p 1 n, Nat.add_comm]

private theorem load_byte (base : Address) (s : State) (allowed : s.mem.canRead (s.readReg64 (.gpr 7)) 1 = true) :
    (program base).evalInst (.ldr .W32 .B8 false .x3 (.PostIndex (.gpr 7) 1)) s =
      set (s.writeReg64 (.gpr 7) (s.readReg64 (.gpr 7) + 1#64)) 3
        ((s.mem.read8 (s.readReg64 (.gpr 7))).zeroExtend 64) (s.pc + 4#64) := by
  change (if !s.mem.canRead (s.readReg64 (.gpr 7)) 1 then _ else _) = _
  rw [allowed]
  simp only [Bool.not_true, Bool.false_eq_true, if_false, Memory.readSized]
  simp [set, State.writeReg, State.advancePC, State.setPC,
    BitVec.truncate_eq_setWidth, BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le]
  rfl

private theorem before_copy_grant {base : Address} {s : State} {n : Nat}
    (grant : writeLoan base (dst s) s.mem (n + 1)) :
    s.mem.canWrite (dst s) 1 = true ∧ ¬ (⟨base,128⟩ : Region).Contains (dst s) := by
  simpa using grant 0 (by omega)

private theorem source_after_write (m : Memory) (dst source : Address) (byte : BitVec 8) (n : Nat)
    (apart : ∀ i < n, source + BitVec.ofNat 64 i ≠ dst) :
    readBytes (m.write8 dst byte) source n = readBytes m source n := by
  induction n generalizing source with
  | zero => rfl
  | succ n ih =>
    have at0 : source ≠ dst := by simpa using apart 0 (by omega)
    have atRest (i : Nat) (hi : i < n) : source + 1#64 + BitVec.ofNat 64 i ≠ dst := by
      rw [add_offset source 1 i]
      exact apart (1 + i) (by omega)
    have head : (m.write8 dst byte).read8 source = m.read8 source := by
      simp [Memory.read8, property_stable at0]
    change (m.write8 dst byte).read8 source :: readBytes (m.write8 dst byte) (source + 1#64) n =
      m.read8 source :: readBytes m (source + 1#64) n
    rw [head, ih (source + 1#64) atRest]

private theorem copy_loop {base : Address} {s : State} (n : Nat)
    (loaded : ImageLoaded base s.mem) (live : s.status = .Running)
    (fit : (⟨base,128⟩ : Region).Valid) (pc : s.pc = base + 104#64)
    (count : length s = BitVec.ofNat 64 n) (bound : n < 2^64)
    (grant : writeLoan base (dst s) s.mem n)
    (readable : ∀ i < n, s.mem.canRead (s.readReg64 (.gpr 7) + BitVec.ofNat 64 i) 1 = true)
    (apart : ∀ i < n, ∀ j < n,
      s.readReg64 (.gpr 7) + BitVec.ofNat 64 i ≠ dst s + BitVec.ofNat 64 j) :
    ∃ t, Retires base s (copyTrace base (dst s) (s.readReg64 (.gpr 7))
      (readBytes s.mem (s.readReg64 (.gpr 7)) n)) t ∧
      t.pc = continuation s ∧ dst t = dst s + BitVec.ofNat 64 n := by
  induction n generalizing s with
  | zero =>
    let u := s.setPC (base + 124#64)
    have run : Retires base s [plain base 104] u := by
      apply branch loaded live 26 pc _ rfl
      change (program base).evalInst (.cbz .W64 false .x2 20) s = u
      rw [show (program base).evalInst (.cbz .W64 false .x2 20) s =
        if length s = 0#64 then s.setPC (s.pc + 20#64) else s.advancePC from by
          simp [Program.evalInst, execInstWithSvc, State.readReg, length]]
      simp [count, u, pc, BitVec.add_assoc]
    have last : Retires base u [plain base 124] (u.setPC (continuation s)) :=
      branch (s := u) loaded live 31 rfl _ rfl rfl
    exact ⟨_, run.trans last, rfl, by exact (BitVec.add_zero _).symm⟩
  | succ n ih =>
    let source := s.readReg64 (.gpr 7)
    let target := dst s
    let byte := s.mem.read8 source
    let u := s.setPC (base + 108#64)
    have nz : length s ≠ 0#64 := by
      intro h
      have bits := congrArg BitVec.toNat (count.symm.trans h)
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound] at bits
    have r0 : Retires base s [plain base 104] u := by
      apply branch loaded live 26 pc _ rfl
      change (program base).evalInst (.cbz .W64 false .x2 20) s = u
      rw [show (program base).evalInst (.cbz .W64 false .x2 20) s =
        if length s = 0#64 then s.setPC (s.pc + 20#64) else s.advancePC from by
          simp [Program.evalInst, execInstWithSvc, State.readReg, length]]
      simp [nz, u, pc, State.advancePC, State.setPC, BitVec.add_assoc]
    let v := set (u.writeReg64 (.gpr 7) (source + 1#64)) 3 (byte.zeroExtend 64) (base + 112#64)
    have permit : u.mem.canRead (u.readReg64 (.gpr 7)) 1 = true := by
      simpa [u, State.setPC] using readable 0 (by omega)
    have r1 : Retires base u [read base 108 source] v := by
      refine retire_at (s := u) loaded live 27 rfl rfl ?_ rfl ?_
      · exact (show Preserves u (set u 7 (source + 1#64) u.pc) from set_frame (by decide)).trans
          (set_frame (by decide))
      · change (program base).evalInst (.ldr .W32 .B8 false .x3 (.PostIndex (.gpr 7) 1)) u = v
        rw [load_byte _ _ permit]
        exact congrArg (set (u.writeReg64 (.gpr 7) (source + 1#64)) 3 (byte.zeroExtend 64))
          (add_offset base 108 4)
    have w := before_copy_grant grant
    let wstate := storePost v byte (base + 116#64)
    have r2 : Retires base v [write base 112 target byte] wstate :=
      store_at (s := v) loaded live 28 .x3 rfl rfl _ (add_offset base 112 4) w.1 target rfl byte (by
        change (byte.zeroExtend 64).truncate 8 = byte
        simp [BitVec.zeroExtend, BitVec.truncate_eq_setWidth, BitVec.setWidth_setWidth_of_le])
    have loadedW := image_after_store (s := v) loaded fit w.2 byte (base + 116#64)
    let x := set wstate 2 (BitVec.ofNat 64 n) (base + 120#64)
    have minus : length wstate - 1#64 = BitVec.ofNat 64 n := by
      change length s - BitVec.ofNat 64 1 = _
      rw [count, BitVec.ofNat_add,
        BitVec.add_sub_cancel]
    have r3 : Retires base wstate [plain base 116] x := by
      apply linear (s := wstate) loadedW live 29 2 (BitVec.ofNat 64 n) _ (by decide) rfl rfl
      change (wstate.writeReg64 .x2 ((evalAddSub .W64 .SUB (length wstate) 1#64 none).1)).advancePC = x
      rw [sub64, minus]
      exact set_of_pc _ _ _ _ (add_offset base 116 4)
    let next := x.setPC (base + 104#64)
    have r4 : Retires base x [plain base 120] next := by
      apply branch (s := x) loadedW live 30 rfl _ rfl
      change x.setPC (base + 120#64 + (-16#64)) = next
      simp [next, BitVec.add_assoc]
    have dstNext : dst next = target + 1#64 := rfl
    have srcNext : next.readReg64 (.gpr 7) = source + 1#64 := rfl
    have memNext : next.mem = s.mem.write8 target byte := rfl
    have loan : writeLoan base (dst next) next.mem n := by
      rw [dstNext]
      exact loan_tail (s := v) (byte := byte) (next := base + 116#64) grant
    have readNext (i : Nat) (hi : i < n) :
        next.mem.canRead (next.readReg64 (.gpr 7) + BitVec.ofNat 64 i) 1 = true := by
      rw [srcNext, memNext]
      unfold Memory.canRead
      rw [write_preserves_permissions, add_offset source 1 i]
      have distinct : source + BitVec.ofNat 64 (1 + i) ≠ target := by
        simpa [source, target] using apart (1 + i) (by omega) 0 (by omega)
      simp only [Memory.allNoLazyFree, Memory.isLazyFree, property_stable distinct]
      exact readable (1 + i) (by omega)
    have apartNext (i : Nat) (hi : i < n) (j : Nat) (hj : j < n) :
        next.readReg64 (.gpr 7) + BitVec.ofNat 64 i ≠ dst next + BitVec.ofNat 64 j := by
      rw [srcNext, dstNext, add_offset source 1 i, add_offset target 1 j]
      exact apart (1 + i) (by omega) (1 + j) (by omega)
    obtain ⟨t, tail, ret, out⟩ := ih (s := next) loadedW live rfl rfl (by omega) loan readNext apartNext
    rw [srcNext, dstNext, memNext, source_after_write _ _ _ _ _ (fun i hi => by
      rw [add_offset source 1 i]
      simpa [source, target] using apart (1 + i) (by omega) 0 (by omega))] at tail
    have run := r0.trans (r1.trans (r2.trans (r3.trans (r4.trans tail))))
    exact ⟨t, by simpa [copyTrace, Discv5.Copy.ARM64.readBytes, source, target, byte] using run,
      ret.trans (show continuation next = continuation s from rfl),
      by rw [out, dstNext, add_offset target 1 n, Nat.add_comm]⟩

private theorem long_init {base : Address} {u : State} (loaded : ImageLoaded base u.mem)
    (live : u.status = .Running) (upc : u.pc = base + 56#64)
    (same : u.readReg64 .x1 = length u) :
    ∃ t, Retires base u (noWrite base [56,60,64,68,72,76]) t ∧ t.pc = base + 80#64 ∧
      t.mem = u.mem ∧ dst t = dst u ∧ length t = length u ∧
      t.readReg64 .x1 = length u ∧ t.readReg64 (.gpr 7) = u.readReg64 (.gpr 7) ∧
      t.readReg64 .x3 = BitVec.ofNat 64 (lengthBytes (length u)) + 183#64 ∧
      t.readReg64 .x4 = BitVec.ofNat 64 (lengthBytes (length u)) := by
  let l := length u
  let bitlen := Discv5.LogDistance.bitLength l
  let zeros := BitVec.ofNat 64 (countLeadingZeros l)
  let rounded := BitVec.ofNat 64 (bitlen + 7)
  let needed := BitVec.ofNat 64 (lengthBytes l)
  let u1 := set u 3 zeros (base + 60)
  have e1 : Retires base u [⟨base + 56, none, none⟩] u1 := by
    apply linear loaded live 14 3 zeros (base + 60) (by decide) upc rfl
    have lu : u.readReg64 .x1 = l := same
    change (u.writeReg64 .x3 (BitVec.ofNat 64 (countLeadingZeros (u.readReg64 .x1)))).advancePC = u1
    rw [lu]
    exact set_of_pc _ _ _ _ (by rw [upc]; exact add_offset base 56 4)
  let u2 := set u1 4 64 (base + 64)
  have e2 : Retires base u1 [⟨base + 60, none, none⟩] u2 := by
    apply linear (s := u1) loaded live 15 4 64 (base + 64) (by decide) rfl rfl
    exact set_of_pc _ _ _ _ (add_offset base 60 4)
  let u3 := set u2 4 (BitVec.ofNat 64 bitlen) (base + 68)
  have bound : bitlen ≤ 64 := Discv5.LogDistance.bitLength_bound l 64
  have e3 : Retires base u2 [⟨base + 64, none, none⟩] u3 := by
    apply linear (s := u2) loaded live 16 4 (BitVec.ofNat 64 bitlen) (base + 68) (by decide) rfl rfl
    change (program base).evalInst (.addSubShift .W64 .SUB .x4 .x4 .x3 .LSL 0) u2 = u3
    simp only [Program.evalInst, execInstWithSvc, execAddSubShift, State.readReg, shiftVal, shift64,
      Nat.zero_mod, BitVec.shiftLeft_zero, State.writeReg]
    change (u2.writeReg64 .x4 ((AddWithCarry64 (64#64) (~~~zeros) true).1)).advancePC = u3
    have eq := sub64 (64#64) zeros
    change (AddWithCarry64 (64#64) (~~~zeros) true).1 = _ at eq
    have arithmetic : 64#64 - zeros = BitVec.ofNat 64 bitlen := by
      change BitVec.ofNat 64 64 - BitVec.ofNat 64 (countLeadingZeros l) = _
      rw [clz_width, BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) (by omega)]
      change BitVec.ofNat 64 (64 - (64 - bitlen)) = _
      rw [show 64 - (64 - bitlen) = bitlen by omega]
    rw [eq, arithmetic]
    exact set_of_pc _ _ _ _ (add_offset base 64 4)
  let u4 := set u3 4 rounded (base + 72)
  have e4 : Retires base u3 [⟨base + 68, none, none⟩] u4 := by
    apply linear (s := u3) loaded live 17 4 rounded (base + 72) (by decide) rfl rfl
    have eq := plus_imm base u3 4 4 7 (base + 72) (add_offset base 68 4)
    change (program base).evalInst (.addSubImm .W64 .ADD .x4 .x4 7 false) u3 =
      set u3 4 (BitVec.ofNat 64 bitlen + BitVec.ofNat 64 7) (base + 72) at eq
    rw [← BitVec.ofNat_add] at eq
    exact eq
  let u5 := set u4 4 needed (base + 76)
  have e5 : Retires base u4 [⟨base + 72, none, none⟩] u5 := by
    apply linear (s := u4) loaded live 18 4 needed (base + 76) (by decide) rfl rfl
    have shift : rounded >>> 3 = needed := by
      apply BitVec.eq_of_toNat_eq
      simp only [rounded, needed, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (show bitlen + 7 < 2^64 by omega),
        Nat.mod_eq_of_lt (show lengthBytes l < 2^64 by have h : lengthBytes l ≤ 8 := lengthBytes_bound l; omega),
        Nat.shiftRight_eq_div_pow]
      rfl
    change (u4.writeReg64 .x4 (rounded >>> 3)).advancePC = u5
    rw [shift]
    exact set_of_pc _ _ _ _ (add_offset base 72 4)
  let t := set u5 3 (needed + 183#64) (base + 80)
  have e6 : Retires base u5 [⟨base + 76, none, none⟩] t := by
    apply linear (s := u5) loaded live 19 3 (needed + 183#64) (base + 80) (by decide) rfl rfl
    exact plus_imm base u5 3 4 183 (base + 80) (add_offset base 76 4)
  exact ⟨t, e1.trans (e2.trans (e3.trans (e4.trans (e5.trans e6)))), rfl, rfl, rfl, rfl, same, rfl, rfl, rfl⟩

theorem retired_memory {base : Address} {s t : State} {trace : List Access}
    (run : Retires base s trace t) : t.mem = trace.foldl applyWrite s.mem := by
  induction run with
  | done => rfl
  | next _ _ _ _ _ _ memory _ ih =>
    exact ih.trans (by rw [memory]; rfl)

theorem length_writes (base p : Address) (value : BitVec 64) (n : Nat) (m : Memory) :
    (loopTrace base p value n).foldl applyWrite m = m.writeBytes p (Discv5.StoreBE.encode value n) := by
  induction n generalizing p m with
  | zero => rfl
  | succ n ih =>
    simp only [loopTrace, List.foldl_append, List.foldl_cons, List.foldl_nil, noWrite, List.map_cons,
      List.map_nil, plain, write, applyWrite, Discv5.StoreBE.encode, Memory.writeBytes]
    exact ih _ _

theorem copy_writes (base p q : Address) (bytes : List (BitVec 8)) (m : Memory) :
    (copyTrace base p q bytes).foldl applyWrite m = m.writeBytes p bytes := by
  induction bytes generalizing p q m with
  | nil => rfl
  | cons b tail ih =>
    simp only [copyTrace, List.foldl_append, List.foldl_cons, List.foldl_nil, plain, read, write,
      applyWrite, Memory.writeBytes]
    exact ih _ _ _

theorem header_writes (base p : Address) (value : BitVec 64) (m : Memory) :
    (headerTrace base p value).foldl applyWrite m = m.writeBytes p (header value) := by
  by_cases small : value.toNat ≤ 55 <;>
    simp [headerTrace, small, header, Discv5.RLPHeader.reference, Discv5.RLPHeader.payload,
      noWrite, plain, write, applyWrite, Memory.writeBytes, length_writes]

private theorem short_mark (value : BitVec 64) (small : value.toNat ≤ 55) :
    (value + 128#64).truncate 8 = Discv5.RLPHeader.prefixByte value 0x80#64 := by
  rw [show Discv5.RLPHeader.prefixByte value 0x80#64 = BitVec.ofNat 8 (128 + value.toNat) from if_pos small]
  rw [BitVec.truncate_eq_setWidth, BitVec.setWidth_add _ _ (by decide), BitVec.ofNat_add, BitVec.add_comm]
  rfl

private theorem long_mark (value : BitVec 64) (large : ¬ value.toNat ≤ 55) :
    (BitVec.ofNat 64 (lengthBytes value) + 183#64).truncate 8 =
      Discv5.RLPHeader.prefixByte value 0x80#64 := by
  rw [show Discv5.RLPHeader.prefixByte value 0x80#64 = BitVec.ofNat 8 (183 + lengthBytes value) from if_neg large]
  change (BitVec.ofNat 64 (lengthBytes value) + BitVec.ofNat 64 183).setWidth 8 = _
  rw [← BitVec.ofNat_add, BitVec.setWidth_ofNat_of_le (by decide), Nat.add_comm]

private theorem emit_header {base : Address} {s : State}
    (loaded : ImageLoaded base s.mem) (live : s.status = .Running) (fit : (⟨base,128⟩ : Region).Valid)
    (pc : s.pc = (if (length s).toNat ≤ 55 then base + 44#64 else base + 56#64))
    (same : s.readReg64 .x1 = length s) (grant : writeLoan base (dst s) s.mem (header (length s)).length) :
    ∃ t, Retires base s (headerTrace base (dst s) (length s)) t ∧
      t.pc = base + 104#64 ∧ dst t = dst s + BitVec.ofNat 64 (header (length s)).length ∧
      length t = length s ∧ t.readReg64 (.gpr 7) = s.readReg64 (.gpr 7) ∧
      ImageLoaded base t.mem := by
  let value := length s
  let p := dst s
  let mark := Discv5.RLPHeader.prefixByte value 0x80#64
  by_cases small : value.toNat ≤ 55
  · have size : (header value).length = 1 := by rw [header_length, if_pos small]
    have atPC : s.pc = base + 44#64 := by simpa [value, small] using pc
    let u := set s 3 (value + 128#64) (base + 48#64)
    have a : Retires base s [plain base 44] u := by
      apply linear loaded live 11 3 (value + 128#64) _ (by decide) atPC rfl
      have v := plus_imm base s 3 1 128 (base + 48#64) (by rw [atPC]; exact add_offset base 44 4)
      change (program base).evalInst (.addSubImm .W64 .ADD .x3 .x1 128 false) s =
        set s 3 (s.readReg64 .x1 + 128#64) (base + 48#64) at v
      rwa [same] at v
    have initial : s.mem.canWrite p 1 = true ∧ ¬(⟨base,128⟩ : Region).Contains p := by
      simpa [p] using grant 0 (by change 0 < (header value).length; omega)
    let v := storePost u mark (base + 52#64)
    have b : Retires base u [write base 48 p mark] v :=
      store_at (s := u) loaded live 12 .x3 rfl rfl _ (add_offset base 48 4) initial.1 p rfl mark
        (short_mark value small)
    have loadedV := image_after_store (s := u) loaded fit initial.2 mark (base + 52#64)
    let t := v.setPC (base + 104#64)
    have c : Retires base v [plain base 52] t := by
      apply branch (s := v) loadedV live 13 rfl _ rfl
      change v.setPC (base + 52#64 + 52#64) = t
      simp [t, BitVec.add_assoc]
    refine ⟨t, by simpa [headerTrace, value, small] using a.trans (b.trans c), rfl, ?_, rfl, rfl, loadedV⟩
    change dst s + 1#64 = dst s + BitVec.ofNat 64 (header value).length
    rw [size]
  · have atPC : s.pc = base + 56#64 := by simpa [value, small] using pc
    obtain ⟨u, init, here, mem, ptr, len, lenWork, source, reg, width⟩ := long_init loaded live atPC same
    let n := lengthBytes value
    have size : (header value).length = n + 1 := by rw [header_length, if_neg small]
    have initial : u.mem.canWrite (dst u) 1 = true ∧ ¬(⟨base,128⟩ : Region).Contains (dst u) := by
      rw [ptr, mem]
      simpa [p] using grant 0 (by change 0 < (header value).length; omega)
    have loadedU : ImageLoaded base u.mem := mem ▸ loaded
    have liveU := init.preserves.running live
    let v := storePost u mark (base + 84#64)
    have a : Retires base u [write base 80 p mark] v := by
      apply store_at loadedU liveU 20 .x3 rfl here _ (by rw [here]; exact add_offset base 80 4)
        initial.1 p ptr mark
      rw [reg]
      exact long_mark value small
    have loadedV := image_after_store loadedU fit initial.2 mark (base + 84#64)
    let w := set v 5 (Discv5.StoreBE.bitCount n) (base + 88#64)
    have b : Retires base v [plain base 84] w := by
      apply linear (s := v) loadedV liveU 21 5 (Discv5.StoreBE.bitCount n) _ (by decide) rfl rfl
      have vSize : v.readReg64 .x4 = BitVec.ofNat 64 n := width
      change (v.writeReg64 .x5 ((v.readReg64 .x4) <<< 3)).advancePC = w
      rw [vSize, Discv5.StoreBE.initial_count]
      have ofNat : (BitVec.ofNat 64 n).toNat = n :=
        Nat.mod_eq_of_lt (by have bound : n ≤ 8 := lengthBytes_bound value; omega)
      rw [ofNat]
      exact set_of_pc _ _ _ _ (add_offset base 84 4)
    have pW : dst w = p + 1#64 := by change dst u + 1#64 = _; rw [ptr]
    have lenW : w.readReg64 .x1 = value := lenWork
    have loan : writeLoan base (dst w) w.mem n := by
      rw [pW]
      have full : writeLoan base (dst u) u.mem (n + 1) := by
        rw [ptr, mem, ← size]
        exact grant
      have tail := loan_tail (s := u) (byte := mark) (next := base + 84#64) full
      change writeLoan base (dst u + 1#64) w.mem n at tail
      rwa [ptr] at tail
    have nonzero : n ≠ 0 := by
      have h : 0 < n := lengthBytes_positive value (by omega)
      omega
    obtain ⟨t, tail, there, out, keepLen, keepSrc, loadedT⟩ :=
      loop (s := w) loadedV liveU fit n (Discv5.RLPHeader.lengthBytes_bound _) (by simp [nonzero, w]) rfl loan
    have tail' := tail
    change Retires base w (loopTrace base (dst w) (w.readReg64 .x1) n) t at tail'
    rw [pW, lenW] at tail'
    have all := init.trans (a.trans (b.trans tail'))
    refine ⟨t, by simpa [headerTrace, value, small, List.append_assoc, p, mark, n] using all, there, ?_,
      keepLen.trans len, keepSrc.trans source, loadedT⟩
    · change dst t = dst w + BitVec.ofNat 64 n at out
      rw [out, pW, size, add_offset p 1 n, Nat.add_comm]
private def cmpFlags (s : State) (w : RegWidth) (r : Reg) (imm : BitVec 12) : PState :=
  ((evalAddSub w .SUBS (s.readReg w r) (imm.zeroExtend 64) none).2).getD s.pstate

private theorem compare_at {base : Address} {s : State} (loaded : ImageLoaded base s.mem)
    (live : s.status = .Running) (i : Fin 32) (w : RegWidth) (r : Reg) (imm : BitVec 12)
    (inst : instructions[i.val]! = .addSubImm w .SUBS .xzr r imm false)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * i.val))
    (obs : observe instructions[i.val]! s = ⟨s.pc, none, none⟩) :
    Retires base s [plain base (4 * i.val)]
      ((s.setPState (cmpFlags s w r imm)).setPC (s.pc + 4#64)) := by
  refine retire_at loaded live i pc (by rw [obs, pc]; rfl) ⟨rfl, fun _ _ => rfl⟩ rfl ?_
  rw [inst]
  cases w <;> rfl

private theorem compare_one (s : State) :
    ConditionHolds .NE (cmpFlags s .W64 .x2 1) = decide (length s ≠ 1#64) := by
  have h := sub64 (length s) 1#64
  change (AddWithCarry64 (length s) (~~~(1#64)) true).1 = length s - 1#64 at h
  change (!((AddWithCarry64 (length s) (~~~(1#64)) true).1 == 0#64)) = _
  rw [h]
  by_cases e : length s = 1#64
  · simp [e]
  · have nz : length s - 1#64 ≠ 0#64 := fun eq => e (by rwa [BitVec.sub_eq_iff_eq_add, BitVec.zero_add] at eq)
    simp [e, nz]

private theorem compare_literal (b : BitVec 8) :
    ConditionHolds .CS (AddWithCarry32 (b.zeroExtend 32) (~~~(128#32)) true).2 =
      decide (128 ≤ b.toNat) := by
  let result := 1#33 + ((~~~(128#32)).zeroExtend 33 + (b.zeroExtend 32).zeroExtend 33)
  have bound := b.isLt
  have natural : result.toNat = 2^32 - 128 + b.toNat := by
    unfold result
    simp only [BitVec.toNat_add, BitVec.zeroExtend, BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 33),
      BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 32)]
    change (1 + ((2^32 - 129 + b.toNat) % 2^33)) % 2^33 = _
    rw [Nat.mod_eq_of_lt (by omega : 2^32 - 129 + b.toNat < 2^33),
      Nat.mod_eq_of_lt (by omega : 1 + (2^32 - 129 + b.toNat) < 2^33)]
    omega
  change result.msb = _
  rw [BitVec.msb_eq_decide, natural]
  have eq : (2^(33-1) ≤ 2^32 - 128 + b.toNat) = (128 ≤ b.toNat) := propext (by omega)
  simp only [eq]

theorem input_address {s : State} (entry : Entry s) (i : Nat) (small : i < (input s).size) :
    (input s).Contains (src s + BitVec.ofNat 64 i) := by
  have valid := entry.inputExtent
  change (src s).toNat + (input s).size ≤ 2^64 at valid
  change (src s).toNat ≤ (src s + BitVec.ofNat 64 i).toNat ∧
    (src s + BitVec.ofNat 64 i).toNat < (src s).toNat + (input s).size
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show i < 2^64 by omega),
    Nat.mod_eq_of_lt (show (src s).toNat + i < 2^64 by omega)]
  omega

private theorem first_branch {s : State} (entry : Entry s) :
    ∃ t, Retires s.pc s (noWrite s.pc [0,4]) t ∧
      t = (s.setPState (cmpFlags s .W64 .x2 1)).setPC (if length s = 1#64 then s.pc + 8#64 else s.pc + 28#64) := by
  let b := s.pc
  let u := (s.setPState (cmpFlags s .W64 .x2 1)).setPC (b + 4#64)
  let t := u.setPC (if length s = 1#64 then b + 8#64 else b + 28#64)
  have a : Retires b s [plain b 0] u :=
    compare_at entry.loaded entry.running 0 .W64 .x2 1 rfl (BitVec.add_zero _).symm rfl
  have c : Retires b u [plain b 4] t := by
    apply branch (s := u) entry.loaded entry.running 1 rfl _ rfl
    change (if ConditionHolds .NE (cmpFlags s .W64 .x2 1)
      then u.setPC (u.pc + 24#64) else u.advancePC) = t
    rw [compare_one]
    by_cases h : length s = 1#64 <;>
      simp [u, t, h, State.advancePC, State.setPC, BitVec.add_assoc]
  -- Architectural flags are caller-clobbered and can differ after the comparison.
  refine ⟨t, a.trans c, ?_⟩
  rfl

private theorem literal_test {s u : State} (entry : Entry s) (mem : u.mem = s.mem)
    (pc : u.pc = s.pc + 8#64) (sameSrc : src u = src s)
    (live : u.status = .Running) (one : length s = 1#64) :
    ∃ t, Retires s.pc u [read s.pc 8 (src s), plain s.pc 12, plain s.pc 16] t ∧
      t.pc = (if (s.mem.read8 (src s)).toNat < 128 then s.pc + 20#64 else s.pc + 28#64) ∧
      t.mem = s.mem ∧ dst t = dst u ∧ src t = src s ∧ length t = length u ∧
      t.readReg64 .x3 = (s.mem.read8 (src s)).zeroExtend 64 := by
  let base := s.pc
  let byte := s.mem.read8 (src s)
  have loaded : ImageLoaded base u.mem := mem ▸ entry.loaded
  let v := set u 3 (byte.zeroExtend 64) (base + 12#64)
  have permit : u.mem.canRead (src u) 1 = true := by
    rw [mem, sameSrc]
    simpa [input] using entry.readable 0 (by change 0 < (length s).toNat; rw [one]; decide)
  have a : Retires base u [read base 8 (src s)] v := by
    refine retire_at loaded live 2 pc ?_ (set_frame (by decide)) rfl ?_
    · change Access.mk u.pc (some (src u)) none = _
      rw [pc, sameSrc]
      rfl
    · change (program base).evalInst (.ldr .W32 .B8 false .x3 (.Offset .x1 0)) u = _
      simp only [Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned, AddrMode.baseReg,
        checkRegSPAligned, evalAddrMode, show (0 : Address) = 0#64 from rfl, BitVec.add_zero,
        MemWidth.bytes, show u.readReg64 .x1 = src u from rfl, permit, Bool.not_true, Bool.false_eq_true,
        if_false, Memory.readSized]
      have val : u.mem.read8 (src u) = byte := by rw [mem, sameSrc]
      change (u.writeReg .W32 .x3 ((u.mem.read8 (src u)).zeroExtend 64)).advancePC = v
      rw [val]
      simpa [v, set, State.writeReg, BitVec.truncate_eq_setWidth, BitVec.zeroExtend,
        BitVec.setWidth_setWidth_of_le] using
        (set_of_pc u 3 (byte.zeroExtend 64) (base + 12#64) (by rw [pc]; exact add_offset base 8 4))
  let flags := cmpFlags v .W32 .x3 128
  let w := (v.setPState flags).setPC (base + 16#64)
  have cmp : Retires base v [plain base 12] w := by
    have e := compare_at (s := v) loaded live 3 .W32 .x3 128 rfl rfl rfl
    rw [show v.pc + 4#64 = base + 16#64 from add_offset base 12 4] at e
    exact e
  have cond : ConditionHolds .CS flags = decide (128 ≤ byte.toNat) := by
    have r : v.readReg64 .x3 = byte.zeroExtend 64 := rfl
    simp only [flags, cmpFlags, State.readReg, State.readReg32, r, evalAddSub, Option.getD_some]
    simpa [BitVec.truncate_eq_setWidth, BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le] using compare_literal byte
  let t := w.setPC (if byte.toNat < 128 then base + 20#64 else base + 28#64)
  have b : Retires base w [plain base 16] t := by
    apply branch (s := w) loaded live 4 rfl _ rfl
    change (if ConditionHolds .CS flags then w.setPC (base + 16#64 + 12#64) else w.advancePC) = t
    rw [cond]
    by_cases h : byte.toNat < 128 <;>
      simp [h, t, w, State.advancePC, State.setPC, BitVec.add_assoc, Nat.not_le.mpr, Nat.le_of_not_gt]
  exact ⟨t, a.trans (cmp.trans b), rfl, mem, rfl, sameSrc, rfl, rfl⟩

private theorem move_value (base : Address) (s : State) (rd rn : BitVec 5) (next : Address)
    (atPC : s.pc + 4#64 = next) :
    (program base).evalInst (.logicalShift .W64 .ORR (.gpr rd) .xzr (.gpr rn) .LSL 0) s =
      set s rd (s.readReg64 (.gpr rn)) next := by
  change (s.writeReg64 (.gpr rd) (0#64 ||| (s.readReg64 (.gpr rn) <<< 0))).advancePC = _
  simp only [BitVec.shiftLeft_zero, BitVec.zero_or]
  exact set_of_pc _ _ _ _ atPC

private theorem header_start {base : Address} {s : State} (loaded : ImageLoaded base s.mem)
    (live : s.status = .Running) (pc : s.pc = base + 28#64) :
    ∃ t, Retires base s (noWrite base [28,32,36,40]) t ∧
      t.pc = (if (length s).toNat ≤ 55 then base + 44#64 else base + 56#64) ∧
      t.mem = s.mem ∧ dst t = dst s ∧ length t = length s ∧
      t.readReg64 .x1 = length s ∧ t.readReg64 (.gpr 7) = src s := by
  let u := set s 7 (src s) (base + 32#64)
  have a : Retires base s [plain base 28] u := by
    apply linear loaded live 7 7 (src s) _ (by decide) pc rfl
    exact move_value _ _ 7 1 _ (by rw [pc]; exact add_offset base 28 4)
  let v := set u 1 (length s) (base + 36#64)
  have b : Retires base u [plain base 32] v := by
    apply linear (s := u) loaded live 8 1 (length s) _ (by decide) rfl rfl
    exact move_value _ _ 1 2 _ (add_offset base 32 4)
  let flags := cmpFlags v .W64 .x1 55
  let w := (v.setPState flags).setPC (base + 40#64)
  have c : Retires base v [plain base 36] w := by
    have e := compare_at (s := v) loaded live 9 .W64 .x1 55 rfl rfl rfl
    rw [show v.pc + 4#64 = base + 40#64 from add_offset base 36 4] at e
    exact e
  let t := w.setPC (if (length s).toNat ≤ 55 then base + 44#64 else base + 56#64)
  have d : Retires base w [plain base 40] t := by
    apply branch (s := w) loaded live 10 rfl _ rfl
    change (if ConditionHolds .HI (AddWithCarry64 (length s) (~~~(55#64)) true).2
      then w.setPC (base + 40#64 + 16#64) else w.advancePC) = t
    rw [compare_hi]
    by_cases h : (length s).toNat ≤ 55 <;>
      simp [h, t, w, State.advancePC, State.setPC, BitVec.add_assoc, Nat.not_lt.mpr, Nat.lt_of_not_ge]
  exact ⟨t, a.trans (b.trans (c.trans d)), rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem data_length (s : State) : (dataBytes s).length = (length s).toNat :=
  Discv5.Copy.ARM64.readBytes_length _ _ _

private theorem data_one {s : State} (one : length s = 1#64) :
    dataBytes s = [s.mem.read8 (src s)] := by
  unfold dataBytes
  rw [one]
  rfl

theorem literal_result {s : State} (h : literal s) : result s = [s.mem.read8 (src s)] := by
  change length s = 1#64 ∧ (s.mem.read8 (src s)).toNat < 128 at h
  simp [result, data_one h.1, reference, h.2]

theorem general_result {s : State} (h : ¬literal s) : result s = header (length s) ++ dataBytes s := by
  by_cases one : length s = 1#64
  · have n : ¬ (s.mem.read8 (src s)).toNat < 128 := fun lt => h ⟨one, lt⟩
    simp [result, data_one one, reference, n, one]
  · have len : BitVec.ofNat 64 (dataBytes s).length = length s := by rw [data_length]; simp [BitVec.ofNat_toNat]
    have notOne : (dataBytes s).length ≠ 1 := by
      rw [data_length]
      intro e
      apply one
      exact BitVec.eq_of_toNat_eq e
    unfold result
    rw [← len]
    generalize dataBytes s = bytes at notOne ⊢
    cases bytes with
    | nil => rfl
    | cons b rest =>
      cases rest with
      | nil => exact False.elim (notOne rfl)
      | cons b rest => rfl

private theorem literal_return {s u : State} (entry : Entry s) (h : literal s)
    (loaded : ImageLoaded s.pc u.mem) (live : u.status = .Running) (pc : u.pc = s.pc + 20#64)
    (mem : u.mem = s.mem) (ptr : dst u = dst s)
    (byte : u.readReg64 .x3 = (s.mem.read8 (src s)).zeroExtend 64)
    (link : continuation u = continuation s) :
    ∃ t, Retires s.pc u [write s.pc 20 (dst s) (s.mem.read8 (src s)), plain s.pc 24] t ∧
      t.pc = continuation s ∧ dst t = dst s + BitVec.ofNat 64 (output s).size := by
  let b := s.mem.read8 (src s)
  have size : (output s).size = 1 := congrArg List.length (literal_result h)
  have g := entry_loan entry
  have ga : 0 < (output s).size := by rw [size]; decide
  have w : u.mem.canWrite (dst u) 1 = true ∧ ¬(code s).Contains (dst u) := by
    rw [mem, ptr]
    simpa [output] using g 0 ga
  let v := storePost u b (s.pc + 24#64)
  have r1 : Retires s.pc u [write s.pc 20 (dst s) b] v := by
    apply store_at loaded live 5 .x3 rfl pc _ (by rw [pc]; exact add_offset s.pc 20 4)
      w.1 _ ptr b
    rw [byte]
    simp [b, BitVec.zeroExtend, BitVec.truncate_eq_setWidth, BitVec.setWidth_setWidth_of_le]
  have after := image_after_store loaded entry.codeExtent w.2 b (s.pc + 24#64)
  have r2 : Retires s.pc v [plain s.pc 24] (v.setPC (continuation s)) := by
    apply branch (s := v) after live 6 rfl _ rfl
    change v.setPC (continuation u) = _
    rw [link]
  refine ⟨_, r1.trans r2, rfl, ?_⟩
  change dst u + 1#64 = dst s + BitVec.ofNat 64 _
  rw [ptr, size]

private theorem header_and_copy {s u : State} (entry : Entry s) (h : ¬literal s)
    (live : u.status = .Running) (pc : u.pc = s.pc + 28#64)
    (mem : u.mem = s.mem) (ptr : dst u = dst s) (source : src u = src s)
    (len : length u = length s) (link : continuation u = continuation s) :
    ∃ t, Retires s.pc u
      (noWrite s.pc [28,32,36,40] ++ headerTrace s.pc (dst s) (length s) ++
        copyTrace s.pc (dst s + BitVec.ofNat 64 (header (length s)).length) (src s) (dataBytes s)) t ∧
      t.pc = continuation s ∧ dst t = dst s + BitVec.ofNat 64 (output s).size := by
  let n := (length s).toNat
  let pre := header (length s)
  have size : (output s).size = pre.length + n := by
    change (result s).length = _
    rw [general_result h, List.length_append, data_length]
  have imageU : ImageLoaded s.pc u.mem := mem ▸ entry.loaded
  obtain ⟨v, setup, whereV, memV, dstV, sizeV, numV, sourceV⟩ := header_start imageU live pc
  rw [mem] at memV
  rw [ptr] at dstV
  rw [source] at sourceV
  rw [len] at sizeV numV whereV
  have grant : writeLoan s.pc (dst v) v.mem (header (length v)).length := by
    intro j hj
    rw [sizeV] at hj
    change j < pre.length at hj
    rw [dstV, memV]
    exact entry_loan entry j (by rw [size]; omega)
  have imageV : ImageLoaded s.pc v.mem := memV ▸ entry.loaded
  obtain ⟨w, prefixRun, whereW, ptrW, lenW, srcW, imageW⟩ :=
    emit_header imageV (setup.preserves.running live) entry.codeExtent
      (by rw [sizeV]; exact whereV) (numV.trans sizeV.symm) grant
  have prefixRun' := prefixRun
  rw [sizeV, dstV] at ptrW prefixRun'
  have wrote : w.mem = s.mem.writeBytes (dst s) pre := by
    rw [retired_memory prefixRun', header_writes, memV]
  have distinct (i : Nat) (hi : i < n) (j : Nat) (hj : j < pre.length + n) :
      src s + BitVec.ofNat 64 i ≠ dst s + BitVec.ofNat 64 j := by
    intro alias
    apply entry.sourceDisjoint _ (input_address entry i hi)
    rw [alias]
    exact output_address entry (by rw [size]; exact hj)
  have disjoint (i : Nat) (hi : i < n) :
      ∀ a, Discv5.Zero.ARM64.Within (src s + BitVec.ofNat 64 i) 1 a →
        ¬Discv5.Zero.ARM64.Within (dst s) pre.length a := by
    intro a ⟨k, hk, hit⟩ ⟨j, hj, written⟩
    have k0 : k = 0 := by omega
    subst k
    have eq : a = src s + BitVec.ofNat 64 i := by simpa using hit
    apply distinct i hi j (by omega)
    exact eq.symm.trans written
  have regW : w.readReg64 (.gpr 7) = src s := srcW.trans sourceV
  have grantW : writeLoan s.pc (dst w) w.mem n := by
    intro j hj
    rw [ptrW, wrote, add_offset (dst s) pre.length j]
    have g := entry_loan entry (pre.length + j) (by rw [size]; omega)
    exact ⟨(Discv5.Copy.ARM64.writeBytes_allPerm s.mem (dst s) _ pre _ 1).trans g.1, g.2⟩
  have readable (i : Nat) (hi : i < n) :
      w.mem.canRead (w.readReg64 (.gpr 7) + BitVec.ofNat 64 i) 1 = true := by
    rw [regW, wrote, Discv5.Copy.ARM64.writeBytes_readable _ _ _ _ _ (disjoint i hi)]
    exact entry.readable i hi
  have apart (i : Nat) (hi : i < n) (j : Nat) (hj : j < n) :
      w.readReg64 (.gpr 7) + BitVec.ofNat 64 i ≠ dst w + BitVec.ofNat 64 j := by
    rw [regW, ptrW, add_offset (dst s) pre.length j]
    exact distinct i hi (pre.length + j) (by omega)
  obtain ⟨t, copy, ret, out⟩ := copy_loop (s := w) n imageW
    ((setup.trans prefixRun).preserves.running live) entry.codeExtent whereW
    (lenW.trans (sizeV.trans (show BitVec.ofNat 64 n = length s by simp [n, BitVec.ofNat_toNat]).symm)) (length s).isLt grantW readable apart
  have preservedData : readBytes w.mem (src s) n = dataBytes s := by
    rw [wrote]
    apply Discv5.Copy.ARM64.readBytes_outside
    intro a ⟨i, hi, hit⟩ ⟨j, hj, written⟩
    exact distinct i hi j (by omega) (hit.symm.trans written)
  rw [ptrW, regW, preservedData] at copy
  refine ⟨t, by simpa only [List.append_assoc] using setup.trans (prefixRun'.trans copy),
    ret.trans ((setup.trans prefixRun).preserves.link.trans link), ?_⟩
  rw [out, ptrW, size, add_offset]

theorem replay {s : State} (entry : Entry s) :
    ∃ t, Retires s.pc s (callTrace s) t ∧ t.pc = continuation s ∧
      dst t = dst s + BitVec.ofNat 64 (output s).size := by
  obtain ⟨u, first, state⟩ := first_branch entry
  have running := first.preserves.running entry.running
  have mem : u.mem = s.mem := by rw [state]; rfl
  have srcSame : src u = src s := by rw [state]; rfl
  have dstSame : dst u = dst s := by rw [state]; rfl
  have lengthSame : length u = length s := by rw [state]; rfl
  by_cases one : length s = 1#64
  · have atPC : u.pc = s.pc + 8#64 := by rw [state, if_pos one]; rfl
    obtain ⟨w, test, pc, m, p, source, len, byte⟩ :=
      literal_test entry mem atPC srcSame running one
    have loadW : ImageLoaded s.pc w.mem := m ▸ entry.loaded
    have liveW := test.preserves.running running
    have linkW := test.preserves.link.trans first.preserves.link
    by_cases small : (s.mem.read8 (src s)).toNat < 128
    · obtain ⟨t, tail, ret, out⟩ := literal_return entry ⟨one, small⟩ loadW liveW
        (by simpa [small] using pc) m (p.trans dstSame) byte linkW
      exact ⟨t, by simpa [callTrace, one, small, List.append_assoc] using first.trans (test.trans tail), ret, out⟩
    · have h : ¬literal s := fun a => small a.2
      obtain ⟨t, tail, ret, out⟩ := header_and_copy entry h liveW (by simpa [small] using pc) m
        (p.trans dstSame) source (len.trans lengthSame) linkW
      exact ⟨t, by simpa [callTrace, headerTrace, one, small, List.append_assoc] using
        first.trans (test.trans tail), ret, out⟩
  · have atPC : u.pc = s.pc + 28#64 := by rw [state, if_neg one]; rfl
    have h : ¬literal s := fun a => one a.1
    obtain ⟨t, tail, ret, out⟩ := header_and_copy entry h running atPC mem dstSame srcSame
      lengthSame first.preserves.link
    exact ⟨t, by simpa [callTrace, headerTrace, one, List.append_assoc] using first.trans tail, ret, out⟩

end Discv5.RLPBytes.ARM64
